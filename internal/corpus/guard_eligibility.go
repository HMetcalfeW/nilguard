package corpus

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"go/version"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/cfg"
	"golang.org/x/tools/go/packages"
)

// IneligibleGuard records a standalone nil guard excluded from recall scoring
// because nilguard is not expected to report a diagnostic when it is deleted
// (for example, trusted types, non-nil origins, or redundant guards).
type IneligibleGuard struct {
	Site   GuardSite
	Reason string
}

var (
	errorInterfaceType = types.Universe.Lookup("error").Type().Underlying().(*types.Interface)

	builtinTrustedTypes = map[string]bool{
		"*net/http.Request": true,
		"*testing.T":        true,
		"*testing.B":        true,
		"*testing.F":        true,
		"*testing.M":        true,
		"*testing.PB":       true,
	}

	nonNilConstructors = map[string]map[string]bool{
		"github.com/aws/aws-sdk-go-v2/aws": {
			"String":  true,
			"Int32":   true,
			"Int64":   true,
			"Bool":    true,
			"Float32": true,
			"Float64": true,
			"Time":    true,
		},
		"github.com/aws/aws-sdk-go/aws": {
			"String":  true,
			"Int32":   true,
			"Int64":   true,
			"Bool":    true,
			"Float32": true,
			"Float64": true,
			"Time":    true,
		},
		"k8s.io/utils/ptr": {
			"To": true,
		},
	}

	logExitFuncs = map[string]bool{
		"Fatal":   true,
		"Fatalf":  true,
		"Fatalln": true,
		"Panic":   true,
		"Panicf":  true,
		"Panicln": true,
	}

	testingExitMethods = map[string]bool{
		"Fatal":   true,
		"Fatalf":  true,
		"FailNow": true,
		"Skip":    true,
		"Skipf":   true,
		"SkipNow": true,
	}

	nonRecoveringStdlibPkgs = map[string]bool{
		"archive/tar":    true,
		"archive/zip":    true,
		"bufio":          true,
		"bytes":          true,
		"compress/flate": true,
		"compress/gzip":  true,
		"compress/lzw":   true,
		"compress/zlib":  true,
		"context":        true,
		"database/sql":   true,
		"encoding/csv":   true,
		"fmt":            true,
		"io":             true,
		"log":            true,
		"log/slog":       true,
		"mime/multipart": true,
		"net":            true,
		"net/http":       true,
		"os":             true,
		"runtime/pprof":  true,
		"runtime/trace":  true,
		"strings":        true,
		"sync":           true,
		"sync/atomic":    true,
		"syscall":        true,
		"text/tabwriter": true,
		"time":           true,
	}
)

// boolBranchFacts records the pointer/map/error/errors.As facts implied when a
// tracked boolean variable evaluates to a particular truth value.
type boolBranchFacts struct {
	nonNil   []pathID
	knownNil []pathID
	errNil   []*types.Var
	errorsAs []*types.Var // strictly one-sided: populated only on the branch where errors.As(err, &t) matched
}

func (bf boolBranchFacts) isEmpty() bool {
	return len(bf.nonNil) == 0 &&
		len(bf.knownNil) == 0 &&
		len(bf.errNil) == 0 &&
		len(bf.errorsAs) == 0
}

// boolGuardLink stores the full whenTrue/whenFalse differential fact sets
// recorded for a boolean variable, along with all referenced paths and vars
// whose mutation invalidates the link.
type boolGuardLink struct {
	whenTrue        boolBranchFacts
	whenFalse       boolBranchFacts
	referencedPaths []pathID
	referencedVars  []*types.Var
}

func (l *boolGuardLink) isEmpty() bool {
	return l == nil || (l.whenTrue.isEmpty() && l.whenFalse.isEmpty())
}

func (l *boolGuardLink) branch(condTrue bool) boolBranchFacts {
	if l == nil {
		return boolBranchFacts{}
	}
	if condTrue {
		return l.whenTrue
	}
	return l.whenFalse
}

func (l *boolGuardLink) swapped() *boolGuardLink {
	if l.isEmpty() {
		return nil
	}
	return &boolGuardLink{
		whenTrue:        l.whenFalse,
		whenFalse:       l.whenTrue,
		referencedPaths: l.referencedPaths,
		referencedVars:  l.referencedVars,
	}
}

func unionSortedPathIDs(a, b []pathID) []pathID {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make([]pathID, 0, len(a)+len(b))
	for _, id := range a {
		if id != 0 && !slices.Contains(out, id) {
			out = append(out, id)
		}
	}
	for _, id := range b {
		if id != 0 && !slices.Contains(out, id) {
			out = append(out, id)
		}
	}
	slices.Sort(out)
	return out
}

func unionVars(a, b []*types.Var) []*types.Var {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make([]*types.Var, 0, len(a)+len(b))
	for _, v := range a {
		if v != nil && !slices.Contains(out, v) {
			out = append(out, v)
		}
	}
	for _, v := range b {
		if v != nil && !slices.Contains(out, v) {
			out = append(out, v)
		}
	}
	return out
}

func intersectVars(a, b []*types.Var) []*types.Var {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	var out []*types.Var
	for _, v := range a {
		if v != nil && slices.Contains(b, v) && !slices.Contains(out, v) {
			out = append(out, v)
		}
	}
	return out
}

func unionBoolBranchFacts(a, b boolBranchFacts) boolBranchFacts {
	return boolBranchFacts{
		nonNil:   unionSortedPathIDs(a.nonNil, b.nonNil),
		knownNil: unionSortedPathIDs(a.knownNil, b.knownNil),
		errNil:   unionVars(a.errNil, b.errNil),
		errorsAs: unionVars(a.errorsAs, b.errorsAs),
	}
}

func intersectBoolBranchFacts(a, b boolBranchFacts) boolBranchFacts {
	return boolBranchFacts{
		nonNil:   intersectPathIDs(a.nonNil, b.nonNil),
		knownNil: intersectPathIDs(a.knownNil, b.knownNil),
		errNil:   intersectVars(a.errNil, b.errNil),
		errorsAs: intersectVars(a.errorsAs, b.errorsAs),
	}
}

func newBoolGuardLink(paths *pathTable, whenTrue, whenFalse boolBranchFacts) *boolGuardLink {
	whenTrue.nonNil = unionSortedPathIDs(whenTrue.nonNil, nil)
	whenTrue.knownNil = unionSortedPathIDs(whenTrue.knownNil, nil)
	whenTrue.errNil = unionVars(whenTrue.errNil, nil)
	whenTrue.errorsAs = unionVars(whenTrue.errorsAs, nil)
	whenFalse.nonNil = unionSortedPathIDs(whenFalse.nonNil, nil)
	whenFalse.knownNil = unionSortedPathIDs(whenFalse.knownNil, nil)
	whenFalse.errNil = unionVars(whenFalse.errNil, nil)
	whenFalse.errorsAs = unionVars(whenFalse.errorsAs, nil)
	if whenTrue.isEmpty() && whenFalse.isEmpty() {
		return nil
	}
	var refPaths []pathID
	var refVars []*types.Var
	addPath := func(id pathID) {
		if id == 0 {
			return
		}
		if !slices.Contains(refPaths, id) {
			refPaths = append(refPaths, id)
		}
		if paths != nil {
			gp := paths.get(id)
			if gp.root != nil && !slices.Contains(refVars, gp.root) {
				refVars = append(refVars, gp.root)
			}
			for _, seg := range gp.segs {
				if (seg.kind == segIndexVar || seg.kind == segIndexPath) && seg.indexVar != nil && !slices.Contains(refVars, seg.indexVar) {
					refVars = append(refVars, seg.indexVar)
				}
			}
		}
	}
	addVar := func(v *types.Var) {
		if v == nil {
			return
		}
		if !slices.Contains(refVars, v) {
			refVars = append(refVars, v)
		}
		if paths != nil {
			bid := paths.bareVar(v)
			if !slices.Contains(refPaths, bid) {
				refPaths = append(refPaths, bid)
			}
		}
	}
	for _, bf := range []boolBranchFacts{whenTrue, whenFalse} {
		for _, id := range bf.nonNil {
			addPath(id)
		}
		for _, id := range bf.knownNil {
			addPath(id)
		}
		for _, v := range bf.errNil {
			addVar(v)
		}
		for _, v := range bf.errorsAs {
			addVar(v)
		}
	}
	slices.Sort(refPaths)
	return &boolGuardLink{
		whenTrue:        whenTrue,
		whenFalse:       whenFalse,
		referencedPaths: refPaths,
		referencedVars:  refVars,
	}
}

func intersectTwoBoolGuardLinks(paths *pathTable, a, b *boolGuardLink) *boolGuardLink {
	if a.isEmpty() || b.isEmpty() {
		return nil
	}
	return newBoolGuardLink(
		paths,
		intersectBoolBranchFacts(a.whenTrue, b.whenTrue),
		intersectBoolBranchFacts(a.whenFalse, b.whenFalse),
	)
}

func joinTwoBoolGuardLinks(
	paths *pathTable,
	aLink, bLink *boolGuardLink,
	aProvenNonNil, bProvenNonNil func(pathID) bool,
) *boolGuardLink {
	if aLink.isEmpty() && bLink.isEmpty() {
		return nil
	}
	joinSide := func(ab, bb boolBranchFacts) boolBranchFacts {
		out := intersectBoolBranchFacts(ab, bb)
		if bProvenNonNil != nil {
			for _, id := range ab.nonNil {
				if bProvenNonNil(id) && !slices.Contains(out.nonNil, id) {
					out.nonNil = append(out.nonNil, id)
				}
			}
		}
		if aProvenNonNil != nil {
			for _, id := range bb.nonNil {
				if aProvenNonNil(id) && !slices.Contains(out.nonNil, id) {
					out.nonNil = append(out.nonNil, id)
				}
			}
		}
		return out
	}
	var aT, aF, bT, bF boolBranchFacts
	if aLink != nil {
		aT, aF = aLink.whenTrue, aLink.whenFalse
	}
	if bLink != nil {
		bT, bF = bLink.whenTrue, bLink.whenFalse
	}
	return newBoolGuardLink(paths, joinSide(aT, bT), joinSide(aF, bF))
}

func filterBoolGuardLink(
	paths *pathTable,
	link *boolGuardLink,
	keepPath func(pathID) bool,
	keepVar func(*types.Var) bool,
) *boolGuardLink {
	if link.isEmpty() {
		return nil
	}
	filterSide := func(bf boolBranchFacts) boolBranchFacts {
		var out boolBranchFacts
		for _, id := range bf.nonNil {
			if keepPath(id) {
				out.nonNil = append(out.nonNil, id)
			}
		}
		for _, id := range bf.knownNil {
			if keepPath(id) {
				out.knownNil = append(out.knownNil, id)
			}
		}
		for _, v := range bf.errNil {
			if keepVar(v) {
				out.errNil = append(out.errNil, v)
			}
		}
		for _, v := range bf.errorsAs {
			if keepVar(v) {
				out.errorsAs = append(out.errorsAs, v)
			}
		}
		return out
	}
	return newBoolGuardLink(paths, filterSide(link.whenTrue), filterSide(link.whenFalse))
}

// ptrFacts records dominating safety facts (must-facts), local nil-evidence
// (may-fact), accumulated dereference depth, stored bool-guard links, and
// must-equal copy-alias equivalence-class peers tracked for a path within a function.
type ptrFacts struct {
	nonNilOrigin         string
	fromErrVar           *types.Var
	fromAsTypeOk         *types.Var
	fromCommaOk          *types.Var
	boolLink             *boolGuardLink
	errGuarded           bool
	errorsAsGuarded      bool
	nilGuarded           bool
	inheritedNonNil      bool
	dereferenced         bool
	knownNil             bool
	localNilEvidence     bool
	originExported       bool
	accumulatedDepth     int
	allElemsNonNil       bool
	elemsZeroNilEvidence bool
	zeroElemOverwritten  bool
	closureLits          []*ast.FuncLit
	addrTargets          []pathID
	methodRecvPaths      []pathID
	eqAliases            []pathID         // sorted, deduplicated peers (excluding self) in the same must-equal class
	eqDiverged           []eqPeerDiverged // per-peer diverged field suffixes (subset of eqAliases, sorted by peer)
}

func (pf ptrFacts) isEmpty() bool {
	return pf.nonNilOrigin == "" &&
		pf.fromErrVar == nil &&
		pf.fromAsTypeOk == nil &&
		pf.fromCommaOk == nil &&
		pf.boolLink == nil &&
		!pf.errGuarded &&
		!pf.errorsAsGuarded &&
		!pf.nilGuarded &&
		!pf.inheritedNonNil &&
		!pf.dereferenced &&
		!pf.knownNil &&
		!pf.localNilEvidence &&
		!pf.originExported &&
		pf.accumulatedDepth == 0 &&
		!pf.allElemsNonNil &&
		!pf.elemsZeroNilEvidence &&
		!pf.zeroElemOverwritten &&
		len(pf.closureLits) == 0 &&
		len(pf.addrTargets) == 0 &&
		len(pf.methodRecvPaths) == 0 &&
		len(pf.eqAliases) == 0 &&
		len(pf.eqDiverged) == 0
}

func factsBoolNilLinks(paths *pathTable, facts map[pathID]ptrFacts) map[*types.Var]*boolGuardLink {
	if paths == nil || len(facts) == 0 {
		return nil
	}
	var out map[*types.Var]*boolGuardLink
	for id, pf := range facts {
		if pf.boolLink.isEmpty() {
			continue
		}
		gp := paths.get(id)
		if len(gp.segs) != 0 || gp.root == nil {
			continue
		}
		if out == nil {
			out = make(map[*types.Var]*boolGuardLink)
		}
		out[gp.root] = pf.boolLink
	}
	return out
}

func intersectBoolNilLinks(paths *pathTable, a, b map[*types.Var]*boolGuardLink) map[*types.Var]*boolGuardLink {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	var out map[*types.Var]*boolGuardLink
	for v, la := range a {
		if lb, ok := b[v]; ok {
			if inter := intersectTwoBoolGuardLinks(paths, la, lb); inter != nil {
				if out == nil {
					out = make(map[*types.Var]*boolGuardLink)
				}
				out[v] = inter
			}
		}
	}
	return out
}

func joinBoolNilLinkMaps(
	paths *pathTable,
	a, b map[*types.Var]*boolGuardLink,
	aNonNil, bNonNil map[pathID]bool,
) map[*types.Var]*boolGuardLink {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	var out map[*types.Var]*boolGuardLink
	aCheck := func(id pathID) bool { return aNonNil[id] }
	bCheck := func(id pathID) bool { return bNonNil[id] }
	for v, la := range a {
		if joined := joinTwoBoolGuardLinks(paths, la, b[v], aCheck, bCheck); joined != nil {
			if out == nil {
				out = make(map[*types.Var]*boolGuardLink)
			}
			out[v] = joined
		}
	}
	for v, lb := range b {
		if _, seen := a[v]; seen {
			continue
		}
		if joined := joinTwoBoolGuardLinks(paths, nil, lb, aCheck, bCheck); joined != nil {
			if out == nil {
				out = make(map[*types.Var]*boolGuardLink)
			}
			out[v] = joined
		}
	}
	return out
}

func hasPendingLinks(pf ptrFacts) bool {
	return pf.fromErrVar != nil || pf.fromAsTypeOk != nil || pf.fromCommaOk != nil || pf.boolLink != nil
}

func clearAllPendingLinksOnFact(facts map[pathID]ptrFacts, id pathID, pf ptrFacts) {
	pf.fromErrVar = nil
	pf.fromAsTypeOk = nil
	pf.fromCommaOk = nil
	pf.boolLink = nil
	if pf.isEmpty() {
		delete(facts, id)
	} else {
		facts[id] = pf
	}
}

func clearBoolLinksMatching(facts map[pathID]ptrFacts, shouldClear func(*boolGuardLink) bool) {
	for id, pf := range facts {
		if pf.boolLink == nil || !shouldClear(pf.boolLink) {
			continue
		}
		pf.boolLink = nil
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
}

func unionFuncLits(a, b []*ast.FuncLit) []*ast.FuncLit {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	if len(b) == 0 {
		return slices.Clone(a)
	}
	if len(a) == 0 {
		return slices.Clone(b)
	}
	out := slices.Clone(a)
	for _, lit := range b {
		if !slices.Contains(out, lit) {
			out = append(out, lit)
		}
	}
	return out
}

func unionPathIDs(a, b []pathID) []pathID {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	if len(b) == 0 {
		return slices.Clone(a)
	}
	if len(a) == 0 {
		return slices.Clone(b)
	}
	out := slices.Clone(a)
	for _, id := range b {
		if !slices.Contains(out, id) {
			out = append(out, id)
		}
	}
	return out
}

func intersectPathIDs(a, b []pathID) []pathID {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	var out []pathID
	for _, id := range a {
		if slices.Contains(b, id) && !slices.Contains(out, id) {
			out = append(out, id)
		}
	}
	slices.Sort(out)
	return out
}

func removePathID(ids []pathID, target pathID) []pathID {
	if !slices.Contains(ids, target) {
		return ids
	}
	var out []pathID
	for _, id := range ids {
		if id != target {
			out = append(out, id)
		}
	}
	return out
}

// eqClassMembers returns id followed by all currently linked must-equal peers
// in facts (always including id itself).
func eqClassMembers(facts map[pathID]ptrFacts, id pathID) []pathID {
	if id == 0 {
		return nil
	}
	peers := facts[id].eqAliases
	if len(peers) == 0 {
		return []pathID{id}
	}
	out := make([]pathID, 0, len(peers)+1)
	out = append(out, id)
	out = append(out, peers...)
	return out
}

// eqClassSorted returns all members of id's must-equal class in sorted order.
func eqClassSorted(facts map[pathID]ptrFacts, id pathID) []pathID {
	members := eqClassMembers(facts, id)
	slices.Sort(members)
	return members
}

func isStructType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Struct)
	return ok
}

func isNonUnsafePointerType(t types.Type) bool {
	if t == nil {
		return false
	}
	if basic, ok := t.Underlying().(*types.Basic); ok && basic.Kind() == types.UnsafePointer {
		return false
	}
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

// unwrapTransparentPtrConv strips parentheses and transparent pointer-to-pointer
// type conversions (`(*U)(p)`, `SPtr(p)`) where both result and operand have
// underlying `*types.Pointer` type, explicitly excluding `unsafe.Pointer` and
// literal `nil` conversions (Policy [R-COPY]).
func unwrapTransparentPtrConv(info *types.Info, expr ast.Expr) ast.Expr {
	for {
		expr = unwrapParens(expr)
		call, ok := expr.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 || info == nil {
			return expr
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() {
			return expr
		}
		if !isNonUnsafePointerType(info.TypeOf(call)) || !isNonUnsafePointerType(info.TypeOf(call.Args[0])) {
			return expr
		}
		expr = call.Args[0]
	}
}

// isNonEmptySliceToArrayPtrConv reports whether call is a Go 1.17+ slice-to-
// array-pointer conversion `(*[N]T)(s)` with constant length N > 0 and an
// operand whose underlying type is `*types.Slice` (explicitly rejecting
// untyped `nil` and N == 0; Policy §3).
func isNonEmptySliceToArrayPtrConv(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil || len(call.Args) != 1 {
		return false
	}
	tv, ok := info.Types[call.Fun]
	if !ok || !tv.IsType() {
		return false
	}
	dstType := info.TypeOf(call)
	if dstType == nil {
		return false
	}
	dstPtr, ok := dstType.Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	arr, ok := dstPtr.Elem().Underlying().(*types.Array)
	if !ok || arr.Len() <= 0 {
		return false
	}
	srcType := info.TypeOf(call.Args[0])
	if srcType == nil {
		return false
	}
	_, isSlice := srcType.Underlying().(*types.Slice)
	return isSlice
}

// resolveEqCopyPath resolves a tracked pointer, map, or struct-value path (depth
// <= maxTrackedPathDepth) eligible to participate in must-equal copy aliases,
// transparently unwrapping non-unsafe pointer-to-pointer conversions.
func resolveEqCopyPath(info *types.Info, expr ast.Expr) (guardPath, bool) {
	expr = unwrapTransparentPtrConv(info, expr)
	if expr == nil {
		return guardPath{}, false
	}
	if tv, ok := info.Types[expr]; ok && tv.IsType() {
		return guardPath{}, false
	}
	t := info.TypeOf(expr)
	if !isPtrOrMapType(t) && !isStructType(t) {
		return guardPath{}, false
	}
	gp, status := decomposePath(info, expr)
	if status != pathOK || gp.depth > maxTrackedPathDepth {
		return guardPath{}, false
	}
	gp.typ = t
	gp.isMap = isMapType(t)
	return gp, true
}

// suffixCrossesPtrOrMap reports whether writing gp (which strictly extends the
// prefix of length prefixSegLen) traverses at least one pointer or map
// indirection starting at that prefix and before the final written slot.
// When true, the write targets shared heap/map storage (preserving prefix
// equality and propagating to live prefix aliases); when false, the write
// mutates a value-struct prefix in place (breaking prefix equality without
// propagating to struct-value copies).
func suffixCrossesPtrOrMap(gp guardPath, prefixSegLen int) bool {
	if gp.root == nil || prefixSegLen < 0 || prefixSegLen >= len(gp.segs) {
		return false
	}
	var prefixType types.Type
	if prefixSegLen == 0 {
		prefixType = gp.root.Type()
	} else {
		prefixType = gp.segTypes[prefixSegLen-1]
	}
	if isPtrOrMapType(prefixType) {
		return true
	}
	for i := prefixSegLen; i < len(gp.segs)-1; i++ {
		if isPtrOrMapType(gp.segTypes[i]) {
			return true
		}
	}
	return false
}

// eqPair uniquely identifies an unordered pair of distinct pathIDs (a < b).
type eqPair struct {
	a, b pathID
}

func makeEqPair(x, y pathID) eqPair {
	if x < y {
		return eqPair{a: x, b: y}
	}
	return eqPair{a: y, b: x}
}

// eqPeerDiverged records non-empty struct-field suffixes along which a path has
// diverged from a live must-equal peer.
type eqPeerDiverged struct {
	peer     pathID
	suffixes [][]pathSeg
}

// eqPartition stores a must-equal alias equivalence partition alongside
// per-pair diverged field suffixes for value-struct copies.
type eqPartition struct {
	peers    map[pathID][]pathID
	diverged map[eqPair][][]pathSeg
}

func (p eqPartition) isEmpty() bool {
	return len(p.peers) == 0
}

func (p eqPartition) clone() eqPartition {
	if len(p.peers) == 0 {
		return eqPartition{}
	}
	return eqPartition{
		peers:    maps.Clone(p.peers),
		diverged: maps.Clone(p.diverged),
	}
}

func (p eqPartition) divergedSuffixes(a, b pathID) [][]pathSeg {
	if a == 0 || b == 0 || a == b || len(p.diverged) == 0 {
		return nil
	}
	return p.diverged[makeEqPair(a, b)]
}

func (p *eqPartition) setDiverged(a, b pathID, suffixes [][]pathSeg) {
	if a == 0 || b == 0 || a == b {
		return
	}
	pair := makeEqPair(a, b)
	if len(suffixes) == 0 {
		if p.diverged != nil {
			delete(p.diverged, pair)
		}
		return
	}
	if p.diverged == nil {
		p.diverged = make(map[eqPair][][]pathSeg)
	}
	p.diverged[pair] = suffixes
}

func (p *eqPartition) divergeSuffix(id pathID, suffix []pathSeg) {
	if id == 0 || len(suffix) == 0 || len(p.peers) == 0 {
		return
	}
	for _, peer := range p.peers[id] {
		next := addDivergedSuffix(p.divergedSuffixes(id, peer), suffix)
		p.setDiverged(id, peer, next)
	}
}

type eqLookup struct {
	peers    func(pathID) []pathID
	diverged func(pathID, pathID) [][]pathSeg
}

func eqLookupFromFacts(facts map[pathID]ptrFacts) eqLookup {
	if len(facts) == 0 {
		return eqLookup{}
	}
	return eqLookup{
		peers: func(id pathID) []pathID { return facts[id].eqAliases },
		diverged: func(a, b pathID) [][]pathSeg {
			return lookupPeerDiverged(facts[a].eqDiverged, b)
		},
	}
}

func eqLookupFromPartition(eq eqPartition) eqLookup {
	if eq.isEmpty() {
		return eqLookup{}
	}
	return eqLookup{
		peers:    func(id pathID) []pathID { return eq.peers[id] },
		diverged: eq.divergedSuffixes,
	}
}

func leadingFieldSegs(segs []pathSeg) []pathSeg {
	n := 0
	for n < len(segs) && segs[n].kind == segField {
		n++
	}
	if n == 0 {
		return nil
	}
	return slices.Clone(segs[:n])
}

func segsHasPrefix(segs, prefix []pathSeg) bool {
	if len(segs) < len(prefix) {
		return false
	}
	for i := range prefix {
		if !segs[i].equal(prefix[i]) {
			return false
		}
	}
	return true
}

func segsOverlap(a, b []pathSeg) bool {
	n := min(len(a), len(b))
	for i := range n {
		if !a[i].equal(b[i]) {
			return false
		}
	}
	return true
}

func suffixOverlapsDiverged(diverged [][]pathSeg, suffix []pathSeg) bool {
	for _, d := range diverged {
		if segsOverlap(d, suffix) {
			return true
		}
	}
	return false
}

func addDivergedSuffix(existing [][]pathSeg, suffix []pathSeg) [][]pathSeg {
	if len(suffix) == 0 {
		return existing
	}
	for _, d := range existing {
		if segsHasPrefix(suffix, d) {
			return existing
		}
	}
	out := make([][]pathSeg, 0, len(existing)+1)
	for _, d := range existing {
		if segsHasPrefix(d, suffix) {
			continue
		}
		out = append(out, d)
	}
	out = append(out, slices.Clone(suffix))
	return out
}

func unionDivergedSuffixes(a, b [][]pathSeg) [][]pathSeg {
	if len(a) == 0 {
		return b
	}
	if len(b) == 0 {
		return a
	}
	out := a
	for _, s := range b {
		out = addDivergedSuffix(out, s)
	}
	return out
}

func lookupPeerDiverged(list []eqPeerDiverged, peer pathID) [][]pathSeg {
	for _, item := range list {
		if item.peer == peer {
			return item.suffixes
		}
	}
	return nil
}

func setPeerDiverged(list []eqPeerDiverged, peer pathID, suffixes [][]pathSeg) []eqPeerDiverged {
	if len(suffixes) == 0 {
		return removePeerDiverged(list, peer)
	}
	out := make([]eqPeerDiverged, 0, len(list)+1)
	inserted := false
	for _, item := range list {
		if item.peer == peer {
			out = append(out, eqPeerDiverged{peer: peer, suffixes: suffixes})
			inserted = true
			continue
		}
		if !inserted && item.peer > peer {
			out = append(out, eqPeerDiverged{peer: peer, suffixes: suffixes})
			inserted = true
		}
		out = append(out, item)
	}
	if !inserted {
		out = append(out, eqPeerDiverged{peer: peer, suffixes: suffixes})
	}
	return out
}

func removePeerDiverged(list []eqPeerDiverged, peer pathID) []eqPeerDiverged {
	if len(list) == 0 {
		return nil
	}
	idx := -1
	for i, item := range list {
		if item.peer == peer {
			idx = i
			break
		}
	}
	if idx < 0 {
		return list
	}
	if len(list) == 1 {
		return nil
	}
	out := make([]eqPeerDiverged, 0, len(list)-1)
	out = append(out, list[:idx]...)
	out = append(out, list[idx+1:]...)
	return out
}

func filterPeerDiverged(list []eqPeerDiverged, keepPeers []pathID) []eqPeerDiverged {
	if len(list) == 0 || len(keepPeers) == 0 {
		return nil
	}
	var out []eqPeerDiverged
	for _, item := range list {
		if len(item.suffixes) > 0 && slices.Contains(keepPeers, item.peer) {
			out = append(out, item)
		}
	}
	return out
}

func joinPeerDiverged(survivingPeers []pathID, a, b []eqPeerDiverged) []eqPeerDiverged {
	if len(survivingPeers) == 0 || (len(a) == 0 && len(b) == 0) {
		return nil
	}
	var out []eqPeerDiverged
	for _, peer := range survivingPeers {
		if u := unionDivergedSuffixes(lookupPeerDiverged(a, peer), lookupPeerDiverged(b, peer)); len(u) > 0 {
			out = append(out, eqPeerDiverged{peer: peer, suffixes: u})
		}
	}
	return out
}

func expandEqPathsWithPrefixesByLookup(
	paths *pathTable,
	lookup eqLookup,
	target pathID,
) []pathID {
	if target == 0 {
		return nil
	}
	if lookup.peers == nil {
		return []pathID{target}
	}
	if paths == nil {
		peers := lookup.peers(target)
		if len(peers) == 0 {
			return []pathID{target}
		}
		out := make([]pathID, 0, len(peers)+1)
		out = append(out, target)
		for _, peer := range peers {
			if lookup.diverged != nil && len(lookup.diverged(target, peer)) > 0 {
				continue
			}
			out = append(out, peer)
		}
		return out
	}
	out := []pathID{target}
	seen := map[pathID]bool{target: true}
	for head := 0; head < len(out); head++ {
		curID := out[head]
		for _, peer := range lookup.peers(curID) {
			if peer == 0 || seen[peer] {
				continue
			}
			if lookup.diverged != nil && len(lookup.diverged(curID, peer)) > 0 {
				continue
			}
			seen[peer] = true
			out = append(out, peer)
		}
		cur := paths.get(curID)
		if cur.root == nil || len(cur.segs) == 0 {
			continue
		}
		prefixes := cur.prefixPaths()
		for segLen := 0; segLen < len(cur.segs); segLen++ {
			pref := prefixes[segLen]
			if pref.depth > maxTrackedPathDepth {
				continue
			}
			prefID := paths.intern(pref)
			peers := lookup.peers(prefID)
			if len(peers) == 0 {
				continue
			}
			suffix := cur.segs[segLen:]
			for _, qID := range peers {
				if lookup.diverged != nil && suffixOverlapsDiverged(lookup.diverged(prefID, qID), suffix) {
					continue
				}
				q := paths.get(qID)
				if q.root == nil {
					continue
				}
				rebased, ok := q.appendSuffix(cur, segLen)
				if !ok {
					continue
				}
				rid := paths.intern(rebased)
				if rid != 0 && !seen[rid] {
					seen[rid] = true
					out = append(out, rid)
				}
			}
		}
	}
	return out
}

// expandEqPathsWithPrefixes returns target plus all paths equivalent to target
// directly or via rebasing any strict prefix P (depth 0..2) onto a live peer Q
// in eq (respecting per-pair diverged field suffixes) while keeping tracked
// depth <= maxTrackedPathDepth (3).
func expandEqPathsWithPrefixes(paths *pathTable, eq eqPartition, target pathID) []pathID {
	if eq.isEmpty() {
		if target == 0 {
			return nil
		}
		return []pathID{target}
	}
	return expandEqPathsWithPrefixesByLookup(paths, eqLookupFromPartition(eq), target)
}

// expandFactsEqPathsWithPrefixes is the facts-map equivalent of
// expandEqPathsWithPrefixes.
func expandFactsEqPathsWithPrefixes(paths *pathTable, facts map[pathID]ptrFacts, target pathID) []pathID {
	if len(facts) == 0 {
		if target == 0 {
			return nil
		}
		return []pathID{target}
	}
	return expandEqPathsWithPrefixesByLookup(paths, eqLookupFromFacts(facts), target)
}

// expandStorageWriteTargets returns target followed by all distinct tracked
// paths (depth <= maxTrackedPathDepth) that share the exact same heap/map
// storage slot as target via live must-equal pointer or map prefix aliases.
// Bare variable writes, writes to direct fields of struct-value copies, and
// writes along diverged struct-copy field suffixes return only matching shared
// storage targets.
func expandStorageWriteTargets(
	paths *pathTable,
	eq eqPartition,
	target guardPath,
) []guardPath {
	if target.root == nil {
		return nil
	}
	if paths == nil || eq.isEmpty() || len(target.segs) == 0 {
		return []guardPath{target}
	}
	targetID := paths.intern(target)
	out := []guardPath{target}
	seen := map[pathID]bool{targetID: true}
	for head := 0; head < len(out); head++ {
		cur := out[head]
		prefixes := cur.prefixPaths()
		for segLen := 0; segLen < len(cur.segs); segLen++ {
			if !suffixCrossesPtrOrMap(cur, segLen) {
				continue
			}
			pref := prefixes[segLen]
			if pref.depth > maxTrackedPathDepth {
				continue
			}
			prefID := paths.intern(pref)
			peers := eq.peers[prefID]
			if len(peers) == 0 {
				continue
			}
			suffix := cur.segs[segLen:]
			for _, qID := range peers {
				if suffixOverlapsDiverged(eq.divergedSuffixes(prefID, qID), suffix) {
					continue
				}
				q := paths.get(qID)
				if q.root == nil {
					continue
				}
				rebased, ok := q.appendSuffix(cur, segLen)
				if !ok {
					continue
				}
				rid := paths.intern(rebased)
				if rid != 0 && !seen[rid] {
					seen[rid] = true
					out = append(out, rebased)
				}
			}
		}
	}
	return out
}

// expandContainerAliases returns container plus all live aliased paths pointing
// to the same underlying map (or pointer-rooted container field) via eq.
func expandContainerAliases(paths *pathTable, eq eqPartition, container guardPath) []guardPath {
	if container.root == nil {
		return nil
	}
	if paths == nil || eq.isEmpty() {
		return []guardPath{container}
	}
	if isMapType(container.typ) {
		ids := expandEqPathsWithPrefixes(paths, eq, paths.intern(container))
		out := make([]guardPath, 0, len(ids))
		for _, id := range ids {
			if gp := paths.get(id); gp.root != nil && !containsGuardPath(out, gp) {
				out = append(out, gp)
			}
		}
		if len(out) == 0 {
			return []guardPath{container}
		}
		return out
	}
	return expandStorageWriteTargets(paths, eq, container)
}

func divergeEqAliasSuffix(facts map[pathID]ptrFacts, id pathID, suffix []pathSeg) {
	if id == 0 || len(suffix) == 0 || len(facts) == 0 {
		return
	}
	pf, ok := facts[id]
	if !ok || len(pf.eqAliases) == 0 {
		return
	}
	peers := pf.eqAliases
	updatedDiv := pf.eqDiverged
	for _, peer := range peers {
		next := addDivergedSuffix(lookupPeerDiverged(updatedDiv, peer), suffix)
		updatedDiv = setPeerDiverged(updatedDiv, peer, next)
		if ppf, pok := facts[peer]; pok && slices.Contains(ppf.eqAliases, id) {
			ppf.eqDiverged = setPeerDiverged(ppf.eqDiverged, id, next)
			facts[peer] = ppf
		}
	}
	pf.eqDiverged = updatedDiv
	facts[id] = pf
}

// recordValueStructDivergenceInFacts records per-suffix divergence on any
// value-struct prefix of written in facts, preserving sibling-field equality
// across struct-value copies (falling back to full unlink only when no leading
// field suffix exists).
func recordValueStructDivergenceInFacts(paths *pathTable, facts map[pathID]ptrFacts, written guardPath) {
	if paths == nil || len(facts) == 0 || written.root == nil || len(written.segs) == 0 {
		return
	}
	prefixes := written.prefixPaths()
	for segLen := 0; segLen < len(written.segs); segLen++ {
		if suffixCrossesPtrOrMap(written, segLen) {
			continue
		}
		prefID := paths.intern(prefixes[segLen])
		suffix := leadingFieldSegs(written.segs[segLen:])
		if len(suffix) == 0 {
			unlinkEqAlias(facts, prefID)
			continue
		}
		divergeEqAliasSuffix(facts, prefID, suffix)
	}
}

// recordValueStructDivergenceInPartition is the eqPartition equivalent of
// recordValueStructDivergenceInFacts.
func recordValueStructDivergenceInPartition(paths *pathTable, eq *eqPartition, written guardPath) {
	if paths == nil || eq == nil || eq.isEmpty() || written.root == nil || len(written.segs) == 0 {
		return
	}
	prefixes := written.prefixPaths()
	for segLen := 0; segLen < len(written.segs); segLen++ {
		if suffixCrossesPtrOrMap(written, segLen) {
			continue
		}
		prefID := paths.intern(prefixes[segLen])
		suffix := leadingFieldSegs(written.segs[segLen:])
		if len(suffix) == 0 {
			unlinkEqPartition(eq, prefID)
			continue
		}
		eq.divergeSuffix(prefID, suffix)
	}
}

// eqAliasPaths returns target followed by all guardPaths equivalent to target
// directly or via live must-equal prefix aliases in facts (depth <= 3).
func eqAliasPaths(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) []guardPath {
	id := ctx.paths.intern(target)
	ids := expandFactsEqPathsWithPrefixes(ctx.paths, facts, id)
	out := make([]guardPath, 0, len(ids))
	out = append(out, target)
	for _, pid := range ids {
		if pid == id {
			continue
		}
		if gp := ctx.paths.get(pid); gp.root != nil && !containsGuardPath(out, gp) {
			out = append(out, gp)
		}
	}
	return out
}

// unlinkEqAlias removes id from its must-equal equivalence class in facts,
// updating all peers immutably without mutating any shared backing slices.
func unlinkEqAlias(facts map[pathID]ptrFacts, id pathID) {
	if id == 0 || len(facts) == 0 {
		return
	}
	pf, ok := facts[id]
	if !ok || (len(pf.eqAliases) == 0 && len(pf.eqDiverged) == 0) {
		return
	}
	peers := pf.eqAliases
	pf.eqAliases = nil
	pf.eqDiverged = nil
	if pf.isEmpty() {
		delete(facts, id)
	} else {
		facts[id] = pf
	}
	for _, peer := range peers {
		ppf, pok := facts[peer]
		if !pok || (len(ppf.eqAliases) == 0 && len(ppf.eqDiverged) == 0) {
			continue
		}
		ppf.eqAliases = removePathID(ppf.eqAliases, id)
		ppf.eqDiverged = removePeerDiverged(ppf.eqDiverged, id)
		if ppf.isEmpty() {
			delete(facts, peer)
		} else {
			facts[peer] = ppf
		}
	}
}

func deleteFact(facts map[pathID]ptrFacts, id pathID) {
	unlinkEqAlias(facts, id)
	delete(facts, id)
}

func resetFact(facts map[pathID]ptrFacts, id pathID, next ptrFacts) {
	unlinkEqAlias(facts, id)
	if next.isEmpty() {
		delete(facts, id)
	} else {
		facts[id] = next
	}
}

func computeMergedEqPairDiverged(
	all []pathID,
	group []pathID,
	origins map[pathID]pathID,
	preEq eqPartition,
	existingPeers func(pathID) []pathID,
	existingDiv func(pathID, pathID) [][]pathSeg,
) map[eqPair][][]pathSeg {
	inGroup := make(map[pathID]bool, len(group))
	for _, id := range group {
		if id != 0 {
			inGroup[id] = true
		}
	}
	groupPairDiv := func(x, y pathID) [][]pathSeg {
		if origins != nil {
			ox, okX := origins[x]
			oy, okY := origins[y]
			if okX && okY {
				if ox == oy {
					return nil
				}
				return preEq.divergedSuffixes(ox, oy)
			}
		}
		return existingDiv(x, y)
	}
	var out map[eqPair][][]pathSeg
	setPair := func(x, y pathID, suffixes [][]pathSeg) {
		if len(suffixes) == 0 {
			return
		}
		if out == nil {
			out = make(map[eqPair][][]pathSeg)
		}
		out[makeEqPair(x, y)] = suffixes
	}
	for i := 0; i < len(all); i++ {
		x := all[i]
		xPeers := existingPeers(x)
		for j := i + 1; j < len(all); j++ {
			y := all[j]
			if inGroup[x] && inGroup[y] {
				setPair(x, y, groupPairDiv(x, y))
				continue
			}
			if slices.Contains(xPeers, y) {
				setPair(x, y, existingDiv(x, y))
				continue
			}
			// Bridged pair: derive diverged suffixes through shared bridge member(s).
			var bridged [][]pathSeg
			for _, m := range group {
				if m == 0 || m == x || m == y {
					continue
				}
				if !inGroup[x] && inGroup[y] && slices.Contains(xPeers, m) {
					bridged = unionDivergedSuffixes(bridged, unionDivergedSuffixes(existingDiv(x, m), groupPairDiv(m, y)))
				} else if inGroup[x] && !inGroup[y] && slices.Contains(existingPeers(y), m) {
					bridged = unionDivergedSuffixes(bridged, unionDivergedSuffixes(groupPairDiv(x, m), existingDiv(m, y)))
				}
			}
			setPair(x, y, bridged)
		}
	}
	return out
}

// linkEqGroup merges the equivalence classes of all non-zero pathIDs in group.
func linkEqGroup(facts map[pathID]ptrFacts, group []pathID) {
	linkEqGroupWithOrigins(facts, group, nil, eqPartition{})
}

func linkEqGroupWithOrigins(facts map[pathID]ptrFacts, group []pathID, origins map[pathID]pathID, preEq eqPartition) {
	if len(group) < 2 {
		return
	}
	memberSet := make(map[pathID]bool, len(group)*2)
	for _, id := range group {
		if id == 0 {
			continue
		}
		memberSet[id] = true
		for _, peer := range facts[id].eqAliases {
			memberSet[peer] = true
		}
	}
	if len(memberSet) < 2 {
		return
	}
	all := make([]pathID, 0, len(memberSet))
	for id := range memberSet {
		all = append(all, id)
	}
	slices.Sort(all)
	pairDiv := computeMergedEqPairDiverged(
		all, group, origins, preEq,
		func(id pathID) []pathID { return facts[id].eqAliases },
		func(a, b pathID) [][]pathSeg { return lookupPeerDiverged(facts[a].eqDiverged, b) },
	)
	for _, id := range all {
		peers := make([]pathID, 0, len(all)-1)
		var divList []eqPeerDiverged
		for _, other := range all {
			if other == id {
				continue
			}
			peers = append(peers, other)
			if s := pairDiv[makeEqPair(id, other)]; len(s) > 0 {
				divList = append(divList, eqPeerDiverged{peer: other, suffixes: s})
			}
		}
		pf := facts[id]
		pf.eqAliases = peers
		pf.eqDiverged = divList
		facts[id] = pf
	}
}

func mergeEqPartitionIntoFacts(facts map[pathID]ptrFacts, saved eqPartition) {
	if saved.isEmpty() {
		return
	}
	keys := make([]pathID, 0, len(saved.peers))
	for id := range saved.peers {
		keys = append(keys, id)
	}
	slices.Sort(keys)
	seen := make(map[pathID]bool, len(keys))
	for _, id := range keys {
		if seen[id] {
			continue
		}
		group := eqPartitionSorted(saved, id)
		origins := make(map[pathID]pathID, len(group))
		for _, mid := range group {
			seen[mid] = true
			origins[mid] = mid
		}
		// Union saved diverged suffixes with any diverged suffixes already in facts.
		pre := saved.clone()
		for i := 0; i < len(group); i++ {
			for j := i + 1; j < len(group); j++ {
				if fd := lookupPeerDiverged(facts[group[i]].eqDiverged, group[j]); len(fd) > 0 {
					pre.setDiverged(group[i], group[j], unionDivergedSuffixes(pre.divergedSuffixes(group[i], group[j]), fd))
				}
			}
		}
		linkEqGroupWithOrigins(facts, group, origins, pre)
	}
}

func clonePeerDiverged(list []eqPeerDiverged) []eqPeerDiverged {
	if len(list) == 0 {
		return nil
	}
	out := make([]eqPeerDiverged, len(list))
	for i, item := range list {
		out[i] = eqPeerDiverged{
			peer:     item.peer,
			suffixes: slices.Clone(item.suffixes),
		}
	}
	return out
}

func filterEqPartition(eq eqPartition, keep func(pathID) bool) eqPartition {
	if eq.isEmpty() {
		return eqPartition{}
	}
	var out eqPartition
	for id, peers := range eq.peers {
		if !keep(id) {
			continue
		}
		var kept []pathID
		for _, peer := range peers {
			if keep(peer) {
				kept = append(kept, peer)
			}
		}
		if len(kept) == 0 {
			continue
		}
		if out.peers == nil {
			out.peers = make(map[pathID][]pathID)
		}
		out.peers[id] = kept
		for _, peer := range kept {
			if id < peer {
				if div := eq.divergedSuffixes(id, peer); len(div) > 0 {
					out.setDiverged(id, peer, div)
				}
			}
		}
	}
	return out
}

func eqPartitionFromFacts(facts map[pathID]ptrFacts) eqPartition {
	var out eqPartition
	for id, pf := range facts {
		if len(pf.eqAliases) == 0 {
			continue
		}
		if out.peers == nil {
			out.peers = make(map[pathID][]pathID)
		}
		out.peers[id] = slices.Clone(pf.eqAliases)
		for _, div := range pf.eqDiverged {
			if id < div.peer && len(div.suffixes) > 0 {
				out.setDiverged(id, div.peer, div.suffixes)
			}
		}
	}
	return out
}

func intersectEqPartitions(a, b eqPartition) eqPartition {
	if a.isEmpty() || b.isEmpty() {
		return eqPartition{}
	}
	var out eqPartition
	for id, pa := range a.peers {
		if inter := intersectPathIDs(pa, b.peers[id]); len(inter) > 0 {
			if out.peers == nil {
				out.peers = make(map[pathID][]pathID)
			}
			out.peers[id] = inter
			for _, peer := range inter {
				if id < peer {
					if u := unionDivergedSuffixes(a.divergedSuffixes(id, peer), b.divergedSuffixes(id, peer)); len(u) > 0 {
						out.setDiverged(id, peer, u)
					}
				}
			}
		}
	}
	return out
}

func eqPartitionMembers(eq eqPartition, id pathID) []pathID {
	if id == 0 {
		return nil
	}
	peers := eq.peers[id]
	if len(peers) == 0 {
		return []pathID{id}
	}
	out := make([]pathID, 0, len(peers)+1)
	out = append(out, id)
	out = append(out, peers...)
	return out
}

func eqPartitionSorted(eq eqPartition, id pathID) []pathID {
	members := eqPartitionMembers(eq, id)
	slices.Sort(members)
	return members
}

func unlinkEqPartition(eq *eqPartition, id pathID) {
	if eq == nil || id == 0 || eq.isEmpty() {
		return
	}
	peers := eq.peers[id]
	if len(peers) == 0 {
		return
	}
	delete(eq.peers, id)
	for _, peer := range peers {
		if eq.diverged != nil {
			delete(eq.diverged, makeEqPair(id, peer))
		}
		updated := removePathID(eq.peers[peer], id)
		if len(updated) == 0 {
			delete(eq.peers, peer)
		} else {
			eq.peers[peer] = updated
		}
	}
}

func linkEqPartitionGroup(eq *eqPartition, group []pathID) {
	linkEqPartitionGroupWithOrigins(eq, group, nil, eqPartition{})
}

func linkEqPartitionGroupWithOrigins(eq *eqPartition, group []pathID, origins map[pathID]pathID, preEq eqPartition) {
	if len(group) < 2 {
		return
	}
	memberSet := make(map[pathID]bool, len(group)*2)
	for _, id := range group {
		if id == 0 {
			continue
		}
		memberSet[id] = true
		for _, peer := range eq.peers[id] {
			memberSet[peer] = true
		}
	}
	if len(memberSet) < 2 {
		return
	}
	all := make([]pathID, 0, len(memberSet))
	for id := range memberSet {
		all = append(all, id)
	}
	slices.Sort(all)
	pairDiv := computeMergedEqPairDiverged(
		all, group, origins, preEq,
		func(id pathID) []pathID { return eq.peers[id] },
		eq.divergedSuffixes,
	)
	if eq.peers == nil {
		eq.peers = make(map[pathID][]pathID, len(all))
	}
	for _, id := range all {
		peers := make([]pathID, 0, len(all)-1)
		for _, other := range all {
			if other != id {
				peers = append(peers, other)
			}
		}
		eq.peers[id] = peers
	}
	for i := 0; i < len(all); i++ {
		for j := i + 1; j < len(all); j++ {
			eq.setDiverged(all[i], all[j], pairDiv[makeEqPair(all[i], all[j])])
		}
	}
}

func lhsMutatesValueStructPrefix(info *types.Info, lhs ast.Expr, target guardPath) bool {
	if target.root == nil || !isStructType(target.typ) {
		return false
	}
	if lp, st := decomposePath(info, lhs); st == pathOK && lp.hasStrictPrefix(target) {
		return !suffixCrossesPtrOrMap(lp, len(target.segs))
	}
	return false
}

func killEqPartitionForAssignLHS(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	lhs ast.Expr,
	eq *eqPartition,
) {
	if eq == nil || eq.isEmpty() {
		return
	}
	preEq := eq.clone()
	var writeTargets []guardPath
	if lp, st := decomposePath(info, lhs); st == pathOK {
		recordValueStructDivergenceInPartition(paths, eq, lp)
		writeTargets = expandStorageWriteTargets(paths, preEq, lp)
	} else if idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr); isIdx {
		if base, bst := decomposePath(info, idx.X); bst == pathOK {
			recordValueStructDivergenceInPartition(paths, eq, base)
		}
	}
	var containerAliases []guardPath
	var writtenConstKey string
	hasConstKey := false
	if idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr); isIdx {
		if base, st := decomposePath(info, idx.X); st == pathOK {
			containerAliases = expandContainerAliases(paths, preEq, base)
			writtenConstKey, hasConstKey = constantIndexKey(info, idx.Index)
		}
	}
	var toUnlink []pathID
	for id := range eq.peers {
		gp := paths.get(id)
		// Pass rhsNonNil=false so guaranteed non-nil may-alias writes still
		// break must-equal copy-alias links per Policy [R-COPY].
		// Value-struct field mutations are already recorded as per-suffix
		// divergence above without unlinking unaffected sibling fields.
		if lhsInvalidatesPath(info, lhs, gp) ||
			assignLHSMayInvalidateTarget(info, scope, lhs, nil, false, gp) ||
			pathInvalidatedByWriteTargets(gp, writeTargets) ||
			pathInvalidatedByIndexedContainerAliases(gp, containerAliases, writtenConstKey, hasConstKey) {
			toUnlink = append(toUnlink, id)
		}
	}
	for _, id := range toUnlink {
		unlinkEqPartition(eq, id)
	}
}

func pathInvalidatedByWriteTargets(target guardPath, writeTargets []guardPath) bool {
	for _, wt := range writeTargets {
		if target.hasPrefix(wt) || target.usesIndexKeyPrefix(wt) {
			return true
		}
	}
	return false
}

func pathInvalidatedByIndexedContainerAliases(
	target guardPath,
	containers []guardPath,
	writtenConstKey string,
	hasConstKey bool,
) bool {
	for _, c := range containers {
		if !target.hasStrictPrefix(c) {
			continue
		}
		nextSeg := target.segs[len(c.segs)]
		if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
			continue
		}
		if hasConstKey && nextSeg.kind == segIndexConst && nextSeg.indexKey != writtenConstKey {
			continue
		}
		return true
	}
	return false
}

func killEqPartitionForAddrPath(paths *pathTable, addrPath guardPath, eq *eqPartition) {
	if eq == nil || eq.isEmpty() {
		return
	}
	preEq := eq.clone()
	recordValueStructDivergenceInPartition(paths, eq, addrPath)
	targets := expandStorageWriteTargets(paths, preEq, addrPath)
	var toUnlink []pathID
	for id := range eq.peers {
		gp := paths.get(id)
		if pathInvalidatedByWriteTargets(gp, targets) {
			toUnlink = append(toUnlink, id)
		}
	}
	for _, id := range toUnlink {
		unlinkEqPartition(eq, id)
	}
}

func killEqPartitionForStrictSubPaths(paths *pathTable, targetVar *types.Var, eq *eqPartition) {
	if eq == nil || eq.isEmpty() || targetVar == nil {
		return
	}
	bare := bareVarPath(targetVar)
	var toUnlink []pathID
	for id := range eq.peers {
		gp := paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			toUnlink = append(toUnlink, id)
		}
	}
	for _, id := range toUnlink {
		unlinkEqPartition(eq, id)
	}
}

func killEqPartitionForContainerMutation(info *types.Info, paths *pathTable, call *ast.CallExpr, eq *eqPartition) {
	if eq == nil || eq.isEmpty() {
		return
	}
	preEq := eq.clone()
	var toUnlink []pathID
	for id := range eq.peers {
		if mapMutationCallMayInvalidateTargetWithEq(info, paths, preEq, call, paths.get(id)) {
			toUnlink = append(toUnlink, id)
		}
	}
	for _, id := range toUnlink {
		unlinkEqPartition(eq, id)
	}
}

// directCopyEqBinding records one pre-assignment direct copy `dst = src`
// evaluated against pre-state equivalence classes.
type directCopyEqBinding struct {
	idx      int
	dst      guardPath
	dstID    pathID
	srcID    pathID
	srcKey   pathID
	srcClass []pathID
}

func pathInvalidatedByAnyAssignLHS(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs []ast.Expr,
	target guardPath,
) bool {
	for _, l := range lhs {
		if lhsInvalidatesPath(info, l, target) ||
			lhsMutatesValueStructPrefix(info, l, target) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, l, nil, false, target) {
			return true
		}
	}
	return false
}

func dstInvalidatedByOtherAssignLHS(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs []ast.Expr,
	idx int,
	dst guardPath,
) bool {
	for j, l := range lhs {
		if j == idx {
			continue
		}
		if lp, st := decomposePath(info, l); st == pathOK && lp.equal(dst) {
			if j > idx {
				return true
			}
			continue
		}
		if lhsInvalidatesPath(info, l, dst) ||
			lhsMutatesValueStructPrefix(info, l, dst) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, l, nil, false, dst) {
			return true
		}
	}
	return false
}

func collectDirectCopyEqBindings(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhs []ast.Expr,
	preClassOf func(pathID) []pathID,
	depthCheck func(guardPath) bool,
) []directCopyEqBinding {
	if len(lhs) != len(rhs) {
		return nil
	}
	var out []directCopyEqBinding
	for i, l := range lhs {
		if isBlankIdent(unwrapParens(l)) {
			continue
		}
		dst, dstOK := resolveEqCopyPath(info, l)
		if !dstOK {
			continue
		}
		src, srcOK := resolveEqCopyPath(info, rhs[i])
		if !srcOK {
			continue
		}
		if isPtrOrMapType(dst.typ) != isPtrOrMapType(src.typ) ||
			isStructType(dst.typ) != isStructType(src.typ) {
			continue
		}
		if depthCheck != nil && (!depthCheck(src) || !depthCheck(dst)) {
			continue
		}
		if dstInvalidatedByOtherAssignLHS(info, scope, paths, preEq, lhs, i, dst) {
			continue
		}
		srcID := paths.intern(src)
		srcClass := preClassOf(srcID)
		if len(srcClass) == 0 {
			continue
		}
		out = append(out, directCopyEqBinding{
			idx:      i,
			dst:      dst,
			dstID:    paths.intern(dst),
			srcID:    srcID,
			srcKey:   srcClass[0],
			srcClass: srcClass,
		})
	}
	return out
}

func applyDirectCopyEqBindings(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs []ast.Expr,
	bindings []directCopyEqBinding,
	linkGroup func(group []pathID, origins map[pathID]pathID),
) {
	if len(bindings) == 0 {
		return
	}
	// Group surviving pre-state members and new LHS targets by pre-state class key,
	// preserving each member's pre-state origin so per-pair diverged suffixes
	// transfer accurately across chains of struct copies and parallel swaps.
	type eqGroup struct {
		members []pathID
		origins map[pathID]pathID
	}
	groups := make(map[pathID]*eqGroup, len(bindings))
	var order []pathID
	for _, b := range bindings {
		g, ok := groups[b.srcKey]
		if !ok {
			g = &eqGroup{origins: make(map[pathID]pathID, len(b.srcClass)+1)}
			for _, mid := range b.srcClass {
				if gp := paths.get(mid); gp.root != nil && !pathInvalidatedByAnyAssignLHS(info, scope, paths, preEq, lhs, gp) {
					g.members = append(g.members, mid)
					g.origins[mid] = mid
				}
			}
			groups[b.srcKey] = g
			order = append(order, b.srcKey)
		}
		if !slices.Contains(g.members, b.dstID) {
			g.members = append(g.members, b.dstID)
		}
		g.origins[b.dstID] = b.srcID
	}
	for _, key := range order {
		if g := groups[key]; len(g.members) >= 2 {
			linkGroup(g.members, g.origins)
		}
	}
}

func isProvenNonNil(pf ptrFacts) bool {
	return pf.nonNilOrigin != "" ||
		pf.errGuarded ||
		pf.errorsAsGuarded ||
		pf.nilGuarded ||
		pf.inheritedNonNil ||
		pf.dereferenced
}

func joinDepthAndOrigin(a, b ptrFacts) (int, bool) {
	switch {
	case a.originExported && b.originExported:
		return min(a.accumulatedDepth, b.accumulatedDepth), true
	case a.originExported:
		return a.accumulatedDepth, true
	case b.originExported:
		return b.accumulatedDepth, true
	default:
		return min(a.accumulatedDepth, b.accumulatedDepth), false
	}
}

func joinFacts(paths *pathTable, a, b map[pathID]ptrFacts) map[pathID]ptrFacts {
	out := make(map[pathID]ptrFacts)
	aNonNil := func(id pathID) bool { return isProvenNonNil(a[id]) }
	bNonNil := func(id pathID) bool { return isProvenNonNil(b[id]) }
	for id, pa := range a {
		pb := b[id]
		joined := joinPtrFacts(pa, pb)
		joined.boolLink = joinTwoBoolGuardLinks(paths, pa.boolLink, pb.boolLink, aNonNil, bNonNil)
		if !joined.isEmpty() {
			out[id] = joined
		}
	}
	for id, pb := range b {
		if _, seen := a[id]; seen {
			continue
		}
		joined := joinPtrFacts(ptrFacts{}, pb)
		joined.boolLink = joinTwoBoolGuardLinks(paths, nil, pb.boolLink, aNonNil, bNonNil)
		if !joined.isEmpty() {
			out[id] = joined
		}
	}
	return out
}

func joinPtrFacts(a, b ptrFacts) ptrFacts {
	joinedDepth, joinedExported := joinDepthAndOrigin(a, b)
	joinedAllElemsNonNil := a.allElemsNonNil && b.allElemsNonNil
	joinedElemsZeroNil := a.elemsZeroNilEvidence || b.elemsZeroNilEvidence
	joinedZeroElemOverwritten := a.zeroElemOverwritten && b.zeroElemOverwritten
	joinedClosures := unionFuncLits(a.closureLits, b.closureLits)
	joinedAddrs := unionPathIDs(a.addrTargets, b.addrTargets)
	joinedMethodRecvs := unionPathIDs(a.methodRecvPaths, b.methodRecvPaths)
	joinedEqAliases := intersectPathIDs(a.eqAliases, b.eqAliases)
	joinedEqDiverged := joinPeerDiverged(joinedEqAliases, a.eqDiverged, b.eqDiverged)
	aNonNil := isProvenNonNil(a)
	bNonNil := isProvenNonNil(b)
	if aNonNil && bNonNil {
		out := ptrFacts{
			dereferenced:         a.dereferenced && b.dereferenced,
			originExported:       joinedExported,
			accumulatedDepth:     joinedDepth,
			allElemsNonNil:       joinedAllElemsNonNil,
			elemsZeroNilEvidence: joinedElemsZeroNil,
			zeroElemOverwritten:  joinedZeroElemOverwritten,
			closureLits:          joinedClosures,
			addrTargets:          joinedAddrs,
			methodRecvPaths:      joinedMethodRecvs,
			eqAliases:            joinedEqAliases,
			eqDiverged:           joinedEqDiverged,
		}
		switch {
		case a.nonNilOrigin != "" && b.nonNilOrigin != "":
			if a.nonNilOrigin == b.nonNilOrigin {
				out.nonNilOrigin = a.nonNilOrigin
			} else {
				out.nonNilOrigin = "non-nil on all branches"
			}
		case a.errGuarded && b.errGuarded:
			out.errGuarded = true
		case a.errorsAsGuarded && b.errorsAsGuarded:
			out.errorsAsGuarded = true
		case a.inheritedNonNil && b.inheritedNonNil:
			out.inheritedNonNil = true
		case out.dereferenced:
			// Already proven by dereferenced on all paths.
		default:
			out.nilGuarded = true
		}
		return out
	}

	out := ptrFacts{
		originExported:       joinedExported,
		accumulatedDepth:     joinedDepth,
		allElemsNonNil:       joinedAllElemsNonNil,
		elemsZeroNilEvidence: joinedElemsZeroNil,
		zeroElemOverwritten:  joinedZeroElemOverwritten,
		closureLits:          joinedClosures,
		addrTargets:          joinedAddrs,
		methodRecvPaths:      joinedMethodRecvs,
		eqAliases:            joinedEqAliases,
		eqDiverged:           joinedEqDiverged,
	}
	if a.fromErrVar != nil && (b.fromErrVar == a.fromErrVar || bNonNil) {
		out.fromErrVar = a.fromErrVar
	} else if b.fromErrVar != nil && aNonNil {
		out.fromErrVar = b.fromErrVar
	}

	if a.fromAsTypeOk != nil && (b.fromAsTypeOk == a.fromAsTypeOk || bNonNil) {
		out.fromAsTypeOk = a.fromAsTypeOk
	} else if b.fromAsTypeOk != nil && aNonNil {
		out.fromAsTypeOk = b.fromAsTypeOk
	}

	aNoNilEv := aNonNil || !a.localNilEvidence
	bNoNilEv := bNonNil || !b.localNilEvidence
	if a.fromCommaOk != nil && (b.fromCommaOk == a.fromCommaOk || bNoNilEv) {
		out.fromCommaOk = a.fromCommaOk
	} else if b.fromCommaOk != nil && aNoNilEv {
		out.fromCommaOk = b.fromCommaOk
	}

	out.knownNil = !aNonNil && !bNonNil && a.knownNil && b.knownNil
	out.localNilEvidence = (!aNonNil && a.localNilEvidence) || (!bNonNil && b.localNilEvidence)
	return out
}

func seedExportedParamOrigins(ctx *fileGuardCtx, fn *ast.FuncDecl, facts map[pathID]ptrFacts) {
	if fn == nil || fn.Name == nil || !ast.IsExported(fn.Name.Name) || fn.Type == nil || fn.Type.Params == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	for _, field := range fn.Type.Params.List {
		for _, name := range field.Names {
			if name == nil || name.Name == "_" {
				continue
			}
			if v, ok := info.ObjectOf(name).(*types.Var); ok && v.Type() != nil {
				facts[ctx.paths.bareVar(v)] = ptrFacts{originExported: true}
			}
		}
	}
}

func pathOriginExported(ctx *fileGuardCtx, gp guardPath, facts map[pathID]ptrFacts) bool {
	if gp.root == nil {
		return false
	}
	for _, pref := range gp.prefixPaths() {
		if pref.depth > maxTrackedPathDepth {
			break
		}
		if facts[ctx.paths.intern(pref)].originExported {
			return true
		}
	}
	return false
}

// effectivePathDepth computes the accumulated pointer/map hop depth of gp,
// incorporating accumulatedDepth stored on gp's root or any tracked prefix.
func effectivePathDepth(ctx *fileGuardCtx, gp guardPath, facts map[pathID]ptrFacts) int {
	if gp.root == nil {
		return gp.depth
	}
	best := gp.depth
	for _, pref := range gp.prefixPaths() {
		if pref.depth > maxTrackedPathDepth {
			break
		}
		if d := facts[ctx.paths.intern(pref)].accumulatedDepth; d > 0 {
			eff := d + (gp.depth - pref.depth)
			if eff > best {
				best = eff
			}
		}
	}
	return best
}

func buildTrustedTypeSet(extra []string) map[string]bool {
	set := maps.Clone(builtinTrustedTypes)
	for _, t := range extra {
		if trimmed := strings.TrimSpace(t); trimmed != "" {
			set[trimmed] = true
		}
	}
	return set
}

// collectPkgNonNilVars returns package-level pointer and map variables
// initialized with a guaranteed non-nil expression that are never address-taken
// or reassigned to a non-guaranteed-non-nil expression anywhere in pkg.
func collectPkgNonNilVars(pkg *packages.Package) map[*types.Var]string {
	if pkg == nil || pkg.TypesInfo == nil {
		return nil
	}
	info := pkg.TypesInfo
	candidates := make(map[*types.Var]string)

	for _, f := range pkg.Syntax {
		if f == nil {
			continue
		}
		collectPkgVarInitializers(info, f, candidates)
	}
	if len(candidates) == 0 {
		return nil
	}

	for _, f := range pkg.Syntax {
		if f == nil {
			continue
		}
		pruneUnsafePkgVars(info, f, candidates)
	}
	return candidates
}

// collectPkgNilEvidenceVars returns package-level pointer and map variables
// that have package-level local nil-evidence: either an explicit `= nil` (or
// typed `(*T)(nil)`) initializer or an explicit `nil` assignment anywhere in
// pkg (Policy §3). Uninitialized `var p *T` without an explicit nil init or
// nil write is intentionally excluded per Policy §3 (default-trusted unless
// another nil-evidence source applies).
func collectPkgNilEvidenceVars(pkg *packages.Package) map[*types.Var]bool {
	if pkg == nil || pkg.TypesInfo == nil {
		return nil
	}
	info := pkg.TypesInfo
	var nilEv map[*types.Var]bool
	mark := func(v *types.Var) {
		if v == nil || !isPackageScopeVar(v) || !isPtrOrMapType(v.Type()) {
			return
		}
		if nilEv == nil {
			nilEv = make(map[*types.Var]bool)
		}
		nilEv[v] = true
	}

	for _, f := range pkg.Syntax {
		if f == nil {
			continue
		}
		for _, decl := range f.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, spec := range gd.Specs {
				vs, ok := spec.(*ast.ValueSpec)
				if !ok || len(vs.Names) != len(vs.Values) {
					continue
				}
				for i, name := range vs.Names {
					if v, ok := isPtrOrMapVar(info, name); ok && isExplicitNilExpr(info, vs.Values[i]) {
						mark(v)
					}
				}
			}
		}
		ast.Inspect(f, func(n ast.Node) bool {
			assign, ok := n.(*ast.AssignStmt)
			if !ok || assign.Tok != token.ASSIGN || len(assign.Lhs) != len(assign.Rhs) {
				return true
			}
			for i, l := range assign.Lhs {
				if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.ObjectOf(id).(*types.Var); ok && isPackageScopeVar(v) && isPtrOrMapType(v.Type()) {
						if isExplicitNilExpr(info, assign.Rhs[i]) {
							mark(v)
						}
					}
				}
			}
			return true
		})
	}
	return nilEv
}

func seedPkgNilEvidenceVars(ctx *fileGuardCtx, facts map[pathID]ptrFacts) {
	if ctx == nil || len(ctx.pkgNilEvidenceVars) == 0 {
		return
	}
	for v := range ctx.pkgNilEvidenceVars {
		id := ctx.paths.bareVar(v)
		pf := facts[id]
		if !isProvenNonNil(pf) {
			pf.localNilEvidence = true
			facts[id] = pf
		}
	}
}

func collectPkgVarInitializers(info *types.Info, f *ast.File, candidates map[*types.Var]string) {
	for _, decl := range f.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			continue
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok || len(vs.Names) != len(vs.Values) {
				continue
			}
			for i, name := range vs.Names {
				v, ok := isPtrOrMapVar(info, name)
				if !ok {
					continue
				}
				if origin := guaranteedNonNilOrigin(info, vs.Values[i]); origin != "" {
					candidates[v] = origin
				}
			}
		}
	}
}

func pruneUnsafePkgVars(info *types.Info, node ast.Node, candidates map[*types.Var]string) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.CallExpr:
			if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
				pruneUnsafePkgVars(info, x.Fun, candidates)
				pruneUnsafePkgVars(info, x.Args[0], candidates)
				return false
			}
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN && len(x.Lhs) == len(x.Rhs) {
				for i, l := range x.Lhs {
					if id, ok := unwrapParens(l).(*ast.Ident); ok {
						if v, ok := info.ObjectOf(id).(*types.Var); ok {
							if _, tracked := candidates[v]; tracked && guaranteedNonNilOrigin(info, x.Rhs[i]) == "" {
								delete(candidates, v)
							}
						}
					}
				}
				return true
			}
			for _, l := range x.Lhs {
				if id, ok := unwrapParens(l).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						delete(candidates, v)
					}
				}
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(l).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						delete(candidates, v)
					}
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id, ok := unwrapParens(x.X).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						delete(candidates, v)
					}
				}
			}
		case *ast.SelectorExpr:
			if gp, ok := exprImplicitlyTakesAddr(info, x); ok && len(gp.segs) == 0 {
				delete(candidates, gp.root)
			}
		}
		return true
	})
}

func canonPtrTypeName(t types.Type) string {
	if t == nil {
		return ""
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return ""
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return ""
	}
	return "*" + named.Obj().Pkg().Path() + "." + named.Obj().Name()
}

func trustedTypeReason(t types.Type, trusted map[string]bool) string {
	canon := canonPtrTypeName(t)
	if canon != "" && trusted[canon] {
		return "trusted type " + canon
	}
	return ""
}

func trustedPathReason(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) string {
	if len(target.segs) == 0 {
		return ""
	}
	last := target.segs[len(target.segs)-1]
	if last.kind != segField || last.field == nil || last.field.Name() != "URL" {
		return ""
	}
	if canonPtrTypeName(target.typ) != "*net/url.URL" {
		return ""
	}
	base, ok := target.parentPath()
	if !ok || canonPtrTypeName(base.typ) != "*net/http.Request" {
		return ""
	}
	if base.isMapLookup() {
		return ""
	}
	if pathHasLocalNilEvidence(ctx, base, facts) || pathHasLocalNilEvidence(ctx, target, facts) {
		return ""
	}
	return "trusted type (*net/http.Request).URL"
}

func pathHasLocalNilEvidence(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) bool {
	if target.root == nil {
		return false
	}
	pf := facts[ctx.paths.intern(target)]
	if pf.localNilEvidence {
		return true
	}
	if isProvenNonNil(pf) || pf.zeroElemOverwritten {
		return false
	}
	return hasElemsZeroNilPrefix(ctx, target, facts)
}

func hasElemsZeroNilPrefix(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) bool {
	if target.root == nil || len(target.segs) == 0 || len(facts) == 0 {
		return false
	}
	prefixes := target.prefixPaths()
	for segLen := 0; segLen < len(target.segs); segLen++ {
		nextSeg := target.segs[segLen]
		if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
			continue
		}
		valueChain := true
		for k := segLen + 1; k < len(target.segs); k++ {
			if k-1 >= len(target.segTypes) || target.segTypes[k-1] == nil {
				valueChain = false
				break
			}
			switch target.segTypes[k-1].Underlying().(type) {
			case *types.Struct, *types.Array:
			default:
				valueChain = false
			}
			if !valueChain {
				break
			}
		}
		if !valueChain {
			continue
		}
		prefID := ctx.paths.intern(prefixes[segLen])
		if facts[prefID].elemsZeroNilEvidence {
			return true
		}
		for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, prefID) {
			if facts[mid].elemsZeroNilEvidence {
				return true
			}
		}
	}
	return false
}

func isPathGuaranteedSafe(ctx *fileGuardCtx, gp guardPath, facts map[pathID]ptrFacts) bool {
	pf := facts[ctx.paths.intern(gp)]
	if isProvenNonNil(pf) {
		return true
	}
	if !pathHasLocalNilEvidence(ctx, gp, facts) && !gp.isMapLookup() && trustedTypeReason(gp.typ, ctx.trustedTypes) != "" {
		return true
	}
	if trustedPathReason(ctx, gp, facts) != "" {
		return true
	}
	if gp.depth == 0 {
		if _, ok := ctx.pkgNonNilVars[gp.root]; ok {
			return true
		}
	}
	return false
}

func hasUnsafeStrictPointerPrefix(ctx *fileGuardCtx, gp guardPath, facts map[pathID]ptrFacts) bool {
	for _, pref := range gp.strictPointerPrefixes() {
		if !isPathGuaranteedSafe(ctx, pref, facts) {
			return true
		}
	}
	return false
}

const (
	unsupportedUntrackedControlFlow           = "untracked-control-flow"
	unsupportedNonInheritableClosureOnlyDeref = "non-inheritable-closure-only-deref"
	unsupportedUnclassifiedUse                = "unclassified-use"
	unsupportedSyncIIFECallerUse              = "sync-iife-caller-use"
)

func classifyPreGuardIneligibility(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	target guardPath,
	facts map[pathID]ptrFacts,
) string {
	pf := facts[ctx.paths.intern(target)]
	if !pathHasLocalNilEvidence(ctx, target, facts) && !target.isMapLookup() {
		if reason := trustedTypeReason(target.typ, ctx.trustedTypes); reason != "" {
			if !hasOtherQualifyingNilCheckInFunc(ctx, guardStmt, target, facts) {
				return reason
			}
		}
	}
	if !isProvenNonNil(pf) {
		if reason := trustedPathReason(ctx, target, facts); reason != "" {
			if !hasOtherQualifyingNilCheckInFunc(ctx, guardStmt, target, facts) {
				return reason
			}
		}
	}
	if target.depth == 0 {
		if origin, ok := ctx.pkgNonNilVars[target.root]; ok {
			return "non-nil package var initialized with " + origin
		}
	}
	if pf.nonNilOrigin != "" {
		return "non-nil origin: " + pf.nonNilOrigin
	}
	if pf.errGuarded {
		return "pointer from error-checked (T, error) call"
	}
	if pf.errorsAsGuarded {
		return "errors.As/errors.AsType target on true branch"
	}
	if pf.inheritedNonNil {
		return "inherited non-nil from enclosing scope"
	}
	if pf.nilGuarded {
		return "already guarded by dominating nil check"
	}
	if pf.dereferenced {
		return "already dereferenced before guard"
	}
	if !ctx.disableNoLint && ctx.funcSuppressed {
		return "suppressed by nolint"
	}
	return ""
}

type funcQualifyingNilCheck struct {
	block   *cfg.Block
	nodeIdx int
	path    guardPath
}

// hasOtherQualifyingNilCheckInFunc reports whether the innermost enclosing
// function body contains another qualifying nil check on target (or a live
// must-equal alias) — excluding guardStmt itself and nested FuncLit bodies —
// related to guardStmt as a non-invalidated prior (a), post-use (b), or
// disjoint sibling-branch (c) check with no dominating write separating them
// (Policy §3 trusted-types override & §5 [R-CHECK]).
func hasOtherQualifyingNilCheckInFunc(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	target guardPath,
	facts map[pathID]ptrFacts,
) bool {
	if ctx == nil || guardStmt == nil || ctx.funcScope == nil || ctx.funcScope.body == nil {
		return false
	}
	sc := ctx.funcScope.ensureCFG()
	if sc == nil || sc.graph == nil || len(sc.graph.Blocks) == 0 {
		return false
	}
	info := ctx.pkg.TypesInfo
	matchPaths := eqAliasPaths(ctx, target, facts)
	if len(matchPaths) == 0 {
		return false
	}

	switchNilCaseTags := collectSwitchNilCaseTags(info, ctx.funcScope.body)
	var guardBlock *cfg.Block
	guardNodeIdx := -1
	var otherChecks []funcQualifyingNilCheck

	for _, b := range sc.graph.Blocks {
		if b == nil || !b.Live {
			continue
		}
		for idx, node := range b.Nodes {
			if node == nil {
				continue
			}
			if guardBlock == nil && node == guardStmt.Cond {
				guardBlock = b
				guardNodeIdx = idx
				continue
			}
			if expr, ok := node.(ast.Expr); ok && !nodeInsideStmt(node, guardStmt) {
				if tagExpr := switchNilCaseTags[expr]; tagExpr != nil {
					if tp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, tagExpr)); st == pathOK {
						if matched, ok := matchingGuardPath(tp, matchPaths); ok {
							otherChecks = append(otherChecks, funcQualifyingNilCheck{
								block:   b,
								nodeIdx: idx,
								path:    matched,
							})
						}
					}
				}
			}
			for _, matched := range collectQualifyingNilChecksInNode(info, node, guardStmt, matchPaths) {
				otherChecks = append(otherChecks, funcQualifyingNilCheck{
					block:   b,
					nodeIdx: idx,
					path:    matched,
				})
			}
		}
	}
	if guardBlock == nil || len(otherChecks) == 0 {
		return false
	}

	entry := sc.graph.Blocks[0]
	for _, oc := range otherChecks {
		// (b) Post-use check: write-free path from guard fallthrough to oc.
		if len(guardBlock.Succs) >= 2 && guardBlock.Succs[1] != nil && guardBlock.Succs[1].Live {
			if cfgCanReachWriteFree(info, ctx.funcScope, guardBlock.Succs[1], -1, oc.block, oc.nodeIdx, nil, target, oc.path) {
				return true
			}
		}
		// (a) Prior non-invalidated check (excluding loop-carried back-edges
		// reachable only after passing through guardStmt).
		if oc.block == guardBlock {
			if oc.nodeIdx < guardNodeIdx && !cfgBlockRangeHasWrite(info, ctx.funcScope, guardBlock, oc.nodeIdx+1, guardNodeIdx, target, oc.path) {
				return true
			}
		} else if cfgBlockReachableAvoiding(entry, oc.block, guardBlock) {
			if cfgCanReachWriteFree(info, ctx.funcScope, oc.block, oc.nodeIdx, guardBlock, guardNodeIdx, nil, target, oc.path) {
				return true
			}
		}
		// (c) Disjoint sibling-branch check: a live branch split with distinct
		// successors reaching guardStmt and oc write-free.
		for _, split := range sc.graph.Blocks {
			if split == nil || !split.Live || len(split.Succs) < 2 || split == guardBlock || split == oc.block {
				continue
			}
			for i, succA := range split.Succs {
				if succA == nil || !succA.Live {
					continue
				}
				if !cfgCanReachWriteFree(info, ctx.funcScope, succA, -1, guardBlock, guardNodeIdx, oc.block, target, oc.path) {
					continue
				}
				for j, succB := range split.Succs {
					if i == j || succB == nil || !succB.Live || succB == succA {
						continue
					}
					if cfgCanReachWriteFree(info, ctx.funcScope, succB, -1, oc.block, oc.nodeIdx, guardBlock, target, oc.path) {
						return true
					}
				}
			}
		}
	}
	return false
}

func collectSwitchNilCaseTags(info *types.Info, body *ast.BlockStmt) map[ast.Expr]ast.Expr {
	if body == nil {
		return nil
	}
	var out map[ast.Expr]ast.Expr
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.SwitchStmt:
			if x.Tag != nil && x.Body != nil {
				for _, item := range x.Body.List {
					cc, ok := item.(*ast.CaseClause)
					if !ok {
						continue
					}
					for _, cond := range cc.List {
						if isExplicitNilExpr(info, cond) {
							if out == nil {
								out = make(map[ast.Expr]ast.Expr)
							}
							out[cond] = x.Tag
						}
					}
				}
			}
		}
		return true
	})
	return out
}

func nodeInsideStmt(n ast.Node, stmt ast.Stmt) bool {
	if n == nil || stmt == nil || !n.Pos().IsValid() || !stmt.Pos().IsValid() || !stmt.End().IsValid() {
		return false
	}
	return n.Pos() >= stmt.Pos() && n.Pos() < stmt.End()
}

func matchingGuardPath(candidate guardPath, targets []guardPath) (guardPath, bool) {
	for _, t := range targets {
		if candidate.equal(t) {
			return t, true
		}
	}
	return guardPath{}, false
}

func collectQualifyingNilChecksInNode(
	info *types.Info,
	node ast.Node,
	excludeStmt ast.Stmt,
	matchPaths []guardPath,
) []guardPath {
	if node == nil {
		return nil
	}
	var bareExprStmtCall *ast.CallExpr
	if es, ok := node.(*ast.ExprStmt); ok {
		if call, ok := unwrapParens(es.X).(*ast.CallExpr); ok {
			bareExprStmtCall = call
		}
	}
	var out []guardPath
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || nodeInsideStmt(n, excludeStmt) {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.BinaryExpr:
			if x.Op == token.EQL || x.Op == token.NEQ {
				if other := otherSideOfExplicitNil(info, x); other != nil {
					if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, other)); st == pathOK {
						if matched, ok := matchingGuardPath(gp, matchPaths); ok && !containsGuardPath(out, matched) {
							out = append(out, matched)
						}
					}
				}
			}
		case *ast.CallExpr:
			isBareStmt := x == bareExprStmtCall
			if gp, ok := matchTestifyNilCheckTarget(info, x, isBareStmt); ok {
				if matched, ok := matchingGuardPath(gp, matchPaths); ok && !containsGuardPath(out, matched) {
					out = append(out, matched)
				}
			}
		}
		return true
	})
	return out
}

func matchTestifyNilCheckTarget(info *types.Info, call *ast.CallExpr, isBareExprStmt bool) (guardPath, bool) {
	if info == nil || call == nil {
		return guardPath{}, false
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil {
		return guardPath{}, false
	}
	pkgPath := fn.Pkg().Path()
	isRequire := pkgPath == "github.com/stretchr/testify/require" || strings.HasSuffix(pkgPath, "/stretchr/testify/require")
	isAssert := pkgPath == "github.com/stretchr/testify/assert" || strings.HasSuffix(pkgPath, "/stretchr/testify/assert")
	if !isRequire && (!isAssert || isBareExprStmt) {
		return guardPath{}, false
	}
	name := fn.Name()
	if !strings.HasPrefix(name, "NotNil") && !strings.HasPrefix(name, "Nil") {
		return guardPath{}, false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok {
		return guardPath{}, false
	}
	argIdx := 1
	if sig.Recv() != nil {
		argIdx = 0
	}
	if argIdx >= len(call.Args) {
		return guardPath{}, false
	}
	gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, call.Args[argIdx]))
	return gp, st == pathOK
}

func cfgBlockReachableAvoiding(start, dst, avoid *cfg.Block) bool {
	if start == nil || dst == nil || start == avoid {
		return false
	}
	if start == dst {
		return true
	}
	visited := map[*cfg.Block]bool{start: true}
	queue := []*cfg.Block{start}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, succ := range cur.Succs {
			if succ == nil || !succ.Live || succ == avoid || visited[succ] {
				continue
			}
			if succ == dst {
				return true
			}
			visited[succ] = true
			queue = append(queue, succ)
		}
	}
	return false
}

func cfgCanReachWriteFree(
	info *types.Info,
	scope *funcScopeInfo,
	startBlock *cfg.Block,
	startAfterIdx int,
	dstBlock *cfg.Block,
	dstBeforeIdx int,
	avoidBlock *cfg.Block,
	target guardPath,
	chkPath guardPath,
) bool {
	if startBlock == nil || dstBlock == nil || !startBlock.Live || startBlock == avoidBlock {
		return false
	}
	rangeStart := startAfterIdx + 1
	if startAfterIdx < 0 {
		rangeStart = -1
	}
	if startBlock == dstBlock && startAfterIdx < dstBeforeIdx {
		if !cfgBlockRangeHasWrite(info, scope, startBlock, rangeStart, dstBeforeIdx, target, chkPath) {
			return true
		}
	}
	if cfgBlockRangeHasWrite(info, scope, startBlock, rangeStart, len(startBlock.Nodes), target, chkPath) {
		return false
	}
	visited := make(map[*cfg.Block]bool)
	queue := make([]*cfg.Block, 0, len(startBlock.Succs))
	for _, succ := range startBlock.Succs {
		if succ == nil || !succ.Live || succ == avoidBlock || visited[succ] {
			continue
		}
		visited[succ] = true
		queue = append(queue, succ)
	}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		if cur == dstBlock {
			if !cfgBlockRangeHasWrite(info, scope, cur, -1, dstBeforeIdx, target, chkPath) {
				return true
			}
		}
		if cfgBlockRangeHasWrite(info, scope, cur, -1, len(cur.Nodes), target, chkPath) {
			continue
		}
		for _, succ := range cur.Succs {
			if succ == nil || !succ.Live || succ == avoidBlock || visited[succ] {
				continue
			}
			visited[succ] = true
			queue = append(queue, succ)
		}
	}
	return false
}

// cfgBlockRangeHasWrite reports whether executing b from startIdx (or block
// entry when startIdx < 0) up to endIdx (exclusive) performs an invalidating
// write to target or chkPath.
func cfgBlockRangeHasWrite(
	info *types.Info,
	scope *funcScopeInfo,
	b *cfg.Block,
	startIdx int,
	endIdx int,
	target guardPath,
	chkPath guardPath,
) bool {
	if b == nil {
		return false
	}
	checkBoth := !chkPath.equal(target)
	if startIdx < 0 {
		if b.Kind == cfg.KindRangeLoop {
			if rs, ok := b.Stmt.(*ast.RangeStmt); ok {
				for _, l := range []ast.Expr{rs.Key, rs.Value} {
					if l == nil {
						continue
					}
					if lhsInvalidatesPath(info, l, target) || (checkBoth && lhsInvalidatesPath(info, l, chkPath)) {
						return true
					}
				}
			}
		}
		startIdx = 0
	}
	if endIdx > len(b.Nodes) {
		endIdx = len(b.Nodes)
	}
	for i := startIdx; i < endIdx; i++ {
		if cfgNodeWritesPath(info, scope, b.Nodes[i], target) {
			return true
		}
		if checkBoth && cfgNodeWritesPath(info, scope, b.Nodes[i], chkPath) {
			return true
		}
	}
	return false
}

func cfgNodeWritesPath(info *types.Info, scope *funcScopeInfo, node ast.Node, target guardPath) bool {
	if node == nil {
		return false
	}
	written := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || written {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if lhsInvalidatesPath(info, lhs, target) ||
					assignLHSMayInvalidateTarget(info, scope, lhs, nil, false, target) {
					written = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if lhsInvalidatesPath(info, x.X, target) ||
				assignLHSMayInvalidateTarget(info, scope, x.X, nil, false, target) {
				written = true
				return false
			}
		case *ast.CallExpr:
			if mapMutationCallMayInvalidateTarget(info, x, target) {
				written = true
				return false
			}
			if targetVar := matchErrorsAsTarget(info, x); targetVar != nil {
				if target.root == targetVar || target.usesIndexVar(targetVar) {
					written = true
					return false
				}
			}
			if gp, ok := exprImplicitlyTakesAddr(info, x.Fun); ok {
				if target.hasPrefix(gp) || target.usesIndexKeyPrefix(gp) {
					written = true
					return false
				}
			}
			for _, arg := range x.Args {
				if isErrorsAsTargetAddr(info, x, arg) {
					continue
				}
				if u, ok := unwrapParens(arg).(*ast.UnaryExpr); ok && u.Op == token.AND {
					if gp, st := decomposePath(info, u.X); st == pathOK {
						if target.hasPrefix(gp) || target.usesIndexKeyPrefix(gp) {
							written = true
							return false
						}
					}
				}
			}
		}
		return true
	})
	return written
}

func classifyPostGuardIneligibility(
	ctx *fileGuardCtx,
	target guardPath,
	initialAliases []guardPath,
	facts map[pathID]ptrFacts,
	trailing []ast.Stmt,
	postRes postUseResult,
	hasDirect bool,
	hasClosure bool,
) string {
	info := ctx.pkg.TypesInfo
	if !hasDirect && hasClosure && len(postRes.postUses) == 0 && !postRes.sawInheritableClosureUse {
		if postRes.sawUntrackedControlFlow {
			return unsupportedUntrackedControlFlow
		}
		if reason := postGuardDominatedReason(info, trailing, initialAliases); reason != "" {
			return reason
		}
		if postRes.sawGuardedUse {
			return "subsequent dereference independently nil-guarded"
		}
		if postRes.sawReassignedBeforeUse {
			return "reassigned before dereference"
		}
		if postRes.sawUnguardedSiblingUse {
			return "non-dominating branch guard: sibling path reaches use unguarded"
		}
		if stmtListHasNonPanickingUseAliases(info, trailing, initialAliases) {
			return "only used in non-panicking operation"
		}
		return unsupportedNonInheritableClosureOnlyDeref
	}
	if len(postRes.postUses) > 0 || !postRes.sawUntrackedControlFlow {
		if masked := firstMaskingOuterPrefix(ctx, target, facts, postRes.postUses); masked != "" {
			return "outer pointer prefix " + masked + " is unguarded"
		}
	}
	if !ctx.disableNoLint && isGuardSuppressedByNoLint(ctx, postRes.postUses) {
		return "suppressed by nolint"
	}
	return postGuardIneligibleReason(info, trailing, initialAliases, postRes)
}

// firstMaskingOuterPrefix reports an unguarded outer pointer prefix masking
// target (or every post-guard use via a must-equal copy alias) only when ZERO
// unmasked, non-suppressed post-guard uses remain after accounting for
// intervening prefix dereferences and guards.
func firstMaskingOuterPrefix(
	ctx *fileGuardCtx,
	target guardPath,
	facts map[pathID]ptrFacts,
	postUses []guardUseLoc,
) string {
	prefixes := target.strictPointerPrefixes()
	firstUnsafe := ""
	for _, pref := range prefixes {
		if !isPathGuaranteedSafe(ctx, pref, facts) {
			firstUnsafe = pref.display
			break
		}
	}
	if firstUnsafe == "" {
		// Even when target itself has no unsafe prefixes (for example, bare
		// local `u` linked via must-equal copy alias to `r.cfg`), check if
		// every non-suppressed post-use is masked by an unguarded outer prefix.
		if len(postUses) == 0 {
			return ""
		}
		aliasMaskedBy := ""
		for _, u := range postUses {
			if !ctx.disableNoLint && (u.funcSuppressed || (ctx.noLint != nil && ctx.noLint.hasLine(u.pos))) {
				continue
			}
			if !u.masked {
				return ""
			}
			if aliasMaskedBy == "" {
				aliasMaskedBy = u.maskedBy
			}
		}
		return aliasMaskedBy
	}
	for _, u := range postUses {
		if u.masked {
			continue
		}
		if !ctx.disableNoLint && (u.funcSuppressed || (ctx.noLint != nil && ctx.noLint.hasLine(u.pos))) {
			continue
		}
		return ""
	}
	return firstUnsafe
}

func isGuardSuppressedByNoLint(ctx *fileGuardCtx, postUses []guardUseLoc) bool {
	if ctx.funcSuppressed {
		return true
	}
	if len(postUses) == 0 {
		return false
	}
	for _, u := range postUses {
		if !u.funcSuppressed && (ctx.noLint == nil || !ctx.noLint.hasLine(u.pos)) {
			return false
		}
	}
	return true
}

func postGuardIneligibleReason(info *types.Info, trailing []ast.Stmt, initialAliases []guardPath, postRes postUseResult) string {
	if len(postRes.postUses) > 0 {
		return ""
	}
	if postRes.sawUntrackedControlFlow {
		return unsupportedUntrackedControlFlow
	}
	if reason := postGuardDominatedReason(info, trailing, initialAliases); reason != "" {
		return reason
	}
	if postRes.sawGuardedUse {
		return "subsequent dereference independently nil-guarded"
	}
	if postRes.sawReassignedBeforeUse {
		return "reassigned before dereference"
	}
	if postRes.sawUnguardedSiblingUse {
		return "non-dominating branch guard: sibling path reaches use unguarded"
	}
	return unsupportedUnclassifiedUse
}

func stmtHasGotoOrLabel(stmt ast.Stmt) bool {
	found := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.LabeledStmt:
			found = true
			return false
		case *ast.BranchStmt:
			if x.Tok == token.GOTO {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func postGuardDominatedReason(info *types.Info, trailing []ast.Stmt, initialAliases []guardPath) string {
	aliases := slices.Clone(initialAliases)
	var lastReassignReason string
	sawGuard := false
	for _, stmt := range trailing {
		if stmtHasGotoOrLabel(stmt) {
			return ""
		}
		if allPathsGuardedByStmt(info, stmt, aliases) {
			return "redundant before subsequent nil check"
		}
		if reason, allReassigned := stmtReassignsAllPaths(info, stmt, aliases); allReassigned {
			return reason
		}
		if stmtHasUseAliases(info, stmt, aliases, nil) || stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{stmt}, aliases) {
			return ""
		}
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			var derived []guardPath
			if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs) {
				derived = deriveCopyAliasesForAssign(info, s.Lhs, s.Rhs, aliases)
			}
			aliases = filterUnreassignedPaths(info, s.Lhs, s.Rhs, s.Tok, aliases, &lastReassignReason)
			aliases = appendUniquePaths(aliases, derived)
		case *ast.DeclStmt:
			aliases = addDeclCopyAliases(info, s, aliases)
		case *ast.IncDecStmt:
			aliases = filterUnreassignedPaths(info, []ast.Expr{s.X}, nil, token.INC, aliases, &lastReassignReason)
		case *ast.IfStmt:
			before := len(aliases)
			aliases = filterUnguardedPaths(info, s, aliases)
			if len(aliases) < before {
				sawGuard = true
			}
		}
		if len(aliases) == 0 {
			if lastReassignReason != "" {
				return lastReassignReason
			}
			if sawGuard {
				return "redundant before subsequent nil check"
			}
			break
		}
	}
	return ""
}

func containsGuardPath(paths []guardPath, target guardPath) bool {
	for _, p := range paths {
		if p.equal(target) {
			return true
		}
	}
	return false
}

func appendUniquePaths(base, extra []guardPath) []guardPath {
	for _, p := range extra {
		if !containsGuardPath(base, p) {
			base = append(base, p)
		}
	}
	return base
}

func allPathsGuardedByStmt(info *types.Info, stmt ast.Stmt, paths []guardPath) bool {
	if len(paths) == 0 {
		return false
	}
	for _, p := range paths {
		if !isDominatingEarlyNilGuard(info, stmt, p) {
			return false
		}
	}
	return true
}

func stmtReassignsAllPaths(info *types.Info, stmt ast.Stmt, paths []guardPath) (string, bool) {
	if len(paths) == 0 {
		return "", false
	}
	var origin string
	for _, p := range paths {
		orig, reassigned := stmtReassignsPath(info, stmt, p)
		if !reassigned {
			return "", false
		}
		if orig != "" && origin == "" {
			origin = orig
		}
	}
	if origin != "" {
		return "reassigned to " + origin + " before dereference", true
	}
	return "reassigned before dereference", true
}

func filterUnreassignedPaths(
	info *types.Info,
	lhs, rhs []ast.Expr,
	tok token.Token,
	paths []guardPath,
	lastReason *string,
) []guardPath {
	isDirect := (tok == token.ASSIGN || tok == token.DEFINE) && len(lhs) == len(rhs)
	out := make([]guardPath, 0, len(paths))
	for _, p := range paths {
		reassigned := false
		var origin string
		for i, l := range lhs {
			if lhsInvalidatesPath(info, l, p) {
				reassigned = true
				if isDirect && exprMatchesPath(info, l, p) {
					origin = guaranteedNonNilOrigin(info, rhs[i])
				}
				break
			}
		}
		if reassigned {
			if origin != "" {
				*lastReason = "reassigned to " + origin + " before dereference"
			} else {
				*lastReason = "reassigned before dereference"
			}
			continue
		}
		out = append(out, p)
	}
	return out
}

func filterUnguardedPaths(info *types.Info, stmt *ast.IfStmt, paths []guardPath) []guardPath {
	out := make([]guardPath, 0, len(paths))
	for _, p := range paths {
		if isDominatingEarlyNilGuard(info, stmt, p) {
			continue
		}
		out = append(out, p)
	}
	return out
}

// deriveCopyAliasesForAssign finds direct or prefix-rebased copy paths (such as
// `u := req.User`, `r := req`, `cfg := *in`, `p := &cfg`) created by a direct
// assignment from any path in active.
func deriveCopyAliasesForAssign(info *types.Info, lhs, rhs []ast.Expr, active []guardPath) []guardPath {
	var added []guardPath
	for i, l := range lhs {
		if isBlankIdent(unwrapParens(l)) {
			continue
		}
		r := unwrapTransparentPtrConv(info, rhs[i])
		for _, ap := range active {
			if exprMatchesPath(info, r, ap) {
				if dst, st := resolveGuardPath(info, l); st == pathOK && !containsGuardPath(active, dst) && !containsGuardPath(added, dst) {
					added = append(added, dst)
				}
				continue
			}
			if srcBase, hasSrc := copySourceBasePath(info, r); hasSrc && ap.hasStrictPrefix(srcBase) {
				if dstBase, hasDst := structAssignTargetPath(info, l); hasDst {
					if rebased, ok := dstBase.appendSuffix(ap, len(srcBase.segs)); ok && isPtrOrMapType(rebased.typ) {
						if !containsGuardPath(active, rebased) && !containsGuardPath(added, rebased) {
							added = append(added, rebased)
						}
					}
				}
			}
		}
	}
	return added
}

func addDeclCopyAliases(info *types.Info, decl *ast.DeclStmt, active []guardPath) []guardPath {
	gd, ok := decl.Decl.(*ast.GenDecl)
	if !ok || gd.Tok != token.VAR {
		return active
	}
	for _, spec := range gd.Specs {
		vs, ok := spec.(*ast.ValueSpec)
		if !ok || len(vs.Names) != len(vs.Values) {
			continue
		}
		lhs := make([]ast.Expr, len(vs.Names))
		for i, name := range vs.Names {
			lhs[i] = name
		}
		active = appendUniquePaths(active, deriveCopyAliasesForAssign(info, lhs, vs.Values, active))
	}
	return active
}

func isDominatingEarlyNilGuard(info *types.Info, stmt ast.Stmt, target guardPath) bool {
	ifStmt, ok := stmt.(*ast.IfStmt)
	if !ok || ifStmt.Init != nil || ifStmt.Else != nil {
		return false
	}
	return blockExitsEarlyWithoutGoto(info, ifStmt.Body) &&
		condImpliesPathNilState(info, ifStmt.Cond, target, false, true) &&
		!nodeHasUnprotectedUse(info, ifStmt.Cond, target)
}

// stmtReassignsPath reports whether stmt unconditionally reassigns target (or
// any prefix / index variable of target) without first dereferencing/writing
// target in RHS or non-target LHS expressions.
func stmtReassignsPath(info *types.Info, stmt ast.Stmt, target guardPath) (origin string, reassigned bool) {
	if inc, ok := stmt.(*ast.IncDecStmt); ok {
		if lhsInvalidatesPath(info, inc.X, target) {
			return "", true
		}
		return "", false
	}
	assign, ok := stmt.(*ast.AssignStmt)
	if !ok {
		return "", false
	}
	for _, rhs := range assign.Rhs {
		if nodeHasUnprotectedUse(info, rhs, target) {
			return "", false
		}
	}
	for _, lhs := range assign.Lhs {
		if target.isMap {
			if idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr); isIdx && exprMatchesPath(info, idx.X, target) {
				return "", false
			}
		}
		if _, isID := unwrapParens(lhs).(*ast.Ident); !isID && !exprMatchesPath(info, lhs, target) {
			if nodeHasUnprotectedUse(info, lhs, target) {
				return "", false
			}
		}
	}
	isDirectAssign := assign.Tok == token.ASSIGN || assign.Tok == token.DEFINE
	for i, lhs := range assign.Lhs {
		if lhsInvalidatesPath(info, lhs, target) {
			if isDirectAssign && exprMatchesPath(info, lhs, target) && len(assign.Lhs) == len(assign.Rhs) {
				return guaranteedNonNilOrigin(info, assign.Rhs[i]), true
			}
			return "", true
		}
	}
	return "", false
}

func lhsInvalidatesPath(info *types.Info, lhs ast.Expr, target guardPath) bool {
	if exprMatchesPath(info, lhs, target) {
		return true
	}
	switch ul := unwrapParens(lhs).(type) {
	case *ast.Ident:
		if ul.Name != "_" {
			if v, ok := info.ObjectOf(ul).(*types.Var); ok {
				if v == target.root || target.usesIndexVar(v) {
					return true
				}
			}
		}
	case *ast.SelectorExpr:
		if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
			if fld, ok := sel.Obj().(*types.Var); ok && target.usesIndexField(fld) {
				if lp, st := decomposePath(info, ul); st == pathOK && isDirectValueStructPrefix(lp, len(lp.segs)) {
					if target.usesIndexVar(lp.root) {
						return true
					}
					for _, seg := range target.segs {
						if seg.kind == segIndexPath && seg.indexVar != nil && slices.Contains(seg.indexFields, fld) {
							if _, isStruct := seg.indexVar.Type().Underlying().(*types.Struct); !isStruct {
								return true
							}
						}
					}
					return false
				}
				return true
			}
		}
	}
	if lp, st := decomposePath(info, lhs); st == pathOK && target.hasPrefix(lp) {
		return true
	}
	return false
}

type aliasStopReason uint8

const (
	aliasNotStopped aliasStopReason = iota
	aliasStoppedByUse
	aliasStoppedByGuard
	aliasStoppedByReassign
	aliasStoppedByExit
	aliasStoppedByUnguardedSibling
)

type trackedAlias struct {
	path          guardPath
	prefixes      []guardPath
	prefixSafe    []bool
	invalidated   bool
	stopped       bool
	stopReason    aliasStopReason
	reassignedRaw bool
}

func (a trackedAlias) clone() trackedAlias {
	a.prefixSafe = slices.Clone(a.prefixSafe)
	return a
}

func (a trackedAlias) isLiveStoppedForJoin() bool {
	return a.stopped &&
		a.stopReason != aliasStoppedByExit &&
		a.stopReason != aliasStoppedByUnguardedSibling
}

type postFlowState struct {
	aliases        []trackedAlias
	closures       map[pathID][]*ast.FuncLit
	addrAliases    map[pathID][]pathID
	nonNilPaths    map[pathID]bool
	indepNonNil    map[pathID]bool
	knownNilPaths  map[pathID]bool
	allElemsNonNil map[pathID]bool
	boolNilLinks   map[*types.Var]*boolGuardLink
	errLinks       map[pathID]*types.Var
	eqAliases      eqPartition
}

func (s *postFlowState) clone() *postFlowState {
	out := &postFlowState{
		aliases:        make([]trackedAlias, len(s.aliases)),
		closures:       maps.Clone(s.closures),
		addrAliases:    maps.Clone(s.addrAliases),
		nonNilPaths:    maps.Clone(s.nonNilPaths),
		indepNonNil:    maps.Clone(s.indepNonNil),
		knownNilPaths:  maps.Clone(s.knownNilPaths),
		allElemsNonNil: maps.Clone(s.allElemsNonNil),
		boolNilLinks:   maps.Clone(s.boolNilLinks),
		errLinks:       maps.Clone(s.errLinks),
		eqAliases:      s.eqAliases.clone(),
	}
	if out.nonNilPaths == nil {
		out.nonNilPaths = make(map[pathID]bool)
	}
	if out.indepNonNil == nil {
		out.indepNonNil = make(map[pathID]bool)
	}
	if out.knownNilPaths == nil {
		out.knownNilPaths = make(map[pathID]bool)
	}
	if out.allElemsNonNil == nil {
		out.allElemsNonNil = make(map[pathID]bool)
	}
	for i, a := range s.aliases {
		out.aliases[i] = a.clone()
	}
	return out
}

func (s *postFlowState) allStopped() bool {
	for _, a := range s.aliases {
		if !a.stopped {
			return false
		}
	}
	return true
}

func (s *postFlowState) markAllStopped() {
	for i := range s.aliases {
		if !s.aliases[i].stopped {
			s.aliases[i].stopped = true
			s.aliases[i].stopReason = aliasStoppedByExit
		}
	}
}

func (s *postFlowState) findAlias(p guardPath) int {
	for i, a := range s.aliases {
		if a.path.equal(p) {
			return i
		}
	}
	return -1
}

func intersectNonNilPaths(a, b map[pathID]bool) map[pathID]bool {
	out := make(map[pathID]bool)
	if len(a) == 0 || len(b) == 0 {
		return out
	}
	for id := range a {
		if b[id] {
			out[id] = true
		}
	}
	return out
}

func joinErrLinks(a, b map[pathID]*types.Var, aNonNil, bNonNil map[pathID]bool) map[pathID]*types.Var {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	var out map[pathID]*types.Var
	for id, ev := range a {
		if ev != nil && (b[id] == ev || bNonNil[id]) {
			if out == nil {
				out = make(map[pathID]*types.Var)
			}
			out[id] = ev
		}
	}
	for id, ev := range b {
		if ev != nil && a[id] == nil && aNonNil[id] {
			if out == nil {
				out = make(map[pathID]*types.Var)
			}
			out[id] = ev
		}
	}
	return out
}

func joinAliasStopReasons(a, b aliasStopReason) aliasStopReason {
	if a == b {
		return a
	}
	if a == aliasStoppedByGuard || b == aliasStoppedByGuard {
		return aliasStoppedByGuard
	}
	if a == aliasStoppedByReassign || b == aliasStoppedByReassign {
		return aliasStoppedByReassign
	}
	if a == aliasStoppedByUnguardedSibling || b == aliasStoppedByUnguardedSibling {
		return aliasStoppedByUnguardedSibling
	}
	if a == aliasStoppedByUse || b == aliasStoppedByUse {
		return aliasStoppedByUse
	}
	return aliasStoppedByExit
}

func joinPostFlowState(paths *pathTable, a, b *postFlowState) *postFlowState {
	out := &postFlowState{
		closures:       make(map[pathID][]*ast.FuncLit, len(a.closures)+len(b.closures)),
		addrAliases:    make(map[pathID][]pathID, len(a.addrAliases)+len(b.addrAliases)),
		nonNilPaths:    intersectNonNilPaths(a.nonNilPaths, b.nonNilPaths),
		indepNonNil:    intersectNonNilPaths(a.indepNonNil, b.indepNonNil),
		knownNilPaths:  intersectNonNilPaths(a.knownNilPaths, b.knownNilPaths),
		allElemsNonNil: intersectNonNilPaths(a.allElemsNonNil, b.allElemsNonNil),
		boolNilLinks:   joinBoolNilLinkMaps(paths, a.boolNilLinks, b.boolNilLinks, a.nonNilPaths, b.nonNilPaths),
		errLinks:       joinErrLinks(a.errLinks, b.errLinks, a.nonNilPaths, b.nonNilPaths),
		eqAliases:      intersectEqPartitions(a.eqAliases, b.eqAliases),
	}
	for id, lits := range a.closures {
		if u := unionFuncLits(lits, b.closures[id]); len(u) > 0 {
			out.closures[id] = u
		}
	}
	for id, lits := range b.closures {
		if _, seen := a.closures[id]; !seen && len(lits) > 0 {
			out.closures[id] = slices.Clone(lits)
		}
	}
	for id, tgts := range a.addrAliases {
		if u := unionPathIDs(tgts, b.addrAliases[id]); len(u) > 0 {
			out.addrAliases[id] = u
		}
	}
	for id, tgts := range b.addrAliases {
		if _, seen := a.addrAliases[id]; !seen && len(tgts) > 0 {
			out.addrAliases[id] = slices.Clone(tgts)
		}
	}

	for _, aa := range a.aliases {
		idx := b.findAlias(aa.path)
		if idx < 0 {
			continue
		}
		ba := b.aliases[idx]
		joined := aa.clone()
		switch {
		case aa.stopped && ba.stopped:
			joined.stopped = true
			joined.stopReason = joinAliasStopReasons(aa.stopReason, ba.stopReason)
			joined.reassignedRaw = aa.reassignedRaw || ba.reassignedRaw
			joined.invalidated = aa.invalidated || ba.invalidated
		case aa.stopped:
			joined = ba.clone()
			if aa.reassignedRaw {
				joined.invalidated = true
			}
		case ba.stopped:
			joined = aa.clone()
			if ba.reassignedRaw {
				joined.invalidated = true
			}
		default:
			joined.stopped = false
			joined.stopReason = aliasNotStopped
			joined.invalidated = aa.invalidated || ba.invalidated
			for i := range joined.prefixSafe {
				if i < len(ba.prefixSafe) {
					joined.prefixSafe[i] = joined.prefixSafe[i] && ba.prefixSafe[i]
				}
			}
		}
		out.aliases = append(out.aliases, joined)
	}
	return out
}

func joinPostFlowStates(paths *pathTable, states []*postFlowState) *postFlowState {
	merged := states[0].clone()
	for _, next := range states[1:] {
		merged = joinPostFlowState(paths, merged, next)
	}
	return merged
}

func (sim *loopBackEdgeSim) computeNestedLoopHead(loop ast.Node, d *loopDirtyState, includeRangeMapEntry bool) loopHeadState {
	probe := sim.base.clone()
	probe.nonNilPaths = maps.Clone(d.nonNilPaths)
	probe.indepNonNil = maps.Clone(d.indepNonNil)
	probe.knownNilPaths = maps.Clone(d.knownNilPaths)
	probe.allElemsNonNil = maps.Clone(d.allElemsNonNil)
	probe.boolNilLinks = maps.Clone(d.boolNilLinks)
	probe.errLinks = maps.Clone(d.errLinks)
	probe.eqAliases = d.eqAliases.clone()
	return sim.c.computeLoopHeadState(loop, probe, includeRangeMapEntry)
}

func (sim *loopBackEdgeSim) walkNestedForStmt(s *ast.ForStmt, stmtLabel string, d *loopDirtyState) bool {
	if s.Init != nil && sim.walkStmt(s.Init, d) {
		return true
	}
	info := sim.c.ctx.pkg.TypesInfo
	if s.Cond != nil {
		if val, isConst := boolConstValue(info, s.Cond); isConst && !val {
			_, condFalse := sim.evalLoopCondDirty(s.Cond, d)
			*d = *condFalse
			return false
		}
	}

	innerHead := sim.computeNestedLoopHead(s, d, false)
	innerBreakCol := &loopDirtyBreakCollector{}
	innerSim := &loopBackEdgeSim{
		c:          sim.c,
		parent:     sim,
		base:       sim.base,
		loopLabel:  stmtLabel,
		post:       s.Post,
		backEdge:   newLoopDirtyState(sim.base, loopHeadState{}),
		breakEdge:  newLoopDirtyState(sim.base, loopHeadState{}),
		breakStack: append(slices.Clone(sim.breakStack), loopBreakTarget{label: stmtLabel, collector: innerBreakCol}),
	}
	entry := d.clone()
	entry.nonNilPaths = maps.Clone(innerHead.nonNilPaths)
	entry.indepNonNil = maps.Clone(innerHead.indepNonNil)
	entry.knownNilPaths = maps.Clone(innerHead.knownNilPaths)
	entry.allElemsNonNil = maps.Clone(innerHead.allElemsNonNil)
	entry.boolNilLinks = maps.Clone(innerHead.boolNilLinks)
	entry.errLinks = maps.Clone(innerHead.errLinks)
	entry.eqAliases = innerHead.eqAliases.clone()

	const maxNestedLoopDirtyPasses = 4
	passInput := entry.clone()
	for pass := 0; pass < maxNestedLoopDirtyPasses; pass++ {
		cur := passInput.clone()
		if s.Cond != nil {
			cur, _ = innerSim.evalLoopCondDirty(s.Cond, cur)
		}
		exited := false
		if s.Body != nil {
			exited = innerSim.walkStmtList(s.Body.List, cur)
		}
		if !exited {
			if s.Post != nil {
				innerSim.walkStmt(s.Post, cur)
			}
			innerSim.backEdge.mergeDirtyOr(cur)
		}
		if !passInput.mergeDirtyOrChanged(innerSim.backEdge) {
			break
		}
	}

	alwaysEnters := s.Cond == nil
	if !alwaysEnters {
		if val, isConst := boolConstValue(info, s.Cond); isConst && val {
			alwaysEnters = true
		}
	}
	if alwaysEnters {
		if len(innerBreakCol.states) == 0 {
			return true
		}
		merged := innerBreakCol.states[0].clone()
		for _, bs := range innerBreakCol.states[1:] {
			merged.mergeOr(sim.c.ctx.paths, bs)
		}
		*d = *merged
		return false
	}

	// Conditioned loop: join 0-iteration cond-false exit, back-edge cond-false exit, and explicit breaks.
	var exits []*loopDirtyState
	_, zeroExit := innerSim.evalLoopCondDirty(s.Cond, d)
	exits = append(exits, zeroExit)

	backExit := innerSim.backEdge.clone()
	backExit.nonNilPaths = maps.Clone(innerHead.nonNilPaths)
	backExit.indepNonNil = maps.Clone(innerHead.indepNonNil)
	backExit.knownNilPaths = maps.Clone(innerHead.knownNilPaths)
	backExit.allElemsNonNil = maps.Clone(innerHead.allElemsNonNil)
	backExit.boolNilLinks = maps.Clone(innerHead.boolNilLinks)
	backExit.errLinks = maps.Clone(innerHead.errLinks)
	backExit.eqAliases = innerHead.eqAliases.clone()
	_, backExit = innerSim.evalLoopCondDirty(s.Cond, backExit)
	exits = append(exits, backExit)
	exits = append(exits, innerBreakCol.states...)

	merged := exits[0]
	for _, next := range exits[1:] {
		merged.mergeOr(sim.c.ctx.paths, next)
	}
	*d = *merged
	return false
}

func (sim *loopBackEdgeSim) walkNestedRangeStmt(s *ast.RangeStmt, stmtLabel string, d *loopDirtyState) bool {
	if !isUnevaluatedRangeExpr(sim.c.ctx.pkg.TypesInfo, s) {
		sim.applyNodeDirty(s.X, d)
	}
	postHead := sim.computeNestedLoopHead(s, d, false)
	bodyHead := sim.computeNestedLoopHead(s, d, true)
	innerBreakCol := &loopDirtyBreakCollector{}
	innerSim := &loopBackEdgeSim{
		c:          sim.c,
		parent:     sim,
		base:       sim.base,
		loopLabel:  stmtLabel,
		backEdge:   newLoopDirtyState(sim.base, loopHeadState{}),
		breakEdge:  newLoopDirtyState(sim.base, loopHeadState{}),
		breakStack: append(slices.Clone(sim.breakStack), loopBreakTarget{label: stmtLabel, collector: innerBreakCol}),
	}
	entry := d.clone()
	entry.nonNilPaths = maps.Clone(bodyHead.nonNilPaths)
	entry.indepNonNil = maps.Clone(bodyHead.indepNonNil)
	entry.knownNilPaths = maps.Clone(bodyHead.knownNilPaths)
	entry.allElemsNonNil = maps.Clone(bodyHead.allElemsNonNil)
	entry.boolNilLinks = maps.Clone(bodyHead.boolNilLinks)
	entry.errLinks = maps.Clone(bodyHead.errLinks)
	entry.eqAliases = bodyHead.eqAliases.clone()

	const maxNestedRangeDirtyPasses = 4
	rangeValAllNonNil := sim.c.isRangeSourceAllElemsNonNil(s.X, bodyHead.nonNilPaths, bodyHead.allElemsNonNil)
	passInput := entry.clone()
	for pass := 0; pass < maxNestedRangeDirtyPasses; pass++ {
		cur := passInput.clone()
		innerSim.probeInto(cur, func(probe *postFlowState) {
			sim.c.applyRangeHeaderInvalidation(s, probe, rangeValAllNonNil)
		})
		if rangeValAllNonNil && s.Value != nil {
			if vp, st := resolveGuardPath(sim.c.ctx.pkg.TypesInfo, s.Value); st == pathOK {
				vid := sim.c.ctx.paths.intern(vp)
				cur.nonNilPaths[vid] = true
				cur.indepNonNil[vid] = true
				delete(cur.knownNilPaths, vid)
				for k, a := range sim.base.aliases {
					if (!a.stopped || a.isLiveStoppedForJoin()) && a.path.equal(vp) {
						cur.aliasDirty[k] = false
					}
				}
			}
		}
		exited := false
		if s.Body != nil {
			exited = innerSim.walkStmtList(s.Body.List, cur)
		}
		if !exited {
			innerSim.backEdge.mergeDirtyOr(cur)
		}
		if !passInput.mergeDirtyOrChanged(innerSim.backEdge) {
			break
		}
	}

	merged := d.clone()
	merged.mergeDirtyOr(innerSim.backEdge)
	for _, bs := range innerBreakCol.states {
		merged.mergeDirtyOr(bs)
	}
	merged.nonNilPaths = maps.Clone(postHead.nonNilPaths)
	merged.indepNonNil = maps.Clone(postHead.indepNonNil)
	merged.knownNilPaths = maps.Clone(postHead.knownNilPaths)
	merged.allElemsNonNil = maps.Clone(postHead.allElemsNonNil)
	merged.boolNilLinks = maps.Clone(postHead.boolNilLinks)
	merged.errLinks = maps.Clone(postHead.errLinks)
	merged.eqAliases = postHead.eqAliases.clone()
	*d = *merged
	return false
}

type postBreakCollector struct {
	states []*postFlowState
}

type postBreakTarget struct {
	label     string
	collector *postBreakCollector
}

type escapingBranch struct {
	label          string
	state          *postFlowState
	originFrameIdx int
}

type postUseResult struct {
	postUses                 []guardUseLoc
	matchTargets             []string
	prefixTargets            []string
	allowedLitSpans          []posSpan
	sawInheritableClosureUse bool
	sawUntrackedControlFlow  bool
	sawGuardedUse            bool
	sawReassignedBeforeUse   bool
	sawUnguardedSiblingUse   bool
}

type postUseCollector struct {
	ctx                      *fileGuardCtx
	target                   guardPath
	initFacts                map[pathID]ptrFacts
	curScope                 *funcScopeInfo
	activeLoops              map[ast.Node]bool
	breakStack               []postBreakTarget
	continueStack            []postBreakTarget
	currentFrameIdx          int
	inLoopBackEdge           bool
	stopAtStmt               ast.Stmt
	inFuncSuppressed         bool
	inClosure                bool
	directUseRecorded        bool
	iifeReturnExits          *[]*postFlowState
	iifeDeferCalls           *[]*ast.CallExpr
	iifeHasRecoverDefer      bool
	iifeHasExplicitRecover   bool
	activeSyncIIFEs          map[*ast.FuncLit]bool
	out                      []guardUseLoc
	usedMatchTargets         []string
	usedPrefixTargets        []string
	allowedLitSpans          []posSpan
	escapingBreaks           []escapingBranch
	escapingContinues        []escapingBranch
	sawInheritableClosureUse bool
	sawUntrackedControlFlow  bool
	sawGuardedUse            bool
	sawReassignedBeforeUse   bool
	sawUnguardedSiblingUse   bool
}

// collectPostGuardUses collects the frontier of unprotected dereferences or
// nil-map writes of target (and copy-mediated aliases such as `u := req.User`,
// `r := req`, or `cfg := *in`, plus inherited captures inside closures) across
// trailing statements and reachable enclosing continuations / loop back-edges,
// tracking per-use branch-aware invalidation, flow-proven non-nil paths,
// outer-prefix safety, stored closures, and address-taken aliases.
func collectPostGuardUses(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	trailing []ast.Stmt,
	target guardPath,
	facts map[pathID]ptrFacts,
) postUseResult {
	closures := make(map[pathID][]*ast.FuncLit)
	addrAliases := make(map[pathID][]pathID)
	nonNilPaths := make(map[pathID]bool)
	indepNonNil := make(map[pathID]bool)
	knownNilPaths := make(map[pathID]bool)
	allElemsNonNil := make(map[pathID]bool)
	var errLinks map[pathID]*types.Var
	for id, pf := range facts {
		if len(pf.closureLits) > 0 {
			closures[id] = slices.Clone(pf.closureLits)
		}
		if len(pf.addrTargets) > 0 {
			addrAliases[id] = slices.Clone(pf.addrTargets)
		}
		if isProvenNonNil(pf) {
			nonNilPaths[id] = true
			indepNonNil[id] = true
		} else if pf.knownNil {
			knownNilPaths[id] = true
		}
		if pf.allElemsNonNil {
			allElemsNonNil[id] = true
		}
		if pf.fromErrVar != nil {
			if errLinks == nil {
				errLinks = make(map[pathID]*types.Var)
			}
			errLinks[id] = pf.fromErrVar
		}
	}

	// Policy [R-COPY]: seed initial activeAliases from ALL paths in the
	// guarded target's live must-equal equivalence class (including sub-path
	// prefix expansions such as `r == req` -> `r.User` <-> `req.User`).
	initialPaths := eqAliasPaths(ctx, target, facts)
	aliases := make([]trackedAlias, 0, len(initialPaths))
	for _, ap := range initialPaths {
		prefixes := ap.strictPointerPrefixes()
		prefixSafe := make([]bool, len(prefixes))
		for i, pref := range prefixes {
			prefixSafe[i] = isPathGuaranteedSafe(ctx, pref, facts)
		}
		aliases = append(aliases, trackedAlias{
			path:       ap,
			prefixes:   prefixes,
			prefixSafe: prefixSafe,
		})
		nonNilPaths[ctx.paths.intern(ap)] = true
	}

	state := &postFlowState{
		aliases:        aliases,
		closures:       closures,
		addrAliases:    addrAliases,
		nonNilPaths:    nonNilPaths,
		indepNonNil:    indepNonNil,
		knownNilPaths:  knownNilPaths,
		allElemsNonNil: allElemsNonNil,
		boolNilLinks:   factsBoolNilLinks(ctx.paths, facts),
		errLinks:       errLinks,
		eqAliases:      eqPartitionFromFacts(facts),
	}
	activeLoops := maps.Clone(ctx.activeLoops)
	if activeLoops == nil {
		activeLoops = make(map[ast.Node]bool)
	}
	c := &postUseCollector{
		ctx:               ctx,
		target:            target,
		initFacts:         facts,
		curScope:          ctx.funcScope,
		activeLoops:       activeLoops,
		currentFrameIdx:   len(ctx.enclosingFrames) - 1,
		inFuncSuppressed:  ctx.funcSuppressed,
		usedMatchTargets:  slices.Clone(target.matchTargets()),
		usedPrefixTargets: slices.Clone(target.prefixTargetNames()),
	}
	c.collectStmtList(trailing, true, state)
	if len(ctx.enclosingFrames) > 0 {
		c.propagateEnclosingFrames(guardStmt, trailing, state)
	}
	return postUseResult{
		postUses:                 c.out,
		matchTargets:             c.usedMatchTargets,
		prefixTargets:            c.usedPrefixTargets,
		allowedLitSpans:          c.allowedLitSpans,
		sawInheritableClosureUse: c.sawInheritableClosureUse,
		sawUntrackedControlFlow:  c.sawUntrackedControlFlow,
		sawGuardedUse:            c.sawGuardedUse,
		sawReassignedBeforeUse:   c.sawReassignedBeforeUse,
		sawUnguardedSiblingUse:   c.sawUnguardedSiblingUse,
	}
}

func (c *postUseCollector) isExprFlowNonNil(expr ast.Expr, nonNilPaths map[pathID]bool) bool {
	if expr == nil {
		return false
	}
	info := c.ctx.pkg.TypesInfo
	if guaranteedNonNilOrigin(info, expr) != "" {
		return true
	}
	expr = unwrapTransparentPtrConv(info, expr)
	if gp, st := resolveGuardPath(info, expr); st == pathOK {
		if nonNilPaths[c.ctx.paths.intern(gp)] {
			return true
		}
		if gp.depth == 0 && c.ctx.pkgNonNilVars[gp.root] != "" {
			return true
		}
	}
	return false
}

func (c *postUseCollector) isExprFlowKnownNil(expr ast.Expr, knownNilPaths map[pathID]bool) bool {
	if expr == nil {
		return false
	}
	info := c.ctx.pkg.TypesInfo
	if isExplicitNilExpr(info, expr) {
		return true
	}
	expr = unwrapTransparentPtrConv(info, expr)
	if gp, st := resolveGuardPath(info, expr); st == pathOK {
		return knownNilPaths[c.ctx.paths.intern(gp)]
	}
	return false
}

func (c *postUseCollector) recordBreakState(label *ast.Ident, state *postFlowState) bool {
	if len(c.breakStack) == 0 {
		return false
	}
	if label == nil {
		top := c.breakStack[len(c.breakStack)-1]
		if top.collector != nil {
			top.collector.states = append(top.collector.states, state.clone())
		}
		return true
	}
	for i := len(c.breakStack) - 1; i >= 0; i-- {
		if c.breakStack[i].label == label.Name {
			if c.breakStack[i].collector != nil {
				c.breakStack[i].collector.states = append(c.breakStack[i].collector.states, state.clone())
			}
			return true
		}
	}
	return false
}

func (c *postUseCollector) recordContinueState(label *ast.Ident, state *postFlowState) bool {
	if len(c.continueStack) == 0 {
		return false
	}
	if label == nil {
		top := c.continueStack[len(c.continueStack)-1]
		if top.collector != nil {
			top.collector.states = append(top.collector.states, state.clone())
		}
		return true
	}
	for i := len(c.continueStack) - 1; i >= 0; i-- {
		if c.continueStack[i].label == label.Name {
			if c.continueStack[i].collector != nil {
				c.continueStack[i].collector.states = append(c.continueStack[i].collector.states, state.clone())
			}
			return true
		}
	}
	return false
}

func (c *postUseCollector) noteStoppedAliasUse(a *trackedAlias) {
	switch a.stopReason {
	case aliasStoppedByGuard:
		c.sawGuardedUse = true
	case aliasStoppedByReassign:
		c.sawReassignedBeforeUse = true
	case aliasStoppedByUnguardedSibling:
		c.sawUnguardedSiblingUse = true
	}
}

func (c *postUseCollector) recordSkippedUseReason(stmts []ast.Stmt, state *postFlowState) {
	if len(stmts) == 0 || state == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	var guardedPaths, reassignedPaths, siblingPaths []guardPath
	for _, a := range state.aliases {
		if !a.stopped {
			continue
		}
		switch a.stopReason {
		case aliasStoppedByGuard:
			guardedPaths = append(guardedPaths, a.path)
		case aliasStoppedByReassign:
			reassignedPaths = append(reassignedPaths, a.path)
		case aliasStoppedByUnguardedSibling:
			siblingPaths = append(siblingPaths, a.path)
		}
	}
	scanStmts := stmts
	if c.stopAtStmt != nil {
		for i, stmt := range stmts {
			if stmt == c.stopAtStmt {
				scanStmts = stmts[:i]
				break
			}
		}
	}
	if len(scanStmts) == 0 {
		return
	}
	if len(guardedPaths) > 0 && !c.sawGuardedUse {
		if stmtListHasUseAliases(info, scanStmts, guardedPaths, c.stopAtStmt) ||
			stmtListHasClosureOnlyUseAliases(info, scanStmts, guardedPaths) {
			c.sawGuardedUse = true
		}
	}
	if len(reassignedPaths) > 0 && !c.sawReassignedBeforeUse {
		if stmtListHasUseAliases(info, scanStmts, reassignedPaths, c.stopAtStmt) ||
			stmtListHasClosureOnlyUseAliases(info, scanStmts, reassignedPaths) {
			c.sawReassignedBeforeUse = true
		}
	}
	if len(siblingPaths) > 0 && !c.sawUnguardedSiblingUse {
		if stmtListHasUseAliases(info, scanStmts, siblingPaths, c.stopAtStmt) ||
			stmtListHasClosureOnlyUseAliases(info, scanStmts, siblingPaths) {
			c.sawUnguardedSiblingUse = true
		}
	}
}

func (c *postUseCollector) recordSkippedExprUseReason(expr ast.Expr, state *postFlowState) {
	if expr == nil || state == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	var guardedPaths, reassignedPaths, siblingPaths []guardPath
	for _, a := range state.aliases {
		if !a.stopped {
			continue
		}
		switch a.stopReason {
		case aliasStoppedByGuard:
			guardedPaths = append(guardedPaths, a.path)
		case aliasStoppedByReassign:
			reassignedPaths = append(reassignedPaths, a.path)
		case aliasStoppedByUnguardedSibling:
			siblingPaths = append(siblingPaths, a.path)
		}
	}
	hasExprClosureUse := func(paths []guardPath) bool {
		found := false
		ast.Inspect(expr, func(n ast.Node) bool {
			if n == nil || found {
				return false
			}
			if lit, ok := n.(*ast.FuncLit); ok && lit.Body != nil {
				if stmtListHasUseAliases(info, lit.Body.List, paths, nil) ||
					stmtListHasClosureOnlyUseAliases(info, lit.Body.List, paths) {
					found = true
				}
				return false
			}
			return true
		})
		return found
	}
	if len(guardedPaths) > 0 && !c.sawGuardedUse {
		if nodeHasUseAliases(info, expr, guardedPaths, nil) || hasExprClosureUse(guardedPaths) {
			c.sawGuardedUse = true
		}
	}
	if len(reassignedPaths) > 0 && !c.sawReassignedBeforeUse {
		if nodeHasUseAliases(info, expr, reassignedPaths, nil) || hasExprClosureUse(reassignedPaths) {
			c.sawReassignedBeforeUse = true
		}
	}
	if len(siblingPaths) > 0 && !c.sawUnguardedSiblingUse {
		if nodeHasUseAliases(info, expr, siblingPaths, nil) || hasExprClosureUse(siblingPaths) {
			c.sawUnguardedSiblingUse = true
		}
	}
}

func knownNonNilFromMap(
	paths *pathTable,
	nonNil map[pathID]bool,
	pkgNonNilVars map[*types.Var]string,
	eqAliases eqPartition,
) func(guardPath) bool {
	return func(gp guardPath) bool {
		if gp.root == nil {
			return false
		}
		if gp.depth == 0 && len(gp.segs) == 0 && pkgNonNilVars[gp.root] != "" {
			return true
		}
		if paths == nil {
			return false
		}
		id := paths.intern(gp)
		if nonNil[id] {
			return true
		}
		for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, id) {
			if nonNil[mid] {
				return true
			}
			mp := paths.get(mid)
			if mp.depth == 0 && len(mp.segs) == 0 && mp.root != nil && pkgNonNilVars[mp.root] != "" {
				return true
			}
		}
		return false
	}
}

func knownNilFromMap(
	paths *pathTable,
	knownNil map[pathID]bool,
	eqAliases eqPartition,
) func(guardPath) bool {
	if len(knownNil) == 0 || paths == nil {
		return nil
	}
	return func(gp guardPath) bool {
		if gp.root == nil {
			return false
		}
		id := paths.intern(gp)
		if knownNil[id] {
			return true
		}
		for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, id) {
			if knownNil[mid] {
				return true
			}
		}
		return false
	}
}

func applyCondNonNilPaths(
	info *types.Info,
	paths *pathTable,
	cond ast.Expr,
	condTrue bool,
	nonNilPaths map[pathID]bool,
	knownNilPaths map[pathID]bool,
	boolLinks map[*types.Var]*boolGuardLink,
	errLinks map[pathID]*types.Var,
	eqAliases *eqPartition,
	pkgNonNilVars map[*types.Var]string,
) {
	if nonNilPaths == nil {
		return
	}
	var curEq eqPartition
	if eqAliases != nil {
		curEq = *eqAliases
	}
	eqL := eqLookupFromPartition(curEq)
	knownNonNil := knownNonNilFromMap(paths, nonNilPaths, pkgNonNilVars, curEq)
	knownNil := knownNilFromMap(paths, knownNilPaths, curEq)
	for _, gp := range collectCondImpliedPathsWithKnown(info, cond, condTrue, true, paths, boolLinks, knownNonNil, knownNil, eqL) {
		for _, mid := range expandEqPathsWithPrefixes(paths, curEq, paths.intern(gp)) {
			nonNilPaths[mid] = true
			delete(knownNilPaths, mid)
		}
	}
	for _, gp := range collectCondImpliedPathsWithKnown(info, cond, condTrue, false, paths, boolLinks, nil, knownNil, eqL) {
		for _, mid := range expandEqPathsWithPrefixes(paths, curEq, paths.intern(gp)) {
			delete(nonNilPaths, mid)
			if knownNilPaths != nil {
				knownNilPaths[mid] = true
			}
		}
	}
	for _, ptrVar := range collectCondMayMatchErrorsAsTargets(info, cond, condTrue, boolLinks) {
		unlinkEqPartition(eqAliases, paths.bareVar(ptrVar))
		killEqPartitionForStrictSubPaths(paths, ptrVar, eqAliases)
		bare := bareVarPath(ptrVar)
		delete(knownNilPaths, paths.bareVar(ptrVar))
		for id := range nonNilPaths {
			gp := paths.get(id)
			if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
				delete(nonNilPaths, id)
			}
		}
		for id := range knownNilPaths {
			gp := paths.get(id)
			if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
				delete(knownNilPaths, id)
			}
		}
	}
	if eqAliases != nil {
		curEq = *eqAliases
	}
	for _, ptrVar := range collectCondImpliedErrorsAsTargets(info, cond, condTrue, boolLinks) {
		id := paths.bareVar(ptrVar)
		nonNilPaths[id] = true
		delete(knownNilPaths, id)
	}
	if len(errLinks) > 0 {
		if errVars := collectCondImpliedErrNilVars(info, cond, condTrue, boolLinks); len(errVars) > 0 {
			for id, ev := range errLinks {
				if slices.Contains(errVars, ev) {
					delete(errLinks, id)
					for _, mid := range expandEqPathsWithPrefixes(paths, curEq, id) {
						nonNilPaths[mid] = true
						delete(knownNilPaths, mid)
					}
				}
			}
		}
	}
	// Propagate newly unlocked non-nil paths (e.g. from err == nil or errors.As)
	// across p == q equal-edges in the same condition.
	if pairs := collectCondEqualPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		for _, added := range propagateEqualPairsIntoMap(paths, pairs, nonNilPaths, pkgNonNilVars, curEq) {
			delete(knownNilPaths, added)
		}
	}
}

func propagateEqualPairsIntoMap(
	paths *pathTable,
	pairs [][2]guardPath,
	nonNil map[pathID]bool,
	pkgNonNilVars map[*types.Var]string,
	eqAliases eqPartition,
) []pathID {
	if paths == nil || len(pairs) == 0 {
		return nil
	}
	known := knownNonNilFromMap(paths, nonNil, pkgNonNilVars, eqAliases)
	var added []pathID
	changed := true
	for changed {
		changed = false
		for _, pair := range pairs {
			aNonNil := known(pair[0])
			bNonNil := known(pair[1])
			if aNonNil && !bNonNil {
				for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(pair[1])) {
					if !nonNil[mid] {
						nonNil[mid] = true
						added = append(added, mid)
						changed = true
					}
				}
			} else if bNonNil && !aNonNil {
				for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(pair[0])) {
					if !nonNil[mid] {
						nonNil[mid] = true
						added = append(added, mid)
						changed = true
					}
				}
			}
		}
	}
	return added
}

func boolGuardLinkInvalidatedByAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhsExpr ast.Expr,
	link *boolGuardLink,
) bool {
	if link.isEmpty() {
		return false
	}
	star, isStar := unwrapParens(lhs).(*ast.StarExpr)
	for _, id := range link.referencedPaths {
		gp := paths.get(id)
		if lhsInvalidatesPath(info, lhs, gp) || assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, lhs, nil, false, gp) {
			return true
		}
	}
	for _, rv := range link.referencedVars {
		bare := bareVarPath(rv)
		if lhsInvalidatesPath(info, lhs, bare) {
			return true
		}
		if isStar && starWriteMayInvalidatePath(info, scope, star, nil, false, bare) {
			return true
		}
	}
	return false
}

func killBoolNilLinksForAssignLHS(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	lhs, rhsExpr ast.Expr,
	links map[*types.Var]*boolGuardLink,
) {
	killBoolNilLinksForAssignLHSWithEq(info, scope, paths, eqPartition{}, lhs, rhsExpr, links)
}

func killBoolNilLinksForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhsExpr ast.Expr,
	links map[*types.Var]*boolGuardLink,
) {
	if len(links) == 0 {
		return
	}
	star, isStar := unwrapParens(lhs).(*ast.StarExpr)
	for v, link := range links {
		bare := bareVarPath(v)
		if lhsInvalidatesPath(info, lhs, bare) {
			delete(links, v)
			continue
		}
		if isStar && starWriteMayInvalidatePath(info, scope, star, nil, false, bare) {
			delete(links, v)
			continue
		}
		if boolGuardLinkInvalidatedByAssignLHSWithEq(info, scope, paths, preEq, lhs, rhsExpr, link) {
			delete(links, v)
		}
	}
}

func killBoolNilLinksForAddrPath(paths *pathTable, addrPath guardPath, links map[*types.Var]*boolGuardLink) {
	if len(links) == 0 {
		return
	}
	for v, link := range links {
		if bareVarPath(v).hasPrefix(addrPath) {
			delete(links, v)
			continue
		}
		killed := false
		for _, id := range link.referencedPaths {
			gp := paths.get(id)
			if gp.hasPrefix(addrPath) || gp.usesIndexKeyPrefix(addrPath) {
				killed = true
				break
			}
		}
		if !killed && len(addrPath.segs) == 0 && slices.Contains(link.referencedVars, addrPath.root) {
			killed = true
		}
		if killed {
			delete(links, v)
		}
	}
}

func killBoolNilLinksForStrictSubPaths(paths *pathTable, targetVar *types.Var, links map[*types.Var]*boolGuardLink) {
	if len(links) == 0 || targetVar == nil {
		return
	}
	bare := bareVarPath(targetVar)
	for v, link := range links {
		for _, id := range link.referencedPaths {
			gp := paths.get(id)
			if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
				delete(links, v)
				break
			}
		}
	}
}

func killBoolNilLinksForVar(paths *pathTable, targetVar *types.Var, links map[*types.Var]*boolGuardLink) {
	if len(links) == 0 || targetVar == nil {
		return
	}
	bare := bareVarPath(targetVar)
	for v, link := range links {
		if v == targetVar || slices.Contains(link.referencedVars, targetVar) {
			delete(links, v)
			continue
		}
		for _, id := range link.referencedPaths {
			gp := paths.get(id)
			if gp.hasPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
				delete(links, v)
				break
			}
		}
	}
}

func killBoolNilLinksForContainerMutation(
	info *types.Info,
	paths *pathTable,
	call *ast.CallExpr,
	links map[*types.Var]*boolGuardLink,
) {
	killBoolNilLinksForContainerMutationWithEq(info, paths, eqPartition{}, call, links)
}

func killBoolNilLinksForContainerMutationWithEq(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	call *ast.CallExpr,
	links map[*types.Var]*boolGuardLink,
) {
	if len(links) == 0 {
		return
	}
	for v, link := range links {
		for _, id := range link.referencedPaths {
			if mapMutationCallMayInvalidateTargetWithEq(info, paths, eq, call, paths.get(id)) {
				delete(links, v)
				break
			}
		}
	}
}

func killErrLinksForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhsExpr ast.Expr,
	errLinks map[pathID]*types.Var,
) {
	if len(errLinks) == 0 {
		return
	}
	star, isStar := unwrapParens(lhs).(*ast.StarExpr)
	for id, ev := range errLinks {
		gp := paths.get(id)
		if lhsInvalidatesPath(info, lhs, gp) || assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, lhs, nil, false, gp) {
			delete(errLinks, id)
			continue
		}
		if ev != nil {
			bare := bareVarPath(ev)
			if lhsInvalidatesPath(info, lhs, bare) || (isStar && starWriteMayInvalidatePath(info, scope, star, nil, false, bare)) {
				delete(errLinks, id)
			}
		}
	}
}

func killErrLinksForAddrPath(paths *pathTable, addrPath guardPath, errLinks map[pathID]*types.Var) {
	if len(errLinks) == 0 {
		return
	}
	for id, ev := range errLinks {
		gp := paths.get(id)
		if gp.hasPrefix(addrPath) || gp.usesIndexKeyPrefix(addrPath) || (ev != nil && bareVarPath(ev).hasPrefix(addrPath)) {
			delete(errLinks, id)
		}
	}
}

func killErrLinksForStrictSubPaths(paths *pathTable, targetVar *types.Var, errLinks map[pathID]*types.Var) {
	if len(errLinks) == 0 || targetVar == nil {
		return
	}
	bare := bareVarPath(targetVar)
	for id := range errLinks {
		gp := paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(errLinks, id)
		}
	}
}

func killErrLinksForContainerMutationWithEq(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	call *ast.CallExpr,
	errLinks map[pathID]*types.Var,
) {
	if len(errLinks) == 0 {
		return
	}
	for id := range errLinks {
		if mapMutationCallMayInvalidateTargetWithEq(info, paths, eq, call, paths.get(id)) {
			delete(errLinks, id)
		}
	}
}

func recordMultiReturnErrLinks(
	info *types.Info,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhs []ast.Expr,
	errLinks *map[pathID]*types.Var,
) {
	if len(lhs) < 2 || len(rhs) != 1 {
		return
	}
	call, ok := unwrapParens(rhs[0]).(*ast.CallExpr)
	if !ok {
		return
	}
	lastID, ok := unwrapParens(lhs[len(lhs)-1]).(*ast.Ident)
	if !ok || lastID.Name == "_" {
		return
	}
	errVar, ok := info.ObjectOf(lastID).(*types.Var)
	if !ok || !isErrorType(errVar.Type()) || !callReturnsTrailingError(info, call, len(lhs)) {
		return
	}
	for _, l := range lhs[:len(lhs)-1] {
		if gp, st := resolveGuardPath(info, l); st == pathOK {
			for _, wt := range expandStorageWriteTargets(paths, preEq, gp) {
				if !isPtrOrMapType(wt.typ) || wt.depth > maxTrackedPathDepth {
					continue
				}
				if *errLinks == nil {
					*errLinks = make(map[pathID]*types.Var)
				}
				(*errLinks)[paths.intern(wt)] = errVar
			}
		}
	}
}

type pendingBoolNilLink struct {
	boolVar *types.Var
	link    *boolGuardLink
}

func assignInvalidatesPendingBoolLink(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhs []ast.Expr,
	idx int,
	pending pendingBoolNilLink,
) bool {
	if pending.link.isEmpty() {
		return true
	}
	bareBool := bareVarPath(pending.boolVar)
	for j, l := range lhs {
		if j > idx && lhsInvalidatesPath(info, l, bareBool) {
			return true
		}
		var rhsExpr ast.Expr
		if j < len(rhs) {
			rhsExpr = rhs[j]
		}
		if boolGuardLinkInvalidatedByAssignLHSWithEq(info, scope, paths, preEq, l, rhsExpr, pending.link) {
			return true
		}
	}
	return false
}

func recordBoolNilLinksForDirectAssign(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	lhs, rhs []ast.Expr,
	preLinks map[*types.Var]*boolGuardLink,
	dstLinks *map[*types.Var]*boolGuardLink,
) {
	recordBoolNilLinksForDirectAssignWithKnown(info, scope, paths, eqPartition{}, lhs, rhs, preLinks, nil, nil, dstLinks)
}

func recordBoolNilLinksForDirectAssignWithKnown(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhs []ast.Expr,
	preLinks map[*types.Var]*boolGuardLink,
	knownNonNil func(guardPath) bool,
	knownNil func(guardPath) bool,
	dstLinks *map[*types.Var]*boolGuardLink,
) {
	for i, l := range lhs {
		bv, ok := isBoolVar(info, l)
		if !ok {
			continue
		}
		link := extractBoolGuardLinkWithKnown(info, rhs[i], paths, preLinks, nil, knownNonNil, knownNil)
		if link.isEmpty() {
			continue
		}
		pending := pendingBoolNilLink{
			boolVar: bv,
			link:    link,
		}
		if assignInvalidatesPendingBoolLink(info, scope, paths, preEq, lhs, rhs, i, pending) {
			continue
		}
		if *dstLinks == nil {
			*dstLinks = make(map[*types.Var]*boolGuardLink)
		}
		(*dstLinks)[bv] = link
	}
}

func recordMapCommaOkBoolLink(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhs []ast.Expr,
	dstLinks *map[*types.Var]*boolGuardLink,
) {
	if len(lhs) != 2 || len(rhs) != 1 {
		return
	}
	idx, ok := unwrapParens(rhs[0]).(*ast.IndexExpr)
	if !ok {
		return
	}
	mp, st := resolveGuardPath(info, idx.X)
	if st != pathOK || !mp.isMap {
		return
	}
	okVar, isBool := isBoolVar(info, lhs[1])
	if !isBool {
		return
	}
	link := newBoolGuardLink(paths, boolBranchFacts{nonNil: []pathID{paths.intern(mp)}}, boolBranchFacts{})
	pending := pendingBoolNilLink{
		boolVar: okVar,
		link:    link,
	}
	if assignInvalidatesPendingBoolLink(info, scope, paths, preEq, lhs, nil, 1, pending) {
		return
	}
	if *dstLinks == nil {
		*dstLinks = make(map[*types.Var]*boolGuardLink)
	}
	(*dstLinks)[okVar] = link
}

func updateNonNilPathsForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhsExpr ast.Expr,
	rhsNonNil bool,
	writeTargets []guardPath,
	starBases []guardPath,
	nonNilPaths map[pathID]bool,
) {
	if nonNilPaths == nil {
		return
	}
	for id := range nonNilPaths {
		gp := paths.get(id)
		if lhsInvalidatesPath(info, lhs, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, lhs, rhsExpr, rhsNonNil, gp) ||
			pathInvalidatedByWriteTargets(gp, writeTargets) {
			delete(nonNilPaths, id)
			continue
		}
		for _, sb := range starBases {
			if gp.hasStrictPrefix(sb) {
				delete(nonNilPaths, id)
				break
			}
		}
	}
	if rhsNonNil {
		for _, wt := range writeTargets {
			if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
				nonNilPaths[paths.intern(wt)] = true
			}
		}
	}
	if lit := extractCompositeLit(info, rhsExpr); lit != nil {
		var bases []guardPath
		if len(starBases) > 0 {
			bases = starBases
		} else if len(writeTargets) > 0 {
			bases = writeTargets
		} else if bp, ok := structAssignTargetPath(info, lhs); ok {
			bases = []guardPath{bp}
		}
		for _, bp := range bases {
			markCompositeLitNonNilPaths(info, paths, bp, lit, nil, nonNilPaths, nil)
		}
	}
}

func killAllElemsNonNilForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs ast.Expr,
	writeTargets []guardPath,
	starBases []guardPath,
	allElemsNonNil map[pathID]bool,
) {
	if len(allElemsNonNil) == 0 {
		return
	}
	ul := unwrapParens(lhs)
	var indexedContainers []guardPath
	var indexedField *types.Var
	if idx, ok := ul.(*ast.IndexExpr); ok {
		if base, st := decomposePath(info, idx.X); st == pathOK {
			indexedContainers = expandContainerAliases(paths, preEq, base)
			if len(base.segs) > 0 && base.segs[len(base.segs)-1].kind == segField {
				if !isNonAliasingValueStructPath(scope, base, len(base.segs)) {
					indexedField = base.segs[len(base.segs)-1].field
				}
			}
		}
	}
	var starExpr *ast.StarExpr
	if s, ok := ul.(*ast.StarExpr); ok {
		starExpr = s
	}
	for id := range allElemsNonNil {
		gp := paths.get(id)
		if lhsInvalidatesPath(info, lhs, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, lhs, nil, false, gp) ||
			pathInvalidatedByWriteTargets(gp, writeTargets) {
			delete(allElemsNonNil, id)
			continue
		}
		cleared := false
		for _, sb := range starBases {
			if gp.hasStrictPrefix(sb) {
				delete(allElemsNonNil, id)
				cleared = true
				break
			}
		}
		if cleared {
			continue
		}
		for _, c := range indexedContainers {
			if gp.hasPrefix(c) {
				delete(allElemsNonNil, id)
				cleared = true
				break
			}
		}
		if cleared {
			continue
		}
		if indexedField != nil && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			gp.segs[len(gp.segs)-1].field == indexedField &&
			!isNonAliasingValueStructPath(scope, gp, len(gp.segs)) {
			delete(allElemsNonNil, id)
			continue
		}
		if starExpr != nil && starWriteMayInvalidateContainerAllElems(info, scope, starExpr, gp) {
			delete(allElemsNonNil, id)
		}
	}
}

func updateAllElemsNonNilForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhsExpr ast.Expr,
	writeTargets []guardPath,
	starBases []guardPath,
	preNonNil map[pathID]bool,
	allElemsNonNil map[pathID]bool,
) {
	if allElemsNonNil == nil {
		return
	}
	killAllElemsNonNilForAssignLHSWithEq(info, scope, paths, preEq, lhs, writeTargets, starBases, allElemsNonNil)
	if lit := extractCompositeLit(info, rhsExpr); lit != nil {
		var bases []guardPath
		if len(starBases) > 0 {
			bases = starBases
		} else if len(writeTargets) > 0 {
			bases = writeTargets
		} else if bp, ok := structAssignTargetPath(info, lhs); ok {
			bases = []guardPath{bp}
		}
		for _, bp := range bases {
			markCompositeLitAllElemsNonNil(info, paths, bp, lit, nil, preNonNil, allElemsNonNil)
		}
	}
}

func markCompositeLitAllElemsNonNil(
	info *types.Info,
	paths *pathTable,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	preNonNil map[pathID]bool,
	allElemsNonNil map[pathID]bool,
) {
	if lit == nil || allElemsNonNil == nil {
		return
	}
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return
	}
	elemNonNil := func(elemType types.Type, valExpr ast.Expr) bool {
		if isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != "" {
			return true
		}
		if preNonNil != nil {
			if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, valExpr)); st == pathOK && preNonNil[paths.intern(gp)] {
				return true
			}
		}
		return false
	}
	switch u := contentType.Underlying().(type) {
	case *types.Struct:
		provided := make(map[*types.Var]ast.Expr, len(lit.Elts))
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					if fld, isVar := info.ObjectOf(keyID).(*types.Var); isVar {
						provided[fld] = kv.Value
					}
				}
			} else if i < u.NumFields() {
				provided[u.Field(i)] = elt
			}
		}
		for i := range u.NumFields() {
			fld := u.Field(i)
			fieldPath := basePath.appendField(fld)
			if fieldPath.depth > maxTrackedPathDepth {
				continue
			}
			valExpr, ok := provided[fld]
			if !ok {
				continue
			}
			if innerLit := extractCompositeLitForElem(info, fld.Type(), valExpr); innerLit != nil {
				markCompositeLitAllElemsNonNil(info, paths, fieldPath, innerLit, fld.Type(), preNonNil, allElemsNonNil)
			}
		}

	case *types.Map:
		elemType := u.Elem()
		allNonNil := len(lit.Elts) > 0 && isPtrOrMapType(elemType)
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				allNonNil = false
				continue
			}
			if allNonNil && !elemNonNil(elemType, kv.Value) {
				allNonNil = false
			}
			if constKey, hasKey := constantIndexKey(info, kv.Key); hasKey {
				elemPath := basePath.appendConstIndex(constKey, elemType, true)
				if elemPath.depth <= maxTrackedPathDepth {
					if innerLit := extractCompositeLitForElem(info, elemType, kv.Value); innerLit != nil {
						markCompositeLitAllElemsNonNil(info, paths, elemPath, innerLit, elemType, preNonNil, allElemsNonNil)
					}
				}
			}
		}
		if allNonNil && basePath.depth <= maxTrackedPathDepth {
			allElemsNonNil[paths.intern(basePath)] = true
		}

	case *types.Slice, *types.Array:
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		provided, keys, _, hasOmitted, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
		allNonNil := !hasOmitted && len(provided) > 0 && isPtrOrMapType(elemType)
		for _, idx := range keys {
			valExpr := provided[idx]
			if allNonNil && !elemNonNil(elemType, valExpr) {
				allNonNil = false
			}
			key := formatConstantKey(constant.MakeInt64(idx))
			elemPath := basePath.appendConstIndex(key, elemType, false)
			if elemPath.depth <= maxTrackedPathDepth {
				if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
					markCompositeLitAllElemsNonNil(info, paths, elemPath, innerLit, elemType, preNonNil, allElemsNonNil)
				}
			}
		}
		if allNonNil && basePath.depth <= maxTrackedPathDepth {
			allElemsNonNil[paths.intern(basePath)] = true
		}
	}
}

func markCompositeLitNonNilPaths(
	info *types.Info,
	paths *pathTable,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	nonNilPaths map[pathID]bool,
	allElemsNonNil map[pathID]bool,
) {
	if lit == nil {
		return
	}
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return
	}
	switch u := contentType.Underlying().(type) {
	case *types.Struct:
		provided := make(map[*types.Var]ast.Expr, len(lit.Elts))
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					if fld, isVar := info.ObjectOf(keyID).(*types.Var); isVar {
						provided[fld] = kv.Value
					}
				}
			} else if i < u.NumFields() {
				provided[u.Field(i)] = elt
			}
		}
		for i := range u.NumFields() {
			fld := u.Field(i)
			fieldPath := basePath.appendField(fld)
			if fieldPath.depth > maxTrackedPathDepth {
				continue
			}
			valExpr, isProvided := provided[fld]
			if !isProvided {
				continue
			}
			if isPtrOrMapType(fld.Type()) && guaranteedNonNilOrigin(info, valExpr) != "" {
				nonNilPaths[paths.intern(fieldPath)] = true
			}
			if innerLit := extractCompositeLitForElem(info, fld.Type(), valExpr); innerLit != nil {
				markCompositeLitNonNilPaths(info, paths, fieldPath, innerLit, fld.Type(), nonNilPaths, allElemsNonNil)
			}
		}

	case *types.Map:
		elemType := u.Elem()
		allNonNil := len(lit.Elts) > 0 && isPtrOrMapType(elemType)
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				allNonNil = false
				continue
			}
			eltNonNil := isElidedPtrCompositeLit(elemType, kv.Value) || guaranteedNonNilOrigin(info, kv.Value) != ""
			if !eltNonNil {
				allNonNil = false
			}
			if constKey, hasKey := constantIndexKey(info, kv.Key); hasKey {
				elemPath := basePath.appendConstIndex(constKey, elemType, true)
				if elemPath.depth <= maxTrackedPathDepth {
					if isPtrOrMapType(elemType) && eltNonNil {
						nonNilPaths[paths.intern(elemPath)] = true
					}
					if innerLit := extractCompositeLitForElem(info, elemType, kv.Value); innerLit != nil {
						markCompositeLitNonNilPaths(info, paths, elemPath, innerLit, elemType, nonNilPaths, allElemsNonNil)
					}
				}
			}
		}
		if allElemsNonNil != nil && allNonNil && basePath.depth <= maxTrackedPathDepth {
			allElemsNonNil[paths.intern(basePath)] = true
		}

	case *types.Slice, *types.Array:
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		provided, keys, _, hasOmitted, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
		allNonNil := !hasOmitted && len(provided) > 0 && isPtrOrMapType(elemType)
		for _, idx := range keys {
			valExpr := provided[idx]
			eltNonNil := isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != ""
			if !eltNonNil {
				allNonNil = false
			}
			key := formatConstantKey(constant.MakeInt64(idx))
			elemPath := basePath.appendConstIndex(key, elemType, false)
			if elemPath.depth <= maxTrackedPathDepth {
				if isPtrOrMapType(elemType) && eltNonNil {
					nonNilPaths[paths.intern(elemPath)] = true
				}
				if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
					markCompositeLitNonNilPaths(info, paths, elemPath, innerLit, elemType, nonNilPaths, allElemsNonNil)
				}
			}
		}
		if allElemsNonNil != nil && allNonNil && basePath.depth <= maxTrackedPathDepth {
			allElemsNonNil[paths.intern(basePath)] = true
		}
	}
}

func compositeLitPathGuaranteedNonNil(
	info *types.Info,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	target guardPath,
) bool {
	if lit == nil || !target.hasStrictPrefix(basePath) {
		return false
	}
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return false
	}
	nextSeg := target.segs[len(basePath.segs)]
	switch u := contentType.Underlying().(type) {
	case *types.Struct:
		if nextSeg.kind != segField || nextSeg.field == nil {
			return false
		}
		var valExpr ast.Expr
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					if fld, isVar := info.ObjectOf(keyID).(*types.Var); isVar && fld == nextSeg.field {
						valExpr = kv.Value
						break
					}
				}
			} else if i < u.NumFields() && u.Field(i) == nextSeg.field {
				valExpr = elt
				break
			}
		}
		if valExpr == nil {
			return false
		}
		fieldPath := basePath.appendField(nextSeg.field)
		if len(fieldPath.segs) == len(target.segs) {
			return guaranteedNonNilOrigin(info, valExpr) != ""
		}
		if innerLit := extractCompositeLitForElem(info, nextSeg.field.Type(), valExpr); innerLit != nil {
			return compositeLitPathGuaranteedNonNil(info, fieldPath, innerLit, nextSeg.field.Type(), target)
		}
		return false

	case *types.Map:
		if nextSeg.kind != segIndexConst {
			return false
		}
		elemType := u.Elem()
		var valExpr ast.Expr
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				continue
			}
			if key, ok := constantIndexKey(info, kv.Key); ok && key == nextSeg.indexKey {
				valExpr = kv.Value
				break
			}
		}
		if valExpr == nil {
			return false
		}
		elemPath := basePath.appendConstIndex(nextSeg.indexKey, elemType, true)
		if len(elemPath.segs) == len(target.segs) {
			return isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != ""
		}
		if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
			return compositeLitPathGuaranteedNonNil(info, elemPath, innerLit, elemType, target)
		}
		return false

	case *types.Slice, *types.Array:
		if nextSeg.kind != segIndexConst {
			return false
		}
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		provided, _, _, _, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
		var valExpr ast.Expr
		for idx, ve := range provided {
			if formatConstantKey(constant.MakeInt64(idx)) == nextSeg.indexKey {
				valExpr = ve
				break
			}
		}
		if valExpr == nil {
			return false
		}
		elemPath := basePath.appendConstIndex(nextSeg.indexKey, elemType, false)
		if len(elemPath.segs) == len(target.segs) {
			return isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != ""
		}
		if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
			return compositeLitPathGuaranteedNonNil(info, elemPath, innerLit, elemType, target)
		}
		return false
	}
	return false
}

func stmtListHasGotoTargetLabel(stmts []ast.Stmt, scope *funcScopeInfo) bool {
	if scope == nil || !scope.hasGoto {
		return false
	}
	for _, stmt := range stmts {
		found := false
		ast.Inspect(stmt, func(n ast.Node) bool {
			if n == nil || found {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			if lbl, isLbl := n.(*ast.LabeledStmt); isLbl && lbl.Label != nil && scope.isGotoTargetLabel(lbl.Label.Name) {
				found = true
				return false
			}
			return true
		})
		if found {
			return true
		}
	}
	return false
}

func firstUnsafePrefixIdx(safe []bool) int {
	for i, ok := range safe {
		if !ok {
			return i
		}
	}
	return -1
}

func (c *postUseCollector) tryAdvanceAliasPrefix(alias *trackedAlias, path guardPath) bool {
	unsafeIdx := firstUnsafePrefixIdx(alias.prefixSafe)
	if unsafeIdx < 0 {
		return false
	}
	if alias.prefixes[unsafeIdx].equal(path) {
		alias.prefixSafe[unsafeIdx] = true
		return true
	}
	return false
}

func (c *postUseCollector) tryAdvanceAllPrefixes(state *postFlowState, path guardPath) {
	for i := range state.aliases {
		if !state.aliases[i].stopped {
			c.tryAdvanceAliasPrefix(&state.aliases[i], path)
		}
	}
}

func updateKnownNilPathsForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhsExpr ast.Expr,
	rhsKnownNil bool,
	writeTargets []guardPath,
	starBases []guardPath,
	knownNilPaths map[pathID]bool,
) {
	if knownNilPaths == nil {
		return
	}
	for id := range knownNilPaths {
		gp := paths.get(id)
		if lhsInvalidatesPath(info, lhs, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, lhs, rhsExpr, false, gp) ||
			pathInvalidatedByWriteTargets(gp, writeTargets) {
			delete(knownNilPaths, id)
			continue
		}
		for _, sb := range starBases {
			if gp.hasStrictPrefix(sb) {
				delete(knownNilPaths, id)
				break
			}
		}
	}
	if rhsKnownNil {
		for _, wt := range writeTargets {
			if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
				knownNilPaths[paths.intern(wt)] = true
			}
		}
	}
}

type postCondBranchState struct {
	state     *postFlowState
	eqPairs   [][2]guardPath
	uneqPairs [][2]guardPath
}

func (s postCondBranchState) clone() postCondBranchState {
	return postCondBranchState{
		state:     s.state.clone(),
		eqPairs:   slices.Clone(s.eqPairs),
		uneqPairs: slices.Clone(s.uneqPairs),
	}
}

func joinPostCondBranchStates(paths *pathTable, a, b postCondBranchState) postCondBranchState {
	return postCondBranchState{
		state:     joinPostFlowState(paths, a.state, b.state),
		eqPairs:   intersectCondPairs(a.eqPairs, b.eqPairs),
		uneqPairs: intersectCondPairs(a.uneqPairs, b.uneqPairs),
	}
}

func evalShortCircuitCond[T any](
	info *types.Info,
	in T,
	cond ast.Expr,
	localUncond, dominates bool,
	clone func(T) T,
	join func(T, T) T,
	evalLeaf func(T, ast.Expr, bool, bool) (T, T),
) (T, T) {
	if cond == nil {
		return clone(in), clone(in)
	}
	expr := unwrapParens(cond)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			t, f := evalShortCircuitCond(info, in, e.X, localUncond, dominates, clone, join, evalLeaf)
			return f, t
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND:
			aTrue, aFalse := evalShortCircuitCond(info, in, e.X, localUncond, dominates, clone, join, evalLeaf)
			if val, isConst := boolConstValue(info, e.X); isConst {
				if !val {
					return aTrue, aFalse
				}
				return evalShortCircuitCond(info, aTrue, e.Y, localUncond, dominates, clone, join, evalLeaf)
			}
			bTrue, bFalse := evalShortCircuitCond(info, aTrue, e.Y, true, false, clone, join, evalLeaf)
			return bTrue, join(aFalse, bFalse)
		case token.LOR:
			aTrue, aFalse := evalShortCircuitCond(info, in, e.X, localUncond, dominates, clone, join, evalLeaf)
			if val, isConst := boolConstValue(info, e.X); isConst {
				if val {
					return aTrue, aFalse
				}
				return evalShortCircuitCond(info, aFalse, e.Y, localUncond, dominates, clone, join, evalLeaf)
			}
			bTrue, bFalse := evalShortCircuitCond(info, aFalse, e.Y, true, false, clone, join, evalLeaf)
			return join(aTrue, bTrue), bFalse
		case token.EQL, token.NEQ:
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				oTrue, oFalse := evalShortCircuitCond(info, in, other, localUncond, dominates, clone, join, evalLeaf)
				if (e.Op == token.EQL) == val {
					return oTrue, oFalse
				}
				return oFalse, oTrue
			}
		}
	}
	return evalLeaf(in, expr, localUncond, dominates)
}

func propagateMapCondPairs(
	paths *pathTable,
	pkgNonNilVars map[*types.Var]string,
	eqAliases eqPartition,
	eqPairs, uneqPairs [][2]guardPath,
	indepNonNil, nonNilPaths, knownNilPaths, impliedNonNil map[pathID]bool,
	markBaselineImplied bool,
) {
	if len(eqPairs) == 0 && len(uneqPairs) == 0 {
		return
	}
	markIndep := func(gp guardPath) bool {
		changed := false
		for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(gp)) {
			if !indepNonNil[mid] || !nonNilPaths[mid] || !impliedNonNil[mid] {
				indepNonNil[mid] = true
				nonNilPaths[mid] = true
				delete(knownNilPaths, mid)
				impliedNonNil[mid] = true
				changed = true
			}
		}
		return changed
	}
	markBaseline := func(gp guardPath) bool {
		changed := false
		for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(gp)) {
			if !nonNilPaths[mid] || (markBaselineImplied && !impliedNonNil[mid]) {
				nonNilPaths[mid] = true
				delete(knownNilPaths, mid)
				if markBaselineImplied {
					impliedNonNil[mid] = true
				}
				changed = true
			}
		}
		return changed
	}
	markKnownNil := func(gp guardPath) bool {
		changed := false
		for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(gp)) {
			if !knownNilPaths[mid] && !nonNilPaths[mid] {
				knownNilPaths[mid] = true
				changed = true
			}
		}
		return changed
	}
	changed := true
	for changed {
		changed = false
		indepKnown := knownNonNilFromMap(paths, indepNonNil, pkgNonNilVars, eqAliases)
		baselineKnown := knownNonNilFromMap(paths, nonNilPaths, pkgNonNilVars, eqAliases)
		knownNil := knownNilFromMap(paths, knownNilPaths, eqAliases)
		for _, pair := range uneqPairs {
			if knownNil != nil && knownNil(pair[0]) && !indepKnown(pair[1]) && markIndep(pair[1]) {
				changed = true
			}
			if knownNil != nil && knownNil(pair[1]) && !indepKnown(pair[0]) && markIndep(pair[0]) {
				changed = true
			}
		}
		for _, pair := range eqPairs {
			aIndep, bIndep := indepKnown(pair[0]), indepKnown(pair[1])
			if aIndep && !bIndep && markIndep(pair[1]) {
				changed = true
				continue
			}
			if bIndep && !aIndep && markIndep(pair[0]) {
				changed = true
				continue
			}
			aBase, bBase := baselineKnown(pair[0]), baselineKnown(pair[1])
			if aBase && !bBase && markBaseline(pair[1]) {
				changed = true
				continue
			}
			if bBase && !aBase && markBaseline(pair[0]) {
				changed = true
				continue
			}
			if knownNil != nil {
				aNil, bNil := knownNil(pair[0]), knownNil(pair[1])
				if aNil && !bNil && markKnownNil(pair[1]) {
					changed = true
				} else if bNil && !aNil && markKnownNil(pair[0]) {
					changed = true
				}
			}
		}
	}
}

func (c *postUseCollector) evalPostCond(
	in *postFlowState,
	cond ast.Expr,
	localUncond, dominates, evalExpr bool,
) (whenTrue, whenFalse *postFlowState) {
	tState, fState := c.evalPostCondBranch(postCondBranchState{state: in.clone()}, cond, localUncond, dominates, evalExpr)
	return tState.state, fState.state
}

func (c *postUseCollector) evalPostCondBranch(
	in postCondBranchState,
	cond ast.Expr,
	localUncond, dominates, evalExpr bool,
) (whenTrue, whenFalse postCondBranchState) {
	info := c.ctx.pkg.TypesInfo
	return evalShortCircuitCond(
		info,
		in,
		cond,
		localUncond,
		dominates,
		func(s postCondBranchState) postCondBranchState { return s.clone() },
		func(a, b postCondBranchState) postCondBranchState { return joinPostCondBranchStates(c.ctx.paths, a, b) },
		func(cur postCondBranchState, expr ast.Expr, lu, dom bool) (postCondBranchState, postCondBranchState) {
			// Atomic sub-expression: apply side effects FIRST, then leaf refinements.
			base := cur.clone()
			if evalExpr {
				branchErrorsAs := collectBranchControlledErrorsAsCalls(info, expr)
				c.collectExprWithSkip(expr, lu, dom, base.state, false, branchErrorsAs)
				if (len(base.eqPairs) > 0 || len(base.uneqPairs) > 0) && condLeafHasPotentialCall(info, expr, branchErrorsAs) {
					base.eqPairs = nil
					base.uneqPairs = nil
				}
			}
			tState := base.clone()
			c.applyAtomicCondToPostState(&tState, expr, true)
			fState := base.clone()
			c.applyAtomicCondToPostState(&fState, expr, false)
			return tState, fState
		},
	)
}

func (c *postUseCollector) applyAtomicCondToPostState(st *postCondBranchState, cond ast.Expr, condTrue bool) {
	info := c.ctx.pkg.TypesInfo
	state := st.state
	eqL := eqLookupFromPartition(state.eqAliases)
	indepKnown := knownNonNilFromMap(c.ctx.paths, state.indepNonNil, c.ctx.pkgNonNilVars, state.eqAliases)
	knownNil := knownNilFromMap(c.ctx.paths, state.knownNilPaths, state.eqAliases)
	impliedNonNil := make(map[pathID]bool)
	for _, gp := range collectCondImpliedPathsWithKnown(info, cond, condTrue, true, c.ctx.paths, state.boolNilLinks, indepKnown, knownNil, eqL) {
		for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, c.ctx.paths.intern(gp)) {
			impliedNonNil[mid] = true
		}
	}
	if len(state.errLinks) > 0 {
		if errVars := collectCondImpliedErrNilVars(info, cond, condTrue, state.boolNilLinks); len(errVars) > 0 {
			for id, ev := range state.errLinks {
				if slices.Contains(errVars, ev) {
					for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, id) {
						impliedNonNil[mid] = true
					}
				}
			}
		}
	}
	mayMatchDirectErrorsAs := collectCondMayMatchErrorsAsTargets(info, cond, condTrue, nil)
	mayMatchAllErrorsAs := collectCondMayMatchErrorsAsTargets(info, cond, condTrue, state.boolNilLinks)
	impliedErrorsAs := collectCondImpliedErrorsAsTargets(info, cond, condTrue, state.boolNilLinks)

	// Update independent non-nil map FIRST (on a clone of errLinks/eqAliases/knownNilPaths so
	// baseline update sees the identical pre-condition links), then update baseline.
	indepErrLinks := maps.Clone(state.errLinks)
	indepEq := state.eqAliases.clone()
	indepKnownNil := maps.Clone(state.knownNilPaths)
	applyCondNonNilPaths(info, c.ctx.paths, cond, condTrue, state.indepNonNil, indepKnownNil, state.boolNilLinks, indepErrLinks, &indepEq, c.ctx.pkgNonNilVars)
	applyCondNonNilPaths(info, c.ctx.paths, cond, condTrue, state.nonNilPaths, state.knownNilPaths, state.boolNilLinks, state.errLinks, &state.eqAliases, c.ctx.pkgNonNilVars)

	for _, ptrVar := range mayMatchAllErrorsAs {
		c.invalidateStrictSubPathsByVar(ptrVar, state)
		st.eqPairs = filterCondPairsForVar(st.eqPairs, ptrVar)
		st.uneqPairs = filterCondPairsForVar(st.uneqPairs, ptrVar)
	}
	for _, ptrVar := range mayMatchDirectErrorsAs {
		killBoolNilLinksForVar(c.ctx.paths, ptrVar, state.boolNilLinks)
	}
	for _, ptrVar := range impliedErrorsAs {
		impliedNonNil[c.ctx.paths.bareVar(ptrVar)] = true
	}
	if pairs := collectCondEqualPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		st.eqPairs = appendUniqueCondPairs(st.eqPairs, pairs)
	}
	if pairs := collectCondUnequalPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		st.uneqPairs = appendUniqueCondPairs(st.uneqPairs, pairs)
	}
	propagateMapCondPairs(
		c.ctx.paths, c.ctx.pkgNonNilVars, state.eqAliases,
		st.eqPairs, st.uneqPairs,
		state.indepNonNil, state.nonNilPaths, state.knownNilPaths, impliedNonNil,
		false,
	)
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.isLiveStoppedForJoin() && impliedNonNil[c.ctx.paths.intern(a.path)] {
				a.reassignedRaw = false
			}
			continue
		}
		for j, pref := range a.prefixes {
			if !a.prefixSafe[j] && impliedNonNil[c.ctx.paths.intern(pref)] {
				a.prefixSafe[j] = true
			}
		}
		if impliedNonNil[c.ctx.paths.intern(a.path)] {
			a.stopped = true
			a.stopReason = aliasStoppedByGuard
			a.reassignedRaw = false
		}
	}
}

func (c *postUseCollector) applyCondToState(info *types.Info, cond ast.Expr, condTrue bool, state *postFlowState) {
	tState, fState := c.evalPostCond(state, cond, true, false, false)
	if condTrue {
		*state = *tState
	} else {
		*state = *fState
	}
}

func (c *postUseCollector) needsPostStopFlowTracking(dominates bool, state *postFlowState) bool {
	if state == nil || !state.allStopped() {
		return false
	}
	if dominates && len(c.breakStack) == 0 && len(c.continueStack) == 0 && len(c.ctx.enclosingFrames) == 0 {
		return false
	}
	for _, a := range state.aliases {
		if a.isLiveStoppedForJoin() {
			return true
		}
	}
	return false
}

func (c *postUseCollector) shouldStopCollecting(dominates bool, state *postFlowState) bool {
	return state.allStopped() && !c.needsPostStopFlowTracking(dominates, state)
}

func (c *postUseCollector) collectStmtList(stmts []ast.Stmt, dominates bool, state *postFlowState) bool {
	if c.shouldStopCollecting(dominates, state) {
		c.recordSkippedUseReason(stmts, state)
		c.recordStoppedEscapingBranches(stmts, state)
		return true
	}
	for i, stmt := range stmts {
		if c.stopAtStmt != nil && stmt == c.stopAtStmt {
			state.markAllStopped()
			return true
		}
		if c.collectStmt(stmt, dominates, state) || c.shouldStopCollecting(dominates, state) {
			rest := stmts[i+1:]
			if len(rest) > 0 {
				if !stmtExitsEarly(c.ctx.pkg.TypesInfo, stmt) {
					c.recordSkippedUseReason(rest, state)
					c.recordStoppedEscapingBranches(rest, state)
				}
				if c.curScope != nil && c.curScope.hasGoto && stmtListHasGotoTargetLabel(rest, c.curScope) {
					c.sawUntrackedControlFlow = true
				}
			}
			return true
		}
	}
	return c.shouldStopCollecting(dominates, state)
}

func (c *postUseCollector) collectStmt(stmt ast.Stmt, dominates bool, state *postFlowState) bool {
	return c.collectStmtWithLabel(stmt, dominates, state, "")
}

func (c *postUseCollector) collectStmtWithLabel(stmt ast.Stmt, dominates bool, state *postFlowState, label string) bool {
	if stmt == nil || c.shouldStopCollecting(dominates, state) {
		return c.shouldStopCollecting(dominates, state)
	}
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return c.collectStmtList(s.List, dominates, state)
	case *ast.IfStmt, *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt, *ast.LabeledStmt:
		return c.collectControlFlowStmt(s, dominates, state, label)
	default:
		return c.collectSimpleStmt(s, dominates, state)
	}
}

func (c *postUseCollector) collectControlFlowStmt(stmt ast.Stmt, dominates bool, state *postFlowState, label string) bool {
	info := c.ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.IfStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, state) {
			return true
		}
		if exprMayPanic(info, s.Cond) {
			c.recordExplicitRecoverPrePanic(state)
		}
		thenState, elseState := c.evalPostCond(state, s.Cond, true, dominates, true)
		if s.Body != nil {
			if c.shouldStopCollecting(false, thenState) {
				c.recordSkippedUseReason(s.Body.List, thenState)
				c.recordStoppedEscapingBranches(s.Body.List, thenState)
			} else {
				c.collectStmtList(s.Body.List, false, thenState)
			}
		}
		if s.Else != nil {
			if c.shouldStopCollecting(false, elseState) {
				c.recordSkippedUseReason([]ast.Stmt{s.Else}, elseState)
				c.recordStoppedEscapingBranches([]ast.Stmt{s.Else}, elseState)
			} else {
				c.collectStmt(s.Else, false, elseState)
			}
		}
		thenExits := blockExitsEarly(info, s.Body)
		elseExits := s.Else != nil && stmtExitsEarly(info, s.Else)
		switch {
		case thenExits && elseExits:
			state.markAllStopped()
			return true
		case thenExits && !elseExits:
			*state = *elseState
		case elseExits && !thenExits:
			*state = *thenState
		default:
			*state = *joinPostFlowState(c.ctx.paths, thenState, elseState)
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.ForStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, state) {
			return true
		}
		loopClosures, loopAddrs := collectScopedClosuresAndAddrs(c.ctx, s, state.closures, state.addrAliases)
		bodyState := state.clone()
		bodyState.closures = loopClosures
		bodyState.addrAliases = loopAddrs
		head := c.computeLoopHeadState(s, bodyState, false)
		head.applyTo(bodyState)
		// Flow-sensitive back-edge invalidation across Cond, Body, and Post.
		sim := c.applyLoopBackEdgeInvalidation(s, label, bodyState, head)

		alwaysEnters := s.Cond == nil
		if !alwaysEnters {
			if val, isConst := boolConstValue(info, s.Cond); isConst && val {
				alwaysEnters = true
			}
		}
		var breakCol *postBreakCollector
		if alwaysEnters {
			breakCol = &postBreakCollector{}
		}
		contCol := &postBreakCollector{}
		c.activeLoops[s] = true
		c.breakStack = append(c.breakStack, postBreakTarget{label: label, collector: breakCol})
		c.continueStack = append(c.continueStack, postBreakTarget{label: label, collector: contCol})
		condStopped := false
		if s.Cond != nil {
			if exprMayPanic(info, s.Cond) {
				c.recordExplicitRecoverPrePanic(bodyState)
			}
			condTrue, condFalse := c.evalPostCond(bodyState, s.Cond, true, dominates, true)
			condMerged := joinPostFlowState(c.ctx.paths, condTrue, condFalse)
			for i := range state.aliases {
				if i < len(condMerged.aliases) && condMerged.aliases[i].stopped {
					state.aliases[i].stopped = true
					if state.aliases[i].stopReason == aliasNotStopped {
						state.aliases[i].stopReason = condMerged.aliases[i].stopReason
					}
					if condMerged.aliases[i].reassignedRaw {
						state.aliases[i].reassignedRaw = true
					}
				}
			}
			condStopped = c.shouldStopCollecting(dominates, condMerged)
			bodyState = condTrue
		}
		if !condStopped {
			if c.shouldStopCollecting(false, bodyState) {
				if s.Body != nil {
					c.recordSkippedUseReason(s.Body.List, bodyState)
				}
				if s.Post != nil {
					c.recordSkippedUseReason([]ast.Stmt{s.Post}, bodyState)
				}
			} else {
				if s.Body != nil {
					if c.iifeReturnExits != nil && blockCanBackEdge(info, s.Body) {
						c.latchLoopRecoverDefers(s.Body)
					}
					c.collectStmtList(s.Body.List, false, bodyState)
				}
				if s.Post != nil {
					var postEntries []*postFlowState
					if s.Body == nil || !stmtListExitsEarly(info, s.Body.List) {
						postEntries = append(postEntries, bodyState)
					}
					postEntries = append(postEntries, contCol.states...)
					if len(postEntries) > 0 {
						postState := joinPostFlowStates(c.ctx.paths, postEntries)
						if c.shouldStopCollecting(false, postState) {
							c.recordSkippedUseReason([]ast.Stmt{s.Post}, postState)
						} else {
							c.collectStmt(s.Post, false, postState)
						}
					}
				}
			}
		}
		c.continueStack = c.continueStack[:len(c.continueStack)-1]
		c.breakStack = c.breakStack[:len(c.breakStack)-1]
		delete(c.activeLoops, s)
		if condStopped {
			return c.shouldStopCollecting(dominates, state)
		}
		if alwaysEnters && (c.curScope == nil || !c.curScope.hasGoto) {
			if len(breakCol.states) == 0 {
				for i := range state.aliases {
					state.aliases[i].stopped = true
					state.aliases[i].stopReason = aliasStoppedByExit
					state.aliases[i].reassignedRaw = false
				}
				return true
			}
			joined := joinPostFlowStates(c.ctx.paths, breakCol.states)
			joined.closures = loopClosures
			joined.addrAliases = loopAddrs
			if sim != nil {
				applyLoopDirtyToState(sim.breakEdge, joined)
			}
			*state = *joined
			return c.shouldStopCollecting(dominates, state)
		}
		state.closures = loopClosures
		state.addrAliases = loopAddrs
		if sim != nil {
			c.applyPostLoopDirtyToState(s, sim, state, head)
		} else {
			c.applyNodeInvalidationToState(s.Cond, state, false, false, nil, nil)
			c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
			c.applyNodeInvalidationToState(s.Post, state, false, false, nil, nil)
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.RangeStmt:
		if !isUnevaluatedRangeExpr(info, s) {
			if exprMayPanic(info, s.X) || rangeExprIsPanickingArrayPtr(info, s) {
				c.recordExplicitRecoverPrePanic(state)
			}
			if c.collectExpr(s.X, true, dominates, state, false) {
				return true
			}
			c.collectRangeArrayTarget(s, dominates, state)
			if c.shouldStopCollecting(dominates, state) {
				return true
			}
		}
		loopClosures, loopAddrs := collectScopedClosuresAndAddrs(c.ctx, s, state.closures, state.addrAliases)
		bodyState := state.clone()
		bodyState.closures = loopClosures
		bodyState.addrAliases = loopAddrs
		postHead := c.computeLoopHeadState(s, bodyState, false)
		bodyHead := c.computeLoopHeadState(s, bodyState, true)
		bodyHead.applyTo(bodyState)
		rangeValAllNonNil := c.isRangeSourceAllElemsNonNil(s.X, state.nonNilPaths, bodyHead.allElemsNonNil)
		c.applyRangeHeaderInvalidation(s, bodyState, rangeValAllNonNil)
		sim := c.applyLoopBackEdgeInvalidation(s, label, bodyState, bodyHead)
		// Policy [R-JOIN] / F2-23: entering `for range m` proves the map base m
		// (and any path must-equal to m at loop entry, including prefix aliases)
		// non-nil inside the loop body independently of any pre-loop nil guard on m.
		// Run AFTER applyLoopBackEdgeInvalidation so post-loop invalidations (e.g.
		// `m = nil` inside the loop before a post-loop write) are still tracked in
		// `sim`, and leave post-loop `state` unstopped because a nil map runs 0 times.
		if mapPath, st := resolveGuardPath(info, s.X); st == pathOK && mapPath.isMap {
			for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, c.ctx.paths.intern(mapPath)) {
				mp := c.ctx.paths.get(mid)
				for i := range bodyState.aliases {
					if bodyState.aliases[i].path.equal(mp) {
						if !bodyState.aliases[i].stopped {
							bodyState.aliases[i].stopped = true
							bodyState.aliases[i].stopReason = aliasStoppedByGuard
							bodyState.aliases[i].reassignedRaw = false
						} else if bodyState.aliases[i].isLiveStoppedForJoin() {
							bodyState.aliases[i].reassignedRaw = false
						}
					}
				}
			}
		}
		// Policy [R-COPY] / F2-09: ranging over an all-non-nil composite literal
		// (or tracked container with allElemsNonNil) proves the range value
		// variable non-nil on every iteration entry.
		if rangeValAllNonNil && s.Value != nil {
			if vp, st := resolveGuardPath(info, s.Value); st == pathOK {
				vid := c.ctx.paths.intern(vp)
				bodyState.nonNilPaths[vid] = true
				bodyState.indepNonNil[vid] = true
				delete(bodyState.knownNilPaths, vid)
				for i := range bodyState.aliases {
					if bodyState.aliases[i].path.equal(vp) {
						if !bodyState.aliases[i].stopped {
							bodyState.aliases[i].stopped = true
							bodyState.aliases[i].stopReason = aliasStoppedByReassign
							bodyState.aliases[i].reassignedRaw = false
						} else if bodyState.aliases[i].isLiveStoppedForJoin() {
							bodyState.aliases[i].reassignedRaw = false
						}
					}
				}
			}
		}

		c.activeLoops[s] = true
		c.breakStack = append(c.breakStack, postBreakTarget{label: label})
		c.continueStack = append(c.continueStack, postBreakTarget{label: label})
		if c.shouldStopCollecting(false, bodyState) {
			if s.Key != nil {
				c.recordSkippedExprUseReason(s.Key, bodyState)
			}
			if s.Body != nil {
				c.recordSkippedUseReason(s.Body.List, bodyState)
			}
		} else if c.collectExpr(s.Key, true, false, bodyState, false) {
			if s.Body != nil {
				c.recordSkippedUseReason(s.Body.List, bodyState)
			}
		} else if s.Body != nil {
			if assignLHSMayPanic(info, s.Key) || assignLHSMayPanic(info, s.Value) {
				c.recordExplicitRecoverPrePanic(bodyState)
			}
			if c.iifeReturnExits != nil && blockCanBackEdge(info, s.Body) {
				c.latchLoopRecoverDefers(s.Body)
			}
			c.collectStmtList(s.Body.List, false, bodyState)
		}
		c.continueStack = c.continueStack[:len(c.continueStack)-1]
		c.breakStack = c.breakStack[:len(c.breakStack)-1]
		delete(c.activeLoops, s)
		state.closures = loopClosures
		state.addrAliases = loopAddrs
		if sim != nil {
			c.applyPostLoopDirtyToState(s, sim, state, postHead)
		} else {
			c.applyRangeHeaderInvalidation(s, state, rangeValAllNonNil)
			c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.SwitchStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, state) {
			return true
		}
		if exprMayPanic(info, s.Tag) {
			c.recordExplicitRecoverPrePanic(state)
		}
		if c.collectExpr(s.Tag, true, dominates, state, false) {
			return true
		}
		if s.Body != nil {
			col := &postBreakCollector{}
			c.breakStack = append(c.breakStack, postBreakTarget{label: label, collector: col})
			surviving, remaining, hasDefault := c.collectSwitchClauses(s.Tag, s.Body.List, state)
			c.breakStack = c.breakStack[:len(c.breakStack)-1]
			if c.curScope != nil && c.curScope.hasGoto && hasSwitchBreak(s.Body) {
				c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
			} else {
				surviving = append(surviving, col.states...)
				if !hasDefault {
					surviving = append(surviving, remaining)
				}
				if len(surviving) == 0 {
					state.markAllStopped()
					return true
				}
				*state = *joinPostFlowStates(c.ctx.paths, surviving)
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.TypeSwitchStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, state) {
			return true
		}
		if s.Assign != nil {
			if typeSwitchAssignMayPanic(info, s.Assign) {
				c.recordExplicitRecoverPrePanic(state)
			}
			if c.collectStmt(s.Assign, dominates, state) {
				return true
			}
		}
		if s.Body != nil {
			col := &postBreakCollector{}
			c.breakStack = append(c.breakStack, postBreakTarget{label: label, collector: col})
			var surviving []*postFlowState
			hasDefault := false
			for _, item := range s.Body.List {
				cc, ok := item.(*ast.CaseClause)
				if !ok {
					continue
				}
				if len(cc.List) == 0 {
					hasDefault = true
				}
				caseState := state.clone()
				c.collectStmtList(cc.Body, false, caseState)
				if !stmtListExitsEarly(info, cc.Body) {
					surviving = append(surviving, caseState)
				}
			}
			c.breakStack = c.breakStack[:len(c.breakStack)-1]
			if c.curScope != nil && c.curScope.hasGoto && hasSwitchBreak(s.Body) {
				c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
			} else {
				surviving = append(surviving, col.states...)
				if !hasDefault {
					surviving = append(surviving, state.clone())
				}
				if len(surviving) == 0 {
					state.markAllStopped()
					return true
				}
				*state = *joinPostFlowStates(c.ctx.paths, surviving)
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.SelectStmt:
		if s.Body != nil {
			col := &postBreakCollector{}
			c.breakStack = append(c.breakStack, postBreakTarget{label: label, collector: col})
			var surviving []*postFlowState
			for _, item := range s.Body.List {
				if cc, ok := item.(*ast.CommClause); ok {
					commState := state.clone()
					if cc.Comm != nil {
						c.collectStmt(cc.Comm, false, commState)
					}
					c.collectStmtList(cc.Body, false, commState)
					if !stmtListExitsEarly(info, cc.Body) {
						surviving = append(surviving, commState)
					}
				}
			}
			c.breakStack = c.breakStack[:len(c.breakStack)-1]
			if c.curScope != nil && c.curScope.hasGoto && hasSwitchBreak(s.Body) {
				c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
			} else {
				surviving = append(surviving, col.states...)
				if len(surviving) == 0 {
					state.markAllStopped()
					return true
				}
				*state = *joinPostFlowStates(c.ctx.paths, surviving)
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.LabeledStmt:
		lbl := ""
		if s.Label != nil {
			lbl = s.Label.Name
		}
		if c.curScope != nil && c.curScope.isGotoTargetLabel(lbl) {
			c.sawUntrackedControlFlow = true
			for i := range state.aliases {
				if state.aliases[i].isLiveStoppedForJoin() {
					state.aliases[i].reassignedRaw = true
				}
			}
			state.markAllStopped()
			return true
		}
		labelDominates := dominates && (c.curScope == nil || !c.curScope.hasGoto)
		return c.collectStmtWithLabel(s.Stmt, labelDominates, state, lbl)
	}
	return false
}

func (c *postUseCollector) collectRangeArrayTarget(s *ast.RangeStmt, dominates bool, state *postFlowState) {
	info := c.ctx.pkg.TypesInfo
	matched := false
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.path.isMap {
			continue
		}
		if a.stopped {
			if isPanickingArrayRange(info, s, a.path) {
				c.noteStoppedAliasUse(a)
			}
			continue
		}
		if isPanickingArrayRange(info, s, a.path) {
			c.recordAliasUse(a, s.Pos(), s.X.Pos(), true, true, dominates)
			matched = true
		}
	}
	if !matched {
		if gp, st := resolveGuardPath(info, s.X); st == pathOK && !gp.isMap && isPanickingArrayRange(info, s, gp) {
			if !c.ctx.isPosNoLintSuppressed(s.Pos()) && !c.ctx.isPosNoLintSuppressed(s.X.Pos()) {
				c.tryAdvanceAllPrefixes(state, gp)
			}
		}
	}
}

func (c *postUseCollector) collectSwitchClauses(
	tag ast.Expr,
	stmts []ast.Stmt,
	baseState *postFlowState,
) (surviving []*postFlowState, remaining *postFlowState, hasDefault bool) {
	info := c.ctx.pkg.TypesInfo

	// Pass 1: evaluate non-default case expressions strictly top-to-bottom and
	// left-to-right (Go spec), threading unconditional dereferences and negated
	// conditions into remaining so later case expressions and default clauses
	// observe Policy §5 propagation from earlier case expressions.
	remaining = baseState.clone()
	caseEntries := make(map[int]*postFlowState, len(stmts))
	for idx, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok || len(cc.List) == 0 {
			continue
		}
		allMatchState := make([]*postFlowState, 0, len(cc.List))
		for _, expr := range cc.List {
			if exprMayPanic(info, expr) {
				c.recordExplicitRecoverPrePanic(remaining)
			}
			if tag == nil {
				exprState, nextRemaining := c.evalPostCond(remaining, expr, true, false, true)
				allMatchState = append(allMatchState, exprState)
				remaining = nextRemaining
				continue
			}
			c.collectExprWithSkip(expr, true, false, remaining, false, nil)
			exprState := remaining.clone()
			cond := switchCaseCondExpr(tag, expr)
			c.applyCondToState(info, cond, true, exprState)
			allMatchState = append(allMatchState, exprState)
			c.applyCondToState(info, cond, false, remaining)
		}
		if len(allMatchState) > 0 {
			caseEntries[idx] = joinPostFlowStates(c.ctx.paths, allMatchState)
		}
	}

	var prevFallthrough *postFlowState
	for idx, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}

		var caseState *postFlowState
		if len(cc.List) == 0 {
			hasDefault = true
			caseState = remaining.clone()
		} else if entry := caseEntries[idx]; entry != nil {
			caseState = entry
		} else {
			caseState = baseState.clone()
		}

		if prevFallthrough != nil {
			caseState = joinPostFlowState(c.ctx.paths, caseState, prevFallthrough)
		}

		if c.shouldStopCollecting(false, caseState) {
			c.recordSkippedUseReason(cc.Body, caseState)
		} else {
			c.collectStmtList(cc.Body, false, caseState)
		}

		if !stmtListExitsEarly(info, cc.Body) && caseClauseEndsWithFallthrough(cc.Body) {
			prevFallthrough = caseState
			continue
		}
		prevFallthrough = nil
		if !stmtListExitsEarly(info, cc.Body) {
			surviving = append(surviving, caseState)
		}
	}
	return surviving, remaining, hasDefault
}

func (c *postUseCollector) collectSimpleStmt(stmt ast.Stmt, dominates bool, state *postFlowState) bool {
	info := c.ctx.pkg.TypesInfo
	if c.iifeReturnExits != nil && c.iifeHasExplicitRecover && simpleStmtMayPanic(info, stmt) {
		c.recordExplicitRecoverPrePanic(state)
	}
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		for i, rhs := range s.Rhs {
			if c.collectExpr(rhs, true, dominates, state, false) {
				return true
			}
			if len(s.Lhs) == len(s.Rhs) && isEscapingAssignLHS(s.Lhs[i]) {
				c.applyStorageEscapeInvalidation(rhs, state)
			}
		}

		isDirect := (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs)
		var derivedAliases []trackedAlias
		var rhsClosures [][]*ast.FuncLit
		var rhsAddrs [][]pathID
		var rhsFlowNonNil []bool
		var rhsIndepNonNil []bool
		var rhsKnownNil []bool
		var preBoolLinks map[*types.Var]*boolGuardLink
		var preIndepKnown func(guardPath) bool
		var preKnownNil func(guardPath) bool
		preEq := state.eqAliases.clone()
		var eqBindings []directCopyEqBinding
		if isDirect {
			derivedAliases = c.deriveTrackedAliases(s.Lhs, s.Rhs, state)
			rhsClosures, rhsAddrs = c.snapshotPostAssignClosuresAndAddrs(s.Rhs, state)
			rhsFlowNonNil = make([]bool, len(s.Rhs))
			rhsIndepNonNil = make([]bool, len(s.Rhs))
			rhsKnownNil = make([]bool, len(s.Rhs))
			for i, rhs := range s.Rhs {
				rhsFlowNonNil[i] = c.isExprFlowNonNil(rhs, state.nonNilPaths)
				rhsIndepNonNil[i] = c.isExprFlowNonNil(rhs, state.indepNonNil)
				rhsKnownNil[i] = c.isExprFlowKnownNil(rhs, state.knownNilPaths)
			}
			preBoolLinks = maps.Clone(state.boolNilLinks)
			preIndepKnown = knownNonNilFromMap(c.ctx.paths, state.indepNonNil, c.ctx.pkgNonNilVars, preEq)
			preKnownNil = knownNilFromMap(c.ctx.paths, state.knownNilPaths, preEq)
			eqBindings = collectDirectCopyEqBindings(
				info, c.curScope, c.ctx.paths, preEq, s.Lhs, s.Rhs,
				func(id pathID) []pathID { return eqPartitionSorted(preEq, id) },
				nil,
			)
		}

		for i, lhs := range s.Lhs {
			if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
				if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
					mapPrefixesSafe := c.allStrictPointerPrefixesSafeInPostState(mapPath, state)
					for j := range state.aliases {
						a := &state.aliases[j]
						if !a.path.isMap || !a.path.equal(mapPath) {
							continue
						}
						if a.stopped {
							c.noteStoppedAliasUse(a)
							continue
						}
						c.recordAliasUse(a, idx.Pos(), idx.Lbrack, true, true, dominates)
					}
					if c.shouldStopCollecting(dominates, state) {
						return true
					}
					if c.collectExpr(idx.X, true, dominates, state, false) {
						return true
					}
					if c.collectExpr(idx.Index, true, dominates, state, false) {
						return true
					}
					if mapPrefixesSafe && !c.ctx.isPosNoLintSuppressed(idx.Pos()) {
						mid := c.ctx.paths.intern(mapPath)
						state.nonNilPaths[mid] = true
						delete(state.knownNilPaths, mid)
						if state.findAlias(mapPath) < 0 {
							state.indepNonNil[mid] = true
						}
					}
					var rhsExpr ast.Expr
					rhsNonNil := false
					rhsIndep := false
					rhsNil := false
					if isDirect {
						rhsExpr = s.Rhs[i]
						rhsNonNil = rhsFlowNonNil[i]
						rhsIndep = rhsIndepNonNil[i]
						rhsNil = rhsKnownNil[i]
					}
					c.applyPostAssignLHS(lhs, rhsExpr, rhsNonNil, rhsIndep, rhsNil, preEq, state)
					continue
				}
			}
			if c.collectExpr(lhs, true, dominates, state, false) {
				return true
			}
			var rhsExpr ast.Expr
			rhsNonNil := false
			rhsIndep := false
			rhsNil := false
			if isDirect {
				rhsExpr = s.Rhs[i]
				rhsNonNil = rhsFlowNonNil[i]
				rhsIndep = rhsIndepNonNil[i]
				rhsNil = rhsKnownNil[i]
			}
			c.applyPostAssignLHS(lhs, rhsExpr, rhsNonNil, rhsIndep, rhsNil, preEq, state)
		}

		if isDirect {
			c.applyPostAssignClosuresAndAddrs(s.Lhs, s.Rhs, preEq, rhsClosures, rhsAddrs, state)
			recordBoolNilLinksForDirectAssignWithKnown(info, c.curScope, c.ctx.paths, preEq, s.Lhs, s.Rhs, preBoolLinks, preIndepKnown, preKnownNil, &state.boolNilLinks)
			applyDirectCopyEqBindings(info, c.curScope, c.ctx.paths, preEq, s.Lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
				linkEqPartitionGroupWithOrigins(&state.eqAliases, group, origins, preEq)
			})
			for _, da := range derivedAliases {
				if state.findAlias(da.path) < 0 {
					state.aliases = append(state.aliases, da)
				}
			}
		} else if len(s.Lhs) >= 2 && len(s.Rhs) == 1 {
			recordMultiReturnErrLinks(info, c.ctx.paths, preEq, s.Lhs, s.Rhs, &state.errLinks)
			if len(s.Lhs) == 2 {
				recordMapCommaOkBoolLink(info, c.curScope, c.ctx.paths, preEq, s.Lhs, s.Rhs, &state.boolNilLinks)
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.IncDecStmt:
		preEq := state.eqAliases.clone()
		if idx, ok := unwrapParens(s.X).(*ast.IndexExpr); ok {
			if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
				mapPrefixesSafe := c.allStrictPointerPrefixesSafeInPostState(mapPath, state)
				for j := range state.aliases {
					a := &state.aliases[j]
					if !a.path.isMap || !a.path.equal(mapPath) {
						continue
					}
					if a.stopped {
						c.noteStoppedAliasUse(a)
						continue
					}
					c.recordAliasUse(a, idx.Pos(), idx.Lbrack, true, true, dominates)
				}
				if c.shouldStopCollecting(dominates, state) {
					return true
				}
				if c.collectExpr(idx.X, true, dominates, state, false) {
					return true
				}
				if c.collectExpr(idx.Index, true, dominates, state, false) {
					return true
				}
				if mapPrefixesSafe && !c.ctx.isPosNoLintSuppressed(idx.Pos()) {
					mid := c.ctx.paths.intern(mapPath)
					state.nonNilPaths[mid] = true
					delete(state.knownNilPaths, mid)
					if state.findAlias(mapPath) < 0 {
						state.indepNonNil[mid] = true
					}
				}
				c.applyPostAssignLHS(s.X, nil, false, false, false, preEq, state)
				return c.shouldStopCollecting(dominates, state)
			}
		}
		if c.collectExpr(s.X, true, dominates, state, false) {
			return true
		}
		c.applyPostAssignLHS(s.X, nil, false, false, false, preEq, state)
		return c.shouldStopCollecting(dominates, state)

	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return false
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			if len(vs.Values) == 0 {
				for _, name := range vs.Names {
					if v, ok := isPtrOrMapVar(info, name); ok {
						state.knownNilPaths[c.ctx.paths.bareVar(v)] = true
					}
				}
				continue
			}
			for _, val := range vs.Values {
				if c.collectExpr(val, true, dominates, state, false) {
					return true
				}
			}
			if len(vs.Names) == len(vs.Values) && len(vs.Values) > 0 {
				preBoolLinks := maps.Clone(state.boolNilLinks)
				preEq := state.eqAliases.clone()
				preIndepKnown := knownNonNilFromMap(c.ctx.paths, state.indepNonNil, c.ctx.pkgNonNilVars, preEq)
				preKnownNil := knownNilFromMap(c.ctx.paths, state.knownNilPaths, preEq)
				lhs := make([]ast.Expr, len(vs.Names))
				rhsNonNil := make([]bool, len(vs.Values))
				rhsIndep := make([]bool, len(vs.Values))
				rhsNil := make([]bool, len(vs.Values))
				for i, name := range vs.Names {
					lhs[i] = name
					rhsNonNil[i] = c.isExprFlowNonNil(vs.Values[i], state.nonNilPaths)
					rhsIndep[i] = c.isExprFlowNonNil(vs.Values[i], state.indepNonNil)
					rhsNil[i] = c.isExprFlowKnownNil(vs.Values[i], state.knownNilPaths)
				}
				eqBindings := collectDirectCopyEqBindings(
					info, c.curScope, c.ctx.paths, preEq, lhs, vs.Values,
					func(id pathID) []pathID { return eqPartitionSorted(preEq, id) },
					nil,
				)
				derived := c.deriveTrackedAliases(lhs, vs.Values, state)
				rhsClosures, rhsAddrs := c.snapshotPostAssignClosuresAndAddrs(vs.Values, state)
				c.applyPostAssignClosuresAndAddrs(lhs, vs.Values, preEq, rhsClosures, rhsAddrs, state)
				for i, l := range lhs {
					if gp, st := resolveGuardPath(info, l); st == pathOK {
						id := c.ctx.paths.intern(gp)
						if rhsNonNil[i] {
							state.nonNilPaths[id] = true
						}
						if rhsIndep[i] {
							state.indepNonNil[id] = true
						}
						if rhsNil[i] && !rhsNonNil[i] {
							state.knownNilPaths[id] = true
						}
					}
					if lit := extractCompositeLit(info, vs.Values[i]); lit != nil {
						if bp, ok := structAssignTargetPath(info, l); ok {
							markCompositeLitNonNilPaths(info, c.ctx.paths, bp, lit, nil, state.nonNilPaths, nil)
							markCompositeLitNonNilPaths(info, c.ctx.paths, bp, lit, nil, state.indepNonNil, nil)
							markCompositeLitAllElemsNonNil(info, c.ctx.paths, bp, lit, nil, state.indepNonNil, state.allElemsNonNil)
						}
					}
				}
				recordBoolNilLinksForDirectAssignWithKnown(info, c.curScope, c.ctx.paths, preEq, lhs, vs.Values, preBoolLinks, preIndepKnown, preKnownNil, &state.boolNilLinks)
				applyDirectCopyEqBindings(info, c.curScope, c.ctx.paths, preEq, lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
					linkEqPartitionGroupWithOrigins(&state.eqAliases, group, origins, preEq)
				})
				for _, da := range derived {
					if state.findAlias(da.path) < 0 {
						state.aliases = append(state.aliases, da)
					}
				}
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.BranchStmt:
		lbl := ""
		if s.Label != nil {
			lbl = s.Label.Name
		}
		switch s.Tok {
		case token.BREAK:
			if !c.recordBreakState(s.Label, state) && !c.inClosure && stateCanContinueEnclosing(state) {
				c.escapingBreaks = append(c.escapingBreaks, escapingBranch{
					label:          lbl,
					state:          state.clone(),
					originFrameIdx: c.currentFrameIdx,
				})
			}
			state.markAllStopped()
			return true
		case token.CONTINUE:
			if !c.recordContinueState(s.Label, state) && !c.inClosure && stateCanContinueEnclosing(state) {
				c.escapingContinues = append(c.escapingContinues, escapingBranch{
					label:          lbl,
					state:          state.clone(),
					originFrameIdx: c.currentFrameIdx,
				})
			}
			state.markAllStopped()
			return true
		case token.GOTO:
			c.sawUntrackedControlFlow = true
			state.markAllStopped()
			return true
		}
		return false

	case *ast.ExprStmt:
		if kind, arg := matchTestifyRequireCall(info, s.X); kind == requireTrue || kind == requireFalse {
			if call, ok := unwrapParens(s.X).(*ast.CallExpr); ok {
				if c.collectExpr(call.Fun, true, dominates, state, false) {
					return true
				}
				for _, a := range call.Args {
					if a == arg {
						tState, fState := c.evalPostCond(state, arg, true, dominates, true)
						if kind == requireTrue {
							*state = *tState
						} else {
							*state = *fState
						}
						if c.shouldStopCollecting(dominates, state) {
							return true
						}
						continue
					}
					if c.collectExpr(a, true, dominates, state, false) {
						return true
					}
				}
				return c.shouldStopCollecting(dominates, state)
			}
		}
		if c.collectExpr(s.X, true, dominates, state, false) {
			return true
		}
		if isTerminatingCall(info, s.X) {
			if c.iifeReturnExits != nil && !c.iifeHasExplicitRecover && c.iifeHasRecoverDefer && isRecoverablePanicCall(info, s.X) {
				*c.iifeReturnExits = append(*c.iifeReturnExits, state.clone())
			}
			state.markAllStopped()
			return true
		}
		c.applyTestifyRequirePostCallState(s.X, state)
		return c.shouldStopCollecting(dominates, state)

	case *ast.ReturnStmt:
		for _, r := range s.Results {
			if c.collectExpr(r, true, dominates, state, false) {
				if c.iifeReturnExits != nil {
					*c.iifeReturnExits = append(*c.iifeReturnExits, state.clone())
				}
				return true
			}
			c.applyCallArgInvalidation(r, state)
		}
		if c.iifeReturnExits != nil {
			*c.iifeReturnExits = append(*c.iifeReturnExits, state.clone())
		}
		state.markAllStopped()
		return true

	case *ast.SendStmt:
		if c.collectExpr(s.Chan, true, dominates, state, false) {
			return true
		}
		if c.collectExpr(s.Value, true, dominates, state, false) {
			return true
		}
		c.recordPostSendClosuresAndAddrs(s.Chan, s.Value, state)
		c.applyStorageEscapeInvalidation(s.Value, state)
		return c.shouldStopCollecting(dominates, state)

	case *ast.DeferStmt:
		stopped := c.collectExpr(s.Call, true, dominates, state, true)
		if c.iifeDeferCalls != nil && s.Call != nil {
			*c.iifeDeferCalls = append(*c.iifeDeferCalls, s.Call)
			if deferCallMayRecover(c.ctx, c.curScope, s.Call) {
				c.iifeHasRecoverDefer = true
			}
			if deferCallVisiblyRecovers(c.ctx, c.curScope, s.Call) {
				c.iifeHasRecoverDefer = true
				c.iifeHasExplicitRecover = true
			}
		}
		return stopped

	case *ast.GoStmt:
		return c.collectExpr(s.Call, true, dominates, state, false)

	default:
		return false
	}
}

func (c *postUseCollector) deriveTrackedAliases(lhs, rhs []ast.Expr, state *postFlowState) []trackedAlias {
	info := c.ctx.pkg.TypesInfo
	var added []trackedAlias
	hasPath := func(p guardPath) bool {
		if state.findAlias(p) >= 0 {
			return true
		}
		for _, a := range added {
			if a.path.equal(p) {
				return true
			}
		}
		return false
	}

	for i, l := range lhs {
		if isBlankIdent(unwrapParens(l)) {
			continue
		}
		r := unwrapTransparentPtrConv(info, rhs[i])
		for _, src := range state.aliases {
			if src.stopped {
				continue
			}
			if exprMatchesPath(info, r, src.path) {
				dst, st := resolveGuardPath(info, l)
				if st == pathOK && !hasPath(dst) {
					prefs := dst.strictPointerPrefixes()
					prefSafe := make([]bool, len(prefs))
					for k := range prefs {
						// Writing to dst.Field already dereferenced any pointer prefix of dst.
						prefSafe[k] = true
					}
					added = append(added, trackedAlias{
						path:        dst,
						prefixes:    prefs,
						prefixSafe:  prefSafe,
						invalidated: src.invalidated,
					})
				}
				continue
			}
			srcBase, hasSrc := copySourceBasePath(info, r)
			if !hasSrc || !src.path.hasStrictPrefix(srcBase) {
				continue
			}
			dstBase, hasDst := structAssignTargetPath(info, l)
			if !hasDst {
				continue
			}
			rebased, ok := dstBase.appendSuffix(src.path, len(srcBase.segs))
			if !ok || !isPtrOrMapType(rebased.typ) || hasPath(rebased) {
				continue
			}
			prefs := rebased.strictPointerPrefixes()
			prefSafe := make([]bool, len(prefs))
			for k, pref := range prefs {
				switch {
				case len(pref.segs) < len(dstBase.segs):
					prefSafe[k] = true
				case len(pref.segs) == len(dstBase.segs):
					if guaranteedNonNilOrigin(info, r) != "" {
						prefSafe[k] = true
					} else if isPointerType(srcBase.typ) {
						prefSafe[k] = c.isPrefixSafeOnAlias(src, srcBase)
					}
				default:
					srcSegLen := len(srcBase.segs) + (len(pref.segs) - len(dstBase.segs))
					prefSafe[k] = c.isPrefixSafeAtSegLen(src, srcSegLen)
				}
			}
			added = append(added, trackedAlias{
				path:        rebased,
				prefixes:    prefs,
				prefixSafe:  prefSafe,
				invalidated: src.invalidated,
			})
		}
	}
	return added
}

func (c *postUseCollector) isPrefixSafeOnAlias(src trackedAlias, pref guardPath) bool {
	for i, p := range src.prefixes {
		if p.equal(pref) {
			return src.prefixSafe[i]
		}
	}
	return isPathGuaranteedSafe(c.ctx, pref, c.initFacts)
}

func (c *postUseCollector) isPrefixSafeAtSegLen(src trackedAlias, segLen int) bool {
	for i, p := range src.prefixes {
		if len(p.segs) == segLen {
			return src.prefixSafe[i]
		}
	}
	return false
}

func collectMapClosuresAndAddrsUnderPrefix(
	paths *pathTable,
	eq eqPartition,
	base guardPath,
	closures map[pathID][]*ast.FuncLit,
	addrs map[pathID][]pathID,
) ([]*ast.FuncLit, []pathID) {
	if base.root == nil {
		return nil, nil
	}
	prefixes := []guardPath{base}
	if !eq.isEmpty() {
		for _, mid := range expandEqPathsWithPrefixes(paths, eq, paths.intern(base)) {
			if mp := paths.get(mid); mp.root != nil && !containsGuardPath(prefixes, mp) {
				prefixes = append(prefixes, mp)
			}
		}
	}
	var outClosures []*ast.FuncLit
	var outAddrs []pathID
	matchesAny := func(gp guardPath) bool {
		for _, pref := range prefixes {
			if gp.hasPrefix(pref) {
				return true
			}
		}
		return false
	}
	for id, lits := range closures {
		if len(lits) > 0 && matchesAny(paths.get(id)) {
			outClosures = unionFuncLits(outClosures, lits)
		}
	}
	for id, tgts := range addrs {
		if len(tgts) > 0 && matchesAny(paths.get(id)) {
			outAddrs = unionPathIDs(outAddrs, tgts)
		}
	}
	return outClosures, outAddrs
}

func extractMapExprClosuresAndAddrs(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	expr ast.Expr,
	closures map[pathID][]*ast.FuncLit,
	addrs map[pathID][]pathID,
) ([]*ast.FuncLit, []pathID) {
	if expr == nil {
		return nil, nil
	}
	ur := unwrapTransparentPtrConv(info, expr)
	switch e := ur.(type) {
	case *ast.FuncLit:
		return []*ast.FuncLit{e}, nil
	case *ast.CallExpr:
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			return extractMapExprClosuresAndAddrs(info, paths, eq, e.Args[0], closures, addrs)
		}
		if id, isID := unwrapParens(e.Fun).(*ast.Ident); isID {
			if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin && b.Name() == "append" {
				var outCls []*ast.FuncLit
				var outAddrs []pathID
				for _, arg := range e.Args {
					cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, arg, closures, addrs)
					outCls = unionFuncLits(outCls, cls)
					outAddrs = unionPathIDs(outAddrs, ad)
				}
				return outCls, outAddrs
			}
		}
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if gp, st := decomposePath(info, e.X); st == pathOK {
				cls, held := collectMapClosuresAndAddrsUnderPrefix(paths, eq, gp, closures, addrs)
				return cls, unionPathIDs(held, []pathID{paths.intern(gp)})
			}
			return extractMapExprClosuresAndAddrs(info, paths, eq, e.X, closures, addrs)
		}
	case *ast.CompositeLit:
		var outCls []*ast.FuncLit
		var outAddrs []pathID
		for _, elt := range e.Elts {
			val := elt
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				val = kv.Value
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, val, closures, addrs)
			outCls = unionFuncLits(outCls, cls)
			outAddrs = unionPathIDs(outAddrs, ad)
		}
		return outCls, outAddrs
	default:
		if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, ur); ok {
			addrTargets, _ := resolveMethodRecvTargets(paths, recvPath, implicitAddr, func(id pathID) []pathID {
				return addrs[id]
			})
			return nil, internGuardPaths(paths, addrTargets)
		}
		if sp, st := decomposePath(info, ur); st == pathOK {
			return collectMapClosuresAndAddrsUnderPrefix(paths, eq, sp, closures, addrs)
		}
	}
	return nil, nil
}

func recordCompositeLitFieldAddrsInMap(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	closures map[pathID][]*ast.FuncLit,
	addrs map[pathID][]pathID,
	setTarget func(pathID, []*ast.FuncLit, []pathID),
) {
	if lit == nil {
		return
	}
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return
	}
	switch u := contentType.Underlying().(type) {
	case *types.Struct:
		for i, elt := range lit.Elts {
			var fld *types.Var
			var valExpr ast.Expr
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					fld, _ = info.ObjectOf(keyID).(*types.Var)
				}
				valExpr = kv.Value
			} else if i < u.NumFields() {
				fld = u.Field(i)
				valExpr = elt
			}
			if fld == nil || valExpr == nil {
				continue
			}
			fieldPath := basePath.appendField(fld)
			if fieldPath.depth > maxTrackedPathDepth {
				continue
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, valExpr, closures, addrs)
			if len(cls) > 0 || len(ad) > 0 {
				setTarget(paths.intern(fieldPath), cls, ad)
			}
			if innerLit := extractCompositeLitForElem(info, fld.Type(), valExpr); innerLit != nil {
				recordCompositeLitFieldAddrsInMap(info, paths, eq, fieldPath, innerLit, fld.Type(), closures, addrs, setTarget)
			}
		}
	case *types.Map:
		elemType := u.Elem()
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				continue
			}
			constKey, hasKey := constantIndexKey(info, kv.Key)
			if !hasKey {
				continue
			}
			elemPath := basePath.appendConstIndex(constKey, elemType, true)
			if elemPath.depth > maxTrackedPathDepth {
				continue
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, kv.Value, closures, addrs)
			if len(cls) > 0 || len(ad) > 0 {
				setTarget(paths.intern(elemPath), cls, ad)
			}
			if innerLit := extractCompositeLitForElem(info, elemType, kv.Value); innerLit != nil {
				recordCompositeLitFieldAddrsInMap(info, paths, eq, elemPath, innerLit, elemType, closures, addrs, setTarget)
			}
		}
	case *types.Slice, *types.Array:
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		provided, keys, _, _, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
		for _, idx := range keys {
			valExpr := provided[idx]
			elemPath := basePath.appendConstIndex(formatConstantKey(constant.MakeInt64(idx)), elemType, false)
			if elemPath.depth > maxTrackedPathDepth {
				continue
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, valExpr, closures, addrs)
			if len(cls) > 0 || len(ad) > 0 {
				setTarget(paths.intern(elemPath), cls, ad)
			}
			if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
				recordCompositeLitFieldAddrsInMap(info, paths, eq, elemPath, innerLit, elemType, closures, addrs, setTarget)
			}
		}
	}
}

func fallbackAddrHolderPath(info *types.Info, lhs ast.Expr) (guardPath, bool) {
	cur := unwrapParens(lhs)
	for {
		switch e := cur.(type) {
		case *ast.IndexExpr:
			cur = unwrapParens(e.X)
		case *ast.SelectorExpr:
			cur = unwrapParens(e.X)
		case *ast.StarExpr:
			cur = unwrapParens(e.X)
		default:
			return guardPath{}, false
		}
		if gp, st := decomposePath(info, cur); st == pathOK {
			return gp, true
		}
	}
}

func (c *postUseCollector) snapshotPostAssignClosuresAndAddrs(
	rhs []ast.Expr,
	state *postFlowState,
) ([][]*ast.FuncLit, [][]pathID) {
	info := c.ctx.pkg.TypesInfo
	closures := make([][]*ast.FuncLit, len(rhs))
	addrs := make([][]pathID, len(rhs))
	for i, r := range rhs {
		closures[i], addrs[i] = extractMapExprClosuresAndAddrs(
			info, c.ctx.paths, state.eqAliases, r, state.closures, state.addrAliases,
		)
	}
	return closures, addrs
}

func (c *postUseCollector) applyPostAssignClosuresAndAddrs(
	lhs, rhs []ast.Expr,
	preEq eqPartition,
	rhsClosures [][]*ast.FuncLit,
	rhsAddrs [][]pathID,
	state *postFlowState,
) {
	info := c.ctx.pkg.TypesInfo
	preClosures := maps.Clone(state.closures)
	preAddrs := maps.Clone(state.addrAliases)
	for i, l := range lhs {
		if isBlankIdent(unwrapParens(l)) {
			continue
		}
		if lp, st := decomposePath(info, l); st == pathOK {
			targets := expandStorageWriteTargets(c.ctx.paths, preEq, lp)
			for _, wt := range targets {
				id := c.ctx.paths.intern(wt)
				if len(rhsClosures[i]) > 0 {
					state.closures[id] = rhsClosures[i]
				} else {
					delete(state.closures, id)
				}
				if len(rhsAddrs[i]) > 0 {
					state.addrAliases[id] = rhsAddrs[i]
				} else {
					delete(state.addrAliases, id)
				}
				if i < len(rhs) {
					if lit := extractCompositeLit(info, rhs[i]); lit != nil {
						recordCompositeLitFieldAddrsInMap(info, c.ctx.paths, preEq, wt, lit, nil, preClosures, preAddrs, func(fid pathID, cls []*ast.FuncLit, ad []pathID) {
							if len(cls) > 0 {
								state.closures[fid] = cls
							}
							if len(ad) > 0 {
								state.addrAliases[fid] = ad
							}
						})
					}
				}
			}
			continue
		}
		if len(rhsClosures[i]) > 0 || len(rhsAddrs[i]) > 0 {
			if base, ok := fallbackAddrHolderPath(info, l); ok {
				id := c.ctx.paths.intern(base)
				if len(rhsClosures[i]) > 0 {
					state.closures[id] = unionFuncLits(state.closures[id], rhsClosures[i])
				}
				if len(rhsAddrs[i]) > 0 {
					state.addrAliases[id] = unionPathIDs(state.addrAliases[id], rhsAddrs[i])
				}
			}
		}
	}
}

func (c *postUseCollector) recordPostSendClosuresAndAddrs(chExpr, valExpr ast.Expr, state *postFlowState) {
	info := c.ctx.pkg.TypesInfo
	chPath, st := decomposePath(info, chExpr)
	if st != pathOK {
		return
	}
	cls, ad := extractMapExprClosuresAndAddrs(info, c.ctx.paths, state.eqAliases, valExpr, state.closures, state.addrAliases)
	if len(cls) == 0 && len(ad) == 0 {
		return
	}
	for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, c.ctx.paths.intern(chPath)) {
		if len(cls) > 0 {
			state.closures[mid] = unionFuncLits(state.closures[mid], cls)
		}
		if len(ad) > 0 {
			state.addrAliases[mid] = unionPathIDs(state.addrAliases[mid], ad)
		}
	}
}

func (c *postUseCollector) applyPostAssignLHS(
	lhs, rhsExpr ast.Expr,
	rhsFlowNonNil, rhsIndepNonNil, rhsKnownNil bool,
	preEq eqPartition,
	state *postFlowState,
) {
	info := c.ctx.pkg.TypesInfo
	scope := c.curScope
	if id, ok := unwrapParens(lhs).(*ast.Ident); ok && id.Name != "_" {
		if v, isVar := info.ObjectOf(id).(*types.Var); isVar {
			for cid := range state.closures {
				if c.ctx.paths.get(cid).root == v {
					delete(state.closures, cid)
				}
			}
			for aid := range state.addrAliases {
				if c.ctx.paths.get(aid).root == v {
					delete(state.addrAliases, aid)
				}
			}
		}
	}
	var writeTargets []guardPath
	var starBases []guardPath
	if star, isStar := unwrapParens(lhs).(*ast.StarExpr); isStar {
		if bp, st := resolveGuardPath(info, star.X); st == pathOK && !bp.isMap {
			for _, id := range expandEqPathsWithPrefixes(c.ctx.paths, preEq, c.ctx.paths.intern(bp)) {
				if gp := c.ctx.paths.get(id); gp.root != nil && !containsGuardPath(starBases, gp) {
					starBases = append(starBases, gp)
				}
			}
		}
	} else if lp, st := decomposePath(info, lhs); st == pathOK {
		writeTargets = expandStorageWriteTargets(c.ctx.paths, preEq, lp)
	}
	rhsGuaranteedNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
	rhsProvenNonNil := rhsFlowNonNil || rhsGuaranteedNonNil
	rhsIndepProvenNonNil := rhsIndepNonNil || rhsGuaranteedNonNil
	preIndepForLit := maps.Clone(state.indepNonNil)
	updateNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, lhs, rhsExpr, rhsProvenNonNil, writeTargets, starBases, state.nonNilPaths)
	updateNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, lhs, rhsExpr, rhsIndepProvenNonNil, writeTargets, starBases, state.indepNonNil)
	updateAllElemsNonNilForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, lhs, rhsExpr, writeTargets, starBases, preIndepForLit, state.allElemsNonNil)
	updateKnownNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, lhs, rhsExpr, rhsKnownNil && !rhsProvenNonNil, writeTargets, starBases, state.knownNilPaths)
	killBoolNilLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, lhs, rhsExpr, state.boolNilLinks)
	killErrLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, lhs, rhsExpr, state.errLinks)
	killEqPartitionForAssignLHS(info, scope, c.ctx.paths, lhs, &state.eqAliases)
	rhsLit := extractCompositeLit(info, rhsExpr)
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped && !a.isLiveStoppedForJoin() {
			continue
		}
		directWrite := lhsInvalidatesPath(info, lhs, a.path) || pathInvalidatedByWriteTargets(a.path, writeTargets)
		starDirect := false
		var matchedStarBase guardPath
		if !directWrite {
			for _, sb := range starBases {
				if a.path.hasStrictPrefix(sb) {
					starDirect = true
					matchedStarBase = sb
					break
				}
			}
		}
		if directWrite || starDirect {
			rawWrite := false
			switch {
			case directWrite:
				litCoversAlias := false
				if rhsLit != nil {
					for _, wt := range writeTargets {
						if a.path.hasStrictPrefix(wt) && compositeLitPathGuaranteedNonNil(info, wt, rhsLit, nil, a.path) {
							litCoversAlias = true
							break
						}
					}
				}
				if !litCoversAlias && ((!containsGuardPath(writeTargets, a.path) && !exprMatchesPath(info, lhs, a.path)) || !rhsProvenNonNil) {
					rawWrite = true
				}
			case starDirect:
				if rhsLit == nil || !compositeLitPathGuaranteedNonNil(info, matchedStarBase, rhsLit, nil, a.path) {
					rawWrite = true
				}
			}
			if !a.stopped {
				a.stopped = true
				a.stopReason = aliasStoppedByReassign
			}
			a.reassignedRaw = rawWrite
			continue
		}
		if a.stopped {
			if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, lhs, rhsExpr, rhsProvenNonNil, a.path) {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, lhs, rhsExpr, rhsProvenNonNil, a.path) {
			a.invalidated = true
		}
		for j, pref := range a.prefixes {
			if !a.prefixSafe[j] {
				continue
			}
			if (containsGuardPath(writeTargets, pref) || exprMatchesPath(info, lhs, pref)) && rhsProvenNonNil {
				continue
			}
			if pathInvalidatedByWriteTargets(pref, writeTargets) ||
				assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, lhs, rhsExpr, rhsProvenNonNil, pref) {
				a.prefixSafe[j] = false
			}
		}
	}
}

func (c *postUseCollector) collectExpr(
	expr ast.Expr,
	localUncond, dominates bool,
	state *postFlowState,
	deferTopCall bool,
) bool {
	return c.collectExprWithSkip(expr, localUncond, dominates, state, deferTopCall, nil)
}

func (c *postUseCollector) collectExprWithSkip(
	expr ast.Expr,
	localUncond, dominates bool,
	state *postFlowState,
	deferTopCall bool,
	skipErrorsAs map[*ast.CallExpr]bool,
) bool {
	if expr == nil {
		return c.shouldStopCollecting(dominates, state)
	}
	if c.shouldStopCollecting(dominates, state) {
		c.recordSkippedExprUseReason(expr, state)
		return true
	}
	calledSels := make(map[*ast.SelectorExpr]bool)
	return c.collectExprWithCalled(expr, localUncond, dominates, state, calledSels, deferTopCall, skipErrorsAs)
}

func (c *postUseCollector) collectExprWithCalled(
	expr ast.Expr,
	localUncond, dominates bool,
	state *postFlowState,
	calledSels map[*ast.SelectorExpr]bool,
	deferTopCall bool,
	skipErrorsAs map[*ast.CallExpr]bool,
) bool {
	if expr == nil || c.shouldStopCollecting(dominates, state) {
		return c.shouldStopCollecting(dominates, state)
	}
	info := c.ctx.pkg.TypesInfo
	var topCall *ast.CallExpr
	if deferTopCall {
		topCall, _ = unwrapParens(expr).(*ast.CallExpr)
	}
	stopped := false

	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || stopped || c.shouldStopCollecting(dominates, state) {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			c.collectInheritableClosureWithArgs(x, nil, state)
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
			if lit, isLit := unwrapParens(x.Fun).(*ast.FuncLit); isLit {
				for _, arg := range x.Args {
					if c.collectExprWithCalled(arg, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
						return false
					}
				}
				adopted := c.collectInheritableClosureWithArgs(lit, x.Args, state)
				if !deferTopCall || x != topCall {
					if adopted {
						for _, arg := range x.Args {
							c.applyCallArgInvalidation(arg, state)
						}
					} else {
						c.applyCallInvalidation(x, state, nil, skipErrorsAs)
					}
				}
				if c.shouldStopCollecting(dominates, state) {
					stopped = true
				}
				return false
			}
			if c.collectExprWithCalled(x.Fun, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
				stopped = true
				return false
			}
			for _, arg := range x.Args {
				if c.collectExprWithCalled(arg, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
					stopped = true
					return false
				}
			}
			if !deferTopCall || x != topCall {
				c.applyCallInvalidation(x, state, nil, skipErrorsAs)
			}
			return false
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					if c.collectExprWithCalled(kv.Key, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
						return false
					}
					if c.collectExprWithCalled(kv.Value, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
						return false
					}
					c.applyStorageEscapeInvalidation(kv.Value, state)
				} else {
					if c.collectExprWithCalled(elt, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
						return false
					}
					c.applyStorageEscapeInvalidation(elt, state)
				}
			}
			return false
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				tState, fState := c.evalPostCond(state, x, localUncond, dominates, true)
				if val, isConst := boolConstValue(info, x); isConst {
					if val {
						*state = *tState
					} else {
						*state = *fState
					}
				} else {
					*state = *joinPostFlowState(c.ctx.paths, tState, fState)
				}
				if c.shouldStopCollecting(dominates, state) {
					stopped = true
				}
				return false
			}
		case *ast.SelectorExpr:
			events := selectorDerefs(info, x, calledSels[x])
			matchedAny := false
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.stopped {
					if !a.path.isMap {
						for _, ev := range events {
							if ev.path.equal(a.path) {
								c.noteStoppedAliasUse(a)
								break
							}
						}
					}
					continue
				}
				matched := false
				if !a.path.isMap {
					for _, ev := range events {
						if ev.path.equal(a.path) {
							for _, mt := range ev.path.matchTargets() {
								if mt != "" && !slices.Contains(c.usedMatchTargets, mt) {
									c.usedMatchTargets = append(c.usedMatchTargets, mt)
								}
							}
							c.recordAliasUse(a, x.Pos(), x.Sel.Pos(), ev.panicking, localUncond, dominates)
							matched = true
							matchedAny = true
							break
						}
					}
				}
				if !matched && localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					for _, ev := range events {
						if ev.panicking && c.tryAdvanceAliasPrefix(a, ev.path) {
							break
						}
					}
				}
			}
			if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
				for _, ev := range events {
					if ev.path.root == nil {
						continue
					}
					if c.isPathSafeInPostState(ev.path, state) {
						continue
					}
					if c.allStrictPointerPrefixesSafeInPostState(ev.path, state) && ev.panicking {
						evID := c.ctx.paths.intern(ev.path)
						state.nonNilPaths[evID] = true
						delete(state.knownNilPaths, evID)
						if state.findAlias(ev.path) < 0 {
							state.indepNonNil[evID] = true
						}
					}
					break
				}
			}
			if c.shouldStopCollecting(dominates, state) {
				stopped = true
				return false
			}
			if matchedAny && !exprHasCallOrReceive(x.X) {
				return false
			}
		case *ast.StarExpr:
			matchedAny := false
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.path.isMap {
					continue
				}
				if a.stopped {
					if exprMatchesPath(info, x.X, a.path) {
						c.noteStoppedAliasUse(a)
					}
					continue
				}
				if exprMatchesPath(info, x.X, a.path) {
					c.recordAliasUse(a, x.Pos(), unwrapParens(x.X).Pos(), true, localUncond, dominates)
					matchedAny = true
				}
			}
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && !gp.isMap {
				if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					c.tryAdvanceAllPrefixes(state, gp)
					if c.allStrictPointerPrefixesSafeInPostState(gp, state) {
						gpID := c.ctx.paths.intern(gp)
						state.nonNilPaths[gpID] = true
						delete(state.knownNilPaths, gpID)
						if state.findAlias(gp) < 0 {
							state.indepNonNil[gpID] = true
						}
					}
				}
			}
			if c.shouldStopCollecting(dominates, state) {
				stopped = true
				return false
			}
			if matchedAny && !exprHasCallOrReceive(x.X) {
				return false
			}
		case *ast.IndexExpr:
			matchedAny := false
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.path.isMap || !isArrayPointer(a.path.typ) {
					continue
				}
				if a.stopped {
					if exprMatchesPath(info, x.X, a.path) {
						c.noteStoppedAliasUse(a)
					}
					continue
				}
				if exprMatchesPath(info, x.X, a.path) {
					c.recordAliasUse(a, x.Pos(), x.Lbrack, true, localUncond, dominates)
					matchedAny = true
				}
			}
			if matchedAny {
				if c.shouldStopCollecting(dominates, state) {
					stopped = true
					return false
				}
				if c.collectExprWithCalled(x.Index, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
					stopped = true
				}
				return false
			}
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && isArrayPointer(gp.typ) {
				if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					c.tryAdvanceAllPrefixes(state, gp)
				}
			}
		case *ast.SliceExpr:
			matchedAny := false
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.path.isMap || !isArrayPointer(a.path.typ) {
					continue
				}
				if a.stopped {
					if exprMatchesPath(info, x.X, a.path) {
						c.noteStoppedAliasUse(a)
					}
					continue
				}
				if exprMatchesPath(info, x.X, a.path) {
					c.recordAliasUse(a, x.Pos(), x.Lbrack, true, localUncond, dominates)
					matchedAny = true
				}
			}
			if matchedAny {
				if c.shouldStopCollecting(dominates, state) {
					stopped = true
					return false
				}
				for _, bound := range []ast.Expr{x.Low, x.High, x.Max} {
					if !stopped && c.collectExprWithCalled(bound, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
					}
				}
				return false
			}
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && isArrayPointer(gp.typ) {
				if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					c.tryAdvanceAllPrefixes(state, gp)
				}
			}
		}
		return true
	})

	return stopped || c.shouldStopCollecting(dominates, state)
}

func (c *postUseCollector) collectInheritableClosureWithArgs(lit *ast.FuncLit, callArgs []ast.Expr, state *postFlowState) bool {
	if lit == nil || lit.Body == nil {
		return false
	}
	info := c.ctx.pkg.TypesInfo
	isSyncIIFE := hasSyncIIFE(c.curScope, lit)
	if isSyncIIFE && c.activeSyncIIFEs[lit] {
		return false
	}
	paramBindings := matchDirectFuncLitParamArgs(info, lit.Type, callArgs)

	canInheritVar := func(v *types.Var) bool {
		return v != nil && !isPackageScopeVar(v) && canInheritVarInClosure(v, lit, c.activeLoops, c.curScope)
	}
	canInheritBarePath := func(id pathID) bool {
		gp := c.ctx.paths.get(id)
		return len(gp.segs) == 0 && canInheritVar(gp.root)
	}

	var inheritable []trackedAlias
	var inheritablePaths []guardPath
	var childAliasPaths []guardPath
	addChildAlias := func(a trackedAlias, recordInheritable bool) {
		if !containsGuardPath(childAliasPaths, a.path) {
			inheritable = append(inheritable, a)
			childAliasPaths = append(childAliasPaths, a.path)
		}
		if recordInheritable && !containsGuardPath(inheritablePaths, a.path) {
			inheritablePaths = append(inheritablePaths, a.path)
		}
	}

	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.stopReason == aliasStoppedByGuard || a.stopReason == aliasStoppedByReassign || a.stopReason == aliasStoppedByUnguardedSibling {
				var checkPaths []guardPath
				checkPaths = append(checkPaths, a.path)
				for _, pb := range paramBindings {
					arg := unwrapTransparentPtrConv(info, pb.arg)
					if exprMatchesPath(info, arg, a.path) {
						checkPaths = append(checkPaths, bareVarPath(pb.param))
					} else if isSyncIIFE {
						if srcBase, hasSrc := copySourceBasePath(info, arg); hasSrc && a.path.hasStrictPrefix(srcBase) {
							if rebased, ok := bareVarPath(pb.param).appendSuffix(a.path, len(srcBase.segs)); ok && isPtrOrMapType(rebased.typ) {
								checkPaths = append(checkPaths, rebased)
							}
						}
					}
				}
				if stmtListHasUseAliases(info, lit.Body.List, checkPaths, nil) ||
					stmtListHasClosureOnlyUseAliases(info, lit.Body.List, checkPaths) {
					c.noteStoppedAliasUse(a)
				}
			}
			if isSyncIIFE {
				addChildAlias(a.clone(), false)
			}
			continue
		}
		if isSyncIIFE {
			addChildAlias(a.clone(), true)
		} else if len(a.path.segs) == 0 && a.path.root != nil && !isPackageScopeVar(a.path.root) &&
			canInheritVarInClosure(a.path.root, lit, c.activeLoops, c.curScope) {
			addChildAlias(a.clone(), true)
		}
		// Direct FuncLit invocation arguments are evaluated synchronously at the
		// call/go/defer site under [R-COPY] regardless of later writes to the arg var.
		for _, pb := range paramBindings {
			arg := unwrapTransparentPtrConv(info, pb.arg)
			if exprMatchesPath(info, arg, a.path) {
				paramPath := bareVarPath(pb.param)
				if isPtrOrMapType(paramPath.typ) {
					addChildAlias(trackedAlias{
						path:        paramPath,
						invalidated: a.invalidated,
					}, true)
				}
				continue
			}
			if !isSyncIIFE {
				continue
			}
			srcBase, hasSrc := copySourceBasePath(info, arg)
			if !hasSrc || !a.path.hasStrictPrefix(srcBase) {
				continue
			}
			dstBase := bareVarPath(pb.param)
			rebased, ok := dstBase.appendSuffix(a.path, len(srcBase.segs))
			if !ok || !isPtrOrMapType(rebased.typ) {
				continue
			}
			prefs := rebased.strictPointerPrefixes()
			prefSafe := make([]bool, len(prefs))
			for k, pref := range prefs {
				switch {
				case len(pref.segs) == 0:
					if guaranteedNonNilOrigin(info, pb.arg) != "" {
						prefSafe[k] = true
					} else if isPointerType(srcBase.typ) {
						prefSafe[k] = c.isPrefixSafeOnAlias(*a, srcBase)
					}
				default:
					srcSegLen := len(srcBase.segs) + len(pref.segs)
					prefSafe[k] = c.isPrefixSafeAtSegLen(*a, srcSegLen)
				}
			}
			addChildAlias(trackedAlias{
				path:        rebased,
				prefixes:    prefs,
				prefixSafe:  prefSafe,
				invalidated: a.invalidated,
			}, true)
		}
	}
	if len(inheritable) == 0 {
		return false
	}
	if len(inheritablePaths) > 0 && (stmtListHasUseAliases(info, lit.Body.List, inheritablePaths, nil) ||
		stmtListHasClosureOnlyUseAliases(info, lit.Body.List, inheritablePaths)) {
		c.sawInheritableClosureUse = true
	}

	var childNonNil map[pathID]bool
	var childIndepNonNil map[pathID]bool
	var childKnownNil map[pathID]bool
	var childAllElemsNonNil map[pathID]bool
	var childBoolLinks map[*types.Var]*boolGuardLink
	var childErrLinks map[pathID]*types.Var
	var childEqAliases eqPartition
	if isSyncIIFE {
		childNonNil = maps.Clone(state.nonNilPaths)
		if childNonNil == nil {
			childNonNil = make(map[pathID]bool)
		}
		childIndepNonNil = maps.Clone(state.indepNonNil)
		if childIndepNonNil == nil {
			childIndepNonNil = make(map[pathID]bool)
		}
		childKnownNil = maps.Clone(state.knownNilPaths)
		if childKnownNil == nil {
			childKnownNil = make(map[pathID]bool)
		}
		childAllElemsNonNil = maps.Clone(state.allElemsNonNil)
		if childAllElemsNonNil == nil {
			childAllElemsNonNil = make(map[pathID]bool)
		}
		childBoolLinks = maps.Clone(state.boolNilLinks)
		childErrLinks = maps.Clone(state.errLinks)
		childEqAliases = state.eqAliases.clone()
	} else {
		childNonNil = make(map[pathID]bool)
		childAllElemsNonNil = make(map[pathID]bool)
		for id := range state.nonNilPaths {
			if canInheritBarePath(id) {
				childNonNil[id] = true
			}
		}
		childIndepNonNil = make(map[pathID]bool)
		for id := range state.indepNonNil {
			if canInheritBarePath(id) {
				childIndepNonNil[id] = true
			}
		}
		childKnownNil = make(map[pathID]bool)
		for id := range state.knownNilPaths {
			if canInheritBarePath(id) {
				childKnownNil[id] = true
			}
		}
		for v, link := range state.boolNilLinks {
			if !canInheritVar(v) {
				continue
			}
			if filtered := filterBoolGuardLink(c.ctx.paths, link, canInheritBarePath, canInheritVar); filtered != nil {
				if childBoolLinks == nil {
					childBoolLinks = make(map[*types.Var]*boolGuardLink)
				}
				childBoolLinks[v] = filtered
			}
		}
		for id, ev := range state.errLinks {
			if canInheritBarePath(id) && canInheritVar(ev) {
				if childErrLinks == nil {
					childErrLinks = make(map[pathID]*types.Var)
				}
				childErrLinks[id] = ev
			}
		}
		// Policy [R-CLOSURE]: non-IIFE closures keep must-equal pairs (a, b)
		// where BOTH a and b are inheritable captured bare locals.
		childEqAliases = filterEqPartition(state.eqAliases, canInheritBarePath)
	}

	// Seed direct FuncLit call parameters into child flow state.
	for _, pb := range paramBindings {
		paramPath := bareVarPath(pb.param)
		paramID := c.ctx.paths.bareVar(pb.param)
		if isPtrOrMapType(paramPath.typ) {
			if c.isExprFlowNonNil(pb.arg, state.nonNilPaths) {
				childNonNil[paramID] = true
			}
			if c.isExprFlowNonNil(pb.arg, state.indepNonNil) {
				childIndepNonNil[paramID] = true
			}
			if c.isExprFlowKnownNil(pb.arg, state.knownNilPaths) && !childNonNil[paramID] {
				childKnownNil[paramID] = true
			}
		}
		if isSyncIIFE {
			if cl := extractCompositeLit(info, pb.arg); cl != nil {
				markCompositeLitNonNilPaths(info, c.ctx.paths, paramPath, cl, nil, childNonNil, nil)
				markCompositeLitNonNilPaths(info, c.ctx.paths, paramPath, cl, nil, childIndepNonNil, nil)
				markCompositeLitAllElemsNonNil(info, c.ctx.paths, paramPath, cl, nil, state.indepNonNil, childAllElemsNonNil)
			} else if srcBase, hasSrc := copySourceBasePath(info, pb.arg); hasSrc {
				for id := range state.nonNilPaths {
					if gp := c.ctx.paths.get(id); gp.hasStrictPrefix(srcBase) {
						if rebased, ok := paramPath.appendSuffix(gp, len(srcBase.segs)); ok {
							childNonNil[c.ctx.paths.intern(rebased)] = true
						}
					}
				}
				for id := range state.indepNonNil {
					if gp := c.ctx.paths.get(id); gp.hasStrictPrefix(srcBase) {
						if rebased, ok := paramPath.appendSuffix(gp, len(srcBase.segs)); ok {
							childIndepNonNil[c.ctx.paths.intern(rebased)] = true
						}
					}
				}
			}
		}
		if src, srcOK := resolveEqCopyPath(info, pb.arg); srcOK &&
			isPtrOrMapType(paramPath.typ) == isPtrOrMapType(src.typ) &&
			isStructType(paramPath.typ) == isStructType(src.typ) {
			if isSyncIIFE || (len(src.segs) == 0 && canInheritVar(src.root)) {
				srcID := c.ctx.paths.intern(src)
				preEq := childEqAliases.clone()
				linkEqPartitionGroupWithOrigins(&childEqAliases, []pathID{paramID, srcID}, map[pathID]pathID{
					paramID: srcID,
					srcID:   srcID,
				}, preEq)
			}
		}
	}

	closureState := &postFlowState{
		aliases:        inheritable,
		closures:       maps.Clone(state.closures),
		addrAliases:    maps.Clone(state.addrAliases),
		nonNilPaths:    childNonNil,
		indepNonNil:    childIndepNonNil,
		knownNilPaths:  childKnownNil,
		allElemsNonNil: childAllElemsNonNil,
		boolNilLinks:   childBoolLinks,
		errLinks:       childErrLinks,
		eqAliases:      childEqAliases,
	}

	savedScope := c.curScope
	savedLoops := c.activeLoops
	savedBreakStack := c.breakStack
	savedContinueStack := c.continueStack
	savedFuncSuppressed := c.inFuncSuppressed
	savedInClosure := c.inClosure
	savedDirectUse := c.directUseRecorded
	savedReturnExits := c.iifeReturnExits
	savedDeferCalls := c.iifeDeferCalls
	savedRecoverDefer := c.iifeHasRecoverDefer
	savedExplicitRecover := c.iifeHasExplicitRecover

	var returnExits []*postFlowState
	var deferCalls []*ast.CallExpr
	iifeScope := collectFuncScopeInfo(info, c.ctx.file, lit, lit.Type, lit.Body, savedScope)

	c.curScope = iifeScope
	c.activeLoops = make(map[ast.Node]bool)
	c.breakStack = nil
	c.continueStack = nil
	c.inFuncSuppressed = savedFuncSuppressed || c.ctx.noLint.hasFunc(lit)
	c.inClosure = true
	c.directUseRecorded = false
	if isSyncIIFE {
		if c.activeSyncIIFEs == nil {
			c.activeSyncIIFEs = make(map[*ast.FuncLit]bool)
		}
		c.activeSyncIIFEs[lit] = true
		c.iifeReturnExits = &returnExits
		c.iifeDeferCalls = &deferCalls
		c.iifeHasRecoverDefer = false
		c.iifeHasExplicitRecover = false
	} else {
		c.iifeReturnExits = nil
		c.iifeDeferCalls = nil
		c.iifeHasRecoverDefer = false
		c.iifeHasExplicitRecover = false
	}

	c.collectStmtList(lit.Body.List, false, closureState)

	if c.directUseRecorded {
		span := nodePosSpan(c.ctx.tf, lit)
		if !slices.Contains(c.allowedLitSpans, span) {
			c.allowedLitSpans = append(c.allowedLitSpans, span)
		}
	}

	if isSyncIIFE {
		delete(c.activeSyncIIFEs, lit)
	}
	c.curScope = savedScope
	c.activeLoops = savedLoops
	c.breakStack = savedBreakStack
	c.continueStack = savedContinueStack
	c.inFuncSuppressed = savedFuncSuppressed
	c.inClosure = savedInClosure
	c.directUseRecorded = savedDirectUse
	c.iifeReturnExits = savedReturnExits
	c.iifeDeferCalls = savedDeferCalls
	c.iifeHasRecoverDefer = savedRecoverDefer
	c.iifeHasExplicitRecover = savedExplicitRecover

	if !isSyncIIFE || iifeScope.hasGoto {
		return false
	}
	exits := returnExits
	if !stmtListExitsEarly(info, lit.Body.List) && !allAliasesStoppedByExit(closureState) {
		exits = append(exits, closureState)
	}
	if len(exits) == 0 {
		return false
	}
	joined := joinPostFlowStates(c.ctx.paths, exits)
	for i := len(deferCalls) - 1; i >= 0; i-- {
		c.applyCallInvalidation(deferCalls[i], joined, nil, nil)
	}
	c.adoptSyncIIFEPostState(lit, joined, state)
	return true
}

func allAliasesStoppedByExit(s *postFlowState) bool {
	if s == nil || len(s.aliases) == 0 {
		return false
	}
	for _, a := range s.aliases {
		if !a.stopped || a.stopReason != aliasStoppedByExit {
			return false
		}
	}
	return true
}

func isGuardPathCapturedForLit(gp guardPath, lit *ast.FuncLit) bool {
	if !isCapturedVarForLit(gp.root, lit) {
		return false
	}
	for _, seg := range gp.segs {
		if (seg.kind == segIndexVar || seg.kind == segIndexPath) && seg.indexVar != nil && !isCapturedVarForLit(seg.indexVar, lit) {
			return false
		}
	}
	return true
}

func (c *postUseCollector) adoptSyncIIFEPostState(lit *ast.FuncLit, joined, dst *postFlowState) {
	keepCapturedVar := func(v *types.Var) bool {
		return v != nil && isCapturedVarForLit(v, lit)
	}
	keepCapturedPath := func(id pathID) bool {
		return isGuardPathCapturedForLit(c.ctx.paths.get(id), lit)
	}

	nextAliases := make([]trackedAlias, 0, len(dst.aliases))
	for _, a := range joined.aliases {
		if isGuardPathCapturedForLit(a.path, lit) {
			nextAliases = append(nextAliases, a.clone())
		}
	}
	dst.aliases = nextAliases

	nextClosures := make(map[pathID][]*ast.FuncLit, len(joined.closures))
	for id, lits := range joined.closures {
		if keepCapturedPath(id) && len(lits) > 0 {
			nextClosures[id] = slices.Clone(lits)
		}
	}
	dst.closures = nextClosures

	nextAddrs := make(map[pathID][]pathID, len(joined.addrAliases))
	for id, tgts := range joined.addrAliases {
		if !keepCapturedPath(id) {
			continue
		}
		var kept []pathID
		for _, tid := range tgts {
			if keepCapturedPath(tid) {
				kept = append(kept, tid)
			}
		}
		if len(kept) > 0 {
			nextAddrs[id] = kept
		}
	}
	dst.addrAliases = nextAddrs

	filterPathSet := func(src map[pathID]bool) map[pathID]bool {
		out := make(map[pathID]bool, len(src))
		for id := range src {
			if keepCapturedPath(id) {
				out[id] = true
			}
		}
		return out
	}
	dst.nonNilPaths = filterPathSet(joined.nonNilPaths)
	dst.indepNonNil = filterPathSet(joined.indepNonNil)
	dst.knownNilPaths = filterPathSet(joined.knownNilPaths)
	dst.allElemsNonNil = filterPathSet(joined.allElemsNonNil)

	var nextBoolLinks map[*types.Var]*boolGuardLink
	for v, link := range joined.boolNilLinks {
		if !keepCapturedVar(v) {
			continue
		}
		if filtered := filterBoolGuardLink(c.ctx.paths, link, keepCapturedPath, keepCapturedVar); filtered != nil {
			if nextBoolLinks == nil {
				nextBoolLinks = make(map[*types.Var]*boolGuardLink)
			}
			nextBoolLinks[v] = filtered
		}
	}
	dst.boolNilLinks = nextBoolLinks

	var nextErrLinks map[pathID]*types.Var
	for id, ev := range joined.errLinks {
		if keepCapturedPath(id) && keepCapturedVar(ev) {
			if nextErrLinks == nil {
				nextErrLinks = make(map[pathID]*types.Var)
			}
			nextErrLinks[id] = ev
		}
	}
	dst.errLinks = nextErrLinks
	dst.eqAliases = filterEqPartition(joined.eqAliases, keepCapturedPath)
}

func isRecoverablePanicCall(info *types.Info, expr ast.Expr) bool {
	if isPanicCall(info, expr) {
		return true
	}
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "log" {
		return false
	}
	switch fn.Name() {
	case "Panic", "Panicf", "Panicln":
		return true
	default:
		return false
	}
}

func collectPkgFuncRecovers(pkg *packages.Package) map[*types.Func]bool {
	if pkg == nil || pkg.TypesInfo == nil {
		return nil
	}
	info := pkg.TypesInfo
	out := make(map[*types.Func]bool)
	for _, f := range pkg.Syntax {
		if f == nil {
			continue
		}
		for _, decl := range f.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || fd.Name == nil || fd.Body == nil {
				continue
			}
			fn, ok := info.Defs[fd.Name].(*types.Func)
			if !ok || fn == nil {
				continue
			}
			out[fn.Origin()] = blockDirectlyCallsRecover(info, fd.Body)
		}
	}
	return out
}

func (c *fileGuardCtx) samePkgFuncRecovers(fn *types.Func) (recovers, known bool) {
	if c == nil || c.pkg == nil || c.pkg.Types == nil || fn == nil || fn.Pkg() != c.pkg.Types {
		return false, false
	}
	if c.pkgFuncRecovers == nil {
		c.pkgFuncRecovers = collectPkgFuncRecovers(c.pkg)
	}
	recovers, known = c.pkgFuncRecovers[fn.Origin()]
	return recovers, known
}

func isContextCancelFuncType(t types.Type) bool {
	if t == nil {
		return false
	}
	named, ok := types.Unalias(t).(*types.Named)
	if !ok {
		return false
	}
	obj := named.Obj()
	if obj == nil || obj.Pkg() == nil || obj.Pkg().Path() != "context" {
		return false
	}
	return obj.Name() == "CancelFunc" || obj.Name() == "CancelCauseFunc"
}

func isInterfaceMethodFunc(fn *types.Func) bool {
	if fn == nil {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	return ok && sig.Recv() != nil && types.IsInterface(sig.Recv().Type())
}

func isConcreteNonRecoveringStdlibFunc(fn *types.Func) bool {
	if fn == nil || fn.Pkg() == nil || isInterfaceMethodFunc(fn) {
		return false
	}
	return nonRecoveringStdlibPkgs[fn.Pkg().Path()]
}

func findLocalNonParamDeclScope(scope *funcScopeInfo, v *types.Var) *funcScopeInfo {
	if scope == nil || v == nil || isPackageScopeVar(v) || !v.Pos().IsValid() {
		return nil
	}
	for s := scope; s != nil; s = s.parent {
		if s.body == nil {
			continue
		}
		if s.lit != nil {
			if s.lit.Pos() <= v.Pos() && v.Pos() < s.lit.End() {
				if v.Pos() < s.body.Pos() {
					return nil
				}
				return s
			}
			continue
		}
		if s.body.Pos() <= v.Pos() && v.Pos() < s.body.End() {
			return s
		}
		return nil
	}
	return nil
}

func nodeWritesVar(info *types.Info, node ast.Node, v *types.Var) bool {
	if info == nil || node == nil || v == nil {
		return false
	}
	written := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || written {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if id, ok := unwrapParens(lhs).(*ast.Ident); ok && info.ObjectOf(id) == v {
					written = true
					return false
				}
			}
		case *ast.RangeStmt:
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(target).(*ast.Ident); ok && info.ObjectOf(id) == v {
					written = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if id, ok := unwrapParens(x.X).(*ast.Ident); ok && info.ObjectOf(id) == v {
				written = true
				return false
			}
		}
		return true
	})
	return written
}

func deferFuncVarMayRecover(
	ctx *fileGuardCtx,
	scope *funcScopeInfo,
	v *types.Var,
	visited map[*types.Var]bool,
) bool {
	if visited[v] {
		return false
	}
	declScope := findLocalNonParamDeclScope(scope, v)
	if declScope == nil || declScope.addrTaken[v] {
		return true
	}
	visited[v] = true

	info := ctx.pkg.TypesInfo
	var rhsExprs []ast.Expr
	unknownWrite := false
	ast.Inspect(declScope.body, func(n ast.Node) bool {
		if n == nil || unknownWrite {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if nodeWritesVar(info, x.Body, v) {
				unknownWrite = true
			}
			return false
		case *ast.AssignStmt:
			isDirect := (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs)
			for i, lhs := range x.Lhs {
				id, ok := unwrapParens(lhs).(*ast.Ident)
				if !ok || info.ObjectOf(id) != v {
					continue
				}
				if !isDirect {
					unknownWrite = true
					return false
				}
				rhsExprs = append(rhsExprs, x.Rhs[i])
			}
		case *ast.ValueSpec:
			for i, name := range x.Names {
				if info.ObjectOf(name) != v {
					continue
				}
				if len(x.Values) == 0 {
					continue
				}
				if len(x.Names) != len(x.Values) {
					unknownWrite = true
					return false
				}
				rhsExprs = append(rhsExprs, x.Values[i])
			}
		case *ast.RangeStmt:
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(target).(*ast.Ident); ok && info.ObjectOf(id) == v {
					unknownWrite = true
					return false
				}
			}
		}
		return true
	})
	if unknownWrite || len(rhsExprs) == 0 {
		return true
	}
	for _, rhs := range rhsExprs {
		if deferFuncExprMayRecover(ctx, scope, rhs, visited) {
			return true
		}
	}
	return false
}

func deferFuncExprMayRecover(
	ctx *fileGuardCtx,
	scope *funcScopeInfo,
	expr ast.Expr,
	visited map[*types.Var]bool,
) bool {
	if expr == nil || ctx == nil || ctx.pkg == nil || ctx.pkg.TypesInfo == nil {
		return true
	}
	info := ctx.pkg.TypesInfo
	fun := unwrapParens(expr)
	for {
		conv, ok := fun.(*ast.CallExpr)
		if !ok || len(conv.Args) != 1 {
			break
		}
		tv, ok := info.Types[conv.Fun]
		if !ok || !tv.IsType() {
			break
		}
		fun = unwrapParens(conv.Args[0])
	}
	if isExplicitNilExpr(info, fun) {
		return false
	}
	if id, ok := fun.(*ast.Ident); ok {
		if _, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin {
			return false
		}
	}
	if lit, ok := fun.(*ast.FuncLit); ok {
		return blockDirectlyCallsRecover(info, lit.Body)
	}
	if isContextCancelFuncType(info.TypeOf(fun)) {
		return false
	}
	if fn := calledFunc(info, fun); fn != nil {
		if isInterfaceMethodFunc(fn) {
			return true
		}
		if isConcreteNonRecoveringStdlibFunc(fn) {
			return false
		}
		if recovers, known := ctx.samePkgFuncRecovers(fn); known {
			return recovers
		}
		return true
	}
	if id, ok := fun.(*ast.Ident); ok {
		if v, ok := info.ObjectOf(id).(*types.Var); ok {
			if visited == nil {
				visited = make(map[*types.Var]bool)
			}
			return deferFuncVarMayRecover(ctx, scope, v, visited)
		}
	}
	return true
}

func deferCallMayRecover(ctx *fileGuardCtx, scope *funcScopeInfo, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	return deferFuncExprMayRecover(ctx, scope, call.Fun, nil)
}

func deferFuncVarVisiblyRecovers(
	ctx *fileGuardCtx,
	scope *funcScopeInfo,
	v *types.Var,
	visited map[*types.Var]bool,
) bool {
	if visited[v] {
		return false
	}
	declScope := findLocalNonParamDeclScope(scope, v)
	if declScope == nil {
		return false
	}
	visited[v] = true
	info := ctx.pkg.TypesInfo
	var rhsExprs []ast.Expr
	ast.Inspect(declScope.body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
				for i, lhs := range x.Lhs {
					if id, ok := unwrapParens(lhs).(*ast.Ident); ok && info.ObjectOf(id) == v {
						rhsExprs = append(rhsExprs, x.Rhs[i])
					}
				}
			}
		case *ast.ValueSpec:
			if len(x.Names) == len(x.Values) {
				for i, name := range x.Names {
					if info.ObjectOf(name) == v {
						rhsExprs = append(rhsExprs, x.Values[i])
					}
				}
			}
		}
		return true
	})
	for _, rhs := range rhsExprs {
		if deferFuncExprVisiblyRecovers(ctx, scope, rhs, visited) {
			return true
		}
	}
	return false
}

func deferFuncExprVisiblyRecovers(
	ctx *fileGuardCtx,
	scope *funcScopeInfo,
	expr ast.Expr,
	visited map[*types.Var]bool,
) bool {
	if expr == nil || ctx == nil || ctx.pkg == nil || ctx.pkg.TypesInfo == nil {
		return false
	}
	info := ctx.pkg.TypesInfo
	fun := unwrapParens(expr)
	for {
		conv, ok := fun.(*ast.CallExpr)
		if !ok || len(conv.Args) != 1 {
			break
		}
		tv, ok := info.Types[conv.Fun]
		if !ok || !tv.IsType() {
			break
		}
		fun = unwrapParens(conv.Args[0])
	}
	if lit, ok := fun.(*ast.FuncLit); ok {
		return blockDirectlyCallsRecover(info, lit.Body)
	}
	if fn := calledFunc(info, fun); fn != nil {
		if recovers, known := ctx.samePkgFuncRecovers(fn); known {
			return recovers
		}
		return false
	}
	if id, ok := fun.(*ast.Ident); ok {
		if v, ok := info.ObjectOf(id).(*types.Var); ok {
			if visited == nil {
				visited = make(map[*types.Var]bool)
			}
			return deferFuncVarVisiblyRecovers(ctx, scope, v, visited)
		}
	}
	return false
}

func deferCallVisiblyRecovers(ctx *fileGuardCtx, scope *funcScopeInfo, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	return deferFuncExprVisiblyRecovers(ctx, scope, call.Fun, nil)
}

func (c *fileGuardCtx) recordExplicitRecoverPrePanic(facts map[pathID]ptrFacts) {
	if c.returnExitFacts != nil && c.iifeHasExplicitRecover {
		*c.returnExitFacts = append(*c.returnExitFacts, maps.Clone(facts))
	}
}

func (c *postUseCollector) recordExplicitRecoverPrePanic(state *postFlowState) {
	if c.iifeReturnExits != nil && c.iifeHasExplicitRecover {
		*c.iifeReturnExits = append(*c.iifeReturnExits, state.clone())
	}
}

func blockCanBackEdge(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil {
		return false
	}
	if !stmtListExitsEarly(info, body.List) {
		return true
	}
	esc := collectEscapingBranchTargets(body.List)
	return slices.Contains(esc.continues, "")
}

func (c *postUseCollector) latchLoopRecoverDefers(body *ast.BlockStmt) {
	if body == nil || (c.iifeHasRecoverDefer && c.iifeHasExplicitRecover) {
		return
	}
	info := c.ctx.pkg.TypesInfo
	for _, st := range body.List {
		ast.Inspect(st, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.DeferStmt:
				if x.Call != nil {
					if deferCallMayRecover(c.ctx, c.curScope, x.Call) {
						c.iifeHasRecoverDefer = true
					}
					if deferCallVisiblyRecovers(c.ctx, c.curScope, x.Call) {
						c.iifeHasRecoverDefer = true
						c.iifeHasExplicitRecover = true
					}
				}
			}
			return true
		})
		if stmtExitsEarly(info, st) {
			break
		}
	}
}

func recordGotoLoopIIFEExitsAndDefers(ctx *fileGuardCtx, body *ast.BlockStmt, exitFacts map[pathID]ptrFacts) {
	if body == nil || (ctx.returnExitFacts == nil && ctx.iifeDeferCalls == nil) {
		return
	}
	hasReturn := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt:
			if ctx.iifeDeferCalls != nil && x.Call != nil {
				*ctx.iifeDeferCalls = append(*ctx.iifeDeferCalls, x.Call)
				if deferCallMayRecover(ctx, ctx.funcScope, x.Call) {
					ctx.iifeHasRecoverDefer = true
				}
				if deferCallVisiblyRecovers(ctx, ctx.funcScope, x.Call) {
					ctx.iifeHasRecoverDefer = true
					ctx.iifeHasExplicitRecover = true
				}
			}
		case *ast.ReturnStmt:
			hasReturn = true
		}
		return true
	})
	if hasReturn && ctx.returnExitFacts != nil {
		*ctx.returnExitFacts = append(*ctx.returnExitFacts, maps.Clone(exitFacts))
	}
}

func rangeExprIsPanickingArrayPtr(info *types.Info, rs *ast.RangeStmt) bool {
	if info == nil || rs == nil || rs.X == nil || rs.Value == nil || isBlankIdent(rs.Value) {
		return false
	}
	t := info.TypeOf(rs.X)
	if t == nil {
		return false
	}
	arr, ok := arrayPointerElem(t)
	return ok && arr.Len() > 0
}

func exprMayPanic(info *types.Info, expr ast.Expr) bool {
	if info == nil || expr == nil {
		return false
	}
	mayPanic := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || mayPanic {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.StarExpr:
			if tv, ok := info.Types[x]; ok && !tv.IsType() {
				mayPanic = true
				return false
			}
		case *ast.SelectorExpr:
			if sel, ok := info.Selections[x]; ok {
				if sel.Indirect() {
					mayPanic = true
					return false
				}
				if sel.Kind() == types.MethodVal {
					if types.IsInterface(sel.Recv()) {
						mayPanic = true
						return false
					}
					if isPointerType(sel.Recv()) {
						if fn, ok := sel.Obj().(*types.Func); ok {
							if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && !isPointerType(sig.Recv().Type()) {
								mayPanic = true
								return false
							}
						}
					}
				}
			}
		case *ast.IndexExpr:
			if tv, ok := info.Types[x]; ok && tv.IsType() {
				return false
			}
			if xt := info.TypeOf(x.X); xt != nil {
				switch u := xt.Underlying().(type) {
				case *types.Slice, *types.Array, *types.TypeParam:
					mayPanic = true
					return false
				case *types.Basic:
					if u.Info()&types.IsString != 0 {
						mayPanic = true
						return false
					}
				case *types.Pointer:
					if _, isArr := u.Elem().Underlying().(*types.Array); isArr {
						mayPanic = true
						return false
					}
				case *types.Map:
					if typeMayPanicOnEquality(u.Key()) {
						mayPanic = true
						return false
					}
				}
			}
		case *ast.SliceExpr:
			mayPanic = true
			return false
		case *ast.TypeAssertExpr:
			if x.Type != nil {
				mayPanic = true
				return false
			}
		case *ast.BinaryExpr:
			switch x.Op {
			case token.QUO, token.REM:
				if intDivisorMayBeZero(info, info.TypeOf(x), x.Y) {
					mayPanic = true
					return false
				}
			case token.SHL, token.SHR:
				if shiftCountMayBeNegative(info, x.Y) {
					mayPanic = true
					return false
				}
			case token.EQL, token.NEQ:
				if !isNilExpr(info, x.X) && !isNilExpr(info, x.Y) &&
					(typeMayPanicOnEquality(info.TypeOf(x.X)) || typeMayPanicOnEquality(info.TypeOf(x.Y))) {
					mayPanic = true
					return false
				}
			}
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
			if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
				if len(x.Args) == 1 {
					dst := tv.Type.Underlying()
					isArrDst := false
					if _, ok := dst.(*types.Array); ok {
						isArrDst = true
					} else if ptr, ok := dst.(*types.Pointer); ok {
						if _, ok := ptr.Elem().Underlying().(*types.Array); ok {
							isArrDst = true
						}
					}
					if isArrDst {
						if argT := info.TypeOf(x.Args[0]); argT != nil {
							if _, isSlice := argT.Underlying().(*types.Slice); isSlice {
								mayPanic = true
								return false
							}
						}
					}
				}
				return true
			}
			if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
				if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin {
					switch b.Name() {
					case "panic", "close", "make":
						mayPanic = true
						return false
					case "delete":
						if len(x.Args) > 0 {
							if mt := info.TypeOf(x.Args[0]); mt != nil {
								if m, ok := mt.Underlying().(*types.Map); ok && typeMayPanicOnEquality(m.Key()) {
									mayPanic = true
									return false
								}
							}
						}
						return true
					default:
						return true
					}
				}
			}
			mayPanic = true
			return false
		}
		return true
	})
	return mayPanic
}

func intDivisorMayBeZero(info *types.Info, exprType types.Type, divisor ast.Expr) bool {
	if exprType == nil || !typeMayBeInt(exprType) {
		return false
	}
	tv, ok := info.Types[divisor]
	return !ok || tv.Value == nil || constant.Sign(tv.Value) == 0
}

func typeMayBeInt(t types.Type) bool {
	if tp, ok := types.Unalias(t).(*types.TypeParam); ok {
		return constraintMayMatchType(tp.Constraint(), typeMayBeInt)
	}
	basic, ok := t.Underlying().(*types.Basic)
	return ok && basic.Info()&types.IsInteger != 0
}

func constraintMayMatchType(c types.Type, pred func(types.Type) bool) bool {
	iface, ok := c.Underlying().(*types.Interface)
	if !ok || iface.NumEmbeddeds() == 0 {
		return true
	}
	for i := range iface.NumEmbeddeds() {
		emb := iface.EmbeddedType(i)
		if u, isUnion := emb.(*types.Union); isUnion {
			for j := range u.Len() {
				if pred(u.Term(j).Type()) {
					return true
				}
			}
			continue
		}
		if pred(emb) {
			return true
		}
	}
	return false
}

func shiftCountMayBeNegative(info *types.Info, count ast.Expr) bool {
	if tv, ok := info.Types[count]; ok && tv.Value != nil {
		return constant.Sign(tv.Value) < 0
	}
	t := info.TypeOf(count)
	return t == nil || typeMayBeSignedInt(t)
}

func typeMayBeSignedInt(t types.Type) bool {
	if tp, ok := types.Unalias(t).(*types.TypeParam); ok {
		return constraintMayMatchType(tp.Constraint(), typeMayBeSignedInt)
	}
	basic, ok := t.Underlying().(*types.Basic)
	return !ok || (basic.Info()&types.IsInteger != 0 && basic.Info()&types.IsUnsigned == 0)
}

func typeMayPanicOnEquality(t types.Type) bool {
	return typeMayPanicOnEqualityVisited(t, nil)
}

func typeMayPanicOnEqualityVisited(t types.Type, visited map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if visited[t] {
		return false
	}
	if tp, ok := t.(*types.TypeParam); ok {
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		return constraintMayMatchType(tp.Constraint(), func(sub types.Type) bool {
			return typeMayPanicOnEqualityVisited(sub, visited)
		})
	}
	switch u := t.Underlying().(type) {
	case *types.Interface:
		return true
	case *types.Struct:
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		for i := range u.NumFields() {
			if typeMayPanicOnEqualityVisited(u.Field(i).Type(), visited) {
				return true
			}
		}
		return false
	case *types.Array:
		if u.Len() == 0 {
			return false
		}
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		return typeMayPanicOnEqualityVisited(u.Elem(), visited)
	default:
		return false
	}
}

func assignLHSMayPanic(info *types.Info, lhs ast.Expr) bool {
	if info == nil || lhs == nil {
		return false
	}
	if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
		if xt := info.TypeOf(idx.X); xt != nil {
			if _, isMap := xt.Underlying().(*types.Map); isMap {
				return true
			}
		}
	}
	return exprMayPanic(info, lhs)
}

func typeSwitchAssignMayPanic(info *types.Info, assign ast.Stmt) bool {
	if info == nil || assign == nil {
		return false
	}
	checkAssert := func(e ast.Expr) bool {
		if ta, ok := unwrapParens(e).(*ast.TypeAssertExpr); ok && ta.Type == nil {
			return exprMayPanic(info, ta.X)
		}
		return exprMayPanic(info, e)
	}
	switch a := assign.(type) {
	case *ast.ExprStmt:
		return checkAssert(a.X)
	case *ast.AssignStmt:
		for _, rhs := range a.Rhs {
			if checkAssert(rhs) {
				return true
			}
		}
	}
	return false
}

func simpleStmtMayPanic(info *types.Info, stmt ast.Stmt) bool {
	if info == nil || stmt == nil {
		return false
	}
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		if len(s.Lhs) == 1 && len(s.Rhs) == 1 {
			switch s.Tok {
			case token.QUO_ASSIGN, token.REM_ASSIGN:
				if intDivisorMayBeZero(info, info.TypeOf(s.Lhs[0]), s.Rhs[0]) {
					return true
				}
			case token.SHL_ASSIGN, token.SHR_ASSIGN:
				if shiftCountMayBeNegative(info, s.Rhs[0]) {
					return true
				}
			}
		}
		isCommaOkAssert := len(s.Lhs) == 2 && len(s.Rhs) == 1
		for i, rhs := range s.Rhs {
			if isCommaOkAssert && i == 0 {
				if ta, ok := unwrapParens(rhs).(*ast.TypeAssertExpr); ok && ta.Type != nil {
					if exprMayPanic(info, ta.X) {
						return true
					}
					continue
				}
			}
			if exprMayPanic(info, rhs) {
				return true
			}
		}
		for _, lhs := range s.Lhs {
			if assignLHSMayPanic(info, lhs) {
				return true
			}
		}
		return false
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return false
		}
		for _, spec := range gd.Specs {
			if vs, ok := spec.(*ast.ValueSpec); ok {
				for _, val := range vs.Values {
					if exprMayPanic(info, val) {
						return true
					}
				}
			}
		}
		return false
	case *ast.ExprStmt:
		return exprMayPanic(info, s.X)
	case *ast.ReturnStmt:
		for _, r := range s.Results {
			if exprMayPanic(info, r) {
				return true
			}
		}
		return false
	case *ast.SendStmt:
		return true
	case *ast.IncDecStmt:
		return assignLHSMayPanic(info, s.X)
	case *ast.DeferStmt:
		if s.Call == nil {
			return false
		}
		if _, isLit := unwrapParens(s.Call.Fun).(*ast.FuncLit); !isLit {
			if exprMayPanic(info, s.Call.Fun) {
				return true
			}
		}
		for _, arg := range s.Call.Args {
			if exprMayPanic(info, arg) {
				return true
			}
		}
		return false
	case *ast.GoStmt:
		if s.Call == nil {
			return false
		}
		if _, isLit := unwrapParens(s.Call.Fun).(*ast.FuncLit); !isLit {
			if exprMayPanic(info, s.Call.Fun) {
				return true
			}
		}
		for _, arg := range s.Call.Args {
			if exprMayPanic(info, arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func blockDirectlyCallsRecover(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil || info == nil {
		return false
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if _, isNestedLit := n.(*ast.FuncLit); isNestedLit {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		id, ok := unwrapParens(call.Fun).(*ast.Ident)
		if !ok || id.Name != "recover" {
			return true
		}
		if _, isBuiltin := info.Uses[id].(*types.Builtin); isBuiltin {
			found = true
			return false
		}
		return true
	})
	return found
}

func (c *postUseCollector) isPathSafeInPostState(gp guardPath, state *postFlowState) bool {
	if gp.root == nil {
		return false
	}
	id := c.ctx.paths.intern(gp)
	if state.nonNilPaths[id] {
		return true
	}
	if gp.depth == 0 && c.ctx.pkgNonNilVars[gp.root] != "" {
		return true
	}
	pf := c.initFacts[id]
	if !pf.localNilEvidence && !gp.isMapLookup() && trustedTypeReason(gp.typ, c.ctx.trustedTypes) != "" {
		return true
	}
	return trustedPathReason(c.ctx, gp, c.initFacts) != ""
}

func (c *postUseCollector) allStrictPointerPrefixesSafeInPostState(gp guardPath, state *postFlowState) bool {
	for _, pref := range gp.strictPointerPrefixes() {
		if !c.isPathSafeInPostState(pref, state) {
			return false
		}
	}
	return true
}

func (c *postUseCollector) recordAliasUse(
	alias *trackedAlias,
	pos token.Pos,
	altPos token.Pos,
	panicking bool,
	localUncond bool,
	dominates bool,
) {
	unsafeIdx := firstUnsafePrefixIdx(alias.prefixSafe)
	masked := unsafeIdx >= 0
	maskedBy := ""
	if masked {
		maskedBy = alias.prefixes[unsafeIdx].display
	}
	posn := c.ctx.tf.Position(pos)
	altCol := 0
	if altPos.IsValid() {
		altPosn := c.ctx.tf.Position(altPos)
		if altPosn.Line == posn.Line && altPosn.Column != posn.Column {
			altCol = altPosn.Column
		}
	}
	c.directUseRecorded = true
	c.out = append(c.out, guardUseLoc{
		pos:            pos,
		line:           posn.Line,
		col:            posn.Column,
		altCol:         altCol,
		panicking:      panicking,
		unconditional:  dominates && localUncond,
		masked:         masked,
		maskedBy:       maskedBy,
		invalidated:    alias.invalidated,
		funcSuppressed: c.inFuncSuppressed,
		viaBackEdge:    c.inLoopBackEdge,
	})
	for _, mt := range alias.path.matchTargets() {
		if mt != "" && !slices.Contains(c.usedMatchTargets, mt) {
			c.usedMatchTargets = append(c.usedMatchTargets, mt)
		}
	}
	for _, pt := range alias.path.prefixTargetNames() {
		if pt != "" && !slices.Contains(c.usedPrefixTargets, pt) {
			c.usedPrefixTargets = append(c.usedPrefixTargets, pt)
		}
	}
	if masked {
		if localUncond && !c.ctx.isPosNoLintSuppressed(pos) {
			alias.prefixSafe[unsafeIdx] = true
		}
		return
	}
	if !localUncond || !panicking {
		return
	}
	// Suppressed panicking derefs do not propagate non-nil in either mode.
	if c.ctx.isPosNoLintSuppressed(pos) {
		return
	}
	alias.stopped = true
	alias.stopReason = aliasStoppedByUse
	alias.reassignedRaw = false
}

func (c *postUseCollector) invalidateByAddrPath(addrPath guardPath, state *postFlowState) {
	preEq := state.eqAliases.clone()
	targets := expandStorageWriteTargets(c.ctx.paths, preEq, addrPath)
	for _, tp := range targets {
		killBoolNilLinksForAddrPath(c.ctx.paths, tp, state.boolNilLinks)
		killErrLinksForAddrPath(c.ctx.paths, tp, state.errLinks)
	}
	killEqPartitionForAddrPath(c.ctx.paths, addrPath, &state.eqAliases)
	for id := range state.nonNilPaths {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.nonNilPaths, id)
		}
	}
	for id := range state.indepNonNil {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.indepNonNil, id)
		}
	}
	for id := range state.knownNilPaths {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.knownNilPaths, id)
		}
	}
	for id := range state.allElemsNonNil {
		gp := c.ctx.paths.get(id)
		if pathInvalidatedByWriteTargets(gp, targets) {
			delete(state.allElemsNonNil, id)
			continue
		}
		for _, tp := range targets {
			if tp.hasStrictPrefix(gp) {
				delete(state.allElemsNonNil, id)
				break
			}
		}
	}
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.isLiveStoppedForJoin() && pathInvalidatedByWriteTargets(a.path, targets) {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if pathInvalidatedByWriteTargets(a.path, targets) {
			a.invalidated = true
		}
		for j, pref := range a.prefixes {
			if a.prefixSafe[j] && pathInvalidatedByWriteTargets(pref, targets) {
				a.prefixSafe[j] = false
			}
		}
	}
}

func (c *postUseCollector) applyClosureInvalidation(
	lit *ast.FuncLit,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
) {
	if lit == nil || lit.Body == nil {
		return
	}
	if visited == nil {
		visited = make(map[*ast.FuncLit]bool)
	}
	if visited[lit] {
		return
	}
	visited[lit] = true
	c.applyNodeInvalidationToState(lit.Body, state, true, true, visited, nil)
}

func (c *postUseCollector) clearKnownNilByAddrPath(addrPath guardPath, state *postFlowState) {
	if len(state.knownNilPaths) == 0 {
		return
	}
	preEq := state.eqAliases.clone()
	targets := expandStorageWriteTargets(c.ctx.paths, preEq, addrPath)
	for id := range state.knownNilPaths {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.knownNilPaths, id)
		}
	}
}

func (c *postUseCollector) applyCallArgInvalidation(expr ast.Expr, state *postFlowState) {
	c.applyCallArgInvalidationVisited(expr, state, nil)
}

func (c *postUseCollector) applyStorageEscapeInvalidation(expr ast.Expr, state *postFlowState) {
	c.applyStorageEscapeInvalidationVisited(expr, state, nil)
}

func (c *postUseCollector) applyCallArgInvalidationVisited(
	expr ast.Expr,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
) {
	c.applyEscapingExprInvalidationWithMode(expr, state, visited, true)
}

func (c *postUseCollector) applyStorageEscapeInvalidationVisited(
	expr ast.Expr,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
) {
	c.applyEscapingExprInvalidationWithMode(expr, state, visited, false)
}

func (c *postUseCollector) applyEscapingExprInvalidationWithMode(
	expr ast.Expr,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
	callLevel bool,
) {
	if expr == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	invalidateAddr := func(tp guardPath) {
		if callLevel {
			c.invalidateByAddrPath(tp, state)
		} else {
			c.clearKnownNilByAddrPath(tp, state)
		}
	}
	invalidateUnderPath := func(sp guardPath) {
		cls, ad := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, sp, state.closures, state.addrAliases)
		for _, tid := range ad {
			invalidateAddr(c.ctx.paths.get(tid))
		}
		for _, lit := range cls {
			c.applyClosureInvalidation(lit, state, visited)
		}
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			c.applyClosureInvalidation(x, state, visited)
			return false
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if gp, st := decomposePath(info, x.X); st == pathOK {
					cls, held := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, gp, state.closures, state.addrAliases)
					invalidateAddr(gp)
					for _, tid := range held {
						invalidateAddr(c.ctx.paths.get(tid))
					}
					for _, lit := range cls {
						c.applyClosureInvalidation(lit, state, visited)
					}
					return false
				}
			}
		case *ast.SelectorExpr:
			if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, x); ok {
				addrTargets, _ := resolveMethodRecvTargets(c.ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
					return state.addrAliases[id]
				})
				for _, tp := range addrTargets {
					invalidateAddr(tp)
				}
			}
			if sp, st := decomposePath(info, x); st == pathOK {
				invalidateUnderPath(sp)
				return false
			}
		case *ast.IndexExpr:
			if sp, st := decomposePath(info, x); st == pathOK {
				invalidateUnderPath(sp)
				return false
			}
		case *ast.Ident:
			if v, ok := info.ObjectOf(x).(*types.Var); ok {
				invalidateUnderPath(bareVarPath(v))
			}
		}
		return true
	})
}

func (c *postUseCollector) invalidateStrictSubPathsByVar(targetVar *types.Var, state *postFlowState) {
	if targetVar == nil {
		return
	}
	killBoolNilLinksForStrictSubPaths(c.ctx.paths, targetVar, state.boolNilLinks)
	killErrLinksForStrictSubPaths(c.ctx.paths, targetVar, state.errLinks)
	killEqPartitionForStrictSubPaths(c.ctx.paths, targetVar, &state.eqAliases)
	bare := bareVarPath(targetVar)
	for id := range state.nonNilPaths {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.nonNilPaths, id)
		}
	}
	for id := range state.indepNonNil {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.indepNonNil, id)
		}
	}
	for id := range state.knownNilPaths {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.knownNilPaths, id)
		}
	}
	for id := range state.allElemsNonNil {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.allElemsNonNil, id)
		}
	}
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.isLiveStoppedForJoin() && (a.path.hasStrictPrefix(bare) || a.path.usesIndexKeyPrefix(bare)) {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if a.path.hasStrictPrefix(bare) || a.path.usesIndexKeyPrefix(bare) {
			a.invalidated = true
		}
		for j, pref := range a.prefixes {
			if a.prefixSafe[j] && (pref.hasStrictPrefix(bare) || pref.usesIndexKeyPrefix(bare)) {
				a.prefixSafe[j] = false
			}
		}
	}
}

func (c *postUseCollector) applyCallInvalidation(
	call *ast.CallExpr,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
	skipErrorsAs map[*ast.CallExpr]bool,
) {
	if call == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
		return
	}
	// 1. Builtin container mutations: delete(m, k) / clear(m) / clear(slice).
	preEq := state.eqAliases.clone()
	killBoolNilLinksForContainerMutationWithEq(info, c.ctx.paths, preEq, call, state.boolNilLinks)
	killErrLinksForContainerMutationWithEq(info, c.ctx.paths, preEq, call, state.errLinks)
	killEqPartitionForContainerMutation(info, c.ctx.paths, call, &state.eqAliases)
	for id := range state.nonNilPaths {
		if mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, call, c.ctx.paths.get(id)) {
			delete(state.nonNilPaths, id)
		}
	}
	for id := range state.indepNonNil {
		if mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, call, c.ctx.paths.get(id)) {
			delete(state.indepNonNil, id)
		}
	}
	for id := range state.knownNilPaths {
		if mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, call, c.ctx.paths.get(id)) {
			delete(state.knownNilPaths, id)
		}
	}
	if _, container, ok := resolveContainerMutationCall(info, call); ok {
		clearPostMapContainerAllElemsNonNil(c.ctx.paths, c.curScope, preEq, container, state.allElemsNonNil)
	}
	if _, container, ok := resolveSliceAppendOrCopyCall(info, call); ok {
		clearPostMapContainerAllElemsNonNil(c.ctx.paths, c.curScope, preEq, container, state.allElemsNonNil)
		containers := expandContainerAliases(c.ctx.paths, preEq, container)
		for id := range state.knownNilPaths {
			gp := c.ctx.paths.get(id)
			for _, ct := range containers {
				if gp.hasStrictPrefix(ct) {
					delete(state.knownNilPaths, id)
					break
				}
			}
		}
	}
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.isLiveStoppedForJoin() && mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, call, a.path) {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, call, a.path) {
			a.invalidated = true
		}
		for j, pref := range a.prefixes {
			if a.prefixSafe[j] && mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, call, pref) {
				a.prefixSafe[j] = false
			}
		}
	}

	// 2. Method calls: pointer-receiver implicit (&cfg).Load() / m.Reset() AND
	// address aliases held on the receiver (even for value-receiver methods).
	if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, call.Fun); ok {
		addrTargets, _ := resolveMethodRecvTargets(c.ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
			return state.addrAliases[id]
		})
		for _, tp := range addrTargets {
			c.invalidateByAddrPath(tp, state)
		}
		cls, held := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, recvPath, state.closures, state.addrAliases)
		for _, tid := range held {
			c.invalidateByAddrPath(c.ctx.paths.get(tid), state)
		}
		for _, lit := range cls {
			c.applyClosureInvalidation(lit, state, visited)
		}
	} else if sel, isSel := unwrapParens(call.Fun).(*ast.SelectorExpr); isSel {
		if selection, hasSel := info.Selections[sel]; hasSel && selection.Kind() == types.MethodVal {
			if recvBase, st := decomposePath(info, sel.X); st == pathOK {
				cls, held := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, recvBase, state.closures, state.addrAliases)
				for _, tid := range held {
					c.invalidateByAddrPath(c.ctx.paths.get(tid), state)
				}
				for _, lit := range cls {
					c.applyClosureInvalidation(lit, state, visited)
				}
			}
		}
	}

	// 3. Direct IIFE or stored closure / method-value invocation in call.Fun.
	fun := unwrapParens(call.Fun)
	if lit, ok := fun.(*ast.FuncLit); ok {
		c.applyClosureInvalidation(lit, state, visited)
	} else if fp, st := decomposePath(info, fun); st == pathOK {
		cls, held := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, fp, state.closures, state.addrAliases)
		for _, lit := range cls {
			c.applyClosureInvalidation(lit, state, visited)
		}
		for _, tid := range held {
			c.invalidateByAddrPath(c.ctx.paths.get(tid), state)
		}
	}

	// 4. Call arguments: &path (exempting bare target in errors.As while killing
	// strict sub-paths t.* on unchecked calls), addrAliases, inline/stored closures.
	if bName, isBuiltin := resolveBuiltinCallName(info, call); isBuiltin {
		switch bName {
		case "append":
			for _, arg := range call.Args[1:] {
				c.applyStorageEscapeInvalidationVisited(arg, state, visited)
			}
		case "copy":
			if len(call.Args) >= 2 {
				if dstPath, st := decomposePath(info, unwrapSliceExpr(call.Args[0])); st == pathOK {
					cls, ad := extractMapExprClosuresAndAddrs(info, c.ctx.paths, state.eqAliases, unwrapSliceExpr(call.Args[1]), state.closures, state.addrAliases)
					if len(cls) > 0 || len(ad) > 0 {
						for _, ct := range expandContainerAliases(c.ctx.paths, preEq, dstPath) {
							id := c.ctx.paths.intern(ct)
							if len(cls) > 0 {
								state.closures[id] = unionFuncLits(state.closures[id], cls)
							}
							if len(ad) > 0 {
								state.addrAliases[id] = unionPathIDs(state.addrAliases[id], ad)
							}
						}
					}
				}
			}
		}
		return
	}
	for _, arg := range call.Args {
		if isErrorsAsTargetAddr(info, call, arg) {
			if !skipErrorsAs[call] {
				if targetVar := matchErrorsAsTarget(info, call); targetVar != nil {
					unlinkEqPartition(&state.eqAliases, c.ctx.paths.bareVar(targetVar))
					killBoolNilLinksForVar(c.ctx.paths, targetVar, state.boolNilLinks)
					delete(state.errLinks, c.ctx.paths.bareVar(targetVar))
					c.invalidateStrictSubPathsByVar(targetVar, state)
				}
			}
			continue
		}
		c.applyCallArgInvalidationVisited(arg, state, visited)
	}
}

func collectScopedClosuresAndAddrs(
	ctx *fileGuardCtx,
	node ast.Node,
	baseClosures map[pathID][]*ast.FuncLit,
	baseAddrs map[pathID][]pathID,
) (map[pathID][]*ast.FuncLit, map[pathID][]pathID) {
	closures := make(map[pathID][]*ast.FuncLit, len(baseClosures))
	maps.Copy(closures, baseClosures)
	addrs := make(map[pathID][]pathID, len(baseAddrs))
	maps.Copy(addrs, baseAddrs)
	if node == nil {
		return closures, addrs
	}
	info := ctx.pkg.TypesInfo
	recordAssign := func(lhs, rhs []ast.Expr) {
		if len(lhs) != len(rhs) {
			return
		}
		for i, l := range lhs {
			if isBlankIdent(unwrapParens(l)) {
				continue
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, ctx.paths, eqPartition{}, rhs[i], closures, addrs)
			if lp, st := decomposePath(info, l); st == pathOK {
				id := ctx.paths.intern(lp)
				if len(cls) > 0 {
					closures[id] = unionFuncLits(closures[id], cls)
				}
				if len(ad) > 0 {
					addrs[id] = unionPathIDs(addrs[id], ad)
				}
				if lit := extractCompositeLit(info, rhs[i]); lit != nil {
					recordCompositeLitFieldAddrsInMap(info, ctx.paths, eqPartition{}, lp, lit, nil, closures, addrs, func(fid pathID, fcls []*ast.FuncLit, fad []pathID) {
						if len(fcls) > 0 {
							closures[fid] = unionFuncLits(closures[fid], fcls)
						}
						if len(fad) > 0 {
							addrs[fid] = unionPathIDs(addrs[fid], fad)
						}
					})
				}
				continue
			}
			if len(cls) > 0 || len(ad) > 0 {
				if base, ok := fallbackAddrHolderPath(info, l); ok {
					id := ctx.paths.intern(base)
					if len(cls) > 0 {
						closures[id] = unionFuncLits(closures[id], cls)
					}
					if len(ad) > 0 {
						addrs[id] = unionPathIDs(addrs[id], ad)
					}
				}
			}
		}
	}
	ast.Inspect(node, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN || x.Tok == token.DEFINE {
				recordAssign(x.Lhs, x.Rhs)
			}
		case *ast.SendStmt:
			if chPath, st := decomposePath(info, x.Chan); st == pathOK {
				cls, ad := extractMapExprClosuresAndAddrs(info, ctx.paths, eqPartition{}, x.Value, closures, addrs)
				id := ctx.paths.intern(chPath)
				if len(cls) > 0 {
					closures[id] = unionFuncLits(closures[id], cls)
				}
				if len(ad) > 0 {
					addrs[id] = unionPathIDs(addrs[id], ad)
				}
			}
		case *ast.DeclStmt:
			if gd, ok := x.Decl.(*ast.GenDecl); ok && gd.Tok == token.VAR {
				for _, spec := range gd.Specs {
					if vs, ok := spec.(*ast.ValueSpec); ok && len(vs.Names) == len(vs.Values) {
						lhs := make([]ast.Expr, len(vs.Names))
						for i, name := range vs.Names {
							lhs[i] = name
						}
						recordAssign(lhs, vs.Values)
					}
				}
			}
		}
		return true
	})
	return closures, addrs
}

func clearPostMapContainerAllElemsNonNil(
	paths *pathTable,
	scope *funcScopeInfo,
	preEq eqPartition,
	container guardPath,
	allElemsNonNil map[pathID]bool,
) {
	if len(allElemsNonNil) == 0 {
		return
	}
	containers := expandContainerAliases(paths, preEq, container)
	var field *types.Var
	if len(container.segs) > 0 && container.segs[len(container.segs)-1].kind == segField &&
		!isNonAliasingValueStructPath(scope, container, len(container.segs)) {
		field = container.segs[len(container.segs)-1].field
	}
	for id := range allElemsNonNil {
		gp := paths.get(id)
		cleared := false
		for _, c := range containers {
			if gp.hasPrefix(c) {
				delete(allElemsNonNil, id)
				cleared = true
				break
			}
		}
		if cleared {
			continue
		}
		if field != nil && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			gp.segs[len(gp.segs)-1].field == field &&
			!isNonAliasingValueStructPath(scope, gp, len(gp.segs)) {
			delete(allElemsNonNil, id)
		}
	}
}

func (c *postUseCollector) isRangeSourceAllElemsNonNil(
	rangeX ast.Expr,
	preNonNil map[pathID]bool,
	allElemsNonNil map[pathID]bool,
) bool {
	if rangeX == nil {
		return false
	}
	info := c.ctx.pkg.TypesInfo
	if lit := extractCompositeLit(info, rangeX); lit != nil {
		return compositeLitAllElemsNonNil(info, lit, nil, func(elemType types.Type, valExpr ast.Expr) bool {
			if isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != "" {
				return true
			}
			if preNonNil != nil {
				if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, valExpr)); st == pathOK && preNonNil[c.ctx.paths.intern(gp)] {
					return true
				}
			}
			return false
		})
	}
	if len(allElemsNonNil) == 0 {
		return false
	}
	targetExpr := unwrapParens(rangeX)
	if u, ok := targetExpr.(*ast.UnaryExpr); ok && u.Op == token.AND {
		targetExpr = unwrapParens(u.X)
	}
	if gp, st := decomposePath(info, targetExpr); st == pathOK {
		return allElemsNonNil[c.ctx.paths.intern(gp)]
	}
	return false
}

func (c *postUseCollector) applyRangeHeaderInvalidation(rs *ast.RangeStmt, state *postFlowState, valAllNonNil bool) {
	info := c.ctx.pkg.TypesInfo
	scope := c.curScope
	for _, l := range []ast.Expr{rs.Key, rs.Value} {
		if l == nil {
			continue
		}
		rhsNonNil := valAllNonNil && l == rs.Value
		preEq := state.eqAliases.clone()
		killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, nil, rhsNonNil, state.nonNilPaths)
		killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, nil, rhsNonNil, state.indepNonNil)
		killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, nil, false, state.knownNilPaths)
		killAllElemsNonNilForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, nil, nil, state.allElemsNonNil)
		killBoolNilLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, nil, state.boolNilLinks)
		killErrLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, nil, state.errLinks)
		killEqPartitionForAssignLHS(info, scope, c.ctx.paths, l, &state.eqAliases)
		for i := range state.aliases {
			a := &state.aliases[i]
			if a.stopped {
				if a.isLiveStoppedForJoin() {
					if lhsInvalidatesPath(info, l, a.path) {
						a.reassignedRaw = !rhsNonNil || !exprMatchesPath(info, l, a.path)
						if a.reassignedRaw {
							a.invalidated = true
						}
					} else if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, l, nil, rhsNonNil, a.path) {
						a.reassignedRaw = true
						a.invalidated = true
					}
				}
				continue
			}
			if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, l, nil, rhsNonNil, a.path) {
				a.invalidated = true
			}
			for j, pref := range a.prefixes {
				if a.prefixSafe[j] && assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, l, nil, rhsNonNil, pref) {
					a.prefixSafe[j] = false
				}
			}
		}
	}
}

func killNonNilPathsForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhsExpr ast.Expr,
	rhsNonNil bool,
	nonNilPaths map[pathID]bool,
) {
	if nonNilPaths == nil {
		return
	}
	var writeTargets []guardPath
	if lp, st := decomposePath(info, lhs); st == pathOK {
		writeTargets = expandStorageWriteTargets(paths, preEq, lp)
	}
	for id := range nonNilPaths {
		gp := paths.get(id)
		if rhsNonNil && (exprMatchesPath(info, lhs, gp) || containsGuardPath(writeTargets, gp)) {
			continue
		}
		if lhsInvalidatesPath(info, lhs, gp) ||
			pathInvalidatedByWriteTargets(gp, writeTargets) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, lhs, rhsExpr, rhsNonNil, gp) {
			delete(nonNilPaths, id)
		}
	}
}

func (c *postUseCollector) applyNodeInvalidationToState(
	node ast.Node,
	state *postFlowState,
	includeDeferCalls bool,
	isClosureBody bool,
	visited map[*ast.FuncLit]bool,
	skipErrorsAs map[*ast.CallExpr]bool,
) {
	if node == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	scope := c.curScope
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt:
			if x.Call == nil {
				return false
			}
			if includeDeferCalls {
				c.applyCallInvalidation(x.Call, state, visited, skipErrorsAs)
				return false
			}
			// Enclosing-function defer runs at function exit; only nested calls in args run now.
			for _, arg := range x.Call.Args {
				c.applyNodeInvalidationToState(arg, state, false, false, visited, nil)
			}
			return false
		case *ast.AssignStmt:
			isDirect := (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs)
			preEq := state.eqAliases.clone()
			for i, l := range x.Lhs {
				var rhsExpr ast.Expr
				if isDirect {
					rhsExpr = x.Rhs[i]
				}
				rhsNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
				if isDirect && isEscapingAssignLHS(l) {
					c.applyStorageEscapeInvalidationVisited(rhsExpr, state, visited)
				}
				killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, rhsExpr, isDirect && rhsNonNil, state.nonNilPaths)
				killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, rhsExpr, isDirect && rhsNonNil, state.indepNonNil)
				killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, rhsExpr, false, state.knownNilPaths)
				killAllElemsNonNilForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, nil, nil, state.allElemsNonNil)
				killBoolNilLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, rhsExpr, state.boolNilLinks)
				killErrLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, l, rhsExpr, state.errLinks)
				killEqPartitionForAssignLHS(info, scope, c.ctx.paths, l, &state.eqAliases)
				for k := range state.aliases {
					a := &state.aliases[k]
					if a.stopped && !a.isLiveStoppedForJoin() {
						continue
					}
					if isClosureBody && isDirect && rhsNonNil && exprMatchesPath(info, l, a.path) {
						continue
					}
					if a.stopped {
						if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, l, rhsExpr, rhsNonNil, a.path) {
							a.reassignedRaw = true
							a.invalidated = true
						}
						continue
					}
					if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, l, rhsExpr, rhsNonNil, a.path) {
						a.invalidated = true
					}
					for j, pref := range a.prefixes {
						if a.prefixSafe[j] && assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, l, rhsExpr, rhsNonNil, pref) {
							a.prefixSafe[j] = false
						}
					}
				}
			}
		case *ast.IncDecStmt:
			preEq := state.eqAliases.clone()
			killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, x.X, nil, false, state.nonNilPaths)
			killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, x.X, nil, false, state.indepNonNil)
			killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, x.X, nil, false, state.knownNilPaths)
			killAllElemsNonNilForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, x.X, nil, nil, state.allElemsNonNil)
			killBoolNilLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, x.X, nil, state.boolNilLinks)
			killErrLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, x.X, nil, state.errLinks)
			killEqPartitionForAssignLHS(info, scope, c.ctx.paths, x.X, &state.eqAliases)
			for k := range state.aliases {
				a := &state.aliases[k]
				if a.stopped && !a.isLiveStoppedForJoin() {
					continue
				}
				if a.stopped {
					if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, x.X, nil, false, a.path) {
						a.reassignedRaw = true
						a.invalidated = true
					}
					continue
				}
				if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, x.X, nil, false, a.path) {
					a.invalidated = true
				}
				for j, pref := range a.prefixes {
					if a.prefixSafe[j] && assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, x.X, nil, false, pref) {
						a.prefixSafe[j] = false
					}
				}
			}
		case *ast.RangeStmt:
			c.applyRangeHeaderInvalidation(x, state, false)
		case *ast.CallExpr:
			c.applyCallInvalidation(x, state, visited, skipErrorsAs)
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					c.applyStorageEscapeInvalidationVisited(kv.Value, state, visited)
				} else {
					c.applyStorageEscapeInvalidationVisited(elt, state, visited)
				}
			}
		case *ast.SendStmt:
			c.applyStorageEscapeInvalidationVisited(x.Value, state, visited)
		}
		return true
	})
}

type loopHeadState struct {
	nonNilPaths    map[pathID]bool
	indepNonNil    map[pathID]bool
	knownNilPaths  map[pathID]bool
	allElemsNonNil map[pathID]bool
	boolNilLinks   map[*types.Var]*boolGuardLink
	errLinks       map[pathID]*types.Var
	eqAliases      eqPartition
}

func (h loopHeadState) applyTo(state *postFlowState) {
	state.nonNilPaths = maps.Clone(h.nonNilPaths)
	state.indepNonNil = maps.Clone(h.indepNonNil)
	state.knownNilPaths = maps.Clone(h.knownNilPaths)
	state.allElemsNonNil = maps.Clone(h.allElemsNonNil)
	state.boolNilLinks = maps.Clone(h.boolNilLinks)
	state.errLinks = maps.Clone(h.errLinks)
	state.eqAliases = h.eqAliases.clone()
}

func (c *postUseCollector) computeLoopHeadState(
	loop ast.Node,
	bodyState *postFlowState,
	includeRangeMapEntry bool,
) loopHeadState {
	preNonNil := maps.Clone(bodyState.nonNilPaths)
	probe := &postFlowState{
		closures:       bodyState.closures,
		addrAliases:    bodyState.addrAliases,
		nonNilPaths:    maps.Clone(bodyState.nonNilPaths),
		indepNonNil:    maps.Clone(bodyState.indepNonNil),
		knownNilPaths:  maps.Clone(bodyState.knownNilPaths),
		allElemsNonNil: maps.Clone(bodyState.allElemsNonNil),
		boolNilLinks:   maps.Clone(bodyState.boolNilLinks),
		errLinks:       maps.Clone(bodyState.errLinks),
		eqAliases:      bodyState.eqAliases.clone(),
	}
	if probe.nonNilPaths == nil {
		probe.nonNilPaths = make(map[pathID]bool)
	}
	if probe.indepNonNil == nil {
		probe.indepNonNil = make(map[pathID]bool)
	}
	if probe.knownNilPaths == nil {
		probe.knownNilPaths = make(map[pathID]bool)
	}
	if probe.allElemsNonNil == nil {
		probe.allElemsNonNil = make(map[pathID]bool)
	}
	switch s := loop.(type) {
	case *ast.ForStmt:
		c.applyNodeInvalidationToState(s.Cond, probe, false, false, nil, nil)
		c.applyNodeInvalidationToState(s.Body, probe, false, false, nil, nil)
		c.applyNodeInvalidationToState(s.Post, probe, false, false, nil, nil)
	case *ast.RangeStmt:
		if includeRangeMapEntry {
			if mapPath, st := resolveGuardPath(c.ctx.pkg.TypesInfo, s.X); st == pathOK && mapPath.isMap {
				for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, probe.eqAliases, c.ctx.paths.intern(mapPath)) {
					probe.nonNilPaths[mid] = true
					probe.indepNonNil[mid] = true
					delete(probe.knownNilPaths, mid)
				}
			}
		}
		c.applyRangeHeaderInvalidation(s, probe, false)
		c.applyNodeInvalidationToState(s.Body, probe, false, false, nil, nil)
		if includeRangeMapEntry && s.Value != nil && c.isRangeSourceAllElemsNonNil(s.X, preNonNil, probe.allElemsNonNil) {
			if vp, st := resolveGuardPath(c.ctx.pkg.TypesInfo, s.Value); st == pathOK {
				vid := c.ctx.paths.intern(vp)
				probe.nonNilPaths[vid] = true
				probe.indepNonNil[vid] = true
				delete(probe.knownNilPaths, vid)
			}
		}
	}
	return loopHeadState{
		nonNilPaths:    probe.nonNilPaths,
		indepNonNil:    probe.indepNonNil,
		knownNilPaths:  probe.knownNilPaths,
		allElemsNonNil: probe.allElemsNonNil,
		boolNilLinks:   probe.boolNilLinks,
		errLinks:       probe.errLinks,
		eqAliases:      probe.eqAliases,
	}
}

// applyLoopBackEdgeInvalidation computes flow-sensitive back-edge and break-edge
// invalidation for a ForStmt or RangeStmt body: an invalidating write (e.g.,
// `n = n.Next`) followed unconditionally before loop end or `continue` by an
// exiting nil-guard (`if n == nil { return 1 }` / `break`) or flow-proven
// non-nil reassignment (`for n.Next != nil { n = n.Next }`) does NOT mark
// pre-write or post-loop uses as invalidated.
func (c *postUseCollector) applyLoopBackEdgeInvalidation(
	loop ast.Node,
	loopLabel string,
	bodyState *postFlowState,
	head loopHeadState,
) *loopBackEdgeSim {
	if c.curScope != nil && c.curScope.hasGoto {
		switch s := loop.(type) {
		case *ast.ForStmt:
			c.applyNodeInvalidationToState(s.Cond, bodyState, false, false, nil, nil)
			c.applyNodeInvalidationToState(s.Body, bodyState, false, false, nil, nil)
			c.applyNodeInvalidationToState(s.Post, bodyState, false, false, nil, nil)
		case *ast.RangeStmt:
			c.applyNodeInvalidationToState(s.Body, bodyState, false, false, nil, nil)
		}
		return nil
	}

	loopBreakCol := &loopDirtyBreakCollector{}
	sim := &loopBackEdgeSim{
		c:          c,
		base:       bodyState,
		loopLabel:  loopLabel,
		backEdge:   newLoopDirtyState(bodyState, loopHeadState{}),
		breakEdge:  newLoopDirtyState(bodyState, loopHeadState{}),
		breakStack: []loopBreakTarget{{label: loopLabel, collector: loopBreakCol}},
	}
	cur := newLoopDirtyState(bodyState, head)

	switch s := loop.(type) {
	case *ast.ForStmt:
		sim.post = s.Post
		if s.Cond != nil {
			cur, _ = sim.evalLoopCondDirty(s.Cond, cur)
		}
		exited := false
		if s.Body != nil {
			exited = sim.walkStmtList(s.Body.List, cur)
		}
		if !exited {
			if s.Post != nil {
				sim.walkStmt(s.Post, cur)
			}
			sim.backEdge.mergeDirtyOr(cur)
		}
	case *ast.RangeStmt:
		rangeValAllNonNil := c.isRangeSourceAllElemsNonNil(s.X, head.nonNilPaths, head.allElemsNonNil)
		sim.probeInto(cur, func(probe *postFlowState) {
			c.applyRangeHeaderInvalidation(s, probe, rangeValAllNonNil)
		})
		if rangeValAllNonNil && s.Value != nil {
			if vp, st := resolveGuardPath(c.ctx.pkg.TypesInfo, s.Value); st == pathOK {
				vid := c.ctx.paths.intern(vp)
				cur.nonNilPaths[vid] = true
				cur.indepNonNil[vid] = true
				delete(cur.knownNilPaths, vid)
				for k, a := range sim.base.aliases {
					if (!a.stopped || a.isLiveStoppedForJoin()) && a.path.equal(vp) {
						cur.aliasDirty[k] = false
					}
				}
			}
		}
		exited := false
		if s.Body != nil {
			exited = sim.walkStmtList(s.Body.List, cur)
		}
		if !exited {
			sim.backEdge.mergeDirtyOr(cur)
		}
	}

	for _, bs := range loopBreakCol.states {
		sim.sawBreak = true
		sim.breakEdge.mergeDirtyOr(bs)
	}

	applyLoopDirtyToState(sim.backEdge, bodyState)
	return sim
}

func applyLoopDirtyToState(dirty *loopDirtyState, state *postFlowState) {
	for i := range state.aliases {
		a := &state.aliases[i]
		if i >= len(dirty.aliasDirty) {
			continue
		}
		if a.stopped {
			if a.isLiveStoppedForJoin() && dirty.aliasDirty[i] {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if dirty.aliasDirty[i] {
			a.invalidated = true
		}
		for j := range a.prefixSafe {
			if a.prefixSafe[j] && j < len(dirty.prefixDirty[i]) && dirty.prefixDirty[i][j] {
				a.prefixSafe[j] = false
			}
		}
	}
}

func (c *postUseCollector) applyPostLoopDirtyToState(
	loop ast.Node,
	sim *loopBackEdgeSim,
	state *postFlowState,
	head loopHeadState,
) {
	info := c.ctx.pkg.TypesInfo
	postDirty := newLoopDirtyState(state, loopHeadState{})
	switch s := loop.(type) {
	case *ast.ForStmt:
		var condFalseD *loopDirtyState
		if s.Cond != nil {
			if val, isConst := boolConstValue(info, s.Cond); !isConst || !val {
				condFalseD = sim.backEdge.clone()
				condFalseD.nonNilPaths = maps.Clone(head.nonNilPaths)
				condFalseD.indepNonNil = maps.Clone(head.indepNonNil)
				condFalseD.knownNilPaths = maps.Clone(head.knownNilPaths)
				condFalseD.allElemsNonNil = maps.Clone(head.allElemsNonNil)
				condFalseD.boolNilLinks = maps.Clone(head.boolNilLinks)
				condFalseD.errLinks = maps.Clone(head.errLinks)
				condFalseD.eqAliases = head.eqAliases.clone()
				_, condFalseD = sim.evalLoopCondDirty(s.Cond, condFalseD)
				postDirty.mergeDirtyOr(condFalseD)
			}
		}
		postDirty.mergeDirtyOr(sim.breakEdge)
		head.applyTo(state)
		if condFalseD != nil && !sim.sawBreak {
			state.nonNilPaths = maps.Clone(condFalseD.nonNilPaths)
			state.indepNonNil = maps.Clone(condFalseD.indepNonNil)
			state.knownNilPaths = maps.Clone(condFalseD.knownNilPaths)
			state.allElemsNonNil = maps.Clone(condFalseD.allElemsNonNil)
			state.boolNilLinks = maps.Clone(condFalseD.boolNilLinks)
			state.errLinks = maps.Clone(condFalseD.errLinks)
			state.eqAliases = condFalseD.eqAliases.clone()
		}
	case *ast.RangeStmt:
		postDirty.mergeDirtyOr(sim.backEdge)
		postDirty.mergeDirtyOr(sim.breakEdge)
		head.applyTo(state)
	}
	applyLoopDirtyToState(postDirty, state)
}

type loopDirtyBreakCollector struct {
	states []*loopDirtyState
}

type loopBreakTarget struct {
	label     string
	collector *loopDirtyBreakCollector
}

type loopDirtyState struct {
	aliasDirty     []bool
	prefixDirty    [][]bool
	nonNilPaths    map[pathID]bool
	indepNonNil    map[pathID]bool
	knownNilPaths  map[pathID]bool
	allElemsNonNil map[pathID]bool
	boolNilLinks   map[*types.Var]*boolGuardLink
	errLinks       map[pathID]*types.Var
	eqAliases      eqPartition
}

func newLoopDirtyState(
	state *postFlowState,
	head loopHeadState,
) *loopDirtyState {
	out := &loopDirtyState{
		aliasDirty:     make([]bool, len(state.aliases)),
		prefixDirty:    make([][]bool, len(state.aliases)),
		nonNilPaths:    maps.Clone(head.nonNilPaths),
		indepNonNil:    maps.Clone(head.indepNonNil),
		knownNilPaths:  maps.Clone(head.knownNilPaths),
		allElemsNonNil: maps.Clone(head.allElemsNonNil),
		boolNilLinks:   maps.Clone(head.boolNilLinks),
		errLinks:       maps.Clone(head.errLinks),
		eqAliases:      head.eqAliases.clone(),
	}
	if out.nonNilPaths == nil {
		out.nonNilPaths = make(map[pathID]bool)
	}
	if out.indepNonNil == nil {
		out.indepNonNil = make(map[pathID]bool)
	}
	if out.knownNilPaths == nil {
		out.knownNilPaths = make(map[pathID]bool)
	}
	if out.allElemsNonNil == nil {
		out.allElemsNonNil = make(map[pathID]bool)
	}
	for i, a := range state.aliases {
		if len(a.prefixes) > 0 {
			out.prefixDirty[i] = make([]bool, len(a.prefixes))
		}
	}
	return out
}

func (d *loopDirtyState) clone() *loopDirtyState {
	out := &loopDirtyState{
		aliasDirty:     slices.Clone(d.aliasDirty),
		prefixDirty:    make([][]bool, len(d.prefixDirty)),
		nonNilPaths:    maps.Clone(d.nonNilPaths),
		indepNonNil:    maps.Clone(d.indepNonNil),
		knownNilPaths:  maps.Clone(d.knownNilPaths),
		allElemsNonNil: maps.Clone(d.allElemsNonNil),
		boolNilLinks:   maps.Clone(d.boolNilLinks),
		errLinks:       maps.Clone(d.errLinks),
		eqAliases:      d.eqAliases.clone(),
	}
	if out.nonNilPaths == nil {
		out.nonNilPaths = make(map[pathID]bool)
	}
	if out.indepNonNil == nil {
		out.indepNonNil = make(map[pathID]bool)
	}
	if out.knownNilPaths == nil {
		out.knownNilPaths = make(map[pathID]bool)
	}
	if out.allElemsNonNil == nil {
		out.allElemsNonNil = make(map[pathID]bool)
	}
	for i, p := range d.prefixDirty {
		out.prefixDirty[i] = slices.Clone(p)
	}
	return out
}

func (d *loopDirtyState) mergeDirtyOr(other *loopDirtyState) {
	_ = d.mergeDirtyOrChanged(other)
}

func (d *loopDirtyState) mergeDirtyOrChanged(other *loopDirtyState) bool {
	changed := false
	for i := range d.aliasDirty {
		if i < len(other.aliasDirty) && other.aliasDirty[i] && !d.aliasDirty[i] {
			d.aliasDirty[i] = true
			changed = true
		}
		for j := range d.prefixDirty[i] {
			if i < len(other.prefixDirty) && j < len(other.prefixDirty[i]) && other.prefixDirty[i][j] && !d.prefixDirty[i][j] {
				d.prefixDirty[i][j] = true
				changed = true
			}
		}
	}
	return changed
}

func (d *loopDirtyState) mergeOr(paths *pathTable, other *loopDirtyState) {
	d.mergeDirtyOr(other)
	d.boolNilLinks = joinBoolNilLinkMaps(paths, d.boolNilLinks, other.boolNilLinks, d.nonNilPaths, other.nonNilPaths)
	d.errLinks = joinErrLinks(d.errLinks, other.errLinks, d.nonNilPaths, other.nonNilPaths)
	d.nonNilPaths = intersectNonNilPaths(d.nonNilPaths, other.nonNilPaths)
	d.indepNonNil = intersectNonNilPaths(d.indepNonNil, other.indepNonNil)
	d.knownNilPaths = intersectNonNilPaths(d.knownNilPaths, other.knownNilPaths)
	d.allElemsNonNil = intersectNonNilPaths(d.allElemsNonNil, other.allElemsNonNil)
	d.eqAliases = intersectEqPartitions(d.eqAliases, other.eqAliases)
}

type loopBackEdgeSim struct {
	c          *postUseCollector
	parent     *loopBackEdgeSim
	base       *postFlowState
	loopLabel  string
	post       ast.Stmt
	backEdge   *loopDirtyState
	breakEdge  *loopDirtyState
	breakStack []loopBreakTarget
	sawBreak   bool
}

func (sim *loopBackEdgeSim) recordBreakDirty(label *ast.Ident, d *loopDirtyState) {
	if len(sim.breakStack) == 0 {
		return
	}
	if label == nil {
		top := sim.breakStack[len(sim.breakStack)-1]
		if top.collector != nil {
			top.collector.states = append(top.collector.states, d.clone())
		}
		return
	}
	for i := len(sim.breakStack) - 1; i >= 0; i-- {
		if sim.breakStack[i].label == label.Name {
			if sim.breakStack[i].collector != nil {
				sim.breakStack[i].collector.states = append(sim.breakStack[i].collector.states, d.clone())
			}
			return
		}
	}
}

func (sim *loopBackEdgeSim) probeInto(d *loopDirtyState, fn func(*postFlowState)) {
	probe := sim.base.clone()
	probe.nonNilPaths = maps.Clone(d.nonNilPaths)
	probe.indepNonNil = maps.Clone(d.indepNonNil)
	probe.knownNilPaths = maps.Clone(d.knownNilPaths)
	probe.allElemsNonNil = maps.Clone(d.allElemsNonNil)
	probe.boolNilLinks = maps.Clone(d.boolNilLinks)
	probe.errLinks = maps.Clone(d.errLinks)
	probe.eqAliases = d.eqAliases.clone()
	for i := range probe.aliases {
		probe.aliases[i].invalidated = false
		for j := range probe.aliases[i].prefixSafe {
			probe.aliases[i].prefixSafe[j] = true
		}
	}
	fn(probe)
	d.nonNilPaths = probe.nonNilPaths
	d.indepNonNil = probe.indepNonNil
	d.knownNilPaths = probe.knownNilPaths
	d.allElemsNonNil = probe.allElemsNonNil
	d.boolNilLinks = probe.boolNilLinks
	d.errLinks = probe.errLinks
	d.eqAliases = probe.eqAliases
	for i, a := range probe.aliases {
		if a.invalidated {
			d.aliasDirty[i] = true
		}
		for j, safe := range a.prefixSafe {
			if !safe {
				d.prefixDirty[i][j] = true
			}
		}
	}
}

func (sim *loopBackEdgeSim) applyNodeDirty(node ast.Node, d *loopDirtyState) {
	sim.applyNodeDirtyWithSkip(node, d, nil)
}

func (sim *loopBackEdgeSim) applyNodeDirtyWithSkip(node ast.Node, d *loopDirtyState, skipErrorsAs map[*ast.CallExpr]bool) {
	if node == nil {
		return
	}
	sim.probeInto(d, func(probe *postFlowState) {
		sim.c.applyNodeInvalidationToState(node, probe, false, false, nil, skipErrorsAs)
	})
}

type loopCondBranchState struct {
	dirty     *loopDirtyState
	eqPairs   [][2]guardPath
	uneqPairs [][2]guardPath
}

func (s loopCondBranchState) clone() loopCondBranchState {
	return loopCondBranchState{
		dirty:     s.dirty.clone(),
		eqPairs:   slices.Clone(s.eqPairs),
		uneqPairs: slices.Clone(s.uneqPairs),
	}
}

func joinLoopCondBranchStates(paths *pathTable, a, b loopCondBranchState) loopCondBranchState {
	joined := a.dirty.clone()
	joined.mergeOr(paths, b.dirty)
	return loopCondBranchState{
		dirty:     joined,
		eqPairs:   intersectCondPairs(a.eqPairs, b.eqPairs),
		uneqPairs: intersectCondPairs(a.uneqPairs, b.uneqPairs),
	}
}

func (sim *loopBackEdgeSim) evalLoopCondDirty(cond ast.Expr, in *loopDirtyState) (whenTrue, whenFalse *loopDirtyState) {
	tState, fState := sim.evalLoopCondDirtyBranch(loopCondBranchState{dirty: in.clone()}, cond, true)
	return tState.dirty, fState.dirty
}

func (sim *loopBackEdgeSim) evalLoopCondDirtyBranch(
	in loopCondBranchState,
	cond ast.Expr,
	evalExpr bool,
) (whenTrue, whenFalse loopCondBranchState) {
	info := sim.c.ctx.pkg.TypesInfo
	return evalShortCircuitCond(
		info,
		in,
		cond,
		true,
		false,
		func(s loopCondBranchState) loopCondBranchState { return s.clone() },
		func(a, b loopCondBranchState) loopCondBranchState {
			return joinLoopCondBranchStates(sim.c.ctx.paths, a, b)
		},
		func(cur loopCondBranchState, expr ast.Expr, _, _ bool) (loopCondBranchState, loopCondBranchState) {
			// Atomic sub-expression: apply side effects FIRST, then leaf refinements.
			base := cur.clone()
			if evalExpr {
				branchErrorsAs := collectBranchControlledErrorsAsCalls(info, expr)
				sim.applyNodeDirtyWithSkip(expr, base.dirty, branchErrorsAs)
				if (len(base.eqPairs) > 0 || len(base.uneqPairs) > 0) && condLeafHasPotentialCall(info, expr, branchErrorsAs) {
					base.eqPairs = nil
					base.uneqPairs = nil
				}
			}
			tState := base.clone()
			sim.applyAtomicCondDirty(&tState, expr, true)
			fState := base.clone()
			sim.applyAtomicCondDirty(&fState, expr, false)
			return tState, fState
		},
	)
}

func (sim *loopBackEdgeSim) applyAtomicCondDirty(st *loopCondBranchState, cond ast.Expr, condTrue bool) {
	info := sim.c.ctx.pkg.TypesInfo
	d := st.dirty
	eqL := eqLookupFromPartition(d.eqAliases)
	knownBaseline := knownNonNilFromMap(sim.c.ctx.paths, d.nonNilPaths, sim.c.ctx.pkgNonNilVars, d.eqAliases)
	knownNil := knownNilFromMap(sim.c.ctx.paths, d.knownNilPaths, d.eqAliases)
	impliedNonNil := make(map[pathID]bool)
	for _, gp := range collectCondImpliedPathsWithKnown(info, cond, condTrue, true, sim.c.ctx.paths, d.boolNilLinks, knownBaseline, knownNil, eqL) {
		for _, mid := range expandEqPathsWithPrefixes(sim.c.ctx.paths, d.eqAliases, sim.c.ctx.paths.intern(gp)) {
			impliedNonNil[mid] = true
		}
	}
	if len(d.errLinks) > 0 {
		if errVars := collectCondImpliedErrNilVars(info, cond, condTrue, d.boolNilLinks); len(errVars) > 0 {
			for id, ev := range d.errLinks {
				if slices.Contains(errVars, ev) {
					for _, mid := range expandEqPathsWithPrefixes(sim.c.ctx.paths, d.eqAliases, id) {
						impliedNonNil[mid] = true
					}
				}
			}
		}
	}
	mayMatchDirectErrorsAs := collectCondMayMatchErrorsAsTargets(info, cond, condTrue, nil)
	mayMatchAllErrorsAs := collectCondMayMatchErrorsAsTargets(info, cond, condTrue, d.boolNilLinks)
	impliedErrorsAs := collectCondImpliedErrorsAsTargets(info, cond, condTrue, d.boolNilLinks)
	indepErrLinks := maps.Clone(d.errLinks)
	indepEq := d.eqAliases.clone()
	indepKnownNil := maps.Clone(d.knownNilPaths)
	applyCondNonNilPaths(info, sim.c.ctx.paths, cond, condTrue, d.indepNonNil, indepKnownNil, d.boolNilLinks, indepErrLinks, &indepEq, sim.c.ctx.pkgNonNilVars)
	applyCondNonNilPaths(info, sim.c.ctx.paths, cond, condTrue, d.nonNilPaths, d.knownNilPaths, d.boolNilLinks, d.errLinks, &d.eqAliases, sim.c.ctx.pkgNonNilVars)
	if len(mayMatchAllErrorsAs) > 0 {
		sim.probeInto(d, func(probe *postFlowState) {
			for _, ptrVar := range mayMatchAllErrorsAs {
				sim.c.invalidateStrictSubPathsByVar(ptrVar, probe)
			}
		})
		for _, ptrVar := range mayMatchAllErrorsAs {
			st.eqPairs = filterCondPairsForVar(st.eqPairs, ptrVar)
			st.uneqPairs = filterCondPairsForVar(st.uneqPairs, ptrVar)
		}
	}
	for _, ptrVar := range mayMatchDirectErrorsAs {
		killBoolNilLinksForVar(sim.c.ctx.paths, ptrVar, d.boolNilLinks)
	}
	for _, ptrVar := range impliedErrorsAs {
		impliedNonNil[sim.c.ctx.paths.bareVar(ptrVar)] = true
	}
	if pairs := collectCondEqualPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		st.eqPairs = appendUniqueCondPairs(st.eqPairs, pairs)
	}
	if pairs := collectCondUnequalPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		st.uneqPairs = appendUniqueCondPairs(st.uneqPairs, pairs)
	}
	propagateMapCondPairs(
		sim.c.ctx.paths, sim.c.ctx.pkgNonNilVars, d.eqAliases,
		st.eqPairs, st.uneqPairs,
		d.indepNonNil, d.nonNilPaths, d.knownNilPaths, impliedNonNil,
		true,
	)
	for i, a := range sim.base.aliases {
		if a.stopped && !a.isLiveStoppedForJoin() {
			continue
		}
		if impliedNonNil[sim.c.ctx.paths.intern(a.path)] {
			d.aliasDirty[i] = false
		}
		for j, pref := range a.prefixes {
			if impliedNonNil[sim.c.ctx.paths.intern(pref)] {
				d.prefixDirty[i][j] = false
			}
		}
	}
}

func (sim *loopBackEdgeSim) applyCondDirty(cond ast.Expr, condTrue bool, d *loopDirtyState) {
	tState, fState := sim.evalLoopCondDirtyBranch(loopCondBranchState{dirty: d.clone()}, cond, false)
	if condTrue {
		*d = *tState.dirty
	} else {
		*d = *fState.dirty
	}
}

func (sim *loopBackEdgeSim) walkStmtList(stmts []ast.Stmt, d *loopDirtyState) bool {
	for _, stmt := range stmts {
		if sim.walkStmt(stmt, d) {
			return true
		}
	}
	return false
}

func (sim *loopBackEdgeSim) walkStmt(stmt ast.Stmt, d *loopDirtyState) bool {
	return sim.walkStmtWithLabel(stmt, d, "")
}

func (sim *loopBackEdgeSim) walkStmtWithLabel(stmt ast.Stmt, d *loopDirtyState, stmtLabel string) bool {
	if stmt == nil {
		return false
	}
	info := sim.c.ctx.pkg.TypesInfo
	scope := sim.c.curScope
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return sim.walkStmtList(s.List, d)

	case *ast.ReturnStmt:
		return true

	case *ast.BranchStmt:
		switch s.Tok {
		case token.CONTINUE:
			target := sim
			if s.Label != nil {
				target = nil
				for cur := sim; cur != nil; cur = cur.parent {
					if cur.loopLabel == s.Label.Name {
						target = cur
						break
					}
				}
			}
			if target != nil {
				contD := d.clone()
				if target.post != nil {
					target.walkStmt(target.post, contD)
				}
				target.backEdge.mergeDirtyOr(contD)
			}
			return true
		case token.BREAK:
			sim.recordBreakDirty(s.Label, d)
			return true
		case token.GOTO:
			return true
		}
		return false

	case *ast.ExprStmt:
		if kind, arg := matchTestifyRequireCall(info, s.X); kind == requireTrue || kind == requireFalse {
			if call, ok := unwrapParens(s.X).(*ast.CallExpr); ok {
				sim.applyNodeDirty(call.Fun, d)
				for _, a := range call.Args {
					if a == arg {
						tD, fD := sim.evalLoopCondDirty(arg, d)
						if kind == requireTrue {
							*d = *tD
						} else {
							*d = *fD
						}
						continue
					}
					sim.applyNodeDirty(a, d)
				}
				return false
			}
		}
		sim.applyNodeDirty(s.X, d)
		sim.applyTestifyRequireDirty(s.X, d)
		return isTerminatingCall(info, s.X)

	case *ast.IfStmt:
		if s.Init != nil && sim.walkStmt(s.Init, d) {
			return true
		}
		thenD, elseD := sim.evalLoopCondDirty(s.Cond, d)
		thenExits := false
		if s.Body != nil {
			thenExits = sim.walkStmtList(s.Body.List, thenD)
		}
		elseExits := false
		if s.Else != nil {
			elseExits = sim.walkStmt(s.Else, elseD)
		}

		switch {
		case thenExits && elseExits:
			return true
		case thenExits:
			*d = *elseD
		case elseExits:
			*d = *thenD
		default:
			thenD.mergeOr(sim.c.ctx.paths, elseD)
			*d = *thenD
		}
		return false

	case *ast.AssignStmt:
		isDirect := (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs)
		for _, rhs := range s.Rhs {
			sim.applyNodeDirty(rhs, d)
		}
		var rhsFlowNonNil []bool
		var rhsIndepNonNil []bool
		var rhsKnownNil []bool
		var preBoolLinks map[*types.Var]*boolGuardLink
		var preIndepKnown func(guardPath) bool
		var preKnownNil func(guardPath) bool
		preEq := d.eqAliases.clone()
		var eqBindings []directCopyEqBinding
		if isDirect {
			rhsFlowNonNil = make([]bool, len(s.Rhs))
			rhsIndepNonNil = make([]bool, len(s.Rhs))
			rhsKnownNil = make([]bool, len(s.Rhs))
			for i, rhs := range s.Rhs {
				rhsFlowNonNil[i] = sim.c.isExprFlowNonNil(rhs, d.nonNilPaths)
				rhsIndepNonNil[i] = sim.c.isExprFlowNonNil(rhs, d.indepNonNil)
				rhsKnownNil[i] = sim.c.isExprFlowKnownNil(rhs, d.knownNilPaths)
			}
			preBoolLinks = maps.Clone(d.boolNilLinks)
			preIndepKnown = knownNonNilFromMap(sim.c.ctx.paths, d.indepNonNil, sim.c.ctx.pkgNonNilVars, preEq)
			preKnownNil = knownNilFromMap(sim.c.ctx.paths, d.knownNilPaths, preEq)
			eqBindings = collectDirectCopyEqBindings(
				info, scope, sim.c.ctx.paths, preEq, s.Lhs, s.Rhs,
				func(id pathID) []pathID { return eqPartitionSorted(preEq, id) },
				nil,
			)
		}
		for i, lhs := range s.Lhs {
			var rhsExpr ast.Expr
			rhsNonNil := false
			rhsIndep := false
			rhsNil := false
			if isDirect {
				rhsExpr = s.Rhs[i]
				rhsNonNil = rhsFlowNonNil[i]
				rhsIndep = rhsIndepNonNil[i]
				rhsNil = rhsKnownNil[i]
				if isEscapingAssignLHS(lhs) {
					sim.probeInto(d, func(probe *postFlowState) {
						sim.c.applyStorageEscapeInvalidation(rhsExpr, probe)
					})
				}
			}
			var writeTargets []guardPath
			var starBases []guardPath
			if star, isStar := unwrapParens(lhs).(*ast.StarExpr); isStar {
				if bp, st := resolveGuardPath(info, star.X); st == pathOK && !bp.isMap {
					for _, id := range expandEqPathsWithPrefixes(sim.c.ctx.paths, preEq, sim.c.ctx.paths.intern(bp)) {
						if gp := sim.c.ctx.paths.get(id); gp.root != nil && !containsGuardPath(starBases, gp) {
							starBases = append(starBases, gp)
						}
					}
				}
			} else if lp, st := decomposePath(info, lhs); st == pathOK {
				writeTargets = expandStorageWriteTargets(sim.c.ctx.paths, preEq, lp)
			}
			rhsLit := extractCompositeLit(info, rhsExpr)
			preIndepForLit := maps.Clone(d.indepNonNil)
			updateNonNilPathsForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, lhs, rhsExpr, rhsNonNil, writeTargets, starBases, d.nonNilPaths)
			updateNonNilPathsForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, lhs, rhsExpr, rhsIndep, writeTargets, starBases, d.indepNonNil)
			updateAllElemsNonNilForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, lhs, rhsExpr, writeTargets, starBases, preIndepForLit, d.allElemsNonNil)
			updateKnownNilPathsForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, lhs, rhsExpr, rhsNil && !rhsNonNil, writeTargets, starBases, d.knownNilPaths)
			killBoolNilLinksForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, lhs, rhsExpr, d.boolNilLinks)
			killErrLinksForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, lhs, rhsExpr, d.errLinks)
			killEqPartitionForAssignLHS(info, scope, sim.c.ctx.paths, lhs, &d.eqAliases)
			for k, a := range sim.base.aliases {
				if a.stopped && !a.isLiveStoppedForJoin() {
					continue
				}
				litCoversDirect := false
				if isDirect && rhsLit != nil {
					for _, wt := range writeTargets {
						if a.path.hasStrictPrefix(wt) && compositeLitPathGuaranteedNonNil(info, wt, rhsLit, nil, a.path) {
							litCoversDirect = true
							break
						}
					}
				}
				if isDirect && (litCoversDirect || (rhsNonNil && (exprMatchesPath(info, lhs, a.path) || containsGuardPath(writeTargets, a.path)))) {
					d.aliasDirty[k] = false
				} else if isDirect && rhsLit != nil && len(starBases) > 0 {
					starHit := false
					starSafe := false
					for _, sb := range starBases {
						if a.path.hasStrictPrefix(sb) {
							starHit = true
							if compositeLitPathGuaranteedNonNil(info, sb, rhsLit, nil, a.path) {
								starSafe = true
							}
							break
						}
					}
					if starHit {
						d.aliasDirty[k] = !starSafe
					} else if pathInvalidatedByWriteTargets(a.path, writeTargets) || assignLHSMayInvalidateTargetWithEq(info, scope, sim.c.ctx.paths, preEq, lhs, rhsExpr, rhsNonNil, a.path) {
						d.aliasDirty[k] = true
					}
				} else if pathInvalidatedByWriteTargets(a.path, writeTargets) || assignLHSMayInvalidateTargetWithEq(info, scope, sim.c.ctx.paths, preEq, lhs, rhsExpr, rhsNonNil, a.path) {
					d.aliasDirty[k] = true
				}
				for j, pref := range a.prefixes {
					if isDirect && rhsNonNil && (exprMatchesPath(info, lhs, pref) || containsGuardPath(writeTargets, pref)) {
						d.prefixDirty[k][j] = false
					} else if pathInvalidatedByWriteTargets(pref, writeTargets) || assignLHSMayInvalidateTargetWithEq(info, scope, sim.c.ctx.paths, preEq, lhs, rhsExpr, rhsNonNil, pref) {
						d.prefixDirty[k][j] = true
					}
				}
			}
		}
		if isDirect {
			recordBoolNilLinksForDirectAssignWithKnown(info, scope, sim.c.ctx.paths, preEq, s.Lhs, s.Rhs, preBoolLinks, preIndepKnown, preKnownNil, &d.boolNilLinks)
			applyDirectCopyEqBindings(info, scope, sim.c.ctx.paths, preEq, s.Lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
				linkEqPartitionGroupWithOrigins(&d.eqAliases, group, origins, preEq)
			})
		} else if len(s.Lhs) >= 2 && len(s.Rhs) == 1 {
			recordMultiReturnErrLinks(info, sim.c.ctx.paths, preEq, s.Lhs, s.Rhs, &d.errLinks)
			if len(s.Lhs) == 2 {
				recordMapCommaOkBoolLink(info, scope, sim.c.ctx.paths, preEq, s.Lhs, s.Rhs, &d.boolNilLinks)
			}
		}
		return false

	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return false
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			if len(vs.Values) == 0 {
				for _, name := range vs.Names {
					if v, ok := isPtrOrMapVar(info, name); ok {
						d.knownNilPaths[sim.c.ctx.paths.bareVar(v)] = true
					}
				}
				continue
			}
			for _, val := range vs.Values {
				sim.applyNodeDirty(val, d)
			}
			if len(vs.Names) == len(vs.Values) {
				preBoolLinks := maps.Clone(d.boolNilLinks)
				preEq := d.eqAliases.clone()
				preIndepKnown := knownNonNilFromMap(sim.c.ctx.paths, d.indepNonNil, sim.c.ctx.pkgNonNilVars, preEq)
				preKnownNil := knownNilFromMap(sim.c.ctx.paths, d.knownNilPaths, preEq)
				lhs := make([]ast.Expr, len(vs.Names))
				rhsNonNil := make([]bool, len(vs.Values))
				rhsIndep := make([]bool, len(vs.Values))
				rhsNil := make([]bool, len(vs.Values))
				for i, val := range vs.Values {
					lhs[i] = vs.Names[i]
					rhsNonNil[i] = sim.c.isExprFlowNonNil(val, d.nonNilPaths)
					rhsIndep[i] = sim.c.isExprFlowNonNil(val, d.indepNonNil)
					rhsNil[i] = sim.c.isExprFlowKnownNil(val, d.knownNilPaths)
				}
				eqBindings := collectDirectCopyEqBindings(
					info, scope, sim.c.ctx.paths, preEq, lhs, vs.Values,
					func(id pathID) []pathID { return eqPartitionSorted(preEq, id) },
					nil,
				)
				for i, name := range vs.Names {
					if gp, st := resolveGuardPath(info, name); st == pathOK {
						id := sim.c.ctx.paths.intern(gp)
						if rhsNonNil[i] {
							d.nonNilPaths[id] = true
						}
						if rhsIndep[i] {
							d.indepNonNil[id] = true
						}
						if rhsNil[i] && !rhsNonNil[i] {
							d.knownNilPaths[id] = true
						}
					}
					if lit := extractCompositeLit(info, vs.Values[i]); lit != nil {
						if bp, ok := structAssignTargetPath(info, name); ok {
							markCompositeLitNonNilPaths(info, sim.c.ctx.paths, bp, lit, nil, d.nonNilPaths, nil)
							markCompositeLitNonNilPaths(info, sim.c.ctx.paths, bp, lit, nil, d.indepNonNil, nil)
							markCompositeLitAllElemsNonNil(info, sim.c.ctx.paths, bp, lit, nil, d.indepNonNil, d.allElemsNonNil)
						}
					}
				}
				recordBoolNilLinksForDirectAssignWithKnown(info, scope, sim.c.ctx.paths, preEq, lhs, vs.Values, preBoolLinks, preIndepKnown, preKnownNil, &d.boolNilLinks)
				applyDirectCopyEqBindings(info, scope, sim.c.ctx.paths, preEq, lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
					linkEqPartitionGroupWithOrigins(&d.eqAliases, group, origins, preEq)
				})
			}
		}
		return false

	case *ast.SwitchStmt:
		if s.Init != nil && sim.walkStmt(s.Init, d) {
			return true
		}
		sim.applyNodeDirty(s.Tag, d)
		if s.Body == nil {
			return false
		}
		col := &loopDirtyBreakCollector{}
		sim.breakStack = append(sim.breakStack, loopBreakTarget{label: stmtLabel, collector: col})
		exited := sim.walkSwitchClauses(s.Tag, s.Body.List, d, col, true)
		sim.breakStack = sim.breakStack[:len(sim.breakStack)-1]
		return exited

	case *ast.TypeSwitchStmt:
		if s.Init != nil && sim.walkStmt(s.Init, d) {
			return true
		}
		sim.applyNodeDirty(s.Assign, d)
		if s.Body == nil {
			return false
		}
		col := &loopDirtyBreakCollector{}
		sim.breakStack = append(sim.breakStack, loopBreakTarget{label: stmtLabel, collector: col})
		exited := sim.walkSwitchClauses(nil, s.Body.List, d, col, false)
		sim.breakStack = sim.breakStack[:len(sim.breakStack)-1]
		return exited

	case *ast.SelectStmt:
		if s.Body == nil {
			return false
		}
		col := &loopDirtyBreakCollector{}
		sim.breakStack = append(sim.breakStack, loopBreakTarget{label: stmtLabel, collector: col})
		var surviving []*loopDirtyState
		for _, item := range s.Body.List {
			cc, ok := item.(*ast.CommClause)
			if !ok {
				continue
			}
			commD := d.clone()
			if cc.Comm != nil {
				sim.walkStmt(cc.Comm, commD)
			}
			exited := sim.walkStmtList(cc.Body, commD)
			if !exited {
				surviving = append(surviving, commD)
			}
		}
		sim.breakStack = sim.breakStack[:len(sim.breakStack)-1]
		surviving = append(surviving, col.states...)
		if len(surviving) == 0 {
			return true
		}
		merged := surviving[0]
		for _, next := range surviving[1:] {
			merged.mergeOr(sim.c.ctx.paths, next)
		}
		*d = *merged
		return false

	case *ast.ForStmt:
		return sim.walkNestedForStmt(s, stmtLabel, d)

	case *ast.RangeStmt:
		return sim.walkNestedRangeStmt(s, stmtLabel, d)

	case *ast.LabeledStmt:
		lbl := ""
		if s.Label != nil {
			lbl = s.Label.Name
		}
		return sim.walkStmtWithLabel(s.Stmt, d, lbl)

	default:
		sim.applyNodeDirty(s, d)
		return false
	}
}

func (sim *loopBackEdgeSim) walkSwitchClauses(
	tag ast.Expr,
	stmts []ast.Stmt,
	d *loopDirtyState,
	breakCol *loopDirtyBreakCollector,
	refineConds bool,
) bool {
	remaining := d.clone()
	caseEntries := make(map[int]*loopDirtyState, len(stmts))
	if refineConds {
		for idx, item := range stmts {
			cc, ok := item.(*ast.CaseClause)
			if !ok || len(cc.List) == 0 {
				continue
			}
			var matchEdges []*loopDirtyState
			for _, expr := range cc.List {
				if tag == nil {
					exprD, nextRemaining := sim.evalLoopCondDirty(expr, remaining)
					matchEdges = append(matchEdges, exprD)
					remaining = nextRemaining
					continue
				}
				sim.applyNodeDirtyWithSkip(expr, remaining, nil)
				exprD := remaining.clone()
				cond := switchCaseCondExpr(tag, expr)
				sim.applyCondDirty(cond, true, exprD)
				matchEdges = append(matchEdges, exprD)
				sim.applyCondDirty(cond, false, remaining)
			}
			if len(matchEdges) > 0 {
				joined := matchEdges[0]
				for _, next := range matchEdges[1:] {
					joined.mergeOr(sim.c.ctx.paths, next)
				}
				caseEntries[idx] = joined
			}
		}
	}

	var surviving []*loopDirtyState
	hasDefault := false
	var prevFallthrough *loopDirtyState
	for idx, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}
		var caseD *loopDirtyState
		if len(cc.List) == 0 {
			hasDefault = true
			caseD = remaining.clone()
		} else if entry := caseEntries[idx]; entry != nil {
			caseD = entry
		} else {
			caseD = d.clone()
		}
		if prevFallthrough != nil {
			caseD.mergeOr(sim.c.ctx.paths, prevFallthrough)
		}
		exited := sim.walkStmtList(cc.Body, caseD)
		if !exited && caseClauseEndsWithFallthrough(cc.Body) {
			prevFallthrough = caseD
			continue
		}
		prevFallthrough = nil
		if !exited {
			surviving = append(surviving, caseD)
		}
	}
	if breakCol != nil {
		surviving = append(surviving, breakCol.states...)
	}
	if !hasDefault {
		surviving = append(surviving, remaining)
	}
	if len(surviving) == 0 {
		return true
	}
	merged := surviving[0]
	for _, next := range surviving[1:] {
		merged.mergeOr(sim.c.ctx.paths, next)
	}
	*d = *merged
	return false
}

func nodeHasUnprotectedUse(info *types.Info, node ast.Node, target guardPath) bool {
	if node == nil {
		return false
	}
	found := false
	calledSels := make(map[*ast.SelectorExpr]bool)
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				if nodeHasUnprotectedUse(info, x.X, target) {
					found = true
					return false
				}
				if !condImpliesPathNilState(info, x.X, target, x.Op == token.LAND, true) &&
					nodeHasUnprotectedUse(info, x.Y, target) {
					found = true
				}
				return false
			}
		}
		if isUseOfPath(info, n, target, calledSels) {
			found = true
			return false
		}
		return true
	})
	return found
}

func blockExitsEarlyWithoutGoto(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil {
		return false
	}
	return stmtListExitsEarlyFlags(info, body.List, false)
}

func stmtListExitsEarly(info *types.Info, stmts []ast.Stmt) bool {
	return stmtListExitsEarlyFlags(info, stmts, true)
}

func stmtListExitsEarlyFlags(info *types.Info, stmts []ast.Stmt, countGoto bool) bool {
	exits := false
	for _, stmt := range stmts {
		if _, isLabeled := stmt.(*ast.LabeledStmt); isLabeled {
			exits = false
		}
		if stmtExitsEarlyFlags(info, stmt, countGoto) {
			exits = true
		}
	}
	return exits
}

func stmtExitsEarly(info *types.Info, stmt ast.Stmt) bool {
	return stmtExitsEarlyFlags(info, stmt, true)
}

func stmtExitsEarlyFlags(info *types.Info, stmt ast.Stmt, countGoto bool) bool {
	if stmt == nil {
		return false
	}
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return stmtListExitsEarlyFlags(info, s.List, countGoto)
	case *ast.ReturnStmt:
		return true
	case *ast.BranchStmt:
		if s.Tok == token.GOTO {
			return countGoto
		}
		return s.Tok == token.BREAK || s.Tok == token.CONTINUE
	case *ast.ExprStmt:
		return isTerminatingCall(info, s.X)
	case *ast.IfStmt:
		return s.Else != nil &&
			s.Body != nil &&
			stmtListExitsEarlyFlags(info, s.Body.List, countGoto) &&
			stmtExitsEarlyFlags(info, s.Else, countGoto)
	case *ast.SwitchStmt:
		return switchBodyExitsEarlyFlags(info, s.Body, countGoto)
	case *ast.TypeSwitchStmt:
		return switchBodyExitsEarlyFlags(info, s.Body, countGoto)
	case *ast.SelectStmt:
		return selectBodyExitsEarlyFlags(info, s.Body, "", countGoto)
	case *ast.ForStmt:
		return forStmtNeverFallsThrough(info, s, "", countGoto)
	case *ast.LabeledStmt:
		lbl := ""
		if s.Label != nil {
			lbl = s.Label.Name
		}
		switch inner := s.Stmt.(type) {
		case *ast.SelectStmt:
			return selectBodyExitsEarlyFlags(info, inner.Body, lbl, countGoto)
		case *ast.ForStmt:
			return forStmtNeverFallsThrough(info, inner, lbl, countGoto)
		default:
			return stmtExitsEarlyFlags(info, s.Stmt, countGoto)
		}
	}
	return false
}

func selectHasLocalBreak(body *ast.BlockStmt, label string) bool {
	if body == nil {
		return false
	}
	for _, item := range body.List {
		cc, ok := item.(*ast.CommClause)
		if !ok {
			continue
		}
		esc := collectEscapingBranchTargets(cc.Body)
		if slices.Contains(esc.breaks, "") || (label != "" && slices.Contains(esc.breaks, label)) {
			return true
		}
	}
	return false
}

func selectBodyExitsEarlyFlags(info *types.Info, body *ast.BlockStmt, label string, countGoto bool) bool {
	if body == nil {
		return false
	}
	if len(body.List) == 0 {
		return true
	}
	if selectHasLocalBreak(body, label) {
		return false
	}
	for _, item := range body.List {
		cc, ok := item.(*ast.CommClause)
		if !ok {
			return false
		}
		if !stmtListExitsEarlyFlags(info, cc.Body, countGoto) {
			return false
		}
	}
	return true
}

func forStmtNeverFallsThrough(info *types.Info, s *ast.ForStmt, label string, countGoto bool) bool {
	if s == nil {
		return false
	}
	alwaysEnters := s.Cond == nil
	if !alwaysEnters {
		if val, isConst := boolConstValue(info, s.Cond); isConst && val {
			alwaysEnters = true
		}
	}
	if !alwaysEnters {
		return false
	}
	if s.Body == nil {
		return true
	}
	esc := collectEscapingBranchTargets(s.Body.List)
	if slices.Contains(esc.breaks, "") || (label != "" && slices.Contains(esc.breaks, label)) {
		return false
	}
	if !countGoto && hasEscapingGotoTarget(s.Body.List, esc.gotos) {
		return false
	}
	return true
}

func switchBodyExitsEarlyFlags(info *types.Info, body *ast.BlockStmt, countGoto bool) bool {
	if body == nil || len(body.List) == 0 || hasSwitchBreak(body) {
		return false
	}
	hasDefault := false
	lastFellThrough := false
	for _, item := range body.List {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}
		if len(cc.List) == 0 {
			hasDefault = true
		}
		if stmtListExitsEarlyFlags(info, cc.Body, countGoto) {
			lastFellThrough = false
			continue
		}
		if caseClauseEndsWithFallthrough(cc.Body) {
			lastFellThrough = true
			continue
		}
		return false
	}
	return hasDefault && !lastFellThrough
}

// --- Closure scope analysis (Finding 3a) ---

type cfgNodeLoc struct {
	block   *cfg.Block
	nodeIdx int
}

type funcScopeCFG struct {
	graph            *cfg.CFG
	nodeLocs         map[ast.Node]cfgNodeLoc
	rangeLoopBlocks  map[*ast.RangeStmt]*cfg.Block
	selectCaseBlocks map[*ast.CommClause]*cfg.Block
}

type varWrite struct {
	node         ast.Node  // writing AST node (AssignStmt, IncDecStmt, ReturnStmt, CallExpr, RangeStmt)
	pos          token.Pos // End() of writing statement (or header end for RangeStmt)
	inClosure    bool
	ownerLit     *ast.FuncLit // direct child FuncLit of this scope containing the write, if inClosure
	loops        map[ast.Node]bool
	rangeLoop    *ast.RangeStmt  // non-nil for RangeStmt header writes (`for _, v = range ...`)
	selectClause *ast.CommClause // non-nil for SelectStmt CommClause AssignStmt writes (`case v = <-ch:`)
	forPostLoop  *ast.ForStmt    // non-nil for Go 1.22+ ForStmt.Post write to ForStmt.Init-defined loop var
	explicitNil  bool            // true when the write assigns literal nil / (*T)(nil)
}

type funcScopeInfo struct {
	parent            *funcScopeInfo
	lit               *ast.FuncLit // non-nil when this scope belongs to a FuncLit body
	body              *ast.BlockStmt
	info              *types.Info
	cfgBuilt          bool
	scopeCFG          *funcScopeCFG
	namedResults      map[*types.Var]int
	hasResultReturn   bool
	writes            map[*types.Var][]varWrite
	addrTaken         map[*types.Var]bool
	loopHeaderDefVars map[*types.Var]ast.Node
	syncIIFEs         map[*ast.FuncLit]token.Pos
	syncStoredLits    map[*ast.FuncLit]bool
	deferStoredLits   map[*ast.FuncLit]bool
	deferOnlyLits     map[*ast.FuncLit]bool
	hasGoto           bool
	gotoTargetLabels  map[string]bool
	go122LoopVar      bool
}

func (s *funcScopeInfo) isGotoTargetLabel(name string) bool {
	return s != nil && name != "" && s.gotoTargetLabels[name]
}

type scopeClosureTracker struct {
	inlineDeferLits map[*ast.FuncLit]bool
	varLits         map[*types.Var][]*ast.FuncLit
	varCopiedTo     map[*types.Var][]*types.Var
	varNonLitWrite  map[*types.Var]bool
	varCalledSync   map[*types.Var]bool
	varCalledDefer  map[*types.Var]bool
	varEscapes      map[*types.Var]bool
	callFunIdents   map[*ast.Ident]bool
	assignLHSIdents map[*ast.Ident]bool
}

func newScopeClosureTracker() *scopeClosureTracker {
	return &scopeClosureTracker{
		inlineDeferLits: make(map[*ast.FuncLit]bool),
		varLits:         make(map[*types.Var][]*ast.FuncLit),
		varCopiedTo:     make(map[*types.Var][]*types.Var),
		varNonLitWrite:  make(map[*types.Var]bool),
		varCalledSync:   make(map[*types.Var]bool),
		varCalledDefer:  make(map[*types.Var]bool),
		varEscapes:      make(map[*types.Var]bool),
		callFunIdents:   make(map[*ast.Ident]bool),
		assignLHSIdents: make(map[*ast.Ident]bool),
	}
}

type scopeWalkState struct {
	loops        []ast.Node
	inClosure    bool
	ownerLit     *ast.FuncLit
	forPostLoop  *ast.ForStmt
	forPostDefs  map[*types.Var]bool
	selectClause *ast.CommClause
	nonSyncCalls map[*ast.CallExpr]bool
	ct           *scopeClosureTracker
}

func isGo122LoopVarSemantics(info *types.Info, file *ast.File) bool {
	if file != nil && info != nil && info.FileVersions != nil {
		if ver := info.FileVersions[file]; ver != "" && version.Compare(ver, "go1.22") < 0 {
			return false
		}
	}
	return true
}

func collectFuncScopeInfo(
	info *types.Info,
	file *ast.File,
	lit *ast.FuncLit,
	fnType *ast.FuncType,
	body *ast.BlockStmt,
	parent *funcScopeInfo,
) *funcScopeInfo {
	go122 := isGo122LoopVarSemantics(info, file)
	namedResults, _ := collectNamedResultVars(info, fnType)
	scope := &funcScopeInfo{
		parent:            parent,
		lit:               lit,
		body:              body,
		info:              info,
		namedResults:      namedResults,
		writes:            make(map[*types.Var][]varWrite),
		addrTaken:         make(map[*types.Var]bool),
		loopHeaderDefVars: make(map[*types.Var]ast.Node),
		syncIIFEs:         make(map[*ast.FuncLit]token.Pos),
		syncStoredLits:    make(map[*ast.FuncLit]bool),
		deferStoredLits:   make(map[*ast.FuncLit]bool),
		deferOnlyLits:     make(map[*ast.FuncLit]bool),
		go122LoopVar:      go122,
	}
	if body == nil {
		return scope
	}
	ct := newScopeClosureTracker()
	walkFuncScopeNode(info, scope, body, scopeWalkState{
		nonSyncCalls: make(map[*ast.CallExpr]bool),
		ct:           ct,
	})
	finalizeClosureTracker(scope, ct)
	return scope
}

func (s *funcScopeInfo) ensureCFG() *funcScopeCFG {
	if s == nil || s.body == nil {
		return nil
	}
	if s.cfgBuilt {
		return s.scopeCFG
	}
	s.cfgBuilt = true
	g := cfg.New(s.body, func(call *ast.CallExpr) bool {
		return !isTerminatingCall(s.info, call)
	})
	sc := &funcScopeCFG{
		graph:            g,
		nodeLocs:         make(map[ast.Node]cfgNodeLoc),
		rangeLoopBlocks:  make(map[*ast.RangeStmt]*cfg.Block),
		selectCaseBlocks: make(map[*ast.CommClause]*cfg.Block),
	}
	for _, b := range g.Blocks {
		switch b.Kind {
		case cfg.KindRangeLoop:
			if rs, ok := b.Stmt.(*ast.RangeStmt); ok {
				sc.rangeLoopBlocks[rs] = b
			}
		case cfg.KindSelectCaseBody:
			if cc, ok := b.Stmt.(*ast.CommClause); ok {
				sc.selectCaseBlocks[cc] = b
			}
		}
		for idx, node := range b.Nodes {
			loc := cfgNodeLoc{block: b, nodeIdx: idx}
			ast.Inspect(node, func(n ast.Node) bool {
				if n == nil {
					return false
				}
				switch n.(type) {
				case *ast.FuncLit:
					if _, exists := sc.nodeLocs[n]; !exists {
						sc.nodeLocs[n] = loc
					}
					return false
				case *ast.AssignStmt, *ast.IncDecStmt, *ast.ReturnStmt, *ast.CallExpr:
					if _, exists := sc.nodeLocs[n]; !exists {
						sc.nodeLocs[n] = loc
					}
				}
				return true
			})
		}
	}
	s.scopeCFG = sc
	return sc
}

// isFreshLoopBackEdgeTarget reports whether entering block b transitions to
// the next iteration of a loop in which v gets a fresh per-iteration binding.
func isFreshLoopBackEdgeTarget(b *cfg.Block, v *types.Var, s *funcScopeInfo) bool {
	if b == nil || b.Stmt == nil {
		return false
	}
	switch b.Kind {
	case cfg.KindRangeLoop:
		return isVarFreshInLoop(v, b.Stmt, s)
	case cfg.KindForPost:
		return isVarFreshInLoop(v, b.Stmt, s)
	case cfg.KindForLoop:
		if fs, ok := b.Stmt.(*ast.ForStmt); ok && fs.Post == nil {
			return isVarFreshInLoop(v, fs, s)
		}
	case cfg.KindForBody:
		if fs, ok := b.Stmt.(*ast.ForStmt); ok && fs.Post == nil && fs.Cond == nil {
			return isVarFreshInLoop(v, fs, s)
		}
	}
	return false
}

// isBlockReachableFromSuccs reports whether targetBlock is reachable via one or
// more CFG edges starting from startBlock.Succs, without crossing next-iteration
// back-edges of any loop where v gets a fresh per-iteration binding.
func (s *funcScopeInfo) isBlockReachableFromSuccs(v *types.Var, startBlock, targetBlock *cfg.Block) bool {
	if startBlock == nil || targetBlock == nil {
		return false
	}
	visited := make(map[*cfg.Block]bool)
	queue := make([]*cfg.Block, 0, len(startBlock.Succs))
	for _, succ := range startBlock.Succs {
		if succ == nil || visited[succ] || isFreshLoopBackEdgeTarget(succ, v, s) {
			continue
		}
		if succ == targetBlock {
			return true
		}
		visited[succ] = true
		queue = append(queue, succ)
	}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, succ := range cur.Succs {
			if succ == nil || visited[succ] || isFreshLoopBackEdgeTarget(succ, v, s) {
				continue
			}
			if succ == targetBlock {
				return true
			}
			visited[succ] = true
			queue = append(queue, succ)
		}
	}
	return false
}

func (s *funcScopeInfo) isLitReachableFromSelf(v *types.Var, lit *ast.FuncLit) bool {
	sc := s.ensureCFG()
	if sc == nil || lit == nil {
		return true
	}
	litLoc, ok := sc.nodeLocs[lit]
	if !ok || litLoc.block == nil {
		return true
	}
	return s.isBlockReachableFromSuccs(v, litLoc.block, litLoc.block)
}

func (s *funcScopeInfo) isRangeLoopReachableFromLit(
	v *types.Var,
	lit *ast.FuncLit,
	rs *ast.RangeStmt,
	activeLoops map[ast.Node]bool,
) bool {
	sc := s.ensureCFG()
	if sc == nil || lit == nil || rs == nil {
		return activeLoops[rs]
	}
	litLoc, ok := sc.nodeLocs[lit]
	loopBlock := sc.rangeLoopBlocks[rs]
	if !ok || litLoc.block == nil || loopBlock == nil {
		return activeLoops[rs]
	}
	return s.isBlockReachableFromSuccs(v, litLoc.block, loopBlock)
}

func (s *funcScopeInfo) isWriteReachableFromLit(
	v *types.Var,
	lit *ast.FuncLit,
	w varWrite,
	activeLoops map[ast.Node]bool,
) bool {
	sc := s.ensureCFG()
	if sc != nil && lit != nil {
		if litLoc, hasLit := sc.nodeLocs[lit]; hasLit && litLoc.block != nil {
			if w.rangeLoop != nil {
				if loopBlock := sc.rangeLoopBlocks[w.rangeLoop]; loopBlock != nil {
					return s.isBlockReachableFromSuccs(v, litLoc.block, loopBlock)
				}
			} else if w.selectClause != nil {
				if caseBlock := sc.selectCaseBlocks[w.selectClause]; caseBlock != nil {
					return s.isBlockReachableFromSuccs(v, litLoc.block, caseBlock)
				}
			} else if wLoc, hasW := sc.nodeLocs[w.node]; hasW && wLoc.block != nil {
				if wLoc.block == litLoc.block {
					if wLoc.nodeIdx > litLoc.nodeIdx || (wLoc.nodeIdx == litLoc.nodeIdx && w.pos > lit.Pos()) {
						return true
					}
				}
				return s.isBlockReachableFromSuccs(v, litLoc.block, wLoc.block)
			}
		}
	}
	// Defensive fallback when CFG lookup cannot resolve lit or w.
	if !s.hasGoto && w.forPostLoop != nil &&
		w.forPostLoop.Body != nil &&
		lit.Pos() >= w.forPostLoop.Body.Pos() &&
		lit.Pos() < w.forPostLoop.Body.End() {
		return false
	}
	if s.hasGoto || w.pos > lit.Pos() {
		return true
	}
	for l := range w.loops {
		if activeLoops[l] && !isVarFreshInLoop(v, l, s) {
			return true
		}
	}
	return false
}

func finalizeClosureTracker(scope *funcScopeInfo, ct *scopeClosureTracker) {
	for lit := range ct.inlineDeferLits {
		scope.deferOnlyLits[lit] = true
	}
	// Propagate defer invocations backwards through simple local aliases (`alias := cleanup; defer alias()`).
	changed := true
	for changed {
		changed = false
		for src, dsts := range ct.varCopiedTo {
			if ct.varCalledDefer[src] {
				continue
			}
			for _, dst := range dsts {
				if ct.varCalledDefer[dst] {
					ct.varCalledDefer[src] = true
					changed = true
					break
				}
			}
		}
	}
	for v, lits := range ct.varLits {
		if ct.varCalledDefer[v] {
			for _, lit := range lits {
				scope.deferStoredLits[lit] = true
			}
		}
		if ct.varCalledDefer[v] && !ct.varCalledSync[v] && !ct.varEscapes[v] && !scope.addrTaken[v] && !ct.varNonLitWrite[v] {
			for _, lit := range lits {
				scope.deferOnlyLits[lit] = true
			}
		}
		if ct.varCalledSync[v] && !ct.varCalledDefer[v] && !ct.varEscapes[v] && !scope.addrTaken[v] && !ct.varNonLitWrite[v] {
			for _, lit := range lits {
				scope.syncStoredLits[lit] = true
			}
		}
	}
}

func collectNamedResultVars(info *types.Info, fnType *ast.FuncType) (map[*types.Var]int, int) {
	if fnType == nil || fnType.Results == nil {
		return nil, 0
	}
	var out map[*types.Var]int
	slot := 0
	for _, field := range fnType.Results.List {
		if len(field.Names) == 0 {
			slot++
			continue
		}
		for _, name := range field.Names {
			if name != nil && name.Name != "_" {
				if v, ok := info.ObjectOf(name).(*types.Var); ok {
					if out == nil {
						out = make(map[*types.Var]int)
					}
					out[v] = slot
				}
			}
			slot++
		}
	}
	return out, slot
}

func walkFuncScopeNode(
	info *types.Info,
	scope *funcScopeInfo,
	node ast.Node,
	st scopeWalkState,
) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			owner := st.ownerLit
			if !st.inClosure {
				owner = x
			}
			walkFuncScopeNode(info, scope, x.Body, scopeWalkState{
				loops:        st.loops,
				inClosure:    true,
				ownerLit:     owner,
				nonSyncCalls: st.nonSyncCalls,
				ct:           st.ct,
			})
			return false
		case *ast.DeferStmt:
			if x.Call != nil {
				st.nonSyncCalls[x.Call] = true
				if !st.inClosure && st.ct != nil {
					switch fun := unwrapParens(x.Call.Fun).(type) {
					case *ast.FuncLit:
						st.ct.inlineDeferLits[fun] = true
					case *ast.Ident:
						if v, ok := info.ObjectOf(fun).(*types.Var); ok {
							st.ct.varCalledDefer[v] = true
							st.ct.callFunIdents[fun] = true
						}
					}
				}
				walkFuncScopeNode(info, scope, x.Call, st)
			}
			return false
		case *ast.GoStmt:
			if x.Call != nil {
				st.nonSyncCalls[x.Call] = true
				walkFuncScopeNode(info, scope, x.Call, st)
			}
			return false
		case *ast.CallExpr:
			if !st.inClosure && !st.nonSyncCalls[x] {
				switch fun := unwrapParens(x.Fun).(type) {
				case *ast.FuncLit:
					scope.syncIIFEs[fun] = x.End()
				case *ast.Ident:
					if st.ct != nil {
						if v, ok := info.ObjectOf(fun).(*types.Var); ok {
							st.ct.varCalledSync[v] = true
							st.ct.callFunIdents[fun] = true
						}
					}
				}
			}
			if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
				walkFuncScopeNode(info, scope, x.Fun, st)
				walkFuncScopeNode(info, scope, x.Args[0], st)
				if targetVar := matchErrorsAsTarget(info, x); targetVar != nil {
					recordScopeWrite(scope, targetVar, x, x.End(), st.inClosure, st.ownerLit, st.loops, nil, nil, nil, false)
				}
				return false
			}
		case *ast.CommClause:
			if x.Comm != nil {
				commSt := st
				commSt.selectClause = x
				walkFuncScopeNode(info, scope, x.Comm, commSt)
			}
			for _, stmt := range x.Body {
				walkFuncScopeNode(info, scope, stmt, st)
			}
			return false
		case *ast.ForStmt:
			var initDefs map[*types.Var]bool
			if x.Init != nil {
				walkFuncScopeNode(info, scope, x.Init, scopeWalkState{
					loops:        st.loops,
					inClosure:    st.inClosure,
					ownerLit:     st.ownerLit,
					nonSyncCalls: st.nonSyncCalls,
					ct:           st.ct,
				})
				initDefs = collectForInitLoopDefs(info, x.Init)
				for v := range initDefs {
					scope.loopHeaderDefVars[v] = x
				}
			}
			nextLoops := append(slices.Clone(st.loops), x)
			loopSt := scopeWalkState{
				loops:        nextLoops,
				inClosure:    st.inClosure,
				ownerLit:     st.ownerLit,
				nonSyncCalls: st.nonSyncCalls,
				ct:           st.ct,
			}
			walkFuncScopeNode(info, scope, x.Cond, loopSt)
			postSt := loopSt
			if scope.go122LoopVar && len(initDefs) > 0 {
				postSt.forPostLoop = x
				postSt.forPostDefs = initDefs
			}
			walkFuncScopeNode(info, scope, x.Post, postSt)
			walkFuncScopeNode(info, scope, x.Body, loopSt)
			return false
		case *ast.RangeStmt:
			walkFuncScopeNode(info, scope, x.X, scopeWalkState{
				loops:        st.loops,
				inClosure:    st.inClosure,
				ownerLit:     st.ownerLit,
				nonSyncCalls: st.nonSyncCalls,
				ct:           st.ct,
			})
			nextLoops := append(slices.Clone(st.loops), x)
			headerEnd := x.Pos()
			if x.X != nil {
				headerEnd = x.X.End()
			}
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(target).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.Uses[id].(*types.Var); ok {
						recordScopeWrite(scope, v, x, headerEnd, st.inClosure, st.ownerLit, nextLoops, x, nil, nil, false)
						if st.ct != nil {
							st.ct.varNonLitWrite[v] = true
						}
					} else if v, ok := info.Defs[id].(*types.Var); ok {
						scope.loopHeaderDefVars[v] = x
					}
				}
			}
			walkFuncScopeNode(info, scope, x.Body, scopeWalkState{
				loops:        nextLoops,
				inClosure:    st.inClosure,
				ownerLit:     st.ownerLit,
				nonSyncCalls: st.nonSyncCalls,
				ct:           st.ct,
			})
			return false
		case *ast.BranchStmt:
			if !st.inClosure && x.Tok == token.GOTO {
				scope.hasGoto = true
				if x.Label != nil && x.Label.Name != "" {
					if scope.gotoTargetLabels == nil {
						scope.gotoTargetLabels = make(map[string]bool)
					}
					scope.gotoTargetLabels[x.Label.Name] = true
				}
			}
		case *ast.AssignStmt:
			isDirect := (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs)
			for i, lhs := range x.Lhs {
				if id, ok := unwrapParens(lhs).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.Uses[id].(*types.Var); ok {
						var postLoop *ast.ForStmt
						if !st.inClosure && st.forPostLoop != nil && st.forPostDefs[v] {
							postLoop = st.forPostLoop
						}
						var selClause *ast.CommClause
						if !st.inClosure && st.selectClause != nil && st.selectClause.Comm == x {
							selClause = st.selectClause
						}
						explicitNil := isDirect && isExplicitNilExpr(info, x.Rhs[i])
						recordScopeWrite(scope, v, x, x.End(), st.inClosure, st.ownerLit, st.loops, nil, selClause, postLoop, explicitNil)
					}
					if !st.inClosure && st.ct != nil {
						if v, ok := info.ObjectOf(id).(*types.Var); ok && !isPackageScopeVar(v) {
							if isDirect {
								switch r := unwrapParens(x.Rhs[i]).(type) {
								case *ast.FuncLit:
									st.ct.varLits[v] = append(st.ct.varLits[v], r)
									st.ct.assignLHSIdents[id] = true
								case *ast.Ident:
									if srcVar, ok := info.ObjectOf(r).(*types.Var); ok {
										st.ct.varCopiedTo[srcVar] = append(st.ct.varCopiedTo[srcVar], v)
									}
									st.ct.varNonLitWrite[v] = true
								default:
									st.ct.varNonLitWrite[v] = true
								}
							} else {
								st.ct.varNonLitWrite[v] = true
							}
						}
					}
				}
			}
		case *ast.ValueSpec:
			if !st.inClosure && st.ct != nil && len(x.Names) == len(x.Values) {
				for i, name := range x.Names {
					if name == nil || name.Name == "_" {
						continue
					}
					if v, ok := info.ObjectOf(name).(*types.Var); ok && !isPackageScopeVar(v) {
						switch r := unwrapParens(x.Values[i]).(type) {
						case *ast.FuncLit:
							st.ct.varLits[v] = append(st.ct.varLits[v], r)
							st.ct.assignLHSIdents[name] = true
						case *ast.Ident:
							if srcVar, ok := info.ObjectOf(r).(*types.Var); ok {
								st.ct.varCopiedTo[srcVar] = append(st.ct.varCopiedTo[srcVar], v)
							}
							st.ct.varNonLitWrite[v] = true
						default:
							st.ct.varNonLitWrite[v] = true
						}
					}
				}
			}
		case *ast.IncDecStmt:
			if id, ok := unwrapParens(x.X).(*ast.Ident); ok && id.Name != "_" {
				if v, ok := info.Uses[id].(*types.Var); ok {
					var postLoop *ast.ForStmt
					if !st.inClosure && st.forPostLoop != nil && st.forPostDefs[v] {
						postLoop = st.forPostLoop
					}
					recordScopeWrite(scope, v, x, x.End(), st.inClosure, st.ownerLit, st.loops, nil, nil, postLoop, false)
				}
			}
		case *ast.ReturnStmt:
			if !st.inClosure && len(x.Results) > 0 {
				scope.hasResultReturn = true
				for nr, slot := range scope.namedResults {
					explicitNil := slot < len(x.Results) && isExplicitNilExpr(info, x.Results[slot])
					recordScopeWrite(scope, nr, x, x.End(), false, nil, st.loops, nil, nil, nil, explicitNil)
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id, ok := unwrapParens(x.X).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						scope.addrTaken[v] = true
					}
				} else if gp, st := decomposePath(info, x.X); st == pathOK && gp.root != nil && isDirectValueStructPrefix(gp, len(gp.segs)) {
					// Taking &cfg.Field on a value-struct local exposes cfg's stack
					// memory to aliasing without marking pointer roots address-taken.
					scope.addrTaken[gp.root] = true
				}
			}
		case *ast.SelectorExpr:
			if gp, ok := exprImplicitlyTakesAddr(info, x); ok && gp.root != nil {
				if len(gp.segs) == 0 || isDirectValueStructPrefix(gp, len(gp.segs)) {
					scope.addrTaken[gp.root] = true
				}
			}
		case *ast.Ident:
			if st.ct != nil {
				if v, ok := info.ObjectOf(x).(*types.Var); ok {
					if st.inClosure || (!st.ct.callFunIdents[x] && !st.ct.assignLHSIdents[x]) {
						st.ct.varEscapes[v] = true
					}
				}
			}
		}
		return true
	})
}

func collectForInitLoopDefs(info *types.Info, init ast.Stmt) map[*types.Var]bool {
	assign, ok := init.(*ast.AssignStmt)
	if !ok || assign.Tok != token.DEFINE {
		return nil
	}
	var out map[*types.Var]bool
	for _, lhs := range assign.Lhs {
		if id, ok := unwrapParens(lhs).(*ast.Ident); ok && id.Name != "_" {
			if v, ok := info.Defs[id].(*types.Var); ok {
				if out == nil {
					out = make(map[*types.Var]bool)
				}
				out[v] = true
			}
		}
	}
	return out
}

func recordScopeWrite(
	scope *funcScopeInfo,
	v *types.Var,
	node ast.Node,
	pos token.Pos,
	inClosure bool,
	ownerLit *ast.FuncLit,
	loops []ast.Node,
	rangeLoop *ast.RangeStmt,
	selectClause *ast.CommClause,
	forPostLoop *ast.ForStmt,
	explicitNil bool,
) {
	var loopSet map[ast.Node]bool
	if len(loops) > 0 {
		loopSet = make(map[ast.Node]bool, len(loops))
		for _, l := range loops {
			loopSet[l] = true
		}
	}
	scope.writes[v] = append(scope.writes[v], varWrite{
		node:         node,
		pos:          pos,
		inClosure:    inClosure,
		ownerLit:     ownerLit,
		loops:        loopSet,
		rangeLoop:    rangeLoop,
		selectClause: selectClause,
		forPostLoop:  forPostLoop,
		explicitNil:  explicitNil,
	})
}

func isUnsupportedDeferNamedResult(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) bool {
	if ctx.deferEnclosingScope == nil || len(target.segs) > 0 || target.root == nil {
		return false
	}
	if _, isNamedResult := ctx.deferEnclosingScope.namedResults[target.root]; !isNamedResult {
		return false
	}
	if isProvenNonNil(facts[ctx.paths.intern(target)]) {
		return false
	}
	return ctx.deferEnclosingScope.hasResultReturn
}

// isVarFreshInLoop reports whether v gets a fresh per-iteration binding on
// every iteration of loop l:
//   - Always true (in every Go version regardless of FileVersions) when v is
//     declared inside l's body (`l.Body.Lbrace < v.Pos() < l.Body.Rbrace`).
//   - True when v is a loop-header `:=` variable of l and Go 1.22+ loop-var
//     semantics apply to the file (`s.go122LoopVar`).
func isVarFreshInLoop(v *types.Var, l ast.Node, s *funcScopeInfo) bool {
	if v == nil || l == nil {
		return false
	}
	var body *ast.BlockStmt
	switch loop := l.(type) {
	case *ast.ForStmt:
		body = loop.Body
	case *ast.RangeStmt:
		body = loop.Body
	}
	if body != nil && v.Pos() > body.Lbrace && v.Pos() < body.Rbrace {
		return true
	}
	return s != nil && s.go122LoopVar && s.loopHeaderDefVars[v] == l
}

// classifyFailedClosureCaptureWrites inspects reachable post-creation enclosing
// writes and qualifying closure writes to v when closure inheritance fails for
// lit (Policy [R-CLOSURE] / [R-DOWNGRADE]):
//   - hasExplicitNil is true if any reachable write assigns literal nil / (*T)(nil);
//   - hasNonNilWrite is true if any reachable write assigns a non-literal-nil value.
func classifyFailedClosureCaptureWrites(
	v *types.Var,
	lit *ast.FuncLit,
	activeLoops map[ast.Node]bool,
	scope *funcScopeInfo,
) (hasExplicitNil, hasNonNilWrite bool) {
	if scope == nil || v == nil || lit == nil {
		return false, false
	}
	// Direct synchronous IIFEs execute before any post-creation enclosing write.
	if _, isDirectSyncIIFE := scope.syncIIFEs[lit]; isDirectSyncIIFE {
		return false, false
	}
	isDirectSyncStored := scope.syncStoredLits[lit]
	isDirectDeferOnly := scope.deferOnlyLits[lit]
	curLit := lit
	var prevLit *ast.FuncLit
	allAncestorsSingleShot := true
	for s := scope; s != nil; s = s.parent {
		if prevLit != nil {
			_, isSyncIIFE := s.syncIIFEs[prevLit]
			allAncestorsSingleShot = allAncestorsSingleShot && isSyncIIFE && !s.isLitReachableFromSelf(v, prevLit)
		}
		if !s.go122LoopVar {
			if loopNode, ok := s.loopHeaderDefVars[v]; ok {
				if rs, isRange := loopNode.(*ast.RangeStmt); isRange && s.isRangeLoopReachableFromLit(v, curLit, rs, activeLoops) {
					hasNonNilWrite = true
				}
			}
		}
		for _, w := range s.writes[v] {
			if w.inClosure {
				if prevLit != nil && w.ownerLit == prevLit && allAncestorsSingleShot {
					continue
				}
				if s == scope && w.ownerLit != nil {
					if isDirectSyncStored && s.deferOnlyLits[w.ownerLit] {
						continue
					}
					if isDirectDeferOnly && w.ownerLit == lit {
						continue
					}
				}
				if w.explicitNil {
					hasExplicitNil = true
				} else {
					hasNonNilWrite = true
				}
				continue
			}
			if !s.isWriteReachableFromLit(v, curLit, w, activeLoops) {
				continue
			}
			if w.explicitNil {
				hasExplicitNil = true
			} else {
				hasNonNilWrite = true
			}
		}
		if s.lit == nil || !isCapturedVarForLit(v, s.lit) {
			break
		}
		prevLit = s.lit
		curLit = s.lit
	}
	return hasExplicitNil, hasNonNilWrite
}

func hasSyncIIFE(scope *funcScopeInfo, lit *ast.FuncLit) bool {
	if scope == nil || lit == nil {
		return false
	}
	_, ok := scope.syncIIFEs[lit]
	return ok
}

type funcLitParamArg struct {
	param *types.Var
	arg   ast.Expr
}

// matchDirectFuncLitParamArgs pairs each named non-variadic parameter of fnType
// with its corresponding call-site argument expression, skipping blank/unnamed
// parameters, variadic `...` parameters, and single-argument multi-return
// tuple forwarding calls (Policy [R-CLOSURE]).
func matchDirectFuncLitParamArgs(info *types.Info, fnType *ast.FuncType, args []ast.Expr) []funcLitParamArg {
	if info == nil || fnType == nil || fnType.Params == nil || len(args) == 0 {
		return nil
	}
	if len(args) == 1 {
		if _, isTuple := info.TypeOf(args[0]).(*types.Tuple); isTuple {
			return nil
		}
	}
	var out []funcLitParamArg
	argIdx := 0
	for _, field := range fnType.Params.List {
		if _, isEllipsis := field.Type.(*ast.Ellipsis); isEllipsis {
			break
		}
		if len(field.Names) == 0 {
			argIdx++
			continue
		}
		for _, name := range field.Names {
			if argIdx >= len(args) {
				return out
			}
			arg := args[argIdx]
			argIdx++
			if name == nil || name.Name == "_" {
				continue
			}
			v, ok := info.Defs[name].(*types.Var)
			if !ok {
				v, ok = info.ObjectOf(name).(*types.Var)
			}
			if ok && v != nil && v.Type() != nil {
				out = append(out, funcLitParamArg{param: v, arg: arg})
			}
		}
	}
	return out
}

// seedDirectFuncLitParamFacts initializes each parameter of a directly invoked
// FuncLit (`func(params){...}(args)`, `go func(params){...}(args)`,
// `defer func(params){...}(args)`) from its corresponding call-site argument
// under [R-COPY] (Policy [R-CLOSURE]).
func seedDirectFuncLitParamFacts(
	ctx *fileGuardCtx,
	lit *ast.FuncLit,
	args []ast.Expr,
	enclosingFacts map[pathID]ptrFacts,
	childFacts map[pathID]ptrFacts,
	isSyncIIFE bool,
) {
	if lit == nil || len(args) == 0 {
		return
	}
	info := ctx.pkg.TypesInfo
	bindings := matchDirectFuncLitParamArgs(info, lit.Type, args)
	if len(bindings) == 0 {
		return
	}
	canInheritVar := func(v *types.Var) bool {
		return v != nil && !isPackageScopeVar(v) && canInheritVarInClosure(v, lit, ctx.activeLoops, ctx.funcScope)
	}
	canInheritBarePath := func(id pathID) bool {
		gp := ctx.paths.get(id)
		return len(gp.segs) == 0 && canInheritVar(gp.root)
	}
	preBoolLinks := factsBoolNilLinks(ctx.paths, enclosingFacts)
	preKnownNonNil := knownNonNilFromFacts(ctx, enclosingFacts)
	preKnownNil := knownNilFromFacts(ctx, enclosingFacts)
	depthOK := func(gp guardPath) bool {
		return len(gp.segs) == 0 || effectivePathDepth(ctx, gp, enclosingFacts) <= maxTrackedPathDepth
	}
	for _, pb := range bindings {
		paramPath := bareVarPath(pb.param)
		paramID := ctx.paths.bareVar(pb.param)
		if isPtrOrMapType(pb.param.Type()) {
			argFact := evalAssignRHSFact(ctx, enclosingFacts, pb.arg)
			if isSyncIIFE {
				argFact.closureLits, argFact.addrTargets, argFact.methodRecvPaths = evalAssignRHSClosuresAndAddrs(ctx, enclosingFacts, pb.arg)
			}
			if !argFact.isEmpty() {
				childFacts[paramID] = argFact
			}
		} else if basic, isBasic := pb.param.Type().Underlying().(*types.Basic); isBasic && basic.Info()&types.IsBoolean != 0 {
			if link := extractBoolGuardLinkWithKnown(info, pb.arg, ctx.paths, preBoolLinks, depthOK, preKnownNonNil, preKnownNil); link != nil {
				if !isSyncIIFE {
					link = filterBoolGuardLink(ctx.paths, link, canInheritBarePath, canInheritVar)
				}
				if link != nil {
					pf := childFacts[paramID]
					pf.boolLink = link
					childFacts[paramID] = pf
				}
			}
		} else if isSyncIIFE {
			cl, addrs, methodRecvs := evalAssignRHSClosuresAndAddrs(ctx, enclosingFacts, pb.arg)
			if len(cl) > 0 || len(addrs) > 0 || len(methodRecvs) > 0 {
				pf := childFacts[paramID]
				pf.closureLits = cl
				pf.addrTargets = addrs
				pf.methodRecvPaths = methodRecvs
				childFacts[paramID] = pf
			}
		}

		if isSyncIIFE {
			if cl := extractCompositeLit(info, pb.arg); cl != nil {
				propagateCompositeLitElements(ctx, childFacts, enclosingFacts, paramPath, cl, nil)
			} else if st := newStructElemType(info, pb.arg); st != nil {
				markZeroStructFieldsNilEvidence(ctx, childFacts, paramPath, st)
			} else if elemType, ok := makeSliceZeroElemType(info, pb.arg); ok && typeContainsPtrOrMap(elemType) {
				pf := childFacts[paramID]
				pf.elemsZeroNilEvidence = true
				childFacts[paramID] = pf
			} else if srcBase, hasSrc := copySourceBasePath(info, pb.arg); hasSrc {
				srcDepth := effectivePathDepth(ctx, srcBase, enclosingFacts)
				if srcDepth <= maxTrackedPathDepth {
					srcExported := pathOriginExported(ctx, srcBase, enclosingFacts)
					if srcBase.isMapLookup() {
						srcDepth = 0
						srcExported = false
					}
					srcZeroElems := enclosingFacts[ctx.paths.intern(srcBase)].elemsZeroNilEvidence
					if (!isPtrOrMapType(paramPath.typ) && (srcDepth > 0 || srcExported)) || srcZeroElems {
						pf := childFacts[paramID]
						if !isPtrOrMapType(paramPath.typ) {
							pf.originExported = srcExported
							pf.accumulatedDepth = srcDepth
						}
						if srcZeroElems {
							pf.elemsZeroNilEvidence = true
						}
						childFacts[paramID] = pf
					}
					rebaseSubPathFacts(ctx, childFacts, enclosingFacts, paramPath, srcBase)
				}
			}
		}

		if src, srcOK := resolveEqCopyPath(info, pb.arg); srcOK &&
			isPtrOrMapType(paramPath.typ) == isPtrOrMapType(src.typ) &&
			isStructType(paramPath.typ) == isStructType(src.typ) &&
			(len(src.segs) == 0 || effectivePathDepth(ctx, src, enclosingFacts) <= maxTrackedPathDepth) {
			if isSyncIIFE || (len(src.segs) == 0 && canInheritVar(src.root)) {
				srcID := ctx.paths.intern(src)
				preEq := eqPartitionFromFacts(childFacts)
				linkEqGroupWithOrigins(childFacts, []pathID{paramID, srcID}, map[pathID]pathID{
					paramID: srcID,
					srcID:   srcID,
				}, preEq)
			}
		}
	}
}

// seedClosureFacts computes the initial fact map for a nested FuncLit from its
// enclosing facts:
//   - Direct synchronous IIFEs inherit ALL active enclosing tracked-path facts
//     (depth 0..3, including compound paths and stable map lookups), companion
//     links, and the full active must-equal partition inline (Policy [R-CLOSURE]).
//   - Non-IIFE closures (`go`, `defer`, stored) inherit non-nil facts, companion
//     links, and must-equal pairs (a, b) where both a and b are captured bare
//     locals satisfying invariants 1..3, dropping compound-path and
//     non-inheritable pairs, and applying post-creation write nil-evidence
//     injection/downgrade when inheritance fails.
//   - Direct FuncLit invocations with arguments (`func(params){...}(args)`,
//     `go func(params){...}(args)`, `defer func(params){...}(args)`) bind each
//     parameter from its call-site argument under [R-COPY].
func seedClosureFacts(
	ctx *fileGuardCtx,
	lit *ast.FuncLit,
	callArgs []ast.Expr,
	enclosingFacts map[pathID]ptrFacts,
	isSyncIIFE bool,
) map[pathID]ptrFacts {
	child := make(map[pathID]ptrFacts)
	if isSyncIIFE {
		for id, pf := range enclosingFacts {
			if isProvenNonNil(pf) {
				child[id] = ptrFacts{
					inheritedNonNil:      true,
					originExported:       pf.originExported,
					accumulatedDepth:     pf.accumulatedDepth,
					allElemsNonNil:       pf.allElemsNonNil,
					elemsZeroNilEvidence: pf.elemsZeroNilEvidence,
					zeroElemOverwritten:  pf.zeroElemOverwritten,
					closureLits:          slices.Clone(pf.closureLits),
					addrTargets:          slices.Clone(pf.addrTargets),
					methodRecvPaths:      slices.Clone(pf.methodRecvPaths),
					eqAliases:            slices.Clone(pf.eqAliases),
					eqDiverged:           clonePeerDiverged(pf.eqDiverged),
				}
				continue
			}
			childPF := ptrFacts{
				fromErrVar:           pf.fromErrVar,
				fromAsTypeOk:         pf.fromAsTypeOk,
				fromCommaOk:          pf.fromCommaOk,
				boolLink:             pf.boolLink,
				knownNil:             pf.knownNil,
				localNilEvidence:     pf.localNilEvidence,
				originExported:       pf.originExported,
				accumulatedDepth:     pf.accumulatedDepth,
				allElemsNonNil:       pf.allElemsNonNil,
				elemsZeroNilEvidence: pf.elemsZeroNilEvidence,
				zeroElemOverwritten:  pf.zeroElemOverwritten,
				closureLits:          slices.Clone(pf.closureLits),
				addrTargets:          slices.Clone(pf.addrTargets),
				methodRecvPaths:      slices.Clone(pf.methodRecvPaths),
				eqAliases:            slices.Clone(pf.eqAliases),
				eqDiverged:           clonePeerDiverged(pf.eqDiverged),
			}
			if !childPF.isEmpty() {
				child[id] = childPF
			}
		}
		seedDirectFuncLitParamFacts(ctx, lit, callArgs, enclosingFacts, child, true)
		seedNamedResultNilEvidence(ctx, lit.Type, child)
		return child
	}

	seenBareVars := make(map[*types.Var]bool)
	canInheritVar := func(v *types.Var) bool {
		return v != nil && !isPackageScopeVar(v) && canInheritVarInClosure(v, lit, ctx.activeLoops, ctx.funcScope)
	}
	canInheritBarePath := func(id pathID) bool {
		gp := ctx.paths.get(id)
		return len(gp.segs) == 0 && canInheritVar(gp.root)
	}
	filterInheritableEq := func(peers []pathID, diverged []eqPeerDiverged) ([]pathID, []eqPeerDiverged) {
		if len(peers) == 0 {
			return nil, nil
		}
		var kept []pathID
		for _, peer := range peers {
			if canInheritBarePath(peer) {
				kept = append(kept, peer)
			}
		}
		if len(kept) == 0 {
			return nil, nil
		}
		return kept, filterPeerDiverged(diverged, kept)
	}
	for id, pf := range enclosingFacts {
		gp := ctx.paths.get(id)
		if gp.root == nil || isPackageScopeVar(gp.root) {
			continue
		}
		if len(gp.segs) == 0 {
			seenBareVars[gp.root] = true
		}
		canInheritTarget := len(gp.segs) == 0 && canInheritVarInClosure(gp.root, lit, ctx.activeLoops, ctx.funcScope)
		if isProvenNonNil(pf) {
			if canInheritTarget {
				keptEq, keptDiv := filterInheritableEq(pf.eqAliases, pf.eqDiverged)
				child[id] = ptrFacts{
					inheritedNonNil:  true,
					originExported:   pf.originExported,
					accumulatedDepth: pf.accumulatedDepth,
					closureLits:      slices.Clone(pf.closureLits),
					addrTargets:      slices.Clone(pf.addrTargets),
					methodRecvPaths:  slices.Clone(pf.methodRecvPaths),
					eqAliases:        keptEq,
					eqDiverged:       keptDiv,
				}
				continue
			}
			var childPF ptrFacts
			childPF.originExported = pf.originExported
			childPF.accumulatedDepth = pf.accumulatedDepth
			if len(gp.segs) == 0 {
				if hasExplicitNil, _ := classifyFailedClosureCaptureWrites(gp.root, lit, ctx.activeLoops, ctx.funcScope); hasExplicitNil {
					childPF.localNilEvidence = true
				}
			}
			if !childPF.isEmpty() {
				child[id] = childPF
			}
			continue
		}
		var childPF ptrFacts
		childPF.originExported = pf.originExported
		childPF.accumulatedDepth = pf.accumulatedDepth
		if canInheritTarget {
			childPF.knownNil = pf.knownNil
			childPF.localNilEvidence = pf.localNilEvidence
			childPF.elemsZeroNilEvidence = pf.elemsZeroNilEvidence
			childPF.zeroElemOverwritten = pf.zeroElemOverwritten
			childPF.closureLits = slices.Clone(pf.closureLits)
			childPF.addrTargets = slices.Clone(pf.addrTargets)
			childPF.methodRecvPaths = slices.Clone(pf.methodRecvPaths)
			childPF.eqAliases, childPF.eqDiverged = filterInheritableEq(pf.eqAliases, pf.eqDiverged)
			if canInheritVar(pf.fromErrVar) {
				childPF.fromErrVar = pf.fromErrVar
			}
			if canInheritVar(pf.fromAsTypeOk) {
				childPF.fromAsTypeOk = pf.fromAsTypeOk
			}
			if canInheritVar(pf.fromCommaOk) {
				childPF.fromCommaOk = pf.fromCommaOk
			}
			if pf.boolLink != nil {
				childPF.boolLink = filterBoolGuardLink(ctx.paths, pf.boolLink, canInheritBarePath, canInheritVar)
			}
		} else if len(gp.segs) == 0 {
			hasExplicitNil, hasNonNilWrite := classifyFailedClosureCaptureWrites(gp.root, lit, ctx.activeLoops, ctx.funcScope)
			switch {
			case hasExplicitNil:
				childPF.localNilEvidence = true
			case hasNonNilWrite:
				childPF.localNilEvidence = false
			default:
				childPF.localNilEvidence = pf.localNilEvidence
			}
		} else if pf.localNilEvidence {
			childPF.localNilEvidence = true
		}
		if !childPF.isEmpty() {
			child[id] = childPF
		}
	}
	// Also inject localNilEvidence for captured variables absent from
	// enclosingFacts (e.g., unexported params) that have a reachable
	// post-creation literal-nil write.
	for s := ctx.funcScope; s != nil; s = s.parent {
		for v := range s.writes {
			if seenBareVars[v] || v == nil || isPackageScopeVar(v) || !isPtrOrMapType(v.Type()) || !isCapturedVarForLit(v, lit) {
				continue
			}
			seenBareVars[v] = true
			if canInheritVarInClosure(v, lit, ctx.activeLoops, ctx.funcScope) {
				continue
			}
			if hasExplicitNil, _ := classifyFailedClosureCaptureWrites(v, lit, ctx.activeLoops, ctx.funcScope); hasExplicitNil {
				id := ctx.paths.bareVar(v)
				pf := child[id]
				pf.localNilEvidence = true
				child[id] = pf
			}
		}
	}
	seedPkgNilEvidenceVars(ctx, child)
	seedDirectFuncLitParamFacts(ctx, lit, callArgs, enclosingFacts, child, false)
	seedNamedResultNilEvidence(ctx, lit.Type, child)
	return child
}

func seedNamedResultNilEvidence(ctx *fileGuardCtx, fnType *ast.FuncType, facts map[pathID]ptrFacts) {
	namedResults, _ := collectNamedResultVars(ctx.pkg.TypesInfo, fnType)
	for nr := range namedResults {
		if isPtrOrMapType(nr.Type()) {
			facts[ctx.paths.bareVar(nr)] = ptrFacts{localNilEvidence: true, knownNil: true}
		}
	}
}

func canInheritVarInClosure(
	v *types.Var,
	lit *ast.FuncLit,
	activeLoops map[ast.Node]bool,
	scope *funcScopeInfo,
) bool {
	if scope == nil || v == nil || lit == nil {
		return false
	}
	// Policy [R-CLOSURE]: direct synchronous IIFEs execute inline at their
	// call site and inherit all active call-site facts.
	if _, isDirectSyncIIFE := scope.syncIIFEs[lit]; isDirectSyncIIFE {
		return true
	}
	isDirectSyncStored := scope.syncStoredLits[lit]
	isDirectDeferOnly := scope.deferOnlyLits[lit]
	curLit := lit
	var prevLit *ast.FuncLit
	allAncestorsSingleShot := true
	for s := scope; s != nil; s = s.parent {
		if s.addrTaken[v] {
			return false
		}
		if prevLit != nil {
			_, isSyncIIFE := s.syncIIFEs[prevLit]
			allAncestorsSingleShot = allAncestorsSingleShot && isSyncIIFE && !s.isLitReachableFromSelf(v, prevLit)
		}
		if !s.go122LoopVar {
			if loopNode, ok := s.loopHeaderDefVars[v]; ok {
				if rs, isRange := loopNode.(*ast.RangeStmt); isRange && s.isRangeLoopReachableFromLit(v, curLit, rs, activeLoops) {
					return false
				}
			}
		}
		for _, w := range s.writes[v] {
			if w.inClosure {
				if prevLit != nil && w.ownerLit == prevLit && allAncestorsSingleShot {
					continue
				}
				// Policy §4 invariant 2: a defer-only closure write does NOT
				// disqualify a non-escaping synchronously invoked stored closure
				// in the same scope, and same-defer self-writes to a named result
				// do not disqualify that defer's entry state.
				if s == scope && w.ownerLit != nil {
					if isDirectSyncStored && s.deferOnlyLits[w.ownerLit] {
						continue
					}
					if isDirectDeferOnly && w.ownerLit == lit && !s.hasResultReturn {
						if _, isNR := s.namedResults[v]; isNR {
							continue
						}
					}
				}
				return false
			}
			if s.isWriteReachableFromLit(v, curLit, w, activeLoops) {
				return false
			}
		}
		if s.lit == nil || !isCapturedVarForLit(v, s.lit) {
			break
		}
		prevLit = s.lit
		curLit = s.lit
	}
	return true
}

// --- Fact updates & invalidation ---

func updateFactsForSimpleStmt(ctx *fileGuardCtx, facts map[pathID]ptrFacts, stmt ast.Stmt) {
	if stmt == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		for _, rhs := range s.Rhs {
			scanExprFuncLits(ctx, rhs, facts)
			recordUnconditionalDerefs(ctx, facts, rhs)
		}
		for i, rhs := range s.Rhs {
			mode := addrEscapeNone
			if len(s.Lhs) == len(s.Rhs) && isEscapingAssignLHS(s.Lhs[i]) {
				mode = addrEscapeStorage
			}
			applyClosureCallsInExpr(ctx, facts, rhs, callSiteNormal)
			if mode == addrEscapeStorage {
				applyEscapingClosureExpr(ctx, facts, rhs)
			}
			invalidateAddrTakenVars(ctx, facts, rhs, mode)
			invalidateAppendAndCopyCallsInExpr(ctx, facts, rhs)
		}
		for _, lhs := range s.Lhs {
			if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
				if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
					hadUnsafePrefix := hasUnsafeStrictPointerPrefix(ctx, mapPath, facts)
					recordUnconditionalDerefs(ctx, facts, idx.X)
					applyClosureCallsInExpr(ctx, facts, idx.X, callSiteNormal)
					invalidateAddrTakenVars(ctx, facts, idx.X, addrEscapeNone)
					recordUnconditionalDerefs(ctx, facts, idx.Index)
					applyClosureCallsInExpr(ctx, facts, idx.Index, callSiteNormal)
					invalidateAddrTakenVars(ctx, facts, idx.Index, addrEscapeNone)
					if !hadUnsafePrefix {
						markPathDereferenced(ctx, facts, mapPath, idx.Pos())
					}
					continue
				}
			}
			if _, isID := unwrapParens(lhs).(*ast.Ident); !isID {
				recordUnconditionalDerefs(ctx, facts, lhs)
				applyClosureCallsInExpr(ctx, facts, lhs, callSiteNormal)
				invalidateAddrTakenVars(ctx, facts, lhs, addrEscapeNone)
			}
		}
		applyAssignFacts(ctx, facts, s.Lhs, s.Rhs, s.Tok)

	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			if len(vs.Values) == 0 {
				for _, name := range vs.Names {
					if v, ok := isPtrOrMapVar(info, name); ok {
						facts[ctx.paths.bareVar(v)] = ptrFacts{localNilEvidence: true, knownNil: true}
					} else if v, ok := info.ObjectOf(name).(*types.Var); ok && v.Type() != nil {
						switch u := v.Type().Underlying().(type) {
						case *types.Struct:
							markZeroStructFieldsNilEvidence(ctx, facts, bareVarPath(v), u)
						case *types.Array:
							markZeroArrayElemsNilEvidence(ctx, facts, bareVarPath(v), u)
						}
					}
				}
				continue
			}
			for _, val := range vs.Values {
				scanExprFuncLits(ctx, val, facts)
				recordUnconditionalDerefs(ctx, facts, val)
				applyClosureCallsInExpr(ctx, facts, val, callSiteNormal)
				invalidateAddrTakenVars(ctx, facts, val, addrEscapeNone)
				invalidateAppendAndCopyCallsInExpr(ctx, facts, val)
			}
			lhs := make([]ast.Expr, len(vs.Names))
			for i, name := range vs.Names {
				lhs[i] = name
			}
			applyAssignFacts(ctx, facts, lhs, vs.Values, token.DEFINE)
		}

	case *ast.ExprStmt:
		scanExprFuncLits(ctx, s.X, facts)
		recordUnconditionalDerefs(ctx, facts, s.X)
		applyClosureCallsInExpr(ctx, facts, s.X, callSiteNormal)
		invalidateAddrTakenVars(ctx, facts, s.X, addrEscapeNone)
		invalidateMapMutationCall(ctx, facts, s.X)
		invalidateAppendAndCopyCallsInExpr(ctx, facts, s.X)
		applyTestifyRequirePostCallFacts(ctx, facts, s.X)

	case *ast.ReturnStmt:
		for _, r := range s.Results {
			scanExprFuncLits(ctx, r, facts)
			recordUnconditionalDerefs(ctx, facts, r)
			applyClosureCallsInExpr(ctx, facts, r, callSiteNormal)
			invalidateAddrTakenVars(ctx, facts, r, addrEscapeCall)
			invalidateAppendAndCopyCallsInExpr(ctx, facts, r)
		}

	case *ast.SendStmt:
		scanExprFuncLits(ctx, s.Chan, facts)
		scanExprFuncLits(ctx, s.Value, facts)
		recordUnconditionalDerefs(ctx, facts, s.Chan)
		recordUnconditionalDerefs(ctx, facts, s.Value)
		applyClosureCallsInExpr(ctx, facts, s.Chan, callSiteNormal)
		applyClosureCallsInExpr(ctx, facts, s.Value, callSiteNormal)
		applyEscapingClosureExpr(ctx, facts, s.Value)
		recordFactsSendClosuresAndAddrs(ctx, facts, s.Chan, s.Value)
		invalidateAddrTakenVars(ctx, facts, s.Chan, addrEscapeNone)
		invalidateAddrTakenVars(ctx, facts, s.Value, addrEscapeStorage)
		invalidateAppendAndCopyCallsInExpr(ctx, facts, s.Value)

	case *ast.IncDecStmt:
		if idx, ok := unwrapParens(s.X).(*ast.IndexExpr); ok {
			if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
				hadUnsafePrefix := hasUnsafeStrictPointerPrefix(ctx, mapPath, facts)
				recordUnconditionalDerefs(ctx, facts, idx.X)
				applyClosureCallsInExpr(ctx, facts, idx.X, callSiteNormal)
				invalidateAddrTakenVars(ctx, facts, idx.X, addrEscapeNone)
				recordUnconditionalDerefs(ctx, facts, idx.Index)
				applyClosureCallsInExpr(ctx, facts, idx.Index, callSiteNormal)
				invalidateAddrTakenVars(ctx, facts, idx.Index, addrEscapeNone)
				if !hadUnsafePrefix {
					markPathDereferenced(ctx, facts, mapPath, idx.Pos())
				}
				return
			}
		}
		recordUnconditionalDerefs(ctx, facts, s.X)
		switch ux := unwrapParens(s.X).(type) {
		case *ast.Ident:
			if ux.Name != "_" {
				if v, ok := info.ObjectOf(ux).(*types.Var); ok {
					invalidateVarAndDerivedPaths(ctx, facts, v)
				}
			}
		case *ast.SelectorExpr:
			if lp, st := decomposePath(info, ux); st == pathOK {
				recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
			}
			if sel, ok := info.Selections[ux]; ok && sel.Kind() == types.FieldVal {
				invalidateFieldAliases(ctx, facts, ux, nil, false, false)
			}
		}

	case *ast.DeferStmt:
		scanDeferCallFuncLits(ctx, s.Call, facts)
		recordUnconditionalDerefs(ctx, facts, s.Call)
		if s.Call != nil {
			// Deferred call executes at function exit; evaluate only nested calls
			// inside its Fun/Args immediately.
			invalidateDeferSubExprs(ctx, facts, s.Call)
		}

	case *ast.GoStmt:
		scanExprFuncLits(ctx, s.Call, facts)
		recordUnconditionalDerefs(ctx, facts, s.Call)
		applyClosureCallsInExpr(ctx, facts, s.Call, callSiteGo)
		invalidateAddrTakenVars(ctx, facts, s.Call, addrEscapeNone)
		invalidateMapMutationCall(ctx, facts, s.Call)
	}
}

func recordFactsSendClosuresAndAddrs(ctx *fileGuardCtx, facts map[pathID]ptrFacts, chExpr, valExpr ast.Expr) {
	chPath, st := decomposePath(ctx.pkg.TypesInfo, chExpr)
	if st != pathOK {
		return
	}
	cls, addrs, methodRecvs := evalAssignRHSClosuresAndAddrs(ctx, facts, valExpr)
	if len(cls) == 0 && len(addrs) == 0 && len(methodRecvs) == 0 {
		return
	}
	for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(chPath)) {
		pf := facts[mid]
		pf.closureLits = unionFuncLits(pf.closureLits, cls)
		pf.addrTargets = unionPathIDs(pf.addrTargets, addrs)
		pf.methodRecvPaths = unionPathIDs(pf.methodRecvPaths, methodRecvs)
		facts[mid] = pf
	}
}

func isEscapingAssignLHS(lhs ast.Expr) bool {
	switch unwrapParens(lhs).(type) {
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
		return true
	default:
		return false
	}
}

func applyAssignFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs, rhs []ast.Expr, tok token.Token) {
	info := ctx.pkg.TypesInfo
	preEq := eqPartitionFromFacts(facts)

	if len(lhs) >= 2 && len(rhs) == 1 {
		rhs0 := unwrapParens(rhs[0])
		var preCommaOkFact ptrFacts
		var commaOkMapPath guardPath
		hasCommaOkMap := false
		if len(lhs) == 2 && isMapLookupExpr(info, rhs0) {
			preCommaOkFact = evalAssignRHSFact(ctx, facts, rhs0)
			if idx, ok := rhs0.(*ast.IndexExpr); ok {
				if mp, st := resolveGuardPath(info, idx.X); st == pathOK && mp.isMap {
					if len(mp.segs) == 0 || effectivePathDepth(ctx, mp, facts) <= maxTrackedPathDepth {
						commaOkMapPath = mp
						hasCommaOkMap = true
					}
				}
			}
		}
		for _, l := range lhs {
			invalidateAssignLHS(ctx, facts, l, nil, false, false)
			if lp, st := decomposePath(info, l); st == pathOK {
				for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, lp)[1:] {
					invalidateSubPaths(ctx, facts, wt, true)
				}
			}
		}
		if call, isCall := rhs0.(*ast.CallExpr); isCall {
			if len(lhs) == 2 && isErrorsAsTypeCall(info, call) {
				applyErrorsAsTypeFacts(ctx, facts, lhs)
				return
			}
			applyMultiReturnCallFacts(ctx, facts, preEq, lhs, call)
			return
		}
		if len(lhs) == 2 && (isMapLookupExpr(info, rhs0) || isTypeAssertExpr(rhs0)) {
			applyCommaOkFacts(ctx, facts, preEq, lhs, preCommaOkFact, commaOkMapPath, hasCommaOkMap)
		}
		return
	}

	if len(lhs) != len(rhs) {
		for _, l := range lhs {
			invalidateAssignLHS(ctx, facts, l, nil, false, false)
			if lp, st := decomposePath(info, l); st == pathOK {
				for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, lp)[1:] {
					invalidateSubPaths(ctx, facts, wt, true)
				}
			}
		}
		return
	}

	// Snapshot RHS facts before invalidating LHS so copies and parallel swaps
	// (e.g., `v := u`, `u = u`, `a, b = b, a`) observe pre-assignment facts.
	isDirectAssign := tok == token.ASSIGN || tok == token.DEFINE
	rhsSnapshots := make([]ptrFacts, len(rhs))
	rhsClosures := make([][]*ast.FuncLit, len(rhs))
	rhsAddrs := make([][]pathID, len(rhs))
	rhsMethodRecvs := make([][]pathID, len(rhs))
	var preAssignFacts map[pathID]ptrFacts
	var preBoolLinks map[*types.Var]*boolGuardLink
	var pendingBoolLinks []pendingBoolNilLink
	var pendingBoolIdxs []int
	var eqBindings []directCopyEqBinding
	if isDirectAssign {
		preBoolLinks = factsBoolNilLinks(ctx.paths, facts)
		preKnownNonNil := knownNonNilFromFacts(ctx, facts)
		preKnownNil := knownNilFromFacts(ctx, facts)
		depthOK := func(gp guardPath) bool {
			return len(gp.segs) == 0 || effectivePathDepth(ctx, gp, facts) <= maxTrackedPathDepth
		}
		eqBindings = collectDirectCopyEqBindings(
			info, ctx.funcScope, ctx.paths, preEq, lhs, rhs,
			func(id pathID) []pathID { return eqClassSorted(facts, id) },
			depthOK,
		)
		for i, r := range rhs {
			rhsSnapshots[i] = evalAssignRHSFact(ctx, facts, r)
			rhsClosures[i], rhsAddrs[i], rhsMethodRecvs[i] = evalAssignRHSClosuresAndAddrs(ctx, facts, r)
			if bv, isBool := isBoolVar(info, lhs[i]); isBool {
				if link := extractBoolGuardLinkWithKnown(info, r, ctx.paths, preBoolLinks, depthOK, preKnownNonNil, preKnownNil); link != nil {
					pendingBoolLinks = append(pendingBoolLinks, pendingBoolNilLink{
						boolVar: bv,
						link:    link,
					})
					pendingBoolIdxs = append(pendingBoolIdxs, i)
				}
			}
			if preAssignFacts == nil {
				if extractCompositeLit(info, r) != nil {
					preAssignFacts = maps.Clone(facts)
				} else if _, hasCopySrc := copySourceBasePath(info, r); hasCopySrc {
					preAssignFacts = maps.Clone(facts)
				}
			}
		}
	}

	for i, l := range lhs {
		if !isDirectAssign {
			// Compound assignments (+=, -=, etc.) mutate index variables or
			// selector-chain key fields and invalidate paths that depend on them.
			invalidateAssignLHS(ctx, facts, l, nil, false, false)
			continue
		}
		rhsNonNil := isProvenNonNil(rhsSnapshots[i])
		rhsExplicitNil := isExplicitNilExpr(info, rhs[i])
		invalidateAssignLHS(ctx, facts, l, rhs[i], rhsNonNil, rhsExplicitNil)

		var writeTargets []guardPath
		if _, isStar := unwrapParens(l).(*ast.StarExpr); !isStar && !isBlankIdent(unwrapParens(l)) {
			if lp, st := decomposePath(info, l); st == pathOK {
				writeTargets = expandStorageWriteTargets(ctx.paths, preEq, lp)
			}
		}
		for idxWT, wt := range writeTargets {
			if idxWT > 0 {
				invalidateSubPaths(ctx, facts, wt, false)
			}
			if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
				snap := rhsSnapshots[i]
				if !snap.localNilEvidence && !isProvenNonNil(snap) && hasElemsZeroNilPrefix(ctx, wt, facts) {
					snap.zeroElemOverwritten = true
				}
				resetFact(facts, ctx.paths.intern(wt), snap)
			}
		}
		if !isBlankIdent(unwrapParens(l)) {
			if len(writeTargets) > 0 {
				for _, wt := range writeTargets {
					id := ctx.paths.intern(wt)
					pf := facts[id]
					pf.closureLits = rhsClosures[i]
					pf.addrTargets = rhsAddrs[i]
					pf.methodRecvPaths = rhsMethodRecvs[i]
					if pf.isEmpty() {
						delete(facts, id)
					} else {
						facts[id] = pf
					}
				}
			} else if dstPath, st := decomposePath(info, l); st == pathOK {
				id := ctx.paths.intern(dstPath)
				pf := facts[id]
				pf.closureLits = rhsClosures[i]
				pf.addrTargets = rhsAddrs[i]
				pf.methodRecvPaths = rhsMethodRecvs[i]
				if pf.isEmpty() {
					delete(facts, id)
				} else {
					facts[id] = pf
				}
			} else if len(rhsClosures[i]) > 0 || len(rhsAddrs[i]) > 0 || len(rhsMethodRecvs[i]) > 0 {
				if base, ok := fallbackAddrHolderPath(info, l); ok {
					id := ctx.paths.intern(base)
					pf := facts[id]
					pf.closureLits = unionFuncLits(pf.closureLits, rhsClosures[i])
					pf.addrTargets = unionPathIDs(pf.addrTargets, rhsAddrs[i])
					pf.methodRecvPaths = unionPathIDs(pf.methodRecvPaths, rhsMethodRecvs[i])
					facts[id] = pf
				}
			}
		}

		// Compute all storage-aliased base paths for struct composite literals,
		// new(Struct), make([]T, n), and copy-source sub-path rebasing.
		var structBaseTargets []guardPath
		if star, isStar := unwrapParens(l).(*ast.StarExpr); isStar {
			if bp, st := resolveGuardPath(info, star.X); st == pathOK && !bp.isMap {
				for _, id := range expandEqPathsWithPrefixes(ctx.paths, preEq, ctx.paths.intern(bp)) {
					if gp := ctx.paths.get(id); gp.root != nil && !containsGuardPath(structBaseTargets, gp) {
						structBaseTargets = append(structBaseTargets, gp)
					}
				}
			}
		} else if len(writeTargets) > 0 {
			structBaseTargets = writeTargets
		} else if bp, ok := structAssignTargetPath(info, l); ok {
			structBaseTargets = []guardPath{bp}
		}

		if lit := extractCompositeLit(info, rhs[i]); lit != nil {
			for _, basePath := range structBaseTargets {
				propagateCompositeLitElements(ctx, facts, preAssignFacts, basePath, lit, nil)
			}
		} else if st := newStructElemType(info, rhs[i]); st != nil {
			for _, basePath := range structBaseTargets {
				markZeroStructFieldsNilEvidence(ctx, facts, basePath, st)
			}
		} else if elemType, ok := makeSliceZeroElemType(info, rhs[i]); ok && typeContainsPtrOrMap(elemType) {
			for _, basePath := range structBaseTargets {
				if basePath.depth <= maxTrackedPathDepth {
					id := ctx.paths.intern(basePath)
					pf := facts[id]
					pf.elemsZeroNilEvidence = true
					facts[id] = pf
				}
			}
		} else if srcBase, hasSrc := copySourceBasePath(info, rhs[i]); hasSrc {
			// Policy [R-ORIGIN]/[R-COPY]: copies from paths deeper than
			// maxTrackedPathDepth fall back to (default-trusted, 0).
			srcDepth := effectivePathDepth(ctx, srcBase, preAssignFacts)
			if srcDepth <= maxTrackedPathDepth {
				srcExported := pathOriginExported(ctx, srcBase, preAssignFacts)
				if srcBase.isMapLookup() {
					srcDepth = 0
					srcExported = false
				}
				srcZeroElems := preAssignFacts[ctx.paths.intern(srcBase)].elemsZeroNilEvidence
				for _, dstBase := range structBaseTargets {
					if (!isPtrOrMapType(dstBase.typ) && (srcDepth > 0 || srcExported)) || srcZeroElems {
						id := ctx.paths.intern(dstBase)
						pf := facts[id]
						if !isPtrOrMapType(dstBase.typ) {
							pf.originExported = srcExported
							pf.accumulatedDepth = srcDepth
						}
						if srcZeroElems {
							pf.elemsZeroNilEvidence = true
						}
						facts[id] = pf
					}
					rebaseSubPathFacts(ctx, facts, preAssignFacts, dstBase, srcBase)
				}
			}
		}
	}

	if isDirectAssign {
		applyDirectCopyEqBindings(info, ctx.funcScope, ctx.paths, preEq, lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
			linkEqGroupWithOrigins(facts, group, origins, preEq)
		})
	}

	for k, pending := range pendingBoolLinks {
		if assignInvalidatesPendingBoolLink(info, ctx.funcScope, ctx.paths, preEq, lhs, rhs, pendingBoolIdxs[k], pending) {
			continue
		}
		bid := ctx.paths.bareVar(pending.boolVar)
		pf := facts[bid]
		pf.boolLink = pending.link
		facts[bid] = pf
	}
}

func collectFactsClosuresAndAddrsUnderPrefix(
	paths *pathTable,
	facts map[pathID]ptrFacts,
	base guardPath,
) ([]*ast.FuncLit, []pathID, []pathID) {
	if base.root == nil || len(facts) == 0 {
		return nil, nil, nil
	}
	prefixes := []guardPath{base}
	for _, mid := range expandFactsEqPathsWithPrefixes(paths, facts, paths.intern(base)) {
		if mp := paths.get(mid); mp.root != nil && !containsGuardPath(prefixes, mp) {
			prefixes = append(prefixes, mp)
		}
	}
	var outClosures []*ast.FuncLit
	var outAddrs []pathID
	var outRecvs []pathID
	for id, pf := range facts {
		if len(pf.closureLits) == 0 && len(pf.addrTargets) == 0 && len(pf.methodRecvPaths) == 0 {
			continue
		}
		gp := paths.get(id)
		for _, pref := range prefixes {
			if gp.hasPrefix(pref) {
				outClosures = unionFuncLits(outClosures, pf.closureLits)
				outAddrs = unionPathIDs(outAddrs, pf.addrTargets)
				outRecvs = unionPathIDs(outRecvs, pf.methodRecvPaths)
				break
			}
		}
	}
	return outClosures, outAddrs, outRecvs
}

func evalAssignRHSClosuresAndAddrs(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	rhs ast.Expr,
) ([]*ast.FuncLit, []pathID, []pathID) {
	if rhs == nil {
		return nil, nil, nil
	}
	info := ctx.pkg.TypesInfo
	ur := unwrapTransparentPtrConv(info, rhs)
	switch e := ur.(type) {
	case *ast.FuncLit:
		return []*ast.FuncLit{e}, nil, nil
	case *ast.CallExpr:
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			return evalAssignRHSClosuresAndAddrs(ctx, facts, e.Args[0])
		}
		if id, isID := unwrapParens(e.Fun).(*ast.Ident); isID {
			if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin && b.Name() == "append" {
				var outCls []*ast.FuncLit
				var outAddrs []pathID
				var outRecvs []pathID
				for _, arg := range e.Args {
					cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, facts, arg)
					outCls = unionFuncLits(outCls, cls)
					outAddrs = unionPathIDs(outAddrs, ad)
					outRecvs = unionPathIDs(outRecvs, recvs)
				}
				return outCls, outAddrs, outRecvs
			}
		}
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if gp, st := decomposePath(info, e.X); st == pathOK {
				cls, held, recvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, gp)
				return cls, unionPathIDs(held, []pathID{ctx.paths.intern(gp)}), recvs
			}
			return evalAssignRHSClosuresAndAddrs(ctx, facts, e.X)
		}
	case *ast.CompositeLit:
		var outCls []*ast.FuncLit
		var outAddrs []pathID
		var outRecvs []pathID
		for _, elt := range e.Elts {
			val := elt
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				val = kv.Value
			}
			cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, facts, val)
			outCls = unionFuncLits(outCls, cls)
			outAddrs = unionPathIDs(outAddrs, ad)
			outRecvs = unionPathIDs(outRecvs, recvs)
		}
		return outCls, outAddrs, outRecvs
	default:
		if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, ur); ok {
			addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
				return facts[id].addrTargets
			})
			return nil, internGuardPaths(ctx.paths, addrTargets), internGuardPaths(ctx.paths, subPathTargets)
		}
		if sp, st := decomposePath(info, ur); st == pathOK {
			return collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, sp)
		}
	}
	return nil, nil, nil
}

func evalAssignRHSFact(ctx *fileGuardCtx, facts map[pathID]ptrFacts, rhs ast.Expr) ptrFacts {
	info := ctx.pkg.TypesInfo
	if reason := guaranteedNonNilOrigin(info, rhs); reason != "" {
		return ptrFacts{nonNilOrigin: reason}
	}
	if isExplicitNilExpr(info, rhs) {
		return ptrFacts{localNilEvidence: true, knownNil: true}
	}
	rhs = unwrapTransparentPtrConv(info, rhs)
	srcPath, st := resolveGuardPath(info, rhs)
	if st != pathOK {
		if isMapLookupExpr(info, rhs) {
			return ptrFacts{localNilEvidence: true}
		}
		// Policy [R-ORIGIN]/[R-COPY]: paths deeper than maxTrackedPathDepth
		// fall back to provenance (default-trusted, 0).
		return ptrFacts{}
	}
	effDepth := effectivePathDepth(ctx, srcPath, facts)
	if effDepth > maxTrackedPathDepth {
		if srcPath.isMapLookup() {
			return ptrFacts{localNilEvidence: true}
		}
		return ptrFacts{}
	}
	srcExported := pathOriginExported(ctx, srcPath, facts)
	if srcPath.isMapLookup() {
		effDepth = 0
		srcExported = false
	}
	if srcPath.depth == 0 {
		if origin, ok := ctx.pkgNonNilVars[srcPath.root]; ok {
			return ptrFacts{nonNilOrigin: origin, originExported: srcExported, accumulatedDepth: effDepth}
		}
	}
	srcPF := facts[ctx.paths.intern(srcPath)]
	dst := copyDirectPtrFact(srcPF)
	dst.originExported = srcExported
	dst.accumulatedDepth = effDepth
	if (srcPath.isMapLookup() || pathHasLocalNilEvidence(ctx, srcPath, facts)) && !isProvenNonNil(dst) {
		dst.localNilEvidence = true
	}
	return dst
}

func copyDirectPtrFact(srcPF ptrFacts) ptrFacts {
	var dst ptrFacts
	switch {
	case srcPF.nonNilOrigin != "":
		dst.nonNilOrigin = srcPF.nonNilOrigin
	case srcPF.errGuarded:
		dst.errGuarded = true
	case srcPF.errorsAsGuarded:
		dst.errorsAsGuarded = true
	case srcPF.inheritedNonNil:
		dst.inheritedNonNil = true
	case srcPF.nilGuarded:
		dst.nilGuarded = true
	case srcPF.dereferenced:
		dst.dereferenced = true
	}
	dst.knownNil = srcPF.knownNil && !isProvenNonNil(dst)
	dst.localNilEvidence = srcPF.localNilEvidence
	dst.originExported = srcPF.originExported
	return dst
}

func copySourceBasePath(info *types.Info, rhs ast.Expr) (guardPath, bool) {
	rhs = unwrapTransparentPtrConv(info, rhs)
	switch e := rhs.(type) {
	case *ast.StarExpr:
		bp, st := decomposePath(info, unwrapTransparentPtrConv(info, e.X))
		return bp, st == pathOK && isPointerType(bp.typ)
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			bp, st := decomposePath(info, e.X)
			return bp, st == pathOK
		}
		return guardPath{}, false
	case *ast.CallExpr:
		if isBuiltinNewExprCall(info, e) {
			return copySourceBasePath(info, e.Args[0])
		}
		return guardPath{}, false
	default:
		bp, st := decomposePath(info, rhs)
		return bp, st == pathOK
	}
}

func rebaseSubPathFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preAssignFacts map[pathID]ptrFacts,
	dstBase guardPath,
	srcBase guardPath,
) {
	for id, srcPF := range preAssignFacts {
		gp := ctx.paths.get(id)
		if !gp.hasStrictPrefix(srcBase) {
			continue
		}
		rebased, ok := dstBase.appendSuffix(gp, len(srcBase.segs))
		if !ok {
			continue
		}
		copied := copyDirectPtrFact(srcPF)
		copied.accumulatedDepth = srcPF.accumulatedDepth
		copied.elemsZeroNilEvidence = srcPF.elemsZeroNilEvidence
		copied.zeroElemOverwritten = srcPF.zeroElemOverwritten
		if !copied.isEmpty() {
			resetFact(facts, ctx.paths.intern(rebased), copied)
		}
	}
}

func isMapLookupExpr(info *types.Info, expr ast.Expr) bool {
	idx, ok := unwrapParens(expr).(*ast.IndexExpr)
	return ok && isMapType(info.TypeOf(idx.X))
}

func isTypeAssertExpr(expr ast.Expr) bool {
	_, ok := unwrapParens(expr).(*ast.TypeAssertExpr)
	return ok
}

func applyCommaOkFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preEq eqPartition,
	lhs []ast.Expr,
	preFact ptrFacts,
	mapBasePath guardPath,
	hasMapBase bool,
) {
	info := ctx.pkg.TypesInfo
	var okVar *types.Var
	if okID, ok := unwrapParens(lhs[1]).(*ast.Ident); ok && okID.Name != "_" {
		if v, ok := info.ObjectOf(okID).(*types.Var); ok {
			okVar = v
		}
	}
	// Policy [R-JOIN] / F2-23: on `v, ok := m[k]` / `_, ok := m[k]`, `ok == true`
	// proves the map base `m` itself non-nil in both modes (`!ok` proves nothing).
	if hasMapBase && okVar != nil {
		link := newBoolGuardLink(ctx.paths, boolBranchFacts{nonNil: []pathID{ctx.paths.intern(mapBasePath)}}, boolBranchFacts{})
		pending := pendingBoolNilLink{
			boolVar: okVar,
			link:    link,
		}
		if !assignInvalidatesPendingBoolLink(info, ctx.funcScope, ctx.paths, preEq, lhs, nil, 1, pending) {
			bid := ctx.paths.bareVar(okVar)
			bpf := facts[bid]
			bpf.boolLink = link
			facts[bid] = bpf
		}
	}
	targetPath, st := resolveGuardPath(info, lhs[0])
	if st != pathOK {
		return
	}
	writeTargets := expandStorageWriteTargets(ctx.paths, preEq, targetPath)
	if isProvenNonNil(preFact) {
		for _, wt := range writeTargets {
			if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
				resetFact(facts, ctx.paths.intern(wt), preFact)
			}
		}
		return
	}
	pf := ptrFacts{localNilEvidence: true, fromCommaOk: okVar}
	for _, wt := range writeTargets {
		if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
			resetFact(facts, ctx.paths.intern(wt), pf)
		}
	}
}

func isBuiltinNewExprCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil || len(call.Args) != 1 || !isBuiltinNewCall(info, call) {
		return false
	}
	tv, ok := info.Types[call.Args[0]]
	return ok && !tv.IsType()
}

const maxZeroIndexedElems = 64

func isElidedPtrCompositeLit(elemType types.Type, expr ast.Expr) bool {
	if !isPointerType(elemType) {
		return false
	}
	cl, ok := unwrapParens(expr).(*ast.CompositeLit)
	return ok && cl.Type == nil
}

func compositeLitContentType(info *types.Info, lit *ast.CompositeLit, expectedElemType types.Type) types.Type {
	if lit == nil {
		return nil
	}
	t := info.TypeOf(lit)
	if t == nil {
		t = expectedElemType
	}
	if t == nil {
		return nil
	}
	if ptr, isPtr := t.Underlying().(*types.Pointer); isPtr {
		t = ptr.Elem()
	}
	return t
}

func extractCompositeLit(info *types.Info, expr ast.Expr) *ast.CompositeLit {
	expr = unwrapParens(expr)
	if u, ok := expr.(*ast.UnaryExpr); ok && u.Op == token.AND {
		expr = unwrapParens(u.X)
	} else if call, ok := expr.(*ast.CallExpr); ok && isBuiltinNewExprCall(info, call) {
		expr = unwrapParens(call.Args[0])
	}
	lit, ok := expr.(*ast.CompositeLit)
	if !ok {
		return nil
	}
	t := compositeLitContentType(info, lit, nil)
	if t == nil {
		return nil
	}
	switch t.Underlying().(type) {
	case *types.Struct, *types.Map, *types.Slice, *types.Array:
		return lit
	default:
		return nil
	}
}

func extractCompositeLitForElem(info *types.Info, elemType types.Type, expr ast.Expr) *ast.CompositeLit {
	if lit := extractCompositeLit(info, expr); lit != nil {
		return lit
	}
	if cl, ok := unwrapParens(expr).(*ast.CompositeLit); ok && cl.Type == nil && elemType != nil {
		t := elemType
		if ptr, isPtr := t.Underlying().(*types.Pointer); isPtr {
			t = ptr.Elem()
		}
		switch t.Underlying().(type) {
		case *types.Struct, *types.Map, *types.Slice, *types.Array:
			return cl
		}
	}
	return nil
}

func parseSeqCompositeLitElts(
	info *types.Info,
	lit *ast.CompositeLit,
	fixedLen int64,
) (provided map[int64]ast.Expr, keys []int64, totalLen int64, hasOmitted bool, badKey bool) {
	provided = make(map[int64]ast.Expr, len(lit.Elts))
	nextIdx := int64(0)
	maxIdx := int64(-1)
	for _, elt := range lit.Elts {
		if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
			tv, ok := info.Types[unwrapParens(kv.Key)]
			if !ok || tv.Value == nil {
				badKey = true
				continue
			}
			idx, exact := constant.Int64Val(constant.ToInt(tv.Value))
			if !exact || idx < 0 {
				badKey = true
				continue
			}
			if _, seen := provided[idx]; !seen {
				keys = append(keys, idx)
			}
			provided[idx] = kv.Value
			if idx > maxIdx {
				maxIdx = idx
			}
			nextIdx = idx + 1
			continue
		}
		if _, seen := provided[nextIdx]; !seen {
			keys = append(keys, nextIdx)
		}
		provided[nextIdx] = elt
		if nextIdx > maxIdx {
			maxIdx = nextIdx
		}
		nextIdx++
	}
	slices.Sort(keys)
	if fixedLen >= 0 {
		totalLen = fixedLen
	} else if maxIdx >= 0 {
		totalLen = maxIdx + 1
	}
	hasOmitted = badKey || int64(len(provided)) < totalLen
	return provided, keys, totalLen, hasOmitted, badKey
}

func evalCompositeElemFact(
	ctx *fileGuardCtx,
	preFacts map[pathID]ptrFacts,
	elemType types.Type,
	valExpr ast.Expr,
) ptrFacts {
	if isElidedPtrCompositeLit(elemType, valExpr) {
		return ptrFacts{nonNilOrigin: "composite literal element (&...)"}
	}
	return evalAssignRHSFact(ctx, preFacts, valExpr)
}

func compositeLitAllElemsNonNil(
	info *types.Info,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	elemNonNil func(elemType types.Type, valExpr ast.Expr) bool,
) bool {
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return false
	}
	switch u := contentType.Underlying().(type) {
	case *types.Map:
		elemType := u.Elem()
		if len(lit.Elts) == 0 || !isPtrOrMapType(elemType) {
			return false
		}
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV || !elemNonNil(elemType, kv.Value) {
				return false
			}
		}
		return true
	case *types.Slice, *types.Array:
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		if !isPtrOrMapType(elemType) {
			return false
		}
		provided, keys, _, hasOmitted, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
		if hasOmitted || len(provided) == 0 {
			return false
		}
		for _, idx := range keys {
			if !elemNonNil(elemType, provided[idx]) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func newStructElemType(info *types.Info, expr ast.Expr) *types.Struct {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || !isBuiltinNewCall(info, call) {
		return nil
	}
	tv, ok := info.Types[call.Args[0]]
	if !ok || !tv.IsType() {
		return nil
	}
	t := info.TypeOf(call)
	if t == nil {
		return nil
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return nil
	}
	st, _ := ptr.Elem().Underlying().(*types.Struct)
	return st
}

// makeSliceZeroElemType returns the element type of a builtin `make([]T, n)` or
// `make([]T, n, cap)` call whose length n is not a compile-time constant <= 0.
func makeSliceZeroElemType(info *types.Info, expr ast.Expr) (types.Type, bool) {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) < 2 {
		return nil, false
	}
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || id.Name != "make" {
		return nil, false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	if !ok || builtin.Name() != "make" {
		return nil, false
	}
	t := info.TypeOf(call)
	if t == nil {
		return nil, false
	}
	sl, ok := t.Underlying().(*types.Slice)
	if !ok {
		return nil, false
	}
	if tv, ok := info.Types[call.Args[1]]; ok && tv.Value != nil {
		if constant.Sign(tv.Value) <= 0 {
			return nil, false
		}
	}
	return sl.Elem(), true
}

func typeContainsPtrOrMap(t types.Type) bool {
	return typeContainsPtrOrMapVisited(t, nil)
}

func typeContainsPtrOrMapVisited(t types.Type, visited map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	if isPtrOrMapType(t) {
		return true
	}
	t = types.Unalias(t)
	if visited[t] {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		for i := range u.NumFields() {
			if typeContainsPtrOrMapVisited(u.Field(i).Type(), visited) {
				return true
			}
		}
		return false
	case *types.Array:
		if u.Len() == 0 {
			return false
		}
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		return typeContainsPtrOrMapVisited(u.Elem(), visited)
	default:
		return false
	}
}

func structAssignTargetPath(info *types.Info, lhs ast.Expr) (guardPath, bool) {
	lhs = unwrapParens(lhs)
	if star, ok := lhs.(*ast.StarExpr); ok {
		bp, st := decomposePath(info, star.X)
		return bp, st == pathOK && isPointerType(bp.typ)
	}
	bp, st := decomposePath(info, lhs)
	return bp, st == pathOK
}

func propagateCompositeLitElements(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preAssignFacts map[pathID]ptrFacts,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
) {
	info := ctx.pkg.TypesInfo
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return
	}
	switch u := contentType.Underlying().(type) {
	case *types.Struct:
		provided := make(map[*types.Var]ast.Expr, len(lit.Elts))
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					if fld, isVar := info.ObjectOf(keyID).(*types.Var); isVar {
						provided[fld] = kv.Value
					}
				}
			} else if i < u.NumFields() {
				provided[u.Field(i)] = elt
			}
		}
		for i := range u.NumFields() {
			fld := u.Field(i)
			fieldPath := basePath.appendField(fld)
			if fieldPath.depth > maxTrackedPathDepth {
				continue
			}
			valExpr, isProvided := provided[fld]
			if !isProvided {
				if isPtrOrMapType(fld.Type()) {
					resetFact(facts, ctx.paths.intern(fieldPath), ptrFacts{localNilEvidence: true})
				} else if subSt, isStruct := fld.Type().Underlying().(*types.Struct); isStruct {
					markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
				} else if subArr, isArr := fld.Type().Underlying().(*types.Array); isArr {
					markZeroArrayElemsNilEvidence(ctx, facts, fieldPath, subArr)
				}
				continue
			}
			if isPtrOrMapType(fld.Type()) {
				rhsFact := evalAssignRHSFact(ctx, preAssignFacts, valExpr)
				resetFact(facts, ctx.paths.intern(fieldPath), rhsFact)
			}
			cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, preAssignFacts, valExpr)
			if len(cls) > 0 || len(ad) > 0 || len(recvs) > 0 {
				fid := ctx.paths.intern(fieldPath)
				fpf := facts[fid]
				fpf.closureLits = cls
				fpf.addrTargets = ad
				fpf.methodRecvPaths = recvs
				facts[fid] = fpf
			}
			if innerLit := extractCompositeLitForElem(info, fld.Type(), valExpr); innerLit != nil {
				propagateCompositeLitElements(ctx, facts, preAssignFacts, fieldPath, innerLit, fld.Type())
			} else if subSt := newStructElemType(info, valExpr); subSt != nil {
				markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
			} else if elemType, ok := makeSliceZeroElemType(info, valExpr); ok && typeContainsPtrOrMap(elemType) {
				fid := ctx.paths.intern(fieldPath)
				fpf := facts[fid]
				fpf.elemsZeroNilEvidence = true
				facts[fid] = fpf
			}
		}

	case *types.Map:
		elemType := u.Elem()
		allNonNil := len(lit.Elts) > 0 && isPtrOrMapType(elemType)
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				allNonNil = false
				continue
			}
			elemFact := evalCompositeElemFact(ctx, preAssignFacts, elemType, kv.Value)
			if allNonNil && !isProvenNonNil(elemFact) {
				allNonNil = false
			}
			constKey, hasKey := constantIndexKey(info, kv.Key)
			if !hasKey {
				continue
			}
			elemPath := basePath.appendConstIndex(constKey, elemType, true)
			if elemPath.depth > maxTrackedPathDepth {
				continue
			}
			if isPtrOrMapType(elemType) {
				resetFact(facts, ctx.paths.intern(elemPath), elemFact)
			}
			cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, preAssignFacts, kv.Value)
			if len(cls) > 0 || len(ad) > 0 || len(recvs) > 0 {
				eid := ctx.paths.intern(elemPath)
				epf := facts[eid]
				epf.closureLits = cls
				epf.addrTargets = ad
				epf.methodRecvPaths = recvs
				facts[eid] = epf
			}
			if innerLit := extractCompositeLitForElem(info, elemType, kv.Value); innerLit != nil {
				propagateCompositeLitElements(ctx, facts, preAssignFacts, elemPath, innerLit, elemType)
			} else if subSt := newStructElemType(info, kv.Value); subSt != nil {
				markZeroStructFieldsNilEvidence(ctx, facts, elemPath, subSt)
			} else if subElem, ok := makeSliceZeroElemType(info, kv.Value); ok && typeContainsPtrOrMap(subElem) {
				eid := ctx.paths.intern(elemPath)
				epf := facts[eid]
				epf.elemsZeroNilEvidence = true
				facts[eid] = epf
			}
		}
		if allNonNil && basePath.depth <= maxTrackedPathDepth {
			id := ctx.paths.intern(basePath)
			pf := facts[id]
			pf.allElemsNonNil = true
			facts[id] = pf
		}

	case *types.Slice, *types.Array:
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		provided, keys, totalLen, hasOmitted, badKey := parseSeqCompositeLitElts(info, lit, fixedLen)
		allNonNil := !hasOmitted && len(provided) > 0 && isPtrOrMapType(elemType)
		for _, idx := range keys {
			valExpr := provided[idx]
			elemFact := evalCompositeElemFact(ctx, preAssignFacts, elemType, valExpr)
			if allNonNil && !isProvenNonNil(elemFact) {
				allNonNil = false
			}
			key := formatConstantKey(constant.MakeInt64(idx))
			elemPath := basePath.appendConstIndex(key, elemType, false)
			if elemPath.depth > maxTrackedPathDepth {
				continue
			}
			if isPtrOrMapType(elemType) {
				resetFact(facts, ctx.paths.intern(elemPath), elemFact)
			}
			cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, preAssignFacts, valExpr)
			if len(cls) > 0 || len(ad) > 0 || len(recvs) > 0 {
				eid := ctx.paths.intern(elemPath)
				epf := facts[eid]
				epf.closureLits = cls
				epf.addrTargets = ad
				epf.methodRecvPaths = recvs
				facts[eid] = epf
			}
			if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
				propagateCompositeLitElements(ctx, facts, preAssignFacts, elemPath, innerLit, elemType)
			} else if subSt := newStructElemType(info, valExpr); subSt != nil {
				markZeroStructFieldsNilEvidence(ctx, facts, elemPath, subSt)
			} else if subElem, ok := makeSliceZeroElemType(info, valExpr); ok && typeContainsPtrOrMap(subElem) {
				eid := ctx.paths.intern(elemPath)
				epf := facts[eid]
				epf.elemsZeroNilEvidence = true
				facts[eid] = epf
			}
		}
		if hasOmitted && !badKey && totalLen <= maxZeroIndexedElems {
			for idx := range totalLen {
				if _, ok := provided[idx]; ok {
					continue
				}
				key := formatConstantKey(constant.MakeInt64(idx))
				elemPath := basePath.appendConstIndex(key, elemType, false)
				if elemPath.depth > maxTrackedPathDepth {
					continue
				}
				if isPtrOrMapType(elemType) {
					resetFact(facts, ctx.paths.intern(elemPath), ptrFacts{localNilEvidence: true, knownNil: true})
				} else if subSt, isStruct := elemType.Underlying().(*types.Struct); isStruct {
					markZeroStructFieldsNilEvidence(ctx, facts, elemPath, subSt)
				} else if subArr, isArr := elemType.Underlying().(*types.Array); isArr {
					markZeroArrayElemsNilEvidence(ctx, facts, elemPath, subArr)
				}
			}
		}
		if allNonNil && basePath.depth <= maxTrackedPathDepth {
			id := ctx.paths.intern(basePath)
			pf := facts[id]
			pf.allElemsNonNil = true
			facts[id] = pf
		}
	}
}

func markZeroArrayElemsNilEvidence(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	basePath guardPath,
	arr *types.Array,
) {
	if arr == nil || arr.Len() <= 0 || arr.Len() > maxZeroIndexedElems {
		return
	}
	elemType := arr.Elem()
	for idx := range arr.Len() {
		key := formatConstantKey(constant.MakeInt64(idx))
		elemPath := basePath.appendConstIndex(key, elemType, false)
		if elemPath.depth > maxTrackedPathDepth {
			continue
		}
		if isPtrOrMapType(elemType) {
			resetFact(facts, ctx.paths.intern(elemPath), ptrFacts{localNilEvidence: true, knownNil: true})
		} else if subSt, isStruct := elemType.Underlying().(*types.Struct); isStruct {
			markZeroStructFieldsNilEvidence(ctx, facts, elemPath, subSt)
		} else if subArr, isArr := elemType.Underlying().(*types.Array); isArr {
			markZeroArrayElemsNilEvidence(ctx, facts, elemPath, subArr)
		}
	}
}

// applyRangeValueCompositeLitFacts sets the loop-entry fact for the range value
// variable `v` in `for _, v := range X` when X is an inline slice/array/map
// composite literal or a tracked path with allElemsNonNil == true (Policy
// [R-COPY] / F2-09).
func applyRangeValueCompositeLitFacts(
	ctx *fileGuardCtx,
	s *ast.RangeStmt,
	preLoopFacts map[pathID]ptrFacts,
	loopFacts map[pathID]ptrFacts,
) {
	if ctx == nil || s == nil || s.Value == nil || isBlankIdent(unwrapParens(s.Value)) {
		return
	}
	info := ctx.pkg.TypesInfo
	valPath, st := resolveGuardPath(info, s.Value)
	if st != pathOK {
		return
	}
	allNonNil, hasNilEv, hasExported := classifyRangeSourceFacts(ctx, s.X, preLoopFacts, loopFacts)
	valID := ctx.paths.intern(valPath)
	switch {
	case allNonNil:
		resetFact(loopFacts, valID, ptrFacts{nonNilOrigin: "all-non-nil composite literal range"})
	case hasNilEv || hasExported:
		resetFact(loopFacts, valID, ptrFacts{
			localNilEvidence: hasNilEv,
			originExported:   hasExported,
		})
	}
}

func classifyRangeSourceFacts(
	ctx *fileGuardCtx,
	rangeX ast.Expr,
	preLoopFacts map[pathID]ptrFacts,
	loopFacts map[pathID]ptrFacts,
) (allNonNil, hasNilEv, hasExported bool) {
	if rangeX == nil {
		return false, false, false
	}
	info := ctx.pkg.TypesInfo
	if lit := extractCompositeLit(info, rangeX); lit != nil {
		contentType := compositeLitContentType(info, lit, nil)
		if contentType == nil {
			return false, false, false
		}
		inspectElem := func(elemType types.Type, valExpr ast.Expr) bool {
			ef := evalCompositeElemFact(ctx, preLoopFacts, elemType, valExpr)
			if ef.localNilEvidence {
				hasNilEv = true
			}
			if ef.originExported && ef.accumulatedDepth <= 1 {
				hasExported = true
			}
			return isProvenNonNil(ef)
		}
		switch u := contentType.Underlying().(type) {
		case *types.Map:
			elemType := u.Elem()
			if !isPtrOrMapType(elemType) || len(lit.Elts) == 0 {
				return false, false, false
			}
			allOK := true
			for _, elt := range lit.Elts {
				kv, isKV := elt.(*ast.KeyValueExpr)
				if !isKV || !inspectElem(elemType, kv.Value) {
					allOK = false
				}
			}
			return allOK, hasNilEv, hasExported

		case *types.Slice, *types.Array:
			var elemType types.Type
			fixedLen := int64(-1)
			if arr, isArr := u.(*types.Array); isArr {
				elemType = arr.Elem()
				fixedLen = arr.Len()
			} else {
				elemType = u.(*types.Slice).Elem()
			}
			if !isPtrOrMapType(elemType) {
				return false, false, false
			}
			provided, keys, _, hasOmitted, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
			if hasOmitted {
				hasNilEv = true
			}
			allOK := !hasOmitted && len(provided) > 0
			for _, idx := range keys {
				if !inspectElem(elemType, provided[idx]) {
					allOK = false
				}
			}
			return allOK, hasNilEv, hasExported
		}
		return false, false, false
	}

	if elemType, ok := makeSliceZeroElemType(info, rangeX); ok && isPtrOrMapType(elemType) {
		return false, true, false
	}

	targetExpr := unwrapParens(rangeX)
	if u, ok := targetExpr.(*ast.UnaryExpr); ok && u.Op == token.AND {
		targetExpr = unwrapParens(u.X)
	}
	if gp, st := decomposePath(info, targetExpr); st == pathOK {
		pf := loopFacts[ctx.paths.intern(gp)]
		if pf.allElemsNonNil {
			return true, false, false
		}
		if pf.elemsZeroNilEvidence {
			return false, true, false
		}
	}
	return false, false, false
}

func markZeroStructFieldsNilEvidence(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	basePath guardPath,
	st *types.Struct,
) {
	for i := range st.NumFields() {
		fld := st.Field(i)
		fieldPath := basePath.appendField(fld)
		if fieldPath.depth > maxTrackedPathDepth {
			continue
		}
		if isPtrOrMapType(fld.Type()) {
			resetFact(facts, ctx.paths.intern(fieldPath), ptrFacts{localNilEvidence: true})
		} else if subSt, isStruct := fld.Type().Underlying().(*types.Struct); isStruct {
			markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
		} else if subArr, isArr := fld.Type().Underlying().(*types.Array); isArr {
			markZeroArrayElemsNilEvidence(ctx, facts, fieldPath, subArr)
		}
	}
}

func invalidateAssignLHS(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	lhs ast.Expr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	rhsExplicitNil bool,
) {
	info := ctx.pkg.TypesInfo
	lhs = unwrapParens(lhs)

	switch l := lhs.(type) {
	case *ast.Ident:
		if l.Name == "_" {
			return
		}
		if v, ok := info.ObjectOf(l).(*types.Var); ok {
			invalidateVarAndDerivedPaths(ctx, facts, v)
		}

	case *ast.SelectorExpr:
		if lp, st := decomposePath(info, l); st == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
		}
		if sel, ok := info.Selections[l]; ok && sel.Kind() == types.FieldVal {
			invalidateFieldAliases(ctx, facts, l, rhsExpr, rhsNonNil, rhsExplicitNil)
		}
		if lp, st := decomposePath(info, l); st == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
		}

	case *ast.IndexExpr:
		if lp, st := decomposePath(info, l); st == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
		} else if base, bst := decomposePath(info, l.X); bst == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, base)
		}
		if base, st := decomposePath(info, l.X); st == pathOK {
			writtenKey, hasConstKey := constantIndexKey(info, l.Index)
			invalidateIndexedSiblings(ctx, facts, base, writtenKey, hasConstKey, rhsNonNil, rhsExplicitNil)
		}
		if lp, st := decomposePath(info, l); st == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
		}

	case *ast.StarExpr:
		invalidateStarWritePaths(ctx, facts, l, rhsExpr, rhsNonNil, rhsExplicitNil)
	}
}

func invalidateVarAndDerivedPaths(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	var toDelete []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		if gp.root == v || gp.usesIndexVar(v) {
			toDelete = append(toDelete, id)
		}
	}
	for _, id := range toDelete {
		deleteFact(facts, id)
	}
	clearPendingVarLinks(facts, v)
}

// isVarAddrTaken reports whether v is address-taken in scope or any enclosing
// function scope.
func isVarAddrTaken(scope *funcScopeInfo, v *types.Var) bool {
	for s := scope; s != nil; s = s.parent {
		if s.addrTaken[v] {
			return true
		}
		if s.lit != nil && !isCapturedVarForLit(v, s.lit) {
			break
		}
	}
	return false
}

func hasClosureWriteInScope(scope *funcScopeInfo, v *types.Var) bool {
	for s := scope; s != nil; s = s.parent {
		for _, w := range s.writes[v] {
			if w.inClosure {
				return true
			}
		}
		if s.lit != nil && !isCapturedVarForLit(v, s.lit) {
			break
		}
	}
	return false
}

// isDirectValueStructPrefix reports whether p[0:segCount] traverses only
// non-pointer value-struct fields rooted at a non-pointer struct variable.
func isDirectValueStructPrefix(p guardPath, segCount int) bool {
	if p.root == nil || p.root.Type() == nil {
		return false
	}
	if _, isStruct := p.root.Type().Underlying().(*types.Struct); !isStruct {
		return false
	}
	for i := 0; i < segCount && i < len(p.segs); i++ {
		if p.segs[i].kind != segField {
			return false
		}
		if i < segCount-1 {
			if _, isStruct := p.segTypes[i].Underlying().(*types.Struct); !isStruct {
				return false
			}
		}
	}
	return true
}

func isNonAliasingValueStructPath(scope *funcScopeInfo, p guardPath, segCount int) bool {
	if p.root == nil || isPackageScopeVar(p.root) || isVarAddrTaken(scope, p.root) {
		return false
	}
	return isDirectValueStructPrefix(p, segCount)
}

// fieldWriteMayInvalidatePath is the shared Policy §4 aliasing and
// guaranteed-non-nil RHS predicate used by both forward fact invalidation and
// post-guard invalidation checks.
func fieldWriteMayInvalidatePath(
	info *types.Info,
	scope *funcScopeInfo,
	lhsSel *ast.SelectorExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if lhsSel == nil || target.root == nil {
		return false
	}
	sel, ok := info.Selections[lhsSel]
	if !ok || sel.Kind() != types.FieldVal {
		return false
	}
	fld, ok := sel.Obj().(*types.Var)
	if !ok {
		return false
	}
	lhsPath, lhsSt := decomposePath(info, lhsSel)
	lhsOK := lhsSt == pathOK

	if target.usesIndexField(fld) {
		if !lhsOK || !isNonAliasingValueStructPath(scope, lhsPath, len(lhsPath.segs)) {
			if !indexKeyFieldPathIsNonAliasing(scope, target, fld, lhsPath, lhsOK) {
				return true
			}
		} else {
			// lhs is a non-aliasing value-struct local; only invalidates if target's
			// index key shares the exact same root variable.
			if target.usesIndexVar(lhsPath.root) {
				return true
			}
		}
	}

	hasPrefixMatch := false
	hasFinalMatch := false
	firstMatchIdx := -1
	for i, seg := range target.segs {
		if seg.kind == segField && seg.field == fld {
			if firstMatchIdx < 0 {
				firstMatchIdx = i
			}
			if i == len(target.segs)-1 {
				hasFinalMatch = true
			} else {
				hasPrefixMatch = true
			}
		}
	}
	if !hasPrefixMatch && !hasFinalMatch {
		return false
	}

	// Policy §4 guaranteed-non-nil RHS exemption: writing a guaranteed non-nil
	// value to field F cannot nullify a path whose final segment is F (though it
	// still invalidates deeper sub-paths under F).
	if !hasPrefixMatch && (rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")) {
		return false
	}

	// Direct write to target or a prefix of target always invalidates (unless
	// exempted above by a guaranteed non-nil RHS on the exact target).
	if lhsOK && target.hasPrefix(lhsPath) {
		return true
	}

	// Policy §4 struct-value non-aliasing exemption: distinct non-address-taken
	// value-struct locals cannot alias each other or heap pointers.
	if lhsOK && isNonAliasingValueStructPath(scope, lhsPath, len(lhsPath.segs)) {
		return false
	}
	if firstMatchIdx >= 0 && isNonAliasingValueStructPath(scope, target, firstMatchIdx+1) {
		return false
	}
	return true
}

func indexKeyFieldPathIsNonAliasing(
	scope *funcScopeInfo,
	target guardPath,
	fld *types.Var,
	lhsPath guardPath,
	lhsOK bool,
) bool {
	for _, seg := range target.segs {
		if seg.kind != segIndexPath || seg.indexVar == nil {
			continue
		}
		if !slices.Contains(seg.indexFields, fld) {
			continue
		}
		if lhsOK && lhsPath.root == seg.indexVar {
			return false
		}
		if isPackageScopeVar(seg.indexVar) || isVarAddrTaken(scope, seg.indexVar) {
			return false
		}
		if _, isStruct := seg.indexVar.Type().Underlying().(*types.Struct); !isStruct {
			return false
		}
		for i, f := range seg.indexFields {
			if f == fld {
				break
			}
			if _, isStruct := f.Type().Underlying().(*types.Struct); !isStruct {
				return false
			}
			_ = i
		}
	}
	return true
}

func invalidateFieldAliases(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	lhsSel *ast.SelectorExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	rhsExplicitNil bool,
) {
	info := ctx.pkg.TypesInfo
	var toClearLinks []pathID
	var toInvalidate []pathID
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if !fieldWriteMayInvalidatePath(info, ctx.funcScope, lhsSel, rhsExpr, rhsNonNil, gp) {
			if rhsNonNil && (hasPendingLinks(pf) || len(pf.eqAliases) > 0 || pf.allElemsNonNil) &&
				fieldWriteMayInvalidatePath(info, ctx.funcScope, lhsSel, nil, false, gp) {
				toClearLinks = append(toClearLinks, id)
			}
			continue
		}
		toInvalidate = append(toInvalidate, id)
	}
	for _, id := range toClearLinks {
		unlinkEqAlias(facts, id)
		if pf, ok := facts[id]; ok && (hasPendingLinks(pf) || pf.allElemsNonNil) {
			pf.allElemsNonNil = false
			clearAllPendingLinksOnFact(facts, id, pf)
		}
	}
	for _, id := range toInvalidate {
		pf := facts[id]
		if rhsExplicitNil || pf.localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			rp := ctx.paths.get(rid)
			if lhsInvalidatesPath(info, lhsSel, rp) || fieldWriteMayInvalidatePath(info, ctx.funcScope, lhsSel, nil, false, rp) {
				return true
			}
		}
		return false
	})
}

func constantIndexKey(info *types.Info, idxExpr ast.Expr) (string, bool) {
	idxExpr = unwrapParens(idxExpr)
	if tv, ok := info.Types[idxExpr]; ok && tv.Value != nil {
		return formatConstantKey(tv.Value), true
	}
	return "", false
}

// indexWriteMayInvalidatePath is the shared Policy §4 predicate for indexed
// writes `container[idx] = rhs` used by both forward fact invalidation and
// post-guard invalidation checks:
//   - disjoint constant keys never alias;
//   - guaranteed non-nil RHS preserves same-level element facts (`items[i]`)
//     while still invalidating deeper sub-paths (`items[i].Profile`).
func indexWriteMayInvalidatePath(
	info *types.Info,
	lhsIdx *ast.IndexExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if lhsIdx == nil || target.root == nil {
		return false
	}
	container, st := decomposePath(info, lhsIdx.X)
	if st != pathOK || !target.hasStrictPrefix(container) {
		return false
	}
	nextSeg := target.segs[len(container.segs)]
	if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
		return false
	}
	writtenKey, hasConstKey := constantIndexKey(info, lhsIdx.Index)
	if hasConstKey && nextSeg.kind == segIndexConst && nextSeg.indexKey != writtenKey {
		return false
	}
	isElementLevel := len(target.segs) == len(container.segs)+1
	if isElementLevel && (rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")) {
		return false
	}
	return true
}

func clearContainerAllElemsNonNil(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
) {
	containers := expandContainerAliases(ctx.paths, eqPartitionFromFacts(facts), container)
	var field *types.Var
	if len(container.segs) > 0 && container.segs[len(container.segs)-1].kind == segField &&
		!isNonAliasingValueStructPath(ctx.funcScope, container, len(container.segs)) {
		field = container.segs[len(container.segs)-1].field
	}
	for id, pf := range facts {
		if !pf.allElemsNonNil {
			continue
		}
		gp := ctx.paths.get(id)
		shouldClear := false
		for _, c := range containers {
			if gp.hasPrefix(c) {
				shouldClear = true
				break
			}
		}
		if !shouldClear && field != nil && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			gp.segs[len(gp.segs)-1].field == field &&
			!isNonAliasingValueStructPath(ctx.funcScope, gp, len(gp.segs)) {
			shouldClear = true
		}
		if shouldClear {
			pf.allElemsNonNil = false
			if pf.isEmpty() {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
}

func clearAllElemsNonNilOnPrefixes(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	targets []guardPath,
) {
	for id, pf := range facts {
		if !pf.allElemsNonNil {
			continue
		}
		gp := ctx.paths.get(id)
		for _, tp := range targets {
			if tp.hasStrictPrefix(gp) {
				pf.allElemsNonNil = false
				if pf.isEmpty() {
					delete(facts, id)
				} else {
					facts[id] = pf
				}
				break
			}
		}
	}
}

func invalidateIndexedSiblings(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
	writtenConstKey string,
	hasConstKey bool,
	rhsNonNil bool,
	rhsExplicitNil bool,
) {
	clearContainerAllElemsNonNil(ctx, facts, container)
	containers := expandContainerAliases(ctx.paths, eqPartitionFromFacts(facts), container)
	matchesAnyContainer := func(gp guardPath) (int, bool) {
		for _, c := range containers {
			if !gp.hasStrictPrefix(c) {
				continue
			}
			nextSeg := gp.segs[len(c.segs)]
			if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
				continue
			}
			if hasConstKey && nextSeg.kind == segIndexConst && nextSeg.indexKey != writtenConstKey {
				continue
			}
			return len(c.segs), true
		}
		return 0, false
	}
	var toClearLinks []pathID
	var toInvalidate []pathID
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		cSegLen, matched := matchesAnyContainer(gp)
		if !matched {
			continue
		}
		isElementLevel := len(gp.segs) == cSegLen+1
		if isElementLevel && rhsNonNil {
			if hasPendingLinks(pf) || len(pf.eqAliases) > 0 {
				toClearLinks = append(toClearLinks, id)
			}
			continue
		}
		toInvalidate = append(toInvalidate, id)
	}
	for _, id := range toClearLinks {
		unlinkEqAlias(facts, id)
		if pf, ok := facts[id]; ok && hasPendingLinks(pf) {
			clearAllPendingLinksOnFact(facts, id, pf)
		}
	}
	for _, id := range toInvalidate {
		pf := facts[id]
		if rhsExplicitNil || pf.localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			if _, matched := matchesAnyContainer(ctx.paths.get(rid)); matched {
				return true
			}
		}
		return false
	})
}

func invalidateSubPaths(ctx *fileGuardCtx, facts map[pathID]ptrFacts, prefix guardPath, includeSelf bool) {
	var toDelete []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		if (includeSelf && gp.equal(prefix)) || gp.hasStrictPrefix(prefix) {
			toDelete = append(toDelete, id)
		}
	}
	for _, id := range toDelete {
		deleteFact(facts, id)
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			rp := ctx.paths.get(rid)
			if (includeSelf && rp.equal(prefix)) || rp.hasStrictPrefix(prefix) {
				return true
			}
		}
		return false
	})
}

func invalidateStarWritePaths(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	star *ast.StarExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	rhsExplicitNil bool,
) {
	info := ctx.pkg.TypesInfo
	var toClearLinks []pathID
	var toInvalidate []pathID
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if !starWriteMayInvalidatePath(info, ctx.funcScope, star, rhsExpr, rhsNonNil, gp) {
			if pf.allElemsNonNil && starWriteMayInvalidateContainerAllElems(info, ctx.funcScope, star, gp) {
				toClearLinks = append(toClearLinks, id)
				continue
			}
			if rhsNonNil && (hasPendingLinks(pf) || len(pf.eqAliases) > 0 || pf.allElemsNonNil) &&
				starWriteMayInvalidatePath(info, ctx.funcScope, star, nil, false, gp) {
				toClearLinks = append(toClearLinks, id)
			}
			continue
		}
		toInvalidate = append(toInvalidate, id)
	}
	for _, id := range toClearLinks {
		unlinkEqAlias(facts, id)
		if pf, ok := facts[id]; ok && (hasPendingLinks(pf) || pf.allElemsNonNil) {
			pf.allElemsNonNil = false
			clearAllPendingLinksOnFact(facts, id, pf)
		}
	}
	for _, id := range toInvalidate {
		pf := facts[id]
		if rhsExplicitNil || pf.localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			if starWriteMayInvalidatePath(info, ctx.funcScope, star, nil, false, ctx.paths.get(rid)) {
				return true
			}
		}
		for _, rv := range link.referencedVars {
			if starWriteMayInvalidatePath(info, ctx.funcScope, star, nil, false, bareVarPath(rv)) {
				return true
			}
		}
		return false
	})
}

func starWriteMayInvalidatePath(
	info *types.Info,
	scope *funcScopeInfo,
	star *ast.StarExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if star == nil || target.root == nil {
		return false
	}
	writtenType := info.TypeOf(star)
	if writtenType == nil {
		if xt := info.TypeOf(star.X); xt != nil {
			if ptr, ok := xt.Underlying().(*types.Pointer); ok {
				writtenType = ptr.Elem()
			}
		}
	}
	if writtenType == nil {
		return true
	}
	writtenType = types.Unalias(writtenType)
	rhsIsNonNil := rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")

	// Bare variable target: only address-taken or package-scoped vars of
	// identical type can be overwritten through *q = v. Writing a guaranteed
	// non-nil RHS (`*q = &User{}`) preserves same-level non-nil facts.
	if len(target.segs) == 0 {
		if !isPackageScopeVar(target.root) && !isVarAddrTaken(scope, target.root) {
			return false
		}
		if !types.Identical(types.Unalias(target.root.Type()), writtenType) {
			return false
		}
		return !rhsIsNonNil
	}

	// Any write matching an index variable/key path always invalidates target.
	for _, seg := range target.segs {
		switch seg.kind {
		case segIndexVar:
			if seg.indexVar != nil &&
				(isPackageScopeVar(seg.indexVar) || isVarAddrTaken(scope, seg.indexVar)) &&
				typeContainsType(writtenType, seg.indexVar.Type(), nil) {
				return true
			}
		case segIndexPath:
			if seg.indexVar != nil && starWriteMayInvalidatePath(info, scope, star, nil, false, buildFieldGuardPath(seg.indexVar, seg.indexFields)) {
				return true
			}
		}
	}

	// Any write matching a strict prefix (root or intermediate struct/pointer)
	// invalidates deeper sub-paths even when RHS is guaranteed non-nil.
	rootType := types.Unalias(target.root.Type())
	rootAliased := isPackageScopeVar(target.root) || isVarAddrTaken(scope, target.root)
	if ptr, isPtr := rootType.Underlying().(*types.Pointer); isPtr {
		if rootAliased && typeContainsType(writtenType, rootType, nil) {
			return true
		}
		if typeContainsType(writtenType, ptr.Elem(), nil) {
			return true
		}
	} else if rootAliased && typeContainsType(writtenType, rootType, nil) {
		return true
	}

	crossedIndirection := isPointerType(rootType) || isSliceOrMapType(rootType)
	lastIdx := len(target.segTypes) - 1
	for i, segType := range target.segTypes {
		segT := types.Unalias(segType)
		isFinal := i == lastIdx
		if crossedIndirection || rootAliased {
			if typeContainsType(writtenType, segT, nil) {
				if isFinal && rhsIsNonNil && types.Identical(writtenType, segT) {
					return false
				}
				return true
			}
		}
		if ptr, isPtr := segT.Underlying().(*types.Pointer); isPtr {
			if !isFinal && typeContainsType(writtenType, ptr.Elem(), nil) {
				return true
			}
			crossedIndirection = true
		} else if isSliceOrMapType(segT) {
			crossedIndirection = true
		}
	}
	return false
}

func starWriteMayInvalidateContainerAllElems(
	info *types.Info,
	scope *funcScopeInfo,
	star *ast.StarExpr,
	target guardPath,
) bool {
	if star == nil || target.root == nil || target.typ == nil {
		return false
	}
	writtenType := info.TypeOf(star)
	if writtenType == nil {
		if xt := info.TypeOf(star.X); xt != nil {
			if ptr, ok := xt.Underlying().(*types.Pointer); ok {
				writtenType = ptr.Elem()
			}
		}
	}
	if writtenType == nil {
		return true
	}
	writtenType = types.Unalias(writtenType)
	if typeContainsType(writtenType, target.typ, nil) {
		return true
	}
	switch u := target.typ.Underlying().(type) {
	case *types.Slice:
		return typeContainsType(writtenType, u.Elem(), nil) || typeContainsType(u.Elem(), writtenType, nil)
	case *types.Array:
		return typeContainsType(writtenType, u.Elem(), nil) || typeContainsType(u.Elem(), writtenType, nil)
	case *types.Map:
		return typeContainsType(writtenType, u.Elem(), nil)
	}
	_ = scope
	return false
}
func buildFieldGuardPath(root *types.Var, fields []*types.Var) guardPath {
	p := bareVarPath(root)
	for _, fld := range fields {
		p = p.appendField(fld)
	}
	return p
}

func isSliceType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Slice)
	return ok
}

func isSliceOrMapType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Slice, *types.Map:
		return true
	default:
		return false
	}
}

func typeContainsType(container, needle types.Type, seen map[types.Type]bool) bool {
	if container == nil || needle == nil {
		return false
	}
	c := types.Unalias(container)
	n := types.Unalias(needle)
	if types.Identical(c, n) {
		return true
	}
	if seen == nil {
		seen = make(map[types.Type]bool)
	}
	if seen[c] {
		return false
	}
	seen[c] = true
	switch u := c.Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			if typeContainsType(u.Field(i).Type(), n, seen) {
				return true
			}
		}
	case *types.Array:
		return typeContainsType(u.Elem(), n, seen)
	}
	return false
}

func constraintMatchesType(t types.Type, match func(types.Type) bool) bool {
	if t == nil {
		return false
	}
	if match(t) {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Union:
		if u.Len() == 0 {
			return false
		}
		for i := range u.Len() {
			if !constraintMatchesType(u.Term(i).Type(), match) {
				return false
			}
		}
		return true
	case *types.Interface:
		hasTerm := false
		for i := range u.NumEmbeddeds() {
			if constraintMatchesType(u.EmbeddedType(i), match) {
				hasTerm = true
			}
		}
		return hasTerm
	default:
		return false
	}
}

func isMapOrMapParamType(t types.Type) bool {
	if isMapType(t) {
		return true
	}
	tp, ok := types.Unalias(t).(*types.TypeParam)
	return ok && constraintMatchesType(tp.Constraint(), isMapType)
}

func isClearableContainerType(t types.Type) bool {
	if isSliceOrMapType(t) {
		return true
	}
	tp, ok := types.Unalias(t).(*types.TypeParam)
	return ok && constraintMatchesType(tp.Constraint(), isSliceOrMapType)
}

// resolveContainerMutationCall resolves a builtin `delete(m, k)` or `clear(c)`
// call (rejecting shadowed identifiers) to its operation name and container
// path, supporting maps (and map-constrained type parameters) for `delete`, and
// both slices and maps (including slice/map-constrained type parameters) for
// Go 1.21+ `clear`.
func resolveContainerMutationCall(info *types.Info, call *ast.CallExpr) (op string, container guardPath, ok bool) {
	if call == nil || len(call.Args) == 0 {
		return "", guardPath{}, false
	}
	id, isID := unwrapParens(call.Fun).(*ast.Ident)
	if !isID {
		return "", guardPath{}, false
	}
	b, isBuiltin := info.ObjectOf(id).(*types.Builtin)
	if !isBuiltin || (b.Name() != "delete" && b.Name() != "clear") {
		return "", guardPath{}, false
	}
	container, st := decomposePath(info, call.Args[0])
	if st != pathOK {
		return "", guardPath{}, false
	}
	switch b.Name() {
	case "delete":
		if !isMapOrMapParamType(container.typ) {
			return "", guardPath{}, false
		}
	case "clear":
		if !isClearableContainerType(container.typ) {
			return "", guardPath{}, false
		}
	}
	return b.Name(), container, true
}

// resolveSliceAppendOrCopyCall resolves a builtin `append(s, ...)` or
// `copy(dst, src)` call (rejecting shadowed identifiers) to its operation name
// and first-argument container path.
func resolveSliceAppendOrCopyCall(info *types.Info, call *ast.CallExpr) (op string, container guardPath, ok bool) {
	if call == nil || len(call.Args) == 0 {
		return "", guardPath{}, false
	}
	id, isID := unwrapParens(call.Fun).(*ast.Ident)
	if !isID {
		return "", guardPath{}, false
	}
	b, isBuiltin := info.ObjectOf(id).(*types.Builtin)
	if !isBuiltin || (b.Name() != "append" && b.Name() != "copy") {
		return "", guardPath{}, false
	}
	arg := unwrapParens(call.Args[0])
	if sl, isSlice := arg.(*ast.SliceExpr); isSlice {
		arg = unwrapParens(sl.X)
	}
	container, st := decomposePath(info, arg)
	if st != pathOK {
		return "", guardPath{}, false
	}
	return b.Name(), container, true
}

func resolveBuiltinCallName(info *types.Info, call *ast.CallExpr) (string, bool) {
	if call == nil {
		return "", false
	}
	id, isID := unwrapParens(call.Fun).(*ast.Ident)
	if !isID {
		return "", false
	}
	b, isBuiltin := info.ObjectOf(id).(*types.Builtin)
	if !isBuiltin {
		return "", false
	}
	return b.Name(), true
}

func unwrapSliceExpr(expr ast.Expr) ast.Expr {
	arg := unwrapParens(expr)
	if sl, isSlice := arg.(*ast.SliceExpr); isSlice {
		return unwrapParens(sl.X)
	}
	return arg
}

func clearContainerElemsZeroNilEvidence(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
) {
	containers := expandContainerAliases(ctx.paths, eqPartitionFromFacts(facts), container)
	for id, pf := range facts {
		if !pf.elemsZeroNilEvidence {
			continue
		}
		gp := ctx.paths.get(id)
		for _, c := range containers {
			if gp.hasPrefix(c) {
				pf.elemsZeroNilEvidence = false
				if pf.isEmpty() {
					delete(facts, id)
				} else {
					facts[id] = pf
				}
				break
			}
		}
	}
}

// downgradeSliceCopyOrAppend updates container facts for builtin `copy(dst, src)`
// or `append(s, ...)` on a tracked slice: it clears allElemsNonNil,
// elemsZeroNilEvidence, and element knownNil/localNilEvidence, while retaining
// proven non-nil facts on indexed elements optimistically ([R-COND]/[R-INVALIDATE] 4b).
func downgradeSliceCopyOrAppend(ctx *fileGuardCtx, facts map[pathID]ptrFacts, container guardPath) {
	clearContainerAllElemsNonNil(ctx, facts, container)
	clearContainerElemsZeroNilEvidence(ctx, facts, container)
	containers := expandContainerAliases(ctx.paths, eqPartitionFromFacts(facts), container)
	for id, pf := range facts {
		if !pf.knownNil && !pf.localNilEvidence && !pf.zeroElemOverwritten {
			continue
		}
		gp := ctx.paths.get(id)
		matched := false
		for _, c := range containers {
			if gp.hasStrictPrefix(c) {
				nextSeg := gp.segs[len(c.segs)]
				if nextSeg.kind == segIndexConst || nextSeg.kind == segIndexVar || nextSeg.kind == segIndexPath {
					matched = true
					break
				}
			}
		}
		if !matched {
			continue
		}
		pf.knownNil = false
		pf.localNilEvidence = false
		pf.zeroElemOverwritten = false
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
}

func applySliceAppendOrCopyCall(ctx *fileGuardCtx, facts map[pathID]ptrFacts, call *ast.CallExpr) {
	op, container, matched := resolveSliceAppendOrCopyCall(ctx.pkg.TypesInfo, call)
	if !matched {
		return
	}
	downgradeSliceCopyOrAppend(ctx, facts, container)
	if op == "copy" && len(call.Args) >= 2 {
		cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, facts, unwrapSliceExpr(call.Args[1]))
		if len(cls) > 0 || len(ad) > 0 || len(recvs) > 0 {
			for _, ct := range expandContainerAliases(ctx.paths, eqPartitionFromFacts(facts), container) {
				id := ctx.paths.intern(ct)
				pf := facts[id]
				pf.closureLits = unionFuncLits(pf.closureLits, cls)
				pf.addrTargets = unionPathIDs(pf.addrTargets, ad)
				pf.methodRecvPaths = unionPathIDs(pf.methodRecvPaths, recvs)
				facts[id] = pf
			}
		}
	}
}

func invalidateAppendAndCopyCallsInExpr(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	if expr == nil || len(facts) == 0 {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		if call, ok := n.(*ast.CallExpr); ok {
			applySliceAppendOrCopyCall(ctx, facts, call)
		}
		return true
	})
}

// invalidateMapMutationCall invalidates tracked element paths after builtin
// `delete(m, k)`, `clear(m)`, Go 1.21+ `clear(slice)`, `copy(dst, src)`, or
// `append(s, ...)` calls. The container header itself is preserved; for
// `copy`/`append`, proven non-nil facts on indexed elements are retained
// optimistically while allElemsNonNil, elemsZeroNilEvidence, knownNil, and
// localNilEvidence are cleared.
func invalidateMapMutationCall(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return
	}
	if op, container, matched := resolveContainerMutationCall(ctx.pkg.TypesInfo, call); matched {
		var writtenKey string
		var hasConstKey bool
		if op == "delete" && len(call.Args) >= 2 {
			writtenKey, hasConstKey = constantIndexKey(ctx.pkg.TypesInfo, call.Args[1])
		}
		invalidateIndexedSiblings(ctx, facts, container, writtenKey, hasConstKey, false, true)
		return
	}
	applySliceAppendOrCopyCall(ctx, facts, call)
}

func applyErrorsAsTypeFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs []ast.Expr) {
	info := ctx.pkg.TypesInfo
	ptrVar, ok := isPointerVar(info, unwrapParens(lhs[0]))
	if !ok {
		return
	}
	pf := ptrFacts{localNilEvidence: true}
	if okID, ok := unwrapParens(lhs[1]).(*ast.Ident); ok && okID.Name != "_" {
		if okVar, ok := info.ObjectOf(okID).(*types.Var); ok {
			pf.fromAsTypeOk = okVar
		}
	}
	facts[ctx.paths.bareVar(ptrVar)] = pf
}

func applyMultiReturnCallFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preEq eqPartition,
	lhs []ast.Expr,
	call *ast.CallExpr,
) {
	info := ctx.pkg.TypesInfo
	lastID, ok := unwrapParens(lhs[len(lhs)-1]).(*ast.Ident)
	if !ok {
		return
	}
	if lastID.Name == "_" {
		if !callReturnsTrailingError(info, call, len(lhs)) {
			return
		}
		for _, l := range lhs[:len(lhs)-1] {
			if gp, st := resolveGuardPath(info, l); st == pathOK {
				for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, gp) {
					if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
						resetFact(facts, ctx.paths.intern(wt), ptrFacts{localNilEvidence: true})
					}
				}
			}
		}
		return
	}
	errVar, ok := info.ObjectOf(lastID).(*types.Var)
	if !ok || !isErrorType(errVar.Type()) {
		return
	}
	for _, l := range lhs[:len(lhs)-1] {
		if gp, st := resolveGuardPath(info, l); st == pathOK {
			for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, gp) {
				if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
					resetFact(facts, ctx.paths.intern(wt), ptrFacts{fromErrVar: errVar, localNilEvidence: true})
				}
			}
		}
	}
}

func callReturnsTrailingError(info *types.Info, call *ast.CallExpr, arity int) bool {
	tuple, ok := info.TypeOf(call).(*types.Tuple)
	if !ok || tuple.Len() != arity || tuple.Len() < 2 {
		return false
	}
	return isErrorType(tuple.At(tuple.Len() - 1).Type())
}

// invalidateMayMutatedVar handles a conditional or loop-body mutation of v:
// must-facts (safety guarantees) are cleared on v and paths derived from v,
// while localNilEvidence is preserved.
func invalidateMayMutatedVar(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	var toReset []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		if gp.root == v || gp.usesIndexVar(v) {
			toReset = append(toReset, id)
		}
	}
	for _, id := range toReset {
		if facts[id].localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearPendingVarLinks(facts, v)
}

func invalidateMayMutatedVarPreservingBareNonNil(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	bareID := ctx.paths.bareVar(v)
	oldPF, hasBare := facts[bareID]
	if !hasBare || !isProvenNonNil(oldPF) {
		invalidateMayMutatedVar(ctx, facts, v)
		return
	}
	var toReset []pathID
	for id := range facts {
		if id == bareID {
			continue
		}
		gp := ctx.paths.get(id)
		if gp.root == v || gp.usesIndexVar(v) {
			toReset = append(toReset, id)
		}
	}
	for _, id := range toReset {
		if facts[id].localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	preserved := copyDirectPtrFact(oldPF)
	preserved.localNilEvidence = false
	preserved.accumulatedDepth = oldPF.accumulatedDepth
	resetFact(facts, bareID, preserved)
	clearPendingVarLinks(facts, v)
}

func clearPendingVarLinks(facts map[pathID]ptrFacts, v *types.Var) {
	for id, pf := range facts {
		changed := false
		if pf.fromErrVar == v {
			pf.fromErrVar = nil
			changed = true
		}
		if pf.fromAsTypeOk == v {
			pf.fromAsTypeOk = nil
			changed = true
		}
		if pf.fromCommaOk == v {
			pf.fromCommaOk = nil
			changed = true
		}
		if pf.boolLink != nil && slices.Contains(pf.boolLink.referencedVars, v) {
			pf.boolLink = nil
			changed = true
		}
		if changed {
			if pf.isEmpty() {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
}

func invalidateMutatedVars(ctx *fileGuardCtx, facts map[pathID]ptrFacts, node ast.Node) {
	if node == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	baseClosures := make(map[pathID][]*ast.FuncLit)
	baseAddrs := make(map[pathID][]pathID)
	for id, pf := range facts {
		if len(pf.closureLits) > 0 {
			baseClosures[id] = slices.Clone(pf.closureLits)
		}
		if len(pf.addrTargets) > 0 {
			baseAddrs[id] = slices.Clone(pf.addrTargets)
		}
	}
	localClosures, localAddrs := collectScopedClosuresAndAddrs(ctx, node, baseClosures, baseAddrs)

	invalidateEscapingExprWithMode := func(expr ast.Expr, callLevel bool) {
		if expr == nil {
			return
		}
		invalidateTarget := func(gp guardPath) {
			if callLevel {
				invalidateMayMutatedPath(ctx, facts, gp)
			} else {
				downgradePathNilEvidenceOnly(ctx, facts, gp)
			}
		}
		invalidateUnder := func(sp guardPath) {
			cls, ad := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, sp, localClosures, localAddrs)
			for _, tid := range ad {
				invalidateTarget(ctx.paths.get(tid))
			}
			for _, lit := range cls {
				applyClosureWritesToEnclosingFactsVisited(ctx, lit, facts, localClosures, nil)
			}
		}
		ast.Inspect(expr, func(en ast.Node) bool {
			if en == nil {
				return false
			}
			switch xe := en.(type) {
			case *ast.FuncLit:
				applyClosureWritesToEnclosingFactsVisited(ctx, xe, facts, localClosures, nil)
				return false
			case *ast.UnaryExpr:
				if xe.Op == token.AND {
					if gp, st := decomposePath(info, xe.X); st == pathOK {
						cls, held := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, gp, localClosures, localAddrs)
						invalidateTarget(gp)
						for _, tid := range held {
							invalidateTarget(ctx.paths.get(tid))
						}
						for _, lit := range cls {
							applyClosureWritesToEnclosingFactsVisited(ctx, lit, facts, localClosures, nil)
						}
						return false
					}
				}
			case *ast.SelectorExpr:
				if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, xe); ok {
					addrTargets, _ := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
						return localAddrs[id]
					})
					for _, tp := range addrTargets {
						invalidateTarget(tp)
					}
				}
				if sp, st := decomposePath(info, xe); st == pathOK {
					invalidateUnder(sp)
					return false
				}
			case *ast.IndexExpr:
				if sp, st := decomposePath(info, xe); st == pathOK {
					invalidateUnder(sp)
					return false
				}
			case *ast.Ident:
				if v, ok := info.ObjectOf(xe).(*types.Var); ok {
					invalidateUnder(bareVarPath(v))
				}
			}
			return true
		})
	}

	var walk func(ast.Node)
	walk = func(root ast.Node) {
		if root == nil {
			return
		}
		ast.Inspect(root, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.DeferStmt:
				if x.Call != nil {
					for _, arg := range x.Call.Args {
						walk(arg)
					}
				}
				return false
			case *ast.AssignStmt:
				isDirect := len(x.Lhs) == len(x.Rhs) && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE)
				for i, l := range x.Lhs {
					var rhsExpr ast.Expr
					if isDirect {
						rhsExpr = x.Rhs[i]
						if isEscapingAssignLHS(l) {
							invalidateEscapingExprWithMode(rhsExpr, false)
						}
					}
					rhsNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
					rhsNil := rhsExpr != nil && isExplicitNilExpr(info, rhsExpr)
					switch ul := unwrapParens(l).(type) {
					case *ast.Ident:
						if ul.Name != "_" {
							if v, ok := info.ObjectOf(ul).(*types.Var); ok {
								if isDirect && (rhsNonNil || identIsVar(info, rhsExpr, v)) &&
									!isVarAddrTaken(ctx.funcScope, v) && !hasClosureWriteInScope(ctx.funcScope, v) {
									invalidateMayMutatedVarPreservingBareNonNil(ctx, facts, v)
								} else {
									invalidateMayMutatedVar(ctx, facts, v)
								}
							}
						}
					case *ast.SelectorExpr:
						if lp, st := decomposePath(info, ul); st == pathOK {
							recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
						}
						if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
							invalidateFieldAliases(ctx, facts, ul, rhsExpr, rhsNonNil, rhsNil)
						}
						if lp, st := decomposePath(info, ul); st == pathOK {
							invalidateSubPaths(ctx, facts, lp, false)
						}
					case *ast.IndexExpr:
						if lp, st := decomposePath(info, ul); st == pathOK {
							recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
						} else if base, bst := decomposePath(info, ul.X); bst == pathOK {
							recordValueStructDivergenceInFacts(ctx.paths, facts, base)
						}
						if base, st := decomposePath(info, ul.X); st == pathOK {
							writtenKey, hasConstKey := constantIndexKey(info, ul.Index)
							invalidateIndexedSiblings(ctx, facts, base, writtenKey, hasConstKey, rhsNonNil, rhsNil)
						}
					case *ast.StarExpr:
						invalidateStarWritePaths(ctx, facts, ul, rhsExpr, rhsNonNil, rhsNil)
					}
				}
				recordBranchNilEvidence(ctx, facts, x)
			case *ast.RangeStmt:
				for _, l := range []ast.Expr{x.Key, x.Value} {
					if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
						if v, ok := info.ObjectOf(id).(*types.Var); ok {
							invalidateMayMutatedVar(ctx, facts, v)
						}
					}
				}
			case *ast.IncDecStmt:
				switch ux := unwrapParens(x.X).(type) {
				case *ast.Ident:
					if ux.Name != "_" {
						if v, ok := info.ObjectOf(ux).(*types.Var); ok {
							invalidateMayMutatedVar(ctx, facts, v)
						}
					}
				case *ast.SelectorExpr:
					if lp, st := decomposePath(info, ux); st == pathOK {
						recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
					}
					if sel, ok := info.Selections[ux]; ok && sel.Kind() == types.FieldVal {
						invalidateFieldAliases(ctx, facts, ux, nil, false, false)
					}
				}
			case *ast.CallExpr:
				if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
					return true
				}
				invalidateMapMutationCall(ctx, facts, x)
				if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, x.Fun); ok {
					addrTargets, _ := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
						return localAddrs[id]
					})
					for _, tp := range addrTargets {
						invalidateMayMutatedPath(ctx, facts, tp)
					}
					cls, held := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, recvPath, localClosures, localAddrs)
					for _, tid := range held {
						invalidateMayMutatedPath(ctx, facts, ctx.paths.get(tid))
					}
					for _, lit := range cls {
						applyClosureWritesToEnclosingFactsVisited(ctx, lit, facts, localClosures, nil)
					}
				} else if sel, isSel := unwrapParens(x.Fun).(*ast.SelectorExpr); isSel {
					if selection, hasSel := info.Selections[sel]; hasSel && selection.Kind() == types.MethodVal {
						if recvBase, st := decomposePath(info, sel.X); st == pathOK {
							cls, held := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, recvBase, localClosures, localAddrs)
							for _, tid := range held {
								invalidateMayMutatedPath(ctx, facts, ctx.paths.get(tid))
							}
							for _, lit := range cls {
								applyClosureWritesToEnclosingFactsVisited(ctx, lit, facts, localClosures, nil)
							}
						}
					}
				}
				fun := unwrapParens(x.Fun)
				if lit, ok := fun.(*ast.FuncLit); ok {
					applyClosureWritesToEnclosingFactsVisited(ctx, lit, facts, localClosures, nil)
				} else if fp, st := decomposePath(info, fun); st == pathOK {
					cls, held := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, fp, localClosures, localAddrs)
					for _, lit := range cls {
						applyClosureWritesToEnclosingFactsVisited(ctx, lit, facts, localClosures, nil)
					}
					for _, tid := range held {
						invalidateMayMutatedPath(ctx, facts, ctx.paths.get(tid))
					}
				}
				if bName, isBuiltin := resolveBuiltinCallName(info, x); isBuiltin {
					if bName == "append" {
						for _, arg := range x.Args[1:] {
							invalidateEscapingExprWithMode(arg, false)
						}
					}
					return true
				}
				if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
					walk(x.Fun)
					walk(x.Args[0])
					if targetVar := matchErrorsAsTarget(info, x); targetVar != nil {
						invalidateMayMutatedVar(ctx, facts, targetVar)
					}
					return false
				}
				for _, arg := range x.Args {
					invalidateEscapingExprWithMode(arg, true)
				}
			case *ast.CompositeLit:
				for _, elt := range x.Elts {
					if kv, ok := elt.(*ast.KeyValueExpr); ok {
						invalidateEscapingExprWithMode(kv.Value, false)
					} else {
						invalidateEscapingExprWithMode(elt, false)
					}
				}
			case *ast.SendStmt:
				invalidateEscapingExprWithMode(x.Value, false)
			}
			return true
		})
	}
	walk(node)
}

func invalidateMayMutatedPath(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	preEq := eqPartitionFromFacts(facts)
	recordValueStructDivergenceInFacts(ctx.paths, facts, target)
	targets := expandStorageWriteTargets(ctx.paths, preEq, target)
	var toReset []pathID
	for id := range facts {
		if pathInvalidatedByWriteTargets(ctx.paths.get(id), targets) {
			toReset = append(toReset, id)
		}
	}
	for _, id := range toReset {
		if facts[id].localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearAllElemsNonNilOnPrefixes(ctx, facts, targets)
	for _, tp := range targets {
		if len(tp.segs) == 0 {
			clearPendingVarLinks(facts, tp.root)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			if pathInvalidatedByWriteTargets(ctx.paths.get(rid), targets) {
				return true
			}
		}
		return false
	})
}

func recordBranchNilEvidence(ctx *fileGuardCtx, facts map[pathID]ptrFacts, assign *ast.AssignStmt) {
	info := ctx.pkg.TypesInfo
	if len(assign.Lhs) == len(assign.Rhs) {
		for i, l := range assign.Lhs {
			r := assign.Rhs[i]
			if gp, st := resolveGuardPath(info, l); st == pathOK {
				if isExplicitNilExpr(info, r) || isMapLookupExpr(info, r) {
					id := ctx.paths.intern(gp)
					pf := facts[id]
					pf.localNilEvidence = true
					facts[id] = pf
				}
			}
		}
		return
	}
	if len(assign.Lhs) >= 2 && len(assign.Rhs) == 1 {
		rhs0 := unwrapParens(assign.Rhs[0])
		if len(assign.Lhs) == 2 && (isMapLookupExpr(info, rhs0) || isTypeAssertExpr(rhs0)) {
			if gp, st := resolveGuardPath(info, assign.Lhs[0]); st == pathOK {
				id := ctx.paths.intern(gp)
				pf := facts[id]
				pf.localNilEvidence = true
				facts[id] = pf
			}
			return
		}
		call, ok := rhs0.(*ast.CallExpr)
		if !ok || !callReturnsTrailingError(info, call, len(assign.Lhs)) {
			return
		}
		if lastID, ok := unwrapParens(assign.Lhs[len(assign.Lhs)-1]).(*ast.Ident); ok && lastID.Name == "_" {
			for _, l := range assign.Lhs[:len(assign.Lhs)-1] {
				if gp, st := resolveGuardPath(info, l); st == pathOK {
					id := ctx.paths.intern(gp)
					pf := facts[id]
					pf.localNilEvidence = true
					facts[id] = pf
				}
			}
		}
	}
}

type closureWriteSummary struct {
	hasExplicitNil bool
	hasUnknown     bool
	hasNonNil      bool
}

func isCapturedVarForLit(v *types.Var, lit *ast.FuncLit) bool {
	if v == nil || lit == nil {
		return false
	}
	return v.Pos() < lit.Pos() || v.Pos() >= lit.End()
}

// applyClosureWritesToEnclosingFacts updates enclosingFacts to reflect writes
// inside lit to variables and paths captured from enclosing scopes (Policy §3 & §4):
//   - literal-nil write (`u = nil`): clears non-nil facts & sets localNilEvidence=true;
//   - non-guaranteed, non-literal-nil write (`req = loadReq()`): clears non-nil
//     facts & downgrades prior zero-value localNilEvidence to unknown;
//   - guaranteed non-nil writes only (`u = &User{}`): preserves non-nil facts
//     and downgrades prior zero-value localNilEvidence to unknown.
func applyClosureWritesToEnclosingFacts(ctx *fileGuardCtx, lit *ast.FuncLit, enclosingFacts map[pathID]ptrFacts) {
	if lit == nil || lit.Body == nil || enclosingFacts == nil {
		return
	}
	var closures map[pathID][]*ast.FuncLit
	for id, pf := range enclosingFacts {
		if len(pf.closureLits) > 0 {
			if closures == nil {
				closures = make(map[pathID][]*ast.FuncLit)
			}
			closures[id] = slices.Clone(pf.closureLits)
		}
	}
	applyClosureWritesToEnclosingFactsVisited(ctx, lit, enclosingFacts, closures, nil)
}

func applyClosureWritesToEnclosingFactsVisited(
	ctx *fileGuardCtx,
	lit *ast.FuncLit,
	enclosingFacts map[pathID]ptrFacts,
	closures map[pathID][]*ast.FuncLit,
	visited map[*ast.FuncLit]bool,
) {
	if lit == nil || lit.Body == nil || enclosingFacts == nil {
		return
	}
	if visited == nil {
		visited = make(map[*ast.FuncLit]bool)
	}
	if visited[lit] {
		return
	}
	visited[lit] = true

	info := ctx.pkg.TypesInfo
	writes := make(map[pathID]closureWriteSummary)

	recordWrite := func(gp guardPath, explicitNil, guaranteedNonNil bool) {
		if !isCapturedVarForLit(gp.root, lit) {
			return
		}
		id := ctx.paths.intern(gp)
		cur := writes[id]
		switch {
		case explicitNil:
			cur.hasExplicitNil = true
		case guaranteedNonNil:
			cur.hasNonNil = true
		default:
			cur.hasUnknown = true
		}
		writes[id] = cur
	}

	ast.Inspect(lit.Body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			invalidateMapMutationCall(ctx, enclosingFacts, x)
			if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, x.Fun); ok {
				addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
					return enclosingFacts[id].addrTargets
				})
				for _, tp := range addrTargets {
					if isCapturedVarForLit(tp.root, lit) {
						downgradePathToUnknown(ctx, enclosingFacts, tp)
					}
				}
				for _, sp := range subPathTargets {
					if isCapturedVarForLit(sp.root, lit) {
						downgradeSubPathNilEvidence(ctx, enclosingFacts, sp)
					}
				}
			}
			if fp, st := decomposePath(info, unwrapParens(x.Fun)); st == pathOK {
				for _, subLit := range closures[ctx.paths.intern(fp)] {
					applyClosureWritesToEnclosingFactsVisited(ctx, subLit, enclosingFacts, closures, visited)
				}
			}
			if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
				if targetVar := matchErrorsAsTarget(info, x); isCapturedVarForLit(targetVar, lit) {
					recordWrite(bareVarPath(targetVar), false, false)
				}
				return false
			}
			for _, arg := range x.Args {
				if ap, st := decomposePath(info, unwrapParens(arg)); st == pathOK {
					for _, subLit := range closures[ctx.paths.intern(ap)] {
						applyClosureWritesToEnclosingFactsVisited(ctx, subLit, enclosingFacts, closures, visited)
					}
				}
			}
		case *ast.AssignStmt:
			for i, l := range x.Lhs {
				var rhsExpr ast.Expr
				if len(x.Lhs) == len(x.Rhs) && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) {
					rhsExpr = x.Rhs[i]
				}
				rhsNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
				rhsNil := rhsExpr != nil && isExplicitNilExpr(info, rhsExpr)
				if gp, st := resolveGuardPath(info, l); st == pathOK && isCapturedVarForLit(gp.root, lit) {
					recordWrite(gp, rhsNil, rhsNonNil)
				}
				switch ul := unwrapParens(l).(type) {
				case *ast.Ident:
					if ul.Name != "_" {
						if v, ok := info.Uses[ul].(*types.Var); ok && isCapturedVarForLit(v, lit) {
							if !isPtrOrMapType(v.Type()) {
								invalidateVarAndDerivedPaths(ctx, enclosingFacts, v)
							}
						}
					}
				case *ast.SelectorExpr:
					if lp, st := decomposePath(info, ul); st == pathOK && isCapturedVarForLit(lp.root, lit) {
						recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, lp)
					}
					if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
						invalidateFieldAliases(ctx, enclosingFacts, ul, rhsExpr, rhsNonNil, rhsNil)
					}
				case *ast.IndexExpr:
					if lp, st := decomposePath(info, ul); st == pathOK && isCapturedVarForLit(lp.root, lit) {
						recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, lp)
					} else if base, bst := decomposePath(info, ul.X); bst == pathOK && isCapturedVarForLit(base.root, lit) {
						recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, base)
					}
					if base, st := decomposePath(info, ul.X); st == pathOK && isCapturedVarForLit(base.root, lit) {
						writtenKey, hasConstKey := constantIndexKey(info, ul.Index)
						invalidateIndexedSiblings(ctx, enclosingFacts, base, writtenKey, hasConstKey, rhsNonNil, rhsNil)
					}
				case *ast.StarExpr:
					invalidateStarWritePaths(ctx, enclosingFacts, ul, rhsExpr, rhsNonNil, rhsNil)
				}
			}
		case *ast.IncDecStmt:
			if id, ok := unwrapParens(x.X).(*ast.Ident); ok && id.Name != "_" {
				if v, ok := info.Uses[id].(*types.Var); ok && isCapturedVarForLit(v, lit) {
					invalidateVarAndDerivedPaths(ctx, enclosingFacts, v)
				}
			} else if sel, ok := unwrapParens(x.X).(*ast.SelectorExpr); ok {
				if lp, st := decomposePath(info, sel); st == pathOK && isCapturedVarForLit(lp.root, lit) {
					recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, lp)
				}
				if selection, ok := info.Selections[sel]; ok && selection.Kind() == types.FieldVal {
					invalidateFieldAliases(ctx, enclosingFacts, sel, nil, false, false)
				}
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.Uses[id].(*types.Var); ok && isCapturedVarForLit(v, lit) {
						if isPtrOrMapType(v.Type()) {
							recordWrite(bareVarPath(v), false, false)
						} else {
							invalidateVarAndDerivedPaths(ctx, enclosingFacts, v)
						}
					}
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if gp, st := decomposePath(info, x.X); st == pathOK && isCapturedVarForLit(gp.root, lit) {
					downgradePathToUnknown(ctx, enclosingFacts, gp)
				}
			}
		case *ast.SelectorExpr:
			if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, x); ok {
				addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
					return enclosingFacts[id].addrTargets
				})
				for _, tp := range addrTargets {
					if isCapturedVarForLit(tp.root, lit) {
						downgradePathToUnknown(ctx, enclosingFacts, tp)
					}
				}
				for _, sp := range subPathTargets {
					if isCapturedVarForLit(sp.root, lit) {
						downgradeSubPathNilEvidence(ctx, enclosingFacts, sp)
					}
				}
			}
		}
		return true
	})

	for id, w := range writes {
		gp := ctx.paths.get(id)
		switch {
		case w.hasExplicitNil:
			if len(gp.segs) == 0 {
				invalidateVarAndDerivedPaths(ctx, enclosingFacts, gp.root)
			} else {
				invalidateSubPaths(ctx, enclosingFacts, gp, false)
			}
			resetFact(enclosingFacts, id, ptrFacts{localNilEvidence: true})
		case w.hasUnknown:
			if len(gp.segs) == 0 {
				invalidateVarAndDerivedPaths(ctx, enclosingFacts, gp.root)
			} else {
				invalidateSubPaths(ctx, enclosingFacts, gp, true)
			}
		case w.hasNonNil:
			invalidateSubPaths(ctx, enclosingFacts, gp, false)
			unlinkEqAlias(enclosingFacts, id)
			clearBoolLinksMatching(enclosingFacts, func(link *boolGuardLink) bool {
				for _, rid := range link.referencedPaths {
					rp := ctx.paths.get(rid)
					if rp.hasPrefix(gp) || rp.usesIndexKeyPrefix(gp) {
						return true
					}
				}
				return len(gp.segs) == 0 && slices.Contains(link.referencedVars, gp.root)
			})
			pf := enclosingFacts[id]
			changed := false
			if hasPendingLinks(pf) {
				pf.fromErrVar = nil
				pf.fromAsTypeOk = nil
				pf.fromCommaOk = nil
				pf.boolLink = nil
				changed = true
			}
			if pf.allElemsNonNil {
				pf.allElemsNonNil = false
				changed = true
			}
			if !isProvenNonNil(pf) && (pf.localNilEvidence || pf.knownNil) {
				pf.localNilEvidence = false
				pf.knownNil = false
				changed = true
			}
			if changed {
				if pf.isEmpty() {
					delete(enclosingFacts, id)
				} else {
					enclosingFacts[id] = pf
				}
			}
		}
	}
}

func invalidateStrictSubPathsForVar(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	if v == nil {
		return
	}
	bare := bareVarPath(v)
	var toDelete []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			toDelete = append(toDelete, id)
		}
	}
	for _, id := range toDelete {
		deleteFact(facts, id)
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			rp := ctx.paths.get(rid)
			if rp.hasStrictPrefix(bare) || rp.usesIndexKeyPrefix(bare) {
				return true
			}
		}
		return false
	})
}

type callSiteKind uint8

const (
	callSiteNormal callSiteKind = iota
	callSiteDefer
	callSiteGo
)

// applySyncIIFEFacts evaluates a direct synchronous IIFE (`func(params){...}(args)`)
// against a clone of the current facts using CFG statement flow (keeping the
// active must-equal partition intact upon entry and seeding call-site parameters
// under [R-COPY]) and adopts the joined exit state back into facts for
// enclosing/captured paths (Policy [R-CLOSURE]).
func applySyncIIFEFacts(ctx *fileGuardCtx, lit *ast.FuncLit, args []ast.Expr, facts map[pathID]ptrFacts) {
	if lit == nil || lit.Body == nil || facts == nil || ctx.activeSyncIIFEs[lit] {
		return
	}
	ctx.activeSyncIIFEs[lit] = true
	defer delete(ctx.activeSyncIIFEs, lit)

	iifeFacts := maps.Clone(facts)
	seedDirectFuncLitParamFacts(ctx, lit, args, facts, iifeFacts, true)
	seedNamedResultNilEvidence(ctx, lit.Type, iifeFacts)

	savedScope := ctx.funcScope
	savedLoops := ctx.activeLoops
	savedBreaks := ctx.breakStack
	savedConts := ctx.continueStack
	savedFrames := ctx.enclosingFrames
	savedPrune := ctx.pruneGuard
	savedFactsOnly := ctx.factsOnly
	savedReturns := ctx.returnExitFacts
	savedDefers := ctx.iifeDeferCalls
	savedRecoverDefer := ctx.iifeHasRecoverDefer
	savedExplicitRecover := ctx.iifeHasExplicitRecover

	var returnExits []map[pathID]ptrFacts
	var deferCalls []*ast.CallExpr

	iifeScope := collectFuncScopeInfo(ctx.pkg.TypesInfo, ctx.file, lit, lit.Type, lit.Body, savedScope)
	ctx.funcScope = iifeScope
	ctx.activeLoops = make(map[ast.Node]bool)
	ctx.breakStack = nil
	ctx.continueStack = nil
	ctx.enclosingFrames = nil
	ctx.pruneGuard = nil
	ctx.factsOnly = true
	ctx.returnExitFacts = &returnExits
	ctx.iifeDeferCalls = &deferCalls
	ctx.iifeHasRecoverDefer = false
	ctx.iifeHasExplicitRecover = false

	fallthroughFacts, exited := scanStmtListGuards(ctx, lit.Body.List, iifeFacts)

	ctx.funcScope = savedScope
	ctx.activeLoops = savedLoops
	ctx.breakStack = savedBreaks
	ctx.continueStack = savedConts
	ctx.enclosingFrames = savedFrames
	ctx.pruneGuard = savedPrune
	ctx.factsOnly = savedFactsOnly
	ctx.returnExitFacts = savedReturns
	ctx.iifeDeferCalls = savedDefers
	ctx.iifeHasRecoverDefer = savedRecoverDefer
	ctx.iifeHasExplicitRecover = savedExplicitRecover

	exits := returnExits
	if !exited {
		exits = append(exits, fallthroughFacts)
	}
	if len(exits) == 0 {
		return
	}
	joined := exits[0]
	for _, next := range exits[1:] {
		joined = joinFacts(ctx.paths, joined, next)
	}
	for i := len(deferCalls) - 1; i >= 0; i-- {
		call := deferCalls[i]
		applyClosureCallsInExpr(ctx, joined, call, callSiteGo)
		invalidateAddrTakenVars(ctx, joined, call, addrEscapeNone)
		invalidateMapMutationCall(ctx, joined, call)
	}

	keepCapturedVar := func(v *types.Var) bool {
		return v != nil && isCapturedVarForLit(v, lit)
	}
	keepCapturedPath := func(id pathID) bool {
		gp := ctx.paths.get(id)
		return gp.root != nil && isCapturedVarForLit(gp.root, lit)
	}

	clear(facts)
	for id, pf := range joined {
		gp := ctx.paths.get(id)
		if gp.root != nil && isCapturedVarForLit(gp.root, lit) {
			if pf.boolLink != nil {
				pf.boolLink = filterBoolGuardLink(ctx.paths, pf.boolLink, keepCapturedPath, keepCapturedVar)
			}
			if len(pf.eqAliases) > 0 {
				var kept []pathID
				for _, peer := range pf.eqAliases {
					if peerGP := ctx.paths.get(peer); peerGP.root != nil && isCapturedVarForLit(peerGP.root, lit) {
						kept = append(kept, peer)
					}
				}
				pf.eqAliases = kept
				pf.eqDiverged = filterPeerDiverged(pf.eqDiverged, kept)
			} else {
				pf.eqDiverged = nil
			}
			if !pf.isEmpty() {
				facts[id] = pf
			}
		}
	}
}

// applyClosureCallsInExpr applies direct synchronous IIFE joined exit states
// (callSiteNormal) and coarse closure write summaries for stored closures,
// `go` closures (callSiteGo), and closures passed as call arguments.
func applyClosureCallsInExpr(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr, kind callSiteKind) {
	if expr == nil || facts == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	var topCall *ast.CallExpr
	if kind != callSiteNormal {
		topCall, _ = unwrapParens(expr).(*ast.CallExpr)
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if kind == callSiteDefer && x == topCall {
				if _, isLit := unwrapParens(x.Fun).(*ast.FuncLit); !isLit {
					applyClosureCallsInExpr(ctx, facts, x.Fun, callSiteNormal)
				}
				for _, arg := range x.Args {
					applyClosureCallsInExpr(ctx, facts, arg, callSiteNormal)
				}
				return false
			}
			applyClosureCallsInExpr(ctx, facts, x.Fun, callSiteNormal)
			for _, arg := range x.Args {
				applyClosureCallsInExpr(ctx, facts, arg, callSiteNormal)
			}
			fun := unwrapParens(x.Fun)
			if lit, ok := fun.(*ast.FuncLit); ok {
				if kind == callSiteGo && x == topCall {
					applyClosureWritesToEnclosingFacts(ctx, lit, facts)
				} else {
					applySyncIIFEFacts(ctx, lit, x.Args, facts)
				}
			} else if fp, st := decomposePath(info, fun); st == pathOK {
				for _, lit := range slices.Clone(facts[ctx.paths.intern(fp)].closureLits) {
					applyClosureWritesToEnclosingFacts(ctx, lit, facts)
				}
			}
			for _, arg := range x.Args {
				applyEscapingClosureExpr(ctx, facts, arg)
			}
			return false
		}
		return true
	})
}

func applyEscapingClosureExpr(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	if expr == nil || facts == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			applyClosureWritesToEnclosingFacts(ctx, x, facts)
			return false
		case *ast.SelectorExpr:
			if sp, st := decomposePath(info, x); st == pathOK {
				for _, lit := range slices.Clone(facts[ctx.paths.intern(sp)].closureLits) {
					applyClosureWritesToEnclosingFacts(ctx, lit, facts)
				}
			}
		case *ast.Ident:
			if v, ok := info.ObjectOf(x).(*types.Var); ok {
				for _, lit := range slices.Clone(facts[ctx.paths.bareVar(v)].closureLits) {
					applyClosureWritesToEnclosingFacts(ctx, lit, facts)
				}
			}
		}
		return true
	})
}

// invalidateDeferSubExprs evaluates only nested calls and escaping sub-expressions
// inside a defer statement's Fun and Args (which execute immediately at the defer
// statement), without firing the deferred call itself.
func invalidateDeferSubExprs(ctx *fileGuardCtx, facts map[pathID]ptrFacts, call *ast.CallExpr) {
	if call == nil {
		return
	}
	applyClosureCallsInExpr(ctx, facts, call, callSiteDefer)
	if _, isLit := unwrapParens(call.Fun).(*ast.FuncLit); !isLit {
		invalidateAddrTakenVars(ctx, facts, call.Fun, addrEscapeNone)
	}
	for _, arg := range call.Args {
		invalidateAddrTakenVars(ctx, facts, arg, addrEscapeNone)
	}
}

// pointerReceiverMethodPath resolves a pointer-receiver MethodVal selector
// (`x.M` where M's receiver is `*R`), walking promoted fields via
// Selection.Index(). It returns:
//   - recvPath: the canonical path of the receiver (e.g., `q`, `cfg`, `s.Inner`)
//   - implicitAddr: true iff the resolved receiver value is non-pointer and
//     addressable (Go implicitly takes `&recvPath`, as in `cfg.Reset()`).
//   - ok: true iff expr is a pointer-receiver MethodVal on a stable path.
func pointerReceiverMethodPath(info *types.Info, expr ast.Expr) (guardPath, bool, bool) {
	sel, ok := unwrapParens(expr).(*ast.SelectorExpr)
	if !ok {
		return guardPath{}, false, false
	}
	selection, ok := info.Selections[sel]
	if !ok || selection.Kind() != types.MethodVal {
		return guardPath{}, false, false
	}
	fn, ok := selection.Obj().(*types.Func)
	if !ok {
		return guardPath{}, false, false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil || !isPointerType(sig.Recv().Type()) {
		return guardPath{}, false, false
	}
	base, status := decomposePath(info, sel.X)
	if status != pathOK {
		return guardPath{}, false, false
	}
	curPath := base
	curType := selection.Recv()
	indices := selection.Index()
	for _, idx := range indices[:len(indices)-1] {
		if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
			curType = ptr.Elem()
		}
		st, isStruct := curType.Underlying().(*types.Struct)
		if !isStruct || idx < 0 || idx >= st.NumFields() {
			return guardPath{}, false, false
		}
		fld := st.Field(idx)
		curPath = curPath.appendField(fld)
		curType = fld.Type()
	}
	if isPointerType(curType) {
		return curPath, false, true
	}
	if !isPointerType(selection.Recv()) {
		if tv, hasTV := info.Types[sel.X]; hasTV && !tv.Addressable() {
			return guardPath{}, false, false
		}
	}
	return curPath, true, true
}

// exprImplicitlyTakesAddr reports whether expr is a pointer-receiver method
// selector (`x.M` or `x.M()`) that implicitly takes the address of an
// addressable non-pointer value path (for example `(&cfg).Load()` or
// `reset := m.Reset`), returning that path.
func exprImplicitlyTakesAddr(info *types.Info, expr ast.Expr) (guardPath, bool) {
	gp, implicitAddr, ok := pointerReceiverMethodPath(info, expr)
	if !ok || !implicitAddr {
		return guardPath{}, false
	}
	return gp, true
}

// resolveMethodRecvTargets expands a pointer-receiver method's canonical
// receiver path through any recorded address aliases (e.g., `q := &cfg; q.Reset()`
// or promoted `q.InnerReset()`). It returns:
//   - addrTargets: storage paths whose address is passed to the method (must-facts
//     and nil-evidence on these paths and their sub-paths are downgraded to unknown).
//   - subPathTargets: pointer receiver paths whose strict sub-paths (`s.*`) have
//     local nil-evidence downgraded per Policy [R-DOWNGRADE] item 3.
func resolveMethodRecvTargets(
	paths *pathTable,
	recvPath guardPath,
	implicitAddr bool,
	lookupAddrs func(pathID) []pathID,
) (addrTargets []guardPath, subPathTargets []guardPath) {
	addAddr := func(gp guardPath) {
		if gp.root != nil && !containsGuardPath(addrTargets, gp) {
			addrTargets = append(addrTargets, gp)
		}
	}
	addSub := func(gp guardPath) {
		if gp.root != nil && !containsGuardPath(subPathTargets, gp) {
			subPathTargets = append(subPathTargets, gp)
		}
	}
	var resolvedRecvs []guardPath
	addResolved := func(gp guardPath) {
		if gp.root != nil && !containsGuardPath(resolvedRecvs, gp) {
			resolvedRecvs = append(resolvedRecvs, gp)
		}
	}
	addResolved(recvPath)

	if lookupAddrs != nil {
		prefixes := recvPath.prefixPaths()
		for _, pref := range prefixes {
			tids := lookupAddrs(paths.intern(pref))
			if len(tids) == 0 {
				continue
			}
			tailStart := len(pref.segs)
			if tailStart == len(recvPath.segs) {
				for _, tid := range tids {
					addAddr(paths.get(tid))
				}
				continue
			}
			for _, tid := range tids {
				baseTarget := paths.get(tid)
				rebased, ok := baseTarget.appendSuffix(recvPath, tailStart)
				if !ok {
					if implicitAddr {
						addAddr(baseTarget)
					} else {
						addSub(baseTarget)
					}
					continue
				}
				addResolved(rebased)
			}
		}
		if !implicitAddr {
			for _, rr := range slices.Clone(resolvedRecvs) {
				for _, tid := range lookupAddrs(paths.intern(rr)) {
					addAddr(paths.get(tid))
				}
			}
		}
	}

	for _, rr := range resolvedRecvs {
		if implicitAddr {
			addAddr(rr)
		} else {
			addSub(rr)
		}
	}
	return addrTargets, subPathTargets
}

func internGuardPaths(paths *pathTable, gps []guardPath) []pathID {
	if len(gps) == 0 {
		return nil
	}
	out := make([]pathID, 0, len(gps))
	for _, gp := range gps {
		if id := paths.intern(gp); id != 0 && !slices.Contains(out, id) {
			out = append(out, id)
		}
	}
	return out
}

// isErrorsAsTargetAddr reports whether arg is the exempted `&target` second
// argument of a stdlib `errors.As(err, &target)` call (Policy §3).
func isErrorsAsTargetAddr(info *types.Info, call *ast.CallExpr, arg ast.Expr) bool {
	if call == nil || len(call.Args) != 2 || arg == nil {
		return false
	}
	if unwrapParens(arg) != unwrapParens(call.Args[1]) {
		return false
	}
	return matchErrorsAsTarget(info, call) != nil
}

type addrEscapeKind uint8

const (
	addrEscapeNone    addrEscapeKind = iota // expression evaluation without escape (`q := &u`)
	addrEscapeStorage                       // storing `&u` into struct/composite/channel/slice/map (`h.Ptr = &u`, `Holder{Ptr: &u}`, `ch <- &u`)
	addrEscapeCall                          // passing `&u` or an address-holder into an opaque call (`mutate(&u)`, `use(h)`, `sink(Holder{Ptr: &u})`)
)

// invalidateAddrTakenVars applies address-taken invalidation and nil-evidence
// downgrade according to mode (docs/policy.md §3 & §4):
//   - Direct opaque calls (`addrEscapeCall`) downgrade `&x` and address-holders
//     to unknown (killing proven non-nil facts);
//   - Escape-by-storage (`addrEscapeStorage`) clears only knownNil and
//     localNilEvidence ([R-DOWNGRADE] item 5) while retaining proven non-nil
//     facts optimistically;
//   - Non-escaping evaluations (`addrEscapeNone`, e.g., `q := &u`) preserve
//     facts on `u` while descending into nested calls and composite literals.
//
// Exempts `&target` in `errors.As(err, &target)`.
func invalidateAddrTakenVars(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr, mode addrEscapeKind) {
	invalidateAddrTakenVarsWithSkip(ctx, facts, expr, mode, nil)
}

func invalidateAddrTakenVarsWithSkip(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	expr ast.Expr,
	mode addrEscapeKind,
	skipErrorsAs map[*ast.CallExpr]bool,
) {
	if expr == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	applyEscape := func(tp guardPath) {
		switch mode {
		case addrEscapeCall:
			downgradePathToUnknown(ctx, facts, tp)
		case addrEscapeStorage:
			downgradePathNilEvidenceOnly(ctx, facts, tp)
		}
	}
	applyEscapeUnderPath := func(sp guardPath) {
		if mode == addrEscapeNone {
			return
		}
		_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, sp)
		for _, tid := range heldAddrs {
			applyEscape(ctx.paths.get(tid))
		}
		for _, rid := range heldRecvs {
			downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
		}
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.FuncLit:
		return
	case *ast.CallExpr:
		if isUnsafeCompileTimeCall(info, e) {
			return
		}
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() {
			for _, arg := range e.Args {
				invalidateAddrTakenVarsWithSkip(ctx, facts, arg, mode, skipErrorsAs)
			}
			return
		}
		if bName, isBuiltin := resolveBuiltinCallName(info, e); isBuiltin {
			switch bName {
			case "append":
				for i, arg := range e.Args {
					if i == 0 {
						invalidateAddrTakenVarsWithSkip(ctx, facts, arg, addrEscapeNone, skipErrorsAs)
					} else {
						invalidateAddrTakenVarsWithSkip(ctx, facts, arg, addrEscapeStorage, skipErrorsAs)
					}
				}
			default:
				for _, arg := range e.Args {
					invalidateAddrTakenVarsWithSkip(ctx, facts, arg, addrEscapeNone, skipErrorsAs)
				}
			}
			return
		}
		if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, e.Fun); ok {
			addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
				return facts[id].addrTargets
			})
			_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, recvPath)
			for _, tp := range addrTargets {
				downgradePathToUnknown(ctx, facts, tp)
			}
			for _, tid := range heldAddrs {
				downgradePathToUnknown(ctx, facts, ctx.paths.get(tid))
			}
			for _, sp := range subPathTargets {
				downgradeSubPathNilEvidence(ctx, facts, sp)
			}
			for _, rid := range heldRecvs {
				downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
			}
		} else if sel, isSel := unwrapParens(e.Fun).(*ast.SelectorExpr); isSel {
			if selection, hasSel := info.Selections[sel]; hasSel && selection.Kind() == types.MethodVal {
				if recvBase, st := decomposePath(info, sel.X); st == pathOK {
					_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, recvBase)
					for _, tid := range heldAddrs {
						downgradePathToUnknown(ctx, facts, ctx.paths.get(tid))
					}
					for _, rid := range heldRecvs {
						downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
					}
				}
			}
		} else if fp, st := decomposePath(info, unwrapParens(e.Fun)); st == pathOK {
			_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, fp)
			for _, tid := range heldAddrs {
				downgradePathToUnknown(ctx, facts, ctx.paths.get(tid))
			}
			for _, rid := range heldRecvs {
				downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
			}
		}
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Fun, addrEscapeNone, skipErrorsAs)
		for _, arg := range e.Args {
			if isErrorsAsTargetAddr(info, e, arg) {
				if !skipErrorsAs[e] {
					if targetVar := matchErrorsAsTarget(info, e); targetVar != nil {
						unlinkEqAlias(facts, ctx.paths.bareVar(targetVar))
						clearPendingVarLinks(facts, targetVar)
						invalidateStrictSubPathsForVar(ctx, facts, targetVar)
					}
				}
				continue
			}
			invalidateAddrTakenVarsWithSkip(ctx, facts, arg, addrEscapeCall, skipErrorsAs)
			if gp, st := resolveGuardPath(info, arg); st == pathOK && !gp.isMap {
				downgradeSubPathNilEvidence(ctx, facts, gp)
			} else if sp, st := decomposePath(info, unwrapSliceExpr(arg)); st == pathOK && isSliceType(sp.typ) {
				downgradeSliceCopyOrAppend(ctx, facts, sp)
			}
		}
	case *ast.CompositeLit:
		eltMode := addrEscapeStorage
		if mode == addrEscapeCall {
			eltMode = addrEscapeCall
		}
		for _, elt := range e.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				invalidateAddrTakenVarsWithSkip(ctx, facts, kv.Key, addrEscapeNone, skipErrorsAs)
				invalidateAddrTakenVarsWithSkip(ctx, facts, kv.Value, eltMode, skipErrorsAs)
				if gp, st := resolveGuardPath(info, kv.Value); st == pathOK && !gp.isMap {
					downgradeSubPathNilEvidence(ctx, facts, gp)
				}
			} else {
				invalidateAddrTakenVarsWithSkip(ctx, facts, elt, eltMode, skipErrorsAs)
				if gp, st := resolveGuardPath(info, elt); st == pathOK && !gp.isMap {
					downgradeSubPathNilEvidence(ctx, facts, gp)
				}
			}
		}
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if gp, st := decomposePath(info, e.X); st == pathOK {
				if mode != addrEscapeNone {
					_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, gp)
					applyEscape(gp)
					for _, tid := range heldAddrs {
						applyEscape(ctx.paths.get(tid))
					}
					for _, rid := range heldRecvs {
						downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
					}
				}
				if idx, isIdx := unwrapParens(e.X).(*ast.IndexExpr); isIdx {
					invalidateAddrTakenVarsWithSkip(ctx, facts, idx.Index, addrEscapeNone, skipErrorsAs)
				}
				return
			}
			// Recurse into non-path operands such as &reqHolder{ptr: &req}.
			subMode := addrEscapeNone
			if mode == addrEscapeCall {
				subMode = addrEscapeCall
			}
			invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, subMode, skipErrorsAs)
			return
		}
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
	case *ast.Ident:
		if mode != addrEscapeNone {
			if v, ok := info.ObjectOf(e).(*types.Var); ok {
				applyEscapeUnderPath(bareVarPath(v))
			}
		}
	case *ast.BinaryExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Y, addrEscapeNone, skipErrorsAs)
	case *ast.SelectorExpr:
		if mode != addrEscapeNone {
			if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, e); ok {
				addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
					return facts[id].addrTargets
				})
				for _, tp := range addrTargets {
					applyEscape(tp)
				}
				for _, sp := range subPathTargets {
					downgradeSubPathNilEvidence(ctx, facts, sp)
				}
			}
			if sp, st := decomposePath(info, e); st == pathOK {
				applyEscapeUnderPath(sp)
			}
		}
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
	case *ast.IndexExpr:
		if mode != addrEscapeNone {
			if sp, st := decomposePath(info, e); st == pathOK {
				applyEscapeUnderPath(sp)
			}
		}
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Index, addrEscapeNone, skipErrorsAs)
	case *ast.IndexListExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
		for _, idx := range e.Indices {
			invalidateAddrTakenVarsWithSkip(ctx, facts, idx, addrEscapeNone, skipErrorsAs)
		}
	case *ast.SliceExpr:
		if mode != addrEscapeNone {
			if sp, st := decomposePath(info, e.X); st == pathOK {
				applyEscapeUnderPath(sp)
			}
		}
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Low, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.High, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Max, addrEscapeNone, skipErrorsAs)
	case *ast.StarExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
	case *ast.TypeAssertExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
	case *ast.KeyValueExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Key, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Value, mode, skipErrorsAs)
	}
}

// downgradePathNilEvidenceOnly clears only knownNil and localNilEvidence (and
// slice elemsZeroNilEvidence) on target and its strict sub-paths, preserving
// proven non-nil facts and copy-alias equalities optimistically ([R-DOWNGRADE] item 5).
func downgradePathNilEvidenceOnly(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	preEq := eqPartitionFromFacts(facts)
	targets := expandStorageWriteTargets(ctx.paths, preEq, target)
	for id, pf := range facts {
		if !pf.localNilEvidence && !pf.knownNil && !pf.elemsZeroNilEvidence && !pf.zeroElemOverwritten {
			continue
		}
		if !pathInvalidatedByWriteTargets(ctx.paths.get(id), targets) {
			continue
		}
		pf.localNilEvidence = false
		pf.knownNil = false
		pf.elemsZeroNilEvidence = false
		pf.zeroElemOverwritten = false
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
}

func downgradePathToUnknown(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	preEq := eqPartitionFromFacts(facts)
	recordValueStructDivergenceInFacts(ctx.paths, facts, target)
	targets := expandStorageWriteTargets(ctx.paths, preEq, target)
	var toDelete []pathID
	for id := range facts {
		if pathInvalidatedByWriteTargets(ctx.paths.get(id), targets) {
			toDelete = append(toDelete, id)
		}
	}
	for _, id := range toDelete {
		deleteFact(facts, id)
	}
	clearAllElemsNonNilOnPrefixes(ctx, facts, targets)
	for _, tp := range targets {
		if len(tp.segs) == 0 {
			clearPendingVarLinks(facts, tp.root)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			if pathInvalidatedByWriteTargets(ctx.paths.get(rid), targets) {
				return true
			}
		}
		return false
	})
}

func downgradeSubPathNilEvidence(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	targets := []guardPath{target}
	for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(target)) {
		if mp := ctx.paths.get(mid); mp.root != nil && !containsGuardPath(targets, mp) {
			targets = append(targets, mp)
		}
	}
	for id, pf := range facts {
		if !pf.localNilEvidence && !pf.knownNil {
			continue
		}
		gp := ctx.paths.get(id)
		matched := false
		for _, t := range targets {
			if gp.hasStrictPrefix(t) {
				matched = true
				break
			}
		}
		if !matched {
			continue
		}
		pf.localNilEvidence = false
		pf.knownNil = false
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
}

func markPathDereferenced(ctx *fileGuardCtx, facts map[pathID]ptrFacts, gp guardPath, pos token.Pos) {
	if gp.root == nil || gp.depth > maxTrackedPathDepth {
		return
	}
	if ctx.isPosNoLintSuppressed(pos) {
		return
	}
	id := ctx.paths.intern(gp)
	for _, aliasID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
		pf := facts[aliasID]
		pf.dereferenced = true
		pf.knownNil = false
		facts[aliasID] = pf
	}
}

type chainDerefStep struct {
	path      guardPath
	pos       token.Pos
	panicking bool
}

// collectDerefChain decomposes a postfix/deref chain (SelectorExpr, StarExpr,
// IndexExpr, SliceExpr, ParenExpr) into:
//   - baseExpr: the innermost non-chain expression (e.g., a CallExpr or Ident);
//   - sideExprs: side expressions along the chain (Index, Low/High/Max) left-to-right;
//   - steps: dereference and method-call steps strictly ordered innermost-first.
func collectDerefChain(
	info *types.Info,
	expr ast.Expr,
	isCalled bool,
) (baseExpr ast.Expr, sideExprs []ast.Expr, steps []chainDerefStep) {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.SelectorExpr:
		baseExpr, sideExprs, steps = collectDerefChain(info, e.X, false)
		for _, ev := range selectorDerefs(info, e, isCalled) {
			steps = append(steps, chainDerefStep{
				path:      ev.path,
				pos:       e.Pos(),
				panicking: ev.panicking,
			})
		}
		return baseExpr, sideExprs, steps
	case *ast.StarExpr:
		baseExpr, sideExprs, steps = collectDerefChain(info, e.X, false)
		if gp, st := resolveGuardPath(info, e.X); st == pathOK && !gp.isMap {
			steps = append(steps, chainDerefStep{
				path:      gp,
				pos:       e.Pos(),
				panicking: true,
			})
		}
		return baseExpr, sideExprs, steps
	case *ast.IndexExpr:
		baseExpr, sideExprs, steps = collectDerefChain(info, e.X, false)
		if e.Index != nil {
			sideExprs = append(sideExprs, e.Index)
		}
		if gp, st := resolveGuardPath(info, e.X); st == pathOK && isArrayPointer(gp.typ) {
			steps = append(steps, chainDerefStep{
				path:      gp,
				pos:       e.Pos(),
				panicking: true,
			})
		}
		return baseExpr, sideExprs, steps
	case *ast.SliceExpr:
		baseExpr, sideExprs, steps = collectDerefChain(info, e.X, false)
		for _, bound := range []ast.Expr{e.Low, e.High, e.Max} {
			if bound != nil {
				sideExprs = append(sideExprs, bound)
			}
		}
		if gp, st := resolveGuardPath(info, e.X); st == pathOK && isArrayPointer(gp.typ) {
			steps = append(steps, chainDerefStep{
				path:      gp,
				pos:       e.Pos(),
				panicking: true,
			})
		}
		return baseExpr, sideExprs, steps
	default:
		return expr, nil, nil
	}
}

// recordUnconditionalDerefs marks pointer paths unconditionally dereferenced by
// a panicking operation in expr, processing each selector/deref chain strictly
// innermost-first per Policy §5 chain deduplication:
//   - Already-safe outer prefixes advance to the next segment;
//   - On the FIRST unproven pointer in a chain, mark ONLY that pointer as
//     dereferenced (if panicking and not nolint-suppressed) and stop — deeper
//     segments in the same chain are masked by §5 chain deduplication.
//   - Direct pointer-receiver method calls and method values do NOT set
//     dereferenced=true (Gate 4: no non-nil propagation), while value-receiver
//     methods and promoted outer pointer hops DO.
func recordUnconditionalDerefs(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	recordUnconditionalDerefsInner(ctx, facts, expr, false)
}

func recordUnconditionalDerefsInner(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr, isCalled bool) {
	if expr == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	switch e := unwrapParens(expr).(type) {
	case *ast.FuncLit:
		return
	case *ast.SelectorExpr, *ast.StarExpr, *ast.IndexExpr, *ast.SliceExpr:
		baseExpr, sideExprs, steps := collectDerefChain(info, e, isCalled)
		if baseExpr != nil {
			switch baseExpr.(type) {
			case *ast.Ident, *ast.BasicLit:
				// Leaf base expression cannot contain nested derefs.
			default:
				recordUnconditionalDerefsInner(ctx, facts, baseExpr, false)
			}
		}
		for _, side := range sideExprs {
			recordUnconditionalDerefsInner(ctx, facts, side, false)
		}
		for _, step := range steps {
			if isPathGuaranteedSafe(ctx, step.path, facts) {
				continue
			}
			if step.panicking {
				markPathDereferenced(ctx, facts, step.path, step.pos)
			}
			break
		}
	case *ast.CallExpr:
		if isUnsafeCompileTimeCall(info, e) || isNonPanickingLenCapCall(info, e) {
			return
		}
		recordUnconditionalDerefsInner(ctx, facts, e.Fun, true)
		for _, arg := range e.Args {
			recordUnconditionalDerefsInner(ctx, facts, arg, false)
		}
	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			recordUnconditionalDerefsInner(ctx, facts, e.X, false)
			return
		}
		recordUnconditionalDerefsInner(ctx, facts, e.X, false)
		recordUnconditionalDerefsInner(ctx, facts, e.Y, false)
	case *ast.UnaryExpr:
		recordUnconditionalDerefsInner(ctx, facts, e.X, false)
	case *ast.CompositeLit:
		for _, elt := range e.Elts {
			recordUnconditionalDerefsInner(ctx, facts, elt, false)
		}
	case *ast.KeyValueExpr:
		recordUnconditionalDerefsInner(ctx, facts, e.Key, false)
		recordUnconditionalDerefsInner(ctx, facts, e.Value, false)
	case *ast.TypeAssertExpr:
		recordUnconditionalDerefsInner(ctx, facts, e.X, false)
	case *ast.IndexListExpr:
		recordUnconditionalDerefsInner(ctx, facts, e.X, false)
	case *ast.Ellipsis:
		recordUnconditionalDerefsInner(ctx, facts, e.Elt, false)
	}
}

func applyCondTrueFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, cond ast.Expr) {
	whenTrue, _ := evalCondFacts(ctx, facts, cond)
	replaceFacts(facts, whenTrue)
}

func applyCondFalseFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, cond ast.Expr) {
	_, whenFalse := evalCondFacts(ctx, facts, cond)
	replaceFacts(facts, whenFalse)
}

func replaceFacts(dst, src map[pathID]ptrFacts) {
	clear(dst)
	maps.Copy(dst, src)
}

type condBranchState struct {
	facts     map[pathID]ptrFacts
	eqPairs   [][2]guardPath
	uneqPairs [][2]guardPath
}

func (s condBranchState) clone() condBranchState {
	return condBranchState{
		facts:     maps.Clone(s.facts),
		eqPairs:   slices.Clone(s.eqPairs),
		uneqPairs: slices.Clone(s.uneqPairs),
	}
}

func condPairEqual(a, b [2]guardPath) bool {
	return (a[0].equal(b[0]) && a[1].equal(b[1])) || (a[0].equal(b[1]) && a[1].equal(b[0]))
}

func appendUniqueCondPairs(base, extra [][2]guardPath) [][2]guardPath {
	for _, p := range extra {
		found := false
		for _, existing := range base {
			if condPairEqual(existing, p) {
				found = true
				break
			}
		}
		if !found {
			base = append(base, p)
		}
	}
	return base
}

func intersectCondPairs(a, b [][2]guardPath) [][2]guardPath {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	var out [][2]guardPath
	for _, pa := range a {
		for _, pb := range b {
			if condPairEqual(pa, pb) {
				out = appendUniqueCondPairs(out, [][2]guardPath{pa})
				break
			}
		}
	}
	return out
}

func joinCondBranchStates(paths *pathTable, a, b condBranchState) condBranchState {
	return condBranchState{
		facts:     joinFacts(paths, a.facts, b.facts),
		eqPairs:   intersectCondPairs(a.eqPairs, b.eqPairs),
		uneqPairs: intersectCondPairs(a.uneqPairs, b.uneqPairs),
	}
}

func filterCondPairsForVar(pairs [][2]guardPath, targetVar *types.Var) [][2]guardPath {
	if len(pairs) == 0 || targetVar == nil {
		return pairs
	}
	var out [][2]guardPath
	for _, p := range pairs {
		if p[0].root == targetVar || p[0].usesIndexVar(targetVar) ||
			p[1].root == targetVar || p[1].usesIndexVar(targetVar) {
			continue
		}
		out = append(out, p)
	}
	return out
}

func condLeafHasPotentialCall(info *types.Info, expr ast.Expr, branchErrorsAs map[*ast.CallExpr]bool) bool {
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if branchErrorsAs[call] {
			return true
		}
		if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
			return true
		}
		if id, ok := unwrapParens(call.Fun).(*ast.Ident); ok {
			if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin {
				switch b.Name() {
				case "len", "cap", "complex", "real", "imag", "min", "max":
					return true
				}
			}
		}
		found = true
		return false
	})
	return found
}

// evalCondFacts evaluates cond in Go's left-to-right short-circuit order,
// applying leaf side effects (dereferences, sync IIFEs/closures, escaping
// address-taken arguments, container mutations) before each leaf's branch
// refinements, and returns the resulting (whenTrue, whenFalse) fact maps.
func evalCondFacts(ctx *fileGuardCtx, in map[pathID]ptrFacts, cond ast.Expr) (whenTrue, whenFalse map[pathID]ptrFacts) {
	if cond == nil {
		return maps.Clone(in), maps.Clone(in)
	}
	tState, fState := evalCondBranch(ctx, condBranchState{facts: maps.Clone(in)}, cond)
	return tState.facts, fState.facts
}

func evalCondBranch(ctx *fileGuardCtx, in condBranchState, cond ast.Expr) (whenTrue, whenFalse condBranchState) {
	info := ctx.pkg.TypesInfo
	return evalShortCircuitCond(
		info,
		in,
		cond,
		true,
		false,
		func(s condBranchState) condBranchState { return s.clone() },
		func(a, b condBranchState) condBranchState {
			return joinCondBranchStates(ctx.paths, a, b)
		},
		func(cur condBranchState, expr ast.Expr, _, _ bool) (condBranchState, condBranchState) {
			// Atomic sub-expression: apply side effects FIRST, then branch refinements.
			base := cur.clone()
			recordUnconditionalDerefs(ctx, base.facts, expr)
			applyClosureCallsInExpr(ctx, base.facts, expr, callSiteNormal)
			branchErrorsAs := collectBranchControlledErrorsAsCalls(info, expr)
			invalidateAddrTakenVarsWithSkip(ctx, base.facts, expr, addrEscapeNone, branchErrorsAs)
			invalidateMapMutationCall(ctx, base.facts, expr)
			invalidateAppendAndCopyCallsInExpr(ctx, base.facts, expr)
			if (len(base.eqPairs) > 0 || len(base.uneqPairs) > 0) && condLeafHasPotentialCall(info, expr, branchErrorsAs) {
				base.eqPairs = nil
				base.uneqPairs = nil
			}

			tState := base.clone()
			applyAtomicCondFacts(ctx, &tState, expr, true)
			fState := base.clone()
			applyAtomicCondFacts(ctx, &fState, expr, false)
			return tState, fState
		},
	)
}

func knownNonNilFromFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts) func(guardPath) bool {
	return func(gp guardPath) bool {
		if gp.root == nil {
			return false
		}
		if gp.depth == 0 && len(gp.segs) == 0 && ctx.pkgNonNilVars[gp.root] != "" {
			return true
		}
		id := ctx.paths.intern(gp)
		if isProvenNonNil(facts[id]) {
			return true
		}
		for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
			if isProvenNonNil(facts[mid]) {
				return true
			}
			mp := ctx.paths.get(mid)
			if mp.depth == 0 && len(mp.segs) == 0 && mp.root != nil && ctx.pkgNonNilVars[mp.root] != "" {
				return true
			}
		}
		return false
	}
}

func knownNilFromFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts) func(guardPath) bool {
	if len(facts) == 0 {
		return nil
	}
	return func(gp guardPath) bool {
		if gp.root == nil {
			return false
		}
		id := ctx.paths.intern(gp)
		if facts[id].knownNil {
			return true
		}
		for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
			if facts[mid].knownNil {
				return true
			}
		}
		return false
	}
}

// applyPureCondFacts applies branch refinements for cond without re-evaluating
// expression side effects (used for tagged switch cases where tag was evaluated
// once at the switch header).
func applyPureCondFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, cond ast.Expr, condTrue bool) {
	st := condBranchState{facts: facts}
	applyAtomicCondFacts(ctx, &st, cond, condTrue)
}

func applyAtomicCondFacts(ctx *fileGuardCtx, st *condBranchState, cond ast.Expr, condTrue bool) {
	facts := st.facts
	info := ctx.pkg.TypesInfo
	boolLinks := factsBoolNilLinks(ctx.paths, facts)
	knownNonNil := knownNonNilFromFacts(ctx, facts)
	knownNil := knownNilFromFacts(ctx, facts)
	eqL := eqLookupFromFacts(facts)
	for _, gp := range collectCondImpliedPathsWithKnown(info, cond, condTrue, true, ctx.paths, boolLinks, knownNonNil, knownNil, eqL) {
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(gp)) {
			pf := facts[memberID]
			pf.nilGuarded = true
			pf.knownNil = false
			pf.localNilEvidence = false
			facts[memberID] = pf
		}
	}
	for _, gp := range collectCondImpliedPathsWithKnown(info, cond, condTrue, false, ctx.paths, boolLinks, nil, knownNil, eqL) {
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(gp)) {
			pf := facts[memberID]
			facts[memberID] = ptrFacts{
				boolLink:         pf.boolLink,
				knownNil:         true,
				localNilEvidence: true,
				originExported:   pf.originExported,
				accumulatedDepth: pf.accumulatedDepth,
				closureLits:      pf.closureLits,
				addrTargets:      pf.addrTargets,
				methodRecvPaths:  pf.methodRecvPaths,
				eqAliases:        pf.eqAliases,
				eqDiverged:       pf.eqDiverged,
			}
		}
	}
	for _, ptrVar := range collectCondMayMatchErrorsAsTargets(info, cond, condTrue, boolLinks) {
		unlinkEqAlias(facts, ctx.paths.bareVar(ptrVar))
		invalidateStrictSubPathsForVar(ctx, facts, ptrVar)
		st.eqPairs = filterCondPairsForVar(st.eqPairs, ptrVar)
		st.uneqPairs = filterCondPairsForVar(st.uneqPairs, ptrVar)
	}
	for _, ptrVar := range collectCondMayMatchErrorsAsTargets(info, cond, condTrue, nil) {
		clearPendingVarLinks(facts, ptrVar)
	}
	for _, ptrVar := range collectCondImpliedErrorsAsTargets(info, cond, condTrue, boolLinks) {
		id := ctx.paths.bareVar(ptrVar)
		pf := facts[id]
		pf.errorsAsGuarded = true
		pf.knownNil = false
		pf.localNilEvidence = false
		facts[id] = pf
	}
	impliedErrNil := collectCondImpliedErrNilVars(info, cond, condTrue, boolLinks)
	var errGuardedIDs []pathID
	var asTypeGuardedIDs []pathID
	for id, pf := range facts {
		changed := false
		if pf.fromErrVar != nil && slices.Contains(impliedErrNil, pf.fromErrVar) {
			pf.errGuarded = true
			pf.fromErrVar = nil
			pf.knownNil = false
			pf.localNilEvidence = false
			changed = true
			errGuardedIDs = append(errGuardedIDs, id)
		}
		if pf.fromAsTypeOk != nil && condImpliesBoolVar(info, cond, pf.fromAsTypeOk, condTrue) {
			pf.errorsAsGuarded = true
			pf.fromAsTypeOk = nil
			pf.knownNil = false
			pf.localNilEvidence = false
			changed = true
			asTypeGuardedIDs = append(asTypeGuardedIDs, id)
		}
		if pf.fromCommaOk != nil && condImpliesBoolVar(info, cond, pf.fromCommaOk, condTrue) {
			pf.fromCommaOk = nil
			pf.knownNil = false
			pf.localNilEvidence = false
			changed = true
		}
		if changed {
			if pf.isEmpty() {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
	for _, id := range errGuardedIDs {
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
			if memberID == id {
				continue
			}
			ppf := facts[memberID]
			ppf.errGuarded = true
			ppf.knownNil = false
			ppf.localNilEvidence = false
			facts[memberID] = ppf
		}
	}
	for _, id := range asTypeGuardedIDs {
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
			if memberID == id {
				continue
			}
			ppf := facts[memberID]
			ppf.errorsAsGuarded = true
			ppf.knownNil = false
			ppf.localNilEvidence = false
			facts[memberID] = ppf
		}
	}
	if pairs := collectCondEqualPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		st.eqPairs = appendUniqueCondPairs(st.eqPairs, pairs)
	}
	if pairs := collectCondUnequalPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		st.uneqPairs = appendUniqueCondPairs(st.uneqPairs, pairs)
	}
	propagateCondPairs(ctx, st)
}

func propagateCondPairs(ctx *fileGuardCtx, st *condBranchState) {
	if len(st.eqPairs) == 0 && len(st.uneqPairs) == 0 {
		return
	}
	facts := st.facts
	knownNonNil := knownNonNilFromFacts(ctx, facts)
	markNonNil := func(gp guardPath) bool {
		changed := false
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(gp)) {
			pf := facts[memberID]
			if !isProvenNonNil(pf) {
				pf.nilGuarded = true
				pf.knownNil = false
				pf.localNilEvidence = false
				facts[memberID] = pf
				changed = true
			}
		}
		return changed
	}
	markKnownNil := func(gp guardPath) bool {
		changed := false
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(gp)) {
			pf := facts[memberID]
			if !pf.knownNil && !isProvenNonNil(pf) {
				facts[memberID] = ptrFacts{
					boolLink:         pf.boolLink,
					knownNil:         true,
					localNilEvidence: true,
					originExported:   pf.originExported,
					accumulatedDepth: pf.accumulatedDepth,
					closureLits:      pf.closureLits,
					addrTargets:      pf.addrTargets,
					methodRecvPaths:  pf.methodRecvPaths,
					eqAliases:        pf.eqAliases,
					eqDiverged:       pf.eqDiverged,
				}
				changed = true
			}
		}
		return changed
	}
	changed := true
	for changed {
		changed = false
		knownNil := knownNilFromFacts(ctx, facts)
		for _, pair := range st.uneqPairs {
			if knownNil != nil && knownNil(pair[0]) && !knownNonNil(pair[1]) {
				if markNonNil(pair[1]) {
					changed = true
				}
			}
			if knownNil != nil && knownNil(pair[1]) && !knownNonNil(pair[0]) {
				if markNonNil(pair[0]) {
					changed = true
				}
			}
		}
		for _, pair := range st.eqPairs {
			aNonNil := knownNonNil(pair[0])
			bNonNil := knownNonNil(pair[1])
			if aNonNil && !bNonNil {
				if markNonNil(pair[1]) {
					changed = true
				}
			} else if bNonNil && !aNonNil {
				if markNonNil(pair[0]) {
					changed = true
				}
			} else if knownNil != nil {
				aNil := knownNil(pair[0])
				bNil := knownNil(pair[1])
				if aNil && !bNil {
					if markKnownNil(pair[1]) {
						changed = true
					}
				} else if bNil && !aNil {
					if markKnownNil(pair[0]) {
						changed = true
					}
				}
			}
		}
	}
}

func collectCondImpliedPaths(
	info *types.Info,
	expr ast.Expr,
	condTrue, wantNonNil bool,
	paths *pathTable,
	boolLinks map[*types.Var]*boolGuardLink,
) []guardPath {
	return collectCondImpliedPathsWithKnown(info, expr, condTrue, wantNonNil, paths, boolLinks, nil, nil, eqLookup{})
}

func collectCondImpliedPathsWithKnown(
	info *types.Info,
	expr ast.Expr,
	condTrue, wantNonNil bool,
	paths *pathTable,
	boolLinks map[*types.Var]*boolGuardLink,
	knownNonNil func(guardPath) bool,
	knownNil func(guardPath) bool,
	eqL eqLookup,
) []guardPath {
	expr = unwrapParens(expr)
	isKnownBy := func(gp guardPath, local []guardPath, pred func(guardPath) bool) bool {
		if containsGuardPath(local, gp) {
			return true
		}
		if pred != nil && pred(gp) {
			return true
		}
		if paths != nil && eqL.peers != nil {
			for _, mid := range expandEqPathsWithPrefixesByLookup(paths, eqL, paths.intern(gp)) {
				mp := paths.get(mid)
				if mp.root == nil {
					continue
				}
				if containsGuardPath(local, mp) || (pred != nil && pred(mp)) {
					return true
				}
			}
		}
		return false
	}
	isKnown := func(gp guardPath, local []guardPath) bool {
		return isKnownBy(gp, local, knownNonNil)
	}
	isKnownNil := func(gp guardPath, local []guardPath) bool {
		return isKnownBy(gp, local, knownNil)
	}

	switch e := expr.(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 || paths == nil {
			return nil
		}
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok {
			return nil
		}
		link := boolLinks[v]
		if link.isEmpty() {
			return nil
		}
		bf := link.branch(condTrue)
		ids := bf.knownNil
		if wantNonNil {
			ids = bf.nonNil
		}
		if len(ids) == 0 {
			return nil
		}
		out := make([]guardPath, 0, len(ids))
		for _, id := range ids {
			if gp := paths.get(id); gp.root != nil {
				out = append(out, gp)
			}
		}
		return out
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondImpliedPathsWithKnown(info, e.X, !condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondImpliedPathsWithKnown(info, e.X, condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			right := collectCondImpliedPathsWithKnown(info, e.Y, condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			out := appendUniquePaths(left, right)
			if wantNonNil {
				// Unequal-edge known-nil transfer (Policy §4 / F1-01):
				// e.g., `q == nil && p != q` or `!(q != nil || p == q)`.
				if unequalPairs := collectCondUnequalPointerPairs(info, e, condTrue); len(unequalPairs) > 0 {
					localNil := collectCondImpliedPathsWithKnown(info, e, condTrue, false, paths, boolLinks, nil, knownNil, eqL)
					for _, pair := range unequalPairs {
						if isKnownNil(pair[0], localNil) && !containsGuardPath(out, pair[1]) {
							out = append(out, pair[1])
						}
						if isKnownNil(pair[1], localNil) && !containsGuardPath(out, pair[0]) {
							out = append(out, pair[0])
						}
					}
				}
				if pairs := collectCondEqualPointerPairs(info, e, condTrue); len(pairs) > 0 {
					changed := true
					for changed {
						changed = false
						for _, pair := range pairs {
							aKnown := isKnown(pair[0], out)
							bKnown := isKnown(pair[1], out)
							if aKnown && !containsGuardPath(out, pair[1]) {
								out = append(out, pair[1])
								changed = true
							} else if bKnown && !containsGuardPath(out, pair[0]) {
								out = append(out, pair[0])
								changed = true
							}
						}
					}
				}
			} else if pairs := collectCondEqualPointerPairs(info, e, condTrue); len(pairs) > 0 {
				changed := true
				for changed {
					changed = false
					for _, pair := range pairs {
						aKnown := isKnownNil(pair[0], out)
						bKnown := isKnownNil(pair[1], out)
						if aKnown && !containsGuardPath(out, pair[1]) {
							out = append(out, pair[1])
							changed = true
						} else if bKnown && !containsGuardPath(out, pair[0]) {
							out = append(out, pair[0])
							changed = true
						}
					}
				}
			}
			return out
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			left := collectCondImpliedPathsWithKnown(info, e.X, condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			if len(left) == 0 {
				return nil
			}
			right := collectCondImpliedPathsWithKnown(info, e.Y, condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			if len(right) == 0 {
				return nil
			}
			var out []guardPath
			for _, lp := range left {
				if containsGuardPath(right, lp) && !containsGuardPath(out, lp) {
					out = append(out, lp)
				}
			}
			return out
		}
		switch e.Op {
		case token.EQL, token.NEQ:
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondImpliedPathsWithKnown(info, other, wantTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			}
			var out []guardPath
			wantOp := token.EQL
			if condTrue == wantNonNil {
				wantOp = token.NEQ
			}
			if gp, ok := matchPathNilComparison(info, e, wantOp); ok {
				out = append(out, gp)
			}
			if wantNonNil {
				// Policy [R-JOIN] / F2-23: `m[key] != nil` (or false edge of
				// `m[key] == nil`) proves map base `m != nil` for ANY key expr.
				if (condTrue && e.Op == token.NEQ) || (!condTrue && e.Op == token.EQL) {
					for _, mp := range matchMapElemNotNilBases(info, e) {
						if !containsGuardPath(out, mp) {
							out = append(out, mp)
						}
					}
				}
				// Policy [R-JOIN] / F2-23: non-zero `len(m)` proves `m != nil`.
				if mp, provesOnTrue, ok := matchNonZeroMapLenComparison(info, e); ok && condTrue == provesOnTrue {
					if !containsGuardPath(out, mp) {
						out = append(out, mp)
					}
				}
				// Equal-edge `p == q` (whenTrue of `==`, whenFalse of `!=`):
				// transfer non-nil from either proven side to the other.
				if (condTrue && e.Op == token.EQL) || (!condTrue && e.Op == token.NEQ) {
					if gp, ok := matchPointerEqualGuaranteedNonNil(info, e); ok && !containsGuardPath(out, gp) {
						out = append(out, gp)
					}
					if lp, rp, ok := matchPointerEqualPair(info, e); ok {
						if isKnown(lp, out) && !containsGuardPath(out, rp) {
							out = append(out, rp)
						}
						if isKnown(rp, out) && !containsGuardPath(out, lp) {
							out = append(out, lp)
						}
					}
				}
				// Unequal-edge `p != q` (whenTrue of `!=`, whenFalse of `==`):
				// if either operand is known-nil, the other is proven non-nil (F1-01).
				if (condTrue && e.Op == token.NEQ) || (!condTrue && e.Op == token.EQL) {
					if lp, rp, ok := matchPointerEqualPair(info, e); ok {
						if isKnownNil(lp, nil) && !containsGuardPath(out, rp) {
							out = append(out, rp)
						}
						if isKnownNil(rp, nil) && !containsGuardPath(out, lp) {
							out = append(out, lp)
						}
					}
				}
			} else if (condTrue && e.Op == token.EQL) || (!condTrue && e.Op == token.NEQ) {
				if lp, rp, ok := matchPointerEqualPair(info, e); ok {
					if isKnownNil(lp, out) && !containsGuardPath(out, rp) {
						out = append(out, rp)
					}
					if isKnownNil(rp, out) && !containsGuardPath(out, lp) {
						out = append(out, lp)
					}
				}
			}
			return out
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			if wantNonNil {
				if mp, provesOnTrue, ok := matchNonZeroMapLenComparison(info, e); ok && condTrue == provesOnTrue {
					return []guardPath{mp}
				}
			}
		}
	}
	return nil
}

// matchMapElemNotNilBases extracts every tracked map base path (depth <= 3)
// proven non-nil by `m[key] != nil` (or the false edge of `m[key] == nil`),
// supporting arbitrary/non-stable key expressions and nested map lookups.
func matchMapElemNotNilBases(info *types.Info, bin *ast.BinaryExpr) []guardPath {
	if bin == nil || (bin.Op != token.EQL && bin.Op != token.NEQ) {
		return nil
	}
	other := otherSideOfExplicitNil(info, bin)
	if other == nil {
		return nil
	}
	idx, ok := unwrapParens(other).(*ast.IndexExpr)
	if !ok {
		return nil
	}
	var out []guardPath
	for {
		if mp, st := resolveGuardPath(info, idx.X); st == pathOK && mp.isMap {
			if !containsGuardPath(out, mp) {
				out = append(out, mp)
			}
		}
		inner, isInner := unwrapParens(idx.X).(*ast.IndexExpr)
		if !isInner || !isMapType(info.TypeOf(inner.X)) {
			break
		}
		idx = inner
	}
	return out
}

func matchBuiltinMapLen(info *types.Info, expr ast.Expr) (guardPath, bool) {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return guardPath{}, false
	}
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok {
		return guardPath{}, false
	}
	b, ok := info.ObjectOf(id).(*types.Builtin)
	if !ok || b.Name() != "len" {
		return guardPath{}, false
	}
	mp, st := resolveGuardPath(info, call.Args[0])
	if st != pathOK || !mp.isMap {
		return guardPath{}, false
	}
	return mp, true
}

func intConstValue(info *types.Info, expr ast.Expr) (constant.Value, bool) {
	if info == nil || expr == nil {
		return nil, false
	}
	tv, ok := info.Types[unwrapParens(expr)]
	if !ok || tv.Value == nil || tv.Value.Kind() != constant.Int {
		return nil, false
	}
	return tv.Value, true
}

func flipOrderOp(op token.Token) token.Token {
	switch op {
	case token.LSS:
		return token.GTR
	case token.LEQ:
		return token.GEQ
	case token.GTR:
		return token.LSS
	case token.GEQ:
		return token.LEQ
	default:
		return op
	}
}

// matchNonZeroMapLenComparison detects integer comparisons on unshadowed
// builtin `len(m)` (in either operand order) that prove `len(m) > 0` (and hence
// `m != nil`, strictly one-sided) on either the true edge (`provesOnTrue=true`)
// or the false edge (`provesOnTrue=false`).
func matchNonZeroMapLenComparison(info *types.Info, bin *ast.BinaryExpr) (mp guardPath, provesOnTrue, ok bool) {
	if bin == nil {
		return guardPath{}, false, false
	}
	var c constant.Value
	normOp := bin.Op
	if m, isLen := matchBuiltinMapLen(info, bin.X); isLen {
		cv, isConst := intConstValue(info, bin.Y)
		if !isConst {
			return guardPath{}, false, false
		}
		mp, c = m, cv
	} else if m, isLen := matchBuiltinMapLen(info, bin.Y); isLen {
		cv, isConst := intConstValue(info, bin.X)
		if !isConst {
			return guardPath{}, false, false
		}
		mp, c = m, cv
		normOp = flipOrderOp(bin.Op)
	} else {
		return guardPath{}, false, false
	}

	sign := constant.Sign(c)
	switch normOp {
	case token.EQL:
		if sign > 0 {
			return mp, true, true
		}
		if sign == 0 {
			return mp, false, true
		}
	case token.NEQ:
		if sign == 0 {
			return mp, true, true
		}
		if sign > 0 {
			return mp, false, true
		}
	case token.GTR:
		if sign >= 0 {
			return mp, true, true
		}
	case token.GEQ:
		if sign > 0 {
			return mp, true, true
		}
	case token.LEQ:
		if sign >= 0 {
			return mp, false, true
		}
	case token.LSS:
		if sign > 0 {
			return mp, false, true
		}
	}
	return guardPath{}, false, false
}

func matchPointerEqualPair(info *types.Info, bin *ast.BinaryExpr) (lhs, rhs guardPath, ok bool) {
	if bin == nil || (bin.Op != token.EQL && bin.Op != token.NEQ) {
		return guardPath{}, guardPath{}, false
	}
	if isExplicitNilExpr(info, bin.X) || isExplicitNilExpr(info, bin.Y) {
		return guardPath{}, guardPath{}, false
	}
	lp, lSt := resolveGuardPath(info, bin.X)
	if lSt != pathOK || lp.isMap {
		return guardPath{}, guardPath{}, false
	}
	rp, rSt := resolveGuardPath(info, bin.Y)
	if rSt != pathOK || rp.isMap {
		return guardPath{}, guardPath{}, false
	}
	if lp.equal(rp) {
		return guardPath{}, guardPath{}, false
	}
	return lp, rp, true
}

func matchPointerEqualGuaranteedNonNil(info *types.Info, bin *ast.BinaryExpr) (guardPath, bool) {
	if bin == nil || (bin.Op != token.EQL && bin.Op != token.NEQ) {
		return guardPath{}, false
	}
	if isExplicitNilExpr(info, bin.X) || isExplicitNilExpr(info, bin.Y) {
		return guardPath{}, false
	}
	if lp, lSt := resolveGuardPath(info, bin.X); lSt == pathOK && !lp.isMap && guaranteedNonNilOrigin(info, bin.Y) != "" {
		return lp, true
	}
	if rp, rSt := resolveGuardPath(info, bin.Y); rSt == pathOK && !rp.isMap && guaranteedNonNilOrigin(info, bin.X) != "" {
		return rp, true
	}
	return guardPath{}, false
}

func collectCondEqualPointerPairs(info *types.Info, expr ast.Expr, condTrue bool) [][2]guardPath {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondEqualPointerPairs(info, e.X, !condTrue)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondEqualPointerPairs(info, e.X, condTrue)
			right := collectCondEqualPointerPairs(info, e.Y, condTrue)
			return append(left, right...)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondEqualPointerPairs(info, other, wantTrue)
			}
			if (condTrue && e.Op == token.EQL) || (!condTrue && e.Op == token.NEQ) {
				if lp, rp, ok := matchPointerEqualPair(info, e); ok {
					return [][2]guardPath{{lp, rp}}
				}
			}
		}
	}
	return nil
}

func collectCondUnequalPointerPairs(info *types.Info, expr ast.Expr, condTrue bool) [][2]guardPath {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondUnequalPointerPairs(info, e.X, !condTrue)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondUnequalPointerPairs(info, e.X, condTrue)
			right := collectCondUnequalPointerPairs(info, e.Y, condTrue)
			return append(left, right...)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondUnequalPointerPairs(info, other, wantTrue)
			}
			if (condTrue && e.Op == token.NEQ) || (!condTrue && e.Op == token.EQL) {
				if lp, rp, ok := matchPointerEqualPair(info, e); ok {
					return [][2]guardPath{{lp, rp}}
				}
			}
		}
	}
	return nil
}

func collectCondImpliedErrNilVars(
	info *types.Info,
	expr ast.Expr,
	condTrue bool,
	boolLinks map[*types.Var]*boolGuardLink,
) []*types.Var {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 {
			return nil
		}
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok {
			return nil
		}
		if link := boolLinks[v]; !link.isEmpty() {
			return slices.Clone(link.branch(condTrue).errNil)
		}
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondImpliedErrNilVars(info, e.X, !condTrue, boolLinks)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondImpliedErrNilVars(info, e.X, condTrue, boolLinks)
			right := collectCondImpliedErrNilVars(info, e.Y, condTrue, boolLinks)
			return appendUniqueVars(left, right)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			left := collectCondImpliedErrNilVars(info, e.X, condTrue, boolLinks)
			if len(left) == 0 {
				return nil
			}
			right := collectCondImpliedErrNilVars(info, e.Y, condTrue, boolLinks)
			return intersectVars(left, right)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondImpliedErrNilVars(info, other, wantTrue, boolLinks)
			}
			wantOp := token.NEQ
			if condTrue {
				wantOp = token.EQL
			}
			if e.Op == wantOp {
				if errVar := matchErrVarNilComparison(info, e); errVar != nil {
					return []*types.Var{errVar}
				}
			}
		}
	}
	return nil
}

func matchErrVarNilComparison(info *types.Info, bin *ast.BinaryExpr) *types.Var {
	if bin == nil {
		return nil
	}
	var other ast.Expr
	switch {
	case isNilExpr(info, bin.Y):
		other = unwrapParens(bin.X)
	case isNilExpr(info, bin.X):
		other = unwrapParens(bin.Y)
	default:
		return nil
	}
	id, ok := other.(*ast.Ident)
	if !ok || id.Name == "_" {
		return nil
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || !isErrorType(v.Type()) {
		return nil
	}
	return v
}

func collectCondImpliedErrorsAsTargets(
	info *types.Info,
	expr ast.Expr,
	condTrue bool,
	boolLinks map[*types.Var]*boolGuardLink,
) []*types.Var {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 {
			return nil
		}
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok {
			return nil
		}
		if link := boolLinks[v]; !link.isEmpty() {
			return slices.Clone(link.branch(condTrue).errorsAs)
		}
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondImpliedErrorsAsTargets(info, e.X, !condTrue, boolLinks)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondImpliedErrorsAsTargets(info, e.X, condTrue, boolLinks)
			right := collectCondImpliedErrorsAsTargets(info, e.Y, condTrue, boolLinks)
			return appendUniqueVars(left, right)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			left := collectCondImpliedErrorsAsTargets(info, e.X, condTrue, boolLinks)
			if len(left) == 0 {
				return nil
			}
			right := collectCondImpliedErrorsAsTargets(info, e.Y, condTrue, boolLinks)
			return intersectVars(left, right)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondImpliedErrorsAsTargets(info, other, wantTrue, boolLinks)
			}
		}
	case *ast.CallExpr:
		if condTrue {
			if target := matchErrorsAsTarget(info, e); target != nil {
				return []*types.Var{target}
			}
		}
	}
	return nil
}

// collectBranchControlledErrorsAsCalls returns errors.As(err, &t) calls inside
// a branch condition whose true/false result controls branch entry, so strict
// sub-path invalidation (`t.*`) is applied per branch rather than unconditionally.
func collectBranchControlledErrorsAsCalls(info *types.Info, expr ast.Expr) map[*ast.CallExpr]bool {
	var out map[*ast.CallExpr]bool
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch x := unwrapParens(e).(type) {
		case *ast.CallExpr:
			if matchErrorsAsTarget(info, x) != nil {
				if out == nil {
					out = make(map[*ast.CallExpr]bool)
				}
				out[x] = true
			}
		case *ast.UnaryExpr:
			if x.Op == token.NOT {
				walk(x.X)
			}
		case *ast.BinaryExpr:
			switch x.Op {
			case token.LAND, token.LOR:
				walk(x.X)
				walk(x.Y)
			case token.EQL, token.NEQ:
				if _, ok := boolConstValue(info, x.Y); ok {
					walk(x.X)
				} else if _, ok := boolConstValue(info, x.X); ok {
					walk(x.Y)
				}
			}
		}
	}
	walk(expr)
	return out
}

// collectCondMayMatchErrorsAsTargets returns every errors.As(err, &t) target
// (direct or via boolLinks) that may have returned true when expr evaluates to
// condTrue, respecting Go's left-to-right short-circuit evaluation for && and ||.
func collectCondMayMatchErrorsAsTargets(
	info *types.Info,
	expr ast.Expr,
	condTrue bool,
	boolLinks map[*types.Var]*boolGuardLink,
) []*types.Var {
	if expr == nil {
		return nil
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 {
			return nil
		}
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok {
			return nil
		}
		if link := boolLinks[v]; !link.isEmpty() {
			return slices.Clone(link.branch(condTrue).errorsAs)
		}
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondMayMatchErrorsAsTargets(info, e.X, !condTrue, boolLinks)
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND:
			if condTrue {
				return appendUniqueVars(
					collectCondMayMatchErrorsAsTargets(info, e.X, true, boolLinks),
					collectCondMayMatchErrorsAsTargets(info, e.Y, true, boolLinks),
				)
			}
			// On false: X could have been false OR (X true and Y false).
			out := appendUniqueVars(
				collectCondMayMatchErrorsAsTargets(info, e.X, true, boolLinks),
				collectCondMayMatchErrorsAsTargets(info, e.X, false, boolLinks),
			)
			return appendUniqueVars(out, collectCondMayMatchErrorsAsTargets(info, e.Y, false, boolLinks))
		case token.LOR:
			if condTrue {
				// On true: X could have been true OR (X false and Y true).
				out := appendUniqueVars(
					collectCondMayMatchErrorsAsTargets(info, e.X, true, boolLinks),
					collectCondMayMatchErrorsAsTargets(info, e.X, false, boolLinks),
				)
				return appendUniqueVars(out, collectCondMayMatchErrorsAsTargets(info, e.Y, true, boolLinks))
			}
			return appendUniqueVars(
				collectCondMayMatchErrorsAsTargets(info, e.X, false, boolLinks),
				collectCondMayMatchErrorsAsTargets(info, e.Y, false, boolLinks),
			)
		case token.EQL, token.NEQ:
			if val, ok := boolConstValue(info, e.Y); ok {
				want := condTrue == (e.Op == token.EQL)
				return collectCondMayMatchErrorsAsTargets(info, e.X, want == val, boolLinks)
			}
			if val, ok := boolConstValue(info, e.X); ok {
				want := condTrue == (e.Op == token.EQL)
				return collectCondMayMatchErrorsAsTargets(info, e.Y, want == val, boolLinks)
			}
		}
	case *ast.CallExpr:
		if condTrue {
			if target := matchErrorsAsTarget(info, e); target != nil {
				return []*types.Var{target}
			}
		}
	}
	return nil
}

func appendUniqueVars(base, extra []*types.Var) []*types.Var {
	for _, v := range extra {
		if !slices.Contains(base, v) {
			base = append(base, v)
		}
	}
	return base
}

func matchErrorsAsTarget(info *types.Info, call *ast.CallExpr) *types.Var {
	if call == nil || len(call.Args) != 2 {
		return nil
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "errors" || fn.Name() != "As" {
		return nil
	}
	u, ok := unwrapParens(call.Args[1]).(*ast.UnaryExpr)
	if !ok || u.Op != token.AND {
		return nil
	}
	ptrVar, ok := isPointerVar(info, unwrapParens(u.X))
	if !ok {
		return nil
	}
	return ptrVar
}

func isErrorsAsTypeCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	fn := calledFunc(info, call.Fun)
	return fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "errors" && fn.Name() == "AsType"
}

func condImpliesBoolVar(info *types.Info, expr ast.Expr, target *types.Var, condTrue bool) bool {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		return condTrue && info.ObjectOf(e) == target
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return condImpliesBoolVar(info, e.X, target, !condTrue)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			return condImpliesBoolVar(info, e.X, target, condTrue) ||
				condImpliesBoolVar(info, e.Y, target, condTrue)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			return condImpliesBoolVar(info, e.X, target, condTrue) &&
				condImpliesBoolVar(info, e.Y, target, condTrue)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return condImpliesBoolVar(info, other, target, wantTrue)
			}
		}
	}
	return false
}

// boolConstValue evaluates strictly predeclared boolean literal expressions
// (`true`, `false`, parens, `!`, and literal-only `&&`/`||`/`==`/`!=` of those),
// intentionally refusing named boolean constants such as `const debug = false`
// per Policy §4.
func boolConstValue(info *types.Info, expr ast.Expr) (bool, bool) {
	if info == nil || expr == nil {
		return false, false
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.Ident:
		if e.Name != "true" && e.Name != "false" {
			return false, false
		}
		c, ok := info.Uses[e].(*types.Const)
		if !ok || c.Pkg() != nil || c.Val() == nil || c.Val().Kind() != constant.Bool {
			return false, false
		}
		return constant.BoolVal(c.Val()), true
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			v, ok := boolConstValue(info, e.X)
			if !ok {
				return false, false
			}
			return !v, true
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND:
			lv, lok := boolConstValue(info, e.X)
			rv, rok := boolConstValue(info, e.Y)
			if lok && rok {
				return lv && rv, true
			}
		case token.LOR:
			lv, lok := boolConstValue(info, e.X)
			rv, rok := boolConstValue(info, e.Y)
			if lok && rok {
				return lv || rv, true
			}
		case token.EQL:
			lv, lok := boolConstValue(info, e.X)
			rv, rok := boolConstValue(info, e.Y)
			if lok && rok {
				return lv == rv, true
			}
		case token.NEQ:
			lv, lok := boolConstValue(info, e.X)
			rv, rok := boolConstValue(info, e.Y)
			if lok && rok {
				return lv != rv, true
			}
		}
	}
	return false, false
}

// condImpliesPathNilState reports whether expr evaluating to condTrue
// guarantees target path is non-nil (wantNonNil=true) or nil (wantNonNil=false).
func condImpliesPathNilState(info *types.Info, expr ast.Expr, target guardPath, condTrue, wantNonNil bool) bool {
	implied := collectCondImpliedPathsWithKnown(info, expr, condTrue, wantNonNil, nil, nil, nil, nil, eqLookup{})
	return containsGuardPath(implied, target)
}

func matchBoolConstComparison(info *types.Info, bin *ast.BinaryExpr) (other ast.Expr, val bool, ok bool) {
	if v, isConst := boolConstValue(info, bin.Y); isConst {
		return bin.X, v, true
	}
	if v, isConst := boolConstValue(info, bin.X); isConst {
		return bin.Y, v, true
	}
	return nil, false, false
}

func isBoolVar(info *types.Info, expr ast.Expr) (*types.Var, bool) {
	id, ok := unwrapParens(expr).(*ast.Ident)
	if !ok || id.Name == "_" {
		return nil, false
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || v.Type() == nil {
		return nil, false
	}
	basic, ok := v.Type().Underlying().(*types.Basic)
	return v, ok && basic.Info()&types.IsBoolean != 0
}

func propagateEqualPairsInBranchFacts(
	paths *pathTable,
	pairs [][2]guardPath,
	bf *boolBranchFacts,
	depthOK func(guardPath) bool,
	knownNonNil func(guardPath) bool,
) {
	if paths == nil || len(pairs) == 0 {
		return
	}
	hasPath := func(gp guardPath) bool {
		if slices.Contains(bf.nonNil, paths.intern(gp)) {
			return true
		}
		return knownNonNil != nil && knownNonNil(gp)
	}
	changed := true
	for changed {
		changed = false
		for _, pair := range pairs {
			aKnown := hasPath(pair[0])
			bKnown := hasPath(pair[1])
			if aKnown && (depthOK == nil || depthOK(pair[1])) {
				id := paths.intern(pair[1])
				if !slices.Contains(bf.nonNil, id) {
					bf.nonNil = append(bf.nonNil, id)
					changed = true
				}
			}
			if bKnown && (depthOK == nil || depthOK(pair[0])) {
				id := paths.intern(pair[0])
				if !slices.Contains(bf.nonNil, id) {
					bf.nonNil = append(bf.nonNil, id)
					changed = true
				}
			}
		}
	}
}

func propagateUnequalPairsInBranchFacts(
	paths *pathTable,
	equalPairs, unequalPairs [][2]guardPath,
	bf *boolBranchFacts,
	depthOK func(guardPath) bool,
	knownNil func(guardPath) bool,
) {
	if paths == nil || len(unequalPairs) == 0 {
		return
	}
	isNil := func(gp guardPath) bool {
		if slices.Contains(bf.knownNil, paths.intern(gp)) {
			return true
		}
		return knownNil != nil && knownNil(gp)
	}
	if len(equalPairs) > 0 {
		changed := true
		for changed {
			changed = false
			for _, pair := range equalPairs {
				aNil := isNil(pair[0])
				bNil := isNil(pair[1])
				if aNil && (depthOK == nil || depthOK(pair[1])) {
					id := paths.intern(pair[1])
					if !slices.Contains(bf.knownNil, id) {
						bf.knownNil = append(bf.knownNil, id)
						changed = true
					}
				}
				if bNil && (depthOK == nil || depthOK(pair[0])) {
					id := paths.intern(pair[0])
					if !slices.Contains(bf.knownNil, id) {
						bf.knownNil = append(bf.knownNil, id)
						changed = true
					}
				}
			}
		}
	}
	for _, pair := range unequalPairs {
		if isNil(pair[0]) && (depthOK == nil || depthOK(pair[1])) {
			id := paths.intern(pair[1])
			if !slices.Contains(bf.nonNil, id) {
				bf.nonNil = append(bf.nonNil, id)
			}
		}
		if isNil(pair[1]) && (depthOK == nil || depthOK(pair[0])) {
			id := paths.intern(pair[0])
			if !slices.Contains(bf.nonNil, id) {
				bf.nonNil = append(bf.nonNil, id)
			}
		}
	}
}

func extractBoolGuardLinkWithKnown(
	info *types.Info,
	expr ast.Expr,
	paths *pathTable,
	boolLinks map[*types.Var]*boolGuardLink,
	depthOK func(guardPath) bool,
	knownNonNil func(guardPath) bool,
	knownNil func(guardPath) bool,
) *boolGuardLink {
	if expr == nil || paths == nil {
		return nil
	}
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 {
			return nil
		}
		v, isVar := info.ObjectOf(e).(*types.Var)
		if !isVar {
			return nil
		}
		link := boolLinks[v]
		if link.isEmpty() {
			return nil
		}
		return newBoolGuardLink(paths, link.whenTrue, link.whenFalse)

	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			sub := extractBoolGuardLinkWithKnown(info, e.X, paths, boolLinks, depthOK, knownNonNil, knownNil)
			return sub.swapped()
		}

	case *ast.CallExpr:
		if targetVar := matchErrorsAsTarget(info, e); targetVar != nil {
			return newBoolGuardLink(paths, boolBranchFacts{errorsAs: []*types.Var{targetVar}}, boolBranchFacts{})
		}

	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND:
			lhs := extractBoolGuardLinkWithKnown(info, e.X, paths, boolLinks, depthOK, knownNonNil, knownNil)
			rhs := extractBoolGuardLinkWithKnown(info, e.Y, paths, boolLinks, depthOK, knownNonNil, knownNil)
			var lT, lF, rT, rF boolBranchFacts
			if lhs != nil {
				lT, lF = lhs.whenTrue, lhs.whenFalse
			}
			if rhs != nil {
				rT, rF = rhs.whenTrue, rhs.whenFalse
			}
			wt := unionBoolBranchFacts(lT, rT)
			eqPairs := collectCondEqualPointerPairs(info, e, true)
			if uneqPairs := collectCondUnequalPointerPairs(info, e, true); len(uneqPairs) > 0 {
				propagateUnequalPairsInBranchFacts(paths, eqPairs, uneqPairs, &wt, depthOK, knownNil)
			}
			if len(eqPairs) > 0 {
				propagateEqualPairsInBranchFacts(paths, eqPairs, &wt, depthOK, knownNonNil)
			}
			return newBoolGuardLink(paths, wt, intersectBoolBranchFacts(lF, rF))

		case token.LOR:
			lhs := extractBoolGuardLinkWithKnown(info, e.X, paths, boolLinks, depthOK, knownNonNil, knownNil)
			rhs := extractBoolGuardLinkWithKnown(info, e.Y, paths, boolLinks, depthOK, knownNonNil, knownNil)
			var lT, lF, rT, rF boolBranchFacts
			if lhs != nil {
				lT, lF = lhs.whenTrue, lhs.whenFalse
			}
			if rhs != nil {
				rT, rF = rhs.whenTrue, rhs.whenFalse
			}
			wf := unionBoolBranchFacts(lF, rF)
			eqPairs := collectCondEqualPointerPairs(info, e, false)
			if uneqPairs := collectCondUnequalPointerPairs(info, e, false); len(uneqPairs) > 0 {
				propagateUnequalPairsInBranchFacts(paths, eqPairs, uneqPairs, &wf, depthOK, knownNil)
			}
			if len(eqPairs) > 0 {
				propagateEqualPairsInBranchFacts(paths, eqPairs, &wf, depthOK, knownNonNil)
			}
			return newBoolGuardLink(paths, intersectBoolBranchFacts(lT, rT), wf)

		case token.EQL, token.NEQ:
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				sub := extractBoolGuardLinkWithKnown(info, other, paths, boolLinks, depthOK, knownNonNil, knownNil)
				if (e.Op == token.EQL) != val {
					return sub.swapped()
				}
				return sub
			}
			var wt, wf boolBranchFacts
			if gp, matched := matchPathNilComparison(info, e, token.NEQ); matched {
				if depthOK == nil || depthOK(gp) {
					id := paths.intern(gp)
					wt.nonNil = append(wt.nonNil, id)
					wf.knownNil = append(wf.knownNil, id)
				}
			} else if gp, matched := matchPathNilComparison(info, e, token.EQL); matched {
				if depthOK == nil || depthOK(gp) {
					id := paths.intern(gp)
					wt.knownNil = append(wt.knownNil, id)
					wf.nonNil = append(wf.nonNil, id)
				}
			}
			for _, mp := range matchMapElemNotNilBases(info, e) {
				if depthOK == nil || depthOK(mp) {
					id := paths.intern(mp)
					if e.Op == token.NEQ {
						wt.nonNil = append(wt.nonNil, id)
					} else {
						wf.nonNil = append(wf.nonNil, id)
					}
				}
			}
			if mp, provesOnTrue, matched := matchNonZeroMapLenComparison(info, e); matched {
				if depthOK == nil || depthOK(mp) {
					id := paths.intern(mp)
					if provesOnTrue {
						wt.nonNil = append(wt.nonNil, id)
					} else {
						wf.nonNil = append(wf.nonNil, id)
					}
				}
			}
			if gp, matched := matchPointerEqualGuaranteedNonNil(info, e); matched {
				if depthOK == nil || depthOK(gp) {
					id := paths.intern(gp)
					if e.Op == token.EQL {
						wt.nonNil = append(wt.nonNil, id)
					} else {
						wf.nonNil = append(wf.nonNil, id)
					}
				}
			}
			if lp, rp, matched := matchPointerEqualPair(info, e); matched {
				var eqSide, uneqSide *boolBranchFacts
				if e.Op == token.EQL {
					eqSide, uneqSide = &wt, &wf
				} else {
					eqSide, uneqSide = &wf, &wt
				}
				if knownNonNil != nil {
					if knownNonNil(lp) && (depthOK == nil || depthOK(rp)) {
						eqSide.nonNil = append(eqSide.nonNil, paths.intern(rp))
					}
					if knownNonNil(rp) && (depthOK == nil || depthOK(lp)) {
						eqSide.nonNil = append(eqSide.nonNil, paths.intern(lp))
					}
				}
				if knownNil != nil {
					if knownNil(lp) && (depthOK == nil || depthOK(rp)) {
						eqSide.knownNil = append(eqSide.knownNil, paths.intern(rp))
						uneqSide.nonNil = append(uneqSide.nonNil, paths.intern(rp))
					}
					if knownNil(rp) && (depthOK == nil || depthOK(lp)) {
						eqSide.knownNil = append(eqSide.knownNil, paths.intern(lp))
						uneqSide.nonNil = append(uneqSide.nonNil, paths.intern(lp))
					}
				}
			}
			if errVar := matchErrVarNilComparison(info, e); errVar != nil {
				if e.Op == token.EQL {
					wt.errNil = []*types.Var{errVar}
				} else {
					wf.errNil = []*types.Var{errVar}
				}
			}
			return newBoolGuardLink(paths, wt, wf)

		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			if mp, provesOnTrue, matched := matchNonZeroMapLenComparison(info, e); matched {
				if depthOK == nil || depthOK(mp) {
					id := paths.intern(mp)
					if provesOnTrue {
						return newBoolGuardLink(paths, boolBranchFacts{nonNil: []pathID{id}}, boolBranchFacts{})
					}
					return newBoolGuardLink(paths, boolBranchFacts{}, boolBranchFacts{nonNil: []pathID{id}})
				}
			}
		}
	}
	return nil
}

func otherSideOfExplicitNil(info *types.Info, bin *ast.BinaryExpr) ast.Expr {
	if isExplicitNilExpr(info, bin.Y) {
		return unwrapParens(bin.X)
	}
	if isExplicitNilExpr(info, bin.X) {
		return unwrapParens(bin.Y)
	}
	return nil
}

func matchPathNilComparison(info *types.Info, bin *ast.BinaryExpr, wantOp token.Token) (guardPath, bool) {
	if bin.Op != wantOp {
		return guardPath{}, false
	}
	other := otherSideOfExplicitNil(info, bin)
	if other == nil {
		return guardPath{}, false
	}
	gp, st := resolveGuardPath(info, other)
	return gp, st == pathOK
}

func isExplicitNilExpr(info *types.Info, expr ast.Expr) bool {
	expr = unwrapParens(expr)
	if isNilExpr(info, expr) {
		return true
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return false
	}
	if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
		return isExplicitNilExpr(info, call.Args[0])
	}
	return false
}

func guaranteedNonNilOrigin(info *types.Info, expr ast.Expr) string {
	expr = unwrapTransparentPtrConv(info, expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if _, isStar := unwrapParens(e.X).(*ast.StarExpr); !isStar {
				return "address-of expression (&...)"
			}
		}
	case *ast.CompositeLit:
		if isMapType(info.TypeOf(e)) {
			return "map literal"
		}
	case *ast.CallExpr:
		if isBuiltinNewCall(info, e) {
			return "new(...) allocation"
		}
		if isBuiltinMakeMapCall(info, e) {
			return "make(map...) allocation"
		}
		if isNonEmptySliceToArrayPtrConv(info, e) {
			return "slice-to-array-pointer conversion"
		}
		if ctor := nonNilConstructorName(info, e); ctor != "" {
			return "non-nil constructor " + ctor
		}
	}
	return ""
}

func isBuiltinNewCall(info *types.Info, call *ast.CallExpr) bool {
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || id.Name != "new" {
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	return ok && builtin.Name() == "new"
}

func isBuiltinMakeMapCall(info *types.Info, call *ast.CallExpr) bool {
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || id.Name != "make" {
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	return ok && builtin.Name() == "make" && isMapType(info.TypeOf(call))
}

func nonNilConstructorName(info *types.Info, call *ast.CallExpr) string {
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil {
		return ""
	}
	names := nonNilConstructors[fn.Pkg().Path()]
	if names != nil && names[fn.Name()] {
		return fn.Pkg().Path() + "." + fn.Name()
	}
	return ""
}

func calledFunc(info *types.Info, fun ast.Expr) *types.Func {
	fun = unwrapParens(fun)
	switch f := fun.(type) {
	case *ast.IndexExpr:
		fun = unwrapParens(f.X)
	case *ast.IndexListExpr:
		fun = unwrapParens(f.X)
	}
	var id *ast.Ident
	switch f := fun.(type) {
	case *ast.SelectorExpr:
		id = f.Sel
	case *ast.Ident:
		id = f
	default:
		return nil
	}
	fn, _ := info.ObjectOf(id).(*types.Func)
	return fn
}

func blockExitsEarly(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil {
		return false
	}
	return stmtListExitsEarly(info, body.List)
}

func isTerminatingCall(info *types.Info, expr ast.Expr) bool {
	if isPanicCall(info, expr) {
		return true
	}
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	switch fn.Pkg().Path() {
	case "os":
		return fn.Name() == "Exit"
	case "runtime":
		return fn.Name() == "Goexit"
	case "log":
		return logExitFuncs[fn.Name()]
	case "testing":
		return testingExitMethods[fn.Name()]
	default:
		return false
	}
}

type testifyRequireKind uint8

const (
	requireNone testifyRequireKind = iota
	requireNotNil
	requireNil
	requireNoError
	requireTrue
	requireFalse
)

// matchTestifyRequireCall matches a testify/require assertion call (either
// package-level `require.NotNil(t, x)` or receiver `req.NotNil(x)`) that
// refines nilability/error facts after the call returns (Policy §4 / F1-14).
func matchTestifyRequireCall(info *types.Info, expr ast.Expr) (testifyRequireKind, ast.Expr) {
	if info == nil || expr == nil {
		return requireNone, nil
	}
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return requireNone, nil
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil {
		return requireNone, nil
	}
	pkgPath := fn.Pkg().Path()
	if pkgPath != "github.com/stretchr/testify/require" && !strings.HasSuffix(pkgPath, "/stretchr/testify/require") {
		return requireNone, nil
	}
	var kind testifyRequireKind
	switch fn.Name() {
	case "NotNil", "NotNilf":
		kind = requireNotNil
	case "Nil", "Nilf":
		kind = requireNil
	case "NoError", "NoErrorf":
		kind = requireNoError
	case "True", "Truef":
		kind = requireTrue
	case "False", "Falsef":
		kind = requireFalse
	default:
		return requireNone, nil
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok {
		return requireNone, nil
	}
	argIdx := 1
	if sig.Recv() != nil {
		argIdx = 0
	}
	if argIdx >= len(call.Args) {
		return requireNone, nil
	}
	return kind, call.Args[argIdx]
}

func resolveErrorVarExpr(info *types.Info, expr ast.Expr) *types.Var {
	id, ok := unwrapParens(expr).(*ast.Ident)
	if !ok {
		return nil
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || !isErrorType(v.Type()) {
		return nil
	}
	return v
}

func promoteErrVarGuardedFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, errVar *types.Var) {
	if errVar == nil {
		return
	}
	var errGuardedIDs []pathID
	for id, pf := range facts {
		if pf.fromErrVar == errVar {
			pf.errGuarded = true
			pf.fromErrVar = nil
			pf.knownNil = false
			pf.localNilEvidence = false
			facts[id] = pf
			errGuardedIDs = append(errGuardedIDs, id)
		}
	}
	for _, id := range errGuardedIDs {
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
			if memberID == id {
				continue
			}
			ppf := facts[memberID]
			ppf.errGuarded = true
			ppf.knownNil = false
			ppf.localNilEvidence = false
			facts[memberID] = ppf
		}
	}
}

func applyTestifyRequirePostCallFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	info := ctx.pkg.TypesInfo
	kind, arg := matchTestifyRequireCall(info, expr)
	switch kind {
	case requireNotNil:
		if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, arg)); st == pathOK {
			for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(gp)) {
				pf := facts[memberID]
				pf.nilGuarded = true
				pf.knownNil = false
				pf.localNilEvidence = false
				facts[memberID] = pf
			}
		}
	case requireNil:
		if errVar := resolveErrorVarExpr(info, arg); errVar != nil {
			promoteErrVarGuardedFacts(ctx, facts, errVar)
		}
		if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, arg)); st == pathOK {
			for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(gp)) {
				pf := facts[memberID]
				facts[memberID] = ptrFacts{
					boolLink:         pf.boolLink,
					knownNil:         true,
					localNilEvidence: true,
					originExported:   pf.originExported,
					accumulatedDepth: pf.accumulatedDepth,
					closureLits:      pf.closureLits,
					addrTargets:      pf.addrTargets,
					methodRecvPaths:  pf.methodRecvPaths,
					eqAliases:        pf.eqAliases,
					eqDiverged:       pf.eqDiverged,
				}
			}
		}
	case requireNoError:
		promoteErrVarGuardedFacts(ctx, facts, resolveErrorVarExpr(info, arg))
	case requireTrue:
		applyCondTrueFacts(ctx, facts, arg)
	case requireFalse:
		applyCondFalseFacts(ctx, facts, arg)
	}
}

func (c *postUseCollector) markPostStateImpliedNonNil(impliedNonNil map[pathID]bool, state *postFlowState) {
	if len(impliedNonNil) == 0 {
		return
	}
	for id := range impliedNonNil {
		state.indepNonNil[id] = true
		state.nonNilPaths[id] = true
		delete(state.knownNilPaths, id)
	}
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.isLiveStoppedForJoin() && impliedNonNil[c.ctx.paths.intern(a.path)] {
				a.reassignedRaw = false
			}
			continue
		}
		for j, pref := range a.prefixes {
			if !a.prefixSafe[j] && impliedNonNil[c.ctx.paths.intern(pref)] {
				a.prefixSafe[j] = true
			}
		}
		if impliedNonNil[c.ctx.paths.intern(a.path)] {
			a.stopped = true
			a.stopReason = aliasStoppedByGuard
			a.reassignedRaw = false
		}
	}
}

func (c *postUseCollector) applyTestifyRequirePostCallState(expr ast.Expr, state *postFlowState) {
	info := c.ctx.pkg.TypesInfo
	kind, arg := matchTestifyRequireCall(info, expr)
	switch kind {
	case requireNotNil:
		if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, arg)); st == pathOK {
			implied := make(map[pathID]bool)
			for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, c.ctx.paths.intern(gp)) {
				implied[mid] = true
			}
			c.markPostStateImpliedNonNil(implied, state)
		}
	case requireNil:
		if errVar := resolveErrorVarExpr(info, arg); errVar != nil {
			implied := make(map[pathID]bool)
			for id, ev := range state.errLinks {
				if ev == errVar {
					delete(state.errLinks, id)
					for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, id) {
						implied[mid] = true
					}
				}
			}
			c.markPostStateImpliedNonNil(implied, state)
		}
		if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, arg)); st == pathOK {
			for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, c.ctx.paths.intern(gp)) {
				delete(state.nonNilPaths, mid)
				delete(state.indepNonNil, mid)
				state.knownNilPaths[mid] = true
			}
		}
	case requireNoError:
		if errVar := resolveErrorVarExpr(info, arg); errVar != nil {
			implied := make(map[pathID]bool)
			for id, ev := range state.errLinks {
				if ev == errVar {
					delete(state.errLinks, id)
					for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, id) {
						implied[mid] = true
					}
				}
			}
			c.markPostStateImpliedNonNil(implied, state)
		}
	case requireTrue:
		c.applyCondToState(info, arg, true, state)
	case requireFalse:
		c.applyCondToState(info, arg, false, state)
	}
}

func (sim *loopBackEdgeSim) applyTestifyRequireDirty(expr ast.Expr, d *loopDirtyState) {
	info := sim.c.ctx.pkg.TypesInfo
	kind, arg := matchTestifyRequireCall(info, expr)
	markImplied := func(implied map[pathID]bool) {
		for id := range implied {
			d.indepNonNil[id] = true
			d.nonNilPaths[id] = true
			delete(d.knownNilPaths, id)
		}
		for i, a := range sim.base.aliases {
			if a.stopped && !a.isLiveStoppedForJoin() {
				continue
			}
			if implied[sim.c.ctx.paths.intern(a.path)] {
				d.aliasDirty[i] = false
			}
			for j, pref := range a.prefixes {
				if implied[sim.c.ctx.paths.intern(pref)] {
					d.prefixDirty[i][j] = false
				}
			}
		}
	}
	switch kind {
	case requireNotNil:
		if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, arg)); st == pathOK {
			implied := make(map[pathID]bool)
			for _, mid := range expandEqPathsWithPrefixes(sim.c.ctx.paths, d.eqAliases, sim.c.ctx.paths.intern(gp)) {
				implied[mid] = true
			}
			markImplied(implied)
		}
	case requireNil:
		if errVar := resolveErrorVarExpr(info, arg); errVar != nil {
			implied := make(map[pathID]bool)
			for id, ev := range d.errLinks {
				if ev == errVar {
					delete(d.errLinks, id)
					for _, mid := range expandEqPathsWithPrefixes(sim.c.ctx.paths, d.eqAliases, id) {
						implied[mid] = true
					}
				}
			}
			markImplied(implied)
		}
		if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, arg)); st == pathOK {
			for _, mid := range expandEqPathsWithPrefixes(sim.c.ctx.paths, d.eqAliases, sim.c.ctx.paths.intern(gp)) {
				delete(d.nonNilPaths, mid)
				delete(d.indepNonNil, mid)
				d.knownNilPaths[mid] = true
			}
		}
	case requireNoError:
		if errVar := resolveErrorVarExpr(info, arg); errVar != nil {
			implied := make(map[pathID]bool)
			for id, ev := range d.errLinks {
				if ev == errVar {
					delete(d.errLinks, id)
					for _, mid := range expandEqPathsWithPrefixes(sim.c.ctx.paths, d.eqAliases, id) {
						implied[mid] = true
					}
				}
			}
			markImplied(implied)
		}
	case requireTrue:
		sim.applyCondDirty(arg, true, d)
	case requireFalse:
		sim.applyCondDirty(arg, false, d)
	}
}

// isUnevaluatedRangeExpr reports whether rs.X is not evaluated at runtime
// according to the Go spec: rs.Value == nil and rs.X has array or
// pointer-to-array type with no function calls or channel receives.
func isUnevaluatedRangeExpr(info *types.Info, rs *ast.RangeStmt) bool {
	if rs == nil || rs.X == nil || rs.Value != nil {
		return false
	}
	t := info.TypeOf(rs.X)
	if t == nil {
		return false
	}
	if _, isArr := t.Underlying().(*types.Array); !isArr {
		if _, isArrPtr := arrayPointerElem(t); !isArrPtr {
			return false
		}
	}
	return !exprHasCallOrReceive(rs.X)
}

func isPanickingArrayRange(info *types.Info, rs *ast.RangeStmt, target guardPath) bool {
	arr, ok := arrayPointerElem(target.typ)
	if !ok || arr.Len() == 0 || rs.Value == nil || isBlankIdent(rs.Value) {
		return false
	}
	return exprMatchesPath(info, rs.X, target)
}

func exprHasCallOrReceive(expr ast.Expr) bool {
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			found = true
			return false
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func isErrorType(t types.Type) bool {
	if t == nil {
		return false
	}
	return types.Implements(t, errorInterfaceType)
}

func identIsVar(info *types.Info, expr ast.Expr, target *types.Var) bool {
	id, ok := expr.(*ast.Ident)
	return ok && info.ObjectOf(id) == target
}

func isBlankIdent(expr ast.Expr) bool {
	id, ok := expr.(*ast.Ident)
	return ok && id.Name == "_"
}

func isArrayPointer(t types.Type) bool {
	_, ok := arrayPointerElem(t)
	return ok
}

func arrayPointerElem(t types.Type) (*types.Array, bool) {
	if t == nil {
		return nil, false
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return nil, false
	}
	arr, ok := ptr.Elem().Underlying().(*types.Array)
	return arr, ok
}

func isUnsafeCompileTimeCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	var id *ast.Ident
	switch fn := unwrapParens(call.Fun).(type) {
	case *ast.SelectorExpr:
		id = fn.Sel
	case *ast.Ident:
		id = fn
	default:
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	if !ok {
		return false
	}
	switch builtin.Name() {
	case "Sizeof", "Alignof", "Offsetof":
		return true
	default:
		return false
	}
}

func isNonPanickingLenCapCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil || len(call.Args) != 1 {
		return false
	}
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	if !ok || (builtin.Name() != "len" && builtin.Name() != "cap") {
		return false
	}
	if tv, ok := info.Types[call]; ok && tv.Value != nil {
		return true
	}
	return false
}

func stmtListHasNonPanickingUseAliases(info *types.Info, stmts []ast.Stmt, aliases []guardPath) bool {
	cur := slices.Clone(aliases)
	for _, stmt := range stmts {
		for _, p := range cur {
			if stmtHasNonPanickingUse(info, stmt, p) {
				return true
			}
		}
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs) {
				cur = appendUniquePaths(cur, deriveCopyAliasesForAssign(info, s.Lhs, s.Rhs, cur))
			}
		case *ast.DeclStmt:
			cur = addDeclCopyAliases(info, s, cur)
		case *ast.BlockStmt:
			if stmtListHasNonPanickingUseAliases(info, s.List, cur) {
				return true
			}
		case *ast.IfStmt:
			if s.Body != nil && stmtListHasNonPanickingUseAliases(info, s.Body.List, cur) {
				return true
			}
			if s.Else != nil && stmtListHasNonPanickingUseAliases(info, []ast.Stmt{s.Else}, cur) {
				return true
			}
		}
	}
	return false
}

func stmtHasNonPanickingUse(info *types.Info, stmt ast.Stmt, target guardPath) bool {
	if target.isMap {
		return stmtHasNonPanickingMapUse(info, stmt, target)
	}
	found := false
	calledSels := make(map[*ast.SelectorExpr]bool)
	ast.Inspect(stmt, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				if nodeMentionsPath(info, x, target) {
					found = true
				}
				return false
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
		case *ast.SelectorExpr:
			if !calledSels[x] && isPointerReceiverMethodValueOnPath(info, x, target) {
				found = true
				return false
			}
		case *ast.RangeStmt:
			if isUnevaluatedRangeExpr(info, x) && nodeMentionsPath(info, x.X, target) {
				found = true
				return false
			}
			if isArrayPointer(target.typ) && exprMatchesPath(info, x.X, target) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func stmtHasNonPanickingMapUse(info *types.Info, stmt ast.Stmt, target guardPath) bool {
	found := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.IndexExpr:
			if exprMatchesPath(info, x.X, target) {
				found = true
				return false
			}
		case *ast.RangeStmt:
			if exprMatchesPath(info, x.X, target) {
				found = true
				return false
			}
		case *ast.CallExpr:
			if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok && len(x.Args) > 0 {
				if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin {
					switch b.Name() {
					case "len", "delete", "clear":
						if exprMatchesPath(info, x.Args[0], target) {
							found = true
							return false
						}
					}
				}
			}
		}
		return true
	})
	return found
}

func nodeMentionsPath(info *types.Info, node ast.Node, target guardPath) bool {
	found := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if expr, ok := n.(ast.Expr); ok && exprMatchesPath(info, expr, target) {
			found = true
			return false
		}
		return true
	})
	return found
}

// stmtListHasClosureOnlyUseAliases reports whether any alias (or a copy/alias
// of it, including parameters bound by direct FuncLit invocations) is
// dereferenced/written inside a nested FuncLit anywhere in stmts.
func stmtListHasClosureOnlyUseAliases(info *types.Info, stmts []ast.Stmt, aliases []guardPath) bool {
	cur := slices.Clone(aliases)
	for _, stmt := range stmts {
		found := false
		nonSyncCalls := make(map[*ast.CallExpr]bool)
		ast.Inspect(stmt, func(n ast.Node) bool {
			if n == nil || found {
				return false
			}
			switch x := n.(type) {
			case *ast.GoStmt:
				if x.Call != nil {
					nonSyncCalls[x.Call] = true
				}
			case *ast.DeferStmt:
				if x.Call != nil {
					nonSyncCalls[x.Call] = true
				}
			case *ast.CallExpr:
				if lit, ok := unwrapParens(x.Fun).(*ast.FuncLit); ok && lit.Body != nil {
					litAliases := slices.Clone(cur)
					allowSubPaths := !nonSyncCalls[x]
					for _, pb := range matchDirectFuncLitParamArgs(info, lit.Type, x.Args) {
						arg := unwrapTransparentPtrConv(info, pb.arg)
						paramPath := bareVarPath(pb.param)
						for _, ap := range cur {
							if exprMatchesPath(info, arg, ap) && isPtrOrMapType(paramPath.typ) {
								if !containsGuardPath(litAliases, paramPath) {
									litAliases = append(litAliases, paramPath)
								}
								continue
							}
							if allowSubPaths {
								if srcBase, hasSrc := copySourceBasePath(info, arg); hasSrc && ap.hasStrictPrefix(srcBase) {
									if rebased, ok := paramPath.appendSuffix(ap, len(srcBase.segs)); ok && isPtrOrMapType(rebased.typ) && !containsGuardPath(litAliases, rebased) {
										litAliases = append(litAliases, rebased)
									}
								}
							}
						}
					}
					if stmtListHasUseAliases(info, lit.Body.List, litAliases, nil) ||
						stmtListHasClosureOnlyUseAliases(info, lit.Body.List, litAliases) {
						found = true
						return false
					}
					for _, arg := range x.Args {
						if stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{&ast.ExprStmt{X: arg}}, cur) {
							found = true
							return false
						}
					}
					return false
				}
			case *ast.FuncLit:
				if x.Body == nil {
					return false
				}
				if stmtListHasUseAliases(info, x.Body.List, cur, nil) ||
					stmtListHasClosureOnlyUseAliases(info, x.Body.List, cur) {
					found = true
					return false
				}
				return false
			}
			return true
		})
		if found {
			return true
		}
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs) {
				cur = appendUniquePaths(cur, deriveCopyAliasesForAssign(info, s.Lhs, s.Rhs, cur))
			}
		case *ast.DeclStmt:
			cur = addDeclCopyAliases(info, s, cur)
		}
	}
	return false
}

func assignLHSMayInvalidateTarget(
	info *types.Info,
	scope *funcScopeInfo,
	lhs ast.Expr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	return assignLHSMayInvalidateTargetWithEq(info, scope, nil, eqPartition{}, lhs, rhsExpr, rhsNonNil, target)
}

func assignLHSMayInvalidateTargetWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs ast.Expr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	rhsIsNonNil := rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")
	switch ul := unwrapParens(lhs).(type) {
	case *ast.SelectorExpr:
		if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
			return fieldWriteMayInvalidatePath(info, scope, ul, rhsExpr, rhsNonNil, target)
		}
	case *ast.IndexExpr:
		if indexWriteMayInvalidatePathWithEq(info, paths, preEq, ul, rhsExpr, rhsNonNil, target) {
			return true
		}
		if lhsInvalidatesPath(info, lhs, target) {
			if rhsIsNonNil && exprMatchesPath(info, lhs, target) {
				return false
			}
			return true
		}
		return false
	case *ast.StarExpr:
		return starWriteMayInvalidatePath(info, scope, ul, rhsExpr, rhsNonNil, target)
	}
	return lhsInvalidatesPath(info, lhs, target)
}

func indexWriteMayInvalidatePathWithEq(
	info *types.Info,
	paths *pathTable,
	preEq eqPartition,
	lhsIdx *ast.IndexExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if lhsIdx == nil || target.root == nil {
		return false
	}
	if indexWriteMayInvalidatePath(info, lhsIdx, rhsExpr, rhsNonNil, target) {
		return true
	}
	if paths == nil || preEq.isEmpty() {
		return false
	}
	container, st := decomposePath(info, lhsIdx.X)
	if st != pathOK {
		return false
	}
	writtenKey, hasConstKey := constantIndexKey(info, lhsIdx.Index)
	rhsIsNonNil := rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")
	for _, c := range expandContainerAliases(paths, preEq, container) {
		if c.equal(container) || !target.hasStrictPrefix(c) {
			continue
		}
		nextSeg := target.segs[len(c.segs)]
		if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
			continue
		}
		if hasConstKey && nextSeg.kind == segIndexConst && nextSeg.indexKey != writtenKey {
			continue
		}
		isElementLevel := len(target.segs) == len(c.segs)+1
		if isElementLevel && rhsIsNonNil {
			continue
		}
		return true
	}
	return false
}

// mapMutationCallMayInvalidateTarget reports whether a builtin `delete(m, k)`,
// `clear(m)`, or Go 1.21+ `clear(slice)` call may invalidate target (strictly
// indexed elements and deeper paths under the cleared/deleted container, never
// the container header itself).
func mapMutationCallMayInvalidateTarget(info *types.Info, call *ast.CallExpr, target guardPath) bool {
	return mapMutationCallMayInvalidateTargetWithEq(info, nil, eqPartition{}, call, target)
}

func mapMutationCallMayInvalidateTargetWithEq(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	call *ast.CallExpr,
	target guardPath,
) bool {
	op, container, ok := resolveContainerMutationCall(info, call)
	if !ok {
		return false
	}
	containers := expandContainerAliases(paths, eq, container)
	for _, c := range containers {
		if !target.hasStrictPrefix(c) {
			continue
		}
		nextSeg := target.segs[len(c.segs)]
		if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
			continue
		}
		if op == "delete" && len(call.Args) >= 2 && nextSeg.kind == segIndexConst {
			if writtenKey, hasConstKey := constantIndexKey(info, call.Args[1]); hasConstKey && nextSeg.indexKey != writtenKey {
				continue
			}
		}
		return true
	}
	return false
}

func nodeMentionsPathOrPrefixExcluding(info *types.Info, node ast.Node, target guardPath, exclude ast.Node) bool {
	if node == nil || target.root == nil {
		return false
	}
	found := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if exclude != nil && n == exclude {
			return false
		}
		expr, ok := n.(ast.Expr)
		if !ok {
			return true
		}
		if id, isIdent := expr.(*ast.Ident); isIdent && info.Defs[id] != nil {
			return true
		}
		if gp, st := decomposePath(info, expr); st == pathOK && target.hasPrefix(gp) {
			found = true
			return false
		}
		return true
	})
	return found
}

func isVarDeclaredInsideNode(v *types.Var, node ast.Node) bool {
	if v == nil || node == nil || !v.Pos().IsValid() || !node.Pos().IsValid() || !node.End().IsValid() {
		return false
	}
	return v.Pos() >= node.Pos() && v.Pos() < node.End()
}

func pathSurvivesLoopBackEdge(p guardPath, loopBody *ast.BlockStmt) bool {
	if loopBody == nil {
		return true
	}
	if isVarDeclaredInsideNode(p.root, loopBody) {
		return false
	}
	for _, seg := range p.segs {
		if (seg.kind == segIndexVar || seg.kind == segIndexPath) && isVarDeclaredInsideNode(seg.indexVar, loopBody) {
			return false
		}
	}
	return true
}

func stmtListMentionsAnyPathOrPrefixExcluding(info *types.Info, stmts []ast.Stmt, aliases []guardPath, exclude ast.Node) bool {
	for _, stmt := range stmts {
		for _, target := range aliases {
			if nodeMentionsPathOrPrefixExcluding(info, stmt, target, exclude) {
				return true
			}
		}
	}
	return false
}

func loopBackEdgeMentionsAnyPathExcluding(info *types.Info, loop ast.Node, aliases []guardPath, exclude ast.Node) bool {
	checkNode := func(n ast.Node) bool {
		if n == nil {
			return false
		}
		for _, target := range aliases {
			if nodeMentionsPathOrPrefixExcluding(info, n, target, exclude) {
				return true
			}
		}
		return false
	}
	switch s := loop.(type) {
	case *ast.ForStmt:
		return checkNode(s.Cond) || checkNode(s.Post) || checkNode(s.Body)
	case *ast.RangeStmt:
		return checkNode(s.Key) || checkNode(s.Value) || checkNode(s.Body)
	}
	return false
}

func collectLabelSuffixChains(body *ast.BlockStmt) map[string][][]ast.Stmt {
	chains := make(map[string][][]ast.Stmt)
	var walkList func(list []ast.Stmt, outer [][]ast.Stmt)
	walkList = func(list []ast.Stmt, outer [][]ast.Stmt) {
		for i, stmt := range list {
			cur := stmt
			for {
				ls, ok := cur.(*ast.LabeledStmt)
				if !ok {
					break
				}
				if ls.Label != nil && ls.Label.Name != "" {
					chain := make([][]ast.Stmt, 0, 1+len(outer))
					chain = append(chain, list[i:])
					chain = append(chain, outer...)
					chains[ls.Label.Name] = chain
				}
				cur = ls.Stmt
			}
			nextOuter := outer
			if i+1 < len(list) {
				nextOuter = make([][]ast.Stmt, 0, 1+len(outer))
				nextOuter = append(nextOuter, list[i+1:])
				nextOuter = append(nextOuter, outer...)
			}
			walkBlock := func(b *ast.BlockStmt) {
				if b != nil {
					walkList(b.List, nextOuter)
				}
			}
			walkClauses := func(b *ast.BlockStmt) {
				if b == nil {
					return
				}
				for _, item := range b.List {
					switch cc := item.(type) {
					case *ast.CaseClause:
						walkList(cc.Body, nextOuter)
					case *ast.CommClause:
						walkList(cc.Body, nextOuter)
					}
				}
			}
			switch s := cur.(type) {
			case *ast.BlockStmt:
				walkBlock(s)
			case *ast.IfStmt:
				walkBlock(s.Body)
				if s.Else != nil {
					if eb, ok := s.Else.(*ast.BlockStmt); ok {
						walkBlock(eb)
					} else {
						walkList([]ast.Stmt{s.Else}, nextOuter)
					}
				}
			case *ast.ForStmt:
				walkBlock(s.Body)
			case *ast.RangeStmt:
				walkBlock(s.Body)
			case *ast.SwitchStmt:
				walkClauses(s.Body)
			case *ast.TypeSwitchStmt:
				walkClauses(s.Body)
			case *ast.SelectStmt:
				walkClauses(s.Body)
			}
		}
	}
	if body != nil {
		walkList(body.List, nil)
	}
	return chains
}

func gotoTargetsMentionAnyPath(ctx *fileGuardCtx, guardStmt *ast.IfStmt, startLabels []string, aliases []guardPath) bool {
	if ctx == nil || ctx.funcScope == nil || ctx.funcScope.body == nil || len(startLabels) == 0 || len(aliases) == 0 {
		return false
	}
	info := ctx.pkg.TypesInfo
	labelChains := collectLabelSuffixChains(ctx.funcScope.body)
	visited := make(map[string]bool, len(startLabels))
	queue := make([]string, 0, len(startLabels))
	enqueue := func(lbl string) {
		if lbl != "" && !visited[lbl] {
			visited[lbl] = true
			queue = append(queue, lbl)
		}
	}
	for _, lbl := range startLabels {
		enqueue(lbl)
	}
	for len(queue) > 0 {
		lbl := queue[0]
		queue = queue[1:]
		for _, suffix := range labelChains[lbl] {
			if stmtListMentionsAnyPathOrPrefixExcluding(info, suffix, aliases, guardStmt) {
				return true
			}
			for _, nextLbl := range collectEscapingBranchTargetsExcluding(suffix, guardStmt).gotos {
				enqueue(nextLbl)
			}
			if stmtListExitsEarly(info, suffix) {
				break
			}
		}
	}
	return false
}

func classifyReachableUnsupportedUse(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	trailing []ast.Stmt,
	initialAliases []guardPath,
) string {
	return classifyReachableUnsupportedUseOnFrames(ctx, ctx.enclosingFrames, guardStmt, trailing, initialAliases)
}

func classifyReachableUnsupportedUseOnFrames(
	ctx *fileGuardCtx,
	frames []enclosingFrame,
	guardStmt *ast.IfStmt,
	trailing []ast.Stmt,
	initialAliases []guardPath,
) string {
	info := ctx.pkg.TypesInfo
	aliases := collectTrailingDerivedAliases(info, trailing, initialAliases)
	sawMention := stmtListMentionsAnyPathOrPrefixExcluding(info, trailing, aliases, nil)

	var gotos []string
	addGotos := func(labels []string) {
		for _, lbl := range labels {
			if lbl != "" && !slices.Contains(gotos, lbl) {
				gotos = append(gotos, lbl)
			}
		}
	}

	type probeTask struct {
		frameIdx int
		isBreak  bool
		isCont   bool
	}
	var queue []probeTask
	visited := make(map[probeTask]bool)
	enqueue := func(t probeTask) {
		if t.frameIdx < 0 || t.frameIdx >= len(frames) || visited[t] {
			return
		}
		visited[t] = true
		queue = append(queue, t)
	}

	enqueueBranches := func(brs escapingBranchTargets, originIdx int) {
		addGotos(brs.gotos)
		if len(frames) == 0 {
			return
		}
		for _, lbl := range brs.breaks {
			if idx := resolveEnclosingBreakFrame(frames, originIdx, lbl); idx >= 0 {
				enqueue(probeTask{frameIdx: idx, isBreak: true})
			}
		}
		for _, lbl := range brs.continues {
			if idx := resolveEnclosingContinueFrame(frames, originIdx, lbl); idx >= 0 {
				enqueue(probeTask{frameIdx: idx, isCont: true})
			}
		}
	}

	enqueueBranches(collectEscapingBranchTargets(trailing), len(frames)-1)
	if len(frames) > 0 && !stmtListExitsEarly(info, trailing) {
		enqueue(probeTask{frameIdx: len(frames) - 1})
	}

	scanStmtsWithAliases := func(stmts []ast.Stmt, originIdx int, exclude ast.Node, scanAliases []guardPath) {
		if len(scanAliases) > 0 {
			aliases = collectTrailingDerivedAliases(info, stmts, aliases)
			if !sawMention && stmtListMentionsAnyPathOrPrefixExcluding(info, stmts, scanAliases, exclude) {
				sawMention = true
			}
		}
		enqueueBranches(collectEscapingBranchTargetsExcluding(stmts, exclude), originIdx)
	}

	for len(queue) > 0 {
		task := queue[0]
		queue = queue[1:]
		f := frames[task.frameIdx]
		if task.isBreak {
			enqueue(probeTask{frameIdx: task.frameIdx - 1})
			continue
		}
		if task.isCont || f.kind == frameLoop {
			var loopBody *ast.BlockStmt
			switch s := f.loopNode.(type) {
			case *ast.ForStmt:
				loopBody = s.Body
			case *ast.RangeStmt:
				loopBody = s.Body
			}
			var survivingAliases []guardPath
			for _, a := range aliases {
				if pathSurvivesLoopBackEdge(a, loopBody) {
					survivingAliases = append(survivingAliases, a)
				}
			}
			if len(survivingAliases) > 0 && !sawMention && loopBackEdgeMentionsAnyPathExcluding(info, f.loopNode, survivingAliases, guardStmt) {
				sawMention = true
			}
			if loopBody != nil {
				scanStmtsWithAliases(loopBody.List, task.frameIdx, guardStmt, survivingAliases)
			}
			canExitLoop := true
			if fs, ok := f.loopNode.(*ast.ForStmt); ok {
				if fs.Cond == nil {
					canExitLoop = false
				} else if val, isConst := boolConstValue(info, fs.Cond); isConst && val {
					canExitLoop = false
				}
			}
			if canExitLoop {
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
			}
			continue
		}
		switch f.kind {
		case frameTrailing:
			aliases = collectTrailingDerivedAliases(info, f.stmts, aliases)
			scanStmtsWithAliases(f.stmts, task.frameIdx-1, nil, aliases)
			if !stmtListExitsEarly(info, f.stmts) {
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
			}
		case frameIfBranch, frameSwitchCase, frameSelectCase:
			enqueue(probeTask{frameIdx: task.frameIdx - 1})
		case frameFallthrough:
			for idx := f.caseIdx; idx < len(f.caseClauses); idx++ {
				cc, ok := f.caseClauses[idx].(*ast.CaseClause)
				if !ok {
					break
				}
				aliases = collectTrailingDerivedAliases(info, cc.Body, aliases)
				scanStmtsWithAliases(cc.Body, task.frameIdx-1, nil, aliases)
				if stmtListExitsEarly(info, cc.Body) {
					break
				}
				if caseClauseEndsWithFallthrough(cc.Body) && idx+1 < len(f.caseClauses) {
					continue
				}
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
				break
			}
		}
	}

	if len(gotos) > 0 && gotoTargetsMentionAnyPath(ctx, guardStmt, gotos, aliases) {
		return unsupportedUntrackedControlFlow
	}
	if sawMention {
		return "untracked-subsequent-use"
	}
	return ""
}

func stmtListCanReturnToCaller(info *types.Info, stmts []ast.Stmt) bool {
	if !stmtListExitsEarly(info, stmts) {
		return true
	}
	foundReturn := false
	for _, st := range stmts {
		ast.Inspect(st, func(n ast.Node) bool {
			if n == nil || foundReturn {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			if _, isRet := n.(*ast.ReturnStmt); isRet {
				foundReturn = true
				return false
			}
			return true
		})
		if foundReturn {
			return true
		}
	}
	return false
}

func hasSyncIIFECallerUse(ctx *fileGuardCtx, trailing []ast.Stmt, initialAliases []guardPath) bool {
	if len(ctx.syncIIFECallers) == 0 || len(initialAliases) == 0 {
		return false
	}
	info := ctx.pkg.TypesInfo
	if !stmtListCanReturnToCaller(info, trailing) {
		return false
	}
	callerAliases := slices.Clone(initialAliases)
	for i := len(ctx.syncIIFECallers) - 1; i >= 0; i-- {
		caller := ctx.syncIIFECallers[i]
		paramBindings := matchDirectFuncLitParamArgs(info, caller.lit.Type, caller.callArgs)
		var nextAliases []guardPath
		for _, a := range callerAliases {
			if isGuardPathCapturedForLit(a, caller.lit) {
				nextAliases = appendUniquePaths(nextAliases, []guardPath{a})
				continue
			}
			for _, pb := range paramBindings {
				paramPath := bareVarPath(pb.param)
				arg := unwrapTransparentPtrConv(info, pb.arg)
				if a.equal(paramPath) {
					if gp, st := resolveGuardPath(info, arg); st == pathOK {
						nextAliases = appendUniquePaths(nextAliases, []guardPath{gp})
					}
					continue
				}
				if a.hasStrictPrefix(paramPath) {
					if srcBase, hasSrc := copySourceBasePath(info, arg); hasSrc {
						if rebased, ok := srcBase.appendSuffix(a, 0); ok && isPtrOrMapType(rebased.typ) {
							nextAliases = appendUniquePaths(nextAliases, []guardPath{rebased})
						}
					}
				}
			}
		}
		if len(nextAliases) == 0 {
			return false
		}
		if len(caller.frames) > 0 && classifyReachableUnsupportedUseOnFrames(ctx, caller.frames, nil, nil, nextAliases) != "" {
			return true
		}
		callerAliases = nextAliases
	}
	return false
}

// classifyUnsupportedGuard categorizes out-of-scope nil-equality guards so
// RecallReport transparently reports skipped guards alongside recall metrics.
// Catch-all invariant: any early-exiting nil-comparison guard (`x == nil` /
// `nil == x`) not admitted by inspectGuardIf that has a subsequent reference
// to x (or any live must-equal copy alias of x, including across reachable
// enclosing continuations or goto targets, or a complex nil-comparison
// condition) is ALWAYS classified under an explicit Unsupported reason rather
// than silently dropped.
func classifyUnsupportedGuard(
	ctx *fileGuardCtx,
	stmt *ast.IfStmt,
	trailing []ast.Stmt,
	facts map[pathID]ptrFacts,
) string {
	info := ctx.pkg.TypesInfo
	if stmt == nil || !condHasNilEql(info, stmt.Cond) {
		return ""
	}
	if !blockExitsEarly(info, stmt.Body) {
		return ""
	}
	if stmt.Init != nil {
		return "init-statement"
	}
	if stmt.Else != nil {
		return "if-else"
	}
	bin, ok := unwrapParens(stmt.Cond).(*ast.BinaryExpr)
	if !ok {
		return "complex-condition"
	}
	if bin.Op == token.LOR || bin.Op == token.LAND {
		return "compound-condition"
	}
	if bin.Op != token.EQL {
		return "complex-condition"
	}
	lhs := otherSideOfNil(info, bin)
	if lhs == nil {
		return "complex-condition"
	}
	gp, status := resolveGuardPath(info, lhs)
	switch status {
	case pathOK:
		if len(gp.segs) > 0 && effectivePathDepth(ctx, gp, facts) > maxTrackedPathDepth {
			return "path-too-deep"
		}
		if guardExitKind(info, stmt.Body) == "" {
			return "non-return-exit"
		}
		aliases := eqAliasPaths(ctx, gp, facts)
		if reason := classifyReachableUnsupportedUse(ctx, stmt, trailing, aliases); reason != "" {
			return reason
		}
		if len(ctx.syncIIFECallers) > 0 && hasSyncIIFECallerUse(ctx, trailing, aliases) {
			return unsupportedSyncIIFECallerUse
		}
		return ""
	case pathTooDeep:
		return "path-too-deep"
	case pathNonStable:
		return "non-stable-path"
	default:
		return "complex-condition"
	}
}

func stateHasSkippedDiagnosticReason(state *postFlowState) bool {
	if state == nil {
		return false
	}
	for _, a := range state.aliases {
		if !a.stopped {
			continue
		}
		switch a.stopReason {
		case aliasStoppedByGuard, aliasStoppedByReassign, aliasStoppedByUnguardedSibling:
			return true
		}
	}
	return false
}

func stateCanContinueEnclosing(state *postFlowState) bool {
	if state == nil {
		return false
	}
	if !state.allStopped() || stateHasSkippedDiagnosticReason(state) {
		return true
	}
	for _, a := range state.aliases {
		if a.isLiveStoppedForJoin() && a.reassignedRaw {
			return true
		}
	}
	return false
}

func collectTrailingDerivedAliases(info *types.Info, stmts []ast.Stmt, initial []guardPath) []guardPath {
	cur := slices.Clone(initial)
	var walk func(list []ast.Stmt)
	walk = func(list []ast.Stmt) {
		for _, stmt := range list {
			switch s := stmt.(type) {
			case *ast.AssignStmt:
				if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs) {
					cur = appendUniquePaths(cur, deriveCopyAliasesForAssign(info, s.Lhs, s.Rhs, cur))
				}
			case *ast.DeclStmt:
				cur = addDeclCopyAliases(info, s, cur)
			case *ast.BlockStmt:
				walk(s.List)
			case *ast.IfStmt:
				if assign, ok := s.Init.(*ast.AssignStmt); ok && (assign.Tok == token.ASSIGN || assign.Tok == token.DEFINE) && len(assign.Lhs) == len(assign.Rhs) {
					cur = appendUniquePaths(cur, deriveCopyAliasesForAssign(info, assign.Lhs, assign.Rhs, cur))
				}
				if s.Body != nil {
					walk(s.Body.List)
				}
				if s.Else != nil {
					walk([]ast.Stmt{s.Else})
				}
			}
		}
	}
	walk(stmts)
	return cur
}

type escapingBranchTargets struct {
	breaks    []string // "" means unlabeled
	continues []string // "" means unlabeled
	gotos     []string
}

func collectEscapingBranchTargets(stmts []ast.Stmt) escapingBranchTargets {
	return collectEscapingBranchTargetsExcluding(stmts, nil)
}

func collectEscapingBranchTargetsExcluding(stmts []ast.Stmt, exclude ast.Node) escapingBranchTargets {
	var out escapingBranchTargets
	addUnique := func(dst *[]string, lbl string) {
		if !slices.Contains(*dst, lbl) {
			*dst = append(*dst, lbl)
		}
	}
	var walk func(n ast.Node, breakDepth, contDepth int, localLabels map[string]bool)
	walk = func(n ast.Node, breakDepth, contDepth int, localLabels map[string]bool) {
		if n == nil || (exclude != nil && n == exclude) {
			return
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return
		case *ast.BlockStmt:
			for _, st := range x.List {
				walk(st, breakDepth, contDepth, localLabels)
			}
		case *ast.IfStmt:
			walk(x.Body, breakDepth, contDepth, localLabels)
			walk(x.Else, breakDepth, contDepth, localLabels)
		case *ast.ForStmt:
			walk(x.Body, breakDepth+1, contDepth+1, localLabels)
		case *ast.RangeStmt:
			walk(x.Body, breakDepth+1, contDepth+1, localLabels)
		case *ast.SwitchStmt:
			walk(x.Body, breakDepth+1, contDepth, localLabels)
		case *ast.TypeSwitchStmt:
			walk(x.Body, breakDepth+1, contDepth, localLabels)
		case *ast.SelectStmt:
			walk(x.Body, breakDepth+1, contDepth, localLabels)
		case *ast.CaseClause:
			for _, st := range x.Body {
				walk(st, breakDepth, contDepth, localLabels)
			}
		case *ast.CommClause:
			for _, st := range x.Body {
				walk(st, breakDepth, contDepth, localLabels)
			}
		case *ast.LabeledStmt:
			nextLabels := localLabels
			if x.Label != nil {
				nextLabels = maps.Clone(localLabels)
				if nextLabels == nil {
					nextLabels = make(map[string]bool)
				}
				nextLabels[x.Label.Name] = true
			}
			walk(x.Stmt, breakDepth, contDepth, nextLabels)
		case *ast.BranchStmt:
			lbl := ""
			if x.Label != nil {
				lbl = x.Label.Name
			}
			switch x.Tok {
			case token.BREAK:
				if lbl == "" {
					if breakDepth == 0 {
						addUnique(&out.breaks, "")
					}
				} else if !localLabels[lbl] {
					addUnique(&out.breaks, lbl)
				}
			case token.CONTINUE:
				if lbl == "" {
					if contDepth == 0 {
						addUnique(&out.continues, "")
					}
				} else if !localLabels[lbl] {
					addUnique(&out.continues, lbl)
				}
			case token.GOTO:
				if lbl != "" {
					addUnique(&out.gotos, lbl)
				}
			}
		}
	}
	for _, st := range stmts {
		walk(st, 0, 0, nil)
	}
	return out
}

func (c *postUseCollector) recordStoppedEscapingBranches(stmts []ast.Stmt, state *postFlowState) {
	if c.inClosure || len(stmts) == 0 || !stateHasSkippedDiagnosticReason(state) {
		return
	}
	targets := collectEscapingBranchTargets(stmts)
	for _, lbl := range targets.breaks {
		if c.hasLocalBreakTarget(lbl) {
			continue
		}
		c.escapingBreaks = append(c.escapingBreaks, escapingBranch{
			label:          lbl,
			state:          state.clone(),
			originFrameIdx: c.currentFrameIdx,
		})
	}
	for _, lbl := range targets.continues {
		if c.hasLocalContinueTarget(lbl) {
			continue
		}
		c.escapingContinues = append(c.escapingContinues, escapingBranch{
			label:          lbl,
			state:          state.clone(),
			originFrameIdx: c.currentFrameIdx,
		})
	}
}

func (c *postUseCollector) hasLocalBreakTarget(lbl string) bool {
	if len(c.breakStack) == 0 {
		return false
	}
	if lbl == "" {
		return true
	}
	for i := len(c.breakStack) - 1; i >= 0; i-- {
		if c.breakStack[i].label == lbl {
			return true
		}
	}
	return false
}

func (c *postUseCollector) hasLocalContinueTarget(lbl string) bool {
	if len(c.continueStack) == 0 {
		return false
	}
	if lbl == "" {
		return true
	}
	for i := len(c.continueStack) - 1; i >= 0; i-- {
		if c.continueStack[i].label == lbl {
			return true
		}
	}
	return false
}

func resolveEnclosingBreakFrame(frames []enclosingFrame, fromIdx int, label string) int {
	if fromIdx >= len(frames) {
		fromIdx = len(frames) - 1
	}
	for i := fromIdx; i >= 0; i-- {
		switch frames[i].kind {
		case frameSwitchCase, frameSelectCase, frameLoop:
			if label == "" || frames[i].label == label {
				return i
			}
		}
	}
	return -1
}

func resolveEnclosingContinueFrame(frames []enclosingFrame, fromIdx int, label string) int {
	if fromIdx >= len(frames) {
		fromIdx = len(frames) - 1
	}
	for i := fromIdx; i >= 0; i-- {
		if frames[i].kind == frameLoop && (label == "" || frames[i].label == label) {
			return i
		}
	}
	return -1
}

func loopHasBackEdgeClosureUseAliases(info *types.Info, loop ast.Node, aliases []guardPath) bool {
	switch s := loop.(type) {
	case *ast.ForStmt:
		if s.Cond != nil && stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{&ast.ExprStmt{X: s.Cond}}, aliases) {
			return true
		}
		if s.Post != nil && stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{s.Post}, aliases) {
			return true
		}
		return s.Body != nil && stmtListHasClosureOnlyUseAliases(info, s.Body.List, aliases)
	case *ast.RangeStmt:
		if s.X != nil && !isUnevaluatedRangeExpr(info, s) && stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{&ast.ExprStmt{X: s.X}}, aliases) {
			return true
		}
		return s.Body != nil && stmtListHasClosureOnlyUseAliases(info, s.Body.List, aliases)
	}
	return false
}

func hasReachableEnclosingUse(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	trailing []ast.Stmt,
	initialAliases []guardPath,
) (hasDirect, hasClosure bool) {
	info := ctx.pkg.TypesInfo
	frames := ctx.enclosingFrames
	if len(frames) == 0 {
		return false, false
	}
	aliases := collectTrailingDerivedAliases(info, trailing, initialAliases)

	type probeTask struct {
		frameIdx int
		isBreak  bool
		isCont   bool
	}
	var queue []probeTask
	visited := make(map[probeTask]bool)
	enqueue := func(t probeTask) {
		if t.frameIdx < 0 || t.frameIdx >= len(frames) || visited[t] {
			return
		}
		visited[t] = true
		queue = append(queue, t)
	}

	if !stmtListExitsEarly(info, trailing) {
		enqueue(probeTask{frameIdx: len(frames) - 1})
	}
	branches := collectEscapingBranchTargets(trailing)
	for _, lbl := range branches.breaks {
		if idx := resolveEnclosingBreakFrame(frames, len(frames)-1, lbl); idx >= 0 {
			enqueue(probeTask{frameIdx: idx, isBreak: true})
		}
	}
	for _, lbl := range branches.continues {
		if idx := resolveEnclosingContinueFrame(frames, len(frames)-1, lbl); idx >= 0 {
			enqueue(probeTask{frameIdx: idx, isCont: true})
		}
	}

	checkStmts := func(stmts []ast.Stmt, originIdx int) {
		aliases = collectTrailingDerivedAliases(info, stmts, aliases)
		if !hasDirect && stmtListHasUseAliases(info, stmts, aliases, nil) {
			hasDirect = true
		}
		if !hasDirect && !hasClosure && stmtListHasClosureOnlyUseAliases(info, stmts, aliases) {
			hasClosure = true
		}
		brs := collectEscapingBranchTargets(stmts)
		for _, lbl := range brs.breaks {
			if idx := resolveEnclosingBreakFrame(frames, originIdx, lbl); idx >= 0 {
				enqueue(probeTask{frameIdx: idx, isBreak: true})
			}
		}
		for _, lbl := range brs.continues {
			if idx := resolveEnclosingContinueFrame(frames, originIdx, lbl); idx >= 0 {
				enqueue(probeTask{frameIdx: idx, isCont: true})
			}
		}
	}

	for len(queue) > 0 && !hasDirect {
		task := queue[0]
		queue = queue[1:]
		f := frames[task.frameIdx]
		if task.isBreak {
			enqueue(probeTask{frameIdx: task.frameIdx - 1})
			continue
		}
		if task.isCont || f.kind == frameLoop {
			if loopHasBackEdgeUseAliases(info, f.loopNode, guardStmt, aliases) {
				hasDirect = true
				break
			}
			if !hasClosure && loopHasBackEdgeClosureUseAliases(info, f.loopNode, aliases) {
				hasClosure = true
			}
			// A conditioned ForStmt or RangeStmt can exit normally after the back-edge.
			canExitLoop := true
			if fs, ok := f.loopNode.(*ast.ForStmt); ok {
				if fs.Cond == nil {
					canExitLoop = false
				} else if val, isConst := boolConstValue(info, fs.Cond); isConst && val {
					canExitLoop = false
				}
			}
			if canExitLoop {
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
			}
			continue
		}
		switch f.kind {
		case frameTrailing:
			checkStmts(f.stmts, task.frameIdx-1)
			if !stmtListExitsEarly(info, f.stmts) {
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
			}
		case frameIfBranch, frameSwitchCase, frameSelectCase:
			enqueue(probeTask{frameIdx: task.frameIdx - 1})
		case frameFallthrough:
			for idx := f.caseIdx; idx < len(f.caseClauses); idx++ {
				cc, ok := f.caseClauses[idx].(*ast.CaseClause)
				if !ok {
					break
				}
				checkStmts(cc.Body, task.frameIdx-1)
				if stmtListExitsEarly(info, cc.Body) {
					break
				}
				if caseClauseEndsWithFallthrough(cc.Body) && idx+1 < len(f.caseClauses) {
					continue
				}
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
				break
			}
		}
	}
	return hasDirect, !hasDirect && hasClosure
}

func (c *postUseCollector) collectStmtListAtFrame(stmts []ast.Stmt, dominates bool, state *postFlowState, frameIdx int) bool {
	saved := c.currentFrameIdx
	c.currentFrameIdx = frameIdx
	res := c.collectStmtList(stmts, dominates, state)
	c.currentFrameIdx = saved
	return res
}

func (c *postUseCollector) propagateEnclosingFrames(guardStmt *ast.IfStmt, trailing []ast.Stmt, state *postFlowState) {
	info := c.ctx.pkg.TypesInfo
	frames := c.ctx.enclosingFrames
	fallthroughStates := make([][]*postFlowState, len(frames))
	breakStates := make([][]*postFlowState, len(frames))
	continueStates := make([][]*postFlowState, len(frames))

	drainEscaping := func(maxBreakIdx, maxContIdx int) {
		for _, br := range c.escapingBreaks {
			if idx := resolveEnclosingBreakFrame(frames, br.originFrameIdx, br.label); idx >= 0 && idx <= maxBreakIdx && stateCanContinueEnclosing(br.state) {
				breakStates[idx] = append(breakStates[idx], br.state)
			}
		}
		c.escapingBreaks = nil
		for _, ct := range c.escapingContinues {
			if idx := resolveEnclosingContinueFrame(frames, ct.originFrameIdx, ct.label); idx >= 0 && idx <= maxContIdx && stateCanContinueEnclosing(ct.state) {
				continueStates[idx] = append(continueStates[idx], ct.state)
			}
		}
		c.escapingContinues = nil
	}

	if stateCanContinueEnclosing(state) && !stmtListExitsEarly(info, trailing) {
		fallthroughStates[len(frames)-1] = append(fallthroughStates[len(frames)-1], state.clone())
	}
	drainEscaping(len(frames)-1, len(frames)-1)

	// Walk enclosing frames strictly from innermost to outermost so every
	// post-guard path arriving at the same continuation frame (fallthrough,
	// escaping break, or escaping continue) is joined via joinPostFlowStates
	// before walking that frame's statements or propagating outward.
	for frameIdx := len(frames) - 1; frameIdx >= 0; frameIdx-- {
		f := frames[frameIdx]
		switch f.kind {
		case frameTrailing:
			if len(fallthroughStates[frameIdx]) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, fallthroughStates[frameIdx])
			c.collectStmtListAtFrame(f.stmts, false, merged, frameIdx-1)
			drainEscaping(frameIdx-1, frameIdx-1)
			if frameIdx > 0 && stateCanContinueEnclosing(merged) && !stmtListExitsEarly(info, f.stmts) {
				fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
			}

		case frameIfBranch:
			if len(fallthroughStates[frameIdx]) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, fallthroughStates[frameIdx])
			siblings := evalOtherIfExits(c.ctx, f, guardStmt)
			c.mergeStateWithSiblingFacts(merged, siblings)
			if frameIdx > 0 && stateCanContinueEnclosing(merged) {
				fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
			}

		case frameSwitchCase:
			incoming := slices.Concat(fallthroughStates[frameIdx], breakStates[frameIdx])
			if len(incoming) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, incoming)
			siblings := evalOtherSwitchExits(c.ctx, f, guardStmt)
			c.mergeStateWithSiblingFacts(merged, siblings)
			if frameIdx > 0 && stateCanContinueEnclosing(merged) {
				fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
			}

		case frameSelectCase:
			incoming := slices.Concat(fallthroughStates[frameIdx], breakStates[frameIdx])
			if len(incoming) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, incoming)
			siblings := evalOtherSelectExits(c.ctx, f, guardStmt)
			c.mergeStateWithSiblingFacts(merged, siblings)
			if frameIdx > 0 && stateCanContinueEnclosing(merged) {
				fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
			}

		case frameFallthrough:
			if len(fallthroughStates[frameIdx]) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, fallthroughStates[frameIdx])
			for idx := f.caseIdx; idx < len(f.caseClauses); idx++ {
				cc, ok := f.caseClauses[idx].(*ast.CaseClause)
				if !ok {
					break
				}
				directEntry := evalFallthroughDirectEntry(f, idx)
				c.mergeStateWithSiblingFacts(merged, []map[pathID]ptrFacts{directEntry})
				c.collectStmtListAtFrame(cc.Body, false, merged, frameIdx-1)
				drainEscaping(frameIdx-1, frameIdx-1)
				if !stateCanContinueEnclosing(merged) || stmtListExitsEarly(info, cc.Body) {
					break
				}
				if caseClauseEndsWithFallthrough(cc.Body) && idx+1 < len(f.caseClauses) {
					continue
				}
				if frameIdx > 0 {
					fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
				}
				break
			}

		case frameLoop:
			// Phase A: join all back-edge paths (fallthrough + continue) and walk
			// the loop back-edge once before processing breaks out of this loop.
			backEdges := slices.Concat(fallthroughStates[frameIdx], continueStates[frameIdx])
			if len(backEdges) > 0 {
				backState := joinPostFlowStates(c.ctx.paths, backEdges)
				if exitState := c.propagateLoopBackEdge(guardStmt, backState, frameIdx); exitState != nil && frameIdx > 0 {
					fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], exitState)
				}
				// Allow breaks discovered on the back-edge to join into breakStates[frameIdx];
				// continues to frameIdx are dropped since this loop's back-edge already ran.
				drainEscaping(frameIdx, frameIdx-1)
			}
			// Phase B: join all break paths targeting this loop (including any
			// emitted during Phase A's back-edge walk) before forwarding outward.
			if len(breakStates[frameIdx]) > 0 {
				breakState := joinPostFlowStates(c.ctx.paths, breakStates[frameIdx])
				siblings := evalOtherLoopBreakExits(c.ctx, f, guardStmt)
				c.mergeStateWithSiblingFacts(breakState, siblings)
				if frameIdx > 0 && stateCanContinueEnclosing(breakState) {
					fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], breakState)
				}
			}
		}
	}
}

func loopHasGotoTargetLabel(loop ast.Node, scope *funcScopeInfo) bool {
	if loop == nil || scope == nil || !scope.hasGoto {
		return false
	}
	found := false
	ast.Inspect(loop, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		if lbl, isLbl := n.(*ast.LabeledStmt); isLbl && lbl.Label != nil && scope.isGotoTargetLabel(lbl.Label.Name) {
			found = true
			return false
		}
		return true
	})
	return found
}

func (c *postUseCollector) propagateLoopBackEdge(
	guardStmt *ast.IfStmt,
	state *postFlowState,
	frameIdx int,
) *postFlowState {
	f := c.ctx.enclosingFrames[frameIdx]
	if c.curScope != nil && c.curScope.hasGoto && loopHasGotoTargetLabel(f.loopNode, c.curScope) {
		c.sawUntrackedControlFlow = true
		return nil
	}

	info := c.ctx.pkg.TypesInfo
	otherPrePost, otherPostPost, otherBreaks := evalOtherLoopBackEdges(c.ctx, f, guardStmt)

	savedBackEdge := c.inLoopBackEdge
	savedStop := c.stopAtStmt
	defer func() {
		c.inLoopBackEdge = savedBackEdge
		c.stopAtStmt = savedStop
	}()

	var postLoopExit *postFlowState
	switch s := f.loopNode.(type) {
	case *ast.ForStmt:
		if s.Post != nil {
			c.mergeStateWithSiblingFacts(state, otherPrePost)
			c.inLoopBackEdge = true
			if state.allStopped() {
				c.recordSkippedUseReason([]ast.Stmt{s.Post}, state)
			} else {
				c.collectStmt(s.Post, false, state)
			}
			c.inLoopBackEdge = savedBackEdge
			if !stateCanContinueEnclosing(state) {
				return nil
			}
		}

		headerSiblings := make([]map[pathID]ptrFacts, 0, 1+len(otherPostPost))
		headerSiblings = append(headerSiblings, f.preLoopFacts)
		headerSiblings = append(headerSiblings, otherPostPost...)
		c.mergeStateWithSiblingFacts(state, headerSiblings)

		c.inLoopBackEdge = true
		var condTrueState, condFalseState *postFlowState
		if s.Cond != nil {
			if c.shouldStopCollecting(false, state) {
				c.recordSkippedExprUseReason(s.Cond, state)
				condTrueState = state.clone()
				condFalseState = state.clone()
			} else {
				condTrueState, condFalseState = c.evalPostCond(state, s.Cond, true, false, true)
			}
		} else {
			condTrueState = state.clone()
			condFalseState = state.clone()
		}

		alwaysEnters := s.Cond == nil
		if !alwaysEnters {
			if val, isConst := boolConstValue(info, s.Cond); isConst && val {
				alwaysEnters = true
			}
		}
		if !alwaysEnters && stateCanContinueEnclosing(condFalseState) {
			exitState := condFalseState.clone()
			c.mergeStateWithSiblingFacts(exitState, otherBreaks)
			if stateCanContinueEnclosing(exitState) {
				postLoopExit = exitState
			}
		}

		if s.Body != nil && stateCanContinueEnclosing(condTrueState) {
			c.stopAtStmt = guardStmt
			c.collectStmtListAtFrame(s.Body.List, false, condTrueState, frameIdx)
		}

	case *ast.RangeStmt:
		// Post-loop exit after finishing range iterations.
		exitState := state.clone()
		exitSiblings := make([]map[pathID]ptrFacts, 0, 1+len(otherPostPost)+len(otherBreaks))
		exitSiblings = append(exitSiblings, f.preLoopFacts)
		exitSiblings = append(exitSiblings, otherPostPost...)
		exitSiblings = append(exitSiblings, otherBreaks...)
		c.mergeStateWithSiblingFacts(exitState, exitSiblings)
		if stateCanContinueEnclosing(exitState) {
			postLoopExit = exitState
		}

		rangeValAllNonNil := c.isRangeSourceAllElemsNonNil(s.X, state.nonNilPaths, state.allElemsNonNil)
		c.applyRangeHeaderInvalidation(s, state, rangeValAllNonNil)
		for _, l := range []ast.Expr{s.Key, s.Value} {
			if l == nil {
				continue
			}
			rhsNonNil := rangeValAllNonNil && l == s.Value
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.stopped && !a.isLiveStoppedForJoin() {
					continue
				}
				if lhsInvalidatesPath(info, l, a.path) {
					rawWrite := !rhsNonNil || !exprMatchesPath(info, l, a.path)
					if !a.stopped {
						a.stopped = true
						a.stopReason = aliasStoppedByReassign
					}
					a.reassignedRaw = rawWrite
				}
			}
		}
		if rangeValAllNonNil && s.Value != nil {
			if vp, st := resolveGuardPath(info, s.Value); st == pathOK {
				vid := c.ctx.paths.intern(vp)
				state.nonNilPaths[vid] = true
				state.indepNonNil[vid] = true
				delete(state.knownNilPaths, vid)
			}
		}

		rangeIter0 := buildRangeIter0BodyFacts(c.ctx, s, f.preLoopFacts)
		bodySiblings := make([]map[pathID]ptrFacts, 0, 1+len(otherPostPost))
		bodySiblings = append(bodySiblings, rangeIter0)
		bodySiblings = append(bodySiblings, otherPostPost...)
		c.mergeStateWithSiblingFacts(state, bodySiblings)

		c.inLoopBackEdge = true
		c.stopAtStmt = guardStmt
		if s.Key != nil {
			if state.allStopped() {
				c.recordSkippedExprUseReason(s.Key, state)
			} else {
				c.collectExpr(s.Key, true, false, state, false)
			}
		}
		if s.Body != nil && stateCanContinueEnclosing(state) {
			c.collectStmtListAtFrame(s.Body.List, false, state, frameIdx)
		}
	}
	return postLoopExit
}

func (c *postUseCollector) mergeStateWithSiblingFacts(state *postFlowState, siblingEdges []map[pathID]ptrFacts) {
	if state == nil || len(siblingEdges) == 0 {
		return
	}
	ctx := c.ctx
	for _, sf := range siblingEdges {
		for i := range state.aliases {
			a := &state.aliases[i]
			if a.stopped {
				continue
			}
			if !isPathGuaranteedSafe(ctx, a.path, sf) {
				a.stopped = true
				a.stopReason = aliasStoppedByUnguardedSibling
				continue
			}
			for j, pref := range a.prefixes {
				if a.prefixSafe[j] && !isPathGuaranteedSafe(ctx, pref, sf) {
					a.prefixSafe[j] = false
				}
			}
		}

		sfNonNil := make(map[pathID]bool, len(sf))
		sfIndep := make(map[pathID]bool, len(sf))
		sfKnownNil := make(map[pathID]bool)
		sfAllElems := make(map[pathID]bool)
		var sfErrLinks map[pathID]*types.Var
		for id, pf := range sf {
			if isProvenNonNil(pf) {
				sfNonNil[id] = true
				sfIndep[id] = true
			}
			if pf.knownNil {
				sfKnownNil[id] = true
			}
			if pf.allElemsNonNil {
				sfAllElems[id] = true
			}
			if pf.fromErrVar != nil {
				if sfErrLinks == nil {
					sfErrLinks = make(map[pathID]*types.Var)
				}
				sfErrLinks[id] = pf.fromErrVar
			}
			if len(pf.closureLits) > 0 {
				state.closures[id] = unionFuncLits(state.closures[id], pf.closureLits)
			}
			if len(pf.addrTargets) > 0 {
				state.addrAliases[id] = unionPathIDs(state.addrAliases[id], pf.addrTargets)
			}
		}
		for id := range state.nonNilPaths {
			if !sfNonNil[id] && isPathGuaranteedSafe(ctx, ctx.paths.get(id), sf) {
				sfNonNil[id] = true
			}
		}
		for id := range state.indepNonNil {
			if !sfIndep[id] && isPathGuaranteedSafe(ctx, ctx.paths.get(id), sf) {
				sfIndep[id] = true
			}
		}

		sfBoolLinks := factsBoolNilLinks(ctx.paths, sf)
		state.boolNilLinks = joinBoolNilLinkMaps(ctx.paths, state.boolNilLinks, sfBoolLinks, state.nonNilPaths, sfNonNil)
		state.errLinks = joinErrLinks(state.errLinks, sfErrLinks, state.nonNilPaths, sfNonNil)
		state.nonNilPaths = intersectNonNilPaths(state.nonNilPaths, sfNonNil)
		state.indepNonNil = intersectNonNilPaths(state.indepNonNil, sfIndep)
		state.knownNilPaths = intersectNonNilPaths(state.knownNilPaths, sfKnownNil)
		state.allElemsNonNil = intersectNonNilPaths(state.allElemsNonNil, sfAllElems)
		state.eqAliases = intersectEqPartitions(state.eqAliases, eqPartitionFromFacts(sf))
	}
}

func runFactsOnlyPruned(ctx *fileGuardCtx, guardStmt *ast.IfStmt, fn func()) {
	savedFactsOnly := ctx.factsOnly
	savedPrune := ctx.pruneGuard
	savedFrames := ctx.enclosingFrames
	savedBreaks := ctx.breakStack
	savedConts := ctx.continueStack
	savedLoops := ctx.activeLoops
	savedReturns := ctx.returnExitFacts
	savedDefers := ctx.iifeDeferCalls
	savedRecoverDefer := ctx.iifeHasRecoverDefer
	savedExplicitRecover := ctx.iifeHasExplicitRecover

	ctx.factsOnly = true
	ctx.pruneGuard = guardStmt
	ctx.enclosingFrames = nil
	ctx.breakStack = nil
	ctx.continueStack = nil
	ctx.activeLoops = make(map[ast.Node]bool)
	ctx.returnExitFacts = nil
	ctx.iifeDeferCalls = nil
	ctx.iifeHasRecoverDefer = false
	ctx.iifeHasExplicitRecover = false

	fn()

	ctx.factsOnly = savedFactsOnly
	ctx.pruneGuard = savedPrune
	ctx.enclosingFrames = savedFrames
	ctx.breakStack = savedBreaks
	ctx.continueStack = savedConts
	ctx.activeLoops = savedLoops
	ctx.returnExitFacts = savedReturns
	ctx.iifeDeferCalls = savedDefers
	ctx.iifeHasRecoverDefer = savedRecoverDefer
	ctx.iifeHasExplicitRecover = savedExplicitRecover
}

func evalOtherIfExits(ctx *fileGuardCtx, f enclosingFrame, guardStmt *ast.IfStmt) []map[pathID]ptrFacts {
	var exits []map[pathID]ptrFacts
	runFactsOnlyPruned(ctx, guardStmt, func() {
		thenFacts, elseFacts := evalCondFacts(ctx, f.entryFacts, f.ifStmt.Cond)
		if f.ifStmt.Body != nil {
			thenOut, thenExited := scanStmtListGuards(ctx, f.ifStmt.Body.List, thenFacts)
			if !thenExited {
				exits = append(exits, thenOut)
			}
		} else {
			exits = append(exits, thenFacts)
		}

		if f.ifStmt.Else == nil {
			exits = append(exits, elseFacts)
		} else {
			elseOut, elseExited := scanNestedStmtGuards(ctx, f.ifStmt.Else, elseFacts)
			if !elseExited {
				exits = append(exits, elseOut)
			}
		}
	})
	return exits
}

func evalOtherSwitchExits(ctx *fileGuardCtx, f enclosingFrame, guardStmt *ast.IfStmt) []map[pathID]ptrFacts {
	var exits []map[pathID]ptrFacts
	runFactsOnlyPruned(ctx, guardStmt, func() {
		col := &loopBreakCollector{}
		ctx.breakStack = []breakTarget{{label: f.label, collector: col}}
		caseExits, remaining, hasDefault := scanCaseClauses(ctx, f.caseClauses, maps.Clone(f.swBaseFacts), f.swTag, f.refineConds, f.switchNode, f.label)
		exits = append(exits, caseExits...)
		exits = append(exits, col.breakFacts...)
		if !hasDefault {
			exits = append(exits, remaining)
		}
	})
	return exits
}

func evalFallthroughDirectEntry(f enclosingFrame, caseIdx int) map[pathID]ptrFacts {
	if caseIdx < 0 || caseIdx >= len(f.caseClauses) {
		return f.swBaseFacts
	}
	cc, ok := f.caseClauses[caseIdx].(*ast.CaseClause)
	if !ok {
		return f.swBaseFacts
	}
	if len(cc.List) == 0 {
		if f.refineConds {
			return f.swRemaining
		}
		return f.swBaseFacts
	}
	if f.refineConds && f.caseEntries[caseIdx] != nil {
		return f.caseEntries[caseIdx]
	}
	return f.swBaseFacts
}

func evalOtherSelectExits(ctx *fileGuardCtx, f enclosingFrame, guardStmt *ast.IfStmt) []map[pathID]ptrFacts {
	if f.selectStmt == nil || f.selectStmt.Body == nil {
		return nil
	}
	var exits []map[pathID]ptrFacts
	runFactsOnlyPruned(ctx, guardStmt, func() {
		col := &loopBreakCollector{}
		ctx.breakStack = []breakTarget{{label: f.label, collector: col}}
		commExits := scanCommClauses(ctx, f.selectStmt.Body.List, maps.Clone(f.selBaseFacts), f.selectStmt, f.label)
		exits = append(exits, commExits...)
		exits = append(exits, col.breakFacts...)
	})
	return exits
}

func buildForIterBodyFacts(ctx *fileGuardCtx, s *ast.ForStmt, headFacts map[pathID]ptrFacts) map[pathID]ptrFacts {
	if s.Cond != nil {
		if exprMayPanic(ctx.pkg.TypesInfo, s.Cond) {
			ctx.recordExplicitRecoverPrePanic(headFacts)
		}
		out, _ := evalCondFacts(ctx, headFacts, s.Cond)
		return out
	}
	return maps.Clone(headFacts)
}

func invalidateRangeHeaderTarget(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs ast.Expr) {
	if lhs == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	recordUnconditionalDerefs(ctx, facts, lhs)
	applyClosureCallsInExpr(ctx, facts, lhs, callSiteNormal)
	invalidateAddrTakenVars(ctx, facts, lhs, addrEscapeNone)
	preEq := eqPartitionFromFacts(facts)
	switch ul := unwrapParens(lhs).(type) {
	case *ast.Ident:
		if ul.Name != "_" {
			if v, ok := info.ObjectOf(ul).(*types.Var); ok {
				invalidateVarAndDerivedPaths(ctx, facts, v)
			}
		}
	case *ast.SelectorExpr:
		lp, lpOK := decomposePath(info, ul)
		if lpOK == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
		}
		if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
			invalidateFieldAliases(ctx, facts, ul, nil, false, false)
		}
		if lpOK == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
			for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, lp) {
				deleteFact(facts, ctx.paths.intern(wt))
			}
		}
	case *ast.IndexExpr:
		lp, lpOK := decomposePath(info, ul)
		if lpOK == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
		} else if base, bst := decomposePath(info, ul.X); bst == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, base)
		}
		if base, st := decomposePath(info, ul.X); st == pathOK {
			writtenKey, hasConstKey := constantIndexKey(info, ul.Index)
			invalidateIndexedSiblings(ctx, facts, base, writtenKey, hasConstKey, false, false)
		}
		if lpOK == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
			for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, lp) {
				if isPtrOrMapType(wt.typ) && hasElemsZeroNilPrefix(ctx, wt, facts) {
					resetFact(facts, ctx.paths.intern(wt), ptrFacts{zeroElemOverwritten: true})
				} else {
					deleteFact(facts, ctx.paths.intern(wt))
				}
			}
		}
	case *ast.StarExpr:
		invalidateStarWritePaths(ctx, facts, ul, nil, false, false)
	}
}

func buildRangeIter0BodyFacts(ctx *fileGuardCtx, s *ast.RangeStmt, preLoopFacts map[pathID]ptrFacts) map[pathID]ptrFacts {
	out := maps.Clone(preLoopFacts)
	applyRangeMapEntryNonNil(ctx, s, out)
	if assignLHSMayPanic(ctx.pkg.TypesInfo, s.Key) || assignLHSMayPanic(ctx.pkg.TypesInfo, s.Value) {
		ctx.recordExplicitRecoverPrePanic(out)
	}
	invalidateRangeHeaderTarget(ctx, out, s.Key)
	invalidateRangeHeaderTarget(ctx, out, s.Value)
	applyRangeValueCompositeLitFacts(ctx, s, preLoopFacts, out)
	return out
}

func buildRangeBackEdgeBodyFacts(ctx *fileGuardCtx, s *ast.RangeStmt, preLoopFacts, edge map[pathID]ptrFacts) map[pathID]ptrFacts {
	out := maps.Clone(edge)
	if assignLHSMayPanic(ctx.pkg.TypesInfo, s.Key) || assignLHSMayPanic(ctx.pkg.TypesInfo, s.Value) {
		ctx.recordExplicitRecoverPrePanic(out)
	}
	invalidateRangeHeaderTarget(ctx, out, s.Key)
	invalidateRangeHeaderTarget(ctx, out, s.Value)
	applyRangeValueCompositeLitFacts(ctx, s, preLoopFacts, out)
	return out
}

func slicesEqualAsSet[T comparable](a, b []T) bool {
	if len(a) != len(b) {
		return false
	}
	for _, x := range a {
		if !slices.Contains(b, x) {
			return false
		}
	}
	return true
}

func boolBranchFactsEqual(a, b boolBranchFacts) bool {
	return slices.Equal(a.nonNil, b.nonNil) &&
		slices.Equal(a.knownNil, b.knownNil) &&
		slicesEqualAsSet(a.errNil, b.errNil) &&
		slicesEqualAsSet(a.errorsAs, b.errorsAs)
}

func boolGuardLinksEqual(a, b *boolGuardLink) bool {
	if a.isEmpty() && b.isEmpty() {
		return true
	}
	if a.isEmpty() || b.isEmpty() {
		return false
	}
	return boolBranchFactsEqual(a.whenTrue, b.whenTrue) &&
		boolBranchFactsEqual(a.whenFalse, b.whenFalse)
}

func segsSliceEqual(a, b []pathSeg) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !a[i].equal(b[i]) {
			return false
		}
	}
	return true
}

func eqPeerDivergedEqual(a, b []eqPeerDiverged) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].peer != b[i].peer || len(a[i].suffixes) != len(b[i].suffixes) {
			return false
		}
		for _, sa := range a[i].suffixes {
			matched := false
			for _, sb := range b[i].suffixes {
				if segsSliceEqual(sa, sb) {
					matched = true
					break
				}
			}
			if !matched {
				return false
			}
		}
	}
	return true
}

func ptrFactsEqual(a, b ptrFacts) bool {
	return a.nonNilOrigin == b.nonNilOrigin &&
		a.fromErrVar == b.fromErrVar &&
		a.fromAsTypeOk == b.fromAsTypeOk &&
		a.fromCommaOk == b.fromCommaOk &&
		a.errGuarded == b.errGuarded &&
		a.errorsAsGuarded == b.errorsAsGuarded &&
		a.nilGuarded == b.nilGuarded &&
		a.inheritedNonNil == b.inheritedNonNil &&
		a.dereferenced == b.dereferenced &&
		a.knownNil == b.knownNil &&
		a.localNilEvidence == b.localNilEvidence &&
		a.originExported == b.originExported &&
		a.accumulatedDepth == b.accumulatedDepth &&
		a.allElemsNonNil == b.allElemsNonNil &&
		a.elemsZeroNilEvidence == b.elemsZeroNilEvidence &&
		a.zeroElemOverwritten == b.zeroElemOverwritten &&
		boolGuardLinksEqual(a.boolLink, b.boolLink) &&
		slicesEqualAsSet(a.closureLits, b.closureLits) &&
		slicesEqualAsSet(a.addrTargets, b.addrTargets) &&
		slicesEqualAsSet(a.methodRecvPaths, b.methodRecvPaths) &&
		slices.Equal(a.eqAliases, b.eqAliases) &&
		eqPeerDivergedEqual(a.eqDiverged, b.eqDiverged)
}

func factsEqual(a, b map[pathID]ptrFacts) bool {
	if len(a) != len(b) {
		return false
	}
	for id, pa := range a {
		pb, ok := b[id]
		if !ok || !ptrFactsEqual(pa, pb) {
			return false
		}
	}
	return true
}

const maxLoopFactsPasses = 4

type collectorLenSnap struct {
	col *loopBreakCollector
	n   int
}

func snapshotStackCollectors(stack []breakTarget) []collectorLenSnap {
	var snaps []collectorLenSnap
	for _, bt := range stack {
		if bt.collector != nil {
			snaps = append(snaps, collectorLenSnap{col: bt.collector, n: len(bt.collector.breakFacts)})
		}
	}
	return snaps
}

func restoreStackCollectors(snaps []collectorLenSnap) {
	for _, sn := range snaps {
		sn.col.breakFacts = sn.col.breakFacts[:sn.n]
	}
}

// evalLoopBodyPasses computes back-edge (pre-Post, post-Post), break-edge, and
// converged body-entry facts for a ForStmt or RangeStmt by walking its body in
// factsOnly mode. When already inside a factsOnly walk, ctx.pruneGuard and any
// enclosing break/continue collectors are preserved so nested loops respect
// guard pruning and labeled outer breaks/continues.
func evalLoopBodyPasses(
	ctx *fileGuardCtx,
	loopNode ast.Node,
	label string,
	preLoopFacts map[pathID]ptrFacts,
) (prePost, postPost, breaks []map[pathID]ptrFacts, convergedSeed map[pathID]ptrFacts) {
	var body *ast.BlockStmt
	var forStmt *ast.ForStmt
	var rangeStmt *ast.RangeStmt
	var iter0 map[pathID]ptrFacts

	switch s := loopNode.(type) {
	case *ast.ForStmt:
		forStmt = s
		body = s.Body
		iter0 = buildForIterBodyFacts(ctx, s, preLoopFacts)
	case *ast.RangeStmt:
		rangeStmt = s
		body = s.Body
		iter0 = buildRangeIter0BodyFacts(ctx, s, preLoopFacts)
	default:
		return nil, nil, nil, maps.Clone(preLoopFacts)
	}
	if body == nil {
		return nil, nil, nil, iter0
	}

	savedFactsOnly := ctx.factsOnly
	savedFrames := ctx.enclosingFrames
	savedReturns := ctx.returnExitFacts
	savedDefers := ctx.iifeDeferCalls
	savedRecoverDefer := ctx.iifeHasRecoverDefer
	savedExplicitRecover := ctx.iifeHasExplicitRecover
	savedPrune := ctx.pruneGuard
	savedBreaks := ctx.breakStack
	savedConts := ctx.continueStack
	savedLoops := ctx.activeLoops

	ctx.factsOnly = true
	ctx.enclosingFrames = nil
	if !savedFactsOnly {
		ctx.returnExitFacts = nil
		ctx.iifeDeferCalls = nil
		ctx.iifeHasRecoverDefer = false
		ctx.iifeHasExplicitRecover = false
		ctx.pruneGuard = nil
		ctx.breakStack = nil
		ctx.continueStack = nil
		ctx.activeLoops = make(map[ast.Node]bool)
	} else if ctx.activeLoops == nil {
		ctx.activeLoops = make(map[ast.Node]bool)
	}
	defer func() {
		ctx.factsOnly = savedFactsOnly
		ctx.enclosingFrames = savedFrames
		ctx.returnExitFacts = savedReturns
		ctx.iifeDeferCalls = savedDefers
		if !savedFactsOnly {
			ctx.iifeHasRecoverDefer = savedRecoverDefer
			ctx.iifeHasExplicitRecover = savedExplicitRecover
		}
		ctx.pruneGuard = savedPrune
		ctx.breakStack = savedBreaks
		ctx.continueStack = savedConts
		ctx.activeLoops = savedLoops
	}()

	outerBreakSnaps := snapshotStackCollectors(ctx.breakStack)
	outerContSnaps := snapshotStackCollectors(ctx.continueStack)
	outerReturnLen := 0
	if ctx.returnExitFacts != nil {
		outerReturnLen = len(*ctx.returnExitFacts)
	}
	outerDeferLen := 0
	if ctx.iifeDeferCalls != nil {
		outerDeferLen = len(*ctx.iifeDeferCalls)
	}

	runPass := func(seed map[pathID]ptrFacts) (pPre, pPost, pBreaks []map[pathID]ptrFacts) {
		restoreStackCollectors(outerBreakSnaps)
		restoreStackCollectors(outerContSnaps)
		if ctx.returnExitFacts != nil {
			*ctx.returnExitFacts = (*ctx.returnExitFacts)[:outerReturnLen]
		}
		if ctx.iifeDeferCalls != nil {
			*ctx.iifeDeferCalls = (*ctx.iifeDeferCalls)[:outerDeferLen]
		}
		breakCol := &loopBreakCollector{}
		contCol := &loopBreakCollector{}
		ctx.breakStack = append(ctx.breakStack, breakTarget{label: label, collector: breakCol})
		ctx.continueStack = append(ctx.continueStack, breakTarget{label: label, collector: contCol})
		prevActive := ctx.activeLoops[loopNode]
		ctx.activeLoops[loopNode] = true

		endFacts, exited := scanStmtListGuards(ctx, body.List, maps.Clone(seed))

		if prevActive {
			ctx.activeLoops[loopNode] = true
		} else {
			delete(ctx.activeLoops, loopNode)
		}
		ctx.continueStack = ctx.continueStack[:len(ctx.continueStack)-1]
		ctx.breakStack = ctx.breakStack[:len(ctx.breakStack)-1]

		pPre = append(pPre, contCol.breakFacts...)
		if !exited {
			pPre = append(pPre, endFacts)
		}
		pBreaks = breakCol.breakFacts
		if forStmt != nil && forStmt.Post != nil {
			postMayPanic := simpleStmtMayPanic(ctx.pkg.TypesInfo, forStmt.Post)
			for _, edge := range pPre {
				if postMayPanic {
					ctx.recordExplicitRecoverPrePanic(edge)
				}
				afterPost := maps.Clone(edge)
				updateFactsForSimpleStmt(ctx, afterPost, forStmt.Post)
				pPost = append(pPost, afterPost)
			}
		} else {
			pPost = pPre
		}
		return pPre, pPost, pBreaks
	}

	seed := maps.Clone(iter0)
	for pass := range maxLoopFactsPasses {
		prevRecover := ctx.iifeHasRecoverDefer
		prevExplicit := ctx.iifeHasExplicitRecover
		prePost, postPost, breaks = runPass(seed)
		recoverFlipped := (!prevRecover && ctx.iifeHasRecoverDefer) || (!prevExplicit && ctx.iifeHasExplicitRecover)
		if len(postPost) == 0 {
			return prePost, postPost, breaks, seed
		}
		nextSeed := maps.Clone(iter0)
		for _, edge := range postPost {
			var nextEntry map[pathID]ptrFacts
			if forStmt != nil {
				nextEntry = buildForIterBodyFacts(ctx, forStmt, edge)
			} else {
				nextEntry = buildRangeBackEdgeBodyFacts(ctx, rangeStmt, preLoopFacts, edge)
			}
			nextSeed = joinFacts(ctx.paths, nextSeed, nextEntry)
		}
		if factsEqual(seed, nextSeed) && !recoverFlipped {
			return prePost, postPost, breaks, seed
		}
		seed = nextSeed
		if pass == maxLoopFactsPasses-1 {
			widened := maps.Clone(seed)
			if forStmt != nil {
				invalidateMutatedVars(ctx, widened, forStmt.Cond)
				invalidateMutatedVars(ctx, widened, forStmt.Post)
				invalidateMutatedVars(ctx, widened, forStmt.Body)
			} else {
				invalidateMutatedVars(ctx, widened, rangeStmt)
			}
			prePost, postPost, breaks = runPass(widened)
			return prePost, postPost, breaks, widened
		}
	}
	return prePost, postPost, breaks, seed
}

func evalForLoopFacts(
	ctx *fileGuardCtx,
	s *ast.ForStmt,
	label string,
	preLoopFacts map[pathID]ptrFacts,
) (loopHeadFacts, exitFacts map[pathID]ptrFacts, exitsEarly bool) {
	info := ctx.pkg.TypesInfo
	if s.Cond != nil {
		if val, isConst := boolConstValue(info, s.Cond); isConst && !val {
			head := maps.Clone(preLoopFacts)
			_, exit := evalCondFacts(ctx, preLoopFacts, s.Cond)
			return head, exit, false
		}
	}

	alwaysEnters := s.Cond == nil
	if !alwaysEnters {
		if val, isConst := boolConstValue(info, s.Cond); isConst && val {
			alwaysEnters = true
		}
	}

	if s.Body == nil {
		head := maps.Clone(preLoopFacts)
		if alwaysEnters {
			trueFacts, _ := evalCondFacts(ctx, preLoopFacts, s.Cond)
			return head, trueFacts, true
		}
		_, exit := evalCondFacts(ctx, preLoopFacts, s.Cond)
		return head, exit, false
	}

	_, postPost, breaks, _ := evalLoopBodyPasses(ctx, s, label, preLoopFacts)

	convergedHead := maps.Clone(preLoopFacts)
	for _, edge := range postPost {
		convergedHead = joinFacts(ctx.paths, convergedHead, edge)
	}

	var exitEdges []map[pathID]ptrFacts
	if !alwaysEnters {
		addCondFalse := func(head map[pathID]ptrFacts) {
			_, out := evalCondFacts(ctx, head, s.Cond)
			exitEdges = append(exitEdges, out)
		}
		addCondFalse(preLoopFacts)
		for _, edge := range postPost {
			addCondFalse(edge)
		}
	}
	exitEdges = append(exitEdges, breaks...)
	if len(exitEdges) == 0 {
		return convergedHead, convergedHead, true
	}
	merged := exitEdges[0]
	for _, next := range exitEdges[1:] {
		merged = joinFacts(ctx.paths, merged, next)
	}
	return convergedHead, merged, false
}

func evalRangeLoopFacts(
	ctx *fileGuardCtx,
	s *ast.RangeStmt,
	label string,
	preLoopFacts map[pathID]ptrFacts,
) (bodyHeadFacts, exitFacts map[pathID]ptrFacts) {
	_, postPost, breaks, bodyHeadFacts := evalLoopBodyPasses(ctx, s, label, preLoopFacts)
	exitEdges := make([]map[pathID]ptrFacts, 0, 1+len(postPost)+len(breaks))
	exitEdges = append(exitEdges, maps.Clone(preLoopFacts))
	exitEdges = append(exitEdges, postPost...)
	exitEdges = append(exitEdges, breaks...)
	merged := exitEdges[0]
	for _, next := range exitEdges[1:] {
		merged = joinFacts(ctx.paths, merged, next)
	}
	return bodyHeadFacts, merged
}

func evalOtherLoopBackEdges(
	ctx *fileGuardCtx,
	f enclosingFrame,
	guardStmt *ast.IfStmt,
) (prePost, postPost, breaks []map[pathID]ptrFacts) {
	runFactsOnlyPruned(ctx, guardStmt, func() {
		prePost, postPost, breaks, _ = evalLoopBodyPasses(ctx, f.loopNode, f.label, f.preLoopFacts)
	})
	return prePost, postPost, breaks
}

func evalOtherLoopBreakExits(ctx *fileGuardCtx, f enclosingFrame, guardStmt *ast.IfStmt) []map[pathID]ptrFacts {
	info := ctx.pkg.TypesInfo
	_, otherPostPost, otherBreaks := evalOtherLoopBackEdges(ctx, f, guardStmt)
	var exits []map[pathID]ptrFacts
	exits = append(exits, otherBreaks...)

	switch s := f.loopNode.(type) {
	case *ast.ForStmt:
		alwaysEnters := s.Cond == nil
		if !alwaysEnters {
			if val, isConst := boolConstValue(info, s.Cond); isConst && val {
				alwaysEnters = true
			}
		}
		if !alwaysEnters {
			addCondFalse := func(head map[pathID]ptrFacts) {
				_, out := evalCondFacts(ctx, head, s.Cond)
				exits = append(exits, out)
			}
			addCondFalse(f.preLoopFacts)
			for _, edge := range otherPostPost {
				addCondFalse(edge)
			}
		}
	case *ast.RangeStmt:
		exits = append(exits, maps.Clone(f.preLoopFacts))
		exits = append(exits, otherPostPost...)
	}
	return exits
}

func condHasNilEql(info *types.Info, expr ast.Expr) bool {
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if bin, ok := n.(*ast.BinaryExpr); ok && bin.Op == token.EQL {
			other := otherSideOfNil(info, bin)
			if other != nil && isPtrOrMapType(info.TypeOf(other)) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func otherSideOfNil(info *types.Info, bin *ast.BinaryExpr) ast.Expr {
	if isNilExpr(info, bin.Y) {
		return unwrapParens(bin.X)
	}
	if isNilExpr(info, bin.X) {
		return unwrapParens(bin.Y)
	}
	return nil
}
