package corpus

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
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
// (may-fact), stored bool-guard links, and must-equal copy-alias
// equivalence-class peers tracked for a path within a function.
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
	softNonNil           bool // true when non-nil is optimistic/policy-trusted (must not prune explicit nil checks)
	dereferenced         bool
	knownNil             bool
	localNilEvidence     bool
	allElemsNonNil       bool
	elemsZeroNilEvidence bool
	zeroElemOverwritten  bool
	knownLenPlusOne      int // 0 = unknown; n+1 = exact compile-time container len n >= 0
	closureLits          []*ast.FuncLit
	addrTargets          []pathID
	methodRecvPaths      []pathID
	sliceBases           []pathID         // may-alias underlying slice/array storage bases (unioned on join)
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
		!pf.softNonNil &&
		!pf.dereferenced &&
		!pf.knownNil &&
		!pf.localNilEvidence &&
		!pf.allElemsNonNil &&
		!pf.elemsZeroNilEvidence &&
		!pf.zeroElemOverwritten &&
		pf.knownLenPlusOne == 0 &&
		len(pf.closureLits) == 0 &&
		len(pf.addrTargets) == 0 &&
		len(pf.methodRecvPaths) == 0 &&
		len(pf.sliceBases) == 0 &&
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

// resolveEqCopyPath resolves a tracked pointer, map, slice, or struct-value
// path (depth <= maxTrackedPathDepth) eligible to participate in must-equal
// copy aliases, transparently unwrapping non-unsafe pointer-to-pointer
// conversions.
func resolveEqCopyPath(info *types.Info, expr ast.Expr) (guardPath, bool) {
	expr = unwrapTransparentPtrConv(info, expr)
	if expr == nil {
		return guardPath{}, false
	}
	if tv, ok := info.Types[expr]; ok && tv.IsType() {
		return guardPath{}, false
	}
	t := info.TypeOf(expr)
	if !isPtrOrMapType(t) && !isStructType(t) && !isSliceType(t) {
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
// prefix of length prefixSegLen) traverses at least one pointer, map, or slice
// indirection starting at that prefix and before the final written slot.
// When true, the write targets shared heap/map/backing-array storage
// (preserving prefix equality and propagating to live prefix aliases); when
// false, the write mutates a value-struct prefix in place (breaking prefix
// equality without propagating to struct-value copies).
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
	if isPtrOrMapType(prefixType) || isSliceType(prefixType) {
		return true
	}
	for i := prefixSegLen; i < len(gp.segs)-1; i++ {
		if isPtrOrMapType(gp.segTypes[i]) || isSliceType(gp.segTypes[i]) {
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
// to the same underlying map, slice header, or pointer-rooted container field
// via eq.
func expandContainerAliases(paths *pathTable, eq eqPartition, container guardPath) []guardPath {
	if container.root == nil {
		return nil
	}
	if paths == nil || eq.isEmpty() {
		return []guardPath{container}
	}
	if isSliceOrMapType(container.typ) {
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

func isArrayType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Array)
	return ok
}

func isArrayOrArrayPtrType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, ok := t.Underlying().(*types.Array); ok {
		return true
	}
	return isArrayPointer(t)
}

// unwrapSliceBaseExpr unwraps parentheses, nested SliceExprs (`s[:2][:1]`),
// slice type conversions, and `&arr` around an array, reporting whether at
// least one SliceExpr was unwrapped.
func unwrapSliceBaseExpr(info *types.Info, expr ast.Expr) (ast.Expr, bool) {
	sawSlice := false
	cur := unwrapParens(expr)
	for cur != nil {
		switch e := cur.(type) {
		case *ast.SliceExpr:
			sawSlice = true
			cur = unwrapParens(e.X)
			continue
		case *ast.UnaryExpr:
			if sawSlice && e.Op == token.AND && isArrayType(info.TypeOf(e.X)) {
				cur = unwrapParens(e.X)
				continue
			}
		case *ast.CallExpr:
			if len(e.Args) == 1 {
				if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && isSliceType(info.TypeOf(e)) && isSliceType(info.TypeOf(e.Args[0])) {
					cur = unwrapParens(e.Args[0])
					continue
				}
			}
		}
		break
	}
	return cur, sawSlice
}

func sliceBasesFromFacts(facts map[pathID]ptrFacts) map[pathID][]pathID {
	var out map[pathID][]pathID
	for id, pf := range facts {
		if len(pf.sliceBases) == 0 {
			continue
		}
		if out == nil {
			out = make(map[pathID][]pathID)
		}
		out[id] = pf.sliceBases
	}
	return out
}

func removeSliceBaseInFacts(facts map[pathID]ptrFacts, removed pathID) {
	if removed == 0 || len(facts) == 0 {
		return
	}
	for id, pf := range facts {
		if len(pf.sliceBases) == 0 || !slices.Contains(pf.sliceBases, removed) {
			continue
		}
		pf.sliceBases = removePathID(pf.sliceBases, removed)
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
}

func removeSliceBaseInMap(sliceBases map[pathID][]pathID, removed pathID) {
	if removed == 0 || len(sliceBases) == 0 {
		return
	}
	for id, bases := range sliceBases {
		if !slices.Contains(bases, removed) {
			continue
		}
		updated := removePathID(bases, removed)
		if len(updated) == 0 {
			delete(sliceBases, id)
		} else {
			sliceBases[id] = updated
		}
	}
}

func unionSliceBaseMaps(a, b map[pathID][]pathID) map[pathID][]pathID {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make(map[pathID][]pathID, len(a)+len(b))
	for id, bases := range a {
		if u := unionSortedPathIDs(bases, b[id]); len(u) > 0 {
			out[id] = u
		}
	}
	for id, bases := range b {
		if _, seen := a[id]; !seen && len(bases) > 0 {
			out[id] = slices.Clone(bases)
		}
	}
	return out
}

// expandSliceStorageAliases splits all containers sharing backing storage with
// container into:
//   - exact: must-equal container aliases (same element index mapping);
//   - mayAlias: sub-slices, array-slices, underlying bases, and sibling slices
//     whose element index offsets may differ from container.
func expandSliceStorageAliases(
	paths *pathTable,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	container guardPath,
	isInlineSliceExpr bool,
) (exact, mayAlias []guardPath) {
	if container.root == nil {
		return nil, nil
	}
	aliases := expandContainerAliases(paths, eq, container)
	if isInlineSliceExpr {
		mayAlias = aliases
	} else {
		exact = aliases
	}
	if paths == nil || len(sliceBases) == 0 {
		return exact, mayAlias
	}

	seedBases := make(map[pathID]bool, len(aliases)*2)
	addMayAlias := func(gp guardPath) {
		if gp.root == nil || containsGuardPath(exact, gp) || containsGuardPath(mayAlias, gp) {
			return
		}
		mayAlias = append(mayAlias, gp)
	}
	for _, c := range aliases {
		cid := paths.intern(c)
		if cid == 0 {
			continue
		}
		seedBases[cid] = true
		for _, bid := range sliceBases[cid] {
			seedBases[bid] = true
			if bgp := paths.get(bid); bgp.root != nil {
				for _, ba := range expandContainerAliases(paths, eq, bgp) {
					if baid := paths.intern(ba); baid != 0 {
						seedBases[baid] = true
					}
					addMayAlias(ba)
				}
			}
		}
	}

	// Reverse and sibling slice lookup: any tracked slice whose sliceBases
	// overlaps seedBases shares backing storage with container.
	for id, bases := range sliceBases {
		overlaps := false
		for _, bid := range bases {
			if seedBases[bid] {
				overlaps = true
				break
			}
			if bgp := paths.get(bid); bgp.root != nil {
				for _, ba := range expandContainerAliases(paths, eq, bgp) {
					if seedBases[paths.intern(ba)] {
						overlaps = true
						break
					}
				}
			}
			if overlaps {
				break
			}
		}
		if !overlaps {
			continue
		}
		if gp := paths.get(id); gp.root != nil {
			for _, ga := range expandContainerAliases(paths, eq, gp) {
				addMayAlias(ga)
			}
		}
	}
	return exact, mayAlias
}

// evalSliceBasesForRHS computes the sorted set of underlying slice/array
// storage base pathIDs that a slice-typed rhs expression may alias.
func evalSliceBasesForRHS(
	info *types.Info,
	paths *pathTable,
	preEq eqPartition,
	preSliceBases map[pathID][]pathID,
	rhs ast.Expr,
) []pathID {
	if rhs == nil || paths == nil || !isSliceType(info.TypeOf(rhs)) {
		return nil
	}
	var out []pathID
	addWithEqAndTransitive := func(gp guardPath) {
		for _, c := range expandContainerAliases(paths, preEq, gp) {
			cid := paths.intern(c)
			if cid != 0 {
				out = unionSortedPathIDs(out, []pathID{cid})
				if trans := preSliceBases[cid]; len(trans) > 0 {
					out = unionSortedPathIDs(out, trans)
				}
			}
		}
	}
	cur := unwrapParens(rhs)
	for cur != nil {
		if call, ok := cur.(*ast.CallExpr); ok && len(call.Args) == 1 {
			if tv, isT := info.Types[call.Fun]; isT && tv.IsType() && isSliceType(info.TypeOf(call)) && isSliceType(info.TypeOf(call.Args[0])) {
				cur = unwrapParens(call.Args[0])
				continue
			}
		}
		break
	}
	switch e := cur.(type) {
	case *ast.SliceExpr:
		baseExpr, _ := unwrapSliceBaseExpr(info, e)
		if bp, st := decomposePath(info, baseExpr); st == pathOK {
			addWithEqAndTransitive(bp)
		}
	case *ast.CallExpr:
		if bName, isBuiltin := resolveBuiltinCallName(info, e); isBuiltin && bName == "append" && len(e.Args) >= 1 {
			if sub := evalSliceBasesForRHS(info, paths, preEq, preSliceBases, e.Args[0]); len(sub) > 0 {
				out = unionSortedPathIDs(out, sub)
			}
			baseExpr, _ := unwrapSliceBaseExpr(info, e.Args[0])
			if bp, st := decomposePath(info, baseExpr); st == pathOK && (isSliceType(bp.typ) || isArrayOrArrayPtrType(bp.typ)) {
				addWithEqAndTransitive(bp)
			}
		}
	default:
		if sp, st := decomposePath(info, e); st == pathOK && isSliceType(sp.typ) {
			for _, c := range expandContainerAliases(paths, preEq, sp) {
				if cid := paths.intern(c); cid != 0 && len(preSliceBases[cid]) > 0 {
					out = unionSortedPathIDs(out, preSliceBases[cid])
				}
			}
		}
	}
	return out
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
	sliceBases map[pathID][]pathID,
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
		baseExpr, _ := unwrapSliceBaseExpr(info, idx.X)
		if base, bst := decomposePath(info, baseExpr); bst == pathOK {
			recordValueStructDivergenceInPartition(paths, eq, base)
		}
	}
	var exactContainers []guardPath
	var mayAliasContainers []guardPath
	var writtenConstKey string
	hasConstKey := false
	if idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr); isIdx {
		baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, idx.X)
		if base, st := decomposePath(info, baseExpr); st == pathOK {
			exactContainers, mayAliasContainers = expandSliceStorageAliases(paths, preEq, sliceBases, base, isInlineSlice)
			if !isInlineSlice {
				writtenConstKey, hasConstKey = constantIndexKey(info, idx.Index)
			}
		}
	} else if lp, st := decomposePath(info, lhs); st == pathOK && isArrayType(lp.typ) && len(sliceBases) > 0 {
		_, mayAliasContainers = expandSliceStorageAliases(paths, preEq, sliceBases, lp, false)
	}
	var toUnlink []pathID
	for id := range eq.peers {
		gp := paths.get(id)
		// Pass rhsNonNil=false so guaranteed non-nil may-alias writes still
		// break must-equal copy-alias links per Policy [R-COPY].
		// Value-struct field mutations are already recorded as per-suffix
		// divergence above without unlinking unaffected sibling fields.
		if lhsInvalidatesPath(info, lhs, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, nil, false, gp) ||
			pathInvalidatedByWriteTargets(gp, writeTargets) ||
			pathInvalidatedByIndexedContainerAliases(gp, exactContainers, writtenConstKey, hasConstKey) ||
			pathInvalidatedByIndexedContainerAliases(gp, mayAliasContainers, "", false) {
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

func killEqPartitionForContainerMutation(info *types.Info, paths *pathTable, call *ast.CallExpr, eq *eqPartition, sliceBases map[pathID][]pathID) {
	if eq == nil || eq.isEmpty() {
		return
	}
	preEq := eq.clone()
	var toUnlink []pathID
	for id := range eq.peers {
		if mapMutationCallMayInvalidateTargetWithEq(info, paths, preEq, sliceBases, call, paths.get(id)) {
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
	sliceBases map[pathID][]pathID,
	lhs []ast.Expr,
	target guardPath,
) bool {
	for _, l := range lhs {
		if lhsInvalidatesPath(info, l, target) ||
			lhsMutatesValueStructPrefix(info, l, target) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, l, nil, false, target) {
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
	sliceBases map[pathID][]pathID,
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
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, l, nil, false, dst) {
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
	sliceBases map[pathID][]pathID,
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
			isStructType(dst.typ) != isStructType(src.typ) ||
			isSliceType(dst.typ) != isSliceType(src.typ) {
			continue
		}
		if depthCheck != nil && (!depthCheck(src) || !depthCheck(dst)) {
			continue
		}
		if dstInvalidatedByOtherAssignLHS(info, scope, paths, preEq, sliceBases, lhs, i, dst) {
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
	sliceBases map[pathID][]pathID,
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
				if gp := paths.get(mid); gp.root != nil && !pathInvalidatedByAnyAssignLHS(info, scope, paths, preEq, sliceBases, lhs, gp) {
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

// isHardProvenNonNil reports whether pf carries an un-invalidated,
// pre-propagation hard flow-proven non-nil fact (Policy [R-COND]). Policy-
// trusted companion links (errGuarded/errorsAsGuarded), post-report-propagated
// dereferenced facts, and demoted optimistic non-nil facts return false and
// must NOT prune subsequent explicit nil checks.
func isHardProvenNonNil(pf ptrFacts) bool {
	if pf.softNonNil {
		return false
	}
	return pf.nonNilOrigin != "" || pf.nilGuarded || pf.inheritedNonNil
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
	joinedAllElemsNonNil := a.allElemsNonNil && b.allElemsNonNil
	joinedElemsZeroNil := a.elemsZeroNilEvidence || b.elemsZeroNilEvidence
	joinedZeroElemOverwritten := a.zeroElemOverwritten && b.zeroElemOverwritten
	joinedKnownLen := 0
	if a.knownLenPlusOne > 0 && a.knownLenPlusOne == b.knownLenPlusOne {
		joinedKnownLen = a.knownLenPlusOne
	}
	joinedClosures := unionFuncLits(a.closureLits, b.closureLits)
	joinedAddrs := unionPathIDs(a.addrTargets, b.addrTargets)
	joinedMethodRecvs := unionPathIDs(a.methodRecvPaths, b.methodRecvPaths)
	joinedSliceBases := unionSortedPathIDs(a.sliceBases, b.sliceBases)
	joinedEqAliases := intersectPathIDs(a.eqAliases, b.eqAliases)
	joinedEqDiverged := joinPeerDiverged(joinedEqAliases, a.eqDiverged, b.eqDiverged)
	aNonNil := isProvenNonNil(a)
	bNonNil := isProvenNonNil(b)
	if aNonNil && bNonNil {
		out := ptrFacts{
			dereferenced:         a.dereferenced && b.dereferenced,
			softNonNil:           !(isHardProvenNonNil(a) && isHardProvenNonNil(b)),
			allElemsNonNil:       joinedAllElemsNonNil,
			elemsZeroNilEvidence: joinedElemsZeroNil,
			zeroElemOverwritten:  joinedZeroElemOverwritten,
			knownLenPlusOne:      joinedKnownLen,
			closureLits:          joinedClosures,
			addrTargets:          joinedAddrs,
			methodRecvPaths:      joinedMethodRecvs,
			sliceBases:           joinedSliceBases,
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
		allElemsNonNil:       joinedAllElemsNonNil,
		elemsZeroNilEvidence: joinedElemsZeroNil,
		zeroElemOverwritten:  joinedZeroElemOverwritten,
		knownLenPlusOne:      joinedKnownLen,
		closureLits:          joinedClosures,
		addrTargets:          joinedAddrs,
		methodRecvPaths:      joinedMethodRecvs,
		sliceBases:           joinedSliceBases,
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
		a.softNonNil == b.softNonNil &&
		a.dereferenced == b.dereferenced &&
		a.knownNil == b.knownNil &&
		a.localNilEvidence == b.localNilEvidence &&
		a.allElemsNonNil == b.allElemsNonNil &&
		a.elemsZeroNilEvidence == b.elemsZeroNilEvidence &&
		a.zeroElemOverwritten == b.zeroElemOverwritten &&
		a.knownLenPlusOne == b.knownLenPlusOne &&
		boolGuardLinksEqual(a.boolLink, b.boolLink) &&
		slicesEqualAsSet(a.closureLits, b.closureLits) &&
		slicesEqualAsSet(a.addrTargets, b.addrTargets) &&
		slicesEqualAsSet(a.methodRecvPaths, b.methodRecvPaths) &&
		slicesEqualAsSet(a.sliceBases, b.sliceBases) &&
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
