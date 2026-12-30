package corpus

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
)

// linkDemotion tracks Policy [R-COND]/[R-JOIN] 3-bit link demotion state
// ({U, T, NT}) on must-equal and bool-stored links, joined by bitwise OR.
type linkDemotion uint8

const (
	linkUndemoted    linkDemotion = 1 << 0 // U: undemoted since creation
	linkTargeting    linkDemotion = 1 << 1 // T: demoted by a TargetingOp
	linkNonTargeting linkDemotion = 1 << 2 // NT: demoted by a NonTargetingOp
)

func (d linkDemotion) normalized() linkDemotion {
	if d == 0 {
		return linkUndemoted
	}
	return d
}

func (d linkDemotion) isDemoted() bool {
	return d&(linkTargeting|linkNonTargeting) != 0
}

func (d linkDemotion) mapNonTargeting() linkDemotion {
	d = d.normalized()
	if d&linkUndemoted != 0 {
		d = (d &^ linkUndemoted) | linkNonTargeting
	}
	return d
}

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
	demotion        linkDemotion
}

func (l *boolGuardLink) isEmpty() bool {
	return l == nil || (l.whenTrue.isEmpty() && l.whenFalse.isEmpty())
}

func (l *boolGuardLink) effectiveDemotion() linkDemotion {
	if l == nil {
		return linkUndemoted
	}
	return l.demotion.normalized()
}

func (l *boolGuardLink) withDemotion(d linkDemotion) *boolGuardLink {
	if l.isEmpty() {
		return nil
	}
	d = d.normalized()
	if l.effectiveDemotion() == d {
		return l
	}
	cp := *l
	cp.demotion = d
	return &cp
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
	if l == nil || l.isEmpty() {
		return nil
	}
	return &boolGuardLink{
		whenTrue:        l.whenFalse,
		whenFalse:       l.whenTrue,
		referencedPaths: l.referencedPaths,
		referencedVars:  l.referencedVars,
		demotion:        l.effectiveDemotion(),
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
		demotion:        linkUndemoted,
	}
}

func intersectTwoBoolGuardLinks(paths *pathTable, a, b *boolGuardLink) *boolGuardLink {
	if a.isEmpty() || b.isEmpty() {
		return nil
	}
	out := newBoolGuardLink(
		paths,
		intersectBoolBranchFacts(a.whenTrue, b.whenTrue),
		intersectBoolBranchFacts(a.whenFalse, b.whenFalse),
	)
	if out != nil {
		out.demotion = a.effectiveDemotion() | b.effectiveDemotion()
	}
	return out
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
	out := newBoolGuardLink(paths, joinSide(aT, bT), joinSide(aF, bF))
	if out != nil {
		switch {
		case !aLink.isEmpty() && !bLink.isEmpty():
			out.demotion = aLink.effectiveDemotion() | bLink.effectiveDemotion()
		case !aLink.isEmpty():
			out.demotion = aLink.effectiveDemotion()
		case !bLink.isEmpty():
			out.demotion = bLink.effectiveDemotion()
		}
	}
	return out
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
	out := newBoolGuardLink(paths, filterSide(link.whenTrue), filterSide(link.whenFalse))
	if out != nil {
		out.demotion = link.effectiveDemotion()
	}
	return out
}

const maxWrittenNilMaskElems = 16

// ptrFacts records dominating safety facts (must-facts), local nil-evidence
// (may-fact), stored bool-guard links, and must-equal copy-alias
// equivalence-class peers tracked for a path within a function.
type ptrFacts struct {
	nonNilOrigin            string
	fromErrVar              *types.Var
	fromAsTypeOk            *types.Var
	fromCommaOk             *types.Var
	boolLink                *boolGuardLink
	errGuarded              bool
	errorsAsGuarded         bool
	nilGuarded              bool
	inheritedNonNil         bool
	softNonNil              bool // true when non-nil is optimistic/policy-trusted (must not prune explicit nil checks)
	dereferenced            bool
	knownNil                bool
	localNilEvidence        bool
	allElemsHardNonNil      bool   // Phase 1a: every container element hard flow-proven non-nil (prunes == nil)
	allElemsSoftNonNil      bool   // Phase 1b: every container element optimistically/policy non-nil (non-pruning)
	elemsZeroNilEvidence    bool   // Phase 2 container-init zero/nil evidence (cleared by [R-COPY] triggers (a)-(e))
	elemsWrittenNilMask     uint16 // Phase 2 per-slot written nil-evidence for constant indices 0..15 (valid while knownLen <= 16)
	elemsOverflowWrittenNil bool   // Phase 2 written nil-evidence at unknown index, >=16, may-alias write, or after knownLen -> unknown/>16
	hasZeroedSpareCap       bool   // Phase 1a: true ONLY for tracked local make([]*T, len, cap) with spare zeroed cap
	localFreshContainer     bool   // true for unescaped local slice/map with unescaped fresh backing storage
	zeroElemOverwritten     bool
	knownLenPlusOne         int    // 0 = unknown; n+1 = exact compile-time container len n >= 0
	initConstIndices        uint64 // Phase 1a: bitmask of constant indices 0..N-1 written with hard non-nil RHS
	softInitConstIndices    uint64 // Phase 1b: bitmask of constant indices 0..N-1 written with hard or soft non-nil RHS
	overwrittenConstIndices uint64 // Phase 1a: bitmask of constant indices 0..N-1 written with any non-nil-evidence RHS
	closureLits             []*ast.FuncLit
	addrTargets             []pathID
	methodRecvPaths         []pathID
	sliceBases              []pathID         // may-alias underlying slice/array storage bases (unioned on join)
	eqAliases               []pathID         // sorted, deduplicated peers (excluding self) in the same must-equal class
	eqDiverged              []eqPeerDiverged // per-peer diverged field suffixes (subset of eqAliases, sorted by peer)
	eqDemotion              []eqPeerDemotion // per-peer demotion bits when != linkUndemoted (sorted by peer)
}

func (pf ptrFacts) hasAllElemsNonNil() bool {
	return pf.allElemsHardNonNil || pf.allElemsSoftNonNil
}

func (pf ptrFacts) hasElemsWrittenNilEvidence() bool {
	return pf.elemsWrittenNilMask != 0 || pf.elemsOverflowWrittenNil
}

func (pf *ptrFacts) foldWrittenNilMaskToOverflow() {
	if pf.elemsWrittenNilMask != 0 {
		pf.elemsOverflowWrittenNil = true
		pf.elemsWrittenNilMask = 0
	}
}

// downgradeContainerLocalNil clears container-init zero-value evidence and
// pre-existing written-nil slot/overflow evidence per Policy [R-COPY]
// downgradeLocalNil (shared across Triggers (a), (b), (c), and (e)).
func (pf *ptrFacts) downgradeContainerLocalNil() bool {
	if !pf.elemsZeroNilEvidence && pf.elemsWrittenNilMask == 0 && !pf.elemsOverflowWrittenNil {
		return false
	}
	pf.elemsZeroNilEvidence = false
	pf.elemsWrittenNilMask = 0
	pf.elemsOverflowWrittenNil = false
	return true
}

func isContainerType(t types.Type) bool {
	return isSliceType(t) || isArrayOrArrayPtrType(t) || isMapType(t)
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
		!pf.allElemsHardNonNil &&
		!pf.allElemsSoftNonNil &&
		!pf.elemsZeroNilEvidence &&
		pf.elemsWrittenNilMask == 0 &&
		!pf.elemsOverflowWrittenNil &&
		!pf.hasZeroedSpareCap &&
		!pf.localFreshContainer &&
		!pf.zeroElemOverwritten &&
		pf.knownLenPlusOne == 0 &&
		pf.initConstIndices == 0 &&
		pf.softInitConstIndices == 0 &&
		pf.overwrittenConstIndices == 0 &&
		len(pf.closureLits) == 0 &&
		len(pf.addrTargets) == 0 &&
		len(pf.methodRecvPaths) == 0 &&
		len(pf.sliceBases) == 0 &&
		len(pf.eqAliases) == 0 &&
		len(pf.eqDiverged) == 0 &&
		len(pf.eqDemotion) == 0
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

// eqPeerDemotion records non-undemoted {U, T, NT} demotion bits for a live
// must-equal peer (absent peers are linkUndemoted).
type eqPeerDemotion struct {
	peer     pathID
	demotion linkDemotion
}

// eqPartition stores a must-equal alias equivalence partition alongside
// per-pair diverged field suffixes and link demotion bits.
type eqPartition struct {
	peers    map[pathID][]pathID
	diverged map[eqPair][][]pathSeg
	demotion map[eqPair]linkDemotion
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
		demotion: maps.Clone(p.demotion),
	}
}

func (p eqPartition) divergedSuffixes(a, b pathID) [][]pathSeg {
	if a == 0 || b == 0 || a == b || len(p.diverged) == 0 {
		return nil
	}
	return p.diverged[makeEqPair(a, b)]
}

func (p eqPartition) pairDemotion(a, b pathID) linkDemotion {
	if a == 0 || b == 0 || a == b || len(p.demotion) == 0 {
		return linkUndemoted
	}
	return p.demotion[makeEqPair(a, b)].normalized()
}

func (p *eqPartition) setDemotion(a, b pathID, d linkDemotion) {
	if a == 0 || b == 0 || a == b {
		return
	}
	pair := makeEqPair(a, b)
	d = d.normalized()
	if d == linkUndemoted {
		if p.demotion != nil {
			delete(p.demotion, pair)
		}
		return
	}
	if p.demotion == nil {
		p.demotion = make(map[eqPair]linkDemotion)
	}
	p.demotion[pair] = d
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
	demotion func(pathID, pathID) linkDemotion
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
		demotion: func(a, b pathID) linkDemotion {
			return lookupPeerDemotion(facts[a].eqDemotion, b)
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
		demotion: eq.pairDemotion,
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

func lookupPeerDemotion(list []eqPeerDemotion, peer pathID) linkDemotion {
	for _, item := range list {
		if item.peer == peer {
			return item.demotion.normalized()
		}
	}
	return linkUndemoted
}

func setPeerDemotion(list []eqPeerDemotion, peer pathID, d linkDemotion) []eqPeerDemotion {
	d = d.normalized()
	if d == linkUndemoted {
		return removePeerDemotion(list, peer)
	}
	out := make([]eqPeerDemotion, 0, len(list)+1)
	inserted := false
	for _, item := range list {
		if item.peer == peer {
			out = append(out, eqPeerDemotion{peer: peer, demotion: d})
			inserted = true
			continue
		}
		if !inserted && item.peer > peer {
			out = append(out, eqPeerDemotion{peer: peer, demotion: d})
			inserted = true
		}
		out = append(out, item)
	}
	if !inserted {
		out = append(out, eqPeerDemotion{peer: peer, demotion: d})
	}
	return out
}

func removePeerDemotion(list []eqPeerDemotion, peer pathID) []eqPeerDemotion {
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
	out := make([]eqPeerDemotion, 0, len(list)-1)
	out = append(out, list[:idx]...)
	out = append(out, list[idx+1:]...)
	return out
}

func filterPeerDemotion(list []eqPeerDemotion, keepPeers []pathID) []eqPeerDemotion {
	if len(list) == 0 || len(keepPeers) == 0 {
		return nil
	}
	var out []eqPeerDemotion
	for _, item := range list {
		if item.demotion.isDemoted() && slices.Contains(keepPeers, item.peer) {
			out = append(out, item)
		}
	}
	return out
}

func joinPeerDemotion(survivingPeers []pathID, a, b []eqPeerDemotion) []eqPeerDemotion {
	if len(survivingPeers) == 0 || (len(a) == 0 && len(b) == 0) {
		return nil
	}
	var out []eqPeerDemotion
	for _, peer := range survivingPeers {
		joined := lookupPeerDemotion(a, peer) | lookupPeerDemotion(b, peer)
		if joined != linkUndemoted {
			out = append(out, eqPeerDemotion{peer: peer, demotion: joined})
		}
	}
	return out
}

type eqExpandedPath struct {
	id      pathID
	demoted bool
}

func expandEqPathsWithPrefixesTrackingDemotion(
	paths *pathTable,
	lookup eqLookup,
	target pathID,
) []eqExpandedPath {
	if target == 0 {
		return nil
	}
	if lookup.peers == nil {
		return []eqExpandedPath{{id: target, demoted: false}}
	}
	edgeDemoted := func(a, b pathID) bool {
		return lookup.demotion != nil && lookup.demotion(a, b).isDemoted()
	}
	if paths == nil {
		peers := lookup.peers(target)
		if len(peers) == 0 {
			return []eqExpandedPath{{id: target, demoted: false}}
		}
		out := make([]eqExpandedPath, 0, len(peers)+1)
		out = append(out, eqExpandedPath{id: target, demoted: false})
		for _, peer := range peers {
			if lookup.diverged != nil && len(lookup.diverged(target, peer)) > 0 {
				continue
			}
			out = append(out, eqExpandedPath{id: peer, demoted: edgeDemoted(target, peer)})
		}
		return out
	}
	// best[id]: 0=unseen, 1=reached demoted, 2=reached undemoted.
	best := map[pathID]uint8{target: 2}
	queue := []eqExpandedPath{{id: target, demoted: false}}
	order := []pathID{target}
	enqueue := func(rid pathID, dem bool) {
		if rid == 0 {
			return
		}
		rank := uint8(2)
		if dem {
			rank = 1
		}
		prev := best[rid]
		if prev >= rank {
			return
		}
		if prev == 0 {
			order = append(order, rid)
		}
		best[rid] = rank
		queue = append(queue, eqExpandedPath{id: rid, demoted: dem})
	}
	for head := 0; head < len(queue); head++ {
		curItem := queue[head]
		curID := curItem.id
		curDem := curItem.demoted
		for _, peer := range lookup.peers(curID) {
			if peer == 0 {
				continue
			}
			if lookup.diverged != nil && len(lookup.diverged(curID, peer)) > 0 {
				continue
			}
			enqueue(peer, curDem || edgeDemoted(curID, peer))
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
				enqueue(paths.intern(rebased), curDem || edgeDemoted(prefID, qID))
			}
		}
	}
	out := make([]eqExpandedPath, len(order))
	for i, id := range order {
		out[i] = eqExpandedPath{id: id, demoted: best[id] < 2}
	}
	return out
}

func expandFactsEqPathsWithPrefixesTrackingDemotion(paths *pathTable, facts map[pathID]ptrFacts, target pathID) []eqExpandedPath {
	if target == 0 {
		return nil
	}
	if len(facts) == 0 {
		return []eqExpandedPath{{id: target, demoted: false}}
	}
	return expandEqPathsWithPrefixesTrackingDemotion(paths, eqLookupFromFacts(facts), target)
}

func expandEqPathsWithPrefixesByLookup(
	paths *pathTable,
	lookup eqLookup,
	target pathID,
) []pathID {
	expanded := expandEqPathsWithPrefixesTrackingDemotion(paths, lookup, target)
	if len(expanded) == 0 {
		return nil
	}
	out := make([]pathID, len(expanded))
	for i, item := range expanded {
		out[i] = item.id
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
				if eq.pairDemotion(prefID, qID).isDemoted() {
					continue
				}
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
		expanded := expandEqPathsWithPrefixesTrackingDemotion(paths, eqLookupFromPartition(eq), paths.intern(container))
		out := make([]guardPath, 0, len(expanded))
		for _, item := range expanded {
			if item.demoted {
				continue
			}
			if gp := paths.get(item.id); gp.root != nil && !containsGuardPath(out, gp) {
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

// severDemotedContainerPeersInFacts detaches demoted must-equal links reaching
// demotedPeers from container in facts (covering both direct container peers
// and demoted prefix pairs) and records containerID in each demoted peer's
// sliceBases so future destructive mutations still treat them as may-alias
// without leaking post-mutation container guarantees across demoted links.
func severDemotedContainerPeersInFacts(
	paths *pathTable,
	facts map[pathID]ptrFacts,
	container guardPath,
	demotedPeers []guardPath,
) {
	if paths == nil || len(facts) == 0 || len(demotedPeers) == 0 {
		return
	}
	cid := paths.intern(container)
	prefixes := container.prefixPaths()
	for segLen := 0; segLen < len(container.segs); segLen++ {
		prefID := paths.intern(prefixes[segLen])
		suffix := leadingFieldSegs(container.segs[segLen:])
		if len(suffix) == 0 {
			continue
		}
		pf, ok := facts[prefID]
		if !ok || len(pf.eqAliases) == 0 {
			continue
		}
		for _, peer := range pf.eqAliases {
			if !lookupPeerDemotion(pf.eqDemotion, peer).isDemoted() {
				continue
			}
			cur := facts[prefID]
			cur.eqDiverged = setPeerDiverged(cur.eqDiverged, peer, addDivergedSuffix(lookupPeerDiverged(cur.eqDiverged, peer), suffix))
			facts[prefID] = cur
			if ppf, pok := facts[peer]; pok {
				ppf.eqDiverged = setPeerDiverged(ppf.eqDiverged, prefID, addDivergedSuffix(lookupPeerDiverged(ppf.eqDiverged, prefID), suffix))
				facts[peer] = ppf
			}
		}
	}
	for _, dp := range demotedPeers {
		dpID := paths.intern(dp)
		if dpID == 0 || dpID == cid {
			continue
		}
		unlinkEqAlias(facts, dpID)
		if cid != 0 && dp.depth <= maxTrackedPathDepth {
			pf := facts[dpID]
			pf.sliceBases = removePathID(unionSortedPathIDs(pf.sliceBases, []pathID{cid}), dpID)
			if !pf.isEmpty() {
				facts[dpID] = pf
			}
		}
	}
}

func severDemotedContainerPeersInPartition(
	paths *pathTable,
	eq *eqPartition,
	sliceBases *map[pathID][]pathID,
	container guardPath,
	demotedPeers []guardPath,
) {
	if paths == nil || eq == nil || len(demotedPeers) == 0 {
		return
	}
	cid := paths.intern(container)
	prefixes := container.prefixPaths()
	for segLen := 0; segLen < len(container.segs); segLen++ {
		prefID := paths.intern(prefixes[segLen])
		suffix := leadingFieldSegs(container.segs[segLen:])
		if len(suffix) == 0 {
			continue
		}
		for _, peer := range eq.peers[prefID] {
			if !eq.pairDemotion(prefID, peer).isDemoted() {
				continue
			}
			if eq.diverged == nil {
				eq.diverged = make(map[eqPair][][]pathSeg)
			}
			pair := makeEqPair(prefID, peer)
			eq.diverged[pair] = addDivergedSuffix(eq.diverged[pair], suffix)
		}
	}
	for _, dp := range demotedPeers {
		dpID := paths.intern(dp)
		if dpID == 0 || dpID == cid {
			continue
		}
		unlinkEqPartition(eq, dpID)
		if cid != 0 && sliceBases != nil && dp.depth <= maxTrackedPathDepth {
			if *sliceBases == nil {
				*sliceBases = make(map[pathID][]pathID)
			}
			(*sliceBases)[dpID] = removePathID(unionSortedPathIDs((*sliceBases)[dpID], []pathID{cid}), dpID)
		}
	}
}

// expandDemotedContainerPeers returns all live demoted container aliases
// (classified as mayAlias for container writes and mutations), covering both
// direct slice/map links and demoted pointer prefixes of array/container fields
// (e.g., `p := s.p; s.mu.Lock(); p.arr[0] = nil`).
func expandDemotedContainerPeers(paths *pathTable, eq eqPartition, container guardPath) []guardPath {
	if container.root == nil || paths == nil || eq.isEmpty() {
		return nil
	}
	if isSliceOrMapType(container.typ) || isArrayPointer(container.typ) {
		expanded := expandEqPathsWithPrefixesTrackingDemotion(paths, eqLookupFromPartition(eq), paths.intern(container))
		var out []guardPath
		for _, item := range expanded {
			if !item.demoted {
				continue
			}
			if gp := paths.get(item.id); gp.root != nil && !containsGuardPath(out, gp) {
				out = append(out, gp)
			}
		}
		return out
	}
	if len(container.segs) == 0 {
		return nil
	}
	// Non-slice/map container path (e.g. pointer-rooted array field `p.arr`):
	// expand only across prefixes whose suffix crosses a pointer or map indirection.
	var out []guardPath
	prefixes := container.prefixPaths()
	for segLen := 0; segLen < len(container.segs); segLen++ {
		if !suffixCrossesPtrOrMap(container, segLen) {
			continue
		}
		pref := prefixes[segLen]
		if pref.depth > maxTrackedPathDepth {
			continue
		}
		prefID := paths.intern(pref)
		for _, item := range expandEqPathsWithPrefixesTrackingDemotion(paths, eqLookupFromPartition(eq), prefID) {
			if !item.demoted {
				continue
			}
			q := paths.get(item.id)
			if q.root == nil {
				continue
			}
			rebased, ok := q.appendSuffix(container, segLen)
			if !ok {
				continue
			}
			if !containsGuardPath(out, rebased) {
				out = append(out, rebased)
			}
		}
	}
	return out
}

func isTrackedContainerBaseType(t types.Type) bool {
	return isSliceOrMapType(t) || isArrayPointer(t) || isMapOrMapParamType(t)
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

// knownSliceLenFromFacts extracts known constant container lengths (`knownLenPlusOne - 1`)
// from a forward ptrFacts map into the map representation used by postFlowState and loopDirtyState.
func knownSliceLenFromFacts(facts map[pathID]ptrFacts) map[pathID]int {
	if len(facts) == 0 {
		return nil
	}
	var out map[pathID]int
	for id, pf := range facts {
		if pf.knownLenPlusOne > 0 {
			if out == nil {
				out = make(map[pathID]int)
			}
			out[id] = pf.knownLenPlusOne - 1
		}
	}
	return out
}

// joinContainerTrackingMaps performs the canonical join of container storage-alias
// bases (may-alias union) and known constant container lengths (must-equal intersection)
// shared across joinPostFlowState, mergeStateWithSiblingFacts, and loopDirtyState.mergeOr.
func joinContainerTrackingMaps(
	aSliceBases, bSliceBases map[pathID][]pathID,
	aKnownLen, bKnownLen map[pathID]int,
) (sliceBases map[pathID][]pathID, knownLen map[pathID]int) {
	return unionSliceBaseMaps(aSliceBases, bSliceBases), intersectKnownSliceLen(aKnownLen, bKnownLen)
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

func pathHasIndexSeg(gp guardPath) bool {
	for _, seg := range gp.segs {
		if seg.kind == segIndexConst || seg.kind == segIndexVar || seg.kind == segIndexPath {
			return true
		}
	}
	return false
}

// mayEqualContainerPath implements Policy [R-ADDR]'s symmetric may-equal nested
// container path relation: two distinct indexed/keyed container paths a != b of
// compatible container type match iff they share identical trailing field
// selectors and their enclosing indexed/keyed outer containers are either:
//   - exact/must-equal outer containers without distinct compile-time constant
//     indices/keys (`grid[i]` and `grid[0]`, `boxes[i].Items` and `boxes[0].Items`), OR
//   - derivedBacking/demoted outer containers (preserving distinct constant keys
//     on maps, while never exempting distinct constant indices across shifted/
//     derived outer slices such as `sub := grid[1:]; sub[0]` vs `grid[1]`).
func mayEqualContainerPath(
	paths *pathTable,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	a, b guardPath,
) bool {
	if paths == nil || a.root == nil || b.root == nil || a.equal(b) {
		return false
	}
	if !containersMaySpeculativelyAlias(a.typ, b.typ) {
		return false
	}
	aLen := len(a.segs)
	bLen := len(b.segs)
	for aLen > 0 && bLen > 0 && a.segs[aLen-1].kind == segField && b.segs[bLen-1].kind == segField {
		if a.segs[aLen-1].field == nil || a.segs[aLen-1].field != b.segs[bLen-1].field {
			return false
		}
		aLen--
		bLen--
	}
	if aLen == 0 || bLen == 0 {
		return false
	}
	aSeg := a.segs[aLen-1]
	bSeg := b.segs[bLen-1]
	if (aSeg.kind != segIndexConst && aSeg.kind != segIndexVar && aSeg.kind != segIndexPath) ||
		(bSeg.kind != segIndexConst && bSeg.kind != segIndexVar && bSeg.kind != segIndexPath) {
		return false
	}
	aPrefixes := a.prefixPaths()
	bPrefixes := b.prefixPaths()
	aOuter := aPrefixes[aLen-1]
	bOuter := bPrefixes[bLen-1]
	distinctConsts := aSeg.kind == segIndexConst && bSeg.kind == segIndexConst && aSeg.indexKey != bSeg.indexKey

	outerExact, outerMay := expandSliceStorageAliasesCore(paths, eq, sliceBases, aOuter, false, false, true)
	if containsGuardPath(outerExact, bOuter) {
		return !distinctConsts
	}
	if containsGuardPath(outerMay, bOuter) {
		if isMapType(aOuter.typ) && distinctConsts {
			return false
		}
		return true
	}
	if mayEqualContainerPath(paths, eq, sliceBases, aOuter, bOuter) {
		if isMapType(aOuter.typ) && distinctConsts {
			return false
		}
		return true
	}
	return false
}

// expandSliceStorageAliases splits all containers sharing backing storage with
// container into:
//   - exact: must-equal container aliases (same element index mapping);
//   - mayAlias: sub-slices, array-slices, pointer-to-array, nested may-equal
//     containers, range-value header copies, underlying bases, and sibling
//     slices whose element index offsets may differ from container.
func expandSliceStorageAliases(
	paths *pathTable,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	container guardPath,
	isInlineSliceExpr bool,
) (exact, mayAlias []guardPath) {
	return expandSliceStorageAliasesCore(paths, eq, sliceBases, container, isInlineSliceExpr, true, true)
}

func expandDerivedBackingAliases(
	paths *pathTable,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	container guardPath,
) (exact, derived []guardPath) {
	return expandSliceStorageAliasesCore(paths, eq, sliceBases, container, false, true, false)
}

func expandSliceStorageAliasesCore(
	paths *pathTable,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	container guardPath,
	isInlineSliceExpr bool,
	includeMayEqual bool,
	includeDemoted bool,
) (exact, mayAlias []guardPath) {
	if container.root == nil {
		return nil, nil
	}
	aliases := expandContainerAliases(paths, eq, container)
	var demotedPeers []guardPath
	if includeDemoted {
		demotedPeers = expandDemotedContainerPeers(paths, eq, container)
	}
	if isInlineSliceExpr {
		mayAlias = aliases
	} else {
		exact = aliases
	}
	for _, dp := range demotedPeers {
		if !containsGuardPath(exact, dp) && !containsGuardPath(mayAlias, dp) {
			mayAlias = append(mayAlias, dp)
		}
	}
	if paths == nil {
		return exact, mayAlias
	}

	seedContainers := make([]guardPath, 0, len(aliases)+len(demotedPeers))
	seedContainers = append(seedContainers, aliases...)
	seedContainers = append(seedContainers, demotedPeers...)
	if len(sliceBases) == 0 {
		hasIndexed := false
		if includeMayEqual && len(paths.containerPaths) > 1 {
			for _, c := range seedContainers {
				if pathHasIndexSeg(c) {
					hasIndexed = true
					break
				}
			}
		}
		if !hasIndexed {
			return exact, mayAlias
		}
	}

	seedBases := make(map[pathID]bool, len(aliases)*2)
	addMayAlias := func(gp guardPath) {
		if gp.root == nil || containsGuardPath(exact, gp) || containsGuardPath(mayAlias, gp) {
			return
		}
		mayAlias = append(mayAlias, gp)
	}
	for _, c := range seedContainers {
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
				if includeDemoted {
					for _, ba := range expandDemotedContainerPeers(paths, eq, bgp) {
						if baid := paths.intern(ba); baid != 0 {
							seedBases[baid] = true
						}
						addMayAlias(ba)
					}
				}
			}
		}
	}

	// Policy [R-ADDR] derivedBacking clause (2): match mayEqualContainerPath(a, b)
	// against original ancestors a ->* container (without chaining non-transitive
	// mayEqualContainerPath steps grid[0] ~ grid[i] ~ grid[1]).
	if includeMayEqual && len(paths.containerPaths) > 1 {
		var indexedAncestors []guardPath
		for aid := range seedBases {
			if agp := paths.get(aid); agp.root != nil && pathHasIndexSeg(agp) {
				indexedAncestors = append(indexedAncestors, agp)
			}
		}
		if len(indexedAncestors) > 0 {
			for _, candID := range paths.containerPaths {
				if seedBases[candID] {
					continue
				}
				cand := paths.get(candID)
				if cand.root == nil || !pathHasIndexSeg(cand) {
					continue
				}
				matched := false
				for _, anc := range indexedAncestors {
					if mayEqualContainerPath(paths, eq, sliceBases, anc, cand) {
						matched = true
						break
					}
				}
				if !matched {
					continue
				}
				seedBases[candID] = true
				addMayAlias(cand)
				for _, ca := range expandContainerAliases(paths, eq, cand) {
					if caid := paths.intern(ca); caid != 0 {
						seedBases[caid] = true
					}
					addMayAlias(ca)
				}
				if includeDemoted {
					for _, ca := range expandDemotedContainerPeers(paths, eq, cand) {
						if caid := paths.intern(ca); caid != 0 {
							seedBases[caid] = true
						}
						addMayAlias(ca)
					}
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

// evalSliceBasesForRHS computes the sorted set of underlying slice, array,
// Go 1.17+ slice-to-array-pointer, or map storage base pathIDs that rhs may alias.
func evalSliceBasesForRHS(
	info *types.Info,
	paths *pathTable,
	preEq eqPartition,
	preSliceBases map[pathID][]pathID,
	rhs ast.Expr,
) []pathID {
	if rhs == nil || paths == nil {
		return nil
	}
	rhsType := info.TypeOf(rhs)
	if !isSliceType(rhsType) && !isArrayPointer(rhsType) && !isMapOrMapParamType(rhsType) {
		return nil
	}
	var out []pathID
	addWithEqAndTransitive := func(gp guardPath) {
		allPeers := append(expandContainerAliases(paths, preEq, gp), expandDemotedContainerPeers(paths, preEq, gp)...)
		for _, c := range allPeers {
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
	sawSliceConv := false
	for cur != nil {
		if call, ok := cur.(*ast.CallExpr); ok && len(call.Args) == 1 {
			if isNonEmptySliceToArrayPtrConv(info, call) {
				baseExpr, _ := unwrapSliceBaseExpr(info, call.Args[0])
				if bp, st := decomposePath(info, baseExpr); st == pathOK {
					addWithEqAndTransitive(bp)
				}
				return out
			}
			if tv, isT := info.Types[call.Fun]; isT && tv.IsType() &&
				((isSliceType(info.TypeOf(call)) && isSliceType(info.TypeOf(call.Args[0]))) ||
					(isArrayPointer(info.TypeOf(call)) && isArrayPointer(info.TypeOf(call.Args[0]))) ||
					(isMapType(info.TypeOf(call)) && isMapType(info.TypeOf(call.Args[0])))) {
				sawSliceConv = true
				cur = unwrapParens(call.Args[0])
				continue
			}
		}
		break
	}
	_ = sawSliceConv
	switch e := cur.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if bp, st := decomposePath(info, e.X); st == pathOK && isArrayType(bp.typ) {
				addWithEqAndTransitive(bp)
			}
		}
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
		if sp, st := decomposePath(info, e); st == pathOK {
			if isMapOrMapParamType(sp.typ) || isSliceType(sp.typ) || isArrayPointer(sp.typ) {
				addWithEqAndTransitive(sp)
			}
		}
	}
	return out
}

// collectRangeValueSliceBaseBindings computes the Policy [R-ADDR] directed
// backing-derivation edges (`outer[k] -> row` and `outer[k].<suffix> -> row.<suffix>`)
// established by `for _, row := range outer` when `row` is a slice, map,
// array pointer (`*[N]E`), or value struct containing shallow-copied slice/map/
// array-pointer fields (excluding independent value arrays `[N]E`).
func collectRangeValueSliceBaseBindings(
	info *types.Info,
	paths *pathTable,
	preEq eqPartition,
	preSliceBases map[pathID][]pathID,
	s *ast.RangeStmt,
) map[pathID][]pathID {
	if info == nil || paths == nil || s == nil || s.Value == nil || s.X == nil || isBlankIdent(unwrapParens(s.Value)) {
		return nil
	}
	valPath, vst := decomposePath(info, s.Value)
	if vst != pathOK || valPath.root == nil || valPath.depth > maxTrackedPathDepth {
		return nil
	}
	if !isTrackedContainerBaseType(valPath.typ) && !isStructType(valPath.typ) {
		return nil
	}
	curX := unwrapParens(s.X)
	isInlineSlice := false
	for curX != nil {
		if sl, ok := curX.(*ast.SliceExpr); ok {
			isInlineSlice = true
			curX = unwrapParens(sl.X)
			continue
		}
		if u, ok := curX.(*ast.UnaryExpr); ok && u.Op == token.AND && isArrayType(info.TypeOf(u.X)) {
			curX = unwrapParens(u.X)
			continue
		}
		if call, ok := curX.(*ast.CallExpr); ok && len(call.Args) == 1 {
			if isNonEmptySliceToArrayPtrConv(info, call) {
				curX = unwrapParens(call.Args[0])
				continue
			}
			if tv, isT := info.Types[call.Fun]; isT && tv.IsType() {
				curX = unwrapParens(call.Args[0])
				continue
			}
		}
		break
	}
	outerPath, ost := decomposePath(info, curX)
	if ost != pathOK || outerPath.root == nil || (!isSliceOrMapType(outerPath.typ) && !isArrayOrArrayPtrType(outerPath.typ)) {
		return nil
	}
	outerExact, outerMay := expandSliceStorageAliases(paths, preEq, preSliceBases, outerPath, isInlineSlice)
	allOuters := append(outerExact, outerMay...)
	if len(allOuters) == 0 {
		return nil
	}

	var out map[pathID][]pathID
	addEdge := func(dst, src guardPath) {
		if dst.depth > maxTrackedPathDepth {
			return
		}
		dstID := paths.intern(dst)
		srcID := paths.intern(src)
		if dstID == 0 || srcID == 0 || dstID == srcID {
			return
		}
		if out == nil {
			out = make(map[pathID][]pathID)
		}
		bases := []pathID{srcID}
		if trans := preSliceBases[srcID]; len(trans) > 0 {
			bases = unionSortedPathIDs(bases, trans)
		}
		out[dstID] = unionSortedPathIDs(out[dstID], removePathID(bases, dstID))
	}

	if isTrackedContainerBaseType(valPath.typ) {
		for _, oc := range allOuters {
			addEdge(valPath, oc.appendAnyIndex(valPath.typ, isMapType(oc.typ)))
		}
		return out
	}

	var walkStructFields func(dstPrefix, srcPrefix guardPath, st *types.Struct, seen map[*types.Struct]bool)
	walkStructFields = func(dstPrefix, srcPrefix guardPath, st *types.Struct, seen map[*types.Struct]bool) {
		if st == nil || seen[st] || dstPrefix.depth > maxTrackedPathDepth {
			return
		}
		if seen == nil {
			seen = make(map[*types.Struct]bool)
		}
		seen[st] = true
		for i := range st.NumFields() {
			fld := st.Field(i)
			ft := fld.Type()
			if ft == nil {
				continue
			}
			nextDst := dstPrefix.appendField(fld)
			if nextDst.depth > maxTrackedPathDepth {
				continue
			}
			nextSrc := srcPrefix.appendField(fld)
			if isTrackedContainerBaseType(ft) {
				addEdge(nextDst, nextSrc)
			} else if subSt, isSt := ft.Underlying().(*types.Struct); isSt {
				walkStructFields(nextDst, nextSrc, subSt, seen)
			}
		}
		delete(seen, st)
	}
	if rootSt, ok := valPath.typ.Underlying().(*types.Struct); ok {
		for _, oc := range allOuters {
			walkStructFields(valPath, oc.appendAnyIndex(valPath.typ, isMapType(oc.typ)), rootSt, nil)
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
	if !ok || (len(pf.eqAliases) == 0 && len(pf.eqDiverged) == 0 && len(pf.eqDemotion) == 0) {
		return
	}
	peers := pf.eqAliases
	pf.eqAliases = nil
	pf.eqDiverged = nil
	pf.eqDemotion = nil
	if pf.isEmpty() {
		delete(facts, id)
	} else {
		facts[id] = pf
	}
	for _, peer := range peers {
		ppf, pok := facts[peer]
		if !pok || (len(ppf.eqAliases) == 0 && len(ppf.eqDiverged) == 0 && len(ppf.eqDemotion) == 0) {
			continue
		}
		ppf.eqAliases = removePathID(ppf.eqAliases, id)
		ppf.eqDiverged = removePeerDiverged(ppf.eqDiverged, id)
		ppf.eqDemotion = removePeerDemotion(ppf.eqDemotion, id)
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

func computeMergedEqPairDemotion(
	all []pathID,
	group []pathID,
	origins map[pathID]pathID,
	preEq eqPartition,
	existingPeers func(pathID) []pathID,
	existingDem func(pathID, pathID) linkDemotion,
) map[eqPair]linkDemotion {
	inGroup := make(map[pathID]bool, len(group))
	for _, id := range group {
		if id != 0 {
			inGroup[id] = true
		}
	}
	groupPairDem := func(x, y pathID) linkDemotion {
		if origins != nil {
			ox, okX := origins[x]
			oy, okY := origins[y]
			if okX && okY {
				if ox == oy {
					return linkUndemoted
				}
				return preEq.pairDemotion(ox, oy)
			}
		}
		return linkUndemoted
	}
	combine := func(a, b linkDemotion) linkDemotion {
		a = a.normalized()
		b = b.normalized()
		if a == linkUndemoted {
			return b
		}
		if b == linkUndemoted {
			return a
		}
		return a | b
	}
	var out map[eqPair]linkDemotion
	setPair := func(x, y pathID, d linkDemotion) {
		d = d.normalized()
		if d == linkUndemoted {
			return
		}
		if out == nil {
			out = make(map[eqPair]linkDemotion)
		}
		out[makeEqPair(x, y)] = d
	}
	for i := 0; i < len(all); i++ {
		x := all[i]
		xPeers := existingPeers(x)
		for j := i + 1; j < len(all); j++ {
			y := all[j]
			if inGroup[x] && inGroup[y] {
				setPair(x, y, groupPairDem(x, y))
				continue
			}
			if slices.Contains(xPeers, y) {
				setPair(x, y, existingDem(x, y))
				continue
			}
			var bridged linkDemotion
			for _, m := range group {
				if m == 0 || m == x || m == y {
					continue
				}
				if !inGroup[x] && inGroup[y] && slices.Contains(xPeers, m) {
					d := combine(existingDem(x, m), groupPairDem(m, y))
					if bridged == 0 || d == linkUndemoted {
						bridged = d
					} else if bridged != linkUndemoted {
						bridged |= d
					}
				} else if inGroup[x] && !inGroup[y] && slices.Contains(existingPeers(y), m) {
					d := combine(groupPairDem(x, m), existingDem(m, y))
					if bridged == 0 || d == linkUndemoted {
						bridged = d
					} else if bridged != linkUndemoted {
						bridged |= d
					}
				}
			}
			if bridged != 0 {
				setPair(x, y, bridged)
			}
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
	pairDem := computeMergedEqPairDemotion(
		all, group, origins, preEq,
		func(id pathID) []pathID { return facts[id].eqAliases },
		func(a, b pathID) linkDemotion { return lookupPeerDemotion(facts[a].eqDemotion, b) },
	)
	for _, id := range all {
		peers := make([]pathID, 0, len(all)-1)
		var divList []eqPeerDiverged
		var demList []eqPeerDemotion
		for _, other := range all {
			if other == id {
				continue
			}
			peers = append(peers, other)
			if s := pairDiv[makeEqPair(id, other)]; len(s) > 0 {
				divList = append(divList, eqPeerDiverged{peer: other, suffixes: s})
			}
			if d := pairDem[makeEqPair(id, other)]; d != 0 && d != linkUndemoted {
				demList = append(demList, eqPeerDemotion{peer: other, demotion: d})
			}
		}
		pf := facts[id]
		pf.eqAliases = peers
		pf.eqDiverged = divList
		pf.eqDemotion = demList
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
		// Union saved diverged suffixes & demotion bits with any already in facts.
		pre := saved.clone()
		for i := 0; i < len(group); i++ {
			for j := i + 1; j < len(group); j++ {
				if fd := lookupPeerDiverged(facts[group[i]].eqDiverged, group[j]); len(fd) > 0 {
					pre.setDiverged(group[i], group[j], unionDivergedSuffixes(pre.divergedSuffixes(group[i], group[j]), fd))
				}
				if slices.Contains(facts[group[i]].eqAliases, group[j]) {
					pre.setDemotion(group[i], group[j], pre.pairDemotion(group[i], group[j])|lookupPeerDemotion(facts[group[i]].eqDemotion, group[j]))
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
				if d := eq.pairDemotion(id, peer); d != linkUndemoted {
					out.setDemotion(id, peer, d)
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
		for _, dem := range pf.eqDemotion {
			if id < dem.peer && dem.demotion.isDemoted() {
				out.setDemotion(id, dem.peer, dem.demotion)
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
					if d := a.pairDemotion(id, peer) | b.pairDemotion(id, peer); d != linkUndemoted {
						out.setDemotion(id, peer, d)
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
		if eq.demotion != nil {
			delete(eq.demotion, makeEqPair(id, peer))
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
	pairDem := computeMergedEqPairDemotion(
		all, group, origins, preEq,
		func(id pathID) []pathID { return eq.peers[id] },
		eq.pairDemotion,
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
			eq.setDemotion(all[i], all[j], pairDem[makeEqPair(all[i], all[j])])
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
	lhs, rhsExpr ast.Expr,
	eq *eqPartition,
	sliceBases map[pathID][]pathID,
) {
	if eq == nil || eq.isEmpty() {
		return
	}
	preEq := eq.clone()
	if selfPath, isSelfAppend := isDirectSelfAppend(info, lhs, rhsExpr); isSelfAppend {
		recordValueStructDivergenceInPartition(paths, eq, selfPath)
		writeTargets := expandStorageWriteTargets(paths, preEq, selfPath)
		var toUnlink []pathID
		for id := range eq.peers {
			gp := paths.get(id)
			if gp.equal(selfPath) || containsGuardPath(writeTargets, gp) ||
				assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, false, gp) {
				toUnlink = append(toUnlink, id)
			}
		}
		for _, id := range toUnlink {
			unlinkEqPartition(eq, id)
		}
		return
	}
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
	var wholeArrayMayAlias []guardPath
	var writtenConstKey string
	hasConstKey := false
	if idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr); isIdx {
		baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, idx.X)
		if base, st := decomposePath(info, baseExpr); st == pathOK {
			exactContainers, _ = expandSliceStorageAliases(paths, preEq, sliceBases, base, isInlineSlice)
			if !isInlineSlice {
				writtenConstKey, hasConstKey = constantIndexKey(info, idx.Index)
			}
		}
	} else if lp, st := decomposePath(info, lhs); st == pathOK && isArrayType(lp.typ) && len(sliceBases) > 0 {
		_, wholeArrayMayAlias = expandSliceStorageAliases(paths, preEq, sliceBases, lp, false)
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
			pathInvalidatedByIndexedContainerAliases(gp, wholeArrayMayAlias, "", false) {
			toUnlink = append(toUnlink, id)
		}
	}
	for _, id := range toUnlink {
		unlinkEqPartition(eq, id)
	}
}

func (p *eqPartition) demotePairsMatching(paths *pathTable, d linkDemotion, pred func(guardPath) bool) {
	if p == nil || len(p.peers) == 0 || pred == nil {
		return
	}
	for a, peers := range p.peers {
		aMatch := pred(paths.get(a))
		for _, b := range peers {
			if a < b && (aMatch || pred(paths.get(b))) {
				cur := p.pairDemotion(a, b)
				next := cur | d
				if d == linkNonTargeting {
					next = cur.mapNonTargeting()
				}
				if next != cur {
					p.setDemotion(a, b, next)
				}
			}
		}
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
		if g := groups[key]; g != nil && len(g.members) >= 2 {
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
	pathOf := func(id pathID) guardPath {
		if paths == nil {
			return guardPath{}
		}
		return paths.get(id)
	}
	for id, pa := range a {
		pb := b[id]
		joined := joinPtrFactsForPath(pathOf(id), pa, pb)
		joined.boolLink = joinTwoBoolGuardLinks(paths, pa.boolLink, pb.boolLink, aNonNil, bNonNil)
		if !joined.isEmpty() {
			out[id] = joined
		}
	}
	for id, pb := range b {
		if _, seen := a[id]; seen {
			continue
		}
		joined := joinPtrFactsForPath(pathOf(id), ptrFacts{}, pb)
		joined.boolLink = joinTwoBoolGuardLinks(paths, nil, pb.boolLink, aNonNil, bNonNil)
		if !joined.isEmpty() {
			out[id] = joined
		}
	}
	return out
}

// containerAllElemsStateForIndexPath reports whether slice/array element path
// target (`xs[i]` — NEVER map indexing `m[k]`) inherits container-level or
// constant-index hard (`allElemsHardNonNil` / `initConstIndices`) or soft
// (`allElemsSoftNonNil` / `softInitConstIndices`) non-nil from its parent
// container or a live alias (Policy [R-COPY] / [R-COND]).
func containerAllElemsStateForIndexPath(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) (hard, soft bool) {
	if ctx == nil || len(facts) == 0 || target.root == nil || len(target.segs) == 0 {
		return false, false
	}
	last := target.segs[len(target.segs)-1]
	if last.isMapIndex || (last.kind != segIndexConst && last.kind != segIndexVar && last.kind != segIndexPath) {
		return false, false
	}
	parent, ok := target.parentPath()
	if !ok || (!isSliceType(parent.typ) && !isArrayOrArrayPtrType(parent.typ)) {
		return false, false
	}
	constIdx, hasConstIdx := segNonNegConstInt(last)
	hasConstBit := hasConstIdx && constIdx < maxZeroIndexedElems
	var constBit uint64
	if hasConstBit {
		constBit = uint64(1) << uint(constIdx)
	}
	parentID := ctx.paths.intern(parent)
	for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, parentID) {
		ppf := facts[ep.id]
		if ppf.allElemsHardNonNil || (hasConstBit && ppf.initConstIndices&constBit != 0) {
			if !ep.demoted {
				return true, false
			}
			soft = true
		} else if ppf.allElemsSoftNonNil || (hasConstBit && ppf.softInitConstIndices&constBit != 0) {
			soft = true
		}
	}
	return false, soft
}

func joinPtrFacts(a, b ptrFacts) ptrFacts {
	return joinPtrFactsForPath(guardPath{}, a, b)
}

func joinPtrFactsForPath(gp guardPath, a, b ptrFacts) ptrFacts {
	joinedAllElemsHard := a.allElemsHardNonNil && b.allElemsHardNonNil
	joinedAllElemsSoft := !joinedAllElemsHard && a.hasAllElemsNonNil() && b.hasAllElemsNonNil()
	joinedElemsZeroNil := a.elemsZeroNilEvidence || b.elemsZeroNilEvidence
	joinedHasZeroedSpareCap := a.hasZeroedSpareCap || b.hasZeroedSpareCap
	joinedLocalFresh := a.localFreshContainer && b.localFreshContainer
	joinedZeroElemOverwritten := a.zeroElemOverwritten && b.zeroElemOverwritten
	joinedKnownLen := 0
	if a.knownLenPlusOne > 0 && a.knownLenPlusOne == b.knownLenPlusOne {
		joinedKnownLen = a.knownLenPlusOne
	}
	joinedWrittenNilMask := a.elemsWrittenNilMask | b.elemsWrittenNilMask
	joinedOverflowWrittenNil := a.elemsOverflowWrittenNil || b.elemsOverflowWrittenNil
	if joinedKnownLen == 0 || joinedKnownLen-1 > maxWrittenNilMaskElems {
		if joinedWrittenNilMask != 0 {
			joinedOverflowWrittenNil = true
			joinedWrittenNilMask = 0
		}
	}
	expandKnownLenMask := func(knownLenPlusOne int) uint64 {
		if isMapType(gp.typ) {
			return 0
		}
		if n, hasN := constContainerLen(gp, knownLenPlusOne); hasN && n > 0 {
			if mask, ok := fullConstIndexMask(n); ok {
				return mask
			}
		}
		return 0
	}
	joinedAllNonNil := joinedAllElemsHard || joinedAllElemsSoft
	aInit := a.initConstIndices
	bInit := b.initConstIndices
	if !joinedAllElemsHard {
		if a.allElemsHardNonNil {
			aInit |= expandKnownLenMask(a.knownLenPlusOne)
		}
		if b.allElemsHardNonNil {
			bInit |= expandKnownLenMask(b.knownLenPlusOne)
		}
	}
	joinedInitConst := aInit & bInit

	aSoft := a.softInitConstIndices | a.initConstIndices
	bSoft := b.softInitConstIndices | b.initConstIndices
	if !joinedAllNonNil {
		if a.hasAllElemsNonNil() {
			aSoft |= expandKnownLenMask(a.knownLenPlusOne)
		}
		if b.hasAllElemsNonNil() {
			bSoft |= expandKnownLenMask(b.knownLenPlusOne)
		}
	}
	joinedSoftInitConst := aSoft & bSoft

	var joinedOverwrittenConst uint64
	if a.knownLenPlusOne == b.knownLenPlusOne {
		joinedOverwrittenConst = a.overwrittenConstIndices & b.overwrittenConstIndices
	}
	joinedClosures := unionFuncLits(a.closureLits, b.closureLits)
	joinedAddrs := unionPathIDs(a.addrTargets, b.addrTargets)
	joinedMethodRecvs := unionPathIDs(a.methodRecvPaths, b.methodRecvPaths)
	joinedSliceBases := unionSortedPathIDs(a.sliceBases, b.sliceBases)
	joinedEqAliases := intersectPathIDs(a.eqAliases, b.eqAliases)
	joinedEqDiverged := joinPeerDiverged(joinedEqAliases, a.eqDiverged, b.eqDiverged)
	joinedEqDemotion := joinPeerDemotion(joinedEqAliases, a.eqDemotion, b.eqDemotion)
	aNonNil := isProvenNonNil(a)
	bNonNil := isProvenNonNil(b)
	if aNonNil && bNonNil {
		out := ptrFacts{
			dereferenced:            a.dereferenced && b.dereferenced,
			softNonNil:              !isHardProvenNonNil(a) || !isHardProvenNonNil(b),
			allElemsHardNonNil:      joinedAllElemsHard,
			allElemsSoftNonNil:      joinedAllElemsSoft,
			elemsZeroNilEvidence:    joinedElemsZeroNil,
			elemsWrittenNilMask:     joinedWrittenNilMask,
			elemsOverflowWrittenNil: joinedOverflowWrittenNil,
			hasZeroedSpareCap:       joinedHasZeroedSpareCap,
			localFreshContainer:     joinedLocalFresh,
			zeroElemOverwritten:     joinedZeroElemOverwritten,
			knownLenPlusOne:         joinedKnownLen,
			initConstIndices:        joinedInitConst,
			softInitConstIndices:    joinedSoftInitConst,
			overwrittenConstIndices: joinedOverwrittenConst,
			closureLits:             joinedClosures,
			addrTargets:             joinedAddrs,
			methodRecvPaths:         joinedMethodRecvs,
			sliceBases:              joinedSliceBases,
			eqAliases:               joinedEqAliases,
			eqDiverged:              joinedEqDiverged,
			eqDemotion:              joinedEqDemotion,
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
		allElemsHardNonNil:      joinedAllElemsHard,
		allElemsSoftNonNil:      joinedAllElemsSoft,
		elemsZeroNilEvidence:    joinedElemsZeroNil,
		elemsWrittenNilMask:     joinedWrittenNilMask,
		elemsOverflowWrittenNil: joinedOverflowWrittenNil,
		hasZeroedSpareCap:       joinedHasZeroedSpareCap,
		localFreshContainer:     joinedLocalFresh,
		zeroElemOverwritten:     joinedZeroElemOverwritten,
		knownLenPlusOne:         joinedKnownLen,
		initConstIndices:        joinedInitConst,
		softInitConstIndices:    joinedSoftInitConst,
		overwrittenConstIndices: joinedOverwrittenConst,
		closureLits:             joinedClosures,
		addrTargets:             joinedAddrs,
		methodRecvPaths:         joinedMethodRecvs,
		sliceBases:              joinedSliceBases,
		eqAliases:               joinedEqAliases,
		eqDiverged:              joinedEqDiverged,
		eqDemotion:              joinedEqDemotion,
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
	return a.effectiveDemotion() == b.effectiveDemotion() &&
		boolBranchFactsEqual(a.whenTrue, b.whenTrue) &&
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
		a.allElemsHardNonNil == b.allElemsHardNonNil &&
		a.allElemsSoftNonNil == b.allElemsSoftNonNil &&
		a.elemsZeroNilEvidence == b.elemsZeroNilEvidence &&
		a.elemsWrittenNilMask == b.elemsWrittenNilMask &&
		a.elemsOverflowWrittenNil == b.elemsOverflowWrittenNil &&
		a.hasZeroedSpareCap == b.hasZeroedSpareCap &&
		a.localFreshContainer == b.localFreshContainer &&
		a.zeroElemOverwritten == b.zeroElemOverwritten &&
		a.knownLenPlusOne == b.knownLenPlusOne &&
		a.initConstIndices == b.initConstIndices &&
		a.softInitConstIndices == b.softInitConstIndices &&
		a.overwrittenConstIndices == b.overwrittenConstIndices &&
		boolGuardLinksEqual(a.boolLink, b.boolLink) &&
		slicesEqualAsSet(a.closureLits, b.closureLits) &&
		slicesEqualAsSet(a.addrTargets, b.addrTargets) &&
		slicesEqualAsSet(a.methodRecvPaths, b.methodRecvPaths) &&
		slicesEqualAsSet(a.sliceBases, b.sliceBases) &&
		slices.Equal(a.eqAliases, b.eqAliases) &&
		eqPeerDivergedEqual(a.eqDiverged, b.eqDiverged) &&
		slices.Equal(a.eqDemotion, b.eqDemotion)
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
