package analyzer

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// containerFact tracks the stratified Phase-1a (hard) and Phase-1b (soft)
// element non-nil summary for a single interned container path (slice, array,
// array pointer, or map) per [R-COPY].
type containerFact struct {
	allElemsHard     bool
	allElemsSoft     bool
	allElemsKnownNil bool
	knownLen         int // -1 == unknown (top), >= 0 == exact compile-time length
	initConst        bitSet
	softInitConst    bitSet
	knownZeroInit    bool

	// Phase-2 origin/local-nil-evidence and container imprecision state ([R-COPY], [R-DOWNGRADE]).
	// Stored behind an immutable pointer so Phase-1a (where policy == nil) and
	// CFG cloning/meeting avoid copying the ~11KB ContainerPolicyState by value.
	policy           *ContainerPolicyState
	exportedDepth    ExportedDepth
	hasExportedDepth bool
	overwrittenConst uint16
	branchMergePos   token.Pos
	branchMergeLine  int
}

func (c containerFact) hasPolicy() bool {
	return c.policy != nil
}

func (c *containerFact) setPolicy(p ContainerPolicyState) {
	if c.policy != nil && c.policy.Equal(p) {
		return
	}
	cp := p.Clone()
	c.policy = &cp
}

func containerPolicyPtr(p ContainerPolicyState, enabled bool) *ContainerPolicyState {
	if !enabled {
		return nil
	}
	cp := p.Clone()
	return &cp
}

func (c containerFact) isEmpty() bool {
	return !c.allElemsHard &&
		!c.allElemsSoft &&
		!c.allElemsKnownNil &&
		c.knownLen < 0 &&
		c.initConst.isEmpty() &&
		c.softInitConst.isEmpty() &&
		!c.knownZeroInit &&
		c.policy == nil &&
		!c.hasExportedDepth &&
		c.overwrittenConst == 0 &&
		c.branchMergeLine == 0
}

func (c containerFact) clone() containerFact {
	return containerFact{
		allElemsHard:     c.allElemsHard,
		allElemsSoft:     c.allElemsSoft,
		allElemsKnownNil: c.allElemsKnownNil,
		knownLen:         c.knownLen,
		initConst:        c.initConst.clone(),
		softInitConst:    c.softInitConst.clone(),
		knownZeroInit:    c.knownZeroInit,
		policy:           c.policy,
		exportedDepth:    c.exportedDepth,
		hasExportedDepth: c.hasExportedDepth,
		overwrittenConst: c.overwrittenConst,
		branchMergePos:   c.branchMergePos,
		branchMergeLine:  c.branchMergeLine,
	}
}

func (c containerFact) equal(other containerFact) bool {
	return c.allElemsHard == other.allElemsHard &&
		c.allElemsSoft == other.allElemsSoft &&
		c.allElemsKnownNil == other.allElemsKnownNil &&
		c.knownLen == other.knownLen &&
		c.initConst.equal(other.initConst) &&
		c.softInitConst.equal(other.softInitConst) &&
		c.knownZeroInit == other.knownZeroInit &&
		(c.policy == other.policy || (c.policy != nil && other.policy != nil && c.policy.Equal(*other.policy))) &&
		c.hasExportedDepth == other.hasExportedDepth &&
		c.exportedDepth == other.exportedDepth &&
		c.overwrittenConst == other.overwrittenConst &&
		c.branchMergePos == other.branchMergePos &&
		c.branchMergeLine == other.branchMergeLine
}

func (c containerFact) hardProjection() containerFact {
	hp := containerFact{
		allElemsHard:     c.allElemsHard,
		allElemsKnownNil: c.allElemsKnownNil,
		knownLen:         c.knownLen,
		initConst:        c.initConst.clone(),
		knownZeroInit:    c.knownZeroInit,
		exportedDepth:    c.exportedDepth,
		hasExportedDepth: c.hasExportedDepth,
		overwrittenConst: c.overwrittenConst,
	}
	hp.normalize()
	return hp
}

func (c *containerFact) clearElemFacts() {
	c.allElemsHard = false
	c.allElemsSoft = false
	c.allElemsKnownNil = false
	c.initConst = bitSet{}
	c.softInitConst = bitSet{}
	c.knownZeroInit = false
}

// normalize enforces canonical invariants:
//   - allElemsHard / allElemsSoft are mutually exclusive with allElemsKnownNil
//     and clear knownZeroInit;
//   - when allElemsHard && knownLen > 0, initConst includes {0..min(knownLen,64)-1};
//   - when allElemsSoft && knownLen > 0, softInitConst includes {0..min(knownLen,64)-1}\initConst;
//   - softInitConst is kept disjoint from initConst so pure-Phase-1a states have
//     softInitConst == ∅ and meetContainerFacts is strictly idempotent and associative.
func (c *containerFact) normalize() {
	if c.allElemsHard {
		c.allElemsSoft = false
		c.allElemsKnownNil = false
		c.knownZeroInit = false
	} else if c.allElemsSoft {
		c.allElemsKnownNil = false
		c.knownZeroInit = false
	}
	if c.knownLen == 0 {
		c.allElemsKnownNil = false
	}
	if c.allElemsHard && c.knownLen > 0 {
		for i := range min(c.knownLen, 64) {
			c.initConst.set(pathID(i))
		}
	}
	if c.allElemsSoft && c.knownLen > 0 {
		for i := range min(c.knownLen, 64) {
			c.softInitConst.set(pathID(i))
		}
	}
	c.softInitConst.andNot(c.initConst)
}

func (c *containerFact) promoteIfComplete() {
	if c.knownLen <= 0 || c.knownLen > 64 {
		c.normalize()
		return
	}
	allHard := true
	allSoft := true
	for i := range c.knownLen {
		if !c.initConst.has(pathID(i)) {
			allHard = false
		}
		if !c.initConst.has(pathID(i)) && !c.softInitConst.has(pathID(i)) {
			allSoft = false
		}
	}
	if allHard {
		c.allElemsHard = true
		c.allElemsSoft = false
		c.allElemsKnownNil = false
		c.knownZeroInit = false
	} else if allSoft && !c.allElemsHard {
		c.allElemsSoft = true
		c.allElemsKnownNil = false
		c.knownZeroInit = false
	}
	c.normalize()
}

// meetContainerFacts implements [R-COPY]'s exact Phase-1 container join
// equations (associative, commutative, idempotent, monotone), never seeding
// in-bounds constant slots from vacuous knownLen == 0 or unknown knownLen < 0.
func meetContainerFacts(a, b containerFact) containerFact {
	outHard := a.allElemsHard && b.allElemsHard
	outAllKnownNil := a.allElemsKnownNil && b.allElemsKnownNil
	aAll := a.allElemsHard || a.allElemsSoft
	bAll := b.allElemsHard || b.allElemsSoft
	outAll := aAll && bAll
	outSoft := outAll && !outHard

	knownLen := -1
	if a.knownLen >= 0 && a.knownLen == b.knownLen {
		knownLen = a.knownLen
	}

	effInit := func(e containerFact) bitSet {
		out := e.initConst.clone()
		if e.allElemsHard && e.knownLen > 0 {
			for c := range min(e.knownLen, 64) {
				out.set(pathID(c))
			}
		}
		return out
	}
	outInit := effInit(a)
	outInit.intersect(effInit(b))

	effSoftInit := func(e containerFact) bitSet {
		out := e.softInitConst.clone()
		out.union(e.initConst)
		if (e.allElemsHard || e.allElemsSoft) && e.knownLen > 0 {
			for c := range min(e.knownLen, 64) {
				out.set(pathID(c))
			}
		}
		return out
	}
	outSoftInit := effSoftInit(a)
	outSoftInit.intersect(effSoftInit(b))
	outSoftInit.union(outInit)

	zeroInit := (a.knownZeroInit || b.knownZeroInit) && !outHard && !outSoft
	out := containerFact{
		allElemsHard:     outHard,
		allElemsSoft:     outSoft,
		allElemsKnownNil: outAllKnownNil && !outHard && !outSoft,
		knownLen:         knownLen,
		initConst:        outInit,
		softInitConst:    outSoftInit,
		knownZeroInit:    zeroInit,
	}
	if a.hasExportedDepth && b.hasExportedDepth {
		out.hasExportedDepth = true
		out.exportedDepth = MinExportedDepth(a.exportedDepth, b.exportedDepth)
	} else if a.hasExportedDepth {
		out.hasExportedDepth = true
		out.exportedDepth = a.exportedDepth
	} else if b.hasExportedDepth {
		out.hasExportedDepth = true
		out.exportedDepth = b.exportedDepth
	}
	if knownLen > 0 && knownLen <= MaxTrackedContainerSlots && a.knownLen == b.knownLen {
		out.overwrittenConst = a.overwrittenConst & b.overwrittenConst
	}
	out.branchMergePos = minPos(a.branchMergePos, b.branchMergePos)
	out.branchMergeLine = minPosLine(a.branchMergeLine, b.branchMergeLine)
	if a.policy != nil || b.policy != nil {
		aNeedFold := a.knownLen >= 1 && a.knownLen <= MaxTrackedContainerSlots && (knownLen < 0 || knownLen > MaxTrackedContainerSlots)
		bNeedFold := b.knownLen >= 1 && b.knownLen <= MaxTrackedContainerSlots && (knownLen < 0 || knownLen > MaxTrackedContainerSlots)
		if a.policy != nil && a.policy == b.policy && !outHard && !outSoft && !aNeedFold && !bNeedFold {
			out.policy = a.policy
		} else {
			var pa, pb ContainerPolicyState
			if a.policy == nil {
				pa = NewContainerPolicyState(OriginSet{})
			} else {
				pa = a.policy.Clone()
			}
			if b.policy == nil {
				pb = NewContainerPolicyState(OriginSet{})
			} else {
				pb = b.policy.Clone()
			}
			if aNeedFold {
				pa.UniversalFold()
			}
			if bNeedFold {
				pb.UniversalFold()
			}
			joined := pa.Join(pb)
			if outHard {
				ApplyCompleteOverwriteTriggerD(&joined, false, OriginSet{})
				out.branchMergePos = token.NoPos
				out.branchMergeLine = 0
			} else if outSoft {
				imprec := joined.Imprecision()
				ApplyCompleteOverwriteTriggerD(&joined, false, OriginSet{})
				joined.ClosureImprecision = imprec.ClosureWrite
				joined.Tier4Imprecision = imprec.Tier4
			}
			switch {
			case a.policy != nil && joined.Equal(*a.policy):
				out.policy = a.policy
			case b.policy != nil && joined.Equal(*b.policy):
				out.policy = b.policy
			default:
				out.setPolicy(joined)
			}
		}
	}
	out.normalize()
	return out
}

type containerStateMap map[pathID]containerFact

func cloneContainerMap(m containerStateMap) containerStateMap {
	if len(m) == 0 {
		return nil
	}
	out := make(containerStateMap, len(m))
	for k, v := range m {
		if !v.isEmpty() {
			out[k] = v.clone()
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func containerMapsEqual(a, b containerStateMap) bool {
	if len(a) != len(b) {
		return false
	}
	for k, vA := range a {
		if vB, ok := b[k]; !ok || !vA.equal(vB) {
			return false
		}
	}
	return true
}

func hardProjectContainers(m containerStateMap) containerStateMap {
	if len(m) == 0 {
		return nil
	}
	var out containerStateMap
	for k, v := range m {
		hp := v.hardProjection()
		if hp.isEmpty() {
			continue
		}
		if out == nil {
			out = make(containerStateMap)
		}
		out[k] = hp
	}
	return out
}

func clampContainers(dst *containerStateMap, frozen containerStateMap) {
	if len(*dst) == 0 && len(frozen) == 0 {
		return
	}
	var out containerStateMap
	defaultFact := containerFact{knownLen: -1}
	clampOne := func(k pathID, fFact, sFact containerFact) {
		merged := fFact.clone()
		// Preserve Phase-1b soft proofs while demoting any hard fact absent from frozen1a.
		if !merged.allElemsHard && (sFact.allElemsHard || sFact.allElemsSoft) {
			merged.allElemsSoft = true
		}
		merged.softInitConst = sFact.softInitConst.clone()
		merged.softInitConst.union(sFact.initConst)
		merged.softInitConst.union(merged.initConst)
		if sFact.policy != nil {
			needFold := merged.knownLen < 0 || merged.knownLen > MaxTrackedContainerSlots
			if !needFold && !merged.allElemsHard && !merged.allElemsSoft {
				merged.policy = sFact.policy
			} else {
				pol := sFact.policy.Clone()
				if needFold {
					pol.UniversalFold()
				}
				if merged.allElemsHard {
					ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
					merged.branchMergePos = token.NoPos
					merged.branchMergeLine = 0
				} else if merged.allElemsSoft {
					imprec := pol.Imprecision()
					ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
					pol.ClosureImprecision = imprec.ClosureWrite
					pol.Tier4Imprecision = imprec.Tier4
				}
				if pol.Equal(*sFact.policy) {
					merged.policy = sFact.policy
				} else {
					merged.setPolicy(pol)
				}
			}
		}
		if !merged.allElemsHard {
			merged.branchMergePos = sFact.branchMergePos
			merged.branchMergeLine = sFact.branchMergeLine
		}
		merged.normalize()
		if !merged.isEmpty() {
			if out == nil {
				out = make(containerStateMap, len(*dst)+len(frozen))
			}
			out[k] = merged
		}
	}
	for k, sFact := range *dst {
		fFact, hasFrozen := frozen[k]
		if !hasFrozen {
			fFact = defaultFact
		}
		clampOne(k, fFact, sFact)
	}
	for k, fFact := range frozen {
		if _, hasSoft := (*dst)[k]; hasSoft {
			continue
		}
		clampOne(k, fFact, defaultFact)
	}
	*dst = out
}

func meetContainerMaps(a, b containerStateMap) containerStateMap {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	var out containerStateMap
	defaultFact := containerFact{knownLen: -1}
	for k, vA := range a {
		vB, okB := b[k]
		if !okB {
			vB = defaultFact
		}
		m := meetContainerFacts(vA, vB)
		if !m.isEmpty() {
			if out == nil {
				out = make(containerStateMap, max(len(a), len(b)))
			}
			out[k] = m
		}
	}
	for k, vB := range b {
		if _, okA := a[k]; okA {
			continue
		}
		m := meetContainerFacts(defaultFact, vB)
		if !m.isEmpty() {
			if out == nil {
				out = make(containerStateMap, max(len(a), len(b)))
			}
			out[k] = m
		}
	}
	return out
}

// containerTable interns canonical container paths (slices, arrays, array
// pointers, and maps) within a function to dense pathIDs.
type containerTable struct {
	paths  []canonPath
	byRoot map[types.Object][]pathID
}

func newContainerTable() *containerTable {
	return &containerTable{
		byRoot: make(map[types.Object][]pathID),
	}
}

func (t *containerTable) intern(p canonPath) pathID {
	if p.root == nil {
		return 0
	}
	for i := range len(p.segs) {
		pref := p.prefixAt(i)
		if isContainerType(pref.typ) && pref.depth <= maxTrackedPathDepth {
			t.internExact(pref)
		}
	}
	return t.internExact(p)
}

func (t *containerTable) internExact(p canonPath) pathID {
	if p.root == nil {
		return 0
	}
	for _, id := range t.byRoot[p.root] {
		if t.paths[id].equal(p) {
			return id
		}
	}
	id := pathID(len(t.paths))
	t.paths = append(t.paths, p)
	t.byRoot[p.root] = append(t.byRoot[p.root], id)
	return id
}

func (t *containerTable) lookup(p canonPath) (pathID, bool) {
	if p.root == nil {
		return 0, false
	}
	for _, id := range t.byRoot[p.root] {
		if t.paths[id].equal(p) {
			return id, true
		}
	}
	return 0, false
}

func (t *containerTable) pathOf(id pathID) canonPath {
	if int(id) >= len(t.paths) {
		return canonPath{}
	}
	return t.paths[id]
}

func remapContainerMap(src containerStateMap, srcTable, dstTable *containerTable, skipObjs map[types.Object]bool, internMissing bool) containerStateMap {
	if len(src) == 0 || srcTable == nil || dstTable == nil {
		return nil
	}
	var out containerStateMap
	for id, fact := range src {
		if fact.isEmpty() {
			continue
		}
		p := srcTable.pathOf(id)
		if p.root == nil || (len(skipObjs) > 0 && p.usesAnyObj(skipObjs)) {
			continue
		}
		var dstID pathID
		if internMissing {
			dstID = dstTable.intern(p)
		} else {
			var ok bool
			dstID, ok = dstTable.lookup(p)
			if !ok {
				continue
			}
		}
		if out == nil {
			out = make(containerStateMap)
		}
		out[dstID] = fact.clone()
	}
	return out
}

func isContainerType(t types.Type) bool {
	if t == nil {
		return false
	}
	if isSliceType(t) || isMapType(t) {
		return true
	}
	if _, ok := isArrayType(t); ok {
		return true
	}
	_, ok := isArrayPtrType(t)
	return ok
}

func containerElemType(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	if mt := underlyingMapType(t); mt != nil {
		return mt.Elem()
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return nil
	}
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return u.Elem()
	case *types.Array:
		return u.Elem()
	case *types.Pointer:
		if arr, ok := u.Elem().Underlying().(*types.Array); ok {
			return arr.Elem()
		}
	}
	return nil
}

// containerFamily returns 1 for slice/array/array-pointer containers, 2 for
// maps, and 0 otherwise.
func containerFamily(t types.Type) uint8 {
	if isMapType(t) {
		return 2
	}
	if isSliceType(t) {
		return 1
	}
	if _, ok := isArrayType(t); ok {
		return 1
	}
	if _, ok := isArrayPtrType(t); ok {
		return 1
	}
	return 0
}

// unwrapSharedSliceTargetOffset peels parentheses, *ast.SliceExpr (marking
// partial = true, and shifted = true when the low bound is not provably 0),
// and shared-storage slice / array-pointer conversions (MySlice(x), []T(x),
// (*[N]T)(x) where N > 0 marks partial = true, excluding Go 1.20+ value-array
// [N]T(x) conversions and nil literals) down to an underlying decomposed
// slice/array/array-pointer container path.
func unwrapSharedSliceTargetOffset(info *types.Info, expr ast.Expr) (canonPath, bool, bool, bool) {
	if info == nil || expr == nil {
		return canonPath{}, false, false, false
	}
	partial := false
	shifted := false
	cur := expr
	for cur != nil {
		cur = unwrapParen(cur)
		switch x := cur.(type) {
		case *ast.SliceExpr:
			partial = true
			if !sliceExprHasZeroLow(info, x) {
				shifted = true
			}
			cur = x.X
			continue
		case *ast.CallExpr:
			if len(x.Args) == 1 {
				if tv, hasTV := info.Types[x.Fun]; hasTV && tv.IsType() {
					if isNil(info, unwrapParen(x.Args[0])) {
						return canonPath{}, false, false, false
					}
					if _, isValArr := isArrayType(tv.Type); isValArr {
						return canonPath{}, false, false, false
					}
					if arrLen, isArrPtr := isArrayPtrType(tv.Type); isArrPtr {
						if arrLen <= 0 {
							return canonPath{}, false, false, false
						}
						if isSliceType(info.TypeOf(x.Args[0])) {
							partial = true
							cur = x.Args[0]
							continue
						}
						if isPointerType(info.TypeOf(x.Args[0])) {
							cur = x.Args[0]
							continue
						}
					}
					if isSliceType(tv.Type) && isSliceType(info.TypeOf(x.Args[0])) {
						cur = x.Args[0]
						continue
					}
				}
			}
		}
		break
	}
	if _, isStar := cur.(*ast.StarExpr); isStar {
		if _, isArr := isArrayType(info.TypeOf(cur)); isArr {
			return canonPath{}, false, false, false
		}
	}
	p, st := decomposePath(info, cur)
	if st != pathOK || containerFamily(p.typ) != 1 {
		return canonPath{}, false, false, false
	}
	return p, partial, shifted, true
}

// unwrapSharedSliceTarget peels parentheses, *ast.SliceExpr (marking
// partial = true), and shared-storage slice / array-pointer conversions
// (MySlice(x), []T(x), (*[N]T)(x) where N > 0 marks partial = true, excluding
// Go 1.20+ value-array [N]T(x) conversions and nil literals) down to an
// underlying decomposed slice/array/array-pointer container path.
func unwrapSharedSliceTarget(info *types.Info, expr ast.Expr) (canonPath, bool, bool) {
	p, partial, _, ok := unwrapSharedSliceTargetOffset(info, expr)
	return p, partial, ok
}

// unwrapSharedMapConvExpr peels outer parentheses and non-nil map-to-map type
// conversions (`MyMap(m)`, `map[K]V(myMap)`).
func unwrapSharedMapConvExpr(info *types.Info, expr ast.Expr) ast.Expr {
	if info == nil {
		return expr
	}
	cur := expr
	for cur != nil {
		cur = unwrapParen(cur)
		call, isCall := cur.(*ast.CallExpr)
		if !isCall || len(call.Args) != 1 {
			break
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() || !isMapType(tv.Type) || isNilExpr(info, call.Args[0]) || !isMapType(info.TypeOf(call.Args[0])) {
			break
		}
		cur = call.Args[0]
	}
	return cur
}

func isUnderlyingStructType(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	_, ok := t.Underlying().(*types.Struct)
	return ok
}

func (f *funcFlow) exprUsesAnyVar(expr ast.Expr, targets map[types.Object]bool) bool {
	if expr == nil || len(targets) == 0 {
		return false
	}
	for v := range f.collectReferencedVars(expr) {
		if targets[v] {
			return true
		}
	}
	return false
}

func isErrorsAsCall(info *types.Info, call *ast.CallExpr) bool {
	addr, _ := errorsAsAddrAndTarget(info, call)
	return addr != nil
}

// isProvablyFreshAppendBase reports whether baseExpr is provably at full
// capacity or nil/fresh so `append(baseExpr, e1, ...)` (`k >= 1`) is guaranteed
// to allocate a fresh backing array without mutating any shared backing storage.
func isProvablyFreshAppendBase(info *types.Info, baseExpr ast.Expr) bool {
	if info == nil || baseExpr == nil {
		return false
	}
	e := unwrapParen(baseExpr)
	if isNilExpr(info, e) {
		return true
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		return isSliceType(info.TypeOf(x))
	case *ast.CallExpr:
		if isBuiltinCall(info, x, "make") {
			if len(x.Args) == 2 {
				return true
			}
			if len(x.Args) == 3 {
				if lv, okL := intConstVal(info, x.Args[1]); okL {
					if cv, okC := intConstVal(info, x.Args[2]); okC && constant.Compare(lv, token.EQL, cv) {
						return true
					}
				}
			}
		}
	case *ast.SliceExpr:
		if x.Slice3 && x.High != nil && x.Max != nil {
			if hv, okH := intConstVal(info, x.High); okH {
				if mv, okM := intConstVal(info, x.Max); okM && constant.Compare(hv, token.EQL, mv) {
					return true
				}
			}
			if hid := baseIdentOf(x.High); hid != nil {
				if mid := baseIdentOf(x.Max); mid != nil && info.ObjectOf(hid) != nil && info.ObjectOf(hid) == info.ObjectOf(mid) {
					return true
				}
			}
		}
	}
	return false
}

// resolveMethodFinalReceiver decomposes sel.X and walks
// selection.Index()[:len(indices)-1] through any promoted embedded struct
// fields to return the canonical path and type of the final method receiver
// (e.g., for `c.Lock()` on `type Client struct { sync.Mutex; items []*T }`,
// returns (`c.Mutex`, `sync.Mutex`, true) rather than (`c`, `Client`, true)).
func resolveMethodFinalReceiver(info *types.Info, sel *ast.SelectorExpr) (canonPath, types.Type, bool) {
	if info == nil || sel == nil {
		return canonPath{}, nil, false
	}
	selection := info.Selections[sel]
	if selection == nil || selection.Kind() != types.MethodVal {
		return canonPath{}, nil, false
	}
	base, st := decomposePath(info, sel.X)
	if st != pathOK {
		if sp, _, okS := unwrapSharedSliceTarget(info, sel.X); okS && len(selection.Index()) == 1 {
			recvT := info.TypeOf(sel.X)
			if recvT == nil {
				recvT = sp.typ
			}
			return sp, recvT, true
		}
		return canonPath{}, nil, false
	}
	indices := selection.Index()
	curPath := base
	curType := base.typ
	for _, idx := range indices[:len(indices)-1] {
		if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
			curType = ptr.Elem()
		}
		stType, ok := curType.Underlying().(*types.Struct)
		if !ok || idx < 0 || idx >= stType.NumFields() {
			return canonPath{}, nil, false
		}
		fld := stType.Field(idx)
		curPath = curPath.appendField(fld)
		curType = fld.Type()
	}
	return curPath, curType, true
}

// containerMeta holds the frozen Phase-0 syntactic prescan structures per
// [R-ADDR] and [R-COND] computed once over the enclosing function and all
// nested FuncLits before Phase 1a starts.
type containerMeta struct {
	addrTakenFields             map[*types.Var]bool
	elemAddrTakenRoot           map[types.Object]bool
	elementAliased              map[types.Object]bool
	escapedContainers           map[types.Object]bool
	externallyEscapedContainers map[types.Object]bool
	addrReachedContainers       map[types.Object]bool
	compExternallyEscaped       map[pathID]bool
	compDerefReachable          map[pathID]bool
	shiftedSliceElemTypes       []types.Type
	hasEscapedSlicePtrOrUnsafe  bool
	unescapedFreshLocalPtr      map[types.Object]bool
	nonFreshLocal               map[types.Object]bool
	phase0FreshLocal            map[types.Object]bool
	closureMutatedHeaders       map[types.Object]bool
	closureMutatedFields        map[*types.Var]bool
	elemClosureMutated          map[types.Object]bool
	// Directed syntactic backing-derivation edges src -> dst (ancestor -> descendant).
	backingEdges map[pathID][]pathID
	// Precomputed reachability: backingAncestors[dst][src] == true iff src reaches dst.
	backingAncestors map[pathID]bitSet
}

func (f *funcFlow) buildContainerMeta(body *ast.BlockStmt) {
	m := &containerMeta{
		addrTakenFields:             make(map[*types.Var]bool),
		elemAddrTakenRoot:           make(map[types.Object]bool),
		elementAliased:              make(map[types.Object]bool),
		escapedContainers:           make(map[types.Object]bool),
		externallyEscapedContainers: make(map[types.Object]bool),
		addrReachedContainers:       make(map[types.Object]bool),
		compExternallyEscaped:       make(map[pathID]bool),
		compDerefReachable:          make(map[pathID]bool),
		unescapedFreshLocalPtr:      make(map[types.Object]bool),
		nonFreshLocal:               make(map[types.Object]bool),
		phase0FreshLocal:            make(map[types.Object]bool),
		closureMutatedHeaders:       make(map[types.Object]bool),
		closureMutatedFields:        make(map[*types.Var]bool),
		elemClosureMutated:          make(map[types.Object]bool),
		backingEdges:                make(map[pathID][]pathID),
		backingAncestors:            make(map[pathID]bitSet),
	}
	f.cMeta = m
	if body == nil || f.info == nil {
		return
	}

	selfResliceExprs := make(map[*ast.SliceExpr]bool)

	addBackingEdge := func(srcExpr, dstExpr ast.Expr) {
		srcExpr = unwrapParen(srcExpr)
		if _, isStar := srcExpr.(*ast.StarExpr); isStar {
			if _, isArr := isArrayType(f.info.TypeOf(srcExpr)); isArr {
				return
			}
		}
		srcP, stS := decomposePath(f.info, srcExpr)
		dstP, stD := decomposePath(f.info, dstExpr)
		if stS != pathOK || stD != pathOK || srcP.equal(dstP) {
			return
		}
		if containerFamily(srcP.typ) == 0 || containerFamily(srcP.typ) != containerFamily(dstP.typ) {
			return
		}
		srcID := f.containers.intern(srcP)
		dstID := f.containers.intern(dstP)
		if !slices.Contains(m.backingEdges[srcID], dstID) {
			m.backingEdges[srcID] = append(m.backingEdges[srcID], dstID)
		}
	}

	markEscapedExpr := func(expr ast.Expr) {
		if expr == nil {
			return
		}
		expr = unwrapParen(expr)
		if sp, _, ok := unwrapSharedSliceTarget(f.info, expr); ok {
			m.escapedContainers[sp.root] = true
			if _, isArr := isArrayType(sp.typ); isArr {
				m.elementAliased[sp.root] = true
			}
			return
		}
		if _, isStar := expr.(*ast.StarExpr); isStar {
			if _, isArr := isArrayType(f.info.TypeOf(expr)); isArr {
				return
			}
		}
		if p, st := decomposePath(f.info, expr); st == pathOK && containerFamily(p.typ) != 0 {
			m.escapedContainers[p.root] = true
		}
	}

	markExternallyEscapedExpr := func(expr ast.Expr) {
		if expr == nil {
			return
		}
		markEscapedExpr(expr)
		expr = unwrapParen(expr)
		if sp, _, ok := unwrapSharedSliceTarget(f.info, expr); ok {
			m.externallyEscapedContainers[sp.root] = true
			return
		}
		if _, isStar := expr.(*ast.StarExpr); isStar {
			if _, isArr := isArrayType(f.info.TypeOf(expr)); isArr {
				return
			}
		}
		if p, st := decomposePath(f.info, expr); st == pathOK && containerFamily(p.typ) != 0 {
			m.externallyEscapedContainers[p.root] = true
		}
	}

	typeMayBeSlicePtr := func(t types.Type) bool {
		if t == nil {
			return false
		}
		if isDirectUnsafePointer(t) {
			return true
		}
		u := types.Unalias(t).Underlying()
		if _, isIface := u.(*types.Interface); isIface {
			return true
		}
		if ptr, isPtr := u.(*types.Pointer); isPtr {
			return isSliceType(ptr.Elem())
		}
		return false
	}

	checkEscapedSlicePtrExpr := func(expr ast.Expr) {
		if m.hasEscapedSlicePtrOrUnsafe || expr == nil {
			return
		}
		if typeMayBeSlicePtr(f.info.TypeOf(expr)) {
			m.hasEscapedSlicePtrOrUnsafe = true
		}
	}

	isEnclosingBareLocal := func(p canonPath, ok pathStatus, nonIIFEDepth int) bool {
		return nonIIFEDepth == 0 && ok == pathOK && p.isBare() &&
			f.localDefs[p.root] && !f.funcSigDefs[p.root] && !isPackageGlobalVar(p.root)
	}

	markAssignRHS := func(lhs, rhs ast.Expr, nonIIFEDepth int) {
		if lhs == nil || rhs == nil {
			return
		}
		lhsP, lhsOK := decomposePath(f.info, lhs)
		localBareLHS := isEnclosingBareLocal(lhsP, lhsOK, nonIIFEDepth)
		if !localBareLHS {
			markExternallyEscapedExpr(rhs)
			checkEscapedSlicePtrExpr(rhs)
		} else if lhsT := f.info.TypeOf(lhs); lhsT != nil {
			if isDirectUnsafePointer(lhsT) {
				checkEscapedSlicePtrExpr(rhs)
			} else if _, isIface := types.Unalias(lhsT).Underlying().(*types.Interface); isIface {
				checkEscapedSlicePtrExpr(rhs)
			}
		}
		isSelf := func(e ast.Expr) bool {
			if lhsOK != pathOK {
				return false
			}
			ep, ok := decomposePath(f.info, e)
			return ok == pathOK && ep.equal(lhsP)
		}
		r := unwrapParen(rhs)
		switch x := r.(type) {
		case *ast.SliceExpr:
			if isSelf(x.X) {
				selfResliceExprs[x] = true
			} else {
				if bp, _, okB := unwrapSharedSliceTarget(f.info, x); okB {
					if lhsOK == pathOK && containerFamily(lhsP.typ) == 1 && !bp.equal(lhsP) {
						srcID := f.containers.intern(bp)
						dstID := f.containers.intern(lhsP)
						if !slices.Contains(m.backingEdges[srcID], dstID) {
							m.backingEdges[srcID] = append(m.backingEdges[srcID], dstID)
						}
					}
					m.escapedContainers[bp.root] = true
					if _, isArr := isArrayType(bp.typ); isArr {
						m.elementAliased[bp.root] = true
					}
				} else {
					addBackingEdge(x.X, lhs)
					markEscapedExpr(x.X)
					if lhsOK == pathOK && lhsP.isBare() {
						m.externallyEscapedContainers[lhsP.root] = true
					}
				}
			}
			if lhsOK == pathOK && lhsP.isBare() && !isSelf(x.X) {
				m.nonFreshLocal[lhsP.root] = true
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if bp, st := decomposePath(f.info, x.X); st == pathOK {
					if _, isArr := isArrayType(bp.typ); isArr {
						m.elementAliased[bp.root] = true
						addBackingEdge(x.X, lhs)
					}
				}
			}
		case *ast.CallExpr:
			if isBuiltinCall(f.info, x, "append") && len(x.Args) >= 1 {
				if !isSelf(x.Args[0]) {
					if bp, _, okB := unwrapSharedSliceTarget(f.info, x.Args[0]); okB {
						if lhsOK == pathOK && containerFamily(lhsP.typ) == 1 && !bp.equal(lhsP) {
							srcID := f.containers.intern(bp)
							dstID := f.containers.intern(lhsP)
							if !slices.Contains(m.backingEdges[srcID], dstID) {
								m.backingEdges[srcID] = append(m.backingEdges[srcID], dstID)
							}
						}
						m.escapedContainers[bp.root] = true
						if _, isArr := isArrayType(bp.typ); isArr {
							m.elementAliased[bp.root] = true
						}
					} else {
						addBackingEdge(x.Args[0], lhs)
						markEscapedExpr(x.Args[0])
						if lhsOK == pathOK && lhsP.isBare() && !isProvablyFreshAppendBase(f.info, x.Args[0]) {
							m.externallyEscapedContainers[lhsP.root] = true
						}
					}
					if lhsOK == pathOK && lhsP.isBare() {
						m.nonFreshLocal[lhsP.root] = true
					}
				}
				return
			}
			if isBuiltinCall(f.info, x, "make") {
				return
			}
			// Conversions: (*[N]T)(s), MySlice(s), MyMap(m), MyArrPtr(p), [N]T(s).
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
				// Go 1.20+ independent value-array conversion [N]T(s) does NOT share backing or escape s.
				if _, isArr := isArrayType(tv.Type); isArr {
					return
				}
				if arrLen, isArrPtr := isArrayPtrType(tv.Type); isArrPtr && arrLen > 0 {
					if bp, _, okB := unwrapSharedSliceTarget(f.info, x); okB {
						m.elementAliased[bp.root] = true
					}
				}
				if containerFamily(tv.Type) != 0 {
					if bp, _, okB := unwrapSharedSliceTarget(f.info, x); okB && lhsOK == pathOK && containerFamily(lhsP.typ) == 1 && !bp.equal(lhsP) {
						srcID := f.containers.intern(bp)
						dstID := f.containers.intern(lhsP)
						if !slices.Contains(m.backingEdges[srcID], dstID) {
							m.backingEdges[srcID] = append(m.backingEdges[srcID], dstID)
						}
						m.escapedContainers[bp.root] = true
					} else {
						addBackingEdge(x.Args[0], lhs)
						markEscapedExpr(x.Args[0])
						if lhsOK == pathOK && lhsP.isBare() {
							if rp, stR := decomposePath(f.info, unwrapParen(x.Args[0])); stR != pathOK || !rp.isBare() || !f.localDefs[rp.root] || f.funcSigDefs[rp.root] || isPackageGlobalVar(rp.root) {
								m.externallyEscapedContainers[lhsP.root] = true
							}
						}
					}
					if lhsOK == pathOK && lhsP.isBare() {
						m.nonFreshLocal[lhsP.root] = true
					}
					return
				}
			}
			if lhsOK == pathOK && lhsP.isBare() && containerFamily(lhsP.typ) != 0 {
				m.nonFreshLocal[lhsP.root] = true
				m.externallyEscapedContainers[lhsP.root] = true
			}
		case *ast.CompositeLit:
			// Fresh local creation.
		default:
			if isNilExpr(f.info, r) {
				return
			}
			if _, isStar := r.(*ast.StarExpr); isStar {
				if _, isArr := isArrayType(f.info.TypeOf(r)); isArr {
					return
				}
			}
			addBackingEdge(r, lhs)
			markEscapedExpr(r)
			if lhsOK == pathOK && lhsP.isBare() && containerFamily(lhsP.typ) != 0 {
				m.nonFreshLocal[lhsP.root] = true
				if rp, stR := decomposePath(f.info, r); stR != pathOK || !rp.isBare() || !f.localDefs[rp.root] || f.funcSigDefs[rp.root] || isPackageGlobalVar(rp.root) {
					m.externallyEscapedContainers[lhsP.root] = true
				}
			}
		}
	}

	isEnclosingScopeObj := func(obj types.Object) bool {
		if obj == nil {
			return false
		}
		return f.localDefs[obj] || f.funcSigDefs[obj] || isPackageGlobalVar(obj)
	}

	recordClosureTarget := func(target ast.Expr) {
		if target == nil {
			return
		}
		if id := baseIdentOf(target); id != nil && id.Name != "_" {
			if obj := f.info.ObjectOf(id); isEnclosingScopeObj(obj) {
				m.closureMutatedHeaders[obj] = true
			}
			return
		}
		if star, isStar := unwrapParen(target).(*ast.StarExpr); isStar {
			if bp, st := decomposePath(f.info, star.X); st == pathOK && isEnclosingScopeObj(bp.root) {
				if stType, isStruct := derefType(bp.typ).Underlying().(*types.Struct); isStruct {
					for i := range stType.NumFields() {
						m.closureMutatedFields[stType.Field(i)] = true
					}
				} else if _, isArr := isArrayPtrType(bp.typ); isArr {
					m.elemClosureMutated[bp.root] = true
				}
			}
			return
		}
		if lp, st := decomposePath(f.info, target); st == pathOK && isEnclosingScopeObj(lp.root) {
			if fld := lp.lastField(); fld != nil {
				m.closureMutatedFields[fld] = true
			} else if lp.isSliceOrArrayIndex() || lp.isMapLookup() {
				m.elemClosureMutated[lp.root] = true
			}
			return
		}
		if idx, isIdx := unwrapParen(target).(*ast.IndexExpr); isIdx {
			if bp, _, okB := unwrapSharedSliceTarget(f.info, idx.X); okB && isEnclosingScopeObj(bp.root) {
				m.elemClosureMutated[bp.root] = true
			} else if bp, st := decomposePath(f.info, idx.X); st == pathOK && isEnclosingScopeObj(bp.root) {
				m.elemClosureMutated[bp.root] = true
			}
		}
	}

	// Track containers, non-IIFE closure mutations, and syntactic backing-derivation
	// edges across the whole function including nested FuncLits (frozen Phase-0 prescan).
	var walkMeta func(n ast.Node, nonIIFEDepth int)
	walkMeta = func(n ast.Node, nonIIFEDepth int) {
		if n == nil {
			return
		}
		if lit, isLit := n.(*ast.FuncLit); isLit {
			nextDepth := nonIIFEDepth
			if !f.syncIIFELits[lit] && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) {
				nextDepth++
			}
			if lit.Body != nil {
				walkMeta(lit.Body, nextDepth)
			}
			return
		}
		switch x := n.(type) {
		case *ast.Ident:
			if v, ok := f.info.ObjectOf(x).(*types.Var); ok && !v.IsField() && isContainerType(v.Type()) {
				f.containers.intern(bareVarPath(v))
			}
		case *ast.IndexExpr:
			if p, st := decomposePath(f.info, x); st == pathOK && isContainerType(p.typ) && p.depth <= maxTrackedPathDepth {
				f.containers.intern(p)
			}
		case *ast.SliceExpr:
			if !sliceExprHasZeroLow(f.info, x) {
				if et := containerElemType(f.info.TypeOf(x)); et != nil {
					m.shiftedSliceElemTypes = append(m.shiftedSliceElemTypes, et)
				}
			}
			if bp, _, okB := unwrapSharedSliceTarget(f.info, x); okB {
				if bp.depth <= maxTrackedPathDepth {
					f.containers.intern(bp)
				}
				if !selfResliceExprs[x] {
					if _, isArr := isArrayType(bp.typ); isArr {
						m.elementAliased[bp.root] = true
					}
				}
			}
		case *ast.SelectorExpr:
			if p, st := decomposePath(f.info, x); st == pathOK && isContainerType(p.typ) && p.depth <= maxTrackedPathDepth {
				f.containers.intern(p)
			}
			// Implicit pointer-receiver method call on value receiver (`c.mu.Lock()`,
			// promoted `c.Lock()`, `s.cfg.Reset()`, `items[0].Reset()`).
			if sel := f.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
				if fn, ok := sel.Obj().(*types.Func); ok {
					if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && isPointerType(sig.Recv().Type()) {
						if finalP, finalType, okR := resolveMethodFinalReceiver(f.info, x); okR && !isPointerType(finalType) {
							switch {
							case finalP.isBare():
								if isContainerType(finalP.typ) {
									m.escapedContainers[finalP.root] = true
									m.externallyEscapedContainers[finalP.root] = true
									if _, isArr := isArrayType(finalP.typ); isArr {
										m.elementAliased[finalP.root] = true
									}
								}
								if nonIIFEDepth > 0 && isEnclosingScopeObj(finalP.root) {
									m.closureMutatedHeaders[finalP.root] = true
								}
							case finalP.lastField() != nil:
								m.addrTakenFields[finalP.lastField()] = true
								if nonIIFEDepth > 0 && isEnclosingScopeObj(finalP.root) {
									m.closureMutatedFields[finalP.lastField()] = true
								}
							case finalP.isSliceOrArrayIndex():
								m.elemAddrTakenRoot[finalP.root] = true
								if nonIIFEDepth > 0 && isEnclosingScopeObj(finalP.root) {
									m.elemClosureMutated[finalP.root] = true
								}
							}
						}
					}
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				inner := unwrapParen(x.X)
				if p, st := decomposePath(f.info, inner); st == pathOK {
					switch {
					case p.isBare():
						if isContainerType(p.typ) {
							m.escapedContainers[p.root] = true
							m.addrReachedContainers[p.root] = true
							if _, isArr := isArrayType(p.typ); isArr {
								m.elementAliased[p.root] = true
							}
						}
						if nonIIFEDepth > 0 && isEnclosingScopeObj(p.root) {
							m.closureMutatedHeaders[p.root] = true
						}
					case p.lastField() != nil:
						m.addrTakenFields[p.lastField()] = true
						if nonIIFEDepth > 0 && isEnclosingScopeObj(p.root) {
							m.closureMutatedFields[p.lastField()] = true
						}
					case p.isSliceOrArrayIndex():
						m.elemAddrTakenRoot[p.root] = true
						if nonIIFEDepth > 0 && isEnclosingScopeObj(p.root) {
							m.elemClosureMutated[p.root] = true
						}
					}
				}
			}
		case *ast.IncDecStmt:
			if nonIIFEDepth > 0 {
				recordClosureTarget(x.X)
			}
		case *ast.AssignStmt:
			if nonIIFEDepth > 0 {
				for _, l := range x.Lhs {
					recordClosureTarget(l)
				}
			}
			if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
				for i := range x.Lhs {
					markAssignRHS(x.Lhs[i], x.Rhs[i], nonIIFEDepth)
				}
			} else if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Rhs) == 1 {
				for _, l := range x.Lhs {
					if id := baseIdentOf(l); id != nil && id.Name != "_" {
						if v, ok := f.info.ObjectOf(id).(*types.Var); ok && isContainerType(v.Type()) {
							m.nonFreshLocal[v] = true
							m.externallyEscapedContainers[v] = true
						}
					}
				}
			}
		case *ast.RangeStmt:
			if nonIIFEDepth > 0 {
				recordClosureTarget(x.Key)
				recordClosureTarget(x.Value)
			}
			if x.Value != nil && !isBlankIdent(x.Value) && x.X != nil {
				if vp, stV := decomposePath(f.info, x.Value); stV == pathOK && containerFamily(vp.typ) != 0 {
					if _, isArr := isArrayType(vp.typ); !isArr {
						if xp, stX := decomposePath(f.info, x.X); stX == pathOK {
							f.containers.intern(vp)
							if vp.isBare() {
								m.nonFreshLocal[vp.root] = true
								m.externallyEscapedContainers[vp.root] = true
							}
							if xp.depth <= maxTrackedPathDepth && isContainerType(xp.typ) {
								f.containers.intern(xp)
							}
						}
					}
				}
			}
		case *ast.ValueSpec:
			if len(x.Names) == len(x.Values) {
				for i, name := range x.Names {
					markAssignRHS(name, x.Values[i], nonIIFEDepth)
				}
			} else if len(x.Values) == 1 {
				for _, name := range x.Names {
					if name != nil && name.Name != "_" {
						if v, ok := f.info.ObjectOf(name).(*types.Var); ok && isContainerType(v.Type()) {
							m.nonFreshLocal[v] = true
							m.externallyEscapedContainers[v] = true
						}
					}
				}
			}
		case *ast.ReturnStmt:
			for _, r := range x.Results {
				markExternallyEscapedExpr(r)
				checkEscapedSlicePtrExpr(r)
			}
		case *ast.SendStmt:
			markExternallyEscapedExpr(x.Value)
			checkEscapedSlicePtrExpr(x.Value)
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					markExternallyEscapedExpr(kv.Value)
					checkEscapedSlicePtrExpr(kv.Value)
				} else {
					markExternallyEscapedExpr(elt)
					checkEscapedSlicePtrExpr(elt)
				}
			}
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
				return
			}
			if sel, isSel := unwrapParen(x.Fun).(*ast.SelectorExpr); isSel {
				if obj := f.info.Uses[sel.Sel]; obj != nil && obj.Pkg() != nil && obj.Pkg().Path() == "unsafe" {
					m.hasEscapedSlicePtrOrUnsafe = true
				}
				if selection := f.info.Selections[sel]; selection != nil && selection.Kind() == types.MethodVal {
					markExternallyEscapedExpr(sel.X)
					checkEscapedSlicePtrExpr(sel.X)
				}
			}
			if nonIIFEDepth > 0 {
				if (isBuiltinCall(f.info, x, "clear") && len(x.Args) == 1) ||
					(isBuiltinCall(f.info, x, "delete") && len(x.Args) == 2) ||
					(isBuiltinCall(f.info, x, "copy") && len(x.Args) == 2) {
					if sp, _, okS := unwrapSharedSliceTarget(f.info, x.Args[0]); okS && isEnclosingScopeObj(sp.root) {
						m.elemClosureMutated[sp.root] = true
					} else if mp, stM := decomposePath(f.info, x.Args[0]); stM == pathOK && isEnclosingScopeObj(mp.root) {
						m.elemClosureMutated[mp.root] = true
					}
				} else if isBuiltinCall(f.info, x, "append") && len(x.Args) >= 2 {
					if _, isSl := unwrapParen(x.Args[0]).(*ast.SliceExpr); isSl {
						if sp, _, okS := unwrapSharedSliceTarget(f.info, x.Args[0]); okS && isEnclosingScopeObj(sp.root) {
							m.elemClosureMutated[sp.root] = true
						}
					}
				}
			}
			// Builtins len, cap, clear, delete, copy, and self-append do NOT escape containers.
			if isBuiltinCall(f.info, x, "len") || isBuiltinCall(f.info, x, "cap") ||
				isBuiltinCall(f.info, x, "clear") || isBuiltinCall(f.info, x, "delete") ||
				isBuiltinCall(f.info, x, "copy") || isBuiltinCall(f.info, x, "append") {
				break
			}
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
				if isDirectUnsafePointer(tv.Type) {
					m.hasEscapedSlicePtrOrUnsafe = true
				}
				if _, isArr := isArrayType(tv.Type); isArr {
					break
				}
				if arrLen, isArrPtr := isArrayPtrType(tv.Type); isArrPtr && arrLen > 0 && len(x.Args) == 1 {
					if bp, _, okB := unwrapSharedSliceTarget(f.info, x); okB {
						if bp.depth <= maxTrackedPathDepth {
							f.containers.intern(bp)
						}
						m.elementAliased[bp.root] = true
					}
					break
				}
				if _, isIface := types.Unalias(tv.Type).Underlying().(*types.Interface); isIface {
					for _, arg := range x.Args {
						checkEscapedSlicePtrExpr(arg)
					}
				}
				break
			}
			for _, arg := range x.Args {
				markExternallyEscapedExpr(arg)
				checkEscapedSlicePtrExpr(arg)
			}
		}
		ast.Inspect(n, func(child ast.Node) bool {
			if child == nil || child == n {
				return child == n
			}
			walkMeta(child, nonIIFEDepth)
			return false
		})
	}
	walkMeta(body, 0)

	// Compute phase0FreshLocal for every interned bare local container.
	for _, p := range f.containers.paths {
		if !p.isBare() || p.root == nil {
			continue
		}
		if isPackageGlobalVar(p.root) || f.funcSigDefs[p.root] || !f.localDefs[p.root] {
			continue
		}
		if f.addrTakenSet[p.root] || m.closureMutatedHeaders[p.root] || f.closureWrittenSet[p.root] || m.elementAliased[p.root] {
			continue
		}
		if _, isArr := isArrayType(p.typ); isArr {
			m.phase0FreshLocal[p.root] = true
			continue
		}
		if !m.escapedContainers[p.root] && !m.nonFreshLocal[p.root] {
			m.phase0FreshLocal[p.root] = true
		}
	}

	recomputeAncestors := func() {
		clear(m.backingAncestors)
		for src := range m.backingEdges {
			visited := make(map[pathID]bool)
			queue := append([]pathID(nil), m.backingEdges[src]...)
			for len(queue) > 0 {
				dst := queue[0]
				queue = queue[1:]
				if visited[dst] || dst == src {
					continue
				}
				visited[dst] = true
				anc := m.backingAncestors[dst]
				anc.set(src)
				m.backingAncestors[dst] = anc
				queue = append(queue, m.backingEdges[dst]...)
			}
		}
	}

	connectStructCopy := func(lhsExpr, rhsExpr ast.Expr) bool {
		if lhsExpr == nil || rhsExpr == nil {
			return false
		}
		dstP, stD := decomposePath(f.info, lhsExpr)
		r := unwrapParen(rhsExpr)
		if star, isStar := r.(*ast.StarExpr); isStar {
			r = star.X
		}
		srcP, stS := decomposePath(f.info, r)
		if stD != pathOK || stS != pathOK || dstP.equal(srcP) {
			return false
		}
		added := false
		for srcIdx := range len(f.containers.paths) {
			sp := f.containers.paths[srcIdx]
			if !sp.hasStrictPrefix(srcP) {
				continue
			}
			if _, isArr := isArrayType(sp.typ); isArr {
				continue
			}
			dp, ok := dstP.appendSuffix(sp, len(srcP.segs))
			if !ok {
				continue
			}
			dstID := f.containers.intern(dp)
			srcID := pathID(srcIdx)
			if srcID != dstID && !slices.Contains(m.backingEdges[srcID], dstID) {
				m.backingEdges[srcID] = append(m.backingEdges[srcID], dstID)
				added = true
			}
		}
		return added
	}

	// Iteratively connect shallow-copied struct container fields (AssignStmt &
	// ValueSpec `var b = a`), direct range-value container copies (`for _, row := range grid`),
	// and value-struct range copies (`for _, b := range boxes` rebasing `boxes[k].Items` -> `b.Items`)
	// across xp and any derivedBacking(xp', xp) container.
	recomputeAncestors()
	for range 3 {
		changed := false
		ast.Inspect(body, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.AssignStmt:
				if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
					for i := range x.Lhs {
						if connectStructCopy(x.Lhs[i], x.Rhs[i]) {
							changed = true
						}
					}
				}
			case *ast.ValueSpec:
				if len(x.Names) == len(x.Values) {
					for i := range x.Names {
						if connectStructCopy(x.Names[i], x.Values[i]) {
							changed = true
						}
					}
				}
			case *ast.RangeStmt:
				if x.Value == nil || isBlankIdent(x.Value) || x.X == nil {
					break
				}
				vp, stV := decomposePath(f.info, x.Value)
				xp, stX := decomposePath(f.info, x.X)
				if stV != pathOK || stX != pathOK {
					break
				}
				// Collect xp and all interned containers xp' with derivedBacking(xp', xp).
				outerBases := []canonPath{xp}
				if xpCID, okX := f.containers.lookup(xp); okX {
					for otherIdx := range len(f.containers.paths) {
						otherCID := pathID(otherIdx)
						if otherCID != xpCID && f.derivedBacking(otherCID, xpCID) {
							outerBases = append(outerBases, f.containers.pathOf(otherCID))
						}
					}
				}
				if containerFamily(vp.typ) != 0 {
					if _, isArr := isArrayType(vp.typ); !isArr {
						dstID := f.containers.intern(vp)
						for _, base := range outerBases {
							for srcIdx := range len(f.containers.paths) {
								cp := f.containers.paths[srcIdx]
								if len(cp.segs) == len(base.segs)+1 && cp.hasPrefix(base) && cp.segs[len(base.segs)].kind != pathSegField && containerFamily(cp.typ) == containerFamily(vp.typ) {
									srcID := pathID(srcIdx)
									if srcID != dstID && !slices.Contains(m.backingEdges[srcID], dstID) {
										m.backingEdges[srcID] = append(m.backingEdges[srcID], dstID)
										changed = true
									}
								}
							}
						}
					}
				} else if _, isStruct := vp.typ.Underlying().(*types.Struct); isStruct {
					// Value-struct range copy `for _, b := range boxes`: rebase every
					// container cp strictly under base[k].<suffix> onto vp.<suffix>.
					for _, base := range outerBases {
						startSeg := len(base.segs) + 1
						for srcIdx := range len(f.containers.paths) {
							cp := f.containers.paths[srcIdx]
							if len(cp.segs) <= startSeg || !cp.hasPrefix(base) || cp.segs[len(base.segs)].kind == pathSegField {
								continue
							}
							if _, isArr := isArrayType(cp.typ); isArr {
								continue
							}
							dp, ok := vp.appendSuffix(cp, startSeg)
							if !ok {
								continue
							}
							dstID := f.containers.intern(dp)
							srcID := pathID(srcIdx)
							if srcID != dstID && !slices.Contains(m.backingEdges[srcID], dstID) {
								m.backingEdges[srcID] = append(m.backingEdges[srcID], dstID)
								changed = true
							}
						}
					}
				}
			}
			return true
		})
		if !changed {
			break
		}
		recomputeAncestors()
	}

	// Propagate external-escape and pointer-deref reachability across undirected
	// connected components of the syntactic backing-derivation graph.
	numCont := len(f.containers.paths)
	if numCont > 0 {
		undir := make([][]pathID, numCont)
		for src, dsts := range m.backingEdges {
			for _, dst := range dsts {
				if int(src) < numCont && int(dst) < numCont && src != dst {
					undir[src] = append(undir[src], dst)
					undir[dst] = append(undir[dst], src)
				}
			}
		}
		visited := make([]bool, numCont)
		for start := range numCont {
			if visited[start] {
				continue
			}
			var comp []pathID
			queue := []pathID{pathID(start)}
			visited[start] = true
			hasExt := false
			hasDeref := false
			for len(queue) > 0 {
				cur := queue[0]
				queue = queue[1:]
				comp = append(comp, cur)
				cp := f.containers.pathOf(cur)
				ext := !cp.isBare() || !f.localDefs[cp.root] || f.funcSigDefs[cp.root] || isPackageGlobalVar(cp.root) ||
					m.externallyEscapedContainers[cp.root] || m.elemAddrTakenRoot[cp.root] || m.elementAliased[cp.root]
				if ext {
					hasExt = true
					hasDeref = true
				} else if f.addrTakenSet[cp.root] || f.addrTakenAnySet[cp.root] || m.addrReachedContainers[cp.root] {
					hasDeref = true
				}
				for _, nb := range undir[cur] {
					if !visited[nb] {
						visited[nb] = true
						queue = append(queue, nb)
					}
				}
			}
			if hasExt {
				for _, cid := range comp {
					m.compExternallyEscaped[cid] = true
					m.compDerefReachable[cid] = true
				}
			} else if hasDeref {
				for _, cid := range comp {
					m.compDerefReachable[cid] = true
				}
			}
		}
	}

	f.computeUnescapedFreshLocalPtrs(body, m)
}

func isFreshLocalPtrAlloc(info *types.Info, expr ast.Expr) bool {
	if info == nil || expr == nil {
		return false
	}
	e := unwrapParen(expr)
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			_, isCL := unwrapParen(x.X).(*ast.CompositeLit)
			return isCL
		}
	case *ast.CallExpr:
		if isBuiltinCall(info, x, "new") && len(x.Args) == 1 {
			return true
		}
	}
	return false
}

// computeUnescapedFreshLocalPtrs identifies bare local pointer variables that
// are initialized exclusively from fresh allocations (&T{...}, new(...), or nil)
// and whose address never escapes (strict allowlist over every AST occurrence),
// so unrelated field/indirect writes on other pointers cannot alias *v's direct fields.
func (f *funcFlow) computeUnescapedFreshLocalPtrs(body *ast.BlockStmt, m *containerMeta) {
	if body == nil || f.info == nil || m == nil {
		return
	}
	disqualified := make(map[types.Object]bool)
	hasFreshAlloc := make(map[types.Object]bool)

	inlineChainEscapesAddr := func(stack []ast.Node, startIdx int) bool {
		child := stack[startIdx]
		for i := startIdx - 1; i >= 0; i-- {
			p := stack[i]
			switch x := p.(type) {
			case *ast.ParenExpr:
				child = x
				continue
			case *ast.SelectorExpr:
				if x.X != child {
					return false
				}
				sel := f.info.Selections[x]
				if sel == nil {
					return false
				}
				if sel.Kind() == types.MethodVal {
					return selectionHasPtrRecv(sel) && !selectionDerefsEmbeddedPtr(sel) && !isPointerType(f.info.TypeOf(x.X))
				}
				if sel.Kind() == types.FieldVal && !isPointerType(f.info.TypeOf(x.X)) && !selectionDerefsEmbeddedPtr(sel) {
					child = x
					continue
				}
				return false
			case *ast.IndexExpr:
				if x.X == child {
					if _, isArr := isArrayType(f.info.TypeOf(x.X)); isArr {
						child = x
						continue
					}
				}
				return false
			case *ast.UnaryExpr:
				return x.Op == token.AND
			default:
				return false
			}
		}
		return false
	}

	checkIdent := func(id *ast.Ident, stack []ast.Node, nonIIFEDepth int) {
		v, ok := f.info.ObjectOf(id).(*types.Var)
		if !ok || v.IsField() || !f.localDefs[v] || f.funcSigDefs[v] || isPackageGlobalVar(v) || !isPointerType(v.Type()) || disqualified[v] {
			return
		}
		if f.addrTakenSet[v] || f.addrTakenAnySet[v] || f.closureWrittenSet[v] || nonIIFEDepth > 0 {
			disqualified[v] = true
			return
		}
		// Peel enclosing ParenExprs to find the true syntactic parent of id.
		child := ast.Node(id)
		parentIdx := len(stack) - 1
		for parentIdx >= 0 {
			if par, isParen := stack[parentIdx].(*ast.ParenExpr); isParen {
				child = par
				parentIdx--
				continue
			}
			break
		}
		if parentIdx < 0 {
			disqualified[v] = true
			return
		}
		switch p := stack[parentIdx].(type) {
		case *ast.AssignStmt:
			if (p.Tok == token.ASSIGN || p.Tok == token.DEFINE) && len(p.Lhs) == len(p.Rhs) {
				for i, l := range p.Lhs {
					if l == child {
						if isFreshLocalPtrAlloc(f.info, p.Rhs[i]) {
							hasFreshAlloc[v] = true
							return
						}
						if isNilExpr(f.info, p.Rhs[i]) {
							return
						}
						disqualified[v] = true
						return
					}
				}
				for i, r := range p.Rhs {
					if r == child && isBlankIdent(p.Lhs[i]) {
						return
					}
				}
			}
			disqualified[v] = true
		case *ast.ValueSpec:
			for i, name := range p.Names {
				if name == child {
					if len(p.Values) == 0 {
						return
					}
					if len(p.Names) == len(p.Values) {
						if isFreshLocalPtrAlloc(f.info, p.Values[i]) {
							hasFreshAlloc[v] = true
							return
						}
						if isNilExpr(f.info, p.Values[i]) {
							return
						}
					}
					disqualified[v] = true
					return
				}
			}
			disqualified[v] = true
		case *ast.SelectorExpr:
			if p.X == child {
				if sel := f.info.Selections[p]; sel != nil && sel.Kind() == types.FieldVal {
					if !inlineChainEscapesAddr(stack, parentIdx) {
						return
					}
				}
			}
			disqualified[v] = true
		case *ast.StarExpr:
			if p.X == child && !inlineChainEscapesAddr(stack, parentIdx) {
				return
			}
			disqualified[v] = true
		case *ast.BinaryExpr:
			if p.Op == token.EQL || p.Op == token.NEQ {
				var other ast.Expr
				if p.X == child {
					other = p.Y
				} else if p.Y == child {
					other = p.X
				}
				if other != nil && isNilExpr(f.info, other) {
					return
				}
			}
			disqualified[v] = true
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, p) || isUnevaluatedLenCapCall(f.info, p) {
				return
			}
			disqualified[v] = true
		case *ast.IndexExpr:
			if p.X == child {
				if _, isArrPtr := isArrayPtrType(v.Type()); isArrPtr && !inlineChainEscapesAddr(stack, parentIdx) {
					return
				}
			}
			disqualified[v] = true
		default:
			disqualified[v] = true
		}
	}

	var stack []ast.Node
	nonIIFEDepth := 0
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			top := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if lit, isLit := top.(*ast.FuncLit); isLit && !f.syncIIFELits[lit] && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) {
				nonIIFEDepth--
			}
			return false
		}
		if id, isID := n.(*ast.Ident); isID {
			checkIdent(id, stack, nonIIFEDepth)
		}
		if lit, isLit := n.(*ast.FuncLit); isLit && !f.syncIIFELits[lit] && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) {
			nonIIFEDepth++
		}
		stack = append(stack, n)
		return true
	})

	for v := range hasFreshAlloc {
		if !disqualified[v] {
			m.unescapedFreshLocalPtr[v] = true
		}
	}
}

func compatibleContainers(pa, pb canonPath) bool {
	famA := containerFamily(pa.typ)
	famB := containerFamily(pb.typ)
	if famA == 0 || famA != famB {
		return false
	}
	if famA == 2 {
		return sameUnderlyingType(pa.typ, pb.typ)
	}
	return sameUnderlyingType(containerElemType(pa.typ), containerElemType(pb.typ))
}

func (f *funcFlow) derivedBackingGraphOnly(a, b pathID) bool {
	if a == b || f.cMeta == nil {
		return false
	}
	if f.cMeta.backingAncestors[a].has(b) || f.cMeta.backingAncestors[b].has(a) {
		return true
	}
	return f.cMeta.backingAncestors[a].intersects(f.cMeta.backingAncestors[b])
}

// mayEqualContainerPath reports whether two distinct indexed/keyed container
// paths (e.g. grid[i] and grid[0], or sub[0] and grid[1] when sub := grid[1:])
// may refer to the same inner container while excluding distinct compile-time
// constants on the exact same outer container (e.g. grid[0] and grid[1]).
func (f *funcFlow) mayEqualContainerPath(pa, pb canonPath) bool {
	if pa.root == nil || pb.root == nil || len(pa.segs) == 0 || len(pb.segs) == 0 {
		return false
	}
	if pa.root == pb.root && len(pa.segs) == len(pb.segs) && !pa.equal(pb) {
		hasIdx := false
		sameRootMatch := true
		for i := range pa.segs {
			sa, sb := pa.segs[i], pb.segs[i]
			if sa.kind == pathSegField || sb.kind == pathSegField {
				if !sa.equal(sb) {
					sameRootMatch = false
					break
				}
				continue
			}
			hasIdx = true
			if sa.kind == pathSegConstIdx && sb.kind == pathSegConstIdx && sa.indexKey != sb.indexKey {
				sameRootMatch = false
				break
			}
		}
		if sameRootMatch && hasIdx {
			return true
		}
	}
	if f == nil || f.cMeta == nil {
		return false
	}
	// Compare outer container prefixes via derivedBacking (never exempting
	// distinct constant slice indices when outer containers are only derivedBacking,
	// e.g. sub := grid[1:]; sub[0][0] = nil vs grid[1][0]).
	for kA := range len(pa.segs) {
		if pa.segs[kA].kind == pathSegField {
			continue
		}
		tailLen := len(pa.segs) - (kA + 1)
		kB := len(pb.segs) - 1 - tailLen
		if kB < 0 || kB >= len(pb.segs) || pb.segs[kB].kind == pathSegField {
			continue
		}
		outerA := pa.prefixAt(kA)
		outerB := pb.prefixAt(kB)
		if outerA.equal(outerB) || !compatibleContainers(outerA, outerB) {
			continue
		}
		cidA, okA := f.containers.lookup(outerA)
		cidB, okB := f.containers.lookup(outerB)
		if !okA || !okB || cidA == cidB {
			continue
		}
		if !f.derivedBackingGraphOnly(cidA, cidB) && !f.mayEqualContainerPath(outerA, outerB) {
			continue
		}
		// Distinct constant map keys still cannot alias across map aliases;
		// slice/array constant indices CAN alias across offset-shifted derivedBacking!
		if outerA.isMap && outerB.isMap {
			sa, sb := pa.segs[kA], pb.segs[kB]
			if sa.kind == pathSegConstIdx && sb.kind == pathSegConstIdx && sa.indexKey != sb.indexKey {
				continue
			}
		}
		tailOK := true
		for t := range tailLen {
			sa := pa.segs[kA+1+t]
			sb := pb.segs[kB+1+t]
			if sa.kind == pathSegField || sb.kind == pathSegField {
				if !sa.equal(sb) {
					tailOK = false
					break
				}
				continue
			}
			if sa.kind == pathSegConstIdx && sb.kind == pathSegConstIdx && sa.indexKey != sb.indexKey {
				tailOK = false
				break
			}
		}
		if tailOK {
			return true
		}
	}
	return false
}

// derivedBacking reports whether containers a and b are related by ancestor/
// descendant or shared-ancestor reachability in the Phase-0 syntactic backing-
// derivation graph or may-equal nested container paths (explicitly excluding
// common descendants a -> cur <- b per [R-ADDR]).
func (f *funcFlow) derivedBacking(a, b pathID) bool {
	if a == b || f.cMeta == nil {
		return false
	}
	pa := f.containers.pathOf(a)
	pb := f.containers.pathOf(b)
	if !compatibleContainers(pa, pb) {
		return false
	}
	if f.derivedBackingGraphOnly(a, b) {
		return true
	}
	if f.mayEqualContainerPath(pa, pb) {
		return true
	}
	// Also check ancestors of a against b and ancestors of b against a for mayEqualContainerPath.
	matched := false
	f.cMeta.backingAncestors[a].forEach(func(ancA pathID) {
		if matched {
			return
		}
		if f.mayEqualContainerPath(f.containers.pathOf(ancA), pb) {
			matched = true
		}
	})
	if matched {
		return true
	}
	f.cMeta.backingAncestors[b].forEach(func(ancB pathID) {
		if matched {
			return
		}
		if f.mayEqualContainerPath(pa, f.containers.pathOf(ancB)) {
			matched = true
		}
	})
	return matched
}

// speculativeExternalAlias reports whether containers a and b are external/
// escaped same-family compatible containers without a directed derivation edge
// (demotion-only per [R-ADDR] and [R-COND] Row 5).
func (f *funcFlow) speculativeExternalAlias(a, b pathID) bool {
	if a == b || f.cMeta == nil || f.derivedBacking(a, b) {
		return false
	}
	pa := f.containers.pathOf(a)
	pb := f.containers.pathOf(b)
	if pa.root == nil || pb.root == nil {
		return false
	}
	famA := containerFamily(pa.typ)
	famB := containerFamily(pb.typ)
	if famA == 0 || famA != famB {
		return false
	}
	if f.isPhase0FreshLocalContainer(pa) || f.isPhase0FreshLocalContainer(pb) {
		return false
	}
	if famA == 2 {
		return sameUnderlyingType(pa.typ, pb.typ)
	}
	return sameUnderlyingType(containerElemType(pa.typ), containerElemType(pb.typ))
}

// containerParentsMayAlias reports whether container paths pParent and oParent
// share or may alias backing storage in preAssign, and whether they share the
// exact same index/key origin (sameHeader == true for identical containers,
// maps, or undemoted live slice/array-pointer aliases; sameHeader == false for
// derivedBacking reslices such as ys := xs[1:] or speculative external slices
// where distinct constant indices can alias).
func (f *funcFlow) containerParentsMayAlias(pParent, oParent canonPath, preAssign flowState) (mayAlias bool, sameHeader bool) {
	if pParent.root == nil || oParent.root == nil {
		return false, false
	}
	if pParent.equal(oParent) {
		return true, true
	}
	if !compatibleContainers(pParent, oParent) {
		return false, false
	}
	if pParent.isMap && oParent.isMap {
		if pPID, okP := f.paths.lookupPath(pParent); okP {
			if oPID, okO := f.paths.lookupPath(oParent); okO && len(preAssign.aliases) > 0 {
				if _, exists := preAssign.aliases[makeAliasPair(pPID, oPID)]; exists {
					return true, true
				}
			}
		}
		cidA, okA := f.containers.lookup(pParent)
		cidB, okB := f.containers.lookup(oParent)
		if okA && okB && (f.derivedBacking(cidA, cidB) || f.speculativeExternalAlias(cidA, cidB)) {
			return true, true
		}
		if f.mayEqualContainerPath(pParent, oParent) {
			return true, true
		}
		if fld := pParent.lastField(); fld != nil && oParent.lastField() == fld && f.fieldWriteMayAliasTarget(oParent, fld, pParent) {
			return true, true
		}
		return false, false
	}
	cidA, okA := f.containers.lookup(pParent)
	cidB, okB := f.containers.lookup(oParent)
	if okA && okB && len(preAssign.sliceAliases) > 0 {
		if mask, exists := preAssign.sliceAliases[makeAliasPair(cidA, cidB)]; exists {
			return true, mask.isUndemoted()
		}
	}
	if _, isArrPtrA := isArrayPtrType(pParent.typ); isArrPtrA {
		if _, isArrPtrB := isArrayPtrType(oParent.typ); isArrPtrB {
			if pPID, okP := f.paths.lookupPath(pParent); okP {
				if oPID, okO := f.paths.lookupPath(oParent); okO && len(preAssign.aliases) > 0 {
					if mask, exists := preAssign.aliases[makeAliasPair(pPID, oPID)]; exists {
						return true, mask.isUndemoted()
					}
				}
			}
		}
	}
	if okA && okB && f.derivedBacking(cidA, cidB) {
		return true, false
	}
	_, isValArrA := isArrayType(pParent.typ)
	_, isValArrB := isArrayType(oParent.typ)
	if isValArrA && isValArrB {
		if sameRootDisjointValuePaths(pParent, oParent) {
			return false, false
		}
		aNoPtr := !pParent.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(pParent.root)
		bNoPtr := !oParent.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(oParent.root)
		if pParent.root != oParent.root && ((aNoPtr && bNoPtr) || (aNoPtr && !f.hasAddrTakenValuePrefix(pParent)) || (bNoPtr && !f.hasAddrTakenValuePrefix(oParent))) {
			return false, false
		}
	}
	if okA && okB && f.speculativeExternalAlias(cidA, cidB) {
		return true, false
	}
	if f.mayEqualContainerPath(pParent, oParent) {
		return true, false
	}
	if fld := pParent.lastField(); fld != nil && oParent.lastField() == fld && f.fieldWriteMayAliasTarget(oParent, fld, pParent) {
		return true, false
	}
	return false, false
}

// containerElemWriteMayAlias reports whether element paths aElem and bElem
// (each ending in a slice/array/map index segment) may refer to the same
// backing element in preAssign.
func (f *funcFlow) containerElemWriteMayAlias(aElem, bElem canonPath, preAssign flowState) bool {
	if len(aElem.segs) == 0 || len(bElem.segs) == 0 {
		return false
	}
	sa := aElem.segs[len(aElem.segs)-1]
	sb := bElem.segs[len(bElem.segs)-1]
	if sa.kind == pathSegField || sb.kind == pathSegField {
		return false
	}
	aParent, okA := aElem.parentPath()
	bParent, okB := bElem.parentPath()
	if !okA || !okB {
		return false
	}
	mayAlias, sameHeader := f.containerParentsMayAlias(aParent, bParent, preAssign)
	if !mayAlias {
		return false
	}
	if sameHeader && sa.kind == pathSegConstIdx && sb.kind == pathSegConstIdx && sa.indexKey != sb.indexKey {
		return false
	}
	return true
}

func (f *funcFlow) isPhase0FreshLocalContainer(p canonPath) bool {
	if p.root == nil || f.cMeta == nil || !p.isBare() {
		return false
	}
	return f.cMeta.phase0FreshLocal[p.root]
}

// isUnescapedLocalStorageContainer implements [R-COND] clause (d) for
// container-level backing-storage hard proofs (allElemsHard, initConst).
func (f *funcFlow) isUnescapedLocalStorageContainer(p canonPath) bool {
	if !f.isPhase0FreshLocalContainer(p) {
		return false
	}
	return !f.cMeta.elemAddrTakenRoot[p.root] && !f.cMeta.elemClosureMutated[p.root]
}

// isUnescapedLocalHeader implements [R-COND]'s header-level retention predicate
// for knownLen across NonTargetingOps and Row-4a by-value slice calls.
func (f *funcFlow) isUnescapedLocalHeader(p canonPath) bool {
	if p.root == nil || isPackageGlobalVar(p.root) {
		return false
	}
	if p.hasPointerOrMapHop() {
		return false
	}
	if f.addrTakenSet[p.root] || f.closureWrittenSet[p.root] {
		return false
	}
	if f.cMeta != nil {
		if f.cMeta.closureMutatedHeaders[p.root] {
			return false
		}
		for _, seg := range p.segs {
			if seg.field != nil && (f.cMeta.addrTakenFields[seg.field] || f.cMeta.closureMutatedFields[seg.field]) {
				return false
			}
		}
	}
	if f.isFuncLit && !f.localDefs[p.root] && !f.funcSigDefs[p.root] && f.enclosingMutatedObjs[p.root] {
		return false
	}
	return true
}

func (f *funcFlow) hasAddrTakenValuePrefix(p canonPath) bool {
	if p.root == nil {
		return false
	}
	if f.addrTakenSet[p.root] {
		return true
	}
	if f.cMeta != nil {
		if f.cMeta.elementAliased[p.root] || f.cMeta.elemAddrTakenRoot[p.root] {
			return true
		}
		for i := 0; i < len(p.segs)-1; i++ {
			if fld := p.segs[i].field; fld != nil && f.cMeta.addrTakenFields[fld] {
				return true
			}
		}
	}
	return false
}

func (f *funcFlow) pathHasEscapedIndexVar(p canonPath) bool {
	for _, seg := range p.segs {
		if (seg.kind == pathSegVarIdx || seg.kind == pathSegSelKey) && seg.indexVar != nil && f.isEscapedObj(seg.indexVar) {
			return true
		}
	}
	return false
}

// markSliceElemInBounds sets Phase-1a inBounds on p (and any interned paths in
// f.paths sharing the same slice/array element prefix, plus live undemoted
// sliceAliases) upon synchronous direct evaluation/guard/deref/write/&xs[i]/range.
func (f *funcFlow) markSliceElemInBounds(p canonPath, state *flowState) {
	if f == nil || state == nil || !state.reachable || p.root == nil {
		return
	}
	// Walk every slice/array index prefix of p (e.g. boxes[i] in boxes[i].Ptr).
	for k := 1; k <= len(p.segs); k++ {
		if p.segs[k-1].kind == pathSegField || p.segs[k-1].isMapIndex {
			continue
		}
		elemPref := p.prefixAt(k)
		parent := p.prefixAt(k - 1)
		if containerFamily(parent.typ) != 1 {
			continue
		}
		markOnBase := func(ep canonPath) {
			for _, id := range f.paths.byRoot[ep.root] {
				if f.paths.paths[id].hasPrefix(ep) {
					state.inBounds.set(id)
				}
			}
		}
		markOnBase(elemPref)
		if cid, okC := f.containers.lookup(parent); okC && len(state.sliceAliases) > 0 {
			forEachAliasInMap(state.sliceAliases, cid, func(otherCID pathID, mask linkDemoteMask) {
				if !mask.isUndemoted() {
					return
				}
				otherSlice := f.containers.pathOf(otherCID)
				if rebased, okR := otherSlice.appendSuffix(elemPref, len(parent.segs)); okR {
					markOnBase(rebased)
				}
			})
		}
	}
}

func (f *funcFlow) getContainerFact(state flowState, cid pathID) containerFact {
	if fact, ok := state.containers[cid]; ok {
		return fact
	}
	p := f.containers.pathOf(cid)
	if n, ok := isArrayType(p.typ); ok {
		return containerFact{knownLen: int(n)}
	}
	if n, ok := isArrayPtrType(p.typ); ok {
		return containerFact{knownLen: int(n)}
	}
	return containerFact{knownLen: -1}
}

func (s *flowState) setContainerFact(cid pathID, fact containerFact) {
	fact.normalize()
	if fact.isEmpty() {
		delete(s.containers, cid)
		if len(s.containers) == 0 {
			s.containers = nil
		}
		return
	}
	if s.containers == nil {
		s.containers = make(containerStateMap)
	}
	s.containers[cid] = fact
}

// seedZeroValueField seeds zero-value pointer/map knownNil and empty/zero-array
// container facts on fieldPath of type fldType, recursing across nested value
// structs up to maxTrackedPathDepth.
func (f *funcFlow) seedZeroValueField(fieldPath canonPath, fldType types.Type, out *flowState, visited map[*types.Struct]bool) {
	if fieldPath.root == nil || fldType == nil || fieldPath.depth > maxTrackedPathDepth {
		return
	}
	if isSliceType(fldType) {
		if cid, ok := f.containers.lookup(fieldPath); ok {
			out.setContainerFact(cid, containerFact{allElemsHard: true, knownLen: 0})
		}
		return
	}
	if isMapType(fldType) {
		if pid, ok := f.paths.lookupPath(fieldPath); ok {
			out.knownNil.set(pid)
		}
		if cid, ok := f.containers.lookup(fieldPath); ok {
			out.setContainerFact(cid, containerFact{allElemsHard: true, knownLen: -1})
		}
		return
	}
	if n, ok := isArrayType(fldType); ok {
		if cid, okC := f.containers.lookup(fieldPath); okC {
			if n == 0 {
				out.setContainerFact(cid, containerFact{allElemsHard: true, knownLen: 0})
			} else {
				out.setContainerFact(cid, containerFact{knownLen: int(n), knownZeroInit: true, allElemsKnownNil: true})
			}
		}
		if n > 0 && isPtrOrMapType(containerElemType(fldType)) {
			f.paths.pathsInContainer(fieldPath).forEach(func(pid pathID) {
				ep := f.paths.pathOf(pid)
				if len(ep.segs) == len(fieldPath.segs)+1 {
					out.knownNil.set(pid)
				}
			})
		}
		return
	}
	if isPointerType(fldType) {
		if pid, ok := f.paths.lookupPath(fieldPath); ok {
			out.knownNil.set(pid)
		}
		return
	}
	if st, isStruct := fldType.Underlying().(*types.Struct); isStruct {
		f.seedZeroValueSubPathsVisited(fieldPath, st, out, visited)
	}
}

// seedZeroValueSubPaths seeds zero-value pointer/map knownNil and container
// facts across all direct fields (and nested value structs up to depth 3) of dstPath.
func (f *funcFlow) seedZeroValueSubPaths(dstPath canonPath, st *types.Struct, out *flowState) {
	f.seedZeroValueSubPathsVisited(dstPath, st, out, nil)
}

func (f *funcFlow) seedZeroValueSubPathsVisited(dstPath canonPath, st *types.Struct, out *flowState, visited map[*types.Struct]bool) {
	if st == nil || dstPath.root == nil || visited[st] {
		return
	}
	if visited == nil {
		visited = make(map[*types.Struct]bool)
	}
	visited[st] = true
	defer delete(visited, st)
	for i := range st.NumFields() {
		fld := st.Field(i)
		fp := dstPath.appendField(fld)
		if fp.depth > maxTrackedPathDepth {
			continue
		}
		f.seedZeroValueField(fp, fld.Type(), out, visited)
	}
}

// seedZeroValueDecl initializes container and sub-path states for zero-valued
// local declarations (`var xs []*T`, `var m map[K]V`, `var arr [N]*T`, `var u User`).
func (f *funcFlow) seedZeroValueDecl(lhs ast.Expr, out *flowState) {
	id := baseIdentOf(lhs)
	if id == nil || id.Name == "_" {
		return
	}
	v, ok := f.info.ObjectOf(id).(*types.Var)
	if !ok || v.Type() == nil {
		return
	}
	p := bareVarPath(v)
	f.seedZeroValueField(p, v.Type(), out, nil)
}

// isDirectSelfAppend reports whether `lhs = append(lhs, ...)` directly appends
// onto the exact same slice path lhs (preserving existing [0, len) per-index
// facts, check history, postReportNonNil, and aliases per [R-COPY]).
func (f *funcFlow) isDirectSelfAppend(lhs, rhs ast.Expr) bool {
	call, ok := unwrapParen(rhs).(*ast.CallExpr)
	if !ok || !isBuiltinCall(f.info, call, "append") || len(call.Args) == 0 {
		return false
	}
	lhsP, stL := decomposePath(f.info, lhs)
	argP, stA := decomposePath(f.info, call.Args[0])
	return stL == pathOK && stA == pathOK && lhsP.equal(argP) && isSliceType(lhsP.typ)
}

// applyCompositeLitStructInit initializes sub-path pointer/map facts from a
// struct composite literal `&S{...}` or `S{...}` assigned to dstPath.
func (f *funcFlow) applyCompositeLitStructInit(dstPath canonPath, lit *ast.CompositeLit, preAssign flowState, lhsKilled, allEffects map[types.Object]bool, ms multiAssignScope, out *flowState, ec *evalCtx) {
	if lit == nil || dstPath.root == nil {
		return
	}
	t := f.info.TypeOf(lit)
	if t == nil {
		return
	}
	st, ok := derefType(t).Underlying().(*types.Struct)
	if !ok {
		return
	}
	initFields := make(map[*types.Var]ast.Expr, len(lit.Elts))
	for i, elt := range lit.Elts {
		if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
			if fid := baseIdentOf(kv.Key); fid != nil {
				if fv, okF := f.info.ObjectOf(fid).(*types.Var); okF {
					initFields[fv] = kv.Value
				}
			}
		} else if i < st.NumFields() {
			initFields[st.Field(i)] = elt
		}
	}
	for i := range st.NumFields() {
		fld := st.Field(i)
		fieldPath := dstPath.appendField(fld)
		if fieldPath.depth > maxTrackedPathDepth {
			continue
		}
		valExpr, provided := initFields[fld]
		if !provided {
			f.seedZeroValueField(fieldPath, fld.Type(), out, nil)
			if ec == nil || !ec.hardOnly {
				f.applyZeroValuePolicy(fieldPath, fld.Type(), lit.Pos(), true, out, nil)
			}
			continue
		}
		if isPtrOrMapType(fld.Type()) {
			if pid, okP := f.paths.lookupPath(fieldPath); okP {
				f.applyPointerAssignCore(pid, valExpr, preAssign, lhsKilled, allEffects, out, ec, true)
				f.applyDirectAssignPolicy(pid, valExpr, valExpr, false, preAssign, allEffects, out, ec)
			}
		}
		// Recurse into nested struct literals (&Inner{...} / Inner{...}) or container literals.
		f.applyRHSCompositeAndContainerInit(fieldPath, valExpr, preAssign, lhsKilled, allEffects, ms, out, ec)
	}
}

// applyRHSCompositeAndContainerInit handles composite literals (struct, slice,
// array, map), make, append, reslices, and container copies on rhs assigned to
// dstPath.
func (f *funcFlow) applyRHSCompositeAndContainerInit(
	dstPath canonPath,
	rhs ast.Expr,
	preAssign flowState,
	lhsKilled, allEffects map[types.Object]bool,
	ms multiAssignScope,
	out *flowState,
	ec *evalCtx,
) {
	if rhs == nil || dstPath.root == nil {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	r := unwrapParen(rhs)

	// 1. Struct literal `&S{...}` or `S{...}` (or elided `{...}`).
	if u, ok := r.(*ast.UnaryExpr); ok && u.Op == token.AND {
		if cl, okCL := unwrapParen(u.X).(*ast.CompositeLit); okCL {
			if _, isArr := isArrayType(f.info.TypeOf(cl)); isArr {
				f.applyContainerLitInit(dstPath, cl, preAssign, allEffects, out, hardOnly)
				return
			}
			f.applyCompositeLitStructInit(dstPath, cl, preAssign, lhsKilled, allEffects, ms, out, ec)
			return
		}
		// Pointer-to-array `p := &arr`.
		if srcP, st := decomposePath(f.info, u.X); st == pathOK {
			if arrLen, isArr := isArrayType(srcP.typ); isArr {
				if dstCID, okD := f.containers.lookup(dstPath); okD {
					var fact containerFact
					if srcCID, okS := f.containers.lookup(srcP); okS && !srcP.usesAnyObj(allEffects) {
						fact = f.getContainerFact(preAssign, srcCID).clone()
						f.adjustCopiedContainerFactForMultiAssign(&fact, ms, srcP, preAssign, hardOnly, true, 0)
					} else {
						fact = containerFact{knownLen: int(arrLen)}
					}
					fact.knownLen = int(arrLen)
					out.setContainerFact(dstCID, fact)
				}
				return
			}
		}
		return
	}
	if cl, okCL := r.(*ast.CompositeLit); okCL {
		t := f.info.TypeOf(cl)
		if isContainerType(t) {
			f.applyContainerLitInit(dstPath, cl, preAssign, allEffects, out, hardOnly)
			return
		}
		f.applyCompositeLitStructInit(dstPath, cl, preAssign, lhsKilled, allEffects, ms, out, ec)
		return
	}

	if call, okCall := r.(*ast.CallExpr); okCall && isBuiltinCall(f.info, call, "new") && len(call.Args) == 1 {
		argTV, okArg := f.info.Types[call.Args[0]]
		if okArg && argTV.IsType() {
			newType := f.info.TypeOf(call)
			if st, isStruct := derefType(newType).Underlying().(*types.Struct); isStruct {
				f.seedZeroValueSubPaths(dstPath, st, out)
				if !hardOnly {
					f.applyZeroValuePolicy(dstPath, derefType(newType), call.Pos(), true, out, nil)
				}
				return
			}
			if arrLen, isArr := isArrayPtrType(newType); isArr {
				if dstCID, okD := f.containers.lookup(dstPath); okD {
					if arrLen == 0 {
						pol := NewContainerPolicyState(OriginSet{})
						ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
						out.setContainerFact(dstCID, containerFact{allElemsHard: true, knownLen: 0, policy: containerPolicyPtr(pol, !hardOnly)})
					} else {
						pol := NewContainerPolicyState(OriginSet{})
						ApplyCompleteOverwriteTriggerD(&pol, true, OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, call.Pos()))
						out.setContainerFact(dstCID, containerFact{knownLen: int(arrLen), knownZeroInit: true, allElemsKnownNil: true, policy: containerPolicyPtr(pol, !hardOnly)})
					}
				}
				if arrLen > 0 && isPtrOrMapType(containerElemType(newType)) {
					f.paths.pathsInContainer(dstPath).forEach(func(pid pathID) {
						ep := f.paths.pathOf(pid)
						if len(ep.segs) == len(dstPath.segs)+1 {
							out.knownNil.set(pid)
						}
					})
				}
				return
			}
			return
		}
		// Go 1.26+ new(expr) value form: never assume zero-value initialization.
		// When expr has non-pointer value type (e.g. T{P: &T{}} or [1]*T{...}),
		// delegate initialization to expr itself; otherwise leave dereferenced
		// contents conservatively unknown.
		if okArg && argTV.Type != nil && !isPointerType(argTV.Type) {
			f.applyRHSCompositeAndContainerInit(dstPath, call.Args[0], preAssign, lhsKilled, allEffects, ms, out, ec)
			f.copySubPathsForAssign(dstPath, call.Args[0], preAssign, lhsKilled, allEffects, ms, out, ec)
		}
		return
	}

	// Container-specific RHS transfers.
	dstCID, hasDstCID := f.containers.lookup(dstPath)
	if !hasDstCID {
		return
	}
	if isNilExpr(f.info, r) {
		nf := nilContainerFactForType(dstPath.typ)
		if !hardOnly {
			pol := NewContainerPolicyState(OriginSet{})
			ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
			nf.setPolicy(pol)
		}
		out.setContainerFact(dstCID, nf)
		return
	}
	switch x := r.(type) {
	case *ast.CallExpr:
		if isBuiltinCall(f.info, x, "make") {
			f.applyMakeContainerInit(dstPath, dstCID, x, out, hardOnly)
			return
		}
		if isBuiltinCall(f.info, x, "append") && len(x.Args) >= 1 {
			f.applyAppendContainerInit(dstPath, dstCID, x, preAssign, allEffects, ms, out, ec)
			return
		}
		// Type conversions: [N]*T(s), (*[N]*T)(s), MySlice(s), MyMap(m).
		if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
			f.applyContainerConvInit(dstCID, tv.Type, x.Args[0], preAssign, allEffects, ms, out, hardOnly)
			return
		}
		// Opaque call returning container: reset to entry baseline.
		df := f.defaultContainerFactForType(dstPath.typ)
		if !hardOnly {
			df.setPolicy(NewContainerPolicyState(OriginSet{}))
		}
		out.setContainerFact(dstCID, df)
		return

	case *ast.SliceExpr:
		f.applyResliceContainerInit(dstCID, x, preAssign, allEffects, ms, out, hardOnly)
		return

	default:
		if srcP, st := decomposePath(f.info, r); st == pathOK {
			if srcCID, okS := f.containers.lookup(srcP); okS && !srcP.usesAnyObj(allEffects) {
				fact := f.getContainerFact(preAssign, srcCID).clone()
				f.adjustCopiedContainerFactForMultiAssign(&fact, ms, srcP, preAssign, hardOnly, false, 0)
				out.setContainerFact(dstCID, fact)
				if isSliceType(dstPath.typ) && isSliceType(srcP.typ) && !dstPath.equal(srcP) &&
					!srcP.usesAnyObj(lhsKilled) {
					if _, isStar := r.(*ast.StarExpr); !isStar {
						addAliasInMap(&out.sliceAliases, dstCID, srcCID, linkU)
					}
				}
				return
			}
		}
		df := f.defaultContainerFactForType(dstPath.typ)
		if !hardOnly {
			df.setPolicy(NewContainerPolicyState(OriginSet{}))
		}
		out.setContainerFact(dstCID, df)
	}
}

func nilContainerFactForType(t types.Type) containerFact {
	if arrLen, ok := isArrayPtrType(t); ok && arrLen > 0 {
		return containerFact{knownLen: int(arrLen)}
	}
	if isMapType(t) {
		return containerFact{allElemsHard: true, knownLen: -1}
	}
	return containerFact{allElemsHard: true, knownLen: 0}
}

func (f *funcFlow) defaultContainerFactForType(t types.Type) containerFact {
	if n, ok := isArrayType(t); ok {
		return containerFact{knownLen: int(n)}
	}
	if n, ok := isArrayPtrType(t); ok {
		return containerFact{knownLen: int(n)}
	}
	return containerFact{knownLen: -1}
}

func (f *funcFlow) applyMakeContainerInit(dstPath canonPath, dstCID pathID, call *ast.CallExpr, out *flowState, hardOnly bool) {
	emptyPol := NewContainerPolicyState(OriginSet{})
	ApplyCompleteOverwriteTriggerD(&emptyPol, false, OriginSet{})
	zeroPol := NewContainerPolicyState(OriginSet{})
	if isPtrOrMapType(containerElemType(dstPath.typ)) {
		ApplyCompleteOverwriteTriggerD(&zeroPol, true, OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, call.Pos()))
	} else {
		ApplyCompleteOverwriteTriggerD(&zeroPol, false, OriginSet{})
	}
	if isMapType(dstPath.typ) {
		out.setContainerFact(dstCID, containerFact{allElemsHard: true, knownLen: -1, policy: containerPolicyPtr(emptyPol, !hardOnly)})
		return
	}
	if !isSliceType(dstPath.typ) || len(call.Args) < 2 {
		return
	}
	if val, ok := intConstVal(f.info, call.Args[1]); ok {
		if n, exact := constant.Int64Val(val); exact && n >= 0 {
			if n == 0 {
				out.setContainerFact(dstCID, containerFact{allElemsHard: true, knownLen: 0, policy: containerPolicyPtr(emptyPol, !hardOnly)})
				return
			}
			out.setContainerFact(dstCID, containerFact{knownLen: int(n), knownZeroInit: true, allElemsKnownNil: true, policy: containerPolicyPtr(zeroPol, !hardOnly)})
			f.paths.pathsInContainer(dstPath).forEach(func(pid pathID) {
				ep := f.paths.pathOf(pid)
				if len(ep.segs) == len(dstPath.segs)+1 && (ep.isPtr || ep.isMap) {
					out.knownNil.set(pid)
				}
			})
			return
		}
	}
	out.setContainerFact(dstCID, containerFact{knownLen: -1, knownZeroInit: true, allElemsKnownNil: true, policy: containerPolicyPtr(zeroPol, !hardOnly)})
}

// isGuaranteedNonNilLitElem reports whether a composite-literal or append
// element expression is guaranteed non-nil in state without retroactively
// trusting state-based facts on paths mutated during expression evaluation
// (blockedObjs) or when an uncaptured inline closure may have mutated state
// (blockAllStatePaths).
func (f *funcFlow) isGuaranteedNonNilLitElem(
	expr ast.Expr,
	state flowState,
	hardOnly bool,
	blockedObjs map[types.Object]bool,
	blockAllStatePaths bool,
) bool {
	if expr == nil {
		return false
	}
	if isGuaranteedNonNilExpr(f.info, expr) {
		return true
	}
	if blockAllStatePaths {
		return false
	}
	if p, st := resolveTrackedPath(f.info, expr); st == pathOK {
		if p.usesAnyObj(blockedObjs) {
			return false
		}
		if pid, ok := f.paths.lookupPath(p); ok {
			if hardOnly {
				return state.isHardProvenNonNil(pid)
			}
			return state.nonNil.has(pid)
		}
	}
	return false
}

func (f *funcFlow) isDefaultOnlyTrustedLitElem(
	expr ast.Expr,
	state flowState,
	blockedObjs map[types.Object]bool,
	blockAllStatePaths bool,
) bool {
	if expr == nil || blockAllStatePaths || isGuaranteedNonNilExpr(f.info, expr) {
		return false
	}
	if p, st := resolveTrackedPath(f.info, expr); st == pathOK && !p.usesAnyObj(blockedObjs) {
		if pid, ok := f.paths.lookupPath(p); ok {
			return state.defaultOnlyTrusted.has(pid)
		}
	}
	return false
}

func (f *funcFlow) isStrictNonNilLitElem(
	expr ast.Expr,
	state flowState,
	blockedObjs map[types.Object]bool,
	blockAllStatePaths bool,
) bool {
	return f.isGuaranteedNonNilLitElem(expr, state, false, blockedObjs, blockAllStatePaths) &&
		!f.isDefaultOnlyTrustedLitElem(expr, state, blockedObjs, blockAllStatePaths)
}

func (f *funcFlow) isStrictNonNilRHS(rhs ast.Expr, state flowState) bool {
	if !f.isGuaranteedNonNilRHS(rhs, state, false) {
		return false
	}
	if f.isGuaranteedNonNilExpr(rhs) {
		return true
	}
	if p, st := resolveTrackedPath(f.info, rhs); st == pathOK {
		if pid, ok := f.paths.lookupPath(p); ok && state.defaultOnlyTrusted.has(pid) {
			return false
		}
	}
	return true
}

func (f *funcFlow) isKnownNilLitElem(
	expr ast.Expr,
	state flowState,
	blockedObjs map[types.Object]bool,
	blockAllStatePaths bool,
) bool {
	if expr == nil {
		return false
	}
	if isNilExpr(f.info, expr) {
		return true
	}
	if blockAllStatePaths {
		return false
	}
	if p, st := resolveTrackedPath(f.info, expr); st == pathOK {
		if p.usesAnyObj(blockedObjs) {
			return false
		}
		if pid, ok := f.paths.lookupPath(p); ok && state.knownNil.has(pid) {
			return true
		}
	}
	return false
}

func (f *funcFlow) applyContainerLitInit(
	dstPath canonPath,
	cl *ast.CompositeLit,
	preAssign flowState,
	allEffects map[types.Object]bool,
	out *flowState,
	hardOnly bool,
) {
	dstCID, hasCID := f.containers.lookup(dstPath)
	blockAll := allEffects == nil && exprHasSideEffectCallOrRecv(f.info, cl)
	if isMapType(f.info.TypeOf(cl)) {
		allHard := true
		allSoft := true
		var seededConstPIDs bitSet
		for _, elt := range cl.Elts {
			kv, ok := elt.(*ast.KeyValueExpr)
			if !ok {
				continue
			}
			g1a := f.isGuaranteedNonNilLitElem(kv.Value, preAssign, true, allEffects, blockAll)
			g1b := g1a || (!hardOnly && f.isGuaranteedNonNilLitElem(kv.Value, preAssign, false, allEffects, blockAll))
			g1bStrict := g1a || (!hardOnly && f.isStrictNonNilLitElem(kv.Value, preAssign, allEffects, blockAll))
			if !g1a {
				allHard = false
			}
			if !g1bStrict {
				allSoft = false
			}
			if seg, srcK, canonK, okK := resolveStableIndex(f.info, kv.Key, true); okK && seg.kind == pathSegConstIdx {
				seg.isMapIndex = true
				elemType := containerElemType(dstPath.typ)
				if isPtrOrMapType(elemType) && dstPath.depth+1 <= maxTrackedPathDepth {
					ep := dstPath.appendSeg(seg, "["+srcK+"]", "["+canonK+"]", elemType)
					if pid, okP := f.paths.lookupPath(ep); okP {
						seededConstPIDs.set(pid)
						out.nonNil.clear(pid)
						out.policyTrusted.clear(pid)
						out.defaultOnlyTrusted.clear(pid)
						out.knownNil.clear(pid)
						if g1a {
							out.setProvenNonNil(pid)
						} else if !hardOnly && g1b {
							if f.isDefaultOnlyTrustedLitElem(kv.Value, preAssign, allEffects, blockAll) {
								out.setDefaultOnlyTrustedNonNil(pid)
							} else {
								out.setPolicyTrustedNonNil(pid)
							}
						} else if isNilExpr(f.info, kv.Value) {
							out.knownNil.set(pid)
						}
					}
				}
			} else if !seededConstPIDs.isEmpty() {
				// A later non-constant key may equal any earlier constant key
				// in the same literal and overwrite its value in source order.
				valMayBeNonNil := !isNilExpr(f.info, kv.Value)
				isDefOnly := !hardOnly && g1b && f.isDefaultOnlyTrustedLitElem(kv.Value, preAssign, allEffects, blockAll)
				seededConstPIDs.forEach(func(pid pathID) {
					if valMayBeNonNil {
						out.knownNil.clear(pid)
					}
					if !g1a {
						if !hardOnly && g1b {
							if out.isHardProvenNonNil(pid) {
								out.policyTrusted.set(pid)
							}
							if isDefOnly && out.nonNil.has(pid) {
								out.defaultOnlyTrusted.set(pid)
							}
						} else {
							out.nonNil.clear(pid)
							out.policyTrusted.clear(pid)
							out.defaultOnlyTrusted.clear(pid)
						}
					}
				})
			}
		}
		if hasCID {
			outFact := containerFact{
				allElemsHard: allHard,
				allElemsSoft: !allHard && allSoft && !hardOnly,
				knownLen:     -1,
			}
			if !hardOnly {
				pol, d, _ := f.evalContainerExprPolicyWithEffects(cl, preAssign, outFact, allEffects)
				outFact.setPolicy(pol)
				outFact.exportedDepth = d
				outFact.hasExportedDepth = true
			}
			out.setContainerFact(dstCID, outFact)
		}
		return
	}

	// Slice or array composite literal.
	litType := f.info.TypeOf(cl)
	explicitLen := -1
	if n, isArr := isArrayType(litType); isArr {
		explicitLen = int(n)
	}
	var initHard, initSoft bitSet
	seenIdx := make(map[int]bool, len(cl.Elts))
	curIdx := 0
	maxIdx := -1
	allHard := true
	allSoft := true
	allKnownNil := true
	hasNilOrOmitted := false
	elemType := containerElemType(dstPath.typ)

	for _, elt := range cl.Elts {
		valExpr := elt
		idx := curIdx
		if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
			if cVal, ok := intConstVal(f.info, kv.Key); ok {
				if v, exact := constant.Int64Val(cVal); exact && v >= 0 {
					idx = int(v)
				}
			}
			valExpr = kv.Value
		}
		seenIdx[idx] = true
		if idx > maxIdx {
			maxIdx = idx
		}
		curIdx = idx + 1

		g1a := f.isGuaranteedNonNilLitElem(valExpr, preAssign, true, allEffects, blockAll)
		g1b := g1a || (!hardOnly && f.isGuaranteedNonNilLitElem(valExpr, preAssign, false, allEffects, blockAll))
		g1bStrict := g1a || (!hardOnly && f.isStrictNonNilLitElem(valExpr, preAssign, allEffects, blockAll))
		isKN := f.isKnownNilLitElem(valExpr, preAssign, allEffects, blockAll)
		if !isKN {
			allKnownNil = false
		}
		if g1a {
			if idx < 64 {
				initHard.set(pathID(idx))
				initSoft.set(pathID(idx))
			}
		} else {
			allHard = false
			if g1bStrict {
				if idx < 64 {
					initSoft.set(pathID(idx))
				}
			} else {
				allSoft = false
				if isKN {
					hasNilOrOmitted = true
				}
			}
		}
		if isPtrOrMapType(elemType) && dstPath.depth+1 <= maxTrackedPathDepth {
			kStr := constant.MakeInt64(int64(idx)).ExactString()
			seg := pathSeg{kind: pathSegConstIdx, indexKey: kStr}
			ep := dstPath.appendSeg(seg, "["+kStr+"]", "["+kStr+"]", elemType)
			if pid, okP := f.paths.lookupPath(ep); okP {
				if g1a {
					out.setProvenNonNil(pid)
				} else if !hardOnly && g1b {
					if f.isDefaultOnlyTrustedLitElem(valExpr, preAssign, allEffects, blockAll) {
						out.setDefaultOnlyTrustedNonNil(pid)
					} else {
						out.setPolicyTrustedNonNil(pid)
					}
				} else if isNilExpr(f.info, valExpr) {
					out.knownNil.set(pid)
				}
			}
		} else if isContainerType(elemType) && dstPath.depth+1 <= maxTrackedPathDepth {
			if nestedCL, okCL := unwrapParen(valExpr).(*ast.CompositeLit); okCL {
				kStr := constant.MakeInt64(int64(idx)).ExactString()
				seg := pathSeg{kind: pathSegConstIdx, indexKey: kStr}
				ep := dstPath.appendSeg(seg, "["+kStr+"]", "["+kStr+"]", elemType)
				f.applyContainerLitInit(ep, nestedCL, preAssign, allEffects, out, hardOnly)
			}
		}
	}
	totalLen := maxIdx + 1
	if explicitLen >= 0 {
		totalLen = explicitLen
	}
	if len(seenIdx) < totalLen {
		allHard = false
		allSoft = false
		hasNilOrOmitted = true
	}
	if totalLen == 0 {
		allHard = true
		allSoft = false
		allKnownNil = false
		hasNilOrOmitted = false
	}
	if hasCID {
		outFact := containerFact{
			allElemsHard:     allHard,
			allElemsSoft:     !allHard && allSoft && !hardOnly,
			allElemsKnownNil: allKnownNil && totalLen > 0,
			knownLen:         totalLen,
			initConst:        initHard,
			softInitConst:    initSoft,
			knownZeroInit:    hasNilOrOmitted && !allHard && !allSoft,
		}
		if !hardOnly {
			pol, d, _ := f.evalContainerExprPolicy(cl, preAssign, outFact)
			outFact.setPolicy(pol)
			outFact.exportedDepth = d
			outFact.hasExportedDepth = true
		}
		out.setContainerFact(dstCID, outFact)
	}
}

func (f *funcFlow) convertContainerFact(dstType types.Type, srcFact containerFact, hardOnly bool) containerFact {
	arrLen, isFixed := isArrayType(dstType)
	if !isFixed {
		arrLen, isFixed = isArrayPtrType(dstType)
	}
	if isFixed {
		if arrLen == 0 {
			return containerFact{allElemsHard: true, knownLen: 0}
		}
		n := int(arrLen)
		var initH, initS bitSet
		for c := range min(n, 64) {
			if srcFact.allElemsHard || srcFact.initConst.has(pathID(c)) {
				initH.set(pathID(c))
				initS.set(pathID(c))
			} else if !hardOnly && (srcFact.allElemsSoft || srcFact.softInitConst.has(pathID(c))) {
				initS.set(pathID(c))
			}
		}
		fact := containerFact{
			allElemsHard:     srcFact.allElemsHard,
			allElemsSoft:     !hardOnly && !srcFact.allElemsHard && srcFact.allElemsSoft,
			allElemsKnownNil: srcFact.allElemsKnownNil,
			knownLen:         n,
			initConst:        initH,
			softInitConst:    initS,
			knownZeroInit:    srcFact.knownZeroInit,
		}
		fact.promoteIfComplete()
		return fact
	}
	return srcFact.clone()
}

func (f *funcFlow) applyContainerConvInit(dstCID pathID, dstType types.Type, arg ast.Expr, preAssign flowState, allEffects map[types.Object]bool, ms multiAssignScope, out *flowState, hardOnly bool) {
	if isNilExpr(f.info, arg) {
		nf := nilContainerFactForType(dstType)
		if !hardOnly {
			pol := NewContainerPolicyState(OriginSet{})
			ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
			nf.setPolicy(pol)
		}
		out.setContainerFact(dstCID, nf)
		return
	}
	convMS := ms
	if _, isValArr := isArrayType(dstType); isValArr {
		// Go 1.20+ value-array conversion [N]*T(s) copies elements before LHS writes.
		convMS = multiAssignScope{}
	}
	srcFact := f.evalContainerExprFactScoped(arg, preAssign, hardOnly, allEffects, convMS, false)
	convFact := f.convertContainerFact(dstType, srcFact, hardOnly)
	if !hardOnly {
		pol, d, _ := f.evalContainerExprPolicyWithEffects(arg, preAssign, srcFact, allEffects)
		if convFact.knownLen < 0 || convFact.knownLen > MaxTrackedContainerSlots || srcFact.knownLen < 0 || srcFact.knownLen > MaxTrackedContainerSlots {
			pol.UniversalFold()
		}
		if convFact.allElemsHard || convFact.knownLen == 0 {
			ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
		}
		convFact.setPolicy(pol)
		convFact.exportedDepth = d
		convFact.hasExportedDepth = true
	}
	out.setContainerFact(dstCID, convFact)
}

// evalContainerExprFact computes the containerFact for any container-typed
// expression (named path, nil, composite literal, make, new, slice expression,
// append, or container type conversion) so range loops, reslices, and append
// handle anonymous/inline container expressions identically to bound locals.
func (f *funcFlow) evalContainerExprFact(expr ast.Expr, preState flowState, hardOnly bool) containerFact {
	return f.evalContainerExprFactScoped(expr, preState, hardOnly, nil, multiAssignScope{}, false)
}

func (f *funcFlow) evalContainerExprFactScoped(expr ast.Expr, preState flowState, hardOnly bool, allEffects map[types.Object]bool, ms multiAssignScope, includeValueArray bool) containerFact {
	return f.evalContainerExprFactScopedWithMinIdx(expr, preState, hardOnly, allEffects, ms, includeValueArray, 0)
}

func (f *funcFlow) evalContainerExprFactScopedWithMinIdx(expr ast.Expr, preState flowState, hardOnly bool, allEffects map[types.Object]bool, ms multiAssignScope, includeValueArray bool, minAffectedIdx int64) containerFact {
	if expr == nil || f.info == nil {
		return containerFact{knownLen: -1}
	}
	r := unwrapParen(expr)
	t := f.info.TypeOf(r)
	if isNilExpr(f.info, r) {
		return nilContainerFactForType(t)
	}
	switch x := r.(type) {
	case *ast.CompositeLit:
		blockAll := allEffects == nil && exprHasSideEffectCallOrRecv(f.info, x)
		if isMapType(t) {
			allHard, allSoft := true, true
			for _, elt := range x.Elts {
				kv, ok := elt.(*ast.KeyValueExpr)
				if !ok {
					continue
				}
				g1a := f.isGuaranteedNonNilLitElem(kv.Value, preState, true, allEffects, blockAll)
				g1b := g1a || (!hardOnly && f.isStrictNonNilLitElem(kv.Value, preState, allEffects, blockAll))
				if !g1a {
					allHard = false
				}
				if !g1b {
					allSoft = false
				}
			}
			return containerFact{allElemsHard: allHard, allElemsSoft: !allHard && allSoft && !hardOnly, knownLen: -1}
		}
		explicitLen := -1
		if n, isArr := isArrayType(t); isArr {
			explicitLen = int(n)
		}
		var initHard, initSoft bitSet
		seenIdx := make(map[int]bool, len(x.Elts))
		curIdx, maxIdx := 0, -1
		allHard, allSoft, allKnownNil, hasNilOrOmitted := true, true, true, false
		for _, elt := range x.Elts {
			valExpr := elt
			idx := curIdx
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if cVal, ok := intConstVal(f.info, kv.Key); ok {
					if v, exact := constant.Int64Val(cVal); exact && v >= 0 {
						idx = int(v)
					}
				}
				valExpr = kv.Value
			}
			seenIdx[idx] = true
			if idx > maxIdx {
				maxIdx = idx
			}
			curIdx = idx + 1
			g1a := f.isGuaranteedNonNilLitElem(valExpr, preState, true, allEffects, blockAll)
			g1b := g1a || (!hardOnly && f.isStrictNonNilLitElem(valExpr, preState, allEffects, blockAll))
			isKN := f.isKnownNilLitElem(valExpr, preState, allEffects, blockAll)
			if !isKN {
				allKnownNil = false
			}
			if g1a {
				if idx < 64 {
					initHard.set(pathID(idx))
					initSoft.set(pathID(idx))
				}
			} else {
				allHard = false
				if g1b {
					if idx < 64 {
						initSoft.set(pathID(idx))
					}
				} else {
					allSoft = false
					if isKN {
						hasNilOrOmitted = true
					}
				}
			}
		}
		totalLen := maxIdx + 1
		if explicitLen >= 0 {
			totalLen = explicitLen
		}
		if len(seenIdx) < totalLen {
			allHard, allSoft, hasNilOrOmitted = false, false, true
		}
		if totalLen == 0 {
			return containerFact{allElemsHard: true, knownLen: 0}
		}
		outFact := containerFact{
			allElemsHard:     allHard,
			allElemsSoft:     !allHard && allSoft && !hardOnly,
			allElemsKnownNil: allKnownNil && totalLen > 0,
			knownLen:         totalLen,
			initConst:        initHard,
			softInitConst:    initSoft,
			knownZeroInit:    hasNilOrOmitted && !allHard && !allSoft,
		}
		outFact.normalize()
		return outFact
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			if cl, okCL := unwrapParen(x.X).(*ast.CompositeLit); okCL {
				return f.evalContainerExprFactScoped(cl, preState, hardOnly, allEffects, ms, true)
			}
			return f.evalContainerExprFactScoped(x.X, preState, hardOnly, allEffects, ms, true)
		}
	case *ast.SliceExpr:
		return f.evalResliceContainerFactScoped(x, preState, hardOnly, allEffects, ms)
	case *ast.CallExpr:
		if isBuiltinCall(f.info, x, "make") {
			if isMapType(t) {
				return containerFact{allElemsHard: true, knownLen: -1}
			}
			if isSliceType(t) && len(x.Args) >= 2 {
				if val, ok := intConstVal(f.info, x.Args[1]); ok {
					if n, exact := constant.Int64Val(val); exact && n >= 0 {
						if n == 0 {
							return containerFact{allElemsHard: true, knownLen: 0}
						}
						return containerFact{knownLen: int(n), knownZeroInit: true, allElemsKnownNil: true}
					}
				}
				return containerFact{knownLen: -1, knownZeroInit: true, allElemsKnownNil: true}
			}
			return containerFact{knownLen: -1}
		}
		if isBuiltinCall(f.info, x, "new") && len(x.Args) == 1 {
			argTV, okArg := f.info.Types[x.Args[0]]
			if okArg && argTV.IsType() {
				if arrLen, isArr := isArrayPtrType(t); isArr {
					if arrLen == 0 {
						return containerFact{allElemsHard: true, knownLen: 0}
					}
					return containerFact{knownLen: int(arrLen), knownZeroInit: true, allElemsKnownNil: true}
				}
				return f.defaultContainerFactForType(t)
			}
			// Go 1.26+ new(expr) value form: derive from expr rather than assuming zero values.
			if _, isArr := isArrayPtrType(t); isArr && okArg && argTV.Type != nil && !isPointerType(argTV.Type) {
				return f.evalContainerExprFactScoped(x.Args[0], preState, hardOnly, allEffects, ms, false)
			}
			return f.defaultContainerFactForType(t)
		}
		if isBuiltinCall(f.info, x, "append") && len(x.Args) >= 1 {
			return f.evalAppendContainerFactScoped(x, preState, hardOnly, allEffects, ms)
		}
		if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
			if isNilExpr(f.info, x.Args[0]) {
				return nilContainerFactForType(tv.Type)
			}
			convMS := ms
			if _, isValArr := isArrayType(tv.Type); isValArr {
				convMS = multiAssignScope{}
			}
			return f.convertContainerFact(tv.Type, f.evalContainerExprFactScoped(x.Args[0], preState, hardOnly, allEffects, convMS, false), hardOnly)
		}
		return f.defaultContainerFactForType(t)
	}
	if p, st := decomposePath(f.info, r); st == pathOK {
		if cid, okC := f.containers.lookup(p); okC && !p.usesAnyObj(allEffects) {
			fact := f.getContainerFact(preState, cid).clone()
			f.adjustCopiedContainerFactForMultiAssign(&fact, ms, p, preState, hardOnly, includeValueArray, minAffectedIdx)
			return fact
		}
		return f.defaultContainerFactForType(p.typ)
	}
	return f.defaultContainerFactForType(t)
}

// isPureSliceBoundExpr reports whether expr is a pure, deterministic,
// side-effect-free expression suitable for checking whether syntactically
// identical slice bounds `s[lo:hi]` always evaluate to equal integers.
func isPureSliceBoundExpr(info *types.Info, expr ast.Expr) bool {
	if info == nil || expr == nil {
		return false
	}
	switch e := unwrapParen(expr).(type) {
	case *ast.BasicLit, *ast.Ident:
		return true
	case *ast.SelectorExpr:
		return isPureSliceBoundExpr(info, e.X)
	case *ast.IndexExpr:
		return isPureSliceBoundExpr(info, e.X) && isPureSliceBoundExpr(info, e.Index)
	case *ast.StarExpr:
		return isPureSliceBoundExpr(info, e.X)
	case *ast.UnaryExpr:
		return e.Op != token.ARROW && isPureSliceBoundExpr(info, e.X)
	case *ast.BinaryExpr:
		return isPureSliceBoundExpr(info, e.X) && isPureSliceBoundExpr(info, e.Y)
	case *ast.CallExpr:
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() {
			return len(e.Args) == 1 && isPureSliceBoundExpr(info, e.Args[0])
		}
		if (isBuiltinCall(info, e, "len") || isBuiltinCall(info, e, "cap")) && len(e.Args) == 1 {
			return isPureSliceBoundExpr(info, e.Args[0])
		}
		return false
	default:
		return false
	}
}

func (f *funcFlow) applyResliceContainerInit(dstCID pathID, sl *ast.SliceExpr, preAssign flowState, allEffects map[types.Object]bool, ms multiAssignScope, out *flowState, hardOnly bool) {
	rf := f.evalResliceContainerFactScoped(sl, preAssign, hardOnly, allEffects, ms)
	if !hardOnly {
		pol, d, _ := f.evalContainerExprPolicyWithEffects(sl, preAssign, rf, allEffects)
		rf.setPolicy(pol)
		rf.exportedDepth = d
		rf.hasExportedDepth = true
	}
	out.setContainerFact(dstCID, rf)
}

func (f *funcFlow) evalResliceContainerFactScoped(sl *ast.SliceExpr, preAssign flowState, hardOnly bool, allEffects map[types.Object]bool, ms multiAssignScope) containerFact {
	srcP, st := decomposePath(f.info, sl.X)

	loConst, hasLo := int64(0), true
	if sl.Low != nil {
		if v, ok := intConstVal(f.info, sl.Low); ok {
			if c, exact := constant.Int64Val(v); exact && c >= 0 {
				loConst = c
			} else {
				hasLo = false
			}
		} else {
			hasLo = false
		}
	}
	minIdx := int64(0)
	if hasLo && loConst > 0 {
		minIdx = loConst
	}
	srcFact := f.evalContainerExprFactScopedWithMinIdx(sl.X, preAssign, hardOnly, allEffects, ms, true, minIdx)
	hiConst, hasHi := int64(0), false
	if sl.High != nil {
		if v, ok := intConstVal(f.info, sl.High); ok {
			if c, exact := constant.Int64Val(v); exact && c >= 0 {
				hiConst, hasHi = c, true
			}
		}
	}

	// Empty reslice: s[:0], s[0:0], s[k:k] (pure bounds with no calls or
	// channel receives elsewhere in the slice expression).
	isEmptyReslice := (hasLo && hasHi && loConst == hiConst) ||
		(sl.Low != nil && sl.High != nil &&
			isPureSliceBoundExpr(f.info, sl.Low) && isPureSliceBoundExpr(f.info, sl.High) &&
			!exprContainsCallOrRecv(f.info, sl.X) && !exprContainsCallOrRecv(f.info, sl.Max) &&
			formatExprDisplay(f.fset(), sl.Low) != "" &&
			formatExprDisplay(f.fset(), sl.Low) == formatExprDisplay(f.fset(), sl.High))
	if isEmptyReslice {
		return containerFact{allElemsHard: true, knownLen: 0}
	}

	// Reslice safety conditions (a)/(b)/(c) per [R-COPY].
	srcTyp := f.info.TypeOf(sl.X)
	_, isArr := isArrayType(srcTyp)
	_, isArrPtr := isArrayPtrType(srcTyp)
	safe := isArr || isArrPtr || sl.High == nil
	if !safe && hasHi {
		if hiConst == 0 || (srcFact.knownLen >= 0 && int(hiConst) <= srcFact.knownLen) {
			safe = true
		}
	}
	if !safe && st == pathOK && sl.High != nil &&
		!exprContainsCallOrRecv(f.info, sl.Low) && !exprContainsCallOrRecv(f.info, sl.Max) {
		if lenArg, ok := extractLenArg(f.info, sl.High); ok {
			if lp, stL := decomposePath(f.info, lenArg); stL == pathOK && lp.equal(srcP) {
				safe = true
			}
		} else if bin, ok := unwrapParen(sl.High).(*ast.BinaryExpr); ok && bin.Op == token.SUB {
			if lenArg, okL := extractLenArg(f.info, bin.X); okL {
				if lp, stL := decomposePath(f.info, lenArg); stL == pathOK && lp.equal(srcP) {
					if cv, okC := intConstVal(f.info, bin.Y); okC && constant.Sign(cv) >= 0 {
						safe = true
					}
				}
			}
		}
	}

	newLen := -1
	if hasLo && hasHi && hiConst >= loConst {
		newLen = int(hiConst - loConst)
	} else if hasLo && sl.High == nil && srcFact.knownLen >= 0 && int(loConst) <= srcFact.knownLen {
		newLen = srcFact.knownLen - int(loConst)
	}

	if !safe {
		return containerFact{
			knownLen:      newLen,
			knownZeroInit: srcFact.knownZeroInit,
		}
	}

	var initH, initS bitSet
	if hasLo {
		lo := int(loConst)
		shiftSet := func(src bitSet) bitSet {
			var dst bitSet
			src.forEach(func(id pathID) {
				c := int(id) - lo
				if c >= 0 && (newLen < 0 || c < newLen) && c < 64 {
					dst.set(pathID(c))
				}
			})
			return dst
		}
		if srcFact.allElemsHard && newLen > 0 {
			for c := range min(newLen, 64) {
				initH.set(pathID(c))
				initS.set(pathID(c))
			}
		} else {
			initH = shiftSet(srcFact.initConst)
		}
		if !hardOnly {
			if (srcFact.allElemsHard || srcFact.allElemsSoft) && newLen > 0 {
				for c := range min(newLen, 64) {
					initS.set(pathID(c))
				}
			} else {
				initS.union(shiftSet(srcFact.softInitConst))
				initS.union(shiftSet(srcFact.initConst))
			}
		}
	}
	fact := containerFact{
		allElemsHard:     srcFact.allElemsHard,
		allElemsSoft:     !hardOnly && !srcFact.allElemsHard && srcFact.allElemsSoft,
		allElemsKnownNil: srcFact.allElemsKnownNil && newLen != 0,
		knownLen:         newLen,
		initConst:        initH,
		softInitConst:    initS,
		knownZeroInit:    srcFact.knownZeroInit && !srcFact.allElemsHard && !srcFact.allElemsSoft,
	}
	fact.promoteIfComplete()
	return fact
}

func (f *funcFlow) applyAppendContainerInit(_ canonPath, dstCID pathID, call *ast.CallExpr, preAssign flowState, allEffects map[types.Object]bool, ms multiAssignScope, out *flowState, ec *evalCtx) {
	hardOnly := ec != nil && ec.hardOnly
	af := f.evalAppendContainerFactScoped(call, preAssign, hardOnly, allEffects, ms)
	if !hardOnly {
		pol, d, _ := f.evalContainerExprPolicyWithEffects(call, preAssign, af, allEffects)
		af.setPolicy(pol)
		af.exportedDepth = d
		af.hasExportedDepth = true
	}
	out.setContainerFact(dstCID, af)
}

func (f *funcFlow) evalAppendContainerFactScoped(call *ast.CallExpr, preAssign flowState, hardOnly bool, allEffects map[types.Object]bool, ms multiAssignScope) containerFact {
	baseFact := f.evalContainerExprFactScoped(call.Args[0], preAssign, hardOnly, allEffects, ms, false)
	if len(call.Args) == 1 {
		return baseFact
	}

	// Variadic append(s, other...).
	if call.Ellipsis.IsValid() && len(call.Args) == 2 {
		otherFact := f.evalContainerExprFactScoped(call.Args[1], preAssign, hardOnly, allEffects, multiAssignScope{}, false)
		allHard := baseFact.allElemsHard && otherFact.allElemsHard
		allSoft := !hardOnly && !allHard && (baseFact.allElemsHard || baseFact.allElemsSoft) && (otherFact.allElemsHard || otherFact.allElemsSoft)
		newLen := -1
		if baseFact.knownLen >= 0 && otherFact.knownLen >= 0 {
			newLen = baseFact.knownLen + otherFact.knownLen
		}
		initH := baseFact.initConst.clone()
		initS := baseFact.softInitConst.clone()
		initS.union(baseFact.initConst)
		allKN := (baseFact.allElemsKnownNil && (otherFact.allElemsKnownNil || otherFact.knownLen == 0)) ||
			(baseFact.knownLen == 0 && otherFact.allElemsKnownNil)
		if baseFact.knownLen >= 0 && otherFact.knownLen >= 0 {
			for c := range otherFact.knownLen {
				idx := baseFact.knownLen + c
				if idx >= 64 {
					break
				}
				if otherFact.allElemsHard || otherFact.initConst.has(pathID(c)) {
					initH.set(pathID(idx))
					initS.set(pathID(idx))
				} else if !hardOnly && (otherFact.allElemsSoft || otherFact.softInitConst.has(pathID(c))) {
					initS.set(pathID(idx))
				}
			}
		}
		outFact := containerFact{
			allElemsHard:     allHard,
			allElemsSoft:     allSoft,
			allElemsKnownNil: allKN,
			knownLen:         newLen,
			initConst:        initH,
			softInitConst:    initS,
			knownZeroInit:    (baseFact.knownZeroInit || otherFact.knownZeroInit) && !allHard && !allSoft,
		}
		outFact.normalize()
		return outFact
	}

	// Non-variadic append(s, e1..ek).
	blockAll := false
	if allEffects == nil {
		for _, arg := range call.Args {
			if exprHasSideEffectCallOrRecv(f.info, arg) {
				blockAll = true
				break
			}
		}
	}
	allHard := baseFact.allElemsHard
	allSoft := !hardOnly && (baseFact.allElemsHard || baseFact.allElemsSoft)
	allKN := baseFact.allElemsKnownNil || baseFact.knownLen == 0
	initH := baseFact.initConst.clone()
	initS := baseFact.softInitConst.clone()
	initS.union(baseFact.initConst)
	hasNil := baseFact.knownZeroInit
	for j, arg := range call.Args[1:] {
		g1a := f.isGuaranteedNonNilLitElem(arg, preAssign, true, allEffects, blockAll)
		g1b := g1a || (!hardOnly && f.isStrictNonNilLitElem(arg, preAssign, allEffects, blockAll))
		isKN := f.isKnownNilLitElem(arg, preAssign, allEffects, blockAll)
		if !g1a {
			allHard = false
		}
		if !g1b {
			allSoft = false
		}
		if !isKN {
			allKN = false
		}
		if isKN {
			hasNil = true
		}
		if baseFact.knownLen >= 0 {
			idx := baseFact.knownLen + j
			if idx < 64 {
				if g1a {
					initH.set(pathID(idx))
					initS.set(pathID(idx))
				} else if !hardOnly && g1b {
					initS.set(pathID(idx))
				}
			}
		}
	}
	newLen := -1
	if baseFact.knownLen >= 0 {
		newLen = baseFact.knownLen + len(call.Args) - 1
	}
	outFact := containerFact{
		allElemsHard:     allHard,
		allElemsSoft:     !allHard && allSoft,
		allElemsKnownNil: allKN,
		knownLen:         newLen,
		initConst:        initH,
		softInitConst:    initS,
		knownZeroInit:    hasNil && !allHard && !allSoft,
	}
	outFact.normalize()
	return outFact
}

// applyContainerElementWrite updates container state and backing-sharing
// container/path aliases for an element write `container[idx] = rhs`.
func (f *funcFlow) applyContainerElementWrite(
	writtenPath canonPath,
	rhs ast.Expr,
	preAssign flowState,
	out *flowState,
	ec *evalCtx,
) {
	if writtenPath.root == nil || len(writtenPath.segs) == 0 {
		return
	}
	parent, ok := writtenPath.parentPath()
	if !ok || !isContainerType(parent.typ) {
		return
	}
	cid, hasCID := f.containers.lookup(parent)
	hardOnly := ec != nil && ec.hardOnly
	g1a := f.isGuaranteedNonNilRHS(rhs, preAssign, true)
	g1b := g1a || (!hardOnly && f.isStrictNonNilRHS(rhs, preAssign))
	isLitNil := isNilExpr(f.info, rhs)
	isKN1a := isLitNil
	if !isKN1a {
		if rp, stR := resolveTrackedPath(f.info, rhs); stR == pathOK {
			if rpid, okR := f.paths.lookupPath(rp); okR && preAssign.knownNil.has(rpid) {
				isKN1a = true
			}
		}
	}

	var rhsSlot SlotState
	if !hardOnly && rhs != nil {
		rps := f.evalExprPolicy(rhs, rhs.Pos(), preAssign, nil, g1b)
		rhsSlot = rps.slot
	}

	applyDirectElemFact := func(targetCID pathID) {
		fact := f.getContainerFact(*out, targetCID).clone()
		preAllNonNil := fact.allElemsHard || fact.allElemsSoft
		if !isKN1a {
			fact.allElemsKnownNil = false
		}
		if parent.isMap {
			fact.allElemsKnownNil = false
			if !g1a {
				fact.allElemsHard = false
			}
			if !g1b {
				fact.allElemsSoft = false
			} else if !hardOnly && !fact.allElemsHard && preAllNonNil {
				fact.allElemsSoft = true
			}
			if !hardOnly {
				pol := f.effectiveContainerPolicy(targetCID, *out).Clone()
				if fact.allElemsHard {
					ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
				} else if !g1b {
					pol.ElemOverflow = pol.ElemOverflow.Join(rhsSlot)
				}
				fact.setPolicy(pol)
			}
			out.setContainerFact(targetCID, fact)
			return
		}
		if cIdx, isConst := writtenPath.lastConstIndex(); isConst {
			if cIdx < 64 {
				if g1a {
					fact.initConst.set(pathID(cIdx))
					fact.softInitConst.set(pathID(cIdx))
				} else {
					fact.initConst.clear(pathID(cIdx))
					fact.allElemsHard = false
					if !hardOnly && g1b {
						fact.softInitConst.set(pathID(cIdx))
						if preAllNonNil {
							fact.allElemsSoft = true
						}
					} else {
						fact.softInitConst.clear(pathID(cIdx))
						fact.allElemsSoft = false
					}
				}
			} else if !g1a {
				fact.allElemsHard = false
				if !g1b {
					fact.allElemsSoft = false
				} else if !hardOnly && preAllNonNil {
					fact.allElemsSoft = true
				}
			}
			if isLitNil {
				fact.knownZeroInit = true
				if cIdx < MaxTrackedContainerSlots {
					fact.overwrittenConst &^= uint16(1) << uint(cIdx)
				}
			} else if fact.knownLen > 0 && fact.knownLen <= MaxTrackedContainerSlots && cIdx < fact.knownLen {
				fact.overwrittenConst |= uint16(1) << uint(cIdx)
			}
			fact.promoteIfComplete()
			if !hardOnly {
				pol := f.effectiveContainerPolicy(targetCID, *out).Clone()
				if fact.knownLen > 0 && fact.knownLen <= MaxTrackedContainerSlots && cIdx < fact.knownLen {
					slotVal := rhsSlot
					if g1b {
						slotVal = DefaultElemSlotState()
					}
					pol.SetConstSlot(cIdx, slotVal)
					fullMask := (uint16(1) << uint(fact.knownLen)) - 1
					if fact.overwrittenConst == fullMask {
						ApplyAllConstSlotsOverwritten(&pol)
						fact.knownZeroInit = false
						fact.branchMergeLine = 0
						fact.branchMergePos = token.NoPos
					}
				} else if !g1b {
					pol.ElemOverflow = pol.ElemOverflow.Join(rhsSlot)
				}
				if fact.allElemsHard {
					ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
				}
				fact.setPolicy(pol)
			}
			out.setContainerFact(targetCID, fact)
			return
		}
		// Non-constant index write xs[j] = rhs.
		fact.overwrittenConst = 0
		if !g1a {
			fact.allElemsHard = false
			fact.initConst = bitSet{}
		}
		if !g1b {
			fact.allElemsSoft = false
			fact.softInitConst = bitSet{}
		} else if !hardOnly && !fact.allElemsHard && preAllNonNil {
			fact.allElemsSoft = true
		}
		if isLitNil {
			fact.knownZeroInit = true
		}
		if !hardOnly {
			pol := f.effectiveContainerPolicy(targetCID, *out).Clone()
			if fact.allElemsHard {
				ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
			} else if !g1b {
				pol.ElemOverflow = pol.ElemOverflow.Join(rhsSlot)
			}
			fact.setPolicy(pol)
		}
		out.setContainerFact(targetCID, fact)
	}

	if hasCID {
		applyDirectElemFact(cid)
	}

	// Same-container non-identical element invalidation (respecting distinct
	// compile-time constants on exact header / live undemoted aliases), plus
	// strict-descendant and nested-container invalidation.
	lastSeg := writtenPath.segs[len(writtenPath.segs)-1]
	isWildcard := lastSeg.kind == pathSegVarIdx && lastSeg.indexVar == nil
	constKey := ""
	if lastSeg.kind == pathSegConstIdx {
		constKey = lastSeg.indexKey
	}
	var exactExclude canonPath
	if !isWildcard {
		exactExclude = writtenPath
	}
	f.mayAliasInvalidateContainerElems(out, parent, constKey, constKey != "", exactExclude, len(parent.segs)+1, rhs, preAssign, ec)
	f.invalidateIndexKeysForArrayContainer(out, parent, ec)

	var undemotedHeaderAliases bitSet
	if hasCID && len(preAssign.sliceAliases) > 0 {
		forEachAliasInMap(preAssign.sliceAliases, cid, func(otherCID pathID, mask linkDemoteMask) {
			if mask.isUndemoted() {
				undemotedHeaderAliases.set(otherCID)
				applyDirectElemFact(otherCID)
				otherP := f.containers.pathOf(otherCID)
				var rebasedExclude canonPath
				if !isWildcard {
					if rebased, okR := otherP.appendSuffix(writtenPath, len(parent.segs)); okR {
						rebasedExclude = rebased
					}
				}
				f.mayAliasInvalidateContainerElems(out, otherP, constKey, constKey != "", rebasedExclude, len(otherP.segs)+1, rhs, preAssign, ec)
				f.invalidateIndexKeysForArrayContainer(out, otherP, ec)
			}
		})
	}
	if hasCID && len(out.sliceAliases) > 0 {
		forEachAliasInMap(out.sliceAliases, cid, func(otherCID pathID, mask linkDemoteMask) {
			if mask.isUndemoted() && !undemotedHeaderAliases.has(otherCID) {
				undemotedHeaderAliases.set(otherCID)
				applyDirectElemFact(otherCID)
				otherP := f.containers.pathOf(otherCID)
				var rebasedExclude canonPath
				if !isWildcard {
					if rebased, okR := otherP.appendSuffix(writtenPath, len(parent.segs)); okR {
						rebasedExclude = rebased
					}
				}
				f.mayAliasInvalidateContainerElems(out, otherP, constKey, constKey != "", rebasedExclude, len(otherP.segs)+1, rhs, preAssign, ec)
				f.invalidateIndexKeysForArrayContainer(out, otherP, ec)
			}
		})
	}
	if parent.isMap {
		if mPID, okM := f.paths.lookupPath(parent); okM && len(preAssign.aliases) > 0 {
			forEachAliasInMap(preAssign.aliases, mPID, func(otherPID pathID, mask linkDemoteMask) {
				if mask.isUndemoted() {
					otherMap := f.paths.pathOf(otherPID)
					if otherCID, okOC := f.containers.lookup(otherMap); okOC {
						undemotedHeaderAliases.set(otherCID)
						applyDirectElemFact(otherCID)
					}
					var rebasedExclude canonPath
					if !isWildcard {
						if rebased, okR := otherMap.appendSuffix(writtenPath, len(parent.segs)); okR {
							rebasedExclude = rebased
						}
					}
					f.mayAliasInvalidateContainerElems(out, otherMap, constKey, constKey != "", rebasedExclude, len(otherMap.segs)+1, rhs, preAssign, ec)
				}
			})
		}
	}

	// Backing-sharing containers: derivedBacking (full invalidation, NEVER
	// exempting distinct constant indices for slices!) vs speculativeExternalAlias
	// (demotion-only).
	if !hasCID || f.cMeta == nil {
		return
	}
	for otherIdx := range len(f.containers.paths) {
		otherCID := pathID(otherIdx)
		if otherCID == cid || undemotedHeaderAliases.has(otherCID) {
			continue
		}
		otherP := f.containers.pathOf(otherCID)
		isDemotedSliceAlias := false
		if len(preAssign.sliceAliases) > 0 {
			if mask, exists := preAssign.sliceAliases[makeAliasPair(cid, otherCID)]; exists && mask.isDemoted() {
				isDemotedSliceAlias = true
			}
		}
		if isDemotedSliceAlias || f.derivedBacking(cid, otherCID) {
			// Update other container fact.
			of := f.getContainerFact(*out, otherCID).clone()
			preAll := of.allElemsHard || of.allElemsSoft
			if !isKN1a {
				of.allElemsKnownNil = false
			}
			if !g1a {
				of.allElemsHard = false
				of.initConst = bitSet{}
			}
			if !g1b {
				of.allElemsSoft = false
				of.softInitConst = bitSet{}
			} else if !hardOnly && !of.allElemsHard && preAll {
				of.allElemsSoft = true
			}
			if isLitNil && !otherP.isMap {
				of.knownZeroInit = true
			}
			of.overwrittenConst = 0
			if !hardOnly {
				_, sitePos := activeSiteNode(ec)
				pol := f.effectiveContainerPolicy(otherCID, *out).Clone()
				if !g1b {
					pol.ElemOverflow = pol.ElemOverflow.Join(rhsSlot)
				}
				if !of.allElemsHard {
					pol.Tier4Imprecision = pol.Tier4Imprecision.Join(Tier4Imprecision{
						Present:       true,
						Kind:          ContainerImprecisionAliasingWrite,
						Line:          f.lineOf(sitePos),
						Pos:           sitePos,
						ContainerDisp: otherP.display,
					})
				}
				of.setPolicy(pol)
			}
			out.setContainerFact(otherCID, of)
			// Invalidate per-index/per-key paths and nested containers on otherP:
			// Maps keep distinct-constant key exemption; slices NEVER exempt
			// distinct constants across non-must-equal derivedBacking aliases!
			f.mayAliasInvalidateContainerElems(out, otherP, constKey, otherP.isMap && constKey != "", canonPath{}, len(otherP.segs)+1, rhs, preAssign, ec)
			f.invalidateIndexKeysForArrayContainer(out, otherP, ec)
		} else if f.speculativeExternalAlias(cid, otherCID) {
			// Demotion-only on external same-type containers ([R-COND] Row 5).
			if !g1a {
				f.demoteContainer(out, otherCID, hardOnly, true)
			} else if !isKN1a {
				if of, okOF := out.containers[otherCID]; okOF && of.allElemsKnownNil {
					of.allElemsKnownNil = false
					out.setContainerFact(otherCID, of)
				}
			}
			f.demoteNestedContainersInScope(out, otherP, constKey, otherP.isMap && constKey != "", hardOnly)
			var affected bitSet
			if otherP.isMap {
				affected = f.paths.pathsInContainerExcludingConstKey(otherP, constKey, true)
			} else {
				affected = f.paths.pathsInContainer(otherP)
			}
			if !affected.isEmpty() {
				out.demoteEscapedProven(affected, hardOnly)
				affected.forEach(func(pid pathID) {
					out.clearKnownNilForNonTargetingCall(pid, hardOnly)
				})
			}
		}
	}
}

// applyBuiltinCopy handles builtin copy(dst, src) per the Authoritative
// Container State Transfer Table (Trigger (b) for full copy, derivedBacking
// row for partial copy(xs[:1], src)).
func (f *funcFlow) applyBuiltinCopy(call *ast.CallExpr, state *flowState, ec *evalCtx) {
	if call == nil || !state.reachable || !isBuiltinCall(f.info, call, "copy") || len(call.Args) != 2 {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	srcFact := f.evalContainerExprFact(call.Args[1], *state, hardOnly)
	srcGuaranteesNoNilWrite := srcFact.allElemsKnownNil || srcFact.knownLen == 0

	applyCopyToTarget := func(targetP canonPath, fullCopy bool) {
		if cid, okC := f.containers.lookup(targetP); okC {
			df := f.getContainerFact(*state, cid).clone()
			allHard := df.allElemsHard && srcFact.allElemsHard
			allSoft := !hardOnly && !allHard && (df.allElemsHard || df.allElemsSoft) && (srcFact.allElemsHard || srcFact.allElemsSoft)
			allKN := df.allElemsKnownNil && srcGuaranteesNoNilWrite
			df.allElemsHard = allHard
			df.allElemsSoft = allSoft
			df.allElemsKnownNil = allKN
			if fullCopy {
				if !allHard {
					df.initConst = bitSet{}
				}
				if !allSoft && !allHard {
					df.softInitConst = bitSet{}
				}
			} else {
				if !srcFact.allElemsHard {
					df.initConst = bitSet{}
				}
				if !srcFact.allElemsHard && (hardOnly || !srcFact.allElemsSoft) {
					df.softInitConst = bitSet{}
				}
			}
			df.knownZeroInit = (df.knownZeroInit || srcFact.knownZeroInit) && !allHard && !allSoft
			df.overwrittenConst = 0
			if fullCopy {
				df.knownZeroInit = srcFact.knownZeroInit && !allHard && !allSoft
			}
			if !hardOnly {
				srcPol, _, _ := f.evalContainerExprPolicy(call.Args[1], *state, srcFact)
				dstPol := f.effectiveContainerPolicy(cid, *state).Clone()
				ApplyFullCopyTriggerB(&dstPol, srcPol, fullCopy)
				if !df.allElemsHard {
					dstPol.Tier4Imprecision = dstPol.Tier4Imprecision.Join(Tier4Imprecision{
						Present:       true,
						Kind:          ContainerImprecisionMutatingCall,
						Line:          f.lineOf(call.Pos()),
						Pos:           call.Pos(),
						ContainerDisp: targetP.display,
					})
				}
				df.setPolicy(dstPol)
			}
			state.setContainerFact(cid, df)
		}

		f.invalidateNestedContainersInScope(state, targetP, "", false, canonPath{})
		f.invalidateIndexKeysForArrayContainer(state, targetP, ec)
		affected := f.paths.pathsInContainer(targetP)
		if affected.isEmpty() {
			return
		}
		// Always clear knownNil on affected paths even when srcFact.allElemsHard
		// holds (copying non-nil elements into a zeroed slice overwrites nil slots),
		// and always invalidate strict sub-paths (xs[0].Field) of overwritten elements.
		var directElems, subElems bitSet
		affected.forEach(func(pid pathID) {
			state.clearKnownNilOnPossibleNonNilWrite(pid)
			ep := f.paths.pathOf(pid)
			if len(ep.segs) == len(targetP.segs)+1 {
				directElems.set(pid)
			} else {
				subElems.set(pid)
			}
		})
		if !subElems.isEmpty() {
			f.mayAliasInvalidatePathsFull(state, subElems, ec)
		}
		if !srcFact.allElemsHard {
			if !hardOnly && srcFact.allElemsSoft {
				state.demoteEscapedProven(directElems, false)
				state.removeAliases(directElems)
				if ec != nil && ec.killedPaths != nil {
					ec.killedPaths.union(directElems)
				}
			} else {
				f.mayAliasInvalidatePathsFull(state, directElems, ec)
				if !hardOnly && !fullCopy {
					if cid, okC := f.containers.lookup(targetP); okC {
						effSlot := f.effectiveContainerPolicy(cid, *state).EffectiveSlotState()
						if effSlot.LocalNilEv {
							directElems.forEach(func(pid pathID) {
								ps := f.effectivePathPolicy(pid, *state)
								ps.slot = ps.slot.Join(effSlot)
								ps.hasSlot = true
								state.setPathPolicy(pid, ps)
							})
						}
					}
				}
			}
		} else {
			state.removeAliases(directElems)
		}
	}

	dstP, partial, okD := unwrapSharedSliceTarget(f.info, call.Args[0])
	if !okD {
		if _, contType, _, okStar := extractDerefContainerBase(f.info, call.Args[0]); okStar && isSliceType(contType) && f.containers != nil {
			for _, cp := range f.containers.paths {
				if !f.derefContainerMayAlias(contType, cp) {
					continue
				}
				applyCopyToTarget(cp, false)
			}
		}
		return
	}

	applyCopyToTarget(dstP, !partial)

	dstCID, hasDstCID := f.containers.lookup(dstP)
	if !hasDstCID {
		return
	}
	var visited bitSet
	visited.set(dstCID)
	if len(state.sliceAliases) > 0 {
		forEachAliasInMap(state.sliceAliases, dstCID, func(otherCID pathID, mask linkDemoteMask) {
			visited.set(otherCID)
			applyCopyToTarget(f.containers.pathOf(otherCID), !partial && mask.isUndemoted())
		})
	}
	if f.cMeta == nil {
		return
	}
	for otherIdx := range len(f.containers.paths) {
		otherCID := pathID(otherIdx)
		if visited.has(otherCID) {
			continue
		}
		otherP := f.containers.pathOf(otherCID)
		if f.derivedBacking(dstCID, otherCID) {
			applyCopyToTarget(otherP, false)
		} else if f.speculativeExternalAlias(dstCID, otherCID) {
			if !srcFact.allElemsHard {
				f.demoteContainer(state, otherCID, hardOnly, true)
			} else if !srcGuaranteesNoNilWrite {
				if of, okOF := state.containers[otherCID]; okOF && of.allElemsKnownNil {
					of.allElemsKnownNil = false
					state.setContainerFact(otherCID, of)
				}
			}
			f.demoteNestedContainersInScope(state, otherP, "", false, hardOnly)
			otherAffected := f.paths.pathsInContainer(otherP)
			if !otherAffected.isEmpty() {
				if !srcFact.allElemsHard {
					state.demoteEscapedProven(otherAffected, hardOnly)
				}
				otherAffected.forEach(func(pid pathID) {
					state.clearKnownNilForNonTargetingCall(pid, hardOnly)
				})
			}
		}
	}
}

// applyDerefContainerElemWrite applies a conservative may-alias indirect
// container element write `(*p)[i] = rhs` (or `(*p)[i]++`) to every compatible
// deref-reachable container tracked in the function, preserving distinct
// constant indices when no offset-shifted view of the container can exist.
func (f *funcFlow) applyDerefContainerElemWrite(
	contType types.Type,
	idxExpr ast.Expr,
	shifted bool,
	rhs ast.Expr,
	preAssign flowState,
	out *flowState,
	ec *evalCtx,
) {
	if contType == nil || out == nil || !out.reachable || f.containers == nil {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	g1a := f.isGuaranteedNonNilRHS(rhs, preAssign, true)
	g1b := g1a || (!hardOnly && f.isGuaranteedNonNilRHS(rhs, preAssign, false))
	isLitNil := isNilExpr(f.info, rhs)
	isKN1a := isLitNil
	if !isKN1a {
		if rp, stR := resolveTrackedPath(f.info, rhs); stR == pathOK {
			if rpid, okR := f.paths.lookupPath(rp); okR && preAssign.knownNil.has(rpid) {
				isKN1a = true
			}
		}
	}
	for cidIdx, cp := range f.containers.paths {
		if !f.derefContainerMayAlias(contType, cp) {
			continue
		}
		cid := pathID(cidIdx)
		constKey := ""
		constIdx := 0
		hasConstIdx := false
		preserveDistinct := !shifted && idxExpr != nil && f.canPreserveDistinctConstIdxForDeref(contType, cp)
		if preserveDistinct {
			if seg, _, _, okIdx := resolveStableIndex(f.info, idxExpr, cp.isMap); okIdx && seg.kind == pathSegConstIdx {
				constKey = seg.indexKey
				if !cp.isMap {
					constIdx, hasConstIdx = seg.nonNegConstInt()
				}
			}
		}
		fact := f.getContainerFact(*out, cid).clone()
		preAll := fact.allElemsHard || fact.allElemsSoft
		if !isKN1a {
			fact.allElemsKnownNil = false
		}
		if cp.isMap {
			fact.allElemsKnownNil = false
			if !g1a {
				fact.allElemsHard = false
			}
			if !g1b {
				fact.allElemsSoft = false
			} else if !hardOnly && !fact.allElemsHard && preAll {
				fact.allElemsSoft = true
			}
			out.setContainerFact(cid, fact)
		} else if !g1a {
			fact.allElemsHard = false
			if preserveDistinct && hasConstIdx {
				if constIdx < 64 {
					wasHardOrSoft := preAll || fact.initConst.has(pathID(constIdx)) || fact.softInitConst.has(pathID(constIdx))
					fact.initConst.clear(pathID(constIdx))
					if !g1b {
						fact.allElemsSoft = false
						fact.softInitConst.clear(pathID(constIdx))
					} else if !hardOnly {
						if preAll {
							fact.allElemsSoft = true
						}
						if wasHardOrSoft {
							fact.softInitConst.set(pathID(constIdx))
						}
					}
				} else if !g1b {
					fact.allElemsSoft = false
				} else if !hardOnly && preAll {
					fact.allElemsSoft = true
				}
			} else {
				if !g1b {
					fact.allElemsSoft = false
					fact.softInitConst = bitSet{}
				} else if !hardOnly {
					fact.softInitConst.union(fact.initConst)
					if preAll {
						fact.allElemsSoft = true
					}
				}
				fact.initConst = bitSet{}
			}
			if isLitNil {
				fact.knownZeroInit = true
			}
			fact.normalize()
			out.setContainerFact(cid, fact)
		} else {
			fact.normalize()
			out.setContainerFact(cid, fact)
		}
		f.mayAliasInvalidateContainerElems(out, cp, constKey, preserveDistinct && constKey != "", canonPath{}, len(cp.segs)+1, rhs, preAssign, ec)
		f.invalidateIndexKeysForArrayContainer(out, cp, ec)
	}
}

// invalidateIndexKeysForArrayContainer invalidates tracked paths and containers
// whose map key contains inline array targetP by value (e.g. `m[arr]` or `m[k]`
// when `clear(k.Arr[:])`, `copy(k.Arr[:], ...)`, or `s := k.Arr[:]; s[0] = 2`
// mutates the embedded array field `k.Arr`).
func (f *funcFlow) invalidateIndexKeysForArrayContainer(state *flowState, targetP canonPath, ec *evalCtx) {
	if targetP.root == nil || state == nil || !state.reachable {
		return
	}
	if _, isArr := isArrayType(targetP.typ); !isArr {
		return
	}
	var affected bitSet
	for _, pid := range f.paths.byIndexVar[targetP.root] {
		if f.paths.pathOf(pid).usesIndexKeyPrefix(targetP) {
			affected.set(pid)
		}
	}
	if !affected.isEmpty() {
		f.killPaths(state, affected, ec)
	}
	if len(state.containers) > 0 || len(state.sliceAliases) > 0 {
		for cidIdx, cp := range f.containers.paths {
			if cp.usesIndexKeyPrefix(targetP) {
				f.clearContainerAllElems(state, pathID(cidIdx))
			}
		}
	}
	if fld := targetP.lastField(); fld != nil {
		writtenNoPtrHop := !targetP.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(targetP.root)
		writtenNonAliasingVal := writtenNoPtrHop && !f.hasAddrTakenValuePrefix(targetP)
		var aliased bitSet
		f.paths.pathsWithField(fld).forEach(func(pid pathID) {
			op := f.paths.pathOf(pid)
			if op.root == nil || affected.has(pid) {
				return
			}
			if f.pathIndexKeyMayAliasFieldWrite(op, fld, targetP, writtenNoPtrHop, writtenNonAliasingVal) {
				aliased.set(pid)
			}
		})
		if !aliased.isEmpty() {
			f.mayAliasInvalidatePathsFull(state, aliased, ec)
		}
		if len(state.containers) > 0 || len(state.sliceAliases) > 0 {
			for cidIdx, cp := range f.containers.paths {
				if f.pathIndexKeyMayAliasFieldWrite(cp, fld, targetP, writtenNoPtrHop, writtenNonAliasingVal) {
					f.clearContainerAllElems(state, pathID(cidIdx))
				}
			}
		}
	}
}

// pathIndexKeyMayAliasFieldWrite reports whether any index/key segment in op
// reads field fld (directly in a pathSegSelKey chain or by value inside a
// struct/array key) from storage that may alias writtenPath.
func (f *funcFlow) pathIndexKeyMayAliasFieldWrite(
	op canonPath,
	fld *types.Var,
	writtenPath canonPath,
	writtenNoPtrHop, writtenNonAliasingVal bool,
) bool {
	for _, seg := range op.segs {
		if seg.indexVar == nil {
			continue
		}
		keyMatched := false
		keyHasPtrHop := isPointerType(seg.indexVar.Type())
		switch seg.kind {
		case pathSegVarIdx:
			if typeContainsValueStructField(seg.indexVar.Type(), fld, nil) {
				keyMatched = true
			}
		case pathSegSelKey:
			for i, sf := range seg.indexFields {
				if sf == fld {
					keyMatched = true
					break
				}
				if sf != nil && (isPtrOrMapType(sf.Type()) || isSliceType(sf.Type())) {
					keyHasPtrHop = true
				}
				if i == len(seg.indexFields)-1 && sf != nil && typeContainsValueStructField(sf.Type(), fld, nil) {
					keyMatched = true
				}
			}
		}
		if !keyMatched {
			continue
		}
		if seg.indexVar == writtenPath.root {
			return true
		}
		if writtenNonAliasingVal {
			continue
		}
		keyNoPtrHop := !keyHasPtrHop && !isPackageGlobalVar(seg.indexVar)
		if writtenNoPtrHop && keyNoPtrHop {
			continue
		}
		keyAddrTaken := f.addrTakenSet[seg.indexVar] || f.addrTakenAnySet[seg.indexVar] ||
			(f.cMeta != nil && (f.cMeta.elemAddrTakenRoot[seg.indexVar] || f.cMeta.elementAliased[seg.indexVar]))
		if keyNoPtrHop && !keyAddrTaken {
			continue
		}
		return true
	}
	return false
}

// applyFieldAliasingInvalidation implements [R-PATH]'s field-aliasing
// invalidation with the non-aliasing struct-value exemption, covering direct
// field paths, strict descendants, index-key field dependencies, and aliased
// nested containers.
func (f *funcFlow) applyFieldAliasingInvalidation(writtenPath canonPath, rhs ast.Expr, preAssign flowState, out *flowState, ec *evalCtx) {
	fld := writtenPath.lastField()
	if fld == nil || writtenPath.root == nil {
		return
	}
	writtenNoPtrHop := writtenPath.root != unknownAddrVar && !writtenPath.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(writtenPath.root)
	writtenNonAliasingVal := writtenNoPtrHop && !f.hasAddrTakenValuePrefix(writtenPath)
	writtenFreshUnescapedPtr := writtenPath.root != unknownAddrVar && len(writtenPath.segs) == 1 && f.isUnescapedFreshLocalPtr(writtenPath.root)

	ownSegMayAlias := func(op canonPath, segIdx int) bool {
		sub := op.prefixAt(segIdx + 1)
		if sub.root == writtenPath.root {
			return !sameRootDisjointValuePaths(sub, writtenPath)
		}
		if writtenNonAliasingVal || writtenFreshUnescapedPtr {
			return false
		}
		if segIdx == 0 && f.isUnescapedFreshLocalPtr(op.root) {
			return false
		}
		otherNoPtrHop := !op.hasPointerHopBeforeSeg(segIdx) && !isPackageGlobalVar(op.root)
		if writtenNoPtrHop && otherNoPtrHop {
			// Two distinct local value-struct variables never share storage directly.
			return false
		}
		otherNonAliasingVal := otherNoPtrHop && !f.hasAddrTakenValuePrefix(sub)
		return !otherNonAliasingVal
	}

	candidates := f.paths.pathsWithField(fld)
	if !candidates.isEmpty() {
		var directToInvalidate, descendantToInvalidate bitSet
		candidates.forEach(func(pid pathID) {
			op := f.paths.pathOf(pid)
			if op.root == nil || op.hasPrefix(writtenPath) {
				return
			}
			// Index-key match (e.g. m[r1.ID] when r2.ID = 2, or m[k] when pk.ID = 2):
			// changing a key always invalidates the map lookup completely.
			if f.pathIndexKeyMayAliasFieldWrite(op, fld, writtenPath, writtenNoPtrHop, writtenNonAliasingVal) {
				descendantToInvalidate.set(pid)
				return
			}
			hasOwnIntermediate := false
			hasOwnLast := false
			for i, seg := range op.segs {
				if seg.kind == pathSegField && seg.field == fld && ownSegMayAlias(op, i) {
					if i == len(op.segs)-1 {
						hasOwnLast = true
					} else {
						hasOwnIntermediate = true
					}
				}
			}
			if !hasOwnLast && !hasOwnIntermediate {
				return
			}
			if hasOwnLast && !hasOwnIntermediate {
				directToInvalidate.set(pid)
			} else {
				descendantToInvalidate.set(pid)
			}
		})
		f.mayAliasInvalidatePathsSplit(out, directToInvalidate, descendantToInvalidate, rhs, preAssign, ec)
	}

	// Invalidate containers whose path traverses fld (e.g. b.Items when a.Items = ...,
	// b.Sub.Items when a.Sub = &Sub{}, or m[r1.ID] slice/map container when r2.ID = 2).
	if len(out.containers) > 0 || len(out.sliceAliases) > 0 {
		for cidIdx, cp := range f.containers.paths {
			if cp.root == nil || cp.hasPrefix(writtenPath) {
				continue
			}
			if f.pathIndexKeyMayAliasFieldWrite(cp, fld, writtenPath, writtenNoPtrHop, writtenNonAliasingVal) {
				f.clearContainerAllElems(out, pathID(cidIdx))
				continue
			}
			hasOwnField := false
			for i, seg := range cp.segs {
				if seg.kind == pathSegField && seg.field == fld && ownSegMayAlias(cp, i) {
					hasOwnField = true
					break
				}
			}
			if hasOwnField {
				f.clearContainerAllElems(out, pathID(cidIdx))
			}
		}
	}
}

func singleBit(pid pathID) bitSet {
	var bs bitSet
	bs.set(pid)
	return bs
}

// demoteContainer demotes allElemsHard -> allElemsSoft and initConst ->
// softInitConst on container cid (keeping knownLen when retainLen holds).
func (f *funcFlow) demoteContainer(state *flowState, cid pathID, hardOnly, retainLen bool) {
	fact, ok := state.containers[cid]
	if !ok {
		return
	}
	p := f.containers.pathOf(cid)
	_, isArr := isArrayType(p.typ)
	_, isArrPtr := isArrayPtrType(p.typ)
	fact.allElemsKnownNil = false
	if !retainLen && !isArr && !isArrPtr {
		fact.knownLen = -1
	}
	if hardOnly {
		fact.allElemsHard = false
		fact.initConst = bitSet{}
	} else {
		if fact.allElemsHard {
			fact.allElemsHard = false
			fact.allElemsSoft = true
		}
		fact.softInitConst.union(fact.initConst)
		fact.initConst = bitSet{}
	}
	state.setContainerFact(cid, fact)
}

// clearContainerAllElems implements Row 4b (populate(m), s.load(), s.Reset()):
// clears BOTH allElemsHard and allElemsSoft (and init/softInit/allElemsKnownNil),
// keeping knownLen only for static arrays/array pointers.
func (f *funcFlow) clearContainerAllElems(state *flowState, cid pathID) {
	fact, ok := state.containers[cid]
	if !ok {
		p := f.containers.pathOf(cid)
		if isSliceType(p.typ) {
			removeAliasesInMap(&state.sliceAliases, singleBit(cid))
		}
		return
	}
	p := f.containers.pathOf(cid)
	if isSliceType(p.typ) {
		removeAliasesInMap(&state.sliceAliases, singleBit(cid))
	}
	fact.allElemsHard = false
	fact.allElemsSoft = false
	fact.allElemsKnownNil = false
	fact.initConst = bitSet{}
	fact.softInitConst = bitSet{}
	if n, isArr := isArrayType(p.typ); isArr {
		fact.knownLen = int(n)
	} else if n, isArrPtr := isArrayPtrType(p.typ); isArrPtr {
		fact.knownLen = int(n)
	} else {
		fact.knownLen = -1
	}
	state.setContainerFact(cid, fact)
}

// applyRow3AddrTarget applies Row 3 address-passed / implicit-pointer-receiver
// mutation effects on tp (`&s.conn`, `&xs`, `&xs[i]`, `s.m.Reset()`, `s.cfg.Reset()`, `items[0].Reset()`).
func (f *funcFlow) applyRow3AddrTarget(tp canonPath, state *flowState, ec *evalCtx) {
	if tp.root == nil || state == nil || !state.reachable {
		return
	}
	hardOnly := ec != nil && ec.hardOnly

	// Kill tp itself and all strict sub-paths tp.* (e.g. s.m, s.cfg.DB, xs[0], xs[0].Field).
	f.killPathPrefix(state, tp, ec)

	// Clear any containers at or beneath tp (e.g. &xs, s.cfg.Reset() with s.cfg.Items, s.m.Reset()).
	siteNode, sitePos := activeSiteNode(ec)
	if !hardOnly {
		f.onIndirectDowngradePrefix(state, tp, true, siteNode, sitePos, ec)
	}
	for cidIdx, cp := range f.containers.paths {
		if cp.hasPrefix(tp) {
			cid := pathID(cidIdx)
			f.clearContainerAllElems(state, cid)
			if !hardOnly {
				cf := f.getContainerFact(*state, cid).clone()
				cf.knownZeroInit = false
				pol := f.effectiveContainerPolicy(cid, *state).Clone()
				ApplyOpaqueTargetTriggerC(&pol, ContainerImprecisionMutatingCall, sitePos, f.lineOf(sitePos), cp.display)
				cf.setPolicy(pol)
				state.setContainerFact(cid, cf)
			}
			f.killPaths(state, f.paths.pathsInContainer(cp), ec)
			if cp.isMap && f.cMeta != nil {
				for otherIdx := range len(f.containers.paths) {
					if otherCID := pathID(otherIdx); otherCID != cid && f.derivedBacking(cid, otherCID) {
						f.clearContainerAllElems(state, otherCID)
						if !hardOnly {
							otherCP := f.containers.pathOf(otherCID)
							ocf := f.getContainerFact(*state, otherCID).clone()
							opol := f.effectiveContainerPolicy(otherCID, *state).Clone()
							ApplyOpaqueTargetTriggerC(&opol, ContainerImprecisionMutatingCall, sitePos, f.lineOf(sitePos), otherCP.display)
							ocf.setPolicy(opol)
							state.setContainerFact(otherCID, ocf)
						}
					}
				}
			}
		}
	}

	// Single-element address-take `&xs[i]` / `(&xs[i]).M()` on slice/array/array-ptr parent.
	if tp.isSliceOrArrayIndex() {
		if parent, okP := tp.parentPath(); okP && containerFamily(parent.typ) == 1 {
			constKey := ""
			if last := tp.segs[len(tp.segs)-1]; last.kind == pathSegConstIdx {
				constKey = last.indexKey
			}
			cIdx, isConst := tp.lastConstIndex()

			clearSingleSlot := func(cid pathID) {
				fact := f.getContainerFact(*state, cid).clone()
				fact.allElemsHard = false
				fact.allElemsSoft = false
				fact.allElemsKnownNil = false
				if isConst {
					if cIdx < 64 {
						fact.initConst.clear(pathID(cIdx))
						fact.softInitConst.clear(pathID(cIdx))
					}
					if fact.knownLen > 0 && fact.knownLen <= MaxTrackedContainerSlots && cIdx < fact.knownLen {
						fact.overwrittenConst |= uint16(1) << uint(cIdx)
					}
				} else {
					fact.initConst = bitSet{}
					fact.softInitConst = bitSet{}
					fact.overwrittenConst = 0
				}
				if !hardOnly {
					pol := f.effectiveContainerPolicy(cid, *state).Clone()
					cp := f.containers.pathOf(cid)
					if isConst && cIdx >= 0 && cIdx < MaxTrackedContainerSlots {
						pol.SetElemSlot(cIdx, DowngradeLocalNil(pol.SlotAt(cIdx)))
						pol.ElemSlotSet |= uint16(1) << uint(cIdx)
						if fact.knownLen > 0 && fact.knownLen <= MaxTrackedContainerSlots && fact.overwrittenConst == (uint16(1)<<uint(fact.knownLen))-1 {
							ApplyAllConstSlotsOverwritten(&pol)
							fact.knownZeroInit = false
						}
					} else {
						pol.Tier4Imprecision = pol.Tier4Imprecision.Join(Tier4Imprecision{
							Present:       true,
							Kind:          ContainerImprecisionMutatingCall,
							Line:          f.lineOf(sitePos),
							Pos:           sitePos,
							ContainerDisp: cp.display,
						})
					}
					fact.setPolicy(pol)
				}
				state.setContainerFact(cid, fact)
			}

			f.mayAliasInvalidateContainerElems(state, parent, constKey, constKey != "", tp, len(parent.segs)+1, nil, *state, ec)

			if cid, okC := f.containers.lookup(parent); okC {
				clearSingleSlot(cid)
				var undemoted bitSet
				if len(state.sliceAliases) > 0 {
					forEachAliasInMap(state.sliceAliases, cid, func(otherCID pathID, mask linkDemoteMask) {
						otherP := f.containers.pathOf(otherCID)
						if mask.isUndemoted() {
							undemoted.set(otherCID)
							clearSingleSlot(otherCID)
							var rebasedExclude canonPath
							if rebased, okR := otherP.appendSuffix(tp, len(parent.segs)); okR {
								rebasedExclude = rebased
								f.killPathPrefix(state, rebased, ec)
							}
							f.mayAliasInvalidateContainerElems(state, otherP, constKey, constKey != "", rebasedExclude, len(otherP.segs)+1, nil, *state, ec)
						}
					})
				}
				if f.cMeta != nil {
					for otherIdx := range len(f.containers.paths) {
						otherCID := pathID(otherIdx)
						if otherCID == cid || undemoted.has(otherCID) {
							continue
						}
						otherP := f.containers.pathOf(otherCID)
						isDemotedSliceAlias := false
						if len(state.sliceAliases) > 0 {
							if mask, exists := state.sliceAliases[makeAliasPair(cid, otherCID)]; exists && mask.isDemoted() {
								isDemotedSliceAlias = true
							}
						}
						if isDemotedSliceAlias || f.derivedBacking(cid, otherCID) {
							of := f.getContainerFact(*state, otherCID).clone()
							of.allElemsHard = false
							of.allElemsSoft = false
							of.allElemsKnownNil = false
							of.initConst = bitSet{}
							of.softInitConst = bitSet{}
							state.setContainerFact(otherCID, of)
							f.mayAliasInvalidateContainerElems(state, otherP, "", false, canonPath{}, len(otherP.segs)+1, nil, *state, ec)
						} else if f.speculativeExternalAlias(cid, otherCID) {
							f.demoteContainer(state, otherCID, hardOnly, true)
							f.demoteNestedContainersInScope(state, otherP, "", false, hardOnly)
							otherAffected := f.paths.pathsInContainer(otherP)
							if !otherAffected.isEmpty() {
								state.demoteEscapedProven(otherAffected, hardOnly)
								otherAffected.forEach(func(pid pathID) {
									state.clearKnownNilForNonTargetingCall(pid, hardOnly)
								})
							}
						}
					}
				}
			}
			// Re-mark inBounds on tp after killPathPrefix since evaluating &xs[i] bounds-checked i.
			f.markSliceElemInBounds(tp, state)
		}
	}

	// Field-aliasing invalidation when tp ends in a struct field (including
	// nested fields when tp itself is a value struct, e.g. s1.cfg.Reset()).
	if tp.lastField() != nil {
		f.applyFieldAliasingInvalidation(tp, nil, *state, state, ec)
		var invalidateStructFields func(base canonPath, t types.Type, visited map[*types.Struct]bool)
		invalidateStructFields = func(base canonPath, t types.Type, visited map[*types.Struct]bool) {
			if t == nil || base.depth > maxTrackedPathDepth {
				return
			}
			stType, isStruct := t.Underlying().(*types.Struct)
			if !isStruct || visited[stType] {
				return
			}
			if visited == nil {
				visited = make(map[*types.Struct]bool)
			}
			visited[stType] = true
			defer delete(visited, stType)
			for i := range stType.NumFields() {
				fld := stType.Field(i)
				fp := base.appendField(fld)
				if fp.depth > maxTrackedPathDepth {
					continue
				}
				f.applyFieldAliasingInvalidation(fp, nil, *state, state, ec)
				invalidateStructFields(fp, fld.Type(), visited)
			}
		}
		invalidateStructFields(tp, tp.typ, nil)
	}

	// Propagate opaque mutation across live pointer/map aliases of strict prefixes of tp.
	f.propagateSharedStorageWrite(tp, nil, *state, nil, nil, multiAssignScope{}, state, ec)
}

// applyCallTargetingAndContainerEffects handles Row 4a (`fill(xs)`, `fill(arr[:])`),
// Row 4b (`s.Reset()`, `load(s)`, `populate(m)`, same-package callees/callbacks
// targeting package globals), and Row 3 (`&s.conn`, `&xs`, `&xs[0]`,
// implicit `s.m.Reset()`, `s.cfg.Reset()`, promoted `c.Lock()`) targeting effects.
func (f *funcFlow) applyCallTargetingAndContainerEffects(call *ast.CallExpr, state *flowState, ec *evalCtx) {
	if call == nil || !state.reachable || f.info == nil {
		return
	}
	hardOnly := ec != nil && ec.hardOnly

	// Skip errors.As (handled by its dedicated rule in cond.go/flow.go).
	if errorsAsTarget(f.info, call) != nil {
		return
	}

	markKilled := func(pids bitSet) {
		if ec != nil && ec.killedPaths != nil {
			ec.killedPaths.union(pids)
		}
	}

	applyRow4bOnPrefix := func(prefix canonPath) {
		subs := f.paths.strictSubPaths(prefix)
		if !subs.isEmpty() {
			state.demoteEscapedProven(subs, hardOnly)
			state.demoteAliases(subs, linkT)
			state.postReportNonNil.andNot(subs)
			state.inBounds.andNot(subs)
			subs.forEach(func(pid pathID) {
				state.clearKnownNilForNonTargetingCall(pid, hardOnly)
			})
			markKilled(subs)
			if !hardOnly {
				f.onMayAliasInvalidatePolicy(state, subs, nil, call, call.Pos(), ec)
			}
		}
		// Paths using a sub-path of prefix as a map key / slice index (e.g. m[req.ID]
		// across req.rotate()) are invalidated because the key field may have changed.
		keyDeps := f.paths.pathsDependingOnPrefix(prefix)
		keyDeps.andNot(subs)
		if selfPID, okSelf := f.paths.lookupPath(prefix); okSelf {
			keyDeps.clear(selfPID)
		}
		if !keyDeps.isEmpty() {
			if !hardOnly {
				f.onMayAliasInvalidatePolicy(state, keyDeps, nil, call, call.Pos(), ec)
			}
			f.killPaths(state, keyDeps, ec)
		}
		for cidIdx, cp := range f.containers.paths {
			if cp.hasStrictPrefix(prefix) || (prefix.isMap && cp.equal(prefix)) {
				cid := pathID(cidIdx)
				f.clearContainerAllElems(state, cid)
				if !hardOnly {
					cf := f.getContainerFact(*state, cid).clone()
					cf.knownZeroInit = false
					pol := f.effectiveContainerPolicy(cid, *state).Clone()
					ApplyOpaqueTargetTriggerC(&pol, ContainerImprecisionMutatingCall, call.Pos(), f.lineOf(call.Pos()), cp.display)
					cf.setPolicy(pol)
					state.setContainerFact(cid, cf)
				}
				state.inBounds.andNot(f.paths.pathsInContainer(cp))
			}
		}
	}

	applyRow4bOnMap := func(mapP canonPath) {
		applyRow4bOnPrefix(mapP)
		if cid, okC := f.containers.lookup(mapP); okC {
			for otherIdx := range len(f.containers.paths) {
				otherCID := pathID(otherIdx)
				if otherCID != cid && f.derivedBacking(cid, otherCID) {
					f.clearContainerAllElems(state, otherCID)
					otherMap := f.containers.pathOf(otherCID)
					if !hardOnly {
						ocf := f.getContainerFact(*state, otherCID).clone()
						opol := f.effectiveContainerPolicy(otherCID, *state).Clone()
						ApplyOpaqueTargetTriggerC(&opol, ContainerImprecisionMutatingCall, call.Pos(), f.lineOf(call.Pos()), otherMap.display)
						ocf.setPolicy(opol)
						state.setContainerFact(otherCID, ocf)
					}
					otherSubs := f.paths.pathsInContainer(otherMap)
					if !otherSubs.isEmpty() {
						state.demoteEscapedProven(otherSubs, hardOnly)
						state.demoteAliases(otherSubs, linkT)
						state.postReportNonNil.andNot(otherSubs)
						otherSubs.forEach(func(pid pathID) {
							state.clearKnownNilForNonTargetingCall(pid, hardOnly)
						})
						markKilled(otherSubs)
						if !hardOnly {
							f.onMayAliasInvalidatePolicy(state, otherSubs, nil, call, call.Pos(), ec)
						}
					}
				}
			}
		}
	}

	applyRow4aOnSlice := func(sliceBase canonPath) {
		demoteOneSliceContainer := func(cp canonPath, cid pathID) {
			retainHeader := f.isUnescapedLocalHeader(cp)
			f.demoteContainer(state, cid, hardOnly, retainHeader)
			if !hardOnly {
				cf := f.getContainerFact(*state, cid).clone()
				cf.knownZeroInit = false
				cf.overwrittenConst = 0
				pol := f.effectiveContainerPolicy(cid, *state).Clone()
				ApplyOpaqueTargetTriggerC(&pol, ContainerImprecisionMutatingCall, call.Pos(), f.lineOf(call.Pos()), cp.display)
				cf.setPolicy(pol)
				state.setContainerFact(cid, cf)
			}
			if !retainHeader && isSliceType(cp.typ) {
				demoteAliasesInMap(&state.sliceAliases, singleBit(cid), linkT)
			}
			elems := f.paths.pathsInContainer(cp)
			if !elems.isEmpty() {
				state.demoteEscapedProven(elems, hardOnly)
				state.demoteAliases(elems, linkT)
				state.postReportNonNil.andNot(elems)
				if !retainHeader {
					state.inBounds.andNot(elems)
				} else {
					elems.forEach(func(pid pathID) {
						if f.pathHasEscapedIndexVar(f.paths.pathOf(pid)) {
							state.inBounds.clear(pid)
						}
					})
				}
				elems.forEach(func(pid pathID) {
					state.clearKnownNilForNonTargetingCall(pid, hardOnly)
				})
				markKilled(elems)
				if !hardOnly {
					f.onMayAliasInvalidatePolicy(state, elems, nil, call, call.Pos(), ec)
				}
			}
			f.invalidateIndexKeysForArrayContainer(state, cp, ec)
		}

		if cid, okC := f.containers.lookup(sliceBase); okC {
			demoteOneSliceContainer(sliceBase, cid)
			var visited bitSet
			visited.set(cid)
			if len(state.sliceAliases) > 0 {
				forEachAliasInMap(state.sliceAliases, cid, func(otherCID pathID, _ linkDemoteMask) {
					visited.set(otherCID)
					demoteOneSliceContainer(f.containers.pathOf(otherCID), otherCID)
				})
			}
			for otherIdx := range len(f.containers.paths) {
				otherCID := pathID(otherIdx)
				if !visited.has(otherCID) && f.derivedBacking(cid, otherCID) {
					demoteOneSliceContainer(f.containers.pathOf(otherCID), otherCID)
				}
			}
		} else {
			elems := f.paths.pathsInContainer(sliceBase)
			if !elems.isEmpty() {
				state.demoteEscapedProven(elems, hardOnly)
				state.demoteAliases(elems, linkT)
				state.postReportNonNil.andNot(elems)
				elems.forEach(func(pid pathID) {
					state.clearKnownNilForNonTargetingCall(pid, hardOnly)
				})
				markKilled(elems)
			}
			f.invalidateIndexKeysForArrayContainer(state, sliceBase, ec)
		}
	}

	// 1. Method call receiver targeting (`s.Reset()`, promoted `c.Lock()`, `s.m.Reset()`, `s.cfg.Reset()`).
	if sel, ok := unwrapParen(call.Fun).(*ast.SelectorExpr); ok {
		if selection := f.info.Selections[sel]; selection != nil && selection.Kind() == types.MethodVal {
			if finalRecvP, finalRecvType, okR := resolveMethodFinalReceiver(f.info, sel); okR {
				isPtrRecvSig := false
				if fn, okFn := selection.Obj().(*types.Func); okFn {
					if sig, okSig := fn.Type().(*types.Signature); okSig && sig.Recv() != nil && isPointerType(sig.Recv().Type()) {
						isPtrRecvSig = true
					}
				}
				if !isPointerType(finalRecvType) && isPtrRecvSig {
					// Implicit address-take (`s.m.Reset()`, `s.cfg.Reset()`, `items[0].Reset()`,
					// promoted `c.Lock()` targeting only `c.Mutex`): identical to `&finalRecvP`!
					f.applyRow3AddrTarget(finalRecvP, state, ec)
				} else if isPointerType(finalRecvType) {
					applyRow4bOnPrefix(finalRecvP)
				} else if isMapType(finalRecvType) {
					applyRow4bOnMap(finalRecvP)
				} else if sliceBase, _, okS := unwrapSharedSliceTarget(f.info, sel.X); okS && finalRecvP.equal(sliceBase) {
					applyRow4aOnSlice(sliceBase)
				} else if isSliceType(finalRecvType) {
					applyRow4aOnSlice(finalRecvP)
				}
			}
		}
	}

	// 2. Call arguments: &x.f / &xs / &xs[i] (Row 3), fill(xs) / fill(arr[:]) (Row 4a),
	// populate(m) / load(s) (Row 4b).
	if !isRealCall(f.info, call) {
		return
	}
	for _, arg := range call.Args {
		a := unwrapParen(arg)
		if u, isAddr := a.(*ast.UnaryExpr); isAddr && u.Op == token.AND {
			if tp, st := decomposePath(f.info, u.X); st == pathOK {
				if !tp.isBare() || isContainerType(tp.typ) {
					f.applyRow3AddrTarget(tp, state, ec)
				}
			}
			continue
		}
		if sliceBase, _, okS := unwrapSharedSliceTarget(f.info, a); okS {
			applyRow4aOnSlice(sliceBase)
			continue
		}
		argP, st := decomposePath(f.info, a)
		if st != pathOK {
			continue
		}
		if argP.isPtr {
			// Pointer arg `load(s)` -> Row 4b on s.* ONLY (keeps bare s non-nil!).
			applyRow4bOnPrefix(argP)
		} else if argP.isMap {
			// Map arg `populate(m)` -> Row 4b on m and m[...] (clears allElemsHard & allElemsSoft!).
			applyRow4bOnMap(argP)
		}
	}

	// 3. Same-package callees and callback arguments targeting package globals (Row 4b / [R-EMIT] Kill (c)).
	for _, tp := range f.callTargetsPkgPaths(call) {
		f.applyPkgTargetedPath(tp, state, ec)
	}
}

// applyPkgTargetedPath applies Row 4b / [R-EMIT] Kill (c) targeting effects on
// a canonical package-global path tp visibly mutated by a same-package callee
// or callback argument.
func (f *funcFlow) applyPkgTargetedPath(tp canonPath, state *flowState, ec *evalCtx) {
	if tp.root == nil || state == nil || !state.reachable {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	siteNode, sitePos := activeSiteNode(ec)
	if ec != nil && ec.curCall != nil {
		siteNode = ec.curCall
		sitePos = ec.curCall.Pos()
	}
	killTargets := func(pids bitSet) {
		if pids.isEmpty() {
			return
		}
		if !hardOnly {
			f.onMayAliasInvalidatePolicy(state, pids, nil, siteNode, sitePos, ec)
		}
		state.demoteAliases(pids, linkT)
		state.nonNil.andNot(pids)
		state.policyTrusted.andNot(pids)
		state.defaultOnlyTrusted.andNot(pids)
		state.postReportNonNil.andNot(pids)
		state.knownNil.andNot(pids)
		state.inBounds.andNot(pids)
		state.clearPathsLinks(pids)
		if ec != nil && ec.phase1Killed != nil {
			ec.phase1Killed.union(pids)
		}
		if ec != nil && ec.killedPaths != nil {
			ec.killedPaths.union(pids)
		}
	}

	targets := f.paths.strictSubPaths(tp)
	if selfPID, okSelf := f.paths.lookupPath(tp); okSelf {
		if tp.isBare() && f.isGuaranteedNonNilPkgVar(tp.root) {
			state.demoteAliases(singleBit(selfPID), linkT)
		} else {
			targets.set(selfPID)
		}
	}
	killTargets(targets)

	keyDeps := f.paths.pathsDependingOnPrefix(tp)
	keyDeps.andNot(targets)
	if selfPID, okSelf := f.paths.lookupPath(tp); okSelf {
		keyDeps.clear(selfPID)
	}
	if !keyDeps.isEmpty() {
		f.killPaths(state, keyDeps, ec)
	}

	for cidIdx, cp := range f.containers.paths {
		if !cp.hasPrefix(tp) {
			continue
		}
		cid := pathID(cidIdx)
		f.clearContainerAllElems(state, cid)
		if !hardOnly {
			cf := f.getContainerFact(*state, cid).clone()
			cf.knownZeroInit = false
			pol := f.effectiveContainerPolicy(cid, *state).Clone()
			ApplyOpaqueTargetTriggerC(&pol, ContainerImprecisionMutatingCall, sitePos, f.lineOf(sitePos), cp.display)
			cf.setPolicy(pol)
			state.setContainerFact(cid, cf)
		}
		state.inBounds.andNot(f.paths.pathsInContainer(cp))
		if !cp.isMap {
			continue
		}
		for otherIdx := range len(f.containers.paths) {
			otherCID := pathID(otherIdx)
			if otherCID != cid && f.derivedBacking(cid, otherCID) {
				f.clearContainerAllElems(state, otherCID)
				otherP := f.containers.pathOf(otherCID)
				if !hardOnly {
					ocf := f.getContainerFact(*state, otherCID).clone()
					opol := f.effectiveContainerPolicy(otherCID, *state).Clone()
					ApplyOpaqueTargetTriggerC(&opol, ContainerImprecisionMutatingCall, sitePos, f.lineOf(sitePos), otherP.display)
					ocf.setPolicy(opol)
					state.setContainerFact(otherCID, ocf)
				}
				killTargets(f.paths.pathsInContainer(otherP))
			}
		}
	}

	if tp.isSliceOrArrayIndex() || tp.isMapLookup() {
		f.applyPkgTargetedContainerElem(tp, state, killTargets)
	}
}

func (f *funcFlow) applyPkgTargetedContainerElem(tp canonPath, state *flowState, killTargets func(bitSet)) {
	parent, okP := tp.parentPath()
	if !okP || !isContainerType(parent.typ) {
		return
	}
	constKey := ""
	if last := tp.segs[len(tp.segs)-1]; last.kind == pathSegConstIdx {
		constKey = last.indexKey
	}
	killTargets(f.paths.pathsInContainerExcludingConstKey(parent, constKey, parent.isMap))

	cid, okC := f.containers.lookup(parent)
	if !okC {
		return
	}
	var shared bitSet
	if len(state.sliceAliases) > 0 {
		forEachAliasInMap(state.sliceAliases, cid, func(otherCID pathID, _ linkDemoteMask) {
			shared.set(otherCID)
		})
	}
	for otherIdx := range len(f.containers.paths) {
		if otherCID := pathID(otherIdx); otherCID != cid && f.derivedBacking(cid, otherCID) {
			shared.set(otherCID)
		}
	}
	f.clearContainerAllElems(state, cid)
	shared.forEach(func(otherCID pathID) {
		f.clearContainerAllElems(state, otherCID)
		otherP := f.containers.pathOf(otherCID)
		if otherP.isMap {
			killTargets(f.paths.pathsInContainerExcludingConstKey(otherP, constKey, true))
		} else {
			killTargets(f.paths.pathsInContainer(otherP))
		}
	})
}

// demoteEscapedContainersOnNonTargeting applies NonTargetingOps demotion to
// all containers that do not satisfy isUnescapedLocalStorageContainer, and
// clears non-unescaped header sliceAliases and inBounds facts.
func (f *funcFlow) demoteEscapedContainersOnNonTargeting(state *flowState, hardOnly bool) {
	for cidIdx, p := range f.containers.paths {
		cid := pathID(cidIdx)
		retainHeader := f.isUnescapedLocalHeader(p)
		if !retainHeader {
			if isSliceType(p.typ) && len(state.sliceAliases) > 0 {
				demoteAliasesInMap(&state.sliceAliases, singleBit(cid), linkNT)
			}
			if !state.inBounds.isEmpty() {
				state.inBounds.andNot(f.paths.pathsInContainer(p))
			}
		} else if !state.inBounds.isEmpty() {
			f.paths.pathsInContainer(p).forEach(func(pid pathID) {
				if state.inBounds.has(pid) && f.pathHasEscapedIndexVar(f.paths.pathOf(pid)) {
					state.inBounds.clear(pid)
				}
			})
		}
		if _, hasFact := state.containers[cid]; hasFact && !f.isUnescapedLocalStorageContainer(p) {
			f.demoteContainer(state, cid, hardOnly, retainHeader)
		}
	}
}

// containerProvesElemNonNil reports whether container state proves element path
// p (a slice/array index xs[i] — NEVER arbitrary map index m[k]) non-nil in the
// active phase, distinguishing hard vs soft proof.
func (f *funcFlow) containerProvesElemNonNil(p canonPath, state flowState, hardOnly bool) (hard, soft bool) {
	if !p.isSliceOrArrayIndex() {
		return false, false
	}
	parent, ok := p.parentPath()
	if !ok {
		return false, false
	}
	cid, okC := f.containers.lookup(parent)
	if !okC {
		return false, false
	}
	fact := f.getContainerFact(state, cid)
	if fact.allElemsHard {
		return true, false
	}
	if cIdx, isConst := p.lastConstIndex(); isConst && cIdx < 64 {
		if fact.initConst.has(pathID(cIdx)) {
			return true, false
		}
		if !hardOnly && (fact.allElemsSoft || fact.softInitConst.has(pathID(cIdx))) {
			return false, true
		}
		return false, false
	}
	if !hardOnly && fact.allElemsSoft {
		return false, true
	}
	return false, false
}

// containerProvesElemKnownNil reports whether container state proves slice/array
// element path p is known-nil (allElemsKnownNil == true).
func (f *funcFlow) containerProvesElemKnownNil(p canonPath, state flowState) bool {
	if !p.isSliceOrArrayIndex() {
		return false
	}
	parent, ok := p.parentPath()
	if !ok {
		return false
	}
	cid, okC := f.containers.lookup(parent)
	if !okC {
		return false
	}
	return f.getContainerFact(state, cid).allElemsKnownNil
}

// applyRangeContainerProofs establishes element non-nil facts on `for _, v := range xs`
// (or `for _, v := range m` when map elements are proven all-non-nil) at
// KindRangeBody entry.
func (f *funcFlow) applyRangeContainerProofs(rs *ast.RangeStmt, state *flowState, ec *evalCtx) {
	if rs == nil || rs.X == nil || rs.Value == nil || isBlankIdent(rs.Value) || !state.reachable {
		return
	}
	vID := baseIdentOf(rs.Value)
	if vID == nil {
		return
	}
	vObj := f.info.ObjectOf(vID)
	vPID, okV := f.paths.lookupVar(vObj)
	if !okV {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	fact := f.evalContainerExprFact(rs.X, *state, hardOnly)
	if fact.allElemsHard {
		state.setProvenNonNil(vPID)
	} else if fact.allElemsKnownNil {
		state.knownNil.set(vPID)
	} else if !hardOnly && fact.allElemsSoft && !state.knownNil.has(vPID) {
		state.setPolicyTrustedNonNil(vPID)
	}
}

// revokeContainerSoftElemOnNilCheck clears optimistic container-level element
// proofs on `if xs[i] == nil` per [R-COPY] so a subsequent NonTargetingOp
// inside the `== nil` branch cannot resurrect softNonNil(xs[i]).
func (f *funcFlow) revokeContainerSoftElemOnNilCheck(p canonPath, state *flowState) {
	if f == nil || !p.isSliceOrArrayIndex() || state == nil || !state.reachable {
		return
	}
	parent, ok := p.parentPath()
	if !ok {
		return
	}
	revokeOnContainer := func(cid pathID) {
		fact, exists := state.containers[cid]
		if !exists {
			return
		}
		changed := false
		if fact.allElemsSoft {
			fact.allElemsSoft = false
			changed = true
		}
		if cIdx, isConst := p.lastConstIndex(); isConst && cIdx < 64 && fact.softInitConst.has(pathID(cIdx)) {
			fact.softInitConst.clear(pathID(cIdx))
			changed = true
		}
		if changed {
			state.setContainerFact(cid, fact)
		}
	}
	cid, okC := f.containers.lookup(parent)
	if !okC {
		return
	}
	revokeOnContainer(cid)
	if len(state.sliceAliases) > 0 {
		forEachAliasInMap(state.sliceAliases, cid, func(otherCID pathID, _ linkDemoteMask) {
			revokeOnContainer(otherCID)
		})
	}
}

func (f *funcFlow) evalAppendArgsNonNil(call *ast.CallExpr, preAssign flowState, hardOnly bool) (allG1a, allG1b, allKN, hasLitNil bool) {
	allG1a = true
	allG1b = true
	allKN = true
	if call.Ellipsis.IsValid() && len(call.Args) == 2 {
		of := f.evalContainerExprFact(call.Args[1], preAssign, hardOnly)
		return of.allElemsHard, of.allElemsHard || (!hardOnly && of.allElemsSoft), of.allElemsKnownNil || of.knownLen == 0, of.knownZeroInit
	}
	for _, arg := range call.Args[1:] {
		g1a := f.isGuaranteedNonNilRHS(arg, preAssign, true)
		g1b := g1a || (!hardOnly && f.isGuaranteedNonNilRHS(arg, preAssign, false))
		isKN := isNilExpr(f.info, arg)
		if !isKN {
			if ep, stE := resolveTrackedPath(f.info, arg); stE == pathOK {
				if epid, okE := f.paths.lookupPath(ep); okE && preAssign.knownNil.has(epid) {
					isKN = true
				}
			}
		}
		if !g1a {
			allG1a = false
		}
		if !g1b {
			allG1b = false
		}
		if !isKN {
			allKN = false
		}
		if isKN {
			hasLitNil = true
		}
	}
	return allG1a, allG1b, allKN, hasLitNil
}

// applyNonFreshAppendToOtherContainers propagates non-fresh `append(src, ...)`
// writes to OTHER containers sharing backing storage (`derivedBacking` -> Row 3
// invalidation; `speculativeExternalAlias` -> Row 5 demotion-only) while
// leaving `src` itself and live undemoted header aliases untouched per [R-COND].
func (f *funcFlow) applyNonFreshAppendToOtherContainers(call *ast.CallExpr, preAssign flowState, out *flowState, ec *evalCtx) {
	if call == nil || !isBuiltinCall(f.info, call, "append") || len(call.Args) < 2 || f.cMeta == nil || f.containers == nil {
		return
	}
	if isProvablyFreshAppendBase(f.info, call.Args[0]) {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	allG1a, allG1b, allKN, hasLitNil := f.evalAppendArgsNonNil(call, preAssign, hardOnly)
	var fakeGuaranteed ast.Expr
	if (hardOnly && allG1a) || (!hardOnly && allG1b) {
		// Guaranteed non-nil appended elements preserve pre-existing nonNil on derivedBacking.
		fakeGuaranteed = call.Args[1]
	}

	invalidateContainer := func(otherCID pathID, otherP canonPath) {
		of := f.getContainerFact(*out, otherCID).clone()
		preAll := of.allElemsHard || of.allElemsSoft
		if !allKN {
			of.allElemsKnownNil = false
		}
		if !allG1a {
			of.allElemsHard = false
			of.initConst = bitSet{}
		}
		if !allG1b {
			of.allElemsSoft = false
			of.softInitConst = bitSet{}
		} else if !hardOnly && !of.allElemsHard && preAll {
			of.allElemsSoft = true
		}
		if hasLitNil {
			of.knownZeroInit = true
		}
		of.overwrittenConst = 0
		if !hardOnly {
			pol := f.effectiveContainerPolicy(otherCID, *out).Clone()
			if call.Ellipsis.IsValid() && len(call.Args) == 2 {
				argPol, _, _ := f.evalContainerExprPolicy(call.Args[1], preAssign, f.evalContainerExprFact(call.Args[1], preAssign, false))
				pol.ElemOverflow = pol.ElemOverflow.Join(argPol.EffectiveSlotState())
			} else {
				for _, arg := range call.Args[1:] {
					g := f.isGuaranteedNonNilRHS(arg, preAssign, false)
					rps := f.evalExprPolicy(arg, arg.Pos(), preAssign, nil, g)
					pol.ElemOverflow = pol.ElemOverflow.Join(rps.slot)
				}
			}
			if !of.allElemsHard {
				pol.Tier4Imprecision = pol.Tier4Imprecision.Join(Tier4Imprecision{
					Present:       true,
					Kind:          ContainerImprecisionMutatingCall,
					Line:          f.lineOf(call.Pos()),
					Pos:           call.Pos(),
					ContainerDisp: otherP.display,
				})
			}
			of.setPolicy(pol)
		}
		out.setContainerFact(otherCID, of)
		f.invalidateNestedContainersInScope(out, otherP, "", false, canonPath{})
		f.invalidateIndexKeysForArrayContainer(out, otherP, ec)
		affected := f.paths.pathsInContainer(otherP)
		if fakeGuaranteed != nil {
			var directElems, subElems bitSet
			affected.forEach(func(pid pathID) {
				out.clearKnownNilOnPossibleNonNilWrite(pid)
				if len(f.paths.pathOf(pid).segs) > len(otherP.segs)+1 {
					subElems.set(pid)
				} else {
					directElems.set(pid)
				}
			})
			out.removeAliases(directElems)
			if !subElems.isEmpty() {
				f.mayAliasInvalidatePathsFull(out, subElems, ec)
			}
		} else {
			f.mayAliasInvalidatePathsFull(out, affected, ec)
		}
	}

	srcP, partial, okS := unwrapSharedSliceTarget(f.info, call.Args[0])
	if !okS {
		if _, contType, _, okD := extractDerefContainerBase(f.info, call.Args[0]); okD && isSliceType(contType) {
			for otherIdx, otherP := range f.containers.paths {
				if f.derefContainerMayAlias(contType, otherP) {
					invalidateContainer(pathID(otherIdx), otherP)
				}
			}
		}
		return
	}
	includeSelf := partial
	srcCID, hasSrc := f.containers.lookup(srcP)
	if !hasSrc {
		return
	}
	for otherIdx := range len(f.containers.paths) {
		otherCID := pathID(otherIdx)
		if otherCID == srcCID && !includeSelf {
			continue
		}
		otherP := f.containers.pathOf(otherCID)
		isSliceHeaderAlias := false
		if len(preAssign.sliceAliases) > 0 && otherCID != srcCID {
			if _, exists := preAssign.sliceAliases[makeAliasPair(srcCID, otherCID)]; exists {
				isSliceHeaderAlias = true
			}
		}
		if otherCID == srcCID || isSliceHeaderAlias || f.derivedBacking(srcCID, otherCID) {
			invalidateContainer(otherCID, otherP)
		} else if f.speculativeExternalAlias(srcCID, otherCID) && !allG1a {
			f.demoteContainer(out, otherCID, hardOnly, true)
			f.demoteNestedContainersInScope(out, otherP, "", false, hardOnly)
			affected := f.paths.pathsInContainer(otherP)
			if !affected.isEmpty() {
				out.demoteEscapedProven(affected, hardOnly)
				affected.forEach(func(pid pathID) {
					out.clearKnownNilForNonTargetingCall(pid, hardOnly)
				})
			}
		}
	}
}

// demoteErrorsAsTarget applies [R-COND]'s full call-site transfer for
// errors.As(err, &target): demotes bare target, kills all target.* strict
// sub-paths, and removes target from must-equal alias classes.
func (f *funcFlow) demoteErrorsAsTarget(state *flowState, pid pathID, ec *evalCtx) {
	hardOnly := ec != nil && ec.hardOnly
	if !hardOnly {
		_, callPos := activeSiteNode(ec)
		f.onErrorsAsCallPolicy(state, pid, callPos, ec)
	}
	state.demoteOnErrorsAs(pid, hardOnly)
	if ec != nil && ec.killedPaths != nil {
		ec.killedPaths.set(pid)
	}
	p := f.paths.pathOf(pid)
	if p.root != nil {
		if subs := f.paths.strictSubPaths(p); !subs.isEmpty() {
			f.killPaths(state, subs, ec)
		}
	}
	state.removeAliases(singleBit(pid))
}
