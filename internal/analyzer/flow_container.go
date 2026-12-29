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
	allElemsHard  bool
	allElemsSoft  bool
	knownLen      int // -1 == unknown (top), >= 0 == exact compile-time length
	initConst     bitSet
	softInitConst bitSet
	knownZeroInit bool
}

func (c containerFact) isEmpty() bool {
	return !c.allElemsHard &&
		!c.allElemsSoft &&
		c.knownLen < 0 &&
		c.initConst.isEmpty() &&
		c.softInitConst.isEmpty() &&
		!c.knownZeroInit
}

func (c containerFact) clone() containerFact {
	return containerFact{
		allElemsHard:  c.allElemsHard,
		allElemsSoft:  c.allElemsSoft,
		knownLen:      c.knownLen,
		initConst:     c.initConst.clone(),
		softInitConst: c.softInitConst.clone(),
		knownZeroInit: c.knownZeroInit,
	}
}

func (c containerFact) equal(other containerFact) bool {
	return c.allElemsHard == other.allElemsHard &&
		c.allElemsSoft == other.allElemsSoft &&
		c.knownLen == other.knownLen &&
		c.initConst.equal(other.initConst) &&
		c.softInitConst.equal(other.softInitConst) &&
		c.knownZeroInit == other.knownZeroInit
}

func (c containerFact) hardProjection() containerFact {
	return containerFact{
		allElemsHard:  c.allElemsHard,
		knownLen:      c.knownLen,
		initConst:     c.initConst.clone(),
		knownZeroInit: c.knownZeroInit,
	}
}

func (c *containerFact) promoteIfComplete() {
	if c.knownLen <= 0 || c.knownLen > 64 {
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
		c.knownZeroInit = false
	} else if allSoft && !c.allElemsHard {
		c.allElemsSoft = true
		c.knownZeroInit = false
	}
}

// meetContainerFacts implements [R-COPY]'s exact Phase-1 container join
// equations (associative, commutative, idempotent, monotone).
func meetContainerFacts(a, b containerFact) containerFact {
	outHard := a.allElemsHard && b.allElemsHard
	aAll := a.allElemsHard || a.allElemsSoft
	bAll := b.allElemsHard || b.allElemsSoft
	outAll := aAll && bAll
	outSoft := outAll && !outHard

	knownLen := -1
	if a.knownLen >= 0 && a.knownLen == b.knownLen {
		knownLen = a.knownLen
	}

	var outInit bitSet
	switch {
	case a.allElemsHard && b.allElemsHard:
		outInit = a.initConst.clone()
		outInit.intersect(b.initConst)
	case a.allElemsHard:
		outInit = b.initConst.clone()
	case b.allElemsHard:
		outInit = a.initConst.clone()
	default:
		outInit = a.initConst.clone()
		outInit.intersect(b.initConst)
	}

	var outSoftInit bitSet
	switch {
	case aAll && bAll:
		outSoftInit = a.softInitConst.clone()
		outSoftInit.intersect(b.softInitConst)
	case aAll:
		outSoftInit = b.softInitConst.clone()
	case bAll:
		outSoftInit = a.softInitConst.clone()
	default:
		outSoftInit = a.softInitConst.clone()
		outSoftInit.intersect(b.softInitConst)
	}
	outSoftInit.union(outInit)

	zeroInit := (a.knownZeroInit || b.knownZeroInit) && !outHard && !outSoft
	return containerFact{
		allElemsHard:  outHard,
		allElemsSoft:  outSoft,
		knownLen:      knownLen,
		initConst:     outInit,
		softInitConst: outSoftInit,
		knownZeroInit: zeroInit,
	}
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
	keys := make(map[pathID]struct{}, len(*dst)+len(frozen))
	for k := range *dst {
		keys[k] = struct{}{}
	}
	for k := range frozen {
		keys[k] = struct{}{}
	}
	for k := range keys {
		fFact, hasFrozen := frozen[k]
		if !hasFrozen {
			fFact = containerFact{knownLen: -1}
		}
		sFact, hasSoft := (*dst)[k]
		if !hasSoft {
			sFact = containerFact{knownLen: -1}
		}
		merged := fFact.clone()
		// Preserve Phase-1b soft proofs while demoting any hard fact absent from frozen1a.
		if !merged.allElemsHard && (sFact.allElemsHard || sFact.allElemsSoft) {
			merged.allElemsSoft = true
		}
		merged.softInitConst = sFact.softInitConst.clone()
		merged.softInitConst.union(sFact.initConst)
		merged.softInitConst.union(merged.initConst)
		if !merged.isEmpty() {
			if out == nil {
				out = make(containerStateMap)
			}
			out[k] = merged
		}
	}
	*dst = out
}

func meetContainerMaps(a, b containerStateMap) containerStateMap {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	var out containerStateMap
	defaultFact := containerFact{knownLen: -1}
	seen := make(map[pathID]struct{}, len(a)+len(b))
	for k := range a {
		seen[k] = struct{}{}
	}
	for k := range b {
		seen[k] = struct{}{}
	}
	for k := range seen {
		vA, okA := a[k]
		if !okA {
			vA = defaultFact
		}
		vB, okB := b[k]
		if !okB {
			vB = defaultFact
		}
		m := meetContainerFacts(vA, vB)
		if !m.isEmpty() {
			if out == nil {
				out = make(containerStateMap)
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

// containerMeta holds the frozen Phase-0 syntactic prescan structures per
// [R-ADDR] and [R-COND] computed once over the enclosing function and all
// nested FuncLits before Phase 1a starts.
type containerMeta struct {
	addrTakenFields   map[*types.Var]bool
	elemAddrTakenRoot map[types.Object]bool
	elementAliased    map[types.Object]bool
	escapedContainers map[types.Object]bool
	nonFreshLocal     map[types.Object]bool
	phase0FreshLocal  map[types.Object]bool
	// Directed syntactic backing-derivation edges src -> dst (ancestor -> descendant).
	backingEdges map[pathID][]pathID
	// Precomputed reachability: backingAncestors[dst][src] == true iff src reaches dst.
	backingAncestors map[pathID]bitSet
}

func (f *funcFlow) buildContainerMeta(body *ast.BlockStmt) {
	m := &containerMeta{
		addrTakenFields:   make(map[*types.Var]bool),
		elemAddrTakenRoot: make(map[types.Object]bool),
		elementAliased:    make(map[types.Object]bool),
		escapedContainers: make(map[types.Object]bool),
		nonFreshLocal:     make(map[types.Object]bool),
		phase0FreshLocal:  make(map[types.Object]bool),
		backingEdges:      make(map[pathID][]pathID),
		backingAncestors:  make(map[pathID]bitSet),
	}
	f.cMeta = m
	if body == nil || f.info == nil {
		return
	}

	addBackingEdge := func(srcExpr, dstExpr ast.Expr) {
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
		if p, st := decomposePath(f.info, expr); st == pathOK && containerFamily(p.typ) != 0 {
			m.escapedContainers[p.root] = true
		}
	}

	markAssignRHS := func(lhs, rhs ast.Expr) {
		if lhs == nil || rhs == nil {
			return
		}
		lhsP, lhsOK := decomposePath(f.info, lhs)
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
			if !isSelf(x.X) {
				addBackingEdge(x.X, lhs)
				markEscapedExpr(x.X)
				if bp, st := decomposePath(f.info, x.X); st == pathOK {
					if _, isArr := isArrayType(bp.typ); isArr {
						m.elementAliased[bp.root] = true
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
					addBackingEdge(x.Args[0], lhs)
					markEscapedExpr(x.Args[0])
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
				if containerFamily(tv.Type) != 0 {
					addBackingEdge(x.Args[0], lhs)
					markEscapedExpr(x.Args[0])
					if lhsOK == pathOK && lhsP.isBare() {
						m.nonFreshLocal[lhsP.root] = true
					}
					return
				}
			}
			if lhsOK == pathOK && lhsP.isBare() && containerFamily(lhsP.typ) != 0 {
				m.nonFreshLocal[lhsP.root] = true
			}
		case *ast.CompositeLit:
			// Fresh local creation.
		default:
			if isNilExpr(f.info, r) {
				return
			}
			addBackingEdge(r, lhs)
			markEscapedExpr(r)
			if lhsOK == pathOK && lhsP.isBare() && containerFamily(lhsP.typ) != 0 {
				m.nonFreshLocal[lhsP.root] = true
			}
		}
	}

	// Track containers and syntactic backing-derivation edges across the whole
	// function including nested FuncLits (frozen Phase-0 prescan).
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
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
		case *ast.SelectorExpr:
			if p, st := decomposePath(f.info, x); st == pathOK && isContainerType(p.typ) && p.depth <= maxTrackedPathDepth {
				f.containers.intern(p)
			}
			// Implicit pointer-receiver method call on value field (c.mu.Lock())
			// marks only that field as address-taken, NOT c itself.
			if sel := f.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
				if fn, ok := sel.Obj().(*types.Func); ok {
					if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && isPointerType(sig.Recv().Type()) {
						if !isPointerType(sel.Recv()) {
							if p, st := decomposePath(f.info, x.X); st == pathOK {
								if fld := p.lastField(); fld != nil {
									m.addrTakenFields[fld] = true
								} else if p.isSliceOrArrayIndex() {
									m.elemAddrTakenRoot[p.root] = true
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
							if _, isArr := isArrayType(p.typ); isArr {
								m.elementAliased[p.root] = true
							}
						}
					case p.lastField() != nil:
						m.addrTakenFields[p.lastField()] = true
					case p.isSliceOrArrayIndex():
						m.elemAddrTakenRoot[p.root] = true
					}
				}
			}
		case *ast.AssignStmt:
			if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
				for i := range x.Lhs {
					markAssignRHS(x.Lhs[i], x.Rhs[i])
				}
			} else if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Rhs) == 1 {
				for _, l := range x.Lhs {
					if id := baseIdentOf(l); id != nil && id.Name != "_" {
						if v, ok := f.info.ObjectOf(id).(*types.Var); ok && isContainerType(v.Type()) {
							m.nonFreshLocal[v] = true
						}
					}
				}
			}
		case *ast.RangeStmt:
			if x.Value != nil && !isBlankIdent(x.Value) && x.X != nil {
				if vp, stV := decomposePath(f.info, x.Value); stV == pathOK && containerFamily(vp.typ) != 0 {
					if _, isArr := isArrayType(vp.typ); !isArr {
						if xp, stX := decomposePath(f.info, x.X); stX == pathOK {
							dstID := f.containers.intern(vp)
							if vp.isBare() {
								m.nonFreshLocal[vp.root] = true
							}
							// Record outer -> row edges for tracked indexed container paths of xp.
							for idx, cp := range f.containers.paths {
								if cp.hasStrictPrefix(xp) && containerFamily(cp.typ) == containerFamily(vp.typ) {
									srcID := pathID(idx)
									if srcID != dstID && !slices.Contains(m.backingEdges[srcID], dstID) {
										m.backingEdges[srcID] = append(m.backingEdges[srcID], dstID)
									}
								}
							}
						}
					}
				}
			}
		case *ast.ValueSpec:
			if len(x.Names) == len(x.Values) {
				for i, name := range x.Names {
					markAssignRHS(name, x.Values[i])
				}
			} else if len(x.Values) == 1 {
				for _, name := range x.Names {
					if name != nil && name.Name != "_" {
						if v, ok := f.info.ObjectOf(name).(*types.Var); ok && isContainerType(v.Type()) {
							m.nonFreshLocal[v] = true
						}
					}
				}
			}
		case *ast.ReturnStmt:
			for _, r := range x.Results {
				markEscapedExpr(r)
			}
		case *ast.SendStmt:
			markEscapedExpr(x.Value)
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					markEscapedExpr(kv.Value)
				} else {
					markEscapedExpr(elt)
				}
			}
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
				return false
			}
			// Builtins len, cap, clear, delete, copy, and self-append do NOT escape containers.
			if isBuiltinCall(f.info, x, "len") || isBuiltinCall(f.info, x, "cap") ||
				isBuiltinCall(f.info, x, "clear") || isBuiltinCall(f.info, x, "delete") ||
				isBuiltinCall(f.info, x, "copy") || isBuiltinCall(f.info, x, "append") {
				return true
			}
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
				if _, isArr := isArrayType(tv.Type); isArr {
					return true
				}
			}
			for _, arg := range x.Args {
				markEscapedExpr(arg)
			}
		}
		return true
	})

	// Compute phase0FreshLocal for every interned bare local container.
	for _, p := range f.containers.paths {
		if !p.isBare() || p.root == nil {
			continue
		}
		if isPackageGlobalVar(p.root) || f.funcSigDefs[p.root] || !f.localDefs[p.root] {
			continue
		}
		if f.addrTakenSet[p.root] || f.closureWrittenSet[p.root] || m.elementAliased[p.root] {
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

	// Compute transitive ancestor reachability on backingEdges (src -> dst).
	// Also connect shallow-copied struct container fields (a.Items -> b.Items)
	// and range-value header copies discovered after container interning.
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
				for i := range x.Lhs {
					dstP, stD := decomposePath(f.info, x.Lhs[i])
					rhsExpr := unwrapParen(x.Rhs[i])
					if star, isStar := rhsExpr.(*ast.StarExpr); isStar {
						rhsExpr = star.X
					}
					srcP, stS := decomposePath(f.info, rhsExpr)
					if stD != pathOK || stS != pathOK || dstP.equal(srcP) {
						continue
					}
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
						}
					}
				}
			}
		case *ast.RangeStmt:
			if x.Value != nil && !isBlankIdent(x.Value) && x.X != nil {
				if vp, stV := decomposePath(f.info, x.Value); stV == pathOK && containerFamily(vp.typ) != 0 {
					if _, isArr := isArrayType(vp.typ); !isArr {
						if xp, stX := decomposePath(f.info, x.X); stX == pathOK {
							dstID := f.containers.intern(vp)
							for srcIdx := range len(f.containers.paths) {
								cp := f.containers.paths[srcIdx]
								if cp.hasStrictPrefix(xp) && containerFamily(cp.typ) == containerFamily(vp.typ) {
									srcID := pathID(srcIdx)
									if srcID != dstID && !slices.Contains(m.backingEdges[srcID], dstID) {
										m.backingEdges[srcID] = append(m.backingEdges[srcID], dstID)
									}
								}
							}
						}
					}
				}
			}
		}
		return true
	})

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

// mayEqualContainerPath reports whether two distinct indexed/keyed container
// paths (e.g. grid[i] and grid[0]) may refer to the same inner container while
// excluding distinct compile-time constants on the exact same outer container
// (e.g. grid[0] and grid[1]).
func mayEqualContainerPath(pa, pb canonPath) bool {
	if pa.root == nil || pb.root == nil || pa.root != pb.root || len(pa.segs) == 0 || len(pa.segs) != len(pb.segs) {
		return false
	}
	hasIdx := false
	for i := range pa.segs {
		sa, sb := pa.segs[i], pb.segs[i]
		if sa.kind == pathSegField || sb.kind == pathSegField {
			if !sa.equal(sb) {
				return false
			}
			continue
		}
		hasIdx = true
		if sa.kind == pathSegConstIdx && sb.kind == pathSegConstIdx && sa.indexKey != sb.indexKey {
			return false
		}
	}
	return hasIdx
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
	if f.cMeta.backingAncestors[a].has(b) || f.cMeta.backingAncestors[b].has(a) {
		return true
	}
	if f.cMeta.backingAncestors[a].intersects(f.cMeta.backingAncestors[b]) {
		return true
	}
	if mayEqualContainerPath(pa, pb) {
		return true
	}
	// Also check ancestors of a against b and ancestors of b against a for mayEqualContainerPath.
	matched := false
	f.cMeta.backingAncestors[a].forEach(func(ancA pathID) {
		if matched {
			return
		}
		if mayEqualContainerPath(f.containers.pathOf(ancA), pb) {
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
		if mayEqualContainerPath(pa, f.containers.pathOf(ancB)) {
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
	return !f.cMeta.elemAddrTakenRoot[p.root]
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
	if f.isFuncLit && !f.localDefs[p.root] && !f.funcSigDefs[p.root] && f.enclosingMutatedObjs[p.root] {
		return false
	}
	return true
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

// seedContainerZeroInits initializes container states for zero-valued local
// declarations (`var xs []*T`, `var m map[K]V`, `var arr [N]*T`, `var u User`).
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
	// Zero-value slice or map -> Empty-init (allElemsHard = true).
	if isSliceType(v.Type()) {
		if cid, ok := f.containers.lookup(p); ok {
			out.setContainerFact(cid, containerFact{allElemsHard: true, knownLen: 0})
		}
		return
	}
	if isMapType(v.Type()) {
		if cid, ok := f.containers.lookup(p); ok {
			out.setContainerFact(cid, containerFact{allElemsHard: true, knownLen: -1})
		}
		return
	}
	// Zero-value array [N]*T -> knownLen = N, knownZeroInit = true (if N > 0).
	if n, ok := isArrayType(v.Type()); ok {
		if cid, okC := f.containers.lookup(p); okC {
			if n == 0 {
				out.setContainerFact(cid, containerFact{allElemsHard: true, knownLen: 0})
			} else {
				out.setContainerFact(cid, containerFact{knownLen: int(n), knownZeroInit: true})
			}
		}
		if n > 0 && isPtrOrMapType(containerElemType(v.Type())) {
			f.paths.pathsInContainer(p).forEach(func(pid pathID) {
				ep := f.paths.pathOf(pid)
				if len(ep.segs) == 1 {
					out.knownNil.set(pid)
				}
			})
		}
		return
	}
	// Zero-value struct (`var u User`): every direct pointer/map field starts knownNil.
	if _, isStruct := v.Type().Underlying().(*types.Struct); isStruct {
		f.paths.strictSubPaths(p).forEach(func(pid pathID) {
			sp := f.paths.pathOf(pid)
			if !sp.hasPointerOrMapHop() && (sp.isPtr || sp.isMap) {
				out.knownNil.set(pid)
			}
		})
	}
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
func (f *funcFlow) applyCompositeLitStructInit(dstPath canonPath, lit *ast.CompositeLit, preAssign flowState, lhsKilled, allEffects map[types.Object]bool, out *flowState, ec *evalCtx) {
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
			// Omitted pointer/map struct field -> knownNil; omitted nested
			// value struct -> direct pointer/map fields knownNil.
			if isPtrOrMapType(fld.Type()) {
				if pid, okP := f.paths.lookupPath(fieldPath); okP {
					out.knownNil.set(pid)
				}
			} else if _, isNested := fld.Type().Underlying().(*types.Struct); isNested {
				f.paths.strictSubPaths(fieldPath).forEach(func(pid pathID) {
					sp := f.paths.pathOf(pid)
					if !sp.hasPointerOrMapHop() && (sp.isPtr || sp.isMap) {
						out.knownNil.set(pid)
					}
				})
			}
			continue
		}
		if isPtrOrMapType(fld.Type()) {
			if pid, okP := f.paths.lookupPath(fieldPath); okP {
				f.applyPointerAssignCore(pid, valExpr, preAssign, lhsKilled, allEffects, out, ec, true)
			}
		}
		// Recurse into nested struct literals (&Inner{...} / Inner{...}) or container literals.
		f.applyRHSCompositeAndContainerInit(fieldPath, valExpr, preAssign, lhsKilled, allEffects, out, ec)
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
				f.applyContainerLitInit(dstPath, cl, preAssign, out, hardOnly)
				return
			}
			f.applyCompositeLitStructInit(dstPath, cl, preAssign, lhsKilled, allEffects, out, ec)
			return
		}
		// Pointer-to-array `p := &arr`.
		if srcP, st := decomposePath(f.info, u.X); st == pathOK {
			if arrLen, isArr := isArrayType(srcP.typ); isArr {
				if dstCID, okD := f.containers.lookup(dstPath); okD {
					var fact containerFact
					if srcCID, okS := f.containers.lookup(srcP); okS {
						fact = f.getContainerFact(preAssign, srcCID).clone()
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
			f.applyContainerLitInit(dstPath, cl, preAssign, out, hardOnly)
			return
		}
		f.applyCompositeLitStructInit(dstPath, cl, preAssign, lhsKilled, allEffects, out, ec)
		return
	}

	// Container-specific RHS transfers.
	dstCID, hasDstCID := f.containers.lookup(dstPath)
	if !hasDstCID {
		return
	}
	if isNilExpr(f.info, r) {
		out.setContainerFact(dstCID, containerFact{allElemsHard: true, knownLen: 0})
		return
	}
	switch x := r.(type) {
	case *ast.CallExpr:
		if isBuiltinCall(f.info, x, "make") {
			f.applyMakeContainerInit(dstPath, dstCID, x, out)
			return
		}
		if isBuiltinCall(f.info, x, "new") && len(x.Args) == 1 {
			if arrLen, isArr := isArrayPtrType(f.info.TypeOf(x)); isArr {
				if arrLen == 0 {
					out.setContainerFact(dstCID, containerFact{allElemsHard: true, knownLen: 0})
				} else {
					out.setContainerFact(dstCID, containerFact{knownLen: int(arrLen), knownZeroInit: true})
				}
			}
			return
		}
		if isBuiltinCall(f.info, x, "append") && len(x.Args) >= 1 {
			f.applyAppendContainerInit(dstPath, dstCID, x, preAssign, out, ec)
			return
		}
		// Type conversions: [N]*T(s), (*[N]*T)(s), MySlice(s), MyMap(m).
		if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
			f.applyContainerConvInit(dstCID, tv.Type, x.Args[0], preAssign, out, hardOnly)
			return
		}
		// Opaque call returning container: reset to entry baseline.
		out.setContainerFact(dstCID, f.defaultContainerFactForType(dstPath.typ))
		return

	case *ast.SliceExpr:
		f.applyResliceContainerInit(dstCID, x, preAssign, out, hardOnly)
		return

	default:
		if srcP, st := decomposePath(f.info, r); st == pathOK {
			if srcCID, okS := f.containers.lookup(srcP); okS {
				out.setContainerFact(dstCID, f.getContainerFact(preAssign, srcCID).clone())
				return
			}
		}
		out.setContainerFact(dstCID, f.defaultContainerFactForType(dstPath.typ))
	}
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

func (f *funcFlow) applyMakeContainerInit(dstPath canonPath, dstCID pathID, call *ast.CallExpr, out *flowState) {
	if isMapType(dstPath.typ) {
		out.setContainerFact(dstCID, containerFact{allElemsHard: true, knownLen: -1})
		return
	}
	if !isSliceType(dstPath.typ) || len(call.Args) < 2 {
		return
	}
	if val, ok := intConstVal(f.info, call.Args[1]); ok {
		if n, exact := constant.Int64Val(val); exact && n >= 0 {
			if n == 0 {
				out.setContainerFact(dstCID, containerFact{allElemsHard: true, knownLen: 0})
				return
			}
			out.setContainerFact(dstCID, containerFact{knownLen: int(n), knownZeroInit: true})
			f.paths.pathsInContainer(dstPath).forEach(func(pid pathID) {
				ep := f.paths.pathOf(pid)
				if len(ep.segs) == len(dstPath.segs)+1 && (ep.isPtr || ep.isMap) {
					out.knownNil.set(pid)
				}
			})
			return
		}
	}
	out.setContainerFact(dstCID, containerFact{knownLen: -1, knownZeroInit: true})
}

func (f *funcFlow) applyContainerLitInit(dstPath canonPath, cl *ast.CompositeLit, preAssign flowState, out *flowState, hardOnly bool) {
	dstCID, hasCID := f.containers.lookup(dstPath)
	if isMapType(f.info.TypeOf(cl)) {
		allHard := true
		allSoft := true
		for _, elt := range cl.Elts {
			kv, ok := elt.(*ast.KeyValueExpr)
			if !ok {
				continue
			}
			g1a := f.isGuaranteedNonNilRHS(kv.Value, preAssign, true)
			g1b := g1a || (!hardOnly && f.isGuaranteedNonNilRHS(kv.Value, preAssign, false))
			if !g1a {
				allHard = false
			}
			if !g1b {
				allSoft = false
			}
			if seg, srcK, canonK, okK := resolveStableIndex(f.info, kv.Key, true); okK && seg.kind == pathSegConstIdx {
				seg.isMapIndex = true
				elemType := containerElemType(dstPath.typ)
				if isPtrOrMapType(elemType) && dstPath.depth+1 <= maxTrackedPathDepth {
					ep := dstPath.appendSeg(seg, "["+srcK+"]", "["+canonK+"]", elemType)
					if pid, okP := f.paths.lookupPath(ep); okP {
						if g1a {
							out.setProvenNonNil(pid)
						} else if !hardOnly && g1b {
							out.setPolicyTrustedNonNil(pid)
						} else if isNilExpr(f.info, kv.Value) {
							out.knownNil.set(pid)
						}
					}
				}
			}
		}
		if hasCID {
			out.setContainerFact(dstCID, containerFact{
				allElemsHard: allHard,
				allElemsSoft: !allHard && allSoft && !hardOnly,
				knownLen:     -1,
			})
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

		g1a := f.isGuaranteedNonNilRHS(valExpr, preAssign, true)
		g1b := g1a || (!hardOnly && f.isGuaranteedNonNilRHS(valExpr, preAssign, false))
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
				if isNilExpr(f.info, valExpr) {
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
					out.setPolicyTrustedNonNil(pid)
				} else if isNilExpr(f.info, valExpr) {
					out.knownNil.set(pid)
				}
			}
		} else if isContainerType(elemType) && dstPath.depth+1 <= maxTrackedPathDepth {
			if nestedCL, okCL := unwrapParen(valExpr).(*ast.CompositeLit); okCL {
				kStr := constant.MakeInt64(int64(idx)).ExactString()
				seg := pathSeg{kind: pathSegConstIdx, indexKey: kStr}
				ep := dstPath.appendSeg(seg, "["+kStr+"]", "["+kStr+"]", elemType)
				f.applyContainerLitInit(ep, nestedCL, preAssign, out, hardOnly)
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
		hasNilOrOmitted = false
	}
	if hasCID {
		out.setContainerFact(dstCID, containerFact{
			allElemsHard:  allHard,
			allElemsSoft:  !allHard && allSoft && !hardOnly,
			knownLen:      totalLen,
			initConst:     initHard,
			softInitConst: initSoft,
			knownZeroInit: hasNilOrOmitted && !allHard && !allSoft,
		})
	}
}

func (f *funcFlow) applyContainerConvInit(dstCID pathID, dstType types.Type, arg ast.Expr, preAssign flowState, out *flowState, hardOnly bool) {
	srcP, st := decomposePath(f.info, arg)
	if st != pathOK {
		out.setContainerFact(dstCID, f.defaultContainerFactForType(dstType))
		return
	}
	srcCID, okS := f.containers.lookup(srcP)
	if !okS {
		out.setContainerFact(dstCID, f.defaultContainerFactForType(dstType))
		return
	}
	srcFact := f.getContainerFact(preAssign, srcCID)

	// Fixed-length array or array-pointer conversions: [N]*T(s) or (*[N]*T)(s).
	arrLen, isFixed := isArrayType(dstType)
	if !isFixed {
		arrLen, isFixed = isArrayPtrType(dstType)
	}
	if isFixed {
		if arrLen == 0 {
			out.setContainerFact(dstCID, containerFact{allElemsHard: true, knownLen: 0})
			return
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
			allElemsHard:  srcFact.allElemsHard,
			allElemsSoft:  !hardOnly && !srcFact.allElemsHard && srcFact.allElemsSoft,
			knownLen:      n,
			initConst:     initH,
			softInitConst: initS,
			knownZeroInit: srcFact.knownZeroInit,
		}
		fact.promoteIfComplete()
		out.setContainerFact(dstCID, fact)
		return
	}

	// Named slice/map/array-ptr conversion inherits full container fact.
	out.setContainerFact(dstCID, srcFact.clone())
}

// evalContainerExprFact computes the containerFact for any container-typed
// expression (named path, nil, composite literal, make, new, slice expression,
// append, or container type conversion) so range loops, reslices, and append
// handle anonymous/inline container expressions identically to bound locals.
func (f *funcFlow) evalContainerExprFact(expr ast.Expr, preState flowState, hardOnly bool) containerFact {
	if expr == nil || f.info == nil {
		return containerFact{knownLen: -1}
	}
	r := unwrapParen(expr)
	t := f.info.TypeOf(r)
	if isNilExpr(f.info, r) {
		if isMapType(t) {
			return containerFact{allElemsHard: true, knownLen: -1}
		}
		return containerFact{allElemsHard: true, knownLen: 0}
	}
	switch x := r.(type) {
	case *ast.CompositeLit:
		if isMapType(t) {
			allHard, allSoft := true, true
			for _, elt := range x.Elts {
				kv, ok := elt.(*ast.KeyValueExpr)
				if !ok {
					continue
				}
				g1a := f.isGuaranteedNonNilRHS(kv.Value, preState, true)
				g1b := g1a || (!hardOnly && f.isGuaranteedNonNilRHS(kv.Value, preState, false))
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
		allHard, allSoft, hasNilOrOmitted := true, true, false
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
			g1a := f.isGuaranteedNonNilRHS(valExpr, preState, true)
			g1b := g1a || (!hardOnly && f.isGuaranteedNonNilRHS(valExpr, preState, false))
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
					if isNilExpr(f.info, valExpr) {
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
		return containerFact{
			allElemsHard:  allHard,
			allElemsSoft:  !allHard && allSoft && !hardOnly,
			knownLen:      totalLen,
			initConst:     initHard,
			softInitConst: initSoft,
			knownZeroInit: hasNilOrOmitted && !allHard && !allSoft,
		}
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			if cl, okCL := unwrapParen(x.X).(*ast.CompositeLit); okCL {
				return f.evalContainerExprFact(cl, preState, hardOnly)
			}
			return f.evalContainerExprFact(x.X, preState, hardOnly)
		}
	case *ast.SliceExpr:
		return f.evalResliceContainerFact(x, preState, hardOnly)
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
						return containerFact{knownLen: int(n), knownZeroInit: true}
					}
				}
				return containerFact{knownLen: -1, knownZeroInit: true}
			}
			return containerFact{knownLen: -1}
		}
		if isBuiltinCall(f.info, x, "append") && len(x.Args) >= 1 {
			return f.evalAppendContainerFact(x, preState, hardOnly)
		}
		if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
			if isNilExpr(f.info, x.Args[0]) {
				if isMapType(tv.Type) {
					return containerFact{allElemsHard: true, knownLen: -1}
				}
				return containerFact{allElemsHard: true, knownLen: 0}
			}
			return f.evalContainerExprFact(x.Args[0], preState, hardOnly)
		}
		return f.defaultContainerFactForType(t)
	}
	if p, st := decomposePath(f.info, r); st == pathOK {
		if cid, okC := f.containers.lookup(p); okC {
			return f.getContainerFact(preState, cid).clone()
		}
		return f.defaultContainerFactForType(p.typ)
	}
	return f.defaultContainerFactForType(t)
}

func (f *funcFlow) applyResliceContainerInit(dstCID pathID, sl *ast.SliceExpr, preAssign flowState, out *flowState, hardOnly bool) {
	out.setContainerFact(dstCID, f.evalResliceContainerFact(sl, preAssign, hardOnly))
}

func (f *funcFlow) evalResliceContainerFact(sl *ast.SliceExpr, preAssign flowState, hardOnly bool) containerFact {
	srcP, st := decomposePath(f.info, sl.X)
	srcFact := f.evalContainerExprFact(sl.X, preAssign, hardOnly)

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
	hiConst, hasHi := int64(0), false
	if sl.High != nil {
		if v, ok := intConstVal(f.info, sl.High); ok {
			if c, exact := constant.Int64Val(v); exact && c >= 0 {
				hiConst, hasHi = c, true
			}
		}
	}

	// Empty reslice: s[:0], s[0:0], s[k:k].
	isEmptyReslice := (hasLo && hasHi && loConst == hiConst) ||
		(sl.Low != nil && sl.High != nil && formatExprDisplay(f.fset(), sl.Low) != "" && formatExprDisplay(f.fset(), sl.Low) == formatExprDisplay(f.fset(), sl.High))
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
	if !safe && st == pathOK && sl.High != nil {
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
			}
		}
	}
	fact := containerFact{
		allElemsHard:  srcFact.allElemsHard,
		allElemsSoft:  !hardOnly && !srcFact.allElemsHard && srcFact.allElemsSoft,
		knownLen:      newLen,
		initConst:     initH,
		softInitConst: initS,
		knownZeroInit: srcFact.knownZeroInit && !srcFact.allElemsHard && !srcFact.allElemsSoft,
	}
	fact.promoteIfComplete()
	return fact
}

func (f *funcFlow) applyAppendContainerInit(_ canonPath, dstCID pathID, call *ast.CallExpr, preAssign flowState, out *flowState, ec *evalCtx) {
	out.setContainerFact(dstCID, f.evalAppendContainerFact(call, preAssign, ec != nil && ec.hardOnly))
}

func (f *funcFlow) evalAppendContainerFact(call *ast.CallExpr, preAssign flowState, hardOnly bool) containerFact {
	baseFact := f.evalContainerExprFact(call.Args[0], preAssign, hardOnly)
	if len(call.Args) == 1 {
		return baseFact
	}

	// Variadic append(s, other...).
	if call.Ellipsis.IsValid() && len(call.Args) == 2 {
		otherFact := f.evalContainerExprFact(call.Args[1], preAssign, hardOnly)
		allHard := baseFact.allElemsHard && otherFact.allElemsHard
		allSoft := !hardOnly && !allHard && (baseFact.allElemsHard || baseFact.allElemsSoft) && (otherFact.allElemsHard || otherFact.allElemsSoft)
		newLen := -1
		if baseFact.knownLen >= 0 && otherFact.knownLen >= 0 {
			newLen = baseFact.knownLen + otherFact.knownLen
		}
		initH := baseFact.initConst.clone()
		initS := baseFact.softInitConst.clone()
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
		return containerFact{
			allElemsHard:  allHard,
			allElemsSoft:  allSoft,
			knownLen:      newLen,
			initConst:     initH,
			softInitConst: initS,
			knownZeroInit: (baseFact.knownZeroInit || otherFact.knownZeroInit) && !allHard && !allSoft,
		}
	}

	// Non-variadic append(s, e1..ek).
	allHard := baseFact.allElemsHard
	allSoft := !hardOnly && (baseFact.allElemsHard || baseFact.allElemsSoft)
	initH := baseFact.initConst.clone()
	initS := baseFact.softInitConst.clone()
	hasNil := baseFact.knownZeroInit
	for j, arg := range call.Args[1:] {
		g1a := f.isGuaranteedNonNilRHS(arg, preAssign, true)
		g1b := g1a || (!hardOnly && f.isGuaranteedNonNilRHS(arg, preAssign, false))
		if !g1a {
			allHard = false
		}
		if !g1b {
			allSoft = false
		}
		if isNilExpr(f.info, arg) {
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
	return containerFact{
		allElemsHard:  allHard,
		allElemsSoft:  !allHard && allSoft,
		knownLen:      newLen,
		initConst:     initH,
		softInitConst: initS,
		knownZeroInit: hasNil && !allHard && !allSoft,
	}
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
	g1b := g1a || (!hardOnly && f.isGuaranteedNonNilRHS(rhs, preAssign, false))
	isLitNil := isNilExpr(f.info, rhs)

	if hasCID {
		fact := f.getContainerFact(*out, cid).clone()
		if parent.isMap {
			if !g1a {
				fact.allElemsHard = false
			}
			if !g1b {
				fact.allElemsSoft = false
			} else if !hardOnly && !fact.allElemsHard && (preAssign.containers[cid].allElemsHard || preAssign.containers[cid].allElemsSoft) {
				fact.allElemsSoft = true
			}
			out.setContainerFact(cid, fact)
		} else if cIdx, isConst := writtenPath.lastConstIndex(); isConst {
			if cIdx < 64 {
				if g1a {
					fact.initConst.set(pathID(cIdx))
					fact.softInitConst.set(pathID(cIdx))
				} else {
					fact.initConst.clear(pathID(cIdx))
					fact.allElemsHard = false
					if !hardOnly && g1b {
						fact.softInitConst.set(pathID(cIdx))
					} else {
						fact.softInitConst.clear(pathID(cIdx))
						fact.allElemsSoft = false
					}
				}
			} else if !g1a {
				fact.allElemsHard = false
				if !g1b {
					fact.allElemsSoft = false
				}
			}
			if isLitNil {
				fact.knownZeroInit = true
			}
			fact.promoteIfComplete()
			out.setContainerFact(cid, fact)
		} else {
			// Non-constant index write xs[j] = rhs.
			if !g1a {
				fact.allElemsHard = false
				fact.initConst = bitSet{}
			}
			if !g1b {
				fact.allElemsSoft = false
				fact.softInitConst = bitSet{}
			}
			if isLitNil {
				fact.knownZeroInit = true
			}
			out.setContainerFact(cid, fact)
		}
	}

	// Same-container non-identical element invalidation (respecting distinct
	// compile-time constants on exact header / live undemoted aliases).
	lastSeg := writtenPath.segs[len(writtenPath.segs)-1]
	constKey := ""
	if lastSeg.kind == pathSegConstIdx {
		constKey = lastSeg.indexKey
	}
	sameContainerAffected := f.paths.pathsInContainerExcludingConstKey(parent, constKey, parent.isMap)
	if selfPID, okSelf := f.paths.lookupPath(writtenPath); okSelf {
		sameContainerAffected.clear(selfPID)
	}
	f.mayAliasInvalidatePaths(out, sameContainerAffected, rhs, ec)

	// Backing-sharing containers: derivedBacking (full invalidation, NEVER
	// exempting distinct constant indices for slices!) vs speculativeExternalAlias
	// (demotion-only).
	if !hasCID || f.cMeta == nil {
		return
	}
	for otherIdx := range len(f.containers.paths) {
		otherCID := pathID(otherIdx)
		if otherCID == cid {
			continue
		}
		otherP := f.containers.pathOf(otherCID)
		if f.derivedBacking(cid, otherCID) {
			// Update other container fact.
			of := f.getContainerFact(*out, otherCID).clone()
			if !g1a {
				of.allElemsHard = false
				of.initConst = bitSet{}
			}
			if !g1b {
				of.allElemsSoft = false
				of.softInitConst = bitSet{}
			} else if !hardOnly && !of.allElemsHard && (preAssign.containers[otherCID].allElemsHard || preAssign.containers[otherCID].allElemsSoft) {
				of.allElemsSoft = true
			}
			if isLitNil && !otherP.isMap {
				of.knownZeroInit = true
			}
			out.setContainerFact(otherCID, of)
			// Invalidate per-index/per-key paths on otherP:
			// Maps keep distinct-constant key exemption; slices NEVER exempt
			// distinct constants across non-must-equal derivedBacking aliases!
			var affected bitSet
			if otherP.isMap {
				affected = f.paths.pathsInContainerExcludingConstKey(otherP, constKey, true)
			} else {
				affected = f.paths.pathsInContainer(otherP)
			}
			f.mayAliasInvalidatePaths(out, affected, rhs, ec)
		} else if f.speculativeExternalAlias(cid, otherCID) {
			// Demotion-only on external same-type containers ([R-COND] Row 5).
			f.demoteContainer(out, otherCID, hardOnly, true)
			var affected bitSet
			if otherP.isMap {
				affected = f.paths.pathsInContainerExcludingConstKey(otherP, constKey, true)
			} else {
				affected = f.paths.pathsInContainer(otherP)
			}
			if !affected.isEmpty() {
				out.demoteEscapedProven(affected, hardOnly)
				affected.forEach(func(pid pathID) {
					out.clearKnownNilForNonTargetingCall(pid)
				})
			}
		}
	}
}

// applyBuiltinCopy handles builtin copy(dst, src) per the Authoritative
// Container State Transfer Table (Trigger (b)).
func (f *funcFlow) applyBuiltinCopy(call *ast.CallExpr, state *flowState, ec *evalCtx) {
	if call == nil || !state.reachable || !isBuiltinCall(f.info, call, "copy") || len(call.Args) != 2 {
		return
	}
	dstP, stD := decomposePath(f.info, call.Args[0])
	if stD != pathOK {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	srcFact := containerFact{knownLen: -1}
	if srcP, stS := decomposePath(f.info, call.Args[1]); stS == pathOK {
		if srcCID, okS := f.containers.lookup(srcP); okS {
			srcFact = f.getContainerFact(*state, srcCID)
		}
	}
	if dstCID, okD := f.containers.lookup(dstP); okD {
		df := f.getContainerFact(*state, dstCID).clone()
		allHard := df.allElemsHard && srcFact.allElemsHard
		allSoft := !hardOnly && !allHard && (df.allElemsHard || df.allElemsSoft) && (srcFact.allElemsHard || srcFact.allElemsSoft)
		df.allElemsHard = allHard
		df.allElemsSoft = allSoft
		if !allHard {
			df.initConst = bitSet{}
		}
		if !allSoft && !allHard {
			df.softInitConst = bitSet{}
		}
		df.knownZeroInit = srcFact.knownZeroInit && !allHard && !allSoft
		state.setContainerFact(dstCID, df)
	}
	if !srcFact.allElemsHard {
		affected := f.paths.pathsInContainer(dstP)
		if !hardOnly && srcFact.allElemsSoft {
			state.demoteEscapedProven(affected, false)
		} else {
			f.mayAliasInvalidatePaths(state, affected, nil, ec)
		}
	}
}

// applyFieldAliasingInvalidation implements [R-PATH]'s field-aliasing
// invalidation with the non-aliasing struct-value exemption.
func (f *funcFlow) applyFieldAliasingInvalidation(writtenPath canonPath, rhs ast.Expr, out *flowState, ec *evalCtx) {
	fld := writtenPath.lastField()
	if fld == nil || writtenPath.root == nil {
		return
	}
	writtenNonAliasingVal := !writtenPath.hasPointerHopBeforeLastSeg() && !f.addrTakenSet[writtenPath.root] && !isPackageGlobalVar(writtenPath.root)
	candidates := f.paths.pathsWithField(fld)
	if candidates.isEmpty() {
		return
	}
	var toInvalidate bitSet
	candidates.forEach(func(pid pathID) {
		op := f.paths.pathOf(pid)
		if op.root == nil || op.hasPrefix(writtenPath) {
			return
		}
		if op.root != writtenPath.root {
			if writtenNonAliasingVal {
				return
			}
			otherNonAliasingVal := !op.hasPointerHopBeforeLastSeg() && !f.addrTakenSet[op.root] && !isPackageGlobalVar(op.root)
			if otherNonAliasingVal {
				return
			}
		}
		// If op ends in fld, preserve nonNil when rhs is guaranteed non-nil;
		// strict subpaths (op.f.*) are always invalidated.
		if op.lastField() == fld {
			toInvalidate.set(pid)
		} else {
			// Path traverses fld as an intermediate segment or map key -> always kill.
			f.mayAliasInvalidatePaths(out, singleBit(pid), nil, ec)
		}
	})
	if !toInvalidate.isEmpty() {
		f.mayAliasInvalidatePaths(out, toInvalidate, rhs, ec)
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
// clears BOTH allElemsHard and allElemsSoft (and init/softInit), keeping
// knownLen only for static arrays/array pointers.
func (f *funcFlow) clearContainerAllElems(state *flowState, cid pathID) {
	fact, ok := state.containers[cid]
	if !ok {
		return
	}
	p := f.containers.pathOf(cid)
	fact.allElemsHard = false
	fact.allElemsSoft = false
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

// applyCallTargetingAndContainerEffects handles Row 4a (`fill(xs)`), Row 4b
// (`s.Reset()`, `load(s)`, `populate(m)`), and Row 3 (`&s.conn`, `&xs`)
// targeting effects on compound paths and containers, keeping sibling value-
// field methods like `c.mu.Lock()` strictly NonTargeting for `c.conn`.
func (f *funcFlow) applyCallTargetingAndContainerEffects(call *ast.CallExpr, state *flowState, ec *evalCtx) {
	if call == nil || !state.reachable || f.info == nil {
		return
	}
	hardOnly := ec != nil && ec.hardOnly

	// Skip errors.As (handled by its dedicated rule in cond.go/flow.go).
	if errorsAsTarget(f.info, call) != nil {
		return
	}

	applyRow4bOnPrefix := func(prefix canonPath) {
		subs := f.paths.strictSubPaths(prefix)
		if !subs.isEmpty() {
			state.demoteEscapedProven(subs, hardOnly)
			state.demoteAliases(subs, linkT)
			state.postReportNonNil.andNot(subs)
			subs.forEach(func(pid pathID) {
				state.clearKnownNilForNonTargetingCall(pid)
			})
		}
		// Paths using a sub-path of prefix as a map key / slice index (e.g. m[req.ID]
		// across req.rotate()) are invalidated because the key field may have changed.
		keyDeps := f.paths.pathsDependingOnPrefix(prefix)
		keyDeps.andNot(subs)
		if selfPID, okSelf := f.paths.lookupPath(prefix); okSelf {
			keyDeps.clear(selfPID)
		}
		if !keyDeps.isEmpty() {
			f.killPaths(state, keyDeps, ec)
		}
		for cidIdx, cp := range f.containers.paths {
			if cp.hasStrictPrefix(prefix) || (prefix.isMap && cp.equal(prefix)) {
				f.clearContainerAllElems(state, pathID(cidIdx))
			}
		}
	}

	// 1. Method call receiver targeting (`s.Reset()`, `c.mu.Lock()`).
	if sel, ok := unwrapParen(call.Fun).(*ast.SelectorExpr); ok {
		if selection := f.info.Selections[sel]; selection != nil && selection.Kind() == types.MethodVal {
			if recvP, st := decomposePath(f.info, sel.X); st == pathOK {
				// Pointer receiver on pointer base `s.Reset()` -> Row 4b on s.* ONLY
				// (value-field receiver `c.mu.Lock()` targets ONLY c.mu.*, NEVER sibling c.conn!).
				if recvP.isPtr {
					applyRow4bOnPrefix(recvP)
				} else if recvP.isMap {
					applyRow4bOnPrefix(recvP)
				} else if fn, okFn := selection.Obj().(*types.Func); okFn {
					if sig, okSig := fn.Type().(*types.Signature); okSig && sig.Recv() != nil && isPointerType(sig.Recv().Type()) {
						// Implicit address-take on value receiver (`cfg.Reset()` or `c.mu.Lock()`):
						// targets ONLY `recvP.*` (for `c.mu.Lock()`, that is `c.mu.*`, NOT `c.conn`!).
						subs := f.paths.strictSubPaths(recvP)
						if !subs.isEmpty() {
							state.demoteEscapedProven(subs, hardOnly)
							state.demoteAliases(subs, linkT)
							state.postReportNonNil.andNot(subs)
							subs.forEach(func(pid pathID) {
								state.clearKnownNilForNonTargetingCall(pid)
							})
						}
						for cidIdx, cp := range f.containers.paths {
							if cp.hasPrefix(recvP) {
								f.clearContainerAllElems(state, pathID(cidIdx))
							}
						}
					}
				}
			}
		}
	}

	// 2. Call arguments: &x.f / &xs (Row 3 kill), fill(xs) (Row 4a), populate(m) / load(s) (Row 4b).
	for _, arg := range call.Args {
		a := unwrapParen(arg)
		if u, isAddr := a.(*ast.UnaryExpr); isAddr && u.Op == token.AND {
			if tp, st := decomposePath(f.info, u.X); st == pathOK && !tp.isBare() {
				// Row 3: explicit &s.conn or &items[i] kills target & subpaths.
				f.killPathPrefix(state, tp, ec)
				for cidIdx, cp := range f.containers.paths {
					if cp.hasPrefix(tp) {
						f.clearContainerAllElems(state, pathID(cidIdx))
					}
				}
			} else if st == pathOK && tp.isBare() && isContainerType(tp.typ) {
				// Row 3: explicit &xs (e.g. json.Unmarshal(b, &xs)) kills container & elements.
				f.killPaths(state, f.paths.pathsInContainer(tp), ec)
				if cid, okC := f.containers.lookup(tp); okC {
					f.clearContainerAllElems(state, cid)
				}
			}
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
			applyRow4bOnPrefix(argP)
			if cid, okC := f.containers.lookup(argP); okC {
				for otherIdx := range len(f.containers.paths) {
					if f.derivedBacking(cid, pathID(otherIdx)) {
						f.clearContainerAllElems(state, pathID(otherIdx))
					}
				}
			}
		} else if isSliceType(argP.typ) {
			// By-value slice arg `fill(xs)` -> Row 4a: demotes allElemsHard -> allElemsSoft
			// while retaining knownLen iff isUnescapedLocalHeader(xs)!
			elems := f.paths.pathsInContainer(argP)
			if !elems.isEmpty() {
				state.demoteEscapedProven(elems, hardOnly)
				state.demoteAliases(elems, linkT)
				state.postReportNonNil.andNot(elems)
				elems.forEach(func(pid pathID) {
					state.clearKnownNilForNonTargetingCall(pid)
				})
			}
			if cid, okC := f.containers.lookup(argP); okC {
				f.demoteContainer(state, cid, hardOnly, f.isUnescapedLocalHeader(argP))
				for otherIdx := range len(f.containers.paths) {
					otherCID := pathID(otherIdx)
					if f.derivedBacking(cid, otherCID) {
						otherP := f.containers.pathOf(otherCID)
						f.demoteContainer(state, otherCID, hardOnly, f.isUnescapedLocalHeader(otherP))
					}
				}
			}
		}
	}
}

// demoteEscapedContainersOnNonTargeting applies NonTargetingOps demotion to
// all containers that do not satisfy isUnescapedLocalStorageContainer.
func (f *funcFlow) demoteEscapedContainersOnNonTargeting(state *flowState, hardOnly bool) {
	if len(state.containers) == 0 {
		return
	}
	for cid := range state.containers {
		p := f.containers.pathOf(cid)
		if f.isUnescapedLocalStorageContainer(p) {
			continue
		}
		f.demoteContainer(state, cid, hardOnly, f.isUnescapedLocalHeader(p))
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
	} else if !hardOnly && fact.allElemsSoft && !state.knownNil.has(vPID) {
		state.setPolicyTrustedNonNil(vPID)
	}
}

// revokeContainerSoftElemOnNilCheck clears optimistic container-level element
// proofs on `if xs[i] == nil` per [R-COPY] so a subsequent NonTargetingOp
// inside the `== nil` branch cannot resurrect softNonNil(xs[i]).
func (f *funcFlow) revokeContainerSoftElemOnNilCheck(p canonPath, state *flowState) {
	if !p.isSliceOrArrayIndex() || state == nil || !state.reachable {
		return
	}
	parent, ok := p.parentPath()
	if !ok {
		return
	}
	cid, okC := f.containers.lookup(parent)
	if !okC {
		return
	}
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

// applyNonFreshAppendToOtherContainers propagates non-fresh `append(src, ...)`
// writes to OTHER containers sharing backing storage (`derivedBacking` -> Row 3
// invalidation; `speculativeExternalAlias` -> Row 5 demotion-only) while
// leaving `src` itself and live undemoted header aliases untouched per [R-COND].
func (f *funcFlow) applyNonFreshAppendToOtherContainers(call *ast.CallExpr, preAssign flowState, out *flowState, ec *evalCtx) {
	if call == nil || !isBuiltinCall(f.info, call, "append") || len(call.Args) < 2 || f.cMeta == nil {
		return
	}
	arg0 := unwrapParen(call.Args[0])
	includeSelf := false
	if sl, isSlice := arg0.(*ast.SliceExpr); isSlice {
		arg0 = sl.X
		includeSelf = true
	}
	srcP, st := decomposePath(f.info, arg0)
	if st != pathOK {
		return
	}
	srcCID, hasSrc := f.containers.lookup(srcP)
	if !hasSrc {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	allG1a := true
	allG1b := true
	hasLitNil := false
	if call.Ellipsis.IsValid() && len(call.Args) == 2 {
		of := f.evalContainerExprFact(call.Args[1], preAssign, hardOnly)
		allG1a = of.allElemsHard
		allG1b = of.allElemsHard || (!hardOnly && of.allElemsSoft)
		hasLitNil = of.knownZeroInit
	} else {
		for _, arg := range call.Args[1:] {
			g1a := f.isGuaranteedNonNilRHS(arg, preAssign, true)
			g1b := g1a || (!hardOnly && f.isGuaranteedNonNilRHS(arg, preAssign, false))
			if !g1a {
				allG1a = false
			}
			if !g1b {
				allG1b = false
			}
			if isNilExpr(f.info, arg) {
				hasLitNil = true
			}
		}
	}

	var fakeGuaranteed ast.Expr
	if (hardOnly && allG1a) || (!hardOnly && allG1b) {
		// Guaranteed non-nil appended elements preserve pre-existing nonNil on derivedBacking.
		fakeGuaranteed = call.Args[1]
	}
	for otherIdx := range len(f.containers.paths) {
		otherCID := pathID(otherIdx)
		if otherCID == srcCID && !includeSelf {
			continue
		}
		otherP := f.containers.pathOf(otherCID)
		if otherCID == srcCID || f.derivedBacking(srcCID, otherCID) {
			of := f.getContainerFact(*out, otherCID).clone()
			if !allG1a {
				of.allElemsHard = false
				of.initConst = bitSet{}
			}
			if !allG1b {
				of.allElemsSoft = false
				of.softInitConst = bitSet{}
			} else if !hardOnly && !of.allElemsHard && (preAssign.containers[otherCID].allElemsHard || preAssign.containers[otherCID].allElemsSoft) {
				of.allElemsSoft = true
			}
			if hasLitNil {
				of.knownZeroInit = true
			}
			out.setContainerFact(otherCID, of)
			affected := f.paths.pathsInContainer(otherP)
			if fakeGuaranteed != nil {
				affected.forEach(func(pid pathID) {
					out.clearKnownNilOnPossibleNonNilWrite(pid)
				})
			} else {
				f.mayAliasInvalidatePaths(out, affected, nil, ec)
			}
		} else if f.speculativeExternalAlias(srcCID, otherCID) && !allG1a {
			f.demoteContainer(out, otherCID, hardOnly, true)
			affected := f.paths.pathsInContainer(otherP)
			if !affected.isEmpty() {
				out.demoteEscapedProven(affected, hardOnly)
				affected.forEach(func(pid pathID) {
					out.clearKnownNilForNonTargetingCall(pid)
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
	state.demoteOnErrorsAs(pid, hardOnly)
	p := f.paths.pathOf(pid)
	if p.root != nil {
		if subs := f.paths.strictSubPaths(p); !subs.isEmpty() {
			f.killPaths(state, subs, ec)
		}
	}
	state.removeAliases(singleBit(pid))
}
