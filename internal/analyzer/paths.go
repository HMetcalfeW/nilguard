package analyzer

import (
	"bytes"
	"go/ast"
	"go/constant"
	"go/printer"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
)

// maxTrackedPathDepth caps interned compound paths per [R-PATH].
// Value-typed field selectors add 0; pointer/map fields and every index/key
// segment add +1 regardless of element type.
const maxTrackedPathDepth = 3

type pathSegKind uint8

const (
	pathSegField pathSegKind = iota + 1
	pathSegConstIdx
	pathSegVarIdx
	pathSegSelKey
)

type pathSeg struct {
	kind        pathSegKind
	field       *types.Var
	indexVar    *types.Var
	indexFields []*types.Var
	indexKey    string
	isMapIndex  bool
}

func (s pathSeg) equal(other pathSeg) bool {
	return s.kind == other.kind &&
		s.field == other.field &&
		s.indexVar == other.indexVar &&
		s.indexKey == other.indexKey &&
		s.isMapIndex == other.isMapIndex &&
		slices.Equal(s.indexFields, other.indexFields)
}

func (s pathSeg) nonNegConstInt() (int, bool) {
	if s.kind != pathSegConstIdx || s.isMapIndex || s.indexKey == "" {
		return 0, false
	}
	v, err := strconv.Atoi(s.indexKey)
	if err != nil || v < 0 {
		return 0, false
	}
	return v, true
}

type pathStatus uint8

const (
	pathOK pathStatus = iota
	pathTooDeep
	pathNonStable
	pathNotPtrOrMap
)

// canonPath represents a canonicalized stable variable, field, or index/key
// path rooted at a *types.Var (with promoted embedded fields expanded via
// Selection.Index()).
type canonPath struct {
	root         *types.Var
	segs         []pathSeg
	segNames     []string
	segTypes     []types.Type
	typ          types.Type
	isMap        bool
	isPtr        bool
	depth        int
	display      string
	canonDisplay string
}

func bareVarPath(v *types.Var) canonPath {
	if v == nil {
		return canonPath{}
	}
	t := v.Type()
	return canonPath{
		root:         v,
		typ:          t,
		isMap:        isMapType(t),
		isPtr:        isPointerType(t),
		display:      v.Name(),
		canonDisplay: v.Name(),
	}
}

func bareVarPathWithDisplay(v *types.Var, display string) canonPath {
	p := bareVarPath(v)
	if display != "" {
		p.display = display
		p.canonDisplay = display
	}
	return p
}

// segmentDepthDelta implements [R-PATH]'s unified segment-counting rule:
// value-typed field selectors add 0; pointer/map fields and every index/key
// segment ([i]/[k] regardless of element type) add +1.
func segmentDepthDelta(kind pathSegKind, segType types.Type) int {
	if kind != pathSegField {
		return 1
	}
	if isPtrOrMapType(segType) {
		return 1
	}
	return 0
}

func (p canonPath) isBare() bool { return p.root != nil && len(p.segs) == 0 }

func (p canonPath) equal(other canonPath) bool {
	return p.root == other.root && slices.EqualFunc(p.segs, other.segs, pathSeg.equal)
}

func (p canonPath) hasPrefix(prefix canonPath) bool {
	if p.root != prefix.root || p.root == nil || len(p.segs) < len(prefix.segs) {
		return false
	}
	return slices.EqualFunc(p.segs[:len(prefix.segs)], prefix.segs, pathSeg.equal)
}

func (p canonPath) hasStrictPrefix(prefix canonPath) bool {
	return len(p.segs) > len(prefix.segs) && p.hasPrefix(prefix)
}

func (p canonPath) appendField(fld *types.Var) canonPath {
	fldType := fld.Type()
	depth := p.depth + segmentDepthDelta(pathSegField, fldType)
	name := "." + fld.Name()
	return canonPath{
		root:         p.root,
		segs:         append(slices.Clone(p.segs), pathSeg{kind: pathSegField, field: fld}),
		segNames:     append(slices.Clone(p.segNames), name),
		segTypes:     append(slices.Clone(p.segTypes), fldType),
		typ:          fldType,
		isMap:        isMapType(fldType),
		isPtr:        isPointerType(fldType),
		depth:        depth,
		display:      p.display + name,
		canonDisplay: p.canonDisplay + name,
	}
}

func (p canonPath) appendSeg(seg pathSeg, srcName, canonName string, elemType types.Type) canonPath {
	depth := p.depth + segmentDepthDelta(seg.kind, elemType)
	return canonPath{
		root:         p.root,
		segs:         append(slices.Clone(p.segs), seg),
		segNames:     append(slices.Clone(p.segNames), canonName),
		segTypes:     append(slices.Clone(p.segTypes), elemType),
		typ:          elemType,
		isMap:        isMapType(elemType),
		isPtr:        isPointerType(elemType),
		depth:        depth,
		display:      p.display + srcName,
		canonDisplay: p.canonDisplay + canonName,
	}
}

func (p canonPath) parentPath() (canonPath, bool) {
	if p.root == nil || len(p.segs) == 0 {
		return canonPath{}, false
	}
	return p.prefixAt(len(p.segs) - 1), true
}

// prefixAt returns the n-segment prefix of p (0 <= n <= len(p.segs)).
func (p canonPath) prefixAt(n int) canonPath {
	if p.root == nil || n <= 0 {
		return bareVarPath(p.root)
	}
	if n >= len(p.segs) {
		return p
	}
	parentType := p.segTypes[n-1]
	depth := 0
	disp := p.root.Name()
	for i := range n {
		depth += segmentDepthDelta(p.segs[i].kind, p.segTypes[i])
		disp += p.segNames[i]
	}
	return canonPath{
		root:         p.root,
		segs:         slices.Clone(p.segs[:n]),
		segNames:     slices.Clone(p.segNames[:n]),
		segTypes:     slices.Clone(p.segTypes[:n]),
		typ:          parentType,
		isMap:        isMapType(parentType),
		isPtr:        isPointerType(parentType),
		depth:        depth,
		display:      disp,
		canonDisplay: disp,
	}
}

// appendSuffix rebases src's trailing segments starting at startSeg onto p,
// returning the resulting path and whether its depth stays within
// maxTrackedPathDepth.
func (p canonPath) appendSuffix(src canonPath, startSeg int) (canonPath, bool) {
	if p.root == nil || startSeg < 0 || startSeg >= len(src.segs) {
		return canonPath{}, false
	}
	tailSegs := src.segs[startSeg:]
	tailNames := src.segNames[startSeg:]
	tailTypes := src.segTypes[startSeg:]
	depth := p.depth
	disp := p.display
	canon := p.canonDisplay
	for i := range tailSegs {
		depth += segmentDepthDelta(tailSegs[i].kind, tailTypes[i])
		disp += tailNames[i]
		canon += tailNames[i]
	}
	if depth > maxTrackedPathDepth {
		return canonPath{}, false
	}
	return canonPath{
		root:         p.root,
		segs:         append(slices.Clone(p.segs), tailSegs...),
		segNames:     append(slices.Clone(p.segNames), tailNames...),
		segTypes:     append(slices.Clone(p.segTypes), tailTypes...),
		typ:          src.typ,
		isMap:        src.isMap,
		isPtr:        src.isPtr,
		depth:        depth,
		display:      disp,
		canonDisplay: canon,
	}, true
}

// strictTrackedPrefixes returns all strict prefixes of p whose type is a
// concrete pointer or map, ordered outermost to innermost.
func (p canonPath) strictTrackedPrefixes() []canonPath {
	if p.root == nil || len(p.segs) == 0 {
		return nil
	}
	var out []canonPath
	if isPtrOrMapType(p.root.Type()) {
		out = append(out, bareVarPath(p.root))
	}
	curDisp := p.root.Name()
	depth := 0
	for i := range len(p.segs) - 1 {
		segType := p.segTypes[i]
		curDisp += p.segNames[i]
		depth += segmentDepthDelta(p.segs[i].kind, segType)
		if isPtrOrMapType(segType) {
			out = append(out, canonPath{
				root:         p.root,
				segs:         slices.Clone(p.segs[:i+1]),
				segNames:     slices.Clone(p.segNames[:i+1]),
				segTypes:     slices.Clone(p.segTypes[:i+1]),
				typ:          segType,
				isMap:        isMapType(segType),
				isPtr:        isPointerType(segType),
				depth:        depth,
				display:      curDisp,
				canonDisplay: curDisp,
			})
		}
	}
	return out
}

func (p canonPath) isMapLookup() bool {
	return len(p.segs) > 0 && p.segs[len(p.segs)-1].isMapIndex
}

func (p canonPath) isSliceOrArrayIndex() bool {
	if len(p.segs) == 0 {
		return false
	}
	last := p.segs[len(p.segs)-1]
	return last.kind != pathSegField && !last.isMapIndex
}

func (p canonPath) lastConstIndex() (int, bool) {
	if len(p.segs) == 0 {
		return 0, false
	}
	return p.segs[len(p.segs)-1].nonNegConstInt()
}

func (p canonPath) lastConstMapKey() (string, bool) {
	if len(p.segs) == 0 {
		return "", false
	}
	last := p.segs[len(p.segs)-1]
	if !last.isMapIndex || last.kind != pathSegConstIdx {
		return "", false
	}
	return last.indexKey, true
}

func (p canonPath) lastField() *types.Var {
	if len(p.segs) == 0 {
		return nil
	}
	last := p.segs[len(p.segs)-1]
	if last.kind != pathSegField {
		return nil
	}
	return last.field
}

func (p canonPath) usesIndexVar(obj types.Object) bool {
	for _, seg := range p.segs {
		if (seg.kind == pathSegVarIdx || seg.kind == pathSegSelKey) && seg.indexVar == obj {
			return true
		}
	}
	return false
}

func (p canonPath) usesAnyObj(set map[types.Object]bool) bool {
	if len(set) == 0 || p.root == nil {
		return false
	}
	if set[p.root] {
		return true
	}
	for _, seg := range p.segs {
		if (seg.kind == pathSegVarIdx || seg.kind == pathSegSelKey) && set[seg.indexVar] {
			return true
		}
	}
	return false
}

// isValueSubpathFrom reports whether mutating p starting from segment index
// startSeg (with base type baseType) modifies the value stored at
// p.prefixAt(startSeg) directly (through value structs and inline arrays only,
// without crossing any pointer, slice, or map indirection).
func (p canonPath) isValueSubpathFrom(startSeg int, baseType types.Type) bool {
	if startSeg >= len(p.segs) {
		return true
	}
	curT := baseType
	for i := startSeg; i < len(p.segs); i++ {
		if curT != nil {
			u := types.Unalias(curT)
			if isPointerType(u) || isSliceType(u) || isMapType(u) {
				return false
			}
		}
		if i < len(p.segTypes) {
			curT = p.segTypes[i]
		} else {
			curT = nil
		}
	}
	return true
}

func (p canonPath) usesIndexKeyPrefix(target canonPath) bool {
	if target.root == nil {
		return false
	}
	if len(target.segs) == 0 {
		return p.usesIndexVar(target.root)
	}
	for _, seg := range p.segs {
		if seg.indexVar != target.root {
			continue
		}
		switch seg.kind {
		case pathSegVarIdx:
			// Mutating a value subpath of a struct/array variable key (e.g.
			// k.ID = 2 or k[0] = 2 when path uses m[k]) changes the key value.
			if target.isValueSubpathFrom(0, target.root.Type()) {
				return true
			}
		case pathSegSelKey:
			kLen := len(seg.indexFields)
			matchLen := min(len(target.segs), kLen)
			match := true
			for i := range matchLen {
				if target.segs[i].kind != pathSegField || target.segs[i].field != seg.indexFields[i] {
					match = false
					break
				}
			}
			if !match {
				continue
			}
			if len(target.segs) <= kLen {
				return true
			}
			// Mutating a value descendant of a selector key (e.g. s.Key.ID = 2
			// when path uses m[s.Key]) changes s.Key's value iff there is no
			// pointer/slice/map indirection after s.Key.
			var keyType types.Type
			if kLen > 0 && seg.indexFields[kLen-1] != nil {
				keyType = seg.indexFields[kLen-1].Type()
			}
			if target.isValueSubpathFrom(kLen, keyType) {
				return true
			}
		}
	}
	return false
}

// collectValueStructFields visits every struct field reachable by value
// (through value structs and inline arrays only, without dereferencing
// pointers, slices, or maps) from type t.
func collectValueStructFields(t types.Type, visit func(*types.Var), seen map[*types.Struct]bool) {
	if t == nil {
		return
	}
	u := types.Unalias(t).Underlying()
	switch x := u.(type) {
	case *types.Array:
		collectValueStructFields(x.Elem(), visit, seen)
	case *types.Struct:
		if seen[x] {
			return
		}
		if seen == nil {
			seen = make(map[*types.Struct]bool)
		}
		seen[x] = true
		for i := range x.NumFields() {
			fld := x.Field(i)
			visit(fld)
			collectValueStructFields(fld.Type(), visit, seen)
		}
	}
}

func typeContainsValueStructField(t types.Type, fld *types.Var, seen map[*types.Struct]bool) bool {
	if t == nil || fld == nil {
		return false
	}
	u := types.Unalias(t).Underlying()
	switch x := u.(type) {
	case *types.Array:
		return typeContainsValueStructField(x.Elem(), fld, seen)
	case *types.Struct:
		if seen[x] {
			return false
		}
		if seen == nil {
			seen = make(map[*types.Struct]bool)
		}
		seen[x] = true
		for i := range x.NumFields() {
			f := x.Field(i)
			if f == fld || typeContainsValueStructField(f.Type(), fld, seen) {
				return true
			}
		}
	}
	return false
}

// usesStrictIndexKeyPrefix reports whether p uses a selector-chain map key
// strictly beneath target (e.g. m[req.ID] when target is req).
func (p canonPath) usesStrictIndexKeyPrefix(target canonPath) bool {
	if target.root == nil {
		return false
	}
	for _, seg := range p.segs {
		if seg.kind != pathSegSelKey || seg.indexVar != target.root || len(seg.indexFields) <= len(target.segs) {
			continue
		}
		match := true
		for i, tseg := range target.segs {
			if tseg.kind != pathSegField || tseg.field != seg.indexFields[i] {
				match = false
				break
			}
		}
		if match {
			return true
		}
	}
	return false
}

// hasPointerHopBeforeSeg reports whether p dereferences any pointer (or
// crosses a map/slice index) before segment segIdx.
func (p canonPath) hasPointerHopBeforeSeg(segIdx int) bool {
	if p.root == nil || len(p.segs) == 0 || segIdx < 0 {
		return false
	}
	if segIdx > len(p.segs) {
		segIdx = len(p.segs)
	}
	if isPointerType(p.root.Type()) {
		return true
	}
	for i := range segIdx {
		if p.segs[i].kind != pathSegField || isPtrOrMapType(p.segTypes[i]) || isSliceType(p.segTypes[i]) {
			return true
		}
	}
	return false
}

// hasPointerHopBeforeLastSeg reports whether p dereferences any pointer (or
// crosses a map/slice index) before its final segment.
func (p canonPath) hasPointerHopBeforeLastSeg() bool {
	if p.root == nil || len(p.segs) == 0 {
		return false
	}
	return p.hasPointerHopBeforeSeg(len(p.segs) - 1)
}

// sameRootDisjointValuePaths reports whether two distinct paths sharing the
// same root diverge at distinct value fields (or distinct constant indices on
// the same container) with no pointer, map, or slice indirection from the
// divergence point to either path's final segment (e.g. `t.A.P` vs `t.B.P` or
// `p.A.P` vs `p.B.P` where A and B are value struct fields, while returning
// false for `t.PA.P` vs `t.PB.P` when PA/PB are pointer fields).
func sameRootDisjointValuePaths(a, b canonPath) bool {
	if a.root == nil || a.root != b.root || len(a.segs) == 0 || len(b.segs) == 0 {
		return false
	}
	k := 0
	for k < len(a.segs) && k < len(b.segs) && a.segs[k].equal(b.segs[k]) {
		k++
	}
	if k >= len(a.segs) || k >= len(b.segs) {
		return false
	}
	sa, sb := a.segs[k], b.segs[k]
	divergedDisjoint := (sa.kind == pathSegField && sb.kind == pathSegField && sa.field != sb.field) ||
		(sa.kind == pathSegConstIdx && sb.kind == pathSegConstIdx && sa.indexKey != sb.indexKey)
	if !divergedDisjoint {
		return false
	}
	hasIndirFrom := func(p canonPath, start int) bool {
		for i := start; i < len(p.segs)-1; i++ {
			if (i > start && p.segs[i].kind != pathSegField) || isPtrOrMapType(p.segTypes[i]) || isSliceType(p.segTypes[i]) {
				return true
			}
		}
		return false
	}
	return !hasIndirFrom(a, k) && !hasIndirFrom(b, k)
}

// hasPointerOrMapHop reports whether p crosses any pointer, map, or slice hop
// before reaching its value (excluding a direct value-struct field chain).
func (p canonPath) hasPointerOrMapHop() bool {
	if p.root == nil || len(p.segs) == 0 {
		return false
	}
	if isPtrOrMapType(p.root.Type()) {
		return true
	}
	for i := range len(p.segs) - 1 {
		if p.segs[i].kind != pathSegField || isPtrOrMapType(p.segTypes[i]) {
			return true
		}
	}
	return false
}

// underlyingMapType returns the concrete *types.Map underlying t, including
// map-constrained type parameters (e.g. M ~map[K]*V) whose type set consists
// solely of map types.
func underlyingMapType(t types.Type) *types.Map {
	if t == nil {
		return nil
	}
	t = types.Unalias(t)
	if tp, ok := t.(*types.TypeParam); ok {
		iface, ok := tp.Constraint().Underlying().(*types.Interface)
		if !ok {
			return nil
		}
		visited := make(map[*types.Interface]bool)
		mapType, valid := inspectConstraintMapType(iface, visited)
		if !valid {
			return nil
		}
		return mapType
	}
	m, _ := t.Underlying().(*types.Map)
	return m
}

func inspectConstraintMapType(iface *types.Interface, visited map[*types.Interface]bool) (*types.Map, bool) {
	if iface == nil || visited[iface] {
		return nil, true
	}
	visited[iface] = true
	var mapType *types.Map
	adoptMap := func(m *types.Map) bool {
		if m == nil || isFloatOrComplexType(m.Key()) {
			return false
		}
		if mapType != nil && !types.Identical(mapType, m) {
			return false
		}
		mapType = m
		return true
	}
	for i := range iface.NumEmbeddeds() {
		emb := types.Unalias(iface.EmbeddedType(i))
		switch u := emb.(type) {
		case *types.Union:
			if u.Len() == 0 {
				return nil, false
			}
			for j := range u.Len() {
				termType := types.Unalias(u.Term(j).Type())
				if subIface, isIface := termType.Underlying().(*types.Interface); isIface {
					subM, ok := inspectConstraintMapType(subIface, visited)
					if !ok || subM == nil || !adoptMap(subM) {
						return nil, false
					}
					continue
				}
				m, ok := termType.Underlying().(*types.Map)
				if !ok || !adoptMap(m) {
					return nil, false
				}
			}
		default:
			if subIface, isIface := emb.Underlying().(*types.Interface); isIface {
				subM, ok := inspectConstraintMapType(subIface, visited)
				if !ok {
					return nil, false
				}
				if subM != nil && !adoptMap(subM) {
					return nil, false
				}
			} else if m, ok := emb.Underlying().(*types.Map); ok {
				if !adoptMap(m) {
					return nil, false
				}
			} else {
				return nil, false
			}
		}
	}
	return mapType, true
}

func isMapType(t types.Type) bool {
	return underlyingMapType(t) != nil
}

func isPtrOrMapType(t types.Type) bool {
	return isPointerType(t) || isMapType(t)
}

func isSliceType(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	_, ok := t.Underlying().(*types.Slice)
	return ok
}

func isArrayType(t types.Type) (int64, bool) {
	if t == nil {
		return 0, false
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return 0, false
	}
	arr, ok := t.Underlying().(*types.Array)
	if !ok {
		return 0, false
	}
	return arr.Len(), true
}

func isArrayPtrType(t types.Type) (int64, bool) {
	if !isPointerType(t) {
		return 0, false
	}
	ptr := t.Underlying().(*types.Pointer)
	return isArrayType(ptr.Elem())
}

func isFloatOrComplexType(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsFloat|types.IsComplex) != 0
}

// isNillableType reports whether values of type t can be compared to nil
// (pointers, maps, slices, funcs, chans, interfaces).
func isNillableType(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Slice, *types.Signature, *types.Chan, *types.Interface:
		return true
	default:
		return false
	}
}

// isBuiltinNonNilConstructor reports whether call invokes a built-in value-to-
// pointer helper from Section 3's fixed table (aws.String..Time, ptr.To).
func isBuiltinNonNilConstructor(info *types.Info, call *ast.CallExpr) bool {
	fn, _ := calleeFunc(info, call)
	return IsBuiltinNonNilConstructor(fn)
}

// isGuaranteedNonNilMapExpr reports whether expr is guaranteed to evaluate to
// a non-nil map (make(map[K]V[, n]), map composite literal, or named map
// conversion wrapping one).
func isGuaranteedNonNilMapExpr(info *types.Info, expr ast.Expr) bool {
	if info == nil || expr == nil {
		return false
	}
	for {
		expr = unwrapParen(expr)
		switch e := expr.(type) {
		case *ast.CompositeLit:
			return isMapType(info.TypeOf(e))
		case *ast.CallExpr:
			if isBuiltinCall(info, e, "make") && isMapType(info.TypeOf(e)) {
				return true
			}
			if len(e.Args) == 1 {
				if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && isMapType(tv.Type) {
					expr = e.Args[0]
					continue
				}
			}
			return false
		default:
			return false
		}
	}
}

// isMapIdent reports whether id refers to a map-typed variable value
// (excluding struct fields and type names).
func isMapIdent(info *types.Info, id *ast.Ident) bool {
	if info == nil || id == nil {
		return false
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || v.IsField() {
		return false
	}
	if tv, ok := info.Types[id]; ok && !tv.IsValue() {
		return false
	}
	return isMapType(info.TypeOf(id))
}

func isPtrOrMapIdent(info *types.Info, id *ast.Ident) bool {
	return isPointerIdent(info, id) || isMapIdent(info, id)
}

// isUnevaluatedLenCapCall reports whether call is a Go-spec unevaluated
// len(x)/cap(x) call where x has array or pointer-to-array type and contains
// no function calls or channel receives.
func isUnevaluatedLenCapCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil || len(call.Args) != 1 {
		return false
	}
	if !isBuiltinCall(info, call, "len") && !isBuiltinCall(info, call, "cap") {
		return false
	}
	arg := call.Args[0]
	t := info.TypeOf(arg)
	_, isArr := isArrayType(t)
	_, isArrPtr := isArrayPtrType(t)
	if !isArr && !isArrPtr {
		return false
	}
	return !exprContainsCallOrRecv(info, arg)
}

// isNonPanickingArrayRange reports whether rs is a Go-spec unevaluated range
// over an array or pointer-to-array operand: at most one iteration variable
// (rs.Value == nil), array or pointer-to-array type, and rs.X contains no
// channel receives or non-constant function/builtin calls (i.e. len(rs.X) is
// constant). When rs.Value != nil, rs.X is evaluated (so derefs inside rs.X
// such as `q.Z` are checked), while panickingArrayPtrRangeX separately checks
// whether ranging also dereferences the resulting `*[N]T` pointer itself.
func isNonPanickingArrayRange(info *types.Info, rs *ast.RangeStmt) bool {
	if info == nil || rs == nil || rs.X == nil || rs.Value != nil {
		return false
	}
	t := info.TypeOf(rs.X)
	_, isArr := isArrayType(t)
	_, isArrPtr := isArrayPtrType(t)
	if !isArr && !isArrPtr {
		return false
	}
	return !exprContainsCallOrRecv(info, rs.X)
}

// exprContainsCallOrRecv reports whether expr contains any channel receive or
// non-constant function/builtin call (matching the Go spec condition under
// which len(x)/cap(x) on arrays or array pointers, and single-variable
// `for range x` over arrays or array pointers, evaluate x at runtime).
func exprContainsCallOrRecv(info *types.Info, expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if info != nil {
				if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
					// Type conversion T(e) is not a call; still inspect e.
					return true
				}
				if tv, ok := info.Types[x]; ok && tv.Value != nil {
					// Constant builtin call (e.g. len(p.A), cap(arr), min(1, 2),
					// or concrete unsafe.Sizeof/Alignof/Offsetof): does not force
					// evaluation of an enclosing len/cap/range. Non-constant generic
					// unsafe.Sizeof/Alignof/Offsetof has tv.Value == nil and DOES
					// force evaluation of the enclosing array expression.
					return false
				}
			}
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

// isPureBuiltinCall reports whether call is a Go builtin that cannot mutate
// any pre-existing variable, container backing storage, pointer target, or
// channel (its own arguments are still inspected by callers for nested calls).
func isPureBuiltinCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	for _, name := range []string{"new", "make", "len", "cap", "min", "max", "complex", "real", "imag"} {
		if isBuiltinCall(info, call, name) {
			return true
		}
	}
	return isBuiltinCall(info, call, "append") && len(call.Args) >= 1 && isProvablyFreshAppendBase(info, call.Args[0])
}

// exprHasSideEffectCallOrRecv reports whether expr contains any channel
// receive or potentially side-effecting call (used for composite-literal and
// append sibling side-effect guards, where pure builtins like new/make/len/cap
// do not invalidate sibling non-nil proofs unless their own arguments contain
// side effects).
func exprHasSideEffectCallOrRecv(info *types.Info, expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if info != nil {
				if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
					return true
				}
				if tv, ok := info.Types[x]; ok && tv.Value != nil {
					return false
				}
				if isUnsafeNoEvalCall(info, x) {
					return false
				}
				if isPureBuiltinCall(info, x) {
					return true
				}
			}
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

// valueAddrTakenRoot returns the root local or package variable whose own
// storage (or an inline value subfield / inline array element of it) has its
// address taken by `&expr` or an implicit pointer-receiver method call on
// `expr`. Returns nil if expr crosses any pointer, map, or slice indirection.
func valueAddrTakenRoot(info *types.Info, expr ast.Expr) *types.Var {
	if info == nil || expr == nil {
		return nil
	}
	cur := unwrapParen(expr)
	for cur != nil {
		switch x := cur.(type) {
		case *ast.Ident:
			if x.Name == "_" {
				return nil
			}
			if v, ok := info.ObjectOf(x).(*types.Var); ok && !v.IsField() {
				return v
			}
			return nil
		case *ast.SelectorExpr:
			sel := info.Selections[x]
			if sel == nil {
				if v, ok := info.ObjectOf(x.Sel).(*types.Var); ok && !v.IsField() {
					return v
				}
				return nil
			}
			if sel.Kind() != types.FieldVal || sel.Indirect() {
				return nil
			}
			if isPointerType(info.TypeOf(x.X)) {
				return nil
			}
			cur = unwrapParen(x.X)
		case *ast.IndexExpr:
			if _, isArr := isArrayType(info.TypeOf(x.X)); !isArr {
				return nil
			}
			cur = unwrapParen(x.X)
		default:
			return nil
		}
	}
	return nil
}

// sliceExprHasZeroLow reports whether sl has a provably zero low bound
// (`s[:]`, `s[:hi]`, `s[0:]`, `s[0:hi]`).
func sliceExprHasZeroLow(info *types.Info, sl *ast.SliceExpr) bool {
	if sl == nil || sl.Low == nil {
		return true
	}
	if v, ok := intConstVal(info, sl.Low); ok {
		if c, exact := constant.Int64Val(v); exact && c == 0 {
			return true
		}
	}
	return false
}

// isMutatingBuiltinCall reports whether call is a Go builtin call that can
// mutate pre-existing container backing storage (delete, clear, copy, or a
// non-fresh append with at least one appended element).
func isMutatingBuiltinCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	return (isBuiltinCall(info, call, "delete") && len(call.Args) == 2) ||
		(isBuiltinCall(info, call, "clear") && len(call.Args) == 1) ||
		(isBuiltinCall(info, call, "copy") && len(call.Args) == 2) ||
		(isBuiltinCall(info, call, "append") && len(call.Args) >= 2 && !isProvablyFreshAppendBase(info, call.Args[0]))
}

// collectNonFreshAppendCalls walks expr (skipping uninvoked FuncLits and
// unevaluated unsafe/array len/cap calls) and returns every builtin
// `append(base, ...)` call with len(Args) >= 2 whose base is not provably fresh.
func collectNonFreshAppendCalls(info *types.Info, expr ast.Expr) []*ast.CallExpr {
	if info == nil || expr == nil {
		return nil
	}
	var calls []*ast.CallExpr
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(info, x) || isUnevaluatedLenCapCall(info, x) {
				return false
			}
			if isBuiltinCall(info, x, "append") && len(x.Args) >= 2 && !isProvablyFreshAppendBase(info, x.Args[0]) {
				calls = append(calls, x)
			}
		}
		return true
	})
	return calls
}

// extractDerefContainerBaseWithOffset recognizes pointer-deref container
// expressions such as `*p`, `(*p)[:]`, `(*p)[1:]`, `S(*p)`, or `M(*p)` where
// `*p` yields a slice, map, array, or array-pointer container type. `partial`
// reports whether any reslice or slice->array-ptr conversion was peeled;
// `shifted` reports whether any peeled reslice has a non-zero or unknown low bound.
func extractDerefContainerBaseWithOffset(info *types.Info, expr ast.Expr) (star *ast.StarExpr, contType types.Type, partial, shifted, ok bool) {
	if info == nil || expr == nil {
		return nil, nil, false, false, false
	}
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
					if _, isValArr := isArrayType(tv.Type); isValArr {
						return nil, nil, false, false, false
					}
					if arrLen, isArrPtr := isArrayPtrType(tv.Type); isArrPtr {
						if arrLen <= 0 {
							return nil, nil, false, false, false
						}
						if isSliceType(info.TypeOf(x.Args[0])) {
							partial = true
						}
						cur = x.Args[0]
						continue
					}
					if isSliceType(tv.Type) || isMapType(tv.Type) {
						cur = x.Args[0]
						continue
					}
				}
			}
		}
		break
	}
	st, isStar := cur.(*ast.StarExpr)
	if !isStar {
		return nil, nil, false, false, false
	}
	ct := info.TypeOf(st)
	if !isContainerType(ct) {
		return nil, nil, false, false, false
	}
	return st, ct, partial, shifted, true
}

// extractDerefContainerBase recognizes pointer-deref container expressions such
// as `*p`, `(*p)[:]`, `S(*p)`, or `M(*p)` where `*p` yields a slice, map,
// array, or array-pointer container type.
func extractDerefContainerBase(info *types.Info, expr ast.Expr) (star *ast.StarExpr, contType types.Type, partial, ok bool) {
	st, ct, part, _, okD := extractDerefContainerBaseWithOffset(info, expr)
	return st, ct, part, okD
}

// extractDerefContainerElemWriteWithIndex recognizes an LHS element write
// through a dereferenced container pointer such as `(*ys)[0]`, `(*p)[:][0]`,
// or `M(*p)[0]`, returning the index expression and whether any peeled reslice
// shifted the starting offset.
func extractDerefContainerElemWriteWithIndex(info *types.Info, expr ast.Expr) (star *ast.StarExpr, contType types.Type, idxExpr ast.Expr, shifted, ok bool) {
	if info == nil || expr == nil {
		return nil, nil, nil, false, false
	}
	idx, isIdx := unwrapParen(expr).(*ast.IndexExpr)
	if !isIdx {
		return nil, nil, nil, false, false
	}
	st, ct, _, sh, okD := extractDerefContainerBaseWithOffset(info, idx.X)
	if !okD {
		return nil, nil, nil, false, false
	}
	return st, ct, idx.Index, sh, true
}

// extractDerefContainerElemWrite recognizes an LHS element write through a
// dereferenced container pointer such as `(*ys)[0]`, `(*p)[:][0]`, or `M(*p)[0]`.
func extractDerefContainerElemWrite(info *types.Info, expr ast.Expr) (star *ast.StarExpr, contType types.Type, partial, ok bool) {
	if info == nil || expr == nil {
		return nil, nil, false, false
	}
	idx, isIdx := unwrapParen(expr).(*ast.IndexExpr)
	if !isIdx {
		return nil, nil, false, false
	}
	return extractDerefContainerBase(info, idx.X)
}

// unwrapPtrOrMapConv strips parentheses and single-argument concrete pointer
// or map type conversions where BOTH target and operand match per [R-COPY]
// (plus unsafe.Pointer when allowUnsafe is true), never unwrapping nil.
func unwrapPtrOrMapConv(info *types.Info, expr ast.Expr, allowUnsafe bool) ast.Expr {
	for expr != nil {
		expr = unwrapParen(expr)
		call, ok := expr.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 || info == nil {
			break
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() {
			break
		}
		arg := call.Args[0]
		if isNil(info, unwrapParen(arg)) {
			break
		}
		argType := info.TypeOf(arg)
		if (isPointerType(tv.Type) && isPointerType(argType)) ||
			(isMapType(tv.Type) && isMapType(argType)) ||
			(allowUnsafe && isPointerOrUnsafePointer(tv.Type) && isPointerOrUnsafePointer(argType)) {
			expr = arg
			continue
		}
		break
	}
	return expr
}

// resolveTrackedPath resolves expr to a canonical pointer or map path with
// depth <= maxTrackedPathDepth (3).
func resolveTrackedPath(info *types.Info, expr ast.Expr) (canonPath, pathStatus) {
	return resolveTrackedPathOpts(info, expr, false)
}

// resolveNilComparePath resolves expr for nil-comparison guards, additionally
// unwrapping unsafe.Pointer(expr) conversions.
func resolveNilComparePath(info *types.Info, expr ast.Expr) (canonPath, pathStatus) {
	return resolveTrackedPathOpts(info, expr, true)
}

func resolveTrackedPathOpts(info *types.Info, expr ast.Expr, allowUnsafe bool) (canonPath, pathStatus) {
	if info == nil || expr == nil {
		return canonPath{}, pathNotPtrOrMap
	}
	orig := unwrapParen(expr)
	if tv, ok := info.Types[orig]; ok && tv.IsType() {
		return canonPath{}, pathNotPtrOrMap
	}
	unwrapped := unwrapPtrOrMapConv(info, orig, allowUnsafe)
	if unwrapped == nil {
		return canonPath{}, pathNotPtrOrMap
	}
	if tv, ok := info.Types[unwrapped]; ok && tv.IsType() {
		return canonPath{}, pathNotPtrOrMap
	}
	t := info.TypeOf(unwrapped)
	if tup, isTuple := t.(*types.Tuple); isTuple && tup.Len() == 2 {
		t = tup.At(0).Type()
	}
	if !isPtrOrMapType(t) {
		return canonPath{}, pathNotPtrOrMap
	}
	p, status := decomposePath(info, unwrapped)
	if status != pathOK {
		return canonPath{}, status
	}
	if p.depth > maxTrackedPathDepth {
		return canonPath{}, pathTooDeep
	}
	p.typ = t
	p.isMap = isMapType(t)
	p.isPtr = isPointerType(t)
	return p, pathOK
}

// decomposePath decomposes any stable variable/field/index expression
// (including intermediate value structs, slices, arrays, and maps) without
// enforcing the depth cap.
func decomposePath(info *types.Info, expr ast.Expr) (canonPath, pathStatus) {
	if info == nil || expr == nil {
		return canonPath{}, pathNonStable
	}
	expr = unwrapPtrOrMapConv(info, expr, false)
	switch e := expr.(type) {
	case *ast.Ident:
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok || v.IsField() || v.Type() == nil {
			return canonPath{}, pathNonStable
		}
		return bareVarPath(v), pathOK

	case *ast.SelectorExpr:
		if xID, ok := unwrapParen(e.X).(*ast.Ident); ok {
			if _, isPkg := info.Uses[xID].(*types.PkgName); isPkg {
				v, ok := info.ObjectOf(e.Sel).(*types.Var)
				if !ok || v.Type() == nil {
					return canonPath{}, pathNonStable
				}
				return bareVarPathWithDisplay(v, xID.Name+"."+e.Sel.Name), pathOK
			}
		}
		sel, ok := info.Selections[e]
		if !ok || sel == nil || sel.Kind() != types.FieldVal {
			return canonPath{}, pathNonStable
		}
		base, status := decomposePath(info, e.X)
		if status != pathOK {
			return canonPath{}, status
		}
		cur := base
		curType := sel.Recv()
		for _, idx := range sel.Index() {
			if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
				curType = ptr.Elem()
			}
			st, ok := curType.Underlying().(*types.Struct)
			if !ok || idx < 0 || idx >= st.NumFields() {
				return canonPath{}, pathNonStable
			}
			fld := st.Field(idx)
			cur = cur.appendField(fld)
			curType = fld.Type()
		}
		cur.display = base.display + "." + e.Sel.Name
		return cur, pathOK

	case *ast.IndexExpr:
		base, status := decomposePath(info, e.X)
		if status != pathOK {
			return canonPath{}, status
		}
		elemType := info.TypeOf(e)
		if tup, isTuple := elemType.(*types.Tuple); isTuple && tup.Len() == 2 {
			elemType = tup.At(0).Type()
		}
		if elemType == nil {
			return canonPath{}, pathNonStable
		}
		mapType := underlyingMapType(base.typ)
		isMapIdx := mapType != nil
		if isMapIdx && isFloatOrComplexType(mapType.Key()) {
			return canonPath{}, pathNonStable
		}
		seg, srcIdx, canonIdx, ok := resolveStableIndex(info, e.Index, isMapIdx)
		if !ok {
			return canonPath{}, pathNonStable
		}
		seg.isMapIndex = isMapIdx
		return base.appendSeg(seg, "["+srcIdx+"]", "["+canonIdx+"]", elemType), pathOK

	case *ast.StarExpr:
		if t := info.TypeOf(e); t != nil {
			u := types.Unalias(t)
			if _, isTP := u.(*types.TypeParam); !isTP {
				switch u.Underlying().(type) {
				case *types.Struct, *types.Array:
					return decomposePath(info, e.X)
				}
			}
		}
		return canonPath{}, pathNonStable

	default:
		return canonPath{}, pathNonStable
	}
}

func resolveStableIndex(info *types.Info, idxExpr ast.Expr, isMapIdx bool) (seg pathSeg, srcIdx, canonIdx string, ok bool) {
	idxExpr = unwrapParen(idxExpr)
	if tv, hasTV := info.Types[idxExpr]; hasTV && tv.Value != nil {
		if isMapIdx && (tv.Value.Kind() == constant.Float || tv.Value.Kind() == constant.Complex) {
			return pathSeg{}, "", "", false
		}
		key := tv.Value.ExactString()
		src := key
		if id, isID := idxExpr.(*ast.Ident); isID {
			src = id.Name
		}
		if isMapIdx && tv.Type != nil {
			key = types.TypeString(types.Default(types.Unalias(tv.Type)), nil) + ":" + key
		}
		return pathSeg{kind: pathSegConstIdx, indexKey: key, isMapIndex: isMapIdx}, src, key, true
	}
	if id, isID := idxExpr.(*ast.Ident); isID {
		if v, isVar := info.ObjectOf(id).(*types.Var); isVar && !v.IsField() {
			if isPackageGlobalVar(v) {
				return pathSeg{}, "", "", false
			}
			return pathSeg{kind: pathSegVarIdx, indexVar: v, isMapIndex: isMapIdx}, id.Name, id.Name, true
		}
	}
	if sel, isSel := idxExpr.(*ast.SelectorExpr); isSel {
		if root, fields, src, canon, chainOK := resolveSelectorKeyChain(info, sel); chainOK {
			return pathSeg{
				kind:        pathSegSelKey,
				indexVar:    root,
				indexFields: fields,
				isMapIndex:  isMapIdx,
			}, src, canon, true
		}
	}
	return pathSeg{}, "", "", false
}

func resolveSelectorKeyChain(
	info *types.Info,
	expr ast.Expr,
) (root *types.Var, fields []*types.Var, srcDisp, canonDisp string, ok bool) {
	expr = unwrapParen(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		v, isVar := info.ObjectOf(e).(*types.Var)
		if !isVar || v.IsField() || v.Type() == nil || isPackageGlobalVar(v) {
			return nil, nil, "", "", false
		}
		return v, nil, e.Name, e.Name, true

	case *ast.SelectorExpr:
		sel, hasSel := info.Selections[e]
		if !hasSel || sel == nil || sel.Kind() != types.FieldVal {
			return nil, nil, "", "", false
		}
		baseRoot, baseFields, baseSrc, baseCanon, baseOK := resolveSelectorKeyChain(info, e.X)
		if !baseOK {
			return nil, nil, "", "", false
		}
		curFields := baseFields
		curCanon := baseCanon
		curType := sel.Recv()
		for _, idx := range sel.Index() {
			if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
				curType = ptr.Elem()
			}
			st, isStruct := curType.Underlying().(*types.Struct)
			if !isStruct || idx < 0 || idx >= st.NumFields() {
				return nil, nil, "", "", false
			}
			fld := st.Field(idx)
			curFields = append(curFields, fld)
			curCanon += "." + fld.Name()
			curType = fld.Type()
		}
		return baseRoot, curFields, baseSrc + "." + e.Sel.Name, curCanon, true

	default:
		return nil, nil, "", "", false
	}
}

// exprSegmentDepth computes the [R-PATH] segment depth of expr (even when it
// contains non-stable segments like m[fn()] or items[i+1]), so depth->3
// non-stable expressions such as a.B.C.M[fn()].X (depth 4) are accurately
// recognized as untracked (> 3).
func exprSegmentDepth(info *types.Info, expr ast.Expr) int {
	if info == nil || expr == nil {
		return 0
	}
	expr = unwrapPtrOrMapConv(info, expr, false)
	switch e := expr.(type) {
	case *ast.Ident:
		return 0
	case *ast.SelectorExpr:
		if xID, ok := unwrapParen(e.X).(*ast.Ident); ok {
			if _, isPkg := info.Uses[xID].(*types.PkgName); isPkg {
				return 0
			}
		}
		sel, ok := info.Selections[e]
		if !ok || sel == nil || sel.Kind() != types.FieldVal {
			return 0
		}
		d := exprSegmentDepth(info, e.X)
		curType := sel.Recv()
		for _, idx := range sel.Index() {
			if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
				curType = ptr.Elem()
			}
			st, ok := curType.Underlying().(*types.Struct)
			if !ok || idx < 0 || idx >= st.NumFields() {
				return d
			}
			fld := st.Field(idx)
			d += segmentDepthDelta(pathSegField, fld.Type())
			curType = fld.Type()
		}
		return d
	case *ast.IndexExpr:
		return exprSegmentDepth(info, e.X) + 1
	case *ast.StarExpr:
		return exprSegmentDepth(info, e.X)
	default:
		return 0
	}
}

type selectorDerefStep struct {
	path      canonPath
	display   string
	panicking bool // false for final *T receiver of a pointer-receiver method call
}

// selectorDerefSteps walks sel's Selection.Index() and returns the ordered
// list of pointer hops dereferenced (or policy-checked when isCalled) by sel,
// starting from base. When sel.X is non-stable, returns (nil, false).
func selectorDerefSteps(info *types.Info, sel *ast.SelectorExpr, isCalled bool) ([]selectorDerefStep, bool) {
	if info == nil || sel == nil {
		return nil, false
	}
	selection, ok := info.Selections[sel]
	if !ok || selection == nil {
		return nil, false
	}
	base, status := decomposePath(info, sel.X)
	if status != pathOK {
		return nil, false
	}
	indices := selection.Index()
	curPath := base
	curType := selection.Recv()
	var steps []selectorDerefStep

	switch selection.Kind() {
	case types.FieldVal:
		for _, idx := range indices {
			if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
				if curPath.depth <= maxTrackedPathDepth {
					steps = append(steps, selectorDerefStep{
						path:      curPath,
						display:   curPath.display,
						panicking: true,
					})
				}
				curType = ptr.Elem()
			}
			st, ok := curType.Underlying().(*types.Struct)
			if !ok || idx < 0 || idx >= st.NumFields() {
				return steps, true
			}
			fld := st.Field(idx)
			curPath = curPath.appendField(fld)
			curType = fld.Type()
		}
		return steps, true

	case types.MethodVal:
		for _, idx := range indices[:len(indices)-1] {
			if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
				if curPath.depth <= maxTrackedPathDepth {
					steps = append(steps, selectorDerefStep{
						path:      curPath,
						display:   curPath.display,
						panicking: true,
					})
				}
				curType = ptr.Elem()
			}
			st, ok := curType.Underlying().(*types.Struct)
			if !ok || idx < 0 || idx >= st.NumFields() {
				return steps, true
			}
			fld := st.Field(idx)
			curPath = curPath.appendField(fld)
			curType = fld.Type()
		}
		if !isPointerType(curType) || curPath.depth > maxTrackedPathDepth {
			return steps, true
		}
		fn, ok := selection.Obj().(*types.Func)
		if !ok {
			return steps, true
		}
		sig, ok := fn.Type().(*types.Signature)
		if !ok || sig.Recv() == nil {
			return steps, true
		}
		if isPointerType(sig.Recv().Type()) {
			if isCalled {
				steps = append(steps, selectorDerefStep{
					path:      curPath,
					display:   curPath.display,
					panicking: false,
				})
			}
		} else {
			steps = append(steps, selectorDerefStep{
				path:      curPath,
				display:   curPath.display,
				panicking: true,
			})
		}
		return steps, true
	case types.MethodExpr:
		return nil, true
	}
	return nil, false
}

// isDirectPtrMethodVal reports whether sel selects a direct (non-promoted)
// pointer-receiver method value on a receiver expression.
func isDirectPtrMethodVal(info *types.Info, sel *ast.SelectorExpr) bool {
	if !isFinalPtrMethodVal(info, sel) {
		return false
	}
	selection := info.Selections[sel]
	return selection != nil && len(selection.Index()) == 1
}

// isFinalPtrMethodVal reports whether sel selects a pointer-receiver method
// value (whether direct or promoted through embedded structs).
func isFinalPtrMethodVal(info *types.Info, sel *ast.SelectorExpr) bool {
	if info == nil || sel == nil {
		return false
	}
	selection := info.Selections[sel]
	if selection == nil || selection.Kind() != types.MethodVal {
		return false
	}
	fn, ok := selection.Obj().(*types.Func)
	if !ok {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return false
	}
	return isPointerType(sig.Recv().Type())
}

// formatExprDisplay formats an arbitrary AST expression compactly for
// non-stable diagnostics and structural syntax keys.
func formatExprDisplay(fset *token.FileSet, expr ast.Expr) string {
	if expr == nil {
		return ""
	}
	expr = unwrapParen(expr)
	if fset == nil {
		fset = token.NewFileSet()
	}
	var buf bytes.Buffer
	if err := printer.Fprint(&buf, fset, expr); err != nil {
		return ""
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

// pathTable interns canonical pointer and map paths (bare variables and
// depth 1..3 compound paths) within a function to dense pathIDs (0..N-1).
type pathTable struct {
	byObj        map[types.Object]pathID
	objs         []types.Object // bare root variable objects only (never struct fields)
	paths        []canonPath    // indexed by pathID (both bare and compound)
	byRoot       map[types.Object][]pathID
	byIndexVar   map[types.Object][]pathID
	byField      map[*types.Var][]pathID
	byIndexField map[*types.Var][]pathID
	byContainer  map[types.Object][]pathID // indexed by container root for fast container lookup
}

func newPathTable() *pathTable {
	return &pathTable{
		byObj:        make(map[types.Object]pathID),
		byRoot:       make(map[types.Object][]pathID),
		byIndexVar:   make(map[types.Object][]pathID),
		byField:      make(map[*types.Var][]pathID),
		byIndexField: make(map[*types.Var][]pathID),
		byContainer:  make(map[types.Object][]pathID),
	}
}

func (t *pathTable) len() int {
	return len(t.paths)
}

// internVar interns a bare root variable object and returns its pathID.
func (t *pathTable) internVar(obj types.Object) pathID {
	if id, ok := t.byObj[obj]; ok {
		return id
	}
	id := pathID(len(t.paths))
	var gp canonPath
	if v, ok := obj.(*types.Var); ok {
		gp = bareVarPath(v)
	}
	t.paths = append(t.paths, gp)
	t.objs = append(t.objs, obj)
	t.byObj[obj] = id
	t.byRoot[obj] = append(t.byRoot[obj], id)
	return id
}

// internPath interns a canonical path (bare or compound up to depth 3) and all
// of its tracked pointer/map strict prefixes, returning its pathID.
func (t *pathTable) internPath(p canonPath) pathID {
	if p.root == nil {
		return 0
	}
	if len(p.segs) == 0 {
		return t.internVar(p.root)
	}
	if id, ok := t.lookupPath(p); ok {
		// Prefer shorter display (e.g., promoted "s.DB" over "s.Base.DB") if
		// previously interned with a longer display.
		if p.display != "" && (t.paths[id].display == "" || len(p.display) < len(t.paths[id].display)) {
			t.paths[id].display = p.display
		}
		return id
	}
	// Ensure tracked pointer/map strict prefixes are interned too so prefix
	// derefs and alias extensions can resolve them in O(1).
	for _, pref := range p.strictTrackedPrefixes() {
		if pref.depth <= maxTrackedPathDepth {
			t.internPath(pref)
		}
	}
	return t.internExactPath(p)
}

// internExactPath interns p without interning its strict prefixes (used by
// auxiliary mutation tables such as mutVars).
func (t *pathTable) internExactPath(p canonPath) pathID {
	if p.root == nil {
		return 0
	}
	if len(p.segs) == 0 {
		return t.internVar(p.root)
	}
	if id, ok := t.lookupPath(p); ok {
		if p.display != "" && (t.paths[id].display == "" || len(p.display) < len(t.paths[id].display)) {
			t.paths[id].display = p.display
		}
		return id
	}
	id := pathID(len(t.paths))
	t.paths = append(t.paths, p)
	t.byRoot[p.root] = append(t.byRoot[p.root], id)
	seenIdxVar := make(map[*types.Var]bool)
	seenField := make(map[*types.Var]bool)
	seenIdxField := make(map[*types.Var]bool)
	hasIndexSeg := false
	for _, seg := range p.segs {
		switch seg.kind {
		case pathSegField:
			if seg.field != nil && !seenField[seg.field] {
				seenField[seg.field] = true
				t.byField[seg.field] = append(t.byField[seg.field], id)
			}
		case pathSegVarIdx:
			hasIndexSeg = true
			if seg.indexVar != nil && !seenIdxVar[seg.indexVar] {
				seenIdxVar[seg.indexVar] = true
				t.byIndexVar[seg.indexVar] = append(t.byIndexVar[seg.indexVar], id)
				collectValueStructFields(seg.indexVar.Type(), func(fld *types.Var) {
					if fld != nil && !seenIdxField[fld] {
						seenIdxField[fld] = true
						t.byIndexField[fld] = append(t.byIndexField[fld], id)
					}
				}, nil)
			}
		case pathSegSelKey:
			hasIndexSeg = true
			if seg.indexVar != nil && !seenIdxVar[seg.indexVar] {
				seenIdxVar[seg.indexVar] = true
				t.byIndexVar[seg.indexVar] = append(t.byIndexVar[seg.indexVar], id)
			}
			for _, fld := range seg.indexFields {
				if fld != nil && !seenIdxField[fld] {
					seenIdxField[fld] = true
					t.byIndexField[fld] = append(t.byIndexField[fld], id)
				}
			}
			if len(seg.indexFields) > 0 {
				if lastFld := seg.indexFields[len(seg.indexFields)-1]; lastFld != nil {
					collectValueStructFields(lastFld.Type(), func(fld *types.Var) {
						if fld != nil && !seenIdxField[fld] {
							seenIdxField[fld] = true
							t.byIndexField[fld] = append(t.byIndexField[fld], id)
						}
					}, nil)
				}
			}
		case pathSegConstIdx:
			hasIndexSeg = true
		}
	}
	if hasIndexSeg {
		t.byContainer[p.root] = append(t.byContainer[p.root], id)
	}
	return id
}

// lookupVar returns the pathID for a bare root variable object if interned.
func (t *pathTable) lookupVar(obj types.Object) (pathID, bool) {
	id, ok := t.byObj[obj]
	return id, ok
}

// lookupPath returns the pathID for a canonical path if interned.
func (t *pathTable) lookupPath(p canonPath) (pathID, bool) {
	if p.root == nil {
		return 0, false
	}
	if len(p.segs) == 0 {
		return t.lookupVar(p.root)
	}
	for _, id := range t.byRoot[p.root] {
		if t.paths[id].equal(p) {
			return id, true
		}
	}
	return 0, false
}

// objOf returns the bare variable types.Object for an interned pathID, or nil
// for compound paths and out-of-range IDs.
func (t *pathTable) objOf(id pathID) types.Object {
	if int(id) >= len(t.paths) {
		return nil
	}
	p := t.paths[id]
	if len(p.segs) != 0 {
		return nil
	}
	if p.root != nil {
		return p.root
	}
	// Fallback for synthetic non-*types.Var objects interned via internVar in tests.
	for obj, oid := range t.byObj {
		if oid == id {
			return obj
		}
	}
	return nil
}

// rootOf returns the root variable object for any valid interned pathID.
func (t *pathTable) rootOf(id pathID) types.Object {
	if int(id) >= len(t.paths) {
		return nil
	}
	if t.paths[id].root != nil {
		return t.paths[id].root
	}
	return t.objOf(id)
}

func (t *pathTable) pathOf(id pathID) canonPath {
	if int(id) >= len(t.paths) {
		return canonPath{}
	}
	return t.paths[id]
}

func (t *pathTable) displayOf(id pathID) string {
	if int(id) >= len(t.paths) {
		return ""
	}
	if d := t.paths[id].display; d != "" {
		return d
	}
	if obj := t.objOf(id); obj != nil {
		return obj.Name()
	}
	return ""
}

// remapPath translates srcID from src into dst, returning (dstID, true) if
// present or interned when internMissing is true.
func (t *pathTable) remapPath(src *pathTable, srcID pathID, internMissing bool) (pathID, bool) {
	if src == nil || t == nil || int(srcID) >= len(src.paths) {
		return 0, false
	}
	p := src.paths[srcID]
	if p.root == nil {
		obj := src.objOf(srcID)
		if obj == nil {
			return 0, false
		}
		if internMissing {
			return t.internVar(obj), true
		}
		return t.lookupVar(obj)
	}
	if internMissing {
		return t.internPath(p), true
	}
	return t.lookupPath(p)
}

// pathsDependingOnVar returns all interned pathIDs rooted at obj OR using obj
// as an index/key variable or selector-key root.
func (t *pathTable) pathsDependingOnVar(obj types.Object) bitSet {
	var out bitSet
	if obj == nil {
		return out
	}
	for _, id := range t.byRoot[obj] {
		out.set(id)
	}
	for _, id := range t.byIndexVar[obj] {
		out.set(id)
	}
	return out
}

// strictSubPaths returns all interned pathIDs strictly beneath prefix.
func (t *pathTable) strictSubPaths(prefix canonPath) bitSet {
	var out bitSet
	if prefix.root == nil {
		return out
	}
	for _, id := range t.byRoot[prefix.root] {
		if t.paths[id].hasStrictPrefix(prefix) {
			out.set(id)
		}
	}
	return out
}

// pathsDependingOnPrefix returns all interned pathIDs with prefix `prefix`
// (including prefix itself if interned) OR whose selector-chain map key has
// prefix `prefix`.
func (t *pathTable) pathsDependingOnPrefix(prefix canonPath) bitSet {
	var out bitSet
	if prefix.root == nil {
		return out
	}
	for _, id := range t.byRoot[prefix.root] {
		if t.paths[id].hasPrefix(prefix) {
			out.set(id)
		}
	}
	for _, id := range t.byIndexVar[prefix.root] {
		if t.paths[id].usesIndexKeyPrefix(prefix) {
			out.set(id)
		}
	}
	return out
}

// pathsInContainer returns all interned pathIDs that index into container
// (i.e. container[...], and any subpaths of container[...]).
func (t *pathTable) pathsInContainer(container canonPath) bitSet {
	var out bitSet
	if container.root == nil {
		return out
	}
	n := len(container.segs)
	for _, id := range t.byContainer[container.root] {
		p := t.paths[id]
		if len(p.segs) > n && p.hasPrefix(container) && p.segs[n].kind != pathSegField {
			out.set(id)
		}
	}
	return out
}

// pathsInContainerExcludingConstKey returns all interned pathIDs indexing into
// container EXCEPT those whose immediate index/key segment is a distinct
// compile-time constant from constKey (for slices/arrays when isMap==false, or
// maps when isMap==true).
func (t *pathTable) pathsInContainerExcludingConstKey(container canonPath, constKey string, isMap bool) bitSet {
	var out bitSet
	if container.root == nil {
		return out
	}
	n := len(container.segs)
	for _, id := range t.byContainer[container.root] {
		p := t.paths[id]
		if len(p.segs) <= n || !p.hasPrefix(container) || p.segs[n].kind == pathSegField {
			continue
		}
		seg := p.segs[n]
		if constKey != "" && seg.kind == pathSegConstIdx && seg.isMapIndex == isMap && seg.indexKey != constKey {
			continue
		}
		out.set(id)
	}
	return out
}

func (t *pathTable) pathsWithField(fld *types.Var) bitSet {
	var out bitSet
	if fld == nil {
		return out
	}
	for _, id := range t.byField[fld] {
		out.set(id)
	}
	for _, id := range t.byIndexField[fld] {
		out.set(id)
	}
	return out
}

// nonStableEntry describes a syntactic non-stable or depth->3 pointer/map
// expression tracked for reaching identical literal-nil writes and non-stable
// coverage/check history per [R-PATH].
type nonStableEntry struct {
	display      string
	vars         map[types.Object]bool
	isMapLookup  bool
	isFieldOrIdx bool
	isCall       bool
	isTooDeep    bool
	depth        int
}

func (e nonStableEntry) sameVars(other map[types.Object]bool) bool {
	if len(e.vars) != len(other) {
		return false
	}
	for k := range e.vars {
		if !other[k] {
			return false
		}
	}
	return true
}

func (e nonStableEntry) usesAnyVar(skip map[types.Object]bool) bool {
	for v := range e.vars {
		if skip[v] {
			return true
		}
	}
	return false
}

// nonStableTable interns syntactic non-stable and depth->3 expressions within
// a function to dense pathIDs for bitSet-based tracking.
type nonStableTable struct {
	byDisplay map[string][]pathID
	entries   []nonStableEntry
	byVar     map[types.Object][]pathID
}

func newNonStableTable() *nonStableTable {
	return &nonStableTable{
		byDisplay: make(map[string][]pathID),
		byVar:     make(map[types.Object][]pathID),
	}
}

func buildNonStableEntry(info *types.Info, fset *token.FileSet, expr ast.Expr) (nonStableEntry, bool) {
	if info == nil || expr == nil {
		return nonStableEntry{}, false
	}
	expr = unwrapParen(expr)
	disp := formatExprDisplay(fset, expr)
	if disp == "" {
		return nonStableEntry{}, false
	}
	var vars map[types.Object]bool
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		if id, ok := n.(*ast.Ident); ok {
			if v, isVar := info.ObjectOf(id).(*types.Var); isVar && !v.IsField() {
				if vars == nil {
					vars = make(map[types.Object]bool)
				}
				vars[v] = true
			}
		}
		return true
	})
	isMapLookup := false
	isFieldOrIdx := false
	isCall := false
	switch e := expr.(type) {
	case *ast.IndexExpr:
		if isMapType(info.TypeOf(e.X)) {
			isMapLookup = true
		} else {
			isFieldOrIdx = true
		}
	case *ast.SelectorExpr:
		if sel := info.Selections[e]; sel != nil && sel.Kind() == types.FieldVal {
			isFieldOrIdx = true
		}
	case *ast.CallExpr:
		if isRealCall(info, e) {
			isCall = true
		}
	}
	depth := exprSegmentDepth(info, expr)
	return nonStableEntry{
		display:      disp,
		vars:         vars,
		isMapLookup:  isMapLookup,
		isFieldOrIdx: isFieldOrIdx,
		isCall:       isCall,
		isTooDeep:    depth > maxTrackedPathDepth,
		depth:        depth,
	}, true
}

func (t *nonStableTable) internEntry(e nonStableEntry) pathID {
	for _, id := range t.byDisplay[e.display] {
		if t.entries[id].sameVars(e.vars) {
			return id
		}
	}
	id := pathID(len(t.entries))
	e.vars = cloneObjBoolMap(e.vars)
	t.entries = append(t.entries, e)
	t.byDisplay[e.display] = append(t.byDisplay[e.display], id)
	for v := range e.vars {
		t.byVar[v] = append(t.byVar[v], id)
	}
	return id
}

func (t *nonStableTable) intern(info *types.Info, fset *token.FileSet, expr ast.Expr) (pathID, nonStableEntry, bool) {
	e, ok := buildNonStableEntry(info, fset, expr)
	if !ok {
		return 0, nonStableEntry{}, false
	}
	return t.internEntry(e), e, true
}

func (t *nonStableTable) lookup(info *types.Info, fset *token.FileSet, expr ast.Expr) (pathID, nonStableEntry, bool) {
	e, ok := buildNonStableEntry(info, fset, expr)
	if !ok {
		return 0, nonStableEntry{}, false
	}
	for _, id := range t.byDisplay[e.display] {
		if t.entries[id].sameVars(e.vars) {
			return id, t.entries[id], true
		}
	}
	return 0, nonStableEntry{}, false
}

func (t *nonStableTable) idsUsingVar(obj types.Object) bitSet {
	var out bitSet
	if obj == nil {
		return out
	}
	for _, id := range t.byVar[obj] {
		out.set(id)
	}
	return out
}

func remapNonStableSet(src bitSet, srcTable, dstTable *nonStableTable, skipVars map[types.Object]bool, internMissing bool) bitSet {
	var out bitSet
	if src.isEmpty() || srcTable == nil || dstTable == nil {
		return out
	}
	src.forEach(func(id pathID) {
		if int(id) >= len(srcTable.entries) {
			return
		}
		e := srcTable.entries[id]
		if e.usesAnyVar(skipVars) {
			return
		}
		if internMissing {
			out.set(dstTable.internEntry(e))
			return
		}
		for _, dstID := range dstTable.byDisplay[e.display] {
			if dstTable.entries[dstID].sameVars(e.vars) {
				out.set(dstID)
				return
			}
		}
	})
	return out
}

// nonStablePos records the actual source positions of prior non-stable nil
// checks and proven non-nil writes for an interned non-stable expression ID.
type nonStablePos struct {
	checkPos token.Pos
	writePos token.Pos
}

func remapNonStablePos(src map[pathID]nonStablePos, srcTable, dstTable *nonStableTable, skipVars map[types.Object]bool, internMissing bool) map[pathID]nonStablePos {
	if len(src) == 0 || srcTable == nil || dstTable == nil {
		return nil
	}
	var out map[pathID]nonStablePos
	setPos := func(dstID pathID, p nonStablePos) {
		p.checkPos = normalizePos(p.checkPos)
		p.writePos = normalizePos(p.writePos)
		if !p.checkPos.IsValid() && !p.writePos.IsValid() {
			return
		}
		if out == nil {
			out = make(map[pathID]nonStablePos, len(src))
		}
		cur := out[dstID]
		cur.checkPos = minValidPos(cur.checkPos, p.checkPos)
		cur.writePos = minValidPos(cur.writePos, p.writePos)
		out[dstID] = cur
	}
	for id, p := range src {
		if int(id) >= len(srcTable.entries) {
			continue
		}
		e := srcTable.entries[id]
		if e.usesAnyVar(skipVars) {
			continue
		}
		if internMissing {
			setPos(dstTable.internEntry(e), p)
			continue
		}
		for _, dstID := range dstTable.byDisplay[e.display] {
			if dstTable.entries[dstID].sameVars(e.vars) {
				setPos(dstID, p)
				break
			}
		}
	}
	return out
}
