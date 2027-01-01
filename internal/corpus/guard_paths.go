package corpus

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
)

// maxTrackedPathDepth caps interned path depth (pointer/map/index extension
// segments from a path's root binding; copying into a bare local resets path
// depth to 0 per Policy [R-PATH], distinct from default-mode exportedDepth).
const maxTrackedPathDepth = 3

type pathSegKind uint8

const (
	segField pathSegKind = iota + 1
	segIndexConst
	segIndexVar
	segIndexPath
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
		slices.Equal(s.indexFields, other.indexFields)
}

func segNonNegConstInt(seg pathSeg) (int, bool) {
	if seg.kind != segIndexConst || seg.isMapIndex || seg.indexKey == "" {
		return 0, false
	}
	v, err := strconv.Atoi(seg.indexKey)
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

type pathID int

// guardPath represents a canonicalized stable variable, field, or index path
// (depth 0..3) rooted at a *types.Var.
type guardPath struct {
	root         *types.Var
	segs         []pathSeg
	segNames     []string     // canonical segment display strings (e.g. ".User", "[i]")
	segTypes     []types.Type // result type after each segment
	typ          types.Type
	isMap        bool
	depth        int
	display      string // source-form display (e.g. "req.User")
	canonDisplay string // canonical display via Selection.Index() (e.g. "req.Base.User")
}

// segmentDepthDelta returns the depth increment for a single path segment under
// Policy [R-PATH]: value-typed field selectors add 0; pointer/map field
// selectors and EVERY index/key segment (`[i]`/`[k]`, regardless of element
// type) add 1.
func segmentDepthDelta(kind pathSegKind, segType types.Type) int {
	if kind != segField {
		return 1
	}
	if isPtrOrMapType(segType) {
		return 1
	}
	return 0
}

func (p guardPath) appendField(fld *types.Var) guardPath {
	fldType := fld.Type()
	depth := p.depth + segmentDepthDelta(segField, fldType)
	name := "." + fld.Name()
	return guardPath{
		root:         p.root,
		segs:         append(slices.Clone(p.segs), pathSeg{kind: segField, field: fld}),
		segNames:     append(slices.Clone(p.segNames), name),
		segTypes:     append(slices.Clone(p.segTypes), fldType),
		typ:          fldType,
		isMap:        isMapType(fldType),
		depth:        depth,
		display:      p.display + name,
		canonDisplay: p.canonDisplay + name,
	}
}

func (p guardPath) appendConstIndex(key string, elemType types.Type, isMapIndex bool) guardPath {
	depth := p.depth + segmentDepthDelta(segIndexConst, elemType)
	name := "[" + key + "]"
	return guardPath{
		root:         p.root,
		segs:         append(slices.Clone(p.segs), pathSeg{kind: segIndexConst, indexKey: key, isMapIndex: isMapIndex}),
		segNames:     append(slices.Clone(p.segNames), name),
		segTypes:     append(slices.Clone(p.segTypes), elemType),
		typ:          elemType,
		isMap:        isMapType(elemType),
		depth:        depth,
		display:      p.display + name,
		canonDisplay: p.canonDisplay + name,
	}
}

func (p guardPath) appendAnyIndex(elemType types.Type, isMapIndex bool) guardPath {
	depth := p.depth + segmentDepthDelta(segIndexPath, elemType)
	name := "[*]"
	return guardPath{
		root:         p.root,
		segs:         append(slices.Clone(p.segs), pathSeg{kind: segIndexPath, indexKey: "*", isMapIndex: isMapIndex}),
		segNames:     append(slices.Clone(p.segNames), name),
		segTypes:     append(slices.Clone(p.segTypes), elemType),
		typ:          elemType,
		isMap:        isMapType(elemType),
		depth:        depth,
		display:      p.display + name,
		canonDisplay: p.canonDisplay + name,
	}
}

func (p guardPath) equal(other guardPath) bool {
	return p.root == other.root && slices.EqualFunc(p.segs, other.segs, pathSeg.equal)
}

func (p guardPath) hasPrefix(prefix guardPath) bool {
	if p.root != prefix.root || len(p.segs) < len(prefix.segs) {
		return false
	}
	return slices.EqualFunc(p.segs[:len(prefix.segs)], prefix.segs, pathSeg.equal)
}

func (p guardPath) hasStrictPrefix(prefix guardPath) bool {
	return len(p.segs) > len(prefix.segs) && p.hasPrefix(prefix)
}

func (p guardPath) usesIndexVar(v *types.Var) bool {
	for _, seg := range p.segs {
		if (seg.kind == segIndexVar || seg.kind == segIndexPath) && seg.indexVar == v {
			return true
		}
	}
	return false
}

func (p guardPath) usesIndexField(fld *types.Var) bool {
	for _, seg := range p.segs {
		if seg.kind == segIndexPath && slices.Contains(seg.indexFields, fld) {
			return true
		}
	}
	return false
}

func (p guardPath) usesIndexKeyPrefix(target guardPath) bool {
	if target.root == nil {
		return false
	}
	if len(target.segs) == 0 {
		return p.usesIndexVar(target.root)
	}
	for _, seg := range p.segs {
		if seg.kind != segIndexPath || seg.indexVar != target.root || len(target.segs) > len(seg.indexFields) {
			continue
		}
		match := true
		for i, tseg := range target.segs {
			if tseg.kind != segField || tseg.field != seg.indexFields[i] {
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

func (p guardPath) isMapLookup() bool {
	return len(p.segs) > 0 && p.segs[len(p.segs)-1].isMapIndex
}

func (p guardPath) parentPath() (guardPath, bool) {
	if p.root == nil || len(p.segs) == 0 {
		return guardPath{}, false
	}
	if len(p.segs) == 1 {
		return bareVarPath(p.root), true
	}
	n := len(p.segs) - 1
	parentType := p.segTypes[n-1]
	depth := 0
	disp := p.root.Name()
	for i := range n {
		depth += segmentDepthDelta(p.segs[i].kind, p.segTypes[i])
		disp += p.segNames[i]
	}
	return guardPath{
		root:         p.root,
		segs:         slices.Clone(p.segs[:n]),
		segNames:     slices.Clone(p.segNames[:n]),
		segTypes:     slices.Clone(p.segTypes[:n]),
		typ:          parentType,
		isMap:        isMapType(parentType),
		depth:        depth,
		display:      disp,
		canonDisplay: disp,
	}, true
}

// appendSuffix rebases src's trailing segments starting at startSeg onto p,
// returning the new path and whether its depth stays within maxTrackedPathDepth.
func (p guardPath) appendSuffix(src guardPath, startSeg int) (guardPath, bool) {
	if p.root == nil || startSeg < 0 || startSeg >= len(src.segs) {
		return guardPath{}, false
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
		return guardPath{}, false
	}
	return guardPath{
		root:         p.root,
		segs:         append(slices.Clone(p.segs), tailSegs...),
		segNames:     append(slices.Clone(p.segNames), tailNames...),
		segTypes:     append(slices.Clone(p.segTypes), tailTypes...),
		typ:          src.typ,
		isMap:        src.isMap,
		depth:        depth,
		display:      disp,
		canonDisplay: canon,
	}, true
}

// prefixPaths returns all prefixes of p from depth 0 (bare root) up to p itself,
// ordered shortest to longest.
func (p guardPath) prefixPaths() []guardPath {
	if p.root == nil {
		return nil
	}
	out := make([]guardPath, 0, len(p.segs)+1)
	out = append(out, bareVarPath(p.root))
	curDisp := p.root.Name()
	depth := 0
	for i := range p.segs {
		segType := p.segTypes[i]
		curDisp += p.segNames[i]
		depth += segmentDepthDelta(p.segs[i].kind, segType)
		out = append(out, guardPath{
			root:         p.root,
			segs:         slices.Clone(p.segs[:i+1]),
			segNames:     slices.Clone(p.segNames[:i+1]),
			segTypes:     slices.Clone(p.segTypes[:i+1]),
			typ:          segType,
			isMap:        isMapType(segType),
			depth:        depth,
			display:      curDisp,
			canonDisplay: curDisp,
		})
	}
	return out
}

func (p guardPath) matchTargets() []string {
	if p.canonDisplay == "" || p.canonDisplay == p.display {
		return []string{p.display}
	}
	return []string{p.display, p.canonDisplay}
}

// strictPointerPrefixes returns all strict prefixes of p whose underlying type
// is a pointer (for example, `req` for `req.User`, or `a` and `a.B` for `a.B.C`).
func (p guardPath) strictPointerPrefixes() []guardPath {
	if len(p.segs) == 0 {
		return nil
	}
	var prefixes []guardPath
	if isPointerType(p.root.Type()) {
		prefixes = append(prefixes, bareVarPath(p.root))
	}
	curDisp := p.root.Name()
	depth := 0
	for i := 0; i < len(p.segs)-1; i++ {
		segType := p.segTypes[i]
		curDisp += p.segNames[i]
		depth += segmentDepthDelta(p.segs[i].kind, segType)
		if isPointerType(segType) {
			prefixes = append(prefixes, guardPath{
				root:         p.root,
				segs:         slices.Clone(p.segs[:i+1]),
				segNames:     slices.Clone(p.segNames[:i+1]),
				segTypes:     slices.Clone(p.segTypes[:i+1]),
				typ:          segType,
				depth:        depth,
				display:      curDisp,
				canonDisplay: curDisp,
			})
		}
	}
	return prefixes
}

func bareVarPath(v *types.Var) guardPath {
	return guardPath{
		root:         v,
		typ:          v.Type(),
		isMap:        isMapType(v.Type()),
		display:      v.Name(),
		canonDisplay: v.Name(),
	}
}

// pathTable interns canonical guardPaths to integer pathIDs so per-statement
// fact maps stay compact and comparable by *types.Var identity.
type pathTable struct {
	paths          []guardPath
	bareVars       map[*types.Var]pathID
	byRoot         map[*types.Var][]pathID
	containerPaths []pathID
}

func newPathTable() *pathTable {
	return &pathTable{
		paths:    make([]guardPath, 1), // index 0 reserved for invalid pathID
		bareVars: make(map[*types.Var]pathID),
		byRoot:   make(map[*types.Var][]pathID),
	}
}

func (pt *pathTable) bareVar(v *types.Var) pathID {
	if v == nil {
		return 0
	}
	if id, ok := pt.bareVars[v]; ok {
		return id
	}
	id := pathID(len(pt.paths))
	gp := bareVarPath(v)
	pt.paths = append(pt.paths, gp)
	pt.bareVars[v] = id
	pt.byRoot[v] = append(pt.byRoot[v], id)
	if isContainerType(gp.typ) {
		pt.containerPaths = append(pt.containerPaths, id)
	}
	return id
}

func (pt *pathTable) internSingle(gp guardPath) pathID {
	if gp.root == nil {
		return 0
	}
	if len(gp.segs) == 0 {
		return pt.bareVar(gp.root)
	}
	for _, existingID := range pt.byRoot[gp.root] {
		if pt.paths[existingID].equal(gp) {
			return existingID
		}
	}
	id := pathID(len(pt.paths))
	pt.paths = append(pt.paths, gp)
	pt.byRoot[gp.root] = append(pt.byRoot[gp.root], id)
	if isContainerType(gp.typ) {
		pt.containerPaths = append(pt.containerPaths, id)
	}
	return id
}

func (pt *pathTable) intern(gp guardPath) pathID {
	if gp.root == nil {
		return 0
	}
	if len(gp.segs) == 0 {
		return pt.bareVar(gp.root)
	}
	for _, existingID := range pt.byRoot[gp.root] {
		if pt.paths[existingID].equal(gp) {
			return existingID
		}
	}
	for i := 0; i < len(gp.segs)-1; i++ {
		if isContainerType(gp.segTypes[i]) {
			for _, pref := range gp.prefixPaths()[1:len(gp.segs)] {
				if isContainerType(pref.typ) {
					pt.internSingle(pref)
				}
			}
			break
		}
	}
	return pt.internSingle(gp)
}

func (pt *pathTable) get(id pathID) guardPath {
	if int(id) <= 0 || int(id) >= len(pt.paths) {
		return guardPath{}
	}
	return pt.paths[id]
}

// resolveGuardPath parses expr into a canonical pointer or map guardPath up to
// depth maxTrackedPathDepth (3).
func resolveGuardPath(info *types.Info, expr ast.Expr) (guardPath, pathStatus) {
	expr = unwrapParens(expr)
	if expr == nil {
		return guardPath{}, pathNotPtrOrMap
	}
	if tv, ok := info.Types[expr]; ok && tv.IsType() {
		return guardPath{}, pathNotPtrOrMap
	}
	t := info.TypeOf(expr)
	if !isPtrOrMapType(t) {
		return guardPath{}, pathNotPtrOrMap
	}
	gp, status := decomposePath(info, expr)
	if status != pathOK {
		return guardPath{}, status
	}
	if gp.depth > maxTrackedPathDepth {
		return guardPath{}, pathTooDeep
	}
	gp.typ = t
	gp.isMap = isMapType(t)
	return gp, pathOK
}

// decomposePath decomposes any stable root/field/index expression (including
// value-struct or slice/map intermediate roots) without enforcing a depth cap.
func decomposePath(info *types.Info, expr ast.Expr) (guardPath, pathStatus) {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok || v.Type() == nil {
			return guardPath{}, pathNonStable
		}
		return bareVarPath(v), pathOK

	case *ast.SelectorExpr:
		if xID, ok := unwrapParens(e.X).(*ast.Ident); ok {
			if _, isPkg := info.Uses[xID].(*types.PkgName); isPkg {
				v, ok := info.ObjectOf(e.Sel).(*types.Var)
				if !ok || v.Type() == nil {
					return guardPath{}, pathNonStable
				}
				disp := xID.Name + "." + e.Sel.Name
				return guardPath{
					root:         v,
					typ:          v.Type(),
					isMap:        isMapType(v.Type()),
					display:      disp,
					canonDisplay: disp,
				}, pathOK
			}
		}
		sel, ok := info.Selections[e]
		if !ok || sel.Kind() != types.FieldVal {
			return guardPath{}, pathNonStable
		}
		base, status := decomposePath(info, e.X)
		if status != pathOK {
			return guardPath{}, status
		}
		cur := base
		curType := sel.Recv()
		for _, idx := range sel.Index() {
			if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
				curType = ptr.Elem()
			}
			st, ok := curType.Underlying().(*types.Struct)
			if !ok || idx < 0 || idx >= st.NumFields() {
				return guardPath{}, pathNonStable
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
			return guardPath{}, status
		}
		elemType := info.TypeOf(e)
		if tup, isTuple := elemType.(*types.Tuple); isTuple && tup.Len() == 2 {
			elemType = tup.At(0).Type()
		}
		if elemType == nil {
			return guardPath{}, pathNonStable
		}
		seg, srcIdx, canonIdx, ok := resolveStableIndex(info, e.Index)
		if !ok {
			return guardPath{}, pathNonStable
		}
		seg.isMapIndex = isMapType(base.typ)
		depth := base.depth + segmentDepthDelta(seg.kind, elemType)
		return guardPath{
			root:         base.root,
			segs:         append(slices.Clone(base.segs), seg),
			segNames:     append(slices.Clone(base.segNames), "["+canonIdx+"]"),
			segTypes:     append(slices.Clone(base.segTypes), elemType),
			typ:          elemType,
			isMap:        isMapType(elemType),
			depth:        depth,
			display:      base.display + "[" + srcIdx + "]",
			canonDisplay: base.canonDisplay + "[" + canonIdx + "]",
		}, pathOK

	default:
		return guardPath{}, pathNonStable
	}
}

func resolveStableIndex(info *types.Info, idxExpr ast.Expr) (seg pathSeg, srcIdx, canonIdx string, ok bool) {
	idxExpr = unwrapParens(idxExpr)
	if tv, hasTV := info.Types[idxExpr]; hasTV && tv.Value != nil {
		key := formatConstantKey(tv.Value)
		src := key
		if id, isID := idxExpr.(*ast.Ident); isID {
			src = id.Name
		}
		return pathSeg{kind: segIndexConst, indexKey: key}, src, key, true
	}
	if id, isID := idxExpr.(*ast.Ident); isID {
		if v, isVar := info.ObjectOf(id).(*types.Var); isVar {
			if isPackageScopeVar(v) {
				return pathSeg{}, "", "", false
			}
			return pathSeg{kind: segIndexVar, indexVar: v}, id.Name, id.Name, true
		}
	}
	if sel, isSel := idxExpr.(*ast.SelectorExpr); isSel {
		if root, fields, src, canon, chainOK := resolveSelectorKeyChain(info, sel); chainOK {
			return pathSeg{
				kind:        segIndexPath,
				indexVar:    root,
				indexFields: fields,
			}, src, canon, true
		}
	}
	return pathSeg{}, "", "", false
}

func resolveSelectorKeyChain(
	info *types.Info,
	expr ast.Expr,
) (root *types.Var, fields []*types.Var, srcDisp, canonDisp string, ok bool) {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		v, isVar := info.ObjectOf(e).(*types.Var)
		if !isVar || v.Type() == nil || isPackageScopeVar(v) {
			return nil, nil, "", "", false
		}
		return v, nil, e.Name, e.Name, true

	case *ast.SelectorExpr:
		sel, hasSel := info.Selections[e]
		if !hasSel || sel.Kind() != types.FieldVal {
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

func formatConstantKey(v constant.Value) string {
	return v.ExactString()
}

type derefEvent struct {
	path      guardPath
	panicking bool // false for direct pointer-receiver method calls (policy check, no non-nil propagation)
}

// selectorDerefs returns all pointer paths dereferenced or policy-checked by
// sel, walking Selection.Index() to distinguish intermediate pointer hops from
// direct pointer-receiver vs value-receiver methods.
func selectorDerefs(info *types.Info, sel *ast.SelectorExpr, isCalled bool) []derefEvent {
	return selectorDerefsWithNilSafe(info, sel, isCalled, nil)
}

func selectorDerefsWithNilSafe(
	info *types.Info,
	sel *ast.SelectorExpr,
	isCalled bool,
	nilSafeMethods map[*types.Func]bool,
) []derefEvent {
	selection, ok := info.Selections[sel]
	if !ok {
		return nil
	}
	base, status := decomposePath(info, sel.X)
	if status != pathOK {
		return nil
	}

	indices := selection.Index()
	curPath := base
	curType := selection.Recv()
	var events []derefEvent

	switch selection.Kind() {
	case types.FieldVal:
		for _, idx := range indices {
			if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
				if curPath.depth <= maxTrackedPathDepth {
					events = append(events, derefEvent{path: curPath, panicking: true})
				}
				curType = ptr.Elem()
			}
			st, ok := curType.Underlying().(*types.Struct)
			if !ok || idx < 0 || idx >= st.NumFields() {
				return events
			}
			fld := st.Field(idx)
			curPath = curPath.appendField(fld)
			curType = fld.Type()
		}

	case types.MethodVal:
		for _, idx := range indices[:len(indices)-1] {
			if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
				if curPath.depth <= maxTrackedPathDepth {
					events = append(events, derefEvent{path: curPath, panicking: true})
				}
				curType = ptr.Elem()
			}
			st, ok := curType.Underlying().(*types.Struct)
			if !ok || idx < 0 || idx >= st.NumFields() {
				return events
			}
			fld := st.Field(idx)
			curPath = curPath.appendField(fld)
			curType = fld.Type()
		}
		if !isPointerType(curType) || curPath.depth > maxTrackedPathDepth {
			return events
		}
		fn, ok := selection.Obj().(*types.Func)
		if !ok {
			return events
		}
		sig, ok := fn.Type().(*types.Signature)
		if !ok || sig.Recv() == nil {
			return events
		}
		if isPointerType(sig.Recv().Type()) {
			// Direct pointer-receiver method calls are policy-checked at the
			// call site without panicking/propagating non-nil, except when the
			// callee is a same-package method proven nil-safe on its receiver;
			// method values (`f := s.Handle`) neither panic nor trigger diagnostics.
			if isCalled && (len(indices) != 1 || !nilSafeMethods[fn.Origin()]) {
				events = append(events, derefEvent{path: curPath, panicking: false})
			}
		} else {
			// Value-receiver method calls and method values on a pointer
			// dereference the pointer immediately and panic on nil.
			events = append(events, derefEvent{path: curPath, panicking: true})
		}
	}

	return events
}

// isPointerReceiverMethodValueOnPath reports whether sel is a non-called
// direct pointer-receiver method value on target (so it is a non-panicking use).
func isPointerReceiverMethodValueOnPath(info *types.Info, sel *ast.SelectorExpr, target guardPath) bool {
	return matchesDirectPtrReceiverMethodOnPath(info, sel, target, nil)
}

// isNilSafeMethodCallOnPath reports whether sel is a direct pointer-receiver
// call on target to a same-package method proven nil-safe on its receiver.
func isNilSafeMethodCallOnPath(
	info *types.Info,
	sel *ast.SelectorExpr,
	target guardPath,
	nilSafeMethods map[*types.Func]bool,
) bool {
	if len(nilSafeMethods) == 0 {
		return false
	}
	return matchesDirectPtrReceiverMethodOnPath(info, sel, target, nilSafeMethods)
}

func matchesDirectPtrReceiverMethodOnPath(
	info *types.Info,
	sel *ast.SelectorExpr,
	target guardPath,
	nilSafeMethods map[*types.Func]bool,
) bool {
	selection, ok := info.Selections[sel]
	if !ok || selection.Kind() != types.MethodVal {
		return false
	}
	fn, ok := selection.Obj().(*types.Func)
	if !ok {
		return false
	}
	if nilSafeMethods != nil && (len(selection.Index()) != 1 || !nilSafeMethods[fn.Origin()]) {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil || !isPointerType(sig.Recv().Type()) {
		return false
	}
	base, status := decomposePath(info, sel.X)
	if status != pathOK {
		return false
	}
	curPath := base
	curType := selection.Recv()
	indices := selection.Index()
	for _, idx := range indices[:len(indices)-1] {
		if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
			curType = ptr.Elem()
		}
		st, ok := curType.Underlying().(*types.Struct)
		if !ok || idx < 0 || idx >= st.NumFields() {
			return false
		}
		fld := st.Field(idx)
		curPath = curPath.appendField(fld)
		curType = fld.Type()
	}
	return curPath.equal(target)
}

func exprMatchesPath(info *types.Info, expr ast.Expr, target guardPath) bool {
	gp, status := resolveGuardPath(info, expr)
	return status == pathOK && gp.equal(target)
}

func isPointerType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

func isMapType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Map)
	return ok
}

func isPtrOrMapType(t types.Type) bool {
	return isPointerType(t) || isMapType(t)
}

func isPackageScopeVar(v *types.Var) bool {
	return v != nil && v.Pkg() != nil && v.Parent() == v.Pkg().Scope()
}

// guardUseLoc records the source location of an unprotected post-guard
// dereference or nil-map write for baseline-diagnostic, recall-matching,
// and nolint filtering.
type guardUseLoc struct {
	pos            token.Pos
	line           int
	col            int
	altCol         int      // optional alternate column on the same line (e.g., RangeStmt X vs `for`)
	matchTargets   []string // canonical/display names and live aliases valid at this use
	prefixTargets  []string // outer pointer prefix names (and their live aliases) valid at this use
	panicking      bool
	unconditional  bool
	masked         bool
	maskedBy       string
	invalidated    bool
	suppressed     bool
	funcSuppressed bool
	viaBackEdge    bool
}

type noLintLineKey struct {
	file string
	line int
}

type noLintLineRange struct {
	start int
	end   int
}

type noLintLineStart struct {
	minPos token.Pos
	maxEnd int
}

// fileNoLintTracker mirrors internal/analyzer's strict standalone
// `//nolint:nilguard` rules and golangci-lint plugin-mode nolint rules
// (inline, bare `//nolint`, `//nolint:all`, permissive comma lists, and
// standalone AST node ranges) for a single AST file.
type fileNoLintTracker struct {
	tf                  *token.File
	inlineLines         map[noLintLineKey]bool
	standaloneLines     map[noLintLineKey]bool
	standaloneGroupEnds map[noLintLineKey]bool
	pluginInlineLines   map[noLintLineKey]bool
	pluginRanges        map[string][]noLintLineRange
}

func buildFileNoLintTracker(tf *token.File, f *ast.File) *fileNoLintTracker {
	if tf == nil || f == nil {
		return nil
	}
	hasDirective := false
	for _, cg := range f.Comments {
		if commentGroupHasAnyNoLint(cg) {
			hasDirective = true
			break
		}
	}
	if !hasDirective {
		return nil
	}

	codeLines, nodeEnds := collectNoLintFileLineInfo(tf, f)
	tracker := &fileNoLintTracker{
		tf:                  tf,
		inlineLines:         make(map[noLintLineKey]bool),
		standaloneLines:     make(map[noLintLineKey]bool),
		standaloneGroupEnds: make(map[noLintLineKey]bool),
		pluginInlineLines:   make(map[noLintLineKey]bool),
		pluginRanges:        make(map[string][]noLintLineRange),
	}

	for _, cg := range f.Comments {
		if cg == nil || len(cg.List) == 0 {
			continue
		}
		recordNoLintCommentGroup(tf, cg, codeLines, nodeEnds, tracker)
	}
	return tracker
}

func collectNoLintFileLineInfo(tf *token.File, f *ast.File) (codeLines map[noLintLineKey]bool, nodeEnds map[noLintLineKey]int) {
	codeLines = make(map[noLintLineKey]bool)
	starts := make(map[noLintLineKey]noLintLineStart)

	recordToken := func(p token.Pos) noLintLineKey {
		if !p.IsValid() {
			return noLintLineKey{}
		}
		posn := tf.Position(p)
		if posn.Line <= 0 {
			return noLintLineKey{}
		}
		key := noLintLineKey{file: posn.Filename, line: posn.Line}
		codeLines[key] = true
		info := starts[key]
		if info.minPos == 0 || p < info.minPos {
			info.minPos = p
			info.maxEnd = 0
			starts[key] = info
		}
		return key
	}

	ast.Inspect(f, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch n.(type) {
		case *ast.Comment, *ast.CommentGroup:
			return false
		}
		pos := n.Pos()
		startKey := recordToken(pos)
		var endKey noLintLineKey
		if end := n.End(); end.IsValid() && end > pos {
			endKey = recordToken(end - 1)
		}
		if _, isLabeled := n.(*ast.LabeledStmt); isLabeled {
			return true
		}
		if startKey.line > 0 && endKey.file == startKey.file && endKey.line >= startKey.line {
			info := starts[startKey]
			if pos == info.minPos && endKey.line > info.maxEnd {
				info.maxEnd = endKey.line
				starts[startKey] = info
			}
		}
		return true
	})

	nodeEnds = make(map[noLintLineKey]int, len(starts))
	for k, info := range starts {
		if info.maxEnd > 0 {
			nodeEnds[k] = info.maxEnd
		}
	}
	return codeLines, nodeEnds
}

func recordNoLintCommentGroup(
	tf *token.File,
	cg *ast.CommentGroup,
	codeLines map[noLintLineKey]bool,
	nodeEnds map[noLintLineKey]int,
	tracker *fileNoLintTracker,
) {
	trailingStrictStandalone := false
	trailingPluginStandalone := false
	var lastKey noLintLineKey

	for _, c := range cg.List {
		if c == nil {
			continue
		}
		startPosn := tf.Position(c.Slash)
		if startPosn.Line <= 0 {
			continue
		}
		startKey := noLintLineKey{file: startPosn.Filename, line: startPosn.Line}
		endKey := startKey
		if end := c.End(); end.IsValid() && end > c.Pos() {
			if endPosn := tf.Position(end - 1); endPosn.Line > 0 {
				endKey = noLintLineKey{file: endPosn.Filename, line: endPosn.Line}
			}
		}
		if lastKey.line > 0 && (lastKey.file != startKey.file || startKey.line < lastKey.line || startKey.line > lastKey.line+1) {
			trailingStrictStandalone = false
			trailingPluginStandalone = false
		}
		lastKey = endKey
		standalone := !codeLines[startKey] && !codeLines[endKey]
		if !standalone {
			trailingStrictStandalone = false
			trailingPluginStandalone = false
		}
		if isPluginNoLintNilguardComment(c.Text) {
			tracker.pluginInlineLines[startKey] = true
			if standalone {
				trailingPluginStandalone = true
			}
		}
		if isNoLintNilguardComment(c.Text) {
			tracker.inlineLines[startKey] = true
			if standalone {
				tracker.standaloneLines[startKey] = true
				trailingStrictStandalone = true
			}
		}
	}

	if lastKey.line <= 0 {
		return
	}
	if trailingStrictStandalone {
		tracker.standaloneGroupEnds[lastKey] = true
	}
	if trailingPluginStandalone {
		targetKey := noLintLineKey{file: lastKey.file, line: lastKey.line + 1}
		if endLine, ok := nodeEnds[targetKey]; ok {
			tracker.pluginRanges[targetKey.file] = append(tracker.pluginRanges[targetKey.file], noLintLineRange{
				start: targetKey.line,
				end:   endLine,
			})
		}
	}
}

func isPluginNoLintNilguardComment(text string) bool {
	s := strings.TrimRight(text, "\r\n")
	if !strings.HasPrefix(s, "//") {
		return false
	}
	s = strings.TrimLeft(s, "/ ")
	if !strings.HasPrefix(s, "nolint") {
		return false
	}
	if s == "nolint" || strings.HasPrefix(s, "nolint ") || strings.HasPrefix(s, "nolint:all") {
		return true
	}
	rest, ok := strings.CutPrefix(s, "nolint:")
	if !ok {
		return false
	}
	if idx := strings.Index(rest, "//"); idx >= 0 {
		rest = rest[:idx]
	}
	for item := range strings.SplitSeq(rest, ",") {
		name := strings.TrimSpace(item)
		if strings.EqualFold(name, "nilguard") || strings.EqualFold(name, "all") {
			return true
		}
	}
	return false
}

func commentGroupHasAnyNoLint(cg *ast.CommentGroup) bool {
	if cg == nil {
		return false
	}
	for _, c := range cg.List {
		if c != nil && (isNoLintNilguardComment(c.Text) || isPluginNoLintNilguardComment(c.Text)) {
			return true
		}
	}
	return false
}

func commentGroupHasStrictNoLint(cg *ast.CommentGroup) bool {
	if cg == nil {
		return false
	}
	for _, c := range cg.List {
		if c != nil && isNoLintNilguardComment(c.Text) {
			return true
		}
	}
	return false
}

func (t *fileNoLintTracker) hasLine(pos token.Pos) bool {
	if t == nil || !pos.IsValid() {
		return false
	}
	posn := t.tf.Position(pos)
	if posn.Line <= 0 {
		return false
	}
	key := noLintLineKey{file: posn.Filename, line: posn.Line}
	prevKey := noLintLineKey{file: posn.Filename, line: posn.Line - 1}
	return t.inlineLines[key] || t.standaloneLines[prevKey]
}

func (t *fileNoLintTracker) hasPluginLine(pos token.Pos) bool {
	if t == nil || !pos.IsValid() {
		return false
	}
	posn := t.tf.Position(pos)
	if posn.Line <= 0 {
		return false
	}
	key := noLintLineKey{file: posn.Filename, line: posn.Line}
	if t.pluginInlineLines[key] {
		return true
	}
	for _, r := range t.pluginRanges[key.file] {
		if key.line >= r.start && key.line <= r.end {
			return true
		}
	}
	return false
}

func (t *fileNoLintTracker) hasFunc(n ast.Node) bool {
	if t == nil || n == nil {
		return false
	}
	switch fn := n.(type) {
	case *ast.FuncDecl:
		if commentGroupHasStrictNoLint(fn.Doc) {
			return true
		}
		posn := t.tf.Position(fn.Pos())
		return posn.Line > 0 && t.inlineLines[noLintLineKey{file: posn.Filename, line: posn.Line}]
	case *ast.FuncLit:
		posn := t.tf.Position(fn.Pos())
		if posn.Line <= 0 {
			return false
		}
		key := noLintLineKey{file: posn.Filename, line: posn.Line}
		prevKey := noLintLineKey{file: posn.Filename, line: posn.Line - 1}
		return t.inlineLines[key] || t.standaloneLines[prevKey] || t.standaloneGroupEnds[prevKey]
	default:
		return false
	}
}
