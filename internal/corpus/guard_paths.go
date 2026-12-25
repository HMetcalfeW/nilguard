package corpus

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

const maxTrackedPathDepth = 3

type pathSegKind uint8

const (
	segField pathSegKind = iota + 1
	segIndexConst
	segIndexVar
)

type pathSeg struct {
	kind     pathSegKind
	field    *types.Var
	indexVar *types.Var
	indexKey string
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

func (p guardPath) appendField(fld *types.Var) guardPath {
	fldType := fld.Type()
	depth := p.depth
	if isPtrOrMapType(fldType) {
		depth++
	}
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

func (p guardPath) equal(other guardPath) bool {
	return p.root == other.root && slices.Equal(p.segs, other.segs)
}

func (p guardPath) hasPrefix(prefix guardPath) bool {
	if p.root != prefix.root || len(p.segs) < len(prefix.segs) {
		return false
	}
	return slices.Equal(p.segs[:len(prefix.segs)], prefix.segs)
}

func (p guardPath) hasStrictPrefix(prefix guardPath) bool {
	return len(p.segs) > len(prefix.segs) && p.hasPrefix(prefix)
}

func (p guardPath) usesIndexVar(v *types.Var) bool {
	for _, seg := range p.segs {
		if seg.kind == segIndexVar && seg.indexVar == v {
			return true
		}
	}
	return false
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
		if isPtrOrMapType(segType) {
			depth++
		}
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
	paths    []guardPath
	bareVars map[*types.Var]pathID
	byRoot   map[*types.Var][]pathID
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
	id := pathID(len(pt.paths))
	pt.paths = append(pt.paths, gp)
	pt.byRoot[gp.root] = append(pt.byRoot[gp.root], id)
	return id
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
		if elemType == nil {
			return guardPath{}, pathNonStable
		}
		seg, srcIdx, canonIdx, ok := resolveStableIndex(info, e.Index)
		if !ok {
			return guardPath{}, pathNonStable
		}
		depth := base.depth
		if isPtrOrMapType(elemType) {
			depth++
		}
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
			return pathSeg{kind: segIndexVar, indexVar: v}, id.Name, id.Name, true
		}
	}
	return pathSeg{}, "", "", false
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
			// call site without panicking/propagating non-nil; method values
			// (`f := s.Handle`) neither panic nor trigger diagnostics.
			if isCalled {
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
	selection, ok := info.Selections[sel]
	if !ok || selection.Kind() != types.MethodVal {
		return false
	}
	fn, ok := selection.Obj().(*types.Func)
	if !ok {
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
// dereference or nil-map write for baseline-diagnostic and nolint filtering.
type guardUseLoc struct {
	pos       token.Pos
	line      int
	col       int
	altCol    int // optional alternate column on the same line (e.g., RangeStmt X vs `for`)
	panicking bool
}

type noLintLineKey struct {
	file string
	line int
}

// fileNoLintTracker mirrors internal/analyzer's strict standalone
// //nolint:nilguard rules (inline, standalone line-1, FuncDecl doc/header, and
// FuncLit header) for a single AST file.
type fileNoLintTracker struct {
	tf                  *token.File
	inlineLines         map[noLintLineKey]bool
	standaloneLines     map[noLintLineKey]bool
	standaloneGroupEnds map[noLintLineKey]bool
}

func buildFileNoLintTracker(tf *token.File, f *ast.File) *fileNoLintTracker {
	if tf == nil || f == nil {
		return nil
	}
	hasDirective := false
	for _, cg := range f.Comments {
		if commentGroupHasStrictNoLint(cg) {
			hasDirective = true
			break
		}
	}
	if !hasDirective {
		return nil
	}

	codeLines := collectFileCodeLines(tf, f)
	tracker := &fileNoLintTracker{
		tf:                  tf,
		inlineLines:         make(map[noLintLineKey]bool),
		standaloneLines:     make(map[noLintLineKey]bool),
		standaloneGroupEnds: make(map[noLintLineKey]bool),
	}

	for _, cg := range f.Comments {
		if cg == nil || len(cg.List) == 0 {
			continue
		}
		recordNoLintCommentGroup(tf, cg, codeLines, tracker)
	}
	return tracker
}

func collectFileCodeLines(tf *token.File, f *ast.File) map[noLintLineKey]bool {
	codeLines := make(map[noLintLineKey]bool)
	record := func(p token.Pos) {
		if !p.IsValid() {
			return
		}
		posn := tf.Position(p)
		if posn.Line > 0 {
			codeLines[noLintLineKey{file: posn.Filename, line: posn.Line}] = true
		}
	}
	ast.Inspect(f, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch n.(type) {
		case *ast.Comment, *ast.CommentGroup:
			return false
		}
		record(n.Pos())
		if end := n.End(); end.IsValid() && end > n.Pos() {
			record(end - 1)
		}
		return true
	})
	return codeLines
}

func recordNoLintCommentGroup(
	tf *token.File,
	cg *ast.CommentGroup,
	codeLines map[noLintLineKey]bool,
	tracker *fileNoLintTracker,
) {
	trailingStandalone := false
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
			trailingStandalone = false
		}
		lastKey = endKey
		standalone := !codeLines[startKey] && !codeLines[endKey]
		if !standalone {
			trailingStandalone = false
		}
		if isNoLintNilguardComment(c.Text) {
			tracker.inlineLines[startKey] = true
			if standalone {
				tracker.standaloneLines[startKey] = true
				trailingStandalone = true
			}
		}
	}

	if lastKey.line > 0 && trailingStandalone {
		tracker.standaloneGroupEnds[lastKey] = true
	}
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

// collectPrefixTargetNames returns all display/canonical target names of strict
// pointer prefixes of p, used for baseline chain-dedup masking checks.
func (p guardPath) prefixTargetNames() []string {
	prefixes := p.strictPointerPrefixes()
	if len(prefixes) == 0 {
		return nil
	}
	var names []string
	seen := make(map[string]bool, len(prefixes)*2)
	for _, pref := range prefixes {
		for _, n := range pref.matchTargets() {
			if n != "" && !seen[n] {
				seen[n] = true
				names = append(names, n)
			}
		}
	}
	return names
}
