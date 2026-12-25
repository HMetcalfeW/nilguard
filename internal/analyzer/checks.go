package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/analysis"
)

// baseIdentOf strips away syntactic noise like parentheses and returns the
// underlying *ast.Ident if the expression is a simple identifier (possibly
// wrapped in parentheses). If the base is not an identifier, it returns nil.
func baseIdentOf(expr ast.Expr) *ast.Ident {
	for {
		switch e := expr.(type) {
		case *ast.Ident:
			return e
		case *ast.ParenExpr:
			expr = e.X
		default:
			return nil
		}
	}
}

// isPointerIdent reports whether id refers to a pointer-typed variable value
// according to info. Type names (such as `*SPtr` in `var pp *SPtr`) return false.
func isPointerIdent(info *types.Info, id *ast.Ident) bool {
	if info == nil || id == nil {
		return false
	}
	if _, ok := info.ObjectOf(id).(*types.Var); !ok {
		return false
	}
	t := info.TypeOf(id)
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

// isNil reports whether e refers to the predeclared identifier "nil" (not a
// shadowed local variable or constant) according to info.
func isNil(info *types.Info, e ast.Expr) bool {
	id := baseIdentOf(e)
	if id == nil {
		return false
	}
	_, ok := info.Uses[id].(*types.Nil)
	return ok
}

// binopPtrNil inspects e and, if it is a binary expression of the form
//
//	p <op> nil   or   nil <op> p
//
// (with optional parentheses around either operand) where <op> matches want
// and p is a pointer-typed variable identifier, returns the *ast.Ident for p.
func binopPtrNil(info *types.Info, e ast.Expr, want token.Token) *ast.Ident {
	b, ok := e.(*ast.BinaryExpr)
	if !ok || b.Op != want {
		return nil
	}

	if id := baseIdentOf(b.X); id != nil && isPointerIdent(info, id) && isNil(info, b.Y) {
		return id
	}
	if id := baseIdentOf(b.Y); id != nil && isPointerIdent(info, id) && isNil(info, b.X) {
		return id
	}

	return nil
}

// collectNilChecks extracts all pointer identifiers that are nil-checked
// within a (possibly compound) boolean expression.
func collectNilChecks(info *types.Info, e ast.Expr) (neqIdents, eqlIdents []*ast.Ident) {
	switch x := e.(type) {
	case *ast.BinaryExpr:
		if x.Op == token.LAND || x.Op == token.LOR {
			lNeq, lEql := collectNilChecks(info, x.X)
			rNeq, rEql := collectNilChecks(info, x.Y)
			return append(lNeq, rNeq...), append(lEql, rEql...)
		}
		if id := binopPtrNil(info, e, token.NEQ); id != nil {
			return []*ast.Ident{id}, nil
		}
		if id := binopPtrNil(info, e, token.EQL); id != nil {
			return nil, []*ast.Ident{id}
		}
	case *ast.ParenExpr:
		return collectNilChecks(info, x.X)
	}
	return nil, nil
}

// exitsEarly reports whether the given block ends with an unconditional exit
// (return, panic, break, continue, or goto).
func exitsEarly(b *ast.BlockStmt) bool {
	if b == nil || len(b.List) == 0 {
		return false
	}

	last := b.List[len(b.List)-1]

	switch s := last.(type) {
	case *ast.ReturnStmt:
		return true

	case *ast.BranchStmt:
		return s.Tok == token.GOTO || s.Tok == token.BREAK || s.Tok == token.CONTINUE

	case *ast.ExprStmt:
		if call, ok := s.X.(*ast.CallExpr); ok {
			if id, ok := call.Fun.(*ast.Ident); ok && id.Name == "panic" {
				return true
			}
		}
	}

	return false
}

// isNoLintNilguardComment reports whether text is a strict //nolint:nilguard
// directive (case-insensitive on "nolint" and linter names).
//
// Recognized forms start with "//nolint:" or "// nolint:" followed by a
// comma-separated linter list (allowing optional spaces or tabs around commas,
// with any trailing "//" reason stripped first) containing the exact token
// "nilguard". Bare "//nolint", space-separated tokens without a comma, prose
// comments, and prefix/suffix linter names like "nilguard2" are rejected.
func isNoLintNilguardComment(text string) bool {
	s := strings.TrimSpace(text)
	if !strings.HasPrefix(s, "//") {
		return false
	}
	s = strings.TrimLeft(s[2:], " \t")

	const prefix = "nolint:"
	if len(s) < len(prefix) || !strings.EqualFold(s[:len(prefix)], prefix) {
		return false
	}

	rest := s[len(prefix):]
	if idx := strings.Index(rest, "//"); idx >= 0 {
		rest = rest[:idx]
	}

	matched := false
	for rest != "" {
		end := strings.IndexAny(rest, ", \t\r\n")
		var name string
		if end < 0 {
			name = rest
			rest = ""
		} else {
			name = rest[:end]
			rest = rest[end:]
		}
		if name == "" {
			return false
		}
		if strings.EqualFold(name, "nilguard") {
			matched = true
		}
		rest = strings.TrimLeft(rest, " \t\r\n")
		if rest == "" {
			break
		}
		if !strings.HasPrefix(rest, ",") {
			return false
		}
		rest = strings.TrimLeft(rest[1:], " \t")
		if rest == "" {
			return false
		}
	}
	return matched
}

// commentGroupHasNoLint reports whether cg contains any valid //nolint:nilguard directive.
func commentGroupHasNoLint(cg *ast.CommentGroup) bool {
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

// buildNoLintIndex constructs a per-file index of strict //nolint:nilguard
// directives across the package.
func buildNoLintIndex(pass *analysis.Pass) *noLintIndex {
	idx := &noLintIndex{files: make(map[*token.File]*fileNoLint)}
	if pass == nil || pass.Fset == nil {
		return idx
	}

	for _, f := range pass.Files {
		if f == nil {
			continue
		}
		tf := pass.Fset.File(f.Pos())
		if tf == nil {
			continue
		}
		if entry := indexFileNoLint(tf, f); entry != nil {
			idx.files[tf] = entry
		}
	}

	return idx
}

func indexFileNoLint(tf *token.File, f *ast.File) *fileNoLint {
	hasAny := false
	for _, cg := range f.Comments {
		if commentGroupHasNoLint(cg) {
			hasAny = true
			break
		}
	}
	if !hasAny {
		return nil
	}

	// Only compute AST code lines for files that actually contain a directive.
	codeLines := buildCodeLines(tf, f)
	entry := &fileNoLint{
		inlineLines:         make(map[int]bool),
		standaloneLines:     make(map[int]bool),
		standaloneGroupEnds: make(map[int]bool),
	}

	for _, cg := range f.Comments {
		if cg == nil || len(cg.List) == 0 {
			continue
		}
		recordCommentGroup(tf, cg, codeLines, entry)
	}

	return entry
}

func recordCommentGroup(tf *token.File, cg *ast.CommentGroup, codeLines map[int]bool, entry *fileNoLint) {
	trailingStandaloneNoLint := false
	lastLine := 0

	for _, c := range cg.List {
		if c == nil {
			continue
		}
		startLine := tf.Line(c.Slash)
		if startLine <= 0 {
			continue
		}
		endLine := startLine
		if end := c.End(); end.IsValid() && end > c.Pos() {
			if l := tf.Line(end - 1); l > 0 {
				endLine = l
			}
		}
		lastLine = endLine
		standalone := !codeLines[startLine] && !codeLines[endLine]
		if !standalone {
			trailingStandaloneNoLint = false
		}
		if !isNoLintNilguardComment(c.Text) {
			continue
		}
		entry.inlineLines[startLine] = true
		if standalone {
			entry.standaloneLines[startLine] = true
			trailingStandaloneNoLint = true
		}
	}

	if trailingStandaloneNoLint && lastLine > 0 {
		entry.standaloneGroupEnds[lastLine] = true
	}
}

// buildCodeLines records line numbers that contain at least one non-comment AST
// token so standalone comments can be distinguished from inline comments without
// reading source files from disk.
func buildCodeLines(tf *token.File, f *ast.File) map[int]bool {
	lines := make(map[int]bool)
	ast.Inspect(f, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch n.(type) {
		case *ast.Comment, *ast.CommentGroup:
			return false
		}
		if pos := n.Pos(); pos.IsValid() {
			if line := tf.Line(pos); line > 0 {
				lines[line] = true
			}
		}
		if end := n.End(); end.IsValid() && end > n.Pos() {
			if line := tf.Line(end - 1); line > 0 {
				lines[line] = true
			}
		}
		return true
	})
	return lines
}

// hasLine reports whether pos is suppressed by an inline directive on its line
// or a standalone directive on the immediately preceding line.
func (idx *noLintIndex) hasLine(fset *token.FileSet, pos token.Pos) bool {
	if idx == nil || fset == nil {
		return false
	}
	tf := fset.File(pos)
	if tf == nil {
		return false
	}
	entry, ok := idx.files[tf]
	if !ok {
		return false
	}
	line := tf.Line(pos)
	if line <= 0 {
		return false
	}
	return entry.inlineLines[line] || entry.standaloneLines[line-1]
}

// hasFunc reports whether the function declaration or function literal n is
// suppressed by a function-level //nolint:nilguard directive.
func (idx *noLintIndex) hasFunc(fset *token.FileSet, n ast.Node) bool {
	if idx == nil || fset == nil {
		return false
	}
	tf := fset.File(n.Pos())
	if tf == nil {
		return false
	}
	entry := idx.files[tf]

	switch fn := n.(type) {
	case *ast.FuncDecl:
		if commentGroupHasNoLint(fn.Doc) {
			return true
		}
		if entry == nil {
			return false
		}
		return entry.inlineLines[tf.Line(fn.Pos())]

	case *ast.FuncLit:
		if entry == nil {
			return false
		}
		line := tf.Line(fn.Pos())
		return entry.inlineLines[line] || entry.standaloneLines[line-1] || entry.standaloneGroupEnds[line-1]
	}

	return false
}

// buildFileIndex records the set of file paths in the current package.
func buildFileIndex(pass *analysis.Pass) map[string]bool {
	index := make(map[string]bool)
	if pass == nil || pass.Fset == nil {
		return index
	}

	for _, f := range pass.Files {
		if f == nil {
			continue
		}
		tf := pass.Fset.File(f.Pos())
		if tf == nil {
			continue
		}
		index[tf.Name()] = true
	}

	return index
}

// isFileInPackage reports whether pos belongs to a file in index.
func isFileInPackage(fset *token.FileSet, index map[string]bool, pos token.Pos) bool {
	if fset == nil {
		return false
	}
	tf := fset.File(pos)
	if tf == nil {
		return false
	}
	return index[tf.Name()]
}

// buildGeneratedFileIndex records files in pass identified as generated by
// ast.IsGenerated, distinguishing cmd/cgo files so handwritten Go code mapped
// via //line directives in *.cgo1.go files is still analyzed.
func buildGeneratedFileIndex(pass *analysis.Pass) map[*token.File]generatedFileKind {
	index := make(map[*token.File]generatedFileKind)
	if pass == nil || pass.Fset == nil {
		return index
	}

	for _, f := range pass.Files {
		if f == nil || !ast.IsGenerated(f) {
			continue
		}
		tf := pass.Fset.File(f.Pos())
		if tf == nil {
			continue
		}
		if isCgoGeneratedFile(f) {
			index[tf] = generatedCgo
			continue
		}
		index[tf] = generatedSkipAll
	}

	return index
}

func isCgoGeneratedFile(f *ast.File) bool {
	genHeaders := 0
	cgoHeaders := 0
	for _, cg := range f.Comments {
		if cg.Pos() >= f.Package {
			break
		}
		for _, c := range cg.List {
			rest, ok := strings.CutPrefix(c.Text, "// Code generated ")
			if !ok || !strings.HasSuffix(rest, " DO NOT EDIT.") {
				continue
			}
			genHeaders++
			if strings.Contains(rest, "cmd/cgo") {
				cgoHeaders++
			}
		}
	}
	return genHeaders == 1 && cgoHeaders == 1
}

func isHandwrittenCgoSource(tfName, posFilename string) bool {
	if posFilename == "" || posFilename == tfName || !strings.HasSuffix(posFilename, ".go") {
		return false
	}
	return !strings.HasSuffix(posFilename, "_cgo_gotypes.go") &&
		!strings.HasSuffix(posFilename, ".cgo1.go") &&
		!strings.HasSuffix(posFilename, ".cgo2.go")
}

// isGeneratedFile reports whether pos belongs to generated code recorded in
// index. For cmd/cgo files, positions mapped via //line directives back to a
// non-cgo handwritten .go source file are not treated as generated.
func isGeneratedFile(fset *token.FileSet, index map[*token.File]generatedFileKind, pos token.Pos) bool {
	if fset == nil || len(index) == 0 {
		return false
	}
	tf := fset.File(pos)
	if tf == nil {
		return false
	}
	kind, ok := index[tf]
	if !ok {
		return false
	}
	if kind == generatedCgo {
		return !isHandwrittenCgoSource(tf.Name(), fset.Position(pos).Filename)
	}
	return true
}

// isCgoFile reports whether pos belongs to a cmd/cgo-rewritten file recorded
// as generatedCgo in index.
func isCgoFile(fset *token.FileSet, index map[*token.File]generatedFileKind, pos token.Pos) bool {
	if fset == nil || len(index) == 0 {
		return false
	}
	tf := fset.File(pos)
	if tf == nil {
		return false
	}
	return index[tf] == generatedCgo
}

// isCgoSyntheticIdent reports whether name is a synthetic identifier generated
// by cmd/cgo (such as C global variables _Cvar_* or temporary _cgo* variables).
func isCgoSyntheticIdent(name string) bool {
	return strings.HasPrefix(name, "_Cvar_") || strings.HasPrefix(name, "_cgo")
}

// isCgoSynthesizedFuncLit reports whether fl matches a function literal
// synthesized by cmd/cgo for pointer-checked or deferred C calls.
func isCgoSynthesizedFuncLit(fl *ast.FuncLit) bool {
	if fl == nil || fl.Body == nil {
		return false
	}
	if hasCgoParam(fl.Type) {
		return true
	}
	for _, stmt := range fl.Body.List {
		if stmtDefinesCgoIdent(stmt) {
			return true
		}
	}
	if len(fl.Body.List) == 1 {
		if inner := wrappedIIFE(fl.Body.List[0]); inner != nil {
			return isCgoSynthesizedFuncLit(inner)
		}
	}
	return false
}

func hasCgoParam(ft *ast.FuncType) bool {
	if ft == nil || ft.Params == nil {
		return false
	}
	for _, field := range ft.Params.List {
		for _, name := range field.Names {
			if strings.HasPrefix(name.Name, "_cgo") {
				return true
			}
		}
	}
	return false
}

func stmtDefinesCgoIdent(stmt ast.Stmt) bool {
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		for _, lhs := range s.Lhs {
			if id, ok := lhs.(*ast.Ident); ok && strings.HasPrefix(id.Name, "_cgo") {
				return true
			}
		}
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return false
		}
		for _, spec := range gd.Specs {
			if vs, ok := spec.(*ast.ValueSpec); ok {
				for _, name := range vs.Names {
					if strings.HasPrefix(name.Name, "_cgo") {
						return true
					}
				}
			}
		}
	}
	return false
}

func wrappedIIFE(stmt ast.Stmt) *ast.FuncLit {
	var call *ast.CallExpr
	switch s := stmt.(type) {
	case *ast.ExprStmt:
		call, _ = s.X.(*ast.CallExpr)
	case *ast.DeferStmt:
		call = s.Call
	case *ast.ReturnStmt:
		if len(s.Results) == 1 {
			call, _ = s.Results[0].(*ast.CallExpr)
		}
	}
	if call == nil {
		return nil
	}
	fl, _ := call.Fun.(*ast.FuncLit)
	return fl
}

// isTestFile reports whether the file containing pos ends with _test.go.
func isTestFile(fset *token.FileSet, pos token.Pos) bool {
	if fset == nil {
		return false
	}
	tf := fset.File(pos)
	if tf == nil {
		return false
	}
	return strings.HasSuffix(tf.Name(), "_test.go")
}
