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

// isPointerType reports whether t is a concrete pointer type (including
// pointers to type parameters like *T), explicitly skipping pointer-constrained
// type parameters (e.g. P ~*T) to avoid unsoundness or crashes on generics.
func isPointerType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTypeParam := t.(*types.TypeParam); isTypeParam {
		return false
	}
	_, ok := t.Underlying().(*types.Pointer)
	return ok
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
	if tv, ok := info.Types[id]; ok && !tv.IsValue() {
		return false
	}
	return isPointerType(info.TypeOf(id))
}

// isNil reports whether e refers to the predeclared identifier "nil" (not a
// shadowed local variable or constant). When info is nil, it falls back to
// checking the identifier name.
func isNil(info *types.Info, e ast.Expr) bool {
	id := baseIdentOf(e)
	if id == nil {
		return false
	}
	if info == nil {
		return id.Name == "nil"
	}
	_, ok := info.Uses[id].(*types.Nil)
	return ok
}

// isNoLintNilguardComment reports whether text is a strict //nolint:nilguard
// directive (case-insensitive on "nolint" and linter names).
//
// Recognized forms start with "//nolint:" or "// nolint:" followed by a
// comma-separated linter list (ending at whitespace or "//") containing the
// exact token "nilguard". Bare "//nolint", prose comments, and prefix/suffix
// linter names like "nilguard2" are rejected.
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
	end := len(rest)
	if idx := strings.Index(rest, "//"); idx >= 0 && idx < end {
		end = idx
	}
	if idx := strings.IndexAny(rest, " \t\r\n"); idx >= 0 && idx < end {
		end = idx
	}

	list := rest[:end]
	for _, name := range strings.Split(list, ",") {
		if strings.EqualFold(name, "nilguard") {
			return true
		}
	}
	return false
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

// buildGeneratedFileIndex records files in pass identified as generated by ast.IsGenerated.
func buildGeneratedFileIndex(pass *analysis.Pass) map[*token.File]bool {
	index := make(map[*token.File]bool)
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
		index[tf] = true
	}

	return index
}

// isGeneratedFile reports whether pos belongs to a generated file recorded in index.
func isGeneratedFile(fset *token.FileSet, index map[*token.File]bool, pos token.Pos) bool {
	if fset == nil || len(index) == 0 {
		return false
	}
	tf := fset.File(pos)
	if tf == nil {
		return false
	}
	return index[tf]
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
