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

// classifyNoLintComment parses a single-line comment and reports:
//   - strict: whether it is a strict //nolint:nilguard directive for
//     standalone mode (case-insensitive on "nolint" and linter names).
//   - plugin: whether golangci-lint v2 would treat it as suppressing nilguard.
func classifyNoLintComment(text string) (strict, plugin bool) {
	return isNoLintNilguardComment(text), isPluginNoLintNilguardComment(text)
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

	const word = "nolint"
	if len(s) < len(word) || !strings.EqualFold(s[:len(word)], word) {
		return false
	}
	after := s[len(word):]
	if !strings.HasPrefix(after, ":") {
		return false
	}

	rest := after[1:]
	if idx := strings.Index(rest, "//"); idx >= 0 {
		rest = rest[:idx]
	}

	matchedNilguard := false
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
			matchedNilguard = true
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
	return matchedNilguard
}

// isPluginNoLintNilguardComment reports whether golangci-lint v2's nolint
// filter would treat text as suppressing nilguard.
//
// Matches golangci-lint v2's directive parser: line comments starting with
// "//" where trimming leading '/' and ASCII spaces yields lowercase "nolint"
// followed by end-of-comment, an ASCII space, ":all", or ":<list>" (taking
// text before any trailing "//", splitting on ",", trimming each item, and
// matching "nilguard" or "all" case-insensitively while ignoring empty or
// malformed sibling items).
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

// commentGroupHasNoLint reports whether cg contains any strict //nolint:nilguard directive.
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

// commentGroupHasAnyNoLint reports whether cg contains any strict or
// plugin-mode nolint directive for nilguard.
func commentGroupHasAnyNoLint(cg *ast.CommentGroup) bool {
	if cg == nil {
		return false
	}
	for _, c := range cg.List {
		if c == nil {
			continue
		}
		strict, plugin := classifyNoLintComment(c.Text)
		if strict || plugin {
			return true
		}
	}
	return false
}

func fileLineKey(tf *token.File, pos token.Pos) lineKey {
	posn := tf.Position(pos)
	return lineKey{file: posn.Filename, line: posn.Line}
}

func positionKey(fset *token.FileSet, pos token.Pos) lineKey {
	posn := fset.Position(pos)
	return lineKey{file: posn.Filename, line: posn.Line}
}

// buildNoLintIndex constructs a per-file index of strict //nolint:nilguard and
// broad plugin-mode nolint directives across the package.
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
		if commentGroupHasAnyNoLint(cg) {
			hasAny = true
			break
		}
	}
	if !hasAny {
		return nil
	}

	// Only compute AST code lines and node spans for files that contain a directive.
	codeLines, nodeEnds := buildFileLineInfo(tf, f)
	entry := &fileNoLint{
		inlineLines:         make(map[lineKey]bool),
		standaloneLines:     make(map[lineKey]bool),
		standaloneGroupEnds: make(map[lineKey]bool),
		pluginInlineLines:   make(map[lineKey]bool),
		pluginRanges:        make(map[string][]lineRange),
	}

	for _, cg := range f.Comments {
		if cg == nil || len(cg.List) == 0 {
			continue
		}
		recordCommentGroup(tf, cg, codeLines, nodeEnds, entry)
	}

	return entry
}

func recordCommentGroup(tf *token.File, cg *ast.CommentGroup, codeLines map[lineKey]bool, nodeEnds map[lineKey]int, entry *fileNoLint) {
	trailingStrictStandalone := false
	trailingPluginStandalone := false
	var lastKey lineKey

	for _, c := range cg.List {
		if c == nil {
			continue
		}
		startKey := fileLineKey(tf, c.Slash)
		if startKey.line <= 0 {
			continue
		}
		endKey := commentEndKey(tf, c, startKey)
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
		strict, plugin := classifyNoLintComment(c.Text)
		if plugin {
			entry.pluginInlineLines[startKey] = true
			if standalone {
				trailingPluginStandalone = true
			}
		}
		if strict {
			entry.inlineLines[startKey] = true
			if standalone {
				entry.standaloneLines[startKey] = true
				trailingStrictStandalone = true
			}
		}
	}

	if lastKey.line <= 0 {
		return
	}
	if trailingStrictStandalone {
		entry.standaloneGroupEnds[lastKey] = true
	}
	if trailingPluginStandalone {
		targetKey := lineKey{file: lastKey.file, line: lastKey.line + 1}
		if endLine, ok := nodeEnds[targetKey]; ok {
			entry.pluginRanges[targetKey.file] = append(entry.pluginRanges[targetKey.file], lineRange{
				start: targetKey.line,
				end:   endLine,
			})
		}
	}
}

func commentEndKey(tf *token.File, c *ast.Comment, fallback lineKey) lineKey {
	if end := c.End(); end.IsValid() && end > c.Pos() {
		if k := fileLineKey(tf, end-1); k.line > 0 {
			return k
		}
	}
	return fallback
}

type lineStartInfo struct {
	minPos token.Pos
	maxEnd int
}

// buildFileLineInfo walks f once to collect:
//   - codeLines: //line-adjusted (filename, line) keys containing at least one
//     non-comment AST token, so standalone comments can be distinguished from
//     inline comments without reading source files from disk.
//   - nodeEnds: for each (filename, line) whose earliest AST token starts an
//     expandable AST node (excluding labeled statements, which golangci-lint
//     does not expand), the maximum ending line of any such node in the same
//     logical source file.
func buildFileLineInfo(tf *token.File, f *ast.File) (codeLines map[lineKey]bool, nodeEnds map[lineKey]int) {
	codeLines = make(map[lineKey]bool)
	starts := make(map[lineKey]lineStartInfo)

	recordToken := func(tokPos token.Pos) lineKey {
		if !tokPos.IsValid() {
			return lineKey{}
		}
		key := fileLineKey(tf, tokPos)
		if key.line <= 0 {
			return lineKey{}
		}
		codeLines[key] = true
		info := starts[key]
		if info.minPos == 0 || tokPos < info.minPos {
			info.minPos = tokPos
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
		var endKey lineKey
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

	nodeEnds = make(map[lineKey]int, len(starts))
	for k, info := range starts {
		if info.maxEnd > 0 {
			nodeEnds[k] = info.maxEnd
		}
	}
	return codeLines, nodeEnds
}

// hasLine reports whether pos is suppressed by a strict inline //nolint:nilguard
// directive on its line or a standalone directive on the immediately preceding
// line in the same logical source file.
func (idx *noLintIndex) hasLine(fset *token.FileSet, pos token.Pos) bool {
	return idx.matchLine(fset, pos, false)
}

// hasPluginNoLintLine reports whether pos is covered by a nolint directive
// recognized by golangci-lint for nilguard, either inline on the same line or
// within the AST node range following a standalone directive.
func (idx *noLintIndex) hasPluginNoLintLine(fset *token.FileSet, pos token.Pos) bool {
	return idx.matchLine(fset, pos, true)
}

func (idx *noLintIndex) matchLine(fset *token.FileSet, pos token.Pos, plugin bool) bool {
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
	key := fileLineKey(tf, pos)
	if key.line <= 0 {
		return false
	}
	if plugin {
		return entry.pluginInlineLines[key] || entry.hasPluginRange(key)
	}
	prevKey := lineKey{file: key.file, line: key.line - 1}
	return entry.inlineLines[key] || entry.standaloneLines[prevKey]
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
		return entry.inlineLines[fileLineKey(tf, fn.Pos())]

	case *ast.FuncLit:
		if entry == nil {
			return false
		}
		key := fileLineKey(tf, fn.Pos())
		prevKey := lineKey{file: key.file, line: key.line - 1}
		return entry.inlineLines[key] || entry.standaloneLines[prevKey] || entry.standaloneGroupEnds[prevKey]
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
// ast.IsGenerated, distinguishing sole-cmd/cgo files (whose //line-mapped
// handwritten Go code is analyzed by default) from non-cgo and dual-header
// generated files.
func buildGeneratedFileIndex(pass *analysis.Pass) map[*token.File]generatedFileInfo {
	index := make(map[*token.File]generatedFileInfo)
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
		index[tf] = classifyGeneratedFile(f)
	}

	return index
}

func classifyGeneratedFile(f *ast.File) generatedFileInfo {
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
	soleCgo := genHeaders == 1 && cgoHeaders == 1
	return generatedFileInfo{
		skipByDefault: !soleCgo,
		cgoRewritten:  cgoHeaders > 0,
	}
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
// index. For sole-cmd/cgo files, positions mapped via //line directives back to
// a non-cgo handwritten .go source file are not treated as generated.
func isGeneratedFile(fset *token.FileSet, index map[*token.File]generatedFileInfo, pos token.Pos) bool {
	if fset == nil || len(index) == 0 {
		return false
	}
	tf := fset.File(pos)
	if tf == nil {
		return false
	}
	info, ok := index[tf]
	if !ok {
		return false
	}
	if info.skipByDefault {
		return true
	}
	return !isHandwrittenCgoSource(tf.Name(), fset.Position(pos).Filename)
}

// isCgoFile reports whether pos belongs to a cmd/cgo-rewritten file recorded
// in index (including dual-header cgo files when IncludeGenerated is enabled).
func isCgoFile(fset *token.FileSet, index map[*token.File]generatedFileInfo, pos token.Pos) bool {
	if fset == nil || len(index) == 0 {
		return false
	}
	tf := fset.File(pos)
	if tf == nil {
		return false
	}
	return index[tf].cgoRewritten
}

// isCgoSyntheticIdent reports whether name is a synthetic identifier generated
// by cmd/cgo (such as C global variables _Cvar_* or temporary _cgo* variables).
func isCgoSyntheticIdent(name string) bool {
	return strings.HasPrefix(name, "_Cvar_") || strings.HasPrefix(name, "_cgo")
}

// isCgoSynthesizedFuncLit reports whether fl directly matches a function
// literal synthesized by cmd/cgo (defining a _cgo* identifier in its body or
// parameters). Handwritten wrapper closures are intentionally excluded.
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
