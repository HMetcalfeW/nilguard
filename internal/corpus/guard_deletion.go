package corpus

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/packages"
)

// GuardSite identifies a single-pointer nil guard eligible for deletion recall
// evaluation.
type GuardSite struct {
	File    string
	Line    int
	Pointer string
	Kind    string
}

// DeletionResult records the outcome of deleting one GuardSite and re-running
// nilguard on the mutated package.
type DeletionResult struct {
	Site        GuardSite
	Detected    bool
	Diagnostics []Finding
	Err         error
}

// RecallReport summarizes guard-deletion recall across a target directory.
type RecallReport struct {
	TotalGuards int
	Detected    int
	Missed      int
	Errors      int
	RecallRate  float64
	Results     []DeletionResult
}

type byteRange struct {
	start            int
	end              int
	consumeSemicolon bool
}

type posSpan struct {
	startLine int
	startCol  int
	endLine   int
	endCol    int
}

func (s posSpan) contains(line, col int) bool {
	if line < s.startLine || line > s.endLine {
		return false
	}
	if line == s.startLine && col < s.startCol {
		return false
	}
	if line == s.endLine && col > s.endCol {
		return false
	}
	return true
}

type guardTarget struct {
	site           GuardSite
	absFile        string
	baseFile       string
	pkgDir         string
	funcEndLine    int
	nestedLitSpans []posSpan
	blankRegions   []byteRange
}

type fileGuardCtx struct {
	pkg            *packages.Package
	file           *ast.File
	tf             *token.File
	relFile        string
	absFile        string
	baseFile       string
	pkgDir         string
	funcEndLine    int
	nestedLitSpans []posSpan
	targets        []guardTarget
}

type importUses struct {
	pkgNamesInside  map[*types.PkgName]bool
	pkgNamesOutside map[*types.PkgName]bool
	dotPkgsInside   map[*types.Package]bool
	dotPkgsOutside  map[*types.Package]bool
}

// FindGuards locates standalone single-pointer guard IfStmts of the form
// `if p == nil { return ... }` or `if p == nil { panic(...) }` in non-test,
// non-generated Go files under dir where p is subsequently dereferenced in the
// same statement block.
func FindGuards(dir string) ([]GuardSite, error) {
	targets, err := findGuardTargets(dir)
	if err != nil {
		return nil, err
	}
	sites := make([]GuardSite, len(targets))
	for i, t := range targets {
		sites[i] = t.site
	}
	return sites, nil
}

// RunGuardDeletion locates every GuardSite in dir, runs an unmodified baseline
// analysis per package, mutates each guard in memory via packages.Config.Overlay,
// and reports how many deleted guards produce newly added diagnostics.
func RunGuardDeletion(dir string, cfg nilguard.Config) (RecallReport, error) {
	if err := cfg.Validate(); err != nil {
		return RecallReport{}, fmt.Errorf("invalid config: %w", err)
	}

	targets, err := findGuardTargets(dir)
	if err != nil {
		return RecallReport{}, err
	}

	report := RecallReport{
		TotalGuards: len(targets),
		Results:     make([]DeletionResult, 0, len(targets)),
	}
	baselines := make(map[string]Report)
	sources := make(map[string][]byte)

	for _, target := range targets {
		baseline, err := loadBaseline(baselines, target.pkgDir, cfg)
		if err != nil {
			return RecallReport{}, err
		}
		src, err := loadSource(sources, target.absFile)
		if err != nil {
			return RecallReport{}, err
		}

		res := evaluateGuardDeletion(target, src, baseline, cfg)
		report.Results = append(report.Results, res)
		switch {
		case res.Err != nil:
			report.Errors++
		case res.Detected:
			report.Detected++
		default:
			report.Missed++
		}
	}

	if report.TotalGuards > 0 {
		report.RecallRate = float64(report.Detected) / float64(report.TotalGuards)
	}
	return report, nil
}

func loadBaseline(cache map[string]Report, pkgDir string, cfg nilguard.Config) (Report, error) {
	if rep, ok := cache[pkgDir]; ok {
		return rep, nil
	}
	rep, err := analyzePackagesWithOverlay(pkgDir, []string{"."}, cfg, nil)
	if err != nil {
		return Report{}, fmt.Errorf("baseline analysis in %s: %w", pkgDir, err)
	}
	cache[pkgDir] = rep
	return rep, nil
}

func loadSource(cache map[string][]byte, path string) ([]byte, error) {
	if data, ok := cache[path]; ok {
		return data, nil
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read %s: %w", path, err)
	}
	cache[path] = data
	return data, nil
}

func findGuardTargets(dir string) ([]guardTarget, error) {
	rootDir, err := resolveDir(dir)
	if err != nil {
		return nil, err
	}

	pkgs, err := loadPackages(rootDir, []string{"./..."}, false, nil)
	if err != nil {
		return nil, err
	}
	selected := selectPackages(pkgs)
	if len(selected) == 0 {
		return nil, fmt.Errorf("no Go packages found in %s", dir)
	}

	var targets []guardTarget
	seenFiles := make(map[string]bool)
	for _, pkg := range selected {
		if pkg.Fset == nil || pkg.TypesInfo == nil {
			continue
		}
		for _, f := range pkg.Syntax {
			if f == nil || ast.IsGenerated(f) {
				continue
			}
			tf := pkg.Fset.File(f.Pos())
			if tf == nil {
				continue
			}
			path := tf.Name()
			if seenFiles[path] || strings.HasSuffix(path, "_test.go") {
				continue
			}
			seenFiles[path] = true
			targets = append(targets, scanFileGuards(pkg, f, tf, rootDir)...)
		}
	}

	sortGuardTargets(targets)
	return targets, nil
}

func scanFileGuards(pkg *packages.Package, f *ast.File, tf *token.File, rootDir string) []guardTarget {
	absFile := tf.Name()
	ctx := &fileGuardCtx{
		pkg:      pkg,
		file:     f,
		tf:       tf,
		relFile:  relSlashPath(rootDir, absFile),
		absFile:  absFile,
		baseFile: filepath.Base(absFile),
		pkgDir:   filepath.Dir(absFile),
	}

	ast.Inspect(f, func(n ast.Node) bool {
		var body *ast.BlockStmt
		switch fn := n.(type) {
		case *ast.FuncDecl:
			body = fn.Body
		case *ast.FuncLit:
			body = fn.Body
		default:
			return true
		}
		if body == nil {
			return false
		}
		ctx.funcEndLine = tf.Line(body.Rbrace)
		ctx.nestedLitSpans = collectNestedFuncLitSpans(tf, body)
		scanStmtListGuards(ctx, body.List)
		return true
	})

	return ctx.targets
}

func collectNestedFuncLitSpans(tf *token.File, fnBody *ast.BlockStmt) []posSpan {
	var spans []posSpan
	ast.Inspect(fnBody, func(n ast.Node) bool {
		lit, ok := n.(*ast.FuncLit)
		if !ok {
			return true
		}
		start := tf.Position(lit.Pos())
		end := tf.Position(lit.End())
		spans = append(spans, posSpan{
			startLine: start.Line,
			startCol:  start.Column,
			endLine:   end.Line,
			endCol:    end.Column,
		})
		return false
	})
	return spans
}

func scanStmtListGuards(ctx *fileGuardCtx, stmts []ast.Stmt) {
	for i, stmt := range stmts {
		if ifStmt, ok := stmt.(*ast.IfStmt); ok {
			if inspectGuardIf(ctx, ifStmt, stmts[i+1:]) {
				continue
			}
			scanNestedStmtGuards(ctx, ifStmt)
			continue
		}
		scanNestedStmtGuards(ctx, stmt)
	}
}

func scanNestedStmtGuards(ctx *fileGuardCtx, stmt ast.Stmt) {
	switch s := stmt.(type) {
	case *ast.IfStmt:
		if s.Body != nil {
			scanStmtListGuards(ctx, s.Body.List)
		}
		// Never treat an `else if` as a standalone guard; only scan inside its branches.
		switch e := s.Else.(type) {
		case *ast.BlockStmt:
			scanStmtListGuards(ctx, e.List)
		case *ast.IfStmt:
			scanNestedStmtGuards(ctx, e)
		}
	case *ast.BlockStmt:
		scanStmtListGuards(ctx, s.List)
	case *ast.ForStmt:
		if s.Body != nil {
			scanStmtListGuards(ctx, s.Body.List)
		}
	case *ast.RangeStmt:
		if s.Body != nil {
			scanStmtListGuards(ctx, s.Body.List)
		}
	case *ast.SwitchStmt:
		if s.Body != nil {
			scanCaseClauses(ctx, s.Body.List)
		}
	case *ast.TypeSwitchStmt:
		if s.Body != nil {
			scanCaseClauses(ctx, s.Body.List)
		}
	case *ast.SelectStmt:
		if s.Body != nil {
			scanCommClauses(ctx, s.Body.List)
		}
	case *ast.LabeledStmt:
		// Do not delete a labeled IfStmt directly to avoid leaving a dangling label.
		scanNestedStmtGuards(ctx, s.Stmt)
	}
}

func scanCaseClauses(ctx *fileGuardCtx, stmts []ast.Stmt) {
	for _, stmt := range stmts {
		if cc, ok := stmt.(*ast.CaseClause); ok {
			scanStmtListGuards(ctx, cc.Body)
		}
	}
}

func scanCommClauses(ctx *fileGuardCtx, stmts []ast.Stmt) {
	for _, stmt := range stmts {
		if cc, ok := stmt.(*ast.CommClause); ok {
			scanStmtListGuards(ctx, cc.Body)
		}
	}
}

func inspectGuardIf(ctx *fileGuardCtx, stmt *ast.IfStmt, trailing []ast.Stmt) bool {
	ptrObj, kind, ok := matchGuardIf(ctx.pkg.TypesInfo, stmt)
	if !ok {
		return false
	}
	if !hasSubsequentDeref(ctx.pkg.TypesInfo, trailing, ptrObj) {
		return false
	}

	regions := []byteRange{{
		start: ctx.tf.Offset(stmt.Pos()),
		end:   ctx.tf.Offset(stmt.End()),
	}}
	regions = append(regions, unusedImportRanges(ctx.tf, ctx.pkg.TypesInfo, ctx.file, stmt)...)

	ctx.targets = append(ctx.targets, guardTarget{
		site: GuardSite{
			File:    ctx.relFile,
			Line:    ctx.tf.Line(stmt.Pos()),
			Pointer: ptrObj.Name(),
			Kind:    kind,
		},
		absFile:        ctx.absFile,
		baseFile:       ctx.baseFile,
		pkgDir:         ctx.pkgDir,
		funcEndLine:    ctx.funcEndLine,
		nestedLitSpans: slices.Clone(ctx.nestedLitSpans),
		blankRegions:   regions,
	})
	return true
}

func matchGuardIf(info *types.Info, stmt *ast.IfStmt) (*types.Var, string, bool) {
	if stmt == nil || stmt.Init != nil || stmt.Else != nil {
		return nil, "", false
	}

	bin, ok := unwrapParens(stmt.Cond).(*ast.BinaryExpr)
	if !ok || bin.Op != token.EQL {
		return nil, "", false
	}

	var ptrObj *types.Var
	switch {
	case isNilExpr(info, bin.Y):
		ptrObj, ok = isPointerVar(info, unwrapParens(bin.X))
	case isNilExpr(info, bin.X):
		ptrObj, ok = isPointerVar(info, unwrapParens(bin.Y))
	default:
		return nil, "", false
	}
	if !ok {
		return nil, "", false
	}

	kind := guardExitKind(info, stmt.Body)
	if kind == "" {
		return nil, "", false
	}
	return ptrObj, kind, true
}

func guardExitKind(info *types.Info, body *ast.BlockStmt) string {
	if body == nil || len(body.List) == 0 {
		return ""
	}
	switch last := body.List[len(body.List)-1].(type) {
	case *ast.ReturnStmt:
		return "return"
	case *ast.ExprStmt:
		if isPanicCall(info, last.X) {
			return "panic"
		}
	}
	return ""
}

func isPanicCall(info *types.Info, e ast.Expr) bool {
	call, ok := e.(*ast.CallExpr)
	if !ok {
		return false
	}
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || id.Name != "panic" {
		return false
	}
	_, isBuiltin := info.Uses[id].(*types.Builtin)
	return isBuiltin
}

func hasSubsequentDeref(info *types.Info, trailing []ast.Stmt, target *types.Var) bool {
	for _, stmt := range trailing {
		if stmtHasDeref(info, stmt, target) {
			return true
		}
	}
	return false
}

func stmtHasDeref(info *types.Info, stmt ast.Stmt, target *types.Var) bool {
	found := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		if isDerefOfVar(info, n, target) {
			found = true
			return false
		}
		return true
	})
	return found
}

func isDerefOfVar(info *types.Info, n ast.Node, target *types.Var) bool {
	var base ast.Expr
	switch x := n.(type) {
	case *ast.StarExpr:
		base = x.X
	case *ast.SelectorExpr:
		base = x.X
	default:
		return false
	}

	id, ok := unwrapParens(base).(*ast.Ident)
	return ok && info.ObjectOf(id) == target
}

func isPointerVar(info *types.Info, expr ast.Expr) (*types.Var, bool) {
	id, ok := expr.(*ast.Ident)
	if !ok {
		return nil, false
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || v.Type() == nil {
		return nil, false
	}
	if _, isPtr := v.Type().Underlying().(*types.Pointer); !isPtr {
		return nil, false
	}
	return v, true
}

func isNilExpr(info *types.Info, expr ast.Expr) bool {
	id, ok := unwrapParens(expr).(*ast.Ident)
	if !ok {
		return false
	}
	_, isNil := info.Uses[id].(*types.Nil)
	return isNil
}

func unwrapParens(expr ast.Expr) ast.Expr {
	for {
		p, ok := expr.(*ast.ParenExpr)
		if !ok {
			return expr
		}
		expr = p.X
	}
}

// unusedImportRanges finds import specs (or whole import decls) referenced only
// inside deleted so blanking the guard does not cause an unused-import error.
func unusedImportRanges(tf *token.File, info *types.Info, f *ast.File, deleted *ast.IfStmt) []byteRange {
	uses := collectImportUses(info, f, deleted)
	if len(uses.pkgNamesInside) == 0 && len(uses.dotPkgsInside) == 0 {
		return nil
	}

	var ranges []byteRange
	for _, decl := range f.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.IMPORT {
			continue
		}
		unused := findUnusedSpecs(info, gd.Specs, uses)
		if len(unused) == 0 {
			continue
		}
		if len(unused) == len(gd.Specs) {
			ranges = append(ranges, byteRange{
				start:            tf.Offset(gd.Pos()),
				end:              tf.Offset(gd.End()),
				consumeSemicolon: true,
			})
			continue
		}
		for _, imp := range unused {
			ranges = append(ranges, byteRange{
				start:            tf.Offset(imp.Pos()),
				end:              tf.Offset(imp.End()),
				consumeSemicolon: true,
			})
		}
	}
	return ranges
}

func findUnusedSpecs(info *types.Info, specs []ast.Spec, uses importUses) []*ast.ImportSpec {
	var unused []*ast.ImportSpec
	for _, spec := range specs {
		imp, ok := spec.(*ast.ImportSpec)
		if !ok {
			continue
		}
		if isImportSpecUnused(info, imp, uses) {
			unused = append(unused, imp)
		}
	}
	return unused
}

func isImportSpecUnused(info *types.Info, imp *ast.ImportSpec, uses importUses) bool {
	if imp.Name != nil && imp.Name.Name == "_" {
		return false
	}
	pkgName := specPkgName(info, imp)
	if pkgName == nil {
		return false
	}
	if imp.Name != nil && imp.Name.Name == "." {
		imported := pkgName.Imported()
		return imported != nil && uses.dotPkgsInside[imported] && !uses.dotPkgsOutside[imported]
	}
	return uses.pkgNamesInside[pkgName] && !uses.pkgNamesOutside[pkgName]
}

func collectImportUses(info *types.Info, f *ast.File, deleted *ast.IfStmt) importUses {
	uses := importUses{
		pkgNamesInside:  make(map[*types.PkgName]bool),
		pkgNamesOutside: make(map[*types.PkgName]bool),
		dotPkgsInside:   make(map[*types.Package]bool),
		dotPkgsOutside:  make(map[*types.Package]bool),
	}
	selectorSels := make(map[*ast.Ident]bool)

	ast.Inspect(f, func(n ast.Node) bool {
		if _, isImp := n.(*ast.ImportSpec); isImp {
			return false
		}
		if sel, ok := n.(*ast.SelectorExpr); ok {
			selectorSels[sel.Sel] = true
			return true
		}
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		inside := id.Pos() >= deleted.Pos() && id.End() <= deleted.End()
		obj := info.Uses[id]
		if pkgName, ok := obj.(*types.PkgName); ok {
			if inside {
				uses.pkgNamesInside[pkgName] = true
			} else {
				uses.pkgNamesOutside[pkgName] = true
			}
			return true
		}
		if !selectorSels[id] && obj != nil && obj.Pkg() != nil && obj.Parent() == obj.Pkg().Scope() {
			if inside {
				uses.dotPkgsInside[obj.Pkg()] = true
			} else {
				uses.dotPkgsOutside[obj.Pkg()] = true
			}
		}
		return true
	})
	return uses
}

func specPkgName(info *types.Info, imp *ast.ImportSpec) *types.PkgName {
	if imp.Name != nil {
		if pkgName, ok := info.Defs[imp.Name].(*types.PkgName); ok {
			return pkgName
		}
	}
	pkgName, _ := info.Implicits[imp].(*types.PkgName)
	return pkgName
}

func evaluateGuardDeletion(target guardTarget, src []byte, baseline Report, cfg nilguard.Config) DeletionResult {
	res := DeletionResult{Site: target.site}

	mutated := blankRanges(src, target.blankRegions)
	overlay := map[string][]byte{target.absFile: mutated}

	report, err := analyzePackagesWithOverlay(target.pkgDir, []string{"."}, cfg, overlay)
	if err != nil {
		res.Err = err
		return res
	}

	diff := DiffReports(baseline, report)
	matched := matchDeletionFindings(diff.Added, target)
	res.Diagnostics = matched
	res.Detected = len(matched) > 0
	return res
}

// blankRanges replaces every non-newline byte inside each range with a space,
// preserving exact line numbers in the mutated file.
func blankRanges(src []byte, ranges []byteRange) []byte {
	out := slices.Clone(src)
	for _, r := range ranges {
		start := max(0, r.start)
		end := min(len(out), r.end)
		if r.consumeSemicolon {
			end = extendPastInlineSemicolon(out, end)
		}
		for i := start; i < end; i++ {
			if out[i] != '\n' && out[i] != '\r' {
				out[i] = ' '
			}
		}
	}
	return out
}

func extendPastInlineSemicolon(src []byte, end int) int {
	i := end
	for i < len(src) && (src[i] == ' ' || src[i] == '\t') {
		i++
	}
	if i < len(src) && src[i] == ';' {
		return i + 1
	}
	return end
}

func matchDeletionFindings(added []Finding, target guardTarget) []Finding {
	var matched []Finding
	for _, f := range added {
		if f.File != target.baseFile {
			continue
		}
		if f.Line <= target.site.Line || f.Line > target.funcEndLine {
			continue
		}
		if inAnySpan(target.nestedLitSpans, f.Line, f.Col) {
			continue
		}
		if !mentionsPointer(f.Message, target.site.Pointer) {
			continue
		}
		f.File = target.site.File
		matched = append(matched, f)
	}
	return matched
}

func inAnySpan(spans []posSpan, line, col int) bool {
	for _, s := range spans {
		if s.contains(line, col) {
			return true
		}
	}
	return false
}

func mentionsPointer(msg, ptr string) bool {
	return strings.Contains(msg, fmt.Sprintf("%q", ptr)) ||
		strings.Contains(msg, `"`+ptr+".") ||
		strings.Contains(msg, `"`+ptr+"[")
}

func sortGuardTargets(targets []guardTarget) {
	slices.SortFunc(targets, func(a, b guardTarget) int {
		if c := cmp.Compare(a.site.File, b.site.File); c != 0 {
			return c
		}
		if c := cmp.Compare(a.site.Line, b.site.Line); c != 0 {
			return c
		}
		if c := cmp.Compare(a.site.Pointer, b.site.Pointer); c != 0 {
			return c
		}
		return cmp.Compare(a.site.Kind, b.site.Kind)
	})
}
