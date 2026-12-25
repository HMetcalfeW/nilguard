package corpus

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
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
// Ineligible guards (trusted types, non-nil origins, error-guarded calls,
// redundant guards, and non-panicking uses) and out-of-scope unsupported guards
// (compound conditions, path/map guards, closure-only derefs, etc.) are
// reported separately and excluded from TotalGuards and RecallRate.
type RecallReport struct {
	TotalGuards         int
	Detected            int
	Missed              int
	Errors              int
	Ineligible          int
	Unsupported         int
	RecallRate          float64
	Results             []DeletionResult
	IneligibleGuards    []IneligibleGuard
	UnsupportedByReason map[string]int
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
	pkg                 *packages.Package
	file                *ast.File
	tf                  *token.File
	relFile             string
	absFile             string
	baseFile            string
	pkgDir              string
	trustedTypes        map[string]bool
	pkgNonNilVars       map[*types.Var]string
	funcEndLine         int
	nestedLitSpans      []posSpan
	targets             []guardTarget
	ineligible          []IneligibleGuard
	unsupportedByReason map[string]int
}

func (c *fileGuardCtx) recordUnsupported(reason string) {
	if reason == "" {
		return
	}
	c.unsupportedByReason[reason]++
}

type importUses struct {
	pkgNamesInside  map[*types.PkgName]bool
	pkgNamesOutside map[*types.PkgName]bool
	dotPkgsInside   map[*types.Package]bool
	dotPkgsOutside  map[*types.Package]bool
}

type findingLocation struct {
	file   string
	line   int
	col    int
	target string
}

// FindGuards locates standalone single-pointer guard IfStmts of the form
// `if p == nil { return ... }` or `if p == nil { panic(...) }` in non-test,
// non-generated Go files under dir that are eligible for deletion recall
// evaluation (subsequently dereferenced and not on a trusted, non-nil, or
// redundant origin).
func FindGuards(dir string) ([]GuardSite, error) {
	targets, _, _, err := findGuardTargets(dir, []string{"./..."}, nil)
	if err != nil {
		return nil, err
	}
	sites := make([]GuardSite, len(targets))
	for i, t := range targets {
		sites[i] = t.site
	}
	return sites, nil
}

// RunGuardDeletion locates every eligible GuardSite under dir (`./...`), runs
// an unmodified baseline analysis per package, mutates each guard in memory via
// packages.Config.Overlay, and reports how many deleted guards produce newly
// added diagnostics.
func RunGuardDeletion(dir string, cfg nilguard.Config) (RecallReport, error) {
	return RunGuardDeletionPackages(dir, []string{"./..."}, cfg)
}

// RunGuardDeletionPackages locates every eligible GuardSite in packages
// matching patterns under dir, runs an unmodified baseline analysis per
// package, mutates each guard in memory via packages.Config.Overlay, and
// reports recall over eligible guards alongside excluded ineligible and
// unsupported guards.
func RunGuardDeletionPackages(dir string, patterns []string, cfg nilguard.Config) (RecallReport, error) {
	cleanPatterns, err := validatePatterns(patterns)
	if err != nil {
		return RecallReport{}, err
	}
	if err := cfg.Validate(); err != nil {
		return RecallReport{}, fmt.Errorf("invalid config: %w", err)
	}

	targets, ineligible, unsupportedByReason, err := findGuardTargets(dir, cleanPatterns, cfg.TrustedTypes)
	if err != nil {
		return RecallReport{}, err
	}

	unsupportedTotal := 0
	for _, n := range unsupportedByReason {
		unsupportedTotal += n
	}

	report := RecallReport{
		TotalGuards:         len(targets),
		Ineligible:          len(ineligible),
		Unsupported:         unsupportedTotal,
		Results:             make([]DeletionResult, 0, len(targets)),
		IneligibleGuards:    ineligible,
		UnsupportedByReason: unsupportedByReason,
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

func findGuardTargets(
	dir string,
	patterns []string,
	trustedTypes []string,
) ([]guardTarget, []IneligibleGuard, map[string]int, error) {
	rootDir, err := resolveDir(dir)
	if err != nil {
		return nil, nil, nil, err
	}

	pkgs, err := loadPackages(rootDir, patterns, false, nil)
	if err != nil {
		return nil, nil, nil, err
	}
	selected := selectPackages(pkgs)
	if len(selected) == 0 {
		return nil, nil, nil, fmt.Errorf("no Go packages found in %s", dir)
	}

	trusted := buildTrustedTypeSet(trustedTypes)

	var targets []guardTarget
	var ineligible []IneligibleGuard
	unsupportedByReason := make(map[string]int)
	seenFiles := make(map[string]bool)
	for _, pkg := range selected {
		if pkg.Fset == nil || pkg.TypesInfo == nil {
			continue
		}
		pkgNonNilVars := collectPkgNonNilVars(pkg)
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
			fileTargets, fileIneligible, fileUnsupported := scanFileGuards(pkg, f, tf, rootDir, trusted, pkgNonNilVars)
			targets = append(targets, fileTargets...)
			ineligible = append(ineligible, fileIneligible...)
			for reason, count := range fileUnsupported {
				unsupportedByReason[reason] += count
			}
		}
	}

	sortGuardTargets(targets)
	sortIneligibleGuards(ineligible)
	return targets, ineligible, unsupportedByReason, nil
}

func scanFileGuards(
	pkg *packages.Package,
	f *ast.File,
	tf *token.File,
	rootDir string,
	trusted map[string]bool,
	pkgNonNilVars map[*types.Var]string,
) ([]guardTarget, []IneligibleGuard, map[string]int) {
	absFile := tf.Name()
	ctx := &fileGuardCtx{
		pkg:                 pkg,
		file:                f,
		tf:                  tf,
		relFile:             relSlashPath(rootDir, absFile),
		absFile:             absFile,
		baseFile:            filepath.Base(absFile),
		pkgDir:              filepath.Dir(absFile),
		trustedTypes:        trusted,
		pkgNonNilVars:       pkgNonNilVars,
		unsupportedByReason: make(map[string]int),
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
		scanStmtListGuards(ctx, body.List, make(map[*types.Var]ptrFacts))
		return true
	})

	return ctx.targets, ctx.ineligible, ctx.unsupportedByReason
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

func scanStmtListGuards(ctx *fileGuardCtx, stmts []ast.Stmt, facts map[*types.Var]ptrFacts) {
	info := ctx.pkg.TypesInfo
	for i, stmt := range stmts {
		if ifStmt, ok := stmt.(*ast.IfStmt); ok {
			if inspectGuardIf(ctx, ifStmt, stmts[i+1:], facts) {
				applyCondFalseFacts(info, facts, ifStmt.Cond)
				continue
			}
			if reason := classifyUnsupportedGuard(info, ifStmt); reason != "" {
				ctx.recordUnsupported(reason)
			}
		}
		scanNestedStmtGuards(ctx, stmt, facts)
	}
}

func scanNestedStmtGuards(ctx *fileGuardCtx, stmt ast.Stmt, facts map[*types.Var]ptrFacts) {
	info := ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.IfStmt:
		initFacts := maps.Clone(facts)
		if s.Init != nil {
			updateFactsForSimpleStmt(info, initFacts, s.Init)
		}
		recordUnconditionalDerefs(info, initFacts, s.Cond)
		invalidateAddrTakenVars(info, initFacts, s.Cond)

		if s.Body != nil {
			thenFacts := maps.Clone(initFacts)
			applyCondTrueFacts(info, thenFacts, s.Cond)
			scanStmtListGuards(ctx, s.Body.List, thenFacts)
		}
		// Never treat an `else if` as a standalone guard; only scan inside its branches.
		if s.Else != nil {
			elseFacts := maps.Clone(initFacts)
			applyCondFalseFacts(info, elseFacts, s.Cond)
			switch e := s.Else.(type) {
			case *ast.BlockStmt:
				scanStmtListGuards(ctx, e.List, elseFacts)
			case *ast.IfStmt:
				if condHasNilEql(info, e.Cond) && blockExitsEarly(info, e.Body) {
					ctx.recordUnsupported("else-if")
				}
				scanNestedStmtGuards(ctx, e, elseFacts)
			}
		}

		updateFactsAfterIf(info, facts, s)

	case *ast.BlockStmt:
		blockFacts := maps.Clone(facts)
		scanStmtListGuards(ctx, s.List, blockFacts)
		invalidateMutatedVars(info, facts, s)

	case *ast.ForStmt:
		loopFacts := maps.Clone(facts)
		if s.Init != nil {
			updateFactsForSimpleStmt(info, loopFacts, s.Init)
		}
		invalidateMutatedVars(info, loopFacts, s.Cond)
		invalidateMutatedVars(info, loopFacts, s.Post)
		invalidateMutatedVars(info, loopFacts, s.Body)
		if s.Body != nil {
			scanStmtListGuards(ctx, s.Body.List, loopFacts)
		}
		if s.Init != nil {
			invalidateMutatedVars(info, facts, s.Init)
		}
		invalidateMutatedVars(info, facts, s.Cond)
		invalidateMutatedVars(info, facts, s.Post)
		invalidateMutatedVars(info, facts, s.Body)

	case *ast.RangeStmt:
		loopFacts := maps.Clone(facts)
		if !isUnevaluatedRangeExpr(info, s) {
			recordUnconditionalDerefs(info, facts, s.X)
		}
		invalidateMutatedVars(info, loopFacts, s)
		if s.Body != nil {
			scanStmtListGuards(ctx, s.Body.List, loopFacts)
		}
		invalidateMutatedVars(info, facts, s)

	case *ast.SwitchStmt:
		swFacts := maps.Clone(facts)
		if s.Init != nil {
			updateFactsForSimpleStmt(info, swFacts, s.Init)
		}
		recordUnconditionalDerefs(info, swFacts, s.Tag)
		invalidateAddrTakenVars(info, swFacts, s.Tag)
		if s.Body != nil {
			scanCaseClauses(ctx, s.Body.List, swFacts)
		}
		if s.Init != nil {
			invalidateMutatedVars(info, facts, s.Init)
		}
		recordUnconditionalDerefs(info, facts, s.Tag)
		invalidateMutatedVars(info, facts, s.Body)

	case *ast.TypeSwitchStmt:
		swFacts := maps.Clone(facts)
		if s.Init != nil {
			updateFactsForSimpleStmt(info, swFacts, s.Init)
		}
		if s.Body != nil {
			scanCaseClauses(ctx, s.Body.List, swFacts)
		}
		if s.Init != nil {
			invalidateMutatedVars(info, facts, s.Init)
		}
		invalidateMutatedVars(info, facts, s.Body)

	case *ast.SelectStmt:
		if s.Body != nil {
			scanCommClauses(ctx, s.Body.List, facts)
		}
		invalidateMutatedVars(info, facts, s.Body)

	case *ast.LabeledStmt:
		// Do not delete a labeled IfStmt directly to avoid leaving a dangling label,
		// and clear dominating facts because control may jump here via goto.
		clear(facts)
		if ifStmt, ok := s.Stmt.(*ast.IfStmt); ok && condHasNilEql(info, ifStmt.Cond) && blockExitsEarly(info, ifStmt.Body) {
			ctx.recordUnsupported("labeled-guard")
		}
		scanNestedStmtGuards(ctx, s.Stmt, facts)

	default:
		updateFactsForSimpleStmt(info, facts, stmt)
	}
}

func updateFactsAfterIf(info *types.Info, facts map[*types.Var]ptrFacts, s *ast.IfStmt) {
	if s.Init != nil {
		updateFactsForSimpleStmt(info, facts, s.Init)
	}
	recordUnconditionalDerefs(info, facts, s.Cond)
	invalidateAddrTakenVars(info, facts, s.Cond)

	bodyExits := blockExitsEarly(info, s.Body)
	elseBlock, elseIsBlock := s.Else.(*ast.BlockStmt)
	elseExits := elseIsBlock && blockExitsEarly(info, elseBlock)

	switch {
	case s.Else == nil && bodyExits:
		applyCondFalseFacts(info, facts, s.Cond)
	case s.Else == nil:
		invalidateMutatedVars(info, facts, s.Body)
	case bodyExits && !elseExits:
		applyCondFalseFacts(info, facts, s.Cond)
		invalidateMutatedVars(info, facts, s.Else)
	case !bodyExits && elseExits:
		applyCondTrueFacts(info, facts, s.Cond)
		invalidateMutatedVars(info, facts, s.Body)
	default:
		invalidateMutatedVars(info, facts, s.Body)
		invalidateMutatedVars(info, facts, s.Else)
	}
}

func scanCaseClauses(ctx *fileGuardCtx, stmts []ast.Stmt, baseFacts map[*types.Var]ptrFacts) {
	for _, stmt := range stmts {
		if cc, ok := stmt.(*ast.CaseClause); ok {
			scanStmtListGuards(ctx, cc.Body, maps.Clone(baseFacts))
		}
	}
}

func scanCommClauses(ctx *fileGuardCtx, stmts []ast.Stmt, baseFacts map[*types.Var]ptrFacts) {
	for _, stmt := range stmts {
		if cc, ok := stmt.(*ast.CommClause); ok {
			scanStmtListGuards(ctx, cc.Body, maps.Clone(baseFacts))
		}
	}
}

func inspectGuardIf(ctx *fileGuardCtx, stmt *ast.IfStmt, trailing []ast.Stmt, facts map[*types.Var]ptrFacts) bool {
	info := ctx.pkg.TypesInfo
	ptrObj, kind, ok := matchGuardIf(info, stmt)
	if !ok {
		return false
	}

	site := GuardSite{
		File:    ctx.relFile,
		Line:    ctx.tf.Line(stmt.Pos()),
		Pointer: ptrObj.Name(),
		Kind:    kind,
	}

	if !hasSubsequentDeref(info, trailing, ptrObj) {
		if hasNonPanickingUse(info, trailing, ptrObj) {
			ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
				Site:   site,
				Reason: "only used in non-panicking operation",
			})
			return true
		}
		if hasClosureOnlyDeref(info, trailing, ptrObj) {
			ctx.recordUnsupported("closure-only-deref")
			return true
		}
		return false
	}

	if reason := classifyGuardIneligibility(info, ptrObj, facts, trailing, ctx.trustedTypes, ctx.pkgNonNilVars); reason != "" {
		ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
			Site:   site,
			Reason: reason,
		})
		return true
	}

	regions := []byteRange{{
		start: ctx.tf.Offset(stmt.Pos()),
		end:   ctx.tf.Offset(stmt.End()),
	}}
	regions = append(regions, unusedImportRanges(ctx.tf, info, ctx.file, stmt)...)

	ctx.targets = append(ctx.targets, guardTarget{
		site:           site,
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
	return nodeHasDeref(info, stmt, target)
}

func nodeHasDeref(info *types.Info, node ast.Node, target *types.Var) bool {
	if node == nil {
		return false
	}
	found := false
	calledSels := make(map[*ast.SelectorExpr]bool)
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
		case *ast.SelectorExpr:
			if !calledSels[x] && isPointerReceiverMethodValue(info, x) {
				return false
			}
		case *ast.RangeStmt:
			if isUnevaluatedRangeExpr(info, x) {
				if nodeHasDeref(info, x.Key, target) || nodeHasDeref(info, x.Body, target) {
					found = true
				}
				return false
			}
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
	case *ast.IndexExpr:
		if !isArrayPointer(target.Type()) {
			return false
		}
		base = x.X
	case *ast.SliceExpr:
		if !isArrayPointer(target.Type()) {
			return false
		}
		base = x.X
	case *ast.RangeStmt:
		arr, ok := arrayPointerElem(target.Type())
		if !ok || arr.Len() == 0 || x.Value == nil || isBlankIdent(x.Value) {
			return false
		}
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
	matched := matchDeletionFindings(baseline, diff, target)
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

func matchDeletionFindings(baseline Report, diff DiffReport, target guardTarget) []Finding {
	baselineLocs := make(map[findingLocation]struct{}, len(baseline.Findings))
	for _, bf := range baseline.Findings {
		normFile, ok := normalizeTargetFile(bf.File, target)
		if !ok {
			continue
		}
		baselineLocs[findingLocation{
			file:   normFile,
			line:   bf.Line,
			col:    bf.Col,
			target: extractDiagnosticTarget(bf.Message),
		}] = struct{}{}
	}

	var matched []Finding
	for _, f := range diff.Added {
		normFile, ok := normalizeTargetFile(f.File, target)
		if !ok {
			continue
		}
		loc := findingLocation{
			file:   normFile,
			line:   f.Line,
			col:    f.Col,
			target: extractDiagnosticTarget(f.Message),
		}
		if _, existed := baselineLocs[loc]; existed {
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
		f.File = normFile
		matched = append(matched, f)
	}
	return matched
}

// extractDiagnosticTarget extracts the first double-quoted identifier or path
// (for example, "req" or "req.User") from a nilguard diagnostic message.
func extractDiagnosticTarget(msg string) string {
	start := strings.IndexByte(msg, '"')
	if start < 0 {
		return ""
	}
	rest := msg[start+1:]
	end := strings.IndexByte(rest, '"')
	if end <= 0 {
		return ""
	}
	return rest[:end]
}

func normalizeTargetFile(file string, target guardTarget) (string, bool) {
	slash := filepath.ToSlash(filepath.Clean(file))
	targetSite := filepath.ToSlash(filepath.Clean(target.site.File))
	if slash == targetSite || (target.baseFile != "" && slash == target.baseFile) {
		return targetSite, true
	}
	return "", false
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

func sortIneligibleGuards(guards []IneligibleGuard) {
	slices.SortFunc(guards, func(a, b IneligibleGuard) int {
		if c := cmp.Compare(a.Site.File, b.Site.File); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Site.Line, b.Site.Line); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Site.Pointer, b.Site.Pointer); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Site.Kind, b.Site.Kind); c != 0 {
			return c
		}
		return cmp.Compare(a.Reason, b.Reason)
	})
}
