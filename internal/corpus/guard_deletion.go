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
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/packages"
)

// GuardSite identifies a nil guard (bare pointer, stable field/index path up to
// depth 3, or map) eligible for deletion recall evaluation.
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
// redundant guards, suppressed uses, baseline-reported uses, and non-panicking
// uses) and out-of-scope unsupported guards (compound conditions, paths deeper
// than depth 3, non-stable paths, closure-only derefs, etc.) are reported
// separately and excluded from TotalGuards and RecallRate.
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
	matchTargets   []string
	prefixTargets  []string
	postUses       []guardUseLoc
	absFile        string
	baseFile       string
	pkgDir         string
	funcEndLine    int
	nestedLitSpans []posSpan
	condStart      int
	condEnd        int
}

func (t guardTarget) matchesDiagTarget(diagTarget string) bool {
	if diagTarget == "" {
		return false
	}
	if len(t.matchTargets) > 0 {
		return slices.Contains(t.matchTargets, diagTarget)
	}
	return diagTarget == t.site.Pointer
}

func (t guardTarget) matchesBaselineMaskTarget(diagTarget string) bool {
	if t.matchesDiagTarget(diagTarget) {
		return true
	}
	return slices.Contains(t.prefixTargets, diagTarget)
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
	disableNoLint       bool
	noLint              *fileNoLintTracker
	paths               *pathTable
	funcScope           *funcScopeInfo
	activeLoops         map[ast.Node]bool
	funcSuppressed      bool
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

type findingLocation struct {
	file   string
	line   int
	col    int
	target string
}

// FindGuards locates standalone nil-guard IfStmts of the form
// `if x == nil { return ... }` or `if x == nil { panic(...) }` (bare pointers,
// stable field/index paths up to depth 3, and maps) in non-test, non-generated
// Go files under dir that are eligible for Gate 4 deletion recall evaluation.
func FindGuards(dir string) ([]GuardSite, error) {
	targets, _, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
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
// an unmodified baseline analysis per package, mutates each guard condition to
// `false` in memory via packages.Config.Overlay, and reports how many deleted
// guards produce newly added diagnostics.
//
// Gate 4 guard-deletion recall always executes with Strict: true (overriding
// cfg.Strict when false) so analyzer findings match strict-mode eligibility.
func RunGuardDeletion(dir string, cfg nilguard.Config) (RecallReport, error) {
	return RunGuardDeletionPackages(dir, []string{"./..."}, cfg)
}

// RunGuardDeletionPackages locates every eligible GuardSite in packages
// matching patterns under dir, runs an unmodified baseline analysis per
// package, mutates each guard condition to `false` in memory via
// packages.Config.Overlay, and reports recall over eligible guards alongside
// excluded ineligible and unsupported guards.
//
// Gate 4 guard-deletion recall always executes with Strict: true (overriding
// cfg.Strict when false) so analyzer findings match strict-mode eligibility.
func RunGuardDeletionPackages(dir string, patterns []string, cfg nilguard.Config) (RecallReport, error) {
	return runGuardDeletionPackages(dir, patterns, cfg, nilguard.NewAnalyzer)
}

func runGuardDeletionPackages(
	dir string,
	patterns []string,
	cfg nilguard.Config,
	newAnalyzer func(nilguard.Config) (*analysis.Analyzer, error),
) (RecallReport, error) {
	cleanPatterns, err := validatePatterns(patterns)
	if err != nil {
		return RecallReport{}, err
	}
	if err := cfg.Validate(); err != nil {
		return RecallReport{}, fmt.Errorf("invalid config: %w", err)
	}

	strictCfg := cfg
	strictCfg.Strict = true

	analyzer, err := newAnalyzer(strictCfg)
	if err != nil {
		return RecallReport{}, fmt.Errorf("create analyzer: %w", err)
	}

	targets, ineligible, unsupportedByReason, err := findGuardTargets(dir, cleanPatterns, strictCfg)
	if err != nil {
		return RecallReport{}, err
	}

	unsupportedTotal := 0
	for _, n := range unsupportedByReason {
		unsupportedTotal += n
	}

	baselines := make(map[string]Report)
	sources := make(map[string][]byte)

	eligibleTargets := make([]guardTarget, 0, len(targets))
	for _, target := range targets {
		baseline, err := loadBaseline(baselines, target.pkgDir, strictCfg, analyzer)
		if err != nil {
			return RecallReport{}, err
		}
		if allPostUsesReportedInBaseline(baseline, target) {
			ineligible = append(ineligible, IneligibleGuard{
				Site:   target.site,
				Reason: "already reported in baseline",
			})
			continue
		}
		eligibleTargets = append(eligibleTargets, target)
	}
	sortIneligibleGuards(ineligible)

	report := RecallReport{
		TotalGuards:         len(eligibleTargets),
		Ineligible:          len(ineligible),
		Unsupported:         unsupportedTotal,
		Results:             make([]DeletionResult, 0, len(eligibleTargets)),
		IneligibleGuards:    ineligible,
		UnsupportedByReason: unsupportedByReason,
	}

	for _, target := range eligibleTargets {
		baseline := baselines[target.pkgDir]
		src, err := loadSource(sources, target.absFile)
		if err != nil {
			return RecallReport{}, err
		}

		res := evaluateGuardDeletion(target, src, baseline, strictCfg, analyzer)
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

func loadBaseline(
	cache map[string]Report,
	pkgDir string,
	cfg nilguard.Config,
	analyzer *analysis.Analyzer,
) (Report, error) {
	if rep, ok := cache[pkgDir]; ok {
		return rep, nil
	}
	rep, err := analyzePackagesWithAnalyzer(pkgDir, []string{"."}, cfg, nil, analyzer)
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

// allPostUsesReportedInBaseline reports whether every unprotected post-guard
// dereference/write of target already has a baseline diagnostic for target (or
// an outer pointer prefix masking target via chain deduplication).
func allPostUsesReportedInBaseline(baseline Report, target guardTarget) bool {
	if len(target.postUses) == 0 || len(baseline.Findings) == 0 {
		return false
	}
	type lineCol struct {
		line int
		col  int
	}
	covered := make(map[lineCol]bool)
	for _, bf := range baseline.Findings {
		if _, ok := normalizeTargetFile(bf.File, target); !ok {
			continue
		}
		diagTarget := extractDiagnosticTarget(bf.Message)
		if !target.matchesBaselineMaskTarget(diagTarget) {
			continue
		}
		covered[lineCol{line: bf.Line, col: bf.Col}] = true
	}
	if len(covered) == 0 {
		return false
	}
	for _, use := range target.postUses {
		if covered[lineCol{line: use.line, col: use.col}] {
			continue
		}
		if use.altCol > 0 && covered[lineCol{line: use.line, col: use.altCol}] {
			continue
		}
		return false
	}
	return true
}

func findGuardTargets(
	dir string,
	patterns []string,
	cfg nilguard.Config,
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

	trusted := buildTrustedTypeSet(cfg.TrustedTypes)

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
			if f == nil || (!cfg.IncludeGenerated && ast.IsGenerated(f)) {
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
			fileTargets, fileIneligible, fileUnsupported := scanFileGuards(
				pkg, f, tf, rootDir, trusted, pkgNonNilVars, cfg.DisableNoLint,
			)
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
	disableNoLint bool,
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
		disableNoLint:       disableNoLint,
		noLint:              buildFileNoLintTracker(tf, f),
		paths:               newPathTable(),
		activeLoops:         make(map[ast.Node]bool),
		unsupportedByReason: make(map[string]int),
	}

	for _, decl := range f.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if d.Body == nil {
				continue
			}
			scanFuncDecl(ctx, d)
		case *ast.GenDecl:
			if d.Tok != token.VAR {
				continue
			}
			for _, spec := range d.Specs {
				if vs, ok := spec.(*ast.ValueSpec); ok {
					for _, val := range vs.Values {
						scanExprFuncLits(ctx, val, nil)
					}
				}
			}
		}
	}

	return ctx.targets, ctx.ineligible, ctx.unsupportedByReason
}

func scanFuncDecl(ctx *fileGuardCtx, fn *ast.FuncDecl) {
	ctx.funcScope = collectFuncScopeInfo(ctx.pkg.TypesInfo, ctx.file, fn.Type, fn.Body, nil)
	ctx.funcSuppressed = ctx.noLint.hasFunc(fn)
	ctx.funcEndLine = ctx.tf.Line(fn.Body.Rbrace)
	ctx.nestedLitSpans = collectNestedFuncLitSpans(ctx.tf, fn.Body)
	clear(ctx.activeLoops)

	initFacts := make(map[pathID]ptrFacts)
	seedNamedResultNilEvidence(ctx, fn.Type, initFacts)
	scanStmtListGuards(ctx, fn.Body.List, initFacts)
	ctx.funcScope = nil
}

func scanExprFuncLits(ctx *fileGuardCtx, node ast.Node, enclosingFacts map[pathID]ptrFacts) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		lit, ok := n.(*ast.FuncLit)
		if !ok {
			return true
		}
		scanFuncLit(ctx, lit, enclosingFacts)
		return false
	})
}

func scanFuncLit(ctx *fileGuardCtx, lit *ast.FuncLit, enclosingFacts map[pathID]ptrFacts) {
	if lit == nil || lit.Body == nil {
		return
	}
	childFacts := seedClosureFacts(ctx, lit, enclosingFacts)

	savedScope := ctx.funcScope
	savedSuppressed := ctx.funcSuppressed
	savedEndLine := ctx.funcEndLine
	savedSpans := ctx.nestedLitSpans
	savedLoops := ctx.activeLoops

	ctx.funcScope = collectFuncScopeInfo(ctx.pkg.TypesInfo, ctx.file, lit.Type, lit.Body, savedScope)
	ctx.funcSuppressed = ctx.noLint.hasFunc(lit)
	ctx.funcEndLine = ctx.tf.Line(lit.Body.Rbrace)
	ctx.nestedLitSpans = collectNestedFuncLitSpans(ctx.tf, lit.Body)
	ctx.activeLoops = make(map[ast.Node]bool)

	scanStmtListGuards(ctx, lit.Body.List, childFacts)

	ctx.funcScope = savedScope
	ctx.funcSuppressed = savedSuppressed
	ctx.funcEndLine = savedEndLine
	ctx.nestedLitSpans = savedSpans
	ctx.activeLoops = savedLoops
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

func scanStmtListGuards(ctx *fileGuardCtx, stmts []ast.Stmt, facts map[pathID]ptrFacts) {
	info := ctx.pkg.TypesInfo
	for i, stmt := range stmts {
		if ifStmt, ok := stmt.(*ast.IfStmt); ok {
			if inspectGuardIf(ctx, ifStmt, stmts[i+1:], facts) {
				// Scan any closures inside the guard body with branch-true facts,
				// then advance facts past the guard (including any outer prefix
				// dereferenced while evaluating ifStmt.Cond).
				thenFacts := maps.Clone(facts)
				applyCondTrueFacts(ctx, thenFacts, ifStmt.Cond)
				scanExprFuncLits(ctx, ifStmt.Body, thenFacts)

				recordUnconditionalDerefs(ctx, facts, ifStmt.Cond)
				applyCondFalseFacts(ctx, facts, ifStmt.Cond)
				continue
			}
			if reason := classifyUnsupportedGuard(info, ifStmt); reason != "" {
				ctx.recordUnsupported(reason)
			}
		}
		scanNestedStmtGuards(ctx, stmt, facts)
	}
}

func scanNestedStmtGuards(ctx *fileGuardCtx, stmt ast.Stmt, facts map[pathID]ptrFacts) {
	info := ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.IfStmt:
		initFacts := maps.Clone(facts)
		if s.Init != nil {
			updateFactsForSimpleStmt(ctx, initFacts, s.Init)
		}
		scanExprFuncLits(ctx, s.Cond, initFacts)
		recordUnconditionalDerefs(ctx, initFacts, s.Cond)
		invalidateAddrTakenVars(ctx, initFacts, s.Cond, false)

		if s.Body != nil {
			thenFacts := maps.Clone(initFacts)
			applyCondTrueFacts(ctx, thenFacts, s.Cond)
			scanStmtListGuards(ctx, s.Body.List, thenFacts)
		}
		// Never treat an `else if` as a standalone guard; only scan inside its branches.
		if s.Else != nil {
			elseFacts := maps.Clone(initFacts)
			applyCondFalseFacts(ctx, elseFacts, s.Cond)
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

		updateFactsAfterIf(ctx, facts, s)

	case *ast.BlockStmt:
		blockFacts := maps.Clone(facts)
		scanStmtListGuards(ctx, s.List, blockFacts)
		invalidateMutatedVars(ctx, facts, s)

	case *ast.ForStmt:
		scanForStmtGuards(ctx, s, facts)

	case *ast.RangeStmt:
		scanRangeStmtGuards(ctx, s, facts)

	case *ast.SwitchStmt:
		swFacts := maps.Clone(facts)
		if s.Init != nil {
			updateFactsForSimpleStmt(ctx, swFacts, s.Init)
		}
		scanExprFuncLits(ctx, s.Tag, swFacts)
		recordUnconditionalDerefs(ctx, swFacts, s.Tag)
		invalidateAddrTakenVars(ctx, swFacts, s.Tag, false)
		if s.Body != nil {
			scanCaseClauses(ctx, s.Body.List, swFacts)
		}
		if s.Init != nil {
			invalidateMutatedVars(ctx, facts, s.Init)
		}
		recordUnconditionalDerefs(ctx, facts, s.Tag)
		invalidateMutatedVars(ctx, facts, s.Body)

	case *ast.TypeSwitchStmt:
		swFacts := maps.Clone(facts)
		if s.Init != nil {
			updateFactsForSimpleStmt(ctx, swFacts, s.Init)
		}
		if s.Assign != nil {
			updateFactsForSimpleStmt(ctx, swFacts, s.Assign)
		}
		if s.Body != nil {
			scanCaseClauses(ctx, s.Body.List, swFacts)
		}
		if s.Init != nil {
			invalidateMutatedVars(ctx, facts, s.Init)
		}
		if s.Assign != nil {
			recordTypeSwitchAssignDerefs(ctx, facts, s.Assign)
			invalidateMutatedVars(ctx, facts, s.Assign)
		}
		invalidateMutatedVars(ctx, facts, s.Body)

	case *ast.SelectStmt:
		if s.Body != nil {
			scanCommClauses(ctx, s.Body.List, facts)
		}
		invalidateMutatedVars(ctx, facts, s.Body)

	case *ast.LabeledStmt:
		// Do not delete a labeled IfStmt directly to avoid leaving a dangling label,
		// and clear dominating facts because control may jump here via goto.
		clear(facts)
		if ifStmt, ok := s.Stmt.(*ast.IfStmt); ok && condHasNilEql(info, ifStmt.Cond) && blockExitsEarly(info, ifStmt.Body) {
			ctx.recordUnsupported("labeled-guard")
		}
		scanNestedStmtGuards(ctx, s.Stmt, facts)

	default:
		updateFactsForSimpleStmt(ctx, facts, stmt)
	}
}

func scanForStmtGuards(ctx *fileGuardCtx, s *ast.ForStmt, facts map[pathID]ptrFacts) {
	loopFacts := maps.Clone(facts)
	if s.Init != nil {
		updateFactsForSimpleStmt(ctx, loopFacts, s.Init)
	}
	invalidateMutatedVars(ctx, loopFacts, s.Cond)
	invalidateMutatedVars(ctx, loopFacts, s.Post)
	invalidateMutatedVars(ctx, loopFacts, s.Body)
	// s.Cond executes unconditionally before entering every iteration of s.Body.
	recordUnconditionalDerefs(ctx, loopFacts, s.Cond)
	invalidateAddrTakenVars(ctx, loopFacts, s.Cond, false)
	applyCondTrueFacts(ctx, loopFacts, s.Cond)

	ctx.activeLoops[s] = true
	scanExprFuncLits(ctx, s.Cond, loopFacts)
	if s.Body != nil {
		scanStmtListGuards(ctx, s.Body.List, loopFacts)
	}
	if s.Post != nil {
		scanExprFuncLits(ctx, s.Post, loopFacts)
	}
	delete(ctx.activeLoops, s)

	if s.Init != nil {
		invalidateMutatedVars(ctx, facts, s.Init)
	}
	recordUnconditionalDerefs(ctx, facts, s.Cond)
	invalidateAddrTakenVars(ctx, facts, s.Cond, false)
	invalidateMutatedVars(ctx, facts, s.Cond)
	invalidateMutatedVars(ctx, facts, s.Post)
	invalidateMutatedVars(ctx, facts, s.Body)
}

func scanRangeStmtGuards(ctx *fileGuardCtx, s *ast.RangeStmt, facts map[pathID]ptrFacts) {
	info := ctx.pkg.TypesInfo
	scanExprFuncLits(ctx, s.X, facts)
	if !isUnevaluatedRangeExpr(info, s) {
		recordUnconditionalDerefs(ctx, facts, s.X)
		invalidateAddrTakenVars(ctx, facts, s.X, false)
		if gp, st := resolveGuardPath(info, s.X); st == pathOK && !gp.isMap && isPanickingArrayRange(info, s, gp) {
			markPathDereferenced(ctx, facts, gp)
		}
	}

	loopFacts := maps.Clone(facts)
	invalidateMutatedVars(ctx, loopFacts, s)
	ctx.activeLoops[s] = true
	if s.Body != nil {
		scanStmtListGuards(ctx, s.Body.List, loopFacts)
	}
	delete(ctx.activeLoops, s)
	invalidateMutatedVars(ctx, facts, s)
}

func recordTypeSwitchAssignDerefs(ctx *fileGuardCtx, facts map[pathID]ptrFacts, assign ast.Stmt) {
	switch a := assign.(type) {
	case *ast.ExprStmt:
		recordUnconditionalDerefs(ctx, facts, a.X)
		invalidateAddrTakenVars(ctx, facts, a.X, false)
	case *ast.AssignStmt:
		for _, rhs := range a.Rhs {
			recordUnconditionalDerefs(ctx, facts, rhs)
			invalidateAddrTakenVars(ctx, facts, rhs, false)
		}
	}
}

func updateFactsAfterIf(ctx *fileGuardCtx, facts map[pathID]ptrFacts, s *ast.IfStmt) {
	info := ctx.pkg.TypesInfo
	if s.Init != nil {
		updateFactsForSimpleStmt(ctx, facts, s.Init)
	}
	recordUnconditionalDerefs(ctx, facts, s.Cond)
	invalidateAddrTakenVars(ctx, facts, s.Cond, false)

	bodyExits := blockExitsEarly(info, s.Body)
	elseBlock, elseIsBlock := s.Else.(*ast.BlockStmt)
	elseExits := elseIsBlock && blockExitsEarly(info, elseBlock)

	switch {
	case s.Else == nil && bodyExits:
		applyCondFalseFacts(ctx, facts, s.Cond)
	case s.Else == nil:
		invalidateMutatedVars(ctx, facts, s.Body)
	case bodyExits && !elseExits:
		applyCondFalseFacts(ctx, facts, s.Cond)
		invalidateMutatedVars(ctx, facts, s.Else)
	case !bodyExits && elseExits:
		applyCondTrueFacts(ctx, facts, s.Cond)
		invalidateMutatedVars(ctx, facts, s.Body)
	default:
		invalidateMutatedVars(ctx, facts, s.Body)
		invalidateMutatedVars(ctx, facts, s.Else)
	}
}

func scanCaseClauses(ctx *fileGuardCtx, stmts []ast.Stmt, baseFacts map[pathID]ptrFacts) {
	for _, stmt := range stmts {
		if cc, ok := stmt.(*ast.CaseClause); ok {
			for _, expr := range cc.List {
				scanExprFuncLits(ctx, expr, baseFacts)
			}
			scanStmtListGuards(ctx, cc.Body, maps.Clone(baseFacts))
		}
	}
}

func scanCommClauses(ctx *fileGuardCtx, stmts []ast.Stmt, baseFacts map[pathID]ptrFacts) {
	for _, stmt := range stmts {
		if cc, ok := stmt.(*ast.CommClause); ok {
			commFacts := maps.Clone(baseFacts)
			if cc.Comm != nil {
				updateFactsForSimpleStmt(ctx, commFacts, cc.Comm)
			}
			scanStmtListGuards(ctx, cc.Body, commFacts)
		}
	}
}

func inspectGuardIf(ctx *fileGuardCtx, stmt *ast.IfStmt, trailing []ast.Stmt, facts map[pathID]ptrFacts) bool {
	info := ctx.pkg.TypesInfo
	targetPath, kind, ok := matchGuardIf(info, stmt)
	if !ok {
		return false
	}

	site := GuardSite{
		File:    ctx.relFile,
		Line:    ctx.tf.Line(stmt.Pos()),
		Pointer: targetPath.display,
		Kind:    kind,
	}

	if !hasSubsequentUse(info, trailing, targetPath) {
		if hasNonPanickingUse(info, trailing, targetPath) {
			ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
				Site:   site,
				Reason: "only used in non-panicking operation",
			})
			return true
		}
		if hasClosureOnlyUse(info, trailing, targetPath) {
			ctx.recordUnsupported("closure-only-deref")
			return true
		}
		return false
	}

	postUses := collectPostGuardUses(ctx, trailing, targetPath)
	if reason := classifyGuardIneligibility(ctx, targetPath, facts, trailing, postUses); reason != "" {
		ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
			Site:   site,
			Reason: reason,
		})
		return true
	}

	ctx.targets = append(ctx.targets, guardTarget{
		site:           site,
		matchTargets:   targetPath.matchTargets(),
		prefixTargets:  targetPath.prefixTargetNames(),
		postUses:       postUses,
		absFile:        ctx.absFile,
		baseFile:       ctx.baseFile,
		pkgDir:         ctx.pkgDir,
		funcEndLine:    ctx.funcEndLine,
		nestedLitSpans: slices.Clone(ctx.nestedLitSpans),
		condStart:      ctx.tf.Offset(stmt.Cond.Pos()),
		condEnd:        ctx.tf.Offset(stmt.Cond.End()),
	})
	return true
}

func matchGuardIf(info *types.Info, stmt *ast.IfStmt) (guardPath, string, bool) {
	if stmt == nil || stmt.Init != nil || stmt.Else != nil {
		return guardPath{}, "", false
	}

	bin, ok := unwrapParens(stmt.Cond).(*ast.BinaryExpr)
	if !ok || bin.Op != token.EQL {
		return guardPath{}, "", false
	}

	other := otherSideOfNil(info, bin)
	if other == nil {
		return guardPath{}, "", false
	}
	gp, status := resolveGuardPath(info, other)
	if status != pathOK {
		return guardPath{}, "", false
	}

	kind := guardExitKind(info, stmt.Body)
	if kind == "" {
		return guardPath{}, "", false
	}
	return gp, kind, true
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

func hasSubsequentUse(info *types.Info, trailing []ast.Stmt, target guardPath) bool {
	for _, stmt := range trailing {
		if stmtHasUse(info, stmt, target) {
			return true
		}
	}
	return false
}

func stmtHasUse(info *types.Info, stmt ast.Stmt, target guardPath) bool {
	return nodeHasUse(info, stmt, target)
}

func nodeHasUse(info *types.Info, node ast.Node, target guardPath) bool {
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
		case *ast.RangeStmt:
			if isUnevaluatedRangeExpr(info, x) {
				if nodeHasUse(info, x.Key, target) || nodeHasUse(info, x.Body, target) {
					found = true
				}
				return false
			}
		}
		if isUseOfPath(info, n, target, calledSels) {
			found = true
			return false
		}
		return true
	})
	return found
}

func isUseOfPath(info *types.Info, n ast.Node, target guardPath, calledSels map[*ast.SelectorExpr]bool) bool {
	if target.isMap {
		return isMapWriteOfPath(info, n, target)
	}
	switch x := n.(type) {
	case *ast.StarExpr:
		return exprMatchesPath(info, x.X, target)
	case *ast.SelectorExpr:
		for _, ev := range selectorDerefs(info, x, calledSels[x]) {
			if ev.path.equal(target) {
				return true
			}
		}
		return false
	case *ast.IndexExpr:
		return isArrayPointer(target.typ) && exprMatchesPath(info, x.X, target)
	case *ast.SliceExpr:
		return isArrayPointer(target.typ) && exprMatchesPath(info, x.X, target)
	case *ast.RangeStmt:
		return isPanickingArrayRange(info, x, target)
	default:
		return false
	}
}

func isMapWriteOfPath(info *types.Info, n ast.Node, target guardPath) bool {
	switch x := n.(type) {
	case *ast.AssignStmt:
		for _, lhs := range x.Lhs {
			if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok && exprMatchesPath(info, idx.X, target) {
				return true
			}
		}
	case *ast.IncDecStmt:
		if idx, ok := unwrapParens(x.X).(*ast.IndexExpr); ok && exprMatchesPath(info, idx.X, target) {
			return true
		}
	}
	return false
}

func isPointerVar(info *types.Info, expr ast.Expr) (*types.Var, bool) {
	id, ok := expr.(*ast.Ident)
	if !ok {
		return nil, false
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || !isPointerType(v.Type()) {
		return nil, false
	}
	return v, true
}

func isPtrOrMapVar(info *types.Info, expr ast.Expr) (*types.Var, bool) {
	id, ok := expr.(*ast.Ident)
	if !ok {
		return nil, false
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || !isPtrOrMapType(v.Type()) {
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

func evaluateGuardDeletion(
	target guardTarget,
	src []byte,
	baseline Report,
	cfg nilguard.Config,
	analyzer *analysis.Analyzer,
) DeletionResult {
	res := DeletionResult{Site: target.site}

	mutated := replaceCondWithFalse(src, target.condStart, target.condEnd)
	overlay := map[string][]byte{target.absFile: mutated}

	report, err := analyzePackagesWithAnalyzer(target.pkgDir, []string{"."}, cfg, overlay, analyzer)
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

// replaceCondWithFalse overwrites only src[condStart:condEnd] with space-padded
// "false" so variables and imports referenced in the guard body remain used
// while preserving exact line numbers and column offsets throughout the file.
func replaceCondWithFalse(src []byte, condStart, condEnd int) []byte {
	const repl = "false"
	start := max(0, condStart)
	end := min(len(src), condEnd)
	if start >= end {
		return slices.Clone(src)
	}

	region := src[start:end]
	lastNL := strings.LastIndexByte(string(region), '\n')
	if lastNL < 0 {
		// Single-line condition (`x == nil` is always >= 6 bytes >= len("false")).
		out := slices.Clone(src)
		if end-start >= len(repl) {
			copy(out[start:], repl)
			for i := start + len(repl); i < end; i++ {
				out[i] = ' '
			}
			return out
		}
		var b []byte
		b = append(b, src[:start]...)
		b = append(b, repl...)
		b = append(b, src[end:]...)
		return b
	}

	// Multi-line condition: blank non-newline bytes on earlier lines and place
	// "false" on the final line so Go does not insert an automatic semicolon
	// between "false" and the opening '{'.
	lastLineStart := start + lastNL + 1
	lastLineLen := end - lastLineStart
	if lastLineLen >= len(repl) {
		out := slices.Clone(src)
		for i := start; i < lastLineStart; i++ {
			if out[i] != '\n' && out[i] != '\r' {
				out[i] = ' '
			}
		}
		copy(out[lastLineStart:], repl)
		for i := lastLineStart + len(repl); i < end; i++ {
			out[i] = ' '
		}
		return out
	}

	out := make([]byte, 0, len(src)+len(repl))
	out = append(out, src[:start]...)
	for i := start; i < lastLineStart; i++ {
		if src[i] == '\n' || src[i] == '\r' {
			out = append(out, src[i])
		} else {
			out = append(out, ' ')
		}
	}
	out = append(out, repl...)
	out = append(out, src[end:]...)
	return out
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
		diagTarget := extractDiagnosticTarget(f.Message)
		loc := findingLocation{
			file:   normFile,
			line:   f.Line,
			col:    f.Col,
			target: diagTarget,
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
		if !matchesGuardTarget(f.Message, diagTarget, target) {
			continue
		}
		f.File = normFile
		matched = append(matched, f)
	}
	return matched
}

func matchesGuardTarget(msg, diagTarget string, target guardTarget) bool {
	if diagTarget != "" {
		return target.matchesDiagTarget(diagTarget)
	}
	return strings.Contains(msg, fmt.Sprintf("%q", target.site.Pointer))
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
