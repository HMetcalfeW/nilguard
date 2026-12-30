package corpus

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/HMetcalfeW/nilguard"
	internalanalyzer "github.com/HMetcalfeW/nilguard/internal/analyzer"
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
	Site             GuardSite
	Detected         bool
	BaselineConflict bool
	Diagnostics      []Finding
	Err              error
}

// RecallReport summarizes guard-deletion recall across a target directory.
// Ineligible guards (trusted types, non-nil origins, error-guarded calls,
// redundant guards, suppressed uses, expected baseline-reported uses, and
// non-panicking uses) and out-of-scope unsupported guards (compound conditions,
// paths deeper than depth 3, non-stable paths, closure-only derefs, etc.) are
// reported separately and excluded from TotalGuards and RecallRate.
//
// BaselineConflicts counts eligible guards whose post-guard uses were already
// reported by the analyzer on the unmodified baseline despite no post-guard
// invalidation (preventing a faulty analyzer from shrinking its denominator).
type RecallReport struct {
	TotalGuards         int
	Detected            int
	Missed              int
	Errors              int
	BaselineConflicts   int
	Ineligible          int
	Unsupported         int
	RecallRate          float64
	Results             []DeletionResult
	IneligibleGuards    []IneligibleGuard
	IneligibleByReason  map[string]int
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

func (s posSpan) strictlyInside(outer posSpan) bool {
	if s == outer {
		return false
	}
	return outer.contains(s.startLine, s.startCol) && outer.contains(s.endLine, s.endCol)
}

type guardTarget struct {
	site              GuardSite
	guardSpan         posSpan
	guardStmt         *ast.IfStmt
	guardRootVars     []*types.Var
	guardMatchTargets []string
	matchTargets      []string
	prefixTargets     []string
	postUses          []guardUseLoc
	basePkg           *packages.Package
	absFile           string
	baseFile          string
	pkgDir            string
	funcEndLine       int
	nestedLitSpans    []posSpan
	allowedLitSpans   []posSpan
	condStart         int
	condEnd           int
	bodyLbraceOffset  int
	keepAliveVars     []string
}

func (t guardTarget) allPostUsesInvalidated() bool {
	if len(t.postUses) == 0 {
		return false
	}
	hasUnsuppressed := false
	for _, u := range t.postUses {
		if u.suppressed {
			continue
		}
		hasUnsuppressed = true
		if !u.invalidated {
			return false
		}
	}
	return hasUnsuppressed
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

func (t guardTarget) matchesGuardSiteTarget(diagTarget string) bool {
	if len(t.guardMatchTargets) > 0 {
		return diagTarget != "" && slices.Contains(t.guardMatchTargets, diagTarget)
	}
	return t.matchesDiagTarget(diagTarget)
}

func (t guardTarget) matchesGuardSiteFinding(line, col int, diagTarget string) bool {
	if !t.matchesGuardSiteTarget(diagTarget) {
		return false
	}
	if t.guardStmt == nil || t.basePkg == nil || t.basePkg.Fset == nil || t.basePkg.TypesInfo == nil || len(t.guardRootVars) == 0 {
		return true
	}
	vars := resolveGuardSiteRootVars(t.basePkg.Fset, t.basePkg.TypesInfo, t.guardStmt, line, col, diagTarget)
	if len(vars) == 0 {
		return true
	}
	for _, v := range vars {
		if slices.Contains(t.guardRootVars, v) {
			return true
		}
	}
	return false
}

func diagTargetRootName(diagTarget string) string {
	if i := strings.IndexAny(diagTarget, ".["); i >= 0 {
		return diagTarget[:i]
	}
	return diagTarget
}

func resolveExprRootVar(info *types.Info, expr ast.Expr) *types.Var {
	if info == nil || expr == nil {
		return nil
	}
	for expr != nil {
		switch e := expr.(type) {
		case *ast.ParenExpr:
			expr = e.X
		case *ast.StarExpr:
			expr = e.X
		case *ast.UnaryExpr:
			expr = e.X
		case *ast.SelectorExpr:
			expr = e.X
		case *ast.IndexExpr:
			expr = e.X
		case *ast.SliceExpr:
			expr = e.X
		case *ast.TypeAssertExpr:
			expr = e.X
		case *ast.BinaryExpr:
			if other := otherSideOfNil(info, e); other != nil {
				expr = other
			} else {
				expr = e.X
			}
		case *ast.CallExpr:
			if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
				expr = e.Args[0]
			} else {
				expr = e.Fun
			}
		case *ast.Ident:
			if v, ok := info.ObjectOf(e).(*types.Var); ok {
				return v
			}
			return nil
		default:
			return nil
		}
	}
	return nil
}

func resolveGuardSiteRootVars(
	fset *token.FileSet,
	info *types.Info,
	guardStmt *ast.IfStmt,
	line, col int,
	diagTarget string,
) []*types.Var {
	if fset == nil || info == nil || guardStmt == nil || line <= 0 {
		return nil
	}
	var out []*types.Var
	add := func(v *types.Var) {
		if v != nil && !slices.Contains(out, v) {
			out = append(out, v)
		}
	}
	wantRootName := diagTargetRootName(diagTarget)
	ast.Inspect(guardStmt, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		expr, ok := n.(ast.Expr)
		if !ok {
			return true
		}
		if col > 0 {
			if sel, isSel := expr.(*ast.SelectorExpr); isSel && sel.Sel != nil {
				sp := fset.Position(sel.Sel.Pos())
				if sp.Line == line && sp.Column == col {
					add(resolveExprRootVar(info, sel.X))
				}
			}
			p := fset.Position(expr.Pos())
			if p.Line == line && p.Column == col {
				add(resolveExprRootVar(info, expr))
			}
			return true
		}
		p := fset.Position(expr.Pos())
		if p.Line == line {
			if v := resolveExprRootVar(info, expr); v != nil && (wantRootName == "" || v.Name() == wantRootName) {
				add(v)
			}
		}
		return true
	})
	return out
}

func (t guardTarget) inGuardSpan(line, col int) bool {
	if t.guardSpan.startLine > 0 {
		if col > 0 {
			return t.guardSpan.contains(line, col)
		}
		return line >= t.guardSpan.startLine && line <= t.guardSpan.endLine
	}
	return t.site.Line > 0 && line == t.site.Line
}

type loopBreakCollector struct {
	breakFacts []map[pathID]ptrFacts
}

type breakTarget struct {
	label     string
	collector *loopBreakCollector
}

type enclosingFrameKind uint8

const (
	frameTrailing enclosingFrameKind = iota
	frameIfBranch
	frameSwitchCase
	frameSelectCase
	frameFallthrough
	frameLoop
)

type enclosingFrame struct {
	kind          enclosingFrameKind
	label         string
	stmts         []ast.Stmt
	ifStmt        *ast.IfStmt
	inThen        bool
	entryFacts    map[pathID]ptrFacts
	switchNode    ast.Node
	caseIdx       int
	caseClauses   []ast.Stmt
	caseEntries   map[int]map[pathID]ptrFacts
	swBaseFacts   map[pathID]ptrFacts
	swRemaining   map[pathID]ptrFacts
	swTag         ast.Expr
	refineConds   bool
	selectStmt    *ast.SelectStmt
	commIdx       int
	selBaseFacts  map[pathID]ptrFacts
	loopNode      ast.Node
	preLoopFacts  map[pathID]ptrFacts
	loopHeadFacts map[pathID]ptrFacts
}

type syncIIFECaller struct {
	lit      *ast.FuncLit
	callArgs []ast.Expr
	frames   []enclosingFrame
}

type fileGuardCtx struct {
	pkg                    *packages.Package
	file                   *ast.File
	tf                     *token.File
	relFile                string
	absFile                string
	baseFile               string
	pkgDir                 string
	trustedTypes           map[string]bool
	pkgNonNilVars          map[*types.Var]string
	pkgNilEvidenceVars     map[*types.Var]bool
	pkgFuncRecovers        map[*types.Func]bool
	pkgNilSafeMethods      map[*types.Func]bool
	disableNoLint          bool
	noLint                 *fileNoLintTracker
	paths                  *pathTable
	funcScope              *funcScopeInfo
	deferEnclosingScope    *funcScopeInfo
	activeLoops            map[ast.Node]bool
	breakStack             []breakTarget
	continueStack          []breakTarget
	loopWrittenNilStack    []map[pathID]bool
	enclosingFrames        []enclosingFrame
	syncIIFECallers        []syncIIFECaller
	pruneGuard             *ast.IfStmt
	factsOnly              bool
	returnExitFacts        *[]map[pathID]ptrFacts
	iifeDeferCalls         *[]*ast.CallExpr
	iifeHasRecoverDefer    bool
	iifeHasExplicitRecover bool
	activeSyncIIFEs        map[*ast.FuncLit]bool
	funcSuppressed         bool
	funcEndLine            int
	nestedLitSpans         []posSpan
	targets                []guardTarget
	ineligible             []IneligibleGuard
	unsupportedByReason    map[string]int
}

func (c *fileGuardCtx) recordUnsupported(reason string) {
	if reason == "" {
		return
	}
	c.unsupportedByReason[reason]++
}

func (c *fileGuardCtx) recordContainerNilWrite(id pathID) {
	if c == nil || id == 0 || len(c.loopWrittenNilStack) == 0 {
		return
	}
	c.loopWrittenNilStack[len(c.loopWrittenNilStack)-1][id] = true
}

func (c *fileGuardCtx) isPosNoLintSuppressed(pos token.Pos) bool {
	if c.noLint == nil || !pos.IsValid() {
		return false
	}
	if c.disableNoLint {
		return c.noLint.hasPluginLine(pos)
	}
	return c.noLint.hasLine(pos)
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
	return runGuardDeletionPackagesWithScope(dir, patterns, cfg, nilguard.NewAnalyzer, newScopedNilguardAnalyzer)
}

type scopedAnalyzerFactory func(cfg nilguard.Config, targetFile string, targetLine int) (*analysis.Analyzer, error)

func newScopedNilguardAnalyzer(cfg nilguard.Config, targetFile string, targetLine int) (*analysis.Analyzer, error) {
	if err := cfg.Validate(); err != nil {
		return nil, err
	}
	var trusted []string
	if len(cfg.TrustedTypes) > 0 {
		trusted = make([]string, len(cfg.TrustedTypes))
		for i, t := range cfg.TrustedTypes {
			trusted[i] = strings.TrimSpace(t)
		}
	}
	return internalanalyzer.NewScopedAnalyzer(internalanalyzer.Config{
		ExcludeTests:     cfg.ExcludeTests,
		IncludeGenerated: cfg.IncludeGenerated,
		Strict:           cfg.Strict,
		DisableNoLint:    cfg.DisableNoLint,
		TrustedTypes:     trusted,
	}, targetFile, targetLine), nil
}

func runGuardDeletionPackages(
	dir string,
	patterns []string,
	cfg nilguard.Config,
	newAnalyzer func(nilguard.Config) (*analysis.Analyzer, error),
) (RecallReport, error) {
	return runGuardDeletionPackagesWithScope(dir, patterns, cfg, newAnalyzer, nil)
}

func runGuardDeletionPackagesWithScope(
	dir string,
	patterns []string,
	cfg nilguard.Config,
	newAnalyzer func(nilguard.Config) (*analysis.Analyzer, error),
	scopedFactory scopedAnalyzerFactory,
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

	type queuedTarget struct {
		target           guardTarget
		baselineConflict bool
	}
	eligibleTargets := make([]queuedTarget, 0, len(targets))
	baselineConflicts := 0
	for _, target := range targets {
		baseline, err := loadBaseline(baselines, target.pkgDir, target.basePkg, strictCfg, analyzer)
		if err != nil {
			return RecallReport{}, err
		}
		allReported, anyUnexplained := classifyBaselinePostUses(baseline, target)
		if allReported && !anyUnexplained {
			ineligible = append(ineligible, IneligibleGuard{
				Site:   target.site,
				Reason: "already reported in baseline",
			})
			continue
		}
		conflict := anyUnexplained
		if conflict {
			baselineConflicts++
		}
		eligibleTargets = append(eligibleTargets, queuedTarget{
			target:           target,
			baselineConflict: conflict,
		})
	}
	sortIneligibleGuards(ineligible)
	ineligibleByReason := make(map[string]int)
	for _, ig := range ineligible {
		ineligibleByReason[ig.Reason]++
	}

	report := RecallReport{
		TotalGuards:         len(eligibleTargets),
		BaselineConflicts:   baselineConflicts,
		Ineligible:          len(ineligible),
		Unsupported:         unsupportedTotal,
		Results:             make([]DeletionResult, 0, len(eligibleTargets)),
		IneligibleGuards:    ineligible,
		IneligibleByReason:  ineligibleByReason,
		UnsupportedByReason: unsupportedByReason,
	}

	// Preload all target and package sources before evaluating guards so parallel
	// workers share an immutable read-only source cache without synchronization.
	for _, item := range eligibleTargets {
		if _, err := loadSource(sources, item.target.absFile); err != nil {
			return RecallReport{}, err
		}
		if item.target.basePkg != nil {
			pkgFiles := item.target.basePkg.CompiledGoFiles
			if len(pkgFiles) == 0 {
				pkgFiles = item.target.basePkg.GoFiles
			}
			for _, fp := range pkgFiles {
				if _, err := loadSource(sources, fp); err != nil {
					return RecallReport{}, err
				}
			}
		}
	}

	results := make([]DeletionResult, len(eligibleTargets))
	evalOne := func(idx int) {
		item := eligibleTargets[idx]
		target := item.target
		baseline := baselines[target.pkgDir]
		src := sources[target.absFile]
		curAnalyzer := analyzer
		if scopedFactory != nil {
			scoped, err := scopedFactory(strictCfg, target.absFile, target.site.Line)
			if err != nil {
				results[idx] = DeletionResult{
					Site:             target.site,
					BaselineConflict: item.baselineConflict,
					Err:              fmt.Errorf("create scoped analyzer: %w", err),
				}
				return
			}
			curAnalyzer = scoped
		}
		res := evaluateGuardDeletionWithSources(target, src, sources, baseline, strictCfg, curAnalyzer)
		res.BaselineConflict = item.baselineConflict
		results[idx] = res
	}

	if scopedFactory != nil && len(eligibleTargets) > 1 {
		workers := min(runtime.GOMAXPROCS(0), len(eligibleTargets))
		var nextIdx atomic.Int64
		var wg sync.WaitGroup
		wg.Add(workers)
		for range workers {
			go func() {
				defer wg.Done()
				for {
					idx := int(nextIdx.Add(1) - 1)
					if idx >= len(eligibleTargets) {
						return
					}
					evalOne(idx)
				}
			}()
		}
		wg.Wait()
	} else {
		for i := range eligibleTargets {
			evalOne(i)
		}
	}

	for _, res := range results {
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

// FormatRecallReport renders a concise, deterministic text summary of r,
// including sorted per-reason breakdowns of ineligible and unsupported guards.
func FormatRecallReport(r RecallReport) string {
	var b strings.Builder
	fmt.Fprintf(&b, "Guard-deletion recall: total=%d detected=%d missed=%d conflicts=%d errors=%d ineligible=%d unsupported=%d rate=%.2f\n",
		r.TotalGuards, r.Detected, r.Missed, r.BaselineConflicts, r.Errors, r.Ineligible, r.Unsupported, r.RecallRate)
	if formatted := formatReasonCounts(r.IneligibleByReason); formatted != "" {
		fmt.Fprintf(&b, "Ineligible by reason: %s\n", formatted)
	}
	if formatted := formatReasonCounts(r.UnsupportedByReason); formatted != "" {
		fmt.Fprintf(&b, "Unsupported by reason: %s\n", formatted)
	}
	return b.String()
}

func formatReasonCounts(counts map[string]int) string {
	if len(counts) == 0 {
		return ""
	}
	reasons := make([]string, 0, len(counts))
	for reason, n := range counts {
		if n > 0 {
			reasons = append(reasons, reason)
		}
	}
	if len(reasons) == 0 {
		return ""
	}
	slices.Sort(reasons)
	parts := make([]string, len(reasons))
	for i, reason := range reasons {
		parts[i] = fmt.Sprintf("%s=%d", reason, counts[reason])
	}
	return strings.Join(parts, ", ")
}

func loadBaseline(
	cache map[string]Report,
	pkgDir string,
	basePkg *packages.Package,
	cfg nilguard.Config,
	analyzer *analysis.Analyzer,
) (Report, error) {
	if rep, ok := cache[pkgDir]; ok {
		return rep, nil
	}
	if basePkg != nil {
		findings, err := runAnalyzerOnPackage(analyzer, basePkg, pkgDir, nil)
		if err != nil {
			return Report{}, fmt.Errorf("baseline analysis in %s: %w", pkgDir, err)
		}
		rep := Report{
			Target:           pkgDir,
			Strict:           cfg.Strict,
			ExcludeTests:     cfg.ExcludeTests,
			IncludeGenerated: cfg.IncludeGenerated,
			DisableNoLint:    cfg.DisableNoLint,
			TrustedTypes:     cloneTrustedTypes(cfg.TrustedTypes),
			Findings:         findings,
			ByCategory:       make(map[string]int),
		}
		finalizeReport(&rep)
		cache[pkgDir] = rep
		return rep, nil
	}
	rep, err := analyzePackagesWithAnalyzer(pkgDir, []string{"."}, AnalyzeOptions{Config: cfg}, nil, analyzer)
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
	allReported, _ := classifyBaselinePostUses(baseline, target)
	return allReported
}

// classifyBaselinePostUses inspects baseline diagnostics against target.postUses
// and the deleted guard statement itself:
//   - allReported is true iff target.postUses has at least one non-suppressed
//     use and every non-suppressed use is covered by a matching baseline
//     diagnostic (on a target/alias or outer pointer prefix valid at that
//     specific use position). Suppressed uses (//nolint:nilguard) do not require
//     a baseline diagnostic because a conforming analyzer suppresses them in
//     both baseline and guard-deleted runs.
//   - anyUnexplained is true iff at least one baseline-reported post-use is NOT
//     explained by per-use post-guard invalidation (or outer-prefix masking on
//     a masked use), OR a baseline diagnostic falls inside the deleted guard
//     statement on the guarded pointer/map (or a live must-equal alias),
//     signaling a BaselineConflict on a faulty analyzer. Unrelated baseline
//     findings on other expressions inside the guard statement are ignored.
func classifyBaselinePostUses(baseline Report, target guardTarget) (allReported, anyUnexplained bool) {
	if len(baseline.Findings) == 0 {
		return false, false
	}
	type lineCol struct {
		line int
		col  int
	}
	type baselineDiag struct {
		msg    string
		target string
	}
	byPos := make(map[lineCol][]baselineDiag)
	deletionSiteConflict := false
	for _, bf := range baseline.Findings {
		if _, ok := normalizeTargetFile(bf.File, target); !ok {
			continue
		}
		diagTarget := extractDiagnosticTarget(bf.Message)
		lc := lineCol{line: bf.Line, col: bf.Col}
		byPos[lc] = append(byPos[lc], baselineDiag{msg: bf.Message, target: diagTarget})
		if !deletionSiteConflict && target.inGuardSpan(bf.Line, bf.Col) && target.matchesGuardSiteFinding(bf.Line, bf.Col, diagTarget) {
			deletionSiteConflict = true
		}
	}
	if len(target.postUses) == 0 || len(byPos) == 0 {
		return false, deletionSiteConflict
	}
	allReported = true
	hasUnsuppressed := false
	for _, use := range target.postUses {
		if !use.suppressed {
			hasUnsuppressed = true
		}
		useMatches := use.effectiveMatchTargets(target)
		usePrefixes := use.effectivePrefixTargets(target)
		hitTarget := false
		hitPrefix := false
		checkPos := func(lc lineCol) {
			for _, bd := range byPos[lc] {
				if matchesTargetNames(bd.msg, bd.target, useMatches) {
					hitTarget = true
				} else if len(usePrefixes) > 0 && matchesTargetNames(bd.msg, bd.target, usePrefixes) {
					hitPrefix = true
				}
			}
		}
		checkPos(lineCol{line: use.line, col: use.col})
		if use.altCol > 0 {
			checkPos(lineCol{line: use.line, col: use.altCol})
		}
		if !hitTarget && !hitPrefix {
			if !use.suppressed {
				allReported = false
			}
			continue
		}
		if use.invalidated {
			continue
		}
		if use.masked && hitPrefix && !hitTarget {
			continue
		}
		anyUnexplained = true
	}
	return allReported && hasUnsuppressed, anyUnexplained || deletionSiteConflict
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
		pkgNilEvidenceVars := collectPkgNilEvidenceVars(pkg)
		pkgFuncRecovers := collectPkgFuncRecovers(pkg)
		pkgNilSafeMethods := internalanalyzer.CollectNilSafeReceiverMethods(pkg.TypesInfo, pkg.Syntax)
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
			fileTargets, fileIneligible, fileUnsupported := scanFileGuardsWithNilSafe(
				pkg, f, tf, rootDir, trusted, pkgNonNilVars, pkgNilEvidenceVars, pkgFuncRecovers, pkgNilSafeMethods, cfg.DisableNoLint,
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
	pkgNilEvidenceVars map[*types.Var]bool,
	pkgFuncRecovers map[*types.Func]bool,
	disableNoLint bool,
) ([]guardTarget, []IneligibleGuard, map[string]int) {
	return scanFileGuardsWithNilSafe(
		pkg, f, tf, rootDir, trusted, pkgNonNilVars, pkgNilEvidenceVars, pkgFuncRecovers, nil, disableNoLint,
	)
}

func scanFileGuardsWithNilSafe(
	pkg *packages.Package,
	f *ast.File,
	tf *token.File,
	rootDir string,
	trusted map[string]bool,
	pkgNonNilVars map[*types.Var]string,
	pkgNilEvidenceVars map[*types.Var]bool,
	pkgFuncRecovers map[*types.Func]bool,
	pkgNilSafeMethods map[*types.Func]bool,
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
		pkgNilEvidenceVars:  pkgNilEvidenceVars,
		pkgFuncRecovers:     pkgFuncRecovers,
		pkgNilSafeMethods:   pkgNilSafeMethods,
		disableNoLint:       disableNoLint,
		noLint:              buildFileNoLintTracker(tf, f),
		paths:               newPathTable(),
		activeLoops:         make(map[ast.Node]bool),
		activeSyncIIFEs:     make(map[*ast.FuncLit]bool),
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
	savedSuppressed := ctx.funcSuppressed
	savedEndLine := ctx.funcEndLine
	savedSpans := ctx.nestedLitSpans
	defer func() {
		ctx.funcScope = nil
		ctx.deferEnclosingScope = nil
		ctx.funcSuppressed = savedSuppressed
		ctx.funcEndLine = savedEndLine
		ctx.nestedLitSpans = savedSpans
		ctx.breakStack = nil
		ctx.continueStack = nil
		ctx.enclosingFrames = nil
		ctx.syncIIFECallers = nil
		ctx.pruneGuard = nil
	}()

	ctx.funcScope = collectFuncScopeInfo(ctx.pkg.TypesInfo, ctx.file, nil, fn.Type, fn.Body, nil)
	ctx.deferEnclosingScope = nil
	ctx.funcSuppressed = ctx.noLint.hasFunc(fn)
	ctx.funcEndLine = ctx.tf.Line(fn.Body.Rbrace)
	ctx.nestedLitSpans = collectNestedFuncLitSpans(ctx.tf, fn.Body)
	clear(ctx.activeLoops)
	ctx.breakStack = nil
	ctx.continueStack = nil
	ctx.enclosingFrames = nil
	ctx.syncIIFECallers = nil
	ctx.pruneGuard = nil

	initFacts := make(map[pathID]ptrFacts)
	seedPkgNilEvidenceVars(ctx, initFacts)
	seedNamedResultNilEvidence(ctx, fn.Type, initFacts)
	scanStmtListGuards(ctx, fn.Body.List, initFacts)
}

func scanExprFuncLits(ctx *fileGuardCtx, node ast.Node, enclosingFacts map[pathID]ptrFacts) {
	if node == nil || ctx.factsOnly {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.CallExpr:
			if lit, ok := unwrapParens(x.Fun).(*ast.FuncLit); ok {
				for _, arg := range x.Args {
					scanExprFuncLits(ctx, arg, enclosingFacts)
				}
				isDefer := ctx.funcScope != nil && ctx.funcScope.deferStoredLits[lit]
				isSyncIIFE := ctx.funcScope == nil || hasSyncIIFE(ctx.funcScope, lit)
				scanFuncLitWithCall(ctx, lit, x.Args, enclosingFacts, isDefer, isSyncIIFE)
				return false
			}
		case *ast.FuncLit:
			isDefer := ctx.funcScope != nil && ctx.funcScope.deferStoredLits[x]
			scanFuncLitWithCall(ctx, x, nil, enclosingFacts, isDefer, false)
			return false
		}
		return true
	})
}

func scanDeferCallFuncLits(ctx *fileGuardCtx, call *ast.CallExpr, enclosingFacts map[pathID]ptrFacts) {
	if call == nil || ctx.factsOnly {
		return
	}
	if lit, ok := unwrapParens(call.Fun).(*ast.FuncLit); ok {
		for _, arg := range call.Args {
			scanExprFuncLits(ctx, arg, enclosingFacts)
		}
		scanFuncLitWithCall(ctx, lit, call.Args, enclosingFacts, true, false)
		return
	}
	scanExprFuncLits(ctx, call, enclosingFacts)
}

func scanFuncLitWithCall(
	ctx *fileGuardCtx,
	lit *ast.FuncLit,
	callArgs []ast.Expr,
	enclosingFacts map[pathID]ptrFacts,
	isDefer bool,
	isSyncIIFE bool,
) {
	if lit == nil || lit.Body == nil {
		return
	}
	childFacts := seedClosureFacts(ctx, lit, callArgs, enclosingFacts, isSyncIIFE)

	savedScope := ctx.funcScope
	savedDeferScope := ctx.deferEnclosingScope
	savedSuppressed := ctx.funcSuppressed
	savedEndLine := ctx.funcEndLine
	savedSpans := ctx.nestedLitSpans
	savedLoops := ctx.activeLoops
	savedBreaks := ctx.breakStack
	savedConts := ctx.continueStack
	savedFrames := ctx.enclosingFrames
	savedSyncIIFECallers := ctx.syncIIFECallers
	savedPrune := ctx.pruneGuard

	ctx.funcScope = collectFuncScopeInfo(ctx.pkg.TypesInfo, ctx.file, lit, lit.Type, lit.Body, savedScope)
	if isDefer {
		ctx.deferEnclosingScope = savedScope
	} else {
		ctx.deferEnclosingScope = nil
	}
	ctx.funcSuppressed = savedSuppressed || ctx.noLint.hasFunc(lit)
	ctx.funcEndLine = ctx.tf.Line(lit.Body.Rbrace)
	ctx.nestedLitSpans = collectNestedFuncLitSpans(ctx.tf, lit.Body)
	ctx.activeLoops = make(map[ast.Node]bool)
	ctx.breakStack = nil
	ctx.continueStack = nil
	ctx.enclosingFrames = nil
	if isSyncIIFE && !isDefer {
		ctx.syncIIFECallers = append(slices.Clone(savedSyncIIFECallers), syncIIFECaller{
			lit:      lit,
			callArgs: callArgs,
			frames:   slices.Clone(savedFrames),
		})
	} else {
		ctx.syncIIFECallers = nil
	}
	ctx.pruneGuard = nil

	scanStmtListGuards(ctx, lit.Body.List, childFacts)

	ctx.funcScope = savedScope
	ctx.deferEnclosingScope = savedDeferScope
	ctx.funcSuppressed = savedSuppressed
	ctx.funcEndLine = savedEndLine
	ctx.nestedLitSpans = savedSpans
	ctx.activeLoops = savedLoops
	ctx.breakStack = savedBreaks
	ctx.continueStack = savedConts
	ctx.enclosingFrames = savedFrames
	ctx.syncIIFECallers = savedSyncIIFECallers
	ctx.pruneGuard = savedPrune
}

func nodePosSpan(tf *token.File, n ast.Node) posSpan {
	start := tf.Position(n.Pos())
	end := tf.Position(n.End())
	return posSpan{
		startLine: start.Line,
		startCol:  start.Column,
		endLine:   end.Line,
		endCol:    end.Column,
	}
}

func collectNestedFuncLitSpans(tf *token.File, fnBody *ast.BlockStmt) []posSpan {
	var spans []posSpan
	ast.Inspect(fnBody, func(n ast.Node) bool {
		lit, ok := n.(*ast.FuncLit)
		if !ok {
			return true
		}
		spans = append(spans, nodePosSpan(tf, lit))
		return true
	})
	return spans
}

func scanStmtListGuards(
	ctx *fileGuardCtx,
	stmts []ast.Stmt,
	facts map[pathID]ptrFacts,
) (map[pathID]ptrFacts, bool) {
	cur := facts
	exited := false
	for i, stmt := range stmts {
		trailing := stmts[i+1:]
		if _, isLabeled := stmt.(*ast.LabeledStmt); isLabeled {
			if ctx.funcScope == nil || ctx.funcScope.hasGoto {
				exited = false
			}
		} else if exited && ctx.factsOnly && ctx.funcScope != nil && !ctx.funcScope.hasGoto {
			return cur, true
		}
		if ctx.factsOnly && ctx.pruneGuard != nil && stmt == ctx.pruneGuard {
			if ctx.pruneGuard.Body != nil {
				esc := collectEscapingBranchTargets(ctx.pruneGuard.Body.List)
				if len(esc.breaks) > 0 || len(esc.continues) > 0 {
					thenFacts, _ := evalCondFacts(ctx, cur, ctx.pruneGuard.Cond)
					scanStmtListGuards(ctx, ctx.pruneGuard.Body.List, thenFacts)
				}
			}
			return cur, true
		}
		if ifStmt, ok := stmt.(*ast.IfStmt); ok && !ctx.factsOnly {
			if inspectGuardIf(ctx, ifStmt, trailing, cur) {
				// Evaluate condition left-to-right to produce branch-true and fallthrough facts.
				thenFacts, thenReach, fallthroughFacts, fallthroughReach := evalCondFactsReachable(ctx, cur, ifStmt.Cond)

				// Scan nested guards and closures inside the guard body with branch-true facts.
				if thenReach && ifStmt.Body != nil {
					scanStmtListGuards(ctx, ifStmt.Body.List, thenFacts)
				} else if !thenReach && ifStmt.Body != nil {
					recordInfeasibleBranchGuards(ctx, ifStmt.Body)
				}

				cur = fallthroughFacts
				if !fallthroughReach {
					exited = true
				}
				continue
			}
			if reason := classifyUnsupportedGuard(ctx, ifStmt, trailing, cur); reason != "" {
				ctx.recordUnsupported(reason)
			}
		}
		pushedCont := !ctx.factsOnly && len(trailing) > 0
		if pushedCont {
			ctx.enclosingFrames = append(ctx.enclosingFrames, enclosingFrame{
				kind:  frameTrailing,
				stmts: trailing,
			})
		}
		nextFacts, stmtExits := scanNestedStmtGuardsWithLabel(ctx, stmt, cur, "", exited)
		if pushedCont {
			ctx.enclosingFrames = ctx.enclosingFrames[:len(ctx.enclosingFrames)-1]
		}
		cur = nextFacts
		if stmtExits {
			exited = true
		}
	}
	return cur, exited
}

func scanNestedStmtGuards(
	ctx *fileGuardCtx,
	stmt ast.Stmt,
	facts map[pathID]ptrFacts,
) (map[pathID]ptrFacts, bool) {
	return scanNestedStmtGuardsWithLabel(ctx, stmt, facts, "", false)
}

func (c *fileGuardCtx) recordBreakFacts(label *ast.Ident, facts map[pathID]ptrFacts) {
	recordTargetBranchFacts(c.breakStack, label, facts)
}

func (c *fileGuardCtx) recordContinueFacts(label *ast.Ident, facts map[pathID]ptrFacts) {
	recordTargetBranchFacts(c.continueStack, label, facts)
}

func recordTargetBranchFacts(stack []breakTarget, label *ast.Ident, facts map[pathID]ptrFacts) {
	if len(stack) == 0 {
		return
	}
	if label == nil {
		top := stack[len(stack)-1]
		if top.collector != nil {
			top.collector.breakFacts = append(top.collector.breakFacts, maps.Clone(facts))
		}
		return
	}
	for i := len(stack) - 1; i >= 0; i-- {
		if stack[i].label == label.Name {
			if stack[i].collector != nil {
				stack[i].collector.breakFacts = append(stack[i].collector.breakFacts, maps.Clone(facts))
			}
			return
		}
	}
}

func scanNestedStmtGuardsWithLabel(
	ctx *fileGuardCtx,
	stmt ast.Stmt,
	facts map[pathID]ptrFacts,
	label string,
	unreachable bool,
) (map[pathID]ptrFacts, bool) {
	info := ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.IfStmt:
		return scanIfStmtGuards(ctx, s, facts)

	case *ast.BlockStmt:
		return scanStmtListGuards(ctx, s.List, facts)

	case *ast.ForStmt:
		return scanForStmtGuards(ctx, s, facts, label)

	case *ast.RangeStmt:
		return scanRangeStmtGuards(ctx, s, facts, label)

	case *ast.SwitchStmt:
		return scanSwitchStmtGuards(ctx, s, facts, label)

	case *ast.TypeSwitchStmt:
		return scanTypeSwitchStmtGuards(ctx, s, facts, label)

	case *ast.SelectStmt:
		return scanSelectStmtGuards(ctx, s, facts, label)

	case *ast.LabeledStmt:
		// Do not delete a labeled IfStmt directly to avoid leaving a dangling label.
		// Only clear dominating facts when the function contains a goto; labels used
		// solely as break/continue targets (e.g., `outer: for ...`) cannot be jumped into.
		if ctx.funcScope == nil || ctx.funcScope.hasGoto {
			clear(facts)
			seedPkgNilEvidenceVars(ctx, facts)
		}
		if !ctx.factsOnly {
			if ifStmt, ok := s.Stmt.(*ast.IfStmt); ok && condHasNilEql(info, ifStmt.Cond) && blockExitsEarly(info, ifStmt.Body) {
				ctx.recordUnsupported("labeled-guard")
			}
		}
		lbl := ""
		if s.Label != nil {
			lbl = s.Label.Name
		}
		return scanNestedStmtGuardsWithLabel(ctx, s.Stmt, facts, lbl, unreachable)

	case *ast.ReturnStmt:
		if !unreachable && simpleStmtMayPanic(info, s) {
			ctx.recordExplicitRecoverPrePanic(facts)
		}
		updateFactsForSimpleStmt(ctx, facts, s)
		if ctx.returnExitFacts != nil && !unreachable {
			*ctx.returnExitFacts = append(*ctx.returnExitFacts, maps.Clone(facts))
		}
		return facts, true

	case *ast.DeferStmt:
		if !unreachable && simpleStmtMayPanic(info, s) {
			ctx.recordExplicitRecoverPrePanic(facts)
		}
		updateFactsForSimpleStmt(ctx, facts, s)
		if ctx.iifeDeferCalls != nil && !unreachable && s.Call != nil {
			*ctx.iifeDeferCalls = append(*ctx.iifeDeferCalls, s.Call)
			if deferCallMayRecover(ctx, ctx.funcScope, s.Call) {
				ctx.iifeHasRecoverDefer = true
			}
			if deferCallVisiblyRecovers(ctx, ctx.funcScope, s.Call) {
				ctx.iifeHasRecoverDefer = true
				ctx.iifeHasExplicitRecover = true
			}
		}
		return facts, false

	case *ast.BranchStmt:
		if s.Tok == token.BREAK && !unreachable {
			ctx.recordBreakFacts(s.Label, facts)
		}
		if s.Tok == token.CONTINUE && !unreachable {
			ctx.recordContinueFacts(s.Label, facts)
		}
		exits := s.Tok == token.BREAK || s.Tok == token.CONTINUE || s.Tok == token.GOTO
		return facts, exits

	case *ast.ExprStmt:
		if !unreachable && simpleStmtMayPanic(info, s) {
			ctx.recordExplicitRecoverPrePanic(facts)
		}
		updateFactsForSimpleStmt(ctx, facts, s)
		if isTerminatingCall(info, s.X) {
			if ctx.returnExitFacts != nil && !unreachable && !ctx.iifeHasExplicitRecover && ctx.iifeHasRecoverDefer && isRecoverablePanicCall(info, s.X) {
				*ctx.returnExitFacts = append(*ctx.returnExitFacts, maps.Clone(facts))
			}
			return facts, true
		}
		return facts, false

	default:
		if !unreachable && simpleStmtMayPanic(info, stmt) {
			ctx.recordExplicitRecoverPrePanic(facts)
		}
		updateFactsForSimpleStmt(ctx, facts, stmt)
		return facts, false
	}
}

func scanIfStmtGuards(
	ctx *fileGuardCtx,
	s *ast.IfStmt,
	facts map[pathID]ptrFacts,
) (map[pathID]ptrFacts, bool) {
	info := ctx.pkg.TypesInfo
	initFacts := maps.Clone(facts)
	if s.Init != nil {
		if simpleStmtMayPanic(info, s.Init) {
			ctx.recordExplicitRecoverPrePanic(initFacts)
		}
		updateFactsForSimpleStmt(ctx, initFacts, s.Init)
	}
	if exprMayPanic(info, s.Cond) {
		ctx.recordExplicitRecoverPrePanic(initFacts)
	}
	scanExprFuncLits(ctx, s.Cond, initFacts)
	thenFacts, thenReach, elseFacts, elseReach := evalCondFactsReachable(ctx, initFacts, s.Cond)

	thenExit, thenExits := thenFacts, !thenReach
	if thenReach && s.Body != nil {
		if !ctx.factsOnly {
			ctx.enclosingFrames = append(ctx.enclosingFrames, enclosingFrame{
				kind:       frameIfBranch,
				ifStmt:     s,
				inThen:     true,
				entryFacts: initFacts,
			})
		}
		thenExit, thenExits = scanStmtListGuards(ctx, s.Body.List, thenFacts)
		if !ctx.factsOnly {
			ctx.enclosingFrames = ctx.enclosingFrames[:len(ctx.enclosingFrames)-1]
		}
	} else if !thenReach && s.Body != nil {
		recordInfeasibleBranchGuards(ctx, s.Body)
	}

	// Never treat an `else if` as a standalone guard; only scan inside its branches.
	elseExit, elseExits := elseFacts, !elseReach
	if elseReach && s.Else != nil {
		if !ctx.factsOnly {
			ctx.enclosingFrames = append(ctx.enclosingFrames, enclosingFrame{
				kind:       frameIfBranch,
				ifStmt:     s,
				inThen:     false,
				entryFacts: initFacts,
			})
		}
		switch e := s.Else.(type) {
		case *ast.BlockStmt:
			elseExit, elseExits = scanStmtListGuards(ctx, e.List, elseFacts)
		case *ast.IfStmt:
			if !ctx.factsOnly && condHasNilEql(info, e.Cond) && blockExitsEarly(info, e.Body) {
				ctx.recordUnsupported("else-if")
			}
			elseExit, elseExits = scanNestedStmtGuards(ctx, e, elseFacts)
		}
		if !ctx.factsOnly {
			ctx.enclosingFrames = ctx.enclosingFrames[:len(ctx.enclosingFrames)-1]
		}
	} else if !elseReach && s.Else != nil {
		recordInfeasibleBranchGuards(ctx, s.Else)
	}

	switch {
	case thenExits && elseExits:
		return initFacts, true
	case thenExits:
		return elseExit, false
	case elseExits:
		return thenExit, false
	default:
		return joinFacts(ctx.paths, thenExit, elseExit), false
	}
}

func scanSwitchStmtGuards(
	ctx *fileGuardCtx,
	s *ast.SwitchStmt,
	facts map[pathID]ptrFacts,
	label string,
) (map[pathID]ptrFacts, bool) {
	info := ctx.pkg.TypesInfo
	swFacts := maps.Clone(facts)
	if s.Init != nil {
		if simpleStmtMayPanic(info, s.Init) {
			ctx.recordExplicitRecoverPrePanic(swFacts)
		}
		updateFactsForSimpleStmt(ctx, swFacts, s.Init)
	}
	if exprMayPanic(info, s.Tag) {
		ctx.recordExplicitRecoverPrePanic(swFacts)
	}
	scanExprFuncLits(ctx, s.Tag, swFacts)
	recordUnconditionalDerefs(ctx, swFacts, s.Tag)
	applyClosureCallsInExpr(ctx, swFacts, s.Tag, callSiteNormal)
	invalidateAddrTakenVars(ctx, swFacts, s.Tag, addrEscapeNone)

	if s.Body == nil {
		return swFacts, false
	}

	col := &loopBreakCollector{}
	ctx.breakStack = append(ctx.breakStack, breakTarget{
		label:     label,
		collector: col,
	})
	exits, fallthroughFacts, fallthroughReach, hasDefault := scanCaseClauses(ctx, s.Body.List, swFacts, s.Tag, true, s, label)
	ctx.breakStack = ctx.breakStack[:len(ctx.breakStack)-1]

	if ctx.funcScope != nil && ctx.funcScope.hasGoto && hasSwitchBreak(s.Body) {
		if s.Init != nil {
			invalidateMutatedVars(ctx, facts, s.Init)
		}
		recordUnconditionalDerefs(ctx, facts, s.Tag)
		applyClosureCallsInExpr(ctx, facts, s.Tag, callSiteNormal)
		invalidateAddrTakenVars(ctx, facts, s.Tag, addrEscapeNone)
		invalidateMutatedVars(ctx, facts, s.Body)
		return facts, false
	}

	exits = append(exits, col.breakFacts...)
	return mergeSwitchCaseExits(ctx.paths, fallthroughFacts, exits, hasDefault || !fallthroughReach)
}

func scanTypeSwitchStmtGuards(
	ctx *fileGuardCtx,
	s *ast.TypeSwitchStmt,
	facts map[pathID]ptrFacts,
	label string,
) (map[pathID]ptrFacts, bool) {
	info := ctx.pkg.TypesInfo
	swFacts := maps.Clone(facts)
	if s.Init != nil {
		if simpleStmtMayPanic(info, s.Init) {
			ctx.recordExplicitRecoverPrePanic(swFacts)
		}
		updateFactsForSimpleStmt(ctx, swFacts, s.Init)
	}
	if s.Assign != nil {
		if typeSwitchAssignMayPanic(info, s.Assign) {
			ctx.recordExplicitRecoverPrePanic(swFacts)
		}
		updateFactsForSimpleStmt(ctx, swFacts, s.Assign)
	}

	if s.Body == nil {
		return swFacts, false
	}

	col := &loopBreakCollector{}
	ctx.breakStack = append(ctx.breakStack, breakTarget{
		label:     label,
		collector: col,
	})
	exits, fallthroughFacts, fallthroughReach, hasDefault := scanCaseClauses(ctx, s.Body.List, swFacts, nil, false, s, label)
	ctx.breakStack = ctx.breakStack[:len(ctx.breakStack)-1]

	if ctx.funcScope != nil && ctx.funcScope.hasGoto && hasSwitchBreak(s.Body) {
		if s.Init != nil {
			invalidateMutatedVars(ctx, facts, s.Init)
		}
		if s.Assign != nil {
			recordTypeSwitchAssignDerefs(ctx, facts, s.Assign)
			invalidateMutatedVars(ctx, facts, s.Assign)
		}
		invalidateMutatedVars(ctx, facts, s.Body)
		return facts, false
	}

	exits = append(exits, col.breakFacts...)
	return mergeSwitchCaseExits(ctx.paths, fallthroughFacts, exits, hasDefault || !fallthroughReach)
}

func scanSelectStmtGuards(
	ctx *fileGuardCtx,
	s *ast.SelectStmt,
	facts map[pathID]ptrFacts,
	label string,
) (map[pathID]ptrFacts, bool) {
	if s.Body == nil {
		return facts, false
	}
	if len(s.Body.List) == 0 {
		// Empty `select {}` blocks forever.
		return facts, true
	}

	col := &loopBreakCollector{}
	ctx.breakStack = append(ctx.breakStack, breakTarget{
		label:     label,
		collector: col,
	})
	exits := scanCommClauses(ctx, s.Body.List, facts, s, label)
	ctx.breakStack = ctx.breakStack[:len(ctx.breakStack)-1]

	if ctx.funcScope != nil && ctx.funcScope.hasGoto && hasSwitchBreak(s.Body) {
		invalidateMutatedVars(ctx, facts, s.Body)
		return facts, false
	}

	exits = append(exits, col.breakFacts...)
	if len(exits) == 0 {
		return facts, true
	}
	merged := exits[0]
	for _, next := range exits[1:] {
		merged = joinFacts(ctx.paths, merged, next)
	}
	return merged, false
}

func mergeSwitchCaseExits(
	paths *pathTable,
	swFacts map[pathID]ptrFacts,
	nonExiting []map[pathID]ptrFacts,
	hasDefault bool,
) (map[pathID]ptrFacts, bool) {
	if !hasDefault {
		nonExiting = append(nonExiting, swFacts)
	}
	if len(nonExiting) == 0 {
		return swFacts, true
	}
	merged := nonExiting[0]
	for _, next := range nonExiting[1:] {
		merged = joinFacts(paths, merged, next)
	}
	return merged, false
}

func hasSwitchBreak(body *ast.BlockStmt) bool {
	if body == nil {
		return false
	}
	found := false
	for _, item := range body.List {
		var clauseBody []ast.Stmt
		switch cc := item.(type) {
		case *ast.CaseClause:
			clauseBody = cc.Body
		case *ast.CommClause:
			clauseBody = cc.Body
		default:
			continue
		}
		for _, stmt := range clauseBody {
			ast.Inspect(stmt, func(n ast.Node) bool {
				if n == nil || found {
					return false
				}
				switch x := n.(type) {
				case *ast.FuncLit:
					return false
				case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
					// Unlabeled break inside nested loop/switch targets the inner construct;
					// conservatively bail if a labeled break appears anywhere inside.
					ast.Inspect(x, func(inner ast.Node) bool {
						if inner == nil || found {
							return false
						}
						if _, isLit := inner.(*ast.FuncLit); isLit {
							return false
						}
						if br, isBr := inner.(*ast.BranchStmt); isBr && br.Tok == token.BREAK && br.Label != nil {
							found = true
							return false
						}
						return true
					})
					return false
				case *ast.BranchStmt:
					if x.Tok == token.BREAK {
						found = true
						return false
					}
				}
				return true
			})
			if found {
				return true
			}
		}
	}
	return false
}

func caseClauseEndsWithFallthrough(stmts []ast.Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	last := stmts[len(stmts)-1]
	for {
		lbl, ok := last.(*ast.LabeledStmt)
		if !ok {
			break
		}
		last = lbl.Stmt
	}
	br, ok := last.(*ast.BranchStmt)
	return ok && br.Tok == token.FALLTHROUGH
}

func scanForStmtGuards(
	ctx *fileGuardCtx,
	s *ast.ForStmt,
	facts map[pathID]ptrFacts,
	label string,
) (map[pathID]ptrFacts, bool) {
	info := ctx.pkg.TypesInfo
	preLoopFacts := maps.Clone(facts)
	if s.Init != nil {
		if simpleStmtMayPanic(info, s.Init) {
			ctx.recordExplicitRecoverPrePanic(preLoopFacts)
		}
		updateFactsForSimpleStmt(ctx, preLoopFacts, s.Init)
	}

	var loopHeadFacts, exitFacts map[pathID]ptrFacts
	var exitsEarly bool
	if ctx.funcScope != nil && ctx.funcScope.hasGoto && loopHasGotoTargetLabel(s, ctx.funcScope) {
		loopHeadFacts = maps.Clone(preLoopFacts)
		invalidateMutatedVars(ctx, loopHeadFacts, s.Cond)
		invalidateMutatedVars(ctx, loopHeadFacts, s.Post)
		invalidateMutatedVars(ctx, loopHeadFacts, s.Body)

		exitFacts = maps.Clone(facts)
		if s.Init != nil {
			invalidateMutatedVars(ctx, exitFacts, s.Init)
		}
		recordUnconditionalDerefs(ctx, exitFacts, s.Cond)
		applyClosureCallsInExpr(ctx, exitFacts, s.Cond, callSiteNormal)
		invalidateAddrTakenVars(ctx, exitFacts, s.Cond, addrEscapeNone)
		invalidateMutatedVars(ctx, exitFacts, s.Cond)
		invalidateMutatedVars(ctx, exitFacts, s.Post)
		invalidateMutatedVars(ctx, exitFacts, s.Body)
		if ctx.factsOnly {
			recordGotoLoopIIFEExitsAndDefers(ctx, s.Body, exitFacts)
		}
	} else {
		loopHeadFacts, exitFacts, exitsEarly = evalForLoopFacts(ctx, s, label, preLoopFacts)
	}
	if ctx.factsOnly {
		return exitFacts, exitsEarly
	}

	bodyFacts, _ := evalCondFacts(ctx, loopHeadFacts, s.Cond)

	ctx.breakStack = append(ctx.breakStack, breakTarget{label: label})
	ctx.continueStack = append(ctx.continueStack, breakTarget{label: label})
	ctx.activeLoops[s] = true
	ctx.enclosingFrames = append(ctx.enclosingFrames, enclosingFrame{
		kind:          frameLoop,
		label:         label,
		loopNode:      s,
		preLoopFacts:  preLoopFacts,
		loopHeadFacts: loopHeadFacts,
	})
	scanExprFuncLits(ctx, s.Cond, bodyFacts)
	if s.Body != nil {
		scanStmtListGuards(ctx, s.Body.List, bodyFacts)
	}
	ctx.enclosingFrames = ctx.enclosingFrames[:len(ctx.enclosingFrames)-1]
	if s.Post != nil {
		scanExprFuncLits(ctx, s.Post, bodyFacts)
	}
	delete(ctx.activeLoops, s)
	ctx.continueStack = ctx.continueStack[:len(ctx.continueStack)-1]
	ctx.breakStack = ctx.breakStack[:len(ctx.breakStack)-1]

	return exitFacts, exitsEarly
}

func applyRangeMapEntryNonNil(ctx *fileGuardCtx, s *ast.RangeStmt, out map[pathID]ptrFacts) {
	info := ctx.pkg.TypesInfo
	// Policy [R-JOIN] / F2-23: on entry to a `for range m` body, the map base m
	// (and any path currently must-equal to m) is proven non-nil in both modes
	// until m itself is reassigned or invalidated (including on a back-edge).
	if mapPath, st := resolveGuardPath(info, s.X); st == pathOK && mapPath.isMap {
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, out, ctx.paths.intern(mapPath)) {
			pf := out[memberID]
			if !isProvenNonNil(pf) {
				pf.nonNilOrigin = "map range body entry"
			}
			pf.knownNil = false
			pf.localNilEvidence = false
			out[memberID] = pf
		}
	}
}

func scanRangeStmtGuards(
	ctx *fileGuardCtx,
	s *ast.RangeStmt,
	facts map[pathID]ptrFacts,
	label string,
) (map[pathID]ptrFacts, bool) {
	info := ctx.pkg.TypesInfo
	preLoopFacts := maps.Clone(facts)
	scanExprFuncLits(ctx, s.X, preLoopFacts)
	if !isUnevaluatedRangeExpr(info, s) {
		var arrRangePath guardPath
		isArrRange := false
		hadUnsafePrefix := false
		if gp, st := resolveGuardPath(info, s.X); st == pathOK && !gp.isMap && isPanickingArrayRange(info, s, gp) {
			isArrRange = true
			arrRangePath = gp
			hadUnsafePrefix = hasUnsafeStrictPointerPrefix(ctx, gp, preLoopFacts)
		}
		if isArrRange || exprMayPanic(info, s.X) {
			ctx.recordExplicitRecoverPrePanic(preLoopFacts)
		}
		recordUnconditionalDerefs(ctx, preLoopFacts, s.X)
		applyClosureCallsInExpr(ctx, preLoopFacts, s.X, callSiteNormal)
		invalidateAddrTakenVars(ctx, preLoopFacts, s.X, addrEscapeNone)
		if isArrRange && !hadUnsafePrefix {
			if !ctx.isPosNoLintSuppressed(s.Pos()) && !ctx.isPosNoLintSuppressed(s.X.Pos()) {
				markPathDereferenced(ctx, preLoopFacts, arrRangePath, s.Pos())
			}
		}
	}

	var bodyHeadFacts, exitFacts map[pathID]ptrFacts
	if ctx.funcScope != nil && ctx.funcScope.hasGoto && loopHasGotoTargetLabel(s, ctx.funcScope) {
		bodyHeadFacts = maps.Clone(preLoopFacts)
		if isChanOrFuncRange(info, s) {
			demoteFactsForNonTargetingOp(ctx, bodyHeadFacts)
		}
		preGotoEq := eqPartitionFromFacts(preLoopFacts)
		preGotoSB := sliceBasesFromFacts(preLoopFacts)
		applyRangeMapEntryNonNil(ctx, s, bodyHeadFacts)
		invalidateMutatedVars(ctx, bodyHeadFacts, s)
		applyRangeValueCompositeLitFacts(ctx, s, preLoopFacts, bodyHeadFacts)
		applyRangeValueSliceBasesToFacts(ctx, s, preGotoEq, preGotoSB, bodyHeadFacts)
		applyRangeBodyEntryEqLinkWithDemotion(ctx, s, bodyHeadFacts, rangeLoopBodyFallbackDemotionForRange(ctx, s))

		exitFacts = maps.Clone(preLoopFacts)
		if isChanOrFuncRange(info, s) {
			demoteFactsForNonTargetingOp(ctx, exitFacts)
		}
		invalidateMutatedVars(ctx, exitFacts, s)
		applyRangeValueSliceBasesToFacts(ctx, s, preGotoEq, preGotoSB, exitFacts)
		if ctx.factsOnly {
			recordGotoLoopIIFEExitsAndDefers(ctx, s.Body, exitFacts)
		}
	} else {
		bodyHeadFacts, exitFacts = evalRangeLoopFacts(ctx, s, label, preLoopFacts)
	}
	if ctx.factsOnly {
		return exitFacts, false
	}

	ctx.breakStack = append(ctx.breakStack, breakTarget{label: label})
	ctx.continueStack = append(ctx.continueStack, breakTarget{label: label})
	ctx.activeLoops[s] = true
	ctx.enclosingFrames = append(ctx.enclosingFrames, enclosingFrame{
		kind:          frameLoop,
		label:         label,
		loopNode:      s,
		preLoopFacts:  preLoopFacts,
		loopHeadFacts: bodyHeadFacts,
	})
	if s.Body != nil {
		scanStmtListGuards(ctx, s.Body.List, maps.Clone(bodyHeadFacts))
	}
	ctx.enclosingFrames = ctx.enclosingFrames[:len(ctx.enclosingFrames)-1]
	delete(ctx.activeLoops, s)
	ctx.continueStack = ctx.continueStack[:len(ctx.continueStack)-1]
	ctx.breakStack = ctx.breakStack[:len(ctx.breakStack)-1]
	return exitFacts, false
}

func recordTypeSwitchAssignDerefs(ctx *fileGuardCtx, facts map[pathID]ptrFacts, assign ast.Stmt) {
	switch a := assign.(type) {
	case *ast.ExprStmt:
		recordUnconditionalDerefs(ctx, facts, a.X)
		applyClosureCallsInExpr(ctx, facts, a.X, callSiteNormal)
		invalidateAddrTakenVars(ctx, facts, a.X, addrEscapeNone)
	case *ast.AssignStmt:
		for _, rhs := range a.Rhs {
			recordUnconditionalDerefs(ctx, facts, rhs)
			applyClosureCallsInExpr(ctx, facts, rhs, callSiteNormal)
			invalidateAddrTakenVars(ctx, facts, rhs, addrEscapeNone)
		}
	}
}

func scanCaseClauses(
	ctx *fileGuardCtx,
	stmts []ast.Stmt,
	baseFacts map[pathID]ptrFacts,
	tag ast.Expr,
	refineConds bool,
	switchNode ast.Node,
	label string,
) ([]map[pathID]ptrFacts, map[pathID]ptrFacts, bool, bool) {
	var nonExiting []map[pathID]ptrFacts
	hasDefault := false

	// Pass 1: evaluate non-default case expressions strictly top-to-bottom and
	// left-to-right (Go spec), threading unconditional dereferences, calls, and
	// negated conditions into remaining so later cases and default (regardless
	// of source placement) observe prior case evaluations.
	remaining := maps.Clone(baseFacts)
	remainingReach := true
	caseEntries := make(map[int]map[pathID]ptrFacts, len(stmts))
	caseReachable := make(map[int]bool, len(stmts))
	if refineConds {
		for idx, stmt := range stmts {
			cc, ok := stmt.(*ast.CaseClause)
			if !ok || len(cc.List) == 0 {
				continue
			}
			if !remainingReach {
				caseReachable[idx] = false
				continue
			}
			var matchEdges []map[pathID]ptrFacts
			for _, expr := range cc.List {
				if !remainingReach {
					break
				}
				if exprMayPanic(ctx.pkg.TypesInfo, expr) {
					ctx.recordExplicitRecoverPrePanic(remaining)
				}
				scanExprFuncLits(ctx, expr, remaining)
				if tag == nil {
					matchFacts, matchReach, nextRemaining, nextRemReach := evalCondFactsReachable(ctx, remaining, expr)
					if matchReach {
						matchEdges = append(matchEdges, matchFacts)
					}
					remaining = nextRemaining
					remainingReach = nextRemReach
					continue
				}
				recordUnconditionalDerefs(ctx, remaining, expr)
				applyClosureCallsInExpr(ctx, remaining, expr, callSiteNormal)
				invalidateAddrTakenVars(ctx, remaining, expr, addrEscapeNone)

				matchFacts := maps.Clone(remaining)
				cond := switchCaseCondExpr(tag, expr)
				if applyPureCondFactsReachable(ctx, matchFacts, cond, true) {
					matchEdges = append(matchEdges, matchFacts)
				}
				if !applyPureCondFactsReachable(ctx, remaining, cond, false) {
					remainingReach = false
				}
			}
			if len(matchEdges) > 0 {
				joined := matchEdges[0]
				for _, next := range matchEdges[1:] {
					joined = joinFacts(ctx.paths, joined, next)
				}
				caseEntries[idx] = joined
				caseReachable[idx] = true
			} else {
				caseReachable[idx] = false
			}
		}
	}

	var prevFallthrough map[pathID]ptrFacts

	for idx, stmt := range stmts {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}

		var entryFacts map[pathID]ptrFacts
		entryReach := true
		if len(cc.List) == 0 {
			hasDefault = true
			if refineConds {
				entryFacts = maps.Clone(remaining)
				entryReach = remainingReach
			} else {
				entryFacts = maps.Clone(baseFacts)
			}
		} else if refineConds {
			entryReach = caseReachable[idx]
			entryFacts = caseEntries[idx]
			if entryFacts == nil {
				entryFacts = maps.Clone(baseFacts)
			}
		} else {
			entryFacts = maps.Clone(baseFacts)
			for _, expr := range cc.List {
				scanExprFuncLits(ctx, expr, entryFacts)
				applyClosureCallsInExpr(ctx, entryFacts, expr, callSiteNormal)
				invalidateAddrTakenVars(ctx, entryFacts, expr, addrEscapeNone)
			}
		}

		var caseFacts map[pathID]ptrFacts
		switch {
		case !entryReach && prevFallthrough == nil:
			if !ctx.factsOnly {
				for _, bodyStmt := range cc.Body {
					recordInfeasibleBranchGuards(ctx, bodyStmt)
				}
			}
			continue
		case !entryReach:
			caseFacts = prevFallthrough
		case prevFallthrough != nil:
			caseFacts = joinFacts(ctx.paths, entryFacts, prevFallthrough)
		default:
			caseFacts = entryFacts
		}

		pushedSwitch := false
		pushedFallthrough := false
		if !ctx.factsOnly {
			ctx.enclosingFrames = append(ctx.enclosingFrames, enclosingFrame{
				kind:        frameSwitchCase,
				label:       label,
				switchNode:  switchNode,
				caseIdx:     idx,
				caseClauses: stmts,
				caseEntries: caseEntries,
				swBaseFacts: baseFacts,
				swRemaining: remaining,
				swTag:       tag,
				refineConds: refineConds,
			})
			pushedSwitch = true
			if caseClauseEndsWithFallthrough(cc.Body) && idx+1 < len(stmts) {
				if _, ok := stmts[idx+1].(*ast.CaseClause); ok {
					ctx.enclosingFrames = append(ctx.enclosingFrames, enclosingFrame{
						kind:        frameFallthrough,
						caseIdx:     idx + 1,
						caseClauses: stmts,
						caseEntries: caseEntries,
						swBaseFacts: baseFacts,
						swRemaining: remaining,
						refineConds: refineConds,
					})
					pushedFallthrough = true
				}
			}
		}
		exitFacts, exited := scanStmtListGuards(ctx, cc.Body, caseFacts)
		if pushedFallthrough {
			ctx.enclosingFrames = ctx.enclosingFrames[:len(ctx.enclosingFrames)-1]
		}
		if pushedSwitch {
			ctx.enclosingFrames = ctx.enclosingFrames[:len(ctx.enclosingFrames)-1]
		}
		if !exited && caseClauseEndsWithFallthrough(cc.Body) {
			prevFallthrough = exitFacts
			continue
		}
		prevFallthrough = nil
		if !exited {
			nonExiting = append(nonExiting, exitFacts)
		}
	}

	return nonExiting, remaining, remainingReach, hasDefault
}

func switchCaseCondExpr(tag, caseExpr ast.Expr) ast.Expr {
	if tag == nil {
		return caseExpr
	}
	return &ast.BinaryExpr{X: tag, Op: token.EQL, Y: caseExpr}
}

func selectCommEntryOperands(comm ast.Stmt) []ast.Expr {
	switch s := comm.(type) {
	case *ast.SendStmt:
		return []ast.Expr{s.Chan, s.Value}
	case *ast.ExprStmt:
		if u, ok := unwrapParens(s.X).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
			return []ast.Expr{u.X}
		}
		return []ast.Expr{s.X}
	case *ast.AssignStmt:
		ops := make([]ast.Expr, 0, len(s.Rhs))
		for _, rhs := range s.Rhs {
			if u, ok := unwrapParens(rhs).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
				ops = append(ops, u.X)
			} else {
				ops = append(ops, rhs)
			}
		}
		return ops
	default:
		return nil
	}
}

func applySelectCommSelected(ctx *fileGuardCtx, facts map[pathID]ptrFacts, comm ast.Stmt) {
	switch s := comm.(type) {
	case *ast.SendStmt:
		applyEscapingClosureExpr(ctx, facts, s.Value)
		recordFactsSendClosuresAndAddrs(ctx, facts, s.Chan, s.Value)
		invalidateAddrTakenVars(ctx, facts, s.Value, addrEscapeStorage)
		demoteFactsForNonTargetingOp(ctx, facts)
	case *ast.ExprStmt:
		demoteFactsForNonTargetingOp(ctx, facts)
	case *ast.AssignStmt:
		demoteFactsForNonTargetingOp(ctx, facts)
		for _, lhs := range s.Lhs {
			if exprMayPanic(ctx.pkg.TypesInfo, lhs) {
				ctx.recordExplicitRecoverPrePanic(facts)
			}
			evalAssignLHSExpr(ctx, facts, lhs)
		}
		applyAssignFacts(ctx, facts, s.Lhs, s.Rhs, s.Tok)
	}
}

func scanCommClauses(
	ctx *fileGuardCtx,
	stmts []ast.Stmt,
	baseFacts map[pathID]ptrFacts,
	selectStmt *ast.SelectStmt,
	label string,
) []map[pathID]ptrFacts {
	// Per Go spec, channel operands of receive operations and channel + value
	// expressions of send statements across all CommClauses are evaluated once
	// in source order upon entering select before any case is selected.
	entryFacts := maps.Clone(baseFacts)
	for _, stmt := range stmts {
		cc, ok := stmt.(*ast.CommClause)
		if !ok || cc.Comm == nil {
			continue
		}
		for _, op := range selectCommEntryOperands(cc.Comm) {
			if op == nil {
				continue
			}
			if exprMayPanic(ctx.pkg.TypesInfo, op) {
				ctx.recordExplicitRecoverPrePanic(entryFacts)
			}
			scanExprFuncLits(ctx, op, entryFacts)
			recordUnconditionalDerefs(ctx, entryFacts, op)
			applyClosureCallsInExpr(ctx, entryFacts, op, callSiteNormal)
			invalidateAddrTakenVars(ctx, entryFacts, op, addrEscapeNone)
			invalidateAppendAndCopyCallsInExpr(ctx, entryFacts, op)
		}
	}

	var nonExiting []map[pathID]ptrFacts
	for idx, stmt := range stmts {
		cc, ok := stmt.(*ast.CommClause)
		if !ok {
			continue
		}
		commFacts := maps.Clone(entryFacts)
		if cc.Comm != nil {
			applySelectCommSelected(ctx, commFacts, cc.Comm)
		}
		if !ctx.factsOnly {
			ctx.enclosingFrames = append(ctx.enclosingFrames, enclosingFrame{
				kind:         frameSelectCase,
				label:        label,
				selectStmt:   selectStmt,
				commIdx:      idx,
				selBaseFacts: baseFacts,
			})
		}
		exitFacts, exited := scanStmtListGuards(ctx, cc.Body, commFacts)
		if !ctx.factsOnly {
			ctx.enclosingFrames = ctx.enclosingFrames[:len(ctx.enclosingFrames)-1]
		}
		if !exited {
			nonExiting = append(nonExiting, exitFacts)
		}
	}
	return nonExiting
}

// recordInfeasibleBranchGuards performs an accounting-only walk over a branch
// judged unreachable during forward guard scanning so every matched standalone
// guard inside it is recorded under ineligibleInfeasibleBranch rather than
// silently vanishing.
func recordInfeasibleBranchGuards(ctx *fileGuardCtx, node ast.Node) {
	if ctx == nil || ctx.factsOnly || node == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	ast.Inspect(node, func(n ast.Node) bool {
		ifStmt, ok := n.(*ast.IfStmt)
		if !ok {
			return true
		}
		if targetPath, kind, matched := matchGuardIf(info, ifStmt); matched {
			ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
				Site: GuardSite{
					File:    ctx.relFile,
					Line:    ctx.tf.Line(ifStmt.Pos()),
					Pointer: targetPath.display,
					Kind:    kind,
				},
				Reason: ineligibleInfeasibleBranch,
			})
		}
		return true
	})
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

	initialAliases := eqAliasPaths(ctx, targetPath, facts)
	hasTrailingDirect := stmtListHasUseAliasesWithNilSafe(info, trailing, initialAliases, nil, ctx.pkgNilSafeMethods)
	hasTrailingClosure := !hasTrailingDirect && stmtListHasClosureOnlyUseAliases(info, trailing, initialAliases)
	hasEnclosingDirect, hasEnclosingClosure := false, false
	if !hasTrailingDirect && len(ctx.enclosingFrames) > 0 {
		hasEnclosingDirect, hasEnclosingClosure = hasReachableEnclosingUse(ctx, stmt, trailing, initialAliases)
	}
	hasDirect := hasTrailingDirect || hasEnclosingDirect
	hasClosure := !hasDirect && (hasTrailingClosure || hasEnclosingClosure)
	if !hasDirect && !hasClosure {
		if stmtListHasNonPanickingUseAliasesWithNilSafe(info, trailing, initialAliases, ctx.pkgNilSafeMethods) {
			if reason := classifyPreGuardIneligibility(ctx, stmt, targetPath, facts); reason != "" {
				ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
					Site:   site,
					Reason: reason,
				})
				return true
			}
			ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
				Site:   site,
				Reason: "only used in non-panicking operation",
			})
			return true
		}
		unsupportedReason := classifyReachableUnsupportedUse(ctx, stmt, trailing, initialAliases)
		if unsupportedReason == ineligiblePassOnly {
			if preReason := classifyPreGuardIneligibility(ctx, stmt, targetPath, facts); preReason != "" {
				ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
					Site:   site,
					Reason: preReason,
				})
				return true
			}
			ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
				Site:   site,
				Reason: ineligiblePassOnly,
			})
			return true
		}
		if unsupportedReason != "" {
			return false
		}
		if len(ctx.syncIIFECallers) > 0 && hasSyncIIFECallerUse(ctx, trailing, initialAliases) {
			return false
		}
		ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
			Site:   site,
			Reason: ineligibleNoSubsequentUse,
		})
		return true
	}

	if isUnsupportedDeferNamedResult(ctx, targetPath, facts) {
		ctx.recordUnsupported("defer-named-result")
		return true
	}

	if reason := classifyPreGuardIneligibility(ctx, stmt, targetPath, facts); reason != "" {
		ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
			Site:   site,
			Reason: reason,
		})
		return true
	}

	postRes := collectPostGuardUses(ctx, stmt, trailing, targetPath, facts)
	if reason := classifyPostGuardIneligibility(ctx, targetPath, initialAliases, facts, trailing, postRes, hasDirect, hasClosure); reason != "" {
		switch reason {
		case unsupportedUntrackedControlFlow, unsupportedNonInheritableClosureOnlyDeref, unsupportedUnclassifiedUse:
			ctx.recordUnsupported(reason)
		default:
			ctx.ineligible = append(ctx.ineligible, IneligibleGuard{
				Site:   site,
				Reason: reason,
			})
		}
		return true
	}

	var keepAliveVars []string
	bodyLbraceOffset := -1
	if stmt.Body != nil && stmt.Body.Lbrace.IsValid() {
		addKeepAlive := func(v *types.Var) {
			if v == nil || isPackageScopeVar(v) {
				return
			}
			name := v.Name()
			if name == "" || name == "_" || slices.Contains(keepAliveVars, name) {
				return
			}
			keepAliveVars = append(keepAliveVars, name)
		}
		addKeepAlive(targetPath.root)
		for _, seg := range targetPath.segs {
			if seg.kind == segIndexVar || seg.kind == segIndexPath {
				addKeepAlive(seg.indexVar)
			}
		}
		if len(keepAliveVars) > 0 {
			bodyLbraceOffset = ctx.tf.Offset(stmt.Body.Lbrace)
		}
	}

	var guardMatchTargets []string
	var guardRootVars []*types.Var
	for _, ap := range initialAliases {
		if ap.root != nil && !slices.Contains(guardRootVars, ap.root) {
			guardRootVars = append(guardRootVars, ap.root)
		}
		for _, mt := range ap.matchTargets() {
			if !slices.Contains(guardMatchTargets, mt) {
				guardMatchTargets = append(guardMatchTargets, mt)
			}
		}
	}

	ctx.targets = append(ctx.targets, guardTarget{
		site:              site,
		guardSpan:         nodePosSpan(ctx.tf, stmt),
		guardStmt:         stmt,
		guardRootVars:     guardRootVars,
		guardMatchTargets: guardMatchTargets,
		matchTargets:      postRes.matchTargets,
		prefixTargets:     postRes.prefixTargets,
		postUses:          postRes.postUses,
		basePkg:           ctx.pkg,
		absFile:           ctx.absFile,
		baseFile:          ctx.baseFile,
		pkgDir:            ctx.pkgDir,
		funcEndLine:       ctx.funcEndLine,
		nestedLitSpans:    slices.Clone(ctx.nestedLitSpans),
		allowedLitSpans:   postRes.allowedLitSpans,
		condStart:         ctx.tf.Offset(stmt.Cond.Pos()),
		condEnd:           ctx.tf.Offset(stmt.Cond.End()),
		bodyLbraceOffset:  bodyLbraceOffset,
		keepAliveVars:     keepAliveVars,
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
	if body == nil {
		return ""
	}
	return stmtListGuardExitKind(info, body.List)
}

func stmtListGuardExitKind(info *types.Info, stmts []ast.Stmt) string {
	esc := collectEscapingBranchTargets(stmts)
	if len(esc.breaks) > 0 || len(esc.continues) > 0 || hasEscapingGotoTarget(stmts, esc.gotos) {
		return ""
	}
	return stmtListGuardExitKindInner(info, stmts)
}

func hasEscapingGotoTarget(stmts []ast.Stmt, gotos []string) bool {
	if len(gotos) == 0 {
		return false
	}
	defined := make(map[string]bool)
	for _, st := range stmts {
		ast.Inspect(st, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			if lbl, ok := n.(*ast.LabeledStmt); ok && lbl.Label != nil {
				defined[lbl.Label.Name] = true
			}
			return true
		})
	}
	for _, lbl := range gotos {
		if !defined[lbl] {
			return true
		}
	}
	return false
}

func stmtListGuardExitKindInner(info *types.Info, stmts []ast.Stmt) string {
	kind := ""
	for _, stmt := range stmts {
		if _, isLabeled := stmt.(*ast.LabeledStmt); isLabeled {
			kind = ""
		}
		if k := stmtGuardExitKind(info, stmt); k != "" {
			kind = k
		}
	}
	return kind
}

func mergeGuardExitKinds(a, b string) string {
	if a == "" || b == "" {
		return ""
	}
	if a == b {
		return a
	}
	return "return"
}

func stmtGuardExitKind(info *types.Info, stmt ast.Stmt) string {
	if stmt == nil {
		return ""
	}
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return stmtListGuardExitKindInner(info, s.List)
	case *ast.ReturnStmt:
		return "return"
	case *ast.ExprStmt:
		if isPanicCall(info, s.X) {
			return "panic"
		}
	case *ast.IfStmt:
		if s.Else == nil {
			return ""
		}
		var bodyKind string
		if s.Body != nil {
			bodyKind = stmtListGuardExitKindInner(info, s.Body.List)
		}
		return mergeGuardExitKinds(bodyKind, stmtGuardExitKind(info, s.Else))
	case *ast.SwitchStmt:
		return switchBodyGuardExitKind(info, s.Body)
	case *ast.TypeSwitchStmt:
		return switchBodyGuardExitKind(info, s.Body)
	case *ast.SelectStmt:
		return selectBodyGuardExitKind(info, s.Body, "")
	case *ast.LabeledStmt:
		if ss, ok := s.Stmt.(*ast.SelectStmt); ok {
			lbl := ""
			if s.Label != nil {
				lbl = s.Label.Name
			}
			return selectBodyGuardExitKind(info, ss.Body, lbl)
		}
		return stmtGuardExitKind(info, s.Stmt)
	}
	return ""
}

func selectBodyGuardExitKind(info *types.Info, body *ast.BlockStmt, label string) string {
	if body == nil || len(body.List) == 0 || selectHasLocalBreak(body, label) {
		return ""
	}
	kind := ""
	for _, item := range body.List {
		cc, ok := item.(*ast.CommClause)
		if !ok {
			return ""
		}
		k := stmtListGuardExitKindInner(info, cc.Body)
		if k == "" {
			return ""
		}
		if kind == "" {
			kind = k
		} else {
			kind = mergeGuardExitKinds(kind, k)
		}
	}
	return kind
}

func switchBodyGuardExitKind(info *types.Info, body *ast.BlockStmt) string {
	if body == nil || len(body.List) == 0 || hasSwitchBreak(body) {
		return ""
	}
	hasDefault := false
	lastFellThrough := false
	kind := ""
	for _, item := range body.List {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}
		if len(cc.List) == 0 {
			hasDefault = true
		}
		if k := stmtListGuardExitKindInner(info, cc.Body); k != "" {
			lastFellThrough = false
			if kind == "" {
				kind = k
			} else {
				kind = mergeGuardExitKinds(kind, k)
			}
			continue
		}
		if caseClauseEndsWithFallthrough(cc.Body) {
			lastFellThrough = true
			continue
		}
		return ""
	}
	if !hasDefault || lastFellThrough {
		return ""
	}
	return kind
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

func loopHasBackEdgeUseAliases(info *types.Info, loop ast.Node, guardStmt ast.Stmt, aliases []guardPath) bool {
	switch s := loop.(type) {
	case *ast.ForStmt:
		if nodeHasUseAliases(info, s.Cond, aliases, guardStmt) || nodeHasUseAliases(info, s.Post, aliases, guardStmt) {
			return true
		}
		return s.Body != nil && stmtListHasUseAliases(info, s.Body.List, aliases, guardStmt)
	case *ast.RangeStmt:
		if !isUnevaluatedRangeExpr(info, s) && nodeHasUseAliases(info, s.X, aliases, guardStmt) {
			return true
		}
		for _, target := range aliases {
			if !target.isMap && isPanickingArrayRange(info, s, target) {
				return true
			}
		}
		if nodeHasUseAliases(info, s.Key, aliases, guardStmt) {
			return true
		}
		return s.Body != nil && stmtListHasUseAliases(info, s.Body.List, aliases, guardStmt)
	}
	return false
}

func stmtListHasUseAliases(info *types.Info, stmts []ast.Stmt, aliases []guardPath, exclude ast.Stmt) bool {
	return stmtListHasUseAliasesWithNilSafe(info, stmts, aliases, exclude, nil)
}

func stmtListHasUseAliasesWithNilSafe(info *types.Info, stmts []ast.Stmt, aliases []guardPath, exclude ast.Stmt, nilSafeMethods map[*types.Func]bool) bool {
	cur := slices.Clone(aliases)
	for _, stmt := range stmts {
		if stmt == exclude {
			continue
		}
		if stmtHasUseAliasesWithNilSafe(info, stmt, cur, exclude, nilSafeMethods) {
			return true
		}
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && (len(s.Lhs) == len(s.Rhs) || (len(s.Lhs) == 2 && len(s.Rhs) == 1)) {
				cur = appendUniquePaths(cur, deriveCopyAliasesForAssign(info, s.Lhs, s.Rhs, cur))
			}
		case *ast.DeclStmt:
			cur = addDeclCopyAliases(info, s, cur)
		}
	}
	return false
}

func stmtHasUseAliases(info *types.Info, stmt ast.Stmt, aliases []guardPath, exclude ast.Stmt) bool {
	return stmtHasUseAliasesWithNilSafe(info, stmt, aliases, exclude, nil)
}

func stmtHasUseAliasesWithNilSafe(info *types.Info, stmt ast.Stmt, aliases []guardPath, exclude ast.Stmt, nilSafeMethods map[*types.Func]bool) bool {
	if stmt == nil || stmt == exclude {
		return false
	}
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return stmtListHasUseAliasesWithNilSafe(info, s.List, aliases, exclude, nilSafeMethods)
	case *ast.IfStmt:
		if nodeHasUseAliasesWithNilSafe(info, s.Init, aliases, exclude, nilSafeMethods) || nodeHasUseAliasesWithNilSafe(info, s.Cond, aliases, exclude, nilSafeMethods) {
			return true
		}
		branchAliases := slices.Clone(aliases)
		if assign, ok := s.Init.(*ast.AssignStmt); ok && (assign.Tok == token.ASSIGN || assign.Tok == token.DEFINE) && (len(assign.Lhs) == len(assign.Rhs) || (len(assign.Lhs) == 2 && len(assign.Rhs) == 1)) {
			branchAliases = appendUniquePaths(branchAliases, deriveCopyAliasesForAssign(info, assign.Lhs, assign.Rhs, branchAliases))
		}
		if s.Body != nil && stmtListHasUseAliasesWithNilSafe(info, s.Body.List, branchAliases, exclude, nilSafeMethods) {
			return true
		}
		return stmtHasUseAliasesWithNilSafe(info, s.Else, branchAliases, exclude, nilSafeMethods)
	case *ast.ForStmt:
		if nodeHasUseAliasesWithNilSafe(info, s.Init, aliases, exclude, nilSafeMethods) || nodeHasUseAliasesWithNilSafe(info, s.Cond, aliases, exclude, nilSafeMethods) || nodeHasUseAliasesWithNilSafe(info, s.Post, aliases, exclude, nilSafeMethods) {
			return true
		}
		bodyAliases := slices.Clone(aliases)
		if assign, ok := s.Init.(*ast.AssignStmt); ok && (assign.Tok == token.ASSIGN || assign.Tok == token.DEFINE) && len(assign.Lhs) == len(assign.Rhs) {
			bodyAliases = appendUniquePaths(bodyAliases, deriveCopyAliasesForAssign(info, assign.Lhs, assign.Rhs, bodyAliases))
		}
		return s.Body != nil && stmtListHasUseAliasesWithNilSafe(info, s.Body.List, bodyAliases, exclude, nilSafeMethods)
	case *ast.RangeStmt:
		if !isUnevaluatedRangeExpr(info, s) && nodeHasUseAliasesWithNilSafe(info, s.X, aliases, exclude, nilSafeMethods) {
			return true
		}
		for _, p := range aliases {
			if !p.isMap && isPanickingArrayRange(info, s, p) {
				return true
			}
		}
		if nodeHasUseAliasesWithNilSafe(info, s.Key, aliases, exclude, nilSafeMethods) {
			return true
		}
		return s.Body != nil && stmtListHasUseAliasesWithNilSafe(info, s.Body.List, aliases, exclude, nilSafeMethods)
	case *ast.SwitchStmt:
		if nodeHasUseAliasesWithNilSafe(info, s.Init, aliases, exclude, nilSafeMethods) || nodeHasUseAliasesWithNilSafe(info, s.Tag, aliases, exclude, nilSafeMethods) {
			return true
		}
		if s.Body != nil {
			for _, item := range s.Body.List {
				if cc, ok := item.(*ast.CaseClause); ok {
					for _, expr := range cc.List {
						if nodeHasUseAliasesWithNilSafe(info, expr, aliases, exclude, nilSafeMethods) {
							return true
						}
					}
					if stmtListHasUseAliasesWithNilSafe(info, cc.Body, aliases, exclude, nilSafeMethods) {
						return true
					}
				}
			}
		}
		return false
	case *ast.TypeSwitchStmt:
		if nodeHasUseAliasesWithNilSafe(info, s.Init, aliases, exclude, nilSafeMethods) || nodeHasUseAliasesWithNilSafe(info, s.Assign, aliases, exclude, nilSafeMethods) {
			return true
		}
		if s.Body != nil {
			for _, item := range s.Body.List {
				if cc, ok := item.(*ast.CaseClause); ok && stmtListHasUseAliasesWithNilSafe(info, cc.Body, aliases, exclude, nilSafeMethods) {
					return true
				}
			}
		}
		return false
	case *ast.SelectStmt:
		if s.Body != nil {
			for _, item := range s.Body.List {
				if cc, ok := item.(*ast.CommClause); ok {
					if stmtHasUseAliasesWithNilSafe(info, cc.Comm, aliases, exclude, nilSafeMethods) || stmtListHasUseAliasesWithNilSafe(info, cc.Body, aliases, exclude, nilSafeMethods) {
						return true
					}
				}
			}
		}
		return false
	case *ast.LabeledStmt:
		return stmtHasUseAliasesWithNilSafe(info, s.Stmt, aliases, exclude, nilSafeMethods)
	default:
		return nodeHasUseAliasesWithNilSafe(info, stmt, aliases, exclude, nilSafeMethods)
	}
}

func nodeHasUseAliases(info *types.Info, node ast.Node, aliases []guardPath, exclude ast.Stmt) bool {
	return nodeHasUseAliasesWithNilSafe(info, node, aliases, exclude, nil)
}

func nodeHasUseAliasesWithNilSafe(info *types.Info, node ast.Node, aliases []guardPath, exclude ast.Stmt, nilSafeMethods map[*types.Func]bool) bool {
	if node == nil || len(aliases) == 0 {
		return false
	}
	found := false
	calledSels := make(map[*ast.SelectorExpr]bool)
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found || (exclude != nil && n == exclude) {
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
				if nodeHasUseAliasesWithNilSafe(info, x.Key, aliases, exclude, nilSafeMethods) || (x.Body != nil && stmtListHasUseAliasesWithNilSafe(info, x.Body.List, aliases, exclude, nilSafeMethods)) {
					found = true
				}
				return false
			}
		}
		for _, target := range aliases {
			if isUseOfPathWithNilSafe(info, n, target, calledSels, nilSafeMethods) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func isUseOfPath(info *types.Info, n ast.Node, target guardPath, calledSels map[*ast.SelectorExpr]bool) bool {
	return isUseOfPathWithNilSafe(info, n, target, calledSels, nil)
}

func isUseOfPathWithNilSafe(info *types.Info, n ast.Node, target guardPath, calledSels map[*ast.SelectorExpr]bool, nilSafeMethods map[*types.Func]bool) bool {
	if target.isMap {
		return isMapWriteOfPath(info, n, target)
	}
	switch x := n.(type) {
	case *ast.StarExpr:
		return exprMatchesPath(info, x.X, target)
	case *ast.SelectorExpr:
		for _, ev := range selectorDerefsWithNilSafe(info, x, calledSels[x], nilSafeMethods) {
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

var errFallbackPackagesLoad = errors.New("fallback to packages.Load")

type baselinePkgImporter struct {
	imports       map[string]*packages.Package
	missingImport bool
}

func (imp *baselinePkgImporter) Import(path string) (*types.Package, error) {
	if p, ok := imp.imports[path]; ok && p != nil && p.Types != nil {
		return p.Types, nil
	}
	imp.missingImport = true
	return nil, fmt.Errorf("import %q not in baseline package imports", path)
}

func evaluateGuardDeletion(
	target guardTarget,
	src []byte,
	baseline Report,
	cfg nilguard.Config,
	analyzer *analysis.Analyzer,
) DeletionResult {
	return evaluateGuardDeletionWithSources(target, src, nil, baseline, cfg, analyzer)
}

func evaluateGuardDeletionWithSources(
	target guardTarget,
	src []byte,
	sources map[string][]byte,
	baseline Report,
	cfg nilguard.Config,
	analyzer *analysis.Analyzer,
) DeletionResult {
	res := DeletionResult{Site: target.site}

	mutated, edits := mutateGuardCondWithEdits(src, target)
	report, err := analyzeMutatedTarget(target, mutated, sources, cfg, analyzer)
	if err != nil {
		res.Err = err
		return res
	}
	if len(edits) > 0 {
		remapMutatedReport(&report, target, edits)
	}

	diff := DiffReports(baseline, report)
	matched := matchDeletionFindings(baseline, diff, target)
	res.Diagnostics = matched
	res.Detected = len(matched) > 0
	return res
}

func analyzeMutatedTarget(
	target guardTarget,
	mutated []byte,
	sources map[string][]byte,
	cfg nilguard.Config,
	analyzer *analysis.Analyzer,
) (Report, error) {
	if target.basePkg != nil {
		mutPkg, err := retypecheckMutatedPackage(target.basePkg, target.absFile, mutated, sources)
		if err == nil {
			findings, runErr := runAnalyzerOnPackage(analyzer, mutPkg, target.pkgDir, map[string][]byte{target.absFile: mutated})
			if runErr != nil {
				return Report{}, runErr
			}
			rep := Report{
				Target:           target.pkgDir,
				Strict:           cfg.Strict,
				ExcludeTests:     cfg.ExcludeTests,
				IncludeGenerated: cfg.IncludeGenerated,
				DisableNoLint:    cfg.DisableNoLint,
				TrustedTypes:     cloneTrustedTypes(cfg.TrustedTypes),
				Findings:         findings,
				ByCategory:       make(map[string]int),
			}
			finalizeReport(&rep)
			return rep, nil
		}
		if !errors.Is(err, errFallbackPackagesLoad) {
			return Report{}, err
		}
	}

	overlay := map[string][]byte{target.absFile: mutated}
	return analyzePackagesWithAnalyzer(target.pkgDir, []string{"."}, AnalyzeOptions{Config: cfg}, overlay, analyzer)
}

// retypecheckMutatedPackage re-parses and type-checks only the mutated package
// in memory, reusing basePkg.Imports to avoid spawning `go list` per guard.
func retypecheckMutatedPackage(
	basePkg *packages.Package,
	absFile string,
	mutated []byte,
	sources map[string][]byte,
) (*packages.Package, error) {
	files := basePkg.CompiledGoFiles
	if len(files) == 0 {
		files = basePkg.GoFiles
	}
	if len(files) == 0 {
		return nil, errFallbackPackagesLoad
	}

	fset := token.NewFileSet()
	astFiles := make([]*ast.File, len(files))
	matchedTarget := false
	for i, filePath := range files {
		var fileSrc []byte
		if sameFilePath(filePath, absFile) {
			fileSrc = mutated
			matchedTarget = true
		} else if data, ok := sources[filePath]; ok {
			fileSrc = data
		} else {
			var err error
			fileSrc, err = os.ReadFile(filePath)
			if err != nil {
				return nil, fmt.Errorf("read %s: %w", filePath, err)
			}
		}
		parsed, err := parser.ParseFile(fset, filePath, fileSrc, parser.ParseComments)
		if err != nil {
			return nil, fmt.Errorf("parse %s: %w", filePath, err)
		}
		astFiles[i] = parsed
	}
	if !matchedTarget {
		return nil, errFallbackPackagesLoad
	}

	imp := &baselinePkgImporter{imports: basePkg.Imports}
	info := &types.Info{
		Types:        make(map[ast.Expr]types.TypeAndValue),
		Instances:    make(map[*ast.Ident]types.Instance),
		Defs:         make(map[*ast.Ident]types.Object),
		Uses:         make(map[*ast.Ident]types.Object),
		Implicits:    make(map[ast.Node]types.Object),
		Selections:   make(map[*ast.SelectorExpr]*types.Selection),
		Scopes:       make(map[ast.Node]*types.Scope),
		FileVersions: make(map[*ast.File]string),
	}
	tcfg := &types.Config{
		Importer:  imp,
		Sizes:     basePkg.TypesSizes,
		GoVersion: goVersionForPkg(basePkg),
	}
	tpkg, err := tcfg.Check(basePkg.PkgPath, fset, astFiles, info)
	if err != nil {
		if imp.missingImport {
			return nil, errFallbackPackagesLoad
		}
		return nil, fmt.Errorf("type-check %s: %w", basePkg.PkgPath, err)
	}

	return &packages.Package{
		ID:              basePkg.ID,
		Name:            basePkg.Name,
		PkgPath:         basePkg.PkgPath,
		GoFiles:         basePkg.GoFiles,
		CompiledGoFiles: files,
		OtherFiles:      basePkg.OtherFiles,
		IgnoredFiles:    basePkg.IgnoredFiles,
		Fset:            fset,
		Syntax:          astFiles,
		Types:           tpkg,
		TypesInfo:       info,
		TypesSizes:      basePkg.TypesSizes,
		Imports:         basePkg.Imports,
		Module:          basePkg.Module,
	}, nil
}

func sameFilePath(a, b string) bool {
	if a == b || filepath.Clean(a) == filepath.Clean(b) {
		return true
	}
	ra, errA := filepath.EvalSymlinks(a)
	rb, errB := filepath.EvalSymlinks(b)
	return errA == nil && errB == nil && ra == rb
}

func goVersionForPkg(pkg *packages.Package) string {
	if pkg == nil || pkg.Module == nil || pkg.Module.GoVersion == "" {
		return ""
	}
	v := strings.TrimSpace(pkg.Module.GoVersion)
	if v == "" {
		return ""
	}
	if !strings.HasPrefix(v, "go") {
		v = "go" + v
	}
	return v
}

// sourceEdit records a single same-line byte-length change introduced by
// guard-condition mutation so mutated diagnostic columns can be mapped back
// to original source coordinates before diffing against baseline or matching
// recorded post-guard uses.
type sourceEdit struct {
	line     int // 1-based line number (unchanged by guard mutation)
	mutStart int // 1-based column in mutated source where replacement/insertion begins
	mutEnd   int // 1-based column in mutated source immediately after replacement/insertion
	delta    int // mutLen - origLen
}

func lineColAtOffset(src []byte, off int) (line, col int) {
	line = 1
	lineStart := 0
	limit := min(max(0, off), len(src))
	for i := range limit {
		if src[i] == '\n' {
			line++
			lineStart = i + 1
		}
	}
	return line, limit - lineStart + 1
}

func remapMutatedCol(line, col int, edits []sourceEdit) int {
	if col <= 0 {
		return col
	}
	for i := len(edits) - 1; i >= 0; i-- {
		e := edits[i]
		if e.line != line {
			continue
		}
		if col >= e.mutEnd {
			col -= e.delta
		} else if col >= e.mutStart {
			col = e.mutStart
		}
	}
	return col
}

func remapMutatedReport(report *Report, target guardTarget, edits []sourceEdit) {
	if report == nil || len(edits) == 0 || len(report.Findings) == 0 {
		return
	}
	changed := false
	for i := range report.Findings {
		if _, ok := normalizeTargetFile(report.Findings[i].File, target); !ok {
			continue
		}
		origCol := remapMutatedCol(report.Findings[i].Line, report.Findings[i].Col, edits)
		if origCol != report.Findings[i].Col {
			report.Findings[i].Col = origCol
			changed = true
		}
	}
	if changed {
		sortFindings(report.Findings)
	}
}

// mutateGuardCondWithEdits replaces the guard condition with `false`, inserts
// `_ = <var>; ` for local variables referenced by the guard path inside the
// dead `if false { ... }` body so copy-alias and sub-path guards never fail
// type-checking with "declared and not used", and returns all same-line
// length-changing edits so mutated diagnostic columns can be mapped back to
// original source coordinates.
func mutateGuardCondWithEdits(src []byte, target guardTarget) ([]byte, []sourceEdit) {
	mutated, condEdit, hasCondEdit := replaceCondWithFalseWithEdit(src, target.condStart, target.condEnd)
	var edits []sourceEdit
	if hasCondEdit {
		edits = append(edits, condEdit)
	}
	if len(target.keepAliveVars) == 0 || target.bodyLbraceOffset < 0 {
		return mutated, edits
	}
	ins := target.bodyLbraceOffset + 1 + (len(mutated) - len(src))
	if ins <= 0 || ins > len(mutated) {
		return mutated, edits
	}
	var kb strings.Builder
	for _, v := range target.keepAliveVars {
		kb.WriteString("_ = ")
		kb.WriteString(v)
		kb.WriteString("; ")
	}
	keep := kb.String()
	insLine, insCol := lineColAtOffset(mutated, ins)
	edits = append(edits, sourceEdit{
		line:     insLine,
		mutStart: insCol,
		mutEnd:   insCol + len(keep),
		delta:    len(keep),
	})
	out := make([]byte, 0, len(mutated)+len(keep))
	out = append(out, mutated[:ins]...)
	out = append(out, keep...)
	out = append(out, mutated[ins:]...)
	return out, edits
}

// replaceCondWithFalse overwrites only src[condStart:condEnd] with space-padded
// "false" so variables and imports referenced in the guard body remain used
// while preserving exact line numbers and column offsets throughout the file.
func replaceCondWithFalse(src []byte, condStart, condEnd int) []byte {
	out, _, _ := replaceCondWithFalseWithEdit(src, condStart, condEnd)
	return out
}

func replaceCondWithFalseWithEdit(src []byte, condStart, condEnd int) ([]byte, sourceEdit, bool) {
	const repl = "false"
	start := max(0, condStart)
	end := min(len(src), condEnd)
	if start >= end {
		return slices.Clone(src), sourceEdit{}, false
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
			return out, sourceEdit{}, false
		}
		line, col := lineColAtOffset(src, start)
		var b []byte
		b = append(b, src[:start]...)
		b = append(b, repl...)
		b = append(b, src[end:]...)
		return b, sourceEdit{
			line:     line,
			mutStart: col,
			mutEnd:   col + len(repl),
			delta:    len(repl) - (end - start),
		}, true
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
		return out, sourceEdit{}, false
	}

	line, col := lineColAtOffset(src, lastLineStart)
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
	return out, sourceEdit{
		line:     line,
		mutStart: col,
		mutEnd:   col + len(repl),
		delta:    len(repl) - lastLineLen,
	}, true
}

func (u guardUseLoc) matchesPos(line, col int) bool {
	return u.line == line && (u.col == col || (u.altCol > 0 && u.altCol == col))
}

func (u guardUseLoc) effectiveMatchTargets(target guardTarget) []string {
	if len(u.matchTargets) > 0 {
		return u.matchTargets
	}
	if len(target.matchTargets) > 0 {
		return target.matchTargets
	}
	if target.site.Pointer != "" {
		return []string{target.site.Pointer}
	}
	return nil
}

func (u guardUseLoc) effectivePrefixTargets(target guardTarget) []string {
	if len(u.matchTargets) > 0 || len(u.prefixTargets) > 0 {
		return u.prefixTargets
	}
	return target.prefixTargets
}

func isAfterGuard(target guardTarget, line, col int) bool {
	if target.guardSpan.endLine > 0 {
		if line != target.guardSpan.endLine {
			return line > target.guardSpan.endLine
		}
		return col >= target.guardSpan.endCol
	}
	return line > target.site.Line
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
		if f.Line > target.funcEndLine {
			continue
		}
		if inExcludedNestedLitSpan(target.nestedLitSpans, target.allowedLitSpans, f.Line, f.Col) {
			continue
		}
		if !matchesProtectedPostUse(target, f.Line, f.Col, f.Message, diagTarget) {
			continue
		}
		f.File = normFile
		matched = append(matched, f)
	}
	return matched
}

func matchesProtectedPostUse(target guardTarget, line, col int, msg, diagTarget string) bool {
	for _, use := range target.postUses {
		if !use.matchesPos(line, col) {
			continue
		}
		if use.invalidated || use.masked || use.suppressed {
			continue
		}
		if !use.viaBackEdge && !isAfterGuard(target, line, col) {
			continue
		}
		if matchesTargetNames(msg, diagTarget, use.effectiveMatchTargets(target)) {
			return true
		}
	}
	return false
}

func matchesTargetNames(msg, diagTarget string, candidates []string) bool {
	if diagTarget != "" {
		return slices.Contains(candidates, diagTarget)
	}
	for _, cand := range candidates {
		if cand == "" {
			continue
		}
		if strings.Contains(msg, fmt.Sprintf("%q", cand)) || strings.Contains(msg, `"`+cand+`"`) {
			return true
		}
	}
	return false
}

func matchesGuardTarget(msg, diagTarget string, target guardTarget) bool {
	if len(target.matchTargets) > 0 {
		return matchesTargetNames(msg, diagTarget, target.matchTargets)
	}
	if target.site.Pointer == "" {
		return false
	}
	return matchesTargetNames(msg, diagTarget, []string{target.site.Pointer})
}

// extractDiagnosticTarget extracts the first double-quoted identifier or path
// (for example, "req", "req.User", or map-indexed "m[\"k\"]" / "m["k"]") from
// a nilguard diagnostic message.
func extractDiagnosticTarget(msg string) string {
	start := strings.IndexByte(msg, '"')
	if start < 0 {
		return ""
	}
	s := msg[start:]

	var fallback string
	if quoted, err := strconv.QuotedPrefix(s); err == nil {
		if unquoted, uerr := strconv.Unquote(quoted); uerr == nil {
			if hasBalancedBrackets(unquoted) {
				return unquoted
			}
			fallback = unquoted
		}
	}
	if balanced, ok := scanPlainQuotedTarget(s); ok {
		return balanced
	}
	return fallback
}

func hasBalancedBrackets(s string) bool {
	depth := 0
	inString := false
	inRaw := false
	for i := 0; i < len(s); i++ {
		ch := s[i]
		switch {
		case inRaw:
			if ch == '`' {
				inRaw = false
			}
		case inString:
			if ch == '\\' && i+1 < len(s) {
				i++
			} else if ch == '"' {
				inString = false
			}
		default:
			switch ch {
			case '"':
				inString = true
			case '`':
				inRaw = true
			case '[':
				depth++
			case ']':
				if depth == 0 {
					return false
				}
				depth--
			}
		}
	}
	return depth == 0 && !inString && !inRaw
}

func scanPlainQuotedTarget(s string) (string, bool) {
	if len(s) < 2 || s[0] != '"' {
		return "", false
	}
	depth := 0
	inInnerString := false
	inRaw := false
	for i := 1; i < len(s); i++ {
		ch := s[i]
		switch {
		case inRaw:
			if ch == '`' {
				inRaw = false
			}
		case inInnerString:
			if ch == '\\' && i+1 < len(s) {
				i++
			} else if ch == '"' {
				inInnerString = false
			}
		default:
			switch ch {
			case '"':
				if depth == 0 {
					return s[1:i], i > 1
				}
				inInnerString = true
			case '`':
				if depth > 0 {
					inRaw = true
				}
			case '[':
				depth++
			case ']':
				if depth > 0 {
					depth--
				}
			}
		}
	}
	return "", false
}

func normalizeTargetFile(file string, target guardTarget) (string, bool) {
	slash := filepath.ToSlash(filepath.Clean(file))
	targetSite := filepath.ToSlash(filepath.Clean(target.site.File))
	if slash == targetSite || (target.baseFile != "" && slash == target.baseFile) {
		return targetSite, true
	}
	return "", false
}

func inExcludedNestedLitSpan(nestedLitSpans, allowedLitSpans []posSpan, line, col int) bool {
	var innermost posSpan
	found := false
	for _, s := range nestedLitSpans {
		if !s.contains(line, col) {
			continue
		}
		if !found || s.strictlyInside(innermost) {
			innermost = s
			found = true
		}
	}
	if !found {
		return false
	}
	return !slices.Contains(allowedLitSpans, innermost)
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
