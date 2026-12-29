package corpus

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/types"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/packages"
)

// Finding records a single diagnostic emitted by nilguard.
type Finding struct {
	File     string
	Line     int
	Col      int
	Category string
	Message  string
}

// Report summarizes an analysis run over a directory.
//
// Suppressions and SuppressionsPerKLOC measure existing `//nolint:nilguard`
// directives present in the analyzed source files; they are distinct from
// Gate5Summary.EstimatedSuppressionsPerKLOC, which extrapolates audited Gate 5
// requires-suppression findings across the corpus.
type Report struct {
	Repo                string
	Commit              string
	Packages            []string
	Target              string
	Strict              bool
	ExcludeTests        bool
	IncludeGenerated    bool
	DisableNoLint       bool
	TrustedTypes        []string
	GOOS                string
	GOARCH              string
	CGOEnabled          bool
	GoVersion           string
	Files               int
	NonEmptyLOC         int
	Suppressions        int
	SuppressionsPerKLOC float64
	Findings            []Finding
	ByCategory          map[string]int
}

// AnalyzeOptions configures a corpus analysis run with an optional canonical
// repository identifier and pinned commit SHA (used for machine-independent
// Gate 5 sampling and verification) and nilguard analyzer configuration.
type AnalyzeOptions struct {
	Repo   string
	Commit string
	Config nilguard.Config
}

// DiffReport summarizes the deterministic set difference between two reports.
type DiffReport struct {
	Added          []Finding
	Removed        []Finding
	UnchangedCount int
}

// AnalyzeDir loads and type-checks all Go packages under dir offline, runs
// nilguard with cfg, and returns sorted findings alongside LOC and suppression
// metrics.
func AnalyzeDir(dir string, cfg nilguard.Config) (Report, error) {
	return AnalyzePackages(dir, []string{"./..."}, cfg)
}

// AnalyzePackages loads and type-checks Go packages matching patterns under dir
// offline, runs nilguard with cfg, and returns sorted findings alongside LOC
// and suppression metrics.
func AnalyzePackages(dir string, patterns []string, cfg nilguard.Config) (Report, error) {
	return AnalyzePackagesWithOptions(dir, patterns, AnalyzeOptions{Config: cfg})
}

// AnalyzePackagesWithOptions loads and type-checks Go packages matching
// patterns under dir offline using opts.Config, recording opts.Repo (defaulting
// to filepath.Base of the resolved directory when empty), ExcludeTests,
// IncludeGenerated, DisableNoLint, and TrustedTypes on the returned Report.
func AnalyzePackagesWithOptions(dir string, patterns []string, opts AnalyzeOptions) (Report, error) {
	return analyzePackagesWithOverlay(dir, patterns, opts, nil)
}

func analyzePackagesWithOverlay(
	dir string,
	patterns []string,
	opts AnalyzeOptions,
	overlay map[string][]byte,
) (Report, error) {
	analyzer, err := nilguard.NewAnalyzer(opts.Config)
	if err != nil {
		return Report{}, fmt.Errorf("create analyzer: %w", err)
	}
	return analyzePackagesWithAnalyzer(dir, patterns, opts, overlay, analyzer)
}

func analyzePackagesWithAnalyzer(
	dir string,
	patterns []string,
	opts AnalyzeOptions,
	overlay map[string][]byte,
	analyzer *analysis.Analyzer,
) (Report, error) {
	cfg := opts.Config
	cleanPatterns, err := validatePatterns(patterns)
	if err != nil {
		return Report{}, err
	}

	rootDir, err := resolveDir(dir)
	if err != nil {
		return Report{}, err
	}

	pkgs, err := loadPackages(rootDir, cleanPatterns, !cfg.ExcludeTests, overlay)
	if err != nil {
		return Report{}, err
	}
	selected := selectPackages(pkgs)
	if len(selected) == 0 {
		return Report{}, fmt.Errorf("no Go packages found in %s", dir)
	}

	repo := strings.TrimSpace(opts.Repo)
	if repo == "" {
		repo = filepath.Base(rootDir)
	}
	report := Report{
		Repo:             repo,
		Commit:           strings.TrimSpace(opts.Commit),
		Packages:         slices.Clone(cleanPatterns),
		Target:           filepath.Clean(dir),
		Strict:           cfg.Strict,
		ExcludeTests:     cfg.ExcludeTests,
		IncludeGenerated: cfg.IncludeGenerated,
		DisableNoLint:    cfg.DisableNoLint,
		TrustedTypes:     cloneTrustedTypes(cfg.TrustedTypes),
		GOOS:             runtime.GOOS,
		GOARCH:           runtime.GOARCH,
		CGOEnabled:       false,
		GoVersion:        runtime.Version(),
		ByCategory:       make(map[string]int),
	}
	seenFiles := make(map[string]bool)

	for _, pkg := range selected {
		files, loc, supps, err := collectPackageMetrics(pkg, cfg, seenFiles, overlay)
		if err != nil {
			return Report{}, err
		}
		report.Files += files
		report.NonEmptyLOC += loc
		report.Suppressions += supps

		findings, err := runAnalyzerOnPackage(analyzer, pkg, rootDir, overlay)
		if err != nil {
			return Report{}, err
		}
		report.Findings = append(report.Findings, findings...)
	}

	finalizeReport(&report)
	return report, nil
}

func finalizeReport(report *Report) {
	sortFindings(report.Findings)
	for _, f := range report.Findings {
		report.ByCategory[f.Category]++
	}
	if report.NonEmptyLOC > 0 {
		report.SuppressionsPerKLOC = float64(report.Suppressions) * 1000.0 / float64(report.NonEmptyLOC)
	}
}

func cloneTrustedTypes(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := make([]string, len(in))
	for i, raw := range in {
		out[i] = strings.TrimSpace(raw)
	}
	return out
}

func validatePatterns(patterns []string) ([]string, error) {
	if len(patterns) == 0 {
		return nil, fmt.Errorf("package patterns must not be empty")
	}
	out := make([]string, len(patterns))
	for i, p := range patterns {
		trimmed := strings.TrimSpace(p)
		if trimmed == "" {
			return nil, fmt.Errorf("package patterns[%d] must not be empty", i)
		}
		out[i] = trimmed
	}
	return out, nil
}

// DiffReports computes a deterministic set difference between before and after,
// keyed by (File, Line, Col, Category, Message).
func DiffReports(before, after Report) DiffReport {
	beforeSet := make(map[Finding]struct{}, len(before.Findings))
	for _, f := range before.Findings {
		beforeSet[f] = struct{}{}
	}
	afterSet := make(map[Finding]struct{}, len(after.Findings))
	for _, f := range after.Findings {
		afterSet[f] = struct{}{}
	}

	var diff DiffReport
	for f := range afterSet {
		if _, ok := beforeSet[f]; ok {
			diff.UnchangedCount++
		} else {
			diff.Added = append(diff.Added, f)
		}
	}
	for f := range beforeSet {
		if _, ok := afterSet[f]; !ok {
			diff.Removed = append(diff.Removed, f)
		}
	}

	sortFindings(diff.Added)
	sortFindings(diff.Removed)
	return diff
}

// FormatReport renders a concise, deterministic text summary of r.
func FormatReport(r Report) string {
	mode := "default"
	if r.Strict {
		mode = "strict"
	}

	var b strings.Builder
	fmt.Fprintf(&b, "Target: %s (mode: %s)\n", r.Target, mode)
	if r.GOOS != "" || r.GOARCH != "" || r.GoVersion != "" {
		fmt.Fprintf(&b, "Platform: %s/%s (cgo=%t, %s)\n", r.GOOS, r.GOARCH, r.CGOEnabled, r.GoVersion)
	}
	fmt.Fprintf(&b, "Files: %d | Non-empty LOC: %d | Suppressions: %d (%.2f/KLOC)\n",
		r.Files, r.NonEmptyLOC, r.Suppressions, r.SuppressionsPerKLOC)
	fmt.Fprintf(&b, "Findings: %d\n", len(r.Findings))

	if len(r.ByCategory) > 0 {
		cats := make([]string, 0, len(r.ByCategory))
		for c := range r.ByCategory {
			cats = append(cats, c)
		}
		slices.Sort(cats)
		parts := make([]string, len(cats))
		for i, c := range cats {
			parts[i] = fmt.Sprintf("%s=%d", c, r.ByCategory[c])
		}
		fmt.Fprintf(&b, "Categories: %s\n", strings.Join(parts, ", "))
	}

	findings := slices.Clone(r.Findings)
	sortFindings(findings)
	for _, f := range findings {
		fmt.Fprintf(&b, "  %s:%d:%d [%s] %s\n", f.File, f.Line, f.Col, f.Category, f.Message)
	}
	return b.String()
}

// FormatDiff renders a concise, deterministic text summary of d.
func FormatDiff(d DiffReport) string {
	var b strings.Builder
	fmt.Fprintf(&b, "Diff: +%d added, -%d removed, %d unchanged\n",
		len(d.Added), len(d.Removed), d.UnchangedCount)

	if len(d.Added) > 0 {
		b.WriteString("Added:\n")
		added := slices.Clone(d.Added)
		sortFindings(added)
		for _, f := range added {
			fmt.Fprintf(&b, "  + %s:%d:%d [%s] %s\n", f.File, f.Line, f.Col, f.Category, f.Message)
		}
	}
	if len(d.Removed) > 0 {
		b.WriteString("Removed:\n")
		removed := slices.Clone(d.Removed)
		sortFindings(removed)
		for _, f := range removed {
			fmt.Fprintf(&b, "  - %s:%d:%d [%s] %s\n", f.File, f.Line, f.Col, f.Category, f.Message)
		}
	}
	return b.String()
}

func resolveDir(dir string) (string, error) {
	if strings.TrimSpace(dir) == "" {
		return "", fmt.Errorf("directory path must not be empty")
	}
	abs, err := filepath.Abs(dir)
	if err != nil {
		return "", fmt.Errorf("resolve %q: %w", dir, err)
	}
	info, err := os.Stat(abs)
	if err != nil {
		return "", fmt.Errorf("stat %q: %w", dir, err)
	}
	if !info.IsDir() {
		return "", fmt.Errorf("%q is not a directory", dir)
	}
	// Resolve symlinks (e.g., /tmp -> /private/tmp on macOS) so go/packages file
	// paths share the same prefix as rootDir when computing relative paths.
	if resolved, err := filepath.EvalSymlinks(abs); err == nil {
		return resolved, nil
	}
	return abs, nil
}

var overriddenGoEnvVars = map[string]bool{
	"GOPROXY":          true,
	"GOSUMDB":          true,
	"GOFLAGS":          true,
	"GOWORK":           true,
	"GO111MODULE":      true,
	"GOPACKAGESDRIVER": true,
	"GOENV":            true,
	"GOTOOLCHAIN":      true,
	"GOPRIVATE":        true,
	"GONOPROXY":        true,
	"GONOSUMDB":        true,
	"GOOS":             true,
	"GOARCH":           true,
	"CGO_ENABLED":      true,
	"GOEXPERIMENT":     true,
	"GOAMD64":          true,
	"GOARM":            true,
	"GOARM64":          true,
	"GO386":            true,
	"GOMIPS":           true,
	"GOMIPS64":         true,
	"GOPPC64":          true,
	"GORISCV64":        true,
	"GOWASM":           true,
	"GOCACHEPROG":      true,
	"GOFIPS140":        true,
}

func packagesEnv(hasMod bool) []string {
	return buildPackagesEnv(os.Environ(), hasMod)
}

func buildPackagesEnv(base []string, hasMod bool) []string {
	out := make([]string, 0, len(base)+26)
	for _, kv := range base {
		key, _, found := strings.Cut(kv, "=")
		if found && overriddenGoEnvVars[key] {
			continue
		}
		out = append(out, kv)
	}
	out = append(out,
		"GOPROXY=off",
		"GOSUMDB=off",
		"GOFLAGS=-mod=readonly",
		"GOWORK=off",
		"GOPACKAGESDRIVER=off",
		"GOENV=off",
		"GOTOOLCHAIN=local",
		"GOPRIVATE=",
		"GONOPROXY=",
		"GONOSUMDB=",
		"GOOS="+runtime.GOOS,
		"GOARCH="+runtime.GOARCH,
		"CGO_ENABLED=0",
		"GOEXPERIMENT=",
		"GOAMD64=",
		"GOARM=",
		"GOARM64=",
		"GO386=",
		"GOMIPS=",
		"GOMIPS64=",
		"GOPPC64=",
		"GORISCV64=",
		"GOWASM=",
		"GOCACHEPROG=",
		"GOFIPS140=",
	)
	if !hasMod {
		out = append(out, "GO111MODULE=off")
	}
	return out
}

func loadPackages(
	rootDir string,
	patterns []string,
	includeTests bool,
	overlay map[string][]byte,
) ([]*packages.Package, error) {
	env := packagesEnv(hasGoMod(rootDir))

	cfg := &packages.Config{
		Mode: packages.NeedName |
			packages.NeedFiles |
			packages.NeedCompiledGoFiles |
			packages.NeedImports |
			packages.NeedDeps |
			packages.NeedTypes |
			packages.NeedTypesSizes |
			packages.NeedSyntax |
			packages.NeedTypesInfo |
			packages.NeedForTest |
			packages.NeedModule,
		Dir:     rootDir,
		Env:     env,
		Tests:   includeTests,
		Overlay: overlay,
	}

	pkgs, err := packages.Load(cfg, patterns...)
	if err != nil {
		return nil, fmt.Errorf("load packages in %s: %w", rootDir, err)
	}
	if err := checkPackageErrors(pkgs); err != nil {
		return nil, err
	}
	return pkgs, nil
}

func checkPackageErrors(pkgs []*packages.Package) error {
	var errs []string
	packages.Visit(pkgs, func(pkg *packages.Package) bool {
		pkgID := pkg.PkgPath
		if pkgID == "" {
			pkgID = pkg.ID
		}
		for _, perr := range pkg.Errors {
			errs = append(errs, fmt.Sprintf("%s: %v", pkgID, perr))
		}
		return true
	}, nil)
	if len(errs) > 0 {
		return fmt.Errorf("package load errors:\n%s", strings.Join(errs, "\n"))
	}

	for _, pkg := range pkgs {
		if pkg.IllTyped {
			pkgID := pkg.PkgPath
			if pkgID == "" {
				pkgID = pkg.ID
			}
			errs = append(errs, fmt.Sprintf("%s: package is ill-typed", pkgID))
		}
	}
	if len(errs) > 0 {
		return fmt.Errorf("package load errors:\n%s", strings.Join(errs, "\n"))
	}
	return nil
}

// selectPackages drops synthetic test-main packages and base packages
// superseded by their in-package test variant so files are analyzed once.
func selectPackages(pkgs []*packages.Package) []*packages.Package {
	hasInternalTest := make(map[string]bool)
	for _, pkg := range pkgs {
		if pkg.ForTest != "" && pkg.PkgPath == pkg.ForTest {
			hasInternalTest[pkg.PkgPath] = true
		}
	}

	out := make([]*packages.Package, 0, len(pkgs))
	for _, pkg := range pkgs {
		if pkg.Name == "main" && strings.HasSuffix(pkg.ID, ".test") {
			continue
		}
		if pkg.ForTest == "" && hasInternalTest[pkg.PkgPath] {
			continue
		}
		out = append(out, pkg)
	}
	return out
}

func hasGoMod(dir string) bool {
	cur := dir
	for {
		info, err := os.Stat(filepath.Join(cur, "go.mod"))
		if err == nil && !info.IsDir() {
			return true
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return false
		}
		cur = parent
	}
}

func runAnalyzerOnPackage(a *analysis.Analyzer, pkg *packages.Package, rootDir string, overlay map[string][]byte) ([]Finding, error) {
	if pkg.Types == nil || pkg.TypesInfo == nil || pkg.Fset == nil {
		return nil, fmt.Errorf("package %s missing type information", pkg.PkgPath)
	}

	var findings []Finding
	results := make(map[*analysis.Analyzer]any)
	report := func(d analysis.Diagnostic) {
		pos := pkg.Fset.Position(d.Pos)
		findings = append(findings, Finding{
			File:     relSlashPath(rootDir, pos.Filename),
			Line:     pos.Line,
			Col:      pos.Column,
			Category: d.Category,
			Message:  d.Message,
		})
	}

	if err := executeAnalyzerTree(a, pkg, overlay, results, report); err != nil {
		return nil, err
	}
	return findings, nil
}

func lookupOverlayFile(overlay map[string][]byte, filename string) ([]byte, bool) {
	if len(overlay) == 0 {
		return nil, false
	}
	if data, ok := overlay[filename]; ok {
		return data, true
	}
	clean := filepath.Clean(filename)
	if data, ok := overlay[clean]; ok {
		return data, true
	}
	if resolved, err := filepath.EvalSymlinks(clean); err == nil {
		resolved = filepath.Clean(resolved)
		if data, ok := overlay[resolved]; ok {
			return data, true
		}
		for k, data := range overlay {
			if kRes, kErr := filepath.EvalSymlinks(k); kErr == nil && filepath.Clean(kRes) == resolved {
				return data, true
			}
		}
	}
	return nil, false
}

func analysisModuleForPackage(pkg *packages.Package) *analysis.Module {
	if pkg == nil || pkg.Module == nil {
		return nil
	}
	return &analysis.Module{
		Path:      pkg.Module.Path,
		Version:   pkg.Module.Version,
		GoVersion: pkg.Module.GoVersion,
	}
}

func executeAnalyzerTree(
	a *analysis.Analyzer,
	pkg *packages.Package,
	overlay map[string][]byte,
	results map[*analysis.Analyzer]any,
	report func(analysis.Diagnostic),
) error {
	if _, done := results[a]; done {
		return nil
	}
	for _, req := range a.Requires {
		if err := executeAnalyzerTree(req, pkg, overlay, results, nil); err != nil {
			return err
		}
	}

	reportFn := report
	if reportFn == nil {
		reportFn = func(analysis.Diagnostic) {}
	}
	pass := &analysis.Pass{
		Analyzer:     a,
		Fset:         pkg.Fset,
		Files:        pkg.Syntax,
		OtherFiles:   pkg.OtherFiles,
		IgnoredFiles: pkg.IgnoredFiles,
		Pkg:          pkg.Types,
		TypesInfo:    pkg.TypesInfo,
		TypesSizes:   pkg.TypesSizes,
		Module:       analysisModuleForPackage(pkg),
		ResultOf:     results,
		Report:       reportFn,
		ReadFile: func(filename string) ([]byte, error) {
			if data, ok := lookupOverlayFile(overlay, filename); ok {
				return slices.Clone(data), nil
			}
			return os.ReadFile(filename)
		},
		ImportObjectFact:  func(types.Object, analysis.Fact) bool { return false },
		ExportObjectFact:  func(types.Object, analysis.Fact) {},
		ImportPackageFact: func(*types.Package, analysis.Fact) bool { return false },
		ExportPackageFact: func(analysis.Fact) {},
		AllObjectFacts:    func() []analysis.ObjectFact { return nil },
		AllPackageFacts:   func() []analysis.PackageFact { return nil },
	}

	res, err := runPassSafe(a, pass)
	if err != nil {
		return fmt.Errorf("analyzer %s on %s: %w", a.Name, pkg.PkgPath, err)
	}
	results[a] = res
	return nil
}

func runPassSafe(a *analysis.Analyzer, pass *analysis.Pass) (res any, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic: %v", r)
		}
	}()
	return a.Run(pass)
}

func collectPackageMetrics(
	pkg *packages.Package,
	cfg nilguard.Config,
	seen map[string]bool,
	overlay map[string][]byte,
) (files, loc, suppressions int, err error) {
	if pkg.Fset == nil {
		return 0, 0, 0, nil
	}
	for _, f := range pkg.Syntax {
		if f == nil {
			continue
		}
		tf := pkg.Fset.File(f.Pos())
		if tf == nil {
			continue
		}
		path := tf.Name()
		if seen[path] {
			continue
		}
		if cfg.ExcludeTests && strings.HasSuffix(path, "_test.go") {
			continue
		}
		if !cfg.IncludeGenerated && ast.IsGenerated(f) {
			continue
		}
		seen[path] = true

		fileLOC, fileSupps, countErr := countFileMetrics(path, f, overlay)
		if countErr != nil {
			return 0, 0, 0, countErr
		}
		files++
		loc += fileLOC
		suppressions += fileSupps
	}
	return files, loc, suppressions, nil
}

func countFileMetrics(path string, f *ast.File, overlay map[string][]byte) (loc, suppressions int, err error) {
	data, ok := overlay[path]
	if !ok {
		data, err = os.ReadFile(path)
		if err != nil {
			return 0, 0, fmt.Errorf("read %s: %w", path, err)
		}
	}

	for _, line := range strings.Split(string(data), "\n") {
		if strings.TrimSpace(line) != "" {
			loc++
		}
	}

	for _, cg := range f.Comments {
		for _, c := range cg.List {
			if c != nil && isNoLintNilguardComment(c.Text) {
				suppressions++
			}
		}
	}
	return loc, suppressions, nil
}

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

func relSlashPath(rootDir, filename string) string {
	target := filename
	if resolved, err := filepath.EvalSymlinks(filename); err == nil {
		target = resolved
	}
	rel, err := filepath.Rel(rootDir, target)
	if err != nil || strings.HasPrefix(rel, "..") {
		return filepath.ToSlash(filename)
	}
	return filepath.ToSlash(rel)
}

func sortFindings(findings []Finding) {
	slices.SortFunc(findings, func(a, b Finding) int {
		if c := cmp.Compare(a.File, b.File); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Line, b.Line); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Col, b.Col); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Category, b.Category); c != 0 {
			return c
		}
		return cmp.Compare(a.Message, b.Message)
	})
}
