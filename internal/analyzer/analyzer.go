package analyzer

import (
	"cmp"
	"flag"
	"fmt"
	"go/ast"
	"go/token"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"unicode"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
)

// Analyzer is the default nilguard analysis pass entrypoint.
var Analyzer = NewAnalyzer(DefaultConfig())

type analysisScope struct {
	targetFile string
	targetLine int
}

// NewAnalyzer returns a fresh *analysis.Analyzer initialized from cfg with its
// own isolated CLI flag bindings.
func NewAnalyzer(cfg Config) *analysis.Analyzer {
	return newAnalyzerWithScope(cfg, analysisScope{})
}

// NewScopedAnalyzer returns a fresh *analysis.Analyzer that builds full-package
// summaries and package-variable facts across every file in pass.Files, while
// running per-function flow analysis only on top-level functions containing
// targetLine in targetFile. Used internally by internal/corpus guard-deletion
// recall to avoid re-analyzing unmodified functions on each deleted guard.
func NewScopedAnalyzer(cfg Config, targetFile string, targetLine int) *analysis.Analyzer {
	return newAnalyzerWithScope(cfg, analysisScope{
		targetFile: filepath.Clean(targetFile),
		targetLine: targetLine,
	})
}

func newAnalyzerWithScope(cfg Config, scope analysisScope) *analysis.Analyzer {
	runCfg := Config{
		ExcludeTests:     cfg.ExcludeTests,
		IncludeGenerated: cfg.IncludeGenerated,
		Strict:           cfg.Strict,
		DisableNoLint:    cfg.DisableNoLint,
		TrustedTypes:     normalizeTrustedTypes(cfg.TrustedTypes),
	}

	a := &analysis.Analyzer{
		Name: "nilguard",
		Doc:  "enforces dominating nil checks before pointer dereferences using flow-sensitive CFG analysis",
		URL:  DocURL,
		Requires: []*analysis.Analyzer{
			inspect.Analyzer,
		},
		Run: func(pass *analysis.Pass) (any, error) {
			return run(pass, runCfg, scope)
		},
	}

	bindFlags(&a.Flags, &runCfg)
	return a
}

type trustedTypesFlag struct {
	target *[]string
}

func (f *trustedTypesFlag) String() string {
	if f == nil || f.target == nil {
		return ""
	}
	return strings.Join(*f.target, ",")
}

func (f *trustedTypesFlag) Set(s string) error {
	parsed, err := parseTrustedTypes(s)
	if err != nil {
		return err
	}
	*f.target = parsed
	return nil
}

func normalizeTrustedTypes(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := make([]string, len(in))
	for i, t := range in {
		out[i] = strings.TrimSpace(t)
	}
	return out
}

func bindFlags(fs *flag.FlagSet, cfg *Config) {
	fs.BoolVar(&cfg.ExcludeTests, "exclude-tests", cfg.ExcludeTests, "exclude _test.go files from analysis")
	fs.BoolVar(&cfg.IncludeGenerated, "include-generated", cfg.IncludeGenerated, "analyze generated files")
	fs.BoolVar(&cfg.Strict, "strict", cfg.Strict, "enable strict nil-check policy across all unguarded pointer and map origins")
	fs.BoolVar(&cfg.DisableNoLint, "disable-nolint", cfg.DisableNoLint, "disable built-in //nolint:nilguard suppression")
	fs.Var(&trustedTypesFlag{target: &cfg.TrustedTypes}, "trusted-types", "comma-separated *pkg/path.Type pointer types trusted without nil checks unless local nil-evidence applies (unioned with built-in defaults)")
}

// ValidateTrustedType reports an error if entry is not a valid *pkg/path.Type
// pointer type specification (after trimming outer whitespace).
func ValidateTrustedType(entry string) error {
	trimmed := strings.TrimSpace(entry)
	if trimmed == "" {
		return fmt.Errorf("must not be empty or whitespace")
	}
	if strings.Contains(trimmed, ",") || strings.ContainsFunc(trimmed, unicode.IsSpace) {
		return fmt.Errorf("%q must be a single *pkg/path.Type entry without commas or whitespace", entry)
	}
	if !strings.HasPrefix(trimmed, "*") {
		return fmt.Errorf("%q must use *pkg/path.Type pointer notation", entry)
	}
	rest := trimmed[1:]
	dot := strings.LastIndexByte(rest, '.')
	if dot <= 0 || dot == len(rest)-1 {
		return fmt.Errorf("%q must match *pkg/path.Type", entry)
	}
	pkgPath := rest[:dot]
	typeName := rest[dot+1:]
	if strings.HasPrefix(pkgPath, ".") || strings.HasSuffix(pkgPath, ".") ||
		strings.HasPrefix(pkgPath, "/") || strings.HasSuffix(pkgPath, "/") ||
		strings.Contains(pkgPath, "//") || strings.Contains(pkgPath, "*") {
		return fmt.Errorf("%q has invalid package path %q", entry, pkgPath)
	}
	if !token.IsIdentifier(typeName) || typeName == "_" {
		return fmt.Errorf("%q has invalid type name %q", entry, typeName)
	}
	return nil
}

func parseTrustedTypes(s string) ([]string, error) {
	if s == "" {
		return nil, nil
	}
	parts := strings.Split(s, ",")
	out := make([]string, 0, len(parts))
	for _, part := range parts {
		trimmed := strings.TrimSpace(part)
		if err := ValidateTrustedType(trimmed); err != nil {
			return nil, fmt.Errorf("trusted-types: invalid entry in %q: %w", s, err)
		}
		out = append(out, trimmed)
	}
	return out, nil
}

func matchesScopeFile(pass *analysis.Pass, f *ast.File, targetFile, resolvedTarget string) bool {
	if f == nil || pass.Fset == nil {
		return false
	}
	tf := pass.Fset.File(f.Pos())
	if tf == nil {
		return false
	}
	clean := filepath.Clean(tf.Name())
	if clean == targetFile {
		return true
	}
	if resolvedTarget != "" {
		if rf, err := filepath.EvalSymlinks(clean); err == nil && filepath.Clean(rf) == resolvedTarget {
			return true
		}
	}
	return false
}

// run retrieves the precomputed inspector, analyzes each function body in the
// package, and emits all resulting diagnostics in deterministic sorted order.
func run(pass *analysis.Pass, cfg Config, scope analysisScope) (any, error) {
	ins := pass.ResultOf[inspect.Analyzer].(*inspector.Inspector)

	noLint := buildNoLintIndex(pass)
	generatedFiles := buildGeneratedFileIndex(pass)
	fileIndex := buildFileIndex(pass)
	trusted := NewTrustedTypeMatcher(cfg.TrustedTypes)
	pkgSummary := buildPkgSummary(pass)
	pkgVars := buildPkgVarIndexWithSummary(pass, pkgSummary)

	nodeFilter := []ast.Node{
		(*ast.FuncDecl)(nil),
		(*ast.FuncLit)(nil),
	}

	analyzeInspector := func(curIns *inspector.Inspector, tc *flowTypeCaches) []pendingDiagnostic {
		enclosingKills := make(map[*ast.FuncLit]*enclosingKillSummary)
		enclosingEntries := make(map[*ast.FuncLit]*closureEntrySeed)
		handledIIFEs := make(map[*ast.FuncLit]bool)
		var out []pendingDiagnostic
		funcDepth := 0
		curIns.Nodes(nodeFilter, func(n ast.Node, push bool) bool {
			if !push {
				funcDepth--
				return false
			}
			if scope.targetLine > 0 && funcDepth == 0 {
				startLine := pass.Fset.Position(n.Pos()).Line
				endLine := pass.Fset.Position(n.End()).Line
				if scope.targetLine < startLine || scope.targetLine > endLine {
					return false
				}
			}
			if cfg.ExcludeTests && isTestFile(pass.Fset, n.Pos()) {
				return false
			}
			if !cfg.IncludeGenerated && isGeneratedFile(pass.Fset, generatedFiles, n.Pos()) {
				return false
			}
			inCgoFile := isCgoFile(pass.Fset, generatedFiles, n.Pos())
			if fl, ok := n.(*ast.FuncLit); ok {
				if inCgoFile && isCgoSynthesizedFuncLit(fl) {
					// Synthesized cmd/cgo IIFEs are walked as part of their enclosing
					// function; keep descending so user-written closures in call args
					// are still visited independently.
					funcDepth++
					return true
				}
				if descend, handled := handledIIFEs[fl]; handled {
					// Direct synchronous IIFEs are emitted inline under their
					// call-site state; descend into reachable IIFEs so nested
					// non-IIFE closures are still analyzed independently.
					if descend {
						funcDepth++
					}
					return descend
				}
			}
			if !cfg.DisableNoLint && noLint.hasFunc(pass.Fset, n) {
				return false
			}

			body := funcBody(n)
			if body == nil {
				return false
			}
			var parentKills *enclosingKillSummary
			var parentEntry *closureEntrySeed
			var funcDecl *ast.FuncDecl
			var funcLit *ast.FuncLit
			switch fn := n.(type) {
			case *ast.FuncDecl:
				funcDecl = fn
			case *ast.FuncLit:
				funcLit = fn
				parentKills = enclosingKills[fn]
				parentEntry = enclosingEntries[fn]
			}
			res := checkFuncWithCache(pass, body, funcType(n), cfg, noLint, fileIndex, inCgoFile, tc, parentKills, funcDecl, funcLit, parentEntry)
			out = append(out, res.diags...)
			if res.childKills != nil {
				for _, child := range res.childLits {
					enclosingKills[child] = res.childKills
				}
			}
			for child, kills := range res.childKillsByLit {
				enclosingKills[child] = kills
			}
			for child, entry := range res.childEntryByLit {
				enclosingEntries[child] = entry
			}
			for lit, descend := range res.handledIIFEs {
				handledIIFEs[lit] = descend
			}
			funcDepth++
			return true
		})
		return out
	}

	filesToAnalyze := pass.Files
	if scope.targetFile != "" {
		resolvedTarget := ""
		if rt, err := filepath.EvalSymlinks(scope.targetFile); err == nil {
			resolvedTarget = filepath.Clean(rt)
		}
		var matched []*ast.File
		for _, f := range pass.Files {
			if matchesScopeFile(pass, f, scope.targetFile, resolvedTarget) {
				matched = append(matched, f)
			}
		}
		filesToAnalyze = matched
	}

	var pending []pendingDiagnostic
	workers := min(runtime.GOMAXPROCS(0), len(filesToAnalyze))
	if scope.targetFile != "" {
		tc := newFlowTypeCaches()
		tc.trusted = trusted
		tc.pkgSummary = pkgSummary
		tc.pkgVars = pkgVars
		if len(filesToAnalyze) > 0 {
			pending = analyzeInspector(inspector.New(filesToAnalyze), tc)
		}
	} else if workers <= 1 {
		tc := newFlowTypeCaches()
		tc.trusted = trusted
		tc.pkgSummary = pkgSummary
		tc.pkgVars = pkgVars
		pending = analyzeInspector(ins, tc)
	} else {
		perFile := make([][]pendingDiagnostic, len(filesToAnalyze))
		var nextIdx atomic.Int64
		var wg sync.WaitGroup
		wg.Add(workers)
		for range workers {
			go func() {
				defer wg.Done()
				tc := newFlowTypeCaches()
				tc.trusted = trusted
				tc.pkgSummary = pkgSummary
				tc.pkgVars = pkgVars
				for {
					idx := int(nextIdx.Add(1) - 1)
					if idx >= len(filesToAnalyze) {
						return
					}
					f := filesToAnalyze[idx]
					if f == nil {
						continue
					}
					perFile[idx] = analyzeInspector(inspector.New([]*ast.File{f}), tc)
				}
			}()
		}
		wg.Wait()
		for _, ds := range perFile {
			pending = append(pending, ds...)
		}
	}

	sortDiagnostics(pending)
	for _, d := range pending {
		pass.Report(analysis.Diagnostic{
			Pos:      d.pos,
			Category: d.category,
			Message:  d.message,
		})
	}

	return nil, nil
}

func funcBody(n ast.Node) *ast.BlockStmt {
	switch fn := n.(type) {
	case *ast.FuncDecl:
		return fn.Body
	case *ast.FuncLit:
		return fn.Body
	default:
		return nil
	}
}

func funcType(n ast.Node) *ast.FuncType {
	switch fn := n.(type) {
	case *ast.FuncDecl:
		return fn.Type
	case *ast.FuncLit:
		return fn.Type
	default:
		return nil
	}
}

func sortDiagnostics(diags []pendingDiagnostic) {
	slices.SortFunc(diags, func(a, b pendingDiagnostic) int {
		if c := cmp.Compare(a.file, b.file); c != 0 {
			return c
		}
		if c := cmp.Compare(a.line, b.line); c != 0 {
			return c
		}
		if c := cmp.Compare(a.col, b.col); c != 0 {
			return c
		}
		if c := cmp.Compare(a.category, b.category); c != 0 {
			return c
		}
		if c := cmp.Compare(a.message, b.message); c != 0 {
			return c
		}
		return cmp.Compare(a.pos, b.pos)
	})
}
