package analyzer

import (
	"cmp"
	"flag"
	"fmt"
	"go/ast"
	"go/token"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
)

// Analyzer is the default nilguard analysis pass entrypoint.
var Analyzer = NewAnalyzer(DefaultConfig())

// NewAnalyzer returns a fresh *analysis.Analyzer initialized from cfg with its
// own isolated CLI flag bindings.
func NewAnalyzer(cfg Config) *analysis.Analyzer {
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
			return run(pass, runCfg)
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
	fs.BoolVar(&cfg.Strict, "strict", cfg.Strict, "enable strict nil-check policy")
	fs.BoolVar(&cfg.DisableNoLint, "disable-nolint", cfg.DisableNoLint, "disable built-in //nolint:nilguard suppression")
	fs.Var(&trustedTypesFlag{target: &cfg.TrustedTypes}, "trusted-types", "comma-separated list of trusted pointer types")
}

func parseTrustedTypes(s string) ([]string, error) {
	if s == "" {
		return nil, nil
	}
	parts := strings.Split(s, ",")
	out := make([]string, 0, len(parts))
	for _, part := range parts {
		trimmed := strings.TrimSpace(part)
		if trimmed == "" {
			return nil, fmt.Errorf("trusted-types: empty entry in %q", s)
		}
		out = append(out, trimmed)
	}
	return out, nil
}

// run retrieves the precomputed inspector, analyzes each function body in the
// package, and emits all resulting diagnostics in deterministic sorted order.
func run(pass *analysis.Pass, cfg Config) (any, error) {
	ins := pass.ResultOf[inspect.Analyzer].(*inspector.Inspector)

	var noLint *noLintIndex
	if !cfg.DisableNoLint {
		noLint = buildNoLintIndex(pass)
	}
	var generatedFiles map[*token.File]bool
	if !cfg.IncludeGenerated {
		generatedFiles = buildGeneratedFileIndex(pass)
	}
	fileIndex := buildFileIndex(pass)

	nodeFilter := []ast.Node{
		(*ast.FuncDecl)(nil),
		(*ast.FuncLit)(nil),
	}

	var pending []pendingDiagnostic
	ins.Nodes(nodeFilter, func(n ast.Node, push bool) bool {
		if !push {
			return false
		}
		if cfg.ExcludeTests && isTestFile(pass.Fset, n.Pos()) {
			return false
		}
		if !cfg.IncludeGenerated && isGeneratedFile(pass.Fset, generatedFiles, n.Pos()) {
			return false
		}
		if !cfg.DisableNoLint && noLint.hasFunc(pass.Fset, n) {
			return false
		}

		body := funcBody(n)
		if body == nil {
			return false
		}
		pending = append(pending, checkFunc(pass, body, cfg, noLint, fileIndex)...)
		return true
	})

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
		if c := cmp.Compare(a.pos, b.pos); c != 0 {
			return c
		}
		if c := cmp.Compare(a.category, b.category); c != 0 {
			return c
		}
		return cmp.Compare(a.message, b.message)
	})
}
