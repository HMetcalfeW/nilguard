package golangci

import (
	"slices"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"github.com/golangci/plugin-module-register/register"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
)

func TestPluginRegistration(t *testing.T) {
	ctor, err := register.GetPlugin("nilguard")
	if err != nil {
		t.Fatalf("register.GetPlugin(\"nilguard\") unexpected error: %v", err)
	}
	if ctor == nil {
		t.Fatal("register.GetPlugin(\"nilguard\") returned nil constructor")
	}

	plugin, err := ctor(nil)
	if err != nil {
		t.Fatalf("registered constructor(nil) unexpected error: %v", err)
	}
	if got := plugin.GetLoadMode(); got != register.LoadModeTypesInfo {
		t.Errorf("GetLoadMode() = %q, want %q", got, register.LoadModeTypesInfo)
	}

	analyzers, err := plugin.BuildAnalyzers()
	if err != nil {
		t.Fatalf("BuildAnalyzers() unexpected error: %v", err)
	}
	if len(analyzers) != 1 {
		t.Fatalf("BuildAnalyzers() returned %d analyzers, want 1", len(analyzers))
	}
	if analyzers[0].Name != "nilguard" {
		t.Errorf("analyzer.Name = %q, want %q", analyzers[0].Name, "nilguard")
	}
	if analyzers[0].URL != nilguard.DocURL {
		t.Errorf("analyzer.URL = %q, want %q", analyzers[0].URL, nilguard.DocURL)
	}
}

func defaultPluginConfig() nilguard.Config {
	cfg := nilguard.DefaultConfig()
	cfg.DisableNoLint = true
	return cfg
}

func TestNew(t *testing.T) {
	partialCfg := defaultPluginConfig()
	partialCfg.ExcludeTests = true
	partialCfg.TrustedTypes = []string{"*my/pkg.Ctx"}

	tests := []struct {
		name     string
		settings any
		wantCfg  nilguard.Config
		wantErr  bool
	}{
		{
			name:     "nil settings uses defaults and forces disable-nolint",
			settings: nil,
			wantCfg:  defaultPluginConfig(),
		},
		{
			name:     "empty map uses defaults and forces disable-nolint",
			settings: map[string]any{},
			wantCfg:  defaultPluginConfig(),
		},
		{
			name: "partial settings merge over defaults",
			settings: map[string]any{
				"exclude-tests": true,
				"trusted-types": []string{"*my/pkg.Ctx"},
			},
			wantCfg: partialCfg,
		},
		{
			name: "explicit null settings preserve defaults",
			settings: map[string]any{
				"exclude-tests":     nil,
				"include-generated": nil,
				"strict":            nil,
				"disable-nolint":    nil,
				"trusted-types":     nil,
			},
			wantCfg: defaultPluginConfig(),
		},
		{
			name: "decodes all fields and forces disable-nolint over false",
			settings: map[string]any{
				"exclude-tests":     true,
				"include-generated": true,
				"strict":            true,
				"disable-nolint":    false,
				"trusted-types":     []string{"*net/http.Request", "*testing.T", "*my/pkg.Ctx"},
			},
			wantCfg: nilguard.Config{
				ExcludeTests:     true,
				IncludeGenerated: true,
				Strict:           true,
				DisableNoLint:    true,
				TrustedTypes:     []string{"*net/http.Request", "*testing.T", "*my/pkg.Ctx"},
			},
		},
		{
			name: "rejects empty trusted-types entry",
			settings: map[string]any{
				"trusted-types": []string{""},
			},
			wantErr: true,
		},
		{
			name: "rejects whitespace trusted-types entry",
			settings: map[string]any{
				"trusted-types": []string{"*net/http.Request", " \t "},
			},
			wantErr: true,
		},
		{
			name: "rejects trusted-types entry missing pointer prefix",
			settings: map[string]any{
				"trusted-types": []string{"net/http.Request"},
			},
			wantErr: true,
		},
		{
			name: "rejects trusted-types entry missing package path",
			settings: map[string]any{
				"trusted-types": []string{"*Request"},
			},
			wantErr: true,
		},
		{
			name: "rejects invalid field type",
			settings: map[string]any{
				"strict": "true",
			},
			wantErr: true,
		},
		{
			name: "rejects unknown setting field",
			settings: map[string]any{
				"unknown-option": true,
			},
			wantErr: true,
		},
		{
			name:     "rejects unencodable settings",
			settings: func() {},
			wantErr:  true,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			plugin, err := New(tc.settings)
			if tc.wantErr {
				if err == nil {
					t.Fatalf("New(%v) = %v, nil; want error", tc.settings, plugin)
				}
				if plugin != nil {
					t.Fatalf("New(%v) returned non-nil plugin on error", tc.settings)
				}
				return
			}
			if err != nil {
				t.Fatalf("New(%v) unexpected error: %v", tc.settings, err)
			}

			if got := plugin.GetLoadMode(); got != register.LoadModeTypesInfo {
				t.Errorf("GetLoadMode() = %q, want %q", got, register.LoadModeTypesInfo)
			}

			np, ok := plugin.(*nilguardPlugin)
			if !ok {
				t.Fatalf("New() returned %T, want *nilguardPlugin", plugin)
			}
			assertConfigEqual(t, np.cfg, tc.wantCfg)

			analyzers, err := plugin.BuildAnalyzers()
			if err != nil {
				t.Fatalf("BuildAnalyzers() unexpected error: %v", err)
			}
			if len(analyzers) != 1 {
				t.Fatalf("BuildAnalyzers() len = %d, want 1", len(analyzers))
			}
			assertAnalyzerMetadata(t, analyzers[0])
		})
	}
}

func TestBuildAnalyzersInvalidConfig(t *testing.T) {
	p := &nilguardPlugin{
		cfg: nilguard.Config{
			TrustedTypes: []string{"  "},
		},
	}
	analyzers, err := p.BuildAnalyzers()
	if err == nil {
		t.Fatal("BuildAnalyzers() = nil error, want error for invalid config")
	}
	if analyzers != nil {
		t.Fatalf("BuildAnalyzers() = %v, want nil slice on error", analyzers)
	}
}

func TestApplySettingsPreservesNonZeroBase(t *testing.T) {
	base := nilguard.Config{
		ExcludeTests:     true,
		IncludeGenerated: true,
		Strict:           true,
		TrustedTypes:     []string{"*net/http.Request"},
	}

	falseVal := false
	got := applySettings(base, rawSettings{
		Strict: &falseVal,
	})

	want := nilguard.Config{
		ExcludeTests:     true,
		IncludeGenerated: true,
		Strict:           false,
		TrustedTypes:     []string{"*net/http.Request"},
	}
	assertConfigEqual(t, got, want)
}

func TestPluginAnalyzerBehavior(t *testing.T) {
	tests := []struct {
		name      string
		settings  any
		files     map[string]string
		wantCount int
	}{
		{
			name:     "default settings emit diagnostics on nolint lines for golangci-lint",
			settings: nil,
			files: map[string]string{
				"p/p.go": `package p

type S struct{ X int }

func InlineNoLint(p *S) {
	_ = p.X //nolint:nilguard // want "unguarded use of pointer \"p\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}

func PrevLineNoLint(p *S) {
	//nolint:nilguard
	_ = p.X // want "unguarded use of pointer \"p\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}

//nolint:nilguard
func FuncNoLint(p *S) {
	_ = p.X // want "unguarded use of pointer \"p\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}
`,
			},
			wantCount: 3,
		},
		{
			name: "disable-nolint false in settings is overridden to true",
			settings: map[string]any{
				"disable-nolint": false,
			},
			files: map[string]string{
				"p/p.go": `package p

type S struct{ X int }

func InlineNoLint(p *S) {
	_ = p.X //nolint:nilguard // want "unguarded use of pointer \"p\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}
`,
			},
			wantCount: 1,
		},
		{
			name: "exclude-tests skips test files while analyzing non-test files",
			settings: map[string]any{
				"exclude-tests": true,
			},
			files: map[string]string{
				"p/p.go": `package p

type S struct{ X int }

func Prod(p *S) {
	_ = p.X // want "unguarded use of pointer \"p\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}
`,
				"p/p_test.go": `package p

func Helper(p *S) {
	_ = p.X
}
`,
			},
			wantCount: 1,
		},
		{
			name: "include-generated analyzes generated files",
			settings: map[string]any{
				"include-generated": true,
			},
			files: map[string]string{
				"p/gen.go": `// Code generated by tool. DO NOT EDIT.

package p

type S struct{ X int }

func FromGen(p *S) {
	_ = p.X // want "unguarded use of pointer \"p\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}
`,
			},
			wantCount: 1,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			plugin, err := New(tc.settings)
			if err != nil {
				t.Fatalf("New() unexpected error: %v", err)
			}
			analyzers, err := plugin.BuildAnalyzers()
			if err != nil {
				t.Fatalf("BuildAnalyzers() unexpected error: %v", err)
			}
			if len(analyzers) != 1 {
				t.Fatalf("BuildAnalyzers() len = %d, want 1", len(analyzers))
			}

			dir := writeTestFiles(t, tc.files)
			results := analysistest.Run(t, dir, analyzers[0], "p")
			if got := len(results[0].Diagnostics); got != tc.wantCount {
				t.Fatalf("diagnostics count = %d, want %d", got, tc.wantCount)
			}
		})
	}
}

func assertConfigEqual(t *testing.T, got, want nilguard.Config) {
	t.Helper()
	if got.ExcludeTests != want.ExcludeTests {
		t.Errorf("ExcludeTests = %v, want %v", got.ExcludeTests, want.ExcludeTests)
	}
	if got.IncludeGenerated != want.IncludeGenerated {
		t.Errorf("IncludeGenerated = %v, want %v", got.IncludeGenerated, want.IncludeGenerated)
	}
	if got.Strict != want.Strict {
		t.Errorf("Strict = %v, want %v", got.Strict, want.Strict)
	}
	if got.DisableNoLint != want.DisableNoLint {
		t.Errorf("DisableNoLint = %v, want %v", got.DisableNoLint, want.DisableNoLint)
	}
	if !slices.Equal(got.TrustedTypes, want.TrustedTypes) {
		t.Errorf("TrustedTypes = %v, want %v", got.TrustedTypes, want.TrustedTypes)
	}
}

func assertAnalyzerMetadata(t *testing.T, a *analysis.Analyzer) {
	t.Helper()
	if a.Name != "nilguard" {
		t.Errorf("analyzer.Name = %q, want %q", a.Name, "nilguard")
	}
	if a.URL != nilguard.DocURL {
		t.Errorf("analyzer.URL = %q, want %q", a.URL, nilguard.DocURL)
	}
	if f := a.Flags.Lookup("disable-nolint"); f == nil || f.Value.String() != "true" {
		t.Errorf("disable-nolint flag = %v, want \"true\"", f)
	}
}

func writeTestFiles(t *testing.T, files map[string]string) string {
	t.Helper()
	dir, cleanup, err := analysistest.WriteFiles(files)
	if err != nil {
		t.Fatalf("analysistest.WriteFiles: %v", err)
	}
	t.Cleanup(cleanup)
	return dir
}
