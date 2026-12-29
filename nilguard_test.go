package nilguard_test

import (
	"fmt"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis/analysistest"
)

func TestConfigValidate(t *testing.T) {
	tests := []struct {
		name    string
		cfg     nilguard.Config
		wantErr bool
	}{
		{
			name: "default config",
			cfg:  nilguard.DefaultConfig(),
		},
		{
			name: "valid trusted types",
			cfg: nilguard.Config{
				ExcludeTests:     true,
				IncludeGenerated: true,
				Strict:           true,
				DisableNoLint:    true,
				TrustedTypes: []string{
					"*net/http.Request",
					"*testing.T",
					"*testing.M",
					"*my/pkg.Ctx",
					"*gopkg.in/yaml.v3.Node",
				},
			},
		},
		{
			name: "empty trusted type rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{""},
			},
			wantErr: true,
		},
		{
			name: "whitespace trusted type rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*net/http.Request", "   \t "},
			},
			wantErr: true,
		},
		{
			name: "missing pointer star rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"net/http.Request"},
			},
			wantErr: true,
		},
		{
			name: "missing dot separator rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*Request"},
			},
			wantErr: true,
		},
		{
			name: "comma inside single entry rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*a.A,*b.B"},
			},
			wantErr: true,
		},
		{
			name: "interior whitespace rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*a.A *b.B"},
			},
			wantErr: true,
		},
		{
			name: "leading slash in package path rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*/net/http.Request"},
			},
			wantErr: true,
		},
		{
			name: "trailing slash in package path rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*net/http/.Request"},
			},
			wantErr: true,
		},
		{
			name: "trailing dot in package path rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*net/http..Request"},
			},
			wantErr: true,
		},
		{
			name: "empty package path rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*.Request"},
			},
			wantErr: true,
		},
		{
			name: "empty type name rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*net/http."},
			},
			wantErr: true,
		},
		{
			name: "invalid type name rejected",
			cfg: nilguard.Config{
				TrustedTypes: []string{"*net/http.123Bad"},
			},
			wantErr: true,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			err := tc.cfg.Validate()
			if tc.wantErr && err == nil {
				t.Fatalf("Config.Validate() = nil, want error")
			}
			if !tc.wantErr && err != nil {
				t.Fatalf("Config.Validate() unexpected error: %v", err)
			}
		})
	}
}

func TestNewAnalyzerValidationAndMetadata(t *testing.T) {
	t.Run("rejects invalid config", func(t *testing.T) {
		a, err := nilguard.NewAnalyzer(nilguard.Config{TrustedTypes: []string{"  "}})
		if err == nil {
			t.Fatal("NewAnalyzer() expected error for whitespace TrustedTypes, got nil")
		}
		if a != nil {
			t.Fatalf("NewAnalyzer() returned non-nil analyzer on error")
		}
	})

	t.Run("sets metadata and exports constants", func(t *testing.T) {
		a, err := nilguard.NewAnalyzer(nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("NewAnalyzer() unexpected error: %v", err)
		}
		if a.URL == "" || a.URL != nilguard.DocURL {
			t.Errorf("Analyzer.URL = %q, want %q", a.URL, nilguard.DocURL)
		}
		if nilguard.Analyzer.URL != nilguard.DocURL {
			t.Errorf("default Analyzer.URL = %q, want %q", nilguard.Analyzer.URL, nilguard.DocURL)
		}
		if nilguard.CategoryUnguardedPointer != "NG001" ||
			nilguard.CategoryUnguardedPath != "NG002" ||
			nilguard.CategoryNilMapWrite != "NG003" ||
			nilguard.CategoryIncompleteGuard != "NG004" {
			t.Errorf("unexpected category constants: %q %q %q %q",
				nilguard.CategoryUnguardedPointer,
				nilguard.CategoryUnguardedPath,
				nilguard.CategoryNilMapWrite,
				nilguard.CategoryIncompleteGuard,
			)
		}
	})

	t.Run("trims configured TrustedTypes and exposes flag Value", func(t *testing.T) {
		a, err := nilguard.NewAnalyzer(nilguard.Config{
			TrustedTypes: []string{" *net/http.Request ", "\t*testing.T\t"},
		})
		if err != nil {
			t.Fatalf("NewAnalyzer() unexpected error: %v", err)
		}
		f := a.Flags.Lookup("trusted-types")
		if f == nil {
			t.Fatal("trusted-types flag not registered")
		}
		const want = "*net/http.Request,*testing.T"
		if f.DefValue != want {
			t.Errorf("trusted-types DefValue = %q, want %q", f.DefValue, want)
		}
		if got := f.Value.String(); got != want {
			t.Errorf("trusted-types Value.String() = %q, want %q", got, want)
		}
		if strings.Contains(f.Usage, "reserved") || strings.Contains(f.Usage, "no effect") {
			t.Errorf("trusted-types Usage = %q, should describe active trusted-types nil-check policy", f.Usage)
		}
		strictFlag := a.Flags.Lookup("strict")
		if strictFlag == nil {
			t.Fatal("strict flag not registered")
		}
		if strings.Contains(strictFlag.Usage, "reserved") || strings.Contains(strictFlag.Usage, "no effect") {
			t.Errorf("strict Usage = %q, should describe active strict nil-check policy", strictFlag.Usage)
		}
	})
}

func TestNewAnalyzerIsolationAndFlags(t *testing.T) {
	a1, err := nilguard.NewAnalyzer(nilguard.DefaultConfig())
	if err != nil {
		t.Fatalf("NewAnalyzer(a1): %v", err)
	}
	a2, err := nilguard.NewAnalyzer(nilguard.DefaultConfig())
	if err != nil {
		t.Fatalf("NewAnalyzer(a2): %v", err)
	}

	if err := a1.Flags.Set("disable-nolint", "true"); err != nil {
		t.Fatalf("a1 set disable-nolint: %v", err)
	}
	if err := a1.Flags.Set("include-generated", "true"); err != nil {
		t.Fatalf("a1 set include-generated: %v", err)
	}

	// a1 reports both generated and nolint-annotated functions.
	dirAllReported := writeFiles(t, map[string]string{
		"sample/gen.go": `// Code generated by tool. DO NOT EDIT.

package sample

type S struct{ X int }

func FromGen(p *S) {
	_ = p.X // want "unguarded use of pointer \"p\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}
`,
		"sample/nl.go": `package sample

func FromNoLint(p *S) {
	_ = p.X //nolint:nilguard // want "unguarded use of pointer \"p\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}
`,
	})
	res1 := analysistest.Run(t, dirAllReported, a1, "sample")
	if got := len(res1[0].Diagnostics); got != 2 {
		t.Fatalf("a1 got %d diagnostics, want 2", got)
	}
	for _, d := range res1[0].Diagnostics {
		if d.Category != nilguard.CategoryUnguardedPointer {
			t.Errorf("diagnostic category = %q, want %q", d.Category, nilguard.CategoryUnguardedPointer)
		}
	}

	// a2 keeps default settings: skips generated files and honors //nolint:nilguard.
	dirDefaults := writeFiles(t, map[string]string{
		"sample/gen.go": `// Code generated by tool. DO NOT EDIT.

package sample

type S struct{ X int }

func FromGen(p *S) {
	_ = p.X
}
`,
		"sample/nl.go": `package sample

func FromNoLint(p *S) {
	_ = p.X //nolint:nilguard
}
`,
	})
	res2 := analysistest.Run(t, dirDefaults, a2, "sample")
	if got := len(res2[0].Diagnostics); got != 0 {
		t.Fatalf("a2 got %d diagnostics, want 0 (flag state bled from a1)", got)
	}
}

func TestPublicAnalyzerBugFixesAndDeterminism(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"p/p.go": `package p

type S struct{ X int }
type SPtr = *S

func typeExprSafe() {
	var pp *SPtr
	_ = pp
}

func ShadowedNilFlagged(a, b, c *S) {
	nil := &S{}
	if a != nil {
		_ = a.X // want "unguarded use of pointer \"a\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
	}
	_ = b.X // want "unguarded use of pointer \"b\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
	_ = c.X // want "unguarded use of pointer \"c\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}
`,
	})

	type diagSnap struct {
		pos      string
		category string
		message  string
	}
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run(mode, func(t *testing.T) {
			var baseline []diagSnap
			for i := range 5 {
				a := nilguard.Analyzer
				if strict {
					var err error
					a, err = nilguard.NewAnalyzer(nilguard.Config{Strict: true})
					if err != nil {
						t.Fatalf("NewAnalyzer(Strict: true): %v", err)
					}
				}
				results := analysistest.Run(t, dir, a, "p")
				diags := results[0].Diagnostics
				if len(diags) != 3 {
					t.Fatalf("run %d: got %d diagnostics, want 3", i, len(diags))
				}
				got := make([]diagSnap, len(diags))
				for j, d := range diags {
					if d.Category != nilguard.CategoryUnguardedPointer {
						t.Errorf("run %d diag %d: category = %q, want %q", i, j, d.Category, nilguard.CategoryUnguardedPointer)
					}
					pos := results[0].Pass.Fset.Position(d.Pos)
					got[j] = diagSnap{
						pos:      fmt.Sprintf("%s:%d:%d", filepath.Base(pos.Filename), pos.Line, pos.Column),
						category: d.Category,
						message:  d.Message,
					}
				}
				if i == 0 {
					baseline = got
					continue
				}
				if !slices.Equal(got, baseline) {
					t.Fatalf("run %d: non-deterministic diagnostics: got %+v, want %+v", i, got, baseline)
				}
			}
		})
	}
}

func writeFiles(t *testing.T, files map[string]string) string {
	t.Helper()
	dir, cleanup, err := analysistest.WriteFiles(files)
	if err != nil {
		t.Fatalf("analysistest.WriteFiles: %v", err)
	}
	t.Cleanup(cleanup)
	return dir
}
