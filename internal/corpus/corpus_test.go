package corpus

import (
	"errors"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis"
)

func TestDefaultManifestAndValidateManifest(t *testing.T) {
	t.Run("default manifest is valid and covers all four domains", func(t *testing.T) {
		specs := DefaultManifest()
		if err := ValidateManifest(specs); err != nil {
			t.Fatalf("ValidateManifest(DefaultManifest()) unexpected error: %v", err)
		}

		domains := make(map[string]bool)
		for _, spec := range specs {
			domains[spec.Domain] = true
		}
		for _, want := range []string{
			DomainHTTPSQL,
			DomainGRPCProtobuf,
			DomainK8sController,
			DomainCLI,
		} {
			if !domains[want] {
				t.Errorf("DefaultManifest() missing domain %q", want)
			}
		}

		// Verify DefaultManifest returns an isolated copy.
		specs[0].Name = "mutated"
		specs[0].Packages[0] = "mutated"
		fresh := DefaultManifest()
		if fresh[0].Name == "mutated" || fresh[0].Packages[0] == "mutated" {
			t.Errorf("DefaultManifest() shares backing state with caller mutation")
		}
	})

	validSpec := RepoSpec{
		Name:     "example",
		Module:   "example.com/repo",
		URL:      "https://example.com/repo.git",
		Commit:   "v1.2.3",
		Domain:   DomainCLI,
		Packages: []string{"./..."},
	}

	tests := []struct {
		name    string
		specs   []RepoSpec
		wantErr string
	}{
		{
			name:    "empty manifest rejected",
			specs:   nil,
			wantErr: "at least one repo",
		},
		{
			name: "missing name rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Name = "  "
				return s
			}()},
			wantErr: "name must not be empty",
		},
		{
			name: "missing module rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Module = ""
				return s
			}()},
			wantErr: "module must not be empty",
		},
		{
			name: "missing url rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.URL = ""
				return s
			}()},
			wantErr: "url must not be empty",
		},
		{
			name: "missing commit rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = ""
				return s
			}()},
			wantErr: "commit must not be empty",
		},
		{
			name: "floating main ref rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "main"
				return s
			}()},
			wantErr: "pinned tag or revision",
		},
		{
			name: "floating HEAD ref rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "HEAD"
				return s
			}()},
			wantErr: "pinned tag or revision",
		},
		{
			name: "missing domain rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Domain = ""
				return s
			}()},
			wantErr: "domain must not be empty",
		},
		{
			name: "empty packages rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Packages = nil
				return s
			}()},
			wantErr: "packages must not be empty",
		},
		{
			name: "blank package entry rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Packages = []string{"./pkg", "  "}
				return s
			}()},
			wantErr: "packages[1] must not be empty",
		},
		{
			name:    "duplicate repo names rejected",
			specs:   []RepoSpec{validSpec, validSpec},
			wantErr: "duplicate repo name",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			err := ValidateManifest(tc.specs)
			if err == nil {
				t.Fatalf("ValidateManifest() = nil, want error containing %q", tc.wantErr)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Errorf("ValidateManifest() error = %q, want substring %q", err.Error(), tc.wantErr)
			}
		})
	}
}

func TestAnalyzeDir(t *testing.T) {
	t.Run("clean fixture has zero findings and zero suppressions", func(t *testing.T) {
		rep, err := AnalyzeDir(filepath.Join("testdata", "clean"), nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(clean) unexpected error: %v", err)
		}
		if rep.Files != 1 {
			t.Errorf("Files = %d, want 1", rep.Files)
		}
		if rep.NonEmptyLOC <= 0 {
			t.Errorf("NonEmptyLOC = %d, want > 0", rep.NonEmptyLOC)
		}
		if rep.Suppressions != 0 || rep.SuppressionsPerKLOC != 0 {
			t.Errorf("Suppressions = %d (%.2f/KLOC), want 0", rep.Suppressions, rep.SuppressionsPerKLOC)
		}
		if len(rep.Findings) != 0 {
			t.Errorf("Findings = %v, want empty", rep.Findings)
		}
		if rep.Strict {
			t.Errorf("Strict = true, want false")
		}
	})

	t.Run("findings fixture counts suppressions per KLOC and skips generated and tests when configured", func(t *testing.T) {
		cfg := nilguard.Config{ExcludeTests: true}
		rep, err := AnalyzeDir(filepath.Join("testdata", "findings"), cfg)
		if err != nil {
			t.Fatalf("AnalyzeDir(findings) unexpected error: %v", err)
		}
		// Only findings.go is counted (gen.go skipped, findings_test.go excluded).
		if rep.Files != 1 {
			t.Errorf("Files = %d, want 1", rep.Files)
		}
		// Two valid directives: inline //nolint:nilguard and //nolint:errcheck,nilguard.
		if rep.Suppressions != 2 {
			t.Errorf("Suppressions = %d, want 2", rep.Suppressions)
		}
		wantPerKLOC := float64(rep.Suppressions) * 1000.0 / float64(rep.NonEmptyLOC)
		if math.Abs(rep.SuppressionsPerKLOC-wantPerKLOC) > 1e-9 {
			t.Errorf("SuppressionsPerKLOC = %f, want %f", rep.SuppressionsPerKLOC, wantPerKLOC)
		}
		// BadDirect, BareNoLintNotSuppressed, ProseCommentNotSuppressed, WrongNameNotSuppressed.
		if len(rep.Findings) != 4 {
			t.Fatalf("len(Findings) = %d, want 4; got %+v", len(rep.Findings), rep.Findings)
		}
		if rep.ByCategory[nilguard.CategoryUnguardedPointer] != 4 {
			t.Errorf("ByCategory[NG001] = %d, want 4", rep.ByCategory[nilguard.CategoryUnguardedPointer])
		}
		for _, f := range rep.Findings {
			if f.File != "findings.go" {
				t.Errorf("Finding.File = %q, want %q", f.File, "findings.go")
			}
		}
	})

	t.Run("include generated, tests, and disable nolint reports all findings", func(t *testing.T) {
		cfg := nilguard.Config{
			IncludeGenerated: true,
			DisableNoLint:    true,
			Strict:           true,
		}
		rep, err := AnalyzeDir(filepath.Join("testdata", "findings"), cfg)
		if err != nil {
			t.Fatalf("AnalyzeDir(findings all) unexpected error: %v", err)
		}
		if !rep.Strict {
			t.Errorf("Strict = false, want true")
		}
		// findings.go + gen.go + findings_test.go (no duplicate counting).
		if rep.Files != 3 {
			t.Errorf("Files = %d, want 3", rep.Files)
		}
		// 2 in findings.go + 1 in gen.go.
		if rep.Suppressions != 3 {
			t.Errorf("Suppressions = %d, want 3", rep.Suppressions)
		}
		// 6 in findings.go + 2 in gen.go + 1 in findings_test.go.
		if len(rep.Findings) != 9 {
			t.Fatalf("len(Findings) = %d, want 9; got %+v", len(rep.Findings), rep.Findings)
		}
	})

	t.Run("standalone temp dir without go.mod runs offline", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "standalone.go"), `package standalone

import "fmt"

type Box struct{ V int }

func Print(b *Box) {
	fmt.Println(b.V)
}
`)
		rep, err := AnalyzeDir(tmp, nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(standalone) unexpected error: %v", err)
		}
		if len(rep.Findings) != 1 {
			t.Fatalf("len(Findings) = %d, want 1; got %+v", len(rep.Findings), rep.Findings)
		}
		if rep.Findings[0].File != "standalone.go" {
			t.Errorf("Finding.File = %q, want standalone.go", rep.Findings[0].File)
		}
	})

	errCases := []struct {
		name    string
		setup   func(t *testing.T) string
		cfg     nilguard.Config
		wantErr string
	}{
		{
			name:    "invalid config rejected",
			setup:   func(t *testing.T) string { return filepath.Join("testdata", "clean") },
			cfg:     nilguard.Config{TrustedTypes: []string{"  "}},
			wantErr: "create analyzer",
		},
		{
			name:    "empty dir path rejected",
			setup:   func(t *testing.T) string { return "  " },
			cfg:     nilguard.DefaultConfig(),
			wantErr: "must not be empty",
		},
		{
			name:    "nonexistent dir rejected",
			setup:   func(t *testing.T) string { return filepath.Join("testdata", "does-not-exist") },
			cfg:     nilguard.DefaultConfig(),
			wantErr: "stat",
		},
		{
			name: "file path instead of dir rejected",
			setup: func(t *testing.T) string {
				return filepath.Join("testdata", "clean", "clean.go")
			},
			cfg:     nilguard.DefaultConfig(),
			wantErr: "not a directory",
		},
		{
			name: "empty directory with no go files rejected",
			setup: func(t *testing.T) string {
				return t.TempDir()
			},
			cfg:     nilguard.DefaultConfig(),
			wantErr: "no Go packages found",
		},
		{
			name: "package with type error rejected",
			setup: func(t *testing.T) string {
				d := t.TempDir()
				writeTestFile(t, filepath.Join(d, "broken.go"), "package broken\nfunc F() { _ = undefinedVar }\n")
				return d
			},
			cfg:     nilguard.DefaultConfig(),
			wantErr: "load errors",
		},
	}

	for _, tc := range errCases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := AnalyzeDir(tc.setup(t), tc.cfg)
			if err == nil {
				t.Fatalf("AnalyzeDir() = nil error, want error containing %q", tc.wantErr)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Errorf("AnalyzeDir() error = %q, want substring %q", err.Error(), tc.wantErr)
			}
		})
	}
}

func TestRunPassSafeRecoversPanicAndErrors(t *testing.T) {
	t.Run("recovers panic as error", func(t *testing.T) {
		panicking := &analysis.Analyzer{
			Name: "panicker",
			Doc:  "test panicking analyzer",
			Run: func(*analysis.Pass) (any, error) {
				panic("boom")
			},
		}
		_, err := runPassSafe(panicking, &analysis.Pass{})
		if err == nil || !strings.Contains(err.Error(), "panic: boom") {
			t.Fatalf("runPassSafe() err = %v, want panic: boom", err)
		}
	})

	t.Run("propagates returned error", func(t *testing.T) {
		failing := &analysis.Analyzer{
			Name: "failer",
			Doc:  "test failing analyzer",
			Run: func(*analysis.Pass) (any, error) {
				return nil, errors.New("analysis failed")
			},
		}
		_, err := runPassSafe(failing, &analysis.Pass{})
		if err == nil || !strings.Contains(err.Error(), "analysis failed") {
			t.Fatalf("runPassSafe() err = %v, want analysis failed", err)
		}
	})

	t.Run("panic inside analyzer tree on real package returns error", func(t *testing.T) {
		rootDir, err := resolveDir(filepath.Join("testdata", "clean"))
		if err != nil {
			t.Fatalf("resolveDir: %v", err)
		}
		pkgs, err := loadPackages(rootDir, []string{"./..."}, false, nil)
		if err != nil {
			t.Fatalf("loadPackages: %v", err)
		}
		reqPanicker := &analysis.Analyzer{
			Name: "reqpanicker",
			Doc:  "panics in required pass",
			Run: func(*analysis.Pass) (any, error) {
				panic("req boom")
			},
		}
		parent := &analysis.Analyzer{
			Name:     "parent",
			Doc:      "depends on reqpanicker",
			Requires: []*analysis.Analyzer{reqPanicker},
			Run:      func(*analysis.Pass) (any, error) { return nil, nil },
		}
		_, err = runAnalyzerOnPackage(parent, pkgs[0], rootDir)
		if err == nil || !strings.Contains(err.Error(), "req boom") {
			t.Fatalf("runAnalyzerOnPackage() err = %v, want req boom", err)
		}
	})
}

func TestDiffReportsAndFormatters(t *testing.T) {
	t.Run("end-to-end diff on before and after fixtures", func(t *testing.T) {
		before, err := AnalyzeDir(filepath.Join("testdata", "diff_before"), nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(diff_before): %v", err)
		}
		after, err := AnalyzeDir(filepath.Join("testdata", "diff_after"), nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(diff_after): %v", err)
		}

		diff := DiffReports(before, after)
		if diff.UnchangedCount != 1 {
			t.Errorf("UnchangedCount = %d, want 1", diff.UnchangedCount)
		}
		if len(diff.Added) != 1 {
			t.Errorf("len(Added) = %d, want 1; got %+v", len(diff.Added), diff.Added)
		}
		if len(diff.Removed) != 1 {
			t.Errorf("len(Removed) = %d, want 1; got %+v", len(diff.Removed), diff.Removed)
		}

		diffText := FormatDiff(diff)
		for _, want := range []string{
			"Diff: +1 added, -1 removed, 1 unchanged",
			"Added:",
			"+ sample.go:",
			"Removed:",
			"- sample.go:",
		} {
			if !strings.Contains(diffText, want) {
				t.Errorf("FormatDiff() missing %q:\n%s", want, diffText)
			}
		}
	})

	t.Run("deterministic sorting and set deduplication", func(t *testing.T) {
		f1 := Finding{File: "a.go", Line: 5, Col: 2, Category: "NG001", Message: "m1"}
		f2 := Finding{File: "a.go", Line: 10, Col: 1, Category: "NG002", Message: "m2"}
		f3 := Finding{File: "b.go", Line: 3, Col: 4, Category: "NG001", Message: "m3"}
		f4 := Finding{File: "b.go", Line: 3, Col: 4, Category: "NG002", Message: "m4"}
		f5 := Finding{File: "b.go", Line: 3, Col: 4, Category: "NG002", Message: "m5"}

		before := Report{Findings: []Finding{f3, f1, f1, f2}}
		after := Report{Findings: []Finding{f5, f4, f1}}

		diff := DiffReports(before, after)
		if diff.UnchangedCount != 1 {
			t.Errorf("UnchangedCount = %d, want 1", diff.UnchangedCount)
		}
		wantAdded := []Finding{f4, f5}
		if !slices.Equal(diff.Added, wantAdded) {
			t.Errorf("Added = %+v, want %+v", diff.Added, wantAdded)
		}
		wantRemoved := []Finding{f2, f3}
		if !slices.Equal(diff.Removed, wantRemoved) {
			t.Errorf("Removed = %+v, want %+v", diff.Removed, wantRemoved)
		}
	})

	t.Run("FormatReport default and strict outputs", func(t *testing.T) {
		emptyRep := Report{Target: "./clean", Files: 1, NonEmptyLOC: 10}
		gotEmpty := FormatReport(emptyRep)
		for _, want := range []string{
			"Target: ./clean (mode: default)",
			"Files: 1 | Non-empty LOC: 10 | Suppressions: 0 (0.00/KLOC)",
			"Findings: 0",
		} {
			if !strings.Contains(gotEmpty, want) {
				t.Errorf("FormatReport(empty) missing %q:\n%s", want, gotEmpty)
			}
		}

		strictRep := Report{
			Target:              "./pkg",
			Strict:              true,
			Files:               2,
			NonEmptyLOC:         200,
			Suppressions:        1,
			SuppressionsPerKLOC: 5.0,
			Findings: []Finding{
				{File: "b.go", Line: 8, Col: 3, Category: "NG002", Message: "path"},
				{File: "a.go", Line: 4, Col: 2, Category: "NG001", Message: "ptr"},
			},
			ByCategory: map[string]int{"NG002": 1, "NG001": 1},
		}
		gotStrict := FormatReport(strictRep)
		for _, want := range []string{
			"Target: ./pkg (mode: strict)",
			"Suppressions: 1 (5.00/KLOC)",
			"Findings: 2",
			"Categories: NG001=1, NG002=1",
			"  a.go:4:2 [NG001] ptr",
			"  b.go:8:3 [NG002] path",
		} {
			if !strings.Contains(gotStrict, want) {
				t.Errorf("FormatReport(strict) missing %q:\n%s", want, gotStrict)
			}
		}
		if strings.Index(gotStrict, "a.go:4:2") > strings.Index(gotStrict, "b.go:8:3") {
			t.Errorf("FormatReport() did not sort findings:\n%s", gotStrict)
		}
	})

	t.Run("FormatDiff empty diff omits added and removed sections", func(t *testing.T) {
		got := FormatDiff(DiffReport{UnchangedCount: 3})
		if got != "Diff: +0 added, -0 removed, 3 unchanged\n" {
			t.Errorf("FormatDiff(empty) = %q", got)
		}
	})
}

func TestFindGuards(t *testing.T) {
	t.Run("finds positive guards and ignores non-guards, generated, and test files", func(t *testing.T) {
		sites, err := FindGuards(filepath.Join("testdata", "guards"))
		if err != nil {
			t.Fatalf("FindGuards(guards) unexpected error: %v", err)
		}

		want := []GuardSite{
			{File: "dot_err.go", Line: 6, Pointer: "u", Kind: "return"},
			{File: "grouped_err.go", Line: 9, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 12, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 19, Pointer: "n", Kind: "return"},
			{File: "guards.go", Line: 26, Pointer: "u", Kind: "panic"},
			{File: "guards.go", Line: 33, Pointer: "a", Kind: "return"},
			{File: "guards.go", Line: 36, Pointer: "b", Kind: "return"},
			{File: "guards.go", Line: 45, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 56, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 68, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 82, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 94, Pointer: "u", Kind: "return"},
			{File: "only_err.go", Line: 6, Pointer: "u", Kind: "return"},
		}
		if !slices.Equal(sites, want) {
			t.Fatalf("FindGuards(guards) mismatch:\ngot:  %+v\nwant: %+v", sites, want)
		}
	})

	t.Run("returns empty slice for package with no matching guards", func(t *testing.T) {
		sites, err := FindGuards(filepath.Join("testdata", "clean"))
		if err != nil {
			t.Fatalf("FindGuards(clean) unexpected error: %v", err)
		}
		if len(sites) != 0 {
			t.Errorf("FindGuards(clean) = %+v, want empty", sites)
		}
	})

	t.Run("invalid directory returns error", func(t *testing.T) {
		_, err := FindGuards(filepath.Join("testdata", "no-such-dir"))
		if err == nil {
			t.Fatal("FindGuards(missing) = nil error, want error")
		}
	})
}

func TestRunGuardDeletion(t *testing.T) {
	t.Run("detects every deleted guard in guards fixture with unused import pruning", func(t *testing.T) {
		cfg := nilguard.Config{
			Strict:        true,
			DisableNoLint: true,
		}
		rep, err := RunGuardDeletion(filepath.Join("testdata", "guards"), cfg)
		if err != nil {
			t.Fatalf("RunGuardDeletion(guards) unexpected error: %v", err)
		}
		if rep.TotalGuards != 13 {
			t.Fatalf("TotalGuards = %d, want 13", rep.TotalGuards)
		}
		if rep.Errors != 0 {
			t.Fatalf("Errors = %d, want 0; results=%+v", rep.Errors, rep.Results)
		}
		if rep.Missed != 0 {
			t.Fatalf("Missed = %d, want 0; results=%+v", rep.Missed, rep.Results)
		}
		if rep.Detected != 13 || rep.RecallRate != 1.0 {
			t.Errorf("Detected=%d RecallRate=%.2f, want 13 and 1.00", rep.Detected, rep.RecallRate)
		}
		for _, res := range rep.Results {
			if !res.Detected || len(res.Diagnostics) == 0 {
				t.Errorf("guard %+v not detected with diagnostics: %+v", res.Site, res)
			}
		}
	})

	t.Run("respects DisableNoLint toggle for missed vs detected recall", func(t *testing.T) {
		dir := filepath.Join("testdata", "nolint_guard")

		missedRep, err := RunGuardDeletion(dir, nilguard.Config{Strict: true, DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolint_guard, DisableNoLint=false): %v", err)
		}
		if missedRep.TotalGuards != 1 || missedRep.Missed != 1 || missedRep.Detected != 0 || missedRep.RecallRate != 0 {
			t.Errorf("DisableNoLint=false report = %+v, want Total=1 Missed=1 Detected=0 Recall=0", missedRep)
		}

		detectedRep, err := RunGuardDeletion(dir, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolint_guard, DisableNoLint=true): %v", err)
		}
		if detectedRep.TotalGuards != 1 || detectedRep.Detected != 1 || detectedRep.Missed != 0 || detectedRep.RecallRate != 1.0 {
			t.Errorf("DisableNoLint=true report = %+v, want Total=1 Detected=1 Missed=0 Recall=1.0", detectedRep)
		}
	})

	t.Run("zero-guard package reports zero recall without error", func(t *testing.T) {
		rep, err := RunGuardDeletion(filepath.Join("testdata", "clean"), nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(clean): %v", err)
		}
		if rep.TotalGuards != 0 || rep.RecallRate != 0 || len(rep.Results) != 0 {
			t.Errorf("clean recall report = %+v, want all zero", rep)
		}
	})

	t.Run("mutation causing compile error is recorded in Errors", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "localvar.go"), `package localvar

type Item struct{ V int }

func WithLocalOnlyInGuard(it *Item) int {
	msg := "nil item"
	if it == nil {
		panic(msg)
	}
	return it.V
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(localvar): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Errors != 1 || rep.Detected != 0 || rep.RecallRate != 0 {
			t.Errorf("localvar recall report = %+v, want Total=1 Errors=1 Detected=0", rep)
		}
		if rep.Results[0].Err == nil {
			t.Errorf("expected non-nil Err on uncompilable mutation")
		}
	})

	t.Run("invalid config and missing dir return errors", func(t *testing.T) {
		if _, err := RunGuardDeletion(filepath.Join("testdata", "clean"), nilguard.Config{TrustedTypes: []string{""}}); err == nil {
			t.Errorf("RunGuardDeletion(invalid cfg) = nil error, want error")
		}
		if _, err := RunGuardDeletion(filepath.Join("testdata", "missing"), nilguard.DefaultConfig()); err == nil {
			t.Errorf("RunGuardDeletion(missing dir) = nil error, want error")
		}
	})
}

func TestAnalyzePackages(t *testing.T) {
	t.Run("analyzes only matched package patterns", func(t *testing.T) {
		rep, err := AnalyzePackages("testdata", []string{"./clean"}, nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzePackages(./clean) unexpected error: %v", err)
		}
		if rep.Files != 1 || len(rep.Findings) != 0 {
			t.Errorf("AnalyzePackages(./clean) got Files=%d Findings=%d, want 1 and 0", rep.Files, len(rep.Findings))
		}

		multi, err := AnalyzePackages("testdata", []string{"./clean", "./findings"}, nilguard.Config{ExcludeTests: true})
		if err != nil {
			t.Fatalf("AnalyzePackages(./clean, ./findings) unexpected error: %v", err)
		}
		if multi.Files != 2 || len(multi.Findings) != 4 || multi.Suppressions != 2 {
			t.Errorf("multi report = Files:%d Findings:%d Suppressions:%d, want 2, 4, 2",
				multi.Files, len(multi.Findings), multi.Suppressions)
		}
	})

	errCases := []struct {
		name     string
		patterns []string
		wantErr  string
	}{
		{
			name:     "empty patterns rejected",
			patterns: nil,
			wantErr:  "package patterns must not be empty",
		},
		{
			name:     "blank pattern entry rejected",
			patterns: []string{"./clean", "   "},
			wantErr:  "package patterns[1] must not be empty",
		},
	}
	for _, tc := range errCases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := AnalyzePackages("testdata", tc.patterns, nilguard.DefaultConfig())
			if err == nil || !strings.Contains(err.Error(), tc.wantErr) {
				t.Fatalf("AnalyzePackages() err = %v, want substring %q", err, tc.wantErr)
			}
		})
	}
}

func TestRunGuardDeletionOverlayAndMultiPackage(t *testing.T) {
	t.Run("runs directly on internal/analyzer with external module deps", func(t *testing.T) {
		rep, err := RunGuardDeletion(filepath.Join("..", "analyzer"), nilguard.Config{
			Strict:        true,
			DisableNoLint: true,
			ExcludeTests:  true,
		})
		if err != nil {
			t.Fatalf("RunGuardDeletion(../analyzer) unexpected error: %v", err)
		}
		if rep.Errors != 0 {
			t.Fatalf("RunGuardDeletion(../analyzer) Errors = %d, want 0; results=%+v", rep.Errors, rep.Results)
		}
		if rep.TotalGuards == 0 {
			t.Fatalf("RunGuardDeletion(../analyzer) TotalGuards = 0, want > 0")
		}
		if rep.Detected == 0 {
			t.Fatalf("RunGuardDeletion(../analyzer) Detected = 0, want > 0")
		}
		if rep.Detected+rep.Missed+rep.Errors != rep.TotalGuards {
			t.Errorf("counts do not sum to TotalGuards: %+v", rep)
		}
	})

	t.Run("handles multi-package module with intra-module sibling imports", func(t *testing.T) {
		modRoot := t.TempDir()
		writeTestFile(t, filepath.Join(modRoot, "go.mod"), "module example.com/multimod\n\ngo 1.25\n")
		if err := os.MkdirAll(filepath.Join(modRoot, "model"), 0o755); err != nil {
			t.Fatalf("mkdir model: %v", err)
		}
		if err := os.MkdirAll(filepath.Join(modRoot, "service"), 0o755); err != nil {
			t.Fatalf("mkdir service: %v", err)
		}
		writeTestFile(t, filepath.Join(modRoot, "model", "user.go"), `package model

type User struct {
	Name string
}
`)
		writeTestFile(t, filepath.Join(modRoot, "service", "greet.go"), `package service

import "example.com/multimod/model"

func Greet(u *model.User) string {
	if u == nil {
		return "guest"
	}
	return u.Name
}
`)
		rep, err := RunGuardDeletion(modRoot, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(multimod) unexpected error: %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("multimod recall report = %+v, want Total=1 Detected=1 Errors=0 Recall=1.0", rep)
		}
		if len(rep.Results) != 1 || len(rep.Results[0].Diagnostics) == 0 {
			t.Fatalf("expected matched diagnostics for multimod guard: %+v", rep.Results)
		}
		if got, want := rep.Results[0].Diagnostics[0].File, rep.Results[0].Site.File; got != want {
			t.Errorf("Diagnostics[0].File = %q, want %q", got, want)
		}
	})
}

func TestRunGuardDeletionExcludesPreGuardAndNestedFuncLit(t *testing.T) {
	t.Run("pre-guard deref diagnostic does not falsely mark guard detected", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/preguard\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "preguard.go"), `package preguard

type User struct{ Name string }

func PreAndPost(u *User) string {
	_ = u.Name
	if u == nil {
		return ""
	}
	return u.Name
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(preguard) unexpected error: %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 0 || rep.Missed != 1 || rep.Errors != 0 {
			t.Fatalf("preguard report = %+v, want Total=1 Detected=0 Missed=1 Errors=0", rep)
		}
	})

	t.Run("pre-existing finding inside nested FuncLit does not falsely mark outer guard detected", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nestedlit\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "nested.go"), `package nestedlit

type User struct{ Name string }

func OuterWithNestedLit(u *User) string {
	if u == nil {
		return ""
	}
	fn := func() {
		_ = u.Name
	}
	fn()
	return u.Name //nolint:nilguard // keep outer post-guard deref suppressed when DisableNoLint is false
}
`)
		missedRep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nested, DisableNoLint=false): %v", err)
		}
		if missedRep.TotalGuards != 1 || missedRep.Detected != 0 || missedRep.Missed != 1 || missedRep.Errors != 0 {
			t.Fatalf("nested DisableNoLint=false report = %+v, want Total=1 Detected=0 Missed=1 Errors=0", missedRep)
		}

		detectedRep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nested, DisableNoLint=true): %v", err)
		}
		if detectedRep.TotalGuards != 1 || detectedRep.Detected != 1 || detectedRep.Missed != 0 || detectedRep.Errors != 0 {
			t.Fatalf("nested DisableNoLint=true report = %+v, want Total=1 Detected=1 Missed=0 Errors=0", detectedRep)
		}
	})

	t.Run("matchDeletionFindings enforces post-guard bounds and nested FuncLit exclusion", func(t *testing.T) {
		target := guardTarget{
			site:        GuardSite{File: "a.go", Line: 10, Pointer: "u", Kind: "return"},
			baseFile:    "a.go",
			funcEndLine: 25,
			nestedLitSpans: []posSpan{
				{startLine: 14, startCol: 10, endLine: 16, endCol: 2},
			},
		}

		tests := []struct {
			name    string
			finding Finding
			want    bool
		}{
			{
				name:    "before guard rejected",
				finding: Finding{File: "a.go", Line: 8, Col: 5, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "on guard line rejected",
				finding: Finding{File: "a.go", Line: 10, Col: 5, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "inside nested FuncLit body rejected",
				finding: Finding{File: "a.go", Line: 15, Col: 3, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "same line after FuncLit start rejected",
				finding: Finding{File: "a.go", Line: 14, Col: 18, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "same line before FuncLit start accepted",
				finding: Finding{File: "a.go", Line: 14, Col: 2, Message: `pointer "u" unguarded`},
				want:    true,
			},
			{
				name:    "same line after FuncLit end accepted",
				finding: Finding{File: "a.go", Line: 16, Col: 5, Message: `pointer "u" unguarded`},
				want:    true,
			},
			{
				name:    "post-guard outer deref accepted",
				finding: Finding{File: "a.go", Line: 20, Col: 9, Message: `pointer "u" unguarded`},
				want:    true,
			},
			{
				name:    "after function end rejected",
				finding: Finding{File: "a.go", Line: 26, Col: 9, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "different file rejected",
				finding: Finding{File: "b.go", Line: 20, Col: 9, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "different pointer rejected",
				finding: Finding{File: "a.go", Line: 20, Col: 9, Message: `pointer "v" unguarded`},
				want:    false,
			},
		}

		for _, tc := range tests {
			t.Run(tc.name, func(t *testing.T) {
				got := len(matchDeletionFindings([]Finding{tc.finding}, target)) > 0
				if got != tc.want {
					t.Errorf("matchDeletionFindings(%+v) = %v, want %v", tc.finding, got, tc.want)
				}
			})
		}
	})
}

func TestRunGuardDeletionInlineSemicolonAndMixedDotImports(t *testing.T) {
	tests := []struct {
		name string
		src  string
	}{
		{
			name: "inline semicolon first import unused",
			src: `package semitest

import ("errors"; "strings")

type User struct{ Name string }

func First(u *User) (string, error) {
	if u == nil {
		return "", errors.New("nil")
	}
	return strings.ToUpper(u.Name), nil
}
`,
		},
		{
			name: "inline semicolon second import unused",
			src: `package semitest

import ("strings"; "errors")

type User struct{ Name string }

func Second(u *User) (string, error) {
	if u == nil {
		return "", errors.New("nil")
	}
	return strings.ToUpper(u.Name), nil
}
`,
		},
		{
			name: "grouped dot import unused while sibling import stays used",
			src: `package semitest

import (
	. "errors"
	"strings"
)

type User struct{ Name string }

func DotAndSibling(u *User) (string, error) {
	if u == nil {
		return "", New("nil")
	}
	return strings.ToUpper(u.Name), nil
}
`,
		},
		{
			name: "dot import kept when also used outside guard",
			src: `package semitest

import . "errors"

type User struct{ Name string }

func DotUsedOutside(u *User) (string, error) {
	if u == nil {
		return "", New("nil")
	}
	if u.Name == "" {
		return "", New("empty")
	}
	return u.Name, nil
}
`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/semitest\n\ngo 1.25\n")
			writeTestFile(t, filepath.Join(tmp, "sample.go"), tc.src)

			rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
			if err != nil {
				t.Fatalf("RunGuardDeletion() unexpected error: %v", err)
			}
			if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Errors != 0 || rep.RecallRate != 1.0 {
				t.Fatalf("report = %+v, want Total=1 Detected=1 Errors=0 Recall=1.0", rep)
			}
		})
	}
}

func TestSelfAnalysisAnalyzer(t *testing.T) {
	rep, err := AnalyzeDir(filepath.Join("..", "analyzer"), nilguard.Config{ExcludeTests: true})
	if err != nil {
		t.Fatalf("AnalyzeDir(../analyzer) failed (expected 0 panics/errors): %v", err)
	}
	if rep.Files == 0 {
		t.Errorf("self-analysis Files = 0, want > 0")
	}
	if rep.NonEmptyLOC == 0 {
		t.Errorf("self-analysis NonEmptyLOC = 0, want > 0")
	}
	if rep.SuppressionsPerKLOC < 0 {
		t.Errorf("self-analysis SuppressionsPerKLOC = %f, want >= 0", rep.SuppressionsPerKLOC)
	}

	formatted := FormatReport(rep)
	if !strings.Contains(formatted, "Non-empty LOC:") {
		t.Errorf("FormatReport(self) missing metrics:\n%s", formatted)
	}
}

func TestOptInLocalCorpus(t *testing.T) {
	corpusRoot := strings.TrimSpace(os.Getenv("NILGUARD_CORPUS_DIR"))
	if corpusRoot == "" {
		t.Skip("set NILGUARD_CORPUS_DIR to a directory of pre-checked-out manifest repos to run corpus dogfooding")
	}

	for _, spec := range DefaultManifest() {
		repoDir := filepath.Join(corpusRoot, spec.Name)
		if _, err := os.Stat(repoDir); err != nil {
			t.Logf("skipping %s (%s not present)", spec.Name, repoDir)
			continue
		}
		t.Run(spec.Name, func(t *testing.T) {
			rep, err := AnalyzePackages(repoDir, spec.Packages, nilguard.Config{ExcludeTests: true})
			if err != nil {
				t.Fatalf("AnalyzePackages(%s, %v) failed: %v", spec.Name, spec.Packages, err)
			}
			t.Log("\n" + FormatReport(rep))
		})
	}
}

func writeTestFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}
