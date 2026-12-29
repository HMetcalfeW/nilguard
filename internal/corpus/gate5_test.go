package corpus

import (
	"fmt"
	"math"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
)

func TestAuditLabelValidateAndRequiresSuppression(t *testing.T) {
	valid := []struct {
		label       AuditLabel
		wantRequire bool
	}{
		{AuditAccepted, false},
		{AuditPolicyNoise, true},
		{AuditKnownLimitation, true},
		{AuditFactuallyWrong, true},
	}
	for _, tc := range valid {
		if err := tc.label.Validate(); err != nil {
			t.Errorf("AuditLabel(%q).Validate() unexpected error: %v", tc.label, err)
		}
		if got := tc.label.RequiresSuppression(); got != tc.wantRequire {
			t.Errorf("AuditLabel(%q).RequiresSuppression() = %v, want %v", tc.label, got, tc.wantRequire)
		}
	}

	for _, bad := range []AuditLabel{"", "actionable", "false-positive", "ACCEPTED"} {
		if err := bad.Validate(); err == nil {
			t.Errorf("AuditLabel(%q).Validate() = nil, want error", bad)
		}
		if bad.RequiresSuppression() {
			t.Errorf("AuditLabel(%q).RequiresSuppression() = true, want false", bad)
		}
	}
}

func TestSampleFindingsDeterminismAndGolden(t *testing.T) {
	t.Run("multi-repo sampling is order-independent, non-mutating, uses Repo over Target, and matches exact PCG Fisher-Yates golden", func(t *testing.T) {
		repA := &Report{
			Repo:         "chi",
			Target:       "/machine-a/checkout/chi",
			ExcludeTests: true,
			GOOS:         "linux",
			GOARCH:       "amd64",
			GoVersion:    "go1.25.0",
			Findings: []Finding{
				{File: "mux.go", Line: 42, Col: 10, Category: "NG001", Message: "msg-z"},
				{File: "mux.go", Line: 42, Col: 10, Category: "NG001", Message: "msg-a"},
				{File: "mux.go", Line: 42, Col: 10, Category: "NG002", Message: "msg-cat"},
				{File: "mux.go", Line: 42, Col: 3, Category: "NG001", Message: "msg-col"},
				{File: "mux.go", Line: 10, Col: 5, Category: "NG001", Message: "msg-line"},
				{File: "a.go", Line: 99, Col: 1, Category: "NG003", Message: "msg-file"},
			},
		}
		repB := &Report{
			Target:       "cobra", // Repo omitted: falls back to Target
			ExcludeTests: true,
			GOOS:         "linux",
			GOARCH:       "amd64",
			GoVersion:    "go1.25.0",
			Findings: []Finding{
				{File: "command.go", Line: 20, Col: 4, Category: "NG001", Message: "cobra-2"},
				{File: "command.go", Line: 10, Col: 4, Category: "NG004", Message: "cobra-1"},
			},
		}

		origA := slices.Clone(repA.Findings)
		origB := slices.Clone(repB.Findings)

		// Sample with reports in forward order vs reversed order, reversed findings,
		// and a different machine-specific Target path for repA.
		sample1, err := SampleFindings([]*Report{repA, repB}, DefaultGate5Seed, 5)
		if err != nil {
			t.Fatalf("SampleFindings(forward): %v", err)
		}
		if !slices.Equal(repA.Findings, origA) || !slices.Equal(repB.Findings, origB) {
			t.Fatalf("SampleFindings mutated input reports")
		}

		repARev := &Report{Repo: "chi", Target: "/machine-b/ci/chi", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", Findings: slices.Clone(repA.Findings)}
		slices.Reverse(repARev.Findings)
		repBRev := &Report{Target: repB.Target, ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", Findings: slices.Clone(repB.Findings)}
		slices.Reverse(repBRev.Findings)

		sample2, err := SampleFindings([]*Report{repBRev, repARev}, DefaultGate5Seed, 5)
		if err != nil {
			t.Fatalf("SampleFindings(reversed): %v", err)
		}
		if !slices.Equal(sample1, sample2) {
			t.Fatalf("SampleFindings not invariant to input ordering:\n  got1=%+v\n  got2=%+v", sample1, sample2)
		}
		if len(sample1) != 5 || cap(sample1) != 5 {
			t.Fatalf("SampleFindings len=%d cap=%d, want len=5 cap=5", len(sample1), cap(sample1))
		}

		// Golden verification against independent sorted canonical list + PCG(20260200, 0) Fisher-Yates.
		sortedGolden := []SampledFinding{
			{Repo: "chi", Finding: Finding{File: "a.go", Line: 99, Col: 1, Category: "NG003", Message: "msg-file"}},
			{Repo: "chi", Finding: Finding{File: "mux.go", Line: 10, Col: 5, Category: "NG001", Message: "msg-line"}},
			{Repo: "chi", Finding: Finding{File: "mux.go", Line: 42, Col: 3, Category: "NG001", Message: "msg-col"}},
			{Repo: "chi", Finding: Finding{File: "mux.go", Line: 42, Col: 10, Category: "NG001", Message: "msg-a"}},
			{Repo: "chi", Finding: Finding{File: "mux.go", Line: 42, Col: 10, Category: "NG001", Message: "msg-z"}},
			{Repo: "chi", Finding: Finding{File: "mux.go", Line: 42, Col: 10, Category: "NG002", Message: "msg-cat"}},
			{Repo: "cobra", Finding: Finding{File: "command.go", Line: 10, Col: 4, Category: "NG004", Message: "cobra-1"}},
			{Repo: "cobra", Finding: Finding{File: "command.go", Line: 20, Col: 4, Category: "NG001", Message: "cobra-2"}},
		}
		expected := slices.Clone(sortedGolden)
		rng := rand.New(rand.NewPCG(DefaultGate5Seed, 0))
		for i := len(expected) - 1; i > 0; i-- {
			j := rng.IntN(i + 1)
			expected[i], expected[j] = expected[j], expected[i]
		}
		if !slices.Equal(sample1, expected[:5]) {
			t.Fatalf("SampleFindings golden mismatch:\n  got =%+v\n  want=%+v", sample1, expected[:5])
		}

		// Verify exact pinned golden order for DefaultGate5Seed (20260200) so any
		// accidental PRNG or sort-key change is caught immediately.
		wantGoldenOrder := []string{
			"chi:mux.go:42:3:NG001:msg-col",
			"chi:mux.go:42:10:NG001:msg-z",
			"chi:mux.go:42:10:NG001:msg-a",
			"cobra:command.go:20:4:NG001:cobra-2",
			"chi:mux.go:10:5:NG001:msg-line",
		}
		gotOrder := make([]string, len(sample1))
		for i, sf := range sample1 {
			gotOrder[i] = fmt.Sprintf("%s:%s:%d:%d:%s:%s",
				sf.Repo, sf.Finding.File, sf.Finding.Line, sf.Finding.Col, sf.Finding.Category, sf.Finding.Message)
		}
		if !slices.Equal(gotOrder, wantGoldenOrder) {
			t.Fatalf("SampleFindings pinned golden order = %v, want %v", gotOrder, wantGoldenOrder)
		}

		// Requesting more than available returns all findings without error.
		allSampled, err := SampleFindings([]*Report{repA, repB}, DefaultGate5Seed, DefaultGate5SampleSize)
		if err != nil {
			t.Fatalf("SampleFindings(all): %v", err)
		}
		if len(allSampled) != 8 {
			t.Fatalf("SampleFindings(all) len = %d, want 8", len(allSampled))
		}
		if !slices.Equal(allSampled, expected) {
			t.Fatalf("SampleFindings(all) mismatch:\n  got =%+v\n  want=%+v", allSampled, expected)
		}
	})

	t.Run("SampleReportFindings samples a single report and rejects invalid reports", func(t *testing.T) {
		rep := &Report{
			Repo:         "pgx",
			Target:       "/tmp/pgx",
			ExcludeTests: true,
			GOOS:         "linux",
			GOARCH:       "amd64",
			GoVersion:    "go1.25.0",
			Findings:     make([]Finding, 150),
		}
		for i := range rep.Findings {
			rep.Findings[i] = Finding{
				File:     "conn.go",
				Line:     i + 1,
				Col:      5,
				Category: "NG001",
				Message:  fmt.Sprintf("finding-%03d", i),
			}
		}
		s1, err := SampleReportFindings(rep, DefaultGate5Seed, DefaultGate5SampleSize)
		if err != nil {
			t.Fatalf("SampleReportFindings: %v", err)
		}
		if len(s1) != DefaultGate5SampleSize {
			t.Fatalf("len(s1) = %d, want %d", len(s1), DefaultGate5SampleSize)
		}
		s2, err := SampleReportFindings(rep, DefaultGate5Seed, DefaultGate5SampleSize)
		if err != nil {
			t.Fatalf("SampleReportFindings repeat: %v", err)
		}
		if !slices.Equal(s1, s2) {
			t.Fatalf("SampleReportFindings not deterministic across repeated calls")
		}

		// Different seed produces a different permutation.
		sDiff, err := SampleReportFindings(rep, DefaultGate5Seed+1, DefaultGate5SampleSize)
		if err != nil {
			t.Fatalf("SampleReportFindings diff seed: %v", err)
		}
		if slices.Equal(s1, sDiff) {
			t.Fatalf("SampleReportFindings produced identical sample for distinct seeds")
		}

		if _, err := SampleReportFindings(nil, DefaultGate5Seed, 10); err == nil {
			t.Fatalf("SampleReportFindings(nil) = nil error, want error")
		}
		strictRep := &Report{
			Repo:         "pgx",
			Strict:       true,
			ExcludeTests: true,
			GOOS:         "linux",
			GOARCH:       "amd64",
			GoVersion:    "go1.25.0",
			Findings:     []Finding{{File: "conn.go", Line: 1, Col: 5, Category: "NG001", Message: "strict-finding"}},
		}
		if _, err := SampleReportFindings(strictRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "strict-mode") {
			t.Fatalf("SampleReportFindings(strict) err = %v, want strict-mode error", err)
		}
		withTestsRep := &Report{
			Repo:         "pgx",
			ExcludeTests: false,
			GOOS:         "linux",
			GOARCH:       "amd64",
			GoVersion:    "go1.25.0",
			Findings:     []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(withTestsRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "ExcludeTests=true") {
			t.Fatalf("SampleReportFindings(tests included) err = %v, want ExcludeTests=true error", err)
		}
		withGenRep := &Report{
			Repo:             "pgx",
			ExcludeTests:     true,
			IncludeGenerated: true,
			GOOS:             "linux",
			GOARCH:           "amd64",
			GoVersion:        "go1.25.0",
			Findings:         []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(withGenRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "IncludeGenerated=false") {
			t.Fatalf("SampleReportFindings(generated included) err = %v, want IncludeGenerated=false error", err)
		}
		disableNoLintRep := &Report{
			Repo:          "pgx",
			ExcludeTests:  true,
			DisableNoLint: true,
			GOOS:          "linux",
			GOARCH:        "amd64",
			GoVersion:     "go1.25.0",
			Findings:      []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(disableNoLintRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "DisableNoLint=false") {
			t.Fatalf("SampleReportFindings(DisableNoLint=true) err = %v, want DisableNoLint=false error", err)
		}
		trustedTypesRep := &Report{
			Repo:         "pgx",
			ExcludeTests: true,
			TrustedTypes: []string{"*example.com/pkg.T"},
			GOOS:         "linux",
			GOARCH:       "amd64",
			GoVersion:    "go1.25.0",
			Findings:     []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(trustedTypesRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "default TrustedTypes") {
			t.Fatalf("SampleReportFindings(custom TrustedTypes) err = %v, want default TrustedTypes error", err)
		}
		emptyGOOSRep := &Report{
			Repo:         "pgx",
			ExcludeTests: true,
			GOARCH:       "amd64",
			GoVersion:    "go1.25.0",
			Findings:     []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(emptyGOOSRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "non-empty GOOS") {
			t.Fatalf("SampleReportFindings(empty GOOS) err = %v, want non-empty GOOS error", err)
		}
		emptyGOARCHRep := &Report{
			Repo:         "pgx",
			ExcludeTests: true,
			GOOS:         "linux",
			GoVersion:    "go1.25.0",
			Findings:     []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(emptyGOARCHRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "non-empty GOARCH") {
			t.Fatalf("SampleReportFindings(empty GOARCH) err = %v, want non-empty GOARCH error", err)
		}
		emptyGoVerRep := &Report{
			Repo:         "pgx",
			ExcludeTests: true,
			GOOS:         "linux",
			GOARCH:       "amd64",
			Findings:     []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(emptyGoVerRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "non-empty GoVersion") {
			t.Fatalf("SampleReportFindings(empty GoVersion) err = %v, want non-empty GoVersion error", err)
		}
	})

	t.Run("empty inputs, zero sample size, and validation errors", func(t *testing.T) {
		if got, err := SampleFindings(nil, DefaultGate5Seed, 10); err != nil || len(got) != 0 {
			t.Errorf("SampleFindings(nil) = (%v, %v), want (nil, nil)", got, err)
		}
		emptyRep := &Report{Target: "empty", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0"}
		if got, err := SampleFindings([]*Report{emptyRep}, DefaultGate5Seed, 10); err != nil || len(got) != 0 {
			t.Errorf("SampleFindings(emptyRep) = (%v, %v), want (nil, nil)", got, err)
		}
		nonEmptyRep := &Report{Target: "chi", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", Findings: []Finding{{File: "a.go", Line: 1}}}
		if got, err := SampleFindings([]*Report{nonEmptyRep}, DefaultGate5Seed, 0); err != nil || len(got) != 0 {
			t.Errorf("SampleFindings(sampleSize=0) = (%v, %v), want (nil, nil)", got, err)
		}
		if _, err := SampleFindings([]*Report{nonEmptyRep}, DefaultGate5Seed, -1); err == nil {
			t.Errorf("SampleFindings(sampleSize=-1) = nil error, want error")
		}
		if _, err := SampleFindings([]*Report{nonEmptyRep, nil}, DefaultGate5Seed, 5); err == nil {
			t.Errorf("SampleFindings(nil element) = nil error, want error")
		}
		emptyIDRep := &Report{ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0"}
		if _, err := SampleFindings([]*Report{emptyIDRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "non-empty Repo or Target") {
			t.Errorf("SampleFindings(empty repo/target) err = %v, want non-empty Repo or Target error", err)
		}
		dupRepoA := &Report{Repo: "chi", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", Findings: []Finding{{File: "a.go", Line: 1}}}
		dupRepoB := &Report{Repo: " chi ", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", Findings: []Finding{{File: "b.go", Line: 2}}}
		if _, err := SampleFindings([]*Report{dupRepoA, dupRepoB}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "duplicate repo identity") {
			t.Errorf("SampleFindings(duplicate Repo) err = %v, want duplicate repo identity error", err)
		}
		dupTargetFallback := &Report{Target: "chi", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", Findings: []Finding{{File: "c.go", Line: 3}}}
		if _, err := SampleFindings([]*Report{dupRepoA, dupTargetFallback}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "duplicate repo identity") {
			t.Errorf("SampleFindings(duplicate Repo/Target) err = %v, want duplicate repo identity error", err)
		}
		strictEmptyRep := &Report{Target: "strict-empty", Strict: true, ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0"}
		if _, err := SampleFindings([]*Report{strictEmptyRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "strict-mode") {
			t.Errorf("SampleFindings(strict empty) err = %v, want strict-mode error", err)
		}
		strictMixedRep := &Report{Target: "strict-cobra", Strict: true, ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", Findings: []Finding{{File: "cmd.go", Line: 1}}}
		if _, err := SampleFindings([]*Report{nonEmptyRep, strictMixedRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "strict-mode") {
			t.Errorf("SampleFindings(mixed default+strict) err = %v, want strict-mode error", err)
		}
		testsIncludedRep := &Report{Target: "with-tests", ExcludeTests: false, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0"}
		if _, err := SampleFindings([]*Report{nonEmptyRep, testsIncludedRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "ExcludeTests=true") {
			t.Errorf("SampleFindings(ExcludeTests=false) err = %v, want ExcludeTests=true error", err)
		}
		genIncludedRep := &Report{Target: "with-gen", ExcludeTests: true, IncludeGenerated: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0"}
		if _, err := SampleFindings([]*Report{nonEmptyRep, genIncludedRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "IncludeGenerated=false") {
			t.Errorf("SampleFindings(IncludeGenerated=true) err = %v, want IncludeGenerated=false error", err)
		}
		noLintDisabledRep := &Report{Target: "no-nolint", ExcludeTests: true, DisableNoLint: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0"}
		if _, err := SampleFindings([]*Report{nonEmptyRep, noLintDisabledRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "DisableNoLint=false") {
			t.Errorf("SampleFindings(DisableNoLint=true) err = %v, want DisableNoLint=false error", err)
		}
		customTrustedRep := &Report{Target: "custom-trusted", ExcludeTests: true, TrustedTypes: []string{"*example.com/p.T"}, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0"}
		if _, err := SampleFindings([]*Report{nonEmptyRep, customTrustedRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "default TrustedTypes") {
			t.Errorf("SampleFindings(custom TrustedTypes) err = %v, want default TrustedTypes error", err)
		}
		diffGOOSRep := &Report{Target: "cobra", ExcludeTests: true, GOOS: "darwin", GOARCH: "amd64", GoVersion: "go1.25.0"}
		if _, err := SampleFindings([]*Report{nonEmptyRep, diffGOOSRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "does not match") {
			t.Errorf("SampleFindings(mismatched GOOS) err = %v, want platform mismatch error", err)
		}
		diffGOARCHRep := &Report{Target: "cobra", ExcludeTests: true, GOOS: "linux", GOARCH: "arm64", GoVersion: "go1.25.0"}
		if _, err := SampleFindings([]*Report{nonEmptyRep, diffGOARCHRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "does not match") {
			t.Errorf("SampleFindings(mismatched GOARCH) err = %v, want platform mismatch error", err)
		}
		diffGoVerRep := &Report{Target: "cobra", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.24.0"}
		if _, err := SampleFindings([]*Report{nonEmptyRep, diffGoVerRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "does not match") {
			t.Errorf("SampleFindings(mismatched GoVersion) err = %v, want platform mismatch error", err)
		}
		diffCGORep := &Report{Target: "cobra", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", CGOEnabled: true, GoVersion: "go1.25.0"}
		if _, err := SampleFindings([]*Report{nonEmptyRep, diffCGORep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "does not match") {
			t.Errorf("SampleFindings(mismatched CGOEnabled) err = %v, want platform mismatch error", err)
		}
	})
}

func TestComputeAndFormatGate5Summary(t *testing.T) {
	makeLabels := func(accepted, noise, lim, wrong int) []AuditLabel {
		out := make([]AuditLabel, 0, accepted+noise+lim+wrong)
		for range accepted {
			out = append(out, AuditAccepted)
		}
		for range noise {
			out = append(out, AuditPolicyNoise)
		}
		for range lim {
			out = append(out, AuditKnownLimitation)
		}
		for range wrong {
			out = append(out, AuditFactuallyWrong)
		}
		return out
	}

	t.Run("passing sampled audit at exact 70% acceptance and 2.0 suppressions/KLOC boundary", func(t *testing.T) {
		// 70 accepted, 20 policy-noise, 10 known-limitation, 0 factually-wrong
		// TotalFindings = 200, SampleSize = 100, NonEmptyLOC = 30000 (30 KLOC)
		// Estimated suppressions = 200 * (30/100) = 60 => 60 / 30 KLOC = 2.00/KLOC
		labels := makeLabels(70, 20, 10, 0)
		s, err := ComputeGate5Summary(200, 30000, labels)
		if err != nil {
			t.Fatalf("ComputeGate5Summary: %v", err)
		}
		if s.TotalFindings != 200 || s.SampleSize != 100 || s.NonEmptyLOC != 30000 {
			t.Errorf("summary totals = (%d, %d, %d), want (200, 100, 30000)", s.TotalFindings, s.SampleSize, s.NonEmptyLOC)
		}
		if s.Counts[AuditAccepted] != 70 || s.Counts[AuditPolicyNoise] != 20 ||
			s.Counts[AuditKnownLimitation] != 10 || s.Counts[AuditFactuallyWrong] != 0 {
			t.Errorf("Counts = %v, want 70/20/10/0", s.Counts)
		}
		if s.FactuallyWrong != 0 {
			t.Errorf("FactuallyWrong = %d, want 0", s.FactuallyWrong)
		}
		if math.Abs(s.AcceptanceRate-0.70) > 1e-12 {
			t.Errorf("AcceptanceRate = %.15f, want 0.70", s.AcceptanceRate)
		}
		if math.Abs(s.EstimatedSuppressionsPerKLOC-2.0) > 1e-12 {
			t.Errorf("EstimatedSuppressionsPerKLOC = %.15f, want 2.0", s.EstimatedSuppressionsPerKLOC)
		}
		if !s.FactuallyWrongZero || !s.Gate5Pass {
			t.Errorf("FactuallyWrongZero=%v Gate5Pass=%v, want true/true", s.FactuallyWrongZero, s.Gate5Pass)
		}

		formatted := FormatGate5Summary(s)
		for _, want := range []string{
			"Gate 5a Audit Summary: sampled=100 / total=200 findings",
			"Non-empty LOC=30000 (30.00 KLOC)",
			"accepted=70, policy-noise=20, known-limitation=10, factually-wrong=0",
			"Acceptance rate: 70.00% (threshold >= 70.00%)",
			"Estimated suppressions/KLOC: 2.00 (threshold <= 2.00)",
			"Gate 5a factually-wrong == 0: PASS | Gate 5a (acceptance & suppressions/KLOC): PASS",
		} {
			if !strings.Contains(formatted, want) {
				t.Errorf("FormatGate5Summary missing %q:\n%s", want, formatted)
			}
		}
	})

	t.Run("full-population audit (sampleSize == totalFindings) uses exact suppression density", func(t *testing.T) {
		// 21 accepted, 6 policy-noise, 3 known-limitation => 21/30 = 70%, 9 / 5 KLOC = 1.80
		labels := makeLabels(21, 6, 3, 0)
		s, err := ComputeGate5Summary(30, 5000, labels)
		if err != nil {
			t.Fatalf("ComputeGate5Summary(full): %v", err)
		}
		if math.Abs(s.AcceptanceRate-0.70) > 1e-12 {
			t.Errorf("AcceptanceRate = %f, want 0.70", s.AcceptanceRate)
		}
		if math.Abs(s.EstimatedSuppressionsPerKLOC-1.8) > 1e-12 {
			t.Errorf("EstimatedSuppressionsPerKLOC = %f, want 1.80", s.EstimatedSuppressionsPerKLOC)
		}
		if !s.FactuallyWrongZero || !s.Gate5Pass {
			t.Errorf("FactuallyWrongZero=%v Gate5Pass=%v, want true/true", s.FactuallyWrongZero, s.Gate5Pass)
		}
	})

	t.Run("exact 70% rational ratio 203/290 passes acceptance threshold despite float representation", func(t *testing.T) {
		labels := makeLabels(203, 87, 0, 0)
		s, err := ComputeGate5Summary(290, 100000, labels)
		if err != nil {
			t.Fatalf("ComputeGate5Summary(203/290): %v", err)
		}
		if !s.Gate5Pass {
			t.Errorf("Gate5Pass = false for exact 203/290 = 70%%, want true")
		}
	})

	t.Run("factually-wrong fails Gate 5a zero-check and contributes to requires-suppression in Gate 5a", func(t *testing.T) {
		// 95 accepted, 5 factually-wrong => FactuallyWrongZero=false, Gate5Pass=true (95% >= 70%, 0.5/KLOC <= 2.0)
		labels := makeLabels(95, 0, 0, 5)
		s, err := ComputeGate5Summary(100, 10000, labels)
		if err != nil {
			t.Fatalf("ComputeGate5Summary(wrong): %v", err)
		}
		if s.FactuallyWrong != 5 || s.FactuallyWrongZero || !s.Gate5Pass {
			t.Errorf("FactuallyWrong=%d FactuallyWrongZero=%v Gate5Pass=%v, want 5/false/true",
				s.FactuallyWrong, s.FactuallyWrongZero, s.Gate5Pass)
		}
		if math.Abs(s.EstimatedSuppressionsPerKLOC-0.5) > 1e-12 {
			t.Errorf("EstimatedSuppressionsPerKLOC = %f, want 0.50 (factually-wrong counted in requires-suppression)",
				s.EstimatedSuppressionsPerKLOC)
		}
		formatted := FormatGate5Summary(s)
		if !strings.Contains(formatted, "Gate 5a factually-wrong == 0: FAIL | Gate 5a (acceptance & suppressions/KLOC): PASS") {
			t.Errorf("FormatGate5Summary unexpected verdicts:\n%s", formatted)
		}
	})

	t.Run("low acceptance rate or high suppression density fails Gate 5", func(t *testing.T) {
		// 69% acceptance -> Gate5Pass=false even when suppressions/KLOC <= 2.0
		lowAcc, err := ComputeGate5Summary(100, 100000, makeLabels(69, 31, 0, 0))
		if err != nil {
			t.Fatalf("ComputeGate5Summary(lowAcc): %v", err)
		}
		if !lowAcc.FactuallyWrongZero || lowAcc.Gate5Pass {
			t.Errorf("lowAcc FactuallyWrongZero=%v Gate5Pass=%v, want true/false", lowAcc.FactuallyWrongZero, lowAcc.Gate5Pass)
		}

		// 80% acceptance but 2.01 suppressions/KLOC -> Gate5Pass=false
		// 201 total * (20/100) / (20 KLOC) = 40.2 / 20 = 2.01
		highSupp, err := ComputeGate5Summary(201, 20000, makeLabels(80, 15, 5, 0))
		if err != nil {
			t.Fatalf("ComputeGate5Summary(highSupp): %v", err)
		}
		if !highSupp.FactuallyWrongZero || highSupp.Gate5Pass {
			t.Errorf("highSupp FactuallyWrongZero=%v Gate5Pass=%v (est=%.4f), want true/false",
				highSupp.FactuallyWrongZero, highSupp.Gate5Pass, highSupp.EstimatedSuppressionsPerKLOC)
		}
		if !strings.Contains(FormatGate5Summary(highSupp), "Gate 5a (acceptance & suppressions/KLOC): FAIL") {
			t.Errorf("FormatGate5Summary(highSupp) missing Gate 5a FAIL")
		}
	})

	t.Run("zero total findings passes both checks cleanly without NaN", func(t *testing.T) {
		s, err := ComputeGate5Summary(0, 12000, nil)
		if err != nil {
			t.Fatalf("ComputeGate5Summary(0): %v", err)
		}
		if s.AcceptanceRate != 1.0 || s.EstimatedSuppressionsPerKLOC != 0.0 || !s.FactuallyWrongZero || !s.Gate5Pass {
			t.Errorf("zero findings summary = %+v, want Acceptance=1.0 Est=0.0 FactuallyWrongZero=true Gate5=true", s)
		}
	})

	t.Run("invalid arguments rejected", func(t *testing.T) {
		errCases := []struct {
			name          string
			totalFindings int
			nonEmptyLOC   int
			labels        []AuditLabel
			wantSubstr    string
		}{
			{"negative totalFindings", -1, 1000, nil, "totalFindings"},
			{"zero nonEmptyLOC", 10, 0, makeLabels(10, 0, 0, 0), "nonEmptyLOC"},
			{"negative nonEmptyLOC", 10, -5, makeLabels(10, 0, 0, 0), "nonEmptyLOC"},
			{"more labels than findings", 5, 1000, makeLabels(6, 0, 0, 0), "exceeds totalFindings"},
			{"empty labels with positive findings", 5, 1000, nil, "must equal Gate 5a sample size"},
			{"undersized 1-label sample for 5000 findings", 5000, 1000000, []AuditLabel{AuditAccepted}, "must equal Gate 5a sample size"},
			{"undersized 99-label sample for 5000 findings", 5000, 1000000, makeLabels(99, 0, 0, 0), "must equal Gate 5a sample size"},
			{"intermediate 101-label sample for 200 findings", 200, 30000, makeLabels(101, 0, 0, 0), "must equal Gate 5a sample size (100) or full population (200)"},
			{"undersized 29-label sample for 30 findings", 30, 5000, makeLabels(29, 0, 0, 0), "must equal Gate 5a sample size"},
			{"invalid label value", 2, 1000, []AuditLabel{AuditAccepted, AuditLabel("bogus")}, "invalid Gate 5 audit label"},
		}
		for _, tc := range errCases {
			t.Run(tc.name, func(t *testing.T) {
				_, err := ComputeGate5Summary(tc.totalFindings, tc.nonEmptyLOC, tc.labels)
				if err == nil || !strings.Contains(err.Error(), tc.wantSubstr) {
					t.Errorf("ComputeGate5Summary() err = %v, want substring %q", err, tc.wantSubstr)
				}
			})
		}
	})

	t.Run("FormatSampledFinding formats deterministic audit worksheet lines", func(t *testing.T) {
		sf := SampledFinding{
			Repo: "chi",
			Finding: Finding{
				File:     "mux.go",
				Line:     42,
				Col:      10,
				Category: "NG001",
				Message:  `pointer "r" is used in this function but never nil-checked`,
			},
		}
		got := FormatSampledFinding(7, sf)
		want := `[007] chi mux.go:42:10 [NG001] pointer "r" is used in this function but never nil-checked`
		if got != want {
			t.Errorf("FormatSampledFinding() = %q, want %q", got, want)
		}
	})

	t.Run("ComputeGate5SummaryFromReports binds labels to exact seeded sample and enforces Gate 5 compliance", func(t *testing.T) {
		makeFindings := func(file string, n int) []Finding {
			out := make([]Finding, n)
			for i := range n {
				out[i] = Finding{
					File:     file,
					Line:     i + 1,
					Col:      5,
					Category: "NG001",
					Message:  fmt.Sprintf("finding-%03d", i),
				}
			}
			return out
		}
		makeManifestReports := func(counts map[string]int, locPerRepo int) []*Report {
			manifest := DefaultManifest()
			out := make([]*Report, 0, len(manifest))
			for _, spec := range manifest {
				out = append(out, &Report{
					Repo:         spec.Name,
					Commit:       spec.Commit,
					Packages:     slices.Clone(spec.Packages),
					ExcludeTests: true,
					GOOS:         "linux",
					GOARCH:       "amd64",
					GoVersion:    "go1.25.0",
					Files:        1,
					NonEmptyLOC:  locPerRepo,
					Findings:     makeFindings(spec.Name+".go", counts[spec.Name]),
				})
			}
			return out
		}
		// All 5 manifest repos (chi, pgx, connect-go, controller-runtime, cobra):
		// 200 findings across 30,000 non-empty LOC (6,000 per repo).
		reports := makeManifestReports(map[string]int{
			"chi":                40,
			"pgx":                40,
			"connect-go":         40,
			"controller-runtime": 40,
			"cobra":              40,
		}, 6000)
		sample, err := SampleFindings(reports, DefaultGate5Seed, DefaultGate5SampleSize)
		if err != nil {
			t.Fatalf("SampleFindings(reports): %v", err)
		}
		labels := makeLabels(70, 20, 10, 0)
		audited := make([]AuditedFinding, len(sample))
		for i, sf := range sample {
			audited[i] = AuditedFinding{Index: i, Finding: sf, Label: labels[i]}
		}

		s, err := ComputeGate5SummaryFromReports(reports, DefaultGate5Seed, audited)
		if err != nil {
			t.Fatalf("ComputeGate5SummaryFromReports: %v", err)
		}
		if s.TotalFindings != 200 || s.NonEmptyLOC != 30000 || s.SampleSize != 100 || !s.FactuallyWrongZero || !s.Gate5Pass {
			t.Fatalf("ComputeGate5SummaryFromReports summary = %+v, want 200 findings / 30000 LOC / PASS", s)
		}
		if s.Seed != DefaultGate5Seed || s.GOOS != "linux" || s.GOARCH != "amd64" || s.GoVersion != "go1.25.0" {
			t.Fatalf("ComputeGate5SummaryFromReports inputs = (%d, %s/%s, %s), want (%d, linux/amd64, go1.25.0)",
				s.Seed, s.GOOS, s.GOARCH, s.GoVersion, DefaultGate5Seed)
		}
		formattedWithInputs := FormatGate5Summary(s)
		if want := fmt.Sprintf("Audit inputs: seed=%d | platform=linux/amd64 (go1.25.0)", DefaultGate5Seed); !strings.Contains(formattedWithInputs, want) {
			t.Errorf("FormatGate5Summary missing %q:\n%s", want, formattedWithInputs)
		}

		// Full population audit (all 200 findings) also passes cleanly.
		fullSample, err := SampleFindings(reports, DefaultGate5Seed, 200)
		if err != nil {
			t.Fatalf("SampleFindings(full 200): %v", err)
		}
		fullAudited := make([]AuditedFinding, len(fullSample))
		for i, sf := range fullSample {
			lbl := AuditAccepted
			if i >= 160 {
				lbl = AuditPolicyNoise
			}
			fullAudited[i] = AuditedFinding{Index: i, Finding: sf, Label: lbl}
		}
		fullSummary, err := ComputeGate5SummaryFromReports(reports, DefaultGate5Seed, fullAudited)
		if err != nil {
			t.Fatalf("ComputeGate5SummaryFromReports(full 200): %v", err)
		}
		if fullSummary.SampleSize != 200 || fullSummary.TotalFindings != 200 || !fullSummary.FactuallyWrongZero || !fullSummary.Gate5Pass ||
			fullSummary.Seed != DefaultGate5Seed || fullSummary.GOOS != "linux" || fullSummary.GOARCH != "amd64" || fullSummary.GoVersion != "go1.25.0" {
			t.Errorf("fullSummary = %+v, want 200/200 PASS with seed & platform", fullSummary)
		}

		// Zero findings across all 5 manifest repos passes cleanly and records seed/platform.
		// Also verify reordered/whitespace-trimmed Packages match the manifest cleanly.
		zeroReports := makeManifestReports(nil, 1000)
		for _, rep := range zeroReports {
			if rep.Repo == "pgx" {
				rep.Packages = []string{" ./pgxpool ", "./pgconn", "./pgtype"}
			}
		}
		zeroSummary, err := ComputeGate5SummaryFromReports(zeroReports, DefaultGate5Seed, nil)
		if err != nil {
			t.Fatalf("ComputeGate5SummaryFromReports(zero): %v", err)
		}
		if !zeroSummary.FactuallyWrongZero || !zeroSummary.Gate5Pass || zeroSummary.NonEmptyLOC != 5000 ||
			zeroSummary.Seed != DefaultGate5Seed || zeroSummary.GOOS != "linux" || zeroSummary.GOARCH != "amd64" || zeroSummary.GoVersion != "go1.25.0" {
			t.Errorf("zeroSummary = %+v, want PASS with 5000 LOC and seed/platform", zeroSummary)
		}

		// Reordered entries (swapped findings with sequential indices) must fail.
		reordered := slices.Clone(audited)
		reordered[0].Finding, reordered[1].Finding = reordered[1].Finding, reordered[0].Finding

		// Wrong Index field must fail.
		badIndex := slices.Clone(audited)
		badIndex[3].Index = 99

		// Duplicate entry (repeating finding 0 in slot 1) must fail.
		duplicated := slices.Clone(audited)
		duplicated[1].Finding = duplicated[0].Finding

		// Mismatched finding metadata (e.g., Col changed) must fail.
		mutatedCol := slices.Clone(audited)
		mutatedCol[0].Finding.Finding.Col++

		// Invalid label inside audited slice must fail.
		badLabel := slices.Clone(audited)
		badLabel[0].Label = AuditLabel("bogus")

		// Sample drawn with a different seed must fail when verified against DefaultGate5Seed.
		wrongSeedSample, err := SampleFindings(reports, DefaultGate5Seed+1, DefaultGate5SampleSize)
		if err != nil {
			t.Fatalf("SampleFindings(wrong seed): %v", err)
		}
		wrongSeedAudited := make([]AuditedFinding, len(wrongSeedSample))
		for i, sf := range wrongSeedSample {
			wrongSeedAudited[i] = AuditedFinding{Index: i, Finding: sf, Label: AuditAccepted}
		}

		// Too many audited entries (> totalFindings) across all 5 manifest repos must fail.
		smallReports := makeManifestReports(map[string]int{"chi": 2}, 400)
		smallSample, err := SampleFindings(smallReports, DefaultGate5Seed, 2)
		if err != nil {
			t.Fatalf("SampleFindings(small): %v", err)
		}
		tooManySmall := []AuditedFinding{
			{Index: 0, Finding: smallSample[0], Label: AuditAccepted},
			{Index: 1, Finding: smallSample[1], Label: AuditAccepted},
			{Index: 2, Finding: smallSample[0], Label: AuditAccepted},
		}

		// Zero Files, negative Files, or zero NonEmptyLOC on any manifest repo must fail.
		zeroFilesReports := makeManifestReports(nil, 1000)
		zeroFilesReports[2].Files = 0

		negFilesReports := makeManifestReports(nil, 1000)
		negFilesReports[0].Files = -1

		zeroLOCReports := makeManifestReports(nil, 0)

		singleZeroLOCReports := makeManifestReports(nil, 1000)
		singleZeroLOCReports[3].NonEmptyLOC = 0

		// Missing one manifest repo must fail.
		missingManifestRepo := reports[:len(reports)-1]

		// Extra/unknown non-manifest repo alongside all 5 manifest repos must fail.
		extraUnknownRepo := append(slices.Clone(zeroReports), &Report{Repo: "unknown-repo", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", Files: 1, NonEmptyLOC: 1000})

		// Non-default DisableNoLint, TrustedTypes, or empty/mismatched platform fields must fail.
		disableNoLintReports := makeManifestReports(nil, 1000)
		disableNoLintReports[0].DisableNoLint = true

		customTrustedReports := makeManifestReports(nil, 1000)
		customTrustedReports[0].TrustedTypes = []string{"*example.com/pkg.T"}

		emptyGOOSReports := makeManifestReports(nil, 1000)
		emptyGOOSReports[0].GOOS = ""

		emptyGOARCHReports := makeManifestReports(nil, 1000)
		emptyGOARCHReports[0].GOARCH = ""

		emptyGoVerReports := makeManifestReports(nil, 1000)
		emptyGoVerReports[0].GoVersion = ""

		mixedGOOSReports := makeManifestReports(nil, 1000)
		mixedGOOSReports[1].GOOS = "darwin"

		mixedGOARCHReports := makeManifestReports(nil, 1000)
		mixedGOARCHReports[1].GOARCH = "arm64"

		mixedGoVerReports := makeManifestReports(nil, 1000)
		mixedGoVerReports[1].GoVersion = "go1.24.0"

		mixedCGOReports := makeManifestReports(nil, 1000)
		mixedCGOReports[1].CGOEnabled = true

		// Empty/wrong Commit or empty/subset/extra/duplicate Packages must fail Gate 5 manifest enforcement.
		emptyCommitReports := makeManifestReports(nil, 1000)
		emptyCommitReports[0].Commit = "   "

		wrongCommitReports := makeManifestReports(nil, 1000)
		wrongCommitReports[0].Commit = "0000000000000000000000000000000000000000"

		upperCommitReports := makeManifestReports(nil, 1000)
		upperCommitReports[0].Commit = strings.ToUpper(upperCommitReports[0].Commit)

		shortCommitReports := makeManifestReports(nil, 1000)
		shortCommitReports[0].Commit = shortCommitReports[0].Commit[:12]

		emptyPackagesReports := makeManifestReports(nil, 1000)
		emptyPackagesReports[0].Packages = nil

		subsetPackagesReports := makeManifestReports(nil, 1000)
		subsetPackagesReports[0].Packages = []string{"./middleware"}

		wrongMultiPackagesReports := makeManifestReports(nil, 1000)
		wrongMultiPackagesReports[1].Packages = []string{"./pgconn", "./pgtype"}

		duplicatePackagesReports := makeManifestReports(nil, 1000)
		duplicatePackagesReports[0].Packages = []string{"./...", "./..."}

		errCases := []struct {
			name       string
			reports    []*Report
			seed       uint64
			audited    []AuditedFinding
			wantSubstr string
		}{
			{"non-default seed rejected", reports, DefaultGate5Seed + 1, audited, "must equal DefaultGate5Seed"},
			{"zero seed rejected", reports, 0, audited, "must equal DefaultGate5Seed"},
			{"empty reports", nil, DefaultGate5Seed, nil, "must not be empty"},
			{"nil report entry", []*Report{zeroReports[0], nil}, DefaultGate5Seed, nil, "must not be nil"},
			{"empty repo identity rejected", []*Report{{ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", NonEmptyLOC: 1000}}, DefaultGate5Seed, nil, "non-empty Repo or Target"},
			{"duplicate repo identity rejected", []*Report{reports[0], {Repo: "chi", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", NonEmptyLOC: 1000}}, DefaultGate5Seed, audited, "duplicate repo identity"},
			{"strict report rejected", []*Report{{Repo: "chi", Strict: true, ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", NonEmptyLOC: 1000}}, DefaultGate5Seed, nil, "strict-mode"},
			{"tests-included report rejected", []*Report{{Repo: "chi", ExcludeTests: false, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", NonEmptyLOC: 1000}}, DefaultGate5Seed, nil, "ExcludeTests=true"},
			{"generated-included report rejected", []*Report{{Repo: "chi", ExcludeTests: true, IncludeGenerated: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", NonEmptyLOC: 1000}}, DefaultGate5Seed, nil, "IncludeGenerated=false"},
			{"DisableNoLint=true report rejected", disableNoLintReports, DefaultGate5Seed, nil, "DisableNoLint=false"},
			{"non-empty TrustedTypes report rejected", customTrustedReports, DefaultGate5Seed, nil, "default TrustedTypes"},
			{"empty GOOS rejected", emptyGOOSReports, DefaultGate5Seed, nil, "non-empty GOOS"},
			{"empty GOARCH rejected", emptyGOARCHReports, DefaultGate5Seed, nil, "non-empty GOARCH"},
			{"empty GoVersion rejected", emptyGoVerReports, DefaultGate5Seed, nil, "non-empty GoVersion"},
			{"mismatched GOOS rejected", mixedGOOSReports, DefaultGate5Seed, nil, "does not match"},
			{"mismatched GOARCH rejected", mixedGOARCHReports, DefaultGate5Seed, nil, "does not match"},
			{"mismatched GoVersion rejected", mixedGoVerReports, DefaultGate5Seed, nil, "does not match"},
			{"mismatched CGOEnabled rejected", mixedCGOReports, DefaultGate5Seed, nil, "does not match"},
			{"missing manifest repo rejected", missingManifestRepo, DefaultGate5Seed, audited, "missing required corpus manifest repo(s): cobra"},
			{"extra unknown repo rejected", extraUnknownRepo, DefaultGate5Seed, nil, "unknown non-manifest repo(s): unknown-repo"},
			{"empty Commit rejected", emptyCommitReports, DefaultGate5Seed, nil, "must have a non-empty Commit"},
			{"wrong Commit rejected", wrongCommitReports, DefaultGate5Seed, nil, "does not match manifest commit"},
			{"uppercase Commit rejected", upperCommitReports, DefaultGate5Seed, nil, "does not match manifest commit"},
			{"short Commit rejected", shortCommitReports, DefaultGate5Seed, nil, "does not match manifest commit"},
			{"empty Packages rejected", emptyPackagesReports, DefaultGate5Seed, nil, "must have non-empty Packages"},
			{"subset Packages rejected", subsetPackagesReports, DefaultGate5Seed, nil, "do not match manifest packages"},
			{"missing package from multi-package manifest rejected", wrongMultiPackagesReports, DefaultGate5Seed, nil, "do not match manifest packages"},
			{"duplicate Packages rejected", duplicatePackagesReports, DefaultGate5Seed, nil, "do not match manifest packages"},
			{"zero Files rejected", zeroFilesReports, DefaultGate5Seed, nil, "must have Files > 0"},
			{"negative Files rejected", negFilesReports, DefaultGate5Seed, nil, "must have Files > 0"},
			{"negative NonEmptyLOC rejected", []*Report{{Repo: "chi", ExcludeTests: true, GOOS: "linux", GOARCH: "amd64", GoVersion: "go1.25.0", Files: 1, NonEmptyLOC: -1}}, DefaultGate5Seed, nil, "must have NonEmptyLOC > 0"},
			{"zero summed NonEmptyLOC rejected", zeroLOCReports, DefaultGate5Seed, nil, "must have NonEmptyLOC > 0"},
			{"single repo zero NonEmptyLOC rejected", singleZeroLOCReports, DefaultGate5Seed, nil, "must have NonEmptyLOC > 0"},
			{"audited entries supplied for zero findings rejected", zeroReports, DefaultGate5Seed, audited[:1], "exceeds totalFindings (0)"},
			{"audited entries exceeding totalFindings rejected", smallReports, DefaultGate5Seed, tooManySmall, "exceeds totalFindings"},
			{"undersized 99-item sample rejected", reports, DefaultGate5Seed, audited[:99], "must equal Gate 5a sample size (100) or full population (200)"},
			{"intermediate 101-item sample rejected", reports, DefaultGate5Seed, fullAudited[:101], "must equal Gate 5a sample size (100) or full population (200)"},
			{"intermediate 199-item sample rejected", reports, DefaultGate5Seed, fullAudited[:199], "must equal Gate 5a sample size (100) or full population (200)"},
			{"reordered sample rejected", reports, DefaultGate5Seed, reordered, "finding mismatch"},
			{"mismatched Index rejected", reports, DefaultGate5Seed, badIndex, "has Index=99, want 3"},
			{"duplicate sample entry rejected", reports, DefaultGate5Seed, duplicated, "finding mismatch"},
			{"mutated finding field rejected", reports, DefaultGate5Seed, mutatedCol, "finding mismatch"},
			{"different seed sample rejected", reports, DefaultGate5Seed, wrongSeedAudited, "finding mismatch"},
			{"invalid audit label rejected", reports, DefaultGate5Seed, badLabel, "invalid Gate 5 audit label"},
		}
		for _, tc := range errCases {
			t.Run(tc.name, func(t *testing.T) {
				_, err := ComputeGate5SummaryFromReports(tc.reports, tc.seed, tc.audited)
				if err == nil || !strings.Contains(err.Error(), tc.wantSubstr) {
					t.Errorf("ComputeGate5SummaryFromReports() err = %v, want substring %q", err, tc.wantSubstr)
				}
			})
		}
	})
}

func TestGate5bStrictSamplingAndSummary(t *testing.T) {
	makeLabels := func(accepted, noise, lim, wrong int) []AuditLabel {
		out := make([]AuditLabel, 0, accepted+noise+lim+wrong)
		for range accepted {
			out = append(out, AuditAccepted)
		}
		for range noise {
			out = append(out, AuditPolicyNoise)
		}
		for range lim {
			out = append(out, AuditKnownLimitation)
		}
		for range wrong {
			out = append(out, AuditFactuallyWrong)
		}
		return out
	}

	makeStrictFindings := func(file string, n int) []Finding {
		out := make([]Finding, n)
		for i := range n {
			out[i] = Finding{
				File:     file,
				Line:     i + 1,
				Col:      7,
				Category: "NG001",
				Message:  fmt.Sprintf("strict-%03d", i),
			}
		}
		return out
	}

	makeStrictManifestReports := func(counts map[string]int, locPerRepo int) []*Report {
		manifest := DefaultManifest()
		out := make([]*Report, 0, len(manifest))
		for _, spec := range manifest {
			out = append(out, &Report{
				Repo:         spec.Name,
				Commit:       spec.Commit,
				Packages:     slices.Clone(spec.Packages),
				Strict:       true,
				ExcludeTests: true,
				GOOS:         "linux",
				GOARCH:       "amd64",
				GoVersion:    "go1.25.0",
				Files:        1,
				NonEmptyLOC:  locPerRepo,
				Findings:     makeStrictFindings(spec.Name+".go", counts[spec.Name]),
			})
		}
		return out
	}

	t.Run("SampleStrictFindings and SampleStrictReportFindings validate strict mode and match PCG seed 20260201", func(t *testing.T) {
		if Gate5bSampleSeed != 20260201 || Gate5bSampleSize != 50 {
			t.Fatalf("Gate 5b constants = (seed=%d, size=%d), want (20260201, 50)", Gate5bSampleSeed, Gate5bSampleSize)
		}
		reports := makeStrictManifestReports(map[string]int{
			"chi":                20,
			"pgx":                20,
			"connect-go":         20,
			"controller-runtime": 20,
			"cobra":              20,
		}, 4000)

		s1, err := SampleStrictFindings(reports, Gate5bSampleSeed, Gate5bSampleSize)
		if err != nil {
			t.Fatalf("SampleStrictFindings: %v", err)
		}
		if len(s1) != Gate5bSampleSize || cap(s1) != Gate5bSampleSize {
			t.Fatalf("len=%d cap=%d, want 50/50", len(s1), cap(s1))
		}
		revReports := slices.Clone(reports)
		slices.Reverse(revReports)
		s2, err := SampleStrictFindings(revReports, Gate5bSampleSeed, Gate5bSampleSize)
		if err != nil {
			t.Fatalf("SampleStrictFindings(reversed): %v", err)
		}
		if !slices.Equal(s1, s2) {
			t.Fatalf("SampleStrictFindings not invariant to input report order")
		}

		// Independent golden check against PCG(20260201, 0) Fisher-Yates.
		var all []SampledFinding
		for _, rep := range reports {
			for _, f := range rep.Findings {
				all = append(all, SampledFinding{Repo: rep.Repo, Finding: f})
			}
		}
		sortSampledFindings(all)
		rng := rand.New(rand.NewPCG(Gate5bSampleSeed, 0))
		for i := len(all) - 1; i > 0; i-- {
			j := rng.IntN(i + 1)
			all[i], all[j] = all[j], all[i]
		}
		if !slices.Equal(s1, all[:Gate5bSampleSize]) {
			t.Fatalf("SampleStrictFindings golden mismatch")
		}

		singleSample, err := SampleStrictReportFindings(reports[0], Gate5bSampleSeed, 10)
		if err != nil {
			t.Fatalf("SampleStrictReportFindings: %v", err)
		}
		if len(singleSample) != 10 {
			t.Fatalf("SampleStrictReportFindings len = %d, want 10", len(singleSample))
		}
		if _, err := SampleStrictReportFindings(nil, Gate5bSampleSeed, 10); err == nil {
			t.Fatalf("SampleStrictReportFindings(nil) = nil, want error")
		}

		// Default-mode report must be rejected by strict sampler.
		defaultRep := &Report{
			Repo:         "chi",
			Strict:       false,
			ExcludeTests: true,
			GOOS:         "linux",
			GOARCH:       "amd64",
			GoVersion:    "go1.25.0",
			Findings:     makeStrictFindings("chi.go", 5),
		}
		if _, err := SampleStrictReportFindings(defaultRep, Gate5bSampleSeed, 5); err == nil || !strings.Contains(err.Error(), "default-mode") {
			t.Fatalf("SampleStrictReportFindings(default) err = %v, want default-mode error", err)
		}
	})

	t.Run("ComputeGate5bSummary enforces only factually-wrong == 0", func(t *testing.T) {
		// Low acceptance (10%) and very high policy-noise/known-limitation still PASS Gate 5b when factually-wrong == 0.
		s, err := ComputeGate5bSummary(500, 1000, makeLabels(5, 35, 10, 0))
		if err != nil {
			t.Fatalf("ComputeGate5bSummary(pass): %v", err)
		}
		if s.TotalFindings != 500 || s.SampleSize != 50 || s.NonEmptyLOC != 1000 || s.FactuallyWrong != 0 || !s.FactuallyWrongZero || !s.Gate5bPass {
			t.Fatalf("Gate5bSummary(pass) = %+v", s)
		}
		formatted := FormatGate5bSummary(s)
		for _, want := range []string{
			"Gate 5b (-strict) Audit Summary: sampled=50 / total=500 findings | Non-empty LOC=1000 (1.00 KLOC)",
			"Labels: accepted=5, policy-noise=35, known-limitation=10, factually-wrong=0",
			"Gate 5b factually-wrong == 0: PASS",
		} {
			if !strings.Contains(formatted, want) {
				t.Errorf("FormatGate5bSummary missing %q:\n%s", want, formatted)
			}
		}

		// Single factually-wrong finding fails Gate 5b even at 98% acceptance.
		failSum, err := ComputeGate5bSummary(50, 50000, makeLabels(49, 0, 0, 1))
		if err != nil {
			t.Fatalf("ComputeGate5bSummary(fail): %v", err)
		}
		if failSum.FactuallyWrong != 1 || failSum.FactuallyWrongZero || failSum.Gate5bPass {
			t.Fatalf("Gate5bSummary(fail) = %+v, want FactuallyWrong=1/false/false", failSum)
		}
		if !strings.Contains(FormatGate5bSummary(failSum), "Gate 5b factually-wrong == 0: FAIL") {
			t.Errorf("FormatGate5bSummary(fail) missing FAIL:\n%s", FormatGate5bSummary(failSum))
		}

		// Zero strict findings passes cleanly.
		zeroSum, err := ComputeGate5bSummary(0, 5000, nil)
		if err != nil {
			t.Fatalf("ComputeGate5bSummary(zero): %v", err)
		}
		if zeroSum.SampleSize != 0 || !zeroSum.FactuallyWrongZero || !zeroSum.Gate5bPass {
			t.Fatalf("Gate5bSummary(zero) = %+v, want PASS", zeroSum)
		}

		// Invalid sample size (49 for 100 findings) or invalid label rejected.
		if _, err := ComputeGate5bSummary(100, 5000, makeLabels(49, 0, 0, 0)); err == nil || !strings.Contains(err.Error(), "Gate 5b sample size (50)") {
			t.Errorf("ComputeGate5bSummary(49/100) err = %v, want Gate 5b sample size error", err)
		}
		if _, err := ComputeGate5bSummary(1, 5000, []AuditLabel{"invalid"}); err == nil || !strings.Contains(err.Error(), "invalid Gate 5 audit label") {
			t.Errorf("ComputeGate5bSummary(invalid label) err = %v", err)
		}
	})

	t.Run("ComputeGate5bSummaryFromReports validates strict manifest reports and seed 20260201", func(t *testing.T) {
		reports := makeStrictManifestReports(map[string]int{
			"chi":                20,
			"pgx":                20,
			"connect-go":         20,
			"controller-runtime": 20,
			"cobra":              20,
		}, 5000)
		sample, err := SampleStrictFindings(reports, Gate5bSampleSeed, Gate5bSampleSize)
		if err != nil {
			t.Fatalf("SampleStrictFindings: %v", err)
		}
		labels := makeLabels(20, 20, 10, 0)
		audited := make([]AuditedFinding, len(sample))
		for i, sf := range sample {
			audited[i] = AuditedFinding{Index: i, Finding: sf, Label: labels[i]}
		}
		s, err := ComputeGate5bSummaryFromReports(reports, Gate5bSampleSeed, audited)
		if err != nil {
			t.Fatalf("ComputeGate5bSummaryFromReports: %v", err)
		}
		if s.TotalFindings != 100 || s.SampleSize != 50 || s.NonEmptyLOC != 25000 || !s.FactuallyWrongZero || !s.Gate5bPass ||
			s.Seed != Gate5bSampleSeed || s.GOOS != "linux" || s.GOARCH != "amd64" || s.GoVersion != "go1.25.0" {
			t.Fatalf("ComputeGate5bSummaryFromReports = %+v", s)
		}
		formatted := FormatGate5bSummary(s)
		if want := fmt.Sprintf("Audit inputs: seed=%d | platform=linux/amd64 (go1.25.0)", Gate5bSampleSeed); !strings.Contains(formatted, want) {
			t.Errorf("FormatGate5bSummary missing %q:\n%s", want, formatted)
		}

		// Wrong seed (DefaultGate5Seed instead of Gate5bSampleSeed) rejected.
		if _, err := ComputeGate5bSummaryFromReports(reports, DefaultGate5Seed, audited); err == nil || !strings.Contains(err.Error(), "must equal Gate5bSampleSeed") {
			t.Errorf("ComputeGate5bSummaryFromReports(wrong seed) err = %v", err)
		}
		// Default-mode report rejected.
		badReports := makeStrictManifestReports(nil, 1000)
		badReports[0].Strict = false
		if _, err := ComputeGate5bSummaryFromReports(badReports, Gate5bSampleSeed, nil); err == nil || !strings.Contains(err.Error(), "default-mode") {
			t.Errorf("ComputeGate5bSummaryFromReports(default report) err = %v", err)
		}
		// Zero Files or zero LOC rejected inside validateAuditedReports.
		zeroFiles := makeStrictManifestReports(nil, 1000)
		zeroFiles[0].Files = 0
		if _, err := ComputeGate5bSummaryFromReports(zeroFiles, Gate5bSampleSeed, nil); err == nil || !strings.Contains(err.Error(), "must have Files > 0") {
			t.Errorf("ComputeGate5bSummaryFromReports(zero Files) err = %v", err)
		}
		zeroLOC := makeStrictManifestReports(nil, 0)
		if _, err := ComputeGate5bSummaryFromReports(zeroLOC, Gate5bSampleSeed, nil); err == nil || !strings.Contains(err.Error(), "must have NonEmptyLOC > 0") {
			t.Errorf("ComputeGate5bSummaryFromReports(zero LOC) err = %v", err)
		}
		// Invalid label rejected inside ComputeGate5bSummary delegation.
		badLabel5b := slices.Clone(audited)
		badLabel5b[0].Label = AuditLabel("bogus")
		if _, err := ComputeGate5bSummaryFromReports(reports, Gate5bSampleSeed, badLabel5b); err == nil || !strings.Contains(err.Error(), "invalid Gate 5 audit label") {
			t.Errorf("ComputeGate5bSummaryFromReports(invalid label) err = %v", err)
		}
		// Zero findings passes cleanly.
		zeroReports := makeStrictManifestReports(nil, 1000)
		zs, err := ComputeGate5bSummaryFromReports(zeroReports, Gate5bSampleSeed, nil)
		if err != nil || !zs.Gate5bPass || zs.NonEmptyLOC != 5000 {
			t.Fatalf("ComputeGate5bSummaryFromReports(zero) = (%+v, %v)", zs, err)
		}
	})

	t.Run("ComputeGate1Verdict requires all three surfaces (fixtures + Gate 5a + Gate 5b)", func(t *testing.T) {
		defaultCounts := map[string]int{
			"chi":                20,
			"pgx":                20,
			"connect-go":         20,
			"controller-runtime": 20,
			"cobra":              20,
		}
		strictCounts := map[string]int{
			"chi":                10,
			"pgx":                10,
			"connect-go":         10,
			"controller-runtime": 10,
			"cobra":              10,
		}
		defaultReports := makeStrictManifestReports(defaultCounts, 2000)
		for _, rep := range defaultReports {
			rep.Strict = false
		}
		strictReports := makeStrictManifestReports(strictCounts, 2000)

		sample5a, err := SampleFindings(defaultReports, DefaultGate5Seed, DefaultGate5SampleSize)
		if err != nil {
			t.Fatalf("SampleFindings: %v", err)
		}
		audited5aPass := make([]AuditedFinding, len(sample5a))
		audited5aFail := make([]AuditedFinding, len(sample5a))
		for i, sf := range sample5a {
			lbl := AuditAccepted
			if i >= 80 {
				lbl = AuditPolicyNoise
			}
			audited5aPass[i] = AuditedFinding{Index: i, Finding: sf, Label: lbl}
			failLbl := AuditAccepted
			if i == 0 {
				failLbl = AuditFactuallyWrong
			}
			audited5aFail[i] = AuditedFinding{Index: i, Finding: sf, Label: failLbl}
		}

		sample5b, err := SampleStrictFindings(strictReports, Gate5bSampleSeed, Gate5bSampleSize)
		if err != nil {
			t.Fatalf("SampleStrictFindings: %v", err)
		}
		audited5bPass := make([]AuditedFinding, len(sample5b))
		audited5bFail := make([]AuditedFinding, len(sample5b))
		for i, sf := range sample5b {
			lbl := AuditAccepted
			if i >= 40 {
				lbl = AuditKnownLimitation
			} else if i >= 20 {
				lbl = AuditPolicyNoise
			}
			audited5bPass[i] = AuditedFinding{Index: i, Finding: sf, Label: lbl}
			failLbl := AuditAccepted
			if i == 0 {
				failLbl = AuditFactuallyWrong
			}
			audited5bFail[i] = AuditedFinding{Index: i, Finding: sf, Label: failLbl}
		}

		pass5a, err := ComputeGate5SummaryFromReports(defaultReports, DefaultGate5Seed, audited5aPass)
		if err != nil {
			t.Fatalf("pass5a: %v", err)
		}
		if !pass5a.FromValidatedReports {
			t.Fatalf("pass5a.FromValidatedReports = false, want true")
		}
		fail5a, err := ComputeGate5SummaryFromReports(defaultReports, DefaultGate5Seed, audited5aFail)
		if err != nil {
			t.Fatalf("fail5a: %v", err)
		}
		pass5b, err := ComputeGate5bSummaryFromReports(strictReports, Gate5bSampleSeed, audited5bPass)
		if err != nil {
			t.Fatalf("pass5b: %v", err)
		}
		if !pass5b.FromValidatedReports {
			t.Fatalf("pass5b.FromValidatedReports = false, want true")
		}
		fail5b, err := ComputeGate5bSummaryFromReports(strictReports, Gate5bSampleSeed, audited5bFail)
		if err != nil {
			t.Fatalf("fail5b: %v", err)
		}
		raw5a, err := ComputeGate5Summary(100, 10000, makeLabels(80, 20, 0, 0))
		if err != nil {
			t.Fatalf("raw5a: %v", err)
		}
		raw5b, err := ComputeGate5bSummary(50, 10000, makeLabels(20, 20, 10, 0))
		if err != nil {
			t.Fatalf("raw5b: %v", err)
		}

		allPass := ComputeGate1Verdict(true, pass5a, pass5b)
		if !allPass.Pass || !allPass.FixturesPass || !allPass.Gate5aPass || !allPass.Gate5bPass || !allPass.InputsMatch || allPass.MismatchReason != "" {
			t.Fatalf("allPass = %+v, want all true and empty MismatchReason", allPass)
		}
		if got := FormatGate1Verdict(allPass); got != "Gate 1 (factually-wrong == 0 across fixtures, Gate 5a, Gate 5b): PASS (fixtures=PASS, gate5a=PASS, gate5b=PASS, inputs=PASS)\n" {
			t.Errorf("FormatGate1Verdict(allPass) = %q", got)
		}
		if got := FormatGate1Verdict(Gate1Verdict{InputsMatch: false}); got != "Gate 1 (factually-wrong == 0 across fixtures, Gate 5a, Gate 5b): FAIL (fixtures=FAIL, gate5a=FAIL, gate5b=FAIL, inputs=FAIL)\n" {
			t.Errorf("FormatGate1Verdict(empty mismatch) = %q", got)
		}

		wrongSeed5a := pass5a
		wrongSeed5a.Seed = Gate5bSampleSeed
		wrongSeed5b := pass5b
		wrongSeed5b.Seed = DefaultGate5Seed

		emptyGOOS5a := pass5a
		emptyGOOS5a.GOOS = "  "
		emptyGOARCH5a := pass5a
		emptyGOARCH5a.GOARCH = ""
		emptyGoVer5a := pass5a
		emptyGoVer5a.GoVersion = ""
		zeroLOC5a := pass5a
		zeroLOC5a.NonEmptyLOC = 0

		emptyGOOS5b := pass5b
		emptyGOOS5b.GOOS = ""
		emptyGOARCH5b := pass5b
		emptyGOARCH5b.GOARCH = " "
		emptyGoVer5b := pass5b
		emptyGoVer5b.GoVersion = ""
		zeroLOC5b := pass5b
		zeroLOC5b.NonEmptyLOC = 0

		mismatchGOOS5b := pass5b
		mismatchGOOS5b.GOOS = "darwin"
		mismatchGOARCH5b := pass5b
		mismatchGOARCH5b.GOARCH = "arm64"
		mismatchCGO5b := pass5b
		mismatchCGO5b.CGOEnabled = !pass5a.CGOEnabled
		mismatchGoVer5b := pass5b
		mismatchGoVer5b.GoVersion = "go1.26.0"
		mismatchLOC5b := pass5b
		mismatchLOC5b.NonEmptyLOC = pass5a.NonEmptyLOC + 1

		// Failing any single surface, metadata check, or cross-surface match fails Gate 1.
		for _, tc := range []struct {
			name            string
			fixtures        bool
			g5a             Gate5Summary
			g5b             Gate5bSummary
			wantInputsMatch bool
			wantReason      string
			wantStr         string
		}{
			{"fixtures fail", false, pass5a, pass5b, true, "", "FAIL (fixtures=FAIL, gate5a=PASS, gate5b=PASS, inputs=PASS)"},
			{"gate5a fail", true, fail5a, pass5b, true, "", "FAIL (fixtures=PASS, gate5a=FAIL, gate5b=PASS, inputs=PASS)"},
			{"gate5b fail", true, pass5a, fail5b, true, "", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=FAIL, inputs=PASS)"},
			{"uninitialized gate5a rejected", true, Gate5Summary{FactuallyWrongZero: true}, pass5b, false, "gate5a summary not from validated reports", "FAIL (fixtures=PASS, gate5a=FAIL, gate5b=PASS, inputs=FAIL (gate5a summary not from validated reports))"},
			{"uninitialized gate5b rejected", true, pass5a, Gate5bSummary{FactuallyWrongZero: true}, false, "gate5b summary not from validated reports", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=FAIL, inputs=FAIL (gate5b summary not from validated reports))"},
			{"unvalidated raw gate5a rejected", true, raw5a, pass5b, false, "gate5a summary not from validated reports", "FAIL (fixtures=PASS, gate5a=FAIL, gate5b=PASS, inputs=FAIL (gate5a summary not from validated reports))"},
			{"unvalidated raw gate5b rejected", true, pass5a, raw5b, false, "gate5b summary not from validated reports", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=FAIL, inputs=FAIL (gate5b summary not from validated reports))"},
			{"wrong seed gate5a rejected", true, wrongSeed5a, pass5b, false, "gate5a seed=", "FAIL (fixtures=PASS, gate5a=FAIL, gate5b=PASS, inputs=FAIL (gate5a seed="},
			{"wrong seed gate5b rejected", true, pass5a, wrongSeed5b, false, "gate5b seed=", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=FAIL, inputs=FAIL (gate5b seed="},
			{"empty GOOS gate5a rejected", true, emptyGOOS5a, pass5b, false, "gate5a missing GOOS", "FAIL (fixtures=PASS, gate5a=FAIL, gate5b=PASS, inputs=FAIL (gate5a missing GOOS))"},
			{"empty GOARCH gate5a rejected", true, emptyGOARCH5a, pass5b, false, "gate5a missing GOARCH", "FAIL (fixtures=PASS, gate5a=FAIL, gate5b=PASS, inputs=FAIL (gate5a missing GOARCH))"},
			{"empty GoVersion gate5a rejected", true, emptyGoVer5a, pass5b, false, "gate5a missing GoVersion", "FAIL (fixtures=PASS, gate5a=FAIL, gate5b=PASS, inputs=FAIL (gate5a missing GoVersion))"},
			{"zero NonEmptyLOC gate5a rejected", true, zeroLOC5a, pass5b, false, "gate5a NonEmptyLOC=0 must be > 0", "FAIL (fixtures=PASS, gate5a=FAIL, gate5b=PASS, inputs=FAIL (gate5a NonEmptyLOC=0 must be > 0))"},
			{"empty GOOS gate5b rejected", true, pass5a, emptyGOOS5b, false, "gate5b missing GOOS", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=FAIL, inputs=FAIL (gate5b missing GOOS))"},
			{"empty GOARCH gate5b rejected", true, pass5a, emptyGOARCH5b, false, "gate5b missing GOARCH", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=FAIL, inputs=FAIL (gate5b missing GOARCH))"},
			{"empty GoVersion gate5b rejected", true, pass5a, emptyGoVer5b, false, "gate5b missing GoVersion", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=FAIL, inputs=FAIL (gate5b missing GoVersion))"},
			{"zero NonEmptyLOC gate5b rejected", true, pass5a, zeroLOC5b, false, "gate5b NonEmptyLOC=0 must be > 0", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=FAIL, inputs=FAIL (gate5b NonEmptyLOC=0 must be > 0))"},
			{"mismatched GOOS rejected", true, pass5a, mismatchGOOS5b, false, "GOOS mismatch:", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=PASS, inputs=FAIL (GOOS mismatch:"},
			{"mismatched GOARCH rejected", true, pass5a, mismatchGOARCH5b, false, "GOARCH mismatch:", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=PASS, inputs=FAIL (GOARCH mismatch:"},
			{"mismatched CGOEnabled rejected", true, pass5a, mismatchCGO5b, false, "CGOEnabled mismatch:", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=PASS, inputs=FAIL (CGOEnabled mismatch:"},
			{"mismatched GoVersion rejected", true, pass5a, mismatchGoVer5b, false, "GoVersion mismatch:", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=PASS, inputs=FAIL (GoVersion mismatch:"},
			{"mismatched NonEmptyLOC rejected", true, pass5a, mismatchLOC5b, false, "NonEmptyLOC mismatch:", "FAIL (fixtures=PASS, gate5a=PASS, gate5b=PASS, inputs=FAIL (NonEmptyLOC mismatch:"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				v := ComputeGate1Verdict(tc.fixtures, tc.g5a, tc.g5b)
				if v.Pass {
					t.Errorf("ComputeGate1Verdict(%s).Pass = true, want false (%+v)", tc.name, v)
				}
				if v.InputsMatch != tc.wantInputsMatch {
					t.Errorf("ComputeGate1Verdict(%s).InputsMatch = %v, want %v (%+v)", tc.name, v.InputsMatch, tc.wantInputsMatch, v)
				}
				if tc.wantReason == "" {
					if v.MismatchReason != "" {
						t.Errorf("ComputeGate1Verdict(%s).MismatchReason = %q, want empty", tc.name, v.MismatchReason)
					}
				} else if !strings.Contains(v.MismatchReason, tc.wantReason) {
					t.Errorf("ComputeGate1Verdict(%s).MismatchReason = %q, want substring %q", tc.name, v.MismatchReason, tc.wantReason)
				}
				if got := FormatGate1Verdict(v); !strings.Contains(got, tc.wantStr) {
					t.Errorf("FormatGate1Verdict(%s) = %q, want substring %q", tc.name, got, tc.wantStr)
				}
			})
		}
	})
}

func TestGate5AcceptanceThresholdSingleSourceOfTruth(t *testing.T) {
	wantRate := float64(gate5MinAcceptanceNum) / float64(gate5MinAcceptanceDen)
	if Gate5MinAcceptanceRate != wantRate {
		t.Fatalf("Gate5MinAcceptanceRate = %v, want %v (%d/%d)",
			Gate5MinAcceptanceRate, wantRate, gate5MinAcceptanceNum, gate5MinAcceptanceDen)
	}

	makeLabels := func(total, accepted int) []AuditLabel {
		out := make([]AuditLabel, total)
		for i := range total {
			if i < accepted {
				out[i] = AuditAccepted
			} else {
				out[i] = AuditKnownLimitation
			}
		}
		return out
	}

	passExact, err := ComputeGate5Summary(gate5MinAcceptanceDen, 100000, makeLabels(gate5MinAcceptanceDen, gate5MinAcceptanceNum))
	if err != nil {
		t.Fatalf("ComputeGate5Summary exact boundary: %v", err)
	}
	if !passExact.Gate5Pass {
		t.Fatalf("exact %d/%d should pass Gate 5a, got %+v", gate5MinAcceptanceNum, gate5MinAcceptanceDen, passExact)
	}

	failBelow, err := ComputeGate5Summary(gate5MinAcceptanceDen, 100000, makeLabels(gate5MinAcceptanceDen, gate5MinAcceptanceNum-1))
	if err != nil {
		t.Fatalf("ComputeGate5Summary below boundary: %v", err)
	}
	if failBelow.Gate5Pass {
		t.Fatalf("%d/%d should fail Gate 5a, got %+v", gate5MinAcceptanceNum-1, gate5MinAcceptanceDen, failBelow)
	}
}
