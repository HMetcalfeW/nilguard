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

		repARev := &Report{Repo: "chi", Target: "/machine-b/ci/chi", ExcludeTests: true, Findings: slices.Clone(repA.Findings)}
		slices.Reverse(repARev.Findings)
		repBRev := &Report{Target: repB.Target, ExcludeTests: true, Findings: slices.Clone(repB.Findings)}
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
			Findings:     []Finding{{File: "conn.go", Line: 1, Col: 5, Category: "NG001", Message: "strict-finding"}},
		}
		if _, err := SampleReportFindings(strictRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "strict-mode") {
			t.Fatalf("SampleReportFindings(strict) err = %v, want strict-mode error", err)
		}
		withTestsRep := &Report{
			Repo:         "pgx",
			ExcludeTests: false,
			Findings:     []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(withTestsRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "ExcludeTests=true") {
			t.Fatalf("SampleReportFindings(tests included) err = %v, want ExcludeTests=true error", err)
		}
		withGenRep := &Report{
			Repo:             "pgx",
			ExcludeTests:     true,
			IncludeGenerated: true,
			Findings:         []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(withGenRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "IncludeGenerated=false") {
			t.Fatalf("SampleReportFindings(generated included) err = %v, want IncludeGenerated=false error", err)
		}
		disableNoLintRep := &Report{
			Repo:          "pgx",
			ExcludeTests:  true,
			DisableNoLint: true,
			Findings:      []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(disableNoLintRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "DisableNoLint=false") {
			t.Fatalf("SampleReportFindings(DisableNoLint=true) err = %v, want DisableNoLint=false error", err)
		}
		trustedTypesRep := &Report{
			Repo:         "pgx",
			ExcludeTests: true,
			TrustedTypes: []string{"*example.com/pkg.T"},
			Findings:     []Finding{{File: "conn.go", Line: 1}},
		}
		if _, err := SampleReportFindings(trustedTypesRep, DefaultGate5Seed, 10); err == nil || !strings.Contains(err.Error(), "default TrustedTypes") {
			t.Fatalf("SampleReportFindings(custom TrustedTypes) err = %v, want default TrustedTypes error", err)
		}
	})

	t.Run("empty inputs, zero sample size, and validation errors", func(t *testing.T) {
		if got, err := SampleFindings(nil, DefaultGate5Seed, 10); err != nil || len(got) != 0 {
			t.Errorf("SampleFindings(nil) = (%v, %v), want (nil, nil)", got, err)
		}
		emptyRep := &Report{Target: "empty", ExcludeTests: true}
		if got, err := SampleFindings([]*Report{emptyRep}, DefaultGate5Seed, 10); err != nil || len(got) != 0 {
			t.Errorf("SampleFindings(emptyRep) = (%v, %v), want (nil, nil)", got, err)
		}
		nonEmptyRep := &Report{Target: "chi", ExcludeTests: true, Findings: []Finding{{File: "a.go", Line: 1}}}
		if got, err := SampleFindings([]*Report{nonEmptyRep}, DefaultGate5Seed, 0); err != nil || len(got) != 0 {
			t.Errorf("SampleFindings(sampleSize=0) = (%v, %v), want (nil, nil)", got, err)
		}
		if _, err := SampleFindings([]*Report{nonEmptyRep}, DefaultGate5Seed, -1); err == nil {
			t.Errorf("SampleFindings(sampleSize=-1) = nil error, want error")
		}
		if _, err := SampleFindings([]*Report{nonEmptyRep, nil}, DefaultGate5Seed, 5); err == nil {
			t.Errorf("SampleFindings(nil element) = nil error, want error")
		}
		emptyIDRep := &Report{ExcludeTests: true}
		if _, err := SampleFindings([]*Report{emptyIDRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "non-empty Repo or Target") {
			t.Errorf("SampleFindings(empty repo/target) err = %v, want non-empty Repo or Target error", err)
		}
		dupRepoA := &Report{Repo: "chi", ExcludeTests: true, Findings: []Finding{{File: "a.go", Line: 1}}}
		dupRepoB := &Report{Repo: " chi ", ExcludeTests: true, Findings: []Finding{{File: "b.go", Line: 2}}}
		if _, err := SampleFindings([]*Report{dupRepoA, dupRepoB}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "duplicate repo identity") {
			t.Errorf("SampleFindings(duplicate Repo) err = %v, want duplicate repo identity error", err)
		}
		dupTargetFallback := &Report{Target: "chi", ExcludeTests: true, Findings: []Finding{{File: "c.go", Line: 3}}}
		if _, err := SampleFindings([]*Report{dupRepoA, dupTargetFallback}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "duplicate repo identity") {
			t.Errorf("SampleFindings(duplicate Repo/Target) err = %v, want duplicate repo identity error", err)
		}
		strictEmptyRep := &Report{Target: "strict-empty", Strict: true, ExcludeTests: true}
		if _, err := SampleFindings([]*Report{strictEmptyRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "strict-mode") {
			t.Errorf("SampleFindings(strict empty) err = %v, want strict-mode error", err)
		}
		strictMixedRep := &Report{Target: "strict-cobra", Strict: true, ExcludeTests: true, Findings: []Finding{{File: "cmd.go", Line: 1}}}
		if _, err := SampleFindings([]*Report{nonEmptyRep, strictMixedRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "strict-mode") {
			t.Errorf("SampleFindings(mixed default+strict) err = %v, want strict-mode error", err)
		}
		testsIncludedRep := &Report{Target: "with-tests", ExcludeTests: false}
		if _, err := SampleFindings([]*Report{nonEmptyRep, testsIncludedRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "ExcludeTests=true") {
			t.Errorf("SampleFindings(ExcludeTests=false) err = %v, want ExcludeTests=true error", err)
		}
		genIncludedRep := &Report{Target: "with-gen", ExcludeTests: true, IncludeGenerated: true}
		if _, err := SampleFindings([]*Report{nonEmptyRep, genIncludedRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "IncludeGenerated=false") {
			t.Errorf("SampleFindings(IncludeGenerated=true) err = %v, want IncludeGenerated=false error", err)
		}
		noLintDisabledRep := &Report{Target: "no-nolint", ExcludeTests: true, DisableNoLint: true}
		if _, err := SampleFindings([]*Report{nonEmptyRep, noLintDisabledRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "DisableNoLint=false") {
			t.Errorf("SampleFindings(DisableNoLint=true) err = %v, want DisableNoLint=false error", err)
		}
		customTrustedRep := &Report{Target: "custom-trusted", ExcludeTests: true, TrustedTypes: []string{"*example.com/p.T"}}
		if _, err := SampleFindings([]*Report{nonEmptyRep, customTrustedRep}, DefaultGate5Seed, 5); err == nil || !strings.Contains(err.Error(), "default TrustedTypes") {
			t.Errorf("SampleFindings(custom TrustedTypes) err = %v, want default TrustedTypes error", err)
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
		if !s.Gate1Pass || !s.Gate5Pass {
			t.Errorf("Gate1Pass=%v Gate5Pass=%v, want true/true", s.Gate1Pass, s.Gate5Pass)
		}

		formatted := FormatGate5Summary(s)
		for _, want := range []string{
			"sampled=100 / total=200 findings",
			"Non-empty LOC=30000 (30.00 KLOC)",
			"accepted=70, policy-noise=20, known-limitation=10, factually-wrong=0",
			"Acceptance rate: 70.00% (threshold >= 70.00%)",
			"Estimated suppressions/KLOC: 2.00 (threshold <= 2.00)",
			"Gate 1 (factually-wrong == 0): PASS | Gate 5 (acceptance & suppressions/KLOC): PASS",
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
		if !s.Gate1Pass || !s.Gate5Pass {
			t.Errorf("Gate1Pass=%v Gate5Pass=%v, want true/true", s.Gate1Pass, s.Gate5Pass)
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

	t.Run("factually-wrong fails Gate 1 and contributes to requires-suppression in Gate 5", func(t *testing.T) {
		// 95 accepted, 5 factually-wrong => Gate1Pass=false, Gate5Pass=true (95% >= 70%, 0.5/KLOC <= 2.0)
		labels := makeLabels(95, 0, 0, 5)
		s, err := ComputeGate5Summary(100, 10000, labels)
		if err != nil {
			t.Fatalf("ComputeGate5Summary(wrong): %v", err)
		}
		if s.FactuallyWrong != 5 || s.Gate1Pass || !s.Gate5Pass {
			t.Errorf("FactuallyWrong=%d Gate1Pass=%v Gate5Pass=%v, want 5/false/true",
				s.FactuallyWrong, s.Gate1Pass, s.Gate5Pass)
		}
		if math.Abs(s.EstimatedSuppressionsPerKLOC-0.5) > 1e-12 {
			t.Errorf("EstimatedSuppressionsPerKLOC = %f, want 0.50 (factually-wrong counted in requires-suppression)",
				s.EstimatedSuppressionsPerKLOC)
		}
		formatted := FormatGate5Summary(s)
		if !strings.Contains(formatted, "Gate 1 (factually-wrong == 0): FAIL | Gate 5 (acceptance & suppressions/KLOC): PASS") {
			t.Errorf("FormatGate5Summary unexpected verdicts:\n%s", formatted)
		}
	})

	t.Run("low acceptance rate or high suppression density fails Gate 5", func(t *testing.T) {
		// 69% acceptance -> Gate5Pass=false even when suppressions/KLOC <= 2.0
		lowAcc, err := ComputeGate5Summary(100, 100000, makeLabels(69, 31, 0, 0))
		if err != nil {
			t.Fatalf("ComputeGate5Summary(lowAcc): %v", err)
		}
		if !lowAcc.Gate1Pass || lowAcc.Gate5Pass {
			t.Errorf("lowAcc Gate1Pass=%v Gate5Pass=%v, want true/false", lowAcc.Gate1Pass, lowAcc.Gate5Pass)
		}

		// 80% acceptance but 2.01 suppressions/KLOC -> Gate5Pass=false
		// 201 total * (20/100) / (20 KLOC) = 40.2 / 20 = 2.01
		highSupp, err := ComputeGate5Summary(201, 20000, makeLabels(80, 15, 5, 0))
		if err != nil {
			t.Fatalf("ComputeGate5Summary(highSupp): %v", err)
		}
		if !highSupp.Gate1Pass || highSupp.Gate5Pass {
			t.Errorf("highSupp Gate1Pass=%v Gate5Pass=%v (est=%.4f), want true/false",
				highSupp.Gate1Pass, highSupp.Gate5Pass, highSupp.EstimatedSuppressionsPerKLOC)
		}
		if !strings.Contains(FormatGate5Summary(highSupp), "Gate 5 (acceptance & suppressions/KLOC): FAIL") {
			t.Errorf("FormatGate5Summary(highSupp) missing Gate 5 FAIL")
		}
	})

	t.Run("zero total findings passes both gates cleanly without NaN", func(t *testing.T) {
		s, err := ComputeGate5Summary(0, 12000, nil)
		if err != nil {
			t.Fatalf("ComputeGate5Summary(0): %v", err)
		}
		if s.AcceptanceRate != 1.0 || s.EstimatedSuppressionsPerKLOC != 0.0 || !s.Gate1Pass || !s.Gate5Pass {
			t.Errorf("zero findings summary = %+v, want Acceptance=1.0 Est=0.0 Gate1=true Gate5=true", s)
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
			{"empty labels with positive findings", 5, 1000, nil, "minimum required Gate 5 sample size"},
			{"undersized 1-label sample for 5000 findings", 5000, 1000000, []AuditLabel{AuditAccepted}, "minimum required Gate 5 sample size"},
			{"undersized 99-label sample for 5000 findings", 5000, 1000000, makeLabels(99, 0, 0, 0), "minimum required Gate 5 sample size"},
			{"undersized 29-label sample for 30 findings", 30, 5000, makeLabels(29, 0, 0, 0), "minimum required Gate 5 sample size"},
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
					ExcludeTests: true,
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
		if s.TotalFindings != 200 || s.NonEmptyLOC != 30000 || s.SampleSize != 100 || !s.Gate1Pass || !s.Gate5Pass {
			t.Fatalf("ComputeGate5SummaryFromReports summary = %+v, want 200 findings / 30000 LOC / PASS", s)
		}

		// Zero findings across all 5 manifest repos passes cleanly.
		zeroReports := makeManifestReports(nil, 1000)
		zeroSummary, err := ComputeGate5SummaryFromReports(zeroReports, DefaultGate5Seed, nil)
		if err != nil {
			t.Fatalf("ComputeGate5SummaryFromReports(zero): %v", err)
		}
		if !zeroSummary.Gate1Pass || !zeroSummary.Gate5Pass || zeroSummary.NonEmptyLOC != 5000 {
			t.Errorf("zeroSummary = %+v, want PASS with 5000 LOC", zeroSummary)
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

		// Zero summed NonEmptyLOC across all 5 manifest repos must fail.
		zeroLOCReports := makeManifestReports(nil, 0)

		// Missing one manifest repo must fail.
		missingManifestRepo := reports[:len(reports)-1]

		// Extra/unknown non-manifest repo alongside all 5 manifest repos must fail.
		extraUnknownRepo := append(slices.Clone(zeroReports), &Report{Repo: "unknown-repo", ExcludeTests: true, NonEmptyLOC: 1000})

		// Non-default DisableNoLint or TrustedTypes on any report must fail.
		disableNoLintReports := makeManifestReports(nil, 1000)
		disableNoLintReports[0].DisableNoLint = true

		customTrustedReports := makeManifestReports(nil, 1000)
		customTrustedReports[0].TrustedTypes = []string{"*example.com/pkg.T"}

		errCases := []struct {
			name       string
			reports    []*Report
			audited    []AuditedFinding
			wantSubstr string
		}{
			{"empty reports", nil, nil, "must not be empty"},
			{"nil report entry", []*Report{zeroReports[0], nil}, nil, "must not be nil"},
			{"empty repo identity rejected", []*Report{{ExcludeTests: true, NonEmptyLOC: 1000}}, nil, "non-empty Repo or Target"},
			{"duplicate repo identity rejected", []*Report{reports[0], {Repo: "chi", ExcludeTests: true, NonEmptyLOC: 1000}}, audited, "duplicate repo identity"},
			{"strict report rejected", []*Report{{Repo: "chi", Strict: true, ExcludeTests: true, NonEmptyLOC: 1000}}, nil, "strict-mode"},
			{"tests-included report rejected", []*Report{{Repo: "chi", ExcludeTests: false, NonEmptyLOC: 1000}}, nil, "ExcludeTests=true"},
			{"generated-included report rejected", []*Report{{Repo: "chi", ExcludeTests: true, IncludeGenerated: true, NonEmptyLOC: 1000}}, nil, "IncludeGenerated=false"},
			{"DisableNoLint=true report rejected", disableNoLintReports, nil, "DisableNoLint=false"},
			{"non-empty TrustedTypes report rejected", customTrustedReports, nil, "default TrustedTypes"},
			{"missing manifest repo rejected", missingManifestRepo, audited, "missing required corpus manifest repo(s): cobra"},
			{"extra unknown repo rejected", extraUnknownRepo, nil, "unknown non-manifest repo(s): unknown-repo"},
			{"negative NonEmptyLOC rejected", []*Report{{Repo: "chi", ExcludeTests: true, NonEmptyLOC: -1}}, nil, "negative NonEmptyLOC"},
			{"zero summed NonEmptyLOC rejected", zeroLOCReports, nil, "nonEmptyLOC"},
			{"audited entries supplied for zero findings rejected", zeroReports, audited[:1], "exceeds totalFindings (0)"},
			{"audited entries exceeding totalFindings rejected", smallReports, tooManySmall, "exceeds totalFindings"},
			{"partial sample rejected", reports, audited[:99], "minimum required Gate 5 sample size"},
			{"reordered sample rejected", reports, reordered, "finding mismatch"},
			{"mismatched Index rejected", reports, badIndex, "has Index=99, want 3"},
			{"duplicate sample entry rejected", reports, duplicated, "finding mismatch"},
			{"mutated finding field rejected", reports, mutatedCol, "finding mismatch"},
			{"different seed sample rejected", reports, wrongSeedAudited, "finding mismatch"},
		}
		for _, tc := range errCases {
			t.Run(tc.name, func(t *testing.T) {
				_, err := ComputeGate5SummaryFromReports(tc.reports, DefaultGate5Seed, tc.audited)
				if err == nil || !strings.Contains(err.Error(), tc.wantSubstr) {
					t.Errorf("ComputeGate5SummaryFromReports() err = %v, want substring %q", err, tc.wantSubstr)
				}
			})
		}
	})
}
