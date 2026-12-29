package corpus

import (
	"cmp"
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
)

const (
	// DefaultGate5Seed is the fixed PRNG seed defined by docs/policy.md §7 Gate 5a
	// for deterministic Fisher-Yates sampling of default-mode corpus findings.
	DefaultGate5Seed uint64 = 20260200

	// DefaultGate5SampleSize is the Gate 5a default-mode audit sample size
	// specified in docs/policy.md §7.
	DefaultGate5SampleSize = 100

	// Gate5bSampleSeed is the fixed PRNG seed defined by docs/policy.md §7 Gate 5b
	// for deterministic Fisher-Yates sampling of -strict corpus findings.
	Gate5bSampleSeed uint64 = 20260201

	// Gate5bSampleSize is the Gate 5b -strict audit sample size specified in
	// docs/policy.md §7.
	Gate5bSampleSize = 50

	gate5MinAcceptanceNum = 7
	gate5MinAcceptanceDen = 10

	// Gate5MinAcceptanceRate is the minimum required acceptance rate (70%) for
	// Gate 5a (docs/policy.md §7).
	Gate5MinAcceptanceRate = float64(gate5MinAcceptanceNum) / float64(gate5MinAcceptanceDen)

	// Gate5MaxSuppressionsPerKLOC is the maximum allowed estimated suppression
	// density (2.0 per KLOC) for Gate 5a (docs/policy.md §7).
	Gate5MaxSuppressionsPerKLOC = 2.0
)

// AuditLabel classifies a sampled Gate 5 finding into one of the four mutually
// exclusive, mathematically exhaustive audit labels defined in docs/policy.md
// §2 & §7: accepted vs. requires-suppression (policy-noise, known-limitation,
// factually-wrong).
type AuditLabel string

const (
	AuditAccepted        AuditLabel = "accepted"
	AuditPolicyNoise     AuditLabel = "policy-noise"
	AuditKnownLimitation AuditLabel = "known-limitation"
	AuditFactuallyWrong  AuditLabel = "factually-wrong"
)

var orderedAuditLabels = []AuditLabel{
	AuditAccepted,
	AuditPolicyNoise,
	AuditKnownLimitation,
	AuditFactuallyWrong,
}

// Validate reports whether l is one of the four policy-defined Gate 5 audit
// labels.
func (l AuditLabel) Validate() error {
	switch l {
	case AuditAccepted, AuditPolicyNoise, AuditKnownLimitation, AuditFactuallyWrong:
		return nil
	default:
		return fmt.Errorf("invalid Gate 5 audit label %q", string(l))
	}
}

// RequiresSuppression reports whether l belongs to the requires-suppression
// partition (policy-noise, known-limitation, or factually-wrong).
func (l AuditLabel) RequiresSuppression() bool {
	switch l {
	case AuditPolicyNoise, AuditKnownLimitation, AuditFactuallyWrong:
		return true
	default:
		return false
	}
}

// SampledFinding pairs a diagnostic Finding with the repository/target name of
// the Report it came from.
type SampledFinding struct {
	Repo    string
	Finding Finding
}

// AuditedFinding pairs a deterministic Gate 5 sampled finding at its 0-based
// seeded sample Index with its audit label.
type AuditedFinding struct {
	Index   int
	Finding SampledFinding
	Label   AuditLabel
}

// FormatSampledFinding renders a single deterministic audit worksheet line for
// a sampled Gate 5 finding at its 0-based seeded index.
func FormatSampledFinding(index int, sf SampledFinding) string {
	return fmt.Sprintf("[%03d] %s %s:%d:%d [%s] %s",
		index, sf.Repo, sf.Finding.File, sf.Finding.Line, sf.Finding.Col, sf.Finding.Category, sf.Finding.Message)
}

func reportRepoName(rep *Report) string {
	if repo := strings.TrimSpace(rep.Repo); repo != "" {
		return repo
	}
	return strings.TrimSpace(rep.Target)
}

type gate5Platform struct {
	goos       string
	goarch     string
	cgoEnabled bool
	goVersion  string
}

func validateGate5Report(i int, rep *Report, wantStrict bool, seenRepos map[string]int, platform *gate5Platform) error {
	if rep == nil {
		return fmt.Errorf("reports[%d] must not be nil", i)
	}
	name := reportRepoName(rep)
	if name == "" {
		return fmt.Errorf("reports[%d] must have a non-empty Repo or Target", i)
	}
	if prevIdx, dup := seenRepos[name]; dup {
		return fmt.Errorf("reports[%d] has duplicate repo identity %q (already seen at reports[%d])", i, name, prevIdx)
	}
	seenRepos[name] = i
	if wantStrict && !rep.Strict {
		return fmt.Errorf("reports[%d] (%q) is a default-mode report; Gate 5b requires strict-mode findings only", i, name)
	}
	if !wantStrict && rep.Strict {
		return fmt.Errorf("reports[%d] (%q) is a strict-mode report; Gate 5a requires default-mode findings only", i, name)
	}
	if !rep.ExcludeTests {
		return fmt.Errorf("reports[%d] (%q) did not exclude test files; Gate 5 requires ExcludeTests=true", i, name)
	}
	if rep.IncludeGenerated {
		return fmt.Errorf("reports[%d] (%q) included generated files; Gate 5 requires IncludeGenerated=false", i, name)
	}
	if rep.DisableNoLint {
		return fmt.Errorf("reports[%d] (%q) disabled nolint directives; Gate 5 requires DisableNoLint=false", i, name)
	}
	if len(rep.TrustedTypes) > 0 {
		return fmt.Errorf("reports[%d] (%q) configured custom TrustedTypes (%v); Gate 5 requires default TrustedTypes", i, name, rep.TrustedTypes)
	}
	goos := strings.TrimSpace(rep.GOOS)
	if goos == "" {
		return fmt.Errorf("reports[%d] (%q) must have a non-empty GOOS", i, name)
	}
	goarch := strings.TrimSpace(rep.GOARCH)
	if goarch == "" {
		return fmt.Errorf("reports[%d] (%q) must have a non-empty GOARCH", i, name)
	}
	goVersion := strings.TrimSpace(rep.GoVersion)
	if goVersion == "" {
		return fmt.Errorf("reports[%d] (%q) must have a non-empty GoVersion", i, name)
	}
	if platform.goos == "" {
		platform.goos = goos
		platform.goarch = goarch
		platform.cgoEnabled = rep.CGOEnabled
		platform.goVersion = goVersion
	} else if goos != platform.goos || goarch != platform.goarch || rep.CGOEnabled != platform.cgoEnabled || goVersion != platform.goVersion {
		return fmt.Errorf("reports[%d] (%q) platform/GoVersion %s/%s (cgo=%t, %s) does not match %s/%s (cgo=%t, %s)",
			i, name, goos, goarch, rep.CGOEnabled, goVersion, platform.goos, platform.goarch, platform.cgoEnabled, platform.goVersion)
	}
	return nil
}

func normalizePackagePatterns(in []string) []string {
	out := make([]string, len(in))
	for i, p := range in {
		out[i] = strings.TrimSpace(p)
	}
	slices.Sort(out)
	return out
}

func validateGate5ManifestCoverage(reports []*Report, seenRepos map[string]int) error {
	manifest := DefaultManifest()
	expected := make(map[string]RepoSpec, len(manifest))
	var missing []string
	for _, spec := range manifest {
		name := strings.TrimSpace(spec.Name)
		expected[name] = spec
		if _, ok := seenRepos[name]; !ok {
			missing = append(missing, name)
		}
	}
	var extra []string
	for name := range seenRepos {
		if _, ok := expected[name]; !ok {
			extra = append(extra, name)
		}
	}
	if len(missing) > 0 {
		slices.Sort(missing)
		return fmt.Errorf("reports missing required corpus manifest repo(s): %s", strings.Join(missing, ", "))
	}
	if len(extra) > 0 {
		slices.Sort(extra)
		return fmt.Errorf("reports contain unknown non-manifest repo(s): %s", strings.Join(extra, ", "))
	}
	for _, spec := range manifest {
		name := strings.TrimSpace(spec.Name)
		idx := seenRepos[name]
		rep := reports[idx]
		commit := strings.TrimSpace(rep.Commit)
		if commit == "" {
			return fmt.Errorf("reports[%d] (%q) must have a non-empty Commit matching manifest %s", idx, name, spec.Commit)
		}
		if commit != spec.Commit {
			return fmt.Errorf("reports[%d] (%q) Commit %q does not match manifest commit %q", idx, name, commit, spec.Commit)
		}
		if len(rep.Packages) == 0 {
			return fmt.Errorf("reports[%d] (%q) must have non-empty Packages matching manifest %v", idx, name, spec.Packages)
		}
		gotPkgs := normalizePackagePatterns(rep.Packages)
		wantPkgs := normalizePackagePatterns(spec.Packages)
		if !slices.Equal(gotPkgs, wantPkgs) {
			return fmt.Errorf("reports[%d] (%q) Packages %v do not match manifest packages %v", idx, name, gotPkgs, wantPkgs)
		}
	}
	return nil
}

func sampleFindingsForMode(reports []*Report, wantStrict bool, seed uint64, sampleSize int) ([]SampledFinding, error) {
	if sampleSize < 0 {
		return nil, fmt.Errorf("sample size must be >= 0, got %d", sampleSize)
	}
	total := 0
	seenRepos := make(map[string]int, len(reports))
	var platform gate5Platform
	for i, rep := range reports {
		if err := validateGate5Report(i, rep, wantStrict, seenRepos, &platform); err != nil {
			return nil, err
		}
		total += len(rep.Findings)
	}
	if total == 0 || sampleSize == 0 {
		return nil, nil
	}
	return sampleValidatedFindings(reports, total, seed, sampleSize), nil
}

// SampleFindings draws a deterministic seeded random sample of up to sampleSize
// default-mode findings across reports (Gate 5a) without mutating any input
// Report or its Findings.
//
// Determinism & PRNG algorithm (docs/policy.md §7 Gate 5a):
//  1. Validate every report is Gate-5a-conforming (default mode,
//     ExcludeTests=true, IncludeGenerated=false, DisableNoLint=false, empty
//     TrustedTypes), has a unique non-empty repository identity, and records
//     consistent non-empty GOOS, GOARCH, and GoVersion across all reports.
//  2. Collect all findings across reports as SampledFinding{Repo: repo, Finding: f},
//     using rep.Repo when non-empty and falling back to rep.Target.
//  3. Sort canonically by (Repo, File, Line, Col, Category, Message).
//  4. Run a descending Fisher-Yates shuffle using math/rand/v2 PCG-DXSM
//     (rand.New(rand.NewPCG(seed, 0))), swapping items[i] with
//     items[rng.IntN(i+1)] for i = len(items)-1 down to 1.
//  5. Return the first min(sampleSize, len(items)) elements.
func SampleFindings(reports []*Report, seed uint64, sampleSize int) ([]SampledFinding, error) {
	return sampleFindingsForMode(reports, false, seed, sampleSize)
}

// SampleStrictFindings draws a deterministic seeded random sample of up to
// sampleSize strict-mode findings across reports (Gate 5b) without mutating
// any input Report or its Findings. See SampleFindings for the exact sort
// order and PRNG specification.
func SampleStrictFindings(reports []*Report, seed uint64, sampleSize int) ([]SampledFinding, error) {
	return sampleFindingsForMode(reports, true, seed, sampleSize)
}

func sampleValidatedFindings(reports []*Report, total int, seed uint64, sampleSize int) []SampledFinding {
	all := make([]SampledFinding, 0, total)
	for _, rep := range reports {
		repo := reportRepoName(rep)
		for _, f := range rep.Findings {
			all = append(all, SampledFinding{
				Repo:    repo,
				Finding: f,
			})
		}
	}

	sortSampledFindings(all)

	rng := rand.New(rand.NewPCG(seed, 0))
	for i := len(all) - 1; i > 0; i-- {
		j := rng.IntN(i + 1)
		all[i], all[j] = all[j], all[i]
	}

	n := min(sampleSize, len(all))
	return slices.Clip(all[:n])
}

// SampleReportFindings draws a deterministic seeded random sample of up to
// sampleSize default-mode findings from a single Report (Gate 5a) without
// mutating report.
func SampleReportFindings(report *Report, seed uint64, sampleSize int) ([]SampledFinding, error) {
	if report == nil {
		return nil, fmt.Errorf("report must not be nil")
	}
	return SampleFindings([]*Report{report}, seed, sampleSize)
}

// SampleStrictReportFindings draws a deterministic seeded random sample of up to
// sampleSize strict-mode findings from a single Report (Gate 5b) without
// mutating report.
func SampleStrictReportFindings(report *Report, seed uint64, sampleSize int) ([]SampledFinding, error) {
	if report == nil {
		return nil, fmt.Errorf("report must not be nil")
	}
	return SampleStrictFindings([]*Report{report}, seed, sampleSize)
}

func sortSampledFindings(items []SampledFinding) {
	slices.SortFunc(items, func(a, b SampledFinding) int {
		if c := cmp.Compare(a.Repo, b.Repo); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Finding.File, b.Finding.File); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Finding.Line, b.Finding.Line); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Finding.Col, b.Finding.Col); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Finding.Category, b.Finding.Category); c != 0 {
			return c
		}
		return cmp.Compare(a.Finding.Message, b.Finding.Message)
	})
}

func countAuditLabels(labels []AuditLabel) (map[AuditLabel]int, error) {
	counts := make(map[AuditLabel]int, len(orderedAuditLabels))
	for _, lbl := range orderedAuditLabels {
		counts[lbl] = 0
	}
	for i, lbl := range labels {
		if err := lbl.Validate(); err != nil {
			return nil, fmt.Errorf("labels[%d]: %w", i, err)
		}
		counts[lbl]++
	}
	return counts, nil
}

func validateLabelInputs(totalFindings, nonEmptyLOC, defaultSampleSize int, gateName string, labels []AuditLabel) (map[AuditLabel]int, error) {
	if totalFindings < 0 {
		return nil, fmt.Errorf("totalFindings must be >= 0, got %d", totalFindings)
	}
	if nonEmptyLOC <= 0 {
		return nil, fmt.Errorf("nonEmptyLOC must be > 0, got %d", nonEmptyLOC)
	}
	if len(labels) > totalFindings {
		return nil, fmt.Errorf("label count (%d) exceeds totalFindings (%d)", len(labels), totalFindings)
	}
	if totalFindings > 0 {
		required := min(defaultSampleSize, totalFindings)
		if len(labels) != required && len(labels) != totalFindings {
			return nil, fmt.Errorf("label count (%d) must equal %s sample size (%d) or full population (%d)",
				len(labels), gateName, required, totalFindings)
		}
	}
	return countAuditLabels(labels)
}

// Gate5Summary summarizes the audited Gate 5a (default mode) label
// distribution, acceptance rate, estimated suppression density per KLOC, audit
// inputs (seed, platform, Go version), and Gate 5a verdicts defined by
// docs/policy.md §7. Overall Gate 1 pass requires combining Section 6 fixtures,
// Gate 5a, and Gate 5b via ComputeGate1Verdict.
type Gate5Summary struct {
	FromValidatedReports         bool
	Seed                         uint64
	GOOS                         string
	GOARCH                       string
	CGOEnabled                   bool
	GoVersion                    string
	TotalFindings                int
	SampleSize                   int
	NonEmptyLOC                  int
	Counts                       map[AuditLabel]int
	FactuallyWrong               int
	AcceptanceRate               float64
	EstimatedSuppressionsPerKLOC float64
	FactuallyWrongZero           bool
	Gate5Pass                    bool
}

// Gate5bSummary summarizes the audited Gate 5b (-strict mode) label
// distribution, audit inputs (seed, platform, Go version), and factually-wrong
// == 0 verdict defined by docs/policy.md §7. Unlike Gate 5a, Gate 5b enforces
// only factually-wrong == 0 without default-mode acceptance or suppression
// density budgets.
type Gate5bSummary struct {
	FromValidatedReports bool
	Seed                 uint64
	GOOS                 string
	GOARCH               string
	CGOEnabled           bool
	GoVersion            string
	TotalFindings        int
	SampleSize           int
	NonEmptyLOC          int
	Counts               map[AuditLabel]int
	FactuallyWrong       int
	FactuallyWrongZero   bool
	Gate5bPass           bool
}

// Gate1Verdict combines all three Gate 1 verification surfaces defined by
// docs/policy.md §7: locked Section 6 two-mode fixtures, Gate 5a's audited
// default-mode sample, and Gate 5b's audited -strict sample, together with
// cross-surface input metadata consistency (InputsMatch / MismatchReason).
type Gate1Verdict struct {
	FixturesPass   bool
	Gate5aPass     bool
	Gate5bPass     bool
	InputsMatch    bool
	MismatchReason string
	Pass           bool
}

func validateGate1SummaryInputs(
	name string,
	fromValidated bool,
	seed, wantSeed uint64,
	goos, goarch, goVersion string,
	nonEmptyLOC int,
) string {
	if !fromValidated {
		return fmt.Sprintf("%s summary not from validated reports", name)
	}
	if seed != wantSeed {
		return fmt.Sprintf("%s seed=%d want %d", name, seed, wantSeed)
	}
	if strings.TrimSpace(goos) == "" {
		return fmt.Sprintf("%s missing GOOS", name)
	}
	if strings.TrimSpace(goarch) == "" {
		return fmt.Sprintf("%s missing GOARCH", name)
	}
	if strings.TrimSpace(goVersion) == "" {
		return fmt.Sprintf("%s missing GoVersion", name)
	}
	if nonEmptyLOC <= 0 {
		return fmt.Sprintf("%s NonEmptyLOC=%d must be > 0", name, nonEmptyLOC)
	}
	return ""
}

// ComputeGate1Verdict computes the overall Gate 1 verdict strictly from all
// three required surfaces: Section 6 fixtures, Gate 5a (default mode), and
// Gate 5b (-strict mode). Both Gate 5 summaries must come from validated
// manifest-complete report sets (*FromReports) with canonical seeds
// (DefaultGate5Seed and Gate5bSampleSeed), non-empty matching platform metadata
// (GOOS, GOARCH, GoVersion) and NonEmptyLOC > 0, and zero factually-wrong
// findings.
func ComputeGate1Verdict(fixturesZeroFactuallyWrong bool, gate5a Gate5Summary, gate5b Gate5bSummary) Gate1Verdict {
	g5aReason := validateGate1SummaryInputs(
		"gate5a", gate5a.FromValidatedReports, gate5a.Seed, DefaultGate5Seed,
		gate5a.GOOS, gate5a.GOARCH, gate5a.GoVersion, gate5a.NonEmptyLOC,
	)
	g5bReason := validateGate1SummaryInputs(
		"gate5b", gate5b.FromValidatedReports, gate5b.Seed, Gate5bSampleSeed,
		gate5b.GOOS, gate5b.GOARCH, gate5b.GoVersion, gate5b.NonEmptyLOC,
	)
	g5a := g5aReason == "" && gate5a.FactuallyWrongZero && gate5a.FactuallyWrong == 0
	g5b := g5bReason == "" && gate5b.FactuallyWrongZero && gate5b.FactuallyWrong == 0
	var mismatchReason string
	switch {
	case g5aReason != "":
		mismatchReason = g5aReason
	case g5bReason != "":
		mismatchReason = g5bReason
	case gate5a.GOOS != gate5b.GOOS:
		mismatchReason = fmt.Sprintf("GOOS mismatch: gate5a=%q vs gate5b=%q", gate5a.GOOS, gate5b.GOOS)
	case gate5a.GOARCH != gate5b.GOARCH:
		mismatchReason = fmt.Sprintf("GOARCH mismatch: gate5a=%q vs gate5b=%q", gate5a.GOARCH, gate5b.GOARCH)
	case gate5a.CGOEnabled != gate5b.CGOEnabled:
		mismatchReason = fmt.Sprintf("CGOEnabled mismatch: gate5a=%t vs gate5b=%t", gate5a.CGOEnabled, gate5b.CGOEnabled)
	case gate5a.GoVersion != gate5b.GoVersion:
		mismatchReason = fmt.Sprintf("GoVersion mismatch: gate5a=%q vs gate5b=%q", gate5a.GoVersion, gate5b.GoVersion)
	case gate5a.NonEmptyLOC != gate5b.NonEmptyLOC:
		mismatchReason = fmt.Sprintf("NonEmptyLOC mismatch: gate5a=%d vs gate5b=%d", gate5a.NonEmptyLOC, gate5b.NonEmptyLOC)
	}
	inputsMatch := mismatchReason == ""
	return Gate1Verdict{
		FixturesPass:   fixturesZeroFactuallyWrong,
		Gate5aPass:     g5a,
		Gate5bPass:     g5b,
		InputsMatch:    inputsMatch,
		MismatchReason: mismatchReason,
		Pass:           fixturesZeroFactuallyWrong && g5a && g5b && inputsMatch,
	}
}

// ComputeGate5Summary validates labels and computes Gate 5a metrics over
// totalFindings default-mode findings and nonEmptyLOC lines of code from the
// exact same corpus file set (docs/policy.md §7 Gate 5a):
//
//   - AcceptanceRate = accepted / sampleSize
//   - EstimatedSuppressionsPerKLOC =
//     (totalFindings * (policyNoise + knownLimitation + factuallyWrong) / sampleSize) / (nonEmptyLOC / 1000)
//     (exact requiresSuppression / (nonEmptyLOC / 1000) when sampleSize == totalFindings)
//   - FactuallyWrongZero: FactuallyWrong == 0 (feeds Gate 1 via ComputeGate1Verdict)
//   - Gate5Pass: AcceptanceRate >= 0.70 && EstimatedSuppressionsPerKLOC <= 2.0
//
// When totalFindings == 0 and len(labels) == 0 (zero default-mode findings),
// AcceptanceRate is 1.0, EstimatedSuppressionsPerKLOC is 0.0, and both checks pass.
func ComputeGate5Summary(totalFindings int, nonEmptyLOC int, labels []AuditLabel) (Gate5Summary, error) {
	counts, err := validateLabelInputs(totalFindings, nonEmptyLOC, DefaultGate5SampleSize, "Gate 5a", labels)
	if err != nil {
		return Gate5Summary{}, err
	}

	if totalFindings == 0 {
		return Gate5Summary{
			TotalFindings:                0,
			SampleSize:                   0,
			NonEmptyLOC:                  nonEmptyLOC,
			Counts:                       counts,
			FactuallyWrong:               0,
			AcceptanceRate:               1.0,
			EstimatedSuppressionsPerKLOC: 0.0,
			FactuallyWrongZero:           true,
			Gate5Pass:                    true,
		}, nil
	}

	sampleSize := len(labels)
	accepted := counts[AuditAccepted]
	factuallyWrong := counts[AuditFactuallyWrong]
	requiresSuppression := counts[AuditPolicyNoise] + counts[AuditKnownLimitation] + factuallyWrong

	acceptanceRate := float64(accepted) / float64(sampleSize)
	var estSuppressionsPerKLOC float64
	if sampleSize == totalFindings {
		estSuppressionsPerKLOC = float64(requiresSuppression) * 1000.0 / float64(nonEmptyLOC)
	} else {
		estSuppressionsPerKLOC = (float64(totalFindings) * float64(requiresSuppression) * 1000.0) /
			(float64(sampleSize) * float64(nonEmptyLOC))
	}

	// Exact rational >= gate5MinAcceptanceNum/gate5MinAcceptanceDen check avoids
	// binary floating-point rounding drift on exact 70% ratios such as 203/290.
	acceptancePass := int64(accepted)*gate5MinAcceptanceDen >= int64(sampleSize)*gate5MinAcceptanceNum
	factuallyWrongZero := factuallyWrong == 0
	gate5Pass := acceptancePass && estSuppressionsPerKLOC <= Gate5MaxSuppressionsPerKLOC

	return Gate5Summary{
		TotalFindings:                totalFindings,
		SampleSize:                   sampleSize,
		NonEmptyLOC:                  nonEmptyLOC,
		Counts:                       counts,
		FactuallyWrong:               factuallyWrong,
		AcceptanceRate:               acceptanceRate,
		EstimatedSuppressionsPerKLOC: estSuppressionsPerKLOC,
		FactuallyWrongZero:           factuallyWrongZero,
		Gate5Pass:                    gate5Pass,
	}, nil
}

// ComputeGate5bSummary validates labels and computes Gate 5b (-strict mode)
// metrics over totalFindings strict-mode findings and nonEmptyLOC lines of code
// from the exact same corpus file set (docs/policy.md §7 Gate 5b). Gate 5b
// enforces only factually-wrong == 0.
func ComputeGate5bSummary(totalFindings int, nonEmptyLOC int, labels []AuditLabel) (Gate5bSummary, error) {
	counts, err := validateLabelInputs(totalFindings, nonEmptyLOC, Gate5bSampleSize, "Gate 5b", labels)
	if err != nil {
		return Gate5bSummary{}, err
	}
	factuallyWrong := counts[AuditFactuallyWrong]
	pass := factuallyWrong == 0
	return Gate5bSummary{
		TotalFindings:      totalFindings,
		SampleSize:         len(labels),
		NonEmptyLOC:        nonEmptyLOC,
		Counts:             counts,
		FactuallyWrong:     factuallyWrong,
		FactuallyWrongZero: pass,
		Gate5bPass:         pass,
	}, nil
}

func validateAuditedReports(
	reports []*Report,
	wantStrict bool,
	seed uint64,
	wantSeed uint64,
	seedName string,
	defaultSampleSize int,
	gateName string,
	audited []AuditedFinding,
) (totalFindings, totalLOC int, platform gate5Platform, labels []AuditLabel, err error) {
	if seed != wantSeed {
		return 0, 0, gate5Platform{}, nil, fmt.Errorf("seed (%d) must equal %s (%d)", seed, seedName, wantSeed)
	}
	if len(reports) == 0 {
		return 0, 0, gate5Platform{}, nil, fmt.Errorf("reports must not be empty")
	}
	seenRepos := make(map[string]int, len(reports))
	for i, rep := range reports {
		if err := validateGate5Report(i, rep, wantStrict, seenRepos, &platform); err != nil {
			return 0, 0, gate5Platform{}, nil, err
		}
		if rep.Files <= 0 {
			return 0, 0, gate5Platform{}, nil, fmt.Errorf("reports[%d] (%q) must have Files > 0, got %d", i, reportRepoName(rep), rep.Files)
		}
		if rep.NonEmptyLOC <= 0 {
			return 0, 0, gate5Platform{}, nil, fmt.Errorf("reports[%d] (%q) must have NonEmptyLOC > 0, got %d", i, reportRepoName(rep), rep.NonEmptyLOC)
		}
		totalFindings += len(rep.Findings)
		totalLOC += rep.NonEmptyLOC
	}
	if err := validateGate5ManifestCoverage(reports, seenRepos); err != nil {
		return 0, 0, gate5Platform{}, nil, err
	}
	if totalFindings == 0 {
		if len(audited) > 0 {
			return 0, 0, gate5Platform{}, nil, fmt.Errorf("audited count (%d) exceeds totalFindings (0)", len(audited))
		}
		return 0, totalLOC, platform, nil, nil
	}
	if len(audited) > totalFindings {
		return 0, 0, gate5Platform{}, nil, fmt.Errorf("audited count (%d) exceeds totalFindings (%d)", len(audited), totalFindings)
	}
	required := min(defaultSampleSize, totalFindings)
	if len(audited) != required && len(audited) != totalFindings {
		return 0, 0, gate5Platform{}, nil, fmt.Errorf("audited count (%d) must equal %s sample size (%d) or full population (%d)",
			len(audited), gateName, required, totalFindings)
	}

	expected := sampleValidatedFindings(reports, totalFindings, seed, len(audited))
	labels = make([]AuditLabel, len(audited))
	for i, af := range audited {
		if af.Index != i {
			return 0, 0, gate5Platform{}, nil, fmt.Errorf("audited[%d] has Index=%d, want %d", i, af.Index, i)
		}
		if af.Finding != expected[i] {
			return 0, 0, gate5Platform{}, nil, fmt.Errorf("audited[%d] finding mismatch: got %s, want %s",
				i, FormatSampledFinding(i, af.Finding), FormatSampledFinding(i, expected[i]))
		}
		labels[i] = af.Label
	}
	return totalFindings, totalLOC, platform, labels, nil
}

// ComputeGate5SummaryFromReports validates that seed equals DefaultGate5Seed,
// that every report in reports is a Gate-5a-conforming default-mode, non-test,
// non-generated Report (with default DisableNoLint=false, empty TrustedTypes,
// and consistent non-empty GOOS/GOARCH/GoVersion), that the report set covers
// every repository in DefaultManifest() exactly (matching each repo's pinned
// Commit and normalized Packages, with no missing or unknown repos),
// that audited covers strictly either min(DefaultGate5SampleSize, total) or the
// full population total, verifies that audited matches the expected sample
// 1-to-1 in exact seeded order (Index, Repo, File, Line, Col, Category,
// Message), and delegates to ComputeGate5Summary using the totals summed
// directly from reports while recording Seed, GOOS, GOARCH, and GoVersion.
func ComputeGate5SummaryFromReports(reports []*Report, seed uint64, audited []AuditedFinding) (Gate5Summary, error) {
	totalFindings, totalLOC, platform, labels, err := validateAuditedReports(
		reports, false, seed, DefaultGate5Seed, "DefaultGate5Seed", DefaultGate5SampleSize, "Gate 5a", audited,
	)
	if err != nil {
		return Gate5Summary{}, err
	}
	summary, err := ComputeGate5Summary(totalFindings, totalLOC, labels)
	if err != nil {
		return Gate5Summary{}, err
	}
	summary.FromValidatedReports = true
	summary.Seed = seed
	summary.GOOS = platform.goos
	summary.GOARCH = platform.goarch
	summary.CGOEnabled = platform.cgoEnabled
	summary.GoVersion = platform.goVersion
	return summary, nil
}

// ComputeGate5bSummaryFromReports validates that seed equals Gate5bSampleSeed,
// that every report in reports is a Gate-5b-conforming strict-mode, non-test,
// non-generated Report matching DefaultManifest() exactly, verifies audited
// 1-to-1 against the deterministic PCG Fisher-Yates sample of size
// min(Gate5bSampleSize, total) or full population total, and delegates to
// ComputeGate5bSummary while recording Seed, GOOS, GOARCH, CGOEnabled, and GoVersion.
func ComputeGate5bSummaryFromReports(reports []*Report, seed uint64, audited []AuditedFinding) (Gate5bSummary, error) {
	totalFindings, totalLOC, platform, labels, err := validateAuditedReports(
		reports, true, seed, Gate5bSampleSeed, "Gate5bSampleSeed", Gate5bSampleSize, "Gate 5b", audited,
	)
	if err != nil {
		return Gate5bSummary{}, err
	}
	summary, err := ComputeGate5bSummary(totalFindings, totalLOC, labels)
	if err != nil {
		return Gate5bSummary{}, err
	}
	summary.FromValidatedReports = true
	summary.Seed = seed
	summary.GOOS = platform.goos
	summary.GOARCH = platform.goarch
	summary.CGOEnabled = platform.cgoEnabled
	summary.GoVersion = platform.goVersion
	return summary, nil
}

func formatPassFail(ok bool) string {
	if ok {
		return "PASS"
	}
	return "FAIL"
}

// FormatGate5Summary renders a concise, deterministic text summary of s (Gate 5a).
func FormatGate5Summary(s Gate5Summary) string {
	var b strings.Builder
	fmt.Fprintf(&b, "Gate 5a Audit Summary: sampled=%d / total=%d findings | Non-empty LOC=%d (%.2f KLOC)\n",
		s.SampleSize, s.TotalFindings, s.NonEmptyLOC, float64(s.NonEmptyLOC)/1000.0)
	if s.Seed != 0 || s.GOOS != "" || s.GOARCH != "" || s.GoVersion != "" {
		fmt.Fprintf(&b, "Audit inputs: seed=%d | platform=%s/%s (%s)\n",
			s.Seed, s.GOOS, s.GOARCH, s.GoVersion)
	}
	fmt.Fprintf(&b, "Labels: accepted=%d, policy-noise=%d, known-limitation=%d, factually-wrong=%d\n",
		s.Counts[AuditAccepted],
		s.Counts[AuditPolicyNoise],
		s.Counts[AuditKnownLimitation],
		s.Counts[AuditFactuallyWrong])
	fmt.Fprintf(&b, "Acceptance rate: %.2f%% (threshold >= %.2f%%)\n",
		s.AcceptanceRate*100.0, Gate5MinAcceptanceRate*100.0)
	fmt.Fprintf(&b, "Estimated suppressions/KLOC: %.2f (threshold <= %.2f)\n",
		s.EstimatedSuppressionsPerKLOC, Gate5MaxSuppressionsPerKLOC)
	fmt.Fprintf(&b, "Gate 5a factually-wrong == 0: %s | Gate 5a (acceptance & suppressions/KLOC): %s\n",
		formatPassFail(s.FactuallyWrongZero), formatPassFail(s.Gate5Pass))
	return b.String()
}

// FormatGate5bSummary renders a concise, deterministic text summary of s (Gate 5b).
func FormatGate5bSummary(s Gate5bSummary) string {
	var b strings.Builder
	fmt.Fprintf(&b, "Gate 5b (-strict) Audit Summary: sampled=%d / total=%d findings | Non-empty LOC=%d (%.2f KLOC)\n",
		s.SampleSize, s.TotalFindings, s.NonEmptyLOC, float64(s.NonEmptyLOC)/1000.0)
	if s.Seed != 0 || s.GOOS != "" || s.GOARCH != "" || s.GoVersion != "" {
		fmt.Fprintf(&b, "Audit inputs: seed=%d | platform=%s/%s (%s)\n",
			s.Seed, s.GOOS, s.GOARCH, s.GoVersion)
	}
	fmt.Fprintf(&b, "Labels: accepted=%d, policy-noise=%d, known-limitation=%d, factually-wrong=%d\n",
		s.Counts[AuditAccepted],
		s.Counts[AuditPolicyNoise],
		s.Counts[AuditKnownLimitation],
		s.Counts[AuditFactuallyWrong])
	fmt.Fprintf(&b, "Gate 5b factually-wrong == 0: %s\n", formatPassFail(s.FactuallyWrongZero))
	return b.String()
}

// FormatGate1Verdict renders a concise, deterministic text summary of v.
func FormatGate1Verdict(v Gate1Verdict) string {
	inputs := formatPassFail(v.InputsMatch)
	if !v.InputsMatch && v.MismatchReason != "" {
		inputs = fmt.Sprintf("FAIL (%s)", v.MismatchReason)
	}
	return fmt.Sprintf("Gate 1 (factually-wrong == 0 across fixtures, Gate 5a, Gate 5b): %s (fixtures=%s, gate5a=%s, gate5b=%s, inputs=%s)\n",
		formatPassFail(v.Pass), formatPassFail(v.FixturesPass), formatPassFail(v.Gate5aPass), formatPassFail(v.Gate5bPass), inputs)
}
