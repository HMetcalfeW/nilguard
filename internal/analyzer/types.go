package analyzer

import "go/token"

// Rule category identifiers emitted on analysis.Diagnostic.Category.
const (
	// CategoryUnguardedPointer identifies an unguarded direct pointer dereference,
	// field selection, or method call.
	CategoryUnguardedPointer = "NG001"
	// CategoryUnguardedPath identifies an unguarded multi-hop pointer path.
	CategoryUnguardedPath = "NG002"
	// CategoryNilMapWrite identifies a write to a potentially nil map.
	CategoryNilMapWrite = "NG003"
	// CategoryIncompleteGuard identifies a pointer whose nil check does not
	// dominate all dereference paths.
	CategoryIncompleteGuard = "NG004"

	// DocURL points to the nilguard policy and diagnostic documentation.
	DocURL = "https://github.com/HMetcalfeW/nilguard/blob/main/docs/policy.md"
)

// Config holds per-instance configuration for the nilguard analyzer.
type Config struct {
	ExcludeTests     bool
	IncludeGenerated bool
	Strict           bool
	DisableNoLint    bool
	TrustedTypes     []string
}

// DefaultConfig returns the default analyzer configuration.
func DefaultConfig() Config {
	return Config{}
}

// pendingDiagnostic buffers a diagnostic so all diagnostics for a pass can be
// emitted in deterministic sorted order.
type pendingDiagnostic struct {
	file     string
	line     int
	col      int
	pos      token.Pos
	category string
	message  string
}

// fileNoLint records nilguard nolint directive line positions for a single file.
type fileNoLint struct {
	// inlineLines holds lines with any valid //nolint:nilguard directive.
	inlineLines map[int]bool
	// standaloneLines holds lines whose //nolint:nilguard directive has no Go
	// code on the same line, allowing it to suppress line+1.
	standaloneLines map[int]bool
	// standaloneGroupEnds holds the final line of each standalone comment group
	// containing a valid //nolint:nilguard directive, used for FuncLit headers.
	standaloneGroupEnds map[int]bool
}

// noLintIndex indexes valid //nolint:nilguard directives across a pass.
type noLintIndex struct {
	files map[*token.File]*fileNoLint
}

// generatedFileInfo records generated-file classification for a single file.
type generatedFileInfo struct {
	// skipByDefault is true for non-cgo generated files and dual-header cgo
	// files (generated Go code that imports "C"), which are skipped unless
	// Config.IncludeGenerated is true.
	skipByDefault bool
	// cgoRewritten is true for any file carrying a cmd/cgo generated header
	// before the package clause, enabling cgo AST handling regardless of
	// Config.IncludeGenerated.
	cgoRewritten bool
}
