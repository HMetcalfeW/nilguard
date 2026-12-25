// Package nilguard provides the public Go analysis pass for enforcing defensive
// nil checks before pointer dereferences.
package nilguard

import (
	"fmt"

	"github.com/HMetcalfeW/nilguard/internal/analyzer"
	"golang.org/x/tools/go/analysis"
)

// Rule category identifiers emitted on analysis.Diagnostic.Category.
const (
	// CategoryUnguardedPointer identifies an unguarded direct pointer dereference,
	// field selection, or method call.
	CategoryUnguardedPointer = analyzer.CategoryUnguardedPointer
	// CategoryUnguardedPath identifies an unguarded multi-hop pointer path.
	CategoryUnguardedPath = analyzer.CategoryUnguardedPath
	// CategoryNilMapWrite identifies a write to a potentially nil map.
	CategoryNilMapWrite = analyzer.CategoryNilMapWrite
	// CategoryIncompleteGuard identifies a pointer whose nil check does not
	// dominate all dereference paths.
	CategoryIncompleteGuard = analyzer.CategoryIncompleteGuard

	// DocURL links to the nilguard policy and diagnostic documentation.
	DocURL = analyzer.DocURL
)

// Analyzer is the default nilguard analysis pass for singlechecker and multichecker.
var Analyzer = mustNewDefaultAnalyzer()

// NewAnalyzer validates cfg and returns a fresh *analysis.Analyzer with its own
// isolated configuration and CLI flags.
func NewAnalyzer(cfg Config) (*analysis.Analyzer, error) {
	if err := cfg.Validate(); err != nil {
		return nil, err
	}
	return analyzer.NewAnalyzer(cfg.toInternal()), nil
}

func mustNewDefaultAnalyzer() *analysis.Analyzer {
	a, err := NewAnalyzer(DefaultConfig())
	if err != nil {
		panic(fmt.Sprintf("nilguard: invalid default config: %v", err))
	}
	return a
}
