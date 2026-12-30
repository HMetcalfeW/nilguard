package nilguard

import (
	"fmt"
	"strings"

	"github.com/HMetcalfeW/nilguard/internal/analyzer"
)

// Config configures the nilguard static analyzer.
type Config struct {
	// ExcludeTests excludes *_test.go files from analysis when true.
	ExcludeTests bool `mapstructure:"exclude-tests" yaml:"exclude-tests" json:"exclude-tests"`
	// IncludeGenerated analyzes generated files (detected via ast.IsGenerated)
	// when true. By default, generated files are skipped while handwritten code
	// mapped via //line directives in cmd/cgo *.cgo1.go files is still analyzed.
	IncludeGenerated bool `mapstructure:"include-generated" yaml:"include-generated" json:"include-generated"`
	// Strict enables strict nil-check mode, reporting all unguarded pointer
	// dereferences and map writes (including unexported/closure parameters,
	// method receivers, struct fields, container elements, single-result calls,
	// channel receives, and after comma-ok lookups or type assertions) unless
	// exempted by TrustedTypes without local nil-evidence.
	Strict bool `mapstructure:"strict" yaml:"strict" json:"strict"`
	// DisableNoLint disables built-in //nolint:nilguard suppression so host
	// drivers such as golangci-lint can manage suppression directives.
	DisableNoLint bool `mapstructure:"disable-nolint" yaml:"disable-nolint" json:"disable-nolint"`
	// TrustedTypes lists additional pointer types (unioned with built-in defaults
	// *net/http.Request, including (*net/http.Request).URL, and
	// *testing.{T,B,F,M,PB}) that are trusted without nil checks in both default
	// and -strict modes unless local nil-evidence applies.
	//
	// Entries must use Go pointer type notation *pkg/path.Type (for example,
	// "*net/http.Request", "*testing.M", or "*pkg.Type").
	TrustedTypes []string `mapstructure:"trusted-types" yaml:"trusted-types" json:"trusted-types"`
}

// DefaultConfig returns the default nilguard configuration.
func DefaultConfig() Config {
	return Config{}
}

// Validate reports an error if c contains invalid configuration values.
func (c Config) Validate() error {
	for i, t := range c.TrustedTypes {
		if err := analyzer.ValidateTrustedType(t); err != nil {
			return fmt.Errorf("trusted-types[%d]: %w", i, err)
		}
	}
	return nil
}

func (c Config) toInternal() analyzer.Config {
	var trusted []string
	if len(c.TrustedTypes) > 0 {
		trusted = make([]string, len(c.TrustedTypes))
		for i, t := range c.TrustedTypes {
			trusted[i] = strings.TrimSpace(t)
		}
	}
	return analyzer.Config{
		ExcludeTests:     c.ExcludeTests,
		IncludeGenerated: c.IncludeGenerated,
		Strict:           c.Strict,
		DisableNoLint:    c.DisableNoLint,
		TrustedTypes:     trusted,
	}
}
