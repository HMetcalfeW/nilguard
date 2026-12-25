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
	// Strict is a reserved configuration knob parsed and validated in this
	// package for enforcement by the upcoming v0.2.0 flow/policy passes. It
	// currently has no effect on analysis behavior.
	Strict bool `mapstructure:"strict" yaml:"strict" json:"strict"`
	// DisableNoLint disables built-in //nolint:nilguard suppression so host
	// drivers such as golangci-lint can manage suppression directives.
	DisableNoLint bool `mapstructure:"disable-nolint" yaml:"disable-nolint" json:"disable-nolint"`
	// TrustedTypes is a reserved configuration knob parsed and validated in this
	// package for enforcement by the upcoming v0.2.0 flow/policy passes. It
	// currently has no effect on analysis behavior.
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
