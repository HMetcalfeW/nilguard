package nilguard

import (
	"fmt"
	"strings"

	"github.com/HMetcalfeW/nilguard/internal/analyzer"
)

// Config configures the nilguard static analyzer.
type Config struct {
	ExcludeTests     bool     `mapstructure:"exclude-tests" yaml:"exclude-tests" json:"exclude-tests"`
	IncludeGenerated bool     `mapstructure:"include-generated" yaml:"include-generated" json:"include-generated"`
	Strict           bool     `mapstructure:"strict" yaml:"strict" json:"strict"`
	DisableNoLint    bool     `mapstructure:"disable-nolint" yaml:"disable-nolint" json:"disable-nolint"`
	TrustedTypes     []string `mapstructure:"trusted-types" yaml:"trusted-types" json:"trusted-types"`
}

// DefaultConfig returns the default nilguard configuration.
func DefaultConfig() Config {
	return Config{}
}

// Validate reports an error if c contains invalid configuration values.
func (c Config) Validate() error {
	for i, t := range c.TrustedTypes {
		if strings.TrimSpace(t) == "" {
			return fmt.Errorf("trusted-types[%d]: must not be empty or whitespace", i)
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
