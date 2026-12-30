// Package golangci registers nilguard as a golangci-lint v2 module plugin.
package golangci

import (
	"fmt"

	"github.com/HMetcalfeW/nilguard"
	"github.com/golangci/plugin-module-register/register"
	"golang.org/x/tools/go/analysis"
)

func init() {
	register.Plugin("nilguard", New)
}

var _ register.LinterPlugin = (*nilguardPlugin)(nil)

type nilguardPlugin struct {
	cfg nilguard.Config
}

// rawSettings mirrors nilguard.Config with pointer fields so omitted keys keep
// their nilguard.DefaultConfig() values instead of being overwritten by zeros.
type rawSettings struct {
	ExcludeTests     *bool `json:"exclude-tests"`
	IncludeGenerated *bool `json:"include-generated"`
	Strict           *bool `json:"strict"`
	// DisableNoLint is accepted for schema compatibility with nilguard.Config,
	// then forced to true so golangci-lint manages //nolint directives natively.
	DisableNoLint *bool     `json:"disable-nolint"`
	TrustedTypes  *[]string `json:"trusted-types"`
}

func applySettings(base nilguard.Config, raw rawSettings) nilguard.Config {
	if raw.ExcludeTests != nil {
		base.ExcludeTests = *raw.ExcludeTests
	}
	if raw.IncludeGenerated != nil {
		base.IncludeGenerated = *raw.IncludeGenerated
	}
	if raw.Strict != nil {
		base.Strict = *raw.Strict
	}
	if raw.TrustedTypes != nil {
		base.TrustedTypes = *raw.TrustedTypes
	}
	return base
}

// New constructs a golangci-lint v2 module plugin from raw YAML/JSON settings.
func New(settings any) (register.LinterPlugin, error) {
	cfg := nilguard.DefaultConfig()
	if settings != nil {
		raw, err := register.DecodeSettings[rawSettings](settings)
		if err != nil {
			return nil, fmt.Errorf("nilguard plugin: %w", err)
		}
		cfg = applySettings(cfg, raw)
	}

	// golangci-lint handles //nolint:nilguard natively; disabling internal
	// filtering ensures nolintlint does not falsely report valid nilguard
	// directives as unused.
	cfg.DisableNoLint = true

	if err := cfg.Validate(); err != nil {
		return nil, fmt.Errorf("nilguard plugin: %w", err)
	}
	return &nilguardPlugin{cfg: cfg}, nil
}

// BuildAnalyzers returns the configured nilguard analysis pass.
func (p *nilguardPlugin) BuildAnalyzers() ([]*analysis.Analyzer, error) {
	a, err := nilguard.NewAnalyzer(p.cfg)
	if err != nil {
		return nil, err
	}
	return []*analysis.Analyzer{a}, nil
}

// GetLoadMode reports that nilguard requires full Go type information.
func (p *nilguardPlugin) GetLoadMode() string {
	return register.LoadModeTypesInfo
}
