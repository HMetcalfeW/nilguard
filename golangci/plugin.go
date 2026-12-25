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

// New constructs a golangci-lint v2 module plugin from raw YAML/JSON settings.
func New(settings any) (register.LinterPlugin, error) {
	cfg := nilguard.DefaultConfig()
	if settings != nil {
		decoded, err := register.DecodeSettings[nilguard.Config](settings)
		if err != nil {
			return nil, fmt.Errorf("nilguard plugin: %w", err)
		}
		cfg = decoded
	}

	// golangci-lint handles //nolint:nilguard natively; disabling internal
	// filtering ensures nolintlint does not report those directives as unused.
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
