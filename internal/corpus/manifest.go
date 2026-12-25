package corpus

import (
	"fmt"
	"slices"
	"strings"
)

// Domain identifiers for the curated open-source corpus.
const (
	DomainHTTPSQL       = "http-sql"
	DomainGRPCProtobuf  = "grpc-protobuf"
	DomainK8sController = "k8s-controller"
	DomainCLI           = "cli"
)

// RepoSpec identifies a pinned open-source Go repository and target package
// patterns used for corpus evaluation and regression diffing.
type RepoSpec struct {
	Name     string
	Module   string
	URL      string
	Commit   string
	Domain   string
	Packages []string
}

var defaultManifest = []RepoSpec{
	{
		Name:     "chi",
		Module:   "github.com/go-chi/chi/v5",
		URL:      "https://github.com/go-chi/chi.git",
		Commit:   "v5.2.1",
		Domain:   DomainHTTPSQL,
		Packages: []string{"./..."},
	},
	{
		Name:     "pgx",
		Module:   "github.com/jackc/pgx/v5",
		URL:      "https://github.com/jackc/pgx.git",
		Commit:   "v5.7.2",
		Domain:   DomainHTTPSQL,
		Packages: []string{"./pgconn", "./pgtype", "./pgxpool"},
	},
	{
		Name:     "connect-go",
		Module:   "connectrpc.com/connect",
		URL:      "https://github.com/connectrpc/connect-go.git",
		Commit:   "v1.18.1",
		Domain:   DomainGRPCProtobuf,
		Packages: []string{"./..."},
	},
	{
		Name:     "controller-runtime",
		Module:   "sigs.k8s.io/controller-runtime",
		URL:      "https://github.com/kubernetes-sigs/controller-runtime.git",
		Commit:   "v0.20.4",
		Domain:   DomainK8sController,
		Packages: []string{"./pkg/..."},
	},
	{
		Name:     "cobra",
		Module:   "github.com/spf13/cobra",
		URL:      "https://github.com/spf13/cobra.git",
		Commit:   "v1.9.1",
		Domain:   DomainCLI,
		Packages: []string{"."},
	},
}

// DefaultManifest returns a copy of the curated pinned open-source corpus
// covering HTTP/SQL, gRPC/Protobuf, Kubernetes controllers, and CLI domains.
func DefaultManifest() []RepoSpec {
	out := make([]RepoSpec, len(defaultManifest))
	for i, spec := range defaultManifest {
		spec.Packages = slices.Clone(spec.Packages)
		out[i] = spec
	}
	return out
}

// ValidateManifest checks that specs contains at least one valid, uniquely
// named, pinned repository specification.
func ValidateManifest(specs []RepoSpec) error {
	if len(specs) == 0 {
		return fmt.Errorf("corpus manifest: must contain at least one repo")
	}

	seen := make(map[string]struct{}, len(specs))
	for i, spec := range specs {
		if err := validateRepoSpec(i, spec); err != nil {
			return err
		}
		name := strings.TrimSpace(spec.Name)
		if _, dup := seen[name]; dup {
			return fmt.Errorf("corpus manifest[%d]: duplicate repo name %q", i, name)
		}
		seen[name] = struct{}{}
	}
	return nil
}

func validateRepoSpec(idx int, spec RepoSpec) error {
	if strings.TrimSpace(spec.Name) == "" {
		return fmt.Errorf("corpus manifest[%d]: name must not be empty", idx)
	}
	if strings.TrimSpace(spec.Module) == "" {
		return fmt.Errorf("corpus manifest[%d] (%s): module must not be empty", idx, spec.Name)
	}
	if strings.TrimSpace(spec.URL) == "" {
		return fmt.Errorf("corpus manifest[%d] (%s): url must not be empty", idx, spec.Name)
	}
	commit := strings.TrimSpace(spec.Commit)
	if commit == "" {
		return fmt.Errorf("corpus manifest[%d] (%s): commit must not be empty", idx, spec.Name)
	}
	if isFloatingRef(commit) {
		return fmt.Errorf("corpus manifest[%d] (%s): commit %q must be a pinned tag or revision", idx, spec.Name, commit)
	}
	if strings.TrimSpace(spec.Domain) == "" {
		return fmt.Errorf("corpus manifest[%d] (%s): domain must not be empty", idx, spec.Name)
	}
	if len(spec.Packages) == 0 {
		return fmt.Errorf("corpus manifest[%d] (%s): packages must not be empty", idx, spec.Name)
	}
	for j, pkg := range spec.Packages {
		if strings.TrimSpace(pkg) == "" {
			return fmt.Errorf("corpus manifest[%d] (%s): packages[%d] must not be empty", idx, spec.Name, j)
		}
	}
	return nil
}

func isFloatingRef(ref string) bool {
	switch strings.ToLower(ref) {
	case "head", "main", "master", "latest":
		return true
	default:
		return false
	}
}
