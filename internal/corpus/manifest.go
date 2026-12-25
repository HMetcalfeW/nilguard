package corpus

import (
	"fmt"
	"os"
	"os/exec"
	"regexp"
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

var (
	commitSHAPattern = regexp.MustCompile(`^[0-9a-f]{40}$`)
	semverTagPattern = regexp.MustCompile(`^v(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)(?:-[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*)?(?:\+[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*)?$`)
)

// RepoSpec identifies a pinned open-source Go repository and target package
// patterns used for corpus evaluation and regression diffing.
//
// Commit must be either a 40-character lowercase hex SHA or an immutable semver
// release tag (vX.Y.Z). Tag optionally records the human-readable semver tag
// associated with Commit.
type RepoSpec struct {
	Name     string
	Module   string
	URL      string
	Tag      string
	Commit   string
	Domain   string
	Packages []string
}

var defaultManifest = []RepoSpec{
	{
		Name:     "chi",
		Module:   "github.com/go-chi/chi/v5",
		URL:      "https://github.com/go-chi/chi.git",
		Tag:      "v5.2.1",
		Commit:   "v5.2.1",
		Domain:   DomainHTTPSQL,
		Packages: []string{"./..."},
	},
	{
		Name:     "pgx",
		Module:   "github.com/jackc/pgx/v5",
		URL:      "https://github.com/jackc/pgx.git",
		Tag:      "v5.7.2",
		Commit:   "v5.7.2",
		Domain:   DomainHTTPSQL,
		Packages: []string{"./pgconn", "./pgtype", "./pgxpool"},
	},
	{
		Name:     "connect-go",
		Module:   "connectrpc.com/connect",
		URL:      "https://github.com/connectrpc/connect-go.git",
		Tag:      "v1.18.1",
		Commit:   "v1.18.1",
		Domain:   DomainGRPCProtobuf,
		Packages: []string{"./..."},
	},
	{
		Name:     "controller-runtime",
		Module:   "sigs.k8s.io/controller-runtime",
		URL:      "https://github.com/kubernetes-sigs/controller-runtime.git",
		Tag:      "v0.20.4",
		Commit:   "v0.20.4",
		Domain:   DomainK8sController,
		Packages: []string{"./pkg/..."},
	},
	{
		Name:     "cobra",
		Module:   "github.com/spf13/cobra",
		URL:      "https://github.com/spf13/cobra.git",
		Tag:      "v1.9.1",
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
	if err := validateRepoPin(spec); err != nil {
		return fmt.Errorf("corpus manifest[%d] (%s): %w", idx, spec.Name, err)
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

func validateRepoPin(spec RepoSpec) error {
	commit := strings.TrimSpace(spec.Commit)
	if commit == "" {
		return fmt.Errorf("commit must not be empty")
	}
	if !isPinnedCommit(commit) {
		return fmt.Errorf("commit %q must be a 40-char hex SHA or pinned semver tag (vX.Y.Z)", commit)
	}
	tag := strings.TrimSpace(spec.Tag)
	if tag != "" {
		if !semverTagPattern.MatchString(tag) {
			return fmt.Errorf("tag %q must be a pinned semver tag (vX.Y.Z)", tag)
		}
		if !commitSHAPattern.MatchString(commit) && tag != commit {
			return fmt.Errorf("tag %q does not match commit tag %q", tag, commit)
		}
	}
	return nil
}

func isPinnedCommit(ref string) bool {
	return commitSHAPattern.MatchString(ref) || semverTagPattern.MatchString(ref)
}

var repoScopedGitEnvVars = map[string]bool{
	"GIT_DIR":                          true,
	"GIT_WORK_TREE":                    true,
	"GIT_INDEX_FILE":                   true,
	"GIT_COMMON_DIR":                   true,
	"GIT_OBJECT_DIRECTORY":             true,
	"GIT_ALTERNATE_OBJECT_DIRECTORIES": true,
}

func cleanGitEnv() []string {
	env := os.Environ()
	out := make([]string, 0, len(env))
	for _, kv := range env {
		key, _, found := strings.Cut(kv, "=")
		if found && repoScopedGitEnvVars[key] {
			continue
		}
		out = append(out, kv)
	}
	return out
}

// VerifyRepoPin checks that repoDir is a clean local git repository whose HEAD
// commit matches spec.Commit (either an exact 40-char hex SHA or the commit
// referenced by the pinned semver tag).
func VerifyRepoPin(repoDir string, spec RepoSpec) error {
	resolvedDir, err := resolveDir(repoDir)
	if err != nil {
		return fmt.Errorf("verify pin for %s: %w", spec.Name, err)
	}
	if err := validateRepoPin(spec); err != nil {
		return fmt.Errorf("verify pin for %s: %w", spec.Name, err)
	}

	headSHA, err := gitRevParse(resolvedDir, "HEAD^{commit}")
	if err != nil {
		return fmt.Errorf("verify pin for %s in %s: resolve HEAD: %w", spec.Name, repoDir, err)
	}

	commit := strings.TrimSpace(spec.Commit)
	tag := strings.TrimSpace(spec.Tag)

	if commitSHAPattern.MatchString(commit) {
		if headSHA != commit {
			return fmt.Errorf("verify pin for %s: HEAD is %s, want commit %s", spec.Name, headSHA, commit)
		}
		if tag != "" {
			if tagSHA, tagErr := gitRevParse(resolvedDir, "refs/tags/"+tag+"^{commit}"); tagErr == nil && tagSHA != headSHA {
				return fmt.Errorf("verify pin for %s: tag %s resolves to %s, want %s", spec.Name, tag, tagSHA, headSHA)
			}
		}
	} else {
		tagSHA, err := gitRevParse(resolvedDir, "refs/tags/"+commit+"^{commit}")
		if err != nil {
			return fmt.Errorf("verify pin for %s: resolve tag %q: %w", spec.Name, commit, err)
		}
		if headSHA != tagSHA {
			return fmt.Errorf("verify pin for %s: HEAD is %s, want tag %s (%s)", spec.Name, headSHA, commit, tagSHA)
		}
	}

	statusOut, err := runGitCommand(resolvedDir, "status", "--porcelain")
	if err != nil {
		return fmt.Errorf("verify pin for %s in %s: check worktree status: %w", spec.Name, repoDir, err)
	}
	if strings.TrimSpace(statusOut) != "" {
		return fmt.Errorf("verify pin for %s in %s: working tree is dirty", spec.Name, repoDir)
	}
	return nil
}

func gitRevParse(repoDir, rev string) (string, error) {
	out, err := runGitCommand(repoDir, "rev-parse", "--verify", "--quiet", rev)
	if err != nil {
		return "", err
	}
	sha := strings.TrimSpace(out)
	if !commitSHAPattern.MatchString(sha) {
		return "", fmt.Errorf("git rev-parse %s returned invalid commit SHA %q", rev, sha)
	}
	return sha, nil
}

func runGitCommand(repoDir string, args ...string) (string, error) {
	fullArgs := append([]string{"-C", repoDir}, args...)
	cmd := exec.Command("git", fullArgs...)
	cmd.Env = cleanGitEnv()
	out, err := cmd.CombinedOutput()
	if err != nil {
		msg := strings.TrimSpace(string(out))
		if msg != "" {
			return "", fmt.Errorf("git %s: %w (%s)", strings.Join(args, " "), err, msg)
		}
		return "", fmt.Errorf("git %s: %w", strings.Join(args, " "), err)
	}
	return string(out), nil
}
