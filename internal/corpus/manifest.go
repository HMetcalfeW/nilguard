package corpus

import (
	"bytes"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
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
// Commit must be a 40-character lowercase hex SHA so pins cannot drift if a
// remote tag is moved. Tag optionally records the human-readable semver tag
// (vX.Y.Z) associated with Commit.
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
		Commit:   "71307f9b7e4e9527638bc951c42b782cd1560331",
		Domain:   DomainHTTPSQL,
		Packages: []string{"./..."},
	},
	{
		Name:     "pgx",
		Module:   "github.com/jackc/pgx/v5",
		URL:      "https://github.com/jackc/pgx.git",
		Tag:      "v5.7.2",
		Commit:   "24fbe353ed5c3f53d379b3ae370229a5638a2868",
		Domain:   DomainHTTPSQL,
		Packages: []string{"./pgconn", "./pgtype", "./pgxpool"},
	},
	{
		Name:     "connect-go",
		Module:   "connectrpc.com/connect",
		URL:      "https://github.com/connectrpc/connect-go.git",
		Tag:      "v1.18.1",
		Commit:   "46c8b00cab4b55c06a7c8f76fdcd6ca8d20e8629",
		Domain:   DomainGRPCProtobuf,
		Packages: []string{"./..."},
	},
	{
		Name:     "controller-runtime",
		Module:   "sigs.k8s.io/controller-runtime",
		URL:      "https://github.com/kubernetes-sigs/controller-runtime.git",
		Tag:      "v0.20.4",
		Commit:   "0f7927c52ef41f261195054ec7f01902357e2c33",
		Domain:   DomainK8sController,
		Packages: []string{"./pkg/..."},
	},
	{
		Name:     "cobra",
		Module:   "github.com/spf13/cobra",
		URL:      "https://github.com/spf13/cobra.git",
		Tag:      "v1.9.1",
		Commit:   "40b5bc1437a564fc795d388b23835e84f54cd1d1",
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
	if !commitSHAPattern.MatchString(commit) {
		return fmt.Errorf("commit %q must be a 40-char lowercase hex SHA", commit)
	}
	tag := strings.TrimSpace(spec.Tag)
	if tag != "" && !semverTagPattern.MatchString(tag) {
		return fmt.Errorf("tag %q must be a pinned semver tag (vX.Y.Z)", tag)
	}
	return nil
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
	return buildCleanGitEnv(os.Environ())
}

func buildCleanGitEnv(env []string) []string {
	out := make([]string, 0, len(env)+5)
	for _, kv := range env {
		key, _, found := strings.Cut(kv, "=")
		if !found {
			out = append(out, kv)
			continue
		}
		if repoScopedGitEnvVars[key] ||
			key == "GIT_CONFIG" ||
			strings.HasPrefix(key, "GIT_CONFIG_") ||
			key == "GIT_OPTIONAL_LOCKS" ||
			key == "GIT_NO_REPLACE_OBJECTS" ||
			key == "GIT_NO_LAZY_FETCH" {
			continue
		}
		out = append(out, kv)
	}
	out = append(out,
		"GIT_OPTIONAL_LOCKS=0",
		"GIT_NO_REPLACE_OBJECTS=1",
		"GIT_NO_LAZY_FETCH=1",
		"GIT_CONFIG_NOSYSTEM=1",
		"GIT_CONFIG_GLOBAL="+os.DevNull,
	)
	return out
}

// VerifyRepoPin checks that repoDir is a clean local git repository whose HEAD
// commit matches spec.Commit (an exact 40-char lowercase hex SHA) and, if
// spec.Tag exists locally, that the tag resolves to the same commit.
func VerifyRepoPin(repoDir string, spec RepoSpec) error {
	resolvedDir, err := resolveDir(repoDir)
	if err != nil {
		return fmt.Errorf("verify pin for %s: %w", spec.Name, err)
	}
	if err := validateRepoPin(spec); err != nil {
		return fmt.Errorf("verify pin for %s: %w", spec.Name, err)
	}

	if err := checkCleanLocalGitConfig(resolvedDir, repoDir, spec.Name); err != nil {
		return err
	}
	if err := checkGitWorktreeRoot(resolvedDir, repoDir, spec.Name); err != nil {
		return err
	}

	headSHA, err := gitRevParse(resolvedDir, "HEAD^{commit}")
	if err != nil {
		return fmt.Errorf("verify pin for %s in %s: resolve HEAD: %w", spec.Name, repoDir, err)
	}

	commit := strings.TrimSpace(spec.Commit)
	if headSHA != commit {
		return fmt.Errorf("verify pin for %s: HEAD is %s, want commit %s", spec.Name, headSHA, commit)
	}
	if tag := strings.TrimSpace(spec.Tag); tag != "" {
		if tagSHA, tagErr := gitRevParse(resolvedDir, "refs/tags/"+tag+"^{commit}"); tagErr == nil && tagSHA != headSHA {
			return fmt.Errorf("verify pin for %s: tag %s resolves to %s, want %s", spec.Name, tag, tagSHA, headSHA)
		}
	}

	stageOut, err := runGitCommand(resolvedDir, "ls-files", "-s", "-z")
	if err != nil {
		return fmt.Errorf("verify pin for %s in %s: check index entries: %w", spec.Name, repoDir, err)
	}
	if err := checkNoGitlinks(repoDir, spec.Name, stageOut); err != nil {
		return err
	}

	statusOut, err := runGitCommand(resolvedDir, "status", "--porcelain", "-z", "--untracked-files=all", "--ignored", "--ignore-submodules=all")
	if err != nil {
		return fmt.Errorf("verify pin for %s in %s: check worktree status: %w", spec.Name, repoDir, err)
	}
	if err := checkCleanGitStatus(resolvedDir, repoDir, spec.Name, statusOut); err != nil {
		return err
	}

	lsOut, err := runGitCommand(resolvedDir, "ls-files", "-v", "-z")
	if err != nil {
		return fmt.Errorf("verify pin for %s in %s: check index flags: %w", spec.Name, repoDir, err)
	}
	return checkCleanGitIndexFlags(repoDir, spec.Name, lsOut)
}

func checkGitWorktreeRoot(resolvedDir, repoDir, specName string) error {
	topOut, err := runGitCommand(resolvedDir, "rev-parse", "--show-toplevel")
	if err != nil {
		return fmt.Errorf("verify pin for %s in %s: resolve git worktree root: %w", specName, repoDir, err)
	}
	top := strings.TrimSpace(topOut)
	if top == "" {
		return fmt.Errorf("verify pin for %s in %s: git worktree root is empty", specName, repoDir)
	}
	resolvedTop := filepath.Clean(top)
	if evalTop, evalErr := filepath.EvalSymlinks(resolvedTop); evalErr == nil {
		resolvedTop = filepath.Clean(evalTop)
	}
	if resolvedTop != filepath.Clean(resolvedDir) {
		return fmt.Errorf("verify pin for %s in %s: path is not the git worktree root (toplevel is %s)", specName, repoDir, resolvedTop)
	}
	return nil
}

func checkCleanLocalGitConfig(resolvedDir, repoDir, specName string) error {
	cfgOut, err := runGitCommand(resolvedDir, "config", "--local", "--no-includes", "--list", "-z")
	if err != nil {
		return fmt.Errorf("verify pin for %s in %s: inspect local git config: %w", specName, repoDir, err)
	}
	for _, entry := range strings.Split(cfgOut, "\x00") {
		if entry == "" {
			continue
		}
		key, _, _ := strings.Cut(entry, "\n")
		if isDangerousLocalGitConfigKey(key) {
			return fmt.Errorf("verify pin for %s in %s: disallowed local git config key %q", specName, repoDir, key)
		}
	}
	return nil
}

func isDangerousLocalGitConfigKey(rawKey string) bool {
	key := strings.ToLower(strings.TrimSpace(rawKey))
	if key == "" {
		return false
	}
	switch key {
	case "core.worktree", "core.fsmonitor", "core.sshcommand", "core.pager",
		"core.trustctime", "core.checkstat",
		"extensions.partialclone", "extensions.worktreeconfig":
		return true
	}
	for _, prefix := range []string{
		"filter.",
		"diff.",
		"merge.",
		"credential.",
		"include.",
		"includeif.",
		"submodule.",
	} {
		if strings.HasPrefix(key, prefix) {
			return true
		}
	}
	return strings.HasPrefix(key, "remote.") && strings.HasSuffix(key, ".promisor")
}

func checkNoGitlinks(repoDir, specName, stageOut string) error {
	for _, entry := range strings.Split(stageOut, "\x00") {
		if entry == "" {
			continue
		}
		if strings.HasPrefix(entry, "160000 ") {
			relPath := entry
			if _, path, ok := strings.Cut(entry, "\t"); ok {
				relPath = path
			}
			return fmt.Errorf("verify pin for %s in %s: disallowed gitlink/submodule entry %q", specName, repoDir, relPath)
		}
	}
	return nil
}

func checkCleanGitIndexFlags(repoDir, specName, lsOut string) error {
	for _, entry := range strings.Split(lsOut, "\x00") {
		if entry == "" {
			continue
		}
		if !strings.HasPrefix(entry, "H ") {
			relPath := entry
			if len(entry) > 2 {
				relPath = entry[2:]
			}
			return fmt.Errorf("verify pin for %s in %s: tracked file %q has non-standard index flag %q", specName, repoDir, relPath, entry[:1])
		}
	}
	return nil
}

func checkCleanGitStatus(resolvedDir, repoDir, specName, statusOut string) error {
	for _, entry := range strings.Split(statusOut, "\x00") {
		if entry == "" {
			continue
		}
		if !strings.HasPrefix(entry, "!! ") {
			return fmt.Errorf("verify pin for %s in %s: working tree is dirty", specName, repoDir)
		}
		relPath := entry[3:]
		if dirty, err := ignoredPathAffectsGoBuild(resolvedDir, relPath); err != nil {
			return fmt.Errorf("verify pin for %s in %s: inspect ignored path %q: %w", specName, repoDir, relPath, err)
		} else if dirty {
			return fmt.Errorf("verify pin for %s in %s: ignored Go build file %q makes working tree dirty", specName, repoDir, relPath)
		}
	}
	return nil
}

func ignoredPathAffectsGoBuild(rootDir, relPath string) (bool, error) {
	if isGoBuildAffectingPath(relPath) {
		return true, nil
	}
	if !strings.HasSuffix(relPath, "/") {
		return false, nil
	}
	dirPath := filepath.Join(rootDir, filepath.FromSlash(relPath))
	found := false
	err := filepath.WalkDir(dirPath, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if !d.IsDir() && isGoBuildAffectingPath(path) {
			found = true
			return fs.SkipAll
		}
		return nil
	})
	return found, err
}

func isGoBuildAffectingPath(path string) bool {
	base := filepath.Base(strings.TrimSuffix(path, "/"))
	return strings.HasSuffix(base, ".go") ||
		base == "go.mod" ||
		base == "go.sum" ||
		base == "go.work" ||
		base == "go.work.sum"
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
	fullArgs := append([]string{
		"-C", repoDir,
		"-c", "core.fsmonitor=false",
		"-c", "core.hooksPath=" + os.DevNull,
		"-c", "core.ignorecase=false",
	}, args...)
	cmd := exec.Command("git", fullArgs...)
	cmd.Env = cleanGitEnv()
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		msg := strings.TrimSpace(stderr.String())
		if msg == "" {
			msg = strings.TrimSpace(stdout.String())
		}
		if msg != "" {
			return "", fmt.Errorf("git %s: %w (%s)", strings.Join(args, " "), err, msg)
		}
		return "", fmt.Errorf("git %s: %w", strings.Join(args, " "), err)
	}
	return stdout.String(), nil
}
