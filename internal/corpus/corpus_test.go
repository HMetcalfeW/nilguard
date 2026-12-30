package corpus

import (
	"errors"
	"go/ast"
	"go/token"
	"go/types"
	"go/version"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/packages"
)

func TestDefaultManifestAndValidateManifest(t *testing.T) {
	t.Run("default manifest is valid and covers all four domains", func(t *testing.T) {
		specs := DefaultManifest()
		if err := ValidateManifest(specs); err != nil {
			t.Fatalf("ValidateManifest(DefaultManifest()) unexpected error: %v", err)
		}

		domains := make(map[string]bool)
		for _, spec := range specs {
			domains[spec.Domain] = true
			if spec.Tag == "" {
				t.Errorf("DefaultManifest() repo %q missing Tag", spec.Name)
			}
			if !commitSHAPattern.MatchString(spec.Commit) {
				t.Errorf("DefaultManifest() repo %q Commit = %q, want 40-char lowercase hex SHA", spec.Name, spec.Commit)
			}
		}
		for _, want := range []string{
			DomainHTTPSQL,
			DomainGRPCProtobuf,
			DomainK8sController,
			DomainCLI,
		} {
			if !domains[want] {
				t.Errorf("DefaultManifest() missing domain %q", want)
			}
		}

		// Verify DefaultManifest returns an isolated copy.
		specs[0].Name = "mutated"
		specs[0].Packages[0] = "mutated"
		fresh := DefaultManifest()
		if fresh[0].Name == "mutated" || fresh[0].Packages[0] == "mutated" {
			t.Errorf("DefaultManifest() shares backing state with caller mutation")
		}
	})

	validSpec := RepoSpec{
		Name:     "example",
		Module:   "example.com/repo",
		URL:      "https://example.com/repo.git",
		Tag:      "v1.2.3",
		Commit:   "0123456789abcdef0123456789abcdef01234567",
		Domain:   DomainCLI,
		Packages: []string{"./..."},
	}

	t.Run("accepts 40-char hex SHA with optional prerelease/build semver tags", func(t *testing.T) {
		if err := ValidateManifest([]RepoSpec{validSpec}); err != nil {
			t.Fatalf("ValidateManifest(SHA+Tag) unexpected error: %v", err)
		}

		shaNoTag := validSpec
		shaNoTag.Tag = ""
		if err := ValidateManifest([]RepoSpec{shaNoTag}); err != nil {
			t.Fatalf("ValidateManifest(SHA without Tag) unexpected error: %v", err)
		}

		for _, tag := range []string{"v1.2.3-rc.1", "v2.0.0+incompatible", "v0.1.0-alpha.1+build.42"} {
			s := validSpec
			s.Tag = tag
			if err := ValidateManifest([]RepoSpec{s}); err != nil {
				t.Errorf("ValidateManifest(%q) unexpected error: %v", tag, err)
			}
		}
	})

	tests := []struct {
		name    string
		specs   []RepoSpec
		wantErr string
	}{
		{
			name:    "empty manifest rejected",
			specs:   nil,
			wantErr: "at least one repo",
		},
		{
			name: "missing name rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Name = "  "
				return s
			}()},
			wantErr: "name must not be empty",
		},
		{
			name: "missing module rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Module = ""
				return s
			}()},
			wantErr: "module must not be empty",
		},
		{
			name: "missing url rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.URL = ""
				return s
			}()},
			wantErr: "url must not be empty",
		},
		{
			name: "missing commit rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = ""
				return s
			}()},
			wantErr: "commit must not be empty",
		},
		{
			name: "floating main ref rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "main"
				return s
			}()},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name: "floating HEAD ref rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "HEAD"
				return s
			}()},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name: "floating develop branch rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "develop"
				return s
			}()},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name: "remote tracking origin/main rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "origin/main"
				return s
			}()},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name: "branch ref refs/heads/main rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "refs/heads/main"
				return s
			}()},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name: "short commit SHA rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "deadbeef"
				return s
			}()},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name: "movable semver tag in Commit rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "v1.2.3"
				return s
			}()},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name: "uppercase commit SHA rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Commit = "0123456789ABCDEF0123456789ABCDEF01234567"
				return s
			}()},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name: "invalid Tag field rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Tag = "latest"
				return s
			}()},
			wantErr: "must be a pinned semver tag",
		},
		{
			name: "missing domain rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Domain = ""
				return s
			}()},
			wantErr: "domain must not be empty",
		},
		{
			name: "empty packages rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Packages = nil
				return s
			}()},
			wantErr: "packages must not be empty",
		},
		{
			name: "blank package entry rejected",
			specs: []RepoSpec{func() RepoSpec {
				s := validSpec
				s.Packages = []string{"./pkg", "  "}
				return s
			}()},
			wantErr: "packages[1] must not be empty",
		},
		{
			name:    "duplicate repo names rejected",
			specs:   []RepoSpec{validSpec, validSpec},
			wantErr: "duplicate repo name",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			err := ValidateManifest(tc.specs)
			if err == nil {
				t.Fatalf("ValidateManifest() = nil, want error containing %q", tc.wantErr)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Errorf("ValidateManifest() error = %q, want substring %q", err.Error(), tc.wantErr)
			}
		})
	}
}

func TestVerifyRepoPin(t *testing.T) {
	repoDir := t.TempDir()
	runGit := func(args ...string) string {
		t.Helper()
		fullArgs := append([]string{"-C", repoDir, "-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false"}, args...)
		cmd := exec.Command("git", fullArgs...)
		cmd.Env = append(cleanGitEnv(),
			"GIT_CONFIG_GLOBAL=/dev/null",
			"GIT_CONFIG_NOSYSTEM=1",
			"GIT_AUTHOR_NAME=nilguard-test",
			"GIT_AUTHOR_EMAIL=test@example.com",
			"GIT_COMMITTER_NAME=nilguard-test",
			"GIT_COMMITTER_EMAIL=test@example.com",
		)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("git %v failed: %v\n%s", args, err, string(out))
		}
		return strings.TrimSpace(string(out))
	}

	runGit("init")
	writeTestFile(t, filepath.Join(repoDir, "a.go"), "package sample\n")
	runGit("add", "a.go")
	runGit("commit", "-m", "initial")
	sha1 := runGit("rev-parse", "HEAD")
	runGit("tag", "v1.0.0")
	runGit("tag", "-a", "v1.0.1", "-m", "annotated release")

	t.Run("matches exact SHA with lightweight/annotated tags even with polluted GIT_* and GIT_CONFIG_* env vars", func(t *testing.T) {
		t.Setenv("GIT_DIR", "/nonexistent/gitdir")
		t.Setenv("GIT_WORK_TREE", "/nonexistent/worktree")
		t.Setenv("GIT_INDEX_FILE", "/nonexistent/index")
		t.Setenv("GIT_CONFIG", "/nonexistent/gitconfig")
		t.Setenv("GIT_CONFIG_GLOBAL", "/nonexistent/global")
		t.Setenv("GIT_CONFIG_SYSTEM", "/nonexistent/system")
		t.Setenv("GIT_CONFIG_NOSYSTEM", "0")
		t.Setenv("GIT_CONFIG_COUNT", "1")
		t.Setenv("GIT_CONFIG_KEY_0", "status.showUntrackedFiles")
		t.Setenv("GIT_CONFIG_VALUE_0", "no")
		t.Setenv("GIT_CONFIG_PARAMETERS", "'core.fsmonitor=false'")
		t.Setenv("GIT_OPTIONAL_LOCKS", "1")
		t.Setenv("GIT_NO_REPLACE_OBJECTS", "0")
		t.Setenv("GIT_NO_LAZY_FETCH", "0")

		cleaned := cleanGitEnv()
		wantEnv := map[string]string{
			"GIT_OPTIONAL_LOCKS":     "0",
			"GIT_NO_REPLACE_OBJECTS": "1",
			"GIT_NO_LAZY_FETCH":      "1",
			"GIT_CONFIG_NOSYSTEM":    "1",
			"GIT_CONFIG_GLOBAL":      os.DevNull,
		}
		seen := make(map[string]string)
		for _, kv := range cleaned {
			k, v, ok := strings.Cut(kv, "=")
			if !ok {
				continue
			}
			if k == "GIT_CONFIG" || k == "GIT_CONFIG_COUNT" || k == "GIT_CONFIG_KEY_0" || k == "GIT_CONFIG_VALUE_0" || k == "GIT_CONFIG_PARAMETERS" || k == "GIT_CONFIG_SYSTEM" {
				t.Errorf("cleanGitEnv() leaked %q", kv)
			}
			if _, tracked := wantEnv[k]; tracked {
				seen[k] = v
			}
		}
		for k, want := range wantEnv {
			if seen[k] != want {
				t.Errorf("cleanGitEnv() %s = %q, want %q", k, seen[k], want)
			}
		}

		for _, spec := range []RepoSpec{
			{Name: "sha-only", Commit: sha1},
			{Name: "sha-with-lightweight-tag", Tag: "v1.0.0", Commit: sha1},
			{Name: "sha-with-annotated-tag", Tag: "v1.0.1", Commit: sha1},
			{Name: "sha-with-unfetched-tag", Tag: "v9.9.9", Commit: sha1},
		} {
			if err := VerifyRepoPin(repoDir, spec); err != nil {
				t.Errorf("VerifyRepoPin(%s) unexpected error: %v", spec.Name, err)
			}
		}
	})

	t.Run("rejects assume-unchanged, skip-worktree, and disables core.fsmonitor", func(t *testing.T) {
		spec := RepoSpec{Name: "index-flag-check", Tag: "v1.0.0", Commit: sha1}

		// assume-unchanged hides modifications from git status; ls-files -v must reject it.
		runGit("update-index", "--assume-unchanged", "a.go")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), `non-standard index flag "h"`) {
			t.Errorf("VerifyRepoPin(assume-unchanged) = %v, want non-standard index flag h error", err)
		}
		runGit("update-index", "--no-assume-unchanged", "a.go")

		// skip-worktree hides modifications from git status; ls-files -v must reject it.
		runGit("update-index", "--skip-worktree", "a.go")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), `non-standard index flag "S"`) {
			t.Errorf("VerifyRepoPin(skip-worktree) = %v, want non-standard index flag S error", err)
		}
		runGit("update-index", "--no-skip-worktree", "a.go")

		// Repo-local core.fsmonitor must be rejected AND must never execute during verification.
		marker := filepath.Join(t.TempDir(), "fsmonitor-ran")
		runGit("config", "core.fsmonitor", "sh -c 'touch "+marker+" && exit 1'")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), `disallowed local git config key "core.fsmonitor"`) {
			t.Errorf("VerifyRepoPin(core.fsmonitor configured) = %v, want disallowed local git config key core.fsmonitor error", err)
		}
		if _, err := os.Stat(marker); !errors.Is(err, os.ErrNotExist) {
			t.Errorf("core.fsmonitor hook executed (marker stat err = %v)", err)
		}
		runGit("config", "--unset", "core.fsmonitor")

		// Repo-local filter.evil.clean must be rejected AND must never execute during verification.
		filterMarker := filepath.Join(t.TempDir(), "filter-ran")
		runGit("config", "filter.evil.clean", "sh -c 'touch "+filterMarker+" && cat'")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), `disallowed local git config key "filter.evil.clean"`) {
			t.Errorf("VerifyRepoPin(filter.evil.clean) = %v, want disallowed local git config key filter.evil.clean error", err)
		}
		if _, err := os.Stat(filterMarker); !errors.Is(err, os.ErrNotExist) {
			t.Errorf("filter.evil.clean executed (marker stat err = %v)", err)
		}
		runGit("config", "--unset", "filter.evil.clean")

		// Repo-local core.worktree must be rejected.
		runGit("config", "core.worktree", t.TempDir())
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), `disallowed local git config key "core.worktree"`) {
			t.Errorf("VerifyRepoPin(core.worktree) = %v, want disallowed local git config key core.worktree error", err)
		}
		runGit("config", "--unset", "core.worktree")

		// Repo-local extensions.worktreeConfig must be rejected so .git/config.worktree
		// cannot sneak filter.*.clean past git config --local.
		runGit("config", "extensions.worktreeConfig", "true")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), `disallowed local git config key "extensions.worktreeconfig"`) {
			t.Errorf("VerifyRepoPin(extensions.worktreeConfig) = %v, want disallowed local git config key extensions.worktreeconfig error", err)
		}
		runGit("config", "--unset", "extensions.worktreeConfig")

		// Repo-local submodule.* config keys must be rejected.
		runGit("config", "submodule.foo.ignore", "all")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), `disallowed local git config key "submodule.foo.ignore"`) {
			t.Errorf("VerifyRepoPin(submodule.foo.ignore) = %v, want disallowed local git config key submodule.foo.ignore error", err)
		}
		runGit("config", "--unset", "submodule.foo.ignore")

		// Repo-local core.trustctime and core.checkstat can mask working-tree edits from git status.
		runGit("config", "core.trustctime", "false")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), `disallowed local git config key "core.trustctime"`) {
			t.Errorf("VerifyRepoPin(core.trustctime) = %v, want disallowed local git config key core.trustctime error", err)
		}
		runGit("config", "--unset", "core.trustctime")

		runGit("config", "core.checkstat", "minimal")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), `disallowed local git config key "core.checkstat"`) {
			t.Errorf("VerifyRepoPin(core.checkstat) = %v, want disallowed local git config key core.checkstat error", err)
		}
		runGit("config", "--unset", "core.checkstat")

		// Repo-local core.sshCommand must be rejected BEFORE any HEAD^{commit}
		// object lookup (verified on an unborn repository with no commits).
		unbornDir := t.TempDir()
		runUnborn := func(args ...string) {
			t.Helper()
			fullArgs := append([]string{"-C", unbornDir}, args...)
			cmd := exec.Command("git", fullArgs...)
			cmd.Env = cleanGitEnv()
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("git -C %s %v failed: %v\n%s", unbornDir, args, err, string(out))
			}
		}
		runUnborn("init")
		sshMarker := filepath.Join(t.TempDir(), "ssh-ran")
		runUnborn("config", "core.sshCommand", "sh -c 'touch "+sshMarker+" && exit 1'")
		if err := VerifyRepoPin(unbornDir, RepoSpec{Name: "ssh-before-head", Commit: sha1}); err == nil ||
			!strings.Contains(err.Error(), `disallowed local git config key "core.sshcommand"`) {
			t.Errorf("VerifyRepoPin(unborn repo with core.sshCommand) = %v, want disallowed local git config key core.sshcommand before HEAD lookup", err)
		}
		if _, err := os.Stat(sshMarker); !errors.Is(err, os.ErrNotExist) {
			t.Errorf("core.sshCommand executed (marker stat err = %v)", err)
		}
	})

	t.Run("runGitCommand keeps stdout separate from stderr warnings and reports stderr on error", func(t *testing.T) {
		out, err := runGitCommand(repoDir,
			"-c", `alias.noisy=!sh -c 'printf "H a.go\0"; printf "warning: noisy stderr\n" >&2'`,
			"noisy",
		)
		if err != nil {
			t.Fatalf("runGitCommand(noisy) unexpected error: %v", err)
		}
		if out != "H a.go\x00" {
			t.Errorf("runGitCommand(noisy) stdout = %q, want %q (stderr must not pollute stdout)", out, "H a.go\x00")
		}

		_, err = runGitCommand(repoDir,
			"-c", `alias.failmsg=!sh -c 'printf "stdout noise\n"; printf "fatal stderr detail\n" >&2; exit 1'`,
			"failmsg",
		)
		if err == nil {
			t.Fatalf("runGitCommand(failmsg) = nil error, want error")
		}
		if !strings.HasSuffix(err.Error(), "(fatal stderr detail)") {
			t.Errorf("runGitCommand(failmsg) error = %q, want suffix %q", err.Error(), "(fatal stderr detail)")
		}
	})

	t.Run("rejects planted gitlinks (160000) without executing submodule filters", func(t *testing.T) {
		parentDir := t.TempDir()
		runIn := func(dir string, args ...string) string {
			t.Helper()
			fullArgs := append([]string{"-C", dir, "-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false"}, args...)
			cmd := exec.Command("git", fullArgs...)
			cmd.Env = append(cleanGitEnv(),
				"GIT_CONFIG_GLOBAL=/dev/null",
				"GIT_CONFIG_NOSYSTEM=1",
				"GIT_AUTHOR_NAME=nilguard-test",
				"GIT_AUTHOR_EMAIL=test@example.com",
				"GIT_COMMITTER_NAME=nilguard-test",
				"GIT_COMMITTER_EMAIL=test@example.com",
			)
			out, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("git -C %s %v failed: %v\n%s", dir, args, err, string(out))
			}
			return strings.TrimSpace(string(out))
		}

		// Create a nested submodule repo with a malicious filter.evil.clean hook.
		subDir := filepath.Join(parentDir, "sub")
		if err := os.MkdirAll(subDir, 0o755); err != nil {
			t.Fatalf("mkdir sub: %v", err)
		}
		runIn(subDir, "init")
		writeTestFile(t, filepath.Join(subDir, ".gitattributes"), "* filter=evil\n")
		writeTestFile(t, filepath.Join(subDir, "sub.go"), "package sub\n")
		runIn(subDir, "add", ".gitattributes", "sub.go")
		runIn(subDir, "commit", "-m", "sub initial")
		subSHA := runIn(subDir, "rev-parse", "HEAD")

		subMarker := filepath.Join(t.TempDir(), "sub-filter-ran")
		runIn(subDir, "config", "filter.evil.clean", "sh -c 'touch "+subMarker+" && cat'")
		// Dirty sub.go so any git status descending into sub would invoke filter.evil.clean.
		writeTestFile(t, filepath.Join(subDir, "sub.go"), "package sub\n// dirty\n")

		// Commit a 160000 gitlink entry in parentDir pointing to subSHA.
		runIn(parentDir, "init")
		writeTestFile(t, filepath.Join(parentDir, "a.go"), "package parent\n")
		runIn(parentDir, "add", "a.go")
		runIn(parentDir, "update-index", "--add", "--cacheinfo", "160000,"+subSHA+",sub")
		runIn(parentDir, "commit", "-m", "add gitlink")
		parentSHA := runIn(parentDir, "rev-parse", "HEAD")

		err := VerifyRepoPin(parentDir, RepoSpec{Name: "gitlink-check", Commit: parentSHA})
		if err == nil || !strings.Contains(err.Error(), `disallowed gitlink/submodule entry "sub"`) {
			t.Errorf("VerifyRepoPin(gitlink) = %v, want disallowed gitlink/submodule entry error", err)
		}
		if _, statErr := os.Stat(subMarker); !errors.Is(statErr, os.ErrNotExist) {
			t.Errorf("submodule filter.evil.clean executed (marker stat err = %v)", statErr)
		}
	})

	t.Run("isDangerousLocalGitConfigKey classifies disallowed and benign git config keys", func(t *testing.T) {
		for _, tc := range []struct {
			key  string
			want bool
		}{
			{"filter.evil.clean", true},
			{"filter.lfs.smudge", true},
			{"core.worktree", true},
			{"core.fsmonitor", true},
			{"core.sshCommand", true},
			{"core.pager", true},
			{"core.trustctime", true},
			{"core.checkstat", true},
			{"diff.custom.textconv", true},
			{"merge.custom.driver", true},
			{"credential.helper", true},
			{"include.path", true},
			{"includeIf.gitdir:/tmp/.path", true},
			{"submodule.foo.ignore", true},
			{"submodule.recurse", true},
			{"extensions.partialClone", true},
			{"extensions.worktreeConfig", true},
			{"remote.origin.promisor", true},
			{"core.repositoryformatversion", false},
			{"core.filemode", false},
			{"core.ignorecase", false},
			{"core.bare", false},
			{"remote.origin.url", false},
			{"branch.main.remote", false},
			{"", false},
		} {
			if got := isDangerousLocalGitConfigKey(tc.key); got != tc.want {
				t.Errorf("isDangerousLocalGitConfigKey(%q) = %v, want %v", tc.key, got, tc.want)
			}
		}
	})

	t.Run("rejects dirty worktree, overrides showUntrackedFiles=no, and checks ignored Go files", func(t *testing.T) {
		spec := RepoSpec{Name: "dirty-check", Tag: "v1.0.0", Commit: sha1}

		// Modified tracked file.
		writeTestFile(t, filepath.Join(repoDir, "a.go"), "package sample\n// dirty\n")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), "working tree is dirty") {
			t.Errorf("VerifyRepoPin(modified file) = %v, want dirty worktree error", err)
		}
		writeTestFile(t, filepath.Join(repoDir, "a.go"), "package sample\n")

		// Untracked file must be rejected even when status.showUntrackedFiles=no.
		runGit("config", "status.showUntrackedFiles", "no")
		untracked := filepath.Join(repoDir, "untracked.go")
		writeTestFile(t, untracked, "package sample\n")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), "working tree is dirty") {
			t.Errorf("VerifyRepoPin(untracked file with showUntrackedFiles=no) = %v, want dirty worktree error", err)
		}
		if err := os.Remove(untracked); err != nil {
			t.Fatalf("remove untracked: %v", err)
		}
		runGit("config", "--unset", "status.showUntrackedFiles")
	})

	t.Run("overrides repo-local core.ignorecase=true cleanly on case-sensitive and case-insensitive filesystems", func(t *testing.T) {
		icDir := t.TempDir()
		runIC := func(args ...string) string {
			t.Helper()
			fullArgs := append([]string{"-C", icDir, "-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false"}, args...)
			cmd := exec.Command("git", fullArgs...)
			cmd.Env = append(cleanGitEnv(),
				"GIT_CONFIG_GLOBAL=/dev/null",
				"GIT_CONFIG_NOSYSTEM=1",
				"GIT_AUTHOR_NAME=nilguard-test",
				"GIT_AUTHOR_EMAIL=test@example.com",
				"GIT_COMMITTER_NAME=nilguard-test",
				"GIT_COMMITTER_EMAIL=test@example.com",
			)
			out, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("git -C %s %v failed: %v\n%s", icDir, args, err, string(out))
			}
			return strings.TrimSpace(string(out))
		}

		runIC("init")
		lowerPath := filepath.Join(icDir, "mux.go")
		writeTestFile(t, lowerPath, "package sample\n")
		runIC("add", "mux.go")
		runIC("commit", "-m", "add mux.go")
		icSHA := runIC("rev-parse", "HEAD")

		// Enable repo-local core.ignorecase=true (standard on macOS clones).
		runIC("config", "core.ignorecase", "true")

		// Verify runGitCommand overrides core.ignorecase=false despite repo-local true.
		gotIC, err := runGitCommand(icDir, "config", "--get", "--bool", "core.ignorecase")
		if err != nil {
			t.Fatalf("runGitCommand(config core.ignorecase): %v", err)
		}
		if strings.TrimSpace(gotIC) != "false" {
			t.Errorf("runGitCommand core.ignorecase = %q, want %q", strings.TrimSpace(gotIC), "false")
		}

		// Clean clone with core.ignorecase=true must still pass VerifyRepoPin (including on macOS).
		icSpec := RepoSpec{Name: "ignorecase-check", Commit: icSHA}
		if err := VerifyRepoPin(icDir, icSpec); err != nil {
			t.Fatalf("VerifyRepoPin(clean with core.ignorecase=true) unexpected error: %v", err)
		}

		// Probe filesystem case-sensitivity without clobbering mux.go.
		upperPath := filepath.Join(icDir, "Mux.go")
		f, createErr := os.OpenFile(upperPath, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0o600)
		caseSensitive := false
		if createErr == nil {
			if _, writeErr := f.WriteString("package sample\n"); writeErr != nil {
				_ = f.Close()
				t.Fatalf("write Mux.go: %v", writeErr)
			}
			if closeErr := f.Close(); closeErr != nil {
				t.Fatalf("close Mux.go: %v", closeErr)
			}
			fiLower, errLower := os.Stat(lowerPath)
			fiUpper, errUpper := os.Stat(upperPath)
			if errLower == nil && errUpper == nil && !os.SameFile(fiLower, fiUpper) {
				caseSensitive = true
			}
		}

		if caseSensitive {
			// On a case-sensitive filesystem, git -c core.ignorecase=false must detect
			// untracked Mux.go alongside tracked mux.go even though local config sets core.ignorecase=true.
			if err := VerifyRepoPin(icDir, icSpec); err == nil || !strings.Contains(err.Error(), "working tree is dirty") {
				t.Errorf("VerifyRepoPin(case-sensitive untracked Mux.go with core.ignorecase=true) = %v, want dirty worktree error", err)
			}
			if err := os.Remove(upperPath); err != nil {
				t.Fatalf("remove Mux.go: %v", err)
			}
		} else {
			// On a case-insensitive filesystem (such as macOS APFS), renaming mux.go -> Mux.go
			// changes the directory entry case; with -c core.ignorecase=false, git status reports
			// Mux.go as untracked rather than hiding it under core.ignorecase=true.
			if err := os.Rename(lowerPath, upperPath); err != nil {
				t.Fatalf("rename mux.go -> Mux.go: %v", err)
			}
			t.Cleanup(func() {
				_ = os.Rename(upperPath, lowerPath)
			})
			if err := VerifyRepoPin(icDir, icSpec); err == nil || !strings.Contains(err.Error(), "working tree is dirty") {
				t.Errorf("VerifyRepoPin(case-renamed Mux.go with core.ignorecase=true) = %v, want dirty worktree error", err)
			}
		}
	})

	// Add a .gitignore in commit 2 to verify ignored Go files vs harmless ignored artifacts.
	writeTestFile(t, filepath.Join(repoDir, ".gitignore"), ".DS_Store\nbin/\nignored_gen.go\ngo.work\nignored_pkg/\n")
	writeTestFile(t, filepath.Join(repoDir, "b.go"), "package sample\n")
	runGit("add", ".gitignore", "b.go")
	runGit("commit", "-m", "second")
	sha2 := runGit("rev-parse", "HEAD")

	t.Run("allows harmless ignored files and rejects ignored Go build files", func(t *testing.T) {
		spec := RepoSpec{Name: "ignored-check", Commit: sha2}

		// Harmless ignored files and directories (.DS_Store, bin/app) remain allowed.
		dsStore := filepath.Join(repoDir, ".DS_Store")
		binDir := filepath.Join(repoDir, "bin")
		if err := os.MkdirAll(binDir, 0o755); err != nil {
			t.Fatalf("mkdir bin: %v", err)
		}
		binApp := filepath.Join(binDir, "app")
		writeTestFile(t, dsStore, "junk")
		writeTestFile(t, binApp, "binary")
		if err := VerifyRepoPin(repoDir, spec); err != nil {
			t.Errorf("VerifyRepoPin(harmless ignored files) unexpected error: %v", err)
		}

		// Direct ignored .go file must be rejected.
		ignoredGo := filepath.Join(repoDir, "ignored_gen.go")
		writeTestFile(t, ignoredGo, "package sample\n")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), "ignored Go build file") {
			t.Errorf("VerifyRepoPin(ignored .go) = %v, want ignored Go build file error", err)
		}
		if err := os.Remove(ignoredGo); err != nil {
			t.Fatalf("remove ignored_gen.go: %v", err)
		}

		// Ignored go.work file must be rejected.
		ignoredWork := filepath.Join(repoDir, "go.work")
		writeTestFile(t, ignoredWork, "go 1.25\n")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), "ignored Go build file") {
			t.Errorf("VerifyRepoPin(ignored go.work) = %v, want ignored Go build file error", err)
		}
		if err := os.Remove(ignoredWork); err != nil {
			t.Fatalf("remove go.work: %v", err)
		}

		// Ignored directory containing a .go file must be rejected.
		ignoredPkgDir := filepath.Join(repoDir, "ignored_pkg")
		if err := os.MkdirAll(ignoredPkgDir, 0o755); err != nil {
			t.Fatalf("mkdir ignored_pkg: %v", err)
		}
		writeTestFile(t, filepath.Join(ignoredPkgDir, "extra.go"), "package extra\n")
		if err := VerifyRepoPin(repoDir, spec); err == nil || !strings.Contains(err.Error(), "ignored Go build file") {
			t.Errorf("VerifyRepoPin(ignored dir with .go) = %v, want ignored Go build file error", err)
		}
		if err := os.RemoveAll(ignoredPkgDir); err != nil {
			t.Fatalf("remove ignored_pkg: %v", err)
		}
		if err := os.Remove(dsStore); err != nil {
			t.Fatalf("remove .DS_Store: %v", err)
		}
		if err := os.RemoveAll(binDir); err != nil {
			t.Fatalf("remove bin: %v", err)
		}
	})

	t.Run("rejects subdirectory of a pinned repo checkout", func(t *testing.T) {
		subDir := filepath.Join(repoDir, "subpkg")
		if err := os.MkdirAll(subDir, 0o755); err != nil {
			t.Fatalf("mkdir subpkg: %v", err)
		}
		writeTestFile(t, filepath.Join(subDir, "sub.go"), "package subpkg\n")
		runGit("add", "subpkg/sub.go")
		runGit("commit", "-m", "add subpkg")
		subSHA := runGit("rev-parse", "HEAD")

		spec := RepoSpec{Name: "subpkg-check", Commit: subSHA}
		if err := VerifyRepoPin(repoDir, spec); err != nil {
			t.Fatalf("VerifyRepoPin(repoDir) unexpected error: %v", err)
		}
		err := VerifyRepoPin(subDir, spec)
		if err == nil || !strings.Contains(err.Error(), "not the git worktree root") {
			t.Errorf("VerifyRepoPin(subDir) = %v, want not the git worktree root error", err)
		}

		// Reset back to sha2 so downstream errCases see the expected HEAD.
		runGit("reset", "--hard", sha2)
	})

	errCases := []struct {
		name    string
		dir     string
		spec    RepoSpec
		wantErr string
	}{
		{
			name:    "SHA mismatch after HEAD advances",
			dir:     repoDir,
			spec:    RepoSpec{Name: "stale-sha", Commit: sha1},
			wantErr: "want commit " + sha1,
		},
		{
			name:    "SHA matches HEAD but Tag points elsewhere",
			dir:     repoDir,
			spec:    RepoSpec{Name: "tag-drift", Tag: "v1.0.0", Commit: sha2},
			wantErr: "tag v1.0.0 resolves to",
		},
		{
			name:    "tag-only commit rejected",
			dir:     repoDir,
			spec:    RepoSpec{Name: "tag-only", Tag: "v1.0.0", Commit: "v1.0.0"},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name:    "invalid floating commit rejected",
			dir:     repoDir,
			spec:    RepoSpec{Name: "floating", Commit: "develop"},
			wantErr: "40-char lowercase hex SHA",
		},
		{
			name:    "non-git directory rejected",
			dir:     t.TempDir(),
			spec:    RepoSpec{Name: "nongit", Commit: sha2},
			wantErr: "inspect local git config",
		},
		{
			name:    "missing directory rejected",
			dir:     filepath.Join(t.TempDir(), "does-not-exist"),
			spec:    RepoSpec{Name: "missing-dir", Commit: sha2},
			wantErr: "stat",
		},
	}

	for _, tc := range errCases {
		t.Run(tc.name, func(t *testing.T) {
			err := VerifyRepoPin(tc.dir, tc.spec)
			if err == nil {
				t.Fatalf("VerifyRepoPin() = nil, want error containing %q", tc.wantErr)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Errorf("VerifyRepoPin() error = %q, want substring %q", err.Error(), tc.wantErr)
			}
		})
	}
}

func TestAnalyzeDir(t *testing.T) {
	t.Run("clean fixture has zero findings and zero suppressions", func(t *testing.T) {
		rep, err := AnalyzeDir(filepath.Join("testdata", "clean"), nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(clean) unexpected error: %v", err)
		}
		if rep.Files != 1 {
			t.Errorf("Files = %d, want 1", rep.Files)
		}
		if rep.NonEmptyLOC <= 0 {
			t.Errorf("NonEmptyLOC = %d, want > 0", rep.NonEmptyLOC)
		}
		if rep.Suppressions != 0 || rep.SuppressionsPerKLOC != 0 {
			t.Errorf("Suppressions = %d (%.2f/KLOC), want 0", rep.Suppressions, rep.SuppressionsPerKLOC)
		}
		if len(rep.Findings) != 0 {
			t.Errorf("Findings = %v, want empty", rep.Findings)
		}
		if rep.Strict {
			t.Errorf("Strict = true, want false")
		}
		if rep.GOOS != runtime.GOOS || rep.GOARCH != runtime.GOARCH || rep.CGOEnabled || rep.GoVersion != runtime.Version() {
			t.Errorf("Platform = %s/%s cgo=%t go=%q, want %s/%s cgo=false go=%q",
				rep.GOOS, rep.GOARCH, rep.CGOEnabled, rep.GoVersion, runtime.GOOS, runtime.GOARCH, runtime.Version())
		}
	})

	t.Run("findings fixture counts suppressions per KLOC and skips generated and tests when configured", func(t *testing.T) {
		cfg := nilguard.Config{ExcludeTests: true}
		rep, err := AnalyzeDir(filepath.Join("testdata", "findings"), cfg)
		if err != nil {
			t.Fatalf("AnalyzeDir(findings) unexpected error: %v", err)
		}
		if rep.Repo != "findings" || !rep.ExcludeTests || rep.IncludeGenerated {
			t.Errorf("Report metadata = (Repo=%q ExcludeTests=%t IncludeGenerated=%t), want (\"findings\", true, false)",
				rep.Repo, rep.ExcludeTests, rep.IncludeGenerated)
		}
		// Only findings.go is counted (gen.go skipped, findings_test.go excluded).
		if rep.Files != 1 {
			t.Errorf("Files = %d, want 1", rep.Files)
		}
		// Two valid directives: inline //nolint:nilguard and //nolint:errcheck,nilguard.
		if rep.Suppressions != 2 {
			t.Errorf("Suppressions = %d, want 2", rep.Suppressions)
		}
		wantPerKLOC := float64(rep.Suppressions) * 1000.0 / float64(rep.NonEmptyLOC)
		if math.Abs(rep.SuppressionsPerKLOC-wantPerKLOC) > 1e-9 {
			t.Errorf("SuppressionsPerKLOC = %f, want %f", rep.SuppressionsPerKLOC, wantPerKLOC)
		}
		// BadDirect, BareNoLintNotSuppressed, ProseCommentNotSuppressed, WrongNameNotSuppressed.
		if len(rep.Findings) != 4 {
			t.Fatalf("len(Findings) = %d, want 4; got %+v", len(rep.Findings), rep.Findings)
		}
		if rep.ByCategory[nilguard.CategoryUnguardedPointer] != 4 {
			t.Errorf("ByCategory[NG001] = %d, want 4", rep.ByCategory[nilguard.CategoryUnguardedPointer])
		}
		for _, f := range rep.Findings {
			if f.File != "findings.go" {
				t.Errorf("Finding.File = %q, want %q", f.File, "findings.go")
			}
		}
	})

	t.Run("include generated, tests, disable nolint, and trusted types record full config and clone TrustedTypes", func(t *testing.T) {
		trustedIn := []string{" *example.com/pkg.Custom "}
		cfg := nilguard.Config{
			IncludeGenerated: true,
			DisableNoLint:    true,
			Strict:           true,
			TrustedTypes:     trustedIn,
		}
		rep, err := AnalyzeDir(filepath.Join("testdata", "findings"), cfg)
		if err != nil {
			t.Fatalf("AnalyzeDir(findings all) unexpected error: %v", err)
		}
		trustedIn[0] = "*mutated.Other"
		if !rep.Strict || rep.ExcludeTests || !rep.IncludeGenerated || !rep.DisableNoLint {
			t.Errorf("Report flags = (Strict=%t ExcludeTests=%t IncludeGenerated=%t DisableNoLint=%t), want (true, false, true, true)",
				rep.Strict, rep.ExcludeTests, rep.IncludeGenerated, rep.DisableNoLint)
		}
		if !slices.Equal(rep.TrustedTypes, []string{"*example.com/pkg.Custom"}) {
			t.Errorf("Report.TrustedTypes = %v, want [*example.com/pkg.Custom]", rep.TrustedTypes)
		}
		// findings.go + gen.go + findings_test.go (no duplicate counting).
		if rep.Files != 3 {
			t.Errorf("Files = %d, want 3", rep.Files)
		}
		// 2 in findings.go + 1 in gen.go.
		if rep.Suppressions != 3 {
			t.Errorf("Suppressions = %d, want 3", rep.Suppressions)
		}
		// 6 in findings.go + 2 in gen.go + 1 in findings_test.go.
		if len(rep.Findings) != 9 {
			t.Fatalf("len(Findings) = %d, want 9; got %+v", len(rep.Findings), rep.Findings)
		}
	})

	t.Run("standalone temp dir without go.mod runs offline", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "standalone.go"), `package standalone

import "fmt"

type Box struct{ V int }

func Print(b *Box) {
	fmt.Println(b.V)
}
`)
		rep, err := AnalyzeDir(tmp, nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(standalone) unexpected error: %v", err)
		}
		if len(rep.Findings) != 1 {
			t.Fatalf("len(Findings) = %d, want 1; got %+v", len(rep.Findings), rep.Findings)
		}
		if rep.Findings[0].File != "standalone.go" {
			t.Errorf("Finding.File = %q, want standalone.go", rep.Findings[0].File)
		}
	})

	errCases := []struct {
		name    string
		setup   func(t *testing.T) string
		cfg     nilguard.Config
		wantErr string
	}{
		{
			name:    "invalid config rejected",
			setup:   func(t *testing.T) string { return filepath.Join("testdata", "clean") },
			cfg:     nilguard.Config{TrustedTypes: []string{"  "}},
			wantErr: "create analyzer",
		},
		{
			name:    "empty dir path rejected",
			setup:   func(t *testing.T) string { return "  " },
			cfg:     nilguard.DefaultConfig(),
			wantErr: "must not be empty",
		},
		{
			name:    "nonexistent dir rejected",
			setup:   func(t *testing.T) string { return filepath.Join("testdata", "does-not-exist") },
			cfg:     nilguard.DefaultConfig(),
			wantErr: "stat",
		},
		{
			name: "file path instead of dir rejected",
			setup: func(t *testing.T) string {
				return filepath.Join("testdata", "clean", "clean.go")
			},
			cfg:     nilguard.DefaultConfig(),
			wantErr: "not a directory",
		},
		{
			name: "empty directory with no go files rejected",
			setup: func(t *testing.T) string {
				return t.TempDir()
			},
			cfg:     nilguard.DefaultConfig(),
			wantErr: "no Go packages found",
		},
		{
			name: "package with type error rejected",
			setup: func(t *testing.T) string {
				d := t.TempDir()
				writeTestFile(t, filepath.Join(d, "broken.go"), "package broken\nfunc F() { _ = undefinedVar }\n")
				return d
			},
			cfg:     nilguard.DefaultConfig(),
			wantErr: "load errors",
		},
		{
			name: "broken transitive local dependency rejected",
			setup: func(t *testing.T) string {
				modRoot := t.TempDir()
				writeTestFile(t, filepath.Join(modRoot, "go.mod"), "module example.com/brokendep\n\ngo 1.25\n")
				if err := os.MkdirAll(filepath.Join(modRoot, "dep"), 0o755); err != nil {
					t.Fatalf("mkdir dep: %v", err)
				}
				if err := os.MkdirAll(filepath.Join(modRoot, "root"), 0o755); err != nil {
					t.Fatalf("mkdir root: %v", err)
				}
				writeTestFile(t, filepath.Join(modRoot, "dep", "dep.go"), `package dep

func Value() int {
	return undefinedSymbol
}
`)
				writeTestFile(t, filepath.Join(modRoot, "root", "root.go"), `package root

import "example.com/brokendep/dep"

func Use() int {
	return dep.Value()
}
`)
				return filepath.Join(modRoot, "root")
			},
			cfg:     nilguard.DefaultConfig(),
			wantErr: "package load errors",
		},
	}

	for _, tc := range errCases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := AnalyzeDir(tc.setup(t), tc.cfg)
			if err == nil {
				t.Fatalf("AnalyzeDir() = nil error, want error containing %q", tc.wantErr)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Errorf("AnalyzeDir() error = %q, want substring %q", err.Error(), tc.wantErr)
			}
		})
	}

	t.Run("checkPackageErrors rejects ill-typed root package without explicit Errors", func(t *testing.T) {
		err := checkPackageErrors([]*packages.Package{
			{ID: "example.com/ill", IllTyped: true},
		})
		if err == nil || !strings.Contains(err.Error(), "ill-typed") {
			t.Fatalf("checkPackageErrors(IllTyped) = %v, want ill-typed error", err)
		}
	})
}

func TestRunPassSafeRecoversPanicAndErrors(t *testing.T) {
	t.Run("recovers panic as error", func(t *testing.T) {
		panicking := &analysis.Analyzer{
			Name: "panicker",
			Doc:  "test panicking analyzer",
			Run: func(*analysis.Pass) (any, error) {
				panic("boom")
			},
		}
		_, err := runPassSafe(panicking, &analysis.Pass{})
		if err == nil || !strings.Contains(err.Error(), "panic: boom") {
			t.Fatalf("runPassSafe() err = %v, want panic: boom", err)
		}
	})

	t.Run("propagates returned error", func(t *testing.T) {
		failing := &analysis.Analyzer{
			Name: "failer",
			Doc:  "test failing analyzer",
			Run: func(*analysis.Pass) (any, error) {
				return nil, errors.New("analysis failed")
			},
		}
		_, err := runPassSafe(failing, &analysis.Pass{})
		if err == nil || !strings.Contains(err.Error(), "analysis failed") {
			t.Fatalf("runPassSafe() err = %v, want analysis failed", err)
		}
	})

	t.Run("panic inside analyzer tree on real package returns error", func(t *testing.T) {
		rootDir, err := resolveDir(filepath.Join("testdata", "clean"))
		if err != nil {
			t.Fatalf("resolveDir: %v", err)
		}
		pkgs, err := loadPackages(rootDir, []string{"./..."}, false, nil)
		if err != nil {
			t.Fatalf("loadPackages: %v", err)
		}
		reqPanicker := &analysis.Analyzer{
			Name: "reqpanicker",
			Doc:  "panics in required pass",
			Run: func(*analysis.Pass) (any, error) {
				panic("req boom")
			},
		}
		parent := &analysis.Analyzer{
			Name:     "parent",
			Doc:      "depends on reqpanicker",
			Requires: []*analysis.Analyzer{reqPanicker},
			Run:      func(*analysis.Pass) (any, error) { return nil, nil },
		}
		_, err = runAnalyzerOnPackage(parent, pkgs[0], rootDir, nil)
		if err == nil || !strings.Contains(err.Error(), "req boom") {
			t.Fatalf("runAnalyzerOnPackage() err = %v, want req boom", err)
		}
	})
}

func TestHarnessEdgeCases(t *testing.T) {
	t.Run("runAnalyzerOnPackage rejects missing type information", func(t *testing.T) {
		a := &analysis.Analyzer{
			Name: "noop",
			Doc:  "noop analyzer",
			Run:  func(*analysis.Pass) (any, error) { return nil, nil },
		}
		_, err := runAnalyzerOnPackage(a, &packages.Package{PkgPath: "example.com/missing"}, t.TempDir(), nil)
		if err == nil || !strings.Contains(err.Error(), "missing type information") {
			t.Fatalf("runAnalyzerOnPackage() err = %v, want missing type information", err)
		}
	})

	t.Run("executeAnalyzerTree caches diamond Requires, handles nil report, and invokes fact stubs", func(t *testing.T) {
		rootDir, err := resolveDir(filepath.Join("testdata", "clean"))
		if err != nil {
			t.Fatalf("resolveDir: %v", err)
		}
		pkgs, err := loadPackages(rootDir, []string{"./..."}, false, nil)
		if err != nil {
			t.Fatalf("loadPackages: %v", err)
		}
		leafRuns := 0
		leaf := &analysis.Analyzer{
			Name: "leaf",
			Doc:  "shared leaf dependency",
			Run: func(pass *analysis.Pass) (any, error) {
				leafRuns++
				pass.Report(analysis.Diagnostic{Pos: pass.Files[0].Pos(), Message: "ignored required diagnostic"})
				_ = pass.ImportObjectFact(nil, nil)
				pass.ExportObjectFact(nil, nil)
				_ = pass.ImportPackageFact(pass.Pkg, nil)
				pass.ExportPackageFact(nil)
				_ = pass.AllObjectFacts()
				_ = pass.AllPackageFacts()
				return "leaf-res", nil
			},
		}
		left := &analysis.Analyzer{
			Name:     "left",
			Doc:      "left branch",
			Requires: []*analysis.Analyzer{leaf},
			Run:      func(pass *analysis.Pass) (any, error) { return pass.ResultOf[leaf], nil },
		}
		right := &analysis.Analyzer{
			Name:     "right",
			Doc:      "right branch",
			Requires: []*analysis.Analyzer{leaf},
			Run:      func(pass *analysis.Pass) (any, error) { return pass.ResultOf[leaf], nil },
		}
		top := &analysis.Analyzer{
			Name:     "top",
			Doc:      "diamond top",
			Requires: []*analysis.Analyzer{left, right},
			Run: func(pass *analysis.Pass) (any, error) {
				if pass.ResultOf[left] != "leaf-res" || pass.ResultOf[right] != "leaf-res" {
					return nil, errors.New("missing cached leaf result")
				}
				return nil, nil
			},
		}
		findings, err := runAnalyzerOnPackage(top, pkgs[0], rootDir, nil)
		if err != nil {
			t.Fatalf("runAnalyzerOnPackage(diamond): %v", err)
		}
		if leafRuns != 1 {
			t.Errorf("leafRuns = %d, want 1", leafRuns)
		}
		if len(findings) != 0 {
			t.Errorf("findings = %+v, want empty (required pass diagnostics ignored)", findings)
		}
	})

	t.Run("executeAnalyzerTree populates overlay-aware ReadFile and Module on analysis.Pass", func(t *testing.T) {
		tmpDir := t.TempDir()
		writeTestFile(t, filepath.Join(tmpDir, "go.mod"), "module example.com/passmeta\n\ngo 1.25.0\n")
		origSrc := "package passmeta\n\nfunc Hello() int { return 1 }\n"
		mutatedSrc := "package passmeta\n\nfunc Hello() int { return 2 }\n"
		samplePath := filepath.Join(tmpDir, "sample.go")
		writeTestFile(t, samplePath, origSrc)

		var gotBytes []byte
		var gotMod *analysis.Module
		inspectPass := &analysis.Analyzer{
			Name: "inspectpass",
			Doc:  "verifies pass.ReadFile and pass.Module",
			Run: func(pass *analysis.Pass) (any, error) {
				if pass.ReadFile == nil {
					return nil, errors.New("pass.ReadFile is nil")
				}
				if pass.Module == nil {
					return nil, errors.New("pass.Module is nil")
				}
				gotMod = pass.Module
				fname := pass.Fset.Position(pass.Files[0].Pos()).Filename
				data, err := pass.ReadFile(fname)
				if err != nil {
					return nil, err
				}
				gotBytes = data
				return nil, nil
			},
		}

		// Normal load (no overlay): ReadFile reads disk bytes and Module matches go.mod.
		if _, err := analyzePackagesWithAnalyzer(
			tmpDir,
			[]string{"./..."},
			AnalyzeOptions{Config: nilguard.DefaultConfig()},
			nil,
			inspectPass,
		); err != nil {
			t.Fatalf("analyzePackagesWithAnalyzer(normal): %v", err)
		}
		if string(gotBytes) != origSrc {
			t.Errorf("normal pass.ReadFile = %q, want %q", string(gotBytes), origSrc)
		}
		if gotMod == nil || gotMod.Path != "example.com/passmeta" || gotMod.GoVersion != "1.25.0" {
			t.Errorf("normal pass.Module = %+v, want Path=example.com/passmeta GoVersion=1.25.0", gotMod)
		}

		// Mutated overlay load: ReadFile returns overlay bytes (and returns a copy).
		gotBytes = nil
		gotMod = nil
		resolvedDir, err := resolveDir(tmpDir)
		if err != nil {
			t.Fatalf("resolveDir: %v", err)
		}
		overlay := map[string][]byte{
			filepath.Join(resolvedDir, "sample.go"): []byte(mutatedSrc),
		}
		if _, err := analyzePackagesWithAnalyzer(
			tmpDir,
			[]string{"./..."},
			AnalyzeOptions{Config: nilguard.DefaultConfig()},
			overlay,
			inspectPass,
		); err != nil {
			t.Fatalf("analyzePackagesWithAnalyzer(overlay): %v", err)
		}
		if string(gotBytes) != mutatedSrc {
			t.Errorf("overlay pass.ReadFile = %q, want %q", string(gotBytes), mutatedSrc)
		}
		if gotMod == nil || gotMod.Path != "example.com/passmeta" || gotMod.GoVersion != "1.25.0" {
			t.Errorf("overlay pass.Module = %+v, want Path=example.com/passmeta GoVersion=1.25.0", gotMod)
		}

		// Also verify symlink / uncleaned overlay lookup and nil pkg.Module safety.
		if _, ok := lookupOverlayFile(overlay, filepath.Join(tmpDir, ".", "sample.go")); !ok {
			t.Errorf("lookupOverlayFile failed on uncleaned path")
		}
		if _, ok := lookupOverlayFile(overlay, filepath.Join(tmpDir, "other.go")); ok {
			t.Errorf("lookupOverlayFile unexpectedly matched unrelated file")
		}
		if mod := analysisModuleForPackage(&packages.Package{}); mod != nil {
			t.Errorf("analysisModuleForPackage(nil Module) = %+v, want nil", mod)
		}
	})

	t.Run("analyzePackagesWithAnalyzer propagates analyzer errors", func(t *testing.T) {
		failAnalyzer := &analysis.Analyzer{
			Name: "failer",
			Doc:  "always errors",
			Run:  func(*analysis.Pass) (any, error) { return nil, errors.New("boom-analyzer") },
		}
		_, err := analyzePackagesWithAnalyzer(
			filepath.Join("testdata", "clean"),
			[]string{"./..."},
			AnalyzeOptions{Config: nilguard.DefaultConfig()},
			nil,
			failAnalyzer,
		)
		if err == nil || !strings.Contains(err.Error(), "boom-analyzer") {
			t.Fatalf("analyzePackagesWithAnalyzer() err = %v, want boom-analyzer", err)
		}
	})

	t.Run("collectPackageMetrics handles nil Fset, nil/untracked files, duplicates, ExcludeTests, and read errors", func(t *testing.T) {
		files, loc, supps, err := collectPackageMetrics(&packages.Package{}, nilguard.DefaultConfig(), map[string]bool{}, nil)
		if err != nil || files != 0 || loc != 0 || supps != 0 {
			t.Fatalf("collectPackageMetrics(nil Fset) = (%d,%d,%d,%v), want (0,0,0,nil)", files, loc, supps, err)
		}

		fset := token.NewFileSet()
		tmp := t.TempDir()
		realPath := filepath.Join(tmp, "ok.go")
		writeTestFile(t, realPath, "package p\n")
		testPath := filepath.Join(tmp, "ok_test.go")
		writeTestFile(t, testPath, "package p\n")
		missingPath := filepath.Join(tmp, "missing.go")

		tfReal := fset.AddFile(realPath, -1, 10)
		tfTest := fset.AddFile(testPath, -1, 10)
		tfMissing := fset.AddFile(missingPath, -1, 10)

		pkg := &packages.Package{
			Fset: fset,
			Syntax: []*ast.File{
				nil,
				{Package: token.NoPos},
				{Package: tfReal.Pos(0)},
				{Package: tfReal.Pos(0)}, // duplicate seen path
				{Package: tfTest.Pos(0)}, // excluded when ExcludeTests=true
			},
		}
		seen := make(map[string]bool)
		cfg := nilguard.DefaultConfig()
		cfg.ExcludeTests = true
		files, loc, supps, err = collectPackageMetrics(pkg, cfg, seen, nil)
		if err != nil || files != 1 || loc != 1 || supps != 0 {
			t.Fatalf("collectPackageMetrics(valid+skips) = (%d,%d,%d,%v), want (1,1,0,nil)", files, loc, supps, err)
		}

		missingPkg := &packages.Package{
			Fset:   fset,
			Syntax: []*ast.File{{Package: tfMissing.Pos(0)}},
		}
		_, _, _, err = collectPackageMetrics(missingPkg, cfg, make(map[string]bool), nil)
		if err == nil || !strings.Contains(err.Error(), "read ") {
			t.Fatalf("collectPackageMetrics(missing file) err = %v, want read error", err)
		}
	})

	t.Run("relSlashPath falls back to slash filename when outside rootDir", func(t *testing.T) {
		root := filepath.Join(t.TempDir(), "root")
		other := filepath.Join(t.TempDir(), "outside.go")
		got := relSlashPath(root, other)
		if got != filepath.ToSlash(other) {
			t.Errorf("relSlashPath(%q, %q) = %q, want %q", root, other, got, filepath.ToSlash(other))
		}
	})
}

func TestDiffReportsAndFormatters(t *testing.T) {
	t.Run("end-to-end diff on before and after fixtures", func(t *testing.T) {
		before, err := AnalyzeDir(filepath.Join("testdata", "diff_before"), nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(diff_before): %v", err)
		}
		after, err := AnalyzeDir(filepath.Join("testdata", "diff_after"), nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(diff_after): %v", err)
		}

		diff := DiffReports(before, after)
		if diff.UnchangedCount != 1 {
			t.Errorf("UnchangedCount = %d, want 1", diff.UnchangedCount)
		}
		if len(diff.Added) != 1 {
			t.Errorf("len(Added) = %d, want 1; got %+v", len(diff.Added), diff.Added)
		}
		if len(diff.Removed) != 1 {
			t.Errorf("len(Removed) = %d, want 1; got %+v", len(diff.Removed), diff.Removed)
		}

		diffText := FormatDiff(diff)
		for _, want := range []string{
			"Diff: +1 added, -1 removed, 1 unchanged",
			"Added:",
			"+ sample.go:",
			"Removed:",
			"- sample.go:",
		} {
			if !strings.Contains(diffText, want) {
				t.Errorf("FormatDiff() missing %q:\n%s", want, diffText)
			}
		}
	})

	t.Run("deterministic sorting and set deduplication", func(t *testing.T) {
		f1 := Finding{File: "a.go", Line: 5, Col: 2, Category: "NG001", Message: "m1"}
		f2 := Finding{File: "a.go", Line: 10, Col: 1, Category: "NG002", Message: "m2"}
		f3 := Finding{File: "b.go", Line: 3, Col: 4, Category: "NG001", Message: "m3"}
		f4 := Finding{File: "b.go", Line: 3, Col: 4, Category: "NG002", Message: "m4"}
		f5 := Finding{File: "b.go", Line: 3, Col: 4, Category: "NG002", Message: "m5"}

		before := Report{Findings: []Finding{f3, f1, f1, f2}}
		after := Report{Findings: []Finding{f5, f4, f1}}

		diff := DiffReports(before, after)
		if diff.UnchangedCount != 1 {
			t.Errorf("UnchangedCount = %d, want 1", diff.UnchangedCount)
		}
		wantAdded := []Finding{f4, f5}
		if !slices.Equal(diff.Added, wantAdded) {
			t.Errorf("Added = %+v, want %+v", diff.Added, wantAdded)
		}
		wantRemoved := []Finding{f2, f3}
		if !slices.Equal(diff.Removed, wantRemoved) {
			t.Errorf("Removed = %+v, want %+v", diff.Removed, wantRemoved)
		}
	})

	t.Run("FormatReport default and strict outputs", func(t *testing.T) {
		emptyRep := Report{Target: "./clean", Files: 1, NonEmptyLOC: 10}
		gotEmpty := FormatReport(emptyRep)
		for _, want := range []string{
			"Target: ./clean (mode: default)",
			"Files: 1 | Non-empty LOC: 10 | Suppressions: 0 (0.00/KLOC)",
			"Findings: 0",
		} {
			if !strings.Contains(gotEmpty, want) {
				t.Errorf("FormatReport(empty) missing %q:\n%s", want, gotEmpty)
			}
		}

		strictRep := Report{
			Target:              "./pkg",
			Strict:              true,
			GOOS:                "linux",
			GOARCH:              "amd64",
			CGOEnabled:          false,
			GoVersion:           "go1.25.0",
			Files:               2,
			NonEmptyLOC:         200,
			Suppressions:        1,
			SuppressionsPerKLOC: 5.0,
			Findings: []Finding{
				{File: "b.go", Line: 8, Col: 3, Category: "NG002", Message: "path"},
				{File: "a.go", Line: 4, Col: 2, Category: "NG001", Message: "ptr"},
			},
			ByCategory: map[string]int{"NG002": 1, "NG001": 1},
		}
		gotStrict := FormatReport(strictRep)
		for _, want := range []string{
			"Target: ./pkg (mode: strict)",
			"Platform: linux/amd64 (cgo=false, go1.25.0)",
			"Suppressions: 1 (5.00/KLOC)",
			"Findings: 2",
			"Categories: NG001=1, NG002=1",
			"  a.go:4:2 [NG001] ptr",
			"  b.go:8:3 [NG002] path",
		} {
			if !strings.Contains(gotStrict, want) {
				t.Errorf("FormatReport(strict) missing %q:\n%s", want, gotStrict)
			}
		}
		if strings.Index(gotStrict, "a.go:4:2") > strings.Index(gotStrict, "b.go:8:3") {
			t.Errorf("FormatReport() did not sort findings:\n%s", gotStrict)
		}
	})

	t.Run("FormatDiff empty diff omits added and removed sections", func(t *testing.T) {
		got := FormatDiff(DiffReport{UnchangedCount: 3})
		if got != "Diff: +0 added, -0 removed, 3 unchanged\n" {
			t.Errorf("FormatDiff(empty) = %q", got)
		}
	})
}

func TestIsNoLintNilguardComment(t *testing.T) {
	tests := []struct {
		comment string
		want    bool
	}{
		{comment: "//nolint:nilguard", want: true},
		{comment: "// nolint:nilguard // reason", want: true},
		{comment: "//nolint:errcheck,nilguard", want: true},
		{comment: "//nolint:errcheck, nilguard", want: true},
		{comment: "//nolint:errcheck, \tnilguard // comma-space allowed", want: true},
		{comment: "//NOLINT:ERRCHECK, NILGUARD", want: true},
		{comment: "//nolint:errcheck nilguard", want: false},
		{comment: "//nolint:errcheck, ", want: false},
		{comment: "//nolint:nilguard, ", want: false},
		{comment: "//nolint:,nilguard", want: false},
		{comment: "//nolint:nilguard2", want: false},
		{comment: "//nolint", want: false},
		{comment: "/*nolint:nilguard*/", want: false},
	}

	for _, tc := range tests {
		if got := isNoLintNilguardComment(tc.comment); got != tc.want {
			t.Errorf("isNoLintNilguardComment(%q) = %v, want %v", tc.comment, got, tc.want)
		}
	}

	t.Run("AnalyzeDir counts comma-space suppression and rejects space-separated tokens", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nolintspace\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package nolintspace

type Box struct{ V int }

func CommaSpace(b *Box) int {
	return b.V //nolint:errcheck, nilguard // valid comma-space list
}

func SpaceNoComma(b *Box) int {
	return b.V //nolint:errcheck nilguard
}
`)
		rep, err := AnalyzeDir(tmp, nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(nolintspace) unexpected error: %v", err)
		}
		if rep.Suppressions != 1 {
			t.Errorf("Suppressions = %d, want 1", rep.Suppressions)
		}
		if len(rep.Findings) != 1 {
			t.Errorf("len(Findings) = %d, want 1; got=%+v", len(rep.Findings), rep.Findings)
		}
	})
}

func TestFindGuards(t *testing.T) {
	t.Run("finds eligible positive guards and excludes non-guards, ineligible guards, generated, and test files", func(t *testing.T) {
		sites, err := FindGuards(filepath.Join("testdata", "guards"))
		if err != nil {
			t.Fatalf("FindGuards(guards) unexpected error: %v", err)
		}

		want := []GuardSite{
			{File: "dot_err.go", Line: 6, Pointer: "u", Kind: "return"},
			{File: "grouped_err.go", Line: 9, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 12, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 19, Pointer: "n", Kind: "return"},
			{File: "guards.go", Line: 26, Pointer: "u", Kind: "panic"},
			{File: "guards.go", Line: 33, Pointer: "a", Kind: "return"},
			{File: "guards.go", Line: 36, Pointer: "b", Kind: "return"},
			{File: "guards.go", Line: 45, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 56, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 68, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 82, Pointer: "u", Kind: "return"},
			{File: "guards.go", Line: 94, Pointer: "u", Kind: "return"},
			{File: "ineligible.go", Line: 468, Pointer: "u", Kind: "return"},
			{File: "ineligible.go", Line: 477, Pointer: "u", Kind: "return"},
			{File: "ineligible.go", Line: 484, Pointer: "u", Kind: "return"},
			{File: "ineligible.go", Line: 493, Pointer: "mutablePkgUser", Kind: "return"},
			{File: "ineligible.go", Line: 501, Pointer: "addrTakenPkgUser", Kind: "return"},
			{File: "ineligible.go", Line: 508, Pointer: "uninitPkgUser", Kind: "return"},
			{File: "ineligible.go", Line: 517, Pointer: "target", Kind: "return"},
			{File: "ineligible.go", Line: 526, Pointer: "s", Kind: "return"},
			{File: "ineligible.go", Line: 533, Pointer: "s", Kind: "return"},
			{File: "ineligible.go", Line: 541, Pointer: "s", Kind: "return"},
			{File: "ineligible.go", Line: 550, Pointer: "u", Kind: "return"},
			{File: "ineligible.go", Line: 565, Pointer: "u", Kind: "return"},
			{File: "only_err.go", Line: 6, Pointer: "u", Kind: "return"},
			{File: "unsupported.go", Line: 34, Pointer: "u", Kind: "return"},
		}
		if !slices.Equal(sites, want) {
			t.Fatalf("FindGuards(guards) mismatch:\ngot:  %+v\nwant: %+v", sites, want)
		}
	})

	t.Run("recognizes array-pointer derefs and excludes unsafe compile-time operands and unevaluated ranges", func(t *testing.T) {
		sites, err := FindGuards(filepath.Join("testdata", "array_guards"))
		if err != nil {
			t.Fatalf("FindGuards(array_guards) unexpected error: %v", err)
		}

		want := []GuardSite{
			{File: "array_guards.go", Line: 17, Pointer: "p", Kind: "return"},
			{File: "array_guards.go", Line: 24, Pointer: "p", Kind: "return"},
			{File: "array_guards.go", Line: 31, Pointer: "p", Kind: "return"},
			{File: "array_guards.go", Line: 42, Pointer: "it", Kind: "return"},
			{File: "array_guards.go", Line: 50, Pointer: "p", Kind: "return"},
			{File: "array_guards.go", Line: 61, Pointer: "p", Kind: "return"},
			{File: "array_guards.go", Line: 72, Pointer: "h", Kind: "return"},
		}
		if !slices.Equal(sites, want) {
			t.Fatalf("FindGuards(array_guards) mismatch:\ngot:  %+v\nwant: %+v", sites, want)
		}
	})

	t.Run("returns empty slice for package with no matching guards", func(t *testing.T) {
		sites, err := FindGuards(filepath.Join("testdata", "clean"))
		if err != nil {
			t.Fatalf("FindGuards(clean) unexpected error: %v", err)
		}
		if len(sites) != 0 {
			t.Errorf("FindGuards(clean) = %+v, want empty", sites)
		}
	})

	t.Run("invalid directory returns error", func(t *testing.T) {
		_, err := FindGuards(filepath.Join("testdata", "no-such-dir"))
		if err == nil {
			t.Fatal("FindGuards(missing) = nil error, want error")
		}
	})
}

func TestRunGuardDeletion(t *testing.T) {
	t.Run("detects every eligible guard and classifies ineligible and unsupported guards", func(t *testing.T) {
		cfg := nilguard.Config{
			Strict:        true,
			DisableNoLint: true,
		}
		rep, err := RunGuardDeletion(filepath.Join("testdata", "guards"), cfg)
		if err != nil {
			t.Fatalf("RunGuardDeletion(guards) unexpected error: %v", err)
		}
		if rep.TotalGuards != 26 {
			t.Fatalf("TotalGuards = %d, want 26; results=%+v", rep.TotalGuards, rep.Results)
		}
		if rep.Errors != 0 {
			t.Fatalf("Errors = %d, want 0; results=%+v", rep.Errors, rep.Results)
		}
		// On v0.1.0 flow-insensitive analyzer (feat/public-api):
		// - EligiblePtrMethodCallBeforeGuard (ineligible.go:541) reports only firstPos on pre-guard `s.Handle()`;
		// - EligibleClosureCaptureDeref (unsupported.go:34) relies on v0.2.0 closure inheritance.
		// End-to-end flow-aware detection for both patterns is verified in corpus_recall_test.go.
		var unexpectedMissed []GuardSite
		for _, res := range rep.Results {
			if res.Detected {
				if len(res.Diagnostics) == 0 {
					t.Errorf("detected guard %+v missing diagnostics", res.Site)
				}
				continue
			}
			if (res.Site.File == "ineligible.go" && res.Site.Line == 541 && res.Site.Pointer == "s") ||
				(res.Site.File == "unsupported.go" && res.Site.Line == 34 && res.Site.Pointer == "u") {
				continue
			}
			unexpectedMissed = append(unexpectedMissed, res.Site)
		}
		if len(unexpectedMissed) != 0 {
			t.Fatalf("unexpected missed guards: %+v", unexpectedMissed)
		}
		if rep.Missed > 2 || rep.Detected+rep.Missed != rep.TotalGuards {
			t.Errorf("Detected=%d Missed=%d Total=%d, want at most 2 allowlisted v0.1.0 misses", rep.Detected, rep.Missed, rep.TotalGuards)
		}
		if rep.Ineligible != 44 || len(rep.IneligibleGuards) != 44 {
			t.Fatalf("Ineligible=%d len=%d, want 44; got=%+v", rep.Ineligible, len(rep.IneligibleGuards), rep.IneligibleGuards)
		}

		reasons := make([]string, 0, len(rep.IneligibleGuards))
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason == "" {
				t.Errorf("IneligibleGuard %+v has empty Reason", ig)
			}
			reasons = append(reasons, ig.Reason)
		}
		joined := strings.Join(reasons, "\n")
		for _, wantSub := range []string{
			"error-checked (T, error) call",
			"non-nil package var initialized with address-of expression",
			"errors.As/errors.AsType target on true branch",
			"inherited non-nil from enclosing scope",
			"address-of expression",
			"new(...) allocation",
			"already guarded by dominating nil check",
			"redundant before subsequent nil check",
			"already dereferenced before guard",
			"reassigned to address-of expression",
			"reassigned to new(...) allocation",
			"reassigned before dereference",
			"subsequent dereference independently nil-guarded",
			"only used in non-panicking operation",
		} {
			if !strings.Contains(joined, wantSub) {
				t.Errorf("IneligibleGuards reasons missing %q:\n%s", wantSub, joined)
			}
		}

		wantUnsupported := map[string]int{
			"compound-condition":                 1,
			"path-too-deep":                      1,
			"non-stable-path":                    1,
			"non-inheritable-closure-only-deref": 1,
			"defer-named-result":                 1,
			"if-else":                            1,
			"else-if":                            1,
			"init-statement":                     1,
			"non-return-exit":                    1,
			"labeled-guard":                      1,
		}
		if rep.Unsupported != 10 {
			t.Fatalf("Unsupported = %d, want 10; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
		}
		for reason, wantCount := range wantUnsupported {
			if got := rep.UnsupportedByReason[reason]; got != wantCount {
				t.Errorf("UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
			}
		}
	})

	t.Run("classifies built-in trusted-types, indirect-write downgrades, testing.TB exits, and local nil-evidence overrides", func(t *testing.T) {
		dir := filepath.Join("testdata", "guards_trusted")
		cfg := nilguard.Config{
			Strict:        true,
			DisableNoLint: true,
		}
		rep, err := RunGuardDeletion(dir, cfg)
		if err != nil {
			t.Fatalf("RunGuardDeletion(guards_trusted): %v", err)
		}
		// 9 eligible guards:
		// EligibleDiscardedErrHTTPRequest, EligibleAddrTakenThenExplicitNilHTTPRequest,
		// EligibleTestingTBSkippedDoesNotExit, EligibleMapLookupHTTPRequest,
		// EligibleCommaOkMapUncheckedHTTPRequest, EligibleCommaOkMapDiscardedHTTPRequest,
		// EligibleCommaOkMapFalseBranchHTTPRequest, EligibleTypeAssertDiscardedOkHTTPRequest,
		// EligibleClosureCapturedNilEvidenceHTTPRequest.
		// (Single-value `r := x.(*http.Request)` panics on mismatch and is NOT local nil-evidence.)
		if rep.TotalGuards != 9 || rep.Errors != 0 {
			t.Fatalf("guards_trusted Total=%d Detected=%d Missed=%d Errors=%d, want Total=9 Errors=0; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Results)
		}
		// On v0.1.0 analyzer, handleTypeAssertAssign suppresses all 2-LHS type
		// assertions including `r, _ := x.(*http.Request)` (EligibleTypeAssertDiscardedOkHTTPRequest);
		// end-to-end 9/9 detection is verified below with newTestFlowAnalyzer.
		var unexpectedMissed []GuardSite
		for _, res := range rep.Results {
			if res.Detected {
				continue
			}
			if res.Site.File == "trusted.go" && res.Site.Pointer == "r" && len(unexpectedMissed) == 0 && rep.Missed <= 1 {
				continue
			}
			unexpectedMissed = append(unexpectedMissed, res.Site)
		}
		if len(unexpectedMissed) != 0 || rep.Missed > 1 || rep.Detected+rep.Missed != rep.TotalGuards {
			t.Fatalf("guards_trusted Detected=%d Missed=%d Total=%d unexpectedMissed=%+v, want at most 1 allowlisted v0.1.0 type-assert miss",
				rep.Detected, rep.Missed, rep.TotalGuards, unexpectedMissed)
		}
		if rep.Ineligible != 18 || len(rep.IneligibleGuards) != 18 {
			t.Fatalf("guards_trusted Ineligible=%d len=%d, want 18; got=%+v", rep.Ineligible, len(rep.IneligibleGuards), rep.IneligibleGuards)
		}
		var reasons strings.Builder
		for _, ig := range rep.IneligibleGuards {
			reasons.WriteString(ig.Reason + "\n")
		}
		for _, wantSub := range []string{
			"trusted type *net/http.Request",
			"trusted type *testing.T",
			"trusted type *testing.B",
			"trusted type *testing.F",
			"trusted type *testing.M",
			"trusted type *testing.PB",
			"error-checked (T, error) call",
		} {
			if !strings.Contains(reasons.String(), wantSub) {
				t.Errorf("guards_trusted reasons missing %q:\n%s", wantSub, reasons.String())
			}
		}

		// End-to-end flow-aware verification confirms 9/9 detection including `r, _ := x.(*http.Request)`.
		flowRep, err := runGuardDeletionPackages(dir, []string{"./..."}, cfg, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(guards_trusted, flow): %v", err)
		}
		if flowRep.TotalGuards != 9 || flowRep.Detected != 9 || flowRep.Missed != 0 || flowRep.Errors != 0 || flowRep.RecallRate != 1.0 {
			t.Fatalf("guards_trusted flow report = Total:%d Detected:%d Missed:%d Errors:%d Recall:%.2f; results=%+v",
				flowRep.TotalGuards, flowRep.Detected, flowRep.Missed, flowRep.Errors, flowRep.RecallRate, flowRep.Results)
		}
	})

	t.Run("classifies non-panicking array-pointer, unevaluated range, and unsafe guards as ineligible", func(t *testing.T) {
		rep, err := RunGuardDeletion(filepath.Join("testdata", "array_guards"), nilguard.Config{
			Strict:        true,
			DisableNoLint: true,
		})
		if err != nil {
			t.Fatalf("RunGuardDeletion(array_guards): %v", err)
		}
		if rep.Ineligible != 12 || len(rep.IneligibleGuards) != 12 {
			t.Fatalf("Ineligible = %d (len %d), want 12; got=%+v", rep.Ineligible, len(rep.IneligibleGuards), rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if !strings.Contains(ig.Reason, "non-panicking") {
				t.Errorf("unexpected reason for %+v: %q", ig.Site, ig.Reason)
			}
		}
		// With flow-1, UnsafeSizeofPlusRealDeref skips unevaluated unsafe.Sizeof(*it)
		// (line 45) and reports the real deref it.V (line 46 col 13), while
		// RangeDerefTwoVars (*p at line 65) and RangeFieldSliceIndexOnly (h.Slice
		// at line 76) are detected at their exact dereference locations.
		detectedByLine := make(map[int]DeletionResult)
		for _, r := range rep.Results {
			if r.Detected {
				detectedByLine[r.Site.Line] = r
			}
		}
		for _, want := range []struct {
			guardLine int
			ptr       string
			diagLine  int
		}{
			{guardLine: 42, ptr: "it", diagLine: 46},
			{guardLine: 61, ptr: "p", diagLine: 65},
			{guardLine: 72, ptr: "h", diagLine: 76},
		} {
			res, ok := detectedByLine[want.guardLine]
			if !ok {
				t.Errorf("expected guard on %q (line %d) in array_guards to be detected; results=%+v", want.ptr, want.guardLine, rep.Results)
				continue
			}
			if len(res.Diagnostics) == 0 || res.Diagnostics[0].Line != want.diagLine {
				t.Errorf("guard on %q (line %d) matched diagnostics %+v, want line %d", want.ptr, want.guardLine, res.Diagnostics, want.diagLine)
			}
		}

		// Verify with a controlled oracle that a diagnostic placed only at
		// unevaluated unsafe.Sizeof(*it) (line 45) is NOT falsely credited as
		// detecting UnsafeSizeofPlusRealDeref (real deref is it.V at line 46).
		unevalOracle := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "array_guards_uneval_oracle",
				Doc:  "oracle reporting only at unevaluated unsafe.Sizeof(*it) line 45",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutatedLine42 := false
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" && tf.Line(ifStmt.Pos()) == 42 {
									mutatedLine42 = true
								}
							}
							return true
						})
						if mutatedLine42 {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(45) + token.Pos(21),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  `unguarded use of "it"`,
							})
						}
					}
					return nil, nil
				},
			}, nil
		}
		unevalRep, err := runGuardDeletionPackages(filepath.Join("testdata", "array_guards"), []string{"./..."}, nilguard.Config{
			Strict:        true,
			DisableNoLint: true,
		}, unevalOracle)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(array_guards, uneval oracle): %v", err)
		}
		if unevalRep.Detected != 0 {
			t.Errorf("diagnostic at unevaluated unsafe.Sizeof(*it) must not match post-use it.V; got Detected=%d results=%+v",
				unevalRep.Detected, unevalRep.Results)
		}

		// Verify with an independent oracle that all 7 eligible array_guards sites
		// (including UnsafeSizeofPlusRealDeref at it.V line 46, array index/slice/range,
		// and RangeDerefWithBodyDeref at p[i] line 55) match exact postUse locations.
		type arrayOracleRule struct {
			guardLine int
			diagLine  int
			diagCol   int
			target    string
		}
		arrayRules := []arrayOracleRule{
			{guardLine: 17, diagLine: 20, diagCol: 9, target: "p"},
			{guardLine: 24, diagLine: 27, diagCol: 9, target: "p"},
			{guardLine: 31, diagLine: 35, diagCol: 20, target: "p"}, // RangeStmt altCol on `p`
			{guardLine: 42, diagLine: 46, diagCol: 13, target: "it"},
			{guardLine: 50, diagLine: 55, diagCol: 10, target: "p"},
			{guardLine: 61, diagLine: 65, diagCol: 20, target: "p"},
			{guardLine: 72, diagLine: 76, diagCol: 17, target: "h"},
		}
		arrayOracle := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "array_guards_exact_oracle",
				Doc:  "independent oracle reporting at exact panicking dereference sites in array_guards",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutatedLines := make(map[int]bool)
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
									mutatedLines[tf.Line(ifStmt.Pos())] = true
								}
							}
							return true
						})
						for _, r := range arrayRules {
							if mutatedLines[r.guardLine] {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `unguarded use of "` + r.target + `"`,
								})
							}
						}
					}
					return nil, nil
				},
			}, nil
		}
		oracleRep, err := runGuardDeletionPackages(filepath.Join("testdata", "array_guards"), []string{"./..."}, nilguard.Config{
			Strict:        true,
			DisableNoLint: true,
		}, arrayOracle)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(array_guards, oracle): %v", err)
		}
		if oracleRep.TotalGuards != 7 || oracleRep.Detected != 7 || oracleRep.Missed != 0 || oracleRep.Errors != 0 {
			t.Fatalf("array_guards oracle report = Total:%d Detected:%d Missed:%d Errors:%d; results=%+v",
				oracleRep.TotalGuards, oracleRep.Detected, oracleRep.Missed, oracleRep.Errors, oracleRep.Results)
		}
	})

	t.Run("respects DisableNoLint toggle for ineligible vs detected recall", func(t *testing.T) {
		dir := filepath.Join("testdata", "nolint_guard")

		ineligibleRep, err := RunGuardDeletion(dir, nilguard.Config{Strict: true, DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolint_guard, DisableNoLint=false): %v", err)
		}
		if ineligibleRep.TotalGuards != 0 || ineligibleRep.Missed != 0 || ineligibleRep.Detected != 0 || ineligibleRep.Ineligible != 1 {
			t.Errorf("DisableNoLint=false report = %+v, want Total=0 Missed=0 Detected=0 Ineligible=1", ineligibleRep)
		}
		if len(ineligibleRep.IneligibleGuards) != 1 || ineligibleRep.IneligibleGuards[0].Reason != "suppressed by nolint" {
			t.Errorf("DisableNoLint=false IneligibleGuards = %+v, want suppressed by nolint", ineligibleRep.IneligibleGuards)
		}

		detectedRep, err := RunGuardDeletion(dir, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolint_guard, DisableNoLint=true): %v", err)
		}
		if detectedRep.TotalGuards != 1 || detectedRep.Detected != 1 || detectedRep.Missed != 0 || detectedRep.Ineligible != 0 || detectedRep.RecallRate != 1.0 {
			t.Errorf("DisableNoLint=true report = %+v, want Total=1 Detected=1 Missed=0 Ineligible=0 Recall=1.0", detectedRep)
		}
	})

	t.Run("zero-guard package reports zero recall without error", func(t *testing.T) {
		rep, err := RunGuardDeletion(filepath.Join("testdata", "clean"), nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(clean): %v", err)
		}
		if rep.TotalGuards != 0 || rep.Ineligible != 0 || rep.RecallRate != 0 || len(rep.Results) != 0 {
			t.Errorf("clean recall report = %+v, want all zero", rep)
		}
	})

	t.Run("local variable used only inside guard body compiles cleanly under condition-only mutation", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "localvar.go"), `package localvar

type Item struct{ V int }

func WithLocalOnlyInGuard(it *Item) int {
	msg := "nil item"
	if it == nil {
		panic(msg)
	}
	return it.V
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(localvar): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Errors != 0 || rep.Detected != 1 || rep.RecallRate != 1.0 {
			t.Errorf("localvar recall report = %+v, want Total=1 Errors=0 Detected=1 Recall=1.0", rep)
		}
	})

	t.Run("invalid config and missing dir return errors", func(t *testing.T) {
		if _, err := RunGuardDeletion(filepath.Join("testdata", "clean"), nilguard.Config{TrustedTypes: []string{""}}); err == nil {
			t.Errorf("RunGuardDeletion(invalid cfg) = nil error, want error")
		}
		if _, err := RunGuardDeletion(filepath.Join("testdata", "missing"), nilguard.DefaultConfig()); err == nil {
			t.Errorf("RunGuardDeletion(missing dir) = nil error, want error")
		}
	})
}

func TestRunGuardDeletionPackages(t *testing.T) {
	cfg := nilguard.Config{Strict: true, DisableNoLint: true}

	t.Run("honors package patterns instead of scanning entire directory tree", func(t *testing.T) {
		cleanRep, err := RunGuardDeletionPackages("testdata", []string{"./clean"}, cfg)
		if err != nil {
			t.Fatalf("RunGuardDeletionPackages(./clean) unexpected error: %v", err)
		}
		if cleanRep.TotalGuards != 0 || cleanRep.Ineligible != 0 {
			t.Fatalf("./clean report = %+v, want 0 guards and 0 ineligible", cleanRep)
		}

		subRep, err := RunGuardDeletionPackages("testdata", []string{"./nolint_guard"}, cfg)
		if err != nil {
			t.Fatalf("RunGuardDeletionPackages(./nolint_guard) unexpected error: %v", err)
		}
		if subRep.TotalGuards != 1 || subRep.Detected != 1 || subRep.Missed != 0 || subRep.RecallRate != 1.0 {
			t.Fatalf("./nolint_guard report = %+v, want Total=1 Detected=1 Missed=0 Recall=1.0", subRep)
		}
		if got, want := subRep.Results[0].Site.File, "nolint_guard/nolint_guard.go"; got != want {
			t.Errorf("Site.File = %q, want %q", got, want)
		}
		if got, want := subRep.Results[0].Diagnostics[0].File, "nolint_guard/nolint_guard.go"; got != want {
			t.Errorf("Diagnostics[0].File = %q, want %q", got, want)
		}
	})

	for _, tc := range []struct {
		name     string
		patterns []string
		wantErr  string
	}{
		{name: "empty patterns rejected", patterns: nil, wantErr: "package patterns must not be empty"},
		{name: "blank pattern rejected", patterns: []string{"./clean", " "}, wantErr: "package patterns[1] must not be empty"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := RunGuardDeletionPackages("testdata", tc.patterns, cfg)
			if err == nil || !strings.Contains(err.Error(), tc.wantErr) {
				t.Fatalf("RunGuardDeletionPackages() err = %v, want substring %q", err, tc.wantErr)
			}
		})
	}
}

func TestRunGuardDeletionIneligibleConstructorsAndFlow(t *testing.T) {
	modRoot := t.TempDir()
	for _, sub := range []string{"awsmod/aws", "k8smod/ptr", "app"} {
		if err := os.MkdirAll(filepath.Join(modRoot, sub), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", sub, err)
		}
	}
	writeTestFile(t, filepath.Join(modRoot, "awsmod", "go.mod"), "module github.com/aws/aws-sdk-go-v2\n\ngo 1.25\n")
	writeTestFile(t, filepath.Join(modRoot, "awsmod", "aws", "aws.go"), `package aws

import "time"

func String(v string) *string       { return &v }
func Int32(v int32) *int32          { return &v }
func Int64(v int64) *int64          { return &v }
func Bool(v bool) *bool             { return &v }
func Float32(v float32) *float32    { return &v }
func Float64(v float64) *float64    { return &v }
func Time(v time.Time) *time.Time   { return &v }
`)
	writeTestFile(t, filepath.Join(modRoot, "k8smod", "go.mod"), "module k8s.io/utils\n\ngo 1.25\n")
	writeTestFile(t, filepath.Join(modRoot, "k8smod", "ptr", "ptr.go"), `package ptr

func To[T any](v T) *T { return &v }
`)
	writeTestFile(t, filepath.Join(modRoot, "go.mod"), `module example.com/ctortest

go 1.25

require (
	github.com/aws/aws-sdk-go-v2 v0.0.0
	k8s.io/utils v0.0.0
)

replace (
	github.com/aws/aws-sdk-go-v2 => ./awsmod
	k8s.io/utils => ./k8smod
)
`)
	writeTestFile(t, filepath.Join(modRoot, "app", "app.go"), `package app

import (
	"errors"
	"time"

	"github.com/aws/aws-sdk-go-v2/aws"
	"k8s.io/utils/ptr"
)

type User struct{ Name string }
type CustomTrusted struct{ ID string }

func fetch() (*User, error) { return &User{Name: "a"}, nil }
func reset(u **User)        { *u = nil }

// --- Ineligible constructors & trusted types ---

func AWSString() string {
	s := aws.String("hi")
	if s == nil {
		return ""
	}
	return *s
}

func AWSInt64() int64 {
	n := aws.Int64(42)
	if n == nil {
		return 0
	}
	return *n
}

func AWSTime() int64 {
	tm := aws.Time(time.Time{})
	if tm == nil {
		return 0
	}
	return tm.Unix()
}

func K8sPtrToInferred() int {
	n := ptr.To(7)
	if n == nil {
		return 0
	}
	return *n
}

func K8sPtrToExplicit() string {
	s := ptr.To[string]("ok")
	if s == nil {
		return ""
	}
	return *s
}

func CustomTrustedType(c *CustomTrusted) string {
	if c == nil {
		return ""
	}
	return c.ID
}

// --- Ineligible error/nil control-flow branches ---

func ErrCheckedInThen() string {
	if u, err := fetch(); err == nil {
		if u == nil {
			return ""
		}
		return u.Name
	}
	return ""
}

func ErrCheckedInElse() string {
	if u, err := fetch(); err != nil {
		return ""
	} else {
		if u == nil {
			return ""
		}
		return u.Name
	}
}

func ErrCheckedOrExit(flag bool) (string, error) {
	u, err := fetch()
	if err != nil || flag {
		return "", errors.New("abort")
	}
	if u == nil {
		return "", nil
	}
	return u.Name, nil
}

func ShortCircuitProtected(u *User) bool {
	if u == nil {
		return false
	}
	return u != nil && u.Name != ""
}

func ShortCircuitOrProtected(u *User) bool {
	if u == nil {
		return true
	}
	return u == nil || u.Name == ""
}

func NegatedErrGuard() string {
	u, err := fetch()
	if !(err == nil) {
		return ""
	}
	if u == nil {
		return ""
	}
	return u.Name
}

// --- Eligible controls (must stay in recall denominator and be detected) ---

func EligibleErrAndDoesNotGuarantee(flag bool) string {
	u, err := fetch()
	if err != nil && flag {
		return ""
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleErrOverwrittenBeforeCheck() string {
	u, err := fetch()
	err = errors.New("different")
	if err != nil {
		return ""
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleErrNoEarlyExit() string {
	u, err := fetch()
	if err != nil {
		_ = err.Error()
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleLoopMutated(users []*User) string {
	u := &User{Name: "init"}
	for _, next := range users {
		if u == nil {
			return ""
		}
		_ = u.Name
		u = next
	}
	return ""
}

func EligibleAddrTakenInvalidates() string {
	u := &User{Name: "init"}
	reset(&u)
	if u == nil {
		return ""
	}
	return u.Name
}

func fetchTrusted() (*CustomTrusted, error) {
	return &CustomTrusted{ID: "id"}, nil
}

func EligibleTrustedZeroVal(flag bool, src *CustomTrusted) string {
	var c *CustomTrusted
	if flag {
		c = src
	}
	if c == nil {
		return ""
	}
	return c.ID
}

func EligibleTrustedBranchNil(c *CustomTrusted, clear bool) string {
	if clear {
		c = nil
	}
	if c == nil {
		return ""
	}
	return c.ID
}

func EligibleTrustedTypedNil() string {
	c := (*CustomTrusted)(nil)
	if c == nil {
		return ""
	}
	return c.ID
}

func EligibleTrustedDiscardedErr() string {
	c, _ := fetchTrusted()
	if c == nil {
		return ""
	}
	return c.ID
}
`)

	cfg := nilguard.Config{
		Strict:        true,
		DisableNoLint: true,
		TrustedTypes:  []string{"*example.com/ctortest/app.CustomTrusted"},
	}
	rep, err := RunGuardDeletionPackages(modRoot, []string{"./app"}, cfg)
	if err != nil {
		t.Fatalf("RunGuardDeletionPackages(ctortest) unexpected error: %v", err)
	}
	if rep.Errors != 0 || rep.Missed != 0 {
		t.Fatalf("ctortest Errors=%d Missed=%d, want 0; results=%+v", rep.Errors, rep.Missed, rep.Results)
	}
	if rep.TotalGuards != 9 || rep.Detected != 9 || rep.RecallRate != 1.0 {
		t.Fatalf("ctortest Total=%d Detected=%d Recall=%.2f, want 9, 9, 1.00; results=%+v",
			rep.TotalGuards, rep.Detected, rep.RecallRate, rep.Results)
	}
	if rep.Ineligible != 12 {
		t.Fatalf("ctortest Ineligible=%d, want 12; got=%+v", rep.Ineligible, rep.IneligibleGuards)
	}

	var reasonText strings.Builder
	for _, ig := range rep.IneligibleGuards {
		reasonText.WriteString(ig.Reason + "\n")
	}
	for _, want := range []string{
		"github.com/aws/aws-sdk-go-v2/aws.String",
		"github.com/aws/aws-sdk-go-v2/aws.Int64",
		"github.com/aws/aws-sdk-go-v2/aws.Time",
		"k8s.io/utils/ptr.To",
		"trusted type *example.com/ctortest/app.CustomTrusted",
		"error-checked (T, error) call",
		"subsequent dereference independently nil-guarded",
	} {
		if !strings.Contains(reasonText.String(), want) {
			t.Errorf("ctortest IneligibleGuards missing %q:\n%s", want, reasonText.String())
		}
	}
}

func TestRunGuardDeletionErrorsAsType(t *testing.T) {
	t.Run("isErrorsAsTypeCall and condImpliesBoolVar unit checks", func(t *testing.T) {
		errPkg := types.NewPackage("errors", "errors")
		asTypeFn := types.NewFunc(token.NoPos, errPkg, "AsType", types.NewSignatureType(nil, nil, nil, nil, nil, false))
		selIdent := &ast.Ident{Name: "AsType"}
		okIdent := &ast.Ident{Name: "ok"}
		otherIdent := &ast.Ident{Name: "other"}
		okVar := types.NewVar(token.NoPos, nil, "ok", types.Typ[types.Bool])

		info := &types.Info{
			Uses: map[*ast.Ident]types.Object{
				selIdent: asTypeFn,
				okIdent:  okVar,
			},
		}
		call := &ast.CallExpr{
			Fun: &ast.IndexExpr{
				X: &ast.SelectorExpr{X: &ast.Ident{Name: "errors"}, Sel: selIdent},
			},
		}
		if !isErrorsAsTypeCall(info, call) {
			t.Errorf("isErrorsAsTypeCall(errors.AsType[T]) = false, want true")
		}
		if !condImpliesBoolVar(info, okIdent, okVar, true) {
			t.Errorf("condImpliesBoolVar(ok, true) = false, want true")
		}
		if !condImpliesBoolVar(info, &ast.UnaryExpr{Op: token.NOT, X: okIdent}, okVar, false) {
			t.Errorf("condImpliesBoolVar(!ok, false) = false, want true")
		}
		if condImpliesBoolVar(info, &ast.BinaryExpr{Op: token.LOR, X: okIdent, Y: otherIdent}, okVar, true) {
			t.Errorf("condImpliesBoolVar(ok || other, true) = true, want false")
		}
	})

	if version.Compare(runtime.Version(), "go1.26") < 0 {
		t.Skipf("stdlib errors.AsType requires Go 1.26+ (running %s)", runtime.Version())
	}

	t.Run("end-to-end stdlib errors.AsType on Go 1.26+", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/astype\n\ngo 1.26\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package astype

import "errors"

type CustomErr struct{ Msg string }

func (e *CustomErr) Error() string { return e.Msg }

func IneligibleIfInit(err error) string {
	if target, ok := errors.AsType[*CustomErr](err); ok {
		if target == nil {
			return ""
		}
		return target.Msg
	}
	return ""
}

func IneligibleEarlyExit(err error) string {
	target, ok := errors.AsType[*CustomErr](err)
	if !ok {
		return ""
	}
	if target == nil {
		return ""
	}
	return target.Msg
}

func EligibleDiscardedOK(err error) string {
	target, _ := errors.AsType[*CustomErr](err)
	if target == nil {
		return ""
	}
	return target.Msg
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(astype) unexpected error: %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.Errors != 0 {
			t.Fatalf("astype Total=%d Detected=%d Missed=%d Errors=%d, want 1/1/0/0; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Results)
		}
		if rep.Ineligible != 2 {
			t.Fatalf("astype Ineligible=%d, want 2; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if !strings.Contains(ig.Reason, "errors.As/errors.AsType") {
				t.Errorf("unexpected reason: %q", ig.Reason)
			}
		}
	})
}

func TestAnalyzePackages(t *testing.T) {
	t.Run("analyzes only matched package patterns", func(t *testing.T) {
		rep, err := AnalyzePackages("testdata", []string{"./clean"}, nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzePackages(./clean) unexpected error: %v", err)
		}
		if rep.Files != 1 || len(rep.Findings) != 0 {
			t.Errorf("AnalyzePackages(./clean) got Files=%d Findings=%d, want 1 and 0", rep.Files, len(rep.Findings))
		}

		inputPatterns := []string{" ./clean ", "./findings"}
		multi, err := AnalyzePackagesWithOptions("testdata", inputPatterns, AnalyzeOptions{
			Repo:   "custom-repo",
			Commit: " 0123456789abcdef0123456789abcdef01234567 ",
			Config: nilguard.Config{ExcludeTests: true},
		})
		if err != nil {
			t.Fatalf("AnalyzePackagesWithOptions(./clean, ./findings) unexpected error: %v", err)
		}
		inputPatterns[0] = "mutated"
		if multi.Repo != "custom-repo" || multi.Commit != "0123456789abcdef0123456789abcdef01234567" ||
			!slices.Equal(multi.Packages, []string{"./clean", "./findings"}) ||
			!multi.ExcludeTests || multi.IncludeGenerated {
			t.Errorf("multi metadata = (Repo=%q Commit=%q Packages=%v ExcludeTests=%t IncludeGenerated=%t), want (\"custom-repo\", 0123..., [./clean ./findings], true, false)",
				multi.Repo, multi.Commit, multi.Packages, multi.ExcludeTests, multi.IncludeGenerated)
		}
		if multi.Files != 2 || len(multi.Findings) != 4 || multi.Suppressions != 2 {
			t.Errorf("multi report = Files:%d Findings:%d Suppressions:%d, want 2, 4, 2",
				multi.Files, len(multi.Findings), multi.Suppressions)
		}
	})

	errCases := []struct {
		name     string
		patterns []string
		wantErr  string
	}{
		{
			name:     "empty patterns rejected",
			patterns: nil,
			wantErr:  "package patterns must not be empty",
		},
		{
			name:     "blank pattern entry rejected",
			patterns: []string{"./clean", "   "},
			wantErr:  "package patterns[1] must not be empty",
		},
	}
	for _, tc := range errCases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := AnalyzePackages("testdata", tc.patterns, nilguard.DefaultConfig())
			if err == nil || !strings.Contains(err.Error(), tc.wantErr) {
				t.Fatalf("AnalyzePackages() err = %v, want substring %q", err, tc.wantErr)
			}
		})
	}
}

func TestRunGuardDeletionOverlayAndMultiPackage(t *testing.T) {
	t.Run("runs directly on internal/analyzer with external module deps", func(t *testing.T) {
		rep, err := RunGuardDeletion(filepath.Join("..", "analyzer"), nilguard.Config{
			Strict:        true,
			DisableNoLint: true,
			ExcludeTests:  true,
		})
		if err != nil {
			t.Fatalf("RunGuardDeletion(../analyzer) unexpected error: %v", err)
		}
		t.Logf("internal/analyzer guard-deletion recall: total=%d detected=%d missed=%d errors=%d ineligible=%d rate=%.2f",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Ineligible, rep.RecallRate)
		if rep.Errors != 0 || rep.BaselineConflicts != 0 {
			t.Fatalf("RunGuardDeletion(../analyzer) Errors=%d BaselineConflicts=%d, want 0/0; results=%+v",
				rep.Errors, rep.BaselineConflicts, rep.Results)
		}
		if rep.TotalGuards == 0 || rep.Detected == 0 {
			t.Fatalf("RunGuardDeletion(../analyzer) TotalGuards=%d Detected=%d, want both > 0", rep.TotalGuards, rep.Detected)
		}

		// flow-1 tracks bare pointer variables only; compound selector/field
		// guards (e.g., s.Body, s.Call in flow_checks.go) are tracked once
		// flow-2 lands. Every bare-pointer guard in internal/analyzer must be
		// detected.
		var unexpectedMissed []GuardSite
		for _, res := range rep.Results {
			if res.Err != nil || res.Detected {
				continue
			}
			if res.Site.File == "flow_checks.go" && strings.Contains(res.Site.Pointer, ".") {
				t.Logf("allowlisted flow-1 compound field-path miss (tracked in flow-2): %+v", res.Site)
				continue
			}
			unexpectedMissed = append(unexpectedMissed, res.Site)
		}
		if len(unexpectedMissed) > 0 {
			t.Fatalf("RunGuardDeletion(../analyzer) had %d unexpected missed guard(s): %+v",
				len(unexpectedMissed), unexpectedMissed)
		}
	})

	t.Run("handles multi-package module with intra-module sibling imports", func(t *testing.T) {
		modRoot := t.TempDir()
		writeTestFile(t, filepath.Join(modRoot, "go.mod"), "module example.com/multimod\n\ngo 1.25\n")
		if err := os.MkdirAll(filepath.Join(modRoot, "model"), 0o755); err != nil {
			t.Fatalf("mkdir model: %v", err)
		}
		if err := os.MkdirAll(filepath.Join(modRoot, "service"), 0o755); err != nil {
			t.Fatalf("mkdir service: %v", err)
		}
		writeTestFile(t, filepath.Join(modRoot, "model", "user.go"), `package model

type User struct {
	Name string
}
`)
		writeTestFile(t, filepath.Join(modRoot, "service", "greet.go"), `package service

import "example.com/multimod/model"

func Greet(u *model.User) string {
	if u == nil {
		return "guest"
	}
	return u.Name
}
`)
		rep, err := RunGuardDeletion(modRoot, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(multimod) unexpected error: %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("multimod recall report = %+v, want Total=1 Detected=1 Errors=0 Recall=1.0", rep)
		}
		if len(rep.Results) != 1 || len(rep.Results[0].Diagnostics) == 0 {
			t.Fatalf("expected matched diagnostics for multimod guard: %+v", rep.Results)
		}
		if got, want := rep.Results[0].Diagnostics[0].File, rep.Results[0].Site.File; got != want {
			t.Errorf("Diagnostics[0].File = %q, want %q", got, want)
		}
	})
}

func TestRunGuardDeletionExcludesPreGuardAndNestedFuncLit(t *testing.T) {
	t.Run("unconditional pre-guard deref is classified ineligible rather than missed", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/preguard\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "preguard.go"), `package preguard

type User struct{ Name string }

func PreAndPost(u *User) string {
	_ = u.Name
	if u == nil {
		return ""
	}
	return u.Name
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(preguard) unexpected error: %v", err)
		}
		if rep.TotalGuards != 0 || rep.Missed != 0 || rep.Ineligible != 1 || rep.Errors != 0 {
			t.Fatalf("preguard report = %+v, want Total=0 Missed=0 Ineligible=1 Errors=0", rep)
		}
		if !strings.Contains(rep.IneligibleGuards[0].Reason, "already dereferenced before guard") {
			t.Errorf("IneligibleGuards[0].Reason = %q, want substring %q", rep.IneligibleGuards[0].Reason, "already dereferenced before guard")
		}
	})

	t.Run("conditional pre-guard deref stays eligible and pre-guard diagnostic does not falsely mark detected", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/condpreguard\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "condpreguard.go"), `package condpreguard

type User struct{ Name string }

func CondPreAndPost(flag bool, u *User) string {
	if flag {
		_ = u.Name
	}
	if u == nil {
		return ""
	}
	return u.Name
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(condpreguard) unexpected error: %v", err)
		}
		if rep.TotalGuards != 1 || rep.Ineligible != 0 || rep.Errors != 0 || len(rep.Results) != 1 {
			t.Fatalf("condpreguard report = %+v, want Total=1 Ineligible=0 Errors=0", rep)
		}
		// On v0.1.0 (flow-insensitive), only the pre-guard line is reported so
		// Detected==0; once v0.2.0 flow analysis lands, post-guard line 12 is
		// reported and Detected==1. Either way, no pre-guard diagnostic may match.
		for _, d := range rep.Results[0].Diagnostics {
			if d.Line <= rep.Results[0].Site.Line {
				t.Errorf("pre-guard diagnostic at line %d falsely matched guard at line %d", d.Line, rep.Results[0].Site.Line)
			}
		}
	})

	t.Run("suppressed outer deref is ineligible with DisableNoLint=false and detected when DisableNoLint=true", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nestedlit\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "nested.go"), `package nestedlit

type User struct{ Name string }

func OuterWithNestedLit(u *User) string {
	if u == nil {
		return ""
	}
	fn := func(u *User) {
		_ = u.Name
	}
	fn(nil)
	return u.Name //nolint:nilguard // keep outer post-guard deref suppressed when DisableNoLint is false
}
`)
		ineligibleRep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nested, DisableNoLint=false): %v", err)
		}
		if ineligibleRep.TotalGuards != 0 || ineligibleRep.Ineligible != 1 || ineligibleRep.Missed != 0 || ineligibleRep.Errors != 0 {
			t.Fatalf("nested DisableNoLint=false report = %+v, want Total=0 Ineligible=1 Missed=0 Errors=0", ineligibleRep)
		}
		if ineligibleRep.IneligibleGuards[0].Reason != "suppressed by nolint" {
			t.Errorf("IneligibleGuards[0].Reason = %q, want suppressed by nolint", ineligibleRep.IneligibleGuards[0].Reason)
		}

		detectedRep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nested, DisableNoLint=true): %v", err)
		}
		if detectedRep.TotalGuards != 1 || detectedRep.Detected != 1 || detectedRep.Missed != 0 || detectedRep.Errors != 0 {
			t.Fatalf("nested DisableNoLint=true report = %+v, want Total=1 Detected=1 Missed=0 Errors=0", detectedRep)
		}
	})

	t.Run("matchDeletionFindings enforces post-guard bounds, exact postUse locations, and nested FuncLit exclusion", func(t *testing.T) {
		target := guardTarget{
			site:        GuardSite{File: "a.go", Line: 10, Pointer: "u", Kind: "return"},
			baseFile:    "a.go",
			funcEndLine: 25,
			postUses: []guardUseLoc{
				{line: 14, col: 2},
				{line: 16, col: 5},
				{line: 18, col: 3},
				{line: 23, col: 9, altCol: 19},
			},
			nestedLitSpans: []posSpan{
				{startLine: 14, startCol: 10, endLine: 16, endCol: 2},
				{startLine: 17, startCol: 5, endLine: 22, endCol: 2},
				{startLine: 19, startCol: 6, endLine: 21, endCol: 3},
			},
			allowedLitSpans: []posSpan{
				{startLine: 17, startCol: 5, endLine: 22, endCol: 2},
			},
		}

		tests := []struct {
			name    string
			finding Finding
			want    bool
		}{
			{
				name:    "before guard rejected",
				finding: Finding{File: "a.go", Line: 8, Col: 5, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "on guard line rejected",
				finding: Finding{File: "a.go", Line: 10, Col: 5, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "inside non-allowed nested FuncLit body rejected",
				finding: Finding{File: "a.go", Line: 15, Col: 3, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "inside allowed nested FuncLit body accepted",
				finding: Finding{File: "a.go", Line: 18, Col: 3, Message: `pointer "u" unguarded`},
				want:    true,
			},
			{
				name:    "inside non-allowed inner FuncLit nested within allowed FuncLit rejected",
				finding: Finding{File: "a.go", Line: 20, Col: 4, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "same line after FuncLit start rejected",
				finding: Finding{File: "a.go", Line: 14, Col: 18, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "same line before FuncLit start accepted",
				finding: Finding{File: "a.go", Line: 14, Col: 2, Message: `pointer "u" unguarded`},
				want:    true,
			},
			{
				name:    "same line after FuncLit end accepted",
				finding: Finding{File: "a.go", Line: 16, Col: 5, Message: `pointer "u" unguarded`},
				want:    true,
			},
			{
				name:    "post-guard outer deref accepted",
				finding: Finding{File: "a.go", Line: 23, Col: 9, Message: `pointer "u" unguarded`},
				want:    true,
			},
			{
				name:    "post-guard altCol accepted",
				finding: Finding{File: "a.go", Line: 23, Col: 19, Message: `pointer "u" unguarded`},
				want:    true,
			},
			{
				name:    "bogus col 1 on valid post-use line rejected",
				finding: Finding{File: "a.go", Line: 23, Col: 1, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "wrong column on valid post-use line rejected",
				finding: Finding{File: "a.go", Line: 23, Col: 12, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "wrong post-guard line not in postUses rejected",
				finding: Finding{File: "a.go", Line: 24, Col: 9, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "after function end rejected",
				finding: Finding{File: "a.go", Line: 26, Col: 9, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "different file rejected",
				finding: Finding{File: "b.go", Line: 23, Col: 9, Message: `pointer "u" unguarded`},
				want:    false,
			},
			{
				name:    "different pointer rejected",
				finding: Finding{File: "a.go", Line: 23, Col: 9, Message: `pointer "v" unguarded`},
				want:    false,
			},
		}

		for _, tc := range tests {
			t.Run(tc.name, func(t *testing.T) {
				diff := DiffReport{Added: []Finding{tc.finding}}
				got := len(matchDeletionFindings(Report{}, diff, target)) > 0
				if got != tc.want {
					t.Errorf("matchDeletionFindings(%+v) = %v, want %v", tc.finding, got, tc.want)
				}
			})
		}

		// Target with no recorded postUses must never match.
		noPostUses := target
		noPostUses.postUses = nil
		if matched := matchDeletionFindings(Report{}, DiffReport{Added: []Finding{{File: "a.go", Line: 23, Col: 9, Message: `pointer "u" unguarded`}}}, noPostUses); len(matched) != 0 {
			t.Errorf("matchDeletionFindings(empty postUses) = %+v, want empty", matched)
		}
	})

	t.Run("reclassifying baseline NG004 into NG001 at same location is rejected", func(t *testing.T) {
		target := guardTarget{
			site:        GuardSite{File: "sub/a.go", Line: 10, Pointer: "u", Kind: "return"},
			baseFile:    "a.go",
			funcEndLine: 30,
			postUses: []guardUseLoc{
				{line: 20, col: 9},
				{line: 22, col: 9},
			},
		}

		baseline := Report{
			Findings: []Finding{
				{
					File:     "a.go",
					Line:     20,
					Col:      9,
					Category: nilguard.CategoryIncompleteGuard,
					Message:  `pointer "u" has an incomplete nil guard`,
				},
				{
					File:     "other.go",
					Line:     20,
					Col:      9,
					Category: nilguard.CategoryIncompleteGuard,
					Message:  `pointer "u" in another file`,
				},
			},
		}
		afterReclassifiedOnly := Report{
			Findings: []Finding{
				{
					File:     "a.go",
					Line:     20,
					Col:      9,
					Category: nilguard.CategoryUnguardedPointer,
					Message:  `pointer "u" is used in this function but never nil-checked`,
				},
			},
		}
		diff := DiffReports(baseline, afterReclassifiedOnly)
		if len(diff.Added) != 1 {
			t.Fatalf("DiffReports() len(Added) = %d, want 1", len(diff.Added))
		}
		if matched := matchDeletionFindings(baseline, diff, target); len(matched) != 0 {
			t.Fatalf("matchDeletionFindings() falsely matched NG004->NG001 reclassification: %+v", matched)
		}

		// Also verify normalization when baseline uses root-relative path and diff uses pkg-relative path.
		baselineRootRel := Report{
			Findings: []Finding{
				{
					File:     "sub/a.go",
					Line:     20,
					Col:      9,
					Category: nilguard.CategoryIncompleteGuard,
					Message:  `pointer "u" has an incomplete nil guard`,
				},
			},
		}
		if matched := matchDeletionFindings(baselineRootRel, diff, target); len(matched) != 0 {
			t.Fatalf("matchDeletionFindings() failed root-relative normalization: %+v", matched)
		}

		// A genuinely new finding at a different line must still be matched.
		afterWithNewSite := Report{
			Findings: append(slices.Clone(afterReclassifiedOnly.Findings), Finding{
				File:     "a.go",
				Line:     22,
				Col:      9,
				Category: nilguard.CategoryUnguardedPointer,
				Message:  `pointer "u" is used in this function but never nil-checked`,
			}),
		}
		diffWithNew := DiffReports(baseline, afterWithNewSite)
		matched := matchDeletionFindings(baseline, diffWithNew, target)
		if len(matched) != 1 || matched[0].Line != 22 || matched[0].File != "sub/a.go" {
			t.Fatalf("matchDeletionFindings() = %+v, want single finding at sub/a.go:22", matched)
		}
	})

	t.Run("same location with different target (baseline NG002 on req.User vs new NG001 on req) is detected", func(t *testing.T) {
		target := guardTarget{
			site:        GuardSite{File: "sub/handler.go", Line: 10, Pointer: "req", Kind: "return"},
			baseFile:    "handler.go",
			funcEndLine: 30,
			postUses: []guardUseLoc{
				{line: 15, col: 9},
			},
		}
		baseline := Report{
			Findings: []Finding{
				{
					File:     "handler.go",
					Line:     15,
					Col:      9,
					Category: nilguard.CategoryUnguardedPath,
					Message:  `pointer path "req.User" is dereferenced without nil check`,
				},
			},
		}
		after := Report{
			Findings: []Finding{
				{
					File:     "handler.go",
					Line:     15,
					Col:      9,
					Category: nilguard.CategoryUnguardedPath,
					Message:  `pointer path "req.User" is dereferenced without nil check`,
				},
				{
					File:     "handler.go",
					Line:     15,
					Col:      9,
					Category: nilguard.CategoryUnguardedPointer,
					Message:  `pointer "req" is used in this function but never nil-checked`,
				},
			},
		}
		diff := DiffReports(baseline, after)
		matched := matchDeletionFindings(baseline, diff, target)
		if len(matched) != 1 {
			t.Fatalf("matchDeletionFindings() = %+v, want 1 match for newly exposed target \"req\"", matched)
		}
		if matched[0].Category != nilguard.CategoryUnguardedPointer || matched[0].File != "sub/handler.go" {
			t.Errorf("matched[0] = %+v, want NG001 in sub/handler.go", matched[0])
		}
	})
}

func TestRunGuardDeletionInlineSemicolonAndMixedDotImports(t *testing.T) {
	tests := []struct {
		name string
		src  string
	}{
		{
			name: "inline semicolon first import unused",
			src: `package semitest

import ("errors"; "strings")

type User struct{ Name string }

func First(u *User) (string, error) {
	if u == nil {
		return "", errors.New("nil")
	}
	return strings.ToUpper(u.Name), nil
}
`,
		},
		{
			name: "inline semicolon second import unused",
			src: `package semitest

import ("strings"; "errors")

type User struct{ Name string }

func Second(u *User) (string, error) {
	if u == nil {
		return "", errors.New("nil")
	}
	return strings.ToUpper(u.Name), nil
}
`,
		},
		{
			name: "grouped dot import unused while sibling import stays used",
			src: `package semitest

import (
	. "errors"
	"strings"
)

type User struct{ Name string }

func DotAndSibling(u *User) (string, error) {
	if u == nil {
		return "", New("nil")
	}
	return strings.ToUpper(u.Name), nil
}
`,
		},
		{
			name: "dot import kept when also used outside guard",
			src: `package semitest

import . "errors"

type User struct{ Name string }

func DotUsedOutside(u *User) (string, error) {
	if u == nil {
		return "", New("nil")
	}
	if u.Name == "" {
		return "", New("empty")
	}
	return u.Name, nil
}
`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/semitest\n\ngo 1.25\n")
			writeTestFile(t, filepath.Join(tmp, "sample.go"), tc.src)

			rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
			if err != nil {
				t.Fatalf("RunGuardDeletion() unexpected error: %v", err)
			}
			if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Errors != 0 || rep.RecallRate != 1.0 {
				t.Fatalf("report = %+v, want Total=1 Detected=1 Errors=0 Recall=1.0", rep)
			}
		})
	}
}

func TestAnalyzeDirSelfSmoke(t *testing.T) {
	repoRoot := filepath.Join("..", "..")

	t.Run("analyzes repository packages cleanly without panics or errors", func(t *testing.T) {
		// Go's ./... pattern automatically excludes testdata directories.
		// Note: on feat/public-api, v0.1.0 analyzer still reports findings inside
		// internal/analyzer and internal/corpus until v0.2.0 policy passes land;
		// the full-repo len(rep.Findings) == 0 gate is enforced in release-v0-2-0.
		rep, err := AnalyzeDir(repoRoot, nilguard.Config{ExcludeTests: true})
		if err != nil {
			t.Fatalf("AnalyzeDir(repoRoot) failed (expected 0 panics/errors): %v", err)
		}
		if rep.Files == 0 {
			t.Errorf("self-analysis Files = 0, want > 0")
		}
		if rep.NonEmptyLOC == 0 {
			t.Errorf("self-analysis NonEmptyLOC = 0, want > 0")
		}

		formatted := FormatReport(rep)
		if !strings.Contains(formatted, "Non-empty LOC:") {
			t.Errorf("FormatReport(self) missing metrics:\n%s", formatted)
		}
		t.Log("\n" + formatted)
	})

	t.Run("public API and CLI entrypoint packages report zero findings", func(t *testing.T) {
		rep, err := AnalyzePackages(repoRoot, []string{".", "./cmd/..."}, nilguard.Config{ExcludeTests: true})
		if err != nil {
			t.Fatalf("AnalyzePackages(root/cmd) unexpected error: %v", err)
		}
		if rep.Files == 0 {
			t.Fatalf("Files = 0, want > 0")
		}
		if len(rep.Findings) != 0 {
			t.Errorf("expected 0 findings on root/cmd packages, got:\n%s", FormatReport(rep))
		}

		// PR #10 replaced the legacy ./plugin stub with ./golangci, whose
		// (*nilguardPlugin).BuildAnalyzers method dereferences receiver p.cfg
		// (reported in default mode until v0.2.0 receiver policy passes land).
		// Verify ./golangci still loads and analyzes cleanly with 0 errors.
		pluginRep, err := AnalyzePackages(repoRoot, []string{"./golangci"}, nilguard.Config{ExcludeTests: true})
		if err != nil {
			t.Fatalf("AnalyzePackages(./golangci) unexpected error: %v", err)
		}
		if pluginRep.Files == 0 {
			t.Fatalf("./golangci Files = 0, want > 0")
		}
	})
}

// corpusStrictConfig returns the canonical strict analyzer configuration shared
// by Gate 5b (-strict audit sampling) and Gate 4 (guard-deletion recall),
// keeping DisableNoLint=false so suppressed-only guards are excluded from the
// Gate 4 denominator.
func corpusStrictConfig() nilguard.Config {
	return nilguard.Config{
		ExcludeTests:     true,
		IncludeGenerated: false,
		Strict:           true,
	}
}

// TestOptInLocalCorpus runs default, strict, and guard-deletion recall across
// the pinned open-source corpus when NILGUARD_CORPUS_DIR is set.
// Recommended invocation with an extended timeout for large repos (passing
// -count=1 so Go's test cache never replays stale external-checkout results):
//
//	NILGUARD_CORPUS_DIR=/path/to/corpus go test -count=1 -v -timeout=30m -run TestOptInLocalCorpus ./internal/corpus
func TestOptInLocalCorpus(t *testing.T) {
	corpusRoot := strings.TrimSpace(os.Getenv("NILGUARD_CORPUS_DIR"))
	if corpusRoot == "" {
		t.Skip("set NILGUARD_CORPUS_DIR to a directory of pre-checked-out manifest repos to run corpus dogfooding")
	}

	specs := DefaultManifest()
	if err := ValidateManifest(specs); err != nil {
		t.Fatalf("ValidateManifest(DefaultManifest()) failed: %v", err)
	}

	analyzed := 0
	recallRepos := 0
	totalGuards := 0
	defaultReports := make([]*Report, 0, len(specs))
	strictReports := make([]*Report, 0, len(specs))
	allowedRepos := make(map[string]bool, len(specs))
	for _, spec := range specs {
		allowedRepos[spec.Name] = true
	}

	maxUnsupportedByRepoReason := map[string]map[string]int{
		"chi": {
			"compound-condition": 1,
			"non-return-exit":    2,
		},
		"pgx": {
			"compound-condition": 1,
			"if-else":            1,
		},
		"connect-go": {
			"compound-condition":       4,
			"untracked-subsequent-use": 5,
		},
		"controller-runtime": {
			"compound-condition":       10,
			"non-stable-path":          1,
			"untracked-subsequent-use": 2,
		},
		"cobra": {
			"compound-condition":       3,
			"untracked-subsequent-use": 2,
		},
	}

	maxIneligibleByRepoReason := map[string]map[string]int{
		"chi": {},
		"pgx": {
			"no-subsequent-use":                          1,
			"only used in non-panicking operation":       1,
			"pass-only":                                  2,
			"pointer from error-checked (T, error) call": 1,
		},
		"connect-go": {
			"non-dominating branch guard: sibling path reaches use unguarded": 1,
			"only used in non-panicking operation":                            1,
			"outer pointer prefix d is unguarded":                             1,
			"pass-only":                                                       4,
			"pointer from error-checked (T, error) call":                      1,
		},
		"controller-runtime": {
			"outer pointer prefix c is unguarded":  2,
			"outer pointer prefix te is unguarded": 1,
			"pass-only":                            5,
			"reassigned before dereference":        3,
		},
		"cobra": {
			"no-subsequent-use": 1,
		},
	}

	for _, spec := range specs {
		repoDir := filepath.Join(corpusRoot, spec.Name)
		info, err := os.Stat(repoDir)
		if err != nil || !info.IsDir() {
			t.Fatalf("manifest repo %s missing at %s: %v", spec.Name, repoDir, err)
		}
		if err := VerifyRepoPin(repoDir, spec); err != nil {
			t.Fatalf("manifest repo %s pin verification failed: %v", spec.Name, err)
		}
		analyzed++

		t.Run(spec.Name, func(t *testing.T) {
			defaultRep, err := AnalyzePackagesWithOptions(repoDir, spec.Packages, AnalyzeOptions{
				Repo:   spec.Name,
				Commit: spec.Commit,
				Config: nilguard.Config{
					ExcludeTests:     true,
					IncludeGenerated: false,
				},
			})
			if err != nil {
				t.Fatalf("AnalyzePackagesWithOptions(%s, default, %v) failed: %v", spec.Name, spec.Packages, err)
			}
			repCopy := defaultRep
			defaultReports = append(defaultReports, &repCopy)
			t.Log("default:\n" + FormatReport(defaultRep))

			strictCfg := corpusStrictConfig()
			strictRep, err := AnalyzePackagesWithOptions(repoDir, spec.Packages, AnalyzeOptions{
				Repo:   spec.Name,
				Commit: spec.Commit,
				Config: strictCfg,
			})
			if err != nil {
				t.Fatalf("AnalyzePackagesWithOptions(%s, strict, %v) failed: %v", spec.Name, spec.Packages, err)
			}
			strictCopy := strictRep
			strictReports = append(strictReports, &strictCopy)
			t.Log("strict:\n" + FormatReport(strictRep))

			recallRep, err := RunGuardDeletionPackages(repoDir, spec.Packages, strictCfg)
			if err != nil {
				t.Fatalf("RunGuardDeletionPackages(%s, %v) failed: %v", spec.Name, spec.Packages, err)
			}
			recallRepos++
			totalGuards += recallRep.TotalGuards
			t.Logf("guard-deletion recall (%s): %s", spec.Name, strings.TrimSpace(FormatRecallReport(recallRep)))
			if n := recallRep.UnsupportedByReason[unsupportedUnclassifiedUse]; n != 0 {
				t.Errorf("RunGuardDeletionPackages(%s) had %d unclassified-use unsupported guard(s), want 0 (all=%v)",
					spec.Name, n, recallRep.UnsupportedByReason)
			}
			if n := recallRep.UnsupportedByReason[unsupportedNonInheritableClosureOnlyDeref]; n != 0 {
				t.Errorf("RunGuardDeletionPackages(%s) had %d non-inheritable-closure-only-deref unsupported guard(s), want 0 (all=%v)",
					spec.Name, n, recallRep.UnsupportedByReason)
			}
			if n := recallRep.UnsupportedByReason[unsupportedUntrackedControlFlow]; n != 0 {
				t.Errorf("RunGuardDeletionPackages(%s) had %d untracked-control-flow unsupported guard(s), want 0 (all=%v)",
					spec.Name, n, recallRep.UnsupportedByReason)
			}
			if n := recallRep.IneligibleByReason[ineligibleInfeasibleBranch]; n != 0 {
				t.Errorf("RunGuardDeletionPackages(%s) had %d infeasible-branch ineligible guard(s), want 0 (all=%v)",
					spec.Name, n, recallRep.IneligibleByReason)
			}
			minTotalGuardsByRepo := map[string]int{
				"chi":                3,
				"pgx":                7,
				"connect-go":         4,
				"controller-runtime": 18,
				"cobra":              8,
			}
			maxIneligibleByRepo := map[string]int{
				"chi":                0,
				"pgx":                5,
				"connect-go":         8,
				"controller-runtime": 11,
				"cobra":              1,
			}
			allowedReasons, ok := maxUnsupportedByRepoReason[spec.Name]
			if !ok {
				t.Errorf("RunGuardDeletionPackages(%s) missing maxUnsupportedByRepoReason pin", spec.Name)
			} else {
				for reason, count := range recallRep.UnsupportedByReason {
					if count == 0 {
						continue
					}
					maxAllowed, allowlisted := allowedReasons[reason]
					if !allowlisted {
						t.Errorf("RunGuardDeletionPackages(%s) observed non-allowlisted unsupported reason %q=%d (all=%v)",
							spec.Name, reason, count, recallRep.UnsupportedByReason)
					} else if count > maxAllowed {
						t.Errorf("RunGuardDeletionPackages(%s) unsupported reason %q=%d exceeds upper bound %d (all=%v)",
							spec.Name, reason, count, maxAllowed, recallRep.UnsupportedByReason)
					}
				}
			}
			if maxInelig, ok := maxIneligibleByRepo[spec.Name]; !ok {
				t.Errorf("RunGuardDeletionPackages(%s) missing maxIneligibleByRepo pin", spec.Name)
			} else if recallRep.Ineligible > maxInelig {
				t.Errorf("RunGuardDeletionPackages(%s) ineligible=%d exceeds upper bound %d (%v)",
					spec.Name, recallRep.Ineligible, maxInelig, recallRep.IneligibleByReason)
			}
			allowedIneligReasons, ok := maxIneligibleByRepoReason[spec.Name]
			if !ok {
				t.Errorf("RunGuardDeletionPackages(%s) missing maxIneligibleByRepoReason pin", spec.Name)
			} else {
				for reason, count := range recallRep.IneligibleByReason {
					if count == 0 {
						continue
					}
					maxAllowed, allowlisted := allowedIneligReasons[reason]
					if !allowlisted {
						t.Errorf("RunGuardDeletionPackages(%s) observed non-allowlisted ineligible reason %q=%d (all=%v)",
							spec.Name, reason, count, recallRep.IneligibleByReason)
					} else if count > maxAllowed {
						t.Errorf("RunGuardDeletionPackages(%s) ineligible reason %q=%d exceeds upper bound %d (all=%v)",
							spec.Name, reason, count, maxAllowed, recallRep.IneligibleByReason)
					}
				}
			}
			if minTotal, ok := minTotalGuardsByRepo[spec.Name]; !ok {
				t.Errorf("RunGuardDeletionPackages(%s) missing minTotalGuardsByRepo pin", spec.Name)
			} else if recallRep.TotalGuards < minTotal {
				t.Errorf("RunGuardDeletionPackages(%s) total=%d is below lower bound %d (ineligible=%d, unsupported=%d)",
					spec.Name, recallRep.TotalGuards, minTotal, recallRep.Ineligible, recallRep.Unsupported)
			}
			if recallRep.TotalGuards == 0 {
				t.Errorf("RunGuardDeletionPackages(%s) found 0 eligible guards (ineligible=%d, unsupported=%d)",
					spec.Name, recallRep.Ineligible, recallRep.Unsupported)
			}
			if recallRep.Errors > 0 {
				t.Errorf("RunGuardDeletionPackages(%s) had %d error(s)", spec.Name, recallRep.Errors)
			}
			if recallRep.BaselineConflicts > 0 {
				t.Errorf("RunGuardDeletionPackages(%s) had %d baseline conflict(s)", spec.Name, recallRep.BaselineConflicts)
			}
			if recallRep.Missed > 0 {
				var missed []GuardSite
				for _, r := range recallRep.Results {
					if r.Err == nil && !r.Detected {
						missed = append(missed, r.Site)
					}
				}
				t.Errorf("RunGuardDeletionPackages(%s) missed %d guard(s): %+v", spec.Name, recallRep.Missed, missed)
			}
		})
	}
	if analyzed == 0 {
		t.Fatalf("NILGUARD_CORPUS_DIR=%q analyzed 0 repos", corpusRoot)
	}

	t.Run("gate4-total", func(t *testing.T) {
		const minGate4TotalGuards = 40
		if recallRepos != len(specs) {
			t.Fatalf("recallRepos = %d, want %d (every manifest repo must contribute recall results)", recallRepos, len(specs))
		}
		if totalGuards < minGate4TotalGuards {
			t.Errorf("corpus-wide Gate 4 TotalGuards = %d, want >= %d", totalGuards, minGate4TotalGuards)
		}
		t.Logf("Gate 4 corpus-wide recall total: %d eligible guards across %d repos (min %d)", totalGuards, recallRepos, minGate4TotalGuards)
	})

	t.Run("gate5a-sample", func(t *testing.T) {
		if len(defaultReports) != len(specs) {
			t.Fatalf("defaultReports len = %d, want %d (every manifest repo must contribute a report)", len(defaultReports), len(specs))
		}
		totalFindings := 0
		totalLOC := 0
		for _, rep := range defaultReports {
			totalFindings += len(rep.Findings)
			totalLOC += rep.NonEmptyLOC
		}
		sample, err := SampleFindings(defaultReports, DefaultGate5Seed, DefaultGate5SampleSize)
		if err != nil {
			t.Fatalf("SampleFindings(defaultReports) unexpected error: %v", err)
		}
		wantLen := min(DefaultGate5SampleSize, totalFindings)
		if len(sample) != wantLen {
			t.Fatalf("SampleFindings() len = %d, want %d (totalFindings=%d)", len(sample), wantLen, totalFindings)
		}
		seenRepos := make(map[string]int, len(defaultReports))
		var platform gate5Platform
		for i, rep := range defaultReports {
			if err := validateGate5Report(i, rep, false, seenRepos, &platform); err != nil {
				t.Fatalf("validateGate5Report(%d, %s) unexpected error: %v", i, rep.Repo, err)
			}
		}
		if err := validateGate5ManifestCoverage(defaultReports, seenRepos); err != nil {
			t.Fatalf("validateGate5ManifestCoverage(defaultReports) unexpected error: %v", err)
		}
		byRepo := make(map[string]int, len(defaultReports))
		var worksheet strings.Builder
		for i, sf := range sample {
			if !allowedRepos[sf.Repo] {
				t.Errorf("SampledFinding.Repo = %q, want one of manifest repo names %v", sf.Repo, allowedRepos)
			}
			byRepo[sf.Repo]++
			worksheet.WriteString("\n  ")
			worksheet.WriteString(FormatSampledFinding(i, sf))
		}
		t.Logf("Gate 5a sample (seed=%d): sampled=%d / total=%d default findings across %d repos (%d non-empty LOC, %.2f KLOC); byRepo=%v%s",
			DefaultGate5Seed, len(sample), totalFindings, len(defaultReports), totalLOC, float64(totalLOC)/1000.0, byRepo, worksheet.String())
	})

	t.Run("gate5b-sample", func(t *testing.T) {
		if len(strictReports) != len(specs) {
			t.Fatalf("strictReports len = %d, want %d (every manifest repo must contribute a report)", len(strictReports), len(specs))
		}
		totalFindings := 0
		totalLOC := 0
		for _, rep := range strictReports {
			totalFindings += len(rep.Findings)
			totalLOC += rep.NonEmptyLOC
		}
		sample, err := SampleStrictFindings(strictReports, Gate5bSampleSeed, Gate5bSampleSize)
		if err != nil {
			t.Fatalf("SampleStrictFindings(strictReports) unexpected error: %v", err)
		}
		wantLen := min(Gate5bSampleSize, totalFindings)
		if len(sample) != wantLen {
			t.Fatalf("SampleStrictFindings() len = %d, want %d (totalFindings=%d)", len(sample), wantLen, totalFindings)
		}
		seenRepos := make(map[string]int, len(strictReports))
		var platform gate5Platform
		for i, rep := range strictReports {
			if err := validateGate5Report(i, rep, true, seenRepos, &platform); err != nil {
				t.Fatalf("validateGate5Report(%d, %s, strict) unexpected error: %v", i, rep.Repo, err)
			}
		}
		if err := validateGate5ManifestCoverage(strictReports, seenRepos); err != nil {
			t.Fatalf("validateGate5ManifestCoverage(strictReports) unexpected error: %v", err)
		}
		byRepo := make(map[string]int, len(strictReports))
		var worksheet strings.Builder
		for i, sf := range sample {
			if !allowedRepos[sf.Repo] {
				t.Errorf("SampledFinding.Repo = %q, want one of manifest repo names %v", sf.Repo, allowedRepos)
			}
			byRepo[sf.Repo]++
			worksheet.WriteString("\n  ")
			worksheet.WriteString(FormatSampledFinding(i, sf))
		}
		t.Logf("Gate 5b (-strict) sample (seed=%d): sampled=%d / total=%d strict findings across %d repos (%d non-empty LOC, %.2f KLOC); byRepo=%v%s",
			Gate5bSampleSeed, len(sample), totalFindings, len(strictReports), totalLOC, float64(totalLOC)/1000.0, byRepo, worksheet.String())
	})
}

func TestGate4RecallPrecisionAndCoordinates(t *testing.T) {
	t.Run("invalidated branch finding is not credited for recall while protected branch is", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/invbranch\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package invbranch`,
			``,
			`type T struct{ X int }`,
			``,
			`func Change(pp **T) { *pp = nil }`,
			``,
			`func F(cond bool, p *T) int {`,
			`	if p == nil {`,
			`		return 0`,
			`	}`,
			`	if cond {`,
			`		Change(&p)`,
			`		return p.X`,
			`	}`,
			`	return p.X`,
			`}`,
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "sample.go"), src)

		// Verify post-use classification distinguishes invalidated branch (line 13)
		// from protected branch (line 15).
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, corpusStrictConfig())
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(targets) != 1 || len(targets[0].postUses) != 2 {
			t.Fatalf("targets = %+v, want 1 target with 2 postUses", targets)
		}
		invUse := targets[0].postUses[0]
		protUse := targets[0].postUses[1]
		if invUse.line != 13 || !invUse.invalidated || protUse.line != 15 || protUse.invalidated {
			t.Fatalf("postUses = %+v, want line 13 invalidated=true and line 15 invalidated=false", targets[0].postUses)
		}

		// With flow-1, baseline already explains the invalidated branch (line 13,
		// so BaselineConflicts=0) and deleting the guard detects the protected
		// branch (line 15) specifically rather than crediting line 13.
		realRep, err := RunGuardDeletion(tmp, corpusStrictConfig())
		if err != nil {
			t.Fatalf("RunGuardDeletion(invbranch): %v", err)
		}
		if realRep.TotalGuards != 1 || realRep.Errors != 0 || realRep.BaselineConflicts != 0 {
			t.Fatalf("real report = %+v, want Total=1 Errors=0 Conflicts=0", realRep)
		}
		if realRep.Detected != 1 || realRep.Missed != 0 {
			t.Errorf("real report Detected=%d Missed=%d, want 1/0 (diags=%+v)",
				realRep.Detected, realRep.Missed, realRep.Results[0].Diagnostics)
		}
		if len(realRep.Results[0].Diagnostics) != 1 || realRep.Results[0].Diagnostics[0].Line != protUse.line {
			t.Errorf("real report matched diagnostics = %+v, want single diagnostic at protected line %d",
				realRep.Results[0].Diagnostics, protUse.line)
		}

		makeOracle := func(baselineInv, deletedInv, deletedProt bool) func(nilguard.Config) (*analysis.Analyzer, error) {
			return func(nilguard.Config) (*analysis.Analyzer, error) {
				return &analysis.Analyzer{
					Name: "invbranch_oracle",
					Doc:  "controlled oracle for invalidated vs protected branch",
					Run: func(pass *analysis.Pass) (any, error) {
						for _, f := range pass.Files {
							tf := pass.Fset.File(f.Pos())
							if tf == nil {
								continue
							}
							mutated := false
							ast.Inspect(f, func(n ast.Node) bool {
								if ifStmt, ok := n.(*ast.IfStmt); ok {
									if id, ok := ifStmt.Cond.(*ast.Ident); ok && id.Name == "false" {
										mutated = true
									}
								}
								return true
							})
							reportAt := func(line, col int) {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(line) + token.Pos(col-1),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `pointer "p" is dereferenced without nil check`,
								})
							}
							if !mutated && baselineInv {
								reportAt(invUse.line, invUse.col)
							}
							if mutated {
								if deletedInv || baselineInv {
									reportAt(invUse.line, invUse.col)
								}
								if deletedProt {
									reportAt(protUse.line, protUse.col)
								}
							}
						}
						return nil, nil
					},
				}, nil
			}
		}

		// Isolated added finding on invalidated branch must give a miss.
		missRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), makeOracle(false, true, false))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(isolated invalidated): %v", err)
		}
		if missRep.TotalGuards != 1 || missRep.Detected != 0 || missRep.Missed != 1 || missRep.BaselineConflicts != 0 {
			t.Errorf("isolated invalidated report = %+v, want Total=1 Detected=0 Missed=1 Conflicts=0", missRep)
		}

		// Baseline finding on invalidated branch stays explained (no BaselineConflict)
		// and added finding on protected branch gives a detection.
		hitRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), makeOracle(true, false, true))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(protected branch): %v", err)
		}
		if hitRep.TotalGuards != 1 || hitRep.Detected != 1 || hitRep.Missed != 0 || hitRep.BaselineConflicts != 0 {
			t.Errorf("protected branch report = %+v, want Total=1 Detected=1 Missed=0 Conflicts=0", hitRep)
		}
	})

	t.Run("later alias branch does not credit masked outer prefix finding and matches per-use names", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/lateralias\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package lateralias`,
			``,
			`type Node struct {`,
			`	Next *Node`,
			`	X    int`,
			`}`,
			``,
			`func F(cond bool, p *Node) int {`,
			`	if p.Next == nil {`,
			`		return 0`,
			`	}`,
			`	if cond {`,
			`		return p.Next.X`,
			`	}`,
			`	p = p.Next`,
			`	return p.X`,
			`}`,
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "sample.go"), src)

		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, corpusStrictConfig())
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(targets) != 1 || len(targets[0].postUses) != 2 {
			t.Fatalf("targets = %+v, want 1 target with 2 postUses", targets)
		}
		maskedUse := targets[0].postUses[0]
		aliasUse := targets[0].postUses[1]
		if maskedUse.line != 13 || !maskedUse.masked || !slices.Contains(maskedUse.matchTargets, "p.Next") || slices.Contains(maskedUse.matchTargets, "p") || !slices.Contains(maskedUse.prefixTargets, "p") {
			t.Fatalf("maskedUse = %+v, want line=13 masked=true matchTargets=[p.Next] prefixTargets=[p]", maskedUse)
		}
		if aliasUse.line != 16 || aliasUse.masked || !slices.Contains(aliasUse.matchTargets, "p") || slices.Contains(aliasUse.matchTargets, "p.Next") || len(aliasUse.prefixTargets) != 0 {
			t.Fatalf("aliasUse = %+v, want line=16 masked=false matchTargets=[p] prefixTargets=[]", aliasUse)
		}

		// flow-1 does not track compound selector paths (p.Next) yet (tracked in
		// flow-2), so in baseline it reports an unexplained finding on "p" at the
		// protected alias use (line 16 after `p = p.Next`, yielding BaselineConflicts=1),
		// and after guard deletion moves its outer-"p" diagnostic to masked branch 1
		// (p.Next.X); Gate 4 must NOT credit that moved finding.
		realRep, err := RunGuardDeletion(tmp, corpusStrictConfig())
		if err != nil {
			t.Fatalf("RunGuardDeletion(lateralias): %v", err)
		}
		if realRep.TotalGuards != 1 || realRep.Errors != 0 || realRep.BaselineConflicts != 1 {
			t.Fatalf("real report = %+v, want Total=1 Errors=0 Conflicts=1", realRep)
		}
		if realRep.Detected != 0 || realRep.Missed != 1 || len(realRep.Results[0].Diagnostics) != 0 {
			t.Errorf("real report Detected=%d Missed=%d diags=%+v, want 0/1/empty",
				realRep.Detected, realRep.Missed, realRep.Results[0].Diagnostics)
		}

		makeOracle := func(baseFn, mutFn func(report func(line, col int, target string))) func(nilguard.Config) (*analysis.Analyzer, error) {
			return func(nilguard.Config) (*analysis.Analyzer, error) {
				return &analysis.Analyzer{
					Name: "lateralias_oracle",
					Doc:  "controlled oracle for per-use alias and prefix matching",
					Run: func(pass *analysis.Pass) (any, error) {
						for _, f := range pass.Files {
							tf := pass.Fset.File(f.Pos())
							if tf == nil {
								continue
							}
							mutated := false
							ast.Inspect(f, func(n ast.Node) bool {
								if ifStmt, ok := n.(*ast.IfStmt); ok {
									if id, ok := ifStmt.Cond.(*ast.Ident); ok && id.Name == "false" {
										mutated = true
									}
								}
								return true
							})
							report := func(line, col int, target string) {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(line) + token.Pos(col-1),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `pointer "` + target + `" is dereferenced without nil check`,
								})
							}
							if !mutated {
								if baseFn != nil {
									baseFn(report)
								}
							} else if mutFn != nil {
								mutFn(report)
							}
						}
						return nil, nil
					},
				}, nil
			}
		}

		// Baseline outer-"p" on masked branch 1 is explained (no BaselineConflict),
		// and added "p" on protected branch 2 detects the guard.
		okRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), makeOracle(
			func(report func(int, int, string)) {
				report(maskedUse.line, maskedUse.col, "p")
			},
			func(report func(int, int, string)) {
				report(maskedUse.line, maskedUse.col, "p")
				report(aliasUse.line, aliasUse.col, "p")
			},
		))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(valid alias detection): %v", err)
		}
		if okRep.TotalGuards != 1 || okRep.Detected != 1 || okRep.Missed != 0 || okRep.BaselineConflicts != 0 {
			t.Errorf("valid alias detection report = %+v, want Total=1 Detected=1 Missed=0 Conflicts=0", okRep)
		}

		// Added "p.Next" at branch 1 (masked) or at branch 2 (stale after p = p.Next)
		// must NOT receive recall credit.
		staleRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), makeOracle(
			nil,
			func(report func(int, int, string)) {
				report(maskedUse.line, maskedUse.col, "p.Next")
				report(aliasUse.line, aliasUse.col, "p.Next")
			},
		))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(masked+stale): %v", err)
		}
		if staleRep.TotalGuards != 1 || staleRep.Detected != 0 || staleRep.Missed != 1 || staleRep.BaselineConflicts != 0 {
			t.Errorf("masked+stale report = %+v, want Total=1 Detected=0 Missed=1 Conflicts=0", staleRep)
		}

		// Baseline "p.Next" (guarded target, not outer prefix) at branch 1 must trigger BaselineConflict.
		conflictRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), makeOracle(
			func(report func(int, int, string)) {
				report(maskedUse.line, maskedUse.col, "p.Next")
			},
			func(report func(int, int, string)) {
				report(maskedUse.line, maskedUse.col, "p.Next")
			},
		))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(baseline target conflict): %v", err)
		}
		if conflictRep.TotalGuards != 1 || conflictRep.BaselineConflicts != 1 {
			t.Errorf("baseline target conflict report = %+v, want Total=1 Conflicts=1", conflictRep)
		}

		// Moved outer-"p" diagnostic at masked branch 1 after guard deletion must NOT
		// receive recall credit even when baseline has no conflict.
		movedPrefixRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), makeOracle(
			nil,
			func(report func(int, int, string)) {
				report(maskedUse.line, maskedUse.col, "p")
			},
		))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(moved outer prefix): %v", err)
		}
		if movedPrefixRep.TotalGuards != 1 || movedPrefixRep.Detected != 0 || movedPrefixRep.Missed != 1 || movedPrefixRep.BaselineConflicts != 0 {
			t.Errorf("moved outer prefix report = %+v, want Total=1 Detected=0 Missed=1 Conflicts=0", movedPrefixRep)
		}
	})

	t.Run("invalidated branch combined with nolint-suppressed protected branch is ineligible rather than an eligible miss", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/invsup\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package invsup`,
			``,
			`type T struct{ X int }`,
			``,
			`func Change(pp **T) { *pp = nil }`,
			``,
			`func F(cond bool, p *T) int {`,
			`	if p == nil {`,
			`		return 0`,
			`	}`,
			`	if cond {`,
			`		Change(&p)`,
			`		return p.X`,
			`	}`,
			`	return p.X //nolint:nilguard`,
			`}`,
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "sample.go"), src)

		// With DisableNoLint=false (corpusStrictConfig), the invalidated branch
		// (line 13) is not protected by the guard and the only protected branch
		// (line 15) is suppressed by //nolint:nilguard, so the guard MUST be
		// ineligible rather than counted as an eligible miss.
		realRep, err := RunGuardDeletion(tmp, corpusStrictConfig())
		if err != nil {
			t.Fatalf("RunGuardDeletion(invsup, DisableNoLint=false): %v", err)
		}
		if realRep.TotalGuards != 0 || realRep.Detected != 0 || realRep.Missed != 0 || realRep.BaselineConflicts != 0 || realRep.Errors != 0 || realRep.Ineligible != 1 {
			t.Fatalf("real DisableNoLint=false report = %+v, want Total=0 Detected=0 Missed=0 Conflicts=0 Errors=0 Ineligible=1", realRep)
		}
		if realRep.IneligibleByReason["suppressed by nolint"] != 1 {
			t.Errorf("IneligibleByReason = %v, want suppressed by nolint=1", realRep.IneligibleByReason)
		}

		// Even with an analyzer that reports nothing in baseline, the guard must
		// remain ineligible (never an un-detectable eligible miss).
		emptyOracle := func(nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "invsup_empty_oracle",
				Doc:  "reports nothing",
				Run:  func(*analysis.Pass) (any, error) { return nil, nil },
			}, nil
		}
		oracleRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), emptyOracle)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(invsup, empty oracle): %v", err)
		}
		if oracleRep.TotalGuards != 0 || oracleRep.Missed != 0 || oracleRep.Ineligible != 1 {
			t.Fatalf("empty oracle DisableNoLint=false report = %+v, want Total=0 Missed=0 Ineligible=1", oracleRep)
		}

		// With DisableNoLint=true, the protected branch (line 15) is no longer
		// suppressed, so the guard becomes eligible and is detected at line 15.
		noLintOffCfg := corpusStrictConfig()
		noLintOffCfg.DisableNoLint = true
		noLintOffRep, err := RunGuardDeletion(tmp, noLintOffCfg)
		if err != nil {
			t.Fatalf("RunGuardDeletion(invsup, DisableNoLint=true): %v", err)
		}
		if noLintOffRep.TotalGuards != 1 || noLintOffRep.Detected != 1 || noLintOffRep.Missed != 0 || noLintOffRep.BaselineConflicts != 0 || noLintOffRep.Errors != 0 || noLintOffRep.Ineligible != 0 {
			t.Fatalf("DisableNoLint=true report = %+v, want Total=1 Detected=1 Missed=0 Conflicts=0 Errors=0 Ineligible=0", noLintOffRep)
		}
	})

	t.Run("alias that stops referring to guarded value is excluded from per-use valid names", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/stalealias\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package stalealias`,
			``,
			`type T struct{ X int }`,
			``,
			`func CopyReassigned(p, other *T) int {`,
			`	if p == nil {`,
			`		return 0`,
			`	}`,
			`	q := p`,
			`	q = other`,
			`	_ = q`,
			`	return p.X`,
			`}`,
			``,
			`func OrigReassigned(p, other *T) int {`,
			`	if p == nil {`,
			`		return 0`,
			`	}`,
			`	q := p`,
			`	p = other`,
			`	_ = p`,
			`	return q.X`,
			`}`,
			``,
			`func CondCopyReassigned(cond bool, p, other *T) int {`,
			`	if p == nil {`,
			`		return 0`,
			`	}`,
			`	q := p`,
			`	if cond {`,
			`		q = other`,
			`	}`,
			`	_ = q`,
			`	return p.X`,
			`}`,
			``,
			`func CondCopyReassignedNonNil(cond bool, p *T) int {`,
			`	if p == nil {`,
			`		return 0`,
			`	}`,
			`	q := p`,
			`	if cond {`,
			`		q = &T{X: 1}`,
			`	}`,
			`	_ = q`,
			`	return p.X`,
			`}`,
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "sample.go"), src)

		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, corpusStrictConfig())
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(targets) != 4 {
			t.Fatalf("len(targets) = %d, want 4 (%+v)", len(targets), targets)
		}
		want := []struct {
			guardLine int
			useLine   int
			valid     string
			stale     string
		}{
			{guardLine: 6, useLine: 12, valid: "p", stale: "q"},
			{guardLine: 16, useLine: 22, valid: "q", stale: "p"},
			{guardLine: 26, useLine: 34, valid: "p", stale: "q"},
			{guardLine: 38, useLine: 46, valid: "p", stale: "q"},
		}
		useByGuardLine := make(map[int]guardUseLoc, 4)
		for i, tc := range want {
			gt := targets[i]
			if gt.site.Line != tc.guardLine || len(gt.postUses) != 1 {
				t.Fatalf("targets[%d] = line %d postUses=%+v, want line %d with 1 postUse", i, gt.site.Line, gt.postUses, tc.guardLine)
			}
			u := gt.postUses[0]
			if u.line != tc.useLine {
				t.Fatalf("guard line %d use line = %d, want %d", tc.guardLine, u.line, tc.useLine)
			}
			if !slices.Contains(u.matchTargets, tc.valid) || slices.Contains(u.matchTargets, tc.stale) {
				t.Errorf("guard line %d use.matchTargets = %v, want %q present and stale %q absent",
					tc.guardLine, u.matchTargets, tc.valid, tc.stale)
			}
			useByGuardLine[tc.guardLine] = u
		}

		makeAliasOracle := func(emitStale, emitInBaseline bool) func(nilguard.Config) (*analysis.Analyzer, error) {
			return func(nilguard.Config) (*analysis.Analyzer, error) {
				return &analysis.Analyzer{
					Name: "stalealias_oracle",
					Doc:  "emits either stale or valid target names at each post-use",
					Run: func(pass *analysis.Pass) (any, error) {
						for _, f := range pass.Files {
							tf := pass.Fset.File(f.Pos())
							if tf == nil {
								continue
							}
							mutatedLines := make(map[int]bool)
							ast.Inspect(f, func(n ast.Node) bool {
								if ifStmt, ok := n.(*ast.IfStmt); ok {
									if id, ok := ifStmt.Cond.(*ast.Ident); ok && id.Name == "false" {
										mutatedLines[tf.Line(ifStmt.Pos())] = true
									}
								}
								return true
							})
							for _, tc := range want {
								if !emitInBaseline && !mutatedLines[tc.guardLine] {
									continue
								}
								u := useByGuardLine[tc.guardLine]
								name := tc.valid
								if emitStale {
									name = tc.stale
								}
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(u.line) + token.Pos(u.col-1),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `pointer "` + name + `" is dereferenced without nil check`,
								})
							}
						}
						return nil, nil
					},
				}, nil
			}
		}

		staleRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), makeAliasOracle(true, false))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(stale): %v", err)
		}
		if staleRep.TotalGuards != 4 || staleRep.Detected != 0 || staleRep.Missed != 4 || staleRep.BaselineConflicts != 0 {
			t.Errorf("stale alias oracle report = %+v, want Total=4 Detected=0 Missed=4 Conflicts=0", staleRep)
		}

		// Stale alias diagnostics present in baseline must neither mark guards
		// ineligible nor trigger false BaselineConflicts.
		staleBaseRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), makeAliasOracle(true, true))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(stale baseline): %v", err)
		}
		if staleBaseRep.TotalGuards != 4 || staleBaseRep.Detected != 0 || staleBaseRep.Missed != 4 || staleBaseRep.BaselineConflicts != 0 || staleBaseRep.Ineligible != 0 {
			t.Errorf("stale baseline oracle report = %+v, want Total=4 Detected=0 Missed=4 Conflicts=0 Ineligible=0", staleBaseRep)
		}

		validRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, corpusStrictConfig(), makeAliasOracle(false, false))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(valid): %v", err)
		}
		if validRep.TotalGuards != 4 || validRep.Detected != 4 || validRep.Missed != 0 || validRep.BaselineConflicts != 0 {
			t.Errorf("valid alias oracle report = %+v, want Total=4 Detected=4 Missed=0 Conflicts=0", validRep)
		}
	})

	t.Run("Gate 4 strict config excludes suppressed-only guards", func(t *testing.T) {
		cfg := corpusStrictConfig()
		if !cfg.Strict || !cfg.ExcludeTests || cfg.IncludeGenerated || cfg.DisableNoLint {
			t.Fatalf("corpusStrictConfig() = %+v, want Strict=true ExcludeTests=true IncludeGenerated=false DisableNoLint=false", cfg)
		}
		rep, err := RunGuardDeletion(filepath.Join("testdata", "nolint_guard"), cfg)
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolint_guard, corpusStrictConfig()): %v", err)
		}
		if rep.TotalGuards != 0 || rep.Detected != 0 || rep.Missed != 0 || rep.Errors != 0 || rep.Ineligible != 1 {
			t.Fatalf("suppressed-only report = %+v, want Total=0 Detected=0 Missed=0 Errors=0 Ineligible=1", rep)
		}
		if rep.IneligibleByReason["suppressed by nolint"] != 1 {
			t.Errorf("IneligibleByReason = %v, want suppressed by nolint=1", rep.IneligibleByReason)
		}
	})

	t.Run("same-line guarded use is detected with restored original coordinates", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/sameline\n\ngo 1.25\n")
		lineSingle := `func A(p *T) int {if p == nil {return 0}; return p.X}`
		lineWithBaseline := `func B(p, q *T) int {if p == nil {return 0}; return p.X + q.X}`
		lineShortMulti := `nil {return 0}; return p.X`
		src := strings.Join([]string{
			`package sameline`,
			``,
			`type T struct{ X int }`,
			``,
			lineSingle,
			``,
			lineWithBaseline,
			``,
			`func C(p *T) int {`,
			`	if p ==`,
			lineShortMulti,
			`}`,
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "sample.go"), src)

		rep, err := RunGuardDeletion(tmp, corpusStrictConfig())
		if err != nil {
			t.Fatalf("RunGuardDeletion(sameline): %v", err)
		}
		if rep.TotalGuards != 3 || rep.Detected != 3 || rep.Missed != 0 || rep.Errors != 0 || rep.BaselineConflicts != 0 {
			t.Fatalf("sameline report = Total:%d Detected:%d Missed:%d Errors:%d Conflicts:%d; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.BaselineConflicts, rep.Results)
		}

		wantColSingle := strings.Index(lineSingle, "p.X") + 1
		wantColBaseline := strings.Index(lineWithBaseline, "p.X") + 1
		wantColShortMulti := strings.Index(lineShortMulti, "p.X") + 1
		wantByGuardLine := map[int]struct {
			diagLine int
			diagCol  int
		}{
			5:  {diagLine: 5, diagCol: wantColSingle},
			7:  {diagLine: 7, diagCol: wantColBaseline},
			10: {diagLine: 11, diagCol: wantColShortMulti},
		}
		for _, res := range rep.Results {
			want, ok := wantByGuardLine[res.Site.Line]
			if !ok {
				t.Fatalf("unexpected guard site %+v", res.Site)
			}
			if len(res.Diagnostics) != 1 {
				t.Fatalf("guard line %d Diagnostics = %+v, want exactly 1 restored diagnostic", res.Site.Line, res.Diagnostics)
			}
			d := res.Diagnostics[0]
			if d.Line != want.diagLine || (d.Col != want.diagCol && d.Col != want.diagCol+2) {
				t.Errorf("guard line %d diag = %d:%d, want %d:%d (or %d:%d)",
					res.Site.Line, d.Line, d.Col, want.diagLine, want.diagCol, want.diagLine, want.diagCol+2)
			}
		}

		// Direct unit checks for remapMutatedCol, remapMutatedReport, replaceCondWithFalseWithEdit,
		// and isAfterGuard edge cases.
		shortSrc := []byte("if x {return 0}; return x.X\n")
		mutShort, shortEdit, hasEdit := replaceCondWithFalseWithEdit(shortSrc, 3, 4)
		if !hasEdit || string(mutShort) != "if false {return 0}; return x.X\n" || shortEdit.delta != 4 {
			t.Fatalf("replaceCondWithFalseWithEdit(short) = (%q, %+v, %v)", string(mutShort), shortEdit, hasEdit)
		}
		if got := remapMutatedCol(1, 0, []sourceEdit{shortEdit}); got != 0 {
			t.Errorf("remapMutatedCol(col=0) = %d, want 0", got)
		}
		if got := remapMutatedCol(1, shortEdit.mutStart+1, []sourceEdit{shortEdit}); got != shortEdit.mutStart {
			t.Errorf("remapMutatedCol(inside edit) = %d, want %d", got, shortEdit.mutStart)
		}
		if got := remapMutatedCol(2, 20, []sourceEdit{shortEdit}); got != 20 {
			t.Errorf("remapMutatedCol(other line) = %d, want 20", got)
		}
		reportCopy := Report{
			Findings: []Finding{
				{File: "other.go", Line: 1, Col: 29, Message: `pointer "x"`},
				{File: "a.go", Line: 1, Col: 29, Message: `pointer "x"`},
			},
		}
		remapMutatedReport(&reportCopy, guardTarget{site: GuardSite{File: "a.go"}, baseFile: "a.go"}, []sourceEdit{shortEdit})
		if reportCopy.Findings[0].File != "a.go" || reportCopy.Findings[0].Col != 25 || reportCopy.Findings[1].Col != 29 {
			t.Errorf("remapMutatedReport() = %+v, want a.go:1:25 and other.go:1:29", reportCopy.Findings)
		}
		spanTarget := guardTarget{
			site:      GuardSite{File: "a.go", Line: 5, Pointer: "p"},
			guardSpan: posSpan{startLine: 5, startCol: 20, endLine: 5, endCol: 42},
		}
		if isAfterGuard(spanTarget, 5, 41) {
			t.Errorf("isAfterGuard(inside guardSpan) = true, want false")
		}
		if !isAfterGuard(spanTarget, 5, 42) {
			t.Errorf("isAfterGuard(at guardSpan.endCol) = false, want true")
		}
		if !isAfterGuard(spanTarget, 6, 1) {
			t.Errorf("isAfterGuard(next line) = false, want true")
		}
	})
}

func writeTestFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}
