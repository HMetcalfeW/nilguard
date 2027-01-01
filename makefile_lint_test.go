package nilguard_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"
)

type makeFixture struct {
	dir      string
	fakeBin  string
	gclLog   string
	runLog   string
	makePath string
	baseTime time.Time
}

func newMakeFixture(t *testing.T) *makeFixture {
	t.Helper()
	if runtime.GOOS == "windows" {
		t.Skip("Makefile lint targets require a Unix shell and make")
	}

	makePath, err := exec.LookPath("make")
	if err != nil {
		t.Fatalf("exec.LookPath(\"make\"): %v", err)
	}

	dir := t.TempDir()
	fakeBin := t.TempDir()
	baseTime := time.Now().Add(-30 * time.Second).Truncate(time.Second)

	copyRepoFile(t, "Makefile", filepath.Join(dir, "Makefile"), baseTime)
	copyRepoFile(t, ".custom-gcl.yml", filepath.Join(dir, ".custom-gcl.yml"), baseTime)

	writeFileAt(t, filepath.Join(dir, "go.mod"), "module example.com/test\n\ngo 1.26.0\n", 0o644, baseTime)
	writeFileAt(t, filepath.Join(dir, "go.sum"), "", 0o644, baseTime)
	writeFileAt(t, filepath.Join(dir, "sample.go"), "package sample\n", 0o644, baseTime)
	writeFileAt(t, filepath.Join(dir, "sample_test.go"), "package sample\n", 0o644, baseTime)
	writeFileAt(t, filepath.Join(dir, "sub", "nested.go"), "package sub\n", 0o644, baseTime)
	writeFileAt(t, filepath.Join(dir, "testdata", "fixture.go"), "package fixture\n", 0o644, baseTime)
	writeFileAt(t, filepath.Join(dir, "dist", "generated.go"), "package dist\n", 0o644, baseTime)

	return &makeFixture{
		dir:      dir,
		fakeBin:  fakeBin,
		gclLog:   filepath.Join(dir, ".gcl-calls.log"),
		runLog:   filepath.Join(dir, ".custom-gcl-runs.log"),
		makePath: makePath,
		baseTime: baseTime,
	}
}

func (f *makeFixture) customGCLPath() string {
	return filepath.Join(f.dir, "bin", "custom-gcl")
}

func (f *makeFixture) setFakeGolangciLint(t *testing.T, body string) {
	t.Helper()
	script := "#!/bin/sh\nset -eu\n" + body + "\n"
	path := filepath.Join(f.fakeBin, "golangci-lint")
	if err := os.WriteFile(path, []byte(script), 0o755); err != nil {
		t.Fatalf("write fake golangci-lint: %v", err)
	}
}

func (f *makeFixture) setValidFakeGolangciLint(t *testing.T) {
	t.Helper()
	body := `printf '%s\n' "$*" >> "` + f.gclLog + `"
dest=""
while [ "$#" -gt 0 ]; do
	if [ "$1" = "--destination" ]; then
		shift
		dest="$1"
	fi
	shift
done
if [ -z "$dest" ]; then
	echo "missing --destination" >&2
	exit 2
fi
tag="${FAKE_GCL_TAG:-v1}"
cat <<BIN > "$dest/custom-gcl"
#!/bin/sh
set -eu
printf '%s\n' "$tag:\$*" >> "` + f.runLog + `"
BIN
chmod 0755 "$dest/custom-gcl"`
	f.setFakeGolangciLint(t, body)
}

func (f *makeFixture) runMake(t *testing.T, pathEnv string, extraEnv []string, targets ...string) (string, error) {
	t.Helper()
	cmd := exec.Command(f.makePath, targets...)
	cmd.Dir = f.dir
	env := replaceEnv(os.Environ(), "PATH", pathEnv)
	env = append(env, extraEnv...)
	cmd.Env = env
	out, err := cmd.CombinedOutput()
	return string(out), err
}

func (f *makeFixture) pathWithFakeBin() string {
	return f.fakeBin + string(os.PathListSeparator) + os.Getenv("PATH")
}

func (f *makeFixture) assertNoLeftoverStagingDirs(t *testing.T) {
	t.Helper()
	entries, err := os.ReadDir(filepath.Join(f.dir, "bin"))
	if err != nil {
		if os.IsNotExist(err) {
			return
		}
		t.Fatalf("readdir bin: %v", err)
	}
	for _, entry := range entries {
		if strings.HasPrefix(entry.Name(), ".custom-gcl.") {
			t.Errorf("leftover temp staging entry in bin/: %s", entry.Name())
		}
	}
}

func TestMakefileCustomGCLValidInstallAndRun(t *testing.T) {
	t.Parallel()
	f := newMakeFixture(t)
	f.setValidFakeGolangciLint(t)

	out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "lint")
	if err != nil {
		t.Fatalf("make lint failed: %v\noutput:\n%s", err, out)
	}

	info, err := os.Lstat(f.customGCLPath())
	if err != nil {
		t.Fatalf("lstat bin/custom-gcl: %v", err)
	}
	if !info.Mode().IsRegular() || info.Size() == 0 || info.Mode().Perm()&0o111 == 0 {
		t.Fatalf("bin/custom-gcl mode=%v size=%d; want non-empty executable regular file", info.Mode(), info.Size())
	}
	f.assertNoLeftoverStagingDirs(t)

	gclCalls := readLogLines(t, f.gclLog)
	if len(gclCalls) != 1 || !strings.Contains(gclCalls[0], "custom --destination ") {
		t.Fatalf("golangci-lint calls = %q, want 1 custom --destination call", gclCalls)
	}

	runCalls := readLogLines(t, f.runLog)
	wantRuns := []string{"v1:config verify", "v1:run"}
	if !slices.Equal(runCalls, wantRuns) {
		t.Fatalf("custom-gcl invocations = %q, want %q", runCalls, wantRuns)
	}

	// Second run with no dependency changes must skip rebuilding bin/custom-gcl.
	out, err = f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v2"}, "lint")
	if err != nil {
		t.Fatalf("second make lint failed: %v\noutput:\n%s", err, out)
	}
	if got := len(readLogLines(t, f.gclLog)); got != 1 {
		t.Fatalf("golangci-lint call count = %d after up-to-date lint, want 1", got)
	}
	wantRuns = []string{"v1:config verify", "v1:run", "v1:config verify", "v1:run"}
	if got := readLogLines(t, f.runLog); !slices.Equal(got, wantRuns) {
		t.Fatalf("custom-gcl invocations = %q, want %q", got, wantRuns)
	}
}

func TestMakefileCustomGCLRebuildDependencies(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name        string
		relPath     string
		wantRebuild bool
	}{
		{
			name:        "non-test go file triggers rebuild",
			relPath:     "sample.go",
			wantRebuild: true,
		},
		{
			name:        "nested non-test go file triggers rebuild",
			relPath:     filepath.Join("sub", "nested.go"),
			wantRebuild: true,
		},
		{
			name:        "custom-gcl config triggers rebuild",
			relPath:     ".custom-gcl.yml",
			wantRebuild: true,
		},
		{
			name:        "go.mod triggers rebuild",
			relPath:     "go.mod",
			wantRebuild: true,
		},
		{
			name:        "go.sum triggers rebuild",
			relPath:     "go.sum",
			wantRebuild: true,
		},
		{
			name:        "test file does not trigger rebuild",
			relPath:     "sample_test.go",
			wantRebuild: false,
		},
		{
			name:        "testdata go file does not trigger rebuild",
			relPath:     filepath.Join("testdata", "fixture.go"),
			wantRebuild: false,
		},
		{
			name:        "dist go file does not trigger rebuild",
			relPath:     filepath.Join("dist", "generated.go"),
			wantRebuild: false,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			f := newMakeFixture(t)
			f.setValidFakeGolangciLint(t)

			if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "bin/custom-gcl"); err != nil {
				t.Fatalf("initial build failed: %v\noutput:\n%s", err, out)
			}

			binTime := f.baseTime.Add(10 * time.Second)
			if err := os.Chtimes(f.customGCLPath(), binTime, binTime); err != nil {
				t.Fatalf("chtimes bin/custom-gcl: %v", err)
			}

			touchTime := binTime.Add(5 * time.Second)
			targetFile := filepath.Join(f.dir, tc.relPath)
			if err := os.Chtimes(targetFile, touchTime, touchTime); err != nil {
				t.Fatalf("chtimes %s: %v", tc.relPath, err)
			}

			if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v2"}, "lint"); err != nil {
				t.Fatalf("make lint failed: %v\noutput:\n%s", err, out)
			}

			gclCalls := readLogLines(t, f.gclLog)
			runCalls := readLogLines(t, f.runLog)
			if tc.wantRebuild {
				if len(gclCalls) != 2 {
					t.Fatalf("golangci-lint calls = %d, want 2 (rebuild expected)", len(gclCalls))
				}
				if len(runCalls) == 0 || !strings.HasPrefix(runCalls[0], "v2:") {
					t.Fatalf("run calls = %q, want v2 binary after rebuild", runCalls)
				}
				return
			}

			if len(gclCalls) != 1 {
				t.Fatalf("golangci-lint calls = %d, want 1 (no rebuild expected)", len(gclCalls))
			}
			if len(runCalls) == 0 || !strings.HasPrefix(runCalls[0], "v1:") {
				t.Fatalf("run calls = %q, want original v1 binary", runCalls)
			}
		})
	}
}

func TestMakefileCustomGCLPreservesExistingBinaryOnFailure(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name       string
		fakeScript string
	}{
		{
			name: "non-zero exit after writing partial output",
			fakeScript: `dest=""
while [ "$#" -gt 0 ]; do
	if [ "$1" = "--destination" ]; then shift; dest="$1"; fi
	shift
done
printf 'corrupt' > "$dest/custom-gcl"
chmod 0755 "$dest/custom-gcl"
exit 1`,
		},
		{
			name: "empty executable produced",
			fakeScript: `dest=""
while [ "$#" -gt 0 ]; do
	if [ "$1" = "--destination" ]; then shift; dest="$1"; fi
	shift
done
: > "$dest/custom-gcl"
chmod 0755 "$dest/custom-gcl"`,
		},
		{
			name: "non-executable file produced",
			fakeScript: `dest=""
while [ "$#" -gt 0 ]; do
	if [ "$1" = "--destination" ]; then shift; dest="$1"; fi
	shift
done
printf '#!/bin/sh\nexit 0\n' > "$dest/custom-gcl"
chmod 0644 "$dest/custom-gcl"`,
		},
		{
			name:       "no output file produced",
			fakeScript: `exit 0`,
		},
		{
			name: "directory produced at binary path",
			fakeScript: `dest=""
while [ "$#" -gt 0 ]; do
	if [ "$1" = "--destination" ]; then shift; dest="$1"; fi
	shift
done
mkdir -p "$dest/custom-gcl"`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			f := newMakeFixture(t)
			existingContent := "#!/bin/sh\n# preserved-good-binary\n"
			oldTime := f.baseTime.Add(-10 * time.Second)
			writeFileAt(t, f.customGCLPath(), existingContent, 0o755, oldTime)

			f.setFakeGolangciLint(t, tc.fakeScript)

			out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint")
			if err == nil {
				t.Fatalf("make lint unexpectedly succeeded\noutput:\n%s", out)
			}

			gotBytes, readErr := os.ReadFile(f.customGCLPath())
			if readErr != nil {
				t.Fatalf("read preserved bin/custom-gcl: %v", readErr)
			}
			if string(gotBytes) != existingContent {
				t.Fatalf("bin/custom-gcl content = %q, want preserved %q", string(gotBytes), existingContent)
			}
			f.assertNoLeftoverStagingDirs(t)
		})
	}
}

func TestMakefileCustomGCLRejectsDirectoryDestination(t *testing.T) {
	t.Parallel()
	t.Run("stale directory rejected before invoking golangci-lint", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		if err := os.MkdirAll(f.customGCLPath(), 0o755); err != nil {
			t.Fatalf("mkdir bin/custom-gcl: %v", err)
		}
		oldTime := f.baseTime.Add(-10 * time.Second)
		if err := os.Chtimes(f.customGCLPath(), oldTime, oldTime); err != nil {
			t.Fatalf("chtimes dir: %v", err)
		}

		out, err := f.runMake(t, f.pathWithFakeBin(), nil, "bin/custom-gcl")
		if err == nil {
			t.Fatalf("make bin/custom-gcl unexpectedly succeeded on directory destination\noutput:\n%s", out)
		}
		if !strings.Contains(out, "is a directory") {
			t.Errorf("error output = %q, want mention of directory", out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 0 {
			t.Fatalf("golangci-lint was invoked %d times, want 0", got)
		}
		info, statErr := os.Lstat(f.customGCLPath())
		if statErr != nil || !info.IsDir() {
			t.Fatalf("directory at bin/custom-gcl should remain untouched; statErr=%v info=%v", statErr, info)
		}
		f.assertNoLeftoverStagingDirs(t)
	})

	t.Run("up-to-date directory rejected by lint target", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		if err := os.MkdirAll(f.customGCLPath(), 0o755); err != nil {
			t.Fatalf("mkdir bin/custom-gcl: %v", err)
		}
		newTime := time.Now().Add(5 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(f.customGCLPath(), newTime, newTime); err != nil {
			t.Fatalf("chtimes dir: %v", err)
		}

		out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint")
		if err == nil {
			t.Fatalf("make lint unexpectedly succeeded on directory at bin/custom-gcl\noutput:\n%s", out)
		}
	})
}

func TestMakefileLintRejectsInvalidUpToDateBinary(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name    string
		content string
		mode    os.FileMode
	}{
		{
			name:    "empty executable",
			content: "",
			mode:    0o755,
		},
		{
			name:    "non-executable non-empty file",
			content: "#!/bin/sh\nexit 0\n",
			mode:    0o644,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			f := newMakeFixture(t)
			f.setValidFakeGolangciLint(t)

			newTime := time.Now().Add(5 * time.Second).Truncate(time.Second)
			writeFileAt(t, f.customGCLPath(), tc.content, tc.mode, newTime)

			out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint")
			if err == nil {
				t.Fatalf("make lint unexpectedly succeeded for %s\noutput:\n%s", tc.name, out)
			}
			if got := len(readLogLines(t, f.gclLog)); got != 0 {
				t.Fatalf("golangci-lint was invoked %d times for up-to-date binary, want 0", got)
			}
		})
	}
}

func TestMakefileCustomGCLSymlinkHandling(t *testing.T) {
	t.Parallel()
	t.Run("valid build replaces symlink without modifying target", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		targetPath := filepath.Join(f.dir, "external-target")
		targetContent := "do-not-overwrite"
		oldTime := f.baseTime.Add(-10 * time.Second)
		writeFileAt(t, targetPath, targetContent, 0o755, oldTime)

		if err := os.MkdirAll(filepath.Dir(f.customGCLPath()), 0o755); err != nil {
			t.Fatalf("mkdir bin: %v", err)
		}
		if err := os.Symlink(targetPath, f.customGCLPath()); err != nil {
			t.Fatalf("symlink: %v", err)
		}

		out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint")
		if err != nil {
			t.Fatalf("make lint failed: %v\noutput:\n%s", err, out)
		}

		info, err := os.Lstat(f.customGCLPath())
		if err != nil {
			t.Fatalf("lstat bin/custom-gcl: %v", err)
		}
		if info.Mode()&os.ModeSymlink != 0 {
			t.Fatalf("bin/custom-gcl is still a symlink after build")
		}
		gotTarget, err := os.ReadFile(targetPath)
		if err != nil {
			t.Fatalf("read symlink target: %v", err)
		}
		if string(gotTarget) != targetContent {
			t.Fatalf("symlink target modified: got %q, want %q", string(gotTarget), targetContent)
		}
		f.assertNoLeftoverStagingDirs(t)
	})

	t.Run("valid build replaces dangling symlink", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		if err := os.MkdirAll(filepath.Dir(f.customGCLPath()), 0o755); err != nil {
			t.Fatalf("mkdir bin: %v", err)
		}
		if err := os.Symlink(filepath.Join(f.dir, "does-not-exist"), f.customGCLPath()); err != nil {
			t.Fatalf("symlink: %v", err)
		}

		out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint")
		if err != nil {
			t.Fatalf("make lint failed on dangling symlink: %v\noutput:\n%s", err, out)
		}
		info, err := os.Lstat(f.customGCLPath())
		if err != nil {
			t.Fatalf("lstat bin/custom-gcl: %v", err)
		}
		if !info.Mode().IsRegular() || info.Mode()&os.ModeSymlink != 0 {
			t.Fatalf("bin/custom-gcl mode=%v, want regular non-symlink file", info.Mode())
		}
		f.assertNoLeftoverStagingDirs(t)
	})

	t.Run("failed build preserves existing symlink", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setFakeGolangciLint(t, "exit 1")

		targetPath := filepath.Join(f.dir, "external-target")
		oldTime := f.baseTime.Add(-10 * time.Second)
		writeFileAt(t, targetPath, "keep-me", 0o755, oldTime)

		if err := os.MkdirAll(filepath.Dir(f.customGCLPath()), 0o755); err != nil {
			t.Fatalf("mkdir bin: %v", err)
		}
		if err := os.Symlink(targetPath, f.customGCLPath()); err != nil {
			t.Fatalf("symlink: %v", err)
		}

		if _, err := f.runMake(t, f.pathWithFakeBin(), nil, "bin/custom-gcl"); err == nil {
			t.Fatal("make bin/custom-gcl unexpectedly succeeded")
		}

		info, err := os.Lstat(f.customGCLPath())
		if err != nil {
			t.Fatalf("lstat bin/custom-gcl: %v", err)
		}
		if info.Mode()&os.ModeSymlink == 0 {
			t.Fatalf("bin/custom-gcl symlink was not preserved on failed build")
		}
		f.assertNoLeftoverStagingDirs(t)
	})
}

func TestMakefileCustomGCLMissingGolangciLint(t *testing.T) {
	t.Parallel()
	f := newMakeFixture(t)
	minimalBin := buildMinimalPathWithoutGolangciLint(t)

	out, err := f.runMake(t, minimalBin, nil, "bin/custom-gcl")
	if err == nil {
		t.Fatalf("make bin/custom-gcl unexpectedly succeeded without golangci-lint\noutput:\n%s", out)
	}
	if !strings.Contains(out, "golangci-lint") {
		t.Errorf("error output = %q, want mention of golangci-lint", out)
	}
	f.assertNoLeftoverStagingDirs(t)
}

func TestMakefileLintStopsWhenConfigVerifyFails(t *testing.T) {
	t.Parallel()
	f := newMakeFixture(t)
	newTime := time.Now().Add(5 * time.Second).Truncate(time.Second)
	script := `#!/bin/sh
set -eu
printf '%s\n' "$*" >> "` + f.runLog + `"
if [ "${1:-}" = "config" ]; then
	echo "invalid config" >&2
	exit 1
fi
`
	writeFileAt(t, f.customGCLPath(), script, 0o755, newTime)

	out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint")
	if err == nil {
		t.Fatalf("make lint unexpectedly succeeded when config verify failed\noutput:\n%s", out)
	}
	gotRuns := readLogLines(t, f.runLog)
	wantRuns := []string{"config verify"}
	if !slices.Equal(gotRuns, wantRuns) {
		t.Fatalf("custom-gcl invocations = %q, want %q", gotRuns, wantRuns)
	}
}

func copyRepoFile(t *testing.T, src, dst string, mtime time.Time) {
	t.Helper()
	data, err := os.ReadFile(src)
	if err != nil {
		t.Fatalf("read %s: %v", src, err)
	}
	writeFileAt(t, dst, string(data), 0o644, mtime)
}

func writeFileAt(t *testing.T, path, content string, mode os.FileMode, mtime time.Time) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", filepath.Dir(path), err)
	}
	if err := os.WriteFile(path, []byte(content), mode); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
	if err := os.Chtimes(path, mtime, mtime); err != nil {
		t.Fatalf("chtimes %s: %v", path, err)
	}
}

func buildMinimalPathWithoutGolangciLint(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	for _, tool := range []string{"sh", "find", "mkdir", "mktemp", "rm", "mv"} {
		toolPath, err := exec.LookPath(tool)
		if err != nil {
			t.Fatalf("exec.LookPath(%q): %v", tool, err)
		}
		if err := os.Symlink(toolPath, filepath.Join(dir, tool)); err != nil {
			t.Fatalf("symlink %s: %v", tool, err)
		}
	}
	return dir
}

func replaceEnv(env []string, key, value string) []string {
	prefix := key + "="
	out := make([]string, 0, len(env)+1)
	replaced := false
	for _, kv := range env {
		if strings.HasPrefix(kv, prefix) {
			out = append(out, prefix+value)
			replaced = true
			continue
		}
		out = append(out, kv)
	}
	if !replaced {
		out = append(out, prefix+value)
	}
	return out
}

func readLogLines(t *testing.T, path string) []string {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		if os.IsNotExist(err) {
			return nil
		}
		t.Fatalf("read log %s: %v", path, err)
	}
	trimmed := strings.TrimSpace(string(data))
	if trimmed == "" {
		return nil
	}
	return strings.Split(trimmed, "\n")
}
