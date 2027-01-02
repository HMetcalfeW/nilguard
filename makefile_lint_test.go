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

	copyRepoFile(t, "Makefile", filepath.Join(dir, "Makefile"), 0o644, baseTime)
	copyRepoFile(t, filepath.Join("scripts", "build-custom-gcl.sh"), filepath.Join(dir, "scripts", "build-custom-gcl.sh"), 0o755, baseTime)
	copyRepoFile(t, ".custom-gcl.yml", filepath.Join(dir, ".custom-gcl.yml"), 0o644, baseTime)

	writeFileAt(t, filepath.Join(dir, "go.mod"), "module example.com/test\n\ngo 1.26.0\n", 0o644, baseTime)
	writeFileAt(t, filepath.Join(dir, "go.sum"), "example.com/dep v1.0.0 h1:abc=\n", 0o644, baseTime)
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

func (f *makeFixture) stampPath() string {
	return filepath.Join(f.dir, "bin", ".custom-gcl.stamp")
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
	env := []string{
		"PATH=" + pathEnv,
		"HOME=" + f.dir,
		"TMPDIR=" + os.TempDir(),
	}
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
	assertNoLeftoverStagingDirsIn(t, filepath.Join(f.dir, "bin"))
}

func assertNoLeftoverStagingDirsIn(t *testing.T, dir string) {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		if os.IsNotExist(err) {
			return
		}
		t.Fatalf("readdir %s: %v", dir, err)
	}
	for _, entry := range entries {
		name := entry.Name()
		if strings.HasPrefix(name, ".") && !strings.HasSuffix(name, ".stamp") && !strings.HasSuffix(name, ".cache") {
			t.Errorf("leftover temp staging entry in %s: %s", dir, name)
		}
	}
}

func TestMakefileLintValidInstallAndRun(t *testing.T) {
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
	if !info.Mode().IsRegular() || info.Mode()&os.ModeSymlink != 0 || info.Size() == 0 || info.Mode().Perm()&0o111 == 0 {
		t.Fatalf("bin/custom-gcl mode=%v size=%d; want non-empty executable regular file", info.Mode(), info.Size())
	}

	stampInfo, err := os.Lstat(f.stampPath())
	if err != nil {
		t.Fatalf("lstat stamp: %v", err)
	}
	if !stampInfo.Mode().IsRegular() || stampInfo.Mode()&os.ModeSymlink != 0 || stampInfo.Size() == 0 {
		t.Fatalf("stamp mode=%v size=%d; want non-empty regular file", stampInfo.Mode(), stampInfo.Size())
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

	// Second run with no input changes must reuse the cached binary.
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

func TestMakefileLintRebuildDependencies(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name        string
		mutate      func(t *testing.T, f *makeFixture)
		wantRebuild bool
	}{
		{
			name: "non-test go file edit triggers rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, "sample.go"), "// edited\n")
			},
			wantRebuild: true,
		},
		{
			name: "nested non-test go file edit triggers rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, "sub", "nested.go"), "// edited\n")
			},
			wantRebuild: true,
		},
		{
			name: "adding non-test go file triggers rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				writeFileAt(t, filepath.Join(f.dir, "sub", "added.go"), "package sub\n", 0o644, f.baseTime)
			},
			wantRebuild: true,
		},
		{
			name: "deleting non-test go file triggers rebuild even when binary is newer",
			mutate: func(t *testing.T, f *makeFixture) {
				future := time.Now().Add(10 * time.Second).Truncate(time.Second)
				if err := os.Chtimes(f.customGCLPath(), future, future); err != nil {
					t.Fatalf("chtimes bin/custom-gcl: %v", err)
				}
				if err := os.Chtimes(f.stampPath(), future, future); err != nil {
					t.Fatalf("chtimes stamp: %v", err)
				}
				if err := os.Remove(filepath.Join(f.dir, "sub", "nested.go")); err != nil {
					t.Fatalf("remove sub/nested.go: %v", err)
				}
			},
			wantRebuild: true,
		},
		{
			name: "renaming non-test go file with identical content triggers rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				if err := os.Rename(
					filepath.Join(f.dir, "sub", "nested.go"),
					filepath.Join(f.dir, "sub", "renamed.go"),
				); err != nil {
					t.Fatalf("rename sub/nested.go: %v", err)
				}
			},
			wantRebuild: true,
		},
		{
			name: "custom-gcl config edit triggers rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, ".custom-gcl.yml"), "# edited\n")
			},
			wantRebuild: true,
		},
		{
			name: "go.mod edit triggers rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, "go.mod"), "\n")
			},
			wantRebuild: true,
		},
		{
			name: "go.sum edit triggers rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, "go.sum"), "example.com/dep2 v1.0.0 h1:def=\n")
			},
			wantRebuild: true,
		},
		{
			name: "Makefile edit triggers rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, "Makefile"), "\n# edited\n")
			},
			wantRebuild: true,
		},
		{
			name: "build script edit triggers rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, "scripts", "build-custom-gcl.sh"), "\n# edited\n")
			},
			wantRebuild: true,
		},
		{
			name: "test file edit does not trigger rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, "sample_test.go"), "// edited\n")
			},
			wantRebuild: false,
		},
		{
			name: "testdata go file edit does not trigger rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, "testdata", "fixture.go"), "// edited\n")
			},
			wantRebuild: false,
		},
		{
			name: "dist go file edit does not trigger rebuild",
			mutate: func(t *testing.T, f *makeFixture) {
				appendLine(t, filepath.Join(f.dir, "dist", "generated.go"), "// edited\n")
			},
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

			tc.mutate(t, f)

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

func TestMakefileLintFilenamesWithSpaces(t *testing.T) {
	t.Parallel()
	f := newMakeFixture(t)
	f.setValidFakeGolangciLint(t)

	spacedFile := filepath.Join(f.dir, "_local", "scratch copy.go")
	writeFileAt(t, spacedFile, "package scratch\n", 0o644, f.baseTime)
	writeFileAt(t, filepath.Join(f.dir, "sub", "it's a copy.go"), "package sub\n", 0o644, f.baseTime)

	out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "lint")
	if err != nil {
		t.Fatalf("make lint failed with spaces in filename: %v\noutput:\n%s", err, out)
	}
	if got := len(readLogLines(t, f.gclLog)); got != 1 {
		t.Fatalf("golangci-lint calls = %d, want 1", got)
	}

	// Second run with unchanged spaced files reuses cache.
	out, err = f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v2"}, "lint")
	if err != nil {
		t.Fatalf("second make lint failed with spaces in filename: %v\noutput:\n%s", err, out)
	}
	if got := len(readLogLines(t, f.gclLog)); got != 1 {
		t.Fatalf("golangci-lint calls = %d after cached run, want 1", got)
	}

	// Deleting the file with spaces triggers a clean rebuild.
	if err := os.Remove(spacedFile); err != nil {
		t.Fatalf("remove spaced file: %v", err)
	}
	out, err = f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v3"}, "lint")
	if err != nil {
		t.Fatalf("make lint failed after deleting spaced file: %v\noutput:\n%s", err, out)
	}
	if got := len(readLogLines(t, f.gclLog)); got != 2 {
		t.Fatalf("golangci-lint calls = %d after deleting spaced file, want 2", got)
	}
	runCalls := readLogLines(t, f.runLog)
	if len(runCalls) < 6 || !strings.HasPrefix(runCalls[len(runCalls)-1], "v3:") {
		t.Fatalf("run calls = %q, want latest run from rebuilt v3 binary", runCalls)
	}
}

func TestMakefileLintPreservesExistingBinaryOnFailure(t *testing.T) {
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
		{
			name: "symlink produced at binary path",
			fakeScript: `dest=""
while [ "$#" -gt 0 ]; do
	if [ "$1" = "--destination" ]; then shift; dest="$1"; fi
	shift
done
printf '#!/bin/sh\nexit 0\n' > "$dest/real-bin"
chmod 0755 "$dest/real-bin"
ln -s "$dest/real-bin" "$dest/custom-gcl"`,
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
			origBin, err := os.ReadFile(f.customGCLPath())
			if err != nil {
				t.Fatalf("read initial bin/custom-gcl: %v", err)
			}
			origStamp, err := os.ReadFile(f.stampPath())
			if err != nil {
				t.Fatalf("read initial stamp: %v", err)
			}

			// Mutate source so stamp mismatches and triggers rebuild.
			appendLine(t, filepath.Join(f.dir, "sample.go"), "// trigger rebuild\n")
			f.setFakeGolangciLint(t, tc.fakeScript)

			out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint")
			if err == nil {
				t.Fatalf("make lint unexpectedly succeeded\noutput:\n%s", out)
			}

			gotBin, err := os.ReadFile(f.customGCLPath())
			if err != nil {
				t.Fatalf("read preserved bin/custom-gcl: %v", err)
			}
			if string(gotBin) != string(origBin) {
				t.Fatalf("bin/custom-gcl modified on failed rebuild")
			}
			gotStamp, err := os.ReadFile(f.stampPath())
			if err != nil {
				t.Fatalf("read preserved stamp: %v", err)
			}
			if string(gotStamp) != string(origStamp) {
				t.Fatalf("stamp modified on failed rebuild: got %q, want %q", string(gotStamp), string(origStamp))
			}
			f.assertNoLeftoverStagingDirs(t)
		})
	}
}

func TestMakefileLintRejectsDirectoryDestination(t *testing.T) {
	t.Parallel()
	t.Run("directory at bin/custom-gcl rejected even with valid stamp", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "bin/custom-gcl"); err != nil {
			t.Fatalf("initial build failed: %v\noutput:\n%s", err, out)
		}
		if err := os.Remove(f.customGCLPath()); err != nil {
			t.Fatalf("remove bin/custom-gcl: %v", err)
		}
		if err := os.MkdirAll(f.customGCLPath(), 0o755); err != nil {
			t.Fatalf("mkdir bin/custom-gcl: %v", err)
		}
		future := time.Now().Add(10 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(f.customGCLPath(), future, future); err != nil {
			t.Fatalf("chtimes dir: %v", err)
		}

		out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint")
		if err == nil {
			t.Fatalf("make lint unexpectedly succeeded on directory destination\noutput:\n%s", out)
		}
		if !strings.Contains(out, "is a directory") {
			t.Errorf("error output = %q, want mention of directory", out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 1 {
			t.Fatalf("golangci-lint invoked %d times total, want 1 (none on directory error)", got)
		}
		info, statErr := os.Lstat(f.customGCLPath())
		if statErr != nil || !info.IsDir() {
			t.Fatalf("directory at bin/custom-gcl should remain untouched; statErr=%v info=%v", statErr, info)
		}
		f.assertNoLeftoverStagingDirs(t)
	})

	t.Run("directory at stamp path rejected before invoking golangci-lint", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		if err := os.MkdirAll(f.stampPath(), 0o755); err != nil {
			t.Fatalf("mkdir stamp dir: %v", err)
		}

		out, err := f.runMake(t, f.pathWithFakeBin(), nil, "bin/custom-gcl")
		if err == nil {
			t.Fatalf("make bin/custom-gcl unexpectedly succeeded on directory stamp\noutput:\n%s", out)
		}
		if !strings.Contains(out, "is a directory") {
			t.Errorf("error output = %q, want mention of directory", out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 0 {
			t.Fatalf("golangci-lint invoked %d times, want 0", got)
		}
		f.assertNoLeftoverStagingDirs(t)
	})
}

func TestMakefileLintInvalidExistingBinary(t *testing.T) {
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
		t.Run(tc.name+" rejected when rebuild fails", func(t *testing.T) {
			t.Parallel()
			f := newMakeFixture(t)
			f.setValidFakeGolangciLint(t)

			// Produce a matching stamp first, then replace binary with invalid file.
			if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "bin/custom-gcl"); err != nil {
				t.Fatalf("initial build failed: %v\noutput:\n%s", err, out)
			}
			future := time.Now().Add(10 * time.Second).Truncate(time.Second)
			writeFileAt(t, f.customGCLPath(), tc.content, tc.mode, future)
			f.setFakeGolangciLint(t, "exit 1")

			out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint")
			if err == nil {
				t.Fatalf("make lint unexpectedly succeeded for %s\noutput:\n%s", tc.name, out)
			}
		})

		t.Run(tc.name+" replaced when rebuild succeeds", func(t *testing.T) {
			t.Parallel()
			f := newMakeFixture(t)
			f.setValidFakeGolangciLint(t)

			if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "bin/custom-gcl"); err != nil {
				t.Fatalf("initial build failed: %v\noutput:\n%s", err, out)
			}
			future := time.Now().Add(10 * time.Second).Truncate(time.Second)
			writeFileAt(t, f.customGCLPath(), tc.content, tc.mode, future)

			out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v2"}, "lint")
			if err != nil {
				t.Fatalf("make lint failed to replace %s: %v\noutput:\n%s", tc.name, err, out)
			}
			if got := len(readLogLines(t, f.gclLog)); got != 2 {
				t.Fatalf("golangci-lint calls = %d, want 2 (rebuild required)", got)
			}
			wantRuns := []string{"v2:config verify", "v2:run"}
			if got := readLogLines(t, f.runLog); !slices.Equal(got, wantRuns) {
				t.Fatalf("custom-gcl runs = %q, want %q", got, wantRuns)
			}
		})
	}
}

func TestMakefileLintSymlinkHandling(t *testing.T) {
	t.Parallel()
	t.Run("up-to-date symlink with matching stamp is never executed and is replaced", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		// Establish a valid matching stamp first.
		if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "bin/custom-gcl"); err != nil {
			t.Fatalf("initial build failed: %v\noutput:\n%s", err, out)
		}

		// Replace bin/custom-gcl with an up-to-date symlink pointing to an external executable.
		targetPath := filepath.Join(f.dir, "external-target")
		targetScript := "#!/bin/sh\nprintf 'SYMLINK_TARGET_EXECUTED\\n' >> \"" + f.runLog + "\"\nexit 0\n"
		future := time.Now().Add(10 * time.Second).Truncate(time.Second)
		writeFileAt(t, targetPath, targetScript, 0o755, future)

		if err := os.Remove(f.customGCLPath()); err != nil {
			t.Fatalf("remove bin/custom-gcl: %v", err)
		}
		if err := os.Symlink(targetPath, f.customGCLPath()); err != nil {
			t.Fatalf("symlink: %v", err)
		}

		out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v2"}, "lint")
		if err != nil {
			t.Fatalf("make lint failed: %v\noutput:\n%s", err, out)
		}

		info, err := os.Lstat(f.customGCLPath())
		if err != nil {
			t.Fatalf("lstat bin/custom-gcl: %v", err)
		}
		if !info.Mode().IsRegular() || info.Mode()&os.ModeSymlink != 0 {
			t.Fatalf("bin/custom-gcl mode=%v, want regular non-symlink file", info.Mode())
		}

		gotTarget, err := os.ReadFile(targetPath)
		if err != nil {
			t.Fatalf("read symlink target: %v", err)
		}
		if string(gotTarget) != targetScript {
			t.Fatalf("symlink target was modified")
		}

		wantRuns := []string{"v2:config verify", "v2:run"}
		if got := readLogLines(t, f.runLog); !slices.Equal(got, wantRuns) {
			t.Fatalf("custom-gcl invocations = %q, want %q (symlink target must never run)", got, wantRuns)
		}
		f.assertNoLeftoverStagingDirs(t)
	})

	t.Run("symlink to directory is replaced without modifying target directory", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		targetDir := filepath.Join(f.dir, "external-dir")
		sentinel := filepath.Join(targetDir, "keep.txt")
		writeFileAt(t, sentinel, "keep", 0o644, f.baseTime)

		if err := os.MkdirAll(filepath.Dir(f.customGCLPath()), 0o755); err != nil {
			t.Fatalf("mkdir bin: %v", err)
		}
		if err := os.Symlink(targetDir, f.customGCLPath()); err != nil {
			t.Fatalf("symlink to dir: %v", err)
		}

		out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "lint")
		if err != nil {
			t.Fatalf("make lint failed on symlink-to-dir: %v\noutput:\n%s", err, out)
		}
		info, err := os.Lstat(f.customGCLPath())
		if err != nil {
			t.Fatalf("lstat bin/custom-gcl: %v", err)
		}
		if !info.Mode().IsRegular() || info.Mode()&os.ModeSymlink != 0 {
			t.Fatalf("bin/custom-gcl mode=%v, want regular non-symlink file", info.Mode())
		}
		if _, err := os.Stat(sentinel); err != nil {
			t.Fatalf("target directory sentinel missing: %v", err)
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

		out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "lint")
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

	t.Run("failed build preserves existing symlink and never executes target", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setFakeGolangciLint(t, "exit 1")

		targetPath := filepath.Join(f.dir, "external-target")
		targetScript := "#!/bin/sh\nprintf 'SYMLINK_TARGET_EXECUTED\\n' >> \"" + f.runLog + "\"\nexit 0\n"
		future := time.Now().Add(10 * time.Second).Truncate(time.Second)
		writeFileAt(t, targetPath, targetScript, 0o755, future)

		if err := os.MkdirAll(filepath.Dir(f.customGCLPath()), 0o755); err != nil {
			t.Fatalf("mkdir bin: %v", err)
		}
		if err := os.Symlink(targetPath, f.customGCLPath()); err != nil {
			t.Fatalf("symlink: %v", err)
		}

		if _, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint"); err == nil {
			t.Fatal("make lint unexpectedly succeeded")
		}

		info, err := os.Lstat(f.customGCLPath())
		if err != nil {
			t.Fatalf("lstat bin/custom-gcl: %v", err)
		}
		if info.Mode()&os.ModeSymlink == 0 {
			t.Fatalf("bin/custom-gcl symlink was not preserved on failed build")
		}
		if got := readLogLines(t, f.runLog); len(got) != 0 {
			t.Fatalf("symlink target unexpectedly executed: %q", got)
		}
		f.assertNoLeftoverStagingDirs(t)
	})

	t.Run("symlink at stamp file is replaced without modifying target", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		targetPath := filepath.Join(f.dir, "stamp-target")
		writeFileAt(t, targetPath, "do-not-touch", 0o644, f.baseTime)

		if err := os.MkdirAll(filepath.Dir(f.stampPath()), 0o755); err != nil {
			t.Fatalf("mkdir bin: %v", err)
		}
		if err := os.Symlink(targetPath, f.stampPath()); err != nil {
			t.Fatalf("symlink stamp: %v", err)
		}

		out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "lint")
		if err != nil {
			t.Fatalf("make lint failed with symlink stamp: %v\noutput:\n%s", err, out)
		}
		info, err := os.Lstat(f.stampPath())
		if err != nil {
			t.Fatalf("lstat stamp: %v", err)
		}
		if !info.Mode().IsRegular() || info.Mode()&os.ModeSymlink != 0 {
			t.Fatalf("stamp mode=%v, want regular non-symlink file", info.Mode())
		}
		gotTarget, err := os.ReadFile(targetPath)
		if err != nil {
			t.Fatalf("read stamp target: %v", err)
		}
		if string(gotTarget) != "do-not-touch" {
			t.Fatalf("stamp symlink target modified: %q", string(gotTarget))
		}
		f.assertNoLeftoverStagingDirs(t)
	})
}

func TestMakefileLintMissingGolangciLint(t *testing.T) {
	t.Parallel()
	f := newMakeFixture(t)
	minimalBin := buildMinimalPath(t, false, "")

	out, err := f.runMake(t, minimalBin, nil, "bin/custom-gcl")
	if err == nil {
		t.Fatalf("make bin/custom-gcl unexpectedly succeeded without golangci-lint\noutput:\n%s", out)
	}
	if !strings.Contains(out, "golangci-lint") {
		t.Errorf("error output = %q, want mention of golangci-lint", out)
	}
	f.assertNoLeftoverStagingDirs(t)
}

func TestMakefileLintShasumFallback(t *testing.T) {
	t.Parallel()
	f := newMakeFixture(t)
	if _, err := exec.LookPath("shasum"); err != nil {
		t.Skip("shasum not installed on this platform")
	}
	f.setValidFakeGolangciLint(t)

	shasumOnlyBin := buildMinimalPath(t, true, "shasum")
	pathEnv := f.fakeBin + string(os.PathListSeparator) + shasumOnlyBin

	out, err := f.runMake(t, pathEnv, []string{"FAKE_GCL_TAG=v1"}, "lint")
	if err != nil {
		t.Fatalf("make lint with shasum fallback failed: %v\noutput:\n%s", err, out)
	}
	out, err = f.runMake(t, pathEnv, []string{"FAKE_GCL_TAG=v2"}, "lint")
	if err != nil {
		t.Fatalf("cached make lint with shasum fallback failed: %v\noutput:\n%s", err, out)
	}
	if got := len(readLogLines(t, f.gclLog)); got != 1 {
		t.Fatalf("golangci-lint calls = %d, want 1 (cached with shasum)", got)
	}
	wantRuns := []string{"v1:config verify", "v1:run", "v1:config verify", "v1:run"}
	if got := readLogLines(t, f.runLog); !slices.Equal(got, wantRuns) {
		t.Fatalf("custom-gcl runs = %q, want %q", got, wantRuns)
	}
}

func TestMakefileLintStopsWhenConfigVerifyFails(t *testing.T) {
	t.Parallel()
	f := newMakeFixture(t)
	body := `dest=""
while [ "$#" -gt 0 ]; do
	if [ "$1" = "--destination" ]; then shift; dest="$1"; fi
	shift
done
cat <<'BIN' > "$dest/custom-gcl"
#!/bin/sh
set -eu
printf '%s\n' "$*" >> "` + f.runLog + `"
if [ "${1:-}" = "config" ]; then
	echo "invalid config" >&2
	exit 1
fi
BIN
chmod 0755 "$dest/custom-gcl"`
	f.setFakeGolangciLint(t, body)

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

func TestMakefileLintHashFailureNeverMasksOrWritesEmptyStamp(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name       string
		hashScript string
	}{
		{
			name:       "sha256sum exits non-zero",
			hashScript: "#!/bin/sh\nexit 1\n",
		},
		{
			name:       "sha256sum emits malformed digest",
			hashScript: "#!/bin/sh\nprintf 'not-a-sha256  -\n'\nexit 0\n",
		},
	}

	for _, tc := range tests {
		t.Run("cold build fails when "+tc.name, func(t *testing.T) {
			t.Parallel()
			f := newMakeFixture(t)
			f.setValidFakeGolangciLint(t)

			badHashBin := t.TempDir()
			if err := os.WriteFile(filepath.Join(badHashBin, "sha256sum"), []byte(tc.hashScript), 0o755); err != nil {
				t.Fatalf("write fake sha256sum: %v", err)
			}
			pathEnv := badHashBin + string(os.PathListSeparator) + f.pathWithFakeBin()

			out, err := f.runMake(t, pathEnv, []string{"FAKE_GCL_TAG=v1"}, "lint")
			if err == nil {
				t.Fatalf("make lint unexpectedly succeeded with broken sha256sum\noutput:\n%s", out)
			}
			if got := len(readLogLines(t, f.gclLog)); got != 0 {
				t.Fatalf("golangci-lint invoked %d times, want 0", got)
			}
			if _, statErr := os.Lstat(f.stampPath()); !os.IsNotExist(statErr) {
				t.Fatalf("stamp should not be created on hash failure; statErr=%v", statErr)
			}
			if _, statErr := os.Lstat(f.customGCLPath()); !os.IsNotExist(statErr) {
				t.Fatalf("bin/custom-gcl should not be created on hash failure; statErr=%v", statErr)
			}
		})

		t.Run("subsequent edit fails instead of reusing stale binary when "+tc.name, func(t *testing.T) {
			t.Parallel()
			f := newMakeFixture(t)
			f.setValidFakeGolangciLint(t)

			if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=v1"}, "bin/custom-gcl"); err != nil {
				t.Fatalf("initial build failed: %v\noutput:\n%s", err, out)
			}
			origStamp, err := os.ReadFile(f.stampPath())
			if err != nil {
				t.Fatalf("read initial stamp: %v", err)
			}

			appendLine(t, filepath.Join(f.dir, "sample.go"), "// edited\n")

			badHashBin := t.TempDir()
			if err := os.WriteFile(filepath.Join(badHashBin, "sha256sum"), []byte(tc.hashScript), 0o755); err != nil {
				t.Fatalf("write fake sha256sum: %v", err)
			}
			pathEnv := badHashBin + string(os.PathListSeparator) + f.pathWithFakeBin()

			out, err := f.runMake(t, pathEnv, []string{"FAKE_GCL_TAG=v2"}, "lint")
			if err == nil {
				t.Fatalf("make lint unexpectedly succeeded with broken sha256sum\noutput:\n%s", out)
			}
			if got := len(readLogLines(t, f.gclLog)); got != 1 {
				t.Fatalf("golangci-lint invoked %d times total, want 1", got)
			}
			if got := readLogLines(t, f.runLog); len(got) != 0 {
				t.Fatalf("stale binary unexpectedly executed on hash failure: %q", got)
			}
			gotStamp, err := os.ReadFile(f.stampPath())
			if err != nil {
				t.Fatalf("read stamp after failure: %v", err)
			}
			if string(gotStamp) != string(origStamp) {
				t.Fatalf("stamp changed on hash failure: got %q, want %q", string(gotStamp), string(origStamp))
			}
		})
	}
	for _, failingTool := range []string{"find", "sort"} {
		t.Run("failing "+failingTool+" aborts stamp computation without writing stamp or reusing cache", func(t *testing.T) {
			t.Parallel()
			f := newMakeFixture(t)
			f.setValidFakeGolangciLint(t)

			stubDir := t.TempDir()
			writeFileAt(t, filepath.Join(stubDir, failingTool), "#!/bin/sh\necho '"+failingTool+" failed' >&2\nexit 1\n", 0o755, time.Now())
			badPath := stubDir + string(os.PathListSeparator) + f.pathWithFakeBin()

			out, err := f.runMake(t, badPath, nil, "lint")
			if err == nil {
				t.Fatalf("make lint unexpectedly succeeded with failing %s\noutput:\n%s", failingTool, out)
			}
			if got := len(readLogLines(t, f.gclLog)); got != 0 {
				t.Fatalf("golangci-lint invoked %d times when %s failed, want 0", got, failingTool)
			}
			if _, statErr := os.Lstat(f.stampPath()); !os.IsNotExist(statErr) {
				t.Fatalf("stamp should not exist after %s failure; statErr=%v", failingTool, statErr)
			}
		})
	}
}

func TestMakefileLintPathOverrides(t *testing.T) {
	t.Parallel()
	t.Run("BIN_DIR with absolute temp path builds, caches, and executes cleanly", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		absBinDir := filepath.Join(t.TempDir(), "abs-bin")
		binArg := "BIN_DIR=" + absBinDir

		out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=abs1"}, "lint", binArg)
		if err != nil {
			t.Fatalf("make lint %s failed: %v\noutput:\n%s", binArg, err, out)
		}

		absBinPath := filepath.Join(absBinDir, "custom-gcl")
		absStampPath := filepath.Join(absBinDir, ".custom-gcl.stamp")
		info, err := os.Lstat(absBinPath)
		if err != nil || !info.Mode().IsRegular() || info.Mode().Perm()&0o111 == 0 {
			t.Fatalf("abs binary invalid: err=%v info=%v", err, info)
		}
		if _, err := os.Lstat(absStampPath); err != nil {
			t.Fatalf("abs stamp missing: %v", err)
		}
		if _, err := os.Lstat(f.customGCLPath()); !os.IsNotExist(err) {
			t.Fatalf("default bin/custom-gcl should not exist when BIN_DIR is overridden; err=%v", err)
		}
		assertNoLeftoverStagingDirsIn(t, absBinDir)

		// Second run with the same absolute BIN_DIR reuses cache.
		out, err = f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=abs2"}, "lint", binArg)
		if err != nil {
			t.Fatalf("second make lint %s failed: %v\noutput:\n%s", binArg, err, out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 1 {
			t.Fatalf("golangci-lint calls = %d, want 1 (cached)", got)
		}
		wantRuns := []string{"abs1:config verify", "abs1:run", "abs1:config verify", "abs1:run"}
		if got := readLogLines(t, f.runLog); !slices.Equal(got, wantRuns) {
			t.Fatalf("custom-gcl invocations = %q, want %q", got, wantRuns)
		}
	})

	t.Run("CUSTOM_GCL_BIN=bin/alt uses isolated stamp and executes bin/alt", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		// Build default bin/custom-gcl first.
		if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=default"}, "bin/custom-gcl"); err != nil {
			t.Fatalf("default build failed: %v\noutput:\n%s", err, out)
		}
		origDefaultBin, err := os.ReadFile(f.customGCLPath())
		if err != nil {
			t.Fatalf("read default bin/custom-gcl: %v", err)
		}
		origDefaultStamp, err := os.ReadFile(f.stampPath())
		if err != nil {
			t.Fatalf("read default stamp: %v", err)
		}

		// Run lint with CUSTOM_GCL_BIN=bin/alt.
		out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=alt1"}, "lint", "CUSTOM_GCL_BIN=bin/alt")
		if err != nil {
			t.Fatalf("make lint CUSTOM_GCL_BIN=bin/alt failed: %v\noutput:\n%s", err, out)
		}

		altPath := filepath.Join(f.dir, "bin", "alt")
		altStampPath := filepath.Join(f.dir, "bin", ".alt.stamp")
		info, err := os.Lstat(altPath)
		if err != nil || !info.Mode().IsRegular() || info.Mode().Perm()&0o111 == 0 {
			t.Fatalf("bin/alt invalid: err=%v info=%v", err, info)
		}
		if _, err := os.Lstat(altStampPath); err != nil {
			t.Fatalf("bin/.alt.stamp missing: %v", err)
		}

		// Second run with CUSTOM_GCL_BIN=bin/alt reuses bin/alt via bin/.alt.stamp.
		out, err = f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=alt2"}, "lint", "CUSTOM_GCL_BIN=bin/alt")
		if err != nil {
			t.Fatalf("second make lint CUSTOM_GCL_BIN=bin/alt failed: %v\noutput:\n%s", err, out)
		}

		// Default bin/custom-gcl and its stamp must be untouched and still cached.
		gotDefaultBin, err := os.ReadFile(f.customGCLPath())
		if err != nil {
			t.Fatalf("read default bin/custom-gcl: %v", err)
		}
		if string(gotDefaultBin) != string(origDefaultBin) {
			t.Fatalf("default bin/custom-gcl was modified")
		}
		gotDefaultStamp, err := os.ReadFile(f.stampPath())
		if err != nil {
			t.Fatalf("read default stamp: %v", err)
		}
		if string(gotDefaultStamp) != string(origDefaultStamp) {
			t.Fatalf("default stamp was modified")
		}

		out, err = f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=default2"}, "lint")
		if err != nil {
			t.Fatalf("default make lint failed: %v\noutput:\n%s", err, out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 2 {
			t.Fatalf("golangci-lint calls = %d, want 2 (1 default + 1 alt)", got)
		}
		wantRuns := []string{
			"alt1:config verify", "alt1:run",
			"alt1:config verify", "alt1:run",
			"default:config verify", "default:run",
		}
		if got := readLogLines(t, f.runLog); !slices.Equal(got, wantRuns) {
			t.Fatalf("custom-gcl invocations = %q, want %q", got, wantRuns)
		}
		f.assertNoLeftoverStagingDirs(t)
	})

	t.Run("empty CUSTOM_GCL_BIN rejected cleanly", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint", "CUSTOM_GCL_BIN=")
		if err == nil {
			t.Fatalf("make lint CUSTOM_GCL_BIN= unexpectedly succeeded\noutput:\n%s", out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 0 {
			t.Fatalf("golangci-lint invoked %d times, want 0", got)
		}
	})

	for _, override := range []string{"BIN_DIR=.", "CUSTOM_GCL_BIN=custom-gcl", "CUSTOM_GCL_BIN=./build-custom-gcl"} {
		t.Run(override+" builds without target collision and replaces unstamped executable", func(t *testing.T) {
			t.Parallel()
			f := newMakeFixture(t)
			f.setValidFakeGolangciLint(t)

			binRel := "custom-gcl"
			if override == "CUSTOM_GCL_BIN=./build-custom-gcl" {
				binRel = "build-custom-gcl"
			}

			// Plant an unstamped executable at target path that fails if invoked.
			writeFileAt(t, filepath.Join(f.dir, binRel), "#!/bin/sh\necho stale-root-stub >&2\nexit 99\n", 0o755, time.Now())

			out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=root1"}, "lint", override)
			if err != nil {
				t.Fatalf("make lint %s failed: %v\noutput:\n%s", override, err, out)
			}
			if strings.Contains(out, "Circular") || strings.Contains(out, "overriding commands") {
				t.Fatalf("make emitted target collision warning for %s:\n%s", override, out)
			}
			if got := len(readLogLines(t, f.gclLog)); got != 1 {
				t.Fatalf("golangci-lint calls = %d, want 1", got)
			}
			wantRuns := []string{"root1:config verify", "root1:run"}
			if got := readLogLines(t, f.runLog); !slices.Equal(got, wantRuns) {
				t.Fatalf("custom-gcl invocations = %q, want %q", got, wantRuns)
			}
			entries, err := os.ReadDir(f.dir)
			if err != nil {
				t.Fatalf("readdir %s: %v", f.dir, err)
			}
			for _, entry := range entries {
				if entry.IsDir() && strings.HasPrefix(entry.Name(), "."+binRel+".") {
					t.Errorf("leftover temp staging dir in %s: %s", f.dir, entry.Name())
				}
			}
		})
	}

	t.Run("CUSTOM_GCL_BIN=test does not override test target", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)

		out, err := f.runMake(t, f.pathWithFakeBin(), nil, "-n", "test", "CUSTOM_GCL_BIN=test")
		if err != nil {
			t.Fatalf("make -n test CUSTOM_GCL_BIN=test failed: %v\noutput:\n%s", err, out)
		}
		if strings.Contains(out, "overriding commands") {
			t.Fatalf("CUSTOM_GCL_BIN=test overrode test target:\n%s", out)
		}
		if !strings.Contains(out, "go test -race") {
			t.Fatalf("expected test recipe to run go test -race, got:\n%s", out)
		}
	})

	t.Run("CUSTOM_GCL_BIN inside source directory still hashes Go files in that directory", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		pluginSrc := filepath.Join(f.dir, "golangci", "plugin.go")
		writeFileAt(t, pluginSrc, "package golangci\n// v1\n", 0o644, f.baseTime)

		out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=src1"}, "lint", "CUSTOM_GCL_BIN=golangci/custom-gcl")
		if err != nil {
			t.Fatalf("initial make lint CUSTOM_GCL_BIN=golangci/custom-gcl failed: %v\noutput:\n%s", err, out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 1 {
			t.Fatalf("golangci-lint calls = %d, want 1", got)
		}

		// Edit Go source inside golangci/ and verify stamp invalidation triggers rebuild.
		appendLine(t, pluginSrc, "// edited\n")
		out, err = f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=src2"}, "lint", "CUSTOM_GCL_BIN=golangci/custom-gcl")
		if err != nil {
			t.Fatalf("post-edit make lint CUSTOM_GCL_BIN=golangci/custom-gcl failed: %v\noutput:\n%s", err, out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 2 {
			t.Fatalf("golangci-lint calls after plugin edit = %d, want 2", got)
		}
		wantRuns := []string{"src1:config verify", "src1:run", "src2:config verify", "src2:run"}
		if got := readLogLines(t, f.runLog); !slices.Equal(got, wantRuns) {
			t.Fatalf("custom-gcl invocations = %q, want %q", got, wantRuns)
		}
		assertNoLeftoverStagingDirsIn(t, filepath.Join(f.dir, "golangci"))
	})
}

func TestMakefileLintCacheAndBinaryDigest(t *testing.T) {
	t.Parallel()

	t.Run("GOLANGCI_LINT_CACHE changes when nested plugin source changes and stays stable on warm runs", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		cacheLog := filepath.Join(f.dir, ".cache-env.log")
		body := `#!/bin/sh
set -eu
printf 'call\n' >> "` + f.gclLog + `"
dest=""
while [ "$#" -gt 0 ]; do
	if [ "$1" = "--destination" ]; then
		dest="$2"
		shift 2
		continue
	fi
	shift
done
cat <<BIN > "$dest/custom-gcl"
#!/bin/sh
set -eu
if [ "\$1" = "run" ]; then
	mkdir -p "\${GOLANGCI_LINT_CACHE}"
	printf '%s\n' "\${GOLANGCI_LINT_CACHE}" >> "` + cacheLog + `"
fi
BIN
chmod 0755 "$dest/custom-gcl"`
		f.setFakeGolangciLint(t, body)

		pluginSrc := filepath.Join(f.dir, "golangci", "plugin.go")
		writeFileAt(t, pluginSrc, "package golangci\n// v1\n", 0o644, f.baseTime)

		// Pre-existing unrelated file inside bin/.custom-gcl.cache must survive builds and rebuilds.
		unrelatedMarker := filepath.Join(f.dir, "bin", ".custom-gcl.cache", "unrelated")
		writeFileAt(t, unrelatedMarker, "keep me\n", 0o644, f.baseTime)

		if out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint"); err != nil {
			t.Fatalf("first make lint failed: %v\noutput:\n%s", err, out)
		}
		if out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint"); err != nil {
			t.Fatalf("second warm make lint failed: %v\noutput:\n%s", err, out)
		}

		// Edit nested plugin source -> must rebuild and pass a new GOLANGCI_LINT_CACHE dir.
		appendLine(t, pluginSrc, "// plugin logic changed\n")
		if out, err := f.runMake(t, f.pathWithFakeBin(), nil, "lint"); err != nil {
			t.Fatalf("post-edit make lint failed: %v\noutput:\n%s", err, out)
		}

		caches := readLogLines(t, cacheLog)
		if len(caches) != 3 {
			t.Fatalf("recorded GOLANGCI_LINT_CACHE count = %d, want 3 (%q)", len(caches), caches)
		}
		if caches[0] == "" || caches[0] != caches[1] {
			t.Fatalf("warm runs should share cache dir: run1=%q run2=%q", caches[0], caches[1])
		}
		if caches[2] == "" || caches[2] == caches[0] {
			t.Fatalf("nested plugin edit must rotate GOLANGCI_LINT_CACHE: before=%q after=%q", caches[0], caches[2])
		}
		if _, err := os.Stat(caches[0]); !os.IsNotExist(err) {
			t.Fatalf("stale cache dir %s should be removed on rebuild; err=%v", caches[0], err)
		}
		gotMarker, err := os.ReadFile(unrelatedMarker)
		if err != nil || string(gotMarker) != "keep me\n" {
			t.Fatalf("unrelated cache marker was removed or modified: got=%q err=%v", string(gotMarker), err)
		}
		f.assertNoLeftoverStagingDirs(t)
	})

	t.Run("valid stamp without trailing newline succeeds in lint without failing", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=nl"}, "lint"); err != nil {
			t.Fatalf("initial make lint failed: %v\noutput:\n%s", err, out)
		}
		stampBytes, err := os.ReadFile(f.stampPath())
		if err != nil {
			t.Fatalf("read stamp: %v", err)
		}
		trimmed := strings.TrimRight(string(stampBytes), "\n")
		writeFileAt(t, f.stampPath(), trimmed, 0o644, time.Now())

		if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=nl2"}, "lint"); err != nil {
			t.Fatalf("make lint with newline-free stamp failed: %v\noutput:\n%s", err, out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 1 {
			t.Fatalf("golangci-lint calls = %d, want 1 (cached)", got)
		}
	})

	t.Run("symlinked cache root is never traversed during prior cache entry cleanup", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		pluginSrc := filepath.Join(f.dir, "golangci", "plugin.go")
		writeFileAt(t, pluginSrc, "package golangci\n// v1\n", 0o644, f.baseTime)

		if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=s1"}, "lint"); err != nil {
			t.Fatalf("initial make lint failed: %v\noutput:\n%s", err, out)
		}
		stampBytes, err := os.ReadFile(f.stampPath())
		if err != nil {
			t.Fatalf("read stamp: %v", err)
		}
		fields := strings.Fields(string(stampBytes))
		if len(fields) != 2 {
			t.Fatalf("unexpected stamp format: %q", string(stampBytes))
		}
		prevStamp := fields[0]

		// Point bin/.custom-gcl.cache to an external directory containing a matching 64-hex subdir.
		externalRoot := t.TempDir()
		externalEntry := filepath.Join(externalRoot, prevStamp)
		externalFile := filepath.Join(externalEntry, "keep.txt")
		writeFileAt(t, externalFile, "must survive\n", 0o644, f.baseTime)
		cacheRoot := filepath.Join(f.dir, "bin", ".custom-gcl.cache")
		if err := os.RemoveAll(cacheRoot); err != nil {
			t.Fatalf("remove cacheRoot: %v", err)
		}
		if err := os.Symlink(externalRoot, cacheRoot); err != nil {
			t.Fatalf("symlink cacheRoot: %v", err)
		}

		// Trigger rebuild via plugin edit and verify external target is completely untouched.
		appendLine(t, pluginSrc, "// v2\n")
		if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=s2"}, "lint"); err != nil {
			t.Fatalf("post-edit make lint failed: %v\noutput:\n%s", err, out)
		}
		got, err := os.ReadFile(externalFile)
		if err != nil || string(got) != "must survive\n" {
			t.Fatalf("symlinked cache root target was modified or deleted: got=%q err=%v", string(got), err)
		}
	})

	t.Run("out-of-band replacement of bin/custom-gcl invalidates cache despite matching input stamp", func(t *testing.T) {
		t.Parallel()
		f := newMakeFixture(t)
		f.setValidFakeGolangciLint(t)

		if out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=orig"}, "lint"); err != nil {
			t.Fatalf("initial make lint failed: %v\noutput:\n%s", err, out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 1 {
			t.Fatalf("initial golangci-lint calls = %d, want 1", got)
		}

		// Overwrite bin/custom-gcl with an unrelated executable without changing inputs or stamp.
		writeFileAt(t, f.customGCLPath(), "#!/bin/sh\necho hijacked >&2\nexit 99\n", 0o755, time.Now())

		out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=rebuilt"}, "lint")
		if err != nil {
			t.Fatalf("make lint after binary replacement failed: %v\noutput:\n%s", err, out)
		}
		if got := len(readLogLines(t, f.gclLog)); got != 2 {
			t.Fatalf("golangci-lint calls = %d, want 2 (rebuild triggered by binary digest mismatch)", got)
		}
		wantRuns := []string{"orig:config verify", "orig:run", "rebuilt:config verify", "rebuilt:run"}
		if got := readLogLines(t, f.runLog); !slices.Equal(got, wantRuns) {
			t.Fatalf("custom-gcl invocations = %q, want %q", got, wantRuns)
		}
	})
}

func TestMakefileLintIgnoresInheritedMakeOverrides(t *testing.T) {
	outsideRoot := t.TempDir()
	outsideDir := filepath.Join(outsideRoot, "outside-bin")
	injectedMk := filepath.Join(outsideRoot, "injected.mk")
	writeFileAt(t, injectedMk, "override BIN_DIR := "+outsideDir+"\n", 0o644, time.Now())

	t.Setenv("MAKEFLAGS", " -- BIN_DIR="+outsideDir)
	t.Setenv("GNUMAKEFLAGS", "BIN_DIR="+outsideDir)
	t.Setenv("MAKEFILES", injectedMk)
	t.Setenv("BIN_DIR", outsideDir)
	t.Setenv("CUSTOM_GCL_BIN", filepath.Join(outsideDir, "custom-gcl"))

	f := newMakeFixture(t)
	f.setValidFakeGolangciLint(t)

	out, err := f.runMake(t, f.pathWithFakeBin(), []string{"FAKE_GCL_TAG=isolated"}, "lint")
	if err != nil {
		t.Fatalf("make lint with inherited make env failed: %v\noutput:\n%s", err, out)
	}
	if _, err := os.Lstat(outsideDir); !os.IsNotExist(err) {
		t.Fatalf("inherited make env leaked into %s; err=%v", outsideDir, err)
	}
	if _, err := os.Lstat(f.customGCLPath()); err != nil {
		t.Fatalf("expected fixture bin/custom-gcl to be built: %v", err)
	}
}

func copyRepoFile(t *testing.T, src, dst string, mode os.FileMode, mtime time.Time) {
	t.Helper()
	data, err := os.ReadFile(src)
	if err != nil {
		t.Fatalf("read %s: %v", src, err)
	}
	writeFileAt(t, dst, string(data), mode, mtime)
}

func writeFileAt(t *testing.T, path, content string, mode os.FileMode, mtime time.Time) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", filepath.Dir(path), err)
	}
	if err := os.WriteFile(path, []byte(content), mode); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
	if err := os.Chmod(path, mode); err != nil {
		t.Fatalf("chmod %s: %v", path, err)
	}
	if err := os.Chtimes(path, mtime, mtime); err != nil {
		t.Fatalf("chtimes %s: %v", path, err)
	}
}

func appendLine(t *testing.T, path, suffix string) {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	info, err := os.Stat(path)
	if err != nil {
		t.Fatalf("stat %s: %v", path, err)
	}
	if err := os.WriteFile(path, append(data, []byte(suffix)...), info.Mode().Perm()); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}

func buildMinimalPath(t *testing.T, includeChmod bool, preferredHashTool string) string {
	t.Helper()
	dir := t.TempDir()
	tools := []string{"sh", "bash", "find", "sort", "mkdir", "mktemp", "rm", "mv", "dirname", "basename"}
	if includeChmod {
		tools = append(tools, "chmod", "cat")
	}
	for _, tool := range tools {
		toolPath, err := exec.LookPath(tool)
		if err != nil {
			t.Fatalf("exec.LookPath(%q): %v", tool, err)
		}
		if err := os.Symlink(toolPath, filepath.Join(dir, tool)); err != nil {
			t.Fatalf("symlink %s: %v", tool, err)
		}
	}

	hashCandidates := []string{"sha256sum", "shasum"}
	if preferredHashTool != "" {
		hashCandidates = []string{preferredHashTool}
	}
	linkedHash := false
	for _, hashTool := range hashCandidates {
		toolPath, err := exec.LookPath(hashTool)
		if err != nil {
			continue
		}
		if err := os.Symlink(toolPath, filepath.Join(dir, hashTool)); err != nil {
			t.Fatalf("symlink %s: %v", hashTool, err)
		}
		linkedHash = true
		break
	}
	if !linkedHash {
		t.Fatalf("none of %v found in PATH", hashCandidates)
	}
	return dir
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
