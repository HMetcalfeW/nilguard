<p align="center">
  <img src="docs/nilguard.png" width="128" alt="Go gopher raising one palm to stop traffic and holding a red nil sign" title="The Go gopher was designed by Renée French">
</p>
<h1 align="center">nilguard</h1>

`nilguard` is a Go static analyzer that checks whether pointers are checked for `nil` before they are dereferenced, and whether maps are checked before they are written to.

In default mode, `nilguard` enforces two rules:
1. Exported functions and methods in non-`internal`, non-`main` packages must check pointer and map parameters (plus depth-1 pointer fields and container elements on those parameters) passed in by callers.
2. Any function must check pointers whose own code shows they can be `nil` (for example, `p = nil`, `var p *T`, reading a pointer out of a map `m[k]`, calling `p, err := fn()` without checking `err`, or nil-checking `p` only on one branch or after using it).

Pass `-strict` to flag unguarded pointer dereferences and map writes across unexported parameters, method receivers, struct fields, slice/array elements, and pointer returns from calls (`-trusted-types` still apply unless local code shows a value can be `nil`; pointer-constrained generic type parameters are skipped).

## Why Use nilguard

`go vet` does not enforce a general nil-check policy on pointer parameters or nullable values. Staticcheck (`SA5011`) only flags a dereference when another nil check in the same function contradicts it. `nilguard` analyzes each function's control-flow graph (`golang.org/x/tools/go/cfg`) plus same-package helper summaries, with no cross-package call graph, so every warning is explained by the function and package in front of you.

## Installation and Usage

`nilguard` ships two binaries: `nilguard` (a standalone `singlechecker` CLI) and `nilguard-vet` (a `multichecker` binary for `go vet -vettool`). Because a Go analyzer compiled with an older toolchain cannot read packages targeting a newer Go version, install with your active Go toolchain.

Requires Go 1.26+.

### `go get -tool` + `go vet` (Recommended)

Pin `nilguard-vet` per module with Go's tool directive:

```bash
go get -tool github.com/HMetcalfeW/nilguard/cmd/nilguard-vet@latest
go vet -vettool="$(go tool -n nilguard-vet)" ./...
```

When running through `go vet -vettool`, prefix analyzer flags with `-nilguard.` (for example, `go vet -vettool="$(go tool -n nilguard-vet)" -nilguard.strict ./...`).

Or run the standalone CLI via `go tool`:

```bash
go get -tool github.com/HMetcalfeW/nilguard/cmd/nilguard@latest
go tool nilguard ./...
```

### `go install`

```bash
go install github.com/HMetcalfeW/nilguard/cmd/nilguard@latest
nilguard ./...
nilguard -strict ./...
```

Or via `go vet`:

```bash
go install github.com/HMetcalfeW/nilguard/cmd/nilguard-vet@latest
go vet -vettool="$(command -v nilguard-vet)" ./...
```

### `golangci-lint` v2 Module Plugin

`nilguard` ships a `golangci-lint` v2 module plugin at `github.com/HMetcalfeW/nilguard/golangci`.

1. Create `.custom-gcl.yml`:

```yaml
version: v2.8.0 # match your golangci-lint v2 version
plugins:
  - module: github.com/HMetcalfeW/nilguard
    import: github.com/HMetcalfeW/nilguard/golangci
    version: v0.2.0 # for local builds, replace version with path: /path/to/nilguard
```

2. Build the custom binary:

```bash
golangci-lint custom
```

3. Enable `nilguard` in `.golangci.yml`:

```yaml
version: "2"

linters:
  enable:
    - nilguard
  settings:
    custom:
      nilguard:
        type: module
        description: "Enforces defensive nil-check policy before pointer dereferences"
        original-url: "https://github.com/HMetcalfeW/nilguard"
        settings:
          strict: false
          exclude-tests: false
          # golangci-lint v2 defaults linters.exclusions.generated to "strict";
          # also set linters.exclusions.generated: disable to report on generated files.
          include-generated: false
          trusted-types:
            - "*my/pkg.Context"
```

4. Run the custom binary:

```bash
./custom-gcl run
```

In plugin mode, `nilguard` disables its internal `//nolint:nilguard` filter so `golangci-lint` handles directives directly and `nolintlint` (the linter that flags unused `//nolint` comments) does not report valid `//nolint:nilguard` comments as unused.

### From Source

```bash
git clone https://github.com/HMetcalfeW/nilguard
cd nilguard
make build
```

### Homebrew (macOS and Linux)

Prebuilt binaries can lag behind new Go toolchain releases. Prefer `go get -tool` or `go install` when upgrading Go.

```bash
brew install --cask HMetcalfeW/tap/nilguard
```

The cask installs both `nilguard` and `nilguard-vet` and clears the macOS quarantine attribute automatically on install.

If you installed the older `v0.1.0` formula before `HMetcalfeW/homebrew-tap` migrated it to a cask, remove the formula first:

```bash
brew uninstall --formula HMetcalfeW/tap/nilguard
brew install --cask HMetcalfeW/tap/nilguard
```

### Verifying Release Downloads

Archives for Linux, macOS, and Windows are on the [releases page](https://github.com/HMetcalfeW/nilguard/releases). Releases published after cosign signing was enabled (excluding older unsigned releases such as `v0.1.0` and the initial `v0.2.0` upload prior to republishing) include `checksums.txt.sigstore.json`, signing `checksums.txt` with [cosign](https://github.com/sigstore/cosign) using the GitHub Actions identity of this repository's release workflow. To verify a signed release with cosign 3, place `checksums.txt`, `checksums.txt.sigstore.json`, and your archive in the same directory and run:

```bash
id='^https://github\.com/HMetcalfeW/nilguard/\.github/workflows/release\.yml@refs/(tags/v[^/]+|heads/main)$'
issuer=https://token.actions.githubusercontent.com

cosign verify-blob --certificate-identity-regexp "$id" --certificate-oidc-issuer "$issuer" \
  --bundle checksums.txt.sigstore.json checksums.txt &&
  shasum -a 256 --ignore-missing -c checksums.txt
```

On a Linux system without `shasum`, use `sha256sum --ignore-missing -c checksums.txt` as the last command.

The macOS binaries have no Apple signature. If you downloaded an archive manually and macOS blocks them, clear quarantine after verifying the download:

```bash
xattr -d com.apple.quarantine nilguard nilguard-vet
```

## What nilguard Checks

`nilguard` builds a control-flow graph for each function and verifies that every execution path reaching a dereference or map write passes through a nil check (or a non-nil assignment) first.

### Diagnostic Categories

| Category | Meaning | Example |
|---|---|---|
| `NG001` | Unguarded direct pointer dereference, field selection, or pointer-receiver method call | `*p`, `p.Field`, `p.Method()` |
| `NG002` | Unguarded multi-hop pointer path up to depth 3 (counting pointer/map fields and index steps; value-struct fields add 0) | `cfg.TLS.Cert`, `items[0].Name`, `m[k].ID` |
| `NG003` | Write to a potentially nil map (satisfy with `make`, a map literal `map[K]V{}`, `if m == nil { return }`, or `if m == nil { m = make(...) }`) | `m[k] = v` |
| `NG004` | Existing nil check does not cover this use (wrong branch, check placed after use, or invalidated by a later write) | `if p == nil { log.Print() }; _ = p.X` |

Each diagnostic names four things: the target expression, where it came from, why it is not covered, and what to change. When aliasing or closure side effects make a nil path uncertain, the message starts with `possibly unguarded` (same exit code and suppression rules).

Examples (both fire in default mode — the first on an exported parameter, the second because checking `l.read == nil` at line 353 shows local nil evidence):

```text
api/handler.go:42:9: unguarded use of pointer "req" (exported parameter): no nil check dominates this use; return an error or validate at the caller
hub/connection.go:349:20: unguarded use of path "l.read" (struct field): nil check at line 353 occurs after this use; move the nil check before the dereference
```

### Patterns nilguard Understands

- **Branch guards:** `if p != nil`, `if p == nil { return }` (or `panic`, `break`, `continue`, `goto`), compound `&&`/`||`, negated booleans, `switch`, and `select`.
- **Error and comma-ok guards:** Returning on `err != nil` treats the paired pointer return (`p, err := fn()`) as non-nil by policy. `errors.As`, Go 1.26 `errors.AsType`, and `testify/require` assertions (`require.NotNil`, `require.NoError`) guard their targets in both modes. Comma-ok map lookups (`if v, ok := m[k]; ok`), comma-ok type assertions (`if v, ok := x.(*T); ok`), and type switches (`case *T:`) trust the extracted value in default mode, while `-strict` still checks whether a stored or asserted pointer can be `nil`.
- **Aliases, paths, and containers:** Tracks variable copies (`q := p`), field and index paths up to depth 3 (counting pointer/map fields and index steps; value-struct fields add 0), slice and map literals whose elements are initialized non-nil (`[]*T{{}}`, `map[K]*T{...}`), and `for _, k := range slices.Sorted(maps.Keys(m))` loops (recognizing `m` as non-nil in both modes and trusting `m[k]` in default mode).
- **Closures and `defer`:** Tracks inline `func() { ... }()` calls, closure captures, and mutations to captured variables.
- **Same-package summaries:** Within the same package, recognizes pointer-receiver methods that guard `if r == nil` internally (so callers do not need a duplicate check before `r.Method()`), functions whose every return statement produces a non-nil pointer, and 25 standard library non-nil constructors/getters (such as `slog.Default`, `bytes.NewBuffer`, and `http.NewServeMux`).

Direct dereferences deeper than depth 3 are skipped rather than falsely flagged. `nilguard` only checks pointer dereferences and map writes (not nil slices, `func` values, interface calls, or pointer-constrained generic type parameters). See [docs/policy.md](docs/policy.md) for the complete `v0.2.0` specification and limitations.

## Configuration and Suppression

CLI flags (prefix with `-nilguard.` under `go vet -vettool`) and matching `.golangci.yml` plugin `settings` keys:

| Flag / Setting | Default | Description |
|---|---|---|
| `-strict` / `strict` | `false` | Report unguarded dereferences and map writes across unexported parameters, method receivers, struct fields, container elements, call returns, and comma-ok/type-switch values (`-trusted-types` still apply unless local code shows a value can be `nil`). |
| `-trusted-types` / `trusted-types` | `""` / `[]` | Comma-separated CLI list (or YAML list) of `*pkg/path.Type` entries appended to the built-in defaults; trusted without nil checks unless local code shows they can be nil. Only individual `*pkg/path.Type` entries are accepted; built-in defaults are `*net/http.Request` (plus its `.URL` field), `*testing.T`, `*testing.B`, `*testing.F`, `*testing.M`, and `*testing.PB`. |
| `-exclude-tests` / `exclude-tests` | `false` | Skip `*_test.go` files. |
| `-include-generated` / `include-generated` | `false` | Analyze generated files (`// Code generated ... DO NOT EDIT.`). When setting `include-generated: true` in `golangci-lint` v2 plugin mode, also set `linters.exclusions.generated: disable`. |
| `-disable-nolint` | `false` | Disable built-in `//nolint:nilguard` filtering (forced `true` in `golangci-lint` plugin mode). |

Because `nilguard` uses `golang.org/x/tools/go/analysis/singlechecker`, standard `go/analysis` flags such as `-json` and `-c=2` (lines of source context) work out of the box. When diagnostics are reported, `nilguard` exits with status `3` in default text mode (`0` with `-json`), and `go vet -vettool` exits with status `1`.

### Suppressing an Intentional Non-Nil Contract

Use `//nolint:nilguard` with a short reason when a caller guarantees a non-nil pointer:

```go
_ = u.ID //nolint:nilguard // caller validates non-nil user at HTTP middleware boundary
```

- **Standalone CLI and `go vet`:** Accepts `//nolint:nilguard` (including comma lists like `//nolint:errcheck,nilguard`) on the dereference line, the standalone line immediately above it, or the enclosing function header. Bare `//nolint` and file-level directives do not suppress.
- **`golangci-lint` plugin mode:** `golangci-lint` owns `//nolint` filtering. Enable `nolintlint` with `require-specific: true` to reject bare `//nolint`.

### Using nilguard as a Go Library

Import `github.com/HMetcalfeW/nilguard` to embed the analyzer in custom `go/analysis` drivers. Exported symbols are `Analyzer`, `Config` (`ExcludeTests`, `IncludeGenerated`, `Strict`, `DisableNoLint`, `TrustedTypes`, and `Validate() error`), `DefaultConfig()`, `NewAnalyzer(cfg)`, `DocURL`, and the `CategoryUnguardedPointer` (`NG001`), `CategoryUnguardedPath` (`NG002`), `CategoryNilMapWrite` (`NG003`), and `CategoryIncompleteGuard` (`NG004`) constants:

```go
a, err := nilguard.NewAnalyzer(nilguard.Config{
    Strict:       true,
    ExcludeTests: true,
    TrustedTypes: []string{"*my/pkg.Context"},
})
```

## Development

Requires Go 1.26+ and `golangci-lint` v2.

```bash
make test       # run tests with -race (-timeout 25m)
make lint       # run golangci-lint v2
make build      # build ./bin/nilguard and ./bin/nilguard-vet
make clean      # remove ./bin
```

## Releasing

Pushing a signed version tag runs `.github/workflows/release.yml`, which verifies that the tag is the newest `v*` tag and its commit passed CI on `main`, builds and signs the release with GoReleaser and cosign, and updates `HMetcalfeW/homebrew-tap` using the repository's GitHub App (`HOMEBREW_APP_CLIENT_ID` and `HOMEBREW_APP_PRIVATE_KEY`). Prerelease tags (such as `v0.3.0-rc.1`) skip the Homebrew tap update.

```bash
git tag -s v0.2.0 -m "Release v0.2.0"
git push origin v0.2.0
```

If a release run fails after creating a draft or incomplete release, or if a pending publish job is displaced in GitHub Actions' `release-publish` concurrency queue when overlapping tags run, delete any incomplete GitHub release (keep the tag) and re-run the workflow from `main`:

```bash
gh workflow run release.yml -f tag=v0.2.0
```

## License

Apache 2.0. See [LICENSE](LICENSE).
