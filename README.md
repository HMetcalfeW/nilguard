<p align="center">
  <img src="docs/nilguard.png" width="128" alt="Go gopher raising one palm to stop traffic and holding a red nil sign" title="The Go gopher was designed by Renée French">
</p>
<h1 align="center">nilguard</h1>

`nilguard` is a Go static analyzer that enforces a defensive coding policy:
**pointers used in a function must be nil-checked in that function**.

## Why This Exists

`go vet` and Staticcheck catch *definite* or *inconsistent* nil dereferences. They do **not**
enforce missing nil checks as a defensive policy. `nilguard` fills that gap.

## Installation & Usage

A Go static analyzer compiled with an older Go toolchain cannot analyze modules targeting a newer Go
version, so prebuilt binaries go stale across Go toolchain releases. Prefer installation paths that
compile with your active Go toolchain.

### `go get -tool` + `go vet` (Recommended)

Pin and cache `nilguard` per module with Go's tool directive:

```bash
go get -tool github.com/HMetcalfeW/nilguard/cmd/nilguard-vet@latest
go vet -vettool="$(go tool -n nilguard-vet)" ./...
```

Or run the standalone `singlechecker` CLI via `go tool`:

```bash
go get -tool github.com/HMetcalfeW/nilguard/cmd/nilguard@latest
go tool nilguard ./...
```

### `go install`

Install standalone binaries compiled with your active Go toolchain:

```bash
go install github.com/HMetcalfeW/nilguard/cmd/nilguard@latest
nilguard ./...
```

Or run via `go vet`:

```bash
go install github.com/HMetcalfeW/nilguard/cmd/nilguard-vet@latest
go vet -vettool="$(command -v nilguard-vet)" ./...
```

### `golangci-lint` v2 Module Plugin

`nilguard` ships a cross-platform `golangci-lint` v2 Module Plugin (`github.com/HMetcalfeW/nilguard/golangci`).

1. Add `.custom-gcl.yml` to build a custom `golangci-lint` binary:

```yaml
version: v2.8.0 # match your golangci-lint v2 version
plugins:
  - module: github.com/HMetcalfeW/nilguard
    import: github.com/HMetcalfeW/nilguard/golangci
    version: v0.2.0 # target release tag; for local pre-release builds, replace with path: /path/to/nilguard (mutually exclusive with version)
```

2. Build the custom binary:

```bash
golangci-lint custom
```

3. Enable and configure `nilguard` in `.golangci.yml`:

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
          exclude-tests: false
          # golangci-lint v2 defaults linters.exclusions.generated to "strict";
          # also set linters.exclusions.generated: disable to report on generated files.
          include-generated: false
```

4. Run the custom binary:

```bash
./custom-gcl run
```

In module plugin mode, `nilguard` disables its internal `//nolint:nilguard` filter so
`golangci-lint` handles suppression directives natively. `golangci-lint` honors bare `//nolint`
and file-level directives by default (enable `nolintlint` with `require-specific: true` to police
bare directives), and `nolintlint` does not falsely report valid `nilguard` directives as unused.

### From Source

```bash
git clone https://github.com/HMetcalfeW/nilguard
cd nilguard
make build
```

### Homebrew (macOS/Linux)

> Prebuilt binaries can lag behind new Go toolchain releases; prefer `go get -tool` or `go install`
> when upgrading Go.

```bash
brew tap hmetcalfew/tap
brew install nilguard
```

## What It Detects

`nilguard` currently performs whole-function checking and flags pointer **uses** that lack a
nil-check anywhere in the same function (diagnostic category `NG001`):

| Use Pattern | Example |
|---|---|
| Star dereference | `*p` |
| Selector on pointer | `p.Field` |
| Method call on pointer | `p.Method()` |

### Qualifying Nil-Checks

- `if p != nil { ... }`
- `if p == nil { return }` (or `panic`, `break`, `continue`, `goto`)
- Compound conditions: `if p != nil && q != nil { ... }`
- Guard-then-exit: `if p == nil || q == nil { return }`
- Two-value type assertion: `v, ok := x.(*T)` (marks `v` as checked)
- Type switch: `switch v := x.(type) { case *T: }` (marks `v` as checked per case)

Generated files matching Go's standard `// Code generated ... DO NOT EDIT.` header are skipped by
default.

## Configuration & Suppression

CLI flags (and equivalent `.golangci.yml` plugin `settings` keys):

| Flag / Setting | Default | Description |
|---|---|---|
| `-exclude-tests` / `exclude-tests` | `false` | Exclude `_test.go` files from analysis |
| `-include-generated` / `include-generated` | `false` | Analyze generated files (`// Code generated ... DO NOT EDIT.`). In `golangci-lint` v2 plugin mode, also set `linters.exclusions.generated: disable` (defaults to `strict`) so generated-file diagnostics are not filtered out |
| `-disable-nolint` | `false` | Disable built-in `//nolint:nilguard` filtering (forced `true` in `golangci-lint` plugin) |
| `-strict` / `strict` | `false` | Reserved for upcoming `v0.2.0` flow-sensitive and strict policy rules |
| `-trusted-types` / `trusted-types` | `""` / `[]` | Accepted and validated (`*pkg/path.Type` entries); reserved for upcoming `v0.2.0` policy rules |

Suppress an intentional non-nil caller contract with a `//nolint:nilguard` directive:

```go
_ = p.X //nolint:nilguard // caller guarantees non-nil pointer
```

Suppression rules depend on how `nilguard` is run:

- **Standalone CLI / `go vet` mode:** `nilguard` applies its built-in strict filter and requires an
  exact `//nolint:nilguard` directive on the dereference line (inline end-of-line), the standalone
  immediately preceding line (`line - 1`), or the enclosing function (`FuncDecl` / `FuncLit`)
  header. Bare `//nolint`, prose comments, and file-level directives do not suppress.
- **`golangci-lint` plugin mode:** `nilguard`'s internal filter is disabled (`disable-nolint` is
  forced `true`), so `golangci-lint`'s own `//nolint` rules apply. `golangci-lint` honors bare
  `//nolint` and file-level directives by default (enable `nolintlint` with
  `require-specific: true` to police bare directives), and `nolintlint` does not falsely report
  valid `nilguard` directives as unused.

## Known Limitations

- **No flow-sensitive dominance yet** — a qualifying nil-check anywhere in the function currently satisfies all uses; flow-sensitive dominance and `NG002`–`NG004` diagnostics are planned for `v0.2.0`
- **No alias tracking** — `q := p; q.Method()` is not traced back to `p`
- **No cross-function analysis** — constructors and factory functions are not treated specially
- **Nested function literals** — analyzed independently; a check in the outer function does not satisfy uses in a closure
- **No `errors.As` tracking yet** — `errors.As(err, &target)` is not yet recognized as a nil guard for `target`

## Development

Requires Go 1.25+.

```bash
make test       # run tests with -race
make lint       # run golangci-lint v2 (includes staticcheck)
make build      # build CLI + vettool
make clean      # remove bin/
```

## Releasing

Pushing a version tag triggers the GitHub Actions release pipeline:

```bash
git tag v0.2.0
git push origin v0.2.0
```

## License

Apache 2.0. See [LICENSE](LICENSE) for details.
