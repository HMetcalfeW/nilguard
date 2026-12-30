# Changelog

All notable changes to `nilguard` are documented in this file.

## [v0.2.0] - 2026-12-30

### Highlights

- **Flow-sensitive control-flow analysis (`golang.org/x/tools/go/cfg`):** Replaced v0.1.0's whole-function scan with path-aware nil-check tracking across branches, loops, early returns, panics, `errors.As`, Go 1.26 `errors.AsType`, comma-ok assertions, and `testify/require` guards.
- **Default mode vs. `-strict`:** Default mode checks exported pointer and map parameters (plus depth-1 pointer fields and container elements on those parameters) outside `internal/` and `package main`, plus any pointer whose own function shows it can be `nil` (explicit `nil`, `var p *T`, map lookups, unchecked `(T, error)` calls, or incomplete checks). Pass `-strict` to flag unguarded dereferences and map writes across unexported parameters, method receivers, struct fields, container elements, call returns, and comma-ok/type-switch values (`-trusted-types` still apply unless local code shows a value can be `nil`; pointer-constrained type parameters are skipped).
- **Compound paths, aliases, map writes, containers, and closures:** Tracks multi-hop paths up to depth 3 (counting pointer/map fields and index steps; value-struct fields add 0), variable aliases, nil-map writes (`NG003`), slice/map literals, `slices.Sorted(maps.Keys(m))` loops, closures, and `defer` statements.
- **4-part diagnostics (`NG001`–`NG004`):** Each diagnostic names the target, where it came from, why it is not covered (including check-after-use and invalidated-check line numbers for `NG004`), and what to change. Messages start with `possibly unguarded` when aliasing or closure side effects leave a nil path uncertain.
- **Same-package summaries:** Recognizes same-package pointer-receiver methods that guard `if r == nil` internally, same-package functions that always return non-nil pointers, and 25 standard library non-nil constructors/getters (`slog.Default`, `bytes.NewBuffer`, `http.NewServeMux`, and others).
- **`golangci-lint` v2 module plugin:** Added `github.com/HMetcalfeW/nilguard/golangci` with native `//nolint` and `nolintlint` compatibility and removed the legacy `plugin/` package.
- **Public Go API:** Added root package `github.com/HMetcalfeW/nilguard` (`Analyzer`, `Config`, `DefaultConfig`, `NewAnalyzer`, and `Category*` constants) plus `-trusted-types` configuration with built-in `*net/http.Request` (including its `.URL` field) and `*testing.{T,B,F,M,PB}` defaults.
- **Security, CI, and corpus testing:** Enabled Dependabot for Go modules and GitHub Actions, added `govulncheck` and dependency review workflows, upgraded `golang.org/x/tools` to `v0.54.0` (Go 1.26+ / Go 1.27 support), and added `internal/corpus` (which runs `nilguard` on real Go repositories and deletes existing nil checks to verify `nilguard` catches them).

### Breaking Changes

- **Module path renamed:** Changed from `github.com/HMetcalfe/nilguard` in `v0.1.0` to `github.com/HMetcalfeW/nilguard`. Update imports, `go get -tool`, `go install`, and `.custom-gcl.yml` module references accordingly.
- **Go toolchain floor:** Requires Go 1.26+ (updated from Go 1.25 with `golang.org/x/tools v0.54.0`).
- **Diagnostic set and message format:** Replacing whole-function checking with flow-sensitive analysis and the default policy changes which sites are reported and updates messages to the 4-part format (`NG001`–`NG004`). Pass `-strict` to report unexported parameters, method receivers, struct fields, container elements, call returns, and comma-ok/type-switch values without local nil evidence.
- **Legacy `plugin/` package removed:** Use the `golangci-lint` v2 module plugin at `github.com/HMetcalfeW/nilguard/golangci` instead.

## [v0.1.0]

- Initial release (`github.com/HMetcalfe/nilguard`) with standalone `nilguard` and `nilguard-vet` binaries and whole-function uncategorized checking (any qualifying nil check on the same pointer anywhere in the function satisfied all uses).
