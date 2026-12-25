# `nilguard` `v0.2.0` Policy Specification

Module: `github.com/HMetcalfeW/nilguard`  
Status: Authoritative engineering specification for `v0.2.0`

---

## 1. Core Policy

> **Exported functions must check the pointers callers hand them. Every function must check pointers its own code says can be nil.**

`nilguard` is a fast, local, deterministic **defensive policy linter** for Go. It is intraprocedural by design and is **not** a whole-program bug finder or a "lighter NilAway." Every diagnostic is explainable from the enclosing function and package alone.

### How `nilguard` Differs from Existing Go Analyzers

| Tool | Model | What It Catches | Where It Stays Silent |
|---|---|---|---|
| `go vet` / `nilness` | Local dataflow bug finder | Definite or tautological/contradictory nil dereferences where nilness is already proven. | Never-checked pointer parameters or unchecked paths with no explicit nil assignment. |
| `staticcheck` (`SA5011`) | Local inconsistency check | Dereferencing a pointer that is nil-checked elsewhere in the same function. | Complete absence of any nil check on a pointer parameter or nullable value. |
| Uber `NilAway` | Interprocedural whole-program inference | Cross-package nilability flows via constraint solving. | Higher analysis cost; diagnostics can require cross-package traces to understand. |
| **`nilguard`** | **Local defensive policy linter** | **Unchecked exported boundary pointers (+1 field hop) and local nil-evidence in any function.** | Intentionally defers cross-package proof; relies on explicit local checks or documented contracts. |

---

## 2. False-Positive Definition & Suppressions

A policy linter cannot measure quality until "false positive" is defined rigorously.

### False Positive vs. Policy Finding

- **False Positive (Factually Wrong Finding):** A diagnostic claiming a pointer, path, or map use is unguarded when any of the following holds:
  1. A dominating nil guard or trusted non-nil origin defined in this specification covers the flagged path.
  2. The flagged Go expression cannot panic on `nil` (for example, `len(p)` or `for i := range p` on `*[N]T`, `unsafe.Sizeof(*p)`, or map reads/`delete`/`clear`).
  3. The finding violates an explicit policy exclusion (generated file, configured `trusted-types`, or a default-trusted origin in default mode).
- **Intentional Policy Finding (Not a False Positive):** An exported function dereferences an unchecked pointer parameter (or any function dereferences a pointer with local nil evidence), and the author believes callers "never pass `nil` in practice." Under `nilguard`'s contract, an unchecked assumption at a boundary is an unstated contract, not a factual error.

### Stating a Non-Nil Caller Contract

When a function legitimately requires callers never to pass `nil` and a runtime check is undesirable, state the invariant with a suppression directive and reason:

```go
// Inline end-of-line:
_ = u.ID //nolint:nilguard // caller validates non-nil user at HTTP middleware boundary

// Standalone immediately-preceding line (line - 1):
//nolint:nilguard // caller validates non-nil user at HTTP middleware boundary
_ = u.ID
```

- **Official mechanism (`v0.2.0`):** `//nolint:nilguard` (exact linter token; comma-separated lists such as `//nolint:errcheck,nilguard` are accepted; bare `//nolint` and prose comments merely mentioning the words `nolint` and `nilguard` do **not** suppress). Always include an explanatory reason (`//nolint:nilguard // <reason>`).
- **Supported placements (standalone mode):**
  1. Inline end-of-line comment on the flagged statement.
  2. Standalone comment on the immediately preceding line (`line - 1`).
  3. Function-level doc/header comment on the enclosing `FuncDecl` or `FuncLit`.
- **Unsupported placement:** File-level `//nolint` directives are explicitly **not** supported in `v0.2.0`.
- **Metric:** Suppressions per KLOC are tracked on the release corpus. High suppression density signals a policy defect, not an acceptable steady state.
- **`golangci-lint` interoperability (`nolintlint`):** When invoked via the `golangci-lint` v2 Module Plugin, `nilguard` disables its internal `//nolint` filtering so `golangci-lint` owns directive processing and `nolintlint` never falsely flags `//nolint:nilguard` directives as unused.

---

## 3. Modes & Policy Matrix: Default vs. `-strict` vs. `trusted-types`

`v0.2.0` replaces multi-profile complexity with one crisp default policy, a `-strict` flag, a `trusted-types` allowlist, and the existing `-exclude-tests` flag.

> **Compatibility note:** `v0.2.0` replaces the coarse `v0.1` whole-function check with flow-sensitive analysis and boundary/evidence defaults; diagnostic sets change accordingly.

### Pointer Origin & Pattern Matrix

| Origin / Pattern | Default Mode | `-strict` Mode | Notes |
|---|---|---|---|
| **Exported function pointer parameters** (`func F(p *T)`) | **Report** | **Report** | Core boundary rule. |
| **1 field hop from exported parameter** (`req.User.Name`) | **Report** | **Report** | `req` is an exported param; intermediate pointer `req.User` must be guarded before `.Name`. |
| **Deeper field/index paths** (2–3 hops, e.g., `a.B.C.D`) | Report on local nil-evidence | **Report** | Subject to depth cap of 3 (Section 4). |
| **Unexported function pointer parameters** (`func f(p *T)`) | Trust (unless local nil-evidence) | **Report** | Applies to package-internal helpers and `package main` functions. |
| **Local nil-evidence (any function, incl. `package main`):** `var p *T`, `p := (*T)(nil)`, `p = nil`, `v, _ := x.(*T)`, deref before `err != nil`, direct `m[k].X`, nil-map writes, non-dominating/incomplete guards | **Report** | **Report** | Applies uniformly in exported, unexported, method, closure, and `main` functions. |
| **Nil-map writes (`NG003`):** `m[k] = v`, `m[k] += v`, `m[k]++` | **Report** on local nil-evidence maps (`var m map[K]V`, `m = nil`, omitted map field on a local struct literal `S{}`) and exported map params + 1 field hop (`req.Headers[k] = v`); **Trust** receiver map fields (`s.cache[k] = v`), unexported map params, and single-result map returns | **Report** (all unguarded/uninitialized maps, incl. `s.cache[k] = v`, unexported map params, and single-result map returns) | Always trusted in both modes after `make(map[K]V)`, map literals (`map[K]V{...}`), initialized package-level maps with no nil reassignment, or dominating `m != nil` / `if m == nil { m = make(...) }`. |
| **Pointer receivers & fields inside method bodies** (`func (s *S) M() { _ = s.db.Ping() }`) | Trust | **Report** | Default enforces receiver safety at call sites rather than inside method bodies; `-strict` checks receivers and their fields inside method bodies too. |
| **Method calls at call sites** (`srv.Handle()`) | **Report** if base is tracked/untrusted under active mode | **Report** if base is tracked/untrusted under active mode | E.g., `s.db.Ping()` on a receiver field is trusted in default mode and reported in `-strict`; `req.User.Save()` and local nil-evidence bases are reported in both. Optional `summary` workstream skips in-package pointer-receiver methods that guard their own receiver. |
| **`(T, error)` return after `err == nil` check** | **Trust** | **Trust** | Trusted by policy in **all** modes. `(nil, nil)` is a callee bug covered by `nilnil`; flagging it breaks every `os.Open` call. Using `T` *before* checking `err` (or discarding `err`) is always reported as local nil-evidence. |
| **Local non-nil origins:** `&T{}`, safe `&v`, `new(T)`, `make(map[K]V)`, map literals (`map[K]V{...}`) | **Trust** | **Trust** | Trusted until reassigned a nullable or unknown value. Note: `&p.Field` is a dereference of `p`, not a safe `&v`. |
| **Initialized package variables** (`var defaultCfg = &Config{}`) with no nil/unknown reassignment in package | **Trust** | **Trust** | Reassignment to `nil` or an unchecked value anywhere in the package removes trust. |
| **`errors.As(err, &target)` / Go 1.26 `errors.AsType[E](err)`** (on `true` branch) | **Trust** | **Trust** | Trusted **by policy** on the `true` branch in all modes (not a mathematical non-nil proof, since a wrapped typed-nil error returns `true` with a `nil` target/value). `errors.As` returns `bool` (handled in `cond()`); `errors.AsType` returns `(E, bool)` (handled via 2-value `ok`-link resolution). |
| **Comma-ok map lookup** (`v, ok := m[k]`, on `ok == true` branch) | **Trust** | **Report** | `ok` proves key existence, not that a stored `*T` value is non-nil. Direct `m[k].X` without `ok` is reported in all modes. |
| **Guarded type assertion** (`v, ok := x.(*T)` when `ok` checked) & **single-type switch** (`case *T:`) | **Trust** | **Report** | In `-strict`, flags typed-nil interfaces (`var p *T; var x any = p`). Unguarded `v, _ := x.(*T)` is reported in all modes. |
| **Range elements** (`for _, v := range ptrSlice`) | **Trust** | **Report** | Element pointers may be nil in sparse slices; trusted by default to reduce noise. |
| **Single-result function/method calls** (`p := getUser()`) | **Trust** (unless optional `summary` marks in-package callee nullable) | **Report** | Exempt in both modes if the callee is in the built-in non-nil constructor table below. |
| **Safe local-var closure inheritance** | **Trust** (inherited) | **Trust** (inherited) | Always active (no config knob). Only for local vars with no reachable post-creation write, no writes inside closures, and no address taken. Never inherits field paths. |
| **Generated files** (`^// Code generated .* DO NOT EDIT\.$`) | **Skip** | **Skip** | Standard Go generated-file header check. |
| **`trusted-types`** (default + user-configured) | **Trust** | **Trust** | Explicit pointer-type allowlist (see below). |
| **Non-nil constructor table** (`aws.String` et al., `ptr.To`) | **Trust** | **Trust** | Small fixed table (see below). |

### Default `trusted-types` & Customization

`trusted-types` accepts fully qualified Go pointer type names (e.g., `*net/http.Request`). Types on this list are treated as non-nil when received as parameters or values in both default and `-strict` modes.

- **Built-in defaults:**
  - `*net/http.Request` (including its `r.URL` field)
  - `*testing.T`, `*testing.B`, `*testing.F`
- Users may extend or override `trusted-types` via CLI flag or `.golangci.yml` plugin settings.

### Built-In Non-Nil Constructor Table

These well-known value-to-pointer helpers always allocate and return a non-nil pointer, so their return values are trusted in all modes:

| Package | Functions |
|---|---|
| `github.com/aws/aws-sdk-go-v2/aws` (and `github.com/aws/aws-sdk-go/aws`) | `String`, `Int32`, `Int64`, `Bool`, `Float32`, `Float64`, `Time` |
| `k8s.io/utils/ptr` | `To` |

> **Explicitly NOT in this table:** Protobuf accessors (`msg.GetSub().Field`) and `DeepCopy()` methods. Even when `GetSub()` is nil-safe on its receiver, its return value can be `nil`, causing `.Field` to panic; there are no Protobuf presets, so `-strict` flags `msg.GetSub().Field` (while default mode trusts single-result calls). Passing a pointer to a helper like `aws.ToString(p)` is already ignored because passing an argument is not a dereference.

### In-Package Summaries (Optional `summary` Workstream)

Two lightweight, same-package summaries are scoped to the optional `summary` workstream (no cross-package `analysis.Fact`s):

1. **In-package "may return `nil`" summary:** If an in-package single-result function has positive nil-return evidence — either a reachable `return nil` (or zero-value pointer return) or a `defer` that invokes `recover()` (since a recovered panic returns zero values even when result parameters are unnamed) — callers treat its result as local nil-evidence even in default mode. Ordinary `defer` statements without `recover()` (e.g., `defer mu.Unlock()`, `defer f.Close()`) do **not** trigger default-mode flagging; unrecognized-`defer` disqualification applies strictly to any future must-non-nil return exemption.
2. **In-package self-guarding pointer-receiver method exemption:** If an in-package pointer-receiver method guards its own receiver before use (e.g., `if s == nil { return ... }`), call sites invoking that method are exempt from receiver nil checks.

### `package main` Behavior

Because `package main` typically contains unexported entrypoints (`main`, internal helpers), default mode enforces all **local nil-evidence** rules there (`var p *T`, deref before `err != nil`, `m[k].X`, nil-map writes, `v, _ := x.(*T)`, incomplete guards). Enable `-strict` to also require guards on unexported helper parameters in `package main`.

### Explicit Non-Goals for `v0.2.0`

Deferred unless explicitly requested by users: custom `go/packages` CLI driver, `--new-from-rev`, baseline files, SARIF output, GitHub `action.yml`, cross-package `analysis.Fact`s, `SuggestedFixes`, Protobuf/AWS/K8s SDK presets, `-check-funcs`, `-check-interfaces`, multi-profile matrices, Go 1.23 downgrade, and file-scoped `//nolint`.

---

## 4. Dereference, Path & Guard Semantics

### Control-Flow Engine

- **CFG construction:** Calls `golang.org/x/tools/go/cfg.New(body, mayReturn)` directly rather than depending on `ctrlflow.Analyzer` (avoiding dependency fact-loading overhead and cleanly supplying `nilguard`'s terminator table).
- **Unified condition evaluator:** One recursive `cond(expr, in) -> (whenTrue, whenFalse)` handles `&&`, `||`, `!`, parenthesized expressions, `*types.Nil` comparisons, `errors.As(err, &target)`, `assert.NotNil*` / `assert.NoError*` in conditional guards, and short-circuit expression contexts (e.g., `return p != nil && p.X`). Two-value `ok`-returning forms such as Go 1.26 `errors.AsType[E](err) (E, bool)` are handled via branch edge `ok`-link resolution below rather than inside `cond()`.
- **Statement evaluation order:** Uses in a statement are checked **before** applying assignment kills (so `p = p.Next` validates `p` before killing `p`'s non-nil fact).
- **Range loops:** Loop variables are killed on **entry to the range body** rather than before the loop head, preventing non-nil facts from iteration `N` leaking across the back edge into iteration `N+1`.
- **Switch and select normalization:** Explicitly binds `switch p { case nil: }` tag comparisons and `select` channel-receive LHS variables (which `go/cfg` emits as bare nodes).
- **Performance:** Tracked paths are interned to integer IDs and propagated with bitsets; functions with zero tracked uses are skipped before CFG construction.

### Panicking vs. Non-Panicking Operations

| Category | Operations | `nilguard` Action |
|---|---|---|
| **Panicking dereferences** | `*p`, `(*p)`, `p.Field`, promoted field/method access through an embedded `*T` (including on a non-pointer struct, identified by walking `Selection.Index()` alongside `Selection.Indirect()` since `Indirect()` alone is also true for direct `p.Field` and `p.PtrMethod()`), `&p.Field`, `p[i]` and `p[i:j]` on `*[N]T`, `for i, v := range p` on `*[N]T` iff `RangeStmt.Value != nil`, `Value` is not blank `_`, and `N > 0` | **Check** (`NG001` / `NG002`) |
| **Method calls** | `p.Method()` — value-receiver methods panic immediately on nil at the call site; pointer-receiver methods do not panic at call entry, but dereferencing the receiver inside does | **Check at call site** (`NG001` / `NG002`) when base is tracked/untrusted under active mode; optional `summary` skips in-package self-guarding pointer-receiver methods |
| **Nil-map writes** | `m[k] = v`, `m[k] += v`, `m[k]++` on a map tracked/untrusted under active mode (see Section 3 `NG003` row) | **Check** (`NG003`) |
| **Non-panicking pointer ops** | `for i := range p`, `for range p`, `for i, _ := range p`, any `range` on `*[0]T`, `len(p)`, `cap(p)` on `*[N]T`; `unsafe.Sizeof(*p)`, `unsafe.Alignof(*p)`, `unsafe.Offsetof(p.Field)`; `p == nil` / `p != nil`; `fn(p)`; `q = p`; `&p` (address of local var) | **Never flag** |
| **Non-panicking map ops** | `m[k]` read, `v, ok := m[k]`, `len(m)`, `delete(m, k)`, `clear(m)`, `for k, v := range m` | **Never flag** as `NG003` (dereferencing the returned pointer `m[k].X` is still flagged as `NG001`/`NG002`) |

### Compound Paths & Aliasing

- **Tracked path forms:** A root identifier plus up to **3** field selectors or constant/local-variable index steps (depth cap = 3, e.g., `a.B.C.D` or `items[i].User.Addr`). Function-call intermediates (`fn().X`) are not stable paths and do not carry guards across evaluations.
- **Index invalidation:** Mutating an index variable `i` invalidates all tracked paths indexed by `i` (e.g., `items[i].X`).
- **Field-aliasing invalidation:** Assigning `y.f = ...` invalidates every tracked non-nil path referencing the same `*types.Var` struct field `f`.
- **Documented intraprocedural unsoundness:** Arbitrary function calls `foo(x)` do **not** invalidate all field facts on `x` (which would destroy signal on real Go code). This limitation is deliberate and documented.

### Branch Edge Resolution (`ok` / `err` Links)

Linked facts between a pointer and a companion `ok` or `err` variable are resolved on **branch edges prior to CFG merge**. Tracked 2-value link producers are:
- `(T, error)` returns (`err == nil` edge trusted by policy in **all** modes)
- Go 1.26 `errors.AsType[E error](err error) (E, bool)` (`ok == true` edge trusted by policy in **all** modes)
- Comma-ok map lookups `v, ok := m[k]` and type assertions `v, ok := x.(*T)` (`ok == true` edge trusted in **default** mode; flagged in `-strict`)

Example:

```go
p, ok := m[k]
if !ok {
    p = &T{}
}
_ = p.X // valid in default mode: p is non-nil on both incoming edges
```

On the true edge of `if !ok`, `p = &T{}` establishes `p != nil`; on the false edge (`ok == true`), the `ok` link establishes `p != nil` before merging. The identical edge-resolution rule applies to `p, err := open(); if err != nil { p = &T{} }` and `t, ok := errors.AsType[*MyErr](err); if !ok { t = &MyErr{} }` in **all** modes.

### Closures

A function literal inherits non-nil facts from its enclosing scope **only** for captured local variables satisfying all three invariants:
1. No assignment to the variable is reachable after the closure literal is created.
2. No closure writes to the variable.
3. The variable's address (`&v`) is never taken.

Because those conditions guarantee the binding's value cannot change, inheritance holds identically for immediate calls, stored closures, `go func()`, and `defer func()`. Field paths (such as `s.db` or `req.User`) are **never** inherited into closures. There is no configuration flag for closure inheritance.

### Terminators & Test Guards

- **CFG Terminators (`mayReturn == false`):** `go/cfg` consults `mayReturn` only for call expressions appearing directly beneath an `*ast.ExprStmt`. `nilguard` returns `false` for:
  - Builtin `panic(...)`
  - `os.Exit`
  - `runtime.Goexit`
  - `log.Fatal`, `log.Fatalf`, `log.Fatalln`, and `(*log.Logger).Fatal*`
  - `testing.TB` (`*testing.T`, `*testing.B`, `*testing.F`) methods `.Fatal`, `.Fatalf`, `.FailNow`, `.Skip`, `.Skipf`, `.SkipNow`
- **Test assertion guards:**
  - `require.NotNil` / `require.NotNilf`: returns normally when the assertion succeeds, so `mayReturn` **must return `true`** (returning `false` would cause `go/cfg` to mark the remainder of the test unreachable). Instead, `require.NotNil*` is modeled via **post-call fact refinement**, marking the tested expression non-nil for statements following the call.
  - `require.NoError` / `require.NoErrorf`: likewise `mayReturn == true`, modeled via post-call refinement setting `err == nil` and unlocking linked `(T, error)` pointers.
  - `assert.NotNil*` / `assert.NoError*`: does **not** terminate execution when called as a bare statement, so a bare `assert.NotNil(t, p)` does not guard `p`. When used inside a condition (`if !assert.NotNil(t, p) { return }`, `if assert.NotNil(t, p) { _ = p.X }`, or `if !assert.NoError(t, err) { return }`), the unified `cond()` evaluator treats it as a valid guard.

### Generics

- Explicit pointer types over type parameters (`func F[T any](p *T)`) are analyzed identically to non-generic pointers.
- Pointer-constrained type parameters (e.g., `func F[P ~*T](p P)` or union constraints containing pointer types) are explicitly skipped in `v0.2.0` and must never cause analyzer panics.

---

## 5. Rule Categories & Anti-Gaming Diagnostics

Diagnostics are emitted in deterministic sorted order (file, line, column, category) with stable `analysis.Diagnostic.Category` IDs:

| Category | Name | Trigger |
|---|---|---|
| **`NG001`** | Unguarded pointer use | Direct use (`*p`, `p.Field`, `p.Method()`, `&p.Field`, `p[i]`, `for i, v := range p`) of a tracked root pointer with no guard. |
| **`NG002`** | Unguarded field/index path | Dereference of a tracked compound path (up to depth 3, e.g., `req.User.Name`, `items[i].Val`) where an intermediate pointer lacks a dominating guard. |
| **`NG003`** | Unguarded nil-map write | Write (`m[k] = v`, `m[k] += v`, `m[k]++`) to a map with nil evidence or an unguarded nullable map. |
| **`NG004`** | Non-dominating or incomplete nil guard | A nil check exists in the function, but does not cover this use (check occurs after use, guard misses an early exit, only protects one branch, or was invalidated by reassignment/field aliasing). |

### Diagnostic Message Contract

Every diagnostic message MUST concisely state four facts:
1. **Pointer / path / map name** being used.
2. **Origin** (why `nilguard` considers it nullable or boundary-untrusted).
3. **Why existing checks do not cover this use** (absent, post-use, non-dominating branch, invalidated at line N).
4. **Actionable guidance:** explicitly direct the author to *"return an error or validate at the caller"* (or initialize/guard before write for locals/maps).

**Canonical examples:**

- `NG001`: `unguarded use of pointer "req" (exported parameter): no nil check dominates this use; return an error or validate at the caller`
- `NG002`: `unguarded use of path "req.User" (field of exported parameter "req"): "req.User" is not nil-checked before dereference; return an error or validate at the caller`
- `NG003`: `unguarded write to map "m" (zero-initialized local): "m" may be nil on this path; initialize with make or return an error`
- `NG004`: `unguarded use of pointer "p" (exported parameter): nil check at line 14 does not dominate this use (missing early exit); return an error or validate at the caller`

### Anti-Pattern: Do Not Silence `nilguard` with `if p == nil { return nil }`

Both humans and AI coding agents are tempted to satisfy a nil check with the shortest possible edit:

```go
// BAD — turns a loud, debuggable panic into silent data loss
func SaveOrder(o *Order) error {
	if o == nil {
		return nil // BUG: caller assumes the order was saved
	}
	return writeToStore(o.ID)
}
```

Returning `nil` (or a silent zero value) hides invariant violations and corrupts downstream state. Prefer one of these three real fixes:

```go
// GOOD (1): fail loudly with an error at the boundary
func SaveOrder(o *Order) error {
	if o == nil {
		return ErrNilOrder
	}
	return writeToStore(o.ID)
}

// GOOD (2): document an explicit caller contract when nil is impossible by API design
func SaveOrder(o *Order) error {
	return writeToStore(o.ID) //nolint:nilguard // caller constructs non-nil Order
}
```

Or **(3) validate at the caller** before calling an unexported helper (which default mode trusts once the exported boundary has validated inputs).

---

## 6. Fixture Contract (`// want` Matrix)

`internal/analyzer/testdata/src/` uses `analysistest` with `// want "..."` annotations. Because `analysistest`'s `// want` directive matches only `Diagnostic.Message`, assertions on `Diagnostic.Category` (`NG001`–`NG004`) inspect `analysistest.Result.Diagnostics` in Go unit tests. This specification locks the required positive (`ok` — zero diagnostics) and negative (`bad` — exact message and category assertions) coverage without modifying `testdata/` yet; each downstream workstream lands its corresponding fixtures as it implements the behavior.

| Workstream | Positive (`ok` — 0 diagnostics) | Negative (`bad` — `// want` + category expected) |
|---|---|---|
| **`api`** | Generated file (`// Code generated ... DO NOT EDIT.`); valid `//nolint:nilguard // reason` in standalone mode on all 3 placements (inline end-of-line, standalone `line - 1`, `FuncDecl`/`FuncLit` header comment); `-exclude-tests` skipping `_test.go`; pointer **type** syntax (`var pp *SPtr`, `(*SPtr)(nil)` where `type SPtr *S` or `type SPtr = *S` and `SPtr` is a `*types.TypeName` with `IsType() == true`) plus guarded `SPtr` value use. | Unchecked value dereference of named pointer (`var p SPtr; _ = *p` -> `NG001`); bare `//nolint`, prose comment mentioning `nolint`/`nilguard`, and file-level `//nolint:nilguard` failing to suppress; plugin mode (`self-nolint` disabled) still reporting `//nolint:nilguard` lines for `golangci-lint` to filter; deterministic sorted multi-diagnostic ordering. |
| **`flow-1`** | Dominating `if p != nil`, `if p == nil { return }`, compound `if p != nil && q != nil`, `if p == nil \|\| q == nil { return }`, `return p != nil && p.X`; `if !ok { p = &T{} }` edge resolution on `p, ok := m[k]` and `if err != nil { p = &T{} }`; `res, err := f(); if err != nil { return }; _ = res.X`; `errors.As(err, &t)` & Go 1.26 `errors.AsType[E](err)` (build-tagged `//go:build go1.26` or stubbed under `go 1.25` CI); terminators (`panic`, `os.Exit`, `runtime.Goexit`, `log.Fatal*`, `t.Fatal*`/`FailNow`/`Skip*`/`SkipNow`); `require.NotNil*` / `require.NoError*` (verifying subsequent code stays reachable); `if !assert.NotNil(t, p) { return }`; local `&T{}`, `&v`, `new(T)`; generic `*T` guarded + pointer-constrained type param `[P ~*T]` skipped without crash. | Deref before check (`NG004`); `if p == nil { log.Print() }` without exit (`NG004`); check only on one branch before merge (`NG004`); reassignment kill + `p = p.Next` unguarded (`NG001`/`NG004`); range loop back-edge leak (`NG004`); `switch p { case nil: }` fallthrough/unguarded use (`NG004`); `select` receive nil deref (`NG001`); deref before `err != nil` check (`NG001`); bare `assert.NotNil(t, p)` followed by deref (`NG001`); generic `*T` unguarded (`NG001`). |
| **`flow-2`** | Guarded compound paths up to depth 3 (`a.B.C.D`, `items[0].Name`, `items[i].Name`); non-panicking `for i := range p`, `for i, _ := range p`, `range` on `*[0]T`, `len(p)`, `cap(p)` on `*[N]T`, `unsafe.Sizeof(*p)`; safe local-var closure inheritance (immediate, `go`, `defer`); initialized package var with no nil reassignment; map reads, `delete(m, k)`, `clear(m)`, `make(map[K]V)`, map literals. | Unguarded compound path (`NG002`); index-var mutation invalidating `items[i].X` (`NG004`); unstable `fn().X` in `-strict` or after a non-guarding `if fn() != nil` check (`NG002`); field-aliasing write `y.f = nil` invalidating `x.f` (`NG004`); promoted embedded `*T` field deref on pointer and non-pointer structs via `Selection.Index()` + `Indirect()` (`NG001`/`NG002`); `&p.Field`, `p[i]`/`p[i:j]` on `*[N]T`, `for i, v := range p` on `*[N]T` with `N > 0` (`NG001`); closure over mutated/address-taken local or field path (`NG001`/`NG002`); nil-reassigned package var (`NG001`); nil-map write (`m[k] = v`, `m[k]++`) (`NG003`). |
| **`policy`** | Unexported param without local nil-evidence (default); pointer receiver, `s.db`, `s.db.Ping()`, and `s.cache[k] = v` inside method body (default); `(T, error)` after `err == nil` (default **and** `-strict`); `v, ok := m[k]`, `v, ok := x.(*T)` (checked `ok`), single-type `case *T:`, range elements, single-result calls (default); default `trusted-types` (`*http.Request` + `r.URL`, `*testing.T/B/F`) & custom `trusted-types`; `aws.String`/`Int32`/`Int64`/`Bool`/`Float32`/`Float64`/`Time` & `k8s.io/utils/ptr.To`. | Exported param + 1 field hop `req.User.Name` (`NG001`/`NG002`) and exported map param + 1 hop `req.Headers[k] = v` (`NG003`); unexported param in `-strict` (`NG001`); `package main` local nil-evidence (`var p *T`, `m[k].X`, `v, _ := x.(*T)`, deref before `err != nil`, nil-map write on local/omitted-field map); call-site unguarded method call on tracked base (`NG001`); `v, ok := m[k]`, `v, ok := x.(*T)`, single-type `case *T:`, range elements, single-result calls, receiver fields & `s.cache[k] = v` in `-strict` (`NG001`/`NG002`/`NG003`); Protobuf `msg.GetSub().Field` in `-strict` (`NG002`); diagnostic message contract regex checks (target, origin, gap, actionable advice). |
| **`summary` (optional)** | Call site invoking an in-package self-guarding pointer-receiver method (`if s == nil { return }`) skipped in default and `-strict`; call to an in-package single-result function with an ordinary `defer` (e.g., `defer mu.Unlock()`, no `recover()` and no reachable `nil` return) trusted in default mode. | Call to an in-package single-result function with a reachable `return nil` (or zero-value pointer return) flagged in default mode (`NG001`); call to an in-package single-result function with a `defer` invoking `recover()` flagged in default mode (`NG001`). |

---

## 7. Installation Guidance & `v0.2.0` Release Gates

### Recommended Installation Paths

A Go static analyzer compiled with an older Go toolchain cannot analyze modules targeting a newer Go version, so prebuilt binaries (e.g., Homebrew bottles or release tarballs) go stale on every Go toolchain release. Prefer paths that build with the user's own Go toolchain:

1. **`go get -tool` + `go vet -vettool` (primary, cached per module):**
   ```bash
   go get -tool github.com/HMetcalfeW/nilguard/cmd/nilguard-vet@latest
   go vet -vettool="$(go tool -n nilguard-vet)" ./...
   ```
   Or run the standalone `singlechecker` directly via `go tool`:
   ```bash
   go get -tool github.com/HMetcalfeW/nilguard/cmd/nilguard@latest
   go tool nilguard ./...
   ```
2. **`go install` (standalone binary built with active Go toolchain):**
   ```bash
   go install github.com/HMetcalfeW/nilguard/cmd/nilguard@latest
   nilguard ./...
   ```
3. **`golangci-lint` v2 Module Plugin (`golangci/` package):**
   Register `github.com/HMetcalfeW/nilguard/golangci` via `golangci-lint`'s v2 `plugin-module-register` (`LoadModeTypesInfo`) and build with `golangci-lint custom`. This replaces the legacy Linux-only `-buildmode=plugin` (`plugin/main.go`).

### `v0.2.0` Release Gates

All five gates must pass before tagging `v0.2.0`:

1. **Zero factually wrong claims:** `0` false positives (as defined in Section 2) across test fixtures and corpus evaluation.
2. **Zero default-mode findings on `nilguard` itself:** Running `nilguard ./...` in default mode against this repository produces `0` diagnostics.
3. **Zero corpus crashes:** `0` panics, type-checker errors, or analyzer failures across the pinned multi-repository Go corpus.
4. **Automated guard-deletion recall in `-strict`:** Programmatically deleting real `if p == nil { return ... }` guards across the corpus and confirming `-strict` mode reports every deleted guard.
5. **Maintainer acceptance & suppression check:** Hand-labeling 100 default-mode findings sampled from the corpus achieves **>= 70% maintainer acceptance**, while tracking `//nolint:nilguard` suppressions per KLOC to verify the default policy does not induce excessive suppression churn.
