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
| `nilness` (`x/tools` / `gopls` / `golangci-lint`) | Local dataflow bug finder | Definite or tautological/contradictory nil dereferences where nilness is already proven. (Note: default `go vet` / `cmd/vet` does **not** include `nilness` — only `nilfunc`.) | Never-checked pointer parameters or unchecked paths with no explicit nil assignment. |
| `staticcheck` (`SA5011`) | Local inconsistency check | Dereferencing a pointer that is nil-checked elsewhere in the same function. | Complete absence of any nil check on a pointer parameter or nullable value. |
| Uber `NilAway` | Interprocedural whole-program inference | Cross-package nilability flows via constraint solving. | Higher analysis cost; diagnostics can require cross-package traces to understand. |
| **`nilguard`** | **Local defensive policy linter** | **Unchecked exported boundary pointers (depth 0 and depth 1 field/index hops) and local nil-evidence in any function.** | Intentionally defers cross-package proof; relies on explicit local checks or documented contracts. |

---

## 2. False-Positive Definition & Suppressions

A policy linter cannot measure quality until "false positive" is defined rigorously.

### False Positive vs. Policy Finding

- **False Positive (Factually Wrong Finding):** A diagnostic claiming a pointer, path, or map use is unguarded when any of the following holds:
  1. A dominating nil guard or trusted non-nil origin defined in this specification covers the flagged path.
  2. The flagged Go expression is a non-panicking operation excluded by Section 4 (for example, Go-spec unevaluated array operands such as `len(p)`, `len(*p)`, `len(p.Arr)`, `cap(p.Arr)`, or `for i := range p.Arr`, `unsafe.Sizeof(*p)`, or map reads/`delete`/`clear`) — distinct from intentional call-site pointer-receiver method enforcement below.
  3. The finding violates an explicit policy exclusion: a generated file (when `-include-generated` is `false`), a default-trusted origin in default mode, or a configured `trusted-types` entry **when no local nil-evidence applies** (**local nil-evidence always overrides `trusted-types`**; see Section 3).
- **Intentional Policy Finding (Not a False Positive):** Either of the following under `nilguard`'s contract:
  1. An exported function dereferences an unchecked pointer parameter (or any function dereferences a pointer with local nil-evidence), even if the author believes callers "never pass `nil` in practice." An unchecked assumption at a boundary is an unstated contract, not a factual error.
  2. Code calls a **pointer-receiver method** on an unguarded tracked pointer (`p.Method()`, including promoted pointer-receiver methods through an embedded `*T`) unless exempted by a trusted origin or the optional `summary` workstream's self-guarding receiver exemption. Even though Go passes a `nil` pointer receiver into the method without panicking at the call expression itself, enforcing receiver safety at call sites is an explicit defensive policy contract (reconciling Gate 1's "0 factually wrong claims" with default-mode call-site enforcement).

### Stating a Non-Nil Caller Contract

When a function legitimately requires callers never to pass `nil` and a runtime check is undesirable, state the invariant with a suppression directive and reason:

```go
// Inline end-of-line:
_ = u.ID //nolint:nilguard // caller validates non-nil user at HTTP middleware boundary

// Standalone immediately-preceding line (line - 1):
//nolint:nilguard // caller validates non-nil user at HTTP middleware boundary
_ = u.ID
```

- **Official mechanism (`v0.2.0`):** `//nolint:nilguard` (exact linter token; comma-separated lists with or without spaces after commas, such as `//nolint:errcheck,nilguard` and `//nolint:errcheck, nilguard`, are accepted; bare `//nolint` and prose comments merely mentioning the words `nolint` and `nilguard` do **not** suppress). Always include an explanatory reason (`//nolint:nilguard // <reason>`).
- **Supported placements (standalone mode):**
  1. Inline end-of-line comment on the flagged statement.
  2. Standalone comment on the immediately preceding line (`line - 1`).
  3. Function-level doc/header comment on the enclosing `FuncDecl` or `FuncLit`.
- **Unsupported placement:** File-level `//nolint` directives are explicitly **not** supported in `v0.2.0`.
- **Metric:** Suppressions per KLOC are tracked on the release corpus. High suppression density signals a policy defect, not an acceptable steady state.
- **`golangci-lint` interoperability (`nolintlint`):** When invoked via the `golangci-lint` v2 Module Plugin, `nilguard` disables its internal `//nolint` filtering so `golangci-lint` owns directive processing and `nolintlint` never falsely flags `//nolint:nilguard` directives as unused.

---

## 3. Modes & Policy Matrix: Default vs. `-strict` vs. `trusted-types`

`v0.2.0` replaces multi-profile complexity with one crisp default policy, a `-strict` flag, a `trusted-types` allowlist, the existing `-exclude-tests` flag, and an opt-in `-include-generated` flag (default `false`).

> **Compatibility note:** `v0.2.0` replaces the coarse `v0.1` whole-function check with flow-sensitive analysis and boundary/evidence defaults; diagnostic sets change accordingly.

> **Definition — "Exported function":** An exported package-level function (`func Foo(...)`), an exported method on an exported type (`func (s *Server) Handle(...)`), or an exported method on an unexported type (`func (s *server) Get(...)` — commonly implementing exported interfaces or returned via exported constructors). Function literals (`FuncLit`) are never exported functions.

### Pointer Origin & Pattern Matrix

| Origin / Pattern | Default Mode | `-strict` Mode | Notes |
|---|---|---|---|
| **Exported function pointer parameters** (`func F(p *T)`, depth 0) | **Report** | **Report** | Core boundary rule for all exported functions as defined above (excluding the method receiver, governed by the receiver row below). |
| **1 field hop from exported parameter (depth 1)** (`req.User.Name`, dereferencing depth-1 `req.User`) | **Report** | **Report** | `req` is an exported param; depth-1 pointer `req.User` must be guarded before `.Name`. |
| **1 index hop from exported slice/map parameter (depth 1)** (`items[i].Name` on exported `items []*T`, dereferencing depth-1 `items[i]`) | **Report** | **Report** | Classified alongside 1-hop exported parameter paths: reported at depth 1 in both modes; depth 2–3 paths (e.g., `items[i].User.Name`) require `-strict` unless local nil-evidence. Direct `m[k].Name` without `ok` is also local nil-evidence in both modes; `for _, v := range items` follows the range-element row below. |
| **Deeper field/index paths (depth 2–3)** (e.g., `a.B.C.D` dereferencing depth-2 `a.B.C`; `a.B.C.D.E` dereferencing depth-3 `a.B.C.D`) | Report on local nil-evidence | **Report** | Subject to dereferenced-pointer depth cap of 3; depth >3 is untracked (Section 4). |
| **Unexported function pointer parameters** (`func f(p *T)`) | Trust (unless local nil-evidence) | **Report** | Applies to package-internal helpers and `package main` functions. |
| **Function literal (`FuncLit`) pointer parameters** (`func(p *T) { ... }`) | Trust (unless local nil-evidence) | **Report** | Function literals are never exported functions; default mode reports only on local nil-evidence, while `-strict` reports unguarded pointer params (subject to `trusted-types`, e.g., `func(pb *testing.PB)`). |
| **Local nil-evidence (any function, incl. `package main`):** `var p *T`, `p := (*T)(nil)`, `p = nil`, `v, _ := x.(*T)`, deref before `err != nil` or discarded `err`, direct `m[k].X`, nil-map writes, non-dominating/incomplete guards | **Report** | **Report** | Applies uniformly in exported, unexported, method, closure, and `main` functions. **Always overrides `trusted-types`.** |
| **Nil-map writes (`NG003`):** `m[k] = v`, `m[k] += v`, `m[k]++` | **Report** on local nil-evidence maps (`var m map[K]V`, `m = nil`, omitted map field on a local struct literal `S{}`) and exported map params (depth 0) + 1 field/index hop (depth 1, `req.Headers[k] = v`); **Trust** receiver map fields (`s.cache[k] = v`), unexported/`FuncLit` map params, uninitialized package-level maps, and single-result map returns | **Report** (all unguarded/uninitialized maps, incl. `s.cache[k] = v`, unexported/`FuncLit` map params, uninitialized package-level maps, and single-result map returns) | Always trusted in both modes after `make(map[K]V)`, map literals (`map[K]V{...}`), initialized package-level maps with no nil reassignment, or dominating `m != nil` / `if m == nil { m = make(...) }`. |
| **Pointer receivers & fields inside method bodies** (`func (s *S) M() { _ = s.db.Ping() }`) | Trust | **Report** | Default enforces receiver safety at call sites rather than inside method bodies; `-strict` checks receivers and their fields inside method bodies too. |
| **Method calls at call sites** (`srv.Handle()`, promoted pointer-receiver methods on embedded `*T`) | **Report** if base/embedded pointer is tracked/untrusted under active mode | **Report** if base/embedded pointer is tracked/untrusted under active mode | Intentional policy finding (Section 2). E.g., `s.db.Ping()` on a receiver field is trusted in default mode and reported in `-strict`; `req.User.Save()` and local nil-evidence bases are reported in both. Optional `summary` workstream skips in-package pointer-receiver methods that guard their own receiver. |
| **`(T, error)` return after `err == nil` check** | **Trust** | **Trust** | Trusted by policy in **all** modes. `(nil, nil)` is a callee bug covered by `nilnil`; flagging it breaks every `os.Open` call. Using `T` *before* checking `err` (or discarding `err`) is always reported as local nil-evidence. |
| **Local non-nil origins:** `&T{}`, safe `&v`, `new(T)`, `make(map[K]V)`, map literals (`map[K]V{...}`) | **Trust** | **Trust** | Trusted until reassigned a nullable or unknown value. Note: `&p.Field` is a dereference of `p`, not a safe `&v`. |
| **Initialized package variables** (`var defaultCfg = &Config{}`) with no nil/unknown reassignment in package | **Trust** | **Trust** | Reassignment to `nil` anywhere in the package removes trust (treated as nil-evidence in both modes); reassignment to an unchecked value removes trust in `-strict` (and in default if nil-evidence). |
| **Uninitialized package-level pointer variables** (`var db *sql.DB` with no non-nil initializer, even if set in `init()`) | Trust (unless local nil-evidence) | **Report** | Trusted in default mode to avoid cross-function `init()`-order false positives (still reported in default if local nil-evidence applies); `-strict` requires a dominating guard. |
| **`errors.As(err, &target)` / Go 1.26 `errors.AsType[E](err)`** (on `true` branch) | **Trust** | **Trust** | Trusted **by policy** on the `true` branch in all modes (not a mathematical non-nil proof, since a wrapped typed-nil error returns `true` with a `nil` target/value). `errors.As` returns `bool` (handled in `cond()`); `errors.AsType` returns `(E, bool)` (handled via 2-value `ok`-link resolution). |
| **Comma-ok map lookup** (`v, ok := m[k]`, on `ok == true` branch) | **Trust** | **Report** | `ok` proves key existence, not that a stored `*T` value is non-nil. Direct `m[k].X` without `ok` is reported in all modes. |
| **Guarded type assertion** (`v, ok := x.(*T)` when `ok` checked) & **single-type switch** (`case *T:`) | **Trust** | **Report** | In `-strict`, flags typed-nil interfaces (`var p *T; var x any = p`). Unguarded `v, _ := x.(*T)` is reported in all modes. |
| **Range elements** (`for _, v := range ptrSlice`) | **Trust** | **Report** | Element pointers may be nil in sparse slices; trusted by default to reduce noise. |
| **Single-result function/method calls** (`p := getUser()`) | **Trust** (unless optional `summary` marks in-package callee nullable) | **Report** | Exempt in both modes if the callee is in the built-in non-nil constructor table below. |
| **Safe local-var closure inheritance** | **Trust** (inherited) | **Trust** (inherited) | Always active (no config knob). Only for local vars with no reachable post-creation write, no writes inside closures, and no address taken. Never inherits field paths. |
| **Generated files** (`^// Code generated .* DO NOT EDIT\.$`) | **Skip** (unless `-include-generated`) | **Skip** (unless `-include-generated`) | Standard Go generated-file header check; opt in to analyzing generated files with `-include-generated` (default `false`). |
| **`trusted-types`** (default + user-configured) | **Trust** (unless local nil-evidence) | **Trust** (unless local nil-evidence) | Explicit pointer-type allowlist; **local nil-evidence always overrides `trusted-types`** (see below). |
| **Non-nil constructor table** (`aws.String` et al., `ptr.To`) | **Trust** | **Trust** | Small fixed table (see below). |

### Default `trusted-types` & Customization

`trusted-types` accepts fully qualified Go pointer type names (e.g., `*net/http.Request`). Types on this list are treated as non-nil when received as parameters or untrusted values in both default and `-strict` modes.

- **Precedence rule:** **Local nil-evidence ALWAYS overrides `trusted-types`.** For example, `req, _ := http.NewRequest(...); req.Header.Set(...)` (discarded error) and `var r *http.Request; _ = r.URL` (zero-initialized local) MUST be reported in both default and `-strict` modes even though `*net/http.Request` is in `trusted-types`.
- **Built-in defaults:**
  - `*net/http.Request` (including its `r.URL` field)
  - `*testing.T`, `*testing.B`, `*testing.F`, `*testing.M`, `*testing.PB` (so `TestMain(m *testing.M)` and `b.RunParallel(func(pb *testing.PB) { ... })` are never falsely flagged)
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

- **CFG construction:** Calls `golang.org/x/tools/go/cfg.New(body, mayReturn)` directly rather than depending on `ctrlflow.Analyzer` (avoiding dependency fact-loading overhead and cleanly supplying `nilguard`'s terminator table). Because `ctrlflow.Analyzer` is bypassed, custom in-package no-return wrappers (e.g., `die()`, `usage()`) are not automatically inferred as terminators in `v0.2.0` (see Terminators & Test Guards below).
- **Unified condition evaluator:** One recursive `cond(expr, in) -> (whenTrue, whenFalse)` handles `&&`, `||`, `!`, parenthesized expressions, `*types.Nil` comparisons, `errors.As(err, &target)`, `assert.NotNil*` / `assert.NoError*` in conditional guards, and short-circuit expression contexts (e.g., `return p != nil && p.X`). Two-value `ok`-returning forms such as Go 1.26 `errors.AsType[E](err) (E, bool)` are handled via branch edge `ok`-link resolution below rather than inside `cond()`.
- **Statement evaluation order:** Uses in a statement are checked **before** applying assignment kills (so `p = p.Next` validates `p` before killing `p`'s non-nil fact).
- **Range loops:** Loop variables are killed on **entry to the range body** rather than before the loop head, preventing non-nil facts from iteration `N` leaking across the back edge into iteration `N+1`.
- **Switch and select normalization:** Explicitly binds `switch p { case nil: }` tag comparisons and `select` channel-receive LHS variables (which `go/cfg` emits as bare nodes).
- **Performance:** Tracked paths are interned to integer IDs and propagated with bitsets; functions with zero tracked uses are skipped before CFG construction.

### Panicking vs. Non-Panicking Operations

| Category | Operations | `nilguard` Action |
|---|---|---|
| **Panicking dereferences** | `*p`, `(*p)`, `p.Field`, promoted **field** access or promoted **value-receiver** method call through an embedded `*T` (including on a non-pointer struct — or any promoted access when an outer struct pointer itself is `nil` — identified by walking `Selection.Index()` alongside `Selection.Indirect()`, since `Indirect()` alone is also true for direct `p.Field` and `p.PtrMethod()`), `&p.Field`, `p[i]` and `p[i:j]` on `*[N]T`, `for i, v := range p` on `*[N]T` iff `RangeStmt.Value != nil`, `Value` is not blank `_`, and `N > 0`, and two-variable range over a dereferenced array (`for i, _ := range p.Arr`, `for i, v := range p.Arr`, `for i, _ := range *p`, where Go evaluates the range expression) | **Check** (`NG001` / `NG002`, or `NG004` per Section 5 precedence) |
| **Method calls** | `p.Method()` and promoted **pointer-receiver** methods through an embedded `*T` on a non-pointer struct — value-receiver methods panic immediately on `nil` at the call site; pointer-receiver methods pass the `nil` receiver without dereferencing at the call site (panicking only if the method dereferences the receiver inside) and are enforced as an intentional call-site policy finding (Section 2) | **Check at call site** (`NG001` / `NG002`, or `NG004` per Section 5 precedence) when base/embedded pointer is tracked/untrusted under active mode; optional `summary` skips in-package self-guarding pointer-receiver methods |
| **Nil-map writes** | `m[k] = v`, `m[k] += v`, `m[k]++` on a map tracked/untrusted under active mode (see Section 3 `NG003` row) | **Check** (`NG003`, or `NG004` per Section 5 precedence) |
| **Non-panicking pointer ops** | **All Go-spec unevaluated array operands** when the operand has array or pointer-to-array type (`[N]T` / `*[N]T`) and contains no function calls or channel receives: `len(p)`, `cap(p)`, `len(*p)`, `cap(*p)`, `len(p.Arr)`, `cap(p.Arr)`, `for range p`, `for i := range p`, `for range *p`, `for i := range *p`, `for range p.Arr`, and `for i := range p.Arr` (`RangeStmt.Value == nil`); plus direct `*[N]T` `for i, _ := range p` and any `range` directly on `*[0]T`; `unsafe.Sizeof(*p)`, `unsafe.Alignof(*p)`, `unsafe.Offsetof(p.Field)`; `p == nil` / `p != nil`; `fn(p)`; `q = p`; `&p` (address of local var) | **Never flag** |
| **Non-panicking map ops** | `m[k]` read, `v, ok := m[k]`, `len(m)`, `delete(m, k)`, `clear(m)`, `for k, v := range m` | **Never flag** as `NG003` (dereferencing the returned pointer `m[k].X` is still flagged as `NG002`, or `NG004` per Section 5 precedence) |

### Compound Paths & Aliasing

- **Tracked path forms & depth definition:** Depth is defined strictly on the **dereferenced pointer path** — the number of `.Field` or `[Index]` segments leading from the root identifier to the dereferenced pointer (depth cap = **3**):
  - **Depth 0:** `p` (`p.X`, `*p`, `p.Method()` dereference depth-0 `p`).
  - **Depth 1:** `req.User`, `items[i]` (`req.User.Name` dereferences depth-1 `req.User`; `items[i].Name` dereferences depth-1 `items[i]`).
  - **Depth 2:** `a.B.C` (`a.B.C.D` dereferences depth-2 `a.B.C`).
  - **Depth 3:** `a.B.C.D`, `items[i].User.Addr` (`a.B.C.D.E` / `*a.B.C.D` dereferences depth-3 `a.B.C.D`; `items[i].User.Addr.City` dereferences depth-3 `items[i].User.Addr`).
  - **Depth >3:** Untracked (e.g., `a.B.C.D.E.F` dereferences depth-4 `a.B.C.D.E`, which exceeds the cap).
  - Index steps accept constants or local variables. Function-call intermediates (`fn().X`) are not stable paths and do not carry guards across evaluations.
- **Index-variable invalidation:** Mutating an index variable `i` invalidates all tracked paths indexed by `i` (e.g., `items[i]`, `items[i].User`).
- **Field-aliasing invalidation:** Assigning `y.f = rhs` invalidates every tracked non-nil path whose final segment is the same `*types.Var` struct field `f` **unless `rhs` is guaranteed non-nil** (e.g., `b.next = &Node{}` cannot make `a.next` `nil` even if `a == b`, so `a.next` is preserved). Strictly deeper tracked paths extending through `f` (e.g., `a.next.child`) are still invalidated because the newly assigned struct may have `nil` sub-fields.
- **Slice-element write invalidation:** Assigning `items[j] = rhs` invalidates all tracked non-nil paths matching `items[...]` **unless `rhs` is guaranteed non-nil** (strictly deeper tracked sub-paths extending through `items[...]`, such as `items[i].User`, are still invalidated).
- **Whole-struct write invalidation:** Overwriting a struct value or dereferenced struct (`x = T{}` or `*x = T{}`) invalidates all tracked non-nil field paths under `x` (`x.*`, and for `*x = ...`, tracked field paths on aliased pointers of the same struct type).
- **Address-taken write invalidation:** Taking `&p` or `&x.f` disqualifies `p` from closure inheritance (below) and causes any subsequent indirect write through a matching pointer type (`*q = rhs` kills `p` / `x.f` unless `rhs` is guaranteed non-nil, and always kills strictly deeper extensions `x.f.*`) or call passing `&p` / `&x.f` (subject to the `errors.As(err, &target)` `true`-branch policy rule) to invalidate tracked non-nil facts for `p` / `x.f` (and extensions `x.f.*`).
- **Documented intraprocedural unsoundness:** Arbitrary function calls `foo(x)` — including cross-call heap mutations through aliased pointers, global state, or concurrent goroutines — do **not** invalidate all field or slice-element facts on `x` (which would destroy signal on real Go code). This intraprocedural limitation is deliberate and documented.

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
  - `log.Fatal`, `log.Fatalf`, `log.Fatalln`, and `(*log.Logger).Fatal`, `(*log.Logger).Fatalf`, `(*log.Logger).Fatalln`
  - `log.Panic`, `log.Panicf`, `log.Panicln`, and `(*log.Logger).Panic`, `(*log.Logger).Panicf`, `(*log.Logger).Panicln`
  - `testing.TB` (`*testing.T`, `*testing.B`, `*testing.F`) methods `.Fatal`, `.Fatalf`, `.FailNow`, `.Skip`, `.Skipf`, `.SkipNow`
- **Custom in-package no-return wrappers (known `v0.2.0` limitation):** Because `nilguard` calls `cfg.New` directly without `ctrlflow.Analyzer`, custom in-package helpers that always exit or panic (e.g., `die()`, `usage()`) are **not** automatically inferred as terminators in `v0.2.0`. When a nil-check branch invokes an unrecognized helper (`if p == nil { die() }`), `nilguard` treats the branch as falling through and emits `NG004` with neutral wording (`"does not cover this use"` rather than claiming `"missing early exit"`).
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
| **`NG001`** | Unguarded pointer use | Direct use (`*p`, `p.Field`, `p.Method()`, `&p.Field`, `p[i]`, `for i, v := range p`) of a tracked depth-0 pointer or unguarded single-result call return (`fn().X`, `msg.GetSub().Field`) with no nil check in the function. |
| **`NG002`** | Unguarded field/index path | Dereference of a tracked compound field/index pointer path of depth 1–3 (e.g., depth-1 `req.User` in `req.User.Name`, depth-1 `items[i]` in `items[i].Val`, depth-2 `a.B.C` in `a.B.C.D`, depth-3 `a.B.C.D` in `a.B.C.D.E`) with no nil check in the function. |
| **`NG003`** | Unguarded nil-map write | Write (`m[k] = v`, `m[k] += v`, `m[k]++`, including depth-1 map fields like `req.Headers[k] = v`) to a map with nil evidence or an unguarded nullable map with no nil check in the function. |
| **`NG004`** | Non-dominating or incomplete nil guard | A nil check exists in the function for that target, but does not cover this use (check occurs after use, guard branch may fall through or invokes an unrecognized helper, only protects one branch, applies to an unstable call expression like `if fn() != nil`, or was invalidated by reassignment/aliasing). |

### Deterministic Category Precedence

When an unguarded use satisfies more than one category condition, `nilguard` MUST select a single deterministic category using the strict precedence order **`NG004 > NG003 > NG002 > NG001`**:

1. **`NG004` (highest):** Emit `NG004` whenever any non-dominating, incomplete, post-use, or invalidated nil check exists in the enclosing function for that target — regardless of whether the target is a bare pointer, compound path, map write, or unstable call expression (e.g., `fn().X` after a non-guarding `if fn() != nil` check **must** emit `NG004`).
2. **`NG003`:** Otherwise, if the operation is a nil-map write (`m[k] = v`, `m[k] += v`, `m[k]++`, including compound map paths such as `req.Headers[k] = v`), emit `NG003`.
3. **`NG002`:** Otherwise, if the dereferenced pointer is a tracked compound field/index path of depth 1–3 (e.g., `req.User` in `req.User.Name`, `items[i]` in `items[i].Val`, `m[k]` in `m[k].X`, or an embedded `*T` field `s.Inner` on a struct), emit `NG002`.
4. **`NG001` (lowest):** Otherwise (depth-0 bare pointer or unguarded single-result call return with no prior check, e.g., `p.X`, `*p`, `fn().X` in `-strict`, `msg.GetSub().Field` in `-strict` when `msg` is guarded), emit `NG001`.

### Diagnostic Message Contract

Every diagnostic message MUST concisely state four facts:
1. **Pointer / path / map name** being used.
2. **Origin** (why `nilguard` considers it nullable or boundary-untrusted).
3. **Why existing checks do not cover this use** (absent, post-use, non-dominating branch, invalidated at line N). For `NG004`, when a nil-check branch invokes an unrecognized helper (which might be a custom no-return wrapper), wording MUST state that the check `"does not cover this use"` (or `"branch may fall through"`) rather than asserting `"missing early exit"`.
4. **Actionable guidance:** explicitly direct the author to *"return an error or validate at the caller"* (or initialize/guard before write for locals/maps).

**Canonical examples:**

- `NG001`: `unguarded use of pointer "req" (exported parameter): no nil check dominates this use; return an error or validate at the caller`
- `NG002`: `unguarded use of path "req.User" (field of exported parameter "req"): "req.User" is not nil-checked before dereference; return an error or validate at the caller`
- `NG003`: `unguarded write to map "m" (zero-initialized local): "m" may be nil on this path; initialize with make or return an error`
- `NG004`: `unguarded use of pointer "p" (exported parameter): nil check at line 14 does not cover this use (branch may fall through); return an error or validate at the caller`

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
| **`api`** | Generated file (`// Code generated ... DO NOT EDIT.`) skipped by default; valid `//nolint:nilguard // reason`, `//nolint:errcheck,nilguard`, and `//nolint:errcheck, nilguard` in standalone mode on all 3 placements (inline end-of-line, standalone `line - 1`, `FuncDecl`/`FuncLit` header comment); `-exclude-tests` skipping `_test.go`; pointer **type** syntax (`var pp *SPtr`, `(*SPtr)(nil)` where `type SPtr *S` or `type SPtr = *S` and `SPtr` is a `*types.TypeName` with `IsType() == true`) plus guarded `SPtr` value use. | Unchecked value dereference of named pointer (`var p SPtr; _ = *p` -> `NG001`); generated file analyzed when `-include-generated` is enabled (`NG001`); bare `//nolint`, prose comment mentioning `nolint`/`nilguard`, and file-level `//nolint:nilguard` failing to suppress (`NG001`); plugin mode (`self-nolint` disabled) still reporting `//nolint:nilguard` lines for `golangci-lint` to filter (`NG001`); deterministic sorted multi-diagnostic ordering. |
| **`flow-1`** | Dominating `if p != nil`, `if p == nil { return }`, compound `if p != nil && q != nil`, `if p == nil \|\| q == nil { return }`, `return p != nil && p.X`; `if !ok { p = &T{} }` edge resolution on `p, ok := m[k]` and `if err != nil { p = &T{} }`; `res, err := f(); if err != nil { return }; _ = res.X`; `errors.As(err, &t)` & Go 1.26 `errors.AsType[E](err)` (build-tagged `//go:build go1.26` or stubbed under `go 1.25` CI); terminators (`panic`, `os.Exit`, `runtime.Goexit`, `log.Fatal*`, `(*log.Logger).Fatal*`, `log.Panic*`, `(*log.Logger).Panic*`, `t.Fatal*`/`FailNow`/`Skip*`/`SkipNow`); `require.NotNil*` / `require.NoError*` (verifying subsequent code stays reachable); `if !assert.NotNil(t, p) { return }`; local `&T{}`, `&v`, `new(T)`; generic `*T` guarded + pointer-constrained type param `[P ~*T]` skipped without crash. | Deref before check (`NG004`); `if p == nil { log.Print() }` without exit (`NG004`); check only on one branch before merge (`NG004`); reassignment kill after prior guard (`if p == nil { return }; p = next; _ = p.X` -> `NG004`); unguarded `p = p.Next` with no prior guard (`NG001`); range loop back-edge leak (`NG004`); `switch p { case nil: }` fallthrough/unguarded use (`NG004`); `select` receive nil deref (`NG001`); deref before `err != nil` check (`NG001`); bare `assert.NotNil(t, p)` followed by deref (`NG001`); generic `*T` unguarded (`NG001`). |
| **`flow-2`** | Guarded compound paths up to depth 3 (depth-1 `items[0].Name` and `items[i].Name`, depth-2 `a.B.C.D`, depth-3 `a.B.C.D.E`; depth >3 `a.B.C.D.E.F` untracked); Go-spec unevaluated array operands (`len(p)`, `cap(p)`, `len(*p)`, `cap(*p)`, `len(p.Arr)`, `cap(p.Arr)`, `for i := range p`, `for i := range *p`, `for i := range p.Arr`, `for i, _ := range p`, `range` on `*[0]T`) and `unsafe.Sizeof(*p)`; non-nil field-aliasing write (`b.next = &Node{}` preserving `a.next`); safe local-var closure inheritance (immediate, `go`, `defer`); initialized package var with no nil reassignment; map reads, `delete(m, k)`, `clear(m)`, `make(map[K]V)`, map literals, `if m == nil { m = make(map[K]V) }; m[k] = v`, and `if m != nil { m[k] = v }`. | Unguarded compound path `req.User.Name` (`NG002`); index-var mutation invalidating `items[i].X` (`NG004`); unstable `fn().X` after non-guarding `if fn() != nil` check (`NG004`); unstable `fn().X` in `-strict` with no prior check (`NG001`); field-aliasing write `y.f = nil` invalidating `x.f` (`NG004`); slice-element write `items[j] = nil` invalidating `items[i]` (`NG004`); whole-struct write `*x = T{}` / `x = T{}` invalidating `x.f` (`NG004`); address-taken write via `&p` / `&x.f` invalidating prior guard (`NG004`); promoted embedded `*T` access via `Selection.Index()` + `Indirect()`: unguarded outer pointer struct `s.InnerField` (`NG001`), guarded outer pointer struct with unguarded embedded `*T` `s.InnerField` (`NG002`), non-pointer struct with unguarded embedded `*T` `s.InnerField` / promoted value-receiver `s.ValMethod()` / promoted pointer-receiver `s.PtrMethod()` (`NG002`); `&p.Field`, `p[i]`/`p[i:j]` on `*[N]T`, `for i, v := range p` on `*[N]T` with `N > 0`, and `for i, _ := range p.Arr` (`NG001`); closure over mutated or address-taken local pointer (`NG001`); closure over field path `req.User` (`NG002`); nil-reassigned package var (`NG001`); nil-map write `m[k] = v`, `m[k]++` (`NG003`). |
| **`policy`** | Unexported param without local nil-evidence (default); `FuncLit` param without local nil-evidence (default); uninitialized package var `var db *sql.DB` without local nil-evidence (default); pointer receiver, `s.db`, `s.db.Ping()`, and `s.cache[k] = v` inside method body (default); `(T, error)` after `err == nil` (default **and** `-strict`); `v, ok := m[k]`, `v, ok := x.(*T)` (checked `ok`), single-type `case *T:`, range elements, single-result calls (default); default `trusted-types` (`*http.Request` + `r.URL`, `*testing.T/B/F`, `TestMain(m *testing.M)`, `b.RunParallel(func(pb *testing.PB) { ... })`) & custom `trusted-types`; `aws.String`/`Int32`/`Int64`/`Bool`/`Float32`/`Float64`/`Time` & `k8s.io/utils/ptr.To`. | Exported param `req.Name` (`NG001`) & exported method on unexported type `func (s *server) Handle(p *T)` (`NG001`); 1 field hop after guarding `req`: `req.User.Name` (`NG002`); 1 index hop from exported slice param: `items[i].Name` (`NG002`); exported map param `m[k] = v` (`NG003`) & 1 field hop after guarding `req`: `req.Headers[k] = v` (`NG003`); unexported param (`NG001`), `FuncLit` param (`NG001`), and uninitialized package var `var db *sql.DB` (`NG001`) in `-strict`; `package main` local nil-evidence: `var p *T` (`NG001`), `m[k].X` (`NG002`), `v, _ := x.(*T)` (`NG001`), deref before `err != nil` (`NG001`), nil-map write on local/omitted-field map (`NG003`); local nil-evidence overriding `trusted-types`: `req, _ := http.NewRequest(...); req.Header.Set(...)` (`NG001`) and `var r *http.Request; _ = r.URL` (`NG001`); call-site unguarded method call on depth-0 tracked base `p.Method()` (`NG001`) and depth-1 `req.User.Save()` after guarding `req` (`NG002`); in `-strict`: `v, ok := m[k]` (`NG001`), `v, ok := x.(*T)` (`NG001`), single-type `case *T:` (`NG001`), range elements (`NG001`), single-result calls (`NG001`), receiver `s` (`NG001`), receiver field `s.db.Ping()` after guarding `s` (`NG002`), receiver map write `s.cache[k] = v` (`NG003`); Protobuf `msg.GetSub().Field` (with guarded `msg`) in `-strict` (`NG001`); diagnostic message contract regex checks (target, origin, gap, actionable advice). |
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
4. **Automated guard-deletion recall in `-strict`:** Programmatically deleting real `if p == nil { return ... }` guards across the corpus and confirming `-strict` mode reports every deleted guard that **solely dominates an in-scope dereference (or tracked method call / nil-map write) of a `-strict`-untrusted origin** — explicitly excluding guards on `(T, error)` results already covered by `err == nil`, `trusted-types` without local nil-evidence, built-in non-nil constructors, pass-only uses (`fn(p)`) or non-panicking operations, paths past the depth cap (dereferenced pointer depth >3), and pointers still covered by another dominating guard or reassigned to a guaranteed non-nil value before use.
5. **Maintainer acceptance & suppression check:** Hand-labeling 100 default-mode findings sampled from the corpus achieves **>= 70% maintainer acceptance**, while tracking `//nolint:nilguard` suppressions per KLOC to verify the default policy does not induce excessive suppression churn.
