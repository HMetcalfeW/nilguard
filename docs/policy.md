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
  3. The finding violates an explicit policy exclusion: a generated file (when `-include-generated` is `false`), a default-trusted origin in default mode (including origins covered by Section 3's fallback or indirect-write downgrade rules), or a configured `trusted-types` entry **when no local nil-evidence applies** (**local nil-evidence always overrides `trusted-types`**; see Section 3).
- **Intentional Policy Finding (Not a False Positive):** Either of the following under `nilguard`'s contract:
  1. An exported function dereferences an unchecked pointer parameter (or any function dereferences a pointer with local nil-evidence), even if the author believes callers "never pass `nil` in practice." An unchecked assumption at a boundary is an unstated contract, not a factual error.
  2. Code calls a **pointer-receiver method** on an unguarded tracked pointer (`p.Method()`, including promoted pointer-receiver methods through an embedded `*T`) unless exempted by a trusted origin or the optional `summary` workstream's self-guarding receiver exemption. Even though Go passes a `nil` pointer receiver into the method without panicking at the call expression itself, enforcing receiver safety at call sites is an explicit defensive policy contract (reconciling Gate 1's "0 factually wrong claims" with default-mode call-site enforcement).
- **Known `v0.2.0` Intraprocedural Limitations (Tracked Separately from Factually Wrong Bugs):** Unrecognized custom no-return wrappers (such as `if p == nil { die() }`), which are not automatically inferred because `nilguard` calls `cfg.New` directly without `ctrlflow.Analyzer` in `v0.2.0` (see Section 4). These are explicitly distinct from factually wrong CFG/type/logic bugs: `nilguard` uses hedged `NG004` wording (`"may not cover this use"` / `"branch may fall through"`) so the diagnostic makes no false factual claim, and callers document the no-return invariant with `//nolint:nilguard // die() does not return` (tracked via Gate 5's suppression-density metric rather than conflated with Gate 1's factually wrong findings).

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
- **`golangci-lint` interoperability (`nolintlint`):** When invoked via the `golangci-lint` v2 Module Plugin (`DisableNoLint: true`), `nilguard` disables its internal `//nolint` diagnostic filtering so `golangci-lint` owns directive processing and `nolintlint` never falsely flags `//nolint:nilguard` directives as unused. However, `nilguard` **still inspects `//nolint:nilguard` directives solely to suppress post-report non-nil propagation** (Section 5), so `_ = p.X //nolint:nilguard // ...; _ = p.Y` emits on `p.X` (for `golangci-lint` to filter) **and** still emits on `p.Y` — matching standalone mode.

---

## 3. Modes & Policy Matrix: Default vs. `-strict` vs. `trusted-types`

`v0.2.0` replaces multi-profile complexity with one crisp default policy, a `-strict` flag, a `trusted-types` allowlist, the existing `-exclude-tests` flag, and an opt-in `-include-generated` flag (default `false`).

> **Compatibility note:** `v0.2.0` replaces the coarse `v0.1` whole-function check with flow-sensitive analysis and boundary/evidence defaults; diagnostic sets change accordingly.

> **Definition — "Exported function":** An exported package-level function (`func Foo(...)`), an exported method on an exported type (`func (s *Server) Handle(...)`), or an exported method on an unexported type (`func (s *server) Get(...)` — commonly implementing exported interfaces or returned via exported constructors). Function literals (`FuncLit`) are never exported functions.

### Core Classification Rules (Fallback, Assignment Propagation & Indirect Writes)

- **Fallback Rule:** Any pointer or map origin not explicitly listed in the matrix below (or downgraded to `"unknown"`) is **Trusted in default mode** (unless local nil-evidence applies) and **Reported in `-strict` mode**.
- **Assignment-Propagation & Reassignment Rule:** Local assignment or reassignment (`u := expr` or `u = expr`) clears any prior origin, non-nil fact, or guard-based nil-evidence on `u` along that path and adopts the RHS's tracked origin, local nil-evidence, and non-nil status (e.g., `u := req.User` inherits exported depth-1 origin when `req.User` is unguarded; `v := m[k]` inherits local nil-evidence from the single-value map lookup; `u := p` after guarding `p` inherits `p`'s non-nil status; and `if c == nil { c = defaultConfig() }; _ = c.X` clears prior guard-based nil-evidence on the `nil` branch and adopts `defaultConfig()`'s single-result-call origin, making `c` **Trusted in default mode** and **Reported as `NG004` in `-strict`**).
- **Indirect Write / Nil-Evidence Downgrade Rule:** When a local variable (pointer, map, or struct holding pointer/map fields) with **local nil-evidence** (e.g., `var u *User`, `var cfg Config` / `Config{}` / `&Config{}`, `var m map[K]V`) is written inside a closure with a non-literal-`nil` value (e.g., `g.Go(func() error { u, err = fetch(); ... })`), has its address passed to a function/method call (e.g., `json.Unmarshal(b, &cfg)`, `initUser(&u)`), or is written through an indirect alias `*q = rhs` (non-literal-`nil` RHS), its local nil-evidence (including `cfg.*` for `&cfg`) is **downgraded to `"unknown"`** — no longer treated as local nil-evidence. Under the Fallback Rule, `"unknown"` is **Trusted in default mode** (preventing false positives on `errgroup` closure init and `json.Unmarshal`) and **Reported in `-strict`**. This downgrade clears *local nil-evidence* only: it does **not** waive exported-parameter boundary rules (an exported parameter whose prior guard is invalidated by `mutate(&p)` still emits `NG004` in both modes), and any subsequent `nil` assignment or non-dominating guard re-establishes local nil-evidence.

### Pointer Origin & Pattern Matrix

| Origin / Pattern | Default Mode | `-strict` Mode | Notes |
|---|---|---|---|
| **Exported function pointer parameters** (`func F(p *T)`, depth 0) | **Report** | **Report** | Core boundary rule for all exported functions as defined above (excluding the method receiver, governed by the receiver row below). |
| **1 field hop from exported parameter (depth 1)** (`req.User.Name`, dereferencing depth-1 `req.User`) | **Report** | **Report** | `req` is an exported param; depth-1 pointer `req.User` must be guarded before `.Name`. |
| **1 index hop from exported slice/map parameter (depth 1)** (`items[i].Name` on exported `items []*T`, dereferencing depth-1 `items[i]`) | **Report** | **Report** | Classified alongside 1-hop exported parameter paths: reported at depth 1 in both modes; depth 2–3 paths (e.g., `items[i].User.Name`) require `-strict` unless local nil-evidence. Direct `m[k].Name` without `ok` is also local nil-evidence in both modes; `for _, v := range items` follows the range-element row below. |
| **Deeper field/index paths from exported parameters (depth 2–3)** (e.g., `a.B.C.D` dereferencing depth-2 `a.B.C`; `a.B.C.D.E` dereferencing depth-3 `a.B.C.D`) | Trust (unless local nil-evidence) | **Report** (`NG002`) | Subject to dereferenced-pointer depth cap of 3; depth >3 is untracked (Section 4). |
| **Depth-1+ paths rooted at non-exported / non-receiver bases** (e.g., `cfg, err := load(); if err != nil { return }; _ = cfg.DB.Host`) | Trust (unless local nil-evidence on that field) | **Report** (`NG002`, up to depth 3) | Non-nil trust on `cfg` proves `cfg` itself is non-nil, not its pointer sub-fields (`cfg.DB`). Default trusts these fields unless local nil-evidence applies on the field (e.g., `cfg.DB = nil` or zero-value/omitted field on `var cfg Config` / `Config{}` / `&Config{}`); `-strict` checks up to depth 3. |
| **Local copy from tracked path** (`u := req.User; _ = u.Name`, `u := expr`) | **Inherits RHS origin** (Report `NG001` if RHS is untrusted in default mode, e.g., exported depth 0–1 or local nil-evidence; Trust otherwise) | **Inherits RHS origin** (Report `NG001` unless RHS is `-strict`-trusted or guarded) | Per Assignment-Propagation & Reassignment Rule above. Copying a guarded or non-nil RHS transfers its non-nil status to `u` in both modes; reassigning `u = rhs` clears prior guard-based nil-evidence and adopts the RHS's origin class. |
| **Unexported function pointer parameters** (`func f(p *T)`) | Trust (unless local nil-evidence) | **Report** (`NG001`) | Applies to package-internal helpers and `package main` functions. |
| **Function literal (`FuncLit`) pointer parameters** (`func(p *T) { ... }`) | Trust (unless local nil-evidence) | **Report** (`NG001`) | Function literals are never exported functions; default mode reports only on local nil-evidence, while `-strict` reports unguarded pointer params (subject to `trusted-types`, e.g., `func(pb *testing.PB)`). |
| **Local nil-evidence (any function, incl. `package main`):** `var p *T`, `p := (*T)(nil)`, `p = nil`, pointer/map fields of zero-value or omitted-field local structs (`var cfg Config`, `Config{}`, `&Config{}` where `DB`/`Headers` is omitted), `v, _ := x.(*T)`, `v := m[k]` / `v, _ := m[k]`, unchecked `ok` or `ok == false` uses of `v, ok := m[k]` / `v, ok := x.(*T)`, direct `m[k].X`, deref before `err != nil` or discarded/overwritten `err`, nil-map writes, non-dominating/incomplete guards | **Report** | **Report** | Applies uniformly in exported, unexported, method, closure, and `main` functions. **Always overrides `trusted-types`.** Cleared on reassignment (adopting the RHS's origin class) and downgraded to `"unknown"` by the Indirect Write / Nil-Evidence Downgrade Rule above. |
| **Single-value map lookup** (`v := m[k]; _ = v.X` or `v, _ := m[k]`, without checking `ok`) | **Report** (`NG001`) | **Report** (`NG001`) | **Local nil-evidence** (a missing key returns zero-value `nil`; emits `NG003` if `v` is a map written to). Direct `m[k].X` without `ok` is likewise local nil-evidence in both modes (`NG002`). |
| **Comma-ok map lookup** (`v, ok := m[k]` or `_, ok := m[k]`) | **Trust** on `ok == true` branch; **Report** (`NG001` / `NG002`) if `ok` is unchecked or `ok == false` | **Report** (`NG001` / `NG002`) | `ok` proves key existence, not that a stored `*T` value is non-nil. Unchecked `ok` or use on the `ok == false` branch is **local nil-evidence** (reported in both modes). When `k` is a constant or local var, `_, ok := m[k]` and `v, ok := m[k]` also link `ok` to the stable path `m[k]` (Section 4), so `if _, ok := m[k]; !ok { m[k] = &T{} }; m[k].N++` is trusted in default mode (`NG002` in `-strict`). |
| **Single-value type assertion** (`v := x.(*T); _ = v.X`) | **Trust** (unless local nil-evidence) | **Report** (`NG001`) | Panics at the assertion itself on wrong dynamic type; only a typed-nil interface (`var p *T; var x any = p`) yields a nil `v`, which is `-strict`-only. Contrasts with `v, _ := x.(*T)` (local nil-evidence in both modes). |
| **Comma-ok type assertion** (`v, ok := x.(*T)`) & **single-type switch** (`case *T:`) | **Trust** on `ok == true` branch (or `case *T:`); **Report** (`NG001`) if `ok` is unchecked or `ok == false` | **Report** (`NG001`) | In `-strict`, flags typed-nil interfaces (`var p *T; var x any = p`). Unchecked `ok`, use on the `ok == false` branch, or discarded `v, _ := x.(*T)` is **local nil-evidence** and reported in both modes. |
| **Channel receives** (`p := <-ch`, `p, ok := <-ch`, `case p := <-ch:` in `select`) | **Trust** (unless local nil-evidence) | **Report** (`NG001`) | Trusted in default mode unless local nil-evidence applies (e.g., explicit `p = nil` or non-dominating guard); `-strict` requires a nil check because channels may send `nil` or yield zero-value `nil` on close. |
| **Multi-result calls without `error`** (e.g., `p, ok := lookup()` returning `(*T, bool)` or `(*T, Metadata)`) | **Trust** (unless local nil-evidence) | **Report** (`NG001`) | Trusted in default mode when `ok` is checked (and under the general default-trusted fallback); `-strict` requires a nil check (contrasts with `(..., error)` calls and `errors.AsType[E](err)` on `ok == true` below). |
| **Nil-map writes (`NG003`):** `m[k] = v`, `m[k] += v`, `m[k]++` | **Report** on local nil-evidence maps (`var m map[K]V`, `m = nil`, zero-value or omitted map field on a local struct `var cfg Config` / `S{}` / `&S{}`) and exported map params (depth 0) + 1 field/index hop (depth 1, `req.Headers[k] = v`); **Trust** receiver map fields (`s.cache[k] = v`), unexported/`FuncLit` map params, uninitialized package-level maps, single-result map returns, and maps downgraded to `"unknown"` via indirect write (e.g., `json.Unmarshal(b, &m)`) | **Report** (all unguarded/uninitialized maps, incl. `s.cache[k] = v`, unexported/`FuncLit` map params, uninitialized package-level maps, single-result map returns, and indirect-write `"unknown"` maps) | Always trusted in both modes after `make(map[K]V)`, map literals (`map[K]V{...}`), initialized package-level maps with no nil reassignment, or dominating `m != nil` / `if m == nil { m = make(...) }`. |
| **Pointer receivers & fields inside method bodies** (`func (s *S) M() { _ = s.db.Ping() }`) | Trust | **Report** | Default enforces receiver safety at call sites rather than inside method bodies; `-strict` checks receivers and their fields inside method bodies too. |
| **Method calls at call sites** (`srv.Handle()`, promoted pointer-receiver methods on embedded `*T`) | **Report** if base/embedded pointer is tracked/untrusted under active mode | **Report** if base/embedded pointer is tracked/untrusted under active mode | Intentional policy finding (Section 2). E.g., `s.db.Ping()` on a receiver field is trusted in default mode and reported in `-strict`; `req.User.Save()` and local nil-evidence bases are reported in both. Optional `summary` workstream skips in-package pointer-receiver methods that guard their own receiver. |
| **Multi-result `(..., error)` return after `err == nil` check** (any call with `>= 2` results whose final result implements `error`, e.g., `(T, error)`, `_, hdr, err := r.FormFile("f")`, `ip, ipnet, err := net.ParseCIDR(s)`) | **Trust** | **Trust** | Trusted by policy in **all** modes for every pointer/map return slot linked to the final `error`. `(nil, nil)` is a callee bug covered by `nilnil`; flagging it breaks `os.Open`, `r.FormFile`, and `net.ParseCIDR`. Using any returned pointer/map *before* checking `err` (or discarding/overwriting `err`) is always reported as local nil-evidence. |
| **Local non-nil origins:** `&T{}`, `&v`, `&p.Field` / `&items[i]` (result pointer), `new(T)`, `make(map[K]V)`, map literals (`map[K]V{...}`) | **Trust** | **Trust** | Trusted until reassigned a nullable or unknown value. Note on `&p.Field` and `&items[i]`: evaluating the expression checks/dereferences its base (`p` is checked as a pointer deref), and **if evaluation succeeds without panicking, the resulting pointer itself is guaranteed non-nil** (so `c := &s.cfg; _ = c.X` never flags `c` even in `-strict`). |
| **Initialized package variables** (`var defaultCfg = &Config{}`) with no nil/unknown reassignment in package | **Trust** | **Trust** | Reassignment to `nil` anywhere in the package removes trust (treated as nil-evidence in both modes); reassignment to an unchecked value removes trust in `-strict` (and in default if nil-evidence). |
| **Uninitialized package-level pointer variables** (`var db *sql.DB` with no non-nil initializer, even if set in `init()`) | Trust (unless local nil-evidence) | **Report** (`NG001`) | Trusted in default mode to avoid cross-function `init()`-order false positives (still reported in default if local nil-evidence applies); `-strict` requires a dominating guard. |
| **`errors.As(err, &target)` / Go 1.26 `errors.AsType[E](err)`** (on `true` branch) | **Trust** | **Trust** | Trusted **by policy** on the `true` branch in all modes (not a mathematical non-nil proof, since a wrapped typed-nil error returns `true` with a `nil` target/value). `errors.As` returns `bool` (handled in `cond()`); `errors.AsType` returns `(E, bool)` (handled via `ok`-link resolution; unchecked `ok` or `ok == false` use is local nil-evidence in both modes). |
| **Range elements** (`for _, v := range ptrSlice`) | **Trust** | **Report** (`NG001`) | Element pointers may be nil in sparse slices; trusted by default to reduce noise. |
| **Single-result function/method calls** (`p := getUser()`) | **Trust** (unless optional `summary` marks in-package callee nullable) | **Report** (`NG001`) | Exempt in both modes if the callee is in the built-in non-nil constructor table below. Also applies after default-fallback reassignment such as `if c == nil { c = defaultConfig() }; _ = c.X` (Trusted in default; `NG004` in `-strict`). |
| **Safe local-var closure inheritance** | **Trust** (inherited) | **Trust** (inherited) | Always active (no config knob). Only for local vars with no reachable post-creation write, no writes inside closures, and no address taken. Under Go 1.22+ per-iteration loop var semantics (governed per file by `types.Info.FileVersions[f]`), the loop back-edge does not count as a post-creation write. Never inherits field paths; failed captures retain their enclosing-scope origin class and lose only their non-nil facts (Section 4). |
| **Generated files** (`^// Code generated .* DO NOT EDIT\.$`) | **Skip** (unless `-include-generated`) | **Skip** (unless `-include-generated`) | Standard Go generated-file header check; opt in to analyzing generated files with `-include-generated` (default `false`). |
| **`trusted-types`** (default + user-configured) | **Trust** (unless local nil-evidence) | **Trust** (unless local nil-evidence) | Explicit pointer-type allowlist; **local nil-evidence always overrides `trusted-types`** (see below). |
| **Non-nil constructor table** (`aws.String` et al., `ptr.To`) | **Trust** | **Trust** | Small fixed table (see below). |
| **Any other unlisted or `"unknown"` origin (Fallback)** | **Trust** (unless local nil-evidence) | **Report** | Closing fallback rule (including locals downgraded from local nil-evidence to `"unknown"` by indirect writes). |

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

Because `package main` typically contains unexported entrypoints (`main`, internal helpers), default mode enforces all **local nil-evidence** rules there (`var p *T`, deref before `err != nil`, `m[k].X`, `v := m[k]`, nil-map writes, `v, _ := x.(*T)`, incomplete guards). Enable `-strict` to also require guards on unexported helper parameters in `package main`.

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
| **Panicking dereferences** | `*p`, `(*p)`, `p.Field`, promoted **field** access or promoted **value-receiver** method call through an embedded `*T` (including on a non-pointer struct — or any promoted access when an outer struct pointer itself is `nil` — identified by walking `Selection.Index()` alongside `Selection.Indirect()`, since `Indirect()` alone is also true for direct `p.Field` and `p.PtrMethod()`), `&p.Field` (base `p` checked; non-panicking result pointer is non-nil), `p[i]` and `p[i:j]` on `*[N]T`, `for i, v := range p` on `*[N]T` iff `RangeStmt.Value != nil`, `Value` is not blank `_`, and `N > 0`, and two-variable range over a dereferenced array (`RangeStmt.Value != nil` on `p.Arr` or `*p`: `for i, v := range p.Arr`, `for i, v := range *p`, and — per verified Go 1.25–1.27 `gc` runtime behavior below — `for i, _ := range p.Arr` and `for i, _ := range *p`) | **Check** (`NG001` / `NG002`, or `NG004` per Section 5 precedence) |
| **Method calls** | `p.Method()` and promoted **pointer-receiver** methods through an embedded `*T` on a non-pointer struct — value-receiver methods panic immediately on `nil` at the call site; pointer-receiver methods pass the `nil` receiver without dereferencing at the call site (panicking only if the method dereferences the receiver inside) and are enforced as an intentional call-site policy finding (Section 2) | **Check at call site** (`NG001` / `NG002`, or `NG004` per Section 5 precedence) when base/embedded pointer is tracked/untrusted under active mode; optional `summary` skips in-package self-guarding pointer-receiver methods |
| **Method values** | Value-receiver method values (`f := p.ValMethod` on `*T`, or promoted value-receiver method value through embedded `*T`) dereference and copy `*p` at creation and **panic** on `nil` `p`; pointer-receiver method values (`f := s.Handle`, `mux.HandleFunc("/", s.Handle)` on `*S`) capture only the pointer and do **not** dereference `s` or panic at creation (if promoted through an outer pointer struct, evaluating the outer pointer to read the embedded pointer still panics and is checked) | **Check** value-receiver method values (`NG001` / `NG002`, or `NG004` per Section 5 precedence); **Never flag** pointer-receiver method values at creation |
| **Nil-map writes** | `m[k] = v`, `m[k] += v`, `m[k]++` on a map tracked/untrusted under active mode (see Section 3 `NG003` row) | **Check** (`NG003`, or `NG004` per Section 5 precedence) |
| **Non-panicking pointer ops** | **Go-spec unevaluated array operands** when the operand has array or pointer-to-array type (`[N]T` / `*[N]T`) and contains no function calls or channel receives: `len(p)`, `cap(p)`, `len(*p)`, `cap(*p)`, `len(p.Arr)`, `cap(p.Arr)`, `for range p`, `for i := range p`, `for range *p`, `for i := range *p`, `for range p.Arr`, and `for i := range p.Arr` (exact non-panicking boundary: `RangeStmt.Value == nil` for `p.Arr` / `*p`, and `RangeStmt.Value == nil` or blank `_` plus any `*[0]T` for direct `*[N]T`); `unsafe.Sizeof(*p)`, `unsafe.Alignof(*p)`, `unsafe.Offsetof(p.Field)`; `p == nil` / `p != nil`; `fn(p)`; `q = p`; `&p` (address of local var) | **Never flag** |
| **Non-panicking map ops** | `m[k]` read, `v, ok := m[k]`, `len(m)`, `delete(m, k)`, `clear(m)`, `for k, v := range m` | **Never flag** as `NG003` (dereferencing the returned pointer `m[k].X` is still flagged as `NG002`, or `NG004` per Section 5 precedence; assigning `v := m[k]; _ = v.X` is flagged as `NG001`) |

> **Go spec vs. `gc` compiler note (`for i, _ := range p.Arr`):** Under the Go Language Specification, `for i, _ := range x` is defined equivalently to `for i := range x`. However, in Go 1.25–1.27's actual `gc` compiler (empirically verified via `go run`), `for i, _ := range p.Arr` and `for i, _ := range *p` **do** evaluate `p` and panic at runtime on `nil` `p`, whereas direct `*[N]T` `for i, _ := range p` does not panic. `nilguard` therefore enforces `RangeStmt.Value == nil` as the exact non-panicking boundary for `p.Arr` / `*p` (flagging `for i, _ := range p.Arr` and `for i, _ := range *p`), and `RangeStmt.Value == nil || Value == "_"` (plus any `range` directly on `*[0]T`) for direct `*[N]T`.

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
- **Address-taken write invalidation & nil-evidence downgrade:** Taking `&p` or `&x.f` disqualifies `p` from closure inheritance (below) and causes any subsequent indirect write through a matching pointer type (`*q = rhs` kills `p` / `x.f` unless `rhs` is guaranteed non-nil, and always kills strictly deeper extensions `x.f.*`) or call passing `&p` / `&x.f` (subject to the `errors.As(err, &target)` `true`-branch policy rule) to invalidate tracked **non-nil facts** for `p` / `x.f` (and extensions `x.f.*`). Conversely, under the **Indirect Write / Nil-Evidence Downgrade Rule** (Section 3), when a local variable or struct carrying **local nil-evidence** (`var u *User`, `var cfg Config`, `var m map[K]V`) has its address passed to a function/method call (`json.Unmarshal(b, &cfg)`, `initUser(&u)`), is written via a non-literal-`nil` indirect alias write (`*q = rhs`), or is written with a non-literal-`nil` value inside a closure (`g.Go(func() error { u, err = fetch(); ... })`), its local nil-evidence (and `cfg.*` for `&cfg`) is **downgraded to `"unknown"`** (Trusted in default mode, Reported in `-strict`). Boundary rules on exported parameters are unaffected (invalidating an exported parameter's prior guard still emits `NG004` in both modes), and any subsequent `nil` assignment or non-dominating guard re-establishes local nil-evidence.
- **Documented intraprocedural unsoundness:** Arbitrary function calls `foo(x)` — including cross-call heap mutations through aliased pointers, global state, or concurrent goroutines — do **not** invalidate all field or slice-element facts on `x` (which would destroy signal on real Go code). This intraprocedural limitation is deliberate and documented.

### Branch Edge Resolution (`ok` / `err` Links)

Linked facts between pointers/maps and a companion `ok` or `err` variable are resolved on **branch edges prior to CFG merge**. Tracked **multi-value link producers** are:
- **Any call with `>= 2` results whose final result implements `error`** (e.g., `(T, error)`, `_, hdr, err := r.FormFile("f")`, `ip, ipnet, err := net.ParseCIDR(s)`): links **every** pointer and map return slot to that final `error` variable (`err == nil` edge trusted by policy in **all** modes).
- **Go 1.26 `errors.AsType[E error](err error) (E, bool)`** (`ok == true` edge trusted by policy in **all** modes; unchecked `ok` or `ok == false` use is local nil-evidence in both modes).
- **Comma-ok map lookups (`v, ok := m[k]`, `_, ok := m[k]`) and type assertions (`v, ok := x.(*T)`)**: `ok == true` edge is trusted in **default** mode (flagged in `-strict`), whereas **unchecked `ok` or use on the `ok == false` branch is local nil-evidence** and reported in both default and `-strict` (consistent with `v, _ := ...`). Furthermore, when `k` is a constant or local variable, both `_, ok := m[k]` and `v, ok := m[k]` also link `ok` to the stable map-element path `m[k]`, so `if _, ok := m[k]; !ok { m[k] = &T{} }; m[k].N++` resolves cleanly at the merge in default mode (`NG002` in `-strict`).

Example:

```go
p, ok := m[k]
if !ok {
    p = &T{}
}
_ = p.X // valid in default mode: p is non-nil on both incoming edges
```

On the true edge of `if !ok`, `p = &T{}` establishes `p != nil`; on the false edge (`ok == true`), the `ok` link establishes `p != nil` before merging. The identical edge-resolution rule applies to `if _, ok := m[k]; !ok { m[k] = &T{} }; m[k].N++` in default mode, and to `p, err := open(); if err != nil { p = &T{} }`, `_, hdr, err := r.FormFile("f"); if err != nil { return }; _ = hdr.Filename`, and `t, ok := errors.AsType[*MyErr](err); if !ok { t = &MyErr{} }` in **all** modes.

- **Link invalidation:** Reassigning **either** the linked pointer/map (or map key `k` for `m[k]`) **or** its companion `err`/`ok` variable immediately invalidates the link. For example, in `a, err := f(); b, err := g(); if err != nil { return }; _ = a.X`, reassigning `err` breaks `a`'s link to `err` (leaving `f()`'s error unchecked on `a` — local nil-evidence), so `if err != nil { return }` trusts `b` only and `_ = a.X` is still reported (`NG001` in both default and `-strict`). Likewise, reassigning `a = other` before `if err != nil { return }` breaks `a`'s link so the subsequent `err` check does not trust the new `a`.

### Closures

A function literal inherits non-nil facts from its enclosing scope **only** for captured local variables satisfying all three invariants:
1. No assignment to the variable is reachable after the closure literal is created.
2. No closure writes to the variable.
3. The variable's address (`&v`) is never taken.

Because those conditions guarantee the binding's value cannot change, inheritance holds identically for immediate calls, stored closures, `go func()`, and `defer func()`. Field paths (such as `s.db` or `req.User`) are **never** inherited into closures. There is no configuration flag for closure inheritance.

- **Go 1.22+ per-iteration loop variables:** Loop-variable scoping is governed **per file** by `types.Info.FileVersions[f]` (not solely by `go.mod`, since a per-file `//go:build go1.21` constraint can lower a single file's language version below Go 1.22). When a file's effective Go version is `>= go1.22`, `for` / `range` iteration variables are freshly scoped per iteration, so the loop back-edge advancing to the next iteration does **not** count as a reachable post-creation write to the previous iteration's variable (invariant 1). Thus `for _, v := range xs { if v == nil { continue }; go func() { _ = v.X }() }` safely inherits `v != nil` into the goroutine closure (whereas an explicit reassignment inside the loop body after the closure, or a file whose `types.Info.FileVersions[f]` is `< go1.22`, still disqualifies inheritance).
- **Closure writes & nil-evidence downgrade:** A non-literal-`nil` write to a captured local variable inside a closure both disqualifies that variable from closure inheritance (invariant 2) and downgrades any prior local nil-evidence on that variable in the enclosing function to `"unknown"` (Section 3).
- **Failed inheritance (origin retention & innermost-function scope):** A captured variable or field path that fails closure inheritance **retains its enclosing-scope origin class** and **loses only its non-nil facts**:
  - In **default mode**, failed captures of default-trusted origins — such as unexported parameters, receiver fields (`s.db`), or a `(..., error)` result whose `err == nil` check is already established before the closure (without local nil-evidence) — remain **Trusted**, while failed captures of default-reported origins (exported parameters, depth-1 exported field paths like `req.User`, and local nil-evidence variables) remain **Reported**.
  - In **`-strict` mode**, losing closure inheritance strips the non-nil fact, so **all** failed captures are **Reported** (subject to `trusted-types` without local nil-evidence, unless re-guarded inside the `FuncLit`).
  - `FuncLit` diagnostics are classified strictly against checks inside the **innermost function body (`FuncLit`)**: an outer function's guard does **not** turn an unchecked use inside the `FuncLit` into `NG004` (see Section 5).

### Terminators & Test Guards

- **CFG Terminators (`mayReturn == false`):** `go/cfg` consults `mayReturn` only for call expressions appearing directly beneath an `*ast.ExprStmt`. `nilguard` returns `false` for:
  - Builtin `panic(...)`
  - `os.Exit`
  - `runtime.Goexit`
  - `log.Fatal`, `log.Fatalf`, `log.Fatalln`, and `(*log.Logger).Fatal`, `(*log.Logger).Fatalf`, `(*log.Logger).Fatalln`
  - `log.Panic`, `log.Panicf`, `log.Panicln`, and `(*log.Logger).Panic`, `(*log.Logger).Panicf`, `(*log.Logger).Panicln`
  - `testing.TB` (`*testing.T`, `*testing.B`, `*testing.F`) methods `.Fatal`, `.Fatalf`, `.FailNow`, `.Skip`, `.Skipf`, `.SkipNow`
- **Custom in-package no-return wrappers (known `v0.2.0` intraprocedural limitation):** Because `nilguard` calls `cfg.New` directly without `ctrlflow.Analyzer`, custom in-package helpers that always exit or panic (e.g., `die()`, `usage()`) are **not** automatically inferred as terminators in `v0.2.0` (Section 2). When a nil-check branch invokes an unrecognized helper (`if p == nil { die() }`), `nilguard` treats the branch as falling through and emits `NG004` with hedged wording (`"may not cover this use"` / `"branch may fall through"` rather than unconditionally claiming `"does not cover this use"` or `"missing early exit"`). Callers document the no-return invariant with `//nolint:nilguard // die() does not return`.
- **Test assertion guards:**
  - `require.NotNil` / `require.NotNilf`: returns normally when the assertion succeeds, so `mayReturn` **must return `true`** (returning `false` would cause `go/cfg` to mark the remainder of the test unreachable). Instead, `require.NotNil*` is modeled via **post-call fact refinement**, marking the tested expression non-nil for statements following the call.
  - `require.NoError` / `require.NoErrorf`: likewise `mayReturn == true`, modeled via post-call refinement setting `err == nil` and unlocking linked `(..., error)` pointers/maps.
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
| **`NG004`** | Non-dominating or incomplete nil guard | A nil check exists in the innermost enclosing function for that target, but does not (or may not) cover this use (check occurs after use, guard branch may fall through or invokes an unrecognized helper, only protects one branch, applies to an unstable call expression like `if fn() != nil`, or was invalidated by reassignment/aliasing). |

### Deterministic Category Precedence

Category precedence applies **only after a use is determined to be reportable under the active mode** (Section 3) — `NG004` **never** promotes an otherwise default-trusted use into a diagnostic (for example, `if c == nil { c = defaultConfig() }; _ = c.X` clears guard-based nil-evidence on reassignment and adopts `defaultConfig()`'s default-trusted single-result-call origin, so it emits 0 diagnostics in default mode and `NG004` in `-strict`).

When a reportable unguarded use satisfies more than one category condition, `nilguard` MUST select a single deterministic category using the strict precedence order **`NG004 > NG003 > NG002 > NG001`**:

1. **`NG004` (highest):** Emit `NG004` whenever any non-dominating, incomplete, post-use, or invalidated nil check exists in the **enclosing function — strictly defined as the innermost function body (`FuncDecl` or `FuncLit`)** — for that target, regardless of whether the target is a bare pointer, compound path, map write, or unstable call expression (e.g., `fn().X` after a non-guarding `if fn() != nil` check **must** emit `NG004`). Checks in an outer function that fail closure inheritance do **not** turn an unchecked use inside a `FuncLit` into `NG004`: a captured variable or field path failing inheritance retains its enclosing-scope origin class, loses only its non-nil facts, and — when reportable under the active mode — emits `NG001` (captured variable) or `NG002` (captured field path) inside the `FuncLit`, emitting `NG004` only if the `FuncLit` itself contains a non-dominating check for that target.
2. **`NG003`:** Otherwise, if the operation is a nil-map write (`m[k] = v`, `m[k] += v`, `m[k]++`, including compound map paths such as `req.Headers[k] = v`), emit `NG003`.
3. **`NG002`:** Otherwise, if the dereferenced pointer is a tracked compound field/index path of depth 1–3 (e.g., `req.User` in `req.User.Name`, `items[i]` in `items[i].Val`, `m[k]` in `m[k].X`, or an embedded `*T` field `s.Inner` on a struct), emit `NG002`.
4. **`NG001` (lowest):** Otherwise (depth-0 bare pointer or unguarded single-result call return with no prior check, e.g., `p.X`, `*p`, `fn().X` in `-strict`, `msg.GetSub().Field` in `-strict` when `msg` is guarded), emit `NG001`.

### Emission Count, Chain Deduplication & Post-Report Propagation

- **Left-to-right (innermost-first) chain deduplication:** For a single expression such as `req.User.Name` or `s.InnerField`, `nilguard` checks pointer prefixes left-to-right and emits **only** on the **innermost unguarded pointer**:
  - Unguarded `req` + unguarded `req.User` in `req.User.Name` emits **1** `NG001` on `req`.
  - Guarded `req` + unguarded `req.User` in `req.User.Name` emits **1** `NG002` on `req.User`.
  - Unguarded outer pointer `s` + unguarded embedded `*Inner` in `s.InnerField` emits **1** `NG001` targeting `s` (at the expression position of `s.InnerField`); guarded `s` + unguarded embedded `*Inner` emits **1** `NG002` whose reported target path is **`s.Inner`** at the expression position of **`s.InnerField`**.
- **Post-report non-nil propagation:** After emitting an **unsuppressed** diagnostic on a dereference (or nil-map write) of path `P`, `nilguard` treats `P` as non-nil for subsequent statements along the same control-flow path (since execution can only continue if the operation did not panic). Thus `_ = p.X; _ = p.Y` emits **1** diagnostic on `p.X`, whereas `_ = p.X //nolint:nilguard // ...` followed by `_ = p.Y` does **not** mark `p` non-nil and still reports `p.Y`. Even in plugin mode (`DisableNoLint: true`), `nilguard` still inspects `//nolint:nilguard` directives solely to suppress this post-report propagation — so `_ = p.X //nolint:nilguard // ...; _ = p.Y` emits diagnostics on **both** `p.X` (for `golangci-lint` / `nolintlint` to filter) and `p.Y`, matching standalone mode's post-filtering output.

### Diagnostic Message Contract

Every diagnostic message MUST concisely state four facts:
1. **Pointer / path / map name** being used.
2. **Origin** (why `nilguard` considers it nullable or boundary-untrusted).
3. **Why existing checks do not (or may not) cover this use** (absent, post-use, non-dominating branch, invalidated at line N). For `NG004`, whenever a nil-check branch may fall through or invokes an unrecognized helper (which might be a custom no-return wrapper), wording MUST use hedged phrasing — `"may not cover this use"` (e.g., `"nil check at line N may not cover this use (branch may fall through)"`) — rather than unconditionally asserting `"does not cover this use"` or `"missing early exit"`.
4. **Actionable guidance:** explicitly direct the author to *"return an error or validate at the caller"* (or initialize/guard before write for locals/maps).

**Canonical examples:**

- `NG001`: `unguarded use of pointer "req" (exported parameter): no nil check dominates this use; return an error or validate at the caller`
- `NG002`: `unguarded use of path "req.User" (field of exported parameter "req"): "req.User" is not nil-checked before dereference; return an error or validate at the caller`
- `NG003`: `unguarded write to map "m" (zero-initialized local): "m" may be nil on this path; initialize with make or return an error`
- `NG004`: `unguarded use of pointer "p" (exported parameter): nil check at line 14 may not cover this use (branch may fall through); return an error or validate at the caller`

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
| **`api`** | Generated file (`// Code generated ... DO NOT EDIT.`) skipped by default `(default & -strict)`; valid `//nolint:nilguard // reason`, `//nolint:errcheck,nilguard`, and `//nolint:errcheck, nilguard` in standalone mode on all 3 placements (inline end-of-line, standalone `line - 1`, `FuncDecl`/`FuncLit` header comment) `(default & -strict)`; `-exclude-tests` skipping `_test.go` `(default & -strict)`; pointer **type** syntax (`var pp *SPtr`, `(*SPtr)(nil)` where `type SPtr *S` or `type SPtr = *S` and `SPtr` is a `*types.TypeName` with `IsType() == true`) plus guarded `SPtr` value use `(default & -strict)`. | Unchecked value dereference of named pointer (`var p SPtr; _ = *p` -> `NG001`, `default & -strict`); generated file analyzed when `-include-generated` is enabled (`NG001`, `default & -strict`); bare `//nolint`, prose comment mentioning `nolint`/`nilguard`, and file-level `//nolint:nilguard` failing to suppress (`NG001`, `default & -strict`); suppressed deref `_ = p.X //nolint:nilguard // ...` followed by `_ = p.Y` still reporting `p.Y` (`NG001`, `default & -strict`); plugin mode (`DisableNoLint: true`) still reporting `//nolint:nilguard` lines for `golangci-lint` to filter (`NG001`, `default & -strict`) **and** suppressing post-report propagation on `//nolint:nilguard` lines so `_ = p.X //nolint:nilguard // ...; _ = p.Y` emits `NG001` on both `p.X` and `p.Y` `(default & -strict)`; deterministic sorted multi-diagnostic ordering `(default & -strict)`. |
| **`flow-1`** | Dominating `if p != nil`, `if p == nil { return }`, compound `if p != nil && q != nil`, `if p == nil \|\| q == nil { return }`, `return p != nil && p.X` `(default & -strict)`; `if !ok { p = &T{} }` edge resolution on `p, ok := m[k]` `(default)` and `if err != nil { p = &T{} }` `(default & -strict)`; 2- and 3-result `(..., error)` calls after `err == nil` (`res, err := f(); if err != nil { return }; _ = res.X`, `_, hdr, err := r.FormFile("f"); if err != nil { return }; _ = hdr.Filename`, `_, ipnet, err := net.ParseCIDR(s); if err != nil { return }; _ = ipnet.IP`) `(default & -strict)`; `errors.As(err, &t)` & Go 1.26 stdlib `errors.AsType[E](err)` (verified via a `//go:build go1.26` test executed on a Go 1.26+ CI job, alongside a Go-1.25-compatible synthetic helper test of 2-value `ok`-link resolution under `go 1.25` — not a shadowing local `errors` package) `(default & -strict)`; terminators (`panic`, `os.Exit`, `runtime.Goexit`, `log.Fatal*`, `(*log.Logger).Fatal*`, `log.Panic*`, `(*log.Logger).Panic*`, `t.Fatal*`/`FailNow`/`Skip*`/`SkipNow`) `(default & -strict)`; `require.NotNil*` / `require.NoError*` (verifying subsequent code stays reachable) `(default & -strict)`; `if !assert.NotNil(t, p) { return }` `(default & -strict)`; local `&T{}`, `&v`, `new(T)`, plus guarded `&s.cfg` / `&items[i]` result (`c := &s.cfg; _ = c.X`) `(default & -strict)`; `select` receive (`case p := <-ch: _ = p.X`) without local nil-evidence `(default)`; generic `*T` guarded + pointer-constrained type param `[P ~*T]` skipped without crash `(default & -strict)`. | Deref before check (`NG004`, `default & -strict`); `if p == nil { log.Print() }` without exit (`NG004`, `default & -strict`); unrecognized custom no-return wrapper `if p == nil { die() }; _ = p.X` emitting hedged `NG004` wording (`"may not cover this use"`, `default & -strict`); check only on one branch before merge (`NG004`, `default & -strict`); reassignment kill after prior guard (`if p == nil { return }; p = next; _ = p.X` where `next` is an exported pointer param or local nil-evidence -> `NG004`, `default & -strict`); unguarded `p = p.Next` with no prior guard (`NG001`, `default & -strict`); consecutive derefs `_ = p.X; _ = p.Y` emitting **1** `NG001` on `p.X` via post-report non-nil propagation `(default & -strict)`; range loop back-edge leak (`NG004`, `default & -strict`); `switch p { case nil: }` fallthrough/unguarded use (`NG004`, `default & -strict`); `select` receive nil deref (`case p := <-ch: _ = p.X` -> `NG001` in `-strict`; with explicit `p = nil` -> `NG001` in `default & -strict`; with non-dominating guard -> `NG004` in `default & -strict`); companion `err`/`ok` reassignment invalidating link (`a, err := f(); b, err := g(); if err != nil { return }; _ = a.X` -> `NG001`, `default & -strict`); 2- and 3-result deref before `err != nil` check (`res, err := f(); _ = res.X`, `_, hdr, err := r.FormFile("f"); _ = hdr.Filename` -> `NG001`, `default & -strict`); comma-ok unchecked `ok` and `ok == false` uses (`v, ok := m[k]; _ = v.X`, `if !ok { _ = v.X }`, `v, ok := x.(*T); _ = v.X`, `if !ok { _ = v.X }` -> `NG001`, `default & -strict`); bare `assert.NotNil(t, p)` followed by deref (`NG001`, `default & -strict`); generic `*T` unguarded (`NG001`, `default & -strict`). |
| **`flow-2`** | Guarded compound paths up to depth 3 (depth-1 `items[0].Name` and `items[i].Name`, depth-2 `a.B.C.D`, depth-3 `a.B.C.D.E`; depth >3 `a.B.C.D.E.F` untracked) `(default & -strict)`; unguarded depth 2–3 paths (`a.B.C.D` after guarding `a` and `a.B`; `a.B.C.D.E` after guarding `a`, `a.B`, `a.B.C`) without local nil-evidence `(default)`; stable map-element `ok`-link edge resolution (`if _, ok := m[k]; !ok { m[k] = &T{} }; m[k].N++`) `(default)`; Go-spec unevaluated array operands (`len(p)`, `cap(p)`, `len(*p)`, `cap(*p)`, `len(p.Arr)`, `cap(p.Arr)`, `for i := range p`, `for i := range *p`, `for i := range p.Arr`, `for i, _ := range p` on direct `*[N]T`, `range` on `*[0]T`) and `unsafe.Sizeof(*p)` `(default & -strict)`; pointer-receiver method values (`f := s.Handle`, `mux.HandleFunc("/", s.Handle)`) `(default & -strict)`; non-nil field-aliasing write (`b.next = &Node{}` preserving `a.next`) `(default & -strict)`; safe local-var closure inheritance (immediate, `go`, `defer`) `(default & -strict)`; Go 1.22+ per-iteration range loop var closure inheritance (`for _, v := range xs { if v == nil { continue }; go func() { _ = v.X }() }` when `FileVersions[f] >= go1.22`) `(default & -strict)`; failed closure inheritance on default-trusted origins (unexported param mutated after closure `func f(p *T) { if p == nil { return }; go func() { _ = p.X }(); p = getOther() }`, receiver field `func (s *S) M() { if s.db == nil { return }; go func() { _ = s.db.Ping() }() }`, checked `(..., error)` result reassigned after closure) `(default)`; local copy from guarded path (`if req == nil \|\| req.User == nil { return }; u := req.User; _ = u.Name`) `(default & -strict)`; initialized package var with no nil reassignment `(default & -strict)`; map reads, `delete(m, k)`, `clear(m)`, `make(map[K]V)`, map literals, `if m == nil { m = make(map[K]V) }; m[k] = v`, and `if m != nil { m[k] = v }` `(default & -strict)`. | Left-to-right chain dedup on `req.User.Name`: unguarded `req` emits **1** `NG001` on `req` `(default & -strict)`, and guarded `req` with unguarded `req.User` emits **1** `NG002` on `req.User` `(default & -strict)`; depth 2–3 paths `a.B.C.D` (after guarding `a` and `a.B`) and `a.B.C.D.E` (after guarding `a`, `a.B`, `a.B.C`) (`NG002`, `-strict`); `if _, ok := m[k]; !ok { m[k] = &T{} }; m[k].N++` (`NG002`, `-strict`); index-var mutation invalidating guarded `items[i].X` (`NG004`, `default & -strict`); unstable `fn().X` after non-guarding `if fn() != nil` check (`NG004`, `default & -strict`); unstable `fn().X` with no prior check (`NG001`, `-strict`); field-aliasing write `y.f = nil` invalidating guarded `x.f` (`NG004`, `default & -strict`); slice-element write `items[j] = nil` invalidating guarded `items[i]` (`NG004`, `default & -strict`); whole-struct write `*x = T{}` / `x = T{}` invalidating guarded `x.f` (`NG004`, `default & -strict`); address-taken write via `&p` / `&x.f` invalidating prior guard on exported param (`NG004`, `default & -strict`); promoted embedded `*T` access via `Selection.Index()` + `Indirect()`: unguarded outer pointer struct `s.InnerField` emits **1** `NG001` targeting `s` `(default & -strict)`, guarded outer pointer struct with unguarded embedded `*T` `s.InnerField` emits **1** `NG002` reporting target path `s.Inner` at `s.InnerField` `(default & -strict)`, non-pointer struct with unguarded embedded `*T` `s.InnerField` / promoted value-receiver `s.ValMethod()` / promoted pointer-receiver `s.PtrMethod()` (`NG002`, `default & -strict` on exported param / local nil-evidence; `-strict` on non-exported/receiver base); value-receiver method value `f := p.ValMethod` (`NG001`, `default & -strict`); `&p.Field`, `p[i]`/`p[i:j]` on `*[N]T`, `for i, v := range p` on `*[N]T` with `N > 0`, and `for i, _ := range p.Arr` / `for i, _ := range *p` (Go 1.25–1.27 `gc` runtime panic) (`NG001`, `default & -strict`); closure over mutated or address-taken captured exported local pointer after outer guard (`NG001`, not `NG004` — innermost `FuncLit` scope, `default & -strict`); closure over exported field path `req.User` after outer guard on `req` and `req.User` (`NG002`, not `NG004` — innermost `FuncLit` scope, `default & -strict`); failed closure inheritance on default-trusted unexported param / checked `(..., error)` result (`NG001`, `-strict`) and receiver field `s.db` after guarding `s` (`NG002`, `-strict`); nil-reassigned package var (`NG001`, `default & -strict`); nil-map write `m[k] = v`, `m[k]++` on local/exported map (`NG003`, `default & -strict`). |
| **`policy`** | Unexported param without local nil-evidence `(default)`; `FuncLit` param without local nil-evidence `(default)`; uninitialized package var `var db *sql.DB` without local nil-evidence `(default)`; depth-1+ path rooted at non-exported base (`cfg, err := load(); if err != nil { return }; _ = cfg.DB.Host`) `(default)`; pointer receiver, `s.db`, `s.db.Ping()`, and `s.cache[k] = v` inside method body `(default)`; unexported/`FuncLit` map params, uninitialized package-level maps, and single-result map returns `(default)`; `(..., error)` (2- and 3-result calls) after `err == nil` `(default & -strict)`; `v, ok := m[k]` (on `ok == true`), `if _, ok := m[k]; !ok { m[k] = &T{} }; m[k].N++`, `v, ok := x.(*T)` (on `ok == true`), single-value `v := x.(*T)`, single-type `case *T:`, channel receives `p := <-ch`, multi-result non-error calls `p, ok := lookup()`, range elements, single-result calls `(default)`; default-fallback reassignment clearing prior guard-based nil-evidence (`if c == nil { c = defaultConfig() }; _ = c.X`) `(default)`; failed closure inheritance on default-trusted unexported param or receiver field `s.db` `(default)`; indirect-write nil-evidence downgrade: `errgroup` closure init (`var u *User; g.Go(func() error { u, err = fetch(); return err }); ...; _ = u.Name`) and address-passed init (`var cfg Config; json.Unmarshal(b, &cfg); _ = cfg.DB.Host`; `var u *User; initUser(&u); _ = u.Name`) `(default)`; default `trusted-types` (`*http.Request` + `r.URL`, `*testing.T/B/F`, `TestMain(m *testing.M)`, `b.RunParallel(func(pb *testing.PB) { ... })`) & custom `trusted-types` `(default & -strict)`; `aws.String`/`Int32`/`Int64`/`Bool`/`Float32`/`Float64`/`Time` & `k8s.io/utils/ptr.To` `(default & -strict)`. | Exported param `req.Name` (`NG001`, `default & -strict`) & exported method on unexported type `func (s *server) Handle(p *T)` (`NG001`, `default & -strict`); 1 field hop after guarding `req`: `req.User.Name` (`NG002`, `default & -strict`); local copy from unguarded exported depth-1 path after guarding `req`: `u := req.User; _ = u.Name` (`NG001`, `default & -strict`); 1 index hop from exported slice param: `items[i].Name` (`NG002`, `default & -strict`); exported map param `m[k] = v` (`NG003`, `default & -strict`) & 1 field hop after guarding `req`: `req.Headers[k] = v` (`NG003`, `default & -strict`); unexported param (`NG001`, `-strict`), `FuncLit` param (`NG001`, `-strict`), and uninitialized package var `var db *sql.DB` (`NG001`, `-strict`); depth-1+ path rooted at non-exported base (`cfg, err := load(); if err != nil { return }; _ = cfg.DB.Host` -> `NG002`, `-strict`); `package main` local nil-evidence: `var p *T` (`NG001`, `default & -strict`), zero-value/omitted struct pointer field (`var cfg Config; _ = cfg.DB.Host`, `cfg := &Config{}; _ = cfg.DB.Host` -> `NG002`, `default & -strict`), direct `m[k].X` (`NG002`, `default & -strict`), single-value map lookup `v := m[k]; _ = v.X` (`NG001`, `default & -strict`), unchecked `ok` / `ok == false` on `v, ok := m[k]` and `v, ok := x.(*T)` (`NG001`, `default & -strict`), `v, _ := x.(*T)` (`NG001`, `default & -strict`), deref before `err != nil` on 2- and 3-result calls (`NG001`, `default & -strict`), nil-map write on local/omitted-field map (`NG003`, `default & -strict`); local nil-evidence overriding `trusted-types`: `req, _ := http.NewRequest(...); req.Header.Set(...)` (`NG001`, `default & -strict`) and `var r *http.Request; _ = r.URL` (`NG001`, `default & -strict`); call-site unguarded method call on depth-0 tracked base `p.Method()` (`NG001`, `default & -strict`) and depth-1 `req.User.Save()` after guarding `req` (`NG002`, `default & -strict`); `-strict`-only pointer origins: `v, ok := m[k]` (`NG001`, `-strict`), `v, ok := x.(*T)` (`NG001`, `-strict`), single-value `v := x.(*T)` (`NG001`, `-strict`), single-type `case *T:` (`NG001`, `-strict`), channel receive `p := <-ch` (`NG001`, `-strict`), multi-result non-error call `p, ok := lookup()` (`NG001`, `-strict`), range elements (`NG001`, `-strict`), single-result calls (`NG001`, `-strict`), default-fallback reassignment `if c == nil { c = defaultConfig() }; _ = c.X` (`NG004`, `-strict`), indirect-write downgraded locals (`errgroup` closure init / `initUser(&u)` -> `NG001`, `-strict`; `json.Unmarshal(b, &cfg); _ = cfg.DB.Host` -> `NG002`, `-strict`), receiver `s` (`NG001`, `-strict`), receiver field `s.db.Ping()` after guarding `s` (`NG002`, `-strict`); `-strict`-only map writes: receiver map write `s.cache[k] = v` after guarding `s` (`NG003`, `-strict`), unexported/`FuncLit` map params (`NG003`, `-strict`), uninitialized package-level maps (`NG003`, `-strict`), and single-result map returns (`NG003`, `-strict`); Protobuf `msg.GetSub().Field` after guarding `msg` (`NG001`, `-strict`); diagnostic message contract regex checks (target, origin, gap incl. hedged `NG004` phrasing, actionable advice) `(default & -strict)`. |
| **`summary` (optional)** | Call site invoking an in-package self-guarding pointer-receiver method (`if s == nil { return }`) skipped `(default & -strict)`; call to an in-package single-result function with an ordinary `defer` (e.g., `defer mu.Unlock()`, no `recover()` and no reachable `nil` return) trusted `(default)`. | Call to an in-package single-result function with a reachable `return nil` (or zero-value pointer return) flagged (`NG001`, `default & -strict`); call to an in-package single-result function with a `defer` invoking `recover()` flagged (`NG001`, `default & -strict`). |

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
   Register `github.com/HMetcalfeW/nilguard/golangci` via `golangci-lint`'s v2 `plugin-module-register` (`LoadModeTypesInfo`) and build with `golangci-lint custom`. This replaces `v0.1.0`'s legacy `make plugin` artifact (`-buildmode=plugin` in `plugin/main.go`), which was Linux-only in this repository's release setup (Go's `-buildmode=plugin` itself supports Linux, macOS, and FreeBSD, but requires exact Go toolchain and dependency version matching between host and plugin).

### `v0.2.0` Release Gates

All five gates must pass before tagging `v0.2.0`:

1. **Zero factually wrong claims:** `0` false positives (factually wrong findings as defined in Section 2; known `v0.2.0` intraprocedural limitations such as unrecognized custom no-return wrappers are tracked separately via hedged `NG004` diagnostics and Gate 5 suppression density) across test fixtures and corpus evaluation.
2. **Zero default-mode findings on `nilguard` itself:** Running `nilguard ./...` in default mode against this repository produces `0` diagnostics.
3. **Zero corpus crashes:** `0` panics, type-checker errors, or analyzer failures across the pinned multi-repository Go corpus.
4. **Automated guard-deletion recall in `-strict`:** Programmatically deleting real `if p == nil { return ... }` guards across the corpus and confirming `-strict` mode reports every deleted guard that **solely dominates an in-scope dereference (or tracked method call / nil-map write) of a `-strict`-untrusted origin** — explicitly excluding from the recall denominator: any `-strict`-trusted origin from Section 3 (`(..., error)` results already covered by `err == nil`, `errors.As`/`errors.AsType` `true`-branch targets, local non-nil origins including `&p.Field`/`&items[i]` results, initialized package vars without nil/unknown reassignment, `trusted-types` without local nil-evidence, built-in non-nil constructors, and safe local-var closure inheritance), pass-only uses (`fn(p)`) or non-panicking operations (including pointer-receiver method values), paths past the depth cap (dereferenced pointer depth >3), pointers still covered by another dominating guard or reassigned to a guaranteed non-nil value before use, and any deleted guard whose sole protected dereference is masked by Section 5's left-to-right chain deduplication on an unguarded outer prefix in the same expression (e.g., deleting `if s.db == nil { return }` when `-strict` already flags unguarded `s` on `s.db.Ping()`) or by post-report non-nil propagation from an earlier unguarded dereference of the same path (the recall harness excludes prefix-masked and pre-deref-masked guards from the denominator).
5. **Maintainer acceptance & suppression check:** Hand-labeling 100 default-mode findings sampled from the corpus achieves **>= 70% maintainer acceptance**, while tracking `//nolint:nilguard` suppressions per KLOC to verify the default policy does not induce excessive suppression churn.
