// Package analyzer implements the core nilguard static analysis pass.
//
// # Flow-Sensitive Engine
//
// For each function (a top-level function declaration or a function literal),
// nilguard performs an intraprocedural forward must-non-nil dataflow analysis
// over a control-flow graph constructed directly via
// golang.org/x/tools/go/cfg.New (avoiding ctrlflow.Analyzer fact-loading
// overhead). Functions with zero tracked pointer dereferences skip CFG
// construction entirely.
//
// A "use" is any dereference of a tracked pointer variable:
//
//   - Star dereference: *p
//   - Selector on a pointer base: p.Field or &p.Field
//   - Method call on a pointer base: p.Method()
//
// Type expressions such as *SPtr (where SPtr is a pointer type alias) and
// compile-time unsafe.Sizeof/Alignof/Offsetof arguments are not treated as
// pointer value dereferences. Pointer-constrained type parameters (e.g.
// [P ~*T]) are skipped safely; explicit *T pointers over type parameters are
// analyzed normally.
//
// Non-nil facts are established along dominating control-flow paths by:
//
//   - Nil comparisons with unshadowed nil (`p != nil`, `p == nil` with early
//     exit or reassignment), including short-circuit &&, ||, !, and switch
//     statements (both tagged and tagless).
//   - Local non-nil origins (`&T{}`, `&v`, `&pkg.Var`, `&p.Field`, `new(T)`,
//     Go 1.26 `new(expr)`, `require.New(t)`, `assert.New(t)`) and copy-alias
//     propagation (`q := p`).
//   - Branch-edge `err` and `ok` links: `(T, error)` returns on `err == nil`,
//     `errors.As(err, &target)` and Go 1.26 `errors.AsType[E](err)` on true
//     branches in all modes, boolean nil-guard aliases (`ok := p != nil`,
//     `missing := p == nil`), and comma-ok map lookups / type assertions /
//     single-type switches (`case *T:`) in default mode (flagged in -strict).
//   - Terminating calls (`panic`, `os.Exit`, `runtime.Goexit`, `log.Fatal*`,
//     `log.Panic*`, `(*log.Logger).Fatal*`, `(*log.Logger).Panic*`, and
//     `testing.TB` Fatal/FailNow/Skip methods).
//   - Testify `require.NotNil*` / `require.Nil*` / `require.NoError*` /
//     `require.True*` / `require.False*` post-call refinement and
//     `assert.NotNil*` / `assert.Nil*` / `assert.NoError*` / `assert.True*` /
//     `assert.False*` inside boolean conditions (both package functions and
//     `(*Assertions)` methods from `require.New` / `assert.New`).
//
// Statement uses are checked before assignment kills (`p = p.Next`), range loop
// variables are killed on range-body entry to prevent back-edge leaks, and
// select receive assignments kill their targets only inside the chosen case.
//
// # Configuration and Isolation
//
// Use NewAnalyzer(cfg) to create an *analysis.Analyzer with its own isolated
// Config and CLI flag set. Analyzer is a convenience default instance.
//
//   - Generated files (detected via ast.IsGenerated, excluding handwritten Go
//     code mapped via //line directives in cmd/cgo *.cgo1.go files) are skipped
//     by default unless Config.IncludeGenerated is true.
//   - Test files (*_test.go) are excluded when Config.ExcludeTests is true.
//   - Strict //nolint:nilguard directives are recognized inline, on the
//     standalone line immediately above a use, or on a function declaration /
//     function literal header. Setting Config.DisableNoLint disables built-in
//     suppression so host drivers such as golangci-lint (nolintlint) can manage
//     directives without reporting them unused.
//
// # Diagnostics
//
// Diagnostics are emitted in deterministic sorted order (by position, rule
// category, then message) and carry rule IDs via analysis.Diagnostic.Category:
//
//   - NG001 (CategoryUnguardedPointer): pointer used with no qualifying nil
//     check covering this value.
//   - NG004 (CategoryIncompleteGuard): pointer has a nil check that does not
//     dominate the dereference.
package analyzer
