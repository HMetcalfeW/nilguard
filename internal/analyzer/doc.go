// Package analyzer implements the core nilguard static analysis pass.
//
// # Policy Overview
//
// For each function (a top-level function declaration or a function literal),
// nilguard enforces the following rule:
//
//	If a pointer-typed variable identifier is used anywhere in the function body,
//	that same identifier must have at least one qualifying nil-check somewhere
//	in that function body. Nested function literals are treated as separate
//	functions and do not share checks or uses with their enclosing functions.
//
// A "use" is any of the following:
//
//   - Star dereference: *p
//   - Selector on a pointer base: p.Field
//   - Method call on a pointer base: p.Method()
//
// Type expressions such as *SPtr (where SPtr is a pointer type alias) are not
// treated as pointer value dereferences.
//
// A "qualifying nil-check" is any of:
//
//   - An if statement whose condition checks `p != nil` (using the predeclared
//     unshadowed nil), including compound conditions.
//   - An if statement whose condition checks `p == nil` and whose "then" branch
//     exits early via return, panic(...), break, continue, or goto.
//   - Two-value type assertions (`v, ok := x.(*T)`) and type switches.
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
// category, then message) and carry rule IDs via analysis.Diagnostic.Category
// (e.g. NG001). The Analyzer does not perform any I/O beyond reporting
// diagnostics through analysis.Pass.
package analyzer
