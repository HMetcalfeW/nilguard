package analyzer

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"go/version"
	"runtime"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
)

func TestErrorsAsTypeSimulated(t *testing.T) {
	// Exercise errors.AsType[E](err) in a Go-version-independent way using an
	// in-memory "errors" package so Go 1.25 CI covers the exact errors.AsType
	// link resolution code paths in both default and -strict modes.
	fset := token.NewFileSet()
	errSrc := `package errors
func AsType[E error](err error) (E, bool) { var zero E; return zero, false }
`
	errFile, err := parser.ParseFile(fset, "errors.go", errSrc, 0)
	if err != nil {
		t.Fatalf("parse synthetic errors: %v", err)
	}
	errPkg, err := (&types.Config{}).Check("errors", fset, []*ast.File{errFile}, nil)
	if err != nil {
		t.Fatalf("typecheck synthetic errors: %v", err)
	}

	userSrc := `package useastype

import "errors"

type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func okDirect(err error) {
	if e, ok := errors.AsType[*MyErr](err); ok {
		_ = e.Msg
	}
}

func okEdgeReassign(err error) {
	e, ok := errors.AsType[*MyErr](err)
	if !ok {
		e = &MyErr{Msg: "fallback"}
	}
	_ = e.Msg
}

func badBlankOk(err error) {
	e, _ := errors.AsType[*MyErr](err)
	_ = e.Msg
}

func badUseBeforeOk(err error) {
	e, ok := errors.AsType[*MyErr](err)
	_ = e.Msg
	if ok {
		_ = e.Msg
	}
}

func badFalseBranch(err error) {
	if e, ok := errors.AsType[*MyErr](err); !ok {
		_ = e.Msg
	}
}

func okShortCircuit(err error) bool {
	if e, ok := errors.AsType[*MyErr](err); ok && e.Msg != "" {
		return true
	}
	return false
}

func badShortCircuitNotOk(err error) bool {
	if e, ok := errors.AsType[*MyErr](err); !ok && e.Msg != "" {
		return true
	}
	return false
}

func okIIFEForward(err error) {
	func(e *MyErr, ok bool) {
		if ok {
			_ = e.Msg
		}
	}(errors.AsType[*MyErr](err))
}

func badIIFEForwardUnchecked(err error) {
	func(e *MyErr, ok bool) {
		_ = e.Msg
		_ = ok
	}(errors.AsType[*MyErr](err))
}
`
	userFile, err := parser.ParseFile(fset, "use.go", userSrc, parser.ParseComments)
	if err != nil {
		t.Fatalf("parse userSrc: %v", err)
	}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	imp := mapImporter{pkgs: map[string]*types.Package{"errors": errPkg}, fallback: importer.Default()}
	pkg, err := (&types.Config{Importer: imp}).Check("useastype", fset, []*ast.File{userFile}, info)
	if err != nil {
		t.Fatalf("typecheck userSrc: %v", err)
	}

	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			a := NewAnalyzer(Config{Strict: strict})
			var diags []analysis.Diagnostic
			pass := &analysis.Pass{
				Analyzer:  a,
				Fset:      fset,
				Files:     []*ast.File{userFile},
				Pkg:       pkg,
				TypesInfo: info,
				ResultOf: map[*analysis.Analyzer]any{
					inspect.Analyzer: inspector.New([]*ast.File{userFile}),
				},
				Report: func(d analysis.Diagnostic) {
					diags = append(diags, d)
				},
			}
			if _, err := a.Run(pass); err != nil {
				t.Fatalf("Run: %v", err)
			}
			if len(diags) != 5 {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want 5", strict, len(diags), diags)
			}
			for _, d := range diags {
				if d.Category != CategoryUnguardedPointer {
					t.Errorf("strict=%v: diag %q category = %q, want %q", strict, d.Message, d.Category, CategoryUnguardedPointer)
				}
			}
		})
	}
}

func TestFlowEdgeCasesAndExpressions(t *testing.T) {
	// Exercise additional Go constructs (defer, go, inc/dec, send, slice,
	// index, type-expr conversions, vendor path stripping, nil-safety guards,
	// method expressions on testify Assertions, deeply nested branches, etc.).
	src := `package edge

type S struct {
	X    int
	Flag bool
	Next *S
}

func (s *S) Close() {}

func noTrackedUses(x int) int {
	return x + 1
}

func deferAndGoAndIncDec(p, q *S, ch chan int) {
	defer p.Close() // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	go q.Close()    // want "unguarded use of (pointer|non-stable expression) \"q\""
	if p != nil {
		p.X++
		ch <- p.X
		var m = map[string]*S{"a": p}
		_ = m
		var m2 = make(map[string]*S)
		_ = m2
		sl := []int{1, 2, 3}
		_ = sl[p.X:p.X:p.X]
		_ = (*p).X
		_ = p.Next
	}
}

func parallelSwapErrKill() {
	p, err := makePair()
	p, err = p, makeErr()
	if err != nil {
		return
	}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func valueSpecZeroAndMulti() {
	var p *S
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	var q, err = makePair()
	if err != nil {
		return
	}
	_ = q.X
}

func compoundAssignDeref(p *S) {
	p.X += 1 // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func condExprForms(p *S, x int, flagCh <-chan bool) {
	if !(x > 0) && (p != nil) {
		_ = p.X
	}
	if true == (p != nil) {
		_ = p.X
	}
	if <-flagCh {
		_ = x
	}
	if p != nil {
		if p.Flag {
			_ = p.X
		}
	}
	_ = genericTwo[int, *S](0, p)
}

func genericTwo[A, B any](a A, b B) B { return b }

func makePair() (*S, error) { return &S{}, nil }
func makeErr() error        { return nil }
`
	dir := writeTestFiles(t, map[string]string{"edge/edge.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), "edge")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	if got := len(results[0].Diagnostics); got != 5 {
		t.Fatalf("got %d diagnostics, want 5", got)
	}
}

func TestParallelAndSwitchEdgeCases(t *testing.T) {
	tests := []struct {
		name string
		src  string
	}{
		{
			name: "monotone ok link in loop and pre-initialized errors.As",
			src: `package loopok

import "errors"

type S struct{ X int }
type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}
func getPtr() *S { return nil }

func loopOkMonotone(flag bool) {
	p := &S{}
	for i := 0; i < 3; i++ {
		ok := p != nil
		if flag {
		}
		if ok {
			_ = p.X
		}
		p = getPtr()
	}
}

func preInitErrorsAs(err error) {
	target := &MyErr{}
	ok := errors.As(err, &target)
	if ok {
		_ = target.Msg
	}
}

func preInitErrorsAsOutsideIf(err error) {
	target := &MyErr{}
	ok := errors.As(err, &target)
	_ = ok
	_ = target.Msg
}

func preInitErrorsAsFalseBranch(err error) {
	target := &MyErr{}
	if !errors.As(err, &target) {
		_ = target.Msg
	}
}
`,
		},
		{
			name: "parallel and duplicate assignments cannot resurrect killed facts",
			src: `package parallelassign

type S struct{ X int }
func getPtr() *S          { return nil }
func open() (*S, error)   { return &S{}, nil }
func resetInt(p **S) int {
	if p != nil {
		*p = nil
	}
	return 0
}
func clearErr(e *error) int {
	if e != nil {
		*e = nil
	}
	return 0
}

func parallelOverwriteInvalidatesOk(p *S) {
	p, ok := getPtr(), p != nil
	if ok {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func parallelOverwriteInvalidatesExistingOk(p *S) {
	ok := p != nil
	p, ok = getPtr(), ok
	if ok {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func parallelAddrTakenInvalidatesCopy() {
	p := &S{}
	_, q := resetInt(&p), p
	_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
}

func parallelAddrTakenInvalidatesErrLink() {
	res, err := open()
	_, q := clearErr(&err), res
	if err != nil {
		return
	}
	_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
}

func duplicateLhsClearsEarlierNonNil() {
	var p *S
	p, p = &S{}, nil
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func duplicateLhsLastSlotNonNilIsSafe() {
	var p *S
	p, p = nil, &S{}
	_ = p.X
}

func parallelAddrTakenOtherSlotInvalidatesOk() {
	p := &S{}
	_, ok := resetInt(&p), p != nil
	if ok {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`,
		},
		{
			name: "addr-taken kills in cond, switch case, compound assign, incdec, and LHS",
			src: `package addrtakenkills

type S struct{ X int }
func resetErr(p **S) error {
	if p != nil {
		*p = nil
	}
	return nil
}
func resetInt(p **S) int {
	if p != nil {
		*p = nil
	}
	return 0
}

func condEqlErr(p *S) {
	if p == nil {
		return
	}
	if resetErr(&p) == nil {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func condEqlInt(p *S) {
	if p == nil {
		return
	}
	if resetInt(&p) == 0 {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func condRelOp(p *S) {
	if p == nil {
		return
	}
	if resetInt(&p) > 0 {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func switchCaseAddrTaken(p *S, x int) {
	if p == nil {
		return
	}
	switch x {
	case resetInt(&p):
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	default:
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func compoundAssignAddrTaken(p *S) {
	if p == nil {
		return
	}
	x := 1
	x += resetInt(&p)
	_ = x
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func incDecAndLhsAddrTaken(p *S) {
	if p == nil {
		return
	}
	arr := []int{0, 1}
	arr[resetInt(&p)]++
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func rangeAndSelectLhsAddrTaken(p *S, ch <-chan int) {
	if p == nil {
		return
	}
	arr := []int{0, 1}
	for arr[resetInt(&p)] = range arr {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if p == nil {
		return
	}
	select {
	case arr[resetInt(&p)] = <-ch:
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`,
		},
		{
			name: "self-linked error pointer is not treated as non-nil when nil",
			src: `package selflinkederr

type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}
func openErrPtr() (*MyErr, *MyErr) { return nil, nil }

func selfLinkedErrorPtr() {
	var e *MyErr
	e, e = openErrPtr()
	if e == nil {
		_ = e.Msg // want "unguarded (use of (pointer|path)|write to map) \"e\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`,
		},
		{
			name: "converted pointer deref and dot-imported unsafe",
			src: `package convertedptr

import . "unsafe"

type S struct{ X int }
type NamedSPtr *S
type NamedIntPtr *int

func convertedPtrUnguarded(p NamedSPtr, ip NamedIntPtr) {
	_ = (*S)(p).X   // want "unguarded use of (pointer|non-stable expression) \"p\""
	_ = *(*int)(ip) // want "unguarded use of (pointer|non-stable expression) \"ip\""
}

func convertedPtrGuarded(p NamedSPtr, ip NamedIntPtr) {
	if p != nil {
		_ = (*S)(p).X
	}
	if ip != nil {
		_ = *(*int)(ip)
	}
}

func dotImportUnsafeSafe(p *S) {
	_ = Sizeof(*p)
	_ = Alignof(*p)
	_ = Offsetof(p.X)
}
`,
		},
		{
			name: "condIn pre-kill in parallel bool assignment",
			src: `package parallelbool

type S struct{ X int }
func open() (*S, error) { return &S{}, nil }
func clearErr(e *error) int {
	if e != nil {
		*e = nil
	}
	return 0
}
func resetInt(p **S) int {
	if p != nil {
		*p = nil
	}
	return 0
}
func setTrue(b *bool) int {
	if b != nil {
		*b = true
	}
	return 0
}

func parallelClearErrBreaksErrEqNil() {
	res, err := open()
	_, ok := clearErr(&err), err == nil
	if ok {
		_ = res.X // want "unguarded use of (pointer|non-stable expression) \"res\""
	}
}

func parallelResetQBreaksPtrEq(p *S) {
	q := &S{}
	_, ok := resetInt(&q), p == q
	if ok {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
}

func parallelSetTrueBreaksOkIdent(p *S) {
	ok := p != nil
	_, ok2 := setTrue(&ok), ok
	if ok2 {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`,
		},
		{
			name: "tagged switch skips tag refinement after case mutates tag",
			src: `package switchtagmut

type S struct{ X int }
func resetPtr(p **S) *S {
	if p != nil {
		*p = nil
	}
	return nil
}

func switchTagMutatedBeforeNilCase(p *S) {
	switch p {
	case resetPtr(&p):
		return
	case nil:
		return
	default:
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func switchTagMutatedAfterNilCase(p *S) {
	switch p {
	case nil:
		return
	case resetPtr(&p):
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	default:
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func switchTagUnmutatedSafe(p *S) {
	switch p {
	case nil:
		return
	default:
		_ = p.X
	}
}
`,
		},
		{
			name: "pointer-only conversion unwrapping in nil checks rejects interfaces",
			src: `package ptrconvunwrap

import "unsafe"

type S struct{ X int }
type NamedSPtr *S
type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func convertedPtrNilCheckGuarded(p NamedSPtr, q *S) {
	if (*S)(p) != nil {
		_ = (*S)(p).X
	}
	if unsafe.Pointer(q) != nil {
		_ = q.X
	}
	if (*S)(p) == nil {
		return
	}
	_ = (*S)(p).X
}

func convertedPtrNilCheckNoExit(p NamedSPtr) {
	if (*S)(p) == nil {
		_ = "no exit"
	}
	_ = (*S)(p).X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func interfaceConversionNotUnwrapped(e *MyErr, p *S) {
	if error(e) != nil {
		_ = e.Msg // want "unguarded use of (pointer|non-stable expression) \"e\""
	}
	if any(p) != nil {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
}

func switchInterfaceConversionNotUnwrapped(e *MyErr) {
	switch error(e) {
	case nil:
		return
	default:
		_ = e.Msg // want "unguarded use of (pointer|non-stable expression) \"e\""
	}
}
`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			runFlowPackage(t, map[string]string{"edge/edge.go": tc.src}, "edge", Config{Strict: true})
		})
	}
}

func TestErrOkLinksSurviveMerge(t *testing.T) {
	src := `package mergeok

type S struct{ X int }

func open() (*S, error) { return &S{}, nil }
func logErr(_ error)    {}
func logNil()           {}

func doubleErrSafe() {
	res, err := open()
	if err != nil {
		logErr(err)
	}
	if err != nil {
		return
	}
	_ = res.X
}

func doubleErrCompoundSafe(verbose bool) {
	res, err := open()
	if err != nil && verbose {
		logErr(err)
	}
	if err != nil {
		return
	}
	_ = res.X
}

func retryConstSafe() {
	var p *S
	var err error
	for i := 0; i < 3; i++ {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X
}

func retryConstReversedBoundSafe() {
	var p *S
	var err error
	for i := 0; 3 > i; i++ {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X
}

func retryRangeConstIntSafe() {
	var p *S
	var err error
	for range 3 {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X
}

func retryRangeConstIntWithKeySafe() {
	var p *S
	var err error
	for i := range 3 {
		_ = i
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X
}

func retryWhileErrSafe() {
	p, err := open()
	for i := 0; i < 3 && err != nil; i++ {
		p, err = open()
	}
	if err != nil {
		return
	}
	_ = p.X
}

func doubleOkSafe(x any) {
	v, ok := x.(*S)
	if !ok {
		logNil()
	}
	if ok {
		_ = v.X
	}
}

func retryDynamicBoundUnsafe(n int) {
	var p *S
	var err error
	for i := 0; i < n; i++ {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func retryZeroBoundUnsafe() {
	var p *S
	var err error
	for i := 0; i < 0; i++ {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func retryRangeZeroUnsafe() {
	var p *S
	var err error
	for range 0 {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func retryRangeDynamicUnsafe(n int) {
	var p *S
	var err error
	for range n {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func retrySkipContinueUnsafe(skip bool) {
	var p *S
	var err error
	for i := 0; i < 3; i++ {
		if skip {
			continue
		}
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func doubleErrClearedUnsafe() {
	res, err := open()
	if err != nil {
		err = nil
	}
	if err != nil {
		return
	}
	_ = res.X // want "unguarded use of (pointer|non-stable expression) \"res\""
}

func doubleOkMutatedUnsafe(x any) {
	v, ok := x.(*S)
	if !ok {
		ok = true
	}
	if ok {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}
}
`
	dir := writeTestFiles(t, map[string]string{"mergeok/mergeok.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "mergeok")
	if len(results) != 1 || len(results[0].Diagnostics) != 7 {
		t.Fatalf("got diagnostics %+v, want 7", results[0].Diagnostics)
	}
	for _, d := range results[0].Diagnostics {
		if d.Category != CategoryUnguardedPointer {
			t.Errorf("diag %q category = %q, want %q", d.Message, d.Category, CategoryUnguardedPointer)
		}
	}
}

func TestAddrOfNonNilOrigins(t *testing.T) {
	files := map[string]string{
		"config/config.go": `package config

type TLS struct {
	Enabled bool
}

type Server struct {
	TLS TLS
}

var Default = Server{TLS: TLS{Enabled: true}}
`,
		"usecfg/usecfg.go": `package usecfg

import "config"

func addrPkgVarSafe() {
	c := &config.Default
	_ = c.TLS.Enabled
}

func guardedFieldAddrSafe(cfg *config.Server) {
	if cfg == nil {
		return
	}
	t := &cfg.TLS
	_ = t.Enabled
}

func UnguardedFieldAddrFlagsBaseNotResult(cfg *config.Server) {
	t := &cfg.TLS // want "unguarded use of (pointer|non-stable expression) \"cfg\""
	_ = t.Enabled
}
`,
	}
	dir := writeTestFiles(t, files)
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "usecfg")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 1 {
		t.Fatalf("got %d diagnostics (%+v), want 1", len(diags), diags)
	}
	if diags[0].Category != CategoryUnguardedPointer {
		t.Errorf("category = %q, want %q", diags[0].Category, CategoryUnguardedPointer)
	}
}

func TestBoolConstAndPtrNeqConditions(t *testing.T) {
	src := `package condforms

import "errors"

type S struct{ X int }
type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func errorsAsEqFalseSafe(err error) {
	var target *MyErr
	if errors.As(err, &target) == false {
		return
	}
	_ = target.Msg
}

func errorsAsNeqTrueSafe(err error) {
	var target *MyErr
	if errors.As(err, &target) != true {
		return
	}
	_ = target.Msg
}

func parenNilEqTrueSafe(p *S) {
	if (p != nil) == true {
		_ = p.X
	}
	if (p == nil) != true {
		_ = p.X
	}
}

func switchTrueAndFalseSafe(p *S, err error) {
	switch true {
	case p != nil:
		_ = p.X
	}
	switch false {
	case p == nil:
		_ = p.X
	}
	switch p != nil {
	case true:
		_ = p.X
	}
	var target *MyErr
	switch true {
	case errors.As(err, &target):
		_ = target.Msg
	}
}

func ptrNeqKnownSafe(p, q *S) {
	known := &S{}
	if p != known {
		return
	}
	_ = p.X

	if known != q {
		return
	}
	_ = q.X
}

func errorsAsEqFalseTrueBranchUnsafe(err error) {
	var target *MyErr
	if errors.As(err, &target) == false {
		_ = target.Msg // want "unguarded use of (pointer|non-stable expression) \"target\""
	}
}

func switchTrueOutsideErrorsAsUnsafe(err error) {
	var target *MyErr
	switch true {
	case errors.As(err, &target):
		_ = target.Msg
	}
	_ = target.Msg // want "unguarded use of (pointer|non-stable expression) \"target\""
}

func ptrNeqKnownTrueBranchUnsafe(p *S) {
	known := &S{}
	if p != known {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
}
`
	runFlowPackage(t, map[string]string{"condforms/condforms.go": src}, "condforms", Config{Strict: true})
}

func TestNegativeBoolAlias(t *testing.T) {
	src := `package negalias

type S struct{ X int }

func open() (*S, error) { return &S{}, nil }
func getPtr() *S        { return nil }
func logNil()           {}

func missingEarlyReturnSafe(p *S) {
	missing := p == nil
	if missing {
		return
	}
	_ = p.X
}

func missingNegatedSafe(p *S) {
	missing := p == nil
	if !missing {
		_ = p.X
	}
}

func missingCopyAliasSafe(p *S) {
	missing := p == nil
	q := p
	if missing {
		return
	}
	_ = q.X
}

func missingDoubleCheckSafe(p *S) {
	missing := p == nil
	if missing {
		logNil()
	}
	if missing {
		return
	}
	_ = p.X
}

func missingErrAliasSafe() {
	res, err := open()
	hasErr := err != nil
	if hasErr {
		return
	}
	_ = res.X
}

func missingTrueBranchUnsafe(p *S) {
	missing := p == nil
	if missing {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func missingReassignedUnsafe(p *S) {
	missing := p == nil
	p = getPtr()
	if missing {
		return
	}
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}
`
	dir := writeTestFiles(t, map[string]string{"negalias/negalias.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), "negalias")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 2 {
		t.Fatalf("got %d diagnostics (%+v), want 2", len(diags), diags)
	}
	for _, d := range diags {
		if d.Category != CategoryIncompleteGuard {
			t.Errorf("diag %q category = %q, want %q", d.Message, d.Category, CategoryIncompleteGuard)
		}
	}
}

func TestPostReportDedup(t *testing.T) {
	src := `package dedup

type S struct {
	X    int
	Y    int
	Z    int
	Next *S
}

func getPtr() *S { return nil }

func twoUnguardedUsesEmitOnce(p *S) {
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	_ = p.Y
	_ = p.X + p.Y
}

func crossBlockDominatingDerefEmitsOnce(p *S) int {
	if p.X > 0 { // want "unguarded use of (pointer|non-stable expression) \"p\""
		return p.X
	}
	return -p.X
}

func nonDominatingBranchStillReportsMerge(p *S, cond bool) {
	if cond {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
	_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func bothBranchesReportDominatesMerge(p *S, cond bool) {
	if cond {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	} else {
		_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
	_ = p.Z
}

func branchKillInvalidatesCrossBlockDedup(p *S, cond bool) {
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	if cond {
		p = getPtr()
	}
	_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func nolintInlineDoesNotSuppressNextUse(p *S) {
	_ = p.X //nolint:nilguard
	_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func nolintStandaloneDoesNotSuppressLaterUse(p *S) {
	//nolint:nilguard
	_ = p.X
	_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func nolintDoesNotSuppressDownstreamBlocks(p *S, cond bool) {
	_ = p.X //nolint:nilguard
	if cond {
		_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
	_ = p.Z // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func nolintInOneBranchDoesNotDominateMerge(p *S, cond bool) {
	if cond {
		_ = p.X //nolint:nilguard
	} else {
		_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
	_ = p.Z // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func reassignAfterReportFlagsAgain(p *S) {
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	p = p.Next
	_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func shortCircuitPropagatesUnconditionalLHSOnly(p, q *S) {
	_ = p.X > 0 && q.X > 0 // want "unguarded use of (pointer|non-stable expression) \"p\"" "unguarded use of (pointer|non-stable expression) \"q\""
	_ = p.Y
	_ = q.Y // want "unguarded use of (pointer|non-stable expression) \"q\""
}
`
	dir := writeTestFiles(t, map[string]string{"dedup/dedup.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), "dedup")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 19 {
		t.Fatalf("got %d diagnostics (%+v), want 19", len(diags), diags)
	}
	for _, d := range diags {
		if d.Category != CategoryUnguardedPointer {
			t.Errorf("diag %q category = %q, want %q", d.Message, d.Category, CategoryUnguardedPointer)
		}
	}

	t.Run("DisableNoLint emits nolint line without suppressing subsequent use", func(t *testing.T) {
		pluginSrc := `package dedupplugin

type S struct {
	X int
	Y int
	Z int
}

func inlineNoLintStillReportsNextUse(p *S) {
	_ = p.X //nolint:nilguard // want "unguarded use of (pointer|non-stable expression) \"p\""
	_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
	_ = p.Z
}

func standaloneNoLintStillReportsDownstream(p *S, cond bool) {
	//nolint:nilguard
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	if cond {
		_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
	_ = p.Z // want "unguarded use of (pointer|non-stable expression) \"p\""
}
`
		pluginDir := writeTestFiles(t, map[string]string{"dedupplugin/dedupplugin.go": pluginSrc})
		pluginRes := analysistest.Run(t, pluginDir, NewAnalyzer(Config{DisableNoLint: true, Strict: true}), "dedupplugin")
		if len(pluginRes) != 1 {
			t.Fatalf("got %d results, want 1", len(pluginRes))
		}
		pluginDiags := pluginRes[0].Diagnostics
		if len(pluginDiags) != 5 {
			t.Fatalf("got %d diagnostics (%+v), want 5", len(pluginDiags), pluginDiags)
		}
		for _, d := range pluginDiags {
			if d.Category != CategoryUnguardedPointer {
				t.Errorf("diag %q category = %q, want %q", d.Message, d.Category, CategoryUnguardedPointer)
			}
		}
	})
}

func TestGo126NewExpr(t *testing.T) {
	if version.Compare(runtime.Version(), "go1.26") < 0 {
		t.Skipf("requires go1.26+, running %s", runtime.Version())
	}
	src := `package newexpr

type S struct{ X int }

func newExprNonNil() {
	p := new(42)
	_ = *p
	s := new(S{X: 1})
	_ = s.X
}

func NewExprArgDerefStillChecked(q *S) {
	p := new(q.X) // want "unguarded use of (pointer|non-stable expression) \"q\""
	_ = *p
}
`
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, map[string]string{"newexpr/newexpr.go": src})
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "newexpr")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			diags := results[0].Diagnostics
			if len(diags) != 1 {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want 1", strict, len(diags), diags)
			}
			if diags[0].Category != CategoryUnguardedPointer {
				t.Errorf("strict=%v: category = %q, want %q", strict, diags[0].Category, CategoryUnguardedPointer)
			}
		})
	}
}

func TestPreciseNG004AndMethodValueEdgeCases(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func New(_ TestingT) *Assertions               { return &Assertions{} }
func NotNil(_ TestingT, _ any, _ ...any)       {}
func Nil(_ TestingT, _ any, _ ...any)          {}
func Nilf(_ TestingT, _ any, _ string, _ ...any) {}
func True(_ TestingT, _ bool, _ ...any)        {}
func (*Assertions) Nil(_ any, _ ...any)        {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func New(_ TestingT) *Assertions                    { return &Assertions{} }
func NotNil(_ TestingT, _ any, _ ...any) bool       { return true }
func Nil(_ TestingT, _ any, _ ...any) bool          { return true }
func Nilf(_ TestingT, _ any, _ string, _ ...any) bool { return true }
func (*Assertions) Nil(_ any, _ ...any) bool        { return true }
`,
		"prec/prec.go": `package prec

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X    int
	Next *S
}

func (s *S) Method()   {}
func (s S) ValMethod() {}

func getPtr() *S          { return &S{} }
func useInt(_ int)        {}
func resetBool(_ **S) bool { return false }
func resetInt(_ **S) int  { return 0 }
func resetPtr(_ **S)      {}

func explicitDerefPtrMethodPropagates(p *S) {
	(*p).Method() // want "unguarded use of (pointer|non-stable expression) \"p\""
	_ = p.X
}

func nestedSelectorPtrMethodValueChecksOuter(p *S) {
	f := p.Next.Method // want "unguarded use of (pointer|non-stable expression) \"p\""
	_ = f
	_ = p.X
}

func selfReassignBeforeNilCheckIsNG001(p *S) {
	p = p.Next // want "unguarded use of (pointer|non-stable expression) \"p\""
	if p == nil {
		return
	}
	_ = p.X
}

func siblingBranchReassignBeforeNilCheckIsNG001(n *S, cond bool) {
	if cond {
		useInt(n.X) // want "unguarded use of (pointer|non-stable expression) \"n\""
	} else {
		n = getPtr()
		if n == nil {
			return
		}
	}
}

func siblingBranchSameValueNilCheckIsNG004(p *S, cond bool) {
	if cond {
		useInt(p.X) // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	} else {
		if p == nil {
			return
		}
	}
}

func sameNodePostUseCheckVsInterveningWrite(p, q *S) bool {
	a := p.X > 0 && p != nil // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	b := q.X > 0 && resetBool(&q) && q != nil // want "unguarded use of (pointer|non-stable expression) \"q\""
	return a || b
}

func requireAndAssertNilChecks(t *testing.T, p, q, r *S) {
	require.Nil(t, p)
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	if !assert.Nil(t, q) {
		_ = q.X
	}

	if assert.Nil(t, r) {
		_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func branchBothReassignBeforeNilCheckIsNG001(n *S, cond bool) {
	useInt(n.X) // want "unguarded use of (pointer|non-stable expression) \"n\""
	if cond {
		n = getPtr()
	} else {
		n = getPtr()
	}
	if n == nil {
		return
	}
}

func postUseInterveningRangeSelectValueSpecDeferSendGoIncDec(p, q, r, s, u, v, w *S, items []*S, ch chan int, pch <-chan *S) {
	useInt(p.X) // want "unguarded use of (pointer|non-stable expression) \"p\""
	for _, p = range items {
		if p == nil {
			return
		}
	}

	useInt(q.X) // want "unguarded use of (pointer|non-stable expression) \"q\""
	select {
	case q = <-pch:
		if q == nil {
			return
		}
	case ch <- resetInt(&r):
		_ = r
	}

	useInt(s.X) // want "unguarded use of (pointer|non-stable expression) \"s\""
	var _ = resetInt(&s)
	if s == nil {
		return
	}

	useInt(u.X) // want "unguarded use of (pointer|non-stable expression) \"u\""
	defer useInt(resetInt(&u))
	if u == nil {
		return
	}

	useInt(v.X) // want "unguarded use of (pointer|non-stable expression) \"v\""
	ch <- resetInt(&v)
	if v == nil {
		return
	}

	useInt(w.X) // want "unguarded use of (pointer|non-stable expression) \"w\""
	go resetPtr(&w)
	if w == nil {
		return
	}
}

func postUseInterveningIncDecAndRangeOverFunc(p, q *S) {
	useInt(p.X) // want "unguarded use of (pointer|non-stable expression) \"p\""
	arr := []int{0, 1}
	arr[resetInt(&p)]++
	if p == nil {
		return
	}

	useInt(q.X) // want "unguarded use of (pointer|non-stable expression) \"q\""
	seq := func(yield func() bool) {
		q = nil
		yield()
	}
	for range seq {
		if q == nil {
			return
		}
	}
}

func postUseTestifyAndSwitchChecksAreNG004(t *testing.T, p, q, r, s *S) {
	useInt(p.X) // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	require.NotNil(t, p)

	useInt(q.X) // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	require.True(t, q != nil)

	useInt(r.X) // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if assert.NotNil(t, r) {
		_ = r.X
	}

	useInt(s.X) // want "unguarded (use of (pointer|path)|write to map) \"s\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	switch {
	case s == nil:
		return
	}
}

func wrapperRangingOverClosureSliceKills() {
	var p *S
	var cbs []func()
	cbs = append(cbs, func() { p = nil })
	runAll := func() {
		for _, cb := range cbs {
			cb()
		}
	}
	p = &S{}
	runAll()
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func switchBoolTagClosureMutationAndSafeOrder(p, q *S) {
	clobber := func() bool {
		p = nil
		return false
	}
	switch p != nil {
	case clobber():
		return
	case true:
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	switch q != nil {
	case true:
		_ = q.X
	case resetBool(&q):
		return
	}
}
`,
	}
	runFlowPackage(t, files, "prec", Config{Strict: true})
}

func TestDefaultModePolicyTrustedRevocation(t *testing.T) {
	src := `package defrev

type S struct{ X int }

func mapOkRevokedOnNilBranch(m map[string]*S, k string) {
	if v, ok := m[k]; ok {
		if v == nil {
			_ = v.X // want "unguarded (use of (pointer|path)|write to map) \"v\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}
}

func typeSwitchRevokedOnNilBranch(x any) {
	switch v := x.(type) {
	case *S:
		if v == nil {
			_ = v.X // want "unguarded (use of (pointer|path)|write to map) \"v\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}
}

func typeAssertOkRevokedOnNilBranch(x any) {
	if v, ok := x.(*S); ok {
		if v == nil {
			_ = v.X // want "unguarded (use of (pointer|path)|write to map) \"v\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}
}
`
	dir := writeTestFiles(t, map[string]string{"defrev/defrev.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "defrev")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 3 {
		t.Fatalf("got %d diagnostics (%+v), want 3", len(diags), diags)
	}
	for i, d := range diags {
		if d.Category != CategoryIncompleteGuard {
			t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, CategoryIncompleteGuard)
		}
	}
}

func TestDefaultModeKnownNilBlocksMapOkPromotion(t *testing.T) {
	src := `package defkn

type S struct{ X int }

func mapOkBlockedByPriorNilCheck(m map[string]*S, k string) {
	v, ok := m[k]
	if v == nil {
		if ok {
			_ = v.X // want "unguarded (use of (pointer|path)|write to map) \"v\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}
}
`
	dir := writeTestFiles(t, map[string]string{"defkn/defkn.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "defkn")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 1 || diags[0].Category != CategoryIncompleteGuard {
		t.Fatalf("got diagnostics %+v, want 1 NG004", diags)
	}
}

func TestDisableNoLintPolicyTrustedDerefDoesNotUpgrade(t *testing.T) {
	src := `package plugup

type S struct{ X int }

func open() (*S, error) { return &S{}, nil }

func suppressedDerefDoesNotUpgradeInPluginMode() {
	res, err := open()
	if err != nil {
		return
	}
	_ = res.X //nolint:nilguard
	if res == nil {
		_ = res.X // want "unguarded (use of (pointer|path)|write to map) \"res\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`
	dir := writeTestFiles(t, map[string]string{"plugup/plugup.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(Config{DisableNoLint: true}), "plugup")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 1 || diags[0].Category != CategoryIncompleteGuard {
		t.Fatalf("got diagnostics %+v, want 1 NG004", diags)
	}
}

func TestUnsafePointerCopyDoesNotTransferProofsOrLinks(t *testing.T) {
	files := map[string]string{
		"unsafecopy/unsafecopy.go": `package unsafecopy

import "unsafe"

type S struct{ X int }
type U struct{ X int }
type NamedSPtr *S

func open() (*S, error) { return &S{}, nil }

func unsafePointerCopyDropsProofAndLinks(p *S) {
	if p != nil {
		q := (*U)(unsafe.Pointer(p))
		_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
	}

	res, err := open()
	q2 := (*U)(unsafe.Pointer(res))
	if err != nil {
		return
	}
	_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""

	if p != nil {
		func(q3 *U) {
			_ = q3.X // want "unguarded use of (pointer|non-stable expression) \"q3\""
		}((*U)(unsafe.Pointer(p)))
	}

	var v S
	q4 := (*U)(unsafe.Pointer(&v))
	_ = q4.X // want "unguarded use of (pointer|non-stable expression) \"q4\""

	q5 := (*U)(unsafe.Pointer(new(S)))
	_ = q5.X // want "unguarded use of (pointer|non-stable expression) \"q5\""
}

func unsafePointerNilCompareAndSafePointerCopyWork(p *S) {
	if unsafe.Pointer(p) != nil {
		_ = p.X
	}

	if p != nil {
		q := NamedSPtr(p)
		_ = q.X

		q2 := (*S)(p)
		_ = q2.X
	}

	var v S
	q3 := NamedSPtr(&v)
	_ = q3.X
}
`,
	}
	runFlowPackageBothModes(t, files, "unsafecopy")
}

func TestF109ErrorsAsCopyIsolation(t *testing.T) {
	files := map[string]string{
		"f109copy/f109copy.go": `package f109copy

import "errors"

type E struct {
	X int
}

func (e *E) Error() string {
	if e == nil {
		return ""
	}
	return "e"
}

func copyIsolationBad(err error) {
	var t *E
	old := t
	if errors.As(err, &t) {
		_ = old.X // want "unguarded use of (pointer|non-stable expression) \"old\""
	}
}

func targetItselfSafe(err error) {
	var t *E
	old := t
	_ = old
	if errors.As(err, &t) {
		_ = t.X
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "f109copy")
}
