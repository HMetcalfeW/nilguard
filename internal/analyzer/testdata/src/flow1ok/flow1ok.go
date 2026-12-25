package flow1ok

import (
	"errors"
	"log"
	"os"
	"runtime"
	"testing"
	"unsafe"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X    int
	Next *S
}

type NamedSPtr *S

type MyErr struct {
	Msg string
}

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func open() (*S, error)        { return &S{}, nil }
func openTwo() (*S, *S, error) { return &S{}, &S{}, nil }
func getPtr() *S               { return &S{} }

// --- Dominating guards & boolean algebra ---

func dominatingIfNotNil(p *S) {
	if p != nil {
		_ = p.X
	}
}

func dominatingIfNilReturn(p *S) {
	if p == nil {
		return
	}
	_ = p.X
}

func assignInNilBranchAndElse(p *S) {
	if p == nil {
		p = &S{}
	} else {
		_ = p.X
	}
	_ = p.X
}

func compoundAndGuard(p, q *S) {
	if p != nil && q != nil {
		_ = p.X
		_ = q.X
	}
}

func compoundAndShortCircuit(p *S) bool {
	return p != nil && p.X > 0
}

func compoundOrShortCircuit(p *S) bool {
	return p == nil || p.X == 0
}

func compoundOrEarlyReturn(p, q *S) {
	if p == nil || q == nil {
		return
	}
	_ = p.X
	_ = q.X
}

func negatedConditions(p, q *S) {
	if !(p == nil) {
		_ = p.X
	}
	if !(p == nil || q == nil) {
		_ = p.X
		_ = q.X
	}
}

func boolVarGuard(p *S) {
	ok := p != nil && p.X > 0
	if ok {
		_ = p.X
	}
}

// --- err and ok branch-edge links ---

func errReturnGuarded() {
	res, err := open()
	if err != nil {
		return
	}
	_ = res.X
}

func errReturnEdgeReassign() {
	res, err := open()
	if err != nil {
		res = &S{}
	}
	_ = res.X
}

func errReturnMultiValue() {
	a, b, err := openTwo()
	if err != nil {
		return
	}
	_ = a.X
	_ = b.X
}

func errReturnValueSpec() {
	var res, err = open()
	if err == nil {
		_ = res.X
	}
}

func errReturnCopyAlias() {
	p, err := open()
	q := p
	if err != nil {
		return
	}
	_ = q.X
}

func mapOkEdgeReassign(m map[string]*S, k string) {
	p, ok := m[k]
	if !ok {
		p = &S{}
	}
	_ = p.X
}

func mapOkExplicitBoolCompare(m map[string]*S, k string) {
	p, ok := m[k]
	if ok == false {
		return
	}
	_ = p.X
	q, ok2 := m[k]
	if ok2 == true {
		_ = q.X
	}
}

func typeAssertOkEdgeReassign(x any) {
	p, ok := x.(*S)
	if !ok {
		p = &S{}
	}
	_ = p.X
}

func errorsAsGuarded(err error) {
	var target *MyErr
	if errors.As(err, &target) {
		_ = target.Msg
	}
}

func errorsAsEarlyReturn(err error) {
	var target *MyErr
	if !errors.As(err, &target) {
		return
	}
	_ = target.Msg
}

func errorsAsBoolVar(err error) {
	var target *MyErr
	ok := errors.As(err, &target)
	if ok {
		_ = target.Msg
	}
}

// --- Terminators ---

func terminatorPanic(p *S) {
	if p == nil {
		panic("nil p")
	}
	_ = p.X
}

func terminatorOsExit(p *S) {
	if p == nil {
		os.Exit(1)
	}
	_ = p.X
}

func terminatorGoexit(p *S) {
	if p == nil {
		runtime.Goexit()
	}
	_ = p.X
}

func terminatorLogFatal(p, q, r *S) {
	if p == nil {
		log.Fatal("nil p")
	}
	if q == nil {
		log.Fatalf("nil q: %v", q)
	}
	if r == nil {
		log.Fatalln("nil r")
	}
	_ = p.X
	_ = q.X
	_ = r.X
}

func terminatorLoggerFatal(p *S) {
	logger := &log.Logger{}
	if p == nil {
		logger.Fatal("nil p")
	}
	_ = p.X
}

func terminatorTestingT(t *testing.T, p, q, r *S) {
	if p == nil {
		t.Fatal("nil p")
	}
	if q == nil {
		t.Fatalf("nil q")
	}
	if r == nil {
		t.FailNow()
	}
	_ = p.X
	_ = q.X
	_ = r.X
}

func terminatorTestingSkip(b *testing.B, f *testing.F, tb testing.TB, p, q, r *S) {
	if p == nil {
		b.Skip("skip")
	}
	if q == nil {
		f.Skipf("skip %d", 1)
	}
	if r == nil {
		tb.SkipNow()
	}
	_ = p.X
	_ = q.X
	_ = r.X
}

// --- Testify require / assert guards ---

func testifyRequirePkg(t *testing.T, p, q *S) {
	require.NotNil(t, p)
	_ = p.X
	require.NotNilf(t, q, "expected non-nil")
	_ = q.X
}

func testifyRequireNoErrorPkg(t *testing.T) {
	res, err := open()
	require.NoError(t, err)
	_ = res.X

	res2, err2 := open()
	require.NoErrorf(t, err2, "unexpected error")
	_ = res2.X
}

func testifyRequireAssertions(p *S) {
	req := &require.Assertions{}
	req.NotNil(p)
	_ = p.X

	res, err := open()
	req.NoError(err)
	_ = res.X
}

func testifyMethodExpressionsGuarded(p, q *S) {
	req := &require.Assertions{}
	(*require.Assertions).NotNil(req, p)
	_ = p.X

	a := &assert.Assertions{}
	if !(*assert.Assertions).NotNil(a, q) {
		return
	}
	_ = q.X
}

func testifyAssertInCond(t *testing.T, p, q *S) {
	if !assert.NotNil(t, p) {
		return
	}
	_ = p.X

	if assert.NotNilf(t, q, "msg") {
		_ = q.X
	}

	res, err := open()
	if !assert.NoError(t, err) {
		return
	}
	_ = res.X

	a := &assert.Assertions{}
	res2, err2 := open()
	if a.NoErrorf(err2, "msg") {
		_ = res2.X
	}
}

// --- Local non-nil origins & copy-aliases ---

func localNonNilOrigins() {
	p1 := &S{X: 1}
	_ = p1.X

	var v S
	p2 := &v
	_ = p2.X

	p3 := &v.X
	_ = *p3

	arr := []S{{X: 2}}
	p4 := &arr[0]
	_ = p4.X

	p5 := new(S)
	_ = p5.X

	var p6 = &S{X: 3}
	_ = p6.X

	p7 := NamedSPtr(&S{X: 4})
	_ = *p7
}

func copyAliasAndSwap(p, q *S) {
	if p == nil {
		return
	}
	alias := p
	_ = alias.X

	q, p = p, q
	_ = q.X
}

func ptrEqualityWithNonNil(p *S) {
	known := &S{}
	if p == known {
		_ = p.X
	}
}

// --- Loops, switch, select, unsafe ---

func forLoopLinkedList(p *S) {
	for p != nil {
		_ = p.X
		p = p.Next
	}
}

func forLoopRetryUntilNonNil(p *S) {
	for p == nil {
		p = getPtr()
	}
	_ = p.X
}

func rangeGuarded(p *S, items []*S) {
	if p == nil {
		return
	}
	for _, p = range items {
		if p == nil {
			return
		}
		_ = p.X
	}
	_ = p.X
}

func switchTaggedAndTagless(p, q *S) {
	switch p {
	case nil:
		return
	default:
		_ = p.X
	}

	switch q {
	case nil:
		q = &S{}
	default:
		_ = q.X
	}
	_ = q.X

	res, err := open()
	switch err {
	case nil:
		_ = res.X
	default:
		return
	}
}

func switchTagless(p *S) {
	switch {
	case p == nil:
		return
	}
	_ = p.X
}

func selectUntouchedCase(p *S, ch1, ch2 <-chan *S) {
	if p == nil {
		return
	}
	select {
	case p = <-ch1:
		if p != nil {
			_ = p.X
		}
	case <-ch2:
		_ = p.X
	}
}

func unsafeNoEval(p *S) {
	_ = unsafe.Sizeof(*p)
	_ = unsafe.Alignof(*p)
	_ = unsafe.Offsetof(p.X)
}

// --- Generics ---

func GenericGuarded[T any](p *T) {
	if p != nil {
		_ = *p
	}
}

func GenericNew[T any]() {
	p := new(T)
	_ = *p
}

func GenericConstrainedPtr[P interface{ *int }](p P) {
	_ = *p
}

func GenericUnionConstrained[P ~*int | ~*string](p P) {
	_ = p
}

type Box[T any] struct {
	V *T
}

func (b *Box[T]) Get() *T {
	if b == nil {
		return nil
	}
	return b.V
}
