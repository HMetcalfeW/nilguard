package flow1bad

import (
	"errors"
	"log"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X    int
	Next *S
}

type MyErr struct {
	Msg string
}

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func open() (*S, error) { return &S{}, nil }
func otherErr() error   { return nil }
func getPtr() *S        { return &S{} }
func reset(_ **S)       {}
func die()              {}

type ResetServer struct {
	onReset func()
}

func (srv *ResetServer) OnReset(fn func()) {
	if srv != nil {
		srv.onReset = fn
	}
}

func (srv *ResetServer) OnResetErr(fn func()) error {
	if srv != nil {
		srv.onReset = fn
	}
	return nil
}

func (srv *ResetServer) Reset() {
	if srv != nil && srv.onReset != nil {
		srv.onReset()
	}
}

// --- Non-dominating / incomplete guards (NG004) ---

func derefBeforeCheck(p *S) {
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	if p != nil {
		_ = p.X
	}
}

func logPrintNoExit(p *S) {
	if p == nil {
		log.Print("p is nil")
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func testingErrorNoExit(t *testing.T, p *S) {
	if p == nil {
		t.Error("p is nil")
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func customNoReturnHelperNotTrusted(p *S) {
	if p == nil {
		die()
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func checkOneBranchOnly(cond bool, p *S) {
	if cond {
		if p == nil {
			return
		}
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func invertedGuard(p *S) {
	if p != nil {
		return
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func compoundAndWrongSide(cond bool, p *S) {
	if p == nil && cond {
		return
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func compoundOrBrokenGuard(p, q *S) {
	if p != nil || q != nil {
		_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	}
}

func shortCircuitWrongCondition(p *S) bool {
	return p == nil && p.X > 0 // want "pointer \"p\" has a nil check that does not dominate this use"
}

func shortCircuitOrWrong(p *S) bool {
	return p != nil || p.X > 0 // want "pointer \"p\" has a nil check that does not dominate this use"
}

// --- Reassignment kills, check-before-kill, address-taken ---

func reassignKillAfterGuard(p *S) {
	if p == nil {
		return
	}
	p = getPtr()
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func selfAssignUnguarded(p *S) {
	p = p.Next // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p
}

func selfAssignGuardedThenKilled(p *S) {
	if p == nil {
		return
	}
	p = p.Next
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func addrTakenKillsGuard(p *S) {
	if p == nil {
		return
	}
	reset(&p)
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func checkBeforeKillNonNilAssign(p *S) {
	p = &S{X: p.X} // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p.X
}

func addrOfFieldDeref(p *S) {
	_ = &p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func shadowedPanicAndNew(p *S) {
	panic := func(any) {}
	if p == nil {
		panic("shadowed")
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"

	new := func() *S { return nil }
	q := new()
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

// --- Loops (range back-edge leak & for-loop break/kill) ---

func rangeBackEdgeLeak(items []*S) {
	for _, p := range items {
		_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
		if p == nil {
			return
		}
	}
}

func rangeOverwritesGuarded(p *S, items []*S) {
	if p == nil {
		return
	}
	for _, p = range items {
		_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	}
}

func forBreakBypassesGuard(p *S, abort bool) {
	for p == nil {
		if abort {
			break
		}
		p = getPtr()
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func forLoopKillsOnSecondIter(p *S) {
	if p == nil {
		return
	}
	for i := 0; i < 3; i++ {
		_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
		p = p.Next
	}
}

// --- Switch & Select ---

func switchFallthrough(p *S) {
	switch p {
	case nil:
		fallthrough
	default:
		_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	}
}

func switchCaseNilNoExit(p *S) {
	switch p {
	case nil:
		_ = "handled without exit"
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func switchCaseBeforeNil(p, q *S) {
	switch p {
	case q:
		_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	case nil:
		return
	}
}

func selectReceiveUnguarded(ch <-chan *S) {
	select {
	case p := <-ch:
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func selectReceiveOkDoesNotGuard(ch <-chan *S) {
	select {
	case p, ok := <-ch:
		if ok {
			_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
		}
	}
}

func selectOverwriteKillsChosen(p *S, ch1, ch2 <-chan *S) {
	if p == nil {
		return
	}
	select {
	case p = <-ch1:
		_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	case <-ch2:
		_ = p.X
	}
}

func selectOverwriteKillsMerge(p *S, ch1, ch2 <-chan *S) {
	if p == nil {
		return
	}
	select {
	case p = <-ch1:
		_ = p
	case <-ch2:
		_ = p.X
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func selectSendDeref(p *S, ch chan<- int) {
	select {
	case ch <- p.X: // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

// --- err / ok links & errors.As misuse ---

func derefBeforeErrCheck() {
	res, err := open()
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
	if err != nil {
		return
	}
}

func errReassignedBreaksLink() {
	res, err := open()
	err = otherErr()
	if err != nil {
		return
	}
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
}

func ptrReassignedBreaksErrLink() {
	res, err := open()
	res = getPtr()
	if err != nil {
		return
	}
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
}

func typeAssertBlankOk(x any) {
	v, _ := x.(*S)
	_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
}

func typeAssertDerefBeforeOk(x any) {
	v, ok := x.(*S)
	_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	if ok {
		_ = v.X
	}
}

func errorsAsOutsideBranch(err error) {
	var target *MyErr
	if errors.As(err, &target) {
		_ = target.Msg
	}
	_ = target.Msg // want "pointer \"target\" has a nil check that does not dominate this use"
}

// --- Testify misuse & reachability after require ---

func bareAssertNotNilDoesNotGuard(t *testing.T, p *S) {
	assert.NotNil(t, p)
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func bareAssertNoErrorDoesNotGuard(t *testing.T) {
	res, err := open()
	assert.NoError(t, err)
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
}

func bareAssertTrueFalseDoNotGuard(t *testing.T, p, q *S) {
	assert.True(t, p != nil)
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"

	assert.False(t, q == nil)
	_ = q.X // want "pointer \"q\" has a nil check that does not dominate this use"
}

func requireTrueFalseWrongPolarity(t *testing.T, p, q *S) {
	require.True(t, p == nil)
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"

	require.False(t, q != nil)
	_ = q.X // want "pointer \"q\" has a nil check that does not dominate this use"
}

func requireKeepsSubsequentCodeReachable(t *testing.T, p, q *S) {
	require.NotNil(t, p)
	_ = p.X
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

func requireNoErrorKeepsReachable(t *testing.T, q *S) {
	res, err := open()
	require.NoError(t, err)
	_ = res.X
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

func testifyMethodExprDoesNotTrustReceiver(req *require.Assertions, a *assert.Assertions, p, q *S) {
	(*require.Assertions).NotNil(req, p)
	_ = p.X
	req.NotNil(p) // want "pointer \"req\" is used in this function but never nil-checked"

	if !(*assert.Assertions).NotNil(a, q) {
		return
	}
	_ = q.X
	_ = a.NotNil(q) // want "pointer \"a\" is used in this function but never nil-checked"
}

// --- Generics ---

func GenericUnguarded[T any](p *T) {
	_ = *p // want "pointer \"p\" is used in this function but never nil-checked"
}

func GenericIncomplete[T any](p *T) {
	_ = *p // want "pointer \"p\" has a nil check that does not dominate this use"
	if p != nil {
		_ = *p
	}
}

// --- Method-registered closure holders & range-over-func mutators ---

func methodRegisteredClosureKillsAfterReset() {
	var p *S
	srv := &ResetServer{}
	srv.OnReset(func() { p = nil })
	p = &S{}
	srv.Reset()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func methodRegisteredClosureWithErrKillsAfterReset(p *S) {
	if p == nil {
		return
	}
	srv := &ResetServer{}
	if err := srv.OnResetErr(func() { p = nil }); err != nil {
		return
	}
	p = &S{}
	srv.Reset()
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func rangeOverFuncMutatingClosureBody(p *S) {
	if p == nil {
		return
	}
	seq := func(yield func() bool) {
		p = nil
		yield()
	}
	for range seq {
		_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	}
}

func rangeOverFuncMutatingClosureDone(p *S) {
	if p == nil {
		return
	}
	seq := func(yield func() bool) {
		p = nil
		yield()
	}
	for range seq {
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
}

func rangeOverFuncInlineMutatingClosure(p *S) {
	if p == nil {
		return
	}
	for range func(yield func() bool) {
		p = nil
		yield()
	} {
		_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	}
}

func rangeOverFuncMutatesBetweenIterations() {
	p := &S{}
	seq := func(yield func() bool) {
		p = nil
		yield()
	}
	for range seq {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
		p = &S{}
	}
}
