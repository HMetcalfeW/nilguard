package flow1bad

import (
	"errors"
	"log"
	"runtime"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X     int
	Y     int
	Ready bool
	Next  *S
}

func (s *S) Method()   {}
func (s S) ValMethod() {}

type Embedded struct{}

func (e *Embedded) PromotedMethod() {}

type Outer struct {
	Embedded
	X int
}

type OuterPtr struct {
	*Embedded
	X int
}

type FnHolder struct {
	Fn func()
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

func open() (*S, error)    { return &S{}, nil }
func otherErr() error      { return nil }
func getPtr() *S           { return &S{} }
func reset(_ **S)          {}
func mutatePP(_ **S)       {}
func resetBool(_ **S) bool { return false }
func useInt(_ int)         {}
func die()                 {}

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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	if p != nil {
		_ = p.X
	}
}

func logPrintNoExit(p *S) {
	if p == nil {
		log.Print("p is nil")
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func testingErrorNoExit(t *testing.T, p *S) {
	if p == nil {
		t.Error("p is nil")
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func customNoReturnHelperNotTrusted(p *S) {
	if p == nil {
		die()
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func checkOneBranchOnly(cond bool, p *S) {
	if cond {
		if p == nil {
			return
		}
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func invertedGuard(p *S) {
	if p != nil {
		return
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func compoundAndWrongSide(cond bool, p *S) {
	if p == nil && cond {
		return
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func compoundOrBrokenGuard(p, q *S) {
	if p != nil || q != nil {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func shortCircuitWrongCondition(p *S) bool {
	return p == nil && p.X > 0 // want "pointer \"p\" has a nil check that may not cover this use"
}

func shortCircuitOrWrong(p *S) bool {
	return p != nil || p.X > 0 // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- Reassignment kills, check-before-kill, address-taken ---

func reassignKillAfterGuard(p *S) {
	if p == nil {
		return
	}
	p = getPtr()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func addrTakenKillsGuard(p *S) {
	if p == nil {
		return
	}
	reset(&p)
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	new := func() *S { return nil }
	q := new()
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

// --- Loops (range back-edge leak & for-loop break/kill) ---

func rangeBackEdgeLeak(items []*S) {
	for _, p := range items {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func forBreakBypassesGuard(p *S, abort bool) {
	for p == nil {
		if abort {
			break
		}
		p = getPtr()
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func forLoopKillsOnSecondIter(p *S) {
	if p == nil {
		return
	}
	for i := 0; i < 3; i++ {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
		p = p.Next
	}
}

// --- Switch & Select ---

func switchFallthrough(p *S) {
	switch p {
	case nil:
		fallthrough
	default:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func switchCaseNilNoExit(p *S) {
	switch p {
	case nil:
		_ = "handled without exit"
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func switchCaseBeforeNil(p, q *S) {
	switch p {
	case q:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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

func selectReceiveSetNilUnguarded(ch <-chan *S) {
	select {
	case p := <-ch:
		p = nil
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func selectReceiveNonDominatingGuard(ch <-chan *S) {
	select {
	case p := <-ch:
		if p == nil {
			log.Print("nil")
		}
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = target.Msg // want "pointer \"target\" is used in this function but never nil-checked"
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
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"

	assert.False(t, q == nil)
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

func requireTrueFalseWrongPolarity(t *testing.T, p, q *S) {
	require.True(t, p == nil)
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	require.False(t, q != nil)
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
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
	_ = *p // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func rangeOverFuncInlineMutatingClosure(p *S) {
	if p == nil {
		return
	}
	for range func(yield func() bool) {
		p = nil
		yield()
	} {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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

// --- Pointer-receiver vs value-receiver vs promoted method calls ---

func ptrMethodCallDoesNotPropagateToField(p *S) {
	p.Method() // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p.X    // want "pointer \"p\" is used in this function but never nil-checked"
}

func ptrMethodCallDoesNotPropagateToAlias(p *S) {
	p.Method() // want "pointer \"p\" is used in this function but never nil-checked"
	q := p
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

func valMethodCallPropagates(p *S) {
	p.ValMethod() // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p.X
}

func valMethodValuePropagates(p *S) {
	f := p.ValMethod // want "pointer \"p\" is used in this function but never nil-checked"
	_ = f
	_ = p.X
}

func promotedMethodCallPropagates(o *Outer, op *OuterPtr) {
	o.PromotedMethod() // want "pointer \"o\" is used in this function but never nil-checked"
	_ = o.X
	op.PromotedMethod() // want "pointer \"op\" is used in this function but never nil-checked"
	_ = op.X
}

// --- Per-holder closures, range-target propagation, and StarExpr holder roots ---

func distinctPointerClosuresFlagMutatedOnly(a, b *S) {
	if a == nil || b == nil {
		return
	}
	setA := func() { a = nil }
	setB := func() { b = nil }
	_ = setA
	setB()
	_ = a.X
	_ = b.X // want "pointer \"b\" has a nil check that may not cover this use"
}

func rangeOverClosureSliceKills() {
	var p *S
	var cbs []func()
	cbs = append(cbs, func() { p = nil })
	p = &S{}
	for _, cb := range cbs {
		cb()
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func derefStructFieldClosureKills() {
	var p *S
	h := &FnHolder{}
	(*h).Fn = func() { p = nil }
	p = &S{}
	h.Fn()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func derefFuncPtrClosureKills() {
	var p *S
	var fn func()
	fp := &fn
	*fp = func() { p = nil }
	p = &S{}
	(*fp)()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

// --- Precise NG001 vs NG004 & switch bool-tag mutation ---

func useBeforeReassignAndNilCheckIsNG001(n *S) {
	useInt(n.X) // want "pointer \"n\" is used in this function but never nil-checked"
	n = getPtr()
	if n == nil {
		return
	}
	_ = n.X
}

func switchBoolTagMutatedByCase(p *S) {
	switch p != nil {
	case resetBool(&p):
		return
	case true:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

// --- Locked flow-1 error/ok branch misuse fixtures ---

func derefOnErrNotNilBranch() {
	res, err := open()
	if err != nil {
		_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
	}
}

func nonExitingIfErrNotNil() {
	res, err := open()
	if err != nil {
		log.Print(err)
	}
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
}

func derefOnNotOkBranch(m map[string]*S, k string) {
	if v, ok := m[k]; !ok {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

// --- Indirect writes through local aliases & deferred closure bindings ---

func indirectPtrAliasWriteNilKills(p *S) {
	pp := &p
	if p == nil {
		return
	}
	*pp = nil
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func indirectErrAliasWriteNilBreaksLink() {
	res, err := open()
	errp := &err
	*errp = nil
	if err != nil {
		return
	}
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
}

func indirectErrAliasBeforeCallBreaksLink() {
	var res *S
	var err error
	errp := &err
	res, err = open()
	*errp = nil
	if err != nil {
		return
	}
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
}

func deferredClosureBindingKills(p *S) {
	if p == nil {
		return
	}
	var reset func()
	run := func() { reset() }
	reset = func() { p = nil }
	p = &S{}
	run()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- Alias call kills, policy-trusted nil revocation, closure alias/receiver writes, err-link merges ---

func aliasCallMutatePPKillsGuard(p *S) {
	if p == nil {
		return
	}
	pp := &p
	mutatePP(pp)
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func directAddrMutatePPKillsGuard(p *S) {
	if p == nil {
		return
	}
	mutatePP(&p)
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func policyTrustedErrRevokedOnNilBranch() {
	res, err := open()
	if err != nil {
		return
	}
	if res == nil {
		_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
	}
}

func policyTrustedErrRevokedAfterNonExitingNilCheck() {
	res, err := open()
	if err != nil {
		return
	}
	if res == nil {
		log.Print("nil")
	}
	_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
}

func indirectStarWriteInsideClosureKills(p *S) {
	if p == nil {
		return
	}
	pp := &p
	p = &S{}
	clear := func() {
		if pp != nil {
			*pp = nil
		}
	}
	clear()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func capturedReceiverRegistrationInClosureKills(p *S) {
	if p == nil {
		return
	}
	srv := &ResetServer{}
	install := func() {
		if srv != nil {
			srv.OnReset(func() { p = nil })
		}
	}
	install()
	p = &S{}
	srv.Reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func errLinkOneBranchNilNilMergeUnsafe(cond bool) {
	var res *S
	var err error
	if cond {
		res, err = open()
	} else {
		res, err = nil, nil
	}
	if err != nil {
		return
	}
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
}

func errLinkShortCircuitAndOnErrNotNilUnsafe() {
	res, err := open()
	if err != nil && res.X > 0 { // want "pointer \"res\" is used in this function but never nil-checked"
		return
	}
}

func errLinkShortCircuitOrOnErrNotNilUnsafe() {
	res, err := open()
	if err == nil || res.X > 0 { // want "pointer \"res\" is used in this function but never nil-checked"
		return
	}
}

// --- Policy revocation vs unrelated bool/err re-checks and non-exiting ok/errors.As fallthrough ---

func policyTrustedRevokedNotRevivedByUnrelatedBool(n int) {
	res, err := open()
	if err != nil {
		return
	}
	verbose := n > 1
	if res == nil {
		if verbose {
			_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
		}
	}
}

func policyTrustedRevokedNotRevivedByErrRecheck() {
	res, err := open()
	if err != nil {
		return
	}
	if res == nil {
		if err == nil {
			_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
		}
	}
}

func mapOkNonExitingFallthroughUnsafe(m map[string]*S, k string) {
	v, ok := m[k]
	if !ok {
		die()
	}
	_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
}

func errorsAsNonExitingFallthroughUnsafe(err error) {
	var target *MyErr
	if !errors.As(err, &target) {
		die()
	}
	_ = target.Msg // want "pointer \"target\" is used in this function but never nil-checked"
}

// --- Mixed closure writes and known-nil blocking err promotion ---

func closureMixedWriteKillsGuard(p *S, flag bool) {
	if p == nil {
		return
	}
	reset := func(b bool) {
		if b {
			p = &S{}
		} else {
			p = nil
		}
	}
	reset(flag)
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func nilCheckedBeforeErrCheckStillNilUnsafe() {
	res, err := open()
	if res == nil {
		if err == nil {
			_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
		}
	}
}

func requireNilBeforeRequireNoErrorStillNilUnsafe(t *testing.T) {
	res, err := open()
	require.Nil(t, res)
	require.NoError(t, err)
	_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
}

// --- Bool-alias nil revocation ---

func boolAliasMissingRevokesPolicyTrustedUnsafe() {
	res, err := open()
	if err != nil {
		return
	}
	missing := res == nil
	if missing {
		_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
	}
}

func boolAliasNotOkRevokesPolicyTrustedUnsafe() {
	res, err := open()
	if err != nil {
		return
	}
	ok := res != nil
	if !ok {
		_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
	}
}

// --- Assigned/returned nested FuncLit kills after invocation ---

func assignedNestedClosureKillsAfterCleanup(p *S) {
	if p == nil {
		return
	}
	var cleanup func()
	setup := func() {
		cleanup = func() { p = nil }
	}
	setup()
	_ = p.X
	cleanup()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func returnedNestedClosureKillsAfterCall(p *S) {
	if p == nil {
		return
	}
	makeReset := func() func() {
		return func() { p = nil }
	}
	fn := makeReset()
	_ = p.X
	fn()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- Enclosing sibling closure and address alias kills inside nested FuncLit ---

func capturedSiblingClosureKillsNestedGuard(p *S) {
	reset := func() { p = nil }
	run := func() {
		if p == nil {
			return
		}
		reset()
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
	run()
}

func capturedAddrAliasKillsNestedGuard(p *S) {
	pp := &p
	func() {
		if p == nil || pp == nil {
			return
		}
		*pp = nil
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}()
}

// --- Channel send & select receive closure/address-holder taint ---

func channelSendClosureKillsOnRecv(p *S) {
	if p == nil {
		return
	}
	ch := make(chan func(), 1)
	ch <- func() { p = nil }
	p = &S{}
	(<-ch)()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func selectRecvClosureKillsAfterCall(p *S) {
	if p == nil {
		return
	}
	ch := make(chan func(), 1)
	ch <- func() { p = nil }
	select {
	case fn := <-ch:
		fn()
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func channelAddrHolderKillsOnMutateRecv(p *S) {
	if p == nil {
		return
	}
	ch := make(chan **S, 1)
	ch <- &p
	mutatePP(<-ch)
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- Build-dependent and named boolean constants must not prune branches ---

func buildDependentGOOSBranchNotPruned(p *S) {
	if runtime.GOOS == "nonexistent" {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func namedBoolConstBranchNotPruned(p *S) {
	const disabled = false
	if disabled {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

// --- F1-15: loop-carried priorNilCheck cleared after in-loop reassignment ---

func LoopReassignBeforeNilCheckExported(n *S) {
	for {
		useInt(n.X) // want "pointer \"n\" is used in this function but never nil-checked"
		n = n.Next
		if n == nil {
			return
		}
	}
}

func loopReassignBeforeNilCheck(n *S) {
	for {
		useInt(n.X) // want "pointer \"n\" is used in this function but never nil-checked"
		n = n.Next
		if n == nil {
			return
		}
	}
}

// --- F1-18: direct IIFE negative cases (kill & partial branch init) ---

func directIIFEKillStillFlags(p *S) {
	if p == nil {
		return
	}
	func() {
		p = nil
	}()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func directIIFEPartialInitStillFlags(c *S, cond bool) {
	if c == nil {
		func() {
			if cond {
				c = &S{}
			}
		}()
	}
	_ = c.X // want "pointer \"c\" has a nil check that may not cover this use"
}

// --- Type-switch non-nil error case does not unlock errLink ---

func typeSwitchErrCaseDoesNotUnlockErrLink() {
	res, err := open()
	switch e := err.(type) {
	case *MyErr:
		_ = e
		_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
	}
}

// --- Defer closure does not mask same-value post-use nil check ---

func deferClosureDoesNotMaskPostUseNilCheck(p *S) {
	defer func() { p = nil }()
	log.Print(p.X) // want "pointer \"p\" has a nil check that may not cover this use"
	if p == nil {
		return
	}
}

// --- Type-switch binding taint & pointer-to-struct holder alias ---

func typeSwitchClosureBindingKills(p *S) {
	if p == nil {
		return
	}
	var x any = func() { p = nil }
	switch fn := x.(type) {
	case func():
		fn()
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func typeSwitchAddrBindingKills(p *S) {
	if p == nil {
		return
	}
	var x any = &p
	switch pp := x.(type) {
	case **S:
		mutatePP(pp)
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func ptrToStructHolderAliasKills(p *S) {
	if p == nil {
		return
	}
	var h FnHolder
	hp := &h
	hp.Fn = func() { p = nil }
	p = &S{}
	h.Fn()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- ReturnStmt side effects in direct IIFEs ---

func resetErr(_ **S) error         { return nil }
func runErr(fn func() error) error { return fn() }

func directIIFEReturnSideEffectsKill(p, q, r *S) {
	if p == nil || q == nil || r == nil {
		return
	}
	_ = func() error { return resetErr(&p) }()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	_ = func() error { return runErr(func() error { q = nil; return nil }) }()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"

	_ = func() error { return func() error { r = nil; return nil }() }()
	_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"
}

// --- Partially recovered panic inside direct IIFE ---

func directIIFEPartialRecoverPanicStillFlags(bad bool) {
	var p *S
	func() {
		defer func() { _ = recover() }()
		if bad {
			panic("x")
		}
		p = &S{}
	}()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

// --- Guaranteed-first-iter loop preserves pre-loop priorNilCheck (NG004) ---

func guaranteedLoopPreservesPreLoopPriorNilCheck(p, q *S) {
	if p == nil || q == nil {
		return
	}
	for i := 0; i < 3; i++ {
		p = getPtr()
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	for range 3 {
		q = getPtr()
	}
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
}

// --- Explicit recover defer meets pre-call / pre-deref panic states ---

func risky() {}

func directIIFEExplicitRecoverPanickingCallAndDeref() {
	var p *S
	func() {
		defer func() { _ = recover() }()
		risky()
		p = &S{}
	}()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"

	var q *S
	func() {
		defer func() { _ = recover() }()
		_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
	}()
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

// --- Loop exit restores masked priorNilCheck (NG004) ---

func loopExitRestoresPriorNilCheck(items []*S) {
	var p *S
	for _, it := range items {
		p = it
		if p == nil {
			log.Print("nil")
		}
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- Left-to-right interleaved call side effects in args and multi-RHS assigns ---

func resetInt(_ **S) int { return 0 }
func useTwo(_, _ int)    {}

func interleavedCallArgAndMultiRHSSideEffects(p, q, r, s *S) {
	if p == nil || q == nil || r == nil || s == nil {
		return
	}
	useTwo(resetInt(&p), p.X) // want "pointer \"p\" has a nil check that may not cover this use"

	_, x := resetInt(&q), q.X // want "pointer \"q\" has a nil check that may not cover this use"
	_ = x

	// Per the Go spec, plain dereferences (r.X, s.X) are unordered with sibling
	// calls (resetInt(&r), resetInt(&s)) in the same call or RHS list.
	useTwo(r.X, resetInt(&r)) // want "pointer \"r\" has a nil check that may not cover this use"

	y, _ := s.X, resetInt(&s) // want "pointer \"s\" has a nil check that may not cover this use"
	_ = y
}

// --- Bidirectional may-alias on reference-container holder copy ---

func refHolderCopyBidirectionalAliasKills(p *S) {
	if p == nil {
		return
	}
	srv := &ResetServer{}
	alias := srv
	alias.OnReset(func() { p = nil })
	p = &S{}
	srv.Reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- Single-commit expr eval: dedup after calls, F1-19, and no IIFE double-exec ---

type MultiField struct {
	A int
	B int
	C int
}

func nextInt() int               { return 1 }
func (s S) ValInt() int          { return s.X }
func (s *S) PtrInt() int         { return 0 }
func (e *Embedded) PromInt() int { return 0 }

func fieldAssignCallsDeduplicateToOne(p *MultiField) {
	p.A = nextInt() // want "pointer \"p\" is used in this function but never nil-checked"
	p.B = nextInt()
	p.C = nextInt()
}

func callArgDerefAfterCallDeduplicates(p *S) {
	useTwo(nextInt(), p.X) // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p.X
}

func f119MethodAndFieldInCallArgs(p *S, o *Outer, q *S) {
	useTwo(p.ValInt(), p.X) // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p.X

	useTwo(o.PromInt(), o.X) // want "pointer \"o\" is used in this function but never nil-checked"
	_ = o.X

	useTwo(nextInt(), q.ValInt()) // want "pointer \"q\" is used in this function but never nil-checked"
	_ = q.X
}

func iifeShortCircuitAndOrNoDoubleExec(flag bool) {
	var cur1, prev1 *S
	ok1 := func() bool { prev1 = cur1; cur1 = &S{}; return true }() && flag
	_ = ok1
	_ = prev1.X // want "pointer \"prev1\" is used in this function but never nil-checked"

	var cur2, prev2 *S
	ok2 := func() bool { prev2 = cur2; cur2 = &S{}; return false }() || flag
	_ = ok2
	_ = prev2.X // want "pointer \"prev2\" is used in this function but never nil-checked"
}

// --- Holder alias materialization before rebind (FN case) ---

func holderAliasMaterializedBeforeRebindKills(p *S, fresh *ResetServer) {
	if p == nil || fresh == nil {
		return
	}
	srv := &ResetServer{}
	alias := srv
	srv.OnReset(func() { p = nil })
	srv = fresh
	p = &S{}
	alias.Reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- Typed-nil comparisons (proven-nil branch NG004 & interface negative control) ---

func typedNilProvenNilBranchAndInterfaceNegativeControl(p *S) {
	if p == ((*S)(nil)) {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}

	res, err := open()
	if err == (*MyErr)(nil) {
		_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
	}
}

// --- knownNil intersection, slice-to-array-ptr negative controls, alias peeling, same-pkg/local recover ---

func knownNilIntersectNotProven(p, q *S, c bool) {
	if c {
		if p != nil {
			return
		}
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func knownNilIntersectPeerNotKnownNil(p, q *S, c bool) {
	if c {
		if q != nil {
			return
		}
	}
	if p != q {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func knownNilIntersectZeroReassigned(p *S, c bool) {
	var zero *S
	if c {
		zero = &S{}
	}
	if p != zero {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func sliceToZeroArrayPtrAndNilConvUnsafe(s []byte) {
	p0 := (*[0]byte)(s)
	_ = *p0 // want "pointer \"p0\" is used in this function but never nil-checked"

	pn := (*[4]byte)(nil)
	_ = *pn // want "pointer \"pn\" is used in this function but never nil-checked"
}

type Resetter interface {
	Reset()
}

func refHolderConversionAndTypeAssertAliasKills() {
	var p1 *S
	srv1 := &ResetServer{}
	r1 := Resetter(srv1)
	srv1.OnReset(func() { p1 = nil })
	p1 = &S{}
	r1.Reset()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	var p2 *S
	srv2 := &ResetServer{}
	var x2 any = srv2
	r2 := x2.(*ResetServer)
	if r2 != nil {
		srv2.OnReset(func() { p2 = nil })
		p2 = &S{}
		r2.Reset()
		_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
	}

	var p3 *S
	srv3 := &ResetServer{}
	var x3 any = srv3
	r3, ok3 := x3.(*ResetServer)
	if ok3 && r3 != nil {
		srv3.OnReset(func() { p3 = nil })
		p3 = &S{}
		r3.Reset()
		_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"
	}
}

func catchPanicPkg()       { _ = recover() }
func (s *S) handlePanicM() { _ = recover() }

func directIIFESamePkgAndLocalClosureRecover() {
	var p1 *S
	func() {
		defer catchPanicPkg()
		risky()
		p1 = &S{}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	var p2 *S
	func() {
		s := &S{}
		defer s.handlePanicM()
		risky()
		p2 = &S{}
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	var p3 *S
	recoverFn := func() { _ = recover() }
	func() {
		defer recoverFn()
		risky()
		p3 = &S{}
	}()
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"
}

func resetIntBad(_ **S) int { return 0 }
func useTwoIntBad(_, _ int) {}

func unsequencedDerefWithSiblingCallNG004(p *S) {
	if p == nil {
		return
	}
	useTwoIntBad(p.X, resetIntBad(&p)) // want "pointer \"p\" has a nil check that may not cover this use"
}

func directIIFEOnlyNilCheckLogNG004(p *S) {
	func() {
		if p == nil {
			log.Print("nil")
		}
	}()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func directIIFEOnlyNilCheckReturnReassignNG004(p *S) {
	func() {
		if p == nil {
			return
		}
	}()
	p = getPtr()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func directIIFEOnlyNilCheckPanicReassignNG004(p *S) {
	func() {
		if p == nil {
			panic("x")
		}
	}()
	p = getPtr()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func closureErrorsAsClearsKnownNilStoredAndGo(err error, q1, q2 *MyErr) {
	var t1 *MyErr
	match := func() bool { return errors.As(err, &t1) }
	match()
	if q1 != t1 {
		_ = q1.Msg // want "pointer \"q1\" is used in this function but never nil-checked"
	}

	var t2 *MyErr
	go func() { _ = errors.As(err, &t2) }()
	if q2 != t2 {
		_ = q2.Msg // want "pointer \"q2\" is used in this function but never nil-checked"
	}
}

func directIIFEDeferRecoverVarAndUnknownParam(fn func(), err error) {
	var cfg1 *S
	func() {
		recoverFn := func() { _ = recover() }
		defer recoverFn()
		if err != nil {
			panic(err)
		}
		cfg1 = &S{}
	}()
	_ = cfg1.X // want "pointer \"cfg1\" is used in this function but never nil-checked"

	var cfg2 *S
	func() {
		defer fn()
		if err != nil {
			panic(err)
		}
		cfg2 = &S{}
	}()
	_ = cfg2.X // want "pointer \"cfg2\" is used in this function but never nil-checked"
}

// --- F1-01 / F1-11: bool-guard overwritten by call before check (NG004) ---

func other() bool { return false }

func boolGuardOverwrittenByCall(p *S) {
	valid := p != nil
	valid = other()
	if !valid {
		return
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func compoundBoolGuardOverwrittenByCall(p *S) {
	ok := p != nil && p.Ready
	ok = other()
	if !ok {
		return
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- F1-24 unbranched comparison & F1-17 merge fixtures ---

type User struct {
	Name string
}

func getUser() *User { return &User{} }

func unbranchedNilCompare(p *S) {
	valid := p != nil
	_ = valid
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func partialInitMerge(cond bool) {
	var u *User
	if cond {
		u = getUser()
	}
	_ = u.Name // want "pointer \"u\" is used in this function but never nil-checked"
}

func correlatedBranchNotTracked(p *S, c bool) {
	if p == nil {
		return
	}
	if c {
		p = nil
	}
	if !c {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

// --- F1-18: go run() kills guard after launch without flagging prior use ---

func goRunKillsAfterLaunch(p2 *S) {
	p := &S{}
	run := func() { p = nil }
	_ = p.X
	go run()
	_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"

	if p2 == nil {
		return
	}
	run2 := func() { p2 = nil }
	_ = p2.X
	go run2()
	_ = p2.Y // want "pointer \"p2\" has a nil check that may not cover this use"
}

// --- F1-15: loop-carried prev guarded only by i > 0 correlation ---

func nextPtr(_ int) *S { return &S{} }

func loopCarriedPrevF115(xs []int) {
	var prev *S
	for i, x := range xs {
		if i > 0 {
			_ = prev.X // want "pointer \"prev\" is used in this function but never nil-checked"
		}
		prev = nextPtr(x)
		if prev == nil {
			return
		}
	}
}

// --- F1-09: errors.As copy isolation (NG001) ---

type E struct {
	X int
}

func (e *E) Error() string {
	if e == nil {
		return ""
	}
	return "e"
}

func f109ErrorsAsCopyIsolation(err error) {
	var t *E
	old := t
	if errors.As(err, &t) {
		_ = old.X // want "pointer \"old\" is used in this function but never nil-checked"
	}
}

// --- F1-18: recovering guard inside direct IIFE (NG004) ---

func f118RecoveringGuardIIFE(p *S) {
	func() {
		defer func() { _ = recover() }()
		if p == nil {
			panic("nil p")
		}
	}()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- Escaped knownNil cleared on real calls (package var & addr-taken local) ---

var curPkgPtr *S

func initCurPkgPtr() { curPkgPtr = &S{X: 1} }
func saveAddr(_ **S) {}
func initSavedAddr() {}

func pkgVarKnownNilClearedOnCall(q *S) {
	if curPkgPtr == nil {
		initCurPkgPtr()
		if q != curPkgPtr {
			_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
		}
	}
}

func addrTakenLocalKnownNilClearedOnCall(p, q *S) {
	saveAddr(&p)
	if p == nil {
		initSavedAddr()
		if q != p {
			_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
		}
	}
}

// --- Escaped nonNil demoted to policyTrusted on opaque calls ---

func refreshPkgPtr() {}

func pkgVarDemotedNonNilRecheckFlags() {
	if curPkgPtr == nil {
		return
	}
	refreshPkgPtr()
	if curPkgPtr == nil {
		_ = curPkgPtr.X // want "pointer \"curPkgPtr\" has a nil check that may not cover this use"
	}
}

func pkgVarDemotedNonNilNonExitingRecheckFlags() {
	if curPkgPtr == nil {
		return
	}
	refreshPkgPtr()
	if curPkgPtr == nil {
		log.Print("lost")
	}
	_ = curPkgPtr.X // want "pointer \"curPkgPtr\" has a nil check that may not cover this use"
}

func addrTakenLocalDemotedNonNilRecheckFlags(p *S) {
	saveAddr(&p)
	if p == nil {
		return
	}
	initSavedAddr()
	if p == nil {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func closureWrittenLocalDemotedNonNilRecheckFlags(register func(func()), fire func()) {
	var p *S
	register(func() { p = nil })
	if p == nil {
		return
	}
	fire()
	if p == nil {
		log.Print("lost")
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- F1-16: non-dominating if-not-nil fallthrough guards (NG004) ---

func f116IfNotNilFallthrough(p *S, log func()) {
	if p != nil {
		log()
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func f116IfCondAndNotNilFallthrough(cond bool, p *S, log func()) {
	if cond && p != nil {
		log()
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- [R-EMIT] Kill (b): deref on policy-trusted pointer does NOT protect against explicit == nil ---

func nextIntVal() int     { return 1 }
func useTwoVals(_, _ int) {}

func derefDoesNotUpgradePolicyTrustedAcrossNilCheck() {
	res, err := open()
	if err != nil {
		return
	}
	_ = res.X
	if res == nil {
		_ = 1
	}
	_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
}

func policyTrustedDerefWithCallStillRevokedOnNilCheck() {
	res1, err1 := open()
	if err1 != nil {
		return
	}
	res1.X = nextIntVal()
	if res1 == nil {
		_ = 1
	}
	_ = res1.X // want "pointer \"res1\" has a nil check that may not cover this use"

	res2, err2 := open()
	if err2 != nil {
		return
	}
	useTwoVals(nextIntVal(), res2.X)
	if res2 == nil {
		_ = 1
	}
	_ = res2.X // want "pointer \"res2\" has a nil check that may not cover this use"
}

// Per [R-JOIN], policyTrusted on one branch does NOT vacuously satisfy an
// errLink on the other branch (only hardProvenNonNil vacuously satisfies links).
func policyTrustedErrBranchMergedWithErrLink(c bool) error {
	var res *S
	var err error
	if c {
		r, e := open()
		if e != nil {
			return e
		}
		res = r
	} else {
		res, err = open()
	}
	if err != nil {
		return err
	}
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
	return nil
}

// --- F1-01: multi-expression tagless switch not-nil case & fallthrough ---

func f101TaglessSwitchMultiExprNotNilAndFallthrough(p, q, r *S, force bool) {
	switch {
	case p != nil, q != nil:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
		_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
	}

	switch {
	case force:
		fallthrough
	case r != nil:
		_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"
	}
}

// --- F1-14 / F1-18: direct IIFE require.NotNil guards only checked pointer ---

func f114F118DirectIIFERequireNotNilUnrelated(t *testing.T, p, q *S) {
	func() {
		require.NotNil(t, p)
	}()
	_ = p.X
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

// --- F1-15: two consecutive loops over the same variable ---

func f115ConsecutiveLoopsSameVar(n *S, xs, ys []int) {
	for range xs {
		_ = n.X // want "pointer \"n\" is used in this function but never nil-checked"
		n = getPtr()
		if n == nil {
			return
		}
	}
	for range ys {
		_ = n.X // want "pointer \"n\" has a nil check that may not cover this use"
		n = getPtr()
		if n == nil {
			return
		}
	}
}
