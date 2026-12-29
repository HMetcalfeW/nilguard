package analyzer

import (
	"maps"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"
)

func TestClosureWriteInvalidation(t *testing.T) {
	src := `package closurekills

type S struct{ X int }
type Req struct {
	A int
	B int
	C int
}
type Server struct{ h func() }

func (srv *Server) Serve() {
	if srv != nil && srv.h != nil {
		srv.h()
	}
}

func newServer(h func()) (*Server, error) { return &Server{h: h}, nil }
func open() (*S, error)                   { return &S{}, nil }
func otherErr() error                     { return nil }
func run(fn func())                       { fn() }
func serveReq(h func(*Req))               { h(&Req{A: 1, B: 2, C: 3}) }
func checkInt(_ int)                      {}
func resetPtr(_ **S)                      {}

func storedClosureReset(p *S) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func immediateClosureReset(p *S) {
	if p == nil {
		return
	}
	func() { p = nil }()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func goroutineClosureReset(p *S) {
	if p == nil {
		return
	}
	go func() { p = nil }()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func callbackClosureReset(p *S) {
	if p == nil {
		return
	}
	run(func() { p = nil })
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func passedClosureVarKillsTarget() {
	got := &Req{A: 1}
	h := func(r *Req) { got = r }
	serveReq(h)
	_ = got.A // want "unguarded use of (pointer|non-stable expression) \"got\""
}

func serverHoldingClosureKillsOnServe(p *S) {
	if p == nil {
		return
	}
	h := func() { p = nil }
	srv, err := newServer(h)
	if err != nil {
		return
	}
	srv.Serve()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func structFieldHoldingClosureKillsOnServe(p *S) {
	if p == nil {
		return
	}
	var srv Server
	srv.h = func() { p = nil }
	srv.Serve()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func nestedClosureReset(p *S) {
	if p == nil {
		return
	}
	makeReset := func() func() {
		return func() { p = nil }
	}
	fn := makeReset()
	fn()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func closureAddrTakenReset(p *S) {
	if p == nil {
		return
	}
	fn := func() { resetPtr(&p) }
	fn()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func closureMutatesErrLink() {
	res, err := open()
	clear := func() { err = otherErr() }
	clear()
	if err != nil {
		return
	}
	_ = res.X // want "unguarded use of (pointer|non-stable expression) \"res\""
}

func closureMutatesSwitchTag(p *S) {
	clobber := func() *S {
		p = nil
		return nil
	}
	switch p {
	case clobber():
		return
	case nil:
		return
	default:
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func directCallsAfterClosureCaptureSafe() {
	var got *Req
	h := func(r *Req) { got = r }
	serveReq(h)
	if got == nil {
		return
	}
	checkInt(got.A)
	checkInt(got.B)
	checkInt(got.C)
}

func readOnlyClosureSafe(p *S) {
	if p == nil {
		return
	}
	fn := func() { _ = 1 }
	fn()
	_ = p.X
}

func shadowedLocalClosureSafe(p *S, x any) {
	if p == nil {
		return
	}
	fn := func() {
		p := &S{}
		p = nil
		_ = p
		switch v := x.(type) {
		case *S:
			v = nil
			_ = v
		}
	}
	fn()
	_ = p.X
}

func deferredClosureDoesNotKillBeforeReturn(p *S) {
	if p == nil {
		return
	}
	defer func() { p = nil }()
	defer run(func() { p = nil })
	_ = p.X
}

func deferEvaluatesArgsAndCalleeNow(p *S) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	getFn := func() func() {
		reset()
		return func() {}
	}
	defer getFn()()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func closureRangeAssignsOuter(p *S, items []*S) {
	if p == nil {
		return
	}
	clobber := func() {
		for _, p = range items {
		}
	}
	clobber()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func builtinCallDoesNotInvokeClosure(p *S, items []int) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	_ = len(items)
	_ = p.X
	reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}
`
	runFlowPackage(t, map[string]string{"closurekills/closure.go": src}, "closurekills", Config{Strict: true})
}

func TestTypeAwareClosureHoldersRangeAndConstConds(t *testing.T) {
	src := `package flowfixes

import (
	"context"
	"net/http"
	"testing"
)

type S struct{ X int }

type Holder struct {
	Code int
	Fn   func()
}

type Resetter struct {
	onReset func()
}

func (r *Resetter) OnReset(fn func()) {
	if r != nil {
		r.onReset = fn
	}
}

func (r *Resetter) OnResetChain(fn func()) *Resetter {
	if r != nil {
		r.onReset = fn
	}
	return r
}

func (r *Resetter) Reset() {
	if r != nil && r.onReset != nil {
		r.onReset()
	}
}

func (r *Resetter) Iter(yield func() bool) {
	if r != nil && r.onReset != nil {
		r.onReset()
	}
	yield()
}

func doWithServer(_ *Resetter) *http.Response { return &http.Response{StatusCode: 200} }
func serveCode(fn func()) int                 { fn(); return 200 }
func checkInt(_ int)                          {}
func checkErr(_ error)                        {}
func open() (*S, error)                       { return &S{}, nil }
func runErr(fn func() error) error            { return fn() }

func respStatusCodeFromTaintedRespSafe() {
	var got *S
	srv := &Resetter{}
	srv.OnReset(func() { got = &S{X: 1} })
	resp := doWithServer(srv)
	if got == nil || resp == nil {
		return
	}
	checkInt(resp.StatusCode)
	reader := func() int {
		if resp == nil {
			return 0
		}
		return resp.StatusCode
	}
	checkInt(reader())
	_ = got.X
}

func basicFieldAssignDoesNotTaintHolder() {
	var got *S
	var h Holder
	h.Code = serveCode(func() { got = &S{X: 1} })
	if got == nil {
		return
	}
	checkInt(h.Code)
	_ = got.X
}

func singleErrAssignDoesNotTaintErr() {
	var got *S
	err := runErr(func() error {
		got = &S{X: 1}
		return nil
	})
	if err != nil || got == nil {
		return
	}
	checkErr(err)
	_ = got.X
}

func cancelDoesNotKillClosureTarget(ctx context.Context) {
	var got *S
	_ = serveCode(func() { got = &S{X: 1} })
	_, cancel := context.WithCancel(ctx)
	if got == nil {
		return
	}
	cancel()
	_ = got.X
}

func testingCleanupDoesNotTaintT(t *testing.T) {
	var got *S
	t.Cleanup(func() { got = nil })
	got = &S{X: 1}
	t.Log("checked")
	_ = got.X
}

func structFieldClosureKills(p *S) {
	if p == nil {
		return
	}
	var h Holder
	h.Fn = func() { p = nil }
	h.Fn()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func mapClosureKills(p *S) {
	if p == nil {
		return
	}
	m := map[string]func(){}
	m["k"] = func() { p = nil }
	m["k"]()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func conditionalClosureAssignKills(p *S, cond bool) {
	if p == nil {
		return
	}
	var fn func()
	if cond {
		fn = func() { p = nil }
	}
	if fn != nil {
		fn()
	}
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func methodExprReceiverTaintKills(p *S) {
	if p == nil {
		return
	}
	srv := &Resetter{}
	(*Resetter).OnReset(srv, func() { p = nil })
	p = &S{}
	srv.Reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func chainedMethodReceiverTaintKills(p *S) {
	if p == nil {
		return
	}
	srv := &Resetter{}
	srv.OnResetChain(func() { p = nil }).Reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func wrapperCallingIntClosureKills(p *S) {
	if p == nil {
		return
	}
	resetInt := func() int {
		p = nil
		return 0
	}
	wrapper := func() {
		checkInt(resetInt())
	}
	wrapper()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func wrapperReturningClosureKills(p *S) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	makeGetter := func() func() { return reset }
	fn := makeGetter()
	fn()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func wrapperRangingOverFuncKills(p *S) {
	if p == nil {
		return
	}
	seq := func(yield func() bool) {
		p = nil
		yield()
	}
	ranger := func() {
		for range seq {
		}
	}
	ranger()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func rangeOverFuncBreakAfterAssignKills() {
	var p *S
	seq := func(yield func() bool) {
		yield()
		p = nil
	}
	for range seq {
		p = &S{}
		break
	}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func rangeOverMethodIterKills(p *S) {
	if p == nil {
		return
	}
	srv := &Resetter{}
	srv.OnReset(func() { p = nil })
	p = &S{}
	for range srv.Iter {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func constCondDeadBranchesSafe(p *S) {
	if false {
		_ = p.X
	}
	for false {
		_ = p.X
	}
	if true {
		p = &S{}
	}
	_ = p.X
}

func forTrueWithAbortBreakUnsafe(abort bool) {
	var p *S
	var err error
	for true {
		p, err = open()
		if err == nil {
			break
		}
		if abort {
			break
		}
	}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}
`
	runFlowPackage(t, map[string]string{"flowfixes/flowfixes.go": src}, "flowfixes", DefaultConfig())
}

func TestIndirectAliasDeferredClosuresAndMethodReturnTaint(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func Nil(_ TestingT, _ any, _ ...any) bool { return true }
`,
		"taint/taint.go": `package taint

import (
	"testing"

	"github.com/stretchr/testify/assert"
)

type S struct{ X int }

type Builder struct {
	fn func()
}

func (b *Builder) OnReset(fn func()) *Builder {
	if b != nil {
		b.fn = fn
	}
	return b
}

func (b *Builder) WithTimeout(_ int) *Builder { return b }
func (b *Builder) Handler() func() {
	if b == nil {
		return nil
	}
	return b.fn
}
func (b *Builder) Reset() {
	if b != nil && b.fn != nil {
		b.fn()
	}
}

func open() (*S, error) { return &S{}, nil }

func builderChainAndFuncReturnStillKill(p, q *S) {
	if p == nil || q == nil {
		return
	}
	b := (&Builder{}).OnReset(func() { p = nil }).WithTimeout(5)
	if b == nil {
		return
	}
	p = &S{}
	b.Reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	b2 := (&Builder{}).OnReset(func() { q = nil })
	if b2 == nil {
		return
	}
	h := b2.Handler()
	q = &S{}
	h()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func multiHopDeferredAndCycleSafe(p *S) {
	if p == nil {
		return
	}
	var a, b func()
	run := func() { a() }
	a = func() { b() }
	b = func() { p = nil }
	p = &S{}
	run()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Cyclic closure refs must converge cleanly without infinite recursion.
	var c1, c2 func()
	c1 = func() { c2() }
	c2 = func() { c1() }
	q := &S{}
	c1()
	_ = q.X
}

func closureWritingClosureVarPropagates(p *S) {
	if p == nil {
		return
	}
	var reset func()
	install := func() { reset = func() { p = nil } }
	install()
	p = &S{}
	reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func snapshotReturnedClosureSurvivesLaterClear(p *S) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	makeGetter := func() func() { return reset }
	fn := makeGetter()
	reset = func() {}
	p = &S{}
	fn()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func bareAndNegatedAssertNilErrDoNotGuard(t *testing.T) {
	res, err := open()
	assert.Nil(t, err)
	_ = res.X // want "unguarded use of (pointer|non-stable expression) \"res\""

	res2, err2 := open()
	if !assert.Nil(t, err2) {
		_ = res2.X // want "unguarded use of (pointer|non-stable expression) \"res2\""
	}
}

func useBeforeIndirectNilWriteThenCheckIsNG001(p *S) {
	pp := &p
	_ = p.X
	*pp = nil
	if p == nil {
		return
	}
}

func MethodExprBuilderAndRangeIndirectTarget(p, q *S, items []*S) {
	if p == nil || q == nil {
		return
	}
	b := (*Builder).OnReset(&Builder{}, func() { p = nil })
	b = (*Builder).WithTimeout(b, 5)
	if b == nil {
		return
	}
	p = &S{}
	b.Reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	qq := &q
	for _, *qq = range items {
		_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`,
	}
	runFlowPackage(t, files, "taint", Config{Strict: false})
	strictTaint := maps.Clone(files)
	strictTaint["taint/taint.go"] = strings.Replace(
		strictTaint["taint/taint.go"],
		`b := (&Builder{}).OnReset(func() { p = nil }).WithTimeout(5)`,
		`b := (&Builder{}).OnReset(func() { p = nil }).WithTimeout(5) // want "unguarded use of (pointer|non-stable expression) \"\\(&Builder\\{\\}\\)\\.OnReset\\(func\\(\\) \\{ p = nil \\}\\)\""`,
		1,
	)
	strictTaint["taint/taint.go"] = strings.Replace(
		strictTaint["taint/taint.go"],
		"pp := &p\n\t_ = p.X",
		"pp := &p\n\t_ = p.X // want \"unguarded use of (pointer|non-stable expression) \\\"p\\\"\"",
		1,
	)
	runFlowPackage(t, strictTaint, "taint", Config{Strict: true})
}

func TestPerWriteTaintAddrPrecisionAndPolicyRevocation(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func Nil(_ TestingT, _ any, _ ...any)    {}
func NotNil(_ TestingT, _ any, _ ...any) {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func Nil(_ TestingT, _ any, _ ...any) bool    { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool { return true }
`,
		"rev/rev.go": `package rev

import (
	"errors"
	"net/http"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X int }
func (s *S) Method() {}

type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

type HolderPP struct{ PP **S }
func (h *HolderPP) Clear() {}

type Server struct{ fn func() }
func (s *Server) OnReset(fn func()) {
	if s != nil {
		s.fn = fn
	}
}
func (s *Server) Reset() {
	if s != nil && s.fn != nil {
		s.fn()
	}
}

func open() (*S, error)       { return &S{}, nil }
func newClient() *http.Client { return &http.Client{} }
func mutatePP(_ **S)          {}
func resetBoolPP(_ **S) bool  { return false }
func mutateHolder(_ HolderPP) {}
func mutateAny(_ any)         {}
func useInt(_ int)            {}
func getFnPair(fn func()) (func(), error) {
	return fn, nil
}

func perWriteIsolatesClientFromReset(p *S) {
	if p == nil {
		return
	}
	var once sync.Once
	var client *http.Client
	var reset func()
	once.Do(func() {
		client = newClient()
		reset = func() { p = nil }
	})
	if client == nil {
		return
	}
	_, _ = client.Get("a")
	_, _ = client.Get("b")

	p = &S{}
	reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func perWriteLocalVarAndOuterRefPropagation(p, q *S) {
	if p == nil || q == nil {
		return
	}
	var reset func()
	installLocal := func() {
		fn := func() { p = nil }
		reset = fn
	}
	installLocal()
	p = &S{}
	reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	var otherFn func()
	wrapperLocal := func() {
		fn := otherFn
		fn()
	}
	otherFn = func() { q = nil }
	q = &S{}
	wrapperLocal()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func perWriteNestedFuncLitRefAndMethodExprReceiver(p, q *S) {
	if p == nil || q == nil {
		return
	}
	var helper, reset func()
	install := func() {
		reset = func() { helper() }
	}
	install()
	helper = func() { p = nil }
	p = &S{}
	reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	srv := &Server{}
	installSrv := func() {
		fn := func() { q = nil }
		(*Server).OnReset(srv, fn)
	}
	installSrv()
	q = &S{}
	srv.Reset()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func addrTakenCompositeAndOrderIndependentClosureKills(p, q, r, s *S) {
	if p == nil || q == nil || r == nil || s == nil {
		return
	}
	// Taking &p without passing it keeps guard even across p.Method().
	pp := &p
	p.Method()
	_ = p.X
	// Passing struct holding &p kills p.
	mutateHolder(HolderPP{PP: pp})
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Receiver holding &q kills q.
	h := &HolderPP{PP: &q}
	h.Clear()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Direct &r wrapped in any(...) passed to call kills r.
	mutateAny(any(&r))
	_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Closure *ss = nil declared BEFORE ss = &s still kills s.
	var ss **S
	clearLater := func() {
		if ss != nil {
			*ss = nil
		}
	}
	ss = &s
	s = &S{}
	clearLater()
	_ = s.X // want "unguarded (use of (pointer|path)|write to map) \"s\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func closureSafeNonNilStarWriteAndMutatePPCall(p, q *S) {
	if p == nil || q == nil {
		return
	}
	pp := &p
	safeUpdate := func() {
		if pp != nil {
			*pp = &S{}
		}
	}
	safeUpdate()
	_ = p.X

	qq := &q
	clearCall := func() { mutatePP(qq) }
	clearCall()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func addrClassificationTakeOnlyVsAliasCall(p, q *S) {
	useInt(p.X) // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	pp := &p
	_ = pp
	if p == nil {
		return
	}

	qq := &q
	useInt(q.X) // want "unguarded use of (pointer|non-stable expression) \"q\""
	mutatePP(qq)
	if q == nil {
		return
	}
}

func policyTrustedRevocationVariants(t *testing.T, err error, cond bool) {
	res1, err1 := open()
	if err1 != nil {
		return
	}
	if res1 != nil {
		_ = res1.X
	} else {
		_ = res1.X // want "unguarded (use of (pointer|path)|write to map) \"res1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	res2, err2 := open()
	if err2 != nil {
		return
	}
	switch res2 {
	case nil:
		_ = res2.X // want "unguarded (use of (pointer|path)|write to map) \"res2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	res3, err3 := open()
	if err3 != nil {
		return
	}
	require.Nil(t, res3)
	_ = res3.X // want "unguarded (use of (pointer|path)|write to map) \"res3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	res4, err4 := open()
	if err4 != nil {
		return
	}
	if assert.Nil(t, res4) {
		_ = res4.X // want "unguarded (use of (pointer|path)|write to map) \"res4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	res5, err5 := open()
	if err5 != nil {
		return
	}
	if !assert.NotNil(t, res5) {
		_ = res5.X // want "unguarded (use of (pointer|path)|write to map) \"res5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	var target *MyErr
	if errors.As(err, &target) {
		if target == nil {
			_ = target.Msg // want "unguarded (use of (pointer|path)|write to map) \"target\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	res6, err6 := open()
	if err6 != nil {
		return
	}
	alias := res6
	if alias == nil {
		_ = alias.X // want "unguarded (use of (pointer|path)|write to map) \"alias\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	var mixed *S
	if cond {
		mixed = &S{}
	} else {
		var merr error
		mixed, merr = open()
		if merr != nil {
			return
		}
	}
	if mixed == nil {
		_ = mixed.X // want "unguarded (use of (pointer|path)|write to map) \"mixed\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func deferAliasPreservesGuard(p *S) {
	if p == nil {
		return
	}
	pp := &p
	defer mutatePP(pp)
	_ = p.X
}

func multiReturnAndNestedRefsInClosure(p, q, r *S, ch chan func()) {
	if p == nil || q == nil || r == nil {
		return
	}
	var reset, other func()
	var err error
	installPair := func() {
		var unused func()
		_ = unused
		reset, err = getFnPair(func() { p = nil })
		_ = err
	}
	installPair()
	p = &S{}
	reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	var cbs []func()
	cbs = append(cbs, func() { q = nil })
	var runner func()
	installRange := func() {
		runner = func() {
			for _, cb := range cbs {
				cb()
			}
		}
	}
	installRange()
	q = &S{}
	runner()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	other = func() { r = nil }
	var sender func() func()
	installSendRet := func() {
		sender = func() func() {
			var local = other
			ch <- local
			return local
		}
	}
	installSendRet()
	r = &S{}
	fn := sender()
	fn()
	_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func sameNodeAliasCallAndPolicyTrustedPtrEq(p, q *S) bool {
	qq := &q
	res := q.X > 0 && resetBoolPP(qq) && q != nil // want "unguarded use of (pointer|non-stable expression) \"q\""

	v, err := open()
	if err != nil {
		return res
	}
	if p == v {
		if p == nil {
			_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}
	if v == p {
		if p == nil {
			_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}
	return res
}
`,
	}
	runFlowPackageBothModes(t, files, "rev")
}

func TestAddrHoldersBoolDiffProvenLinksAndNestedClosures(t *testing.T) {
	src := `package addrflow

import (
	"fmt"
	"log"
	"os"
	"unsafe"
)

type S struct{ X int }

type Box struct{ PP **S }
func (b *Box) SetPP(pp **S) {
	if b != nil {
		b.PP = pp
	}
}
func (b *Box) Clear() {}

func open() (*S, error)       { return &S{}, nil }
func mutatePP(_ **S)          {}
func mutateAny(_ any)         {}
func mutateUnsafe(_ unsafe.Pointer) {}
func getUnknownPP() **S       { return nil }
func getUnsafe() unsafe.Pointer { return nil }
func wrapPP(pp **S) (**S, error) { return pp, nil }

func AddrHoldersThroughAnySliceSetterAndClosures(p, q, r, s, u, v *S) {
	if p == nil || q == nil || r == nil || s == nil || u == nil || v == nil {
		return
	}
	// Stored in any kills p, while unrelated any does not.
	var a any = &p
	var unrelated any = 123
	mutateAny(unrelated)
	_ = p.X
	mutateAny(a)
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Slice append + range propagates addrHolders.
	var pps []**S
	pps = append(pps, &q)
	for _, pp := range pps {
		mutatePP(pp)
	}
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Method setter propagates addrHolders to receiver.
	b := &Box{}
	b.SetPP(&r)
	r = &S{}
	b.Clear()
	_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Closure writing &s to outer holder propagates addrHolders.
	var outerPP **S
	install := func() { outerPP = &s }
	install()
	s = &S{}
	mutatePP(outerPP)
	_ = s.X // want "unguarded (use of (pointer|path)|write to map) \"s\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Closure returning &u propagates returnAddrs to caller.
	makePP := func() **S { return &u }
	up, err := wrapPP(makePP())
	if err != nil {
		return
	}
	u = &S{}
	mutatePP(up)
	_ = u.X // want "unguarded (use of (pointer|path)|write to map) \"u\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Direct unsafe.Pointer kills addrTakenObjs even without local holder.
	_ = &v
	mutateUnsafe(getUnsafe())
	_ = v.X // want "unguarded (use of (pointer|path)|write to map) \"v\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func IndirectWriteTargetedVsFallbackAndStdlibClean(a, b, c *S) {
	if a == nil || b == nil || c == nil {
		return
	}
	pp := &a
	_ = &b
	*pp = nil
	// b was NOT held by pp, so b stays safe while a is killed.
	_, _ = fmt.Fprintln(os.Stderr, "ok")
	log.Println("ok")
	_ = b.X
	_ = a.X // want "unguarded (use of (pointer|path)|write to map) \"a\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Fallback when LHS base is not a tracked local holder.
	_ = &c
	if u := getUnknownPP(); u != nil {
		*u = nil
	}
	_ = c.X // want "unguarded (use of (pointer|path)|write to map) \"c\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func BoolConstAndErrAliasRevocationVsProven(p *S) {
	res, err := open()
	if err != nil {
		return
	}
	alwaysTrue := true
	if res == nil {
		if alwaysTrue {
			_ = res.X // want "unguarded (use of (pointer|path)|write to map) \"res\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	res1b, err1b := open()
	if err1b != nil {
		return
	}
	alwaysFalse := false
	if res1b == nil {
		if !alwaysFalse {
			_ = res1b.X // want "unguarded (use of (pointer|path)|write to map) \"res1b\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	res2, err2 := open()
	hasErr := err2 != nil
	if hasErr {
		return
	}
	if res2 == nil {
		_ = res2.X // want "unguarded (use of (pointer|path)|write to map) \"res2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Positive proven bool alias stays Proven across later redundant nil check.
	ok := p != nil
	if ok {
		if p == nil {
			_ = 1
		}
		_ = p.X
	}
}

func DeeplyNestedClosuresLinearTime(p *S) {
	if p == nil {
		return
	}
	var reset func()
	f := func() {
		f1 := func() {
			f2 := func() {
				f3 := func() {
					f4 := func() {
						f5 := func() {
							f6 := func() {
								f7 := func() {
									f8 := func() {
										f9 := func() {
											f10 := func() {
												f11 := func() {
													f12 := func() {
														f13 := func() {
															f14 := func() {
																f15 := func() {
																	f16 := func() {
																		f17 := func() {
																			f18 := func() {
																				f19 := func() {
																					f20 := func() {
																						reset = func() { p = nil }
																					}
																					f20()
																				}
																				f19()
																			}
																			f18()
																		}
																		f17()
																	}
																	f16()
																}
																f15()
															}
															f14()
														}
														f13()
													}
													f12()
												}
												f11()
											}
											f10()
										}
										f9()
									}
									f8()
								}
								f7()
							}
							f6()
						}
						f5()
					}
					f4()
				}
				f3()
			}
			f2()
		}
		f1()
	}
	f()
	p = &S{}
	reset()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}
`
	dir := writeTestFiles(t, map[string]string{"addrflow/addrflow.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), "addrflow")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 12 {
		t.Fatalf("got %d diagnostics (%+v), want 12", len(diags), diags)
	}
	for i, d := range diags {
		if d.Category != CategoryIncompleteGuard {
			t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, CategoryIncompleteGuard)
		}
	}
	assertDefaultSubsetOfStrict(t, results[0].Pass, diags)
}

func TestReceiverPathTaintClosureNonNilKnownNilAndDerefUpgrade(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func Nil(_ TestingT, _ any, _ ...any)     {}
func NoError(_ TestingT, _ error, _ ...any) {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func Nil(_ TestingT, _ any, _ ...any) bool    { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool { return true }
`,
		"recvpath/recvpath.go": `package recvpath

import (
	"errors"
	"log"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X int }
func (s *S) Method() {}
func (s *S) Close()  {}

type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

type Store interface {
	Tx(func() error) error
	OnReset(func())
	Reset()
}

type Logger interface {
	Info(string)
}

type Nested struct {
	b Store
	c Store
}

func (n *Nested) Reset() {}

type Box struct {
	pp **S
}

func (b *Box) SetPP(pp **S) {
	if b != nil {
		b.pp = pp
	}
}

func (b *Box) Clear() {}

type Service struct {
	store Store
	log   Logger
	a     *Nested
	box   *Box
	cbs   []Store
}

func (s *Service) OnReset(_ func()) {}
func (s *Service) Reset()           {}

type EmbeddedSvc struct {
	Store
	log Logger
}

func (e *EmbeddedSvc) Reset() {}

func open() (*S, error)          { return &S{}, nil }
func openMyErr() (*MyErr, error) { return &MyErr{}, nil }
func load() *S                   { return &S{} }
func runAll(_ *Service)          {}

func receiverPathScopeMatrix(s, fresh *Service, freshStore Store) {
	if s == nil || fresh == nil {
		return
	}
	// Sibling call s.log.Info does not kill u tainted on s.store.
	var u *S
	err := s.store.Tx(func() error {
		u = load()
		return nil
	})
	if err != nil || u == nil {
		return
	}
	s.log.Info("ok")
	_ = u.X

	// Same path s.store.Reset kills u.
	s.store.Reset()
	_ = u.X // want "unguarded (use of (pointer|path)|write to map) \"u\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Root method s.Reset matches descendant {s, "store"}.
	u = &S{}
	s.Reset()
	_ = u.X // want "unguarded (use of (pointer|path)|write to map) \"u\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Passing root s to runAll(s) matches descendant {s, "store"}.
	u = &S{}
	runAll(s)
	_ = u.X // want "unguarded (use of (pointer|path)|write to map) \"u\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Copying s2 := s preserves path scoping: s2.log is safe, s2.store kills.
	u = &S{}
	s2 := s
	s2.log.Info("still ok")
	_ = u.X
	s2.store.Reset()
	_ = u.X // want "unguarded (use of (pointer|path)|write to map) \"u\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Overwriting s.store clears {s, "store"} and {s, "store.*"}.
	u = &S{}
	s.store = freshStore
	s.store.Reset()
	_ = u.X

	// Reassigning root s = fresh clears all {s, *}.
	var v *S
	_ = s.store.Tx(func() error {
		v = load()
		return nil
	})
	if v == nil {
		return
	}
	s = fresh
	s.store.Reset()
	_ = v.X
}

func nestedPathsAndRootTaintAndPromotedMethods(s *Service, es *EmbeddedSvc) {
	if s == nil || s.a == nil || es == nil {
		return
	}
	// Nested s.a.b vs sibling s.a.c vs ancestor s.a.
	var p *S
	s.a.b.OnReset(func() { p = nil })
	p = &S{}
	s.a.c.Reset()
	s.log.Info("ok")
	_ = p.X
	s.a.Reset()
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""

	// Root taint s.OnReset affects s.log.Info.
	var q *S
	s.OnReset(func() { q = nil })
	q = &S{}
	s.log.Info("root tainted")
	_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""

	// Promoted interface method es.Tx taints {es, "Store"}, not es.log.
	var r *S
	_ = es.Tx(func() error {
		r = load()
		return nil
	})
	if r == nil {
		return
	}
	es.log.Info("ok")
	_ = r.X
	es.Reset()
	_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func closureInstallAndDeferredRefAndAddrHoldersScoped(s *Service) {
	if s == nil || s.box == nil {
		return
	}
	var p *S
	logClosure := func() {
		if s != nil {
			s.log.Info("x")
		}
	}
	storeClosure := func() {
		if s != nil {
			s.store.Reset()
		}
	}
	install := func() {
		if s != nil {
			s.store.OnReset(func() { p = nil })
		}
	}
	install()
	p = &S{}
	logClosure()
	_ = p.X
	storeClosure()
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""

	// Receiver-path-scoped addrHolders: s.box.SetPP(&q) does not taint s.log.
	var q *S
	s.box.SetPP(&q)
	q = &S{}
	s.log.Info("ok")
	_ = q.X
	// Copying s2 := s preserves holderRefs, holderWrites, and addrHolders scoping.
	var r *S
	var deferred func()
	s.store.OnReset(func() { deferred() })
	var writer func()
	s.store.OnReset(func() { writer = func() { r = nil } })
	s2 := s
	s2.log.Info("still ok")
	_ = q.X
	deferred = func() { r = nil }
	r = &S{}
	s2.store.Reset()
	_ = r.X // want "unguarded use of (pointer|non-stable expression) \"r\""
	_ = writer
	s2.box.Clear()
	_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""

	// Indexed field path s.cbs[0] does not taint sibling s.log.
	var idxPtr *S
	if len(s.cbs) > 0 {
		s.cbs[0].OnReset(func() { idxPtr = nil })
		idxPtr = &S{}
		s.log.Info("ok")
		_ = idxPtr.X
		s.cbs[0].Reset()
		_ = idxPtr.X // want "unguarded use of (pointer|non-stable expression) \"idxPtr\""
	}

	// Range overwriting s.store clears {s, "store"} taint.
	var cleared *S
	s.store.OnReset(func() { cleared = nil })
	cleared = &S{}
	for _, s.store = range s.cbs {
		s.store.Reset()
	}
	_ = cleared
}

func closureNonNilWriteEdgeCases(p, q *S) {
	// Unguarded var initialized inside closure is still NG001.
	var unguarded *S
	init := func() { unguarded = &S{} }
	init()
	_ = unguarded.X // want "unguarded use of (pointer|non-stable expression) \"unguarded\""

	// Guarded pointer written with new(S) stays safe.
	if p == nil || q == nil {
		return
	}
	resetNew := func() { p = new(S) }
	resetNew()
	_ = p.X

	// Guarded pointer written with unknown call is still killed.
	resetLoad := func() { q = load() }
	resetLoad()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func knownNilVariantsBlockPromotion(t *testing.T) {
	res1, err1 := open()
	if res1 == nil && err1 == nil {
		_ = res1.X // want "unguarded (use of (pointer|path)|write to map) \"res1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	res2, err2 := open()
	if res2 != nil {
		res2.Close()
	} else {
		if err2 == nil {
			_ = res2.X // want "unguarded (use of (pointer|path)|write to map) \"res2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	res3, err3 := open()
	switch res3 {
	case nil:
		if err3 == nil {
			_ = res3.X // want "unguarded (use of (pointer|path)|write to map) \"res3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	res4, err4 := open()
	if assert.Nil(t, res4) {
		if err4 == nil {
			_ = res4.X // want "unguarded (use of (pointer|path)|write to map) \"res4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	res5, err5 := open()
	if !assert.NotNil(t, res5) {
		if err5 == nil {
			_ = res5.X // want "unguarded (use of (pointer|path)|write to map) \"res5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// flow-2 transferred check history ([R-COPY]/[R-CHECK]): copying res6
	// transfers res6's check history onto alias -> NG004 (while keeping
	// transferredPriorCheck distinct from direct priorNilCheck so subsequent
	// reassignment drops it).
	res6, err6 := open()
	if res6 == nil {
		alias := res6
		if err6 == nil {
			_ = alias.X // want "unguarded (use of (pointer|path)|write to map) \"alias\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Equality with known-nil var propagates knownNil + priorNilCheck (NG004) and blocks promotion.
	var zero *S
	res7, err7 := open()
	if res7 == zero {
		if err7 == nil {
			_ = res7.X // want "unguarded (use of (pointer|path)|write to map) \"res7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Typed-nil reassignment kills errLink and sets knownNil.
	res8, err8 := open()
	res8 = (*S)(nil)
	if err8 == nil {
		_ = res8.X // want "unguarded use of (pointer|non-stable expression) \"res8\""
	}

	// Non-exiting nil check before err check clears knownNil at merge.
	res9, err9 := open()
	if res9 == nil {
		log.Print("nil before err")
	}
	if err9 != nil {
		return
	}
	_ = res9.X

	// require.Nil followed by require.NoError blocks err promotion.
	res10, err10 := open()
	require.Nil(t, res10)
	require.NoError(t, err10)
	_ = res10.X // want "unguarded (use of (pointer|path)|write to map) \"res10\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func knownNilWithErrorsAsEdgeCases(err, otherErr error) {
	// Explicit nil before ok := errors.As still promotes on ok.
	var target *MyErr
	target = nil
	ok := errors.As(err, &target)
	if ok {
		_ = target.Msg
	}

	// Prior contradicted errLink is not revived by an ignored errors.As call.
	res, rerr := openMyErr()
	if res == nil {
		_ = errors.As(otherErr, &res)
		if rerr == nil {
			_ = res.Msg // want "unguarded (use of (pointer|path)|write to map) \"res\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}
}

func policyTrustedUpgradeVsNonPropagatingAndNoLint() {
	// Pointer-receiver method call does NOT upgrade PolicyTrusted -> Proven.
	res1, err1 := open()
	if err1 != nil {
		return
	}
	res1.Method()
	if res1 == nil {
		_ = res1.X // want "unguarded (use of (pointer|path)|write to map) \"res1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Nolint-suppressed deref does NOT upgrade PolicyTrusted -> Proven.
	res2, err2 := open()
	if err2 != nil {
		return
	}
	_ = res2.X //nolint:nilguard
	if res2 == nil {
		_ = res2.X // want "unguarded (use of (pointer|path)|write to map) \"res2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "recvpath")
}

func TestMonotoneAddrHoldersAndUnderlyingStarWrites(t *testing.T) {
	files := map[string]string{
		"addrholders/addrholders.go": `package addrholders

import (
	"log"
	"unsafe"
)

type S struct {
	X int
}

type SPtr *S
type SPtr2 *S
type OtherS struct {
	X int
}

func openA() (*S, error)         { return &S{}, nil }
func openB() (*S, error)         { return &S{}, nil }
func fetch(_ string) (*S, error) { return &S{}, nil }
func keep(_ **S)                 {}
func keepSPtr(_ *SPtr)           {}
func getPP() **S                 { return nil }
func mutateGlobal()              {}
func risky()                     {}
func resetPP(_ **S)              {}

var globalPP **S

// Per [R-JOIN], policyTrusted on one branch does NOT vacuously satisfy an
// errLink on the other branch -> NG001 in both modes; hardProvenNonNil DOES -> 0.
func policyTrustedAndErrLinkJoinBothModes(c bool) error {
	var res *S
	var err error
	if c {
		r, e := openA()
		if e != nil {
			return e
		}
		res = r
	} else {
		res, err = openB()
	}
	if err != nil {
		return err
	}
	_ = res.X // want "unguarded use of (pointer|non-stable expression) \"res\""
	return nil
}

func hardProvenAndErrLinkJoinBothModes(c bool) error {
	var res *S
	var err error
	if c {
		res = &S{}
	} else {
		res, err = openB()
	}
	if err != nil {
		return err
	}
	_ = res.X
	return nil
}

// Paired monotonicity preserved alongside PolicyTrusted join.
func policyTrustedJoinPairedMonotonicity(cond bool) {
	res1, err1 := openA()
	if res1 == nil {
		log.Print("nil")
	}
	if err1 != nil {
		return
	}
	_ = res1.X

	res2, err2 := openA()
	if err2 != nil {
		return
	}
	if cond {
		log.Print("merge")
	}
	if res2 == nil {
		log.Print("nil")
	}
	if err2 != nil {
		return
	}
	_ = res2.X
}

// Monotone empty addrHolders (no spurious fallback on bottom) + complete unknownAddrVar positive controls.
func MonotoneAddrHolderLoopAndControls(a, b *S, xs []int, ext []**S, paramPP **S, seq func(func(**S) bool), addr uintptr, c bool) {
	// Case: pp is only ever nil or &a -> 0 diags on b.X!
	keep(&b)
	if a == nil || b == nil {
		return
	}
	var pp **S
	for range xs {
		if pp != nil {
			*pp = nil
		}
		pp = &a
	}
	_ = b.X

	// Local slice starting empty in loop only ever gets &a -> 0 diags on b.X!
	var localXS []**S
	for range xs {
		if len(localXS) > 0 && localXS[0] != nil {
			*localXS[0] = nil
		}
		localXS = append(localXS, &a)
	}
	_ = b.X

	// Closure over loop-initialized pp starting at nil -> 0 diags on b.X!
	var ppC **S
	clearC := func() {
		if ppC != nil {
			*ppC = nil
		}
	}
	for range xs {
		clearC()
		ppC = &a
	}
	_ = b.X

	// Positive control 1: copy into empty local slice []**S -> NG004.
	b1 := b
	keep(&b1)
	if b1 == nil {
		return
	}
	xs1 := make([]**S, 1)
	copy(xs1, ext)
	if xs1[0] != nil {
		*xs1[0] = nil
	}
	_ = b1.X // want "unguarded (use of (pointer|path)|write to map) \"b1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 2: copy into pre-populated local slice []**S{&a} -> NG004.
	b2 := b
	keep(&b2)
	if b2 == nil {
		return
	}
	xs2 := []**S{&a}
	copy(xs2, ext)
	if xs2[0] != nil {
		*xs2[0] = nil
	}
	_ = b2.X // want "unguarded (use of (pointer|path)|write to map) \"b2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 3: parameter pp **S -> NG004.
	b3 := b
	keep(&b3)
	if b3 == nil {
		return
	}
	if paramPP != nil {
		*paramPP = nil
	}
	_ = b3.X // want "unguarded (use of (pointer|path)|write to map) \"b3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 4: pp = getPP() -> NG004.
	b4 := b
	keep(&b4)
	if b4 == nil {
		return
	}
	pp4 := getPP()
	if pp4 != nil {
		*pp4 = nil
	}
	_ = b4.X // want "unguarded (use of (pointer|path)|write to map) \"b4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 5: pp = &a; if c { pp = getPP() } -> NG004.
	b5 := b
	keep(&b5)
	if b5 == nil {
		return
	}
	pp5 := &a
	if c {
		pp5 = getPP()
	}
	if pp5 != nil {
		*pp5 = nil
	}
	_ = b5.X // want "unguarded (use of (pointer|path)|write to map) \"b5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 6: globalPP cleared to nil then mutated by call -> NG004.
	b6 := b
	keep(&b6)
	if b6 == nil {
		return
	}
	globalPP = nil
	mutateGlobal()
	if globalPP != nil {
		*globalPP = nil
	}
	_ = b6.X // want "unguarded (use of (pointer|path)|write to map) \"b6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 7: IIFE returning captured paramPP -> NG004.
	b7 := b
	keep(&b7)
	if b7 == nil {
		return
	}
	pp7 := func() **S { return paramPP }()
	if pp7 != nil {
		*pp7 = nil
	}
	_ = b7.X // want "unguarded (use of (pointer|path)|write to map) \"b7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 8: &(*paramPP) -> NG004.
	b8 := b
	keep(&b8)
	if b8 == nil {
		return
	}
	if paramPP != nil {
		pp8 := &(*paramPP)
		*pp8 = nil
	}
	_ = b8.X // want "unguarded (use of (pointer|path)|write to map) \"b8\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 9: range-over-func yielding **S -> NG004.
	b9 := b
	keep(&b9)
	if b9 == nil {
		return
	}
	for pp9 := range seq {
		if pp9 != nil {
			*pp9 = nil
		}
	}
	_ = b9.X // want "unguarded (use of (pointer|path)|write to map) \"b9\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 10: unsafe.Pointer(addr) converted to **S -> NG004.
	b10 := b
	keep(&b10)
	if b10 == nil {
		return
	}
	up10 := unsafe.Pointer(addr)
	pp10 := (**S)(up10)
	if pp10 != nil {
		*pp10 = nil
	}
	_ = b10.X // want "unguarded (use of (pointer|path)|write to map) \"b10\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 11: indirect ***S write through interface assertion -> NG004.
	b11 := b
	if b11 == nil {
		return
	}
	pp11 := &a
	ppp11 := &pp11
	var anyPPP any = ppp11
	*(anyPPP.(***S)) = &b11
	*pp11 = nil
	_ = b11.X // want "unguarded (use of (pointer|path)|write to map) \"b11\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// Underlying type comparison on *pp = nil (inline, direct conversion, closure, unknown fallback).
func UnderlyingTypeStarWrites(p1, p2, p3, p4, p5 SPtr, other *OtherS, extPP **S) {
	// Inline named pointer converted via (**S)(&p1) -> NG004.
	if p1 == nil {
		return
	}
	pp1 := (**S)(&p1)
	*pp1 = nil
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Direct conversion *(*(*S))(&p2) = nil -> NG004.
	if p2 == nil {
		return
	}
	*(**S)(&p2) = nil
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Closure with local pp := (**S)(&p3); *pp = nil -> NG004.
	if p3 == nil {
		return
	}
	reset3 := func() {
		pp3 := (**S)(&p3)
		*pp3 = nil
	}
	reset3()
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Closure capturing outer pp := (**S)(&p4) -> NG004.
	if p4 == nil {
		return
	}
	pp4 := (**S)(&p4)
	reset4 := func() {
		if pp4 != nil {
			*pp4 = nil
		}
	}
	reset4()
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Named-to-named underlying match (SPtr vs SPtr2) + unknown **S fallback killing SPtr -> NG004.
	keepSPtr(&p5)
	if p5 == nil {
		return
	}
	if extPP != nil {
		*extPP = nil
	}
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Distinct underlying type *OtherS must NOT kill unrelated *S.
	sOk := &S{}
	keep(&sOk)
	if sOk == nil {
		return
	}
	if other != nil {
		po := &other
		*po = nil
	}
	_ = sOk.X
}

// Direct IIFE unconditional inline defer LIFO exit-state transfer.
func iifeLIFODefers(cond, bad bool) {
	// Positive: unconditional inline defer initializes p -> 0 diags.
	var ok1 *S
	func() {
		defer func() { ok1 = &S{} }()
	}()
	_ = ok1.X

	// Positive LIFO: p = nil runs first, p = &S{} runs second -> 0 diags.
	var ok2 *S
	func() {
		defer func() { ok2 = &S{} }()
		defer func() { ok2 = nil }()
	}()
	_ = ok2.X

	// Positive: unconditional init defer registered before conditional killer runs LAST -> 0 diags.
	var ok3 *S
	func() {
		defer func() { ok3 = &S{} }()
		if cond {
			defer func() { ok3 = nil }()
		}
	}()
	_ = ok3.X

	// Positive: nested defer inside defer -> 0 diags.
	var ok4 *S
	func() {
		defer func() {
			defer func() { ok4 = &S{} }()
		}()
	}()
	_ = ok4.X

	// Positive: defer argument evaluated at registration time (non-nil q captured before q = nil) -> 0 diags.
	var ok5 *S
	func() {
		q := &S{}
		defer func(x *S) { ok5 = x }(q)
		q = nil
	}()
	_ = ok5.X

	// Negative LIFO: p = &S{} runs first, p = nil runs second -> NG001.
	var bad1 *S
	func() {
		defer func() { bad1 = nil }()
		defer func() { bad1 = &S{} }()
	}()
	_ = bad1.X // want "unguarded use of (pointer|non-stable expression) \"bad1\""

	// Negative: conditional defer -> NG001.
	var bad2 *S
	func() {
		if cond {
			defer func() { bad2 = &S{} }()
		}
	}()
	_ = bad2.X // want "unguarded use of (pointer|non-stable expression) \"bad2\""

	// Negative: early return before defer -> NG001.
	var bad3 *S
	func() {
		if cond {
			return
		}
		defer func() { bad3 = &S{} }()
	}()
	_ = bad3.X // want "unguarded use of (pointer|non-stable expression) \"bad3\""

	// Negative: conditional killer registered before unconditional init runs LAST -> NG001.
	var bad4 *S
	func() {
		if cond {
			defer func() { bad4 = nil }()
		}
		defer func() { bad4 = &S{} }()
	}()
	_ = bad4.X // want "unguarded use of (pointer|non-stable expression) \"bad4\""

	// Negative: defer argument evaluated at registration time (nil q captured before q = &S{}) -> NG001.
	var bad5 *S
	func() {
		var q *S
		defer func(x *S) { bad5 = x }(q)
		q = &S{}
	}()
	_ = bad5.X // want "unguarded use of (pointer|non-stable expression) \"bad5\""

	// Negative: recover defer active before risky() + later init defer -> NG001.
	var bad6 *S
	func() {
		defer func() { _ = recover() }()
		risky()
		defer func() { bad6 = &S{} }()
	}()
	_ = bad6.X // want "unguarded use of (pointer|non-stable expression) \"bad6\""

	// Negative: recover defer runs after panicking init defer -> NG001.
	var bad7 *S
	func() {
		defer func() { _ = recover() }()
		defer func() {
			if bad {
				panic("x")
			}
			bad7 = &S{}
		}()
	}()
	_ = bad7.X // want "unguarded use of (pointer|non-stable expression) \"bad7\""

	// Negative: goto reverses AST defer registration order so bad8 = nil runs LAST -> NG001.
	var bad8 *S
	func() {
		goto first
	second:
		defer func() { bad8 = &S{} }()
		return
	first:
		defer func() { bad8 = nil }()
		goto second
	}()
	_ = bad8.X // want "unguarded use of (pointer|non-stable expression) \"bad8\""

	// Depth cap termination: 6 nested defers must terminate cleanly and stay sound.
	var deep *S
	func() {
		defer func() {
			defer func() {
				defer func() {
					defer func() {
						defer func() {
							deep = &S{}
						}()
					}()
				}()
			}()
		}()
	}()
	_ = deep
}
`,
	}
	runFlowPackage(t, files, "addrholders", Config{Strict: false})
	strictAddr := maps.Clone(files)
	strictAddr["addrholders/addrholders.go"] = strings.Replace(
		files["addrholders/addrholders.go"],
		`*(anyPPP.(***S)) = &b11`,
		`*(anyPPP.(***S)) = &b11 // want "unguarded use of (pointer|non-stable expression) \"anyPPP\\.\\(\\*\\*\\*S\\)\""`,
		1,
	)
	runFlowPackage(t, strictAddr, "addrholders", Config{Strict: true})

	// Per [R-JOIN], map-ok policyTrusted does NOT vacuously satisfy an errLink
	// across a merge (both modes report cacheOrFetch), whereas resolving the
	// error inside the !ok branch leaves policyTrusted on both branches
	// (default mode -> 0, strict mode -> NG001).
	mapOkJoinDefault := map[string]string{
		"mapokdef/mapokdef.go": `package mapokdef

type S struct{ X int }

func fetch(_ string) (*S, error) { return &S{}, nil }

func cacheOrFetch(cache map[string]*S, k string) error {
	var err error
	v, ok := cache[k]
	if !ok {
		v, err = fetch(k)
	}
	if err != nil {
		return err
	}
	_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	return nil
}

func cacheOrFetchResolvedInBranch(cache map[string]*S, k string) error {
	v, ok := cache[k]
	if !ok {
		var err error
		v, err = fetch(k)
		if err != nil {
			return err
		}
	}
	_ = v.X
	return nil
}
`,
	}
	mapOkJoinStrict := map[string]string{
		"mapokstrict/mapokstrict.go": `package mapokstrict

type S struct{ X int }

func fetch(_ string) (*S, error) { return &S{}, nil }

func cacheOrFetch(cache map[string]*S, k string) error {
	var err error
	v, ok := cache[k]
	if !ok {
		v, err = fetch(k)
	}
	if err != nil {
		return err
	}
	_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	return nil
}

func cacheOrFetchResolvedInBranch(cache map[string]*S, k string) error {
	v, ok := cache[k]
	if !ok {
		var err error
		v, err = fetch(k)
		if err != nil {
			return err
		}
	}
	_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	return nil
}
`,
	}
	t.Run("map_ok_join_default", func(t *testing.T) {
		runFlowPackage(t, mapOkJoinDefault, "mapokdef", Config{Strict: false})
	})
	t.Run("map_ok_join_strict", func(t *testing.T) {
		runFlowPackage(t, mapOkJoinStrict, "mapokstrict", Config{Strict: true})
	})
}

func TestImplicitPtrRecvCompanionMutationAndGoDeferSpec(t *testing.T) {
	files := map[string]string{
		"implicitrecv/implicitrecv.go": `package implicitrecv

import "go/scanner"

type S struct {
	X int
	Y int
}

type Flag bool

func (f *Flag) Set() {
	if f != nil {
		*f = true
	}
}
func (f *Flag) SetAndRead() Flag {
	if f != nil {
		*f = true
		return *f
	}
	return false
}
func (f Flag) Read() bool { return bool(f) }

type ErrList []error

func (e ErrList) Error() string { return "err" }
func (e *ErrList) Reset() {
	if e != nil {
		*e = nil
	}
}
func (e ErrList) Len() int { return len(e) }

func parse() (*S, ErrList)                   { return &S{}, nil }
func parseScanner() (*S, scanner.ErrorList)  { return &S{}, nil }
func invoke(fn func())                       { fn() }

// --- Repro A: named bool Flag pointer-receiver vs value-receiver ---

func flagPtrRecvDirectCall(p *S) {
	var ok Flag = p != nil
	ok.Set()
	if ok {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func flagPtrRecvMethodValue(p *S) {
	var ok Flag = p != nil
	fn := ok.Set
	if ok {
		// Method value not yet called: ok is still valid.
		_ = p.X
	}
	fn()
	if ok {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func flagPtrRecvPassedAndGoAndDefer(p1, p2, p3 *S) {
	var ok1 Flag = p1 != nil
	invoke(ok1.Set)
	if ok1 {
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	var ok2 Flag = p2 != nil
	go ok2.Set()
	if ok2 {
		_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Deferred pointer-receiver call runs at function return, not synchronously.
	var ok3 Flag = p3 != nil
	defer ok3.Set()
	if ok3 {
		_ = p3.X
	}
}

func flagPtrRecvDirectIIFEAndSwitch(p1, p2, p3 *S) {
	var ok1 Flag = p1 != nil
	func() { ok1.Set() }()
	if ok1 {
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	var ok2 Flag = p2 != nil
	func() { defer ok2.Set() }()
	if ok2 {
		_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	var ok3 Flag = p3 != nil
	switch ok3 {
	case ok3.SetAndRead():
		_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	case true:
		_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func flagValueRecvNegativeControl(p *S) {
	var ok Flag = p != nil
	_ = ok.Read()
	if ok {
		_ = p.X
	}

	fn := ok.Read
	_ = fn()
	if ok {
		_ = p.X
	}
}

// --- Repro B: slice-typed error ErrList & go/scanner.ErrorList ---

func errListPtrRecvDirectAndMethodValue() {
	res1, errs1 := parse()
	errs1.Reset()
	if errs1 == nil {
		_ = res1.X // want "unguarded use of (pointer|non-stable expression) \"res1\""
	}

	res2, errs2 := parse()
	fn2 := errs2.Reset
	if errs2 == nil {
		_ = res2.X
	}
	fn2()
	if errs2 == nil {
		_ = res2.X // want "unguarded use of (pointer|non-stable expression) \"res2\""
	}

	res3, errs3 := parse()
	invoke(errs3.Reset)
	if errs3 == nil {
		_ = res3.X // want "unguarded use of (pointer|non-stable expression) \"res3\""
	}

	res4, errs4 := parse()
	defer errs4.Reset()
	if errs4 == nil {
		_ = res4.X
	}
}

func scannerErrorListPtrRecvDirectAndMethodValue() {
	res1, errs1 := parseScanner()
	errs1.Reset()
	if errs1 == nil {
		_ = res1.X // want "unguarded use of (pointer|non-stable expression) \"res1\""
	}

	res2, errs2 := parseScanner()
	fn2 := errs2.Reset
	fn2()
	if errs2 == nil {
		_ = res2.X // want "unguarded use of (pointer|non-stable expression) \"res2\""
	}
}

func errListValueRecvNegativeControl() {
	res1, errs1 := parse()
	_ = errs1.Len()
	if errs1 == nil {
		_ = res1.X
	}

	fn1 := errs1.Len
	_ = fn1()
	if errs1 == nil {
		_ = res1.X
	}

	res2, errs2 := parseScanner()
	_ = errs2.Error()
	if errs2 == nil {
		_ = res2.X
	}
}

// --- F1-18 locked spec fixtures: go run() & defer cleanup() ---

func f118GoRunInitializedAndGuarded(p2 *S) {
	p := &S{}
	run := func() { p = nil }
	_ = p.X
	go run()
	_ = p.Y // want "unguarded use of (pointer|non-stable expression) \"p\""

	if p2 == nil {
		return
	}
	run2 := func() { p2 = nil }
	_ = p2.X
	go run2()
	_ = p2.Y // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func f118DeferCleanupSafe(c2 *S) {
	c := &S{}
	cleanup := func() { c = nil }
	defer cleanup()
	_ = c.X

	if c2 == nil {
		return
	}
	cleanup2 := func() { c2 = nil }
	defer cleanup2()
	_ = c2.X
}
`,
	}
	runFlowPackageBothModes(t, files, "implicitrecv")
}

func TestEscapedKnownNilClearedOnCalls(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func NotNil(_ TestingT, _ any, _ ...any) {}
func Nil(_ TestingT, _ any, _ ...any)    {}
func True(_ TestingT, _ bool, _ ...any)  {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func NotNil(_ TestingT, _ any, _ ...any) bool { return true }
func Nil(_ TestingT, _ any, _ ...any) bool    { return true }
func True(_ TestingT, _ bool, _ ...any) bool  { return true }
`,
		"escknownnil/escknownnil.go": `package escknownnil

import (
	"log"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X int
}

var cur *S

func initCur()      { cur = &S{X: 1} }
func saveAddr(_ **S) {}
func initSaved()    {}

func pkgVarClearedAfterRealCall(q *S) {
	if cur == nil {
		initCur()
		if q != cur {
			_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
		}
	}
}

func addrTakenLocalClearedAfterRealCall(p, q *S) {
	saveAddr(&p)
	if p == nil {
		initSaved()
		if q != p {
			_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
		}
	}
}

func pkgVarClearedAfterGoAndChanAndIIFE(q1, q2, q3, q4, q5, q6 *S, ch chan struct{}) {
	if cur == nil {
		go initCur()
		if q1 != cur {
			_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
		}
	}
	if cur == nil {
		<-ch
		if q2 != cur {
			_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
		}
	}
	if cur == nil {
		ch <- struct{}{}
		if q3 != cur {
			_ = q3.X // want "unguarded use of (pointer|non-stable expression) \"q3\""
		}
	}
	if cur == nil {
		func() {
			initCur()
		}()
		if q4 != cur {
			_ = q4.X // want "unguarded use of (pointer|non-stable expression) \"q4\""
		}
	}
	if cur == nil {
		func() {
			defer initCur()
		}()
		if q5 != cur {
			_ = q5.X // want "unguarded use of (pointer|non-stable expression) \"q5\""
		}
	}
	isNil := cur == nil
	initCur()
	if isNil {
		if q6 != cur {
			_ = q6.X // want "unguarded use of (pointer|non-stable expression) \"q6\""
		}
	}
}

func pkgVarAndLocalPositiveControls(p, q, r *S, xs []int) {
	if p == nil {
		log.Print("x")
		if q != p {
			_ = q.X
		}
	}
	if cur == nil {
		_ = len(xs)
		if r != cur {
			_ = r.X
		}
	}
}

func unescapedLocalStillFlagsDirectDeref(p *S) {
	if p == nil {
		log.Print("x")
	}
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func rangeOverChanClearsEscapedKnownNil(q1, q2, q3 *S, ch chan int) {
	if cur == nil {
		for range ch {
			if q1 != cur {
				_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
			}
		}
	}
	if cur == nil {
		for v := range ch {
			_ = v
			if q2 != cur {
				_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
			}
		}
	}
	if cur == nil {
		for range ch {
		}
		if q3 != cur {
			_ = q3.X // want "unguarded use of (pointer|non-stable expression) \"q3\""
		}
	}
}

type NamedChan chan struct{}

type NamedChanConstraint interface {
	NamedChan
}

func genericChanRangeClearsEscapedKnownNil[C ~chan int | ~<-chan int](ch C, q1, q2 *S) {
	if cur == nil {
		for v := range ch {
			_ = v
			if q1 != cur {
				_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
			}
		}
	}
	if cur == nil {
		for range ch {
		}
		if q2 != cur {
			_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
		}
	}
}

func genericNamedChanRangeClearsEscapedKnownNil[C NamedChanConstraint](ch C, q *S) {
	if cur == nil {
		for range ch {
			if q != cur {
				_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
			}
		}
	}
}

func genericSliceRangePreservesEscapedKnownNil[T ~[]int](xs T, q *S) {
	if cur == nil {
		for range xs {
			if q != cur {
				_ = q.X
			}
		}
	}
}

type NamedSeq func(func() bool)
type NamedSeqAlt func(func() bool)

type NamedSeqConstraint interface {
	NamedSeq
}

func genericFuncRangeClearsEscapedKnownNil[Seq ~func(func(int) bool)](seq Seq, q1, q2 *S) {
	if cur == nil {
		for v := range seq {
			_ = v
			if q1 != cur {
				_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
			}
		}
	}
	if cur == nil {
		for range seq {
		}
		if q2 != cur {
			_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
		}
	}
}

func genericUnionFuncRangeClearsEscapedKnownNil[Seq NamedSeq | NamedSeqAlt](seq Seq, q1, q2 *S) {
	if cur == nil {
		for range seq {
			if q1 != cur {
				_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
			}
		}
	}
	if cur == nil {
		for range seq {
		}
		if q2 != cur {
			_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
		}
	}
}

func genericNamedFuncRangeClearsEscapedKnownNil[Seq NamedSeqConstraint](seq Seq, q *S) {
	if cur == nil {
		for range seq {
			if q != cur {
				_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
			}
		}
	}
}

func closureWrittenLocalClearedOnCall(register func(func()), fire func(), q *S) {
	var p *S
	register(func() { p = &S{} })
	if p == nil {
		fire()
		if q != p {
			_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
		}
	}
}

func goClosureWrittenLocalClearedOnChanRecv(ch chan struct{}, q *S) {
	var p *S
	go func() {
		p = &S{}
		ch <- struct{}{}
	}()
	if p == nil {
		<-ch
		if q != p {
			_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
		}
	}
}

func closureWrittenViaNestedIIFECleared(register func(func()), fire func(), q1, q2 *S) {
	var p1, p2 *S
	func() {
		register(func() { p1 = &S{} })
	}()
	if p1 == nil {
		fire()
		if q1 != p1 {
			_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
		}
	}
	register(func() { p2 = &S{} })
	if p2 == nil {
		func() {
			fire()
		}()
		if q2 != p2 {
			_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
		}
	}
}

func capturedOuterLocalClearedInsideFuncLit(register func(func()), fire func(), q1, q2 *S) {
	var p *S
	register(func() {
		if p == nil {
			fire()
			if q1 != p {
				_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
			}
		}
	})
	register(func() {
		func() {
			if p == nil {
				fire()
				if q2 != p {
					_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
				}
			}
		}()
	})
	p = &S{}
}

func syncIIFEAndFuncLitLocalPositiveControls(cond bool, q1, q2, q3 *S) {
	var p *S
	func() {
		if cond {
			p = &S{}
		}
	}()
	if p == nil {
		log.Print("x")
		if q1 != p {
			_ = q1.X
		}
	}
	fn := func(param *S) {
		var local *S
		if param == nil {
			log.Print("x")
			if q2 != param {
				_ = q2.X
			}
		}
		if local == nil {
			log.Print("x")
			if q3 != local {
				_ = q3.X
			}
		}
	}
	fn(nil)
}

func refresh() {}

func escapedNonNilDemotedOnCall(p1, p2, p3, p4, p5, p6, bare *S, register func(func()), fire func(), ch chan struct{}) {
	// Package var: explicit re-check after opaque call revokes demoted nonNil -> NG004.
	if cur == nil {
		return
	}
	refresh()
	if cur == nil {
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Package var: non-exiting re-check after opaque call drops nonNil on join -> NG004.
	if cur == nil {
		return
	}
	refresh()
	if cur == nil {
		log.Print("lost")
	}
	_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Package var: negated re-check else branch after opaque call -> NG004.
	if cur == nil {
		return
	}
	refresh()
	if cur != nil {
		_ = cur.X
	} else {
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Package var: saved proven ok-link demoted across call -> re-check revokes -> NG004.
	okCur := cur != nil
	refresh()
	if okCur {
		if cur == nil {
			_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Mixed escaped + unescaped proven ok/falseOk links: only escaped cur is demoted,
	// while bare keeps its Proven link across the call.
	okBoth := cur != nil && bare != nil
	refresh()
	if okBoth {
		if cur == nil {
			_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		if bare == nil {
			log.Print("dead")
		}
		_ = bare.X
	}
	missingAny := cur == nil || bare == nil
	refresh()
	if !missingAny {
		if cur == nil {
			_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		if bare == nil {
			log.Print("dead")
		}
		_ = bare.X
	}

	// Package var: optimistic use WITHOUT re-check after call stays silent (0 diags).
	if cur == nil {
		return
	}
	refresh()
	_ = cur.X

	// Package var: exiting re-check after call restores proven non-nil (0 diags).
	if cur == nil {
		return
	}
	refresh()
	if cur == nil {
		return
	}
	_ = cur.X

	// Package var: direct IIFE containing call and channel sync also demote nonNil -> NG004.
	if cur == nil {
		return
	}
	func() {
		refresh()
	}()
	if cur == nil {
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if cur == nil {
		return
	}
	<-ch
	if cur == nil {
		log.Print("chan lost")
	}
	_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Address-taken local: re-check after opaque call -> NG004 (both variants), no re-check -> 0 diags.
	saveAddr(&p1)
	if p1 == nil {
		return
	}
	initSaved()
	if p1 == nil {
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	saveAddr(&p2)
	if p2 == nil {
		return
	}
	initSaved()
	if p2 == nil {
		log.Print("lost")
	}
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	saveAddr(&p3)
	if p3 == nil {
		return
	}
	initSaved()
	_ = p3.X

	// Closure-written local: re-check after opaque call -> NG004 (both variants), no re-check -> 0 diags.
	register(func() { p4 = nil })
	if p4 == nil {
		return
	}
	fire()
	if p4 == nil {
		_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	register(func() { p5 = nil })
	if p5 == nil {
		return
	}
	fire()
	if p5 == nil {
		log.Print("lost")
	}
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	register(func() { p6 = nil })
	if p6 == nil {
		return
	}
	fire()
	_ = p6.X

	// Captured outer local inside FuncLit: reassigned in enclosing scope -> re-check after call -> NG004, no re-check -> 0 diags.
	var capPtr *S
	register(func() {
		if capPtr == nil {
			return
		}
		fire()
		if capPtr == nil {
			_ = capPtr.X // want "unguarded (use of (pointer|path)|write to map) \"capPtr\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	})
	register(func() {
		if capPtr == nil {
			return
		}
		fire()
		_ = capPtr.X
	})
	capPtr = &S{}

	// Positive control: unescaped bare local keeps Proven nonNil across opaque calls (0 diags).
	if bare == nil {
		return
	}
	log.Print("x")
	if bare == nil {
		log.Print("dead")
	}
	_ = bare.X
}

type Config struct {
	Name string
}

func loadConfig() *Config        { return &Config{Name: "ok"} }
func loadConfigErr() (*Config, error) { return &Config{Name: "ok"}, nil }

func readOnlyCapturedOuterPositiveControls(cfg *Config, items []*Config) func() {
	// Single-init local variable never reassigned or address-taken.
	localCfg := loadConfig()

	// Nested FuncLit and nested direct IIFE capturing read-only outer param/local.
	nested := func() func() {
		return func() {
			if cfg == nil || localCfg == nil {
				return
			}
			log.Print("x")
			if cfg != nil {
				log.Print("y")
			}
			if localCfg != nil {
				log.Print("z")
			}
			_ = cfg.Name
			_ = localCfg.Name
			func() {
				if cfg == nil {
					return
				}
				log.Print("inner")
				if cfg != nil {
					log.Print("inner-y")
				}
				_ = cfg.Name
			}()
		}
	}
	_ = nested

	// Per-iteration range variable is read-only inside closure.
	for _, item := range items {
		fn := func() {
			if item == nil {
				return
			}
			log.Print("x")
			if item != nil {
				log.Print("y")
			}
			_ = item.Name
		}
		_ = fn
	}

	return func() {
		if cfg == nil {
			return
		}
		log.Print("x")
		if cfg != nil {
			log.Print("y")
		}
		_ = cfg.Name
	}
}

func mutatedCapturedOuterNegativeControls(cfgParam *Config, items []*Config, register func(func()), fire func()) {
	// Reassigned via := re-use of existing outer variable.
	redefCfg, err := loadConfigErr()
	_ = err
	register(func() {
		if redefCfg == nil {
			return
		}
		fire()
		if redefCfg != nil {
			log.Print("y")
		}
		_ = redefCfg.Name // want "unguarded (use of (pointer|path)|write to map) \"redefCfg\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	})
	redefCfg, err2 := loadConfigErr()
	_ = err2

	// Mutated via range assignment into outer variable.
	var rangeCfg *Config
	register(func() {
		if rangeCfg == nil {
			return
		}
		fire()
		if rangeCfg == nil {
			_ = rangeCfg.Name // want "unguarded (use of (pointer|path)|write to map) \"rangeCfg\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	})
	for _, rangeCfg = range items {
	}

	// Parameter mutated by sibling direct IIFE in enclosing function, observed in nested FuncLit.
	register(func() {
		register(func() {
			if cfgParam == nil {
				return
			}
			fire()
			if cfgParam == nil {
				_ = cfgParam.Name // want "unguarded (use of (pointer|path)|write to map) \"cfgParam\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
			}
		})
	})
	func() {
		cfgParam = nil
	}()
}

var (
	ready   bool
	missing bool
)

func refreshInt() int   { return 1 }
func lookup() *S        { return nil }
func saveBoolAddr(_ *bool) {}

func sameStmtParallelAssignEscapedEffects(p, q1 *S, b bool, xs []int, ch chan int) {
	// (a) Parallel assignment with sibling call demotes escaped okProven -> NG004 on re-check.
	ok, _ := cur != nil && b, refreshInt()
	if ok {
		if cur == nil {
			log.Print("lost")
		}
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Optimistic use without re-check stays silent.
	okOpt, _ := cur != nil && b, refreshInt()
	if okOpt {
		_ = cur.X
	}

	// Parallel assignment with sibling call drops escaped trueNilLink -> NG001.
	isNil, _ := cur == nil && b, refreshInt()
	if isNil {
		if q1 != cur {
			_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
		}
	}

	// Parallel assignment with sibling call demotes escaped falseProven -> NG004 on re-check.
	notNil, _ := cur == nil || b, refreshInt()
	if !notNil {
		if cur == nil {
			log.Print("lost")
		}
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Direct equality with sibling call or channel receive also demotes escaped okProven.
	okDirect, _ := cur != nil, refreshInt()
	if okDirect {
		if cur == nil {
			log.Print("lost")
		}
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	okChan, _ := cur != nil && b, <-ch
	if okChan {
		if cur == nil {
			log.Print("lost")
		}
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Positive controls: unescaped local keeps Proven, builtin len does not trigger escape,
	// and optimistic pointer copy across sibling call stays silent.
	okLocal, _ := p != nil && b, refreshInt()
	if okLocal {
		if p == nil {
			log.Print("dead")
		}
		_ = p.X
	}
	okLen, _ := cur != nil && b, len(xs)
	if okLen {
		if cur == nil {
			log.Print("dead")
		}
		_ = cur.X
	}
	if cur == nil {
		return
	}
	copyCur, _ := cur, refreshInt()
	_ = copyCur.X
}

func switchCaseEscapedEffects(p, q1, q2, q3, q4 *S, chPtr chan *S) {
	// (b) Prior case real call invalidates case nil knownNil on escaped tag -> NG001.
	switch cur {
	case lookup():
		return
	case nil:
		if q1 != cur {
			_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
		}
	}

	// Prior case real call demotes default != nil refinement to policyTrusted -> NG004 on re-check.
	switch cur {
	case lookup():
		return
	case nil:
		return
	default:
		if cur == nil {
			log.Print("lost")
		}
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Optimistic use in default without re-check stays silent.
	switch cur {
	case lookup():
		return
	case nil:
		return
	default:
		_ = cur.X
	}

	// Prior case channel receive also invalidates case nil knownNil on escaped tag -> NG001.
	switch cur {
	case <-chPtr:
		return
	case nil:
		if q2 != cur {
			_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
		}
	}

	// Positive control: unescaped local switch tag keeps knownNil and Proven across case lookup().
	switch p {
	case lookup():
		return
	case nil:
		if q3 != p {
			_ = q3.X
		}
	default:
		if p == nil {
			log.Print("dead")
		}
		_ = p.X
	}

	// Positive control: case nil BEFORE case lookup() keeps knownNil on cur.
	switch cur {
	case nil:
		if q4 != cur {
			_ = q4.X
		}
	case lookup():
		return
	}
}

func testifyPostArgEscapedEffects(t *testing.T, p1, p2, q1, q2, q3, q4, q5 *S, ch chan int) {
	// (c) require.NotNil with post-target real call demotes escaped cur -> NG004 on re-check.
	require.NotNil(t, cur, refreshInt())
	if cur == nil {
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	require.NotNil(t, cur, refreshInt())
	if cur == nil {
		log.Print("lost")
	}
	_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Optimistic use after require.NotNil without re-check stays silent.
	require.NotNil(t, cur, refreshInt())
	_ = cur.X

	// require.Nil with post-target real call skips knownNil on escaped cur -> NG001.
	require.Nil(t, cur, refreshInt())
	if q1 != cur {
		_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
	}

	// assert.NotNil / assert.Nil with post-target real call demote / skip knownNil.
	if assert.NotNil(t, cur, refreshInt()) {
		if cur == nil {
			_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}
	if !assert.NotNil(t, cur, refreshInt()) {
		if q2 != cur {
			_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
		}
	}
	if assert.Nil(t, cur, refreshInt()) {
		if q3 != cur {
			_ = q3.X // want "unguarded use of (pointer|non-stable expression) \"q3\""
		}
	}
	if !assert.Nil(t, cur, refreshInt()) {
		if cur == nil {
			_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Channel receive in post-target arg also demotes escaped cur.
	require.NotNil(t, cur, <-ch)
	if cur == nil {
		_ = cur.X // want "unguarded (use of (pointer|path)|write to map) \"cur\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Positive controls: unescaped locals keep Proven and knownNil even with post-target call.
	require.NotNil(t, p1, refreshInt())
	if p1 == nil {
		log.Print("dead")
	}
	_ = p1.X

	require.Nil(t, p2, refreshInt())
	if q4 != p2 {
		_ = q4.X
	}

	// Positive control: escaped cur without post-target call/recv keeps Proven.
	require.NotNil(t, cur, "msg")
	if cur == nil {
		log.Print("dead")
	}
	_ = cur.X
	_ = q5
}

func testifyRequireNilNoPostCallPositiveControl(t *testing.T, q *S) {
	require.Nil(t, cur, "msg")
	if q != cur {
		_ = q.X
	}
}

func escapedCompanionBoolLinks(t *testing.T, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, q1, q2, q3, q4 *S) {
	// Package-level ready bool: demoted across call -> re-check revokes -> NG004.
	ready = p1 != nil
	refresh()
	if ready {
		if p1 == nil {
			log.Print("lost")
		}
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Package-level ready bool: optimistic use without re-check stays silent.
	ready = p2 != nil
	refresh()
	if ready {
		_ = p2.X
	}

	// Package-level missing bool: trueNilLink cleared across call -> NG001.
	missing = p3 == nil
	refresh()
	if missing && q1 != p3 {
		_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
	}

	// Package-level missing bool: provenFalseOkLink demoted across call -> NG004.
	missing = p4 == nil
	refresh()
	if !missing {
		if p4 == nil {
			log.Print("lost")
		}
		_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Package-level ready bool: falseNilLink cleared across call -> NG001.
	ready = p5 != nil
	refresh()
	if !ready && q2 != p5 {
		_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
	}

	// Direct IIFE calling refresh() without referencing ready still demotes ready's link.
	ready = p6 != nil
	func() {
		refresh()
	}()
	if ready {
		if p6 == nil {
			log.Print("lost")
		}
		_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Same-statement parallel assign to escaped bool with sibling call demotes / clears nil links.
	ready, _ = p7 != nil, refreshInt()
	if ready {
		if p7 == nil {
			log.Print("lost")
		}
		_ = p7.X // want "unguarded (use of (pointer|path)|write to map) \"p7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	missing, _ = p8 == nil, refreshInt()
	if missing && q3 != p8 {
		_ = q3.X // want "unguarded use of (pointer|non-stable expression) \"q3\""
	}

	// Testify require.True with escaped bool target and post-target call.
	ready = p9 != nil
	require.True(t, ready, refreshInt())
	if p9 == nil {
		log.Print("lost")
	}
	_ = p9.X // want "unguarded (use of (pointer|path)|write to map) \"p9\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	missing = p10 == nil
	require.True(t, missing, refreshInt())
	if q4 != p10 {
		_ = q4.X // want "unguarded use of (pointer|non-stable expression) \"q4\""
	}
}

func escapedLocalAndCapturedBoolLinks(p1, p2, p3, p4, p5, p6, q1, q2, q3 *S, register func(func()), fire func()) {
	// Address-taken local bools.
	var addrReady, addrMissing bool
	saveBoolAddr(&addrReady)
	saveBoolAddr(&addrMissing)

	addrReady = p1 != nil
	refresh()
	if addrReady {
		if p1 == nil {
			log.Print("lost")
		}
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	addrMissing = p2 == nil
	refresh()
	if addrMissing && q1 != p2 {
		_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
	}

	// Closure-written local bools.
	var cwReady, cwMissing bool
	register(func() {
		cwReady = true
		cwMissing = true
	})

	cwReady = p3 != nil
	fire()
	if cwReady {
		if p3 == nil {
			log.Print("lost")
		}
		_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	cwMissing = p4 == nil
	fire()
	if cwMissing && q2 != p4 {
		_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
	}

	// Captured outer mutated bool inside FuncLit.
	var capReady, capMissing bool
	register(func() {
		capReady = p5 != nil
		fire()
		if capReady {
			if p5 == nil {
				log.Print("lost")
			}
			_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}

		capMissing = p6 == nil
		fire()
		if capMissing && q3 != p6 {
			_ = q3.X // want "unguarded use of (pointer|non-stable expression) \"q3\""
		}
	})
	capReady = true
	capMissing = true
}

func localBoolPositiveControls(p1, p2, p3, q1, q2 *S, register func(func()), fire func()) {
	// Unescaped local bools keep Proven and knownNil links across calls and parallel assign.
	localReady := p1 != nil
	refresh()
	if localReady {
		if p1 == nil {
			log.Print("dead")
		}
		_ = p1.X
	}

	localMissing := p2 == nil
	refresh()
	if localMissing && q1 != p2 {
		_ = q1.X
	}

	localOk, _ := p3 != nil, refreshInt()
	if localOk {
		if p3 == nil {
			log.Print("dead")
		}
		_ = p3.X
	}

	// Unescaped local bool keeps Proven across a direct IIFE containing an opaque call.
	roReady := p1 != nil
	func() {
		refresh()
	}()
	if roReady {
		if p1 == nil {
			log.Print("dead")
		}
		_ = p1.X
	}
	_ = register
	_ = fire
	_ = q2
}

var sharedPkg *S

func openEsc() (*S, error) { return &S{}, nil }

func escapedCompanionLinksPreservedAcrossOpaqueCallsInNilBranch(register func(func())) error {
	// Package-scope variable: errLink preserved across opaque log inside if shared == nil.
	var err error
	sharedPkg, err = openEsc()
	if sharedPkg == nil {
		log.Print("nil")
	}
	if err != nil {
		return err
	}
	_ = sharedPkg.X

	// Package-scope variable: okLink & falseOkLink derived from err == nil / err != nil
	// preserved across opaque log inside if shared == nil in both default and strict modes.
	sharedPkg, err = openEsc()
	ok := err == nil
	notOk := err != nil
	if sharedPkg == nil {
		log.Print("nil")
	}
	if ok {
		_ = sharedPkg.X
	}
	if !notOk {
		_ = sharedPkg.X
	}

	// Address-taken local (&p): errLink preserved across opaque log inside if p == nil.
	var addrLocal *S
	saveAddr(&addrLocal)
	addrLocal, err = openEsc()
	if addrLocal == nil {
		log.Print("nil")
	}
	if err != nil {
		return err
	}
	_ = addrLocal.X

	// Closure-written local (may-nil): errLink preserved across opaque log inside if p == nil.
	var closNil *S
	register(func() { closNil = nil })
	closNil, err = openEsc()
	if closNil == nil {
		log.Print("nil")
	}
	if err != nil {
		return err
	}
	_ = closNil.X

	// Closure-written local (non-nil-only): errLink preserved across opaque log inside if p == nil.
	var closNonNil *S
	register(func() { closNonNil = &S{} })
	closNonNil, err = openEsc()
	if closNonNil == nil {
		log.Print("nil")
	}
	if err != nil {
		return err
	}
	_ = closNonNil.X
	return nil
}
`,
	}
	runFlowPackageBothModes(t, files, "escknownnil")
}
