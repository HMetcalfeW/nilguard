package flow1ok

import (
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log"
	"net/http"
	"net/http/httptest"
	"os"
	"runtime"
	"sync"
	"testing"
	"time"
	"unsafe"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X    int
	Next *S
}

func (s *S) Method()   {}
func (s *S) Close()    {}
func (s S) ValMethod() {}

func register(_ func()) {}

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
func open2() (*S, error)       { return &S{}, nil }
func openTwo() (*S, *S, error) { return &S{}, &S{}, nil }
func getPtr() *S               { return &S{} }
func newClient() *http.Client  { return &http.Client{} }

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

func errorsAsPreservesNonNil(err error) {
	t := &MyErr{Msg: "fallback"}
	if !errors.As(err, &t) {
		_ = t.Msg
	}

	t2 := &MyErr{Msg: "fallback"}
	_ = errors.As(err, &t2)
	_ = t2.Msg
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

func terminatorLogPanic(p, q, r *S) {
	if p == nil {
		log.Panic("nil p")
	}
	if q == nil {
		log.Panicf("nil q: %v", q)
	}
	if r == nil {
		log.Panicln("nil r")
	}
	_ = p.X
	_ = q.X
	_ = r.X
}

func terminatorLoggerPanic(p, q, r *S) {
	logger := &log.Logger{}
	if p == nil {
		logger.Panic("nil p")
	}
	if q == nil {
		logger.Panicf("nil q: %v", q)
	}
	if r == nil {
		logger.Panicln("nil r")
	}
	_ = p.X
	_ = q.X
	_ = r.X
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

func testifyRequireTrueFalsePkg(t *testing.T, p, q, r, s *S) {
	require.True(t, p != nil)
	_ = p.X
	require.Truef(t, q != nil, "expected non-nil")
	_ = q.X
	require.False(t, r == nil)
	_ = r.X
	require.Falsef(t, s == nil, "expected non-nil")
	_ = s.X

	req := require.New(t)
	res, err := open()
	req.True(err == nil)
	_ = res.X
	res2, err2 := open()
	req.False(err2 != nil)
	_ = res2.X
}

func testifyAssertTrueFalseInCond(t *testing.T, p, q, r *S) {
	if !assert.True(t, p != nil) {
		return
	}
	_ = p.X

	if assert.False(t, q == nil) {
		_ = q.X
	}

	a := assert.New(t)
	if a.Truef(r != nil, "msg") {
		_ = r.X
	}
}

func testifyRequireNoErrorPkg(t *testing.T) {
	res, err := open()
	require.NoError(t, err)
	_ = res.X

	res2, err2 := open()
	require.NoErrorf(t, err2, "unexpected error")
	_ = res2.X

	res3, err3 := open()
	require.Nil(t, err3)
	_ = res3.X

	res4, err4 := open()
	require.Nilf(t, err4, "unexpected error")
	_ = res4.X

	r := require.New(t)
	res5, err5 := open()
	r.Nil(err5)
	_ = res5.X
}

func testifyRequireAssertions(t *testing.T, p *S) {
	r := require.New(t)
	r.NotNil(p)
	_ = p.X

	res, err := open()
	r.NoError(err)
	_ = res.X
}

func testifyAssertAssertions(t *testing.T, p, q *S) {
	a := assert.New(t)
	if a.NotNil(p) {
		_ = p.X
	}
	if !a.Nil(q) {
		_ = q.X
	}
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

	a := assert.New(t)
	res2, err2 := open()
	if a.NoErrorf(err2, "msg") {
		_ = res2.X
	}

	res3, err3 := open()
	if assert.Nil(t, err3) {
		_ = res3.X
	}

	res4, err4 := open()
	if assert.Nilf(t, err4, "msg") {
		_ = res4.X
	}

	res5, err5 := open()
	if !a.Nil(err5) {
		return
	}
	_ = res5.X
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

func ptrEqualityWithNonNil(p, q *S) {
	known := &S{}
	if p == known {
		_ = p.X
	}
	if q != known {
		return
	}
	_ = q.X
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

// --- Double err/ok checks and retry loops ---

func logErr(_ error) {}

func doubleErrCheck() {
	res, err := open()
	if err != nil {
		logErr(err)
	}
	if err != nil {
		return
	}
	_ = res.X
}

func doubleErrCheckCompound(verbose bool) {
	res, err := open()
	if err != nil && verbose {
		logErr(err)
	}
	if err != nil {
		return
	}
	_ = res.X
}

func retryLoopConstBound() {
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

func retryLoopRangeConstInt() {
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

func retryLoopWhileErr() {
	p, err := open()
	for i := 0; i < 3 && err != nil; i++ {
		p, err = open()
	}
	if err != nil {
		return
	}
	_ = p.X
}

func retryLoopForTrue() {
	var p *S
	var err error
	for true {
		p, err = open()
		if err == nil {
			break
		}
	}
	_ = p.X
}

func retryLoopForNotFalse() {
	var p *S
	var err error
	for !false {
		p, err = open()
		if err == nil {
			break
		}
	}
	_ = p.X
}

// --- Address-of package var, guarded pointer fields, and defer &x ---

type TLSConfig struct {
	Enabled bool
}

type ServerConfig struct {
	TLS TLSConfig
}

type Conn struct {
	ID int
}

func (c *Conn) Do() error {
	if c == nil {
		return nil
	}
	return nil
}

func closeConn(_ **Conn) {}

func addrOfPkgVarAndGuardedField(cfg *ServerConfig) {
	outPtr := &os.Stdout
	_ = *outPtr

	if cfg == nil {
		return
	}
	t := &cfg.TLS
	_ = t.Enabled
}

func deferAddrOfGuardedConn(conn *Conn) error {
	if conn == nil {
		return nil
	}
	defer closeConn(&conn)
	return conn.Do()
}

// --- Closures preserving non-nil facts ---

type Req struct {
	A int
	B int
	C int
}

func serveReq(h func(*Req))        { h(&Req{A: 1, B: 2, C: 3}) }
func serveCode(h func(*Req)) int   { h(&Req{A: 1, B: 2, C: 3}); return 200 }
func runErr(fn func() error) error { return fn() }
func checkInt(_ int)               {}

func readOnlyClosureKeepsGuard(p *S) {
	if p == nil {
		return
	}
	fn := func() { _ = 1 }
	fn()
	_ = p.X
}

func shadowedParamClosureKeepsGuard(p *S) {
	if p == nil {
		return
	}
	fn := func(p *S) { p = nil }
	fn(p)
	_ = p.X
}

func directCallsAfterClosureCaptureSafe(t *testing.T) {
	var got *Req
	h := func(r *Req) { got = r }
	serveReq(h)
	require.NotNil(t, got)
	checkInt(got.A)
	checkInt(got.B)
	checkInt(got.C)
}

func httptestServerClosureAndStatusCodeSafe(t *testing.T) {
	var got *http.Request
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		got = r
		w.WriteHeader(http.StatusOK)
	}))
	require.NotNil(t, srv)
	defer srv.Close()

	resp, err := http.Get(srv.URL)
	require.NoError(t, err)
	defer resp.Body.Close()
	require.NotNil(t, got)
	require.Equal(t, http.StatusOK, resp.StatusCode)
	_ = got.Method
}

func basicReturnFromClosureCallDoesNotTaint(t *testing.T) {
	var got *Req
	h := func(r *Req) { got = r }
	code := serveCode(h)
	require.NotNil(t, got)
	require.Equal(t, 200, code)
	_ = got.A
}

func singleErrReturnFromClosureCallDoesNotTaint(t *testing.T) {
	var got *S
	err := runErr(func() error {
		got = &S{X: 1}
		return nil
	})
	require.NoError(t, err)
	require.NotNil(t, got)
	logErr(err)
	_ = got.X
}

func unrelatedCancelFuncDoesNotKillClosureTarget(t *testing.T, ctx context.Context) {
	var got *Req
	h := func(r *Req) { got = r }
	serveReq(h)
	_, cancel := context.WithCancel(ctx)
	require.NotNil(t, got)
	cancel()
	_ = got.A
}

func testingTRunDoesNotTaintTestingT(t *testing.T) {
	var got *S
	t.Run("sub", func(t *testing.T) {
		got = &S{X: 1}
	})
	require.NotNil(t, got)
	require.Equal(t, 1, got.X)
	_ = got.X
}

func nonMutatingRangeOverFuncKeepsGuard(p *S) {
	if p == nil {
		return
	}
	seq := func(yield func(int) bool) {
		yield(1)
	}
	for range seq {
		_ = p.X
	}
	_ = p.X
}

// --- Negative boolean-variable alias and boolean constant comparisons ---

func negativeBoolAlias(p *S) {
	missing := p == nil
	if missing {
		return
	}
	_ = p.X
}

func negativeBoolAliasNot(p *S) {
	missing := p == nil
	if !missing {
		_ = p.X
	}
	if missing == false {
		_ = p.X
	}
}

func boolConstComparisons(t *testing.T, p *S, err error) {
	var target *MyErr
	if errors.As(err, &target) == false {
		return
	}
	_ = target.Msg

	if assert.NotNil(t, p) == false {
		return
	}
	_ = p.X

	if (p != nil) == true {
		_ = p.X
	}

	switch true {
	case p != nil:
		_ = p.X
	}
}

// --- Pointer-receiver method values & per-holder closure precision ---

func ptrMethodValueDoesNotDeref(p *S) {
	f := p.Method
	_ = f
	register(p.Method)
}

func onceDoAndUnrelatedClosureSafe() {
	var once sync.Once
	var cfg *S
	once.Do(func() { cfg = getPtr() })
	if cfg == nil {
		return
	}
	total := 0
	add := func(n int) { total += n }
	add(1)
	_ = cfg.X
}

func distinctPointerClosuresKeepUnrelatedGuard() {
	var a, b *S
	setA := func() { a = nil }
	setB := func() { b = nil }
	_ = setA
	a = &S{}
	b = &S{}
	setB()
	_ = a.X
	_ = b
}

func httptestClientGetAndReadAllSafe(t *testing.T) {
	var got *http.Request
	srv := httptest.NewServer(http.HandlerFunc(func(_ http.ResponseWriter, r *http.Request) {
		got = r
	}))
	require.NotNil(t, srv)
	defer srv.Close()

	cli := srv.Client()
	require.NotNil(t, cli)
	resp, err := cli.Get(srv.URL)
	require.NoError(t, err)
	require.NotNil(t, got)
	defer resp.Body.Close()
	_, _ = io.ReadAll(resp.Body)
	_ = got.Method
}

func indirectPtrAliasWriteNonNilSafe(p *S) {
	pp := &p
	if p == nil {
		return
	}
	*pp = &S{}
	_ = p.X
}

// --- Per-write RHS closure precision, non-mutating &p, proven non-nil, and err-link merges ---

func onceDoHttpClientMultipleCallsSafe() {
	var once sync.Once
	var client *http.Client
	once.Do(func() {
		client = newClient()
	})
	if client == nil {
		return
	}
	_, _ = client.Get("a")
	_, _ = client.Get("b")
}

func httptestRequestMethodsSafe(t *testing.T) {
	var got *http.Request
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		got = r
		w.WriteHeader(http.StatusOK)
	}))
	require.NotNil(t, srv)
	defer srv.Close()

	cli := srv.Client()
	require.NotNil(t, cli)
	resp, err := cli.Get(srv.URL)
	require.NoError(t, err)
	defer resp.Body.Close()

	require.NotNil(t, got)
	require.NotNil(t, got.URL)
	_, _, _ = got.BasicAuth()
	_ = got.Header.Get("X-Test")
	_ = got.URL.Path
}

func takeAddrWithoutCallKeepsGuard(p *S) {
	if p == nil {
		return
	}
	pp := &p
	_ = pp
	_ = p.X
}

func provenNonNilSurvivesRedundantNilCheck() {
	p := &S{}
	if p == nil {
		return
	}
	_ = p.X

	q := &S{}
	if q == nil {
		log.Print("unreachable")
	}
	_ = q.X
}

func errLinkBothBranchesOpenSafe(cond bool) {
	var res *S
	var err error
	if cond {
		res, err = open()
	} else {
		res, err = open2()
	}
	if err != nil {
		return
	}
	_ = res.X
}

func errLinkOneBranchAllocMergeSafe(cond bool) {
	var res *S
	var err error
	if cond {
		res = &S{}
	} else {
		res, err = open()
	}
	if err != nil {
		return
	}
	_ = res.X
}

func errLinkShortCircuitSafe() int {
	res, err := open()
	if err == nil && res.X > 0 {
		return res.X
	}
	res2, err2 := open()
	if err2 != nil || res2.X > 0 {
		return 1
	}
	return 0
}

// --- Foreign stdlib handles, non-closure receivers, proven bool aliases, concrete ptr error ---

type Config struct {
	Name string
}

type User struct {
	Name string
}

type Tx struct{}

type DB struct {
	conn *os.File
	name string
}

func (db *DB) View(fn func(*Tx) error) error { return fn(&Tx{}) }
func (db *DB) Sync()                         {}
func loadUser() *User                        { return &User{Name: "a"} }
func wrapErr(errp *error)                    { _ = errp }

type ParseErr struct {
	Code int
}

func (e *ParseErr) Error() string {
	if e == nil {
		return ""
	}
	return "parse error"
}

func parse() (*S, *ParseErr) { return &S{}, nil }

func jsonUnmarshalThenStdlibHandlesSafe(b []byte) {
	var cfg *Config
	if err := json.Unmarshal(b, &cfg); err != nil {
		return
	}
	if cfg == nil {
		return
	}
	_, _ = fmt.Fprintln(os.Stderr, "loaded")
	log.Println("loaded")
	_ = cfg.Name
}

func deferWrapErrThenStdlibLogSafe() {
	res, err := open()
	defer wrapErr(&err)
	log.Println("before check")
	if err != nil {
		return
	}
	_, _ = fmt.Fprintln(os.Stderr, "after check")
	log.Println("after check")
	_ = res.X
}

func dbViewThenSyncSafe(db *DB) {
	if db == nil {
		return
	}
	var u *User
	err := db.View(func(_ *Tx) error {
		u = loadUser()
		return nil
	})
	if err != nil || u == nil {
		return
	}
	db.Sync()
	_ = u.Name
}

func negativeBoolAliasPreservesProvenSafe(p *S) {
	missing := p == nil
	if missing {
		return
	}
	if p == nil {
		_ = 1
	}
	_ = p.X
}

func concretePtrErrNonSelfLinkSafe() {
	_, perr := parse()
	if perr != nil {
		_ = perr.Code
	}
}

// --- Receiver-path closure tainting, opaque addr receivers, non-nil closure writes, knownNil merges, and deref upgrade ---

type TxStore interface {
	Tx(fn func() error) error
}

type InfoLogger interface {
	Info(msg string)
}

type AppService struct {
	store TxStore
	log   InfoLogger
}

func receiverPathScopedSiblingCallSafe(s *AppService) {
	if s == nil {
		return
	}
	var u *User
	err := s.store.Tx(func() error {
		u = loadUser()
		return nil
	})
	if err != nil || u == nil {
		return
	}
	s.log.Info("x")
	_ = u.Name
}

func jsonDecoderDecodeThenMoreSafe(r io.Reader) {
	dec := json.NewDecoder(r)
	if dec == nil {
		return
	}
	var cfg *Config
	_ = dec.Decode(&cfg)
	if cfg == nil {
		return
	}
	_ = dec.More()
	_ = cfg.Name
}

func sqlRowScanThenErrSafe(row *sql.Row) {
	if row == nil {
		return
	}
	var u *User
	_ = row.Scan(&u)
	if u == nil {
		return
	}
	_ = row.Err()
	_ = u.Name
}

func closureGuaranteedNonNilWriteSafe(p *S) {
	if p == nil {
		return
	}
	reset := func() { p = &S{} }
	reset()
	_ = p.X
}

func deferCloseBeforeErrCheckSafe() {
	res, err := open()
	if res != nil {
		defer res.Close()
	}
	if err != nil {
		return
	}
	_ = res.X
}

// --- Loop proven bool aliases, guaranteed non-nil closure/indirect writes clearing knownNil, and bool-alias inverse ---

func loopProvenBoolAliasSafe(nodes []*S) {
	var prev *S
	for _, n := range nodes {
		hasPrev := prev != nil
		if hasPrev {
			_ = prev.X
		}
		prev = n
	}

	var prev2 *S
	for _, n := range nodes {
		first := prev2 == nil
		if !first {
			_ = prev2.X
		}
		prev2 = n
	}
}

func onceDoAndIndirectNonNilClearKnownNilSafe() {
	var p *S
	var once sync.Once
	once.Do(func() { p = &S{} })
	ok := p != nil
	if ok {
		_ = p.X
	}

	res1, err1 := open()
	if res1 == p {
		if err1 == nil {
			_ = res1.X
		}
	}

	var q *S
	qp := &q
	*qp = &S{}
	res2, err2 := open()
	if res2 == q {
		if err2 == nil {
			_ = res2.X
		}
	}
}

func boolAliasNilInverseSafe() {
	res, err := open()
	if err != nil {
		return
	}
	missing := res == nil
	if !missing {
		_ = res.X
	}
}

// --- Assigned/returned nested FuncLit precision & unrelated outer closure in nested FuncLit ---

func assignedNestedClosureNotInvokedUntilCalledSafe(p *S) {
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
}

func returnedNestedClosureNotInvokedUntilCalledSafe(p *S) {
	if p == nil {
		return
	}
	makeReset := func() func() {
		return func() { p = nil }
	}
	fn := makeReset()
	_ = p.X
	fn()
}

func unrelatedOuterClosureDoesNotKillNestedGuardSafe(p *S) {
	total := 0
	add := func(n int) { total += n }
	run := func() {
		if p == nil {
			return
		}
		add(1)
		_ = p.X
	}
	run()
}

// --- Direct IIFE exit adoption, type-switch case nil errLinks, and defer vs switch tag ---

func directIIFEInitializesNilPointerSafe(c *S) {
	if c == nil {
		func() {
			c = &S{}
		}()
	}
	_ = c.X
}

func directIIFEBranchNonNilKeepsGuardSafe(p *S, cond bool) {
	if p == nil {
		return
	}
	func() {
		if cond {
			p = &S{}
		}
	}()
	_ = p.X
}

func typeSwitchCaseNilUnlocksErrLinkSafe() {
	res, err := open()
	switch e := err.(type) {
	case nil:
		_ = res.X
	case *MyErr:
		_ = e
	}

	res2, err2 := open()
	switch err2.(type) {
	case nil:
		_ = res2.X
	}
}

func deferMutatingClosureDoesNotBreakSwitchTagSafe(p *S) {
	defer func() { p = nil }()
	switch p {
	case getPtr():
		return
	case nil:
		return
	default:
		_ = p.X
	}
}

func noopCleanup() {}

func directIIFENoPanicRecoverAndNonRecoveringDeferSafe(bad bool) {
	var p *S
	func() {
		defer func() { _ = recover() }()
		p = &S{}
	}()
	_ = p.X

	var q *S
	func() {
		defer func() { noopCleanup() }()
		if bad {
			panic("x")
		}
		q = &S{}
	}()
	_ = q.X
}

func directIIFESelectWithoutDefaultSafe(ch1, ch2 <-chan int) {
	var c *S
	func() {
		select {
		case <-ch1:
			c = &S{}
		case <-ch2:
			c = &S{}
		}
	}()
	_ = c.X
}

// --- Direct IIFE unrecoverable terminators & non-recovering defers ---

func openFile() (*os.File, error) { return nil, nil }
func resetInt(_ **S) int          { return 0 }
func useTwo(_, _ int)             {}

func directIIFEUnrecoverableTerminatorsSafe(t *testing.T, p, q, r *S, err error) {
	var mu sync.Mutex

	var cfg *Config
	func() {
		f, openErr := openFile()
		if openErr != nil {
			t.Fatal(openErr)
		}
		defer f.Close()
		cfg = &Config{}
	}()
	_ = cfg.Name

	if p == nil {
		func() {
			defer mu.Unlock()
			log.Fatal("nil")
		}()
	}
	_ = p.X

	if q == nil {
		func() {
			defer mu.Unlock()
			os.Exit(1)
		}()
	}
	_ = q.X

	if r == nil {
		func() {
			defer mu.Unlock()
			runtime.Goexit()
		}()
	}
	_ = r.X

	var cfg2 *Config
	func() {
		defer func() { _ = recover() }()
		if err != nil {
			t.Fatal(err)
		}
		cfg2 = &Config{}
	}()
	_ = cfg2.Name
}

func idInt(v int) int { return v }

func sequencedEvalBeforeSideEffectSafe(p *S) {
	if p == nil {
		return
	}
	_ = p.X > 0 && resetInt(&p) > 0

	p = &S{}
	_ = p.X == 0 || resetInt(&p) > 0

	p = &S{}
	useTwo(idInt(p.X), resetInt(&p))
}

// --- Single-commit PolicyTrusted -> Proven upgrade after call, alias rebind FP, and typed-nil guards ---

type ResetServer struct {
	onReset func()
}

func (srv *ResetServer) OnReset(fn func()) {
	if srv != nil {
		srv.onReset = fn
	}
}

func (srv *ResetServer) Reset() {
	if srv != nil && srv.onReset != nil {
		srv.onReset()
	}
}

func nextInt() int { return 1 }

func holderAliasDetachedOnRebindSafe(p *S, fresh *ResetServer) {
	if p == nil || fresh == nil {
		return
	}
	srv := &ResetServer{}
	alias := srv
	srv = fresh
	srv.OnReset(func() { p = nil })
	p = &S{}
	alias.Reset()
	_ = p.X
}

func typedNilPointerAndErrorGuardsSafe(p, q, r *S) {
	if p == (*S)(nil) {
		return
	}
	_ = p.X

	if q != (*S)(nil) {
		_ = q.X
	}

	if ((*S)(nil)) != r {
		_ = r.X
	}

	res, err := open()
	if err == error(nil) {
		_ = res.X
	}

	res2, perr := parse()
	if perr == (*ParseErr)(nil) {
		_ = res2.X
	}
}

// --- Unequal-edge knownNil transfer, slice-to-array-ptr, non-recovering defers, monotonicity ---

type Byte4Ptr *[4]byte

func ptrNeqKnownNilSafe(p, q *S) {
	if q == nil && p != q {
		_ = p.X
	}

	var zero *S
	if p != zero {
		_ = p.X
	}
	if zero != p {
		_ = p.X
	}

	switch p {
	case zero:
		return
	default:
		_ = p.X
	}
}

func ptrEqKnownNilEarlyReturnSafe(p *S) {
	var zero *S
	if p == zero {
		return
	}
	_ = p.X
}

func sliceToNonEmptyArrayPtrSafe(s []byte) {
	p := (*[4]byte)(s)
	_ = *p

	p2 := Byte4Ptr(s)
	_ = *p2
}

func cleanupOnly()         {}
func (s *S) cleanupOnlyM() {}
func riskyHelper()         {}

func directIIFENonRecoveringSamePkgAndLocalDefersSafe(bad bool) {
	var p1 *S
	func() {
		defer cleanupOnly()
		riskyHelper()
		p1 = &S{}
	}()
	_ = p1.X

	var p2 *S
	func() {
		defer cleanupOnly()
		if bad {
			panic("unrecovered")
		}
		p2 = &S{}
	}()
	_ = p2.X

	var p3 *S
	func() {
		s := &S{}
		defer s.cleanupOnlyM()
		riskyHelper()
		p3 = &S{}
	}()
	_ = p3.X

	var p4 *S
	cleanupFn := func() {}
	func() {
		defer cleanupFn()
		riskyHelper()
		p4 = &S{}
	}()
	_ = p4.X
}

func errLinkNilCheckMonotonicitySafe(cond bool) {
	res1, err1 := open()
	if res1 == nil {
		log.Print("nil")
	}
	if err1 != nil {
		return
	}
	_ = res1.X

	res2, err2 := open()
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

func keepPtrAddr(_ **S) {}

func hardProvenBranchMergedWithErrLinkSafe(c bool) error {
	var res *S
	var err error
	if c {
		res = &S{}
	} else {
		res, err = open2()
	}
	if err != nil {
		return err
	}
	_ = res.X
	return nil
}

func loopNilToAddrIndirectWriteMonotoneSafe(a, b *S, xs []int) {
	keepPtrAddr(&b)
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
}

func directIIFEUnconditionalDeferLIFOSafe(cond bool) {
	var p1 *S
	func() {
		defer func() { p1 = &S{} }()
	}()
	_ = p1.X

	var p2 *S
	func() {
		defer func() { p2 = &S{} }()
		defer func() { p2 = nil }()
	}()
	_ = p2.X

	var p3 *S
	func() {
		defer func() { p3 = &S{} }()
		if cond {
			defer func() { p3 = nil }()
		}
	}()
	_ = p3.X
}

func resetIntOk(_ **S) int       { return 0 }
func useBoolIntOk(_ bool, _ int) {}

func logicalAndOrSequencedBeforeSiblingCallSafe(p *S, flag bool) (bool, int) {
	if p == nil {
		return false, 0
	}
	useBoolIntOk(p.X > 0 && flag, resetIntOk(&p))

	p = &S{X: 1}
	ok, _ := p.X > 0 && flag, resetIntOk(&p)
	_ = ok

	p = &S{X: 1}
	return p.X > 0 && flag, resetIntOk(&p)
}

func closureErrorsAsPreservesNonNilSafe(err error) {
	t1 := &MyErr{Msg: "ok"}
	match := func() bool { return errors.As(err, &t1) }
	match()
	_ = t1.Msg

	t2 := &MyErr{Msg: "ok"}
	go func() { _ = errors.As(err, &t2) }()
	_ = t2.Msg
}

func directIIFEDeferCancelAndLocalCleanupSafe(parent context.Context, err error) {
	var cfg1 *S
	func() {
		ctx, cancel := context.WithCancel(parent)
		_ = ctx
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg1 = &S{}
	}()
	_ = cfg1.X

	var cfg2 *S
	func() {
		ctx, cancel := context.WithTimeout(parent, time.Second)
		_ = ctx
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg2 = &S{}
	}()
	_ = cfg2.X

	var cfg3 *S
	func() {
		cleanup := func() { log.Print("done") }
		defer cleanup()
		if err != nil {
			panic(err)
		}
		cfg3 = &S{}
	}()
	_ = cfg3.X
}

func doWork() {}

func guaranteedFirstIterLoopBeforeErrAndOkLinkDiamondsSafe(err error) {
	res1, err1 := open()
	if res1 != nil {
		for i := 0; i < 3; i++ {
			doWork()
		}
		defer res1.Close()
	}
	if err1 != nil {
		return
	}
	_ = res1.X

	res2, err2 := open()
	if res2 != nil {
		for range 3 {
			doWork()
		}
		defer res2.Close()
	}
	if err2 != nil {
		return
	}
	_ = res2.X

	res3, err3 := open()
	if res3 != nil {
		for i := 0; i < 3; i++ {
			doWork()
		}
		defer res3.Close()
	}
	if err3 == nil && res3.X > 0 {
		doWork()
	}

	var target1 *MyErr
	ok1 := errors.As(err, &target1)
	if target1 != nil {
		for i := 0; i < 3; i++ {
			doWork()
		}
	}
	if ok1 {
		_ = target1.Msg
	}

	var target2 *MyErr
	ok2 := errors.As(err, &target2)
	if target2 != nil {
		for range 3 {
			doWork()
		}
	}
	if !ok2 {
		return
	}
	_ = target2.Msg

	var adopted *S
	func() {
		res4, err4 := open()
		if res4 != nil {
			for i := 0; i < 3; i++ {
				doWork()
			}
			defer res4.Close()
		}
		if err4 != nil {
			adopted = &S{}
			return
		}
		_ = res4.X
		adopted = res4
	}()
	_ = adopted.X

	func() {
		res5, err5 := open()
		if res5 != nil {
			for range 3 {
				doWork()
			}
			defer res5.Close()
		}
		if err5 == nil && res5.X > 0 {
			doWork()
		}

		var target3 *MyErr
		ok3 := errors.As(err, &target3)
		if target3 != nil {
			for i := 0; i < 3; i++ {
				doWork()
			}
		}
		if ok3 {
			_ = target3.Msg
		}
	}()
}

// --- F1-18: defer cleanup() runs at function return, never synchronously ---

func deferCleanupClosureSafe(c2 *S) {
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

// --- F1-18: non-recovering panic guard inside direct IIFE ---

func f118NonRecoveringGuardIIFE(p *S) {
	var mu sync.Mutex
	func() {
		mu.Lock()
		defer mu.Unlock()
		if p == nil {
			panic("nil p")
		}
	}()
	_ = p.X
}

// --- Positive control: unescaped bare local retains knownNil across calls ---

func unescapedLocalRetainsKnownNilAcrossCall(p, q *S) {
	if p == nil {
		log.Print("x")
		if q != p {
			_ = q.X
		}
	}
}

// --- Positive controls: escaped nonNil stays optimistic without re-check; bare local stays Proven ---

var curPkgPtrOK *S

func refreshPkgPtrOK() {}
func saveAddrOK(_ **S) {}

func escapedNonNilWithoutRecheckSafe(p *S, register func(func()), fire func()) {
	if curPkgPtrOK == nil {
		return
	}
	refreshPkgPtrOK()
	_ = curPkgPtrOK.X

	saveAddrOK(&p)
	if p == nil {
		return
	}
	refreshPkgPtrOK()
	_ = p.X

	var cw *S
	register(func() { cw = nil })
	if cw == nil {
		return
	}
	fire()
	_ = cw.X
}

func unescapedLocalContradictoryRecheckAfterCallSafe(p *S) {
	if p == nil {
		return
	}
	log.Print("x")
	if p == nil {
		log.Print("dead")
	}
	_ = p.X
}

// --- Escaped companion errLinks preserved across opaque calls inside nil branch ---

var sharedPkgOK *S

func escapedCompanionErrLinksSurviveOpaqueCallInNilBranch(reg func(func())) error {
	var err error
	sharedPkgOK, err = open()
	if sharedPkgOK == nil {
		log.Print("nil")
	}
	if err != nil {
		return err
	}
	_ = sharedPkgOK.X

	var addrLocal *S
	saveAddrOK(&addrLocal)
	addrLocal, err = open()
	if addrLocal == nil {
		log.Print("nil")
	}
	if err != nil {
		return err
	}
	_ = addrLocal.X

	var closLocal *S
	reg(func() { closLocal = nil })
	closLocal, err = open()
	if closLocal == nil {
		log.Print("nil")
	}
	if err != nil {
		return err
	}
	_ = closLocal.X
	return nil
}

// --- F1-01: multi-expression tagless switch case ---

func f101TaglessSwitchMultiExprNilReturn(p, q *S) {
	switch {
	case p == nil, q == nil:
		return
	}
	_ = p.X
	_ = q.X
}

// --- F1-14 / F1-18: require.NotNil inside direct synchronous IIFE ---

func f114F118DirectIIFERequireNotNil(t *testing.T, p *S) {
	func() {
		require.NotNil(t, p)
	}()
	_ = p.X
}
