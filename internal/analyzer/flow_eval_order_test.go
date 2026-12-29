package analyzer

import "testing"

func TestSingleCommitEvalAliasRebindAndTypedNil(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func True(_ TestingT, _ bool, _ ...any) {}
`,
		"singlecommit/singlecommit.go": `package singlecommit

import (
	"testing"
	"unsafe"

	"github.com/stretchr/testify/require"
)

type S struct {
	A int
	B int
	C int
	X int
	Y int
}

func (s S) ValInt() int  { return s.X }
func (s *S) PtrInt() int { return 0 }

type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

type ResetServer struct {
	fn func()
}

func (s *ResetServer) OnReset(fn func()) {
	if s != nil {
		s.fn = fn
	}
}

func (s *ResetServer) Reset() {
	if s != nil && s.fn != nil {
		s.fn()
	}
}

type InfoLogger struct{}

func (l *InfoLogger) Info(_ string) {}

type AppService struct {
	store *ResetServer
	log   *InfoLogger
}

func nextInt() int          { return 1 }
func open() (*S, error)     { return &S{}, nil }
func parse() (*S, *MyErr)   { return &S{}, nil }
func useTwo(_, _ int)       {}
func mutatePP(_ **S)        {}
func resetErr(_ *error) int { return 0 }
func resetInt(_ **S) int    { return 0 }

// 1. M1: Single-commit expression evaluation preserves setProvenNonNil and PolicyTrusted -> Proven.
func singleCommitDedupAndUpgrade(p1, p2, p3, p4, p5 *S) {
	// Multiple field assignments with RHS calls emit exactly 1 NG001.
	p1.A = nextInt() // want "unguarded use of (pointer|non-stable expression) \"p1\""
	p1.B = nextInt()
	p1.C = nextInt()

	// Deref after call arg deduplicates subsequent deref.
	useTwo(nextInt(), p2.X) // want "unguarded use of (pointer|non-stable expression) \"p2\""
	_ = p2.Y

	// F1-19: value-receiver method in call args proves non-nil across args and after call.
	useTwo(p3.ValInt(), p3.X) // want "unguarded use of (pointer|non-stable expression) \"p3\""
	_ = p3.Y

	// Direct pointer-receiver method still does not propagate to p4.X, while p4.X DOES
	// propagate to p4.Y (2 NG001s, not 3).
	useTwo(p4.PtrInt(), p4.X) // want "unguarded use of (pointer|non-stable expression) \"p4\"" "unguarded use of (pointer|non-stable expression) \"p4\""
	_ = p4.Y

	// PolicyTrusted deref does not upgrade to hardProvenNonNil; explicit == nil
	// revokes policyTrusted and clears postReportNonNil per [R-EMIT] Kill (b).
	res1, err1 := open()
	if err1 != nil {
		return
	}
	res1.A = nextInt()
	if res1 == nil {
		_ = 1
	}
	_ = res1.B // want "unguarded (use of (pointer|path)|write to map) \"res1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	res2, err2 := open()
	if err2 != nil {
		return
	}
	useTwo(nextInt(), res2.X)
	if res2 == nil {
		_ = 1
	}
	_ = res2.Y // want "unguarded (use of (pointer|path)|write to map) \"res2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Parallel bool assign with sibling err mutation still invalidates ok link.
	res3, err3 := open()
	ok3, _ := err3 == nil, resetErr(&err3)
	if ok3 {
		_ = res3.X // want "unguarded use of (pointer|non-stable expression) \"res3\""
	}

	// Guarded pointer killed by unsequenced RHS call: both p5.A and p5.B can
	// panic (Go allows evaluating &p5.A before resetInt(&p5), leaving p5 == nil
	// for p5.B), while non-killing p5.B deduplicates p5.C.
	if p5 == nil {
		return
	}
	p5.A = resetInt(&p5) // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	p5.B = nextInt()     // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	p5.C = nextInt()
}

// 2. M2: No double-execution of IIFEs under && / ||, require.True, switch tag, or bare exprs.
func singleCommitIIFENoDoubleExec(t *testing.T, flag bool) {
	var cur1, prev1 *S
	ok1 := func() bool { prev1 = cur1; cur1 = &S{}; return true }() && flag
	_ = ok1
	_ = prev1.X // want "unguarded use of (pointer|non-stable expression) \"prev1\""
	_ = cur1.X

	var cur2, prev2 *S
	ok2 := func() bool { prev2 = cur2; cur2 = &S{}; return false }() || flag
	_ = ok2
	_ = prev2.X // want "unguarded use of (pointer|non-stable expression) \"prev2\""
	_ = cur2.X

	var cur3, prev3 *S
	_ = func() bool { prev3 = cur3; cur3 = &S{}; return true }() && flag
	_ = prev3.X // want "unguarded use of (pointer|non-stable expression) \"prev3\""
	_ = cur3.X

	var cur4, prev4 *S
	require.True(t, func() bool { prev4 = cur4; cur4 = &S{}; return true }())
	_ = prev4.X // want "unguarded use of (pointer|non-stable expression) \"prev4\""
	_ = cur4.X

	var cur5, prev5 *S
	switch func() bool { prev5 = cur5; cur5 = &S{}; return true }() {
	case true:
		_ = prev5.X // want "unguarded use of (pointer|non-stable expression) \"prev5\""
		_ = cur5.X
	}

	// PolicyTrusted killed by IIFE inside && must NOT be restored.
	res6, err6 := open()
	if err6 != nil {
		return
	}
	_ = func() bool { res6 = nil; return true }() && flag
	_ = res6.X // want "unguarded use of (pointer|non-stable expression) \"res6\""
}

// 3. L1: Materialize holder taint, addrHolders, sub-paths, and sibling aliases before strong rebind.
func holderAliasRebindVariants(p1, p2, p3, p4, p5, p6, p7, p8 *S, fresh *ResetServer, freshApp *AppService, srvs []*ResetServer) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil || p7 == nil || p8 == nil || fresh == nil || freshApp == nil {
		return
	}

	// FN case: taint registered before rebind survives on alias.
	srv1 := &ResetServer{}
	alias1 := srv1
	srv1.OnReset(func() { p1 = nil })
	srv1 = fresh
	p1 = &S{}
	alias1.Reset()
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// FP case: taint registered AFTER rebind does NOT leak onto detached alias.
	srv2 := &ResetServer{}
	alias2 := srv2
	srv2 = fresh
	srv2.OnReset(func() { p2 = nil })
	p2 = &S{}
	alias2.Reset()
	_ = p2.X

	// Sub-path precision: appAlias.store gets store taint while appAlias.log stays clean.
	app3 := &AppService{store: &ResetServer{}, log: &InfoLogger{}}
	appAlias3 := app3
	app3.store.OnReset(func() { p3 = nil })
	app3 = freshApp
	p3 = &S{}
	appAlias3.log.Info("ok")
	_ = p3.X
	appAlias3.store.Reset()
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Sibling aliases stay linked to each other when srv is rebound, and stay isolated from fresh srv.
	srv4 := &ResetServer{}
	a4 := srv4
	b4 := srv4
	srv4 = fresh
	srv4.OnReset(func() { p4 = nil })
	a4.OnReset(func() { p5 = nil })
	p4 = &S{}
	p5 = &S{}
	b4.Reset()
	_ = p4.X
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Parallel rebind: alias, srv = srv, fresh (old taint moves to alias; post-rebind taint stays on srv).
	srv6 := &ResetServer{}
	var alias6 *ResetServer
	srv6.OnReset(func() { p6 = nil })
	alias6, srv6 = srv6, fresh
	srv6.OnReset(func() { p7 = nil })
	p6 = &S{}
	p7 = &S{}
	alias6.Reset()
	_ = p7.X
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Addr-holder alias materialized before rebind.
	m := make(map[string]**S)
	mAlias := m
	m["k"] = &p8
	m = make(map[string]**S)
	mutatePP(mAlias["k"])
	_ = p8.X // want "unguarded (use of (pointer|path)|write to map) \"p8\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Range-loop rebind detaches & materializes alias.
	p9 := &S{}
	srv9 := &ResetServer{}
	alias9 := srv9
	srv9.OnReset(func() { p9 = nil })
	for _, srv9 = range srvs {
		_ = srv9
	}
	p9 = &S{}
	alias9.Reset()
	_ = p9.X // want "unguarded use of (pointer|non-stable expression) \"p9\""
}

// Typed-nil comparisons (*S)(nil), unsafe.Pointer(nil), switch case, and interface negative controls.
func typedNilComparisonVariants(p1, p2, p3, p4, p5, p6, p7 *S) {
	if p1 == (*S)(nil) {
		return
	}
	_ = p1.X

	if p2 != (*S)(nil) {
		_ = p2.X
	}

	if ((*S)(nil)) == p3 {
		_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	if unsafe.Pointer(p4) == unsafe.Pointer(nil) {
		return
	}
	_ = p4.X

	switch p5 {
	case (*S)(nil):
		return
	default:
		_ = p5.X
	}

	// Post-use typed-nil check classifies earlier use as NG004.
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if p6 == (*S)(nil) {
		return
	}

	// Negative control: p == any(nil) is ALWAYS false in Go (not a nil check on p).
	if p7 == any(nil) {
		return
	}
	_ = p7.X // want "unguarded use of (pointer|non-stable expression) \"p7\""

	// Interface error: error(nil) unlocks, (*MyErr)(nil) and error((*MyErr)(nil)) do NOT unlock.
	res1, err1 := open()
	if err1 == error(nil) {
		_ = res1.X
	}

	res2, err2 := open()
	if err2 == (*MyErr)(nil) {
		_ = res2.X // want "unguarded use of (pointer|non-stable expression) \"res2\""
	}

	res3, err3 := open()
	if err3 == error((*MyErr)(nil)) {
		_ = res3.X // want "unguarded use of (pointer|non-stable expression) \"res3\""
	}

	// Concrete pointer error *MyErr compared with (*MyErr)(nil) DOES unlock.
	res4, perr4 := parse()
	if perr4 == (*MyErr)(nil) {
		_ = res4.X
	}

	// Typed-nil check revokes PolicyTrusted on the nil branch.
	res5, err5 := open()
	if err5 != nil {
		return
	}
	if res5 == (*S)(nil) {
		_ = res5.X // want "unguarded (use of (pointer|path)|write to map) \"res5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "singlecommit")
}

func TestPhasedEvalOrderAndTestifyPostArgs(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func New(_ TestingT) *Assertions                     { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any)              {}
func False(_ TestingT, _ bool, _ ...any)             {}
func NotNil(_ TestingT, _ any, _ ...any)             {}
func NotNilf(_ TestingT, _ any, _ string, _ ...any)  {}
func Nil(_ TestingT, _ any, _ ...any)                {}
func NoError(_ TestingT, _ error, _ ...any)          {}
func (*Assertions) NotNil(_ any, _ ...any)           {}
func (*Assertions) Nil(_ any, _ ...any)              {}
func (*Assertions) NoError(_ error, _ ...any)        {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func New(_ TestingT) *Assertions                         { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any) bool             { return true }
func False(_ TestingT, _ bool, _ ...any) bool            { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool            { return true }
func Nil(_ TestingT, _ any, _ ...any) bool               { return true }
func NoError(_ TestingT, _ error, _ ...any) bool         { return true }
func (*Assertions) NotNil(_ any, _ ...any) bool          { return true }
func (*Assertions) Nil(_ any, _ ...any) bool             { return true }
func (*Assertions) NoError(_ error, _ ...any) bool       { return true }
`,
		"phasedeval/phasedeval.go": `package phasedeval

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X   int
	Y   int
	Arr [2]int
	Sl  []int
	Ch  chan int
	Fn  func(int)
}

type Pair struct {
	A int
	B int
}

type Box struct {
	pp **S
}

func (b *Box) SetPP(pp **S) {
	if b != nil {
		b.pp = pp
	}
}

func (b *Box) Clear() {
	if b != nil && b.pp != nil {
		*b.pp = nil
	}
}

func (b *Box) Rebind() {}

type Logger struct{}

func (l *Logger) Info(_ string) {}

type App struct {
	box *Box
	log *Logger
}

type Dual struct {
	pp **S
	fn func()
}

func (d *Dual) SetPP(pp **S) {
	if d != nil {
		d.pp = pp
	}
}

type FnBox struct {
	fn func()
}

type ChWrap struct {
	ch chan **S
}

func keep(_ **S)                 {}
func usePP(_ **S)                {}
func rebind(_ ***S, _ **S)       {}
func fill(_ chan **S)            {}
func fillWrap(_ ChWrap)          {}
func fillSlice(_ []**S)          {}
func fillMap(_ map[string]**S)   {}
func resetInt(_ **S) int         { return 0 }
func resetErr(_ *error) int      { return 0 }
func checkBool() bool            { return true }
func idInt(v int) int            { return v }
func useTwo(_, _ int)            {}
func runFn(fn func())            { fn() }
func open() (*S, error)          { return &S{}, nil }

func sequencedCondAssignVariants(p1, p2, p3, p4, p5 *S, boolCh <-chan bool) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil {
		return
	}
	ok1, _ := !(p1 == nil || !checkBool()), resetInt(&p1)
	if ok1 {
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	ok2, _ := (p2 != nil && checkBool()) == true, resetInt(&p2)
	if ok2 {
		_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	ok3, _ := true == (p3 != nil && checkBool()), resetInt(&p3)
	if ok3 {
		_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	ok4, _ := (p4.X+idInt(1) == 0), resetInt(&p4) // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = ok4
	ok5, _ := <-boolCh, resetInt(&p5)
	_ = ok5
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- Go operand eval order (unsequenced derefs vs sibling calls) ---

func unsequencedOperandOrderVariants(p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11 *S) (int, int) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil ||
		p7 == nil || p8 == nil || p9 == nil || p10 == nil || p11 == nil {
		return 0, 0
	}

	// Call arg before sibling call: both p1.X and post-call p1.Y must report NG004.
	useTwo(p1.X, resetInt(&p1)) // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = p1.Y                    // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Multi-RHS assign: p2.X before sibling resetInt(&p2).
	v2, _ := p2.X, resetInt(&p2) // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = v2
	_ = p2.Y // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Non-short-circuit binary +, ==, compound +=.
	_ = p3.X + resetInt(&p3) // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if p4.X == resetInt(&p4) { // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = 1
	}
	p5.X += resetInt(&p5) // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Index, slice, composite literal, send, field-closure callee, and nested binary-with-call.
	_ = p6.Arr[resetInt(&p6)] // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = p7.Sl[0:resetInt(&p7)] // want "unguarded (use of (pointer|path)|write to map) \"p7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = Pair{p8.X, resetInt(&p8)} // want "unguarded (use of (pointer|path)|write to map) \"p8\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	p9.Ch <- resetInt(&p9) // want "unguarded (use of (pointer|path)|write to map) \"p9\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	p10.Fn(resetInt(&p10)) // want "unguarded (use of (pointer|path)|write to map) \"p10\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	useTwo(p11.X+idInt(1), resetInt(&p11)) // want "unguarded (use of (pointer|path)|write to map) \"p11\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Unguarded deref before sibling initializing IIFE must still report NG001, then stay non-nil after.
	var lateInit *S
	useTwo(lateInit.X, func() int { lateInit = &S{}; return 0 }()) // want "unguarded use of (pointer|non-stable expression) \"lateInit\""
	_ = lateInit.Y

	// Return results are also unsequenced.
	retPtr := &S{}
	if retPtr == nil {
		return 0, 0
	}
	return retPtr.X, resetInt(&retPtr) // want "unguarded (use of (pointer|path)|write to map) \"retPtr\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func sequencedOperandOrderSafeControls(p *S) {
	if p == nil {
		return
	}
	_ = p.X > 0 && resetInt(&p) > 0

	p = &S{}
	_ = p.X == 0 || resetInt(&p) > 0

	p = &S{}
	useTwo(idInt(p.X), resetInt(&p))

	p = &S{Ch: make(chan int, 1)}
	useTwo(<-p.Ch, resetInt(&p))
}

// --- Complete unknownAddrVar sentinel ---

func unknownAddrWideningAndContainerReads(a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8 *S, ext []**S, c bool) {
	// Case 1: rebind(&pp, &b) widens pp with unknownAddrVar.
	pp1 := &a1
	rebind(&pp1, &b1)
	if a1 == nil || b1 == nil || pp1 == nil {
		return
	}
	*pp1 = nil
	_ = b1.X // want "unguarded (use of (pointer|path)|write to map) \"b1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Case 2: fill(ch) + <-ch merges {&a2} with {unknownAddrVar}.
	keep(&b2)
	if a2 == nil || b2 == nil {
		return
	}
	ch2 := make(chan **S, 1)
	fill(ch2)
	pp2 := &a2
	if c {
		pp2 = <-ch2
	}
	if pp2 != nil {
		*pp2 = nil
	}
	_ = b2.X // want "unguarded (use of (pointer|path)|write to map) \"b2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Slice / map widened by call + empty local container read via copy.
	keep(&b3)
	if a3 == nil || b3 == nil {
		return
	}
	xs3 := make([]**S, 1)
	fillSlice(xs3)
	pp3 := &a3
	if c {
		pp3 = xs3[0]
	}
	if pp3 != nil {
		*pp3 = nil
	}
	_ = b3.X // want "unguarded (use of (pointer|path)|write to map) \"b3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	keep(&b4)
	if a4 == nil || b4 == nil {
		return
	}
	m4 := make(map[string]**S)
	fillMap(m4)
	pp4 := &a4
	if c {
		pp4 = m4["k"]
	}
	if pp4 != nil {
		*pp4 = nil
	}
	_ = b4.X // want "unguarded (use of (pointer|path)|write to map) \"b4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Copy into empty local slice (no real call) -> container read falls back to unknownAddrVar.
	keep(&b5)
	if a5 == nil || b5 == nil {
		return
	}
	xs5 := make([]**S, 1)
	copy(xs5, ext)
	pp5 := &a5
	if c {
		pp5 = xs5[0]
	}
	if pp5 != nil {
		*pp5 = nil
	}
	_ = b5.X // want "unguarded (use of (pointer|path)|write to map) \"b5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Negative control 1: exact local pp := &a6; *pp = nil does NOT kill b6.
	keep(&b6)
	if a6 == nil || b6 == nil {
		return
	}
	pp6 := &a6
	*pp6 = nil
	_ = b6.X

	// Negative control 2: passing pp7 (**S) by value to usePP(pp7) cannot rebind pp7.
	keep(&b7)
	if a7 == nil || b7 == nil {
		return
	}
	pp7 := &a7
	usePP(pp7)
	if a7 == nil {
		return
	}
	*pp7 = nil
	_ = b7.X

	// Negative control 3: locally populated channel ch <- &a8 stays exact (no unknownAddrVar).
	keep(&b8)
	if a8 == nil || b8 == nil {
		return
	}
	ch8 := make(chan **S, 1)
	ch8 <- &a8
	pp8 := &a8
	if c {
		pp8 = <-ch8
	}
	if pp8 != nil {
		*pp8 = nil
	}
	_ = b8.X
}

func unknownAddrExtraContainers[SL ~[]**S](a1, b1, a2, b2, a3, b3 *S, arrPtr *[1]**S, genSL SL, c bool) {
	// Struct value containing chan **S passed by value still widens the chan.
	keep(&b1)
	if a1 == nil || b1 == nil {
		return
	}
	w := ChWrap{ch: make(chan **S, 1)}
	fillWrap(w)
	pp1 := &a1
	if c {
		pp1 = <-w.ch
	}
	if pp1 != nil {
		*pp1 = nil
	}
	_ = b1.X // want "unguarded (use of (pointer|path)|write to map) \"b1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Value struct with pointer-receiver method widens box.
	keep(&b2)
	if a2 == nil || b2 == nil {
		return
	}
	var box Box
	box.pp = &a2
	box.Rebind()
	if box.pp != nil {
		*box.pp = nil
	}
	_ = b2.X // want "unguarded (use of (pointer|path)|write to map) \"b2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Array-pointer and generic slice container reads fall back to unknownAddrVar.
	keep(&b3)
	if a3 == nil || b3 == nil || arrPtr == nil {
		return
	}
	pp3 := &a3
	if c {
		pp3 = arrPtr[0]
	} else {
		pp3 = genSL[0]
	}
	if pp3 != nil {
		*pp3 = nil
	}
	_ = b3.X // want "unguarded (use of (pointer|path)|write to map) \"b3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- Bound method values carry receiver addrHolders ---

func boundMethodValueAddrHolders(p1, p2, p3, p4, p5, p6, p7, p8, p9, p10 *S, fresh *Box) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil ||
		p6 == nil || p7 == nil || p8 == nil || p9 == nil || p10 == nil || fresh == nil {
		return
	}

	// Case: b.SetPP(&p1); clear := b.Clear; p1 = &S{}; clear(); _ = p1.X.
	b1 := &Box{}
	b1.SetPP(&p1)
	clear1 := b1.Clear
	p1 = &S{}
	clear1()
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Late SetPP after binding method value on pointer receiver.
	b2 := &Box{}
	clear2 := b2.Clear
	b2.SetPP(&p2)
	p2 = &S{}
	clear2()
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Rebind b3 = fresh after SetPP: bound method value keeps old receiver's addrHolders.
	b3 := &Box{}
	b3.SetPP(&p3)
	clear3 := b3.Clear
	b3 = fresh
	p3 = &S{}
	clear3()
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Passing bound method value directly to helper, slice, struct, and closure.
	b4 := &Box{}
	b4.SetPP(&p4)
	p4 = &S{}
	runFn(b4.Clear)
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	b5 := &Box{}
	fb5 := &FnBox{fn: b5.Clear}
	b5.SetPP(&p5)
	p5 = &S{}
	fb5.fn()
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	b6 := &Box{}
	fn6 := func() {
		clear6 := b6.Clear
		clear6()
	}
	b6.SetPP(&p6)
	p6 = &S{}
	fn6()
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Value struct with pointer-receiver method value.
	var b7 Box
	clear7 := b7.Clear
	b7.SetPP(&p7)
	p7 = &S{}
	clear7()
	_ = p7.X // want "unguarded (use of (pointer|path)|write to map) \"p7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Negative control 1: rebind b8 = fresh BEFORE SetPP -> old clear8 stays clean.
	b8 := &Box{}
	clear8 := b8.Clear
	b8 = fresh
	b8.SetPP(&p8)
	p8 = &S{}
	clear8()
	_ = p8.X

	// Negative control 2: unrelated sibling field method app.log.Info stays clean.
	app := &App{box: &Box{}, log: &Logger{}}
	app.box.SetPP(&p9)
	info := app.log.Info
	p9 = &S{}
	info("ok")
	_ = p9.X

	// Negative control 3: struct field func() d.fn = func(){} is not a bound method on d.
	d := &Dual{}
	d.SetPP(&p10)
	d.fn = func() {}
	p10 = &S{}
	d.fn()
	_ = p10.X
}

// --- testify NotNil / Nil / NoError post-target message args ---

func testifyPostTargetArgsKill(t *testing.T, p1, p2, p3, p4, p5 *S) {
	require.NotNil(t, p1, resetInt(&p1))
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	if assert.NotNil(t, p2, resetInt(&p2)) {
		_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	res1, err1 := open()
	require.Nil(t, err1, resetInt(&res1))
	_ = res1.X // want "unguarded use of (pointer|non-stable expression) \"res1\""

	res2, err2 := open()
	require.NoError(t, err2, resetInt(&res2))
	_ = res2.X // want "unguarded use of (pointer|non-stable expression) \"res2\""

	res3, err3 := open()
	require.NoError(t, err3, resetErr(&err3))
	_ = res3.X // want "unguarded use of (pointer|non-stable expression) \"res3\""

	res4, err4 := open()
	require.True(t, err4 == nil, resetErr(&err4))
	_ = res4.X // want "unguarded use of (pointer|non-stable expression) \"res4\""

	// Format arg dereferencing unguarded p3 before require.NotNil runs.
	require.NotNil(t, p3, p3.X) // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = p3.X

	// Negated assert.Nil with post-arg kill.
	if !assert.Nil(t, p4, resetInt(&p4)) {
		_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Assigned assert.NotNil with post-arg kill must not carry stale okLink.
	ok := assert.NotNil(t, p5, resetInt(&p5))
	if ok {
		_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Clean control: already-proven pointer in require.NotNil message arg stays clean.
	proven := &S{X: 1}
	require.NotNil(t, proven, proven.X)
	_ = proven.X
}
`,
	}
	runFlowPackageBothModes(t, files, "phasedeval")
}

func TestUnsequencedEvalAndPolicyTrustedMessageArgs(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func New(_ TestingT) *Assertions                     { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any)              {}
func False(_ TestingT, _ bool, _ ...any)             {}
func NotNil(_ TestingT, _ any, _ ...any)             {}
func NotNilf(_ TestingT, _ any, _ string, _ ...any)  {}
func Nil(_ TestingT, _ any, _ ...any)                {}
func NoError(_ TestingT, _ error, _ ...any)          {}
func (*Assertions) NotNil(_ any, _ ...any)           {}
func (*Assertions) Nil(_ any, _ ...any)              {}
func (*Assertions) NoError(_ error, _ ...any)        {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func New(_ TestingT) *Assertions                         { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any) bool             { return true }
func False(_ TestingT, _ bool, _ ...any) bool            { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool            { return true }
func Nil(_ TestingT, _ any, _ ...any) bool               { return true }
func NoError(_ TestingT, _ error, _ ...any) bool         { return true }
func (*Assertions) NotNil(_ any, _ ...any) bool          { return true }
func (*Assertions) Nil(_ any, _ ...any) bool             { return true }
func (*Assertions) NoError(_ error, _ ...any) bool       { return true }
`,
		"evalpostargs/evalpostargs.go": `package evalpostargs

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X, Y int }

type Srv struct {
	fn func()
}

func (s *Srv) OnReset(fn func()) {
	if s != nil {
		s.fn = fn
	}
}

func (s *Srv) Reset() {
	if s != nil && s.fn != nil {
		s.fn()
	}
}

type Other struct{}

func (o *Other) Ping() {}

type Holder struct {
	srv   *Srv
	other *Other
}

func (h *Holder) Reset() {
	if h != nil && h.srv != nil {
		h.srv.Reset()
	}
}

type Box struct {
	pp **S
}

func (b *Box) SetPP(pp **S) {
	if b != nil {
		b.pp = pp
	}
}

func (b *Box) Clear() {
	if b != nil && b.pp != nil {
		*b.pp = nil
	}
}

type Node struct {
	next *Node
	fn   func()
}

func (n *Node) OnReset(fn func()) {
	if n != nil {
		n.fn = fn
	}
}

func (n *Node) Reset() {
	if n != nil && n.fn != nil {
		n.fn()
	}
}

type IfaceKey struct {
	K any
}

type ArrPtrConstraint interface {
	~*[3]int
}

func open() (*S, error)  { return &S{}, nil }
func resetInt(_ **S) int { return 0 }
func mutateAny(_ any)    {}
func runAny(v any) {
	if fn, ok := v.(func()); ok {
		fn()
	}
}

// --- adoptIIFEExitState materializes localDefs refs/retRefs/aliases ---

func iifeLocalDefsMaterialization(
	p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15 *S,
	other *Other,
) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil ||
		p7 == nil || p8 == nil || p9 == nil || p10 == nil || p11 == nil || p12 == nil || p13 == nil ||
		p14 == nil || p15 == nil || other == nil {
		return
	}
	var h3, h5, h6, h10a, h10b, h12, h15 Holder
	var outerN Node

	// Case (a): local closure referenced by outer closure.
	var reset1 func()
	func() {
		inner := func() { p1 = nil }
		reset1 = func() { inner() }
	}()
	p1 = &S{}
	reset1()
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Case (b): IIFE parameter referenced by outer closure.
	var reset2 func()
	func(fn func()) {
		reset2 = func() { fn() }
	}(func() { p2 = nil })
	p2 = &S{}
	reset2()
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Case (c): outer struct field aliased to local holder.
	func() {
		srv := &Srv{}
		h3.srv = srv
		srv.OnReset(func() { p3 = nil })
	}()
	p3 = &S{}
	h3.Reset()
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Multi-hop closure chain inside IIFE.
	var reset4 func()
	func() {
		inner1 := func() { p4 = nil }
		inner2 := func() { inner1() }
		reset4 = func() { inner2() }
	}()
	p4 = &S{}
	reset4()
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Multi-hop alias chain inside IIFE.
	func() {
		srv1 := &Srv{}
		srv2 := srv1
		h5.srv = srv2
		srv1.OnReset(func() { p5 = nil })
	}()
	p5 = &S{}
	h5.Reset()
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Combo: local closure ref inside local struct alias.
	func() {
		inner := func() { p6 = nil }
		srv := &Srv{}
		h6.srv = srv
		srv.OnReset(func() { inner() })
	}()
	p6 = &S{}
	h6.Reset()
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Returned closure factory referencing local closure.
	var makeReset7 func() func()
	func() {
		inner := func() { p7 = nil }
		makeReset7 = func() func() { return inner }
	}()
	fn7 := makeReset7()
	p7 = &S{}
	fn7()
	_ = p7.X // want "unguarded (use of (pointer|path)|write to map) \"p7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Bound method value on local Box carrying addrHolders.
	var clear8 func()
	func() {
		b := &Box{}
		clear8 = b.Clear
		b.SetPP(&p8)
	}()
	p8 = &S{}
	clear8()
	_ = p8.X // want "unguarded (use of (pointer|path)|write to map) \"p8\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Surviving outer ref preserved through dropped IIFE parameter.
	var g9 func()
	var reset9 func()
	func(fn func()) {
		reset9 = func() { fn() }
	}(func() { g9() })
	g9 = func() { p9 = nil }
	p9 = &S{}
	reset9()
	_ = p9.X // want "unguarded (use of (pointer|path)|write to map) \"p9\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Sibling outer aliases linked through dropped local alias chain.
	func() {
		srv1 := &Srv{}
		srv2 := srv1
		h10a.srv = srv2
		h10b.srv = srv1
	}()
	h10a.srv.OnReset(func() { p10 = nil })
	p10 = &S{}
	h10b.Reset()
	_ = p10.X // want "unguarded (use of (pointer|path)|write to map) \"p10\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Cyclic local alias graph inside IIFE terminates cleanly and catches kill.
	func() {
		n1 := &Node{}
		n2 := &Node{}
		n1.next = n2
		n2.next = n1
		outerN.next = n1
		n2.OnReset(func() { p11 = nil })
	}()
	p11 = &S{}
	outerN.Reset()
	_ = p11.X // want "unguarded (use of (pointer|path)|write to map) \"p11\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Negative control 1: sub-path precision preserved (h12.other stays clean).
	h12.other = other
	func() {
		srv := &Srv{}
		h12.srv = srv
		srv.OnReset(func() { p12 = nil })
	}()
	p12 = &S{}
	h12.other.Ping()
	_ = p12.X

	// Negative control 2: unreferenced local closure dropped cleanly.
	var reset13 func()
	func() {
		inner := func() { p13 = nil }
		_ = inner
		reset13 = func() {}
	}()
	p13 = &S{}
	reset13()
	_ = p13.X

	// Local factory invoked via retRef inside outer closure.
	var run14 func()
	func() {
		makeInner := func() func() { return func() { p14 = nil } }
		run14 = func() { makeInner()() }
	}()
	p14 = &S{}
	run14()
	_ = p14.X // want "unguarded (use of (pointer|path)|write to map) \"p14\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Outer closure writing to dropped local struct aliased by h15.srv.
	var setup15 func()
	func() {
		srv := &Srv{}
		h15.srv = srv
		setup15 = func() {
			if srv != nil {
				srv.fn = func() { p15 = nil }
			}
		}
	}()
	setup15()
	p15 = &S{}
	h15.Reset()
	_ = p15.X // want "unguarded (use of (pointer|path)|write to map) \"p15\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- testify post-target args evaluated once on pre-refinement state ---

func testifyPostArgsPolicyTrustedAndKills(t *testing.T, p1, p2, p3, p4, p5, p6, p7, p8, p9 *S) {
	// Case 1: PolicyTrusted res with require.NotNil message arg dereferencing res.X stays clean.
	res1, err1 := open()
	require.NoError(t, err1)
	require.NotNil(t, res1, "x=%d", res1.X)
	_ = res1.Y

	// Case 2: PolicyTrusted res with if assert.NotNil message arg dereferencing res.X stays clean.
	res2, err2 := open()
	require.NoError(t, err2)
	if assert.NotNil(t, res2, "x=%d", res2.X) {
		_ = res2.Y
	}

	// PolicyTrusted res with require.True / require.False / if assert.True stays clean.
	res3, err3 := open()
	require.NoError(t, err3)
	require.True(t, res3 != nil, "x=%d", res3.X)
	require.False(t, res3 == nil, "x=%d", res3.X)
	if assert.True(t, res3 != nil, "x=%d", res3.X) {
		_ = res3.Y
	}

	// Unguarded require.NotNil(t, p1, p1.X) still reports on p1.X (and deduplicates after).
	require.NotNil(t, p1, p1.X) // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = p1.Y

	// Unguarded require.True(t, p2 != nil, "x=%d", p2.X) still reports on p2.X.
	require.True(t, p2 != nil, "x=%d", p2.X) // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = p2.Y

	// Guarded p3 killed by postArg resetInt(&p3) must NOT stay non-nil.
	if p3 == nil {
		return
	}
	require.NotNil(t, p3, resetInt(&p3))
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Unguarded p4 mutated by postArg resetInt(&p4) must NOT be refined non-nil.
	require.NotNil(t, p4, resetInt(&p4))
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// require.True / require.False with postArg mutation must NOT refine target.
	require.True(t, p5 != nil, resetInt(&p5))
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	require.False(t, p6 == nil, resetInt(&p6))
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// IIFE calling closure in postArgs on unguarded p7 must skip refining p7.
	fn7 := func() { p7 = nil }
	require.NotNil(t, p7, func() int { fn7(); return 0 }())
	_ = p7.X // want "unguarded (use of (pointer|path)|write to map) \"p7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Unguarded res4 dereferenced in require.NoError message args before NoError runs still reports.
	res4, err4 := open()
	require.NoError(t, err4, "x=%d", res4.X) // want "unguarded use of (pointer|non-stable expression) \"res4\""
	_ = res4.Y

	// Guarded p8 dereferenced in require.True condition with unsequenced sibling kill in postArgs.
	if p8 == nil {
		return
	}
	require.True(t, p8.X > 0, resetInt(&p8)) // want "unguarded (use of (pointer|path)|write to map) \"p8\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Pointer equality in require.True invalidated when rhs q is mutated in postArgs.
	q := &S{}
	require.True(t, p9 == q, resetInt(&q))
	_ = p9.X // want "unguarded use of (pointer|non-stable expression) \"p9\""
}

// --- type-switch default clause implicit variable seeded ---

func typeSwitchDefaultClauseSeeding(p1, p2, p3, p4, p5, p6 *S) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil {
		return
	}

	// Case 1: case + default clause.
	var x1 any = &p1
	switch v := x1.(type) {
	case int:
		_ = v
	default:
		mutateAny(v)
	}
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Case 2: sole-clause default.
	var x2 any = &p2
	switch v := x2.(type) {
	default:
		mutateAny(v)
	}
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Closure taint in default clause.
	var x3 any = func() { p3 = nil }
	switch v := x3.(type) {
	case int:
		_ = v
	default:
		runAny(v)
	}
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Ref-holder alias in default clause.
	srv4 := &Srv{}
	var x4 any = srv4
	switch v := x4.(type) {
	case int:
		_ = v
	default:
		srv4.OnReset(func() { p4 = nil })
		p4 = &S{}
		runAny(v)
	}
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Negative control: default clause reads v without mutating.
	var x5 any = &p5
	switch v := x5.(type) {
	case int:
		_ = v
	default:
		_ = v
	}
	_ = p5.X

	// Type-switch default inside an IIFE.
	func() {
		var x6 any = &p6
		switch v := x6.(type) {
		case int:
			_ = v
		default:
			mutateAny(v)
		}
	}()
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- map composite literal & 2-var range over *[N]T under explicit recover() ---

func explicitRecoverMapLitAndArrayPtrRange[AP ArrPtrConstraint](
	x any,
	ik IfaceKey,
	arrPtr *[3]int,
	emptyArrPtr *[0]int,
	valArr [3]int,
	gArrPtr AP,
) {
	// 4(a): Map composite literals with interface-containing keys.
	var p1 *S
	func() {
		defer func() { _ = recover() }()
		_ = map[any]int{x: 1}
		p1 = &S{}
	}()
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""

	var p2 *S
	func() {
		defer func() { _ = recover() }()
		_ = map[IfaceKey]int{ik: 1}
		p2 = &S{}
	}()
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""

	var p3 *S
	func() {
		defer func() { _ = recover() }()
		_ = map[any]int{[]int{1}: 1}
		p3 = &S{}
	}()
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""

	var p4 *S
	func() {
		defer func() { _ = recover() }()
		_ = map[string]map[any]int{"a": {x: 1}}
		p4 = &S{}
	}()
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""

	// 4(b): 2-var range over possibly-nil *[N]T (N > 0).
	var p5 *S
	func() {
		defer func() { _ = recover() }()
		for _, v := range arrPtr { // want "unguarded use of (pointer|non-stable expression) \"arrPtr\""
			_ = v
		}
		p5 = &S{}
	}()
	_ = p5.X // want "unguarded use of (pointer|non-stable expression) \"p5\""

	var p6 *S
	func() {
		defer func() { _ = recover() }()
		for i, v := range arrPtr { // want "unguarded use of (pointer|non-stable expression) \"arrPtr\""
			_, _ = i, v
		}
		p6 = &S{}
	}()
	_ = p6.X // want "unguarded use of (pointer|non-stable expression) \"p6\""

	var p7 *S
	func() {
		defer func() { _ = recover() }()
		for _, v := range gArrPtr {
			_ = v
		}
		p7 = &S{}
	}()
	_ = p7.X // want "unguarded use of (pointer|non-stable expression) \"p7\""

	// Clean controls for both 4(a) and 4(b).
	var ok *S
	func() {
		defer func() { _ = recover() }()
		_ = map[string]int{"a": 1}
		_ = map[any]int{}
		_ = map[any]int{nil: 1, "lit": 2, 42: 3}
		for i := range arrPtr {
			_ = i
		}
		for i, _ := range arrPtr {
			_ = i
		}
		for range arrPtr {
		}
		for _, v := range emptyArrPtr {
			_ = v
		}
		if arrPtr != nil {
			for _, v := range arrPtr {
				_ = v
			}
		}
		nonNilArr := &[3]int{1, 2, 3}
		for _, v := range nonNilArr {
			_ = v
		}
		for _, v := range &[3]int{1, 2, 3} {
			_ = v
		}
		for _, v := range valArr {
			_ = v
		}
		ok = &S{}
	}()
	_ = ok.X
}
`,
	}
	runFlowPackageBothModes(t, files, "evalpostargs")
}

func TestSameSlotUnsequencedBinaryOperands(t *testing.T) {
	files := map[string]string{
		"sameslot/sameslot.go": `package sameslot

type S struct {
	X   int
	Y   int
	Arr [2]int
}

func resetInt(_ **S) int         { return 0 }
func pureFunc() int              { return 1 }
func idInt(v int) int            { return v }
func useInt(_ int)               {}
func useTwo(_, _ int)            {}
func useThree(_, _, _ int)        {}
func useThreeBool(_ bool, _, _ int) {}
func useFive(_, _, _, _, _ int)   {}

func (s S) ValInt() int { return s.X }

func assignRHSSameSlotUnsequencedInit() {
	var p1 *S
	x1 := p1.X + func() int { p1 = &S{}; return 0 }() // want "unguarded use of (pointer|non-stable expression) \"p1\""
	_ = x1
	_ = p1.Y

	var p2 *S
	x2 := func() int { p2 = &S{}; return 0 }() + p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
	_ = x2
	_ = p2.Y
}

func callArgSameSlotUnsequencedInit() {
	var p1 *S
	useInt(p1.X + func() int { p1 = &S{}; return 0 }()) // want "unguarded use of (pointer|non-stable expression) \"p1\""
	_ = p1.Y

	var p2 *S
	useInt(func() int { p2 = &S{}; return 0 }() + p2.X) // want "unguarded use of (pointer|non-stable expression) \"p2\""
	_ = p2.Y
}

func assignRHSSameSlotUnsequencedKill(q1, q2, q3 *S) {
	if q1 == nil || q2 == nil || q3 == nil {
		return
	}
	x1 := q1.X + resetInt(&q1) // want "unguarded (use of (pointer|path)|write to map) \"q1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = x1
	_ = q1.Y // want "unguarded (use of (pointer|path)|write to map) \"q1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	x2 := resetInt(&q2) + q2.X // want "unguarded (use of (pointer|path)|write to map) \"q2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = x2
	_ = q2.Y // want "unguarded (use of (pointer|path)|write to map) \"q2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	_ = q3.X + resetInt(&q3) // want "unguarded (use of (pointer|path)|write to map) \"q3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = q3.Y                 // want "unguarded (use of (pointer|path)|write to map) \"q3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func callArgSameSlotUnsequencedKill(q1, q2 *S) {
	if q1 == nil || q2 == nil {
		return
	}
	useInt(q1.X + resetInt(&q1)) // want "unguarded (use of (pointer|path)|write to map) \"q1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = q1.Y                     // want "unguarded (use of (pointer|path)|write to map) \"q1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	useInt(resetInt(&q2) + q2.X) // want "unguarded (use of (pointer|path)|write to map) \"q2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = q2.Y                     // want "unguarded (use of (pointer|path)|write to map) \"q2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func sameSlotSequencedNegativeControls(s4, s5, s6 *S) {
	var s1 *S
	if func() bool { s1 = &S{}; return true }() && s1.X > 0 {
		_ = s1.Y
	}

	var s2 *S
	ok := func() bool { s2 = &S{}; return true }() && s2.X > 0
	_ = ok
	_ = s2.Y

	var s3 *S
	x3 := func() int { s3 = &S{}; return s3.X }()
	_ = x3
	_ = s3.Y

	if s4 != nil {
		x4 := s4.X + pureFunc()
		_ = x4
		_ = s4.Y
	}

	if s5 != nil {
		x5 := idInt(s5.X)
		_ = x5
		_ = s5.Y
	}

	if s6 != nil {
		_ = s6.X > 0 && resetInt(&s6) > 0
	}

	var s7 *S
	if func() bool { s7 = &S{}; return false }() || s7.X > 0 {
		_ = s7.Y
	}

	if s4 != nil {
		s4.X = pureFunc()
		_ = s4.Y
	}

	if s5 != nil {
		s5.X = 1
		_ = s5.Y
	}

	if s6 != nil {
		s6.Arr[pureFunc()] = 1
		_ = s6.Y
	}
}

func lhsUnsequencedInitAndKillThenReinit(q1, q2, q3, q4 *S) {
	// LHS field deref unsequenced with RHS initializing IIFE.
	var p1 *S
	p1.X = func() int { p1 = &S{}; return 0 }() // want "unguarded use of (pointer|non-stable expression) \"p1\""
	_ = p1.Y

	// LHS array-index deref unsequenced with index initializing IIFE.
	var p2 *S
	p2.Arr[func() int { p2 = &S{}; return 0 }()] = 1 // want "unguarded use of (pointer|non-stable expression) \"p2\""
	_ = p2.Y

	// Kill-then-reinit across call arguments (evalPhasedExprs).
	if q1 != nil {
		useThree(resetInt(&q1), q1.X, func() int { q1 = &S{}; return 0 }()) // want "unguarded (use of (pointer|path)|write to map) \"q1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = q1.Y
	}

	// Kill-then-reinit across multi-RHS assignment (evalAssignOperandsPhased).
	if q2 != nil {
		_, _, _ = resetInt(&q2), q2.X, func() int { q2 = &S{}; return 0 }() // want "unguarded (use of (pointer|path)|write to map) \"q2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = q2.Y
	}

	// Kill-then-reinit with LHS deref.
	if q3 != nil {
		q3.X, _ = resetInt(&q3), func() int { q3 = &S{}; return 0 }() // want "unguarded (use of (pointer|path)|write to map) \"q3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = q3.Y
	}

	// Repeated kill-then-reinit still hides the final reinit from q4.X.
	if q4 != nil {
		useFive(resetInt(&q4), func() int { q4 = &S{}; return 0 }(), resetInt(&q4), q4.X, func() int { q4 = &S{}; return 0 }()) // want "unguarded (use of (pointer|path)|write to map) \"q4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = q4.Y
	}
}

func sameSlotTransientKillAndSlotOrderIndependentHiding(q1, q2, q3, q4, q5, q6 *S) {
	// Same-slot kill-then-reinit on already-guarded pointer: transient kill
	// hides q1 from q1.X (NG004), while Phase-1 end state keeps q1.Y clean.
	if q1 != nil {
		x := resetInt(&q1) + q1.X + func() int { q1 = &S{}; return 0 }() // want "unguarded (use of (pointer|path)|write to map) \"q1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = x
		_ = q1.Y
	}

	// Same-slot IIFE-kill then IIFE-reinit on already-guarded pointer.
	if q2 != nil {
		x := func() int { q2 = nil; return 0 }() + q2.X + func() int { q2 = &S{}; return 0 }() // want "unguarded (use of (pointer|path)|write to map) \"q2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = x
		_ = q2.Y
	}

	// Nested call transient kill propagates into enclosing Phase 1.
	if q3 != nil {
		x := idInt(resetInt(&q3)) + q3.X + func() int { q3 = &S{}; return 0 }() // want "unguarded (use of (pointer|path)|write to map) \"q3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = x
		_ = q3.Y
	}

	// Clean control: single atomic IIFE doing kill-then-reinit cannot expose
	// nil to sibling derefs (q4 is non-nil both before and after the IIFE).
	if q4 != nil {
		x := q4.X + func() int { q4 = nil; q4 = &S{}; return 0 }()
		_ = x
		_ = q4.Y
	}

	// Both orders of kill + deref on guarded pointers flag both deref and follow-up.
	if q5 != nil {
		x := q5.X + resetInt(&q5) // want "unguarded (use of (pointer|path)|write to map) \"q5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = x
		_ = q5.Y // want "unguarded (use of (pointer|path)|write to map) \"q5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if q6 != nil {
		x := resetInt(&q6) + q6.X // want "unguarded (use of (pointer|path)|write to map) \"q6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = x
		_ = q6.Y // want "unguarded (use of (pointer|path)|write to map) \"q6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Slot-order-independent hiding of Phase-1 inits across call args and multi-RHS assigns.
	var p1 *S
	useTwo(func() int { p1 = &S{}; return 0 }(), p1.X) // want "unguarded use of (pointer|non-stable expression) \"p1\""
	_ = p1.Y

	var p2 *S
	useTwo(p2.X, func() int { p2 = &S{}; return 0 }()) // want "unguarded use of (pointer|non-stable expression) \"p2\""
	_ = p2.Y

	var p3 *S
	_, _ = func() int { p3 = &S{}; return 0 }(), p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""
	_ = p3.Y

	// Unguarded pointer killed by sibling call/IIFE is never resurrected by Phase-2 deref.
	var p4 *S
	useTwo(p4.X, resetInt(&p4)) // want "unguarded use of (pointer|non-stable expression) \"p4\""
	_ = p4.Y                    // want "unguarded use of (pointer|non-stable expression) \"p4\""

	var p5 *S
	useTwo(resetInt(&p5), p5.X) // want "unguarded use of (pointer|non-stable expression) \"p5\""
	_ = p5.Y                    // want "unguarded use of (pointer|non-stable expression) \"p5\""

	var p6 *S
	x6 := p6.X + func() int { p6 = nil; return 0 }() // want "unguarded use of (pointer|non-stable expression) \"p6\""
	_ = x6
	_ = p6.Y // want "unguarded use of (pointer|non-stable expression) \"p6\""

	// Nested phased-eval direct deref deduplicates, while hidden init does not suppress outer deref.
	var p7 *S
	useTwo(idInt(p7.X+pureFunc()), p7.Y) // want "unguarded use of (pointer|non-stable expression) \"p7\""
	_ = p7.Y

	var p8 *S
	useTwo(idInt(p8.X+func() int { p8 = &S{}; return 0 }()), p8.Y) // want "unguarded use of (pointer|non-stable expression) \"p8\"" "unguarded use of (pointer|non-stable expression) \"p8\""
	_ = p8.Y
}

func phase1DerefedMustSemanticsAcrossLogicalBranches(c bool) {
	// Conditional RHS deref in && must NOT suppress Phase-2 deref when IIFE
	// initializes p (when c is false, p.Y may evaluate before the IIFE).
	var p1 *S
	useThreeBool(c && p1.X > 0, func() int { p1 = &S{}; return 0 }(), p1.Y) // want "unguarded use of (pointer|non-stable expression) \"p1\"" "unguarded use of (pointer|non-stable expression) \"p1\""
	_ = p1.Y

	// Symmetric || variant: when c is true, p2.X is skipped, so p2.Y must report.
	var p2 *S
	useThreeBool(c || p2.X > 0, func() int { p2 = &S{}; return 0 }(), p2.Y) // want "unguarded use of (pointer|non-stable expression) \"p2\"" "unguarded use of (pointer|non-stable expression) \"p2\""
	_ = p2.Y

	// Conditional RHS deref inside nested call still must not leak into phase1Derefed.
	var p3 *S
	useThreeBool(c && idInt(p3.X) > 0, func() int { p3 = &S{}; return 0 }(), p3.Y) // want "unguarded use of (pointer|non-stable expression) \"p3\"" "unguarded use of (pointer|non-stable expression) \"p3\""
	_ = p3.Y

	var p4 *S
	useThreeBool(c || idInt(p4.X) > 0, func() int { p4 = &S{}; return 0 }(), p4.Y) // want "unguarded use of (pointer|non-stable expression) \"p4\"" "unguarded use of (pointer|non-stable expression) \"p4\""
	_ = p4.Y

	// Unconditional LHS deref in &&/|| and unconditional value-receiver call
	// stay in phase1Derefed and deduplicate cleanly (1 diagnostic each).
	var p5 *S
	useThreeBool(p5.X > 0 && c, func() int { p5 = &S{}; return 0 }(), p5.Y) // want "unguarded use of (pointer|non-stable expression) \"p5\""
	_ = p5.Y

	var p6 *S
	useThreeBool(p6.X > 0 || c, func() int { p6 = &S{}; return 0 }(), p6.Y) // want "unguarded use of (pointer|non-stable expression) \"p6\""
	_ = p6.Y

	var p7 *S
	useThreeBool(true && p7.X > 0, func() int { p7 = &S{}; return 0 }(), p7.Y) // want "unguarded use of (pointer|non-stable expression) \"p7\""
	_ = p7.Y

	var p8 *S
	useThreeBool(false || p8.X > 0, func() int { p8 = &S{}; return 0 }(), p8.Y) // want "unguarded use of (pointer|non-stable expression) \"p8\""
	_ = p8.Y

	var p9 *S
	useTwo(p9.ValInt(), p9.X) // want "unguarded use of (pointer|non-stable expression) \"p9\""
}
`,
	}
	runFlowPackageBothModes(t, files, "sameslot")
}

func TestPhase1KnownNilHiding(t *testing.T) {
	files := map[string]string{
		"p1knownnil/p1knownnil.go": `package p1knownnil

type S struct {
	X int
}

func pureInt() int { return 1 }

func phase1NilAssignHiddenDuringPhase2(p, r *S) {
	q := &S{}
	_, ok := func() int { q = nil; return 0 }(), p != q
	if ok {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
	if r != q {
		_ = r.X
	}
}

func phase1NilAssignHiddenReversedOrder(p, r *S) {
	q := &S{}
	ok, _ := p != q, func() int { q = nil; return 0 }()
	if ok {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
	if r != q {
		_ = r.X
	}
}

func phase1TransientNonNilThenNilHiddenDuringPhase2(p, r *S) {
	var q *S
	if q == nil {
		ok, _, _ := p != q, func() int { q = &S{}; return 0 }(), func() int { q = nil; return 0 }()
		if ok {
			_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
		}
		if r != q {
			_ = r.X
		}
	}
}

func preExistingKnownNilWithPureSiblingPositiveControl(p, q *S) {
	if q == nil {
		_, ok := pureInt(), p != q
		if ok {
			_ = p.X
		}
	}
}

var cur *S

func chanRecvSequencedPhase1AssignAndCalls(q1, q2, q3, q4, q5, q6, localNil *S, ch <-chan int, boolCh <-chan bool) {
	if cur == nil {
		ok, _ := q1 != cur, <-ch
		if ok {
			_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
		}
	}
	if cur == nil {
		_, ok := <-ch, q2 != cur
		if ok {
			_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
		}
	}
	if cur == nil {
		var ok bool
		func(a *S, _ int) { ok = q3 != a }(cur, <-ch)
		if ok {
			_ = q3.X // want "unguarded use of (pointer|non-stable expression) \"q3\""
		}
	}
	if cur != nil {
		ok, _ := q4 == cur, <-ch
		if ok {
			if q4 == nil {
				_ = q4.X // want "unguarded (use of (pointer|path)|write to map) \"q4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
			}
		}
	}
	// Positive control 1: unescaped local knownNil is NOT cleared by <-ch.
	if localNil == nil {
		ok, _ := q5 != localNil, <-ch
		if ok {
			_ = q5.X
		}
	}
	// Positive control 2: short-circuit && sequences q6 != cur strictly BEFORE <-boolCh.
	if cur == nil {
		if q6 != cur && <-boolCh {
			_ = q6.X
		}
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "p1knownnil")
}
