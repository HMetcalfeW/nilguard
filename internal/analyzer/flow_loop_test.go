package analyzer

import "testing"

func TestLoopPriorNilCheckIIFETypeSwitchDeferAndStructAliases(t *testing.T) {
	files := map[string]string{
		"loopiife/loopiife.go": `package loopiife

import "log"

type S struct {
	X    int
	Next *S
}

type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

type FnHolder struct{ Fn func() }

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
	store ResetServer
	log   InfoLogger
}

func open() (*S, error) { return &S{}, nil }
func next() *S          { return nil }
func lookup() *S        { return nil }
func useInt(_ int)      {}
func mutatePP(_ **S)    {}

// --- All 5+ loop priorNilCheck variants ---

func loopVariants(p1 *S) {
	// 1) Reassign before nil check in infinite loop -> NG001.
	for {
		useInt(p1.X) // want "unguarded use of (pointer|non-stable expression) \"p1\""
		p1 = p1.Next
		if p1 == nil {
			return
		}
	}
}

func loopNoReassignStillNG004(p *S) {
	// 2) No reassignment -> NG004.
	for {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		if p == nil {
			return
		}
	}
}

func loopCheckBeforeLoopStillNG004(p *S) {
	// 3) Check before loop -> NG004.
	if p == nil {
		log.Print("nil")
	}
	for {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		p = next()
	}
}

func loopCheckBeforeUseSameIterStillNG004(p *S) {
	// 4) Check before use in same iteration -> NG004.
	for {
		if p == nil {
			log.Print("nil")
		}
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		p = next()
	}
}

func loopCheckBeforeWriteSameIterStillNG004(n *S) {
	// 5) Check before write in same iteration -> NG004.
	for {
		if n == nil {
			return
		}
		n = nil
		_ = n.X // want "unguarded (use of (pointer|path)|write to map) \"n\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

func loopCountedAndContinueReassignNG001(a, b *S, flag bool) {
	for i := 0; i < 3; i++ {
		useInt(a.X) // want "unguarded use of (pointer|non-stable expression) \"a\""
		a = a.Next
		if a == nil {
			return
		}
	}
	for {
		useInt(b.X) // want "unguarded use of (pointer|non-stable expression) \"b\""
		b = b.Next
		if flag {
			_ = 1
		}
		if flag {
			continue
		}
		if b == nil {
			return
		}
	}
}

// --- Direct IIFE edge cases ---

func iifeEdgeCases(p1, p2, p3, p4, p5, p6, p7 *S) {
	// Defer inside IIFE runs before IIFE returns -> kills p1.
	if p1 == nil {
		return
	}
	func() {
		defer func() { p1 = nil }()
		p1 = &S{}
	}()
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Shadowed param inside IIFE does NOT initialize outer p2.
	if p2 == nil {
		func(p2 *S) {
			p2 = &S{}
			_ = p2
		}(p2)
	}
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Param passing &p3 and closure into IIFE kills p3 and p4.
	if p3 == nil || p4 == nil {
		return
	}
	func(pp **S) {
		if pp != nil {
			*pp = nil
		}
	}(&p3)
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	reset4 := func() { p4 = nil }
	func(fn func()) {
		fn()
	}(reset4)
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Variadic closure arg into IIFE kills p5.
	if p5 == nil {
		return
	}
	reset5 := func() { p5 = nil }
	func(fns ...func()) {
		if len(fns) > 0 {
			fns[0]()
		}
	}(reset5)
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// go / defer IIFE must NOT adopt non-nil exit state.
	if p6 == nil {
		go func() { p6 = &S{} }()
	}
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	if p7 == nil {
		defer func() { p7 = &S{} }()
	}
	_ = p7.X // want "unguarded (use of (pointer|path)|write to map) \"p7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func iifeSafeCases(c1, c2, c3, c4 *S, cond bool) {
	// Param passing guaranteed non-nil into IIFE initializes outer c1.
	if c1 == nil {
		func(x *S) {
			c1 = x
		}(&S{})
	}
	_ = c1.X

	// IIFE opening (res, err) adopts errLinks back to caller.
	var res *S
	var err error
	func() {
		res, err = open()
	}()
	if err != nil {
		return
	}
	_ = res.X

	// Unconditionally panicking IIFE without defer makes branch unreachable.
	if c2 == nil {
		func() {
			panic("nil c2")
		}()
	}
	_ = c2.X

	// IIFE with panic on one branch and init on other joins normal exits only.
	if c3 == nil {
		func() {
			if cond {
				panic("bad")
			}
			c3 = &S{}
		}()
	}
	_ = c3.X

	// IIFE with deferred recover() falls back conservatively and keeps continuation reachable.
	if c4 == nil {
		func() {
			defer func() { _ = recover() }()
			panic("recovered")
		}()
		_ = c4.X // want "unguarded (use of (pointer|path)|write to map) \"c4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Parallel assignment with killing IIFE records kill and does not copy stale nonNil.
	live := &S{}
	_, alias := func() int { live = nil; return 0 }(), live
	_ = alias.X // want "unguarded use of (pointer|non-stable expression) \"alias\""
}

// --- Type-switch case nil variants ---

func typeSwitchErrLinkVariants() {
	// Default returns, case nil falls through -> res unlocked after switch.
	res1, err1 := open()
	switch err1.(type) {
	default:
		return
	case nil:
	}
	_ = res1.X

	// Multi-type case with nil and *MyErr does NOT unlock res2.
	res2, err2 := open()
	switch e := err2.(type) {
	case nil, *MyErr:
		_ = e
		_ = res2.X // want "unguarded use of (pointer|non-stable expression) \"res2\""
	}
}

// --- Uninvoked stored closure & call-specific mutation checks ---

func uninvokedAndDeferClosurePrecision(p, q, r *S) {
	// Uninvoked stored closure does NOT mask post-use nil check or break switch tag.
	unused := func() { p = nil }
	_ = unused
	log.Print(p.X) // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if p == nil {
		return
	}

	unusedQ := func() { q = nil }
	_ = unusedQ
	switch q {
	case lookup():
		return
	case nil:
		return
	default:
		_ = q.X
	}

	// Active closure reset() between use and nil check DOES separate them (NG001),
	// while unrelated log.Print before nil check does NOT.
	reset := func() { r = nil }
	log.Print(r.X) // want "unguarded use of (pointer|non-stable expression) \"r\""
	reset()
	if r == nil {
		return
	}
}

// --- Type-switch in closures & pointer-to-struct holder aliases ---

func structAliasAndTypeSwitchClosureVariants(p1, p2, p3, p4, p5 *S) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil {
		return
	}

	// Reverse direction: write via h.Fn, call via hp.Fn.
	var h1 FnHolder
	hp1 := &h1
	h1.Fn = func() { p1 = nil }
	p1 = &S{}
	hp1.Fn()
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Method registration via pointer alias & field isolation on sibling log.
	var app AppService
	appPtr := &app
	appPtr.store.OnReset(func() { p2 = nil })
	p2 = &S{}
	app.log.Info("ok")
	_ = p2.X
	app.store.Reset()
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Type-switch binding inside a closure propagates taint.
	var x any = func() { p3 = nil }
	runTS := func() {
		switch fn := x.(type) {
		case func():
			fn()
		}
	}
	runTS()
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Type-switch in outer function propagates into nested FuncLit.
	var x4 any = func() { p4 = nil }
	switch fn := x4.(type) {
	case func():
		nested := func() {
			if p4 == nil {
				return
			}
			fn()
			_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		nested()
	}

	// Local pointer-to-struct alias inside a closure propagates kills.
	runLocalAlias := func() {
		var h5 FnHolder
		hp5 := &h5
		hp5.Fn = func() { p5 = nil }
		h5.Fn()
	}
	runLocalAlias()
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func adversarialIIFEOrderShortCircuitDeferAndAliases(p1, p2, p3, p4, p5 *S, cond bool) {
	// 1. Left-to-right IIFE evaluation order: first sets non-nil, second sets nil -> must flag NG004.
	if p1 == nil {
		return
	}
	_ = func() int { p1 = &S{}; return 1 }() + func() int { p1 = nil; return 2 }()
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// 2. Short-circuiting RHS IIFE does NOT prove non-nil unconditionally.
	_ = cond && func() bool { p2 = &S{}; return true }()
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""

	// 3. Short-circuiting panicking IIFE does NOT make continuation unreachable.
	_ = cond && func() bool { panic("boom") }()
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""

	// 4. Deferred closure var overwritten after defer inside IIFE still kills on exit.
	if p4 == nil {
		func() {
			p4 = &S{}
			reset := func() { p4 = nil }
			defer reset()
			reset = func() {}
		}()
	}
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// 5. Closure write inside a natural loop does NOT mask the loop back-edge
	// check per [R-JOIN] (only direct reassignments/rebinds enter the mask set) -> NG004.
	initP5 := func() { p5 = &S{} }
	for {
		useInt(p5.X) // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		initP5()
		if p5 == nil {
			return
		}
	}
}

func enclosingStructAliasWithoutOuterClosures() {
	var h FnHolder
	hp := &h
	run := func(local *S) {
		if local == nil || hp == nil {
			return
		}
		hp.Fn = func() { local = nil }
		h.Fn()
		_ = local.X // want "unguarded (use of (pointer|path)|write to map) \"local\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	_ = run
}

func catchPanicHelper() { _ = recover() }

func directIIFEDeferRecoverVariants(bad bool) {
	// Named helper defer could call recover(): conservatively joins panic path.
	var p1 *S
	func() {
		defer catchPanicHelper()
		if bad {
			panic("x")
		}
		p1 = &S{}
	}()
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""

	// Direct defer recover() cannot recover in Go; nested FuncLit recover() cannot recover either.
	var p2, p3 *S
	func() {
		defer recover()
		if bad {
			panic("x")
		}
		p2 = &S{}
	}()
	_ = p2.X

	func() {
		defer func() {
			func() { _ = recover() }()
		}()
		if bad {
			panic("x")
		}
		p3 = &S{}
	}()
	_ = p3.X
}
`,
	}
	runFlowPackageBothModes(t, files, "loopiife")
}

func TestNonNilWriteClearsKnownNilAndBoolAliasNilLinks(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func False(_ TestingT, _ bool, _ ...any) {}
`,
		"nilalias/nilalias.go": `package nilalias

import (
	"log"
	"sync"
	"testing"

	"github.com/stretchr/testify/require"
)

type S struct{ X int }
type FnHolder struct{ Fn func() }

func open() (*S, error) { return &S{}, nil }

func nonNilWritesClearKnownNilEdgeCases() {
	// *pp = &S{} clears knownNil without marking p non-nil.
	var p *S
	pp := &p
	*pp = &S{}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""

	// *pp = &S{} inside if res == nil must NOT revive contradicted errLink.
	res1, err1 := open()
	rp := &res1
	if res1 == nil {
		*rp = &S{}
		if err1 == nil {
			_ = res1.X // want "unguarded (use of (pointer|path)|write to map) \"res1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Closure res = &S{} inside if res == nil must NOT revive contradicted errLink.
	res2, err2 := open()
	fix := func() { res2 = &S{} }
	if res2 == nil {
		fix()
		if err2 == nil {
			_ = res2.X // want "unguarded (use of (pointer|path)|write to map) \"res2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Closure var and copied holder preserve nonNilWrites and clear knownNil.
	var q *S
	var h FnHolder
	h.Fn = func() { q = &S{} }
	h2 := h
	h2.Fn()
	res3, err3 := open()
	if res3 == q {
		if err3 == nil {
			_ = res3.X
		}
	}

	// Indirect *pp = &S{} inside closure also clears knownNil.
	var r *S
	rr := &r
	safeInit := func() {
		if rr != nil {
			*rr = &S{}
		}
	}
	safeInit()
	res4, err4 := open()
	if res4 == r {
		if err4 == nil {
			_ = res4.X
		}
	}

	// Stale nil-alias bool captured before once.Do non-nil write is cleared.
	var u *S
	var once sync.Once
	res5, err5 := open()
	if err5 != nil {
		return
	}
	u = res5
	staleMissing := u == nil
	once.Do(func() { u = &S{} })
	if staleMissing {
		_ = u.X
	}
}

func boolAliasNilRevocationVariants(t *testing.T) {
	// Chained negation preserves nil-edge revocation.
	res1, err1 := open()
	if err1 != nil {
		return
	}
	missing1 := res1 == nil
	notMissing1 := !missing1
	if !notMissing1 {
		_ = res1.X // want "unguarded (use of (pointer|path)|write to map) \"res1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Non-exiting bool-alias nil check revokes policy trust at merge.
	res2, err2 := open()
	if err2 != nil {
		return
	}
	ok2 := res2 != nil
	if !ok2 {
		log.Print("nil")
	}
	_ = res2.X // want "unguarded (use of (pointer|path)|write to map) \"res2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Bool-alias nil check before err check blocks err promotion.
	res3, err3 := open()
	missing3 := res3 == nil
	if missing3 {
		if err3 == nil {
			_ = res3.X // want "unguarded (use of (pointer|path)|write to map) \"res3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Bool-alias nil link survives a non-exiting !missing branch.
	res4, err4 := open()
	missing4 := res4 == nil
	if !missing4 {
		log.Print("present")
	}
	if missing4 {
		if err4 == nil {
			_ = res4.X // want "unguarded (use of (pointer|path)|write to map) \"res4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Pointer alias copies nil links from policy-trusted source.
	res5, err5 := open()
	if err5 != nil {
		return
	}
	missing5 := res5 == nil
	alias5 := res5
	if missing5 {
		_ = alias5.X // want "unguarded (use of (pointer|path)|write to map) \"alias5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// require.False on bool alias revokes policy trust.
	res6, err6 := open()
	if err6 != nil {
		return
	}
	ok6 := res6 != nil
	require.False(t, ok6)
	_ = res6.X // want "unguarded (use of (pointer|path)|write to map) \"res6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Already-proven pointer survives redundant bool-alias nil check.
	prov := &S{}
	provMissing := prov == nil
	if provMissing {
		log.Print("unreachable")
	}
	_ = prov.X
}
`,
	}
	runFlowPackageBothModes(t, files, "nilalias")
}

func TestMultiBlockLoopExitsAndParallelStarWrites(t *testing.T) {
	files := map[string]string{
		"loopexits/loopexits.go": `package loopexits

import (
	"encoding/json"
	"log"
)

type S struct {
	X    int
	Next *S
}

type Config struct {
	Name string
}

type ConfigWithAny struct {
	Name string
	Meta any
}

type ConfigBox struct {
	PP **Config
}

func (b *ConfigBox) Fill()  {}
func (b *ConfigBox) Clear() {}

func keep(_ any)                    {}
func mutatePP(_ **S)                {}
func mutateConfigPP(_ **Config)     {}
func getPP() **S                    { return nil }
func getConfigPP() **Config         { return nil }
func fillConfigPP(_ ***Config)      {}
func fillConfigChan(_ chan **Config) {}
func fillConfigSlice(_ []**Config)  {}
func lookup(_ **S) *S               { return nil }
func next() *S                      { return nil }
func done() bool                    { return false }

// --- Precise address-source resolution in summarizeFuncLit & callCanMutateAnyTargetViaAddr ---

func closureLocalAddrClean(b1, b2 []byte) {
	// Case (a): closure-local &c passed to json.Unmarshal must not kill outer a.
	var a *Config
	_ = json.Unmarshal(b1, &a)
	if a == nil {
		return
	}
	parse := func(b []byte) error {
		var c *Config
		return json.Unmarshal(b, &c)
	}
	_ = parse(b2)
	_ = a.Name

	// Nested closure with local &c must also stay clean.
	outer := func() {
		var c *Config
		inner := func(b []byte) error {
			return json.Unmarshal(b, &c)
		}
		_ = inner(b2)
	}
	outer()
	_ = a.Name

	// Closure-local &c where struct has an any field must still stay clean.
	var a2 *ConfigWithAny
	_ = json.Unmarshal(b1, &a2)
	if a2 == nil {
		return
	}
	parseAny := func(b []byte) error {
		var c *ConfigWithAny
		return json.Unmarshal(b, &c)
	}
	_ = parseAny(b2)
	_ = a2.Name

	// Distinct outer variable &q must not kill outer a.
	var q *Config
	parseQ := func(b []byte) error {
		return json.Unmarshal(b, &q)
	}
	_ = parseQ(b2)
	_ = a.Name

	// By-value pointer param &c points to the param slot, not outer a.
	parseValParam := func(c *Config) error {
		return json.Unmarshal(b2, &c)
	}
	_ = parseValParam(a)
	_ = a.Name
}

func closureAddrPositiveControls(b1, b2 []byte) {
	// Positive control 1: direct &a inside closure MUST kill a.
	var a1 *Config
	_ = json.Unmarshal(b1, &a1)
	if a1 == nil {
		return
	}
	parse1 := func(b []byte) error {
		return json.Unmarshal(b, &a1)
	}
	_ = parse1(b2)
	_ = a1.Name // want "unguarded (use of (pointer|path)|write to map) \"a1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 2: param dst any aliased to caller arg &a2 MUST kill a2.
	var a2 *Config
	_ = json.Unmarshal(b1, &a2)
	if a2 == nil {
		return
	}
	parse2 := func(dst any) error {
		return json.Unmarshal(b2, dst)
	}
	_ = parse2(&a2)
	_ = a2.Name // want "unguarded (use of (pointer|path)|write to map) \"a2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 2b: param pp **Config called with unknown source MUST kill a3.
	var a3 *Config
	_ = json.Unmarshal(b1, &a3)
	if a3 == nil {
		return
	}
	parse3 := func(pp **Config) {
		mutateConfigPP(pp)
	}
	parse3(getConfigPP())
	_ = a3.Name // want "unguarded (use of (pointer|path)|write to map) \"a3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 3: pp := getConfigPP(); mutateConfigPP(pp) MUST kill a4.
	var a4 *Config
	_ = json.Unmarshal(b1, &a4)
	if a4 == nil {
		return
	}
	parse4 := func() {
		pp := getConfigPP()
		mutateConfigPP(pp)
	}
	parse4()
	_ = a4.Name // want "unguarded (use of (pointer|path)|write to map) \"a4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 3b: nested closure capturing pp := getConfigPP() and pp := &a.
	var a5 *Config
	_ = json.Unmarshal(b1, &a5)
	if a5 == nil {
		return
	}
	outer5 := func() {
		pp := getConfigPP()
		inner := func() {
			mutateConfigPP(pp)
		}
		inner()
	}
	outer5()
	_ = a5.Name // want "unguarded (use of (pointer|path)|write to map) \"a5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	var a6 *Config
	_ = json.Unmarshal(b1, &a6)
	if a6 == nil {
		return
	}
	outer6 := func() {
		pp := &a6
		inner := func() {
			mutateConfigPP(pp)
		}
		inner()
	}
	outer6()
	_ = a6.Name // want "unguarded (use of (pointer|path)|write to map) \"a6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive control 3c: local holder widened via call / channel / slice inside closure.
	var a7 *Config
	_ = json.Unmarshal(b1, &a7)
	if a7 == nil {
		return
	}
	parse7 := func() {
		var pp **Config
		fillConfigPP(&pp)
		mutateConfigPP(pp)
	}
	parse7()
	_ = a7.Name // want "unguarded (use of (pointer|path)|write to map) \"a7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	var a8 *Config
	_ = json.Unmarshal(b1, &a8)
	if a8 == nil {
		return
	}
	parse8 := func() {
		ch := make(chan **Config, 1)
		fillConfigChan(ch)
		mutateConfigPP(<-ch)
	}
	parse8()
	_ = a8.Name // want "unguarded (use of (pointer|path)|write to map) \"a8\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	var a9 *Config
	_ = json.Unmarshal(b1, &a9)
	if a9 == nil {
		return
	}
	parse9 := func() {
		xs := make([]**Config, 1)
		fillConfigSlice(xs)
		mutateConfigPP(xs[0])
	}
	parse9()
	_ = a9.Name // want "unguarded (use of (pointer|path)|write to map) \"a9\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Nested closure widening an enclosing closure's local pp holder.
	var a10 *Config
	_ = json.Unmarshal(b1, &a10)
	if a10 == nil {
		return
	}
	outer10 := func() {
		var pp **Config
		initPP := func() {
			fillConfigPP(&pp)
		}
		initPP()
		mutateConfigPP(pp)
	}
	outer10()
	_ = a10.Name // want "unguarded (use of (pointer|path)|write to map) \"a10\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Nested closure capturing enclosing closure's **Config parameter.
	var a11 *Config
	_ = json.Unmarshal(b1, &a11)
	if a11 == nil {
		return
	}
	outer11 := func(pp **Config) {
		inner := func() {
			mutateConfigPP(pp)
		}
		inner()
	}
	outer11(getConfigPP())
	_ = a11.Name // want "unguarded (use of (pointer|path)|write to map) \"a11\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Pointer-receiver method widening a local struct value inside closure.
	var a12 *Config
	_ = json.Unmarshal(b1, &a12)
	if a12 == nil {
		return
	}
	parse12 := func() {
		var box ConfigBox
		box.Fill()
		box.Clear()
	}
	parse12()
	_ = a12.Name // want "unguarded (use of (pointer|path)|write to map) \"a12\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func addrAliasPostUseAndSwitchTag(p1, p2, p3, p4, p5, p6 *S, extPP **S) {
	// Case (b): mutatePP(&q) does not write p1 -> post-use NG004 (not NG001).
	var q1 *S
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	mutatePP(&q1)
	if p1 == nil {
		return
	}
	keep(&p1)

	// Local alias qq := &q2 also does not write p2 -> post-use NG004.
	var q2 *S
	qq2 := &q2
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	mutatePP(qq2)
	if p2 == nil {
		return
	}
	keep(&p2)

	// Positive control: unknown extPP can mutate addr-taken p3 -> NG001.
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""
	mutatePP(extPP)
	if p3 == nil {
		return
	}
	keep(&p3)

	// Positive control: unknown getPP() can mutate addr-taken p4 -> NG001.
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""
	mutatePP(getPP())
	if p4 == nil {
		return
	}
	keep(&p4)

	// Case (c): switch case lookup(&q5) cannot mutate addr-taken p5 -> default stays clean.
	keep(&p5)
	var q5 *S
	switch p5 {
	case lookup(&q5):
		return
	case nil:
		return
	default:
		_ = p5.X
	}

	// Positive control: switch case lookup(getPP()) can mutate addr-taken p6 -> default flags.
	keep(&p6)
	switch p6 {
	case lookup(getPP()):
		return
	case nil:
		return
	default:
		_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

// --- Ordered *ast.StarExpr kills in parallel assignment ---

func parallelStarAssignOrder(p2 *S) {
	// Case (a): p, *pp = &S{}, nil leaves p == nil at runtime -> MUST report.
	var p1 *S
	pp1 := &p1
	p1, *pp1 = &S{}, nil
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""

	// Checked variant -> NG004.
	if p2 == nil {
		return
	}
	pp2 := &p2
	p2, *pp2 = &S{}, nil
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Reverse slot order: *pp, p = nil, &S{} leaves p non-nil -> MUST stay clean.
	var p3 *S
	pp3 := &p3
	*pp3, p3 = nil, &S{}
	_ = p3.X

	// Rebinding pp in slot 0 while *pp writes original p in slot 1:
	// Go evaluates LHS pp before any LHS store, so *pp overwrites p4 (not other4).
	var p4, other4 *S
	pp4 := &p4
	p4 = &S{}
	other4 = &S{}
	pp4, *pp4 = &other4, nil
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""
	_ = other4.X

	// Guaranteed non-nil RHS on *pp preserves non-nil p5.
	var p5 *S
	pp5 := &p5
	p5, *pp5 = &S{}, &S{}
	_ = p5.X

	// Swap/copy ordering with *pp.
	var p6 *S
	pp6 := &p6
	p6 = &S{}
	*pp6, p6 = nil, p6
	_ = p6.X

	var p7 *S
	pp7 := &p7
	p7 = &S{}
	p7, *pp7 = p7, nil
	_ = p7.X // want "unguarded use of (pointer|non-stable expression) \"p7\""
}

// --- Restore masked priorNilCheck on ALL natural-loop exit edges ---

func multiBlockLoopExits(verbose bool, n int, p4 *S) {
	// Case (a): multi-block loop with break before write -> NG004.
	var p1 *S
	for {
		if verbose {
			log.Print("iter")
		}
		if done() {
			break
		}
		p1 = next()
		if p1 == nil {
			log.Print("nil")
		}
	}
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Case (b): post-write break retains loop-header masked(H) and restores priorNilCheck -> NG004 per [R-JOIN].
	var p2 *S
	for {
		p2 = next()
		if done() {
			break
		}
		p2 = next()
		if p2 == nil {
			log.Print("nil")
		}
	}
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Case (b2): multi-block loop with write before break retains masked(H) and restores on exit -> NG004.
	var p2b *S
	for {
		if verbose {
			p2b = next()
			if p2b == nil {
				log.Print("nil")
			}
			continue
		}
		p2b = next()
		if done() {
			break
		}
	}
	_ = p2b.X // want "unguarded (use of (pointer|path)|write to map) \"p2b\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Case (d): inner loop not checking p4 must not prematurely restore outer mask.
	for {
		for i := 0; i < n; i++ {
			log.Print(i)
		}
		_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""
		p4 = next()
		if p4 == nil {
			log.Print("nil")
		}
		if done() {
			break
		}
	}

	// Case (e): labeled break exiting outer loop restores masked priorNilCheck -> NG004.
	var p5 *S
outer:
	for {
		for i := 0; i < n; i++ {
			if done() {
				break outer
			}
		}
		p5 = next()
		if p5 == nil {
			log.Print("nil")
		}
	}
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Case (f): direct IIFE writing p6 before break retains masked(H) and restores on exit -> NG004.
	var p6 *S
	for {
		func() {
			p6 = next()
		}()
		if done() {
			break
		}
		p6 = next()
		if p6 == nil {
			log.Print("nil")
		}
	}
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func inLoopMultiBlockReassignNG001(verbose bool, p3 *S) {
	// Case (c): multi-block in-loop use before write (F1-15) stays NG001.
	for {
		if verbose {
			log.Print("iter")
		}
		_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""
		p3 = next()
		if p3 == nil {
			return
		}
	}
}

// --- Alignment check: cond.go p == q / p != q and ok == false / ok != true ---

func alignmentCondChecks(p, q *S, flag bool) {
	if q == nil || p != q {
		return
	}
	_ = p.X

	ok1 := p != nil
	if ok1 == false {
		return
	}
	_ = p.X

	var r *S
	if flag {
		r = &S{}
	}
	ok2 := r != nil
	if ok2 != true {
		return
	}
	_ = r.X

	var s *S
	if flag {
		s = &S{}
	}
	ok3 := s != nil
	if ok3 == true {
		_ = s.X
	}

	var u *S
	if flag {
		u = &S{}
	}
	ok4 := u != nil
	if ok4 != false {
		_ = u.X
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "loopexits")
}

func TestKnownNilUnequalEdgesSliceToArrayAndRecover(t *testing.T) {
	files := map[string]string{
		"knownnilrecover/knownnilrecover.go": `package knownnilrecover

import "log"

type S struct {
	X int
}

type Resetter interface {
	Reset()
}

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

type Byte4Ptr *[4]byte

func open() (*S, error)     { return &S{}, nil }
func risky()                {}
func cleanupOnly()          {}
func catchPanic()           { _ = recover() }
func catchGeneric[T any]()  { _ = recover() }
func (s *S) handlePanic()   { _ = recover() }
func (s *S) cleanupMethod() {}

// unequal-edge knownNil transfer + knownNil intersection.
func ptrNeqKnownNilAndMeet(p, q *S, c bool) {
	if q == nil && p != q {
		_ = p.X
	}

	var zero *S
	if p != zero {
		_ = p.X
	}
	switch p {
	case zero:
		return
	default:
		_ = p.X
	}
}

func knownNilIntersectionNegativeControls(p1, p2, q2, p3 *S, c bool) {
	if c {
		if p1 != nil {
			return
		}
	}
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	if c {
		if q2 != nil {
			return
		}
	}
	if p2 != q2 {
		_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
	}

	var zero *S
	if c {
		zero = &S{}
	}
	if p3 != zero {
		_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""
	}
}

// slice-to-array-pointer conversion (*[N]T)(s).
func sliceToArrayPtrOrigins(s []byte) {
	ok1 := (*[4]byte)(s)
	_ = *ok1
	ok2 := Byte4Ptr(s)
	_ = *ok2

	badZero := (*[0]byte)(s)
	_ = *badZero // want "unguarded use of (pointer|non-stable expression) \"badZero\""

	badNil := (*[4]byte)(nil)
	_ = *badNil // want "unguarded use of (pointer|non-stable expression) \"badNil\""
}

// peeled conversions & type assertions across inline, multi-assign, closures, and IIFEs.
func peeledRefAliases(p1, p2, p3, p4, p5, p6 *S) {
	// Conversion alias: Resetter(srv).
	if p1 != nil {
		srv := &ResetServer{}
		r := Resetter(srv)
		srv.OnReset(func() { p1 = nil })
		p1 = &S{}
		r.Reset()
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Single-value type assertion alias (both directions).
	if p2 != nil {
		srv := &ResetServer{}
		var x any = srv
		r := x.(*ResetServer)
		if r != nil {
			r.OnReset(func() { p2 = nil })
			p2 = &S{}
			srv.Reset()
			_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Comma-ok type assertion alias (AssignStmt + ValueSpec).
	if p3 != nil {
		srv := &ResetServer{}
		var x any = srv
		r, ok := x.(*ResetServer)
		if ok && r != nil {
			srv.OnReset(func() { p3 = nil })
			p3 = &S{}
			r.Reset()
			_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	if p4 != nil {
		srv := &ResetServer{}
		var x any = srv
		var r, ok = x.(*ResetServer)
		if ok && r != nil {
			r.OnReset(func() { p4 = nil })
			p4 = &S{}
			srv.Reset()
			_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Type assertion inside closure (recordLitAliases) + IIFE param binding.
	if p5 != nil {
		srv := &ResetServer{}
		var x any = srv
		install := func() {
			r, ok := x.(*ResetServer)
			if ok && r != nil {
				r.OnReset(func() { p5 = nil })
			}
		}
		install()
		p5 = &S{}
		srv.Reset()
		_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	if p6 != nil {
		srv := &ResetServer{}
		func(r Resetter) {
			if srv != nil {
				srv.OnReset(func() { p6 = nil })
			}
			p6 = &S{}
			r.Reset()
		}(Resetter(srv))
		_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

// same-package functions/methods & local closure variables calling recover().
func samePkgAndLocalRecoverResolution(bad bool) {
	// Same-package func calling recover().
	var p1 *S
	func() {
		defer catchPanic()
		risky()
		p1 = &S{}
	}()
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""

	// Same-package generic func calling recover().
	var p2 *S
	func() {
		defer catchGeneric[int]()
		risky()
		p2 = &S{}
	}()
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""

	// Same-package method calling recover().
	var p3 *S
	func() {
		s := &S{}
		defer s.handlePanic()
		risky()
		p3 = &S{}
	}()
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""

	// Local closure var declared inside IIFE.
	var p4 *S
	func() {
		recoverFn := func() { _ = recover() }
		defer recoverFn()
		risky()
		p4 = &S{}
	}()
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""

	// Local closure var declared in enclosing func and copied.
	var p5 *S
	outerRecover := func() { _ = recover() }
	copiedRecover := outerRecover
	func() {
		defer copiedRecover()
		risky()
		p5 = &S{}
	}()
	_ = p5.X // want "unguarded use of (pointer|non-stable expression) \"p5\""

	// Local var holding same-package recovering method value, used inside nested FuncLit's IIFE.
	var p6 *S
	sOuter := &S{}
	methodVal := sOuter.handlePanic
	nested := func() {
		func() {
			defer methodVal()
			risky()
			p6 = &S{}
		}()
		_ = p6.X // want "unguarded use of (pointer|non-stable expression) \"p6\""
	}
	_ = nested

	// Negative controls: same-package func/method & local closure NOT calling recover() -> 0 diags.
	var ok1, ok2, ok3, ok4 *S
	func() {
		defer cleanupOnly()
		risky()
		ok1 = &S{}
	}()
	_ = ok1.X

	func() {
		defer cleanupOnly()
		if bad {
			panic("boom")
		}
		ok2 = &S{}
	}()
	_ = ok2.X

	func() {
		s := &S{}
		defer s.cleanupMethod()
		risky()
		ok3 = &S{}
	}()
	_ = ok3.X

	cleanupVar := func() {}
	func() {
		defer cleanupVar()
		risky()
		ok4 = &S{}
	}()
	_ = ok4.X
}

// paired monotonicity of revokeAndMarkKnownNil with and without earlier err guard.
func revokeAndMarkKnownNilMonotonicity(cond bool) {
	// Without earlier err guard.
	r1, e1 := open()
	if r1 == nil {
		log.Print("nil")
	}
	if e1 != nil {
		return
	}
	_ = r1.X

	// With earlier err guard + merge: must behave identically (monotone).
	r2, e2 := open()
	if e2 != nil {
		return
	}
	if cond {
		log.Print("merge")
	}
	if r2 == nil {
		log.Print("nil")
	}
	if e2 != nil {
		return
	}
	_ = r2.X

	// Copy alias after earlier err guard preserves monotonicity.
	r3, e3 := open()
	if e3 != nil {
		return
	}
	q3 := r3
	if q3 == nil {
		log.Print("nil")
	}
	if e3 != nil {
		return
	}
	_ = q3.X

	// Proven bool alias preserved across nil check whether or not err was already checked.
	r4, e4 := open()
	if e4 != nil {
		return
	}
	hasR4 := r4 != nil
	if r4 == nil {
		log.Print("nil")
	}
	if hasR4 {
		_ = r4.X
	}

	// Revocation still flags when no err check follows non-exiting nil check, or inside nil branch.
	r5, e5 := open()
	if e5 != nil {
		return
	}
	if r5 == nil {
		log.Print("nil")
	}
	_ = r5.X // want "unguarded (use of (pointer|path)|write to map) \"r5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	r6, e6 := open()
	if e6 != nil {
		return
	}
	if r6 == nil {
		if e6 == nil {
			_ = r6.X // want "unguarded (use of (pointer|path)|write to map) \"r6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "knownnilrecover")
}

func TestKnownNilLoopLinkPromotionAndDiamonds(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func Nil(_ TestingT, _ any, _ ...any) {}
func NoError(_ TestingT, _ error, _ ...any) {}
`,
		"knloop/knloop.go": `package knloop

import (
	"log"
	"testing"

	"github.com/stretchr/testify/require"
)

type S struct {
	X int
	Y int
}

func (s *S) Close() {}

func open() (*S, error)  { return &S{}, nil }
func cond() bool         { return true }
func use()               {}

// Plain [R-JOIN] link intersection preserves companion links when both incoming
// edges carry the link (including nested if-guards and re-opened loops), while
// rejecting knownNil paths that keep knownNil or lack the companion link.
func errLinkLoopKnownNilEntry(t *testing.T, flag bool) {
	// Loop where res stays knownNil across all iterations blocks errLink -> NG004.
	res, err := open()
	if res == nil {
		for cond() {
			if err == nil && res.X > 0 { // want "unguarded (use of (pointer|path)|write to map) \"res\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
				use()
			}
		}
	}

	// Post-report propagation deduplicates same-expression res2.X && res2.Y.
	res2, err2 := open()
	if res2 == nil {
		for cond() {
			if err2 == nil && res2.X > 0 && res2.Y > 0 { // want "unguarded (use of (pointer|path)|write to map) \"res2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
				use()
			}
		}
	}

	// Same-block require.Nil + require.NoError reports NG004 standalone and when loop retains knownNil.
	res3, err3 := open()
	require.Nil(t, res3)
	require.NoError(t, err3)
	_ = res3.X // want "unguarded (use of (pointer|path)|write to map) \"res3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	res4, err4 := open()
	require.Nil(t, res4)
	for cond() {
		require.NoError(t, err4)
		_ = res4.X // want "unguarded (use of (pointer|path)|write to map) \"res4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Guaranteed-first-iter loop starting with knownNil res and no errLink on entry -> NG001.
	var res5 *S
	var err5 error
	for i := 0; i < 3; i++ {
		if err5 == nil && res5.X > 0 { // want "unguarded use of (pointer|non-stable expression) \"res5\""
			use()
		}
		res5, err5 = open()
	}

	// Nested guard with early return matches if flag && res != nil { return } -> 0.
	res6, err6 := open()
	if flag {
		if res6 != nil {
			return
		}
	}
	if err6 != nil {
		return
	}
	_ = res6.X

	res7, err7 := open()
	if flag && res7 != nil {
		return
	}
	if err7 != nil {
		return
	}
	_ = res7.X
}

// Guaranteed-first-iter loops inside a diamond branch converge before the join
// block in effective RPO (both in normal functions and direct IIFEs).
func guaranteedFirstIterLoopDiamondSafe() {
	res1, err1 := open()
	if res1 != nil {
		for i := 0; i < 3; i++ {
			use()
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
			use()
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
			use()
		}
		defer res3.Close()
	}
	if err3 == nil && res3.X > 0 {
		use()
	}

	var adopted *S
	func() {
		res4, err4 := open()
		if res4 != nil {
			for i := 0; i < 3; i++ {
				use()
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
				use()
			}
			defer res5.Close()
		}
		if err5 != nil {
			return
		}
		_ = res5.X
	}()

	func() {
		res6, err6 := open()
		if res6 != nil {
			for i := 0; i < 3; i++ {
				use()
			}
			defer res6.Close()
		}
		if err6 == nil && res6.X > 0 {
			use()
		}
	}()
}

// Multi-block http.Client.Do style diamonds stay clean both standalone and in a loop.
func multiBlockDeferCloseDiamondSafe(verbose bool) {
	res, err := open()
	if res != nil {
		if verbose {
			log.Print("x")
		}
		defer res.Close()
	}
	if err == nil && res.X > 0 {
		use()
	}

	for cond() {
		res2, err2 := open()
		if res2 != nil {
			if verbose {
				log.Print("x")
			}
			defer res2.Close()
		}
		if err2 == nil && res2.X > 0 {
			use()
		}
	}
}

// Contradictory second nil check after a dominating nil guard keeps p proven non-nil.
func contradictorySecondNilCheckSafe(p *S) {
	if p == nil {
		return
	}
	if p == nil {
		log.Print("x")
	}
	_ = p.X
}
`,
	}
	runFlowPackageBothModes(t, files, "knloop")

	// Default-mode ok-link and falseOk-link loop variants with knownNil entry.
	okFiles := map[string]string{
		"knokloop/knokloop.go": `package knokloop

type S struct {
	X int
	Y int
}

func cond() bool { return true }
func use()       {}

func okAndFalseOkLoopKnownNilEntry(m map[string]*S, k string, flag bool) {
	p, ok := m[k]
	if p == nil {
		for cond() {
			if ok && p.X > 0 && p.Y > 0 { // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
				use()
			}
		}
	}

	q, ok2 := m[k]
	missing := !ok2
	if q == nil {
		for cond() {
			if !missing && q.X > 0 { // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
				use()
			}
		}
	}

	// Nested guard with early return matches if flag && v != nil { return } -> 0.
	v, ok3 := m[k]
	if flag {
		if v != nil {
			return
		}
	}
	if !ok3 {
		return
	}
	_ = v.X
}

func okLinkGuaranteedFirstIterLoopDiamondSafe(m map[string]*S, k string) {
	v1, ok1 := m[k]
	if v1 != nil {
		for i := 0; i < 3; i++ {
			use()
		}
	}
	if ok1 {
		_ = v1.X
	}

	v2, ok2 := m[k]
	if v2 != nil {
		for i := 0; i < 3; i++ {
			use()
		}
	}
	if !ok2 {
		return
	}
	_ = v2.X

	v3, ok3 := m[k]
	if v3 != nil {
		for range 3 {
			use()
		}
	}
	if !ok3 {
		return
	}
	_ = v3.X

	func() {
		v4, ok4 := m[k]
		if v4 != nil {
			for i := 0; i < 3; i++ {
				use()
			}
		}
		if ok4 {
			_ = v4.X
		}

		v5, ok5 := m[k]
		if v5 != nil {
			for range 3 {
				use()
			}
		}
		if !ok5 {
			return
		}
		_ = v5.X
	}()
}
`,
	}
	runFlowPackage(t, okFiles, "knokloop", DefaultConfig())
}

func TestLoopCarriedPrevF115(t *testing.T) {
	files := map[string]string{
		"loopf115/loopf115.go": `package loopf115

type S struct{ X int }

func next(_ int) *S { return &S{} }

func loopCarriedPrev(xs []int) {
	var prev *S
	for i, x := range xs {
		if i > 0 {
			_ = prev.X // want "unguarded use of (pointer|non-stable expression) \"prev\""
		}
		prev = next(x)
		if prev == nil {
			return
		}
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "loopf115")
}
