package analyzer

import (
	"strings"
	"testing"
)

func TestNestedClosurePrecisionEnclosingKillsChannelsAndBoolConsts(t *testing.T) {
	files := map[string]string{
		"nestedclos/nestedclos.go": `package nestedclos

import "runtime"

type S struct{ X int }
type FnHolder struct{ Fn func() }
type FactoryHolder struct{ Make func() func() }

type ResetServer struct {
	fn func()
}

func (s *ResetServer) OnReset(fn func()) {
	if s != nil {
		s.fn = fn
	}
}

func (s *ResetServer) OnFactory(fn func() func()) {
	if s != nil && fn != nil {
		s.fn = fn()
	}
}

func (s *ResetServer) Reset() {
	if s != nil && s.fn != nil {
		s.fn()
	}
}

func run(fn func())               { fn() }
func runFactory(fn func() func()) { fn()() }
func mutatePP(_ **S)              {}

// --- nested FuncLit direct vs assigned/returned/sent precision ---

func nestedFuncLitDirectInvocationsStillKill(p1, p2, p3, p4, p5 *S) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil {
		return
	}
	f1 := func() { func() { p1 = nil }() }
	f1()
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	f2 := func() { run(func() { p2 = nil }) }
	f2()
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	f3 := func() { go func() { p3 = nil }() }
	f3()
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	f4 := func() { defer func() { p4 = nil }() }
	f4()
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	f5 := func() {
		for range func(yield func() bool) {
			p5 = nil
			yield()
		} {
		}
	}
	f5()
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func nestedFuncLitSelfWriteInvokeAndReturn(p, q, r *S) {
	if p == nil || q == nil || r == nil {
		return
	}
	var cleanup func()
	runBoth := func() {
		cleanup = func() { p = nil }
		cleanup()
	}
	runBoth()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	var cleanup2 func()
	makeAndReturn := func() func() {
		cleanup2 = func() { q = nil }
		return cleanup2
	}
	fn := makeAndReturn()
	_ = q.X
	fn()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	var mk func() func()
	runFactoryInside := func() {
		mk = func() func() { return func() { r = nil } }
		f := mk()
		f()
	}
	runFactoryInside()
	_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func nestedFuncLitFactoriesWrappersAndMethodFlatten(p, q, r, u, v, w *S) {
	if p == nil || q == nil || r == nil || u == nil || v == nil || w == nil {
		return
	}
	// Multi-level factory: safe until innermost closure runs.
	makeFactory := func() func() func() {
		return func() func() {
			return func() { p = nil }
		}
	}
	f := makeFactory()
	_ = p.X
	g := f()
	_ = p.X
	g()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Wrapper calling makeReset() without invoking returned closure is safe;
	// wrapper invoking it or returning it propagates precisely.
	makeReset := func() func() { return func() { q = nil } }
	noopWrap := func() {
		fn := makeReset()
		_ = fn
	}
	noopWrap()
	_ = q.X
	passThrough := func() func() { return makeReset() }
	got := passThrough()
	_ = q.X
	got()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Wrapper calling makeReset() and invoking returned closure kills immediately.
	makeResetR := func() func() { return func() { r = nil } }
	callWrap := func() {
		fn := makeResetR()
		fn()
	}
	callWrap()
	_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Passing factory as call argument flattens returnTaint (direct & in closure).
	makeResetU := func() func() { return func() { u = nil } }
	runFactory(makeResetU)
	_ = u.X // want "unguarded (use of (pointer|path)|write to map) \"u\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Passing factory to method receiver flattens when receiver method runs.
	makeResetV := func() func() { return func() { v = nil } }
	srv := &ResetServer{}
	srv.OnFactory(makeResetV)
	v = &S{}
	srv.Reset()
	_ = v.X // want "unguarded (use of (pointer|path)|write to map) \"v\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Direct call-of-call makeReset()() kills immediately; struct field factory stays precise.
	var fh FactoryHolder
	fh.Make = func() func() { return func() { w = nil } }
	wFn := fh.Make()
	_ = w.X
	wFn()
	_ = w.X // want "unguarded (use of (pointer|path)|write to map) \"w\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func localFactoryAndNestedAssignmentsPrecision(p, q *S) {
	if p == nil || q == nil {
		return
	}
	// Outer closure with local factory returning local closure: unused stays safe, used kills.
	safeLocal := func() {
		localReset := func() { p = nil }
		mk := func() func() { return localReset }
		fn := mk()
		_ = fn
	}
	safeLocal()
	_ = p.X

	callLocal := func() {
		localReset := func() { p = nil }
		mk := func() func() { return localReset }
		fn := mk()
		fn()
	}
	callLocal()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Doubly-nested assigned closures: safe after setup() and c1(), killed after c2().
	var c1, c2 func()
	setup := func() {
		c1 = func() {
			c2 = func() { q = nil }
		}
	}
	setup()
	_ = q.X
	c1()
	_ = q.X
	c2()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Closure storing nested FuncLit in composite literal stays safe until field is called.
	var h FnHolder
	var r *S
	r = &S{}
	installHolder := func() {
		h = FnHolder{Fn: func() { r = nil }}
	}
	installHolder()
	_ = r.X
	h.Fn()
	_ = r.X // want "unguarded use of (pointer|non-stable expression) \"r\""
}

// --- enclosing kills into nested and doubly-nested FuncLits ---

func enclosingKillsDoublyNestedAndAliases(p, q, r *S) {
	// Doubly-nested closure calling top-level reset, factory, and indirect *pp = nil.
	reset := func() { p = nil }
	makeResetQ := func() func() { return func() { q = nil } }
	rp := &r
	outer := func() {
		inner := func() {
			if p == nil || q == nil || r == nil || rp == nil {
				return
			}
			reset()
			_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

			fn := makeResetQ()
			_ = q.X
			fn()
			_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

			mutatePP(rp)
			_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		inner()
	}
	outer()
}

func enclosingKillsOrderIndependenceShadowingAndNoNonNilInheritance(p, q *S) {
	// Sibling closure assigned AFTER run in source order still kills inside run.
	var lateReset func()
	runLate := func() {
		if p == nil {
			return
		}
		lateReset()
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	lateReset = func() { p = nil }
	runLate()

	// Shadowed parameter p is NOT killed by outer lateReset, and outer reset on p
	// does NOT kill unrelated q inside nested closure.
	shadowAndUnrelated := func(p *S) {
		if p == nil || q == nil {
			return
		}
		lateReset()
		_ = p.X
		_ = q.X
	}
	shadowAndUnrelated(p)

	// Direct synchronous IIFE inherits call-site guards (F1-19 / [R-CLOSURE]),
	// while non-IIFE closures (stored / go) do not inherit guards on closure-mutated
	// captures (lateReset writes p), carrying outer check history into NG004 (F2-22).
	if p == nil {
		return
	}
	func() {
		_ = p.X
	}()
	nonIIFE := func() {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	_ = nonIIFE
}

func enclosingKillsExactUnguardedPPAndValueSpecRangeSelect(p, q, r *S) {
	// Both direct IIFE and non-IIFE closure inherit read-only local pp := &p (F2-20),
	// so only p.X reports NG004 after *pp = nil.
	pp := &p
	func() {
		if p == nil {
			return
		}
		*pp = nil
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}()
	nonIIFEPP := func() {
		if p == nil {
			return
		}
		*pp = nil
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	_ = nonIIFEPP

	// ValueSpec + range + select in enclosing function propagate kills to nested closure.
	var cbs = []func(){func() { q = nil }}
	for _, cb := range cbs {
		func() {
			if q == nil {
				return
			}
			cb()
			_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}()
	}

	ch := make(chan func(), 1)
	ch <- func() { r = nil }
	select {
	case fn := <-ch:
		func() {
			if r == nil {
				return
			}
			fn()
			_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}()
	}
}

// --- channel send/select-receive edge cases & sends inside closures ---

func channelAndSelectTaintVariants(p, q, r, u *S) {
	if p == nil || q == nil || r == nil || u == nil {
		return
	}
	// Select comma-ok receive closure.
	ch1 := make(chan func(), 1)
	ch1 <- func() { p = nil }
	select {
	case fn, ok := <-ch1:
		if ok {
			fn()
		}
	}
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Select comma-ok receive address-holder.
	ch2 := make(chan **S, 1)
	ch2 <- &q
	select {
	case qp, ok := <-ch2:
		if ok {
			mutatePP(qp)
		}
	}
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Select send propagates to channel for subsequent receive.
	ch3 := make(chan func(), 1)
	select {
	case ch3 <- func() { r = nil }:
	}
	r = &S{}
	(<-ch3)()
	_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Send inside closure does NOT kill until received and invoked; same for &u.
	ch4 := make(chan func(), 1)
	sendFn := func() { ch4 <- func() { u = nil } }
	sendFn()
	_ = u.X
	(<-ch4)()
	_ = u.X // want "unguarded (use of (pointer|path)|write to map) \"u\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	var v *S
	v = &S{}
	ch5 := make(chan **S, 1)
	sendAddr := func() { ch5 <- &v }
	sendAddr()
	_ = v.X
	mutatePP(<-ch5)
	_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
}

// --- literal bool expressions vs shadowed/named/platform constants ---

func boolConstLiteralVsNamedAndShadowed(p, q, r *S) {
	// Literal boolean combinations still prune dead branches.
	if false || !true {
		_ = p.X
	}
	if true == false {
		_ = p.X
	}
	if true != true {
		_ = p.X
	}
	if true && !false {
		p = &S{}
	}
	_ = p.X

	// Short-circuit with platform constant does NOT prune RHS.
	if runtime.GOOS == "nonexistent" && q.X > 0 { // want "unguarded use of (pointer|non-stable expression) \"q\""
		return
	}

	// Shadowed const named "true" is NOT universe true and must NOT prune.
	const true = false
	if true {
		_ = r.X // want "unguarded use of (pointer|non-stable expression) \"r\""
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "nestedclos")
}

func TestClosureSummaryAndStarWriteParity(t *testing.T) {
	files := map[string]string{
		"closureparity/closureparity.go": `package closureparity

import "encoding/json"

type S struct {
	X int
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

type FnHolder struct {
	Fn func()
}

type App struct {
	Srv *FnHolder
}

func keep(_ any)                {}
func mutateConfigPP(_ **Config) {}
func getPP() **S                { return nil }
func getConfigPP() **Config     { return nil }

// --- expandTaint & resolveLocalHolderTaint fixpoint ---

func expandTaintChain() {
	var p *S
	var cleanup func()
	setup := func() { cleanup = func() { p = nil } }
	run := func() { setup(); cleanup() }
	p = &S{}
	run()
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func expandTaintThreeLevelAndRetRef() {
	// 3-level nested writes via outer vars.
	var p1 *S
	var b1, c1 func()
	a1 := func() {
		b1 = func() {
			c1 = func() { p1 = nil }
		}
	}
	run1 := func() {
		a1()
		b1()
		c1()
	}
	p1 = &S{}
	run1()
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""

	// retRef resolved against accumulated write from sibling setup().
	var p2 *S
	var makeCleanup func() func()
	setup2 := func() {
		makeCleanup = func() func() {
			return func() { p2 = nil }
		}
	}
	run2 := func() {
		setup2()
		fn := makeCleanup()
		fn()
	}
	p2 = &S{}
	run2()
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
}

func iifeThreeLevelLocalChain() {
	// Case 2: IIFE 3-level local chain a -> b -> c.
	var p1 *S
	var run1 func()
	func() {
		var c func()
		b := func() { c = func() { p1 = nil } }
		a := func() { b(); c() }
		run1 = func() { a() }
	}()
	p1 = &S{}
	run1()
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""

	// IIFE 3-level nested local writes: a writes b which writes c; run calls a, b, c.
	var p2 *S
	var run2 func()
	func() {
		var b, c func()
		a := func() {
			b = func() {
				c = func() { p2 = nil }
			}
		}
		run2 = func() { a(); b(); c() }
	}()
	p2 = &S{}
	run2()
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""

	// IIFE cross-closure local write chain: a writes b (calling c), d writes c (clearing p3).
	var p3 *S
	var run3 func()
	func() {
		var b, c func()
		a := func() { b = func() { c() } }
		d := func() { c = func() { p3 = nil } }
		run3 = func() { a(); d(); b() }
	}()
	p3 = &S{}
	run3()
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""

	// Non-IIFE nested closure grandparent localWrites propagation.
	var p4 *S
	var run4 func()
	outer := func() {
		var c func()
		a := func() {
			b := func() { c = func() { p4 = nil } }
			b()
		}
		run4 = func() { a(); c() }
	}
	outer()
	p4 = &S{}
	run4()
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""
}

// --- Exact *qq star-base resolution ---

func exactStarBaseClean(b []byte, n int) {
	// Case (a): captured outer qq := &q written via *qq = nil must not kill a.
	var a, q *Config
	_ = json.Unmarshal(b, &a)
	if a == nil {
		return
	}
	qq := &q
	clear := func() {
		if qq != nil {
			*qq = nil
		}
	}
	clear()
	_ = a.Name

	// Local qq := &q inside closure must stay clean.
	clearLocal := func() {
		lqq := &q
		*lqq = nil
	}
	clearLocal()
	_ = a.Name

	// Closure-local var c + *cc = nil must stay clean.
	clearOwn := func() {
		var c *Config
		cc := &c
		*cc = nil
	}
	clearOwn()
	_ = a.Name

	// ConfigWithAny with local qq := &q must stay clean.
	var aAny, qAny *ConfigWithAny
	_ = json.Unmarshal(b, &aAny)
	if aAny == nil {
		return
	}
	clearAny := func() {
		lqq := &qAny
		*lqq = nil
	}
	clearAny()
	_ = aAny.Name

	// Guaranteed non-nil write *aa = &Config{} inside closure preserves nonNil.
	aa := &a
	setNonNil := func() {
		if aa != nil {
			*aa = &Config{}
		}
	}
	setNonNil()
	_ = a.Name

	// Loop containing *qq = nil must not mark a as loop-reassigned.
	for i := 0; i < n; i++ {
		*qq = nil
	}
	_ = a.Name
}

func exactStarBasePostUse(a1, a2, a3 *S) {
	// Case (b): *qq = nil writes q, not a1 -> post-use NG004 (not NG001).
	var q1 *S
	qq1 := &q1
	_ = a1.X // want "unguarded (use of (pointer|path)|write to map) \"a1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	*qq1 = nil
	if a1 == nil {
		return
	}
	keep(&a1)

	// Positive control: *aa2 = nil DOES write a2 -> NG001.
	aa2 := &a2
	_ = a2.X // want "unguarded use of (pointer|non-stable expression) \"a2\""
	*aa2 = nil
	if a2 == nil {
		return
	}
	keep(&a2)

	// Positive control: *unk = nil unconditionally between use and check -> NG001.
	unk := getPP()
	if unk == nil {
		return
	}
	_ = a3.X // want "unguarded use of (pointer|non-stable expression) \"a3\""
	*unk = nil
	if a3 == nil {
		return
	}
	keep(&a3)
}

func exactStarBasePositiveControls(b []byte) {
	// aa := &a; clear := func() { *aa = nil } -> NG004.
	var a1 *Config
	_ = json.Unmarshal(b, &a1)
	if a1 == nil {
		return
	}
	aa1 := &a1
	clear1 := func() {
		if aa1 != nil {
			*aa1 = nil
		}
	}
	clear1()
	_ = a1.Name // want "unguarded (use of (pointer|path)|write to map) \"a1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// unknownPP := getConfigPP(); clear := func() { *unknownPP = nil } -> NG004.
	var a2 *Config
	_ = json.Unmarshal(b, &a2)
	if a2 == nil {
		return
	}
	unknownPP := getConfigPP()
	clear2 := func() {
		if unknownPP != nil {
			*unknownPP = nil
		}
	}
	clear2()
	_ = a2.Name // want "unguarded (use of (pointer|path)|write to map) \"a2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Reassigning qq from &q to &a between calls: first call clean, second kills a3.
	var a3, q3 *Config
	_ = json.Unmarshal(b, &a3)
	if a3 == nil {
		return
	}
	qq3 := &q3
	clear3 := func() {
		if qq3 != nil {
			*qq3 = nil
		}
	}
	clear3()
	_ = a3.Name
	qq3 = &a3
	clear3()
	_ = a3.Name // want "unguarded (use of (pointer|path)|write to map) \"a3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- summarizeFuncLit ref-copy aliases & captured outer roots ---

func closureRefCopyAliases() {
	// Case: alias := h; alias.Fn = func() { p = nil }
	var p1 *S
	h1 := &FnHolder{}
	install1 := func() {
		alias := h1
		if alias != nil {
			alias.Fn = func() { p1 = nil }
		}
	}
	install1()
	p1 = &S{}
	h1.Fn()
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""

	// Chained: a1 := h; a2 := a1; a2.Fn = ...
	var p2 *S
	h2 := &FnHolder{}
	install2 := func() {
		a1 := h2
		a2 := a1
		if a2 != nil {
			a2.Fn = func() { p2 = nil }
		}
	}
	install2()
	p2 = &S{}
	h2.Fn()
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""

	// Selector path: alias := app.Srv; alias.Fn = ...
	var p3 *S
	app3 := &App{Srv: &FnHolder{}}
	install3 := func() {
		if app3 == nil {
			return
		}
		alias := app3.Srv
		if alias != nil {
			alias.Fn = func() { p3 = nil }
		}
	}
	install3()
	p3 = &S{}
	app3.Srv.Fn()
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""

	// Composite literal capturing outer root: w := &App{Srv: outerSrv}; w.Srv.Fn = ...
	var p4 *S
	outerSrv4 := &FnHolder{}
	install4 := func() {
		w := &App{Srv: outerSrv4}
		w.Srv.Fn = func() { p4 = nil }
	}
	install4()
	p4 = &S{}
	outerSrv4.Fn()
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""

	// Reading tainted outer holder through alias inside closure.
	var p5 *S
	h5 := &FnHolder{}
	h5.Fn = func() { p5 = nil }
	run5 := func() {
		alias := h5
		if alias != nil {
			alias.Fn()
		}
	}
	p5 = &S{}
	run5()
	_ = p5.X // want "unguarded use of (pointer|non-stable expression) \"p5\""

	// Clean negative control: writing unrelated local holder does not taint h6.Fn.
	var p6 *S
	h6 := &FnHolder{Fn: func() {}}
	install6 := func() {
		other := &FnHolder{}
		other.Fn = func() { p6 = nil }
		_ = other
	}
	install6()
	p6 = &S{}
	h6.Fn()
	_ = p6.X

	// Flow-insensitive closure summary: alias rebound after aliasing h7 is
	// conservatively treated as still potentially aliasing h7 (no false negative).
	var p7 *S
	h7 := &FnHolder{}
	install7 := func() {
		alias := h7
		alias = &FnHolder{}
		alias.Fn = func() { p7 = nil }
	}
	install7()
	p7 = &S{}
	h7.Fn()
	_ = p7.X // want "unguarded use of (pointer|non-stable expression) \"p7\""
}

// --- Inline vs Closure parity for unknown-address call arguments ---

func inlineClosureAddrParity(b []byte, nonAddrA1, nonAddrA2 *Config) {
	// Inline: addr-taken guarded a1 + pp := getConfigPP(); mutateConfigPP(pp) -> NG004.
	var a1 *Config
	_ = json.Unmarshal(b, &a1)
	if a1 == nil {
		return
	}
	pp1 := getConfigPP()
	mutateConfigPP(pp1)
	_ = a1.Name // want "unguarded (use of (pointer|path)|write to map) \"a1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Stored closure: identical pattern -> NG004.
	var a2 *Config
	_ = json.Unmarshal(b, &a2)
	if a2 == nil {
		return
	}
	run2 := func() {
		pp2 := getConfigPP()
		mutateConfigPP(pp2)
	}
	run2()
	_ = a2.Name // want "unguarded (use of (pointer|path)|write to map) \"a2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Inline method receiver widened via Fill() then Clear() -> NG004.
	var a3 *Config
	_ = json.Unmarshal(b, &a3)
	if a3 == nil {
		return
	}
	var box3 ConfigBox
	box3.Fill()
	box3.Clear()
	_ = a3.Name // want "unguarded (use of (pointer|path)|write to map) \"a3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Clean control inline: nonAddrA1 is NOT address-taken -> clean.
	if nonAddrA1 == nil {
		return
	}
	ppClean1 := getConfigPP()
	mutateConfigPP(ppClean1)
	_ = nonAddrA1.Name

	// Clean control stored closure: nonAddrA2 is NOT address-taken -> clean.
	if nonAddrA2 == nil {
		return
	}
	runClean2 := func() {
		ppClean2 := getConfigPP()
		mutateConfigPP(ppClean2)
	}
	runClean2()
	_ = nonAddrA2.Name
}
`,
	}
	runFlowPackageBothModes(t, files, "closureparity")
}

func TestClosureSummaryParityEdgeCases(t *testing.T) {
	files := map[string]string{
		"closureparityedge/edge.go": `package closureparityedge

import (
	"encoding/json"
	"unsafe"
)

type S struct {
	X int
}

type Config struct {
	Name string
}

type ConfigBox struct {
	PP **Config
}

func (b *ConfigBox) Clear() {}

type FnHolder struct {
	Fn func()
}

type App struct {
	Srv *FnHolder
}

func getConfigPP() **Config { return nil }

// Nested closures using localStarWrites across 2 and 3 levels, plus outer addrRef & param.
func nestedClosureLocalStarWrites(b []byte) {
	var a, q *Config
	_ = json.Unmarshal(b, &a)
	if a == nil {
		return
	}
	// Clean: enclosing closure defines qq := &q, inner writes *qq = nil.
	outerClean := func() {
		qq := &q
		inner := func() {
			if qq != nil {
				*qq = nil
			}
		}
		inner()
	}
	outerClean()
	_ = a.Name

	// Positive: enclosing closure defines qq := &a, 3-level inner writes *qq = nil -> NG004.
	var a2 *Config
	_ = json.Unmarshal(b, &a2)
	if a2 == nil {
		return
	}
	outer3 := func() {
		qq := &a2
		mid := func() {
			inner := func() {
				if qq != nil {
					*qq = nil
				}
			}
			inner()
		}
		mid()
	}
	outer3()
	_ = a2.Name // want "unguarded (use of (pointer|path)|write to map) \"a2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Positive: enclosing closure receives param pp **Config -> NG004.
	var a3 *Config
	_ = json.Unmarshal(b, &a3)
	if a3 == nil {
		return
	}
	outerParam := func(pp **Config) {
		inner := func() {
			if pp != nil {
				*pp = nil
			}
		}
		inner()
	}
	outerParam(getConfigPP())
	_ = a3.Name // want "unguarded (use of (pointer|path)|write to map) \"a3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Outer qq forwarded through enclosing closure local copy into inner star write.
	var a4, q4 *Config
	_ = json.Unmarshal(b, &a4)
	if a4 == nil {
		return
	}
	outerQQ := &q4
	outerFwd := func() {
		localQQ := outerQQ
		inner := func() {
			if localQQ != nil {
				*localQQ = nil
			}
		}
		inner()
	}
	outerFwd()
	_ = a4.Name
	outerQQ = &a4
	outerFwd()
	_ = a4.Name // want "unguarded (use of (pointer|path)|write to map) \"a4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// IIFE localStarWrites, retRefs against matchWrites, and method receiver prefix addr writes.
func iifeStarWritesAndRetRefs(b []byte) {
	var a1, q1 *Config
	_ = json.Unmarshal(b, &a1)
	if a1 == nil {
		return
	}
	var clearClean func()
	func() {
		qq := &q1
		clearClean = func() {
			if qq != nil {
				*qq = nil
			}
		}
	}()
	clearClean()
	_ = a1.Name

	// IIFE local qq written by setup closure and dereferenced by clear closure -> NG004.
	var a2 *Config
	_ = json.Unmarshal(b, &a2)
	if a2 == nil {
		return
	}
	var run2 func()
	func() {
		var qq **Config
		setup := func() { qq = &a2 }
		clear := func() {
			if qq != nil {
				*qq = nil
			}
		}
		run2 = func() { setup(); clear() }
	}()
	run2()
	_ = a2.Name // want "unguarded (use of (pointer|path)|write to map) \"a2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// IIFE local unknown qq -> fallback kills a3 -> NG004.
	var a3 *Config
	_ = json.Unmarshal(b, &a3)
	if a3 == nil {
		return
	}
	var clear3 func()
	func() {
		qq := getConfigPP()
		clear3 = func() {
			if qq != nil {
				*qq = nil
			}
		}
	}()
	clear3()
	_ = a3.Name // want "unguarded (use of (pointer|path)|write to map) \"a3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// IIFE local box aliased by outerBox (localToOuter) + localStarWrites -> clean for &q4, kills &a4.
	var a4, q4 *Config
	_ = json.Unmarshal(b, &a4)
	if a4 == nil {
		return
	}
	var outerBox *ConfigBox
	var clear4 func()
	func() {
		var box ConfigBox
		outerBox = &box
		clear4 = func() {
			if box.PP != nil {
				*box.PP = nil
			}
		}
	}()
	outerBox.PP = &q4
	clear4()
	_ = a4.Name
	outerBox.PP = &a4
	clear4()
	_ = a4.Name // want "unguarded (use of (pointer|path)|write to map) \"a4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// IIFE local retRef resolved against matchWrites.
	var p5 *S
	var run5 func()
	func() {
		var makeC func() func()
		b5 := func() {
			makeC = func() func() {
				return func() { p5 = nil }
			}
		}
		a5 := func() {
			b5()
			fn := makeC()
			fn()
		}
		run5 = func() { a5() }
	}()
	p5 = &S{}
	run5()
	_ = p5.X // want "unguarded use of (pointer|non-stable expression) \"p5\""

	// IIFE local box with prefix write (box.PP = &a6) + box.Clear() -> NG004.
	var a6 *Config
	_ = json.Unmarshal(b, &a6)
	if a6 == nil {
		return
	}
	var run6 func()
	func() {
		box := &ConfigBox{}
		setup := func() {
			if box != nil {
				box.PP = &a6
			}
		}
		run6 = func() {
			setup()
			if box != nil {
				box.Clear()
			}
		}
	}()
	run6()
	_ = a6.Name // want "unguarded (use of (pointer|path)|write to map) \"a6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// expandTaint with aliases, writes feeding resolveStarWrites, and returned closure resolution.
func expandTaintAliasesAndStarWrites(b []byte) {
	// setup writes qq = qqSrc (addrRef) and clear writes *qq = nil inside run.
	var a1 *Config
	_ = json.Unmarshal(b, &a1)
	if a1 == nil {
		return
	}
	qqSrc := &a1
	var qq **Config
	setup1 := func() { qq = qqSrc }
	clear1 := func() {
		if qq != nil {
			*qq = nil
		}
	}
	run1 := func() { setup1(); clear1() }
	run1()
	_ = a1.Name // want "unguarded (use of (pointer|path)|write to map) \"a1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Aliased outer holder in expandTaint: h2 := h1; setup writes h2.Fn; run calls h1.Fn.
	var p2 *S
	h1 := &FnHolder{}
	h2 := h1
	setup2 := func() {
		if h2 != nil {
			h2.Fn = func() { p2 = nil }
		}
	}
	run2 := func() {
		setup2()
		if h1 != nil {
			h1.Fn()
		}
	}
	p2 = &S{}
	run2()
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""

	// Aliased ConfigBox with setup writing b2.PP = &a3 and run calling b1.Clear() -> NG004.
	var a3 *Config
	_ = json.Unmarshal(b, &a3)
	if a3 == nil {
		return
	}
	b1 := &ConfigBox{}
	b2 := b1
	setup3 := func() {
		if b2 != nil {
			b2.PP = &a3
		}
	}
	run3 := func() {
		setup3()
		if b1 != nil {
			b1.Clear()
		}
	}
	run3()
	_ = a3.Name // want "unguarded (use of (pointer|path)|write to map) \"a3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// makeRun calls setup() and returns func() { cleanup() } -> resolves returns against writes.
	var p4 *S
	var cleanup4 func()
	setup4 := func() { cleanup4 = func() { p4 = nil } }
	makeRun4 := func() func() {
		setup4()
		return func() { cleanup4() }
	}
	p4 = &S{}
	fn4 := makeRun4()
	fn4()
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""
}

// recordLitAliases forms: positional struct, slice/map composite lits, type switch, nested closure localWrites, unsafe.Pointer.
func recordLitAliasesAndUnsafeFallback(b []byte, n int) {
	// Positional struct composite literal: &App{outerSrv}.
	var p1 *S
	outer1 := &FnHolder{}
	install1 := func() {
		w := &App{outer1}
		w.Srv.Fn = func() { p1 = nil }
	}
	install1()
	p1 = &S{}
	outer1.Fn()
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""

	// Slice composite literal: []*FnHolder{outer2}.
	var p2 *S
	outer2 := &FnHolder{}
	install2 := func() {
		xs := []*FnHolder{outer2}
		xs[0].Fn = func() { p2 = nil }
	}
	install2()
	p2 = &S{}
	outer2.Fn()
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""

	// Map composite literal: map[int]*FnHolder{0: outer3}.
	var p3 *S
	outer3 := &FnHolder{}
	install3 := func() {
		m := map[int]*FnHolder{0: outer3}
		m[0].Fn = func() { p3 = nil }
	}
	install3()
	p3 = &S{}
	outer3.Fn()
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""

	// Type switch + type conversion alias inside closure.
	var p4 *S
	outer4 := &FnHolder{}
	install4 := func() {
		var x any = (*FnHolder)(outer4)
		switch v := x.(type) {
		case *FnHolder:
			if v != nil {
				v.Fn = func() { p4 = nil }
			}
		}
	}
	install4()
	p4 = &S{}
	outer4.Fn()
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""

	// Nested closure writing through enclosing closure's alias to captured outer root.
	var p5 *S
	outer5 := &FnHolder{}
	var install5 func()
	makeInstall5 := func() {
		alias := outer5
		install5 = func() {
			if alias != nil {
				alias.Fn = func() { p5 = nil }
			}
		}
	}
	makeInstall5()
	install5()
	p5 = &S{}
	outer5.Fn()
	_ = p5.X // want "unguarded use of (pointer|non-stable expression) \"p5\""

	// Direct unsafe.Pointer conversion in closure star write -> fallback kills a6 -> NG004.
	var a6 *Config
	_ = json.Unmarshal(b, &a6)
	if a6 == nil {
		return
	}
	var addr uintptr
	clearUnsafe := func() {
		*(*(*Config))(unsafe.Pointer(addr)) = nil //nolint:nilguard
	}
	clearUnsafe()
	_ = a6.Name // want "unguarded (use of (pointer|path)|write to map) \"a6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Loop with unknown *unk = nil falls back via forEachStarWriteTarget -> NG004.
	var a7 *Config
	_ = json.Unmarshal(b, &a7)
	if a7 == nil {
		return
	}
	unk := getConfigPP()
	if unk == nil {
		return
	}
	for i := 0; i < n; i++ {
		*unk = nil
	}
	_ = a7.Name // want "unguarded (use of (pointer|path)|write to map) \"a7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}
`,
	}
	runFlowPackageBothModes(t, files, "closureparityedge")
}

func TestForeignOpaqueReceiverAndBuilderClosureTaint(t *testing.T) {
	files := map[string]string{
		"extserver/extserver.go": `package extserver

type RemoteServer struct {
	onReset func()
}

func NewRemoteServer(fn func()) *RemoteServer {
	return &RemoteServer{onReset: fn}
}

func (s *RemoteServer) Reset() {
	if s != nil && s.onReset != nil {
		s.onReset()
	}
}
`,
		"extbuilder/extbuilder.go": `package extbuilder

import "extserver"

type Builder struct {
	onReset func()
}

type Server struct {
	onReset func()
}

type Config struct {
	Host string
}

func (c *Config) Validate() {}

type Resetter interface {
	Reset()
}

func NewBuilder() *Builder { return &Builder{} }

func (b *Builder) OnReset(fn func()) *Builder {
	if b != nil {
		b.onReset = fn
	}
	return b
}

func (b *Builder) WithTimeout(_ int) *Builder { return b }

func (b *Builder) Build() *Server {
	if b == nil {
		return &Server{}
	}
	return &Server{onReset: b.onReset}
}

func (b *Builder) BuildRemote() *extserver.RemoteServer {
	if b == nil {
		return extserver.NewRemoteServer(nil)
	}
	return extserver.NewRemoteServer(b.onReset)
}

func (b *Builder) BuildErr() (*Server, error) {
	return b.Build(), nil
}

func (b *Builder) BuildIface() Resetter {
	return b.Build()
}

func (b *Builder) Count() int      { return 0 }
func (b *Builder) Err() error      { return nil }
func (b *Builder) Config() *Config { return &Config{} }

func (s *Server) Reset() {
	if s != nil && s.onReset != nil {
		s.onReset()
	}
}
`,
		"foreignclosure/foreignclosure.go": `package foreignclosure

import (
	"extbuilder"
	"net/http"
	"net/http/httptest"
	"testing"
)

type S struct{ X int }

type LocalBuilder struct {
	onReset func()
}

type LocalServer struct {
	onReset func()
}

type LocalConfig struct {
	Host string
}

func (c *LocalConfig) Validate() {}

func NewLocalBuilder() *LocalBuilder { return &LocalBuilder{} }

func (b *LocalBuilder) OnReset(fn func()) *LocalBuilder {
	if b != nil {
		b.onReset = fn
	}
	return b
}

func (b *LocalBuilder) WithTimeout(_ int) *LocalBuilder { return b }

func (b *LocalBuilder) Build() *LocalServer {
	if b == nil {
		return &LocalServer{}
	}
	return &LocalServer{onReset: b.onReset}
}

func (b *LocalBuilder) Count() int           { return 0 }
func (b *LocalBuilder) Err() error           { return nil }
func (b *LocalBuilder) Config() *LocalConfig { return &LocalConfig{} }

func (s *LocalServer) Reset() {
	if s != nil && s.onReset != nil {
		s.onReset()
	}
}

// --- 1(a): foreign-package opaque receiver (*http.ServeMux) ---

func httpServeMuxHandleFuncKillsNG001(w http.ResponseWriter, r *http.Request) {
	var p *S
	mux := http.NewServeMux()
	if mux == nil {
		return
	}
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) { p = nil })
	p = &S{}
	mux.ServeHTTP(w, r)
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

func httpServeMuxHandleFuncKillsNG004(p *S, w http.ResponseWriter, r *http.Request) {
	if p == nil {
		return
	}
	mux := http.NewServeMux()
	if mux == nil {
		return
	}
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) { p = nil })
	p = &S{}
	mux.ServeHTTP(w, r)
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func httpServeMuxHandleAndInterfaceAliasKills(p *S, w http.ResponseWriter, r *http.Request) {
	if p == nil {
		return
	}
	mux := &http.ServeMux{}
	var h http.Handler = mux
	mux.Handle("/", http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { p = nil }))
	p = &S{}
	h.ServeHTTP(w, r)
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func httptestClientKillsOnSubsequentGet(p *S) {
	if p == nil {
		return
	}
	srv := httptest.NewServer(http.HandlerFunc(func(_ http.ResponseWriter, _ *http.Request) {
		p = nil
	}))
	if srv == nil {
		return
	}
	c := srv.Client()
	if c == nil {
		return
	}
	p = &S{}
	_, _ = c.Get(srv.URL)
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- 1(b): same-package Builder -> Server ---

func samePkgBuilderToServerChainedAndNamed(p1, p2, p3 *S) {
	if p1 == nil || p2 == nil || p3 == nil {
		return
	}
	b := &LocalBuilder{}
	srv1 := b.OnReset(func() { p1 = nil }).Build()
	if srv1 == nil {
		return
	}
	p1 = &S{}
	srv1.Reset()
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Chained call without intermediate Builder variable.
	srv2 := NewLocalBuilder().OnReset(func() { p2 = nil }).WithTimeout(5).Build()
	if srv2 == nil {
		return
	}
	p2 = &S{}
	srv2.Reset()
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Separate statements: taint builder, then build server.
	b3 := &LocalBuilder{}
	b3.OnReset(func() { p3 = nil })
	srv3 := b3.Build()
	if srv3 == nil {
		return
	}
	p3 = &S{}
	srv3.Reset()
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func samePkgBuilderToServerNG001() {
	var p *S
	b := &LocalBuilder{}
	srv := b.OnReset(func() { p = nil }).Build()
	if srv == nil {
		return
	}
	p = &S{}
	srv.Reset()
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}

// --- 1(b): cross-package Builder -> Server ---

func crossPkgBuilderToServerVariants(p1, p2, p3, p4, p5, p6 *S) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil {
		return
	}
	b1 := extbuilder.NewBuilder()
	if b1 == nil {
		return
	}
	srv1 := b1.OnReset(func() { p1 = nil }).Build()
	if srv1 == nil {
		return
	}
	p1 = &S{}
	srv1.Reset()
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Chained cross-package call without intermediate Builder variable.
	srv2 := extbuilder.NewBuilder().OnReset(func() { p2 = nil }).WithTimeout(5).Build()
	if srv2 == nil {
		return
	}
	p2 = &S{}
	srv2.Reset()
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Separate statements on foreign-package builder.
	b3 := extbuilder.NewBuilder()
	if b3 == nil {
		return
	}
	b3.OnReset(func() { p3 = nil })
	srv3 := b3.Build()
	if srv3 == nil {
		return
	}
	p3 = &S{}
	srv3.Reset()
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Multi-return (*Server, error) and interface Resetter return.
	srv4, err4 := extbuilder.NewBuilder().OnReset(func() { p4 = nil }).BuildErr()
	if err4 != nil {
		return
	}
	p4 = &S{}
	srv4.Reset()
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	r5 := extbuilder.NewBuilder().OnReset(func() { p5 = nil }).BuildIface()
	p5 = &S{}
	r5.Reset()
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Distinct foreign packages: extbuilder.Builder -> extserver.RemoteServer.
	srv6 := extbuilder.NewBuilder().OnReset(func() { p6 = nil }).BuildRemote()
	if srv6 == nil {
		return
	}
	p6 = &S{}
	srv6.Reset()
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- Negative controls: non-holding return types & testing harness exemptions ---

func nonHoldingReturnsAndTestingExemptionsSafe(t *testing.T, p *S) {
	if p == nil {
		return
	}
	b := extbuilder.NewBuilder()
	if b == nil {
		return
	}
	n := b.OnReset(func() { p = nil }).Count()
	err := b.OnReset(func() { p = nil }).Err()
	cfg := b.OnReset(func() { p = nil }).Config()
	if cfg == nil {
		return
	}
	p = &S{}
	_ = n
	_ = err
	cfg.Validate()
	_ = p.X

	lb := &LocalBuilder{}
	ln := lb.OnReset(func() { p = nil }).Count()
	lerr := lb.OnReset(func() { p = nil }).Err()
	lcfg := lb.OnReset(func() { p = nil }).Config()
	if lcfg == nil {
		return
	}
	p = &S{}
	_ = ln
	_ = lerr
	lcfg.Validate()
	_ = p.X

	t.Cleanup(func() { p = nil })
	p = &S{}
	t.Log("ok")
	_ = p.X
}
`,
	}
	runFlowPackage(t, files, "foreignclosure", Config{Strict: false})
	// In -strict mode, non-stable builder method call returns also emit NG001 (F2-14d).
	strictSrc := files["foreignclosure/foreignclosure.go"]
	for _, repl := range [][2]string{
		{
			`srv1 := b.OnReset(func() { p1 = nil }).Build()`,
			`srv1 := b.OnReset(func() { p1 = nil }).Build() // want "unguarded use of (pointer|non-stable expression) \"b\\.OnReset\\(func\\(\\) \\{ p1 = nil \\}\\)\""`,
		},
		{
			`srv2 := NewLocalBuilder().OnReset(func() { p2 = nil }).WithTimeout(5).Build()`,
			`srv2 := NewLocalBuilder().OnReset(func() { p2 = nil }).WithTimeout(5).Build() // want "unguarded use of (pointer|non-stable expression) \"NewLocalBuilder\\(\\)\"" "unguarded use of (pointer|non-stable expression) \"NewLocalBuilder\\(\\)\\.OnReset\\(func\\(\\) \\{ p2 = nil \\}\\)\"" "unguarded use of (pointer|non-stable expression) \"NewLocalBuilder\\(\\)\\.OnReset\\(func\\(\\) \\{ p2 = nil \\}\\)\\.WithTimeout\\(5\\)\""`,
		},
		{
			`srv := b.OnReset(func() { p = nil }).Build()`,
			`srv := b.OnReset(func() { p = nil }).Build() // want "unguarded use of (pointer|non-stable expression) \"b\\.OnReset\\(func\\(\\) \\{ p = nil \\}\\)\""`,
		},
		{
			`srv1 := b1.OnReset(func() { p1 = nil }).Build()`,
			`srv1 := b1.OnReset(func() { p1 = nil }).Build() // want "unguarded use of (pointer|non-stable expression) \"b1\\.OnReset\\(func\\(\\) \\{ p1 = nil \\}\\)\""`,
		},
		{
			`srv2 := extbuilder.NewBuilder().OnReset(func() { p2 = nil }).WithTimeout(5).Build()`,
			`srv2 := extbuilder.NewBuilder().OnReset(func() { p2 = nil }).WithTimeout(5).Build() // want "unguarded use of (pointer|non-stable expression) \"extbuilder\\.NewBuilder\\(\\)\"" "unguarded use of (pointer|non-stable expression) \"extbuilder\\.NewBuilder\\(\\)\\.OnReset\\(func\\(\\) \\{ p2 = nil \\}\\)\"" "unguarded use of (pointer|non-stable expression) \"extbuilder\\.NewBuilder\\(\\)\\.OnReset\\(func\\(\\) \\{ p2 = nil \\}\\)\\.WithTimeout\\(5\\)\""`,
		},
		{
			`srv4, err4 := extbuilder.NewBuilder().OnReset(func() { p4 = nil }).BuildErr()`,
			`srv4, err4 := extbuilder.NewBuilder().OnReset(func() { p4 = nil }).BuildErr() // want "unguarded use of (pointer|non-stable expression) \"extbuilder\\.NewBuilder\\(\\)\"" "unguarded use of (pointer|non-stable expression) \"extbuilder\\.NewBuilder\\(\\)\\.OnReset\\(func\\(\\) \\{ p4 = nil \\}\\)\""`,
		},
		{
			`r5 := extbuilder.NewBuilder().OnReset(func() { p5 = nil }).BuildIface()`,
			`r5 := extbuilder.NewBuilder().OnReset(func() { p5 = nil }).BuildIface() // want "unguarded use of (pointer|non-stable expression) \"extbuilder\\.NewBuilder\\(\\)\"" "unguarded use of (pointer|non-stable expression) \"extbuilder\\.NewBuilder\\(\\)\\.OnReset\\(func\\(\\) \\{ p5 = nil \\}\\)\""`,
		},
		{
			`srv6 := extbuilder.NewBuilder().OnReset(func() { p6 = nil }).BuildRemote()`,
			`srv6 := extbuilder.NewBuilder().OnReset(func() { p6 = nil }).BuildRemote() // want "unguarded use of (pointer|non-stable expression) \"extbuilder\\.NewBuilder\\(\\)\"" "unguarded use of (pointer|non-stable expression) \"extbuilder\\.NewBuilder\\(\\)\\.OnReset\\(func\\(\\) \\{ p6 = nil \\}\\)\""`,
		},
		{
			`n := b.OnReset(func() { p = nil }).Count()`,
			`n := b.OnReset(func() { p = nil }).Count() // want "unguarded use of (pointer|non-stable expression) \"b\\.OnReset\\(func\\(\\) \\{ p = nil \\}\\)\""`,
		},
		{
			`err := b.OnReset(func() { p = nil }).Err()`,
			`err := b.OnReset(func() { p = nil }).Err() // want "unguarded use of (pointer|non-stable expression) \"b\\.OnReset\\(func\\(\\) \\{ p = nil \\}\\)\""`,
		},
		{
			`cfg := b.OnReset(func() { p = nil }).Config()`,
			`cfg := b.OnReset(func() { p = nil }).Config() // want "unguarded use of (pointer|non-stable expression) \"b\\.OnReset\\(func\\(\\) \\{ p = nil \\}\\)\""`,
		},
		{
			`ln := lb.OnReset(func() { p = nil }).Count()`,
			`ln := lb.OnReset(func() { p = nil }).Count() // want "unguarded use of (pointer|non-stable expression) \"lb\\.OnReset\\(func\\(\\) \\{ p = nil \\}\\)\""`,
		},
		{
			`lerr := lb.OnReset(func() { p = nil }).Err()`,
			`lerr := lb.OnReset(func() { p = nil }).Err() // want "unguarded use of (pointer|non-stable expression) \"lb\\.OnReset\\(func\\(\\) \\{ p = nil \\}\\)\""`,
		},
		{
			`lcfg := lb.OnReset(func() { p = nil }).Config()`,
			`lcfg := lb.OnReset(func() { p = nil }).Config() // want "unguarded use of (pointer|non-stable expression) \"lb\\.OnReset\\(func\\(\\) \\{ p = nil \\}\\)\""`,
		},
	} {
		strictSrc = strings.Replace(strictSrc, repl[0], repl[1], 1)
	}
	strictFiles := make(map[string]string, len(files))
	for k, v := range files {
		strictFiles[k] = v
	}
	strictFiles["foreignclosure/foreignclosure.go"] = strictSrc
	runFlowPackage(t, strictFiles, "foreignclosure", Config{Strict: true})
}

func TestImplicitPtrRecvCompanionMutationInClosures(t *testing.T) {
	files := map[string]string{
		"implicitclos/implicitclos.go": `package implicitclos

import "go/scanner"

type S struct{ X int }

type Flag bool

func (f *Flag) Set() {
	if f != nil {
		*f = true
	}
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

func parse() (*S, ErrList)                  { return &S{}, nil }
func parseScanner() (*S, scanner.ErrorList) { return &S{}, nil }

func flagPtrRecvStoredClosureAndMethodValInClosure(p1, p2, p3, p4 *S) {
	// Stored closure invoking ok.Set().
	var ok1 Flag = p1 != nil
	f1 := func() { ok1.Set() }
	f1()
	if ok1 {
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Stored closure capturing and invoking method value ok.Set.
	var ok2 Flag = p2 != nil
	f2 := func() {
		fn := ok2.Set
		fn()
	}
	f2()
	if ok2 {
		_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Closure returning method value ok.Set; only kills when returned fn runs.
	var ok3 Flag = p3 != nil
	makeSet := func() func() { return ok3.Set }
	fn3 := makeSet()
	if ok3 {
		_ = p3.X
	}
	fn3()
	if ok3 {
		_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Closure only capturing method value without invoking or returning must not kill ok.
	var ok4 Flag = p4 != nil
	noop := func() {
		fn := ok4.Set
		_ = fn
	}
	noop()
	if ok4 {
		_ = p4.X
	}
}

func errListAndScannerPtrRecvInClosures() {
	res1, errs1 := parse()
	f1 := func() { errs1.Reset() }
	f1()
	if errs1 == nil {
		_ = res1.X // want "unguarded use of (pointer|non-stable expression) \"res1\""
	}

	res2, errs2 := parse()
	f2 := func() {
		fn := errs2.Reset
		fn()
	}
	f2()
	if errs2 == nil {
		_ = res2.X // want "unguarded use of (pointer|non-stable expression) \"res2\""
	}

	res3, errs3 := parse()
	makeReset := func() func() { return errs3.Reset }
	fn3 := makeReset()
	if errs3 == nil {
		_ = res3.X
	}
	fn3()
	if errs3 == nil {
		_ = res3.X // want "unguarded use of (pointer|non-stable expression) \"res3\""
	}

	res4, errs4 := parseScanner()
	f4 := func() { errs4.Reset() }
	f4()
	if errs4 == nil {
		_ = res4.X // want "unguarded use of (pointer|non-stable expression) \"res4\""
	}

	res5, errs5 := parseScanner()
	f5 := func() {
		fn := errs5.Reset
		fn()
	}
	f5()
	if errs5 == nil {
		_ = res5.X // want "unguarded use of (pointer|non-stable expression) \"res5\""
	}
}

func valueRecvInClosuresNegativeControl(p *S) {
	var ok Flag = p != nil
	f := func() { _ = ok.Read() }
	f()
	if ok {
		_ = p.X
	}

	res, errs := parse()
	f2 := func() { _ = errs.Len() }
	f2()
	if errs == nil {
		_ = res.X
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "implicitclos")
}

func TestEnclosingHolderRefsAndRetRefsOnlyPropagate(t *testing.T) {
	files := map[string]string{
		"encrefonly/encrefonly.go": `package encrefonly

type S struct {
	X int
}

type FnHolder struct {
	Fn func()
}

func outerHolderRefsOnly(p *S, hook func()) {
	var h FnHolder
	h.Fn = func() { hook() }
	defer func() {
		if p == nil {
			return
		}
		hook = func() { p = nil }
		h.Fn()
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}()
}

func outerHolderRetRefsOnly(p *S, makeHook func() func()) {
	var h FnHolder
	h.Fn = func() func() { return makeHook() }()
	defer func() {
		if p == nil {
			return
		}
		makeHook = func() func() {
			return func() { p = nil }
		}
		h.Fn()
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}()
}

func outerHolderRefsOnlySafeControl(p *S, hook func()) {
	var h FnHolder
	h.Fn = func() { hook() }
	defer func() {
		if p == nil {
			return
		}
		hook = func() {}
		h.Fn()
		_ = p.X
	}()
}
`,
	}
	runFlowPackageBothModes(t, files, "encrefonly")
}
