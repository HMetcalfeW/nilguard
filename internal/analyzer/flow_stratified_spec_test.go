package analyzer

import (
	"go/token"
	"go/types"
	"reflect"
	"testing"
)

func TestStratifiedSpecReviewFindings(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require

type TestingT interface{}

func NotNil(t TestingT, object any, msgAndArgs ...any) {}
func Nil(t TestingT, object any, msgAndArgs ...any)    {}
func NoError(t TestingT, err error, msgAndArgs ...any) {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert

type TestingT interface{}

func NotNil(t TestingT, object any, msgAndArgs ...any) bool { return true }
func Nil(t TestingT, object any, msgAndArgs ...any) bool    { return true }
`,
		"specfindings/specfindings.go": `package specfindings

import (
	"errors"
	"log"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X int
	Y int
}

func (s *S) Close() {}

type MyErr struct {
	Msg string
}

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func open() (*S, error) { return nil, nil }
func lookup() *S        { return nil }
func cond() bool        { return false }

// Finding #1 & #5: applyPtrEq knownNil precedence, both operand orders, no reverse
// non-nil transfer, hardProvenNonNil contradiction pruning, and priorNilCheck (NG004).
func ptrEqKnownNilPrecedenceAndBothOrders(p, p2, q, other *S) {
	// res == z: knownNil wins over policyTrusted; res gets NG004, z gets NG001 (no reverse transfer).
	res1, err1 := open()
	if err1 != nil {
		return
	}
	var z1 *S
	if res1 == z1 {
		_ = res1.X // want "pointer \"res1\" has a nil check that may not cover this use"
		_ = z1.X   // want "pointer \"z1\" is used in this function but never nil-checked"
	}

	// Reversed operand order z == res: identical semantics.
	res2, err2 := open()
	if err2 != nil {
		return
	}
	var z2 *S
	if z2 == res2 {
		_ = res2.X // want "pointer \"res2\" has a nil check that may not cover this use"
		_ = z2.X   // want "pointer \"z2\" is used in this function but never nil-checked"
	}

	// Unequal != with early return: false edge is equal edge (whenEq).
	res3, err3 := open()
	if err3 != nil {
		return
	}
	var z3 *S
	if res3 != z3 {
		return
	}
	_ = res3.X // want "pointer \"res3\" has a nil check that may not cover this use"
	_ = z3.X   // want "pointer \"z3\" is used in this function but never nil-checked"

	// Reversed != with early return.
	res4, err4 := open()
	if err4 != nil {
		return
	}
	var z4 *S
	if z4 != res4 {
		return
	}
	_ = res4.X // want "pointer \"res4\" has a nil check that may not cover this use"
	_ = z4.X   // want "pointer \"z4\" is used in this function but never nil-checked"

	// hardProvenNonNil == knownNil is infeasible (pruned in both operand orders).
	hard := &S{}
	var z5 *S
	if hard == z5 {
		_ = other.X
	}
	if z5 == hard {
		_ = other.X
	}
	if hard != z5 {
		_ = hard.X
	} else {
		_ = other.X
	}
	if z5 != hard {
		_ = hard.X
	} else {
		_ = other.X
	}

	// Both operands knownNil: != is pruned; == records priorNilCheck on both (NG004).
	var a, b *S
	if a != b {
		_ = other.X
	}
	if a == b {
		_ = a.X // want "pointer \"a\" has a nil check that may not cover this use"
		_ = b.X // want "pointer \"b\" has a nil check that may not cover this use"
	}

	// Equal-edge non-nil transfer preserves policyTrusted without upgrading to hardProvenNonNil.
	res5, err5 := open()
	if err5 != nil {
		return
	}
	if p == res5 {
		if p == nil {
			_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
		}
	}

	// postReportNonNil must NOT transfer across == to an unproven pointer.
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
	if p2 == q {
		_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
	}
}

func ptrEqPriorNilCheckVariants(p1, p2, p3, p4, p5, p6, q1, q2 *S) {
	// F1-01 / F1-24: if q == nil && p == q -> NG004 (both operand orders).
	if q1 == nil && p1 == q1 {
		_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"
	}
	if q2 == nil && q2 == p2 {
		_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"
	}

	// switch p { case z: } with knownNil z -> NG004.
	var z *S
	switch p3 {
	case z:
		_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"
	}

	// Bool-stored equality against knownNil -> NG004.
	eq := p4 == z
	if eq {
		_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"
	}

	// Unequal against knownNil proves non-nil cleanly.
	if p5 != z {
		_ = p5.X
	}

	// Early return on p != z leaves equal edge -> NG004.
	if p6 != z {
		return
	}
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"
}

// Finding #2: Stratified Phase 1a -> Phase 1b solver (F1-17 loops, http.Client.Do, knloop).
func f117StratifiedLoopClean(xs []int) error {
	res, err := open()
	if err != nil {
		return err
	}
	var q *S
	for range xs {
		if res == q {
			continue
		}
		q = lookup()
	}
	_ = res.X
	return nil
}

func f117StratifiedLoopReversedClean(xs, ys []int) error {
	res, err := open()
	if err != nil {
		return err
	}
	var q *S
	for range xs {
		for range ys {
			if q == res {
				continue
			}
			q = lookup()
		}
	}
	_ = res.X
	return nil
}

func f117LoopShrinkageNG001(n *S, xs []int) {
	q := &S{}
	for range xs {
		if cond() {
			if n != q {
				continue
			}
		}
		q = lookup()
	}
	_ = n.X // want "pointer \"n\" is used in this function but never nil-checked"
}

func f117LoopControlsAndHTTPClientDo(xs []int) {
	// Idiomatic http.Client.Do diamond join stays clean.
	res, err := open()
	if res != nil {
		defer res.Close()
	}
	if err != nil {
		return
	}
	_ = res.X

	// Multi-block else inside if res != nil stays clean.
	res2, err2 := open()
	if res2 != nil {
		defer res2.Close()
	} else {
		if cond() {
			log.Print("a")
		} else {
			log.Print("b")
		}
	}
	if err2 != nil {
		return
	}
	_ = res2.X

	// Positive control: q stays knownNil across all loop iterations -> NG004.
	res3, err3 := open()
	if err3 != nil {
		return
	}
	var z *S
	for range xs {
		if res3 == z {
			_ = res3.X // want "pointer \"res3\" has a nil check that may not cover this use"
		}
	}

	// Positive control: loop-entry knownNil blocks stale errLink inside loop -> NG004.
	res4, err4 := open()
	if res4 == nil {
		for cond() {
			if err4 == nil && res4.X > 0 { // want "pointer \"res4\" has a nil check that may not cover this use"
				return
			}
			res4, err4 = open()
		}
	}
}

// Finding #3: applyNilCompare contradiction pruning & postReportNonNil non-pruning.
func nilComparePruningAndPostReportSeparation(t *testing.T, p1, p2, p3, p4, p5, p6, other1, other2, other3 *S) {
	// Contradictory p == nil after dominating guard is pruned (lookup unreachable).
	if p1 == nil {
		return
	}
	if p1 == nil {
		p1 = lookup()
	}
	_ = p1.X

	// Contradictory dead branch under hardProvenNonNil is pruned.
	if p2 == nil {
		return
	}
	if p2 == nil {
		_ = other1.X
	}

	// Contradictory p != nil under knownNil is pruned.
	if p3 == nil {
		if p3 != nil {
			_ = other1.X
		}
	}

	// Unescaped bare local hardProvenNonNil survives calls and still prunes.
	localHard := &S{}
	log.Print("side effect")
	if localHard == nil {
		_ = other1.X
	}

	// Testify hardProvenNonNil / knownNil pruning parity.
	require.NotNil(t, p4)
	if p4 == nil {
		_ = other1.X
	}
	var zero *S
	if assert.NotNil(t, zero) {
		_ = other1.X
	}
	if assert.Nil(t, localHard) {
		_ = other1.X
	}

	// postReportNonNil MUST NOT prune subsequent p == nil branches!
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"
	if p5 == nil {
		_ = other1.Y // want "pointer \"other1\" is used in this function but never nil-checked"
	}

	// postReportNonNil MUST NOT prune p = lookup() inside if p == nil!
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"
	if p6 == nil {
		p6 = lookup()
	}
	_ = p6.Y // want "pointer \"p6\" has a nil check that may not cover this use"

	// Joining postReportNonNil with hardProvenNonNil keeps post-report deduplication
	// without promoting to hardProvenNonNil (so subsequent if == nil is still reachable).
	if p1 != nil {
		// p1 is hardProvenNonNil; reassigning p5 = p1 on one branch preserves dedup on p5.
		if cond() {
			p5 = p1
		}
		_ = p5.Y
	}

	// policyTrusted MUST NOT prune res == nil (even after an earlier covered deref).
	res1, err1 := open()
	if err1 != nil {
		return
	}
	if res1 == nil {
		_ = other2.Y // want "pointer \"other2\" is used in this function but never nil-checked"
	}

	res2, err2 := open()
	if err2 != nil {
		return
	}
	_ = res2.X
	if res2 == nil {
		_ = other3.Y // want "pointer \"other3\" is used in this function but never nil-checked"
	}
}

// Finding #4: Direct synchronous IIFE entry/exit state (locked F1-19) vs non-IIFE isolation.
func directIIFEEntryStateAndF119(p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, other *S, xs []int) {
	// F1-19: caller postReportNonNil flows into direct IIFE -> 1 NG001.
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"
	func() {
		_ = p1.Y
	}()

	// F1-19: direct IIFE postReportNonNil flows out to caller -> 1 NG001.
	func() {
		_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
	}()
	_ = p2.Y

	// Guarded capture flows into direct IIFE -> 0 diags.
	if p3 == nil {
		return
	}
	func() {
		_ = p3.Y
	}()

	// Policy-trusted capture flows into direct IIFE -> 0 diags.
	res, err := open()
	if err != nil {
		return
	}
	func() {
		_ = res.X
	}()

	// Outer priorNilCheck flows into direct IIFE -> NG004.
	if p4 == nil {
		log.Print("nil")
	}
	func() {
		_ = p4.Y // want "pointer \"p4\" has a nil check that may not cover this use"
	}()

	// Outer post-use check after IIFE stays per innermost CFG -> NG001 (not NG004).
	func() {
		_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"
	}()
	if p5 == nil {
		return
	}

	// Nested direct IIFEs share postReportNonNil -> 1 NG001.
	_ = p6.X // want "pointer \"p6\" is used in this function but never nil-checked"
	func() {
		func() {
			_ = p6.Y
		}()
	}()

	// Direct IIFE inside loop inherits loop guard -> 0 diags.
	for range xs {
		if p7 == nil {
			continue
		}
		func() {
			_ = p7.X
		}()
	}

	// Direct IIFE inside pruned unreachable branch -> 0 diags.
	if p3 == nil {
		func() {
			_ = other.X
		}()
	}

	// Direct IIFE parameter inherits call-site postReportNonNil -> 1 NG001.
	_ = p8.X // want "pointer \"p8\" is used in this function but never nil-checked"
	func(q *S) {
		_ = q.Y
	}(p8)

	// Direct IIFE with //nolint:nilguard suppresses inner use AND does not propagate postReportNonNil.
	//nolint:nilguard
	func() {
		_ = p9.X
	}()
	_ = p9.Y // want "pointer \"p9\" is used in this function but never nil-checked"

	// Non-IIFE closure nested inside direct IIFE still receives childKills -> NG004.
	func() {
		reset := func() { p10 = nil }
		cb := func() {
			if p10 == nil {
				return
			}
			reset()
			_ = p10.X // want "pointer \"p10\" has a nil check that may not cover this use"
		}
		_ = cb
	}()

	// Non-IIFE isolation (F1-19): go, defer, and stored closures emit 2 NG001s each.
	_ = p11.X // want "pointer \"p11\" is used in this function but never nil-checked"
	go func() {
		_ = p11.Y // want "pointer \"p11\" is used in this function but never nil-checked"
	}()

	_ = p12.X // want "pointer \"p12\" is used in this function but never nil-checked"
	defer func() {
		_ = p12.Y // want "pointer \"p12\" is used in this function but never nil-checked"
	}()

	_ = p13.X // want "pointer \"p13\" is used in this function but never nil-checked"
	fn := func() {
		_ = p13.Y // want "pointer \"p13\" is used in this function but never nil-checked"
	}
	fn()
}

// Finding #6: errors.As(err, &t) demotes hardProvenNonNil -> policyTrusted in
// direct calls, closures, and direct IIFEs.
func errorsAsDemotesHardProvenNonNil(err error, other1, other2 *S) {
	// Direct call: demoted to policyTrusted, so subsequent if t == nil is reachable and revokes -> NG004.
	t1 := &MyErr{}
	errors.As(err, &t1)
	if t1 == nil {
		log.Print("x")
	}
	_ = t1.Msg // want "pointer \"t1\" has a nil check that may not cover this use"

	// Direct call: if t == nil branch is NOT pruned -> other1 reports NG001.
	t2 := &MyErr{}
	errors.As(err, &t2)
	if t2 == nil {
		_ = other1.X // want "pointer \"other1\" is used in this function but never nil-checked"
	}

	// Direct call clean controls: policyTrusted still covers uses without nil re-check, and !errors.As stays clean.
	t3 := &MyErr{}
	errors.As(err, &t3)
	_ = t3.Msg
	t4 := &MyErr{}
	if !errors.As(err, &t4) {
		_ = t4.Msg
	}

	// Closure-summarized call: demoted to policyTrusted -> NG004 after if t == nil.
	t5 := &MyErr{}
	match5 := func() bool { return errors.As(err, &t5) }
	match5()
	if t5 == nil {
		log.Print("x")
	}
	_ = t5.Msg // want "pointer \"t5\" has a nil check that may not cover this use"

	// Closure-summarized call: if t == nil branch is NOT pruned -> other2 reports NG001.
	t6 := &MyErr{}
	match6 := func() bool { return errors.As(err, &t6) }
	match6()
	if t6 == nil {
		_ = other2.X // want "pointer \"other2\" is used in this function but never nil-checked"
	}

	// Closure-summarized clean control: policyTrusted still covers use without nil re-check.
	t7 := &MyErr{}
	match7 := func() bool { return errors.As(err, &t7) }
	match7()
	_ = t7.Msg

	// Direct IIFE call: demotes hardProvenNonNil -> NG004 after if t == nil.
	t8 := &MyErr{}
	func() {
		errors.As(err, &t8)
	}()
	if t8 == nil {
		log.Print("x")
	}
	_ = t8.Msg // want "pointer \"t8\" has a nil check that may not cover this use"
}
`,
	}
	runFlowPackageBothModes(t, files, "specfindings")
}

func TestStratifiedHelpersAndEvalCtxInvariants(t *testing.T) {
	// Verify bitSet.intersects across inline lo words and overflow hi words.
	var a, b bitSet
	if a.intersects(b) {
		t.Fatal("empty bitSets must not intersect")
	}
	a.set(3)
	b.set(4)
	if a.intersects(b) {
		t.Fatal("disjoint lo bitSets must not intersect")
	}
	b.set(3)
	if !a.intersects(b) {
		t.Fatal("overlapping lo bitSets must intersect")
	}
	var c, d bitSet
	c.set(130)
	d.set(66)
	if c.intersects(d) {
		t.Fatal("disjoint hi bitSets must not intersect")
	}
	d.set(130)
	if !c.intersects(d) || !d.intersects(c) {
		t.Fatal("overlapping hi bitSets must intersect symmetrically")
	}

	// Verify hardProjection, clampToPhase1a, demoteOnErrorsAs, isHardProvenNonNil,
	// and hardOnly modes of demoteEscapedProven / demoteEscapedBoolLinkKeys.
	vErr := types.NewVar(token.NoPos, nil, "err", errorType)
	vOk := types.NewVar(token.NoPos, nil, "ok", types.Typ[types.Bool])

	var bottom flowState
	if bottom.hardProjection().reachable {
		t.Fatal("hardProjection of bottom must remain unreachable")
	}

	s := flowState{reachable: true}
	s.setProvenNonNil(0)
	s.setPolicyTrustedNonNil(1)
	s.postReportNonNil.set(2)
	s.knownNil.set(3)
	s.priorNilCheck.set(0)
	s.maskedPriorCheck.set(1)
	s.addErrLink(vErr, 4)
	s.addOkLink(vOk, 4)
	s.addFalseOkLink(vOk, 4)
	s.addProvenOkLink(vOk, 5)
	s.addProvenFalseOkLink(vOk, 6)

	if !s.isHardProvenNonNil(0) || s.isHardProvenNonNil(1) || s.isHardProvenNonNil(2) {
		t.Fatalf("isHardProvenNonNil mismatch: %+v", s)
	}

	hp := s.hardProjection()
	if !hp.reachable || !hp.nonNil.has(0) || hp.nonNil.has(1) || !hp.policyTrusted.isEmpty() ||
		!hp.postReportNonNil.isEmpty() || !hp.knownNil.has(3) || !hp.priorNilCheck.isEmpty() ||
		!hp.maskedPriorCheck.isEmpty() || len(hp.errLinks) != 0 || len(hp.okLinks) != 0 ||
		len(hp.falseOkLinks) != 0 || !hp.provenOkLinks[vOk].has(5) || !hp.provenFalseOkLinks[vOk].has(6) {
		t.Fatalf("unexpected hardProjection: %+v", hp)
	}

	// clampToPhase1a with unreachable frozen1a yields bottom.
	clampedBottom := s.clone()
	clampedBottom.clampToPhase1a(flowState{}, bitSet{})
	if clampedBottom.reachable {
		t.Fatalf("clampToPhase1a(bottom) must yield unreachable: %+v", clampedBottom)
	}

	// clampToPhase1a demotes non-frozen nonNil to policyTrusted, pins knownNil, and applies linkKill.
	frozen := flowState{reachable: true}
	frozen.setProvenNonNil(0)
	frozen.knownNil.set(1)
	var linkKill bitSet
	linkKill.set(4)
	clamped := s.clone()
	clamped.setProvenNonNil(7) // not in frozen -> demoted to policyTrusted
	clamped.clampToPhase1a(frozen, linkKill)
	if !clamped.isHardProvenNonNil(0) || clamped.nonNil.has(1) || !clamped.knownNil.has(1) ||
		!clamped.nonNil.has(7) || !clamped.policyTrusted.has(7) ||
		len(clamped.errLinks) != 0 || len(clamped.okLinks) != 0 || len(clamped.falseOkLinks) != 0 {
		t.Fatalf("unexpected clampToPhase1a result: %+v", clamped)
	}

	// demoteOnErrorsAs clears hardProvenNonNil in hardOnly mode and demotes to policyTrusted in Phase 1b.
	eaHard := flowState{reachable: true}
	eaHard.setProvenNonNil(0)
	eaHard.postReportNonNil.set(0)
	eaHard.addProvenOkLink(vOk, 0)
	eaHard.addProvenFalseOkLink(vOk, 0)
	eaHard.demoteOnErrorsAs(0, true)
	if eaHard.nonNil.has(0) || eaHard.postReportNonNil.has(0) || len(eaHard.provenOkLinks) != 0 || len(eaHard.provenFalseOkLinks) != 0 {
		t.Fatalf("demoteOnErrorsAs(hardOnly=true) failed: %+v", eaHard)
	}
	eaSoft := flowState{reachable: true}
	eaSoft.setProvenNonNil(0)
	eaSoft.postReportNonNil.set(0)
	eaSoft.demoteOnErrorsAs(0, false)
	if !eaSoft.nonNil.has(0) || !eaSoft.policyTrusted.has(0) || eaSoft.postReportNonNil.has(0) {
		t.Fatalf("demoteOnErrorsAs(hardOnly=false) failed: %+v", eaSoft)
	}

	// demoteEscapedBoolLinkKeys in hardOnly mode deletes proven links without adding soft links.
	eb := flowState{reachable: true}
	eb.addProvenOkLink(vOk, 0)
	eb.addProvenFalseOkLink(vOk, 1)
	eb.demoteEscapedBoolLinkKeys(map[types.Object]bool{vOk: true}, true)
	if len(eb.provenOkLinks) != 0 || len(eb.provenFalseOkLinks) != 0 || len(eb.okLinks) != 0 || len(eb.falseOkLinks) != 0 {
		t.Fatalf("demoteEscapedBoolLinkKeys(hardOnly=true) failed: %+v", eb)
	}

	// Verify Finding #7: funcFlow must not contain ambient per-statement/emission scratch fields.
	forbiddenFields := map[string]bool{
		"recordPhaseADiags":      true,
		"phaseASeen":             true,
		"phaseAUses":             true,
		"phase1Killed":           true,
		"phase1Derefed":          true,
		"curBlock":               true,
		"curNodeIdx":             true,
		"trackPanicDerefs":       true,
		"sawUnguardedDeref":      true,
		"recordedMut":            true,
		"onIIFEUnrecoveredPanic": true,
		"suppressPriorNilCheck":  true,
		"emitted":                true,
		"emittedPluginLine":      true,
		"diags":                  true,
	}
	rt := reflect.TypeOf(funcFlow{})
	for i := range rt.NumField() {
		name := rt.Field(i).Name
		if forbiddenFields[name] {
			t.Fatalf("funcFlow must not retain ambient mutable field %q (belongs in evalCtx/diagEmitter)", name)
		}
	}
}
