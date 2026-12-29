package analyzer

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"reflect"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
)

func TestStratifiedFixpointAndCheckSemantics(t *testing.T) {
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
	"unsafe"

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
func lookupMyErr() *MyErr { return nil }
func cond() bool        { return false }
func foo()              {}
func mutatePtr(_ **S)   {}

var pkgG *S
var pkgG2 *S
var pkgG3 *S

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
		_ = res1.X // want "unguarded (use of (pointer|path)|write to map) \"res1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = z1.X   // want "unguarded use of (pointer|non-stable expression) \"z1\""
	}

	// Reversed operand order z == res: identical semantics.
	res2, err2 := open()
	if err2 != nil {
		return
	}
	var z2 *S
	if z2 == res2 {
		_ = res2.X // want "unguarded (use of (pointer|path)|write to map) \"res2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = z2.X   // want "unguarded use of (pointer|non-stable expression) \"z2\""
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
	_ = res3.X // want "unguarded (use of (pointer|path)|write to map) \"res3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = z3.X   // want "unguarded use of (pointer|non-stable expression) \"z3\""

	// Reversed != with early return.
	res4, err4 := open()
	if err4 != nil {
		return
	}
	var z4 *S
	if z4 != res4 {
		return
	}
	_ = res4.X // want "unguarded (use of (pointer|path)|write to map) \"res4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = z4.X   // want "unguarded use of (pointer|non-stable expression) \"z4\""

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
		_ = a.X // want "unguarded (use of (pointer|path)|write to map) \"a\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = b.X // want "unguarded (use of (pointer|path)|write to map) \"b\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Equal-edge non-nil transfer preserves policyTrusted without upgrading to hardProvenNonNil.
	res5, err5 := open()
	if err5 != nil {
		return
	}
	if p == res5 {
		if p == nil {
			_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
		}
	}

	// postReportNonNil must NOT transfer across == to an unproven pointer.
	_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
	if p2 == q {
		_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
	}
}

func ptrEqPriorNilCheckVariants(p1, p2, p3, p4, p5, p6, q1, q2 *S) {
	// F1-01 / F1-24: if q == nil && p == q -> NG004 (both operand orders).
	if q1 == nil && p1 == q1 {
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if q2 == nil && q2 == p2 {
		_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// switch p { case z: } with knownNil z -> NG004.
	var z *S
	switch p3 {
	case z:
		_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Bool-stored equality against knownNil -> NG004.
	eq := p4 == z
	if eq {
		_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Unequal against knownNil proves non-nil cleanly.
	if p5 != z {
		_ = p5.X
	}

	// Early return on p != z leaves equal edge -> NG004.
	if p6 != z {
		return
	}
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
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
	_ = n.X // want "unguarded use of (pointer|non-stable expression) \"n\""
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
			_ = res3.X // want "unguarded (use of (pointer|path)|write to map) \"res3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Positive control: knownNil path without errLink drops errLink at merge -> NG004 (F1-04).
	var res4 *S
	var err4 error
	if cond() {
		res4, err4 = open()
	} else if res4 != nil {
		return
	}
	if err4 != nil {
		return
	}
	_ = res4.X // want "unguarded (use of (pointer|path)|write to map) \"res4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Nested guard with early return matches if cond() && res != nil { return } -> 0.
	res5, err5 := open()
	if cond() {
		if res5 != nil {
			return
		}
	}
	if err5 != nil {
		return
	}
	_ = res5.X

	res6, err6 := open()
	if cond() && res6 != nil {
		return
	}
	if err6 != nil {
		return
	}
	_ = res6.X
}

// Finding #3: applyNilCompare contradiction pruning & postReportNonNil non-pruning.
func nilComparePruningAndPostReportSeparation(t *testing.T, p1, p2, p3, p4, p5, p6, p7, p7b, other1, other2, other3 *S) {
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

	// postReportNonNil MUST NOT prune subsequent p == nil branches AND is cleared on == nil!
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if p5 == nil {
		_ = other1.Y // want "unguarded use of (pointer|non-stable expression) \"other1\""
	}
	_ = p5.Y // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// postReportNonNil MUST NOT prune p = lookup() inside if p == nil!
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if p6 == nil {
		p6 = lookup()
	}
	_ = p6.Y // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Per [R-EMIT], postReportNonNil joins by strict must-intersection (inA ∩ inB):
	// merging postReportNonNil with hardProvenNonNil drops postReportNonNil (p7.Y reports),
	// while merging two branches that both hold postReportNonNil keeps deduplication (p7b.X is 0).
	_ = p7.X // want "unguarded use of (pointer|non-stable expression) \"p7\""
	if cond() {
		p7 = &S{}
	}
	_ = p7.Y // want "unguarded use of (pointer|non-stable expression) \"p7\""

	if cond() {
		_ = p7b.X // want "unguarded use of (pointer|non-stable expression) \"p7b\""
	} else {
		_ = p7b.Y // want "unguarded use of (pointer|non-stable expression) \"p7b\""
	}
	_ = p7b.X

	// policyTrusted MUST NOT prune res == nil (even after an earlier covered deref).
	res1, err1 := open()
	if err1 != nil {
		return
	}
	if res1 == nil {
		_ = other2.Y // want "unguarded use of (pointer|non-stable expression) \"other2\""
	}

	res2, err2 := open()
	if err2 != nil {
		return
	}
	_ = res2.X
	if res2 == nil {
		_ = other3.Y // want "unguarded use of (pointer|non-stable expression) \"other3\""
	}
}

// Finding #4: Direct synchronous IIFE entry/exit state (locked F1-19) vs non-IIFE isolation.
func directIIFEEntryStateAndF119(p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, other *S, xs []int) {
	// F1-19: caller postReportNonNil flows into direct IIFE -> 1 NG001.
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""
	func() {
		_ = p1.Y
	}()

	// F1-19: direct IIFE postReportNonNil flows out to caller -> 1 NG001.
	func() {
		_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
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
		_ = p4.Y // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}()

	// Outer post-use check after IIFE stays per innermost CFG -> NG001 (not NG004).
	func() {
		_ = p5.X // want "unguarded use of (pointer|non-stable expression) \"p5\""
	}()
	if p5 == nil {
		return
	}

	// Nested direct IIFEs share postReportNonNil -> 1 NG001.
	_ = p6.X // want "unguarded use of (pointer|non-stable expression) \"p6\""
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
	_ = p8.X // want "unguarded use of (pointer|non-stable expression) \"p8\""
	func(q *S) {
		_ = q.Y
	}(p8)

	// Direct IIFE with //nolint:nilguard suppresses inner use AND does not propagate postReportNonNil.
	//nolint:nilguard
	func() {
		_ = p9.X
	}()
	_ = p9.Y // want "unguarded use of (pointer|non-stable expression) \"p9\""

	// Non-IIFE closure nested inside direct IIFE still receives childKills -> NG004.
	func() {
		reset := func() { p10 = nil }
		cb := func() {
			if p10 == nil {
				return
			}
			reset()
			_ = p10.X // want "unguarded (use of (pointer|path)|write to map) \"p10\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		_ = cb
	}()

	// Non-IIFE isolation (F1-19): go, defer, and stored closures emit 2 NG001s each.
	_ = p11.X // want "unguarded use of (pointer|non-stable expression) \"p11\""
	go func() {
		_ = p11.Y // want "unguarded use of (pointer|non-stable expression) \"p11\""
	}()

	_ = p12.X // want "unguarded use of (pointer|non-stable expression) \"p12\""
	defer func() {
		_ = p12.Y // want "unguarded use of (pointer|non-stable expression) \"p12\""
	}()

	_ = p13.X // want "unguarded use of (pointer|non-stable expression) \"p13\""
	fn := func() {
		_ = p13.Y // want "unguarded use of (pointer|non-stable expression) \"p13\""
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
	_ = t1.Msg // want "unguarded (use of (pointer|path)|write to map) \"t1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Direct call: if t == nil branch is NOT pruned -> other1 reports NG001.
	t2 := &MyErr{}
	errors.As(err, &t2)
	if t2 == nil {
		_ = other1.X // want "unguarded use of (pointer|non-stable expression) \"other1\""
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
	_ = t5.Msg // want "unguarded (use of (pointer|path)|write to map) \"t5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Closure-summarized call: if t == nil branch is NOT pruned -> other2 reports NG001.
	t6 := &MyErr{}
	match6 := func() bool { return errors.As(err, &t6) }
	match6()
	if t6 == nil {
		_ = other2.X // want "unguarded use of (pointer|non-stable expression) \"other2\""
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
	_ = t8.Msg // want "unguarded (use of (pointer|path)|write to map) \"t8\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- Follow-up review fixes #1-#7 regression fixtures ---

// Fix #1: revokeAndMarkKnownNil clears postReportNonNil on == nil / known-nil wins / testify / bool links.
func fix1PostReportClearedOnNilEdge(t *testing.T, p1, p2, p3, p4, p5, p6 *S) {
	// Locked F1-19: _ = p.X; if p == nil { _ = p.Y } -> 2 NG004s.
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if p1 == nil {
		_ = p1.Y // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Non-exiting nil check after deref: _ = p.Y must NOT be suppressed -> 2 NG004s.
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if p2 == nil {
		log.Print("nil")
	}
	_ = p2.Y // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// known-nil wins clears postReportNonNil -> 2 NG004s.
	var z *S
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""
	if p3 == z {
		_ = p3.Y // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Both known-nil equality clears postReportNonNil.
	var a, b *S
	_ = a.X // want "unguarded use of (pointer|non-stable expression) \"a\""
	if a == b {
		_ = a.Y // want "unguarded (use of (pointer|path)|write to map) \"a\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Bool-stored nil link clears postReportNonNil -> 2 NG004s.
	missing := p4 == nil
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if missing {
		_ = p4.Y // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Testify assert.Nil clears postReportNonNil -> 2 NG004s.
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	if assert.Nil(t, p5) {
		_ = p5.Y // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Testify require.Nil clears postReportNonNil -> 2 NG004s.
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	require.Nil(t, p6)
	_ = p6.Y // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// Fix #2: applyPointerAssign copies postReportNonNil on q := p (and transparent conversions).
func fix2CopyPostReportNonNil(p1, p2, p3, p4, p5, p6 *S) {
	// Locked F1-19: _ = p.X; q := p; _ = q.Y -> 1 NG001.
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""
	q1 := p1
	_ = q1.Y

	// Contrast: explicit == nil on copied q clears postReportNonNil -> NG001 on p2.X + NG004 on q2.Y.
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
	q2 := p2
	if q2 == nil {
		_ = q2.Y // want "unguarded (use of (pointer|path)|write to map) \"q2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Contrast: reassigning p before copy clears postReportNonNil -> 2 NG001s.
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""
	p3 = lookup()
	q3 := p3
	_ = q3.Y // want "unguarded use of (pointer|non-stable expression) \"q3\""

	// Transparent pointer conversion copies postReportNonNil -> 1 NG001.
	type aliasS *S
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""
	q4 := (*S)(aliasS(p4))
	_ = q4.Y

	// unsafe.Pointer conversion does NOT copy postReportNonNil -> 2 NG001s.
	_ = p5.X // want "unguarded use of (pointer|non-stable expression) \"p5\""
	q5 := (*S)(unsafe.Pointer(p5))
	_ = q5.Y // want "unguarded use of (pointer|non-stable expression) \"q5\""

	// Same-statement mutation of source inhibits postReportNonNil copy -> 2 NG001s.
	_ = p6.X // want "unguarded use of (pointer|non-stable expression) \"p6\""
	_, q6 := func() int { p6 = lookup(); return 0 }(), p6
	_ = q6.Y // want "unguarded use of (pointer|non-stable expression) \"q6\""
}

// Fix #3: demoteEscapedProven preserves postReportNonNil without promoting to policyTrusted.
func fix3DemoteEscapedProvenNoPostReportPromotion(p *S) {
	// NonTargetingOp foo() keeps pkgG in postReportNonNil (NOT policyTrusted),
	// so p == pkgG must NOT transfer non-nil to p!
	_ = pkgG.X // want "unguarded use of (pointer|non-stable expression) \"pkgG\""
	foo()
	if p == pkgG {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}

	// NonTargetingOp foo() still preserves postReportNonNil deduplication on pkgG2 itself.
	_ = pkgG2.X // want "unguarded use of (pointer|non-stable expression) \"pkgG2\""
	foo()
	_ = pkgG2.Y

	// postReportNonNil after foo() must NOT vacuously satisfy errLinks at CFG merge.
	var err error
	if cond() {
		pkgG3, err = open()
	} else {
		_ = pkgG3.X // want "unguarded use of (pointer|non-stable expression) \"pkgG3\""
		foo()
	}
	if err == nil {
		_ = pkgG3.Y // want "unguarded use of (pointer|non-stable expression) \"pkgG3\""
	}
}

// Fix #5: Pre-intern synchronous IIFE captures (sequential & nested direct IIFEs).
func fix5SequentialIIFEGuard(p *S) {
	func() {
		if p == nil {
			panic("x")
		}
	}()
	func() {
		_ = p.X
	}()
}

func fix5SequentialIIFEPostReport(p *S) {
	func() {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}()
	func() {
		_ = p.Y
	}()
}

func fix5SequentialIIFEPriorCheck(p *S) {
	func() {
		if p == nil {
			log.Print("nil")
		}
	}()
	func() {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}()
}

func fix5NestedDirectIIFEGuard(p *S) {
	func() {
		func() {
			if p == nil {
				panic("x")
			}
		}()
	}()
	func() {
		_ = p.X
	}()
}

func fix5SequentialIIFEDeferWrite(p *S) {
	func() {
		defer func() {
			p = &S{}
		}()
	}()
	func() {
		_ = p.X
	}()
}

// Fix #6: errors.As !errors.As / !ok pre-call restoration (direct + bool-stored + invalidation).
func fix6ErrorsAsFalseRestore(err error, tParam1, tParam2, tParam3 *MyErr, other1, other2, other3, other4 *S) {
	// (a) Direct !errors.As with hardProvenNonNil t := &MyErr{}: dead t == nil pruned -> 0.
	t1 := &MyErr{}
	if !errors.As(err, &t1) {
		if t1 == nil {
			log.Print("dead")
			_ = other1.X
		}
		_ = t1.Msg
	}

	// (a) Bool-stored ok := errors.As with hardProvenNonNil t := &MyErr{}: dead t == nil pruned -> 0.
	t2 := &MyErr{}
	ok2 := errors.As(err, &t2)
	if !ok2 {
		if t2 == nil {
			log.Print("dead")
			_ = other2.X
		}
		_ = t2.Msg
	}

	// (b) Direct !errors.As with knownNil var t *MyErr: t != nil pruned (0 on other3),
	// t3.Msg reports NG004 due to the explicit if t3 != nil; without that check, t3b emits NG001.
	var t3 *MyErr
	if !errors.As(err, &t3) {
		if t3 != nil {
			_ = other3.X
		}
		_ = t3.Msg // want "unguarded (use of (pointer|path)|write to map) \"t3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	var t3b *MyErr
	if !errors.As(err, &t3b) {
		_ = t3b.Msg // want "unguarded use of (pointer|non-stable expression) \"t3b\""
	}

	// (b) Bool-stored ok := errors.As with knownNil var t *MyErr: t != nil pruned (0 on other4),
	// t4.Msg reports NG004 due to if t4 != nil; without that check, t4b emits NG001 (no spurious priorNilCheck).
	var t4 *MyErr
	ok4 := errors.As(err, &t4)
	if !ok4 {
		if t4 != nil {
			_ = other4.X
		}
		_ = t4.Msg // want "unguarded (use of (pointer|path)|write to map) \"t4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	var t4b *MyErr
	ok4b := errors.As(err, &t4b)
	if !ok4b {
		_ = t4b.Msg // want "unguarded use of (pointer|non-stable expression) \"t4b\""
	}

	// (c) Mutating t between ok := errors.As and if !ok invalidates restore -> NG001.
	t5 := &MyErr{}
	ok5 := errors.As(err, &t5)
	t5 = lookupMyErr()
	if !ok5 {
		_ = t5.Msg // want "unguarded use of (pointer|non-stable expression) \"t5\""
	}

	// (c) Mutating ok between ok := errors.As and if !ok invalidates restore -> NG004 after t6 == nil.
	t6 := &MyErr{}
	ok6 := errors.As(err, &t6)
	ok6 = cond()
	if !ok6 {
		if t6 == nil {
			log.Print("reachable")
		}
		_ = t6.Msg // want "unguarded (use of (pointer|path)|write to map) \"t6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Negated bool-stored and copied bool preserve restore cleanly.
	t7 := &MyErr{}
	notOk7 := !errors.As(err, &t7)
	if notOk7 {
		if t7 == nil {
			log.Print("dead")
		}
		_ = t7.Msg
	}
	t8 := &MyErr{}
	ok8 := errors.As(err, &t8)
	ok8Copy := ok8
	if !ok8Copy {
		if t8 == nil {
			log.Print("dead")
		}
		_ = t8.Msg
	}

	// Post-report restoration on !errors.As / !ok vs kill when ok is unchecked.
	_ = tParam1.Msg // want "unguarded use of (pointer|non-stable expression) \"tParam1\""
	if !errors.As(err, &tParam1) {
		_ = tParam1.Msg
	}

	_ = tParam2.Msg // want "unguarded use of (pointer|non-stable expression) \"tParam2\""
	okP2 := errors.As(err, &tParam2)
	if !okP2 {
		_ = tParam2.Msg
	}

	_ = tParam3.Msg // want "unguarded use of (pointer|non-stable expression) \"tParam3\""
	okP3 := errors.As(err, &tParam3)
	_ = okP3
	_ = tParam3.Msg // want "unguarded use of (pointer|non-stable expression) \"tParam3\""
}

// Fix #7: Irreducible goto cycle and opaque call in loop are NOT check-masked.
func fix7IrreducibleGotoCycleNotMasked(p, q *S, flag bool) {
	// Multi-entry irreducible goto cycle: neither A nor B dominates the other,
	// so p's check on the cycle edge must NOT be masked -> NG004.
	if flag {
		goto entryB
	}
entryA:
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	p = lookup()
	if p == nil {
		return
	}
entryB:
	if cond() {
		goto entryA
	}

	// Opaque address-taken call inside a natural loop does NOT enter the
	// direct-reassignment check-mask set -> NG004.
	for {
		_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		mutatePtr(&q)
		if q == nil {
			return
		}
	}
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
	vInfT := types.NewVar(token.NoPos, nil, "infT", types.Typ[types.Bool])
	vInfF := types.NewVar(token.NoPos, nil, "infF", types.Typ[types.Bool])
	s.addErrLink(vErr, 4)
	s.addOkLink(vOk, 4)
	s.addFalseOkLink(vOk, 4)
	s.addProvenOkLink(vOk, 5)
	s.addProvenFalseOkLink(vOk, 6)
	var b5, b6, b56 bitSet
	b5.set(5)
	b6.set(6)
	b56.set(5)
	b56.set(6)
	s.setTrueNilLinkSet(vOk, b5)
	s.setFalseNilLinkSet(vOk, b6)
	s.setTrueNilCheckLinkSet(vOk, b56)
	s.setFalseNilCheckLinkSet(vOk, b56)
	s.setInfeasibleTrueBool(vInfT)
	s.setInfeasibleFalseBool(vInfF)

	if !s.isHardProvenNonNil(0) || s.isHardProvenNonNil(1) || s.isHardProvenNonNil(2) {
		t.Fatalf("isHardProvenNonNil mismatch: %+v", s)
	}

	hp := s.hardProjection()
	if !hp.reachable || !hp.nonNil.has(0) || hp.nonNil.has(1) || !hp.policyTrusted.isEmpty() ||
		!hp.postReportNonNil.isEmpty() || !hp.knownNil.has(3) || !hp.priorNilCheck.isEmpty() ||
		!hp.maskedPriorCheck.isEmpty() || len(hp.errLinks) != 0 || len(hp.okLinks) != 0 ||
		len(hp.falseOkLinks) != 0 || !hp.provenOkLinks[vOk].has(5) || !hp.provenFalseOkLinks[vOk].has(6) ||
		!hp.trueNilLinks[vOk].has(5) || !hp.falseNilLinks[vOk].has(6) ||
		len(hp.trueNilCheckLinks) != 0 || len(hp.falseNilCheckLinks) != 0 {
		t.Fatalf("unexpected hardProjection: %+v", hp)
	}
	if _, ok := hp.infeasibleTrueBools[vInfT]; !ok {
		t.Fatalf("hardProjection dropped infeasibleTrueBools: %+v", hp.infeasibleTrueBools)
	}
	if _, ok := hp.infeasibleFalseBools[vInfF]; !ok {
		t.Fatalf("hardProjection dropped infeasibleFalseBools: %+v", hp.infeasibleFalseBools)
	}

	// clampToPhase1a with unreachable frozen1a yields bottom.
	clampedBottom := s.clone()
	clampedBottom.clampToPhase1a(flowState{})
	if clampedBottom.reachable {
		t.Fatalf("clampToPhase1a(bottom) must yield unreachable: %+v", clampedBottom)
	}

	// clampToPhase1a demotes non-frozen nonNil to policyTrusted, pins knownNil,
	// pins infeasible bool sets, clears redundant soft ok/falseOk links, and
	// restricts trueNilCheckLinks/falseNilCheckLinks to frozen1a nil links.
	frozen := flowState{reachable: true}
	frozen.setProvenNonNil(0)
	frozen.knownNil.set(1)
	frozen.setTrueNilLinkSet(vOk, b5)
	frozen.setInfeasibleTrueBool(vInfT)
	frozen.setInfeasibleFalseBool(vInfF)
	clamped := s.clone()
	clamped.setProvenNonNil(7) // not in frozen -> demoted to policyTrusted
	clamped.addOkLink(vInfT, 7)
	clamped.addFalseOkLink(vInfF, 7)
	clamped.setTrueNilCheckLinkSet(vErr, b6)
	clamped.clampToPhase1a(frozen)
	if !clamped.isHardProvenNonNil(0) || clamped.nonNil.has(1) || !clamped.knownNil.has(1) ||
		!clamped.nonNil.has(7) || !clamped.policyTrusted.has(7) ||
		!clamped.errLinks[vErr].has(4) || !clamped.okLinks[vOk].has(4) || !clamped.falseOkLinks[vOk].has(4) {
		t.Fatalf("unexpected clampToPhase1a result: %+v", clamped)
	}
	if !clamped.trueNilCheckLinks[vOk].has(5) || clamped.trueNilCheckLinks[vOk].has(6) ||
		len(clamped.trueNilCheckLinks) != 1 || clamped.falseNilCheckLinks != nil {
		t.Fatalf("clampToPhase1a failed to restrict nil-check links: true=%+v false=%+v", clamped.trueNilCheckLinks, clamped.falseNilCheckLinks)
	}
	// Verify restrictLinkMap deletes key when intersection is empty and nils map.
	var disjoint bitSet
	disjoint.set(9)
	emptyRestrict := map[types.Object]bitSet{vOk: disjoint}
	restrictLinkMap(&emptyRestrict, map[types.Object]bitSet{vOk: b5})
	if emptyRestrict != nil {
		t.Fatalf("restrictLinkMap with disjoint bitSets must nil map, got %+v", emptyRestrict)
	}
	if _, ok := clamped.infeasibleTrueBools[vInfT]; !ok || len(clamped.okLinks[vInfT].hi) != 0 || clamped.okLinks[vInfT].lo != 0 {
		t.Fatalf("clampToPhase1a failed to pin infeasibleTrueBools / clear soft okLinks: %+v", clamped)
	}
	if _, ok := clamped.infeasibleFalseBools[vInfF]; !ok || len(clamped.falseOkLinks[vInfF].hi) != 0 || clamped.falseOkLinks[vInfF].lo != 0 {
		t.Fatalf("clampToPhase1a failed to pin infeasibleFalseBools / clear soft falseOkLinks: %+v", clamped)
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

	// demoteEscapedBoolLinkKeys in hardOnly mode deletes proven links and infeasible bools without adding soft links.
	eb := flowState{reachable: true}
	eb.addProvenOkLink(vOk, 0)
	eb.addProvenFalseOkLink(vOk, 1)
	eb.setInfeasibleTrueBool(vInfT)
	eb.setInfeasibleFalseBool(vInfF)
	eb.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, hardProvenNonNil: true, knownNil: true})
	eb.demoteEscapedBoolLinkKeys(map[types.Object]bool{vOk: true, vInfT: true, vInfF: true}, true)
	if len(eb.provenOkLinks) != 0 || len(eb.provenFalseOkLinks) != 0 || len(eb.okLinks) != 0 || len(eb.falseOkLinks) != 0 ||
		len(eb.infeasibleTrueBools) != 0 || len(eb.infeasibleFalseBools) != 0 || len(eb.errorsAsRestores) != 0 {
		t.Fatalf("demoteEscapedBoolLinkKeys(hardOnly=true) failed: %+v", eb)
	}

	// demoteEscapedBoolLinkKeys in Phase 1b demotes errorsAsRestores hardProvenNonNil -> policyTrusted and clears knownNil.
	ebSoft := flowState{reachable: true}
	ebSoft.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, hardProvenNonNil: true})
	vOk2 := types.NewVar(token.NoPos, nil, "ok2", types.Typ[types.Bool])
	ebSoft.setErrorsAsRestore(vOk2, errorsAsRestore{target: 1, knownNil: true})
	ebSoft.demoteEscapedBoolLinkKeys(map[types.Object]bool{vOk: true, vOk2: true}, false)
	if r := ebSoft.errorsAsRestores[vOk]; r.hardProvenNonNil || !r.policyTrusted {
		t.Fatalf("demoteEscapedBoolLinkKeys(hardOnly=false) did not demote hard errorsAsRestore: %+v", r)
	}
	if _, exists := ebSoft.errorsAsRestores[vOk2]; exists {
		t.Fatalf("demoteEscapedBoolLinkKeys(hardOnly=false) did not drop knownNil-only errorsAsRestore: %+v", ebSoft.errorsAsRestores)
	}

	// demoteEscapedProven MUST preserve postReportNonNil unchanged (never promoting to policyTrusted)
	// and demote/clear hard errorsAsRestores targeting escaped pointers.
	var escTargets bitSet
	escTargets.set(0)
	escTargets.set(1)
	dep := flowState{reachable: true}
	dep.postReportNonNil.set(0)
	dep.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, hardProvenNonNil: true})
	dep.setErrorsAsRestore(vOk2, errorsAsRestore{target: 1, knownNil: true})
	dep.demoteEscapedProven(escTargets, false)
	if !dep.postReportNonNil.has(0) || dep.nonNil.has(0) || dep.policyTrusted.has(0) {
		t.Fatalf("demoteEscapedProven promoted postReportNonNil: %+v", dep)
	}
	if r := dep.errorsAsRestores[vOk]; r.hardProvenNonNil || !r.policyTrusted {
		t.Fatalf("demoteEscapedProven(hardOnly=false) errorsAsRestore = %+v", r)
	}
	if _, exists := dep.errorsAsRestores[vOk2]; exists {
		t.Fatalf("demoteEscapedProven(hardOnly=false) did not drop knownNil-only errorsAsRestore: %+v", dep.errorsAsRestores)
	}
	depHard := flowState{reachable: true}
	depHard.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, hardProvenNonNil: true, knownNil: true})
	depHard.demoteEscapedProven(escTargets, true)
	if len(depHard.errorsAsRestores) != 0 {
		t.Fatalf("demoteEscapedProven(hardOnly=true) did not clear errorsAsRestores: %+v", depHard.errorsAsRestores)
	}

	// applyErrorsAsRestore contradiction pruning, soft restoration, and clamp/clear helpers.
	pruneKN := flowState{reachable: true}
	pruneKN.knownNil.set(0)
	pruneKN.applyErrorsAsRestore(errorsAsRestore{target: 0, hardProvenNonNil: true}, false)
	if pruneKN.reachable {
		t.Fatalf("applyErrorsAsRestore(hard vs knownNil) should prune: %+v", pruneKN)
	}
	pruneHard := flowState{reachable: true}
	pruneHard.setProvenNonNil(0)
	pruneHard.applyErrorsAsRestore(errorsAsRestore{target: 0, knownNil: true}, false)
	if pruneHard.reachable {
		t.Fatalf("applyErrorsAsRestore(knownNil vs hard) should prune: %+v", pruneHard)
	}
	softRestore := flowState{reachable: true}
	softRestore.applyErrorsAsRestore(errorsAsRestore{target: 0, policyTrusted: true, postReportNonNil: true, priorNilCheck: true}, false)
	if !softRestore.policyTrusted.has(0) || !softRestore.postReportNonNil.has(0) || !softRestore.priorNilCheck.has(0) {
		t.Fatalf("applyErrorsAsRestore(soft) failed: %+v", softRestore)
	}
	clrKN := flowState{reachable: true}
	clrKN.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, knownNil: true})
	clrKN.setErrorsAsRestore(vOk2, errorsAsRestore{target: 0, knownNil: true, postReportNonNil: true})
	clrKN.clearKnownNilOnPossibleNonNilWrite(0)
	if _, exists := clrKN.errorsAsRestores[vOk]; exists {
		t.Fatalf("clearKnownNilOnPossibleNonNilWrite did not delete empty restore: %+v", clrKN.errorsAsRestores)
	}
	if r := clrKN.errorsAsRestores[vOk2]; r.knownNil || !r.postReportNonNil {
		t.Fatalf("clearKnownNilOnPossibleNonNilWrite mangled remaining bits: %+v", r)
	}
	clampEA := flowState{reachable: true}
	clampEA.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, hardProvenNonNil: true, postReportNonNil: true})
	clampEA.setErrorsAsRestore(vOk2, errorsAsRestore{target: 1, hardProvenNonNil: true, knownNil: true})
	frozenEA := flowState{reachable: true}
	frozenEA.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, hardProvenNonNil: true})
	clampEA.clampToPhase1a(frozenEA)
	if r := clampEA.errorsAsRestores[vOk]; !r.hardProvenNonNil || !r.postReportNonNil {
		t.Fatalf("clampToPhase1a lost soft bits on matching frozen errorsAsRestore: %+v", r)
	}
	if r := clampEA.errorsAsRestores[vOk2]; r.hardProvenNonNil || r.knownNil || !r.policyTrusted {
		t.Fatalf("clampToPhase1a did not demote non-frozen errorsAsRestore: %+v", r)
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

	// Verify phase1aFeasibility nil/bounds defaults and funcType nil fallback.
	nilFeas := nilRecv[phase1aFeasibility]()
	if !nilFeas.isBlockReachable(nil) || !nilFeas.isEdgeFeasible(nil, 0) {
		t.Fatal("nil phase1aFeasibility must default to feasible")
	}
	smallFeas := &phase1aFeasibility{}
	if !smallFeas.isBlockReachable(nil) || !smallFeas.isEdgeFeasible(nil, -1) || !smallFeas.isEdgeFeasible(nil, 2) {
		t.Fatal("out-of-range phase1aFeasibility queries must default to feasible")
	}
	if funcType(nil) != nil {
		t.Fatal("funcType(nil) must return nil")
	}
}

func TestIIFEPanicIndirectRHSAndClosureWriteSemantics(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require

type TestingT interface{}

func True(t TestingT, value bool, msgAndArgs ...any) {}
`,
		"review8/review8.go": `package review8

import (
	"errors"
	"log"
	"testing"

	"github.com/stretchr/testify/require"
)

type T struct {
	X int
	Y int
}

type MyErr struct {
	Msg string
	X   int
}

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func open() (*T, error)         { return nil, nil }
func openArr() (*[2]int, error) { return nil, nil }
func cond() bool                { return false }
func opaque()                   {}
func mutatePtr(_ **T)           {}
func mutateBool(_ **T) bool     { return true }

var pkgT *T

// Fix #1 (HIGH): IIFE recovered-panic exits must use hard predicate (!isHardProvenNonNil)
// in BOTH Phase 1a and Phase 1b (checkUse and rangeArrayPtrMayPanic), never soft facts.
func fix1IIFERecoveredPanicSoftFacts(p, other1, other2, other3, other4, other5 *T, t *testing.T) {
	// Locked policyTrusted fixture: res is policyTrusted (not hardProvenNonNil),
	// so res.X inside a recovered-panic IIFE must add a panic exit before q = &T{}.
	res, err := open()
	if err != nil {
		return
	}
	var q1 *T
	func() {
		defer func() { _ = recover() }()
		_ = res.X
		q1 = &T{}
	}()
	if q1 == nil {
		_ = other1.X // want "unguarded use of (pointer|non-stable expression) \"other1\""
	}

	// postReportNonNil inside a recovered-panic IIFE behaves identically to policyTrusted:
	// p.Y is deduplicated (no 2nd report), yet still triggers a panic exit before q2 = &T{}.
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	var q2 *T
	func() {
		defer func() { _ = recover() }()
		_ = p.Y
		q2 = &T{}
	}()
	if q2 == nil {
		_ = other2.X // want "unguarded use of (pointer|non-stable expression) \"other2\""
	}

	// rangeArrayPtrMayPanic with policyTrusted array pointer must still allow panic exit.
	arr, errArr := openArr()
	if errArr != nil {
		return
	}
	var q3 *T
	func() {
		defer func() { _ = recover() }()
		for _, v := range arr {
			_ = v
		}
		q3 = &T{}
	}()
	if q3 == nil {
		_ = other3.X // want "unguarded use of (pointer|non-stable expression) \"other3\""
	}

	// Positive control: hardProvenNonNil deref and array-ptr range cannot panic -> q4 == nil pruned.
	hard := &T{}
	hardArr := &[2]int{1, 2}
	var q4 *T
	func() {
		defer func() { _ = recover() }()
		_ = hard.X
		for _, v := range hardArr {
			_ = v
		}
		q4 = &T{}
	}()
	if q4 == nil {
		_ = other4.X
	}

	// Testify post-arg demotion of hardProvenNonNil inside recovered-panic IIFE.
	if pkgT == nil {
		return
	}
	var q5 *T
	func() {
		defer func() { _ = recover() }()
		require.True(t, pkgT.X > 0, func() int { opaque(); return 0 }())
		q5 = &T{}
	}()
	if q5 == nil {
		_ = other5.X // want "unguarded use of (pointer|non-stable expression) \"other5\""
	}
}

// Fix #2 (MEDIUM): killIndirectWriteWithAddrState accepts flow-proven copy-source idents
// (hardProvenNonNil or Phase-1b policyTrusted) while preserving matching trust level.
func fix2IndirectWriteCopySource(p1, q1, p2, p3, p4, unguardedQ, other *T) {
	// Hard-proven copy source preserves hardProvenNonNil -> 0 diagnostics (and dead nil check pruned).
	if p1 == nil || q1 == nil {
		return
	}
	pp1 := &p1
	*pp1 = q1
	_ = p1.X

	// Policy-trusted copy source preserves nonNil as policyTrusted -> 0 on p2.X,
	// and p2 == nil is NOT pruned so other.X is reported.
	if p2 == nil {
		return
	}
	res, err := open()
	if err != nil {
		return
	}
	pp2 := &p2
	*pp2 = res
	_ = p2.X
	if p2 == nil {
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}

	// Negative control: unguarded copy source kills p3 -> NG004.
	if p3 == nil {
		return
	}
	pp3 := &p3
	*pp3 = unguardedQ
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Negative control: postReportNonNil copy source is NOT accepted -> NG004 on p4.
	if p4 == nil {
		return
	}
	_ = unguardedQ.Y // want "unguarded use of (pointer|non-stable expression) \"unguardedQ\""
	pp4 := &p4
	*pp4 = unguardedQ
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// Fix #3 (MEDIUM): Separate errors.As closure writes from guaranteed non-nil closure writes.
func fix3ClosureNonNilVsErrorsAs(p1, p2, p3, other *T, err error) {
	// Guaranteed non-nil closure write preserves postReportNonNil -> 1 NG001 (NOT 2).
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""
	set1 := func() { p1 = &T{} }
	set1()
	_ = p1.Y

	// Guaranteed non-nil closure write preserves hardProvenNonNil -> 0 (NOT NG004).
	if p2 == nil {
		return
	}
	set2 := func() { p2 = &T{} }
	set2()
	if p2 == nil {
		log.Print()
	}
	_ = p2.X

	// Closure-wrapped errors.As still demotes hardProvenNonNil and clears postReportNonNil -> NG004.
	t1 := &MyErr{}
	fn1 := func() { errors.As(err, &t1) }
	fn1()
	if t1 == nil {
		log.Print()
	}
	_ = t1.Msg // want "unguarded (use of (pointer|path)|write to map) \"t1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Closure-wrapped errors.As via returned closure / holder still runs demoteOnErrorsAs.
	t2 := &MyErr{}
	makeFn := func() func() {
		return func() { errors.As(err, &t2) }
	}
	holder := makeFn()
	holder()
	if t2 == nil {
		log.Print()
	}
	_ = t2.Msg // want "unguarded (use of (pointer|path)|write to map) \"t2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Soundness control: knownNil is STILL cleared by guaranteed non-nil closure writes.
	var pNil *T
	setNil := func() { pNil = &T{} }
	setNil()
	if pNil != nil {
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}

	// Soundness control: sibling nil-writing closure still demotes hardProvenNonNil on opaque call.
	if p3 == nil {
		return
	}
	reset3 := func() { p3 = nil }
	_ = reset3
	set3 := func() { p3 = &T{}; opaque() }
	set3()
	if p3 == nil {
		log.Print()
	}
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// Fix #4 (MEDIUM): errors.As(err, &t) counts as an intervening write in nodeWritesObj.
func fix4ErrorsAsInterveningWrite(t1, t2, t3 *MyErr, err error) {
	// Direct intervening errors.As breaks same-value forward nil-check search -> NG001.
	_ = t1.X // want "unguarded use of (pointer|non-stable expression) \"t1\""
	errors.As(err, &t1)
	if t1 == nil {
		return
	}

	// Sibling branch intervening errors.As before nil check -> NG001.
	if cond() {
		_ = t2.X // want "unguarded use of (pointer|non-stable expression) \"t2\""
	} else {
		errors.As(err, &t2)
		if t2 == nil {
			return
		}
	}

	// Contrast: sibling branch nil check BEFORE errors.As still shares value -> NG004.
	if cond() {
		_ = t3.X // want "unguarded (use of (pointer|path)|write to map) \"t3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	} else {
		if t3 == nil {
			return
		}
		errors.As(err, &t3)
	}
}

// Fix #5 (MEDIUM): Restore unmutated postReportNonNil after unbranched bool-value meets.
func fix5BoolValueMeetPostReport(p1, p2, p3, p4, p5, p6 *T, flag bool) {
	// Unbranched bool assignment valid := p != nil -> 1 report (NOT 2).
	_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	valid1 := p1 != nil
	_ = valid1
	_ = p1.Y

	// Unbranched && bool assignment -> 1 report (NOT 2).
	_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	valid2 := p2 != nil && flag
	_ = valid2
	_ = p2.Y

	// Unbranched || bool assignment -> 1 report (NOT 2).
	_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	valid3 := p3 == nil || flag
	_ = valid3
	_ = p3.Y

	// Unbranched &&/|| value expression (non-bool-assign evalExpr path) -> 1 report (NOT 2).
	_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = p4 != nil && flag
	_ = p4.Y

	// Contrast: branching on valid := p == nil clears postReportNonNil -> 2 NG004s.
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	valid5 := p5 == nil
	if valid5 {
		_ = p5.Y // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Negative control: mutating p6 inside the bool expression does NOT restore postReportNonNil.
	_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	valid6 := p6 != nil && mutateBool(&p6)
	_ = valid6
	_ = p6.Y // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// Fix #6 (LOW): Skip Phase-1a infeasible blocks and edges in forwardSearchNilCheck.
func fix6SkipDeadNilCheckSearch(p1, p2, p3, p4 *T) {
	// Dead if false branch -> NG001 (NOT NG004).
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""
	if false {
		if p1 == nil {
			return
		}
	}

	// Dead knownNil branch -> NG001 (NOT NG004).
	var z *T
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
	if z != nil {
		if p2 == nil {
			return
		}
	}

	// Dead sibling else branch -> NG001 (NOT NG004).
	if true {
		_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""
	} else {
		if p3 == nil {
			return
		}
	}

	// Infeasible edge into a reachable goto target whose feasible predecessor wrote p4 -> NG001.
	var z2 *T
	if cond() {
		p4 = &T{}
		goto target
	}
	_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""
	if z2 == nil {
		return
	}
target:
	if p4 == nil {
		return
	}
}

// Fix #7 (LOW): Seed knownNil for named pointer results at function entry
// across FuncDecl, FuncLit, and direct IIFEs.
func fix7NamedResultFuncDeclPruned(other *T) (p *T) {
	if p != nil {
		_ = other.X
	}
	return
}

func fix7NamedResultFuncDeclDeref() (p *T) {
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	return
}

func fix7NamedResultFuncLitAndIIFE(other *T) {
	fn := func() (p *T) {
		if p != nil {
			_ = other.X
		}
		return
	}
	_ = fn

	func() (p *T) {
		if p != nil {
			_ = other.X
		}
		return
	}()

	func() (p *T) {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
		return
	}()
}

// Fix #8 (LOW): Nested IIFEs inherit suppressAllNoLint and never leak postReportNonNil.
func fix8NestedNoLintIIFE(p1, p2, p3 *T) {
	// Inner IIFE annotated with //nolint:nilguard inside outer IIFE -> p1.Y still reports.
	func() {
		//nolint:nilguard
		func() {
			_ = p1.X
		}()
	}()
	_ = p1.Y // want "unguarded use of (pointer|non-stable expression) \"p1\""

	// Outer IIFE annotated with //nolint:nilguard wrapping inner IIFE -> p2.Y still reports.
	//nolint:nilguard
	func() {
		func() {
			_ = p2.X
		}()
	}()
	_ = p2.Y // want "unguarded use of (pointer|non-stable expression) \"p2\""

	// Three-level nested IIFE under outer //nolint:nilguard -> p3.Y still reports.
	//nolint:nilguard
	func() {
		func() {
			func() {
				_ = p3.X
			}()
		}()
	}()
	_ = p3.Y // want "unguarded use of (pointer|non-stable expression) \"p3\""
}
`,
	}
	runFlowPackageBothModes(t, files, "review8")
}

func TestIIFEClosureMutationAndGenericFuncRange(t *testing.T) {
	files := map[string]string{
		"review9/review9.go": `package review9

type S struct {
	X int
}

var cur *S

func getPtr() *S { return nil }

// --- Fix #1: getIIFEEntry propagates mutatedOrAddrTakenObjs into sub.childKills ---

func iifeDepth1OuterWriteHardAndKnownNil(register func(func()), fire func(), ready <-chan struct{}, other *S) {
	var p *S
	func() {
		register(func() {
			if p == nil {
				return
			}
			fire()
			if p == nil {
				_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
			}
		})
	}()
	p = getPtr()

	var q *S
	func() {
		register(func() {
			if q == nil {
				<-ready
				if q != nil {
					_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
				}
			}
		})
	}()
	q = getPtr()
}

func iifeDepth1SiblingClosureWriteHardAndKnownNil(register func(func()), fire func(), ready <-chan struct{}, other *S) {
	var p *S
	register(func() { p = getPtr() })
	func() {
		register(func() {
			if p == nil {
				return
			}
			fire()
			if p == nil {
				_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
			}
		})
	}()

	var q *S
	register(func() { q = getPtr() })
	func() {
		register(func() {
			if q == nil {
				<-ready
				if q != nil {
					_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
				}
			}
		})
	}()
}

func iifeDepth2OuterWriteHardAndKnownNil(register func(func()), fire func(), ready <-chan struct{}, other *S) {
	var p *S
	func() {
		func() {
			register(func() {
				if p == nil {
					return
				}
				fire()
				if p == nil {
					_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
				}
			})
		}()
	}()
	p = getPtr()

	var q *S
	func() {
		func() {
			register(func() {
				if q == nil {
					<-ready
					if q != nil {
						_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
					}
				}
			})
		}()
	}()
	q = getPtr()
}

func iifeDepth2SiblingClosureWriteHardAndKnownNil(register func(func()), fire func(), ready <-chan struct{}, other *S) {
	var p *S
	register(func() { p = getPtr() })
	func() {
		func() {
			register(func() {
				if p == nil {
					return
				}
				fire()
				if p == nil {
					_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
				}
			})
		}()
	}()

	var q *S
	register(func() { q = getPtr() })
	func() {
		func() {
			register(func() {
				if q == nil {
					<-ready
					if q != nil {
						_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
					}
				}
			})
		}()
	}()
}

func iifeInsideClosurePropagatesOuterMutated(register func(func()), fire func(), ready <-chan struct{}, other *S) {
	var p *S
	register(func() {
		func() {
			register(func() {
				if p == nil {
					return
				}
				fire()
				if p == nil {
					_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
				}
			})
		}()
	})
	p = getPtr()

	var q *S
	register(func() {
		func() {
			register(func() {
				if q == nil {
					<-ready
					if q != nil {
						_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
					}
				}
			})
		}()
	})
	q = getPtr()
}

func iifeGoAndDeferNestedClosuresOuterWrite(fire func(), ready <-chan struct{}, other1, other2 *S) {
	var p1, q1, p2, q2 *S
	func() {
		go func() {
			if p1 == nil {
				return
			}
			fire()
			if p1 == nil {
				_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
			}
		}()
		go func() {
			if q1 == nil {
				<-ready
				if q1 != nil {
					_ = other1.X // want "unguarded use of (pointer|non-stable expression) \"other1\""
				}
			}
		}()
		defer func() {
			if p2 == nil {
				return
			}
			fire()
			if p2 == nil {
				_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
			}
		}()
		defer func() {
			if q2 == nil {
				<-ready
				if q2 != nil {
					_ = other2.X // want "unguarded use of (pointer|non-stable expression) \"other2\""
				}
			}
		}()
	}()
	p1 = getPtr()
	q1 = getPtr()
	p2 = getPtr()
	q2 = getPtr()
}

func iifeReadOnlyCapturePositiveControls(p, other *S, register func(func()), fire func(), ready <-chan struct{}) {
	// Read-only captured p (never mutated anywhere) preserves hardProvenNonNil and knownNil
	// inside nested closures at both depth 1 and depth 2 -> 0 diagnostics.
	func() {
		register(func() {
			if p == nil {
				return
			}
			fire()
			if p == nil {
				_ = p.X
			}
		})
	}()
	func() {
		func() {
			register(func() {
				if p == nil {
					<-ready
					if p != nil {
						_ = other.X
					}
				}
			})
		}()
	}()

	// Direct synchronous IIFE itself (no nested async closure) still preserves hardProvenNonNil
	// when outer body mutates q later -> 0 diagnostics.
	var q *S
	func() {
		if q == nil {
			return
		}
		fire()
		if q == nil {
			_ = q.X
		}
	}()
	q = getPtr()
}

// --- Fix #2: isRangeOverFunc supports *types.TypeParam with func / union terms ---

type SeqA func(func() bool)
type SeqB func(func() bool)

func Each[Seq ~func(func() bool)](seq Seq, q *S) {
	if cur == nil {
		for range seq {
			if q != cur {
				_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
			}
		}
	}
}

func EachUnion[Seq SeqA | SeqB](seq Seq, q *S) {
	if cur == nil {
		for range seq {
			if q != cur {
				_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
			}
		}
	}
}

func genericSeqEscapedLocalEntryBackEdgeExit[Seq ~func(func() bool)](seq Seq, register func(func()), other1, other2, other3, other4 *S) {
	// Entry + back-edge hardProvenNonNil demotion -> NG004.
	var pHard *S
	register(func() { pHard = getPtr() })
	pHard = &S{}
	for range seq {
		if pHard == nil {
			_ = pHard.X // want "unguarded (use of (pointer|path)|write to map) \"pHard\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		pHard = &S{}
	}

	// Normal exit hardProvenNonNil demotion -> NG004.
	var pExit *S
	register(func() { pExit = getPtr() })
	pExit = &S{}
	for range seq {
		pExit = &S{}
	}
	if pExit == nil {
		_ = pExit.X // want "unguarded (use of (pointer|path)|write to map) \"pExit\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Break exit (KindRangeDone after yield returns false) hardProvenNonNil demotion -> NG004.
	var pBreakHard *S
	register(func() { pBreakHard = getPtr() })
	pBreakHard = &S{}
	for range seq {
		pBreakHard = &S{}
		break
	}
	if pBreakHard == nil {
		_ = pBreakHard.X // want "unguarded (use of (pointer|path)|write to map) \"pBreakHard\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Entry knownNil clearing -> NG001 on other1.
	var pNilEntry *S
	register(func() { pNilEntry = getPtr() })
	pNilEntry = nil
	for range seq {
		if pNilEntry != nil {
			_ = other1.X // want "unguarded use of (pointer|non-stable expression) \"other1\""
		}
	}

	// Back-edge knownNil clearing -> NG001 on other2.
	var pNilBack *S
	register(func() { pNilBack = getPtr() })
	pNilBack = nil
	for range seq {
		if pNilBack != nil {
			_ = other2.X // want "unguarded use of (pointer|non-stable expression) \"other2\""
		}
		pNilBack = nil
	}

	// Normal exit knownNil clearing -> NG001 on other3.
	var pNilExit *S
	register(func() { pNilExit = getPtr() })
	pNilExit = nil
	for range seq {
		pNilExit = nil
	}
	if pNilExit != nil {
		_ = other3.X // want "unguarded use of (pointer|non-stable expression) \"other3\""
	}

	// Break exit (KindRangeDone) knownNil clearing -> NG001 on other4.
	var pBreakNil *S
	register(func() { pBreakNil = getPtr() })
	pBreakNil = nil
	for range seq {
		pBreakNil = nil
		break
	}
	if pBreakNil != nil {
		_ = other4.X // want "unguarded use of (pointer|non-stable expression) \"other4\""
	}
}

func genericUnionEscapedLocalDemotion[Seq SeqA | SeqB](seq Seq, register func(func()), other *S) {
	var p *S
	register(func() { p = getPtr() })
	p = &S{}
	for range seq {
		if p == nil {
			_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	var q *S
	register(func() { q = getPtr() })
	q = nil
	for range seq {
	}
	if q != nil {
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}
}

func genericSliceNegativeControl[Slice ~[]int](xs Slice, register func(func()), other *S) {
	var p *S
	register(func() { p = getPtr() })
	p = &S{}
	for range xs {
		if p == nil {
			_ = p.X
		}
	}
	if p == nil {
		_ = p.X
	}

	var q *S
	register(func() { q = getPtr() })
	q = nil
	for range xs {
		if q != nil {
			_ = other.X
		}
	}
	if q != nil {
		_ = other.X
	}
}

func genericSeqInvokedClosureTaint[Seq ~func(func() bool)](other *S) {
	p := &S{}
	seq := Seq(func(yield func() bool) {
		p = nil
		yield()
	})
	for range seq {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}
	var q *S
	seqSet := Seq(func(yield func() bool) {
		q = &S{}
		yield()
	})
	for range seqSet {
		if q != nil {
			_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
		}
	}
}

func genericSeqUnescapedLocalControl[Seq ~func(func() bool)](seq Seq, other *S) {
	p := &S{}
	for range seq {
		if p == nil {
			_ = p.X
		}
	}
	var q *S
	for range seq {
		if q != nil {
			_ = other.X
		}
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "review9")
}

func TestFlowVacuousBoolLinksAndPtrAssignMonotonicityDeterminism(t *testing.T) {
	files := map[string]string{
		"vacuouslinks/vacuouslinks.go": `package vacuouslinks

import "log"

type S struct{ X int }

func open() (*S, error) { return &S{}, nil }
func lookup() *S        { return nil }

// Loop monotonicity: res starts hard-proven on iter 1, becomes policy-trusted
// on iter 2; vacuous trueNil[missing] preserves link across the if-c diamond.
func loopMissingWithDiamondRevokesPolicyTrust(cond func() bool, c bool) {
	res := &S{}
	for cond() {
		missing := res == nil
		if c {
			log.Print()
		}
		if missing {
			_ = res.X // want "unguarded (use of (pointer|path)|write to map) \"res\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		r, err := open()
		if err != nil {
			return
		}
		res = r
	}
}

// Same loop without the intervening if-c diamond must also report NG004.
func loopMissingWithoutDiamondRevokesPolicyTrust(cond func() bool) {
	res := &S{}
	for cond() {
		missing := res == nil
		if missing {
			_ = res.X // want "unguarded (use of (pointer|path)|write to map) \"res\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		r, err := open()
		if err != nil {
			return
		}
		res = r
	}
}

// True-infeasible vacuous links prune dead branches cleanly.
func trueInfeasibleHardProvenPrunesDeadBranch(other *S) {
	p := &S{}
	missing := p == nil
	if missing {
		p = lookup()
	}
	_ = p.X

	p2 := &S{}
	missing2 := p2 == nil
	if missing2 {
		_ = other.X
	}
}

func trueInfeasibleKnownNilPrunesDeadBranch(other *S) {
	var p *S
	ok := p != nil
	if ok {
		_ = p.X
	}

	var p2 *S
	ok2 := p2 != nil
	if ok2 {
		_ = other.X
	}
}

// Mirror false-infeasible vacuous links prune dead negated branches cleanly.
func falseInfeasibleMirrorsPruneDeadBranch(other *S) {
	p := &S{}
	ok := p != nil
	if !ok {
		p = lookup()
	}
	_ = p.X

	p2 := &S{}
	ok2 := p2 != nil
	if !ok2 {
		_ = other.X
	}

	var p3 *S
	missing := p3 == nil
	if !missing {
		_ = p3.X
	}

	var p4 *S
	missing2 := p4 == nil
	if !missing2 {
		_ = other.X
	}
}

// Loop monotonicity for applyPointerAssign: q := p copies trueNilLinks even
// when p is hard-proven on iter 1, so the if-c diamond preserves q's link into
// iter 2 where q is policy-trusted.
func loopPtrAssignHardSourceMonotonicityWithDiamond(cond func() bool, c bool) {
	p := &S{}
	for cond() {
		missing := p == nil
		q := p
		if c {
			log.Print()
		}
		if missing {
			_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		r, err := open()
		if err != nil {
			return
		}
		p = r
	}
}

func loopPtrAssignHardSourceMonotonicityWithoutDiamond(cond func() bool) {
	p := &S{}
	for cond() {
		missing := p == nil
		q := p
		if missing {
			_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		r, err := open()
		if err != nil {
			return
		}
		p = r
	}
}

// Loop monotonicity for applyPointerAssign when p starts knownNil on iter 1
// and becomes unknown on iter 2: q := p preserves vacuous okProven[ok].
func loopPtrAssignKnownNilMonotonicity(cond func() bool, c bool) {
	var p *S
	for cond() {
		ok := p != nil
		q := p
		if c {
			log.Print()
		}
		if ok {
			_ = q.X
		}
		p = lookup()
	}
}

// Copying a hard-proven pointer preserves its vacuous nil link on the copy
// even after the original pointer is overwritten.
func hardSourceCopyPreservesVacuousNilLinkAfterOriginalMutation() {
	p := &S{}
	missing := p == nil
	q := p
	p = lookup()
	if missing {
		q = lookup()
	}
	_ = q.X
}

// Unescaped infeasible bools stay infeasible across pointer reassignments (the
// stored bool value itself did not change), while reassigning or escaping the
// bool itself clears/skips infeasibleTrueBools so the branch is NOT pruned.
func positiveControlsInfeasibleBoolLifetime(flag bool) {
	// Mutating the pointer does NOT change the already-evaluated unescaped bool:
	// missing and ok are still guaranteed false at runtime -> dead branches pruned (0 diags).
	p := &S{}
	missing := p == nil
	p = lookup()
	if missing {
		_ = p.X
	}

	var q *S
	ok := q != nil
	q = lookup()
	if ok {
		_ = q.X
	}

	// Reassigning the bool itself clears infeasibleTrueBools -> NG004.
	p2 := &S{}
	missing2 := p2 == nil
	p2 = lookup()
	missing2 = flag
	if missing2 {
		_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	var q2 *S
	ok2 := q2 != nil
	q2 = lookup()
	ok2 = flag
	if ok2 {
		_ = q2.X // want "unguarded (use of (pointer|path)|write to map) \"q2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`,
	}
	runFlowPackageBothModesDeterministic(t, files, "vacuouslinks", 5)
}

func TestDiffBoolOutcomeFactsAndPrescanSkipStructFields(t *testing.T) {
	t.Run("diffBoolOutcomeFacts all reachability cases and monotonicity", func(t *testing.T) {
		p0, p1, p2 := pathID(0), pathID(1), pathID(2)

		var in flowState
		in.reachable = true
		in.setProvenNonNil(p0)
		in.knownNil.set(p1)

		// Case 1: t reachable, f unreachable -> normal t\in diffs + infeasibleFalse TOP (unescaped only).
		tOnly := in.clone()
		tOnly.setProvenNonNil(p2)
		fUnreach := flowState{}
		factsT := diffBoolOutcomeFacts(in, tOnly, fUnreach, false)
		if !factsT.okProven.has(p2) || !factsT.okNonNil.has(p2) {
			t.Fatalf("t-only normal diff missing p2: %+v", factsT)
		}
		if !factsT.infeasibleFalse || factsT.infeasibleTrue {
			t.Fatalf("t-only unescaped must set infeasibleFalse only: %+v", factsT)
		}
		if !factsT.falseProven.isEmpty() || !factsT.falseNonNil.isEmpty() || !factsT.falseNil.isEmpty() {
			t.Fatalf("t-only unescaped must leave false links empty under TOP representation: %+v", factsT)
		}
		factsTEsc := diffBoolOutcomeFacts(in, tOnly, fUnreach, true)
		if !factsTEsc.okProven.has(p2) || !factsTEsc.okNonNil.has(p2) {
			t.Fatalf("t-only escaped normal diff missing p2: %+v", factsTEsc)
		}
		if factsTEsc.infeasibleFalse || factsTEsc.infeasibleTrue ||
			!factsTEsc.falseProven.isEmpty() || !factsTEsc.falseNonNil.isEmpty() || !factsTEsc.falseNil.isEmpty() {
			t.Fatalf("t-only escaped must skip infeasibleFalse and false links: %+v", factsTEsc)
		}

		// Case 2: t unreachable, f reachable -> normal f\in diffs + infeasibleTrue TOP (unescaped only).
		fOnly := in.clone()
		fOnly.knownNil.set(p2)
		factsF := diffBoolOutcomeFacts(in, flowState{}, fOnly, false)
		if !factsF.falseNil.has(p2) {
			t.Fatalf("f-only normal diff missing p2: %+v", factsF)
		}
		if !factsF.infeasibleTrue || factsF.infeasibleFalse {
			t.Fatalf("f-only unescaped must set infeasibleTrue only: %+v", factsF)
		}
		if !factsF.okProven.isEmpty() || !factsF.okNonNil.isEmpty() || !factsF.trueNil.isEmpty() {
			t.Fatalf("f-only unescaped must leave true links empty under TOP representation: %+v", factsF)
		}
		factsFEsc := diffBoolOutcomeFacts(in, flowState{}, fOnly, true)
		if !factsFEsc.falseNil.has(p2) {
			t.Fatalf("f-only escaped normal diff missing p2: %+v", factsFEsc)
		}
		if factsFEsc.infeasibleTrue || factsFEsc.infeasibleFalse ||
			!factsFEsc.okProven.isEmpty() || !factsFEsc.okNonNil.isEmpty() || !factsFEsc.trueNil.isEmpty() {
			t.Fatalf("f-only escaped must skip infeasibleTrue and true links: %+v", factsFEsc)
		}

		// Case 3: both unreachable -> empty facts, no panic.
		factsBothUnreach := diffBoolOutcomeFacts(in, flowState{}, flowState{}, false)
		if factsBothUnreach.infeasibleTrue || factsBothUnreach.infeasibleFalse ||
			!factsBothUnreach.okNonNil.isEmpty() || !factsBothUnreach.okProven.isEmpty() ||
			!factsBothUnreach.falseNonNil.isEmpty() || !factsBothUnreach.falseProven.isEmpty() ||
			!factsBothUnreach.trueNil.isEmpty() || !factsBothUnreach.falseNil.isEmpty() {
			t.Fatalf("both-unreachable facts should be empty, got %+v", factsBothUnreach)
		}

		// Case 4: monotonicity of `missing := p == nil` across strong (hardProven) vs weak (Unknown) inputs.
		pkg := types.NewPackage("p", "p")
		bObj := types.NewVar(token.NoPos, pkg, "missing", types.Typ[types.Bool])

		strongIn := flowState{reachable: true}
		strongIn.setProvenNonNil(p0)
		strongFacts := diffBoolOutcomeFacts(strongIn, flowState{}, strongIn.clone(), false)
		strongOut := strongIn.clone()
		if strongFacts.infeasibleTrue {
			strongOut.setInfeasibleTrueBool(bObj)
		} else {
			strongOut.setProvenOkLinkSet(bObj, strongFacts.okProven)
			strongOut.setTrueNilLinkSet(bObj, strongFacts.trueNil)
		}
		if strongFacts.infeasibleFalse {
			strongOut.setInfeasibleFalseBool(bObj)
		} else {
			strongOut.setProvenFalseOkLinkSet(bObj, strongFacts.falseProven)
			strongOut.setFalseNilLinkSet(bObj, strongFacts.falseNil)
		}

		weakIn := flowState{reachable: true}
		weakT := flowState{reachable: true}
		weakT.knownNil.set(p0)
		weakF := flowState{reachable: true}
		weakF.setProvenNonNil(p0)
		weakFacts := diffBoolOutcomeFacts(weakIn, weakT, weakF, false)
		weakOut := meetFlowState(weakT, weakF)
		weakOut.setProvenOkLinkSet(bObj, weakFacts.okProven)
		weakOut.setProvenFalseOkLinkSet(bObj, weakFacts.falseProven)
		weakOut.setTrueNilLinkSet(bObj, weakFacts.trueNil)
		weakOut.setFalseNilLinkSet(bObj, weakFacts.falseNil)

		if joined := meetFlowState(strongOut, weakOut); !joined.equal(weakOut) {
			t.Fatalf("diffBoolOutcomeFacts violated monotonicity: meet(strongOut, weakOut) = %+v, want %+v", joined, weakOut)
		}

		// Case 5: withoutPolicyTrusted preserves unreachable/hard/knownNil/links and strips policyTrusted.
		if (flowState{}).withoutPolicyTrusted().reachable {
			t.Fatal("withoutPolicyTrusted on unreachable state must remain unreachable")
		}
		errObj := types.NewVar(token.NoPos, pkg, "err", types.Universe.Lookup("error").Type())
		ptIn := flowState{reachable: true}
		ptIn.setProvenNonNil(p0)
		ptIn.knownNil.set(p1)
		ptIn.setPolicyTrustedNonNil(p2)
		ptIn.addErrLink(errObj, p2)
		noSoft := ptIn.withoutPolicyTrusted()
		if !noSoft.isHardProvenNonNil(p0) || !noSoft.knownNil.has(p1) || noSoft.nonNil.has(p2) || !noSoft.policyTrusted.isEmpty() || !noSoft.errLinks[errObj].has(p2) {
			t.Fatalf("withoutPolicyTrusted corrupted state: %+v", noSoft)
		}
		tNoSoft, fNoSoft := noSoft.clone(), noSoft.clone()
		tNoSoft.promoteErrLink(errObj)
		softLinkFacts := diffBoolOutcomeFacts(noSoft, tNoSoft, fNoSoft, false)
		if !softLinkFacts.okNonNil.has(p2) || !softLinkFacts.falseNonNil.isEmpty() {
			t.Fatalf("stripped-soft diff for err == nil missed err-linked p2: %+v", softLinkFacts)
		}
		unrelatedFacts := diffBoolOutcomeFacts(noSoft, noSoft.clone(), noSoft.clone(), false)
		if !unrelatedFacts.okNonNil.isEmpty() || !unrelatedFacts.falseNonNil.isEmpty() {
			t.Fatalf("stripped-soft diff for unrelated bool must be empty: %+v", unrelatedFacts)
		}
	})

	t.Run("applyPointerAssign hard-source and knownNil monotonicity", func(t *testing.T) {
		const src = `package ptrassignmono

type S struct{ X int }

func copyPtr(p, q *S, b bool) {
	q = p
	_ = q
	_ = b
}
`
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, "ptrassignmono.go", src, 0)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		info := &types.Info{
			Types:      make(map[ast.Expr]types.TypeAndValue),
			Defs:       make(map[*ast.Ident]types.Object),
			Uses:       make(map[*ast.Ident]types.Object),
			Implicits:  make(map[ast.Node]types.Object),
			Selections: make(map[*ast.SelectorExpr]*types.Selection),
			Scopes:     make(map[ast.Node]*types.Scope),
		}
		conf := types.Config{}
		if _, err := conf.Check("ptrassignmono", fset, []*ast.File{file}, info); err != nil {
			t.Fatalf("typecheck failed: %v", err)
		}
		var fn *ast.FuncDecl
		for _, d := range file.Decls {
			if fdecl, ok := d.(*ast.FuncDecl); ok && fdecl.Name.Name == "copyPtr" {
				fn = fdecl
				break
			}
		}
		if fn == nil || fn.Body == nil {
			t.Fatal("copyPtr function declaration not found")
		}
		assignStmt := fn.Body.List[0].(*ast.AssignStmt)
		rhs := assignStmt.Rhs[0]

		flow := newFuncFlow(nil, info, DefaultConfig(), nil, nil, false, nil)
		flow.prescan(fn.Body)

		pObj := info.Defs[fn.Type.Params.List[0].Names[0]]
		qObj := info.Defs[fn.Type.Params.List[0].Names[1]]
		bObj := info.Defs[fn.Type.Params.List[1].Names[0]]
		pPID, okP := flow.paths.lookupVar(pObj)
		qPID, okQ := flow.paths.lookupVar(qObj)
		if !okP || !okQ {
			t.Fatalf("expected p and q interned, got okP=%v okQ=%v", okP, okQ)
		}

		// Hard-proven source with trueNilLinks[b]={p} vs weaker Unknown source with trueNilLinks[b]={p}.
		var pSet bitSet
		pSet.set(pPID)
		strongIn := flowState{reachable: true}
		strongIn.setProvenNonNil(pPID)
		strongIn.setTrueNilLinkSet(bObj, pSet)
		strongIn.setFalseNilLinkSet(bObj, pSet)

		weakIn := flowState{reachable: true}
		weakIn.setTrueNilLinkSet(bObj, pSet)
		weakIn.setFalseNilLinkSet(bObj, pSet)

		for _, hardOnly := range []bool{true, false} {
			ec := &evalCtx{hardOnly: hardOnly}
			strongOut := strongIn.clone()
			weakOut := weakIn.clone()
			flow.applyPointerAssign(qPID, rhs, strongIn, map[types.Object]bool{qObj: true}, nil, &strongOut, ec)
			flow.applyPointerAssign(qPID, rhs, weakIn, map[types.Object]bool{qObj: true}, nil, &weakOut, ec)

			if !strongOut.trueNilLinks[bObj].has(qPID) || !strongOut.falseNilLinks[bObj].has(qPID) {
				t.Fatalf("hardOnly=%v: hard-proven applyPointerAssign dropped nil links on q: %+v", hardOnly, strongOut)
			}
			if joined := meetFlowState(strongOut, weakOut); !joined.equal(weakOut) {
				t.Fatalf("hardOnly=%v: applyPointerAssign violated monotonicity: meet=%+v want=%+v", hardOnly, joined, weakOut)
			}
		}

		// KnownNil source with provenOkLinks[b]={p} vs weaker Unknown source with provenOkLinks[b]={p}.
		knIn := flowState{reachable: true}
		knIn.knownNil.set(pPID)
		knIn.setProvenOkLinkSet(bObj, pSet)
		knIn.setOkLinkSet(bObj, pSet)

		unkOkIn := flowState{reachable: true}
		unkOkIn.setProvenOkLinkSet(bObj, pSet)
		unkOkIn.setOkLinkSet(bObj, pSet)

		ec := &evalCtx{hardOnly: false}
		knOut := knIn.clone()
		unkOkOut := unkOkIn.clone()
		flow.applyPointerAssign(qPID, rhs, knIn, map[types.Object]bool{qObj: true}, nil, &knOut, ec)
		flow.applyPointerAssign(qPID, rhs, unkOkIn, map[types.Object]bool{qObj: true}, nil, &unkOkOut, ec)
		if !knOut.provenOkLinks[bObj].has(qPID) || !knOut.okLinks[bObj].has(qPID) {
			t.Fatalf("knownNil applyPointerAssign dropped ok links on q: %+v", knOut)
		}
		if joined := meetFlowState(knOut, unkOkOut); !joined.equal(unkOkOut) {
			t.Fatalf("knownNil applyPointerAssign violated monotonicity: meet=%+v want=%+v", joined, unkOkOut)
		}
	})

	t.Run("prescan and collectFuncLitTree skip struct fields", func(t *testing.T) {
		const src = `package fieldtest

type Elem struct{ V int }

type Big struct {
	F1  *Elem
	F2  *Elem
	F3  *Elem
	F4  *Elem
	F5  *Elem
	F6  *Elem
	F7  *Elem
	F8  *Elem
	F9  *Elem
	F10 *Elem
	F11 *Elem
	F12 *Elem
	Flag bool
}

func useManyFields(s *Big, p *Elem) {
	type LocalStruct struct {
		L1 *Elem
		L2 *Elem
	}
	b := Big{
		F1: p, F2: p, F3: p, F4: p,
		F5: p, F6: p, F7: p, F8: p,
		F9: p, F10: p, F11: p, F12: p,
	}
	_ = LocalStruct{L1: p, L2: s.F1}
	_, _, _, _, _, _ = s.F1, s.F2, s.F3, s.F4, s.F5, s.F6
	_, _, _, _, _, _ = b.F7, b.F8, b.F9, b.F10, b.F11, b.F12
	_ = b.Flag
	func() {
		q := s.F1
		_ = q
		_ = Big{F1: p, F2: s.F2, F3: s.F3}
		_ = s.F4
		_ = s.Flag
	}()
	switch s.F1 {
	case nil:
	}
}
`
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, "fieldtest.go", src, 0)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		info := &types.Info{
			Types:      make(map[ast.Expr]types.TypeAndValue),
			Defs:       make(map[*ast.Ident]types.Object),
			Uses:       make(map[*ast.Ident]types.Object),
			Implicits:  make(map[ast.Node]types.Object),
			Selections: make(map[*ast.SelectorExpr]*types.Selection),
			Scopes:     make(map[ast.Node]*types.Scope),
		}
		conf := types.Config{}
		if _, err := conf.Check("fieldtest", fset, []*ast.File{file}, info); err != nil {
			t.Fatalf("typecheck failed: %v", err)
		}

		var targetFn *ast.FuncDecl
		for _, decl := range file.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && fn.Name.Name == "useManyFields" {
				targetFn = fn
				break
			}
		}
		if targetFn == nil {
			t.Fatal("useManyFields not found")
		}

		flow := newFuncFlow(nil, info, DefaultConfig(), nil, nil, false, nil)
		flow.prescan(targetFn.Body)

		// Only the actual pointer variables `s` and `p` (outer scope) should be
		// interned in flow.paths; none of F1..F12, L1..L2, or closure-local q!
		if got := len(flow.paths.objs); got != 2 {
			names := make([]string, 0, got)
			for _, obj := range flow.paths.objs {
				names = append(names, obj.Name())
			}
			t.Fatalf("len(flow.paths.objs) = %d (%v), want 2 ([s p])", got, names)
		}
		seen := make(map[string]bool, len(flow.paths.objs))
		for _, obj := range flow.paths.objs {
			v, ok := obj.(*types.Var)
			if !ok {
				t.Fatalf("interned non-var object %T (%v)", obj, obj)
			}
			if v.IsField() {
				t.Fatalf("struct field %q was unexpectedly interned into flow.paths", v.Name())
			}
			seen[v.Name()] = true
		}
		if !seen["s"] || !seen["p"] {
			t.Fatalf("flow.paths missing expected pointer vars s/p: %v", seen)
		}
		for obj := range flow.usedVars {
			if v, ok := obj.(*types.Var); ok && v.IsField() {
				t.Fatalf("struct field %q was unexpectedly added to flow.usedVars", v.Name())
			}
		}

		// Verify isPointerIdent and isFlowTrackedMutObj directly reject struct fields.
		checkedFieldIdents := 0
		ast.Inspect(targetFn.Body, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			if v, ok := info.ObjectOf(id).(*types.Var); ok && v.IsField() {
				checkedFieldIdents++
				if isPointerIdent(info, id) {
					t.Errorf("isPointerIdent returned true for struct field %q", id.Name)
				}
				if isFlowTrackedMutObj(v) {
					t.Errorf("isFlowTrackedMutObj returned true for struct field %q", v.Name())
				}
			}
			return true
		})
		if checkedFieldIdents < 20 {
			t.Fatalf("expected >=20 struct field idents checked, got %d", checkedFieldIdents)
		}
	})
}

func TestNamedReturnDeferLinksAndMonotoneMeet(t *testing.T) {
	files := map[string]string{
		"review10/review10.go": `package review10

import "log"

type T struct {
	X int
	Y int
}

func open() (*T, error) { return &T{}, nil }
func lookup() *T        { return nil }

// --- Fix #1 (HIGH): Result-bearing return assigns named results before defers run ---

func namedReturnNilOverridesNonNil(o *T, c bool) {
	if o == nil {
		return
	}
	func() (r *T) {
		defer func() {
			if r == nil {
				o = nil
			}
		}()
		r = &T{}
		if c {
			return nil
		}
		return r
	}()
	_ = o.X // want "unguarded (use of (pointer|path)|write to map) \"o\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func namedReturnNonNilOverridesZeroKnownNil(o *T) {
	if o == nil {
		return
	}
	func() (r *T) {
		defer func() {
			if r != nil {
				o = nil
			}
		}()
		return &T{}
	}()
	_ = o.X // want "unguarded (use of (pointer|path)|write to map) \"o\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func namedReturnMultiValueCallOverridesNonNil(o *T) {
	if o == nil {
		return
	}
	func() (r *T, err error) {
		defer func() {
			if r == nil {
				o = nil
			}
		}()
		r = &T{}
		return open()
	}()
	_ = o.X // want "unguarded (use of (pointer|path)|write to map) \"o\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func namedReturnMultiValueCallTransfersErrLink(o *T) {
	if o == nil {
		return
	}
	func() (r *T, err error) {
		defer func() {
			if err == nil {
				o = r
			}
		}()
		return open()
	}()
	_ = o.X
}

func namedReturnBareAndBlankControls(o1, o2, o3 *T) {
	// Bare return preserves r = &T{} (hardProvenNonNil) -> defer branch r == nil is dead -> 0.
	if o1 == nil {
		return
	}
	func() (r *T) {
		defer func() {
			if r == nil {
				o1 = nil
			}
		}()
		r = &T{}
		return
	}()
	_ = o1.X

	// Bare return preserves zero-initialized r (knownNil) -> defer branch r != nil is dead -> 0.
	if o2 == nil {
		return
	}
	func() (r *T) {
		defer func() {
			if r != nil {
				o2 = nil
			}
		}()
		return
	}()
	_ = o2.X

	// Blank named results handle both 1-to-1 and multi-value returns cleanly.
	if o3 == nil {
		return
	}
	func() (_ *T, err error) {
		return open()
	}()
	func() (r *T, _ error) {
		defer func() {
			if r == nil {
				o3 = nil
			}
		}()
		r = &T{}
		return open()
	}()
	_ = o3.X // want "unguarded (use of (pointer|path)|write to map) \"o3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- Fix #2 (MEDIUM): Deferred IIFE params do NOT inherit registration-time links ---

func deferParamOkReassignedAfterDefer() {
	out := &T{}
	func() {
		res := lookup()
		ok := res != nil
		defer func(x *T) {
			if ok {
				out = x
			}
		}(res)
		ok = true
	}()
	_ = out.X // want "unguarded (use of (pointer|path)|write to map) \"out\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func deferParamErrReassignedAfterDefer() {
	out := &T{}
	func() {
		res, err := open()
		defer func(x *T) {
			if err == nil {
				out = x
			}
		}(res)
		err = nil
	}()
	_ = out.X // want "unguarded use of (pointer|non-stable expression) \"out\""
}

func deferParamValueFactPreservedAndSyncIIFEKeepsLinks() {
	// Positive control: registration-time hardProvenNonNil value fact IS preserved on deferred param.
	var out1 *T
	func() {
		p := &T{}
		defer func(x *T) {
			out1 = x
		}(p)
		p = nil
	}()
	_ = out1.X

	// Positive control: deferred param hardProvenNonNil prunes impossible x == nil inside defer.
	out2 := &T{}
	func() {
		p := &T{}
		defer func(x *T) {
			if x == nil {
				out2 = nil
			}
		}(p)
		p = nil
	}()
	_ = out2.X

	// Positive control: non-deferred synchronous IIFE STILL copies companion ok/err links.
	res1 := lookup()
	ok1 := res1 != nil
	func(x *T) {
		if ok1 {
			_ = x.X
		}
	}(res1)

	res2, err2 := open()
	func(x *T) {
		if err2 == nil {
			_ = x.X
		}
	}(res2)
}

// --- Fix #3 (MEDIUM): [R-JOIN] positive link join with frozen hardProvenNonNil & zero subtraction ---

func errLinkKeptAcrossHardProvenBranchAndNilCheck(c bool) error {
	res, err := open()
	if err != nil {
		return err
	}
	if c {
		res = &T{}
	}
	if res == nil {
		log.Print()
	}
	if err != nil {
		return err
	}
	_ = res.X
	return nil
}

func errLinkKeptAcrossLoopAndNilCheck(c bool, d func() bool) error {
	res, err := open()
	if err != nil {
		return err
	}
	if c {
		log.Print()
	}
	for d() {
		if res == nil {
			log.Print()
		}
		if err != nil {
			return err
		}
		_ = res.X
		res, err = open()
	}
	return nil
}

func errLinkKeptAcrossHardProvenBranchAndLoop(c bool, d func() bool) error {
	res, err := open()
	if err != nil {
		return err
	}
	if c {
		res = &T{}
	}
	for d() {
		if res == nil {
			log.Print()
		}
		if err != nil {
			return err
		}
		_ = res.X
		res, err = open()
	}
	return nil
}
`,
	}
	runFlowPackageBothModes(t, files, "review10")
}

func TestBoolLinkMonotonicityAndEscapedVacuousLinks(t *testing.T) {
	files := map[string]string{
		"review11/review11.go": `package review11

import "log"

type S struct{ X int }
type Config struct{ Host string }

func open() (*S, error) { return &S{}, nil }
func lookup() *S        { return nil }
func idInt(n int) int   { return n }
func sideEffect() int   { return 0 }

var loaded bool
var savedBool *bool

func load()          { loaded = true }
func loadFalse()     { loaded = false }
func loadInt() int   { loaded = true; return 1 }
func takeBool(b *bool) { savedBool = b }

// --- Fix #1: Soft bool-link differential strips policyTrusted for Phase 1b monotonicity ---

// Exact locked F1-17 loop: res is already policyTrusted on iter 1, Unknown with
// (res, err) link on iter 2 -> ok := err == nil must keep okLinks[ok]={res} on
// both iterations so the merge after if c preserves okLinks[ok].
func f117BoolAssignErrEqNilLoop(c bool, d func() bool) error {
	res, err := open()
	if err != nil {
		return err
	}
	for d() {
		ok := err == nil
		if c {
			log.Print()
		}
		if ok {
			_ = res.X
		}
		res, err = open()
	}
	return nil
}

// Mirrored polarity: hasErr := err != nil preserves falseOkLinks[hasErr]={res}.
func f117BoolAssignErrNeqNilLoop(c bool, d func() bool) error {
	res, err := open()
	if err != nil {
		return err
	}
	for d() {
		hasErr := err != nil
		if c {
			log.Print()
		}
		if !hasErr {
			_ = res.X
		}
		res, err = open()
	}
	return nil
}

// Phased sibling-call & Phase-2 condEq paths with non-empty policyTrusted.
func f117PhasedBoolAssignAndCondEq(c bool, d func() bool) error {
	res, err := open()
	if err != nil {
		return err
	}
	for d() {
		ok, _ := err == nil, sideEffect()
		flag := idInt(1) == 0
		_ = flag
		if c {
			log.Print()
		}
		if ok {
			_ = res.X
		}
		res, err = open()
	}
	return nil
}

// Negative control: unrelated bool flag := x > 0 MUST NOT revive revoked trust.
func unrelatedBoolDoesNotReviveRevokedTrust(x int) error {
	res, err := open()
	if err != nil {
		return err
	}
	flag := x > 0
	if res == nil {
		log.Print()
	}
	if flag {
		_ = res.X // want "unguarded (use of (pointer|path)|write to map) \"res\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	return nil
}

// --- Fix #2: Never record vacuous infeasible-outcome links on escaped bools ---

func escapedPkgBoolFalseVacuousLink(c bool) {
	var cfg *Config
	loaded = false
	load()
	if c {
		cfg = &Config{}
	}
	if loaded {
		_ = cfg.Host // want "unguarded use of (pointer|non-stable expression) \"cfg\""
	}
}

func escapedPkgBoolTrueMirroredVacuousLink(c bool) {
	var cfg *Config
	loaded = true
	loadFalse()
	if c {
		cfg = &Config{}
	}
	if !loaded {
		_ = cfg.Host // want "unguarded use of (pointer|non-stable expression) \"cfg\""
	}
}

func escapedAddrTakenLocalBoolVacuousLink(c bool) {
	var cfg *Config
	var localLoaded bool
	takeBool(&localLoaded)
	localLoaded = false
	load()
	if c {
		cfg = &Config{}
	}
	if localLoaded {
		_ = cfg.Host // want "unguarded use of (pointer|non-stable expression) \"cfg\""
	}
}

func escapedClosureMutatedLocalBoolVacuousLink(c bool) {
	var cfg *Config
	localLoaded := false
	f := func() { localLoaded = true }
	f()
	if c {
		cfg = &Config{}
	}
	if localLoaded {
		_ = cfg.Host // want "unguarded use of (pointer|non-stable expression) \"cfg\""
	}
}

func escapedSiblingCallParallelAssignVacuousLink(c bool) {
	var cfg *Config
	loaded, _ = false, loadInt()
	if c {
		cfg = &Config{}
	}
	if loaded {
		_ = cfg.Host // want "unguarded use of (pointer|non-stable expression) \"cfg\""
	}
}

// Positive control: unescaped local bool vacuous link stays intact -> 0 diagnostics.
func unescapedLocalBoolVacuousLinkStillClean() {
	p := &S{}
	missing := p == nil
	if missing {
		p = lookup()
	}
	_ = p.X
}
`,
	}
	runFlowPackageBothModes(t, files, "review11")
}

func TestCgoReturnDoesNotClobberEnclosingNamedResults(t *testing.T) {
	fset := token.NewFileSet()
	cgoFile, err := parser.ParseFile(fset, "namedret.cgo1.go", `// Code generated by cmd/cgo; DO NOT EDIT.

package cgoret

type CData struct{ V int }
type Handle struct {
	ptr   *CData
	ready bool
}

func _cgoCheckPointer(any, any) {}
func _Cfunc_open(int) int       { return 0 }
func _Cfunc_use(*CData) int     { return 0 }
func _C2func_open(int) (*CData, error) {
	return &CData{}, nil
}

//line namedret.go:10
func cgoSingleReturnPreservesNamedResult(n int) (h *Handle, err error) {
	h = &Handle{}
	rc := func() int {
		var _cgo0 = n
		_cgoCheckPointer(_cgo0, nil)
		return _Cfunc_open(_cgo0)
	}()
	_ = rc
	h.ready = true
	return h, nil
}

//line namedret.go:30
func cgoTwoResultPreservesNamedResult(n int) (h *Handle, err error) {
	h = &Handle{}
	_, _ = func() (*CData, error) {
		_cgo0 := n
		_cgoCheckPointer(_cgo0, nil)
		return _C2func_open(_cgo0)
	}()
	h.ready = true
	return h, nil
}

//line namedret.go:50
func cgoTwoResultNoBogusErrLink(n int) (h *Handle, err error) {
	_, _ = func() (*CData, error) {
		_cgo0 := n
		_cgoCheckPointer(_cgo0, nil)
		return _C2func_open(_cgo0)
	}()
	if err != nil {
		return nil, err
	}
	h.ready = true
	return h, nil
}

//line namedret.go:70
func CgoReturnExprDerefUnguarded(p *Handle) (h *Handle, err error) {
	h = &Handle{}
	_ = func(_cgo0 int) int {
		return _Cfunc_use(p.ptr)
	}(0)
	h.ready = true
	return h, nil
}

//line namedret.go:90
func cgoReturnExprDerefGuarded(p *Handle) (h *Handle, err error) {
	if p == nil {
		return nil, nil
	}
	h = &Handle{}
	_ = func(_cgo0 int) int {
		return _Cfunc_use(p.ptr)
	}(0)
	h.ready = true
	return h, nil
}
`, parser.ParseComments)
	if err != nil {
		t.Fatalf("parse namedret.cgo1.go: %v", err)
	}
	if !ast.IsGenerated(cgoFile) {
		t.Fatal("expected namedret.cgo1.go to satisfy ast.IsGenerated")
	}

	files := []*ast.File{cgoFile}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	pkg, err := (&types.Config{}).Check("cgoret", fset, files, info)
	if err != nil {
		t.Fatalf("type-check cgoret: %v", err)
	}

	for _, strict := range []bool{false, true} {
		a := NewAnalyzer(Config{Strict: strict})
		var got []analysis.Diagnostic
		pass := &analysis.Pass{
			Analyzer:  a,
			Fset:      fset,
			Files:     files,
			Pkg:       pkg,
			TypesInfo: info,
			ResultOf: map[*analysis.Analyzer]any{
				inspect.Analyzer: inspector.New(files),
			},
			Report: func(d analysis.Diagnostic) {
				got = append(got, d)
			},
		}
		if _, err := a.Run(pass); err != nil {
			t.Fatalf("Analyzer.Run(strict=%v): %v", strict, err)
		}
		wantLines := []int{59, 73}
		if len(got) != len(wantLines) {
			t.Fatalf("strict=%v: got %d diagnostics, want %d: %+v", strict, len(got), len(wantLines), got)
		}
		for i, wantLine := range wantLines {
			posn := fset.Position(got[i].Pos)
			if posn.Filename != "namedret.go" || posn.Line != wantLine {
				t.Errorf("strict=%v diag[%d] pos = %s:%d, want namedret.go:%d (%q)",
					strict, i, posn.Filename, posn.Line, wantLine, got[i].Message)
			}
			if got[i].Category != CategoryUnguardedPointer {
				t.Errorf("strict=%v diag[%d] category = %q, want %q", strict, i, got[i].Category, CategoryUnguardedPointer)
			}
		}
	}
}

func TestIIFESummaryGateMonotoneLinksAndCompanionForwarding(t *testing.T) {
	files := map[string]string{
		"review11/review11.go": `package review11

type S struct{ X int }

func getPtr() *S           { return &S{} }
func lookup() *S           { return &S{} }
func lookupBool() (*S, bool) { return &S{}, true }
func open() (*S, error)    { return &S{}, nil }
func keep(_ **S)           {}
func computeN() int        { return 1 }

// Item 1: getIIFEEntry shares needsFlowInsensitiveSummary() with checkFuncWithCache
// (including len(hasNilCheck) > 0) for full inline vs IIFE NG001/NG004 parity.

func item1InlineParityTwins(p1, p2, p3, p4, p5 *S) {
	// Twin 1a (IIFE): closure mutating p between use and nil-check -> NG001.
	reset1 := func() { p1 = getPtr() }
	func() {
		_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""
		reset1()
		if p1 == nil {
			return
		}
	}()

	// Twin 1b (inline parity): same pattern outside IIFE -> NG001.
	reset2 := func() { p2 = getPtr() }
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
	reset2()
	if p2 == nil {
		return
	}

	// Twin 2a (IIFE, local qq := &q): exact non-aliasing *qq = nil between use and
	// nil-check on address-taken p3 -> NG004 (matching inline parity).
	keep(&p3)
	func() {
		var q *S
		_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		qq := &q
		*qq = nil
		if p3 == nil {
			return
		}
	}()

	// Twin 2b (IIFE, outer qq := &q): exact non-aliasing outer *qq = nil inside IIFE -> NG004.
	keep(&p4)
	var q4 *S
	qq4 := &q4
	func() {
		_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		*qq4 = nil
		if p4 == nil {
			return
		}
	}()

	// Twin 2c (inline parity): same pattern outside IIFE -> NG004.
	keep(&p5)
	var q5 *S
	_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	qq5 := &q5
	*qq5 = nil
	if p5 == nil {
		return
	}
}

// Item 2: clearKnownNilOnPossibleNonNilWrite preserves provenOkLinks /
// provenFalseOkLinks so Phase 1a stays monotone across loop back-edges.

func item2MonotoneLoopProvenOk(xs []int, other *S) {
	var p *S
	set := func() { p = &S{} }
	for range xs {
		ok := p != nil
		set()
		if ok {
			if p == nil {
				_ = other.X
			}
		}
		p = lookup()
	}

	// Inline control starting from Unknown: identical 0 diagnostics.
	p2 := lookup()
	set2 := func() { p2 = &S{} }
	for range xs {
		ok2 := p2 != nil
		set2()
		if ok2 {
			if p2 == nil {
				_ = other.X
			}
		}
		p2 = lookup()
	}

	// Dual provenFalseOkLinks variant: ok := p == nil -> !ok proves p != nil across set().
	var p3 *S
	set3 := func() { p3 = &S{} }
	for range xs {
		isNil := p3 == nil
		set3()
		if !isNil {
			if p3 == nil {
				_ = other.X
			}
		}
		p3 = lookup()
	}
}

// Item 3: bindIIFEParams links multi-return forwarded calls and 1-to-1
// error/bool companion parameters on direct synchronous (non-deferred) IIFEs.

func item3IIFECompanionForwarding(other *S) {
	// 3a. Multi-return forwarded (res *S, err error) call -> 0 diagnostics.
	func(res *S, err error) {
		if err != nil {
			return
		}
		_ = res.X
	}(open())

	// 3a negative controls: unchecked forwarded error return, blank error param,
	// and non-AsType (*S, bool) forwarded call must still report NG001.
	func(res *S, err error) {
		_ = res.X // want "unguarded use of (pointer|non-stable expression) \"res\""
		_ = err
	}(open())

	func(res *S, _ error) {
		_ = res.X // want "unguarded use of (pointer|non-stable expression) \"res\""
	}(open())

	func(res *S, ok bool) {
		if ok {
			_ = res.X // want "unguarded use of (pointer|non-stable expression) \"res\""
		}
	}(lookupBool())

	// 3b. 1-to-1 (res, err) arguments -> 0 diagnostics.
	res1, err1 := open()
	func(r *S, e error) {
		if e != nil {
			return
		}
		_ = r.X
	}(res1, err1)

	// 3b shadowed parameter names (res, err) -> 0 diagnostics.
	res2, err2 := open()
	func(res2 *S, err2 error) {
		if err2 != nil {
			return
		}
		_ = res2.X
	}(res2, err2)

	// 3b captured pointer with passed error parameter -> 0 diagnostics.
	res3, err3 := open()
	func(e error) {
		if e != nil {
			return
		}
		_ = res3.X
	}(err3)

	// 3b pointer parameter with captured outer error (preserved existing behavior) -> 0 diagnostics.
	res4, err4 := open()
	func(r *S) {
		if err4 != nil {
			return
		}
		_ = r.X
	}(res4)

	// 3b unmutated sibling call arg preserves link -> 0 diagnostics.
	res5, err5 := open()
	func(r *S, e error, n int) {
		if e != nil {
			return
		}
		_ = r.X + n
	}(res5, err5, computeN())

	// 3b mutated sibling arg strips link -> NG001.
	var res6 *S
	var err6 error
	func(r *S, e error, _ int) {
		if e != nil {
			return
		}
		_ = r.X // want "unguarded use of (pointer|non-stable expression) \"r\""
	}(res6, err6, func() int { res6, err6 = open(); return 0 }())

	// 3c. 1-to-1 (res, ok) bool arguments -> 0 diagnostics + dead branch pruning + !k NG004.
	res7 := lookup()
	ok7 := res7 != nil
	func(r *S, k bool) {
		if k {
			_ = r.X
			if r == nil {
				_ = other.X
			}
		} else {
			_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}(res7, ok7)

	// 3c negated bool arg (!missing) -> 0 diagnostics.
	res8 := lookup()
	missing8 := res8 == nil
	func(r *S, k bool) {
		if k {
			_ = r.X
		}
	}(res8, !missing8)

	// 3c captured pointer with passed bool param -> 0 diagnostics.
	res9 := lookup()
	ok9 := res9 != nil
	func(k bool) {
		if k {
			_ = res9.X
		}
	}(ok9)

	// 3c mutated bool sibling arg strips link -> NG001.
	var res10 *S
	var ok10 bool
	func(r *S, k bool, _ int) {
		if k {
			_ = r.X // want "unguarded use of (pointer|non-stable expression) \"r\""
		}
	}(res10, ok10, func() int { res10 = lookup(); ok10 = res10 != nil; return 0 }())

	// 3d. Negative controls: deferred IIFE strictly strips companion links!
	resD1, errD1 := open()
	var outD1 *S
	func() {
		defer func(r *S, e error) {
			if e == nil {
				outD1 = r
			}
		}(resD1, errD1)
		errD1 = nil
	}()
	_ = outD1.X // want "unguarded use of (pointer|non-stable expression) \"outD1\""

	resD2, errD2 := open()
	var outD2 *S
	if outD2 != nil {
		_ = outD2.X
	}
	func() {
		defer func(r *S, e error) {
			if e == nil {
				outD2 = r
			}
		}(resD2, errD2)
		errD2 = nil
	}()
	_ = outD2.X // want "unguarded (use of (pointer|path)|write to map) \"outD2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	resD3 := lookup()
	okD3 := resD3 != nil
	var outD3 *S
	func() {
		defer func(r *S, k bool) {
			if k {
				outD3 = r
			}
		}(resD3, okD3)
		okD3 = true
	}()
	_ = outD3.X // want "unguarded (use of (pointer|path)|write to map) \"outD3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	var outD4 *S
	func() {
		defer func(r *S, e error) {
			if e == nil {
				outD4 = r
			}
		}(open())
	}()
	_ = outD4.X // want "unguarded use of (pointer|non-stable expression) \"outD4\""
}
`,
	}
	runFlowPackageBothModes(t, files, "review11")
}

func TestFlowSoftBoolUnionInfeasibleBoolsAndSyncIIFEMaskDeterminism(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func True(_ TestingT, _ bool, _ ...any) bool { return true }
`,
		"review12/review12.go": `package review12

import (
	"log"
	"testing"

	"github.com/stretchr/testify/assert"
)

type S struct{ X int }

var (
	pkgLoaded bool
	pkgReady  bool
)

func open() (*S, error) { return &S{}, nil }
func lookup() *S        { return nil }
func next() *S          { return nil }
func sideEffect() int   { return 1 }
func opaque()           {}
func mutateBool(_ *bool) {}

// Item 1: mergePolicyStrippedSoftFacts unions (never overwrites!) policy-trusted
// pointer-equality bool differentials with stripped soft differentials.

func item1SoftBoolUnionDirectAndPhased(p, p2, p3, p4, p5, p6 *S) {
	res, err := open()
	if err != nil {
		return
	}
	ok := p == res
	if ok {
		_ = p.X
	}
	if !ok {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
	}

	// Negated equality (!=) preserves falseNonNil transfer.
	neq := p2 != res
	if !neq {
		_ = p2.X
	}
	if neq {
		_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
	}

	// Phased sibling-call variant (evalAssignOperandsPhased -> evalBoolAssignRHS).
	okPhased, _ := p3 == res, sideEffect()
	if okPhased {
		_ = p3.X
	}

	// Phased sequenced-equality variant (evalAssignOperandsPhased -> condEq + mergePolicyStrippedSoftFacts).
	okSeqEq, _ := (p4 == res) == (true && true), sideEffect()
	if okSeqEq {
		_ = p4.X
	}

	// Phased negated equality variant.
	neqPhased, _ := (p5 != res) == (true || false), sideEffect()
	if !neqPhased {
		_ = p5.X
	}

	// Policy-trusted transfer via ok := p6 == res stays PolicyTrusted (explicit nil check revokes it -> NG004).
	okRev := p6 == res
	if okRev {
		if p6 == nil {
			_ = p6.X // want "unguarded (use of (pointer|path)|write to map) \"p6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Stripped soft differential still preserves monotone err == nil link for already-trusted res.
	res2, err2 := open()
	if err2 != nil {
		return
	}
	errOk := err2 == nil
	if errOk {
		_ = res2.X
	}
}

// Item 2: infeasibleTrueBools / infeasibleFalseBools TOP representation for
// unescaped bools preserves multi-pointer compound && / || guards across loops,
// bool copy/negation, and IIFEs while keeping escaped bools sound.

func item2CompoundAndLoopWithDiamond(p, other *S, cond func() bool, c bool) {
	var q *S
	for cond() {
		ok := p != nil && q != nil
		if c {
			log.Print()
		}
		if ok {
			if p == nil {
				_ = other.X
			}
			if q == nil {
				_ = other.X
			}
		}
		q = lookup()
	}
}

func item2CompoundAndLoopWithoutDiamond(p, other *S, cond func() bool) {
	var q *S
	for cond() {
		ok := p != nil && q != nil
		if ok {
			if p == nil {
				_ = other.X
			}
			if q == nil {
				_ = other.X
			}
		}
		q = lookup()
	}
}

func item2CompoundOrLoopWithDiamond(q, other *S, cond func() bool, c bool) {
	var p *S
	for cond() {
		bad := p == nil || q == nil
		if c {
			log.Print()
		}
		if !bad {
			if p == nil {
				_ = other.X
			}
			if q == nil {
				_ = other.X
			}
		}
		p = lookup()
	}
}

func item2CompoundOrLoopWithoutDiamond(q, other *S, cond func() bool) {
	var p *S
	for cond() {
		bad := p == nil || q == nil
		if !bad {
			if p == nil {
				_ = other.X
			}
			if q == nil {
				_ = other.X
			}
		}
		p = lookup()
	}
}

func item2BoolCopyNegationAndIIFEForwarding(p, other *S, cond func() bool, c bool) {
	// Bool copy and negation preserve/swap infeasibleTrueBools <-> infeasibleFalseBools across loop joins.
	var q *S
	for cond() {
		ok := p != nil && q != nil
		okCopy := ok
		notOk := !ok
		if c {
			log.Print()
		}
		if okCopy {
			if p == nil {
				_ = other.X
			}
		}
		if !notOk {
			if p == nil {
				_ = other.X
			}
		}
		q = lookup()
	}

	// Direct synchronous IIFE copies infeasibleTrueBools/infeasibleFalseBools (and swaps on !ok).
	alwaysFalse := false
	alwaysTrue := true
	func(k1, k2, k3, k4 bool) {
		if k1 {
			_ = other.X
		}
		if !k2 {
			_ = other.X
		}
		if !k3 {
			_ = other.X
		}
		if k4 {
			_ = other.X
		}
	}(alwaysFalse, !alwaysFalse, alwaysTrue, !alwaysTrue)

	// Deferred IIFE strictly strips infeasible bool forwarding on parameters -> NG004 (transferred prior check from p).
	var outD *S
	deferFlag := false
	func() {
		defer func(k bool) {
			if k {
				outD = p
			}
		}(deferFlag)
		outD = &S{}
	}()
	_ = outD.X // want "unguarded (use of (pointer|path)|write to map) \"outD\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func item2EscapedBoolNegativeControls(t *testing.T, p1, p2, p3, p4, p5, p6, p7 *S, cond bool) {
	// Closure-written escaped bool: loaded = false; load(); must NOT prune if loaded.
	loaded := false
	load := func() { loaded = true }
	load()
	if loaded {
		_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""
	}

	// Address-taken escaped bool: must NOT prune if addrFlag.
	addrFlag := false
	mutateBool(&addrFlag)
	if addrFlag {
		_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""
	}

	// Package-global escaped bools (both false and true): must NOT prune.
	pkgLoaded = false
	opaque()
	if pkgLoaded {
		_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""
	}
	pkgReady = true
	opaque()
	if !pkgReady {
		_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""
	}

	// Escaped outer bool written inside direct synchronous IIFE must remain escaped on exit.
	iifeEsc := false
	flip := func() { iifeEsc = true }
	func() { iifeEsc = false }()
	flip()
	if iifeEsc {
		_ = p5.X // want "unguarded use of (pointer|non-stable expression) \"p5\""
	}

	// Unsequenced parallel assignment mutating infeasible bool must NOT prune.
	bPar := false
	okPar, _ := bPar, func() int { bPar = true; return 0 }()
	if okPar {
		_ = p6.X // want "unguarded use of (pointer|non-stable expression) \"p6\""
	}

	// Testify post-arg mutating unsequenced infeasible bool must NOT prune.
	bTestify := false
	if assert.True(t, bTestify, func() string { bTestify = true; return "" }()) {
		_ = p7.X // want "unguarded use of (pointer|non-stable expression) \"p7\""
	}

	// Unchecked zero-value pointer + unrelated bool join must stay NG001 (not NG004).
	var zeroQ *S
	found := false
	if cond {
		found = true
	}
	if found {
		_ = zeroQ.X // want "unguarded use of (pointer|non-stable expression) \"zeroQ\""
	}
}

// Item 3: collectBlockWrittenVars includes outer captured variables directly
// written inside direct synchronous IIFEs (matching inline parity) while keeping
// stored, go, and defer closures excluded.

func item3SyncIIFELoopMaskTwinSyncIIFE(n1 *S) {
	// Twin 3a: direct synchronous IIFE writing n1 -> NG001 (matching inline).
	for {
		_ = n1.X // want "unguarded use of (pointer|non-stable expression) \"n1\""
		func() { n1 = next() }()
		if n1 == nil {
			return
		}
	}
}

func item3SyncIIFELoopMaskTwinInline(n2 *S) {
	// Twin 3b: inline parity -> NG001.
	for {
		_ = n2.X // want "unguarded use of (pointer|non-stable expression) \"n2\""
		n2 = next()
		if n2 == nil {
			return
		}
	}
}

func item3SyncIIFELoopMaskTwinNestedIIFE(n3 *S) {
	// Twin 3c: nested direct synchronous IIFE writing n3 -> NG001.
	for {
		_ = n3.X // want "unguarded use of (pointer|non-stable expression) \"n3\""
		func() {
			func() { n3 = next() }()
		}()
		if n3 == nil {
			return
		}
	}
}

func item3SyncIIFELoopMaskTwinRangeIIFE(n4 *S, items []*S) {
	// Twin 3d: range write to outer n4 inside direct synchronous IIFE -> NG001.
	for {
		_ = n4.X // want "unguarded use of (pointer|non-stable expression) \"n4\""
		func() {
			for _, n4 = range items {
			}
		}()
		if n4 == nil {
			return
		}
	}
}

func item3SyncIIFELoopMaskNegStoredClosure(n5 *S) {
	// Negative control 3e: stored closure writing n5 stays excluded -> NG004.
	update := func() { n5 = next() }
	for {
		_ = n5.X // want "unguarded (use of (pointer|path)|write to map) \"n5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		update()
		if n5 == nil {
			return
		}
	}
}

func item3SyncIIFELoopMaskNegGoClosure(n6 *S) {
	// Negative control 3f: goroutine closure (and go inside sync IIFE) writing n6 stays excluded -> NG004.
	for {
		_ = n6.X // want "unguarded (use of (pointer|path)|write to map) \"n6\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		go func() { n6 = next() }()
		func() {
			go func() { n6 = next() }()
		}()
		if n6 == nil {
			return
		}
	}
}

func item3SyncIIFELoopMaskNegDeferClosure(n7 *S) {
	// Negative control 3g: deferred closure (and defer inside sync IIFE) writing n7 stays excluded -> NG004.
	for {
		_ = n7.X // want "unguarded (use of (pointer|path)|write to map) \"n7\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		defer func() { n7 = next() }()
		func() {
			defer func() { n7 = next() }()
		}()
		if n7 == nil {
			return
		}
	}
}

func item3SyncIIFELoopMaskNegShadowedLocal(n8 *S) {
	// Negative control 3h: shadowed local n8 inside sync IIFE does not mask outer n8 -> NG004.
	for {
		_ = n8.X // want "unguarded (use of (pointer|path)|write to map) \"n8\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		func() {
			n8 := next()
			_ = n8
		}()
		if n8 == nil {
			return
		}
	}
}
`,
	}
	runFlowPackageBothModesDeterministic(t, files, "review12", 5)
}

func TestFlowNilLinkProvenanceRangeFuncExitsAndZeroVarBoolDeterminism(t *testing.T) {
	files := map[string]string{
		"review13/review13.go": `package review13

import "log"

type S struct{ X int }
type flagBool bool

func lookup() *S          { return nil }
func def() *S             { return nil }
func okItem(_ *S) bool    { return true }
func sideEffect() int     { return 1 }
func mutateBool(_ *bool)  {}

// --- Fix 1: Nil-link comparison provenance (no false NG004 from TOP-synthesized knownNil links) ---

func item1PlainVarAndFoundLoopStaysNG001(xs []*S) {
	var best *S
	found := false
	for _, x := range xs {
		if okItem(x) {
			best = x
			found = true
		}
	}
	if !found {
		best = def()
	}
	_ = best.X // want "unguarded use of (pointer|non-stable expression) \"best\""
}

func item1PlainNilBranchAndFoundStaysNG001(q *S, c bool) {
	found := false
	if c {
		q = nil
		found = true
	}
	if found {
		_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
	}
}

func item1CopiedAndNegatedPlainNilFlagStaysNG001(q1, q2 *S, c bool) {
	found := false
	if c {
		q1 = nil
		found = true
	}
	found2 := found
	if found2 {
		_ = q1.X // want "unguarded use of (pointer|non-stable expression) \"q1\""
	}

	found3 := false
	if c {
		q2 = nil
		found3 = true
	}
	notFound := !found3
	if !notFound {
		_ = q2.X // want "unguarded use of (pointer|non-stable expression) \"q2\""
	}
}

func item1IIFEPlainNilFlagStaysNG001(q *S, c bool) {
	found := false
	if c {
		q = nil
		found = true
	}
	func(r *S, k bool) {
		if k {
			_ = r.X // want "unguarded use of (pointer|non-stable expression) \"r\""
		}
	}(q, found)
}

func item1LoopMaskedPlainNilAfterPriorCheckStaysNG001(p *S, cond func() bool, c bool) {
	var found2 bool
	for cond() {
		if found2 {
			_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
		}
		p = lookup()
		if p == nil {
			log.Print()
		}
		p = lookup()
		found := false
		if c {
			p = nil
			found = true
		}
		found2 = found
	}
}

func item1RealNilComparePositiveControlsNG004(p1, p2, p3, p4, p5, p6 *S, cond func() bool, c bool) {
	// Direct comparison stored in bool -> NG004.
	missing1 := p1 == nil
	if missing1 {
		_ = p1.X // want "unguarded (use of (pointer|path)|write to map) \"p1\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Compound loop comparison with diamond -> NG004.
	var q *S
	for cond() {
		missing2 := p2 == nil && q == nil
		if c {
			log.Print()
		}
		if missing2 {
			_ = p2.X // want "unguarded (use of (pointer|path)|write to map) \"p2\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		q = lookup()
	}

	// Loop-carried real comparison across loop-masked priorNilCheck -> NG004.
	missing3 := false
	for cond() {
		if missing3 {
			_ = p3.X // want "unguarded (use of (pointer|path)|write to map) \"p3\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
		p3 = lookup()
		missing3 = p3 == nil
	}

	// Equality with known-nil local stored in bool -> NG004.
	var z *S
	missing4 := p4 == z
	if missing4 {
		_ = p4.X // want "unguarded (use of (pointer|path)|write to map) \"p4\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Phased sequenced equality with sibling call -> NG004.
	missing5, _ := (p5 == nil) == (true && true), sideEffect()
	if missing5 {
		_ = p5.X // want "unguarded (use of (pointer|path)|write to map) \"p5\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Real comparison forwarded through IIFE bool parameter -> NG004.
	missing6 := p6 == nil
	func(r *S, k bool) {
		if k {
			_ = r.X // want "unguarded (use of (pointer|path)|write to map) \"r\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}(p6, missing6)
}

// --- Fix 2: Range-over-func iterator exit effects on non-local exits ---

func item2LabeledBreakOuter(other *S, register func(func()), extSeq func(func() bool)) {
	var p *S
	seq := func(yield func() bool) {
		yield()
		p = nil
	}
outer:
	for {
		for range seq {
			p = &S{}
			break outer
		}
	}
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""

	// Escaped local demotion on break outer: if p2 == nil must NOT be pruned.
	var p2 *S
	register(func() { p2 = lookup() })
outer2:
	for {
		for range extSeq {
			p2 = &S{}
			break outer2
		}
	}
	if p2 == nil {
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}
}

func item2LabeledContinueOuter(cond func() bool, other *S, register func(func()), extSeq func(func() bool)) {
	p := &S{}
	seq := func(yield func() bool) {
		yield()
		p = nil
	}
outer:
	for cond() {
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
		for range seq {
			p = &S{}
			continue outer
		}
	}

	// Escaped local demotion on continue outer -> if p2 == nil not pruned -> NG001 on other.
	p2 := &S{}
	register(func() { p2 = lookup() })
outer2:
	for cond() {
		if p2 == nil {
			_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
		}
		for range extSeq {
			p2 = &S{}
			continue outer2
		}
	}
}

func item2GotoDoneAndIntraBodyControl(other *S) {
	var p *S
	seq := func(yield func() bool) {
		yield()
		p = nil
	}
	for range seq {
		p = &S{}
		goto done
	}
done:
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""

	// Forward nil-check search must stop at non-local range-over-func exit -> NG001 (not NG004).
	var pFwd *S
	seqFwd := func(yield func() bool) {
		yield()
		pFwd = nil
	}
	for range seqFwd {
		_ = pFwd.X // want "unguarded use of (pointer|non-stable expression) \"pFwd\""
		goto afterFwd
	}
afterFwd:
	if pFwd == nil {
		return
	}

	// Negative control: intra-body goto stays inside range-over-func -> 0 diagnostics.
	for range seq {
		q := &S{}
		goto inner
	inner:
		_ = q.X
		_ = other
	}
}

func item2ReturnInsideIIFEAndNestedRangeFuncs(cond func() bool) {
	// Return inside IIFE runs range-over-func post-yield exit before IIFE returns.
	var p *S
	seq := func(yield func() bool) {
		yield()
		p = nil
	}
	func() {
		for range seq {
			p = &S{}
			return
		}
	}()
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""

	// Nested range-over-func with labeled break outer runs both inner and outer iterator exits.
	var a, b *S
	seqOuter := func(yield func() bool) {
		yield()
		a = nil
	}
	seqInner := func(yield func() bool) {
		yield()
		b = nil
	}
outerNested:
	for cond() {
		for range seqOuter {
			for range seqInner {
				a = &S{}
				b = &S{}
				break outerNested
			}
		}
	}
	_ = a.X // want "unguarded use of (pointer|non-stable expression) \"a\""
	_ = b.X // want "unguarded use of (pointer|non-stable expression) \"b\""

	// Nested range-over-func with return inside IIFE (with named result) runs both exits.
	var c1, c2 *S
	seq1 := func(yield func() bool) {
		yield()
		c1 = nil
	}
	seq2 := func(yield func() bool) {
		yield()
		c2 = nil
	}
	_ = func() (res *S) {
		for range seq1 {
			for range seq2 {
				c1 = &S{}
				c2 = &S{}
				return &S{}
			}
		}
		return nil
	}()
	_ = c1.X // want "unguarded use of (pointer|non-stable expression) \"c1\""
	_ = c2.X // want "unguarded use of (pointer|non-stable expression) \"c2\""

	// Recovering IIFE with panic inside range-over-func runs iterator defer exit effects.
	var pr *S
	seqPanic := func(yield func() bool) {
		defer func() { pr = nil }()
		yield()
	}
	func() {
		defer func() { _ = recover() }()
		for range seqPanic {
			pr = &S{}
			panic("boom")
		}
	}()
	_ = pr.X // want "unguarded use of (pointer|non-stable expression) \"pr\""
}

// --- Fix 3: Zero-value unescaped var bool seeds infeasibleTrueBools ---

func item3ZeroValueVarBool(p1, p2, p3, p4, q *S, c bool) {
	// Unescaped var found bool matches found := false -> 0 diagnostics.
	var found bool
	if c {
		p1 = &S{}
		found = true
	}
	if found {
		_ = p1.X
	}

	// Named bool type also seeds infeasibleTrueBools -> 0 diagnostics.
	var namedFound flagBool
	if c {
		p2 = &S{}
		namedFound = true
	}
	if namedFound {
		_ = p2.X
	}

	// Escaped address-taken var bool must NOT seed infeasibleTrueBools -> NG001.
	var addrFound bool
	mutateBool(&addrFound)
	if addrFound {
		_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""
	}

	// Escaped closure-written var bool must NOT seed infeasibleTrueBools -> NG001.
	var closFound bool
	flip := func() { closFound = true }
	flip()
	if closFound {
		_ = p4.X // want "unguarded use of (pointer|non-stable expression) \"p4\""
	}

	// Combined Fix 1 + Fix 3: var found bool + plain nil assignment stays NG001 (not NG004).
	var nilFound bool
	if c {
		q = nil
		nilFound = true
	}
	if nilFound {
		_ = q.X // want "unguarded use of (pointer|non-stable expression) \"q\""
	}
}
`,
	}
	runFlowPackageBothModesDeterministic(t, files, "review13", 5)
}
