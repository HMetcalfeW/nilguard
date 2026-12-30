package corpus

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis"
)

func TestRemainingPolicyGapsForPostDeferNamedResultAndFallthrough(t *testing.T) {
	t.Run("Finding 11a: Go 1.22+ 3-clause for-post write allows closure inheritance while pre-1.22 and outer var stay blocked", func(t *testing.T) {
		tmp125 := t.TempDir()
		writeTestFile(t, filepath.Join(tmp125, "go.mod"), "module example.com/forpost125\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp125, "sample.go"), `package forpost125

type Node struct {
	Val  int
	Next *Node
}

func IneligibleGo122ForInitPost(head *Node) {
	for p := head; p != nil; p = p.Next {
		go func() {
			if p == nil {
				return
			}
			_ = p.Val
		}()
	}
}

func EligibleOuterVarMutatedInForPost(head *Node) {
	p := head
	for ; p != nil; p = p.Next {
		go func() {
			if p == nil {
				return
			}
			_ = p.Val
		}()
	}
}

func EligibleGo122BodyMutatesLoopVar(head *Node) {
	for p := head; p != nil; p = p.Next {
		go func() {
			if p == nil {
				return
			}
			_ = p.Val
		}()
		p = nil
	}
}
`)
		targets125, ineligible125, _, err := findGuardTargets(tmp125, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(forpost125): %v", err)
		}
		if len(targets125) != 2 || len(ineligible125) != 1 {
			t.Fatalf("forpost125 targets=%d ineligible=%d, want 2 and 1; targets=%+v; ineligible=%+v",
				len(targets125), len(ineligible125), targets125, ineligible125)
		}
		if ineligible125[0].Reason != "inherited non-nil from enclosing scope" {
			t.Errorf("forpost125 ineligible reason = %q, want inherited non-nil from enclosing scope", ineligible125[0].Reason)
		}

		// Pre-1.22 module: same 3-clause loop shares p across iterations -> MUST stay eligible!
		tmp121 := t.TempDir()
		writeTestFile(t, filepath.Join(tmp121, "go.mod"), "module example.com/forpost121\n\ngo 1.21\n")
		writeTestFile(t, filepath.Join(tmp121, "sample.go"), `package forpost121

type Node struct {
	Val  int
	Next *Node
}

func EligibleGo121ForInitPost(head *Node) {
	for p := head; p != nil; p = p.Next {
		go func() {
			if p == nil {
				return
			}
			_ = p.Val
		}()
	}
}
`)
		targets121, ineligible121, _, err := findGuardTargets(tmp121, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(forpost121): %v", err)
		}
		if len(targets121) != 1 || len(ineligible121) != 0 {
			t.Fatalf("forpost121 targets=%d ineligible=%d, want 1 and 0; targets=%+v; ineligible=%+v",
				len(targets121), len(ineligible121), targets121, ineligible121)
		}
	})

	t.Run("Finding 11b: defer named-result exit slots classify non-trivial result returns as unsupported", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/defernr\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package defernr

type Conn struct{ ID int }

func (c *Conn) Close() {}

func openConn() (*Conn, error) { return &Conn{ID: 1}, nil }

func UnsupportedDeferNonNilReturn() (c *Conn, err error) {
	defer func() {
		if c == nil {
			return
		}
		c.Close()
	}()
	return &Conn{ID: 2}, nil
}

func UnsupportedDeferForwardedReturn() (c *Conn, err error) {
	defer func() {
		if err == nil {
			if c == nil {
				return
			}
			c.Close()
		}
	}()
	return openConn()
}

func EligibleDeferExplicitNilReturn() (c *Conn, err error) {
	c = &Conn{ID: 3}
	defer func() {
		if c == nil {
			return
		}
		c.Close()
	}()
	return nil, nil
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(defernr): %v", err)
		}
		if len(targets) != 0 {
			t.Fatalf("defernr targets = %+v, want empty (all result-bearing return defers are unsupported)", targets)
		}
		if len(ineligible) != 0 {
			t.Fatalf("defernr ineligible = %+v, want empty", ineligible)
		}
		if unsupported["defer-named-result"] != 3 {
			t.Fatalf("defernr unsupported = %v, want defer-named-result=3", unsupported)
		}
	})

	t.Run("Finding 11c: switch fallthrough joins previous clause exit facts into next clause", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/swfall\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package swfall

type User struct{ Name string }

func EligibleFallthroughInvalidatesBeforeDefault(kind int) string {
	u := &User{Name: "init"}
	switch kind {
	case 1:
		u = nil
		fallthrough
	default:
		if u == nil {
			return ""
		}
		return u.Name
	}
}

func IneligibleFallthroughPreservesNonNil(kind int) string {
	u := &User{Name: "init"}
	switch kind {
	case 1:
		u = &User{Name: "other"}
		fallthrough
	default:
		if u == nil {
			return ""
		}
		return u.Name
	}
}

func EligibleFallthroughFromNilCaseIntoDefault(u *User) string {
	switch u {
	case nil:
		fallthrough
	default:
		if u == nil {
			return ""
		}
		return u.Name
	}
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(swfall): %v", err)
		}
		if len(targets) != 2 {
			t.Fatalf("swfall targets len=%d, want 2; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		if len(ineligible) != 1 || !strings.Contains(ineligible[0].Reason, "non-nil origin") {
			t.Fatalf("swfall ineligible = %+v, want single non-nil origin", ineligible)
		}
	})
}

func TestTailGuardsCompoundExitsErrorsAsSubPathsSyncIIFEsAndOriginRules(t *testing.T) {
	t.Run("Finding 1: loop tail guards, uses after enclosing blocks, and flow-sensitive back-edge invalidation", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/tailguards\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package tailguards

import "errors"

type Node struct {
	Val  int
	Next *Node
}

type User struct{ X int }
type Req struct{ User *User }
type ErrInner struct{ Code int }
type MyErr struct{ Inner *ErrInner }

func (e *MyErr) Error() string { return "err" }

func LinkedListIdiom(n *Node) int {
	if n == nil {
		return 0
	}
	for {
		_ = n.Val
		n = n.Next
		if n == nil {
			return 1
		}
	}
}

func LinkedListContinueBeforeTailGuard(n *Node, skip bool) int {
	if n == nil {
		return 0
	}
	for {
		_ = n.Val
		n = n.Next
		if skip {
			continue
		}
		if n == nil {
			return 1
		}
	}
}

func RangeLoopWithTailGuard(items []int, n *Node) int {
	if n == nil {
		return 0
	}
	for range items {
		_ = n.Val
		n = n.Next
		if n == nil {
			return 1
		}
	}
	return 0
}

func LoopRestoredNonNilAndSwitchGuard(n *Node, kind int) int {
	if n == nil {
		return 0
	}
	for {
		_ = n.Val
		n = n.Next
		switch {
		case n == nil:
			return 1
		default:
			if kind == 0 {
				n = &Node{Val: 2}
			}
		}
	}
}

func LabeledContinueInvalidatesBackEdge(n *Node, skip bool) int {
	if n == nil {
		return 0
	}
outer:
	for {
		_ = n.Val
		n = n.Next
		for i := 0; i < 1; i++ {
			if skip {
				continue outer
			}
		}
		if n == nil {
			return 1
		}
	}
}

func UseAfterEnclosingBlock(cond bool, u *User) int {
	if cond {
		if u == nil {
			return 0
		}
	}
	return u.X
}

func FallthroughUseAfterBlock(kind int, u *User) int {
	switch kind {
	case 1:
		if u == nil {
			return 0
		}
		fallthrough
	case 2:
		return u.X
	}
	return 0
}

func UnreachableOuterUseNotUnsupported(a, b bool, u *User) int {
	if a {
		if b {
			if u == nil {
				return 0
			}
		}
		return 0
	}
	return u.X
}

func LoopPrefixErrorsAsAndSwitchVariants(req *Req, t *MyErr, err error, v any, kind int, flag bool) int {
	if req == nil {
		return 0
	}
	if req.User == nil {
		return 0
	}
	for ; flag; req = (&Req{User: &User{X: 1}}) {
		_ = req.User.X
		req = nil
		if req == nil {
			break
		}
		{
			switch kind {
			case 1, 2:
				fallthrough
			case 3:
				break
			}
		}
		switch v.(type) {
		case int:
			if req.User == nil {
				return 1
			}
		default:
			return 2
		}
	}
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	for i := 0; i < 2; i++ {
		_ = t.Inner.Code
		if errors.As(err, &t) {
			_ = 1
		}
	}
	return 0
}

func LoopWithGotoConservative(n *Node, items []int) int {
	if false {
		goto end
	}
	if n == nil {
		return 0
	}
	for {
		_ = n.Val
		n = n.Next
		if n == nil {
			return 1
		}
	}
end:
	for range items {
		_ = items
	}
	return 0
}

func InLoopInnerIfUseAndTailCond(n *Node, cond bool) int {
	for n.Val > 0 {
		if cond {
			if n == nil {
				return 0
			}
		}
		n = n.Next
		if n == nil {
			return 1
		}
	}
	return 0
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(tailguards): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// Pre-loop guards:
		// - LinkedListIdiom (line 18): invalidated=false (tail guard exits before back-edge!)
		// - LinkedListContinueBeforeTailGuard (line 31): invalidated=true (continue skips tail guard!)
		// - RangeLoopWithTailGuard (line 47): invalidated=false
		// - LoopRestoredNonNilAndSwitchGuard (line 61): invalidated=false (tagless switch case n==nil returns!)
		// - LabeledContinueInvalidatesBackEdge (line 79): invalidated=true (labeled continue skips tail guard!)
		// - LoopPrefixErrorsAsAndSwitchVariants t.Inner (line 164): invalidated=true (errors.As in loop body!)
		// - LoopWithGotoConservative (line 180): invalidated=true (goto fallback!)
		if byLine[18].allPostUsesInvalidated() {
			t.Errorf("LinkedListIdiom (line 18) invalidated=true, want false")
		}
		if !byLine[31].allPostUsesInvalidated() {
			t.Errorf("LinkedListContinueBeforeTailGuard (line 31) invalidated=false, want true")
		}
		if byLine[47].allPostUsesInvalidated() {
			t.Errorf("RangeLoopWithTailGuard (line 47) invalidated=true, want false")
		}
		if byLine[61].allPostUsesInvalidated() {
			t.Errorf("LoopRestoredNonNilAndSwitchGuard (line 61) invalidated=true, want false")
		}
		if !byLine[79].allPostUsesInvalidated() {
			t.Errorf("LabeledContinueInvalidatesBackEdge (line 79) invalidated=false, want true")
		}
		if !byLine[164].allPostUsesInvalidated() {
			t.Errorf("LoopPrefixErrorsAsAndSwitchVariants t.Inner (line 164) invalidated=false, want true")
		}
		if !byLine[180].allPostUsesInvalidated() {
			t.Errorf("LoopWithGotoConservative (line 180) invalidated=false, want true")
		}
		// Enclosing-block and loop-back-edge guards are evaluated instead of dropped as Unsupported:
		// - Eligible tail guards: lines 24 (LinkedListIdiom), 53 (RangeLoopWithTailGuard), 186 (LoopWithGotoConservative)
		// - Ineligible non-dominating/reassigned/pre-deref: lines 40, 91, 99, 109, 154, 200, 205
		// - UnreachableOuterUseNotUnsupported (line 122) MUST NOT be counted!
		for _, tailLine := range []int{24, 53, 186} {
			if _, ok := byLine[tailLine]; !ok {
				t.Errorf("expected tail guard at line %d to be Eligible", tailLine)
			}
		}

		// Faulty baseline reporting `_ = n.Val` in LinkedListIdiom (line 22) MUST trigger BaselineConflicts == 2
		// (both pre-loop guard at line 18 and tail guard at line 24)!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_tailguard",
				Doc:  "falsely reports clean linked-list deref in baseline",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 22: `\t\t_ = n.Val` -> offset 6
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(22) + 6,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "n" falsely invalidated in linked list`,
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(tailguards): %v", err)
		}
		if rep.BaselineConflicts != 2 {
			t.Fatalf("tailguards BaselineConflicts = %d, want 2; results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 2: unified recursive blockExitsEarly handles compound guard bodies and exiting branches", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/compoundexit\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package compoundexit

type User struct {
	A    string
	B    string
	Name string
}

func CompoundIfElseGuardBody(v bool, u *User) int {
	if u == nil {
		if v {
			return 1
		} else {
			return 2
		}
	}
	return len(u.Name)
}

func CompoundNestedBlockAndSwitchGuardBody(kind int, u *User) int {
	if u == nil {
		switch kind {
		case 1:
			return 1
		case 2:
			fallthrough
		default:
			panic("nil")
		}
	}
	return len(u.Name)
}

func CompoundTypeSwitchAndBlockGuardBody(v any, u *User) int {
	if u == nil {
		{
			switch v.(type) {
			case int:
				return 1
			default:
				return 2
			}
		}
	}
	return len(u.Name)
}

func CompoundMixedContinueIsNonReturnExit(v bool, users []*User) int {
	total := 0
	for _, u := range users {
		if u == nil {
			if v {
				return total
			} else {
				continue
			}
		}
		total += len(u.Name)
	}
	return total
}

func CompoundExitingBranchKeepsCleanAfter(c, x bool, u, alt *User) string {
	if u == nil {
		return ""
	}
	if c {
		u = alt
		if x {
			return u.A
		} else {
			return u.B
		}
	}
	return u.Name
}

func CompoundExitingSwitchBranchKeepsCleanAfter(c bool, kind int, u, alt *User) string {
	if u == nil {
		return ""
	}
	if c {
		u = alt
		switch kind {
		case 1:
			return u.A
		default:
			return u.B
		}
	}
	return u.Name
}
`)
		targets, _, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(compoundexit): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// Compound guard bodies at lines 10, 21, 35 MUST all be admitted as eligible!
		for _, line := range []int{10, 21, 35} {
			if _, ok := byLine[line]; !ok {
				t.Errorf("expected compound guard at line %d to be eligible; targets=%+v; unsupported=%v", line, targets, unsupported)
			}
		}
		// Mixed return/continue guard at line 51 -> non-return-exit!
		if unsupported["non-return-exit"] != 1 {
			t.Errorf("unsupported[non-return-exit] = %d, want 1 (all=%v)", unsupported["non-return-exit"], unsupported)
		}
		// CompoundExitingBranchKeepsCleanAfter (line 64) and CompoundExitingSwitchBranchKeepsCleanAfter (line 79):
		// `u.Name` after the exiting `if c` branch MUST have invalidated=false!
		if byLine[64].allPostUsesInvalidated() {
			t.Errorf("CompoundExitingBranchKeepsCleanAfter (line 64) invalidated=true, want false")
		}
		if byLine[79].allPostUsesInvalidated() {
			t.Errorf("CompoundExitingSwitchBranchKeepsCleanAfter (line 79) invalidated=true, want false")
		}

		// End-to-end recall with test flow analyzer: all 5 eligible guards detected!
		flowRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(compoundexit, flow): %v", err)
		}
		if flowRep.TotalGuards != 5 || flowRep.Detected != 5 || flowRep.Missed != 0 || flowRep.Errors != 0 {
			t.Fatalf("compoundexit flow report = Total:%d Detected:%d Missed:%d Errors:%d; results=%+v",
				flowRep.TotalGuards, flowRep.Detected, flowRep.Missed, flowRep.Errors, flowRep.Results)
		}

		// Faulty baseline reporting `u.Name` after the compound-exiting `if c` branches
		// (lines 75 and 91) MUST produce BaselineConflicts == 2!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_compoundexit",
				Doc:  "falsely reports clean derefs after compound-exiting branches",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 75: `\treturn u.Name` -> offset 8
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(75) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" falsely invalidated after if/else exit`,
						})
						// Line 91: `\treturn u.Name` -> offset 8
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(91) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" falsely invalidated after switch exit`,
						})
					}
					return nil, nil
				},
			}, nil
		}
		conflictRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(compoundexit, faulty): %v", err)
		}
		if conflictRep.BaselineConflicts != 2 {
			t.Fatalf("compoundexit BaselineConflicts = %d, want 2; results=%+v; ineligible=%+v",
				conflictRep.BaselineConflicts, conflictRep.Results, conflictRep.IneligibleGuards)
		}
	})

	t.Run("Finding 3: errors.As(err, &t) kills strict sub-paths t.* on true branch and unchecked calls, preserves on false", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/errorsassub\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package errorsassub

import "errors"

type I struct{ X int }
type E struct {
	Msg   string
	Inner *I
}

func (e *E) Error() string { return e.Msg }

func PostGuardErrorsAsTrueInvalidatesSubPath(err error, t *E) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if errors.As(err, &t) {
		return t.Inner.X
	}
	return 0
}

func PostGuardErrorsAsFalsePreservesSubPath(err error, t *E) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if !errors.As(err, &t) {
		return t.Inner.X
	}
	return 0
}

func ForwardErrorsAsTrueKillsSubPathOrigin(err error) int {
	t := &E{Inner: &I{X: 1}}
	if errors.As(err, &t) {
		if t.Inner == nil {
			return 0
		}
		return t.Inner.X
	}
	return 0
}

func ForwardErrorsAsFalsePreservesSubPathOrigin(err error) int {
	t := &E{Inner: &I{X: 1}}
	if !errors.As(err, &t) {
		if t.Inner == nil {
			return 0
		}
		return t.Inner.X
	}
	return 0
}

func UncheckedErrorsAsKillsSubPathKeepsBare(err error) int {
	t := &E{Inner: &I{X: 1}}
	_ = errors.As(err, &t)
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	return t.Inner.X
}

func ShortCircuitAndSwitchErrorsAs(err error, t *E, flag bool) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if flag && errors.As(err, &t) == true {
		return t.Inner.X
	}
	switch {
	case !errors.As(err, &t):
		return t.Inner.X
	}
	return 0
}

func ShortCircuitFallthroughInvalidates(err error, t *E, flag bool) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if flag && errors.As(err, &t) && t.Inner.X > 0 {
		return 1
	}
	return t.Inner.X
}

func ShortCircuitFallthroughInvalidatesNoDeref(err error, t *E, flag, other bool) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if flag && errors.As(err, &t) && other {
		return 1
	}
	return t.Inner.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(errorsassub): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		// (a) PostGuardErrorsAsTrueInvalidatesSubPath (line 17): t.Inner invalidated=true!
		if !byLine[17].allPostUsesInvalidated() {
			t.Errorf("PostGuardErrorsAsTrueInvalidatesSubPath (line 17) invalidated=false, want true")
		}
		// (a-false) PostGuardErrorsAsFalsePreservesSubPath (line 30): t.Inner invalidated=false!
		if byLine[30].allPostUsesInvalidated() {
			t.Errorf("PostGuardErrorsAsFalsePreservesSubPath (line 30) invalidated=true, want false")
		}
		// (b) ForwardErrorsAsTrueKillsSubPathOrigin (line 42): t.Inner is ELIGIBLE!
		if _, ok := byLine[42]; !ok {
			t.Errorf("ForwardErrorsAsTrueKillsSubPathOrigin (line 42) expected eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// (c) ForwardErrorsAsFalsePreservesSubPathOrigin (line 53): t.Inner is INELIGIBLE (non-nil origin)!
		if !strings.Contains(ineligByLine[53], "non-nil origin") {
			t.Errorf("ForwardErrorsAsFalsePreservesSubPathOrigin (line 53) reason = %q, want non-nil origin", ineligByLine[53])
		}
		// (d) UncheckedErrorsAsKillsSubPathKeepsBare: bare t (line 64) INELIGIBLE, t.Inner (line 67) ELIGIBLE!
		if !strings.Contains(ineligByLine[64], "non-nil origin") {
			t.Errorf("UncheckedErrorsAsKillsSubPathKeepsBare bare t (line 64) reason = %q, want non-nil origin", ineligByLine[64])
		}
		if _, ok := byLine[67]; !ok {
			t.Errorf("UncheckedErrorsAsKillsSubPathKeepsBare t.Inner (line 67) expected eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// (e) ShortCircuitAndSwitchErrorsAs (line 77): first use (line 81, true branch of flag && errors.As==true)
		// invalidated=true; fallthrough preserves t.Inner so second use (line 85, on !errors.As case) invalidated=false!
		sc := byLine[77]
		if len(sc.postUses) != 2 || !sc.postUses[0].invalidated || sc.postUses[1].invalidated {
			t.Errorf("ShortCircuitAndSwitchErrorsAs (line 77) postUses = %+v, want [invalidated=true, invalidated=false]", sc.postUses)
		}
		// (f) ShortCircuitFallthroughInvalidates (line 94): `errors.As && t.Inner.X > 0` invalidates t.Inner
		// at line 97 (invalidated=true), while panicking deref `t.Inner.X` propagates t.Inner non-nil onto
		// the fallthrough path at line 100 (invalidated=false per Policy §5).
		sf := byLine[94]
		if len(sf.postUses) != 2 || !sf.postUses[0].invalidated || sf.postUses[1].invalidated {
			t.Errorf("ShortCircuitFallthroughInvalidates (line 94) postUses = %+v, want [invalidated=true, invalidated=false]", sf.postUses)
		}
		// (f2) ShortCircuitFallthroughInvalidatesNoDeref (line 107): `errors.As && other` does NOT deref t.Inner,
		// so fallthrough line 113 MUST be invalidated=true!
		sf2 := byLine[107]
		if len(sf2.postUses) != 1 || !sf2.postUses[0].invalidated {
			t.Errorf("ShortCircuitFallthroughInvalidatesNoDeref (line 107) postUses = %+v, want [invalidated=true]", sf2.postUses)
		}

		// End-to-end: baseline reporting both line 21 (true branch, invalidated=true) AND line 34 (false branch, invalidated=false):
		// - line 17 -> Ineligible ("already reported in baseline")
		// - line 30 -> BaselineConflict == 1!
		// - line 42 & line 67 -> Detected when mutated!
		baselineFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "errorsas_subpath_checker",
				Doc:  "reports baseline on true and false branches + detects deleted guards at lines 42 and 67",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 21: `\t\treturn t.Inner.X` -> offset 9
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(21) + 9,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "t.Inner" invalidated by errors.As`,
						})
						// Line 34: `\t\treturn t.Inner.X` -> offset 9
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(34) + 9,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "t.Inner" falsely reported on !errors.As branch`,
						})
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok {
								return true
							}
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								switch tf.Line(ifStmt.Pos()) {
								case 42:
									pass.Report(analysis.Diagnostic{
										Pos:      tf.LineStart(45) + 9,
										Category: nilguard.CategoryUnguardedPath,
										Message:  `unguarded deref of "t.Inner"`,
									})
								case 67:
									pass.Report(analysis.Diagnostic{
										Pos:      tf.LineStart(70) + 8,
										Category: nilguard.CategoryUnguardedPath,
										Message:  `unguarded deref of "t.Inner"`,
									})
								}
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, baselineFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(errorsassub): %v", err)
		}
		if rep.BaselineConflicts != 1 {
			t.Errorf("errorsassub BaselineConflicts = %d, want 1; results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		foundLine17Baseline := false
		for _, ig := range rep.IneligibleGuards {
			if ig.Site.Line == 17 && ig.Reason == "already reported in baseline" {
				foundLine17Baseline = true
			}
		}
		if !foundLine17Baseline {
			t.Errorf("expected line 17 to be Ineligible (already reported in baseline); ineligible=%+v", rep.IneligibleGuards)
		}
		detectedLines := map[int]bool{}
		for _, res := range rep.Results {
			if res.Detected {
				detectedLines[res.Site.Line] = true
			}
		}
		if !detectedLines[42] || !detectedLines[67] {
			t.Errorf("expected lines 42 and 67 to be detected; detected=%v; results=%+v", detectedLines, rep.Results)
		}
	})

	t.Run("Finding 4: direct synchronous IIFEs adopt joined exit state while stored and go closures keep may-write summaries", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/synciife\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package synciife

type User struct{ Name string }

func IneligibleSyncIIFESetsNonNil() string {
	var u *User
	func() {
		u = &User{Name: "ok"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleSyncIIFENilThenNonNil() string {
	var u *User
	func() {
		u = nil
		u = &User{Name: "ok"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleSyncIIFEConditionalAssign(c bool) string {
	var u *User
	func() {
		if c {
			u = &User{Name: "maybe"}
		}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleSyncIIFEEarlyReturn(c bool) string {
	var u *User
	func() {
		if c {
			return
		}
		u = &User{Name: "late"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleSyncIIFEDeferClears() string {
	var u *User
	func() {
		defer func() { u = nil }()
		u = &User{Name: "cleared"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleGoClosureKeepsMayWriteSummary() string {
	var u *User
	go func() {
		u = &User{Name: "async"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleStoredClosureKeepsMayWriteSummary() string {
	var u *User
	init := func() {
		u = &User{Name: "stored"}
	}
	init()
	if u == nil {
		return ""
	}
	return u.Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(synciife): %v", err)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, line := range []int{10, 22} {
			if !strings.Contains(ineligByLine[line], "non-nil origin") {
				t.Errorf("expected sync IIFE guard at line %d to be ineligible (non-nil origin), got %q; targets=%+v",
					line, ineligByLine[line], targets)
			}
		}
		eligLines := make(map[int]bool, len(targets))
		for _, gt := range targets {
			eligLines[gt.site.Line] = true
		}
		for _, line := range []int{35, 49, 61, 72, 84} {
			if !eligLines[line] {
				t.Errorf("expected guard at line %d to remain eligible; targets=%+v; ineligible=%+v", line, targets, ineligible)
			}
		}
		if len(targets) != 5 || len(ineligible) != 2 {
			t.Fatalf("synciife counts = eligible:%d ineligible:%d, want 5 and 2; targets=%+v; ineligible=%+v",
				len(targets), len(ineligible), targets, ineligible)
		}
	})

	t.Run("Finding 5: map-lookup copies reset to (default-trusted, 0) and receivers are not seeded exported", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/maprecv\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package maprecv

type Leaf struct{ X int }
type D struct{ Leaf *Leaf }
type C struct{ D *D }
type B struct {
	C *C
	M map[string]*C
}
type A struct{ B *B }
type Srv struct {
	A *A
	M map[string]*B
}

func lookupB() *B { return &B{} }

func ExportedMapLookupResetsDepth(s *Srv, k string) int {
	if s == nil {
		return 0
	}
	n := s.M[k]
	if n == nil {
		return 0
	}
	if n.C == nil {
		return 0
	}
	if n.C.D == nil {
		return 0
	}
	return n.C.D.Leaf.X
}

func ExportedDeepMapLookupResetsDepth(s *Srv, k string) int {
	if s == nil || s.A == nil || s.A.B == nil {
		return 0
	}
	c := s.A.B.M[k]
	if c == nil {
		return 0
	}
	if c.D == nil {
		return 0
	}
	if c.D.Leaf == nil {
		return 0
	}
	return c.D.Leaf.X
}

func (s *Srv) ExportedMethodRecvNotExported(c bool) int {
	if s == nil || s.A == nil {
		return 0
	}
	p := s.A.B
	if c {
		p = lookupB()
	}
	if p == nil {
		return 0
	}
	if p.C == nil {
		return 0
	}
	if p.C.D == nil {
		return 0
	}
	return p.C.D.Leaf.X
}

func ExportedParamStillKeepsExportedDepth(c bool, s *Srv) int {
	if s == nil || s.A == nil {
		return 0
	}
	p := s.A.B
	if c {
		p = lookupB()
	}
	if p == nil {
		return 0
	}
	if p.C == nil {
		return 0
	}
	if p.C.D == nil {
		return 0
	}
	return p.C.D.Leaf.X
}
`)
		targets, _, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(maprecv): %v", err)
		}
		eligByLine := make(map[int]string, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt.site.Pointer
		}
		// ExportedMapLookupResetsDepth: n.C.D (line 29) stays eligible (depth 0+2=2)!
		if eligByLine[29] != "n.C.D" {
			t.Errorf("expected ExportedMapLookupResetsDepth n.C.D (line 29) eligible; targets=%+v; unsupported=%v", targets, unsupported)
		}
		// ExportedDeepMapLookupResetsDepth: c.D.Leaf (line 46) stays eligible (depth 0+2=2)!
		if eligByLine[46] != "c.D.Leaf" {
			t.Errorf("expected ExportedDeepMapLookupResetsDepth c.D.Leaf (line 46) eligible; targets=%+v; unsupported=%v", targets, unsupported)
		}
		// ExportedMethodRecvNotExported: receiver s is default-trusted -> min(2, 0)=0 -> p.C.D (line 66) stays eligible!
		if eligByLine[66] != "p.C.D" {
			t.Errorf("expected ExportedMethodRecvNotExported p.C.D (line 66) eligible; targets=%+v; unsupported=%v", targets, unsupported)
		}
		// ExportedParamStillKeepsExportedDepth: per [R-PATH], bare local copy `p` resets path depth
		// to 0 in -strict mode, so p.C.D (path depth 2 <= 3) stays eligible!
		if eligByLine[86] != "p.C.D" {
			t.Errorf("expected ExportedParamStillKeepsExportedDepth p.C.D (line 86) eligible; targets=%+v; unsupported=%v", targets, unsupported)
		}
		if unsupported["path-too-deep"] != 0 {
			t.Errorf("unsupported[path-too-deep] = %d, want 0 (all=%v)", unsupported["path-too-deep"], unsupported)
		}
	})

	t.Run("Finding 6: forward facts and postUseCollector agree bare package vars are not invalidated by unrelated calls", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/pkgvarcall\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package pkgvarcall

type User struct{ X int }

var pkgU *User

func f()            {}
func mut(p **User)  { *p = nil }

func BarePkgVarUnrelatedCall() int {
	if pkgU == nil {
		return 0
	}
	f()
	return pkgU.X
}

func BarePkgVarDominatedAfterUnrelatedCall() int {
	if pkgU == nil {
		return 0
	}
	f()
	if pkgU == nil {
		return 0
	}
	return pkgU.X
}

func BarePkgVarAddrTakenInvalidated() int {
	if pkgU == nil {
		return 0
	}
	mut(&pkgU)
	return pkgU.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(pkgvarcall): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		if byLine[11].allPostUsesInvalidated() {
			t.Errorf("BarePkgVarUnrelatedCall (line 11) invalidated=true, want false")
		}
		if !byLine[30].allPostUsesInvalidated() {
			t.Errorf("BarePkgVarAddrTakenInvalidated (line 30) invalidated=false, want true")
		}
		foundSecondDominated := false
		for _, ig := range ineligible {
			if ig.Site.Line == 23 && ig.Reason == "already guarded by dominating nil check" {
				foundSecondDominated = true
			}
		}
		if !foundSecondDominated {
			t.Errorf("expected second pkgU guard (line 23) after unrelated call to be dominated; ineligible=%+v", ineligible)
		}

		// Faulty baseline reporting both line 15 (unrelated call -> conflict!) and line 34 (&pkgU -> legitimate baseline!):
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_pkgvar",
				Doc:  "reports baseline on bare pkgU after unrelated call and after &pkgU",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 15: `\treturn pkgU.X` -> offset 8
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(15) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "pkgU" falsely invalidated by f()`,
						})
						// Line 34: `\treturn pkgU.X` -> offset 8
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(34) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "pkgU" invalidated by mut(&pkgU)`,
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(pkgvarcall): %v", err)
		}
		if rep.BaselineConflicts != 1 {
			t.Fatalf("pkgvarcall BaselineConflicts = %d, want 1; results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		foundAddrBaseline := false
		for _, ig := range rep.IneligibleGuards {
			if ig.Site.Line == 30 && ig.Reason == "already reported in baseline" {
				foundAddrBaseline = true
			}
		}
		if !foundAddrBaseline {
			t.Errorf("expected line 30 (&pkgU) to be Ineligible (already reported in baseline); ineligible=%+v", rep.IneligibleGuards)
		}
	})
}

func TestTestifyRequirePostCallRefinementOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/reqrefine\n\ngo 1.24\n")
	if err := os.MkdirAll(filepath.Join(tmp, "internal", "stretchr", "testify", "require"), 0o755); err != nil {
		t.Fatalf("mkdir require: %v", err)
	}
	if err := os.MkdirAll(filepath.Join(tmp, "internal", "stretchr", "testify", "assert"), 0o755); err != nil {
		t.Fatalf("mkdir assert: %v", err)
	}
	writeTestFile(t, filepath.Join(tmp, "internal", "stretchr", "testify", "require", "require.go"), `package require

type TestingT interface{}

type Assertions struct{ t TestingT }

func New(t TestingT) *Assertions { return &Assertions{t: t} }

func NotNil(t TestingT, obj any, msgAndArgs ...any) {}
func NotNilf(t TestingT, obj any, msg string, args ...any) {}
func Nil(t TestingT, obj any, msgAndArgs ...any) {}
func Nilf(t TestingT, obj any, msg string, args ...any) {}
func NoError(t TestingT, err error, msgAndArgs ...any) {}
func NoErrorf(t TestingT, err error, msg string, args ...any) {}
func True(t TestingT, val bool, msgAndArgs ...any) {}
func Truef(t TestingT, val bool, msg string, args ...any) {}
func False(t TestingT, val bool, msgAndArgs ...any) {}
func Falsef(t TestingT, val bool, msg string, args ...any) {}

func (a *Assertions) NotNil(obj any, msgAndArgs ...any) {}
func (a *Assertions) NotNilf(obj any, msg string, args ...any) {}
func (a *Assertions) Nil(obj any, msgAndArgs ...any) {}
func (a *Assertions) Nilf(obj any, msg string, args ...any) {}
func (a *Assertions) NoError(err error, msgAndArgs ...any) {}
func (a *Assertions) NoErrorf(err error, msg string, args ...any) {}
func (a *Assertions) True(val bool, msgAndArgs ...any) {}
func (a *Assertions) Truef(val bool, msg string, args ...any) {}
func (a *Assertions) False(val bool, msgAndArgs ...any) {}
func (a *Assertions) Falsef(val bool, msg string, args ...any) {}
`)
	writeTestFile(t, filepath.Join(tmp, "internal", "stretchr", "testify", "assert", "assert.go"), `package assert

type TestingT interface{}

func NotNil(t TestingT, obj any) bool { return obj != nil }
`)

	srcLines := []string{
		`package reqrefine`,
		``,
		`import (`,
		`	"net/http"`,
		``,
		`	"example.com/reqrefine/internal/stretchr/testify/assert"`,
		`	"example.com/reqrefine/internal/stretchr/testify/require"`,
		`)`,
		``,
		`type Item struct{ X int }`,
		``,
		`func loadPair() (*Item, error) { return nil, nil }`,
		`func loadItem() *Item          { return nil }`,
		``,
		// 1. Package-level require.NotNil / NotNilf (post-guard and forward).
		`func PostGuardRequireNotNil(t require.TestingT, p *Item) int {`,
		`	if p == nil { // I:post-req-notnil`,
		`		return 0`,
		`	}`,
		`	require.NotNil(t, p)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardRequireNotNilf(t require.TestingT, p *Item) int {`,
		`	require.NotNilf(t, p, "must exist")`,
		`	if p == nil { // I:fwd-req-notnilf`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 2. Receiver req.NotNil (post-guard and forward).
		`func PostGuardReceiverNotNil(t require.TestingT, p *Item) int {`,
		`	req := require.New(t)`,
		`	if p == nil { // I:post-recv-notnil`,
		`		return 0`,
		`	}`,
		`	req.NotNil(p)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardReceiverNotNil(t require.TestingT, p *Item) int {`,
		`	req := require.New(t)`,
		`	req.NotNilf(p, "must exist")`,
		`	if p == nil { // I:fwd-recv-notnil`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 3. require.NoError / NoErrorf / req.NoError / require.Nil(t, err) promote err-linked targets.
		`func ForwardRequireNoError(t require.TestingT) int {`,
		`	p, err := loadPair()`,
		`	require.NoError(t, err)`,
		`	if p == nil { // I:fwd-req-noerr`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		`func PostGuardRequireNoErrorf(t require.TestingT) int {`,
		`	p, err := loadPair()`,
		`	if p == nil { // I:post-req-noerr`,
		`		return 0`,
		`	}`,
		`	require.NoErrorf(t, err, "ok")`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardReceiverNoError(t require.TestingT) int {`,
		`	req := require.New(t)`,
		`	p, err := loadPair()`,
		`	req.NoError(err)`,
		`	if p == nil { // I:fwd-recv-noerr`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		`func PostGuardRequireNilErr(t require.TestingT) int {`,
		`	p, err := loadPair()`,
		`	if p == nil { // I:post-req-nilerr`,
		`		return 0`,
		`	}`,
		`	require.Nil(t, err)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardRequireNilErr(t require.TestingT) int {`,
		`	p, err := loadPair()`,
		`	require.Nilf(t, err, "no err")`,
		`	if p == nil { // I:fwd-req-nilerr`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 4. require.True / Truef / req.True and require.False / Falsef / req.False.
		`func PostGuardRequireTrue(t require.TestingT, p *Item) int {`,
		`	if p == nil { // I:post-req-true`,
		`		return 0`,
		`	}`,
		`	require.True(t, p != nil)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardReceiverTruef(t require.TestingT, p *Item) int {`,
		`	req := require.New(t)`,
		`	req.Truef(p != nil, "non-nil")`,
		`	if p == nil { // I:fwd-recv-true`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		`func PostGuardRequireFalse(t require.TestingT, p *Item) int {`,
		`	if p == nil { // I:post-req-false`,
		`		return 0`,
		`	}`,
		`	require.False(t, p == nil)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardReceiverFalsef(t require.TestingT, p *Item) int {`,
		`	req := require.New(t)`,
		`	req.Falsef(p == nil, "non-nil")`,
		`	if p == nil { // I:fwd-recv-false`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 5. require.Nil(t, p) clears prior non-nil proof and injects local nil-evidence on trusted types.
		`func RequireNilClearsNonNilOrigin(t require.TestingT) int {`,
		`	p := &Item{X: 1}`,
		`	require.Nil(t, p)`,
		`	if p == nil { // E:req-nil-clears-nonnil`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		`func RequireNilOverridesTrustedType(t require.TestingT, r *http.Request) string {`,
		`	req := require.New(t)`,
		`	req.Nil(r)`,
		`	if r == nil { // E:req-nil-trusted`,
		`		return ""`,
		`	}`,
		`	return r.Method`,
		`}`,
		``,
		// 6. Loop back-edge dirty refinement: p = loadItem(); require.NotNil(t, p) re-proves p non-nil before back-edge.
		`func LoopRequireNotNilRestoresNonNil(t require.TestingT, p *Item, n int) int {`,
		`	if p == nil { // E:loop-req-restores`,
		`		return 0`,
		`	}`,
		`	sum := 0`,
		`	for i := 0; i < n; i++ {`,
		`		sum += p.X`,
		`		p = loadItem()`,
		`		require.NotNil(t, p)`,
		`	}`,
		`	return sum + p.X`,
		`}`,
		``,
		// 7. Negative control: bare assert.NotNil does NOT terminate, so guard stays Eligible.
		`func BareAssertNotNilDoesNotGuard(t assert.TestingT, p *Item) int {`,
		`	if p == nil { // E:bare-assert-control`,
		`		return 0`,
		`	}`,
		`	assert.NotNil(t, p)`,
		`	return p.X`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "helper.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
	}
	rules := []oracleRule{
		{"E:req-nil-clears-nonnil", 3, "p"},
		{"E:req-nil-trusted", 3, "r"},
		{"E:loop-req-restores", 5, "p"},
		{"E:bare-assert-control", 4, "p"},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "testify_require_refinement_oracle",
			Doc:  "independent oracle for testify/require post-call refinements",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(reqrefine): %v", err)
	}

	wantEligible := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligible = append(wantEligible, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligible)
	gotEligible := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligible = append(gotEligible, res.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("reqrefine eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("reqrefine report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:post-req-notnil"):  "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-req-notnilf"):  "already guarded by dominating nil check",
		lineOf("I:post-recv-notnil"): "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-recv-notnil"):  "already guarded by dominating nil check",
		lineOf("I:fwd-req-noerr"):    "pointer from error-checked (T, error) call",
		lineOf("I:post-req-noerr"):   "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-recv-noerr"):   "pointer from error-checked (T, error) call",
		lineOf("I:post-req-nilerr"):  "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-req-nilerr"):   "pointer from error-checked (T, error) call",
		lineOf("I:post-req-true"):    "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-recv-true"):    "already guarded by dominating nil check",
		lineOf("I:post-req-false"):   "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-recv-false"):   "already guarded by dominating nil check",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("reqrefine Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("reqrefine Ineligible line %d (%q) reason = %q, want %q",
				line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("reqrefine Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestGate4RecursiveCondsLoopIIFERecoveryCallerGuardsAndAltCol(t *testing.T) {
	t.Run("Item 1: recursive left-to-right cond evaluation in if, switch, and loop back-edge for OR and AND", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/reccond\n\ngo 1.24\n")
		lines := []string{
			`package reccond`,
			``,
			`import "encoding/json"`,
			``,
			`type T struct{ X int }`,
			``,
			// 1a. Post-guard if with ||: left nil-check must NOT erase right-hand invalidation.
			`func PostIfOrInvalidated(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:if-or-inv`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		if p == nil || json.Unmarshal(b, &p) != nil {`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:if-or-inv`,
			`}`,
			``,
			// 1b. Post-guard if with &&: left non-nil check must NOT erase right-hand invalidation.
			`func PostIfAndInvalidated(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:if-and-inv`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		if p != nil && json.Unmarshal(b, &p) != nil {`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:if-and-inv`,
			`}`,
			``,
			// 1c. Negative control: right-hand nil check AFTER left-hand invalidation keeps use clean.
			`func PostIfOrReguardedClean(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:if-or-clean`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		if json.Unmarshal(b, &p) != nil || p == nil {`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:if-or-clean`,
			`}`,
			``,
			// 1d. Tagless switch with ||: left nil-check must NOT erase right-hand invalidation.
			`func PostSwitchOrInvalidated(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:sw-or-inv`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		switch {`,
			`		case p == nil || json.Unmarshal(b, &p) != nil:`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:sw-or-inv`,
			`}`,
			``,
			// 1e. Tagless switch with &&: left non-nil check must NOT erase right-hand invalidation.
			`func PostSwitchAndInvalidated(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:sw-and-inv`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		switch {`,
			`		case p != nil && json.Unmarshal(b, &p) != nil:`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:sw-and-inv`,
			`}`,
			``,
			// 1f. Loop back-edge with ||: right-hand invalidation survives to next iteration.
			`func LoopBackEdgeOrInvalidated(cond bool, b []byte, p *T) int {`,
			`	if p == nil { // G:loop-or-inv`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X // U:loop-or-inv`,
			`		if p == nil || json.Unmarshal(b, &p) != nil {`,
			`			return sum`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// 1g. Loop back-edge with &&: right-hand invalidation survives to next iteration.
			`func LoopBackEdgeAndInvalidated(cond bool, b []byte, p *T) int {`,
			`	if p == nil { // G:loop-and-inv`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X // U:loop-and-inv`,
			`		if p != nil && json.Unmarshal(b, &p) != nil {`,
			`			return sum`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// 1h. Loop back-edge negative control: right-hand nil check AFTER left-hand invalidation keeps use clean.
			`func LoopBackEdgeOrReguardedClean(cond bool, b []byte, p *T) int {`,
			`	if p == nil { // G:loop-or-clean`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X // U:loop-or-clean`,
			`		if json.Unmarshal(b, &p) != nil || p == nil {`,
			`			return sum`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// 1i. Loop back-edge tagless switch with ||.
			`func LoopSwitchOrInvalidated(cond bool, b []byte, p *T) int {`,
			`	if p == nil { // G:loop-sw-or-inv`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X // U:loop-sw-or-inv`,
			`		switch {`,
			`		case p == nil || json.Unmarshal(b, &p) != nil:`,
			`			return sum`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "reccond.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		colOf := func(line int, tok string) int {
			idx := strings.Index(lines[line-1], tok)
			if idx < 0 {
				t.Fatalf("token %q not found on line %d", tok, line)
			}
			return idx + 1
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}

		invalidatedMarkers := []string{
			"G:if-or-inv",
			"G:if-and-inv",
			"G:sw-or-inv",
			"G:sw-and-inv",
			"G:loop-or-inv",
			"G:loop-and-inv",
			"G:loop-sw-or-inv",
		}
		for _, m := range invalidatedMarkers {
			ln := lineOf(m)
			tgt, ok := byLine[ln]
			if !ok {
				t.Fatalf("expected %s (line %d) in raw targets; inelig=%+v", m, ln, inelig)
			}
			if !tgt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected allPostUsesInvalidated=true; postUses=%+v", m, ln, tgt.postUses)
			}
		}

		cleanMarkers := []string{
			"G:if-or-clean",
			"G:loop-or-clean",
		}
		for _, m := range cleanMarkers {
			ln := lineOf(m)
			tgt, ok := byLine[ln]
			if !ok {
				t.Fatalf("expected %s (line %d) in raw targets; inelig=%+v", m, ln, inelig)
			}
			if tgt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected clean postUse (invalidated=false); postUses=%+v", m, ln, tgt.postUses)
			}
		}

		// End-to-end oracle: baseline reports all 7 invalidated uses, and mutation reports the 2 clean uses.
		invUses := []string{"U:if-or-inv", "U:if-and-inv", "U:sw-or-inv", "U:sw-and-inv", "U:loop-or-inv", "U:loop-and-inv", "U:loop-sw-or-inv"}
		cleanSpecs := [][2]string{
			{"G:if-or-clean", "U:if-or-clean"},
			{"G:loop-or-clean", "U:loop-or-clean"},
		}
		oracle := func(nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "reccond_oracle",
				Doc:  "strict oracle for recursive short-circuit condition evaluation",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil || filepath.Base(tf.Name()) != "reccond.go" {
							continue
						}
						mutated := make(map[int]bool)
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
									mutated[tf.Line(ifStmt.Pos())] = true
								}
							}
							return true
						})
						report := func(uMarker string) {
							ln := lineOf(uMarker)
							col := colOf(ln, "p.X")
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(ln) + token.Pos(col-1),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  `unguarded use of pointer "p"`,
							})
						}
						for _, u := range invUses {
							report(u)
						}
						for _, sp := range cleanSpecs {
							if mutated[lineOf(sp[0])] {
								report(sp[1])
							}
						}
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracle)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.Ineligible != 7 {
			t.Errorf("reccond oracle = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Inelig:%d; results=%+v; inelig=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
	})

	t.Run("Item 2: return and defer inside loops inside direct sync IIFEs", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/loopiife\n\ngo 1.24\n")
		lines := []string{
			`package loopiife`,
			``,
			`type T struct{ X int }`,
			`func done() bool { return false }`,
			`func lookup() *T { return nil }`,
			`func next() *T { return nil }`,
			``,
			// 2a. Loop-return invalidation in sync IIFE: guard MUST stay Eligible (NOT dropped as non-nil origin).
			`func LoopReturnInvalidatesOriginInSyncIIFE() int {`,
			`	p := &T{X: 1}`,
			`	func() {`,
			`		for {`,
			`			if done() {`,
			`				p = lookup()`,
			`				return`,
			`			}`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:loop-ret-inval`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// 2b. Loop-return non-nil proof in sync IIFE: outer guard MUST be Ineligible.
			`func LoopReturnProvesNonNilInSyncIIFE(p *T) int {`,
			`	if p == nil { // I:loop-ret-nonnil`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		for {`,
			`			p = next()`,
			`			if p != nil {`,
			`				return`,
			`			}`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 2c. Loop-defer invalidation in sync IIFE (forward): p := &T{} invalidated by deferred closure in loop -> Eligible.
			`func LoopDeferInvalidatesOriginInSyncIIFE() int {`,
			`	p := &T{X: 1}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			defer func() { p = nil }()`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:loop-defer-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// 2d. Loop-defer invalidation in sync IIFE (post-guard): post-use invalidated=true.
			`func LoopDeferInvalidatesPostGuardInSyncIIFE(p *T) int {`,
			`	if p == nil { // G:loop-defer-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			defer func() { p = nil }()`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 2e. Loop-defer recover() in sync IIFE (forward): recover registered inside loop catches subsequent panic -> Eligible.
			`func LoopDeferRecoverForwardInSyncIIFE(p *T) int {`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			defer func() { _ = recover() }()`,
			`		}`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:loop-recover-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// 2f. Loop-defer recover() in sync IIFE (post-guard): recover registered inside loop catches panic -> outer guard stays Eligible.
			`func LoopDeferRecoverPostGuardInSyncIIFE(p *T) int {`,
			`	if p == nil { // G:loop-recover-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			defer func() { _ = recover() }()`,
			`		}`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 2g. Loop-carried recover() registered AFTER panic inside loop catches iter-1 panic (forward).
			`func LoopCarriedRecoverAfterPanicInSyncIIFE(p *T) int {`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			if p == nil {`,
			`				panic("nil")`,
			`			}`,
			`			defer func() { _ = recover() }()`,
			`			p = lookup()`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:loop-carried-recover`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "loopiife.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:loop-ret-inval",
			"G:loop-defer-fwd",
			"G:loop-recover-fwd",
			"G:loop-recover-post",
			"G:loop-carried-recover",
		} {
			ln := lineOf(m)
			tgt, ok := byLine[ln]
			if !ok {
				t.Fatalf("expected %s (line %d) to be Eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
			if tgt.allPostUsesInvalidated() {
				t.Errorf("expected %s (line %d) to have clean post-use; postUses=%+v", m, ln, tgt.postUses)
			}
		}

		postDeferLn := lineOf("G:loop-defer-post")
		if tgt, ok := byLine[postDeferLn]; !ok || !tgt.allPostUsesInvalidated() {
			t.Errorf("G:loop-defer-post (line %d) expected invalidated=true; ok=%v tgt=%+v inelig=%q",
				postDeferLn, ok, tgt, ineligByLine[postDeferLn])
		}

		nonNilLn := lineOf("I:loop-ret-nonnil")
		if _, ok := byLine[nonNilLn]; ok {
			t.Errorf("I:loop-ret-nonnil (line %d) must NOT be Eligible", nonNilLn)
		}
		if reason := ineligByLine[nonNilLn]; reason != "reassigned before dereference" {
			t.Errorf("I:loop-ret-nonnil (line %d) reason = %q, want reassigned before dereference", nonNilLn, reason)
		}
	})

	t.Run("Item 3: guard inside direct sync IIFE protecting caller use is explicitly counted in Unsupported", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/iifecaller\n\ngo 1.24\n")
		lines := []string{
			`package iifecaller`,
			``,
			`type T struct{ X int }`,
			`func lookup() *T { return nil }`,
			``,
			// 3a. Sync IIFE panic guard protecting caller use (captured var) -> Unsupported[sync-iife-caller-use].
			`func SyncIIFEPanicProtectsCaller(p *T) int {`,
			`	func() {`,
			`		if p == nil { // U:panic-caller`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 3b. Sync IIFE return guard with caller use (captured var) -> Unsupported[sync-iife-caller-use].
			`func SyncIIFEReturnBeforeCaller(p *T) int {`,
			`	func() {`,
			`		if p == nil { // U:ret-caller`,
			`			return`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 3c. Sync IIFE panic guard on param bound to caller arg -> Unsupported[sync-iife-caller-use].
			`func SyncIIFEParamProtectsCaller(p *T) int {`,
			`	func(x *T) {`,
			`		if x == nil { // U:param-caller`,
			`			panic("nil")`,
			`		}`,
			`	}(p)`,
			`	return p.X`,
			`}`,
			``,
			// 3d. Nested sync IIFE panic guard protecting outer caller use -> Unsupported[sync-iife-caller-use].
			`func NestedSyncIIFEPanicProtectsCaller(p *T) int {`,
			`	func() {`,
			`		func() {`,
			`			if p == nil { // U:nested-caller`,
			`				panic("nil")`,
			`			}`,
			`		}()`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 3e. Positive control: guard inside sync IIFE with local use INSIDE IIFE stays Eligible.
			`func SyncIIFELocalUseEligible(p *T) int {`,
			`	return func() int {`,
			`		if p == nil { // G:iife-local`,
			`			return 0`,
			`		}`,
			`		return p.X`,
			`	}()`,
			`}`,
			``,
			// 3f. Negative controls: no caller use / local var / async go closure -> NOT counted as sync-iife-caller-use.
			`func SyncIIFENoCallerUse(p *T) {`,
			`	func() {`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`}`,
			``,
			`func SyncIIFELocalVarGuard(p *T) int {`,
			`	func() {`,
			`		q := lookup()`,
			`		if q == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func GoClosureNotSyncIIFE(p *T) int {`,
			`	go func() {`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "iifecaller.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(targets) != 1 || targets[0].site.Line != lineOf("G:iife-local") {
			t.Errorf("targets = %+v, want single eligible guard at G:iife-local (line %d)", targets, lineOf("G:iife-local"))
		}
		if len(inelig) != 3 {
			t.Errorf("inelig = %+v, want 3 no-subsequent-use negative controls", inelig)
		}
		for _, ig := range inelig {
			if ig.Reason != ineligibleNoSubsequentUse {
				t.Errorf("inelig %+v reason = %q, want %q", ig.Site, ig.Reason, ineligibleNoSubsequentUse)
			}
		}
		if got := unsupported[unsupportedSyncIIFECallerUse]; got != 4 {
			t.Errorf("unsupported[%s] = %d, want 4 (all=%v)", unsupportedSyncIIFECallerUse, got, unsupported)
		}
		totalAccounted := len(targets) + len(inelig) + unsupported[unsupportedSyncIIFECallerUse]
		if totalAccounted != 8 {
			t.Errorf("total accounted guards = %d, want 8 (1 eligible + 3 no-subsequent-use + 4 unsupported)", totalAccounted)
		}
	})

	t.Run("Item 4: deferFuncVarMayRecover gaps and visible recover() runtime-panic pre-panic joins", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/recovergaps\n\ngo 1.24\n")
		lines := []string{
			`package recovergaps`,
			``,
			`import "sync"`,
			``,
			`type T struct{ X int }`,
			`func safe() {}`,
			`func rec() { _ = recover() }`,
			`func work() {}`,
			``,
			// 4a. Uninitialized local func var `var cleanup func(); defer cleanup()` -> potentially recovering (forward & post-guard).
			`func UninitDeferFuncVarForward(p *T) int {`,
			`	func() {`,
			`		var cleanup func()`,
			`		defer cleanup()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:uninit-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func UninitDeferFuncVarPostGuard(p *T) int {`,
			`	if p == nil { // G:uninit-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		var cleanup func()`,
			`		defer cleanup()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 4b. Closure-mutated local func var `fn := safe; func() { fn = rec }(); defer fn()` -> potentially recovering.
			`func ClosureMutatedDeferVarForward(p *T) int {`,
			`	func() {`,
			`		fn := safe`,
			`		func() { fn = rec }()`,
			`		defer fn()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:clmut-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ClosureMutatedDeferVarPostGuard(p *T) int {`,
			`	if p == nil { // G:clmut-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		fn := safe`,
			`		func() { fn = rec }()`,
			`		defer fn()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 4c. Positive control: directly initialized non-recovering local func var stays non-recovering.
			`func DirectSafeDeferVarNonRecovering(p *T) int {`,
			`	func() {`,
			`		fn := safe`,
			`		defer fn()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // I:safe-defer-var`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// 4d. Explicit recover() + runtime panic ops (deref, slice index, map write, type assert, call) BEFORE p = &T{} -> Eligible.
			`func ExplicitRecoverDerefBeforeAssign(q *T) int {`,
			`	var p *T`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = q.X`,
			`		p = &T{X: 1}`,
			`	}()`,
			`	if p == nil { // G:rec-deref-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ExplicitRecoverDerefPostGuard(p, q *T) int {`,
			`	if p == nil { // G:rec-deref-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = q.X`,
			`		p = &T{X: 1}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func ExplicitRecoverRuntimeOpsBeforeAssign(s []int, m map[string]int, anyVal any) int {`,
			`	var p1, p2, p3, p4 *T`,
			`	func() {`,
			`		defer rec()`,
			`		_ = s[0]`,
			`		p1 = &T{X: 1}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		m["k"] = 1`,
			`		p2 = &T{X: 2}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = anyVal.(*T)`,
			`		p3 = &T{X: 3}`,
			`	}()`,
			`	func() {`,
			`		r := func() { _ = recover() }`,
			`		defer r()`,
			`		work()`,
			`		p4 = &T{X: 4}`,
			`	}()`,
			`	if p1 == nil { // G:rec-index`,
			`		return 0`,
			`	}`,
			`	if p2 == nil { // G:rec-mapwrite`,
			`		return 0`,
			`	}`,
			`	if p3 == nil { // G:rec-assert`,
			`		return 0`,
			`	}`,
			`	if p4 == nil { // G:rec-call`,
			`		return 0`,
			`	}`,
			`	return p1.X + p2.X + p3.X + p4.X`,
			`}`,
			``,
			// 4e. Negative controls: p = &T{} BEFORE panicking op -> Ineligible; non-recovering defer -> Ineligible.
			`func ExplicitRecoverAssignBeforeDerefIneligible(q *T) int {`,
			`	var p *T`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		p = &T{X: 1}`,
			`		_ = q.X`,
			`	}()`,
			`	if p == nil { // I:assign-before-deref`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func NonRecoveringDeferDerefIneligible(mu *sync.Mutex, q *T) int {`,
			`	var p *T`,
			`	func() {`,
			`		defer mu.Unlock()`,
			`		_ = q.X`,
			`		p = &T{X: 1}`,
			`	}()`,
			`	if p == nil { // I:nonrec-defer`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "recovergaps.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:uninit-fwd",
			"G:uninit-post",
			"G:clmut-fwd",
			"G:clmut-post",
			"G:rec-deref-fwd",
			"G:rec-deref-post",
			"G:rec-index",
			"G:rec-mapwrite",
			"G:rec-assert",
			"G:rec-call",
		} {
			ln := lineOf(m)
			if _, ok := byLine[ln]; !ok {
				t.Errorf("expected %s (line %d) to be Eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
		}

		for _, m := range []string{"I:safe-defer-var", "I:assign-before-deref", "I:nonrec-defer"} {
			ln := lineOf(m)
			if _, ok := byLine[ln]; ok {
				t.Errorf("expected %s (line %d) to be Ineligible, got Eligible", m, ln)
			}
			if ineligByLine[ln] == "" {
				t.Errorf("expected %s (line %d) in IneligibleGuards", m, ln)
			}
		}
	})

	t.Run("Item 5: altPos populated for selector, star, array index/slice, and map writes", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/altcol\n\ngo 1.24\n")
		lines := []string{
			`package altcol`,
			``,
			`type T struct{ Field int }`,
			``,
			`func UseSelector(p *T) int {`,
			`	if p == nil { // G:sel`,
			`		return 0`,
			`	}`,
			`	return p.Field // U:sel`,
			`}`,
			``,
			`func UseStar(p *int) int {`,
			`	if p == nil { // G:star`,
			`		return 0`,
			`	}`,
			`	return *p // U:star`,
			`}`,
			``,
			`func UseArrayIndex(a *[4]int) int {`,
			`	if a == nil { // G:arr-idx`,
			`		return 0`,
			`	}`,
			`	return a[0] // U:arr-idx`,
			`}`,
			``,
			`func UseArraySlice(a *[4]int) []int {`,
			`	if a == nil { // G:arr-slice`,
			`		return nil`,
			`	}`,
			`	return a[0:2] // U:arr-slice`,
			`}`,
			``,
			`func UseMapWrite(m map[string]int) {`,
			`	if m == nil { // G:map-write`,
			`		return`,
			`	}`,
			`	m["k"] = 1 // U:map-write`,
			`}`,
			``,
			`func UseMapInc(m map[string]int) {`,
			`	if m == nil { // G:map-inc`,
			`		return`,
			`	}`,
			`	m["k"]++ // U:map-inc`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "altcol.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		colOf := func(line int, tok string) int {
			idx := strings.Index(lines[line-1], tok)
			if idx < 0 {
				t.Fatalf("token %q not found on line %d (%q)", tok, line, lines[line-1])
			}
			return idx + 1
		}

		targets, _, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}

		type altCase struct {
			guardMarker string
			useMarker   string
			primaryTok  string
			altTok      string
			badCol      int
			ptrName     string
			isMap       bool
		}
		cases := []altCase{
			{"G:sel", "U:sel", "p.Field", "Field", 1, "p", false},
			{"G:star", "U:star", "*p", "p //", 1, "p", false},
			{"G:arr-idx", "U:arr-idx", "a[0]", "[0]", 1, "a", false},
			{"G:arr-slice", "U:arr-slice", "a[0:2]", "[0:2]", 1, "a", false},
			{"G:map-write", "U:map-write", `m["k"]`, `["k"]`, 1, "m", true},
			{"G:map-inc", "U:map-inc", `m["k"]++`, `["k"]++`, 1, "m", true},
		}

		for _, tc := range cases {
			tgt, ok := byLine[lineOf(tc.guardMarker)]
			if !ok {
				t.Fatalf("expected %s in targets", tc.guardMarker)
			}
			useLn := lineOf(tc.useMarker)
			wantCol := colOf(useLn, tc.primaryTok)
			wantAltCol := colOf(useLn, tc.altTok)
			if len(tgt.postUses) != 1 {
				t.Fatalf("%s postUses = %+v, want 1 use", tc.guardMarker, tgt.postUses)
			}
			got := tgt.postUses[0]
			if got.line != useLn || got.col != wantCol || got.altCol != wantAltCol {
				t.Errorf("%s postUse = (line=%d col=%d altCol=%d), want (line=%d col=%d altCol=%d)",
					tc.guardMarker, got.line, got.col, got.altCol, useLn, wantCol, wantAltCol)
			}
		}

		makeOracle := func(mode string) func(nilguard.Config) (*analysis.Analyzer, error) {
			return func(nilguard.Config) (*analysis.Analyzer, error) {
				return &analysis.Analyzer{
					Name: "altcol_oracle_" + mode,
					Doc:  "oracle anchoring on primary, secondary altCol, or unrelated column",
					Run: func(pass *analysis.Pass) (any, error) {
						for _, f := range pass.Files {
							tf := pass.Fset.File(f.Pos())
							if tf == nil || filepath.Base(tf.Name()) != "altcol.go" {
								continue
							}
							mutated := make(map[int]bool)
							ast.Inspect(f, func(n ast.Node) bool {
								if ifStmt, ok := n.(*ast.IfStmt); ok {
									if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
										mutated[tf.Line(ifStmt.Pos())] = true
									}
								}
								return true
							})
							for _, tc := range cases {
								if !mutated[lineOf(tc.guardMarker)] {
									continue
								}
								useLn := lineOf(tc.useMarker)
								var col int
								switch mode {
								case "primary":
									col = colOf(useLn, tc.primaryTok)
								case "alt":
									col = colOf(useLn, tc.altTok)
								case "bad":
									col = tc.badCol
								}
								cat := nilguard.CategoryUnguardedPointer
								msg := fmt.Sprintf(`unguarded use of pointer %q`, tc.ptrName)
								if tc.isMap {
									cat = nilguard.CategoryNilMapWrite
									msg = fmt.Sprintf(`nil map write on %q`, tc.ptrName)
								}
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(useLn) + token.Pos(col-1),
									Category: cat,
									Message:  msg,
								})
							}
						}
						return nil, nil
					},
				}, nil
			}
		}

		for _, mode := range []string{"primary", "alt"} {
			rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeOracle(mode))
			if err != nil {
				t.Fatalf("runGuardDeletionPackages(%s): %v", mode, err)
			}
			if rep.TotalGuards != len(cases) || rep.Detected != len(cases) || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 {
				t.Errorf("mode=%s report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v",
					mode, rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Results)
			}
		}

		badRep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeOracle("bad"))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(bad): %v", err)
		}
		if badRep.TotalGuards != len(cases) || badRep.Detected != 0 || badRep.Missed != len(cases) {
			t.Errorf("mode=bad report = Total:%d Detected:%d Missed:%d, want 0 detected / %d missed",
				badRep.TotalGuards, badRep.Detected, badRep.Missed, len(cases))
		}
	})

	t.Run("Edge cases: cond pairs, goto-loop IIFE, return-vs-panic IIFE caller, and runtime panic ops", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/edge5\n\ngo 1.24\n")
		reqDir := filepath.Join(dir, "stretchr", "testify", "require")
		if err := os.MkdirAll(reqDir, 0o755); err != nil {
			t.Fatalf("MkdirAll: %v", err)
		}
		writeTestFile(t, filepath.Join(reqDir, "require.go"), `package require
type TestingT interface{}
func True(t TestingT, v bool, args ...any) {}
func False(t TestingT, v bool, args ...any) {}
`)
		lines := []string{
			`package edge5`,
			``,
			`import (`,
			`	"encoding/json"`,
			`	"log"`,
			`	"os"`,
			`	"example.com/edge5/stretchr/testify/require"`,
			`)`,
			``,
			`type T struct{ X int }`,
			`func (T) ValM() {}`,
			`type Wrap struct{ P *T }`,
			`type I interface{ M() }`,
			`func lookup() *T { return nil }`,
			`var extCleanup = func() { _ = os.Stdout }`,
			`func useInt(int) {}`,
			`func noop() {}`,
			``,
			// Item 1 edge cases: negations, bool-const comparisons, eq/uneq pairs, and testify require inside loops.
			`func LoopCondEdgeCases(t require.TestingT, cond bool, b []byte, p, q *T) int {`,
			`	if p == nil { // G:edge-not-eq`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X`,
			`		if !(p != nil && json.Unmarshal(b, &p) == nil) == false {`,
			`			if p == q && q != nil {`,
			`				continue`,
			`			}`,
			`			if p != q && q == nil {`,
			`				continue`,
			`			}`,
			`		}`,
			`		if false && json.Unmarshal(b, &p) != nil {`,
			`			return 0`,
			`		}`,
			`		if true || json.Unmarshal(b, &p) != nil {`,
			`			continue`,
			`		}`,
			`		require.True(t, p != nil && json.Unmarshal(b, &p) == nil, "msg")`,
			`		require.False(t, p == nil || json.Unmarshal(b, &p) != nil, "msg")`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func PostCondPairsAndRequire(t require.TestingT, c bool, b []byte, p, q, r *T) int {`,
			`	if p == nil { // G:post-pairs`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		if q == r && q == nil && p != r {`,
			`			return 0`,
			`		}`,
			`		if q == r && q != nil && p == r {`,
			`			return 0`,
			`		}`,
			`		require.False(t, p == nil || json.Unmarshal(b, &p) != nil, "msg")`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// Item 2 edge cases: goto-labeled for & range loops inside sync IIFE + continue-based back-edge.
			`func GotoLoopInSyncIIFE(c bool, xs []int) int {`,
			`	p := &T{X: 1}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			if c {`,
			`				goto insideFor`,
			`			}`,
			`			continue`,
			`		insideFor:`,
			`			defer func() { p = nil }()`,
			`			p = lookup()`,
			`			return`,
			`		}`,
			`	}()`,
			`	q := &T{X: 2}`,
			`	func() {`,
			`		for range xs {`,
			`			if c {`,
			`				goto insideRange`,
			`			}`,
			`			continue`,
			`		insideRange:`,
			`			defer func() { _ = recover() }()`,
			`			q = lookup()`,
			`			return`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:goto-for-iife`,
			`		return 0`,
			`	}`,
			`	if q == nil { // G:goto-range-iife`,
			`		return 0`,
			`	}`,
			`	return p.X + q.X`,
			`}`,
			``,
			`func ContinueLoopRecoverInPostSyncIIFE(p *T, c bool) int {`,
			`	if p == nil { // G:cont-loop-recover`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			if c {`,
			`				defer func() { _ = recover() }()`,
			`				continue`,
			`			}`,
			`			if p == nil {`,
			`				panic("nil")`,
			`			}`,
			`			return`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// Item 3 edge cases: trailing return (reaches caller -> unsupported), trailing unconditional panic (cannot reach caller), param sub-path.
			`func SyncIIFETrailingReturnVsPanic(p *T, w *Wrap, c bool) int {`,
			`	func() {`,
			`		if p == nil { // U:trailing-ret`,
			`			panic("nil")`,
			`		}`,
			`		if c {`,
			`			return`,
			`		}`,
			`		panic("other")`,
			`	}()`,
			`	func() {`,
			`		if p == nil { // NOT:always-panic`,
			`			panic("nil")`,
			`		}`,
			`		panic("always")`,
			`	}()`,
			`	func(s *Wrap) {`,
			`		if s.P == nil { // U:param-subpath`,
			`			panic("nil")`,
			`		}`,
			`	}(w)`,
			`	return p.X + w.P.X`,
			`}`,
			``,
			// Item 4 edge cases: log.Panic with opaque defer (non-explicit recover) + range-written defer var + diverse runtime panic ops.
			`func OpaqueDeferLogPanicAndRangeVar(p *T, fnCh chan func()) int {`,
			`	func() {`,
			`		defer extCleanup()`,
			`		if p == nil {`,
			`			log.Panic("nil")`,
			`		}`,
			`	}()`,
			`	func() {`,
			`		fn := noop`,
			`		func() {`,
			`			for fn = range fnCh {`,
			`			}`,
			`		}()`,
			`		defer fn()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:log-panic-opaque`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ExplicitRecoverAllRuntimePanicOps(q *T, arr *[2]int, s []int, ch chan int, iface I, m map[any]int, a, b int, anyVal any) int {`,
			`	var p1, p2, p3, p4, p5, p6, p7, p8, p9, p10 *T`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a / b`,
			`		p1 = &T{X: 1}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = ([2]int)(s)`,
			`		p2 = &T{X: 2}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = s[0:1]`,
			`		p3 = &T{X: 3}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		close(ch)`,
			`		p4 = &T{X: 4}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		ch <- 1`,
			`		p5 = &T{X: 5}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = iface.M`,
			`		p6 = &T{X: 6}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		delete(m, anyVal)`,
			`		p7 = &T{X: 7}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		for _, v := range arr {`,
			`			_ = v`,
			`		}`,
			`		p8 = &T{X: 8}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		switch q.X {`,
			`		case 1:`,
			`		}`,
			`		p9 = &T{X: 9}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		switch anyVal.(type) {`,
			`		case int:`,
			`		}`,
			`		go useInt(q.X)`,
			`		defer useInt(q.X)`,
			`		_ = q.ValM`,
			`		p10 = &T{X: 10}`,
			`	}()`,
			`	if p1 == nil { // G:rp1`,
			`		return 0`,
			`	}`,
			`	if p2 == nil { // G:rp2`,
			`		return 0`,
			`	}`,
			`	if p3 == nil { // G:rp3`,
			`		return 0`,
			`	}`,
			`	if p4 == nil { // G:rp4`,
			`		return 0`,
			`	}`,
			`	if p5 == nil { // G:rp5`,
			`		return 0`,
			`	}`,
			`	if p6 == nil { // G:rp6`,
			`		return 0`,
			`	}`,
			`	if p7 == nil { // G:rp7`,
			`		return 0`,
			`	}`,
			`	if p8 == nil { // G:rp8`,
			`		return 0`,
			`	}`,
			`	if p9 == nil { // G:rp9`,
			`		return 0`,
			`	}`,
			`	if p10 == nil { // G:rp10`,
			`		return 0`,
			`	}`,
			`	return p1.X + p2.X + p3.X + p4.X + p5.X + p6.X + p7.X + p8.X + p9.X + p10.X`,
			`}`,
			``,
			// Post-guard sync IIFE explicit-recover runtime panic on switch/typeswitch/for/range + const &&/|| + generic/map/conv panics.
			`func ExplicitRecoverPostAndGeneric[S ~[]int](p, q *T, xs S, s []int, arr *[2]int, m map[any]int, anyVal any, flag bool) int {`,
			`	if p == nil { // G:rec-post-ctrl`,
			`		return 0`,
			`	}`,
			`	ok1 := true && flag`,
			`	ok2 := false || !flag`,
			`	_ = ok1 && ok2`,
			`	if p == q && (true && flag) && (false || flag) && (q != nil) {`,
			`		_ = p.X`,
			`	}`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		switch v := q.X; v {`,
			`		case 1:`,
			`			return`,
			`			_ = v`,
			`		}`,
			`		switch v := q.X; anyVal.(type) {`,
			`		case int:`,
			`			_ = v`,
			`		}`,
			`		for i := q.X; i < 1; i++ {`,
			`			_ = xs[0]`,
			`			_ = m[anyVal]`,
			`			_ = (*[2]int)(s)`,
			`		}`,
			`		for _, v := range arr {`,
			`			_ = v`,
			`		}`,
			`		p = &T{X: 1}`,
			`	}()`,
			`	for flag {`,
			`		if p == q && useBool() && q != nil {`,
			`			break`,
			`		}`,
			`	}`,
			`	if p == q && useBool() && q != nil {`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			`func useBool() bool { return false }`,
		}
		writeTestFile(t, filepath.Join(dir, "edge5.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:goto-for-iife",
			"G:goto-range-iife",
			"G:cont-loop-recover",
			"G:log-panic-opaque",
			"G:rec-post-ctrl",
			"G:rp1", "G:rp2", "G:rp3", "G:rp4", "G:rp5", "G:rp6", "G:rp7", "G:rp8", "G:rp9", "G:rp10",
		} {
			ln := lineOf(m)
			if _, ok := byLine[ln]; !ok {
				t.Errorf("expected %s (line %d) to be Eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
		}
		if tgt, ok := byLine[lineOf("G:post-pairs")]; !ok || !tgt.allPostUsesInvalidated() {
			t.Errorf("G:post-pairs expected invalidated=true; ok=%v tgt=%+v", ok, tgt)
		}
		// 4 sync-iife-caller-use guards: ContinueLoopRecoverInPostSyncIIFE, U:trailing-ret, U:param-subpath,
		// and OpaqueDeferLogPanicAndRangeVar's panic guard (NOT:always-panic cannot reach caller; log.Panic is non-return-exit).
		if got := unsupported[unsupportedSyncIIFECallerUse]; got != 4 {
			t.Errorf("unsupported[%s] = %d, want 4 (all=%v)", unsupportedSyncIIFECallerUse, got, unsupported)
		}
		if got := unsupported["non-return-exit"]; got != 1 {
			t.Errorf("unsupported[non-return-exit] = %d, want 1 (all=%v)", got, unsupported)
		}
	})
}

func TestExprMayPanicShiftsAndInterfaceEquality(t *testing.T) {
	t.Run("direct exprMayPanic and simpleStmtMayPanic cases", func(t *testing.T) {
		src := `package panicexpr

type Box struct {
	V any
}
type SafeBox struct {
	X int
	P *Box
}
type SignedInt interface{ ~int | ~int64 }
type UnsignedInt interface{ ~uint | ~uint64 }

func checks[S SignedInt, U UnsignedInt, C comparable](
	x int,
	n int,
	u uint,
	s S,
	ug U,
	a, b any,
	box1, box2 Box,
	sb1, sb2 SafeBox,
	arr1, arr2 [2]any,
	empty1, empty2 [0]any,
	c1, c2 C,
	mb map[Box]int,
) {
	// Panicking shifts & compound shifts & generic division
	_ = x << n         // P:shl-signed
	_ = x >> n         // P:shr-signed
	_ = x << s         // P:shl-generic-signed
	_ = s / s          // P:quo-generic-int
	x <<= n            // PS:shl-assign-signed
	x >>= n            // PS:shr-assign-signed
	x /= n             // PS:quo-assign-int
	x %= n             // PS:rem-assign-int
	// Non-panicking shifts & generic comparable union equality
	_ = x << 2         // NP:shl-const
	_ = x >> 0         // NP:shr-const
	_ = x << u         // NP:shl-uint
	_ = x >> ug        // NP:shr-generic-uint
	_ = s == s         // NP:eql-generic-int
	x <<= u            // NPS:shl-assign-uint
	x /= 2             // NPS:quo-assign-nonzero
	// Panicking interface/struct/array/type-param equalities and map ops
	_ = a == b         // P:eql-any
	_ = a != b         // P:neq-any
	_ = a == 1         // P:eql-any-int
	_ = box1 == box2   // P:eql-box-iface
	_ = arr1 == arr2   // P:eql-arr-iface
	_ = c1 == c2       // P:eql-comparable-tp
	_ = mb[box1]       // P:map-idx-box-iface
	delete(mb, box1)   // P:map-del-box-iface
	// Non-panicking equalities
	_ = a == nil       // NP:eql-any-nil
	_ = nil != a       // NP:neq-nil-any
	_ = x == n         // NP:eql-int
	_ = sb1 == sb2     // NP:eql-safebox-ptr
	_ = empty1 == empty2 // NP:eql-empty-arr
}
`
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, "panicexpr.go", src, parser.ParseComments)
		if err != nil {
			t.Fatalf("ParseFile: %v", err)
		}
		info := &types.Info{
			Types:      make(map[ast.Expr]types.TypeAndValue),
			Defs:       make(map[*ast.Ident]types.Object),
			Uses:       make(map[*ast.Ident]types.Object),
			Selections: make(map[*ast.SelectorExpr]*types.Selection),
		}
		tcfg := &types.Config{}
		if _, err := tcfg.Check("panicexpr", fset, []*ast.File{f}, info); err != nil {
			t.Fatalf("types.Config.Check: %v", err)
		}

		srcLines := strings.Split(src, "\n")
		markerAtLine := make(map[int]string)
		for i, l := range srcLines {
			if _, after, ok := strings.Cut(l, "// "); ok {
				markerAtLine[i+1] = strings.TrimSpace(after)
			}
		}

		var fnBody *ast.BlockStmt
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Name.Name == "checks" {
				fnBody = fd.Body
			}
		}
		if fnBody == nil {
			t.Fatalf("checks body not found")
		}

		checked := 0
		for _, stmt := range fnBody.List {
			ln := fset.Position(stmt.Pos()).Line
			marker := markerAtLine[ln]
			if marker == "" {
				continue
			}
			checked++
			switch {
			case strings.HasPrefix(marker, "P:"):
				var expr ast.Expr
				switch s := stmt.(type) {
				case *ast.AssignStmt:
					expr = s.Rhs[0]
				case *ast.ExprStmt:
					expr = s.X
				}
				if !exprMayPanic(info, expr) {
					t.Errorf("%s (line %d): exprMayPanic = false, want true", marker, ln)
				}
			case strings.HasPrefix(marker, "NP:"):
				assign := stmt.(*ast.AssignStmt)
				if exprMayPanic(info, assign.Rhs[0]) {
					t.Errorf("%s (line %d): exprMayPanic = true, want false", marker, ln)
				}
			case strings.HasPrefix(marker, "PS:"):
				if !simpleStmtMayPanic(info, stmt) {
					t.Errorf("%s (line %d): simpleStmtMayPanic = false, want true", marker, ln)
				}
			case strings.HasPrefix(marker, "NPS:"):
				if simpleStmtMayPanic(info, stmt) {
					t.Errorf("%s (line %d): simpleStmtMayPanic = true, want false", marker, ln)
				}
			}
		}
		if checked != 28 {
			t.Fatalf("checked %d marked statements, want 28", checked)
		}
	})

	t.Run("sync IIFE recover preserves pre-panic state on signed shifts and interface equality", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/iifepanic\n\ngo 1.25\n")
		lines := []string{
			`package iifepanic`,
			``,
			`type User struct{ X int }`,
			`type Box struct{ V any }`,
			``,
			`func SignedShiftRecoverForward(p *User, n int) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = 1 << n`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // E:shift-signed-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func UnsignedShiftRecoverForward(p *User, u uint) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = 1 << u`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // I:shift-uint-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func InterfaceEqRecoverForward(p *User, a, b any) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a == b`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // E:iface-eq-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func BoxInterfaceEqRecoverForward(p *User, b1, b2 Box) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = b1 == b2`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // E:box-eq-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func InterfaceNilEqRecoverForward(p *User, a any) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a == nil`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // I:iface-nil-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func SignedShiftAndIfaceEqRecoverPostGuard(p1, p2 *User, n int, a, b any) int {`,
			`	if p1 == nil { // E:shift-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = 1 << n`,
			`		p1 = &User{X: 1}`,
			`	}()`,
			`	if p2 == nil { // E:iface-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a != b`,
			`		p2 = &User{X: 2}`,
			`	}()`,
			`	return p1.X + p2.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "iifepanic.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{"E:shift-signed-fwd", "E:iface-eq-fwd", "E:box-eq-fwd", "E:shift-post", "E:iface-post"} {
			ln := lineOf(m)
			if _, ok := byLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
		}
		for _, m := range []string{"I:shift-uint-fwd", "I:iface-nil-fwd"} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got == "" {
				t.Errorf("%s (line %d) expected Ineligible, got Eligible", m, ln)
			}
		}
	})
}

func TestReviewFindingsPolicyAlignment(t *testing.T) {
	t.Run("Finding 2: bare-local copy resets path depth to 0 in strict mode (u.Profile.Addr.Geo and n = n.Next chains)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/rpathdepth\n\ngo 1.25\n")
		lines := []string{
			`package rpathdepth`,
			``,
			`type Leaf struct{ X int }`,
			`type Geo struct{ X int; TooDeep *Leaf }`,
			`type Addr struct{ Geo *Geo }`,
			`type Profile struct{ Addr *Addr }`,
			`type User struct{ Profile *Profile }`,
			`type Req struct{ User *User }`,
			`type Node struct{ Next *Node; Val int }`,
			``,
			`func CopyDepth3Eligible(req *Req) int {`,
			`	if req == nil || req.User == nil {`,
			`		return 0`,
			`	}`,
			`	u := req.User`,
			`	if u == nil || u.Profile == nil || u.Profile.Addr == nil {`,
			`		return 0`,
			`	}`,
			`	if u.Profile.Addr.Geo == nil { // G:depth3-copy`,
			`		return 0`,
			`	}`,
			`	return u.Profile.Addr.Geo.X`,
			`}`,
			``,
			`func CopyDepth4TooDeep(req *Req) int {`,
			`	if req == nil || req.User == nil {`,
			`		return 0`,
			`	}`,
			`	u := req.User`,
			`	if u == nil || u.Profile == nil || u.Profile.Addr == nil || u.Profile.Addr.Geo == nil {`,
			`		return 0`,
			`	}`,
			`	if u.Profile.Addr.Geo.TooDeep == nil { // U:depth4-copy`,
			`		return 0`,
			`	}`,
			`	return u.Profile.Addr.Geo.TooDeep.X`,
			`}`,
			``,
			`func RepeatedNextHopsEligible(n *Node) int {`,
			`	if n == nil { // G:hop0`,
			`		return 0`,
			`	}`,
			`	n = n.Next`,
			`	if n == nil { // G:hop1`,
			`		return 0`,
			`	}`,
			`	n = n.Next`,
			`	if n == nil { // G:hop2`,
			`		return 0`,
			`	}`,
			`	n = n.Next`,
			`	if n == nil { // G:hop3`,
			`		return 0`,
			`	}`,
			`	if n.Next == nil { // G:hop4-next`,
			`		return 0`,
			`	}`,
			`	return n.Next.Val`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		eligByLine := make(map[int]string, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt.site.Pointer
		}
		for _, tc := range []struct {
			marker string
			ptr    string
		}{
			{"G:depth3-copy", "u.Profile.Addr.Geo"},
			{"G:hop0", "n"},
			{"G:hop1", "n"},
			{"G:hop2", "n"},
			{"G:hop3", "n"},
			{"G:hop4-next", "n.Next"},
		} {
			ln := lineOf(tc.marker)
			if eligByLine[ln] != tc.ptr {
				t.Errorf("%s (line %d) eligible ptr = %q, want %q; ineligible=%+v unsupported=%v",
					tc.marker, ln, eligByLine[ln], tc.ptr, ineligible, unsupported)
			}
		}
		if unsupported["path-too-deep"] != 1 {
			t.Errorf("unsupported[path-too-deep] = %d, want 1 (all=%v)", unsupported["path-too-deep"], unsupported)
		}
	})

	t.Run("Finding 3: exported package vars are NOT guaranteed non-nil in strict mode, contrasting with unexported", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/expkgvar\n\ngo 1.25\n")
		lines := []string{
			`package expkgvar`,
			``,
			`type DB struct{ X int }`,
			`type Config struct{ X int; DB *DB }`,
			``,
			`var Default = &Config{X: 1}`,
			`var defaultCfg = &Config{X: 2}`,
			``,
			`func ExportedDirectGuard() int {`,
			`	if Default == nil { // G:exp-direct`,
			`		return 0`,
			`	}`,
			`	return Default.X`,
			`}`,
			``,
			`func ExportedCopyGuard() int {`,
			`	d := Default`,
			`	if d == nil { // G:exp-copy`,
			`		return 0`,
			`	}`,
			`	return d.X`,
			`}`,
			``,
			`func ExportedPrefixGuards() int {`,
			`	if Default == nil { // G:exp-prefix-base`,
			`		return 0`,
			`	}`,
			`	if Default.DB == nil { // G:exp-prefix-db`,
			`		return 0`,
			`	}`,
			`	return Default.DB.X`,
			`}`,
			``,
			`func ExportedUnguardedPrefixMasksDB() int {`,
			`	if Default.DB == nil { // I:exp-unguarded-prefix`,
			`		return 0`,
			`	}`,
			`	return Default.DB.X`,
			`}`,
			``,
			`func UnexportedDirectGuard() int {`,
			`	if defaultCfg == nil { // I:unexp-direct`,
			`		return 0`,
			`	}`,
			`	return defaultCfg.X`,
			`}`,
			``,
			`func UnexportedCopyGuard() int {`,
			`	d := defaultCfg`,
			`	if d == nil { // I:unexp-copy`,
			`		return 0`,
			`	}`,
			`	return d.X`,
			`}`,
			``,
			`func UnexportedPrefixDBGuard() int {`,
			`	if defaultCfg.DB == nil { // G:unexp-prefix-db`,
			`		return 0`,
			`	}`,
			`	return defaultCfg.DB.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		eligByLine := make(map[int]string, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt.site.Pointer
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, tc := range []struct {
			marker string
			ptr    string
		}{
			{"G:exp-direct", "Default"},
			{"G:exp-copy", "d"},
			{"G:exp-prefix-base", "Default"},
			{"G:exp-prefix-db", "Default.DB"},
			{"G:unexp-prefix-db", "defaultCfg.DB"},
		} {
			ln := lineOf(tc.marker)
			if eligByLine[ln] != tc.ptr {
				t.Errorf("%s (line %d) eligible ptr = %q, want %q; inelig=%q unsupported=%v",
					tc.marker, ln, eligByLine[ln], tc.ptr, ineligByLine[ln], unsupported)
			}
		}
		for _, tc := range []struct {
			marker string
			substr string
		}{
			{"I:exp-unguarded-prefix", "outer pointer prefix Default is unguarded"},
			{"I:unexp-direct", "non-nil package var initialized with address-of expression"},
			{"I:unexp-copy", "non-nil origin: address-of expression"},
		} {
			ln := lineOf(tc.marker)
			if !strings.Contains(ineligByLine[ln], tc.substr) {
				t.Errorf("%s (line %d) ineligible reason = %q, want substring %q", tc.marker, ln, ineligByLine[ln], tc.substr)
			}
		}
	})

	t.Run("Finding 4: [R-COPY] must-equal producers 2-5 (comma-ok map, map/slice/ptr-array/value-array ranges) and back-edge suppression", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/copyprod\n\ngo 1.25\n")
		lines := []string{
			`package copyprod`,
			``,
			`type T struct{ X int }`,
			`type Node struct{ ParentID string; Val int }`,
			``,
			// Producer 2: v, ok := m[k]
			`func CommaOkMapGuardProtectsMapElem(m map[string]*T, k string) int {`,
			`	v, ok := m[k]`,
			`	if !ok {`,
			`		return 0`,
			`	}`,
			`	if v == nil { // G:p2-direct`,
			`		return 0`,
			`	}`,
			`	return m[k].X`,
			`}`,
			``,
			`func CommaOkMapRedundantSecondGuard(m map[string]*T, k string) int {`,
			`	v, ok := m[k]`,
			`	if !ok {`,
			`		return 0`,
			`	}`,
			`	if v == nil { // I:p2-first`,
			`		return 0`,
			`	}`,
			`	if m[k] == nil { // I:p2-second`,
			`		return 0`,
			`	}`,
			`	return m[k].X`,
			`}`,
			``,
			`func CommaOkMapRedundantSecondGuardUncheckedOk(m map[string]*T, k string) int {`,
			`	v, ok := m[k]`,
			`	_ = ok`,
			`	if v == nil { // I:p2-unck-first`,
			`		return 0`,
			`	}`,
			`	if m[k] == nil { // I:p2-unck-second`,
			`		return 0`,
			`	}`,
			`	return m[k].X`,
			`}`,
			``,
			`func CommaOkMapGuardBeforeLookupProtectsV(m map[string]*T, k string) int {`,
			`	if m[k] == nil { // G:p2-before-mk`,
			`		return 0`,
			`	}`,
			`	v, ok := m[k]`,
			`	_ = ok`,
			`	return v.X`,
			`}`,
			``,
			`func CommaOkMapKeyMutationBreaksLink(m map[string]*T, k, other string) int {`,
			`	v, ok := m[k]`,
			`	if !ok {`,
			`		return 0`,
			`	}`,
			`	k = other`,
			`	if v == nil { // G:p2-broken-v`,
			`		return 0`,
			`	}`,
			`	if m[k] == nil { // G:p2-broken-mk`,
			`		return 0`,
			`	}`,
			`	return v.X + m[k].X`,
			`}`,
			``,
			`func CommaOkSelfKeyedSuppressesLink(nodes map[string]*Node, node *Node) int {`,
			`	if nodes == nil || node == nil {`,
			`		return 0`,
			`	}`,
			`	var ok bool`,
			`	node, ok = nodes[node.ParentID]`,
			`	if !ok {`,
			`		return 0`,
			`	}`,
			`	if node == nil { // G:p2-self-v`,
			`		return 0`,
			`	}`,
			`	if nodes[node.ParentID] == nil { // G:p2-self-mk`,
			`		return 0`,
			`	}`,
			`	return node.Val + nodes[node.ParentID].Val`,
			`}`,
			``,
			// Producer 3: for k, v := range m
			`func MapRangeGuardProtectsMapElem(m map[string]*T) int {`,
			`	sum := 0`,
			`	for k, v := range m {`,
			`		if v == nil { // G:p3-direct`,
			`			return 0`,
			`		}`,
			`		sum += m[k].X`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func MapRangeBackEdgeReassignSuppressesLink(m, other map[string]*T) int {`,
			`	sum := 0`,
			`	for k, v := range m {`,
			`		if v == nil { // G:p3-backedge-v`,
			`			return 0`,
			`		}`,
			`		if m[k] == nil { // G:p3-backedge-mk`,
			`			return 0`,
			`		}`,
			`		sum += v.X + m[k].X`,
			`		m = other`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// Producer 4: for i, v := range items (slice & *[N]*T)
			`func SliceRangeGuardProtectsIndexElem(items []*T) int {`,
			`	sum := 0`,
			`	for i, v := range items {`,
			`		if v == nil { // G:p4-slice`,
			`			return 0`,
			`		}`,
			`		sum += items[i].X`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func PtrArrayRangeGuardProtectsIndexElem(p *[2]*T) int {`,
			`	if p == nil { // G:p4-ptrarr-base`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for i, v := range p {`,
			`		if v == nil { // G:p4-ptrarr-elem`,
			`			return 0`,
			`		}`,
			`		sum += p[i].X`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func SliceRangeBackEdgeReassignSuppressesLink(items, other []*T) int {`,
			`	sum := 0`,
			`	for i, v := range items {`,
			`		if v == nil { // G:p4-backedge-v`,
			`			return 0`,
			`		}`,
			`		if items[i] == nil { // G:p4-backedge-idx`,
			`			return 0`,
			`		}`,
			`		sum += v.X + items[i].X`,
			`		items = other`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// Producer 5: for i, v := range arr (value array [N]*T)
			`func ValueArrayRangeGuardProtectsIndexElem(arr [2]*T) int {`,
			`	sum := 0`,
			`	for i, v := range arr {`,
			`		if v == nil { // G:p5-readonly`,
			`			return 0`,
			`		}`,
			`		sum += arr[i].X`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func ValueArrayRangeBackEdgeMutationSuppressesLink(arr [2]*T) int {`,
			`	sum := 0`,
			`	for i, v := range arr {`,
			`		if v == nil { // G:p5-mut-v`,
			`			return 0`,
			`		}`,
			`		if arr[i] == nil { // G:p5-mut-idx`,
			`			return 0`,
			`		}`,
			`		sum += v.X + arr[i].X`,
			`		arr[1] = nil`,
			`	}`,
			`	return sum`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		eligByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, tc := range []struct {
			marker    string
			ptr       string
			wantMatch string
		}{
			{"G:p2-direct", "v", "m[k]"},
			{"G:p2-before-mk", "m[k]", "v"},
			{"G:p2-broken-v", "v", "v"},
			{"G:p2-broken-mk", "m[k]", "m[k]"},
			{"G:p2-self-v", "node", "node"},
			{"G:p2-self-mk", "nodes[node.ParentID]", "nodes[node.ParentID]"},
			{"G:p3-direct", "v", "m[k]"},
			{"G:p3-backedge-v", "v", "v"},
			{"G:p3-backedge-mk", "m[k]", "m[k]"},
			{"G:p4-slice", "v", "items[i]"},
			{"G:p4-ptrarr-base", "p", "p"},
			{"G:p4-ptrarr-elem", "v", "p[i]"},
			{"G:p4-backedge-v", "v", "v"},
			{"G:p4-backedge-idx", "items[i]", "items[i]"},
			{"G:p5-readonly", "v", "arr[i]"},
			{"G:p5-mut-v", "v", "v"},
			{"G:p5-mut-idx", "arr[i]", "arr[i]"},
		} {
			ln := lineOf(tc.marker)
			gt, ok := eligByLine[ln]
			if !ok || gt.site.Pointer != tc.ptr {
				t.Errorf("%s (line %d) eligible = %v (%q), want %q; inelig=%q unsupported=%v",
					tc.marker, ln, ok, gt.site.Pointer, tc.ptr, ineligByLine[ln], unsupported)
				continue
			}
			if !gt.matchesDiagTarget(tc.wantMatch) {
				t.Errorf("%s (line %d) matchTargets=%v missing %q", tc.marker, ln, gt.matchTargets, tc.wantMatch)
			}
		}
		if r := ineligByLine[lineOf("I:p2-first")]; r != "subsequent dereference independently nil-guarded" && r != "redundant before subsequent nil check" {
			t.Errorf("I:p2-first reason = %q, want independently nil-guarded / redundant", r)
		}
		if r := ineligByLine[lineOf("I:p2-second")]; r != "already guarded by dominating nil check" {
			t.Errorf("I:p2-second reason = %q, want already guarded by dominating nil check", r)
		}
		if r := ineligByLine[lineOf("I:p2-unck-first")]; r != "subsequent dereference independently nil-guarded" && r != "redundant before subsequent nil check" {
			t.Errorf("I:p2-unck-first reason = %q, want independently nil-guarded / redundant", r)
		}
		if r := ineligByLine[lineOf("I:p2-unck-second")]; r != "already guarded by dominating nil check" {
			t.Errorf("I:p2-unck-second reason = %q, want already guarded by dominating nil check", r)
		}
		if len(targets) != 17 || len(ineligible) != 4 {
			t.Errorf("accounting mismatch: eligible=%d ineligible=%d unsupported=%v, want 17 eligible + 4 ineligible",
				len(targets), len(ineligible), unsupported)
		}
	})

	t.Run("Finding 5: infeasible edge pruning for hard-proven non-nil and knownNil (not policy-trusted/demoted)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/infeasible\n\ngo 1.25\n")
		lines := []string{
			`package infeasible`,
			``,
			`type T struct{ X int }`,
			`type Srv struct{ Conn *T }`,
			`func (s *Srv) Reset() {}`,
			`func load() *T         { return nil }`,
			`func open() (*T, error) { return &T{}, nil }`,
			``,
			// Hard-proven non-nil: `if p == nil { p = load() }` is infeasible and pruned.
			`func HardProvenPrunesContradictoryBranch() int {`,
			`	p := &T{}`,
			`	if p == nil {`,
			`		p = load()`,
			`	}`,
			`	if p == nil { // I:hard-proven`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// knownNil: `if p != nil { p = load() }` is infeasible and pruned, so else `&T{}` dominates.
			`func KnownNilPrunesElseAllocDominates() int {`,
			`	var p *T`,
			`	if p != nil {`,
			`		p = load()`,
			`	} else {`,
			`		p = &T{}`,
			`	}`,
			`	if p == nil { // I:known-nil-else-alloc`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// knownNil: `if p != nil { p = &T{} }` is infeasible and pruned, so p stays knownNil (eligible guard).
			`func KnownNilPrunesTrueAlloc() int {`,
			`	var p *T`,
			`	if p != nil {`,
			`		p = &T{}`,
			`	}`,
			`	if p == nil { // G:known-nil-stays-eligible`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// Policy-trusted (val, err): NOT hard-proven, so `if res == nil { res = load() }` is NOT pruned!
			`func PolicyTrustedErrGuardedNotPruned() int {`,
			`	res, err := open()`,
			`	if err != nil {`,
			`		return 0`,
			`	}`,
			`	if res == nil {`,
			`		res = load()`,
			`	}`,
			`	if res == nil { // G:err-guarded-not-pruned`,
			`		return 0`,
			`	}`,
			`	return res.X`,
			`}`,
			``,
			// Demoted softNonNil after s.Reset(): NOT hard-proven, so `if s.Conn == nil { s.Conn = load() }` is NOT pruned!
			`func DemotedSoftNonNilNotPruned(s *Srv) int {`,
			`	if s == nil || s.Conn == nil {`,
			`		return 0`,
			`	}`,
			`	s.Reset()`,
			`	if s.Conn == nil {`,
			`		s.Conn = load()`,
			`	}`,
			`	if s.Conn == nil { // G:soft-non-nil-not-pruned`,
			`		return 0`,
			`	}`,
			`	return s.Conn.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		eligByLine := make(map[int]string, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt.site.Pointer
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, tc := range []struct {
			marker string
			substr string
		}{
			{"I:hard-proven", "non-nil origin: address-of expression"},
			{"I:known-nil-else-alloc", "non-nil origin: address-of expression"},
		} {
			ln := lineOf(tc.marker)
			if !strings.Contains(ineligByLine[ln], tc.substr) {
				t.Errorf("%s (line %d) ineligible = %q, want substring %q (elig=%q unsupported=%v)",
					tc.marker, ln, ineligByLine[ln], tc.substr, eligByLine[ln], unsupported)
			}
		}
		for _, tc := range []struct {
			marker string
			ptr    string
		}{
			{"G:known-nil-stays-eligible", "p"},
			{"G:err-guarded-not-pruned", "res"},
			{"G:soft-non-nil-not-pruned", "s.Conn"},
		} {
			ln := lineOf(tc.marker)
			if eligByLine[ln] != tc.ptr {
				t.Errorf("%s (line %d) eligible = %q, want %q (inelig=%q unsupported=%v)",
					tc.marker, ln, eligByLine[ln], tc.ptr, ineligByLine[ln], unsupported)
			}
		}
	})

	t.Run("Finding 7: pass-only fn(p) is Ineligible (pass-only), distinct from Box{U: p} and unsafe.Pointer(p) Unsupported", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/passonly\n\ngo 1.25\n")
		lines := []string{
			`package passonly`,
			``,
			`import "unsafe"`,
			``,
			`type T struct{ X int }`,
			`type Box struct{ U *T }`,
			`func consume(p *T) {}`,
			`func usePtr(p unsafe.Pointer) {}`,
			``,
			`func DirectPassOnly(p *T) {`,
			`	if p == nil { // I:direct-pass-only`,
			`		return`,
			`	}`,
			`	consume(p)`,
			`}`,
			``,
			`func EnclosingPassOnly(c bool, p *T) {`,
			`	if c {`,
			`		if p == nil { // I:enclosing-pass-only`,
			`			return`,
			`		}`,
			`	}`,
			`	consume(p)`,
			`}`,
			``,
			`func PreGuardBeatsPassOnly() {`,
			`	p := &T{}`,
			`	if p == nil { // I:pre-guard-beats-pass-only`,
			`		return`,
			`	}`,
			`	consume(p)`,
			`}`,
			``,
			`func CompositeLitStaysUnsupported(p *T) Box {`,
			`	if p == nil { // U:box`,
			`		return Box{}`,
			`	}`,
			`	return Box{U: p}`,
			`}`,
			``,
			`func UnsafeConvStaysUnsupported(p *T) {`,
			`	if p == nil { // U:unsafe`,
			`		return`,
			`	}`,
			`	usePtr(unsafe.Pointer(p))`,
			`}`,
			``,
			`func MixedPassAndBoxStaysUnsupported(p *T) Box {`,
			`	if p == nil { // U:mixed`,
			`		return Box{}`,
			`	}`,
			`	consume(p)`,
			`	return Box{U: p}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(targets) != 0 {
			t.Fatalf("targets = %+v, want 0", targets)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[lineOf("I:direct-pass-only")] != "pass-only" {
			t.Errorf("I:direct-pass-only = %q, want pass-only", ineligByLine[lineOf("I:direct-pass-only")])
		}
		if ineligByLine[lineOf("I:enclosing-pass-only")] != "pass-only" {
			t.Errorf("I:enclosing-pass-only = %q, want pass-only", ineligByLine[lineOf("I:enclosing-pass-only")])
		}
		if !strings.Contains(ineligByLine[lineOf("I:pre-guard-beats-pass-only")], "non-nil origin: address-of expression") {
			t.Errorf("I:pre-guard-beats-pass-only = %q, want non-nil origin", ineligByLine[lineOf("I:pre-guard-beats-pass-only")])
		}
		if len(ineligible) != 3 {
			t.Errorf("ineligible len = %d (%+v), want 3", len(ineligible), ineligible)
		}
		if unsupported["untracked-subsequent-use"] != 3 {
			t.Errorf("unsupported[untracked-subsequent-use] = %d (all=%v), want 3", unsupported["untracked-subsequent-use"], unsupported)
		}
	})
}

func TestPR11ReviewFixesOracle(t *testing.T) {
	t.Run("Item 1: slice-header must-equal aliases and sub-slice/array-slice may-alias invalidations", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/slicealiases\n\ngo 1.24\n")
		lines := []string{
			`package slicealiases`,
			``,
			`type T struct{ X int }`,
			``,
			// 1a. Direct slice-header copy guard -> eligible (never dropped silently).
			`func SliceCopyGuardEligible(items []*T) {`,
			`	ys := items`,
			`	if ys[0] == nil { // E:1a-ys-guards-items`,
			`		return`,
			`	}`,
			`	_ = items[0].X // D:1a-ys-guards-items`,
			`}`,
			``,
			// 1a reverse: guard items[0], deref ys[0].
			`func SliceCopyForwardGuardEligible(items []*T) {`,
			`	if items[0] == nil { // E:1a-items-guards-ys`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	_ = ys[0].X // D:1a-items-guards-ys`,
			`}`,
			``,
			// 1b(i). Unconditional direct slice-copy element overwrite: reassigned before dereference (0 BaselineConflict).
			`func SliceCopyUncondWriteNil(items []*T) {`,
			`	if items[0] == nil { // I:1b-uncond-write`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys[0] = nil`,
			`	_ = items[0].X`,
			`}`,
			``,
			// 1b(ii). Conditional direct slice-copy element overwrite: post-use invalidated=true (0 BaselineConflict).
			`func SliceCopyCondWriteNil(items []*T, cond bool) {`,
			`	if items[0] == nil { // INV:1b-cond-write`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	if cond {`,
			`		ys[0] = nil`,
			`	}`,
			`	_ = items[0].X // B:1b-cond-write`,
			`}`,
			``,
			// 1b(iii). Dynamic-index slice-copy element overwrite: post-use invalidated=true (0 BaselineConflict).
			`func SliceCopyDynIdxWriteNil(items []*T, j int) {`,
			`	if items[0] == nil { // INV:1b-dyn-write`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys[j] = nil`,
			`	_ = items[0].X // B:1b-dyn-write`,
			`}`,
			``,
			// 1b(iv). Sub-slice write nil via variable: [R-INVALIDATE] by RHS -> post-use invalidated=true (0 BaselineConflict).
			`func SubSliceVarWriteNil(items []*T) {`,
			`	if items[0] == nil { // INV:1b-subslice-var`,
			`		return`,
			`	}`,
			`	sub := items[:1]`,
			`	sub[0] = nil`,
			`	_ = items[0].X // B:1b-subslice-var`,
			`}`,
			``,
			// 1b(v). Inline sub-slice write nil: [R-INVALIDATE] by RHS -> post-use invalidated=true (0 BaselineConflict).
			`func SubSliceInlineWriteNil(items []*T) {`,
			`	if items[0] == nil { // INV:1b-subslice-inline`,
			`		return`,
			`	}`,
			`	items[:1][0] = nil`,
			`	_ = items[0].X // B:1b-subslice-inline`,
			`}`,
			``,
			// 1b(vi). Array-slice write nil via variable: [R-INVALIDATE] by RHS -> post-use invalidated=true (0 BaselineConflict).
			`func ArraySliceVarWriteNil(xs [2]*T) {`,
			`	if xs[0] == nil { // INV:1b-arrslice-var`,
			`		return`,
			`	}`,
			`	sub := xs[:]`,
			`	sub[0] = nil`,
			`	_ = xs[0].X // B:1b-arrslice-var`,
			`}`,
			``,
			// 1b(vii). Inline array-slice write nil: [R-INVALIDATE] by RHS -> post-use invalidated=true (0 BaselineConflict).
			`func ArraySliceInlineWriteNil(xs [2]*T) {`,
			`	if xs[0] == nil { // INV:1b-arrslice-inline`,
			`		return`,
			`	}`,
			`	xs[:][0] = nil`,
			`	_ = xs[0].X // B:1b-arrslice-inline`,
			`}`,
			``,
			// 1b(vii-b). Sub-slice write guaranteed non-nil: preserves nonNil & invalidated=false.
			`func SubSliceVarWriteNonNil(items []*T) {`,
			`	if items[0] == nil { // E:1b-subslice-nonnil`,
			`		return`,
			`	}`,
			`	sub := items[:1]`,
			`	sub[0] = &T{}`,
			`	_ = items[0].X // D:1b-subslice-nonnil`,
			`}`,
			``,
			// 1b(viii). Clear on sub-slice and array-slice: hard-kills -> post-use invalidated=true (0 BaselineConflict).
			`func ClearSubSliceAndArraySlice(items []*T, xs [2]*T) {`,
			`	if items[0] == nil { // INV:1b-clear-subslice`,
			`		return`,
			`	}`,
			`	clear(items[:1])`,
			`	_ = items[0].X // B:1b-clear-subslice`,
			`	if xs[0] == nil { // INV:1b-clear-arrslice`,
			`		return`,
			`	}`,
			`	clear(xs[:])`,
			`	_ = xs[0].X // B:1b-clear-arrslice`,
			`}`,
			``,
			// 1c(i). Direct slice-copy write hard-kills forward fact -> second guard eligible (NOT already guarded).
			`func SliceCopyWriteThenSecondGuard(items []*T) {`,
			`	if items[0] == nil { // I:1c-first-reassigned`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys[0] = nil`,
			`	if items[0] == nil { // E:1c-second-after-copy-write`,
			`		return`,
			`	}`,
			`	_ = items[0].X // D:1c-second-after-copy-write`,
			`}`,
			``,
			// 1c(ii). Sub-slice write nil kills non-nil -> immediate second guard is Eligible;
			// guaranteed non-nil write preserves non-nil -> second guard is Ineligible.
			`func SubSliceWriteThenSecondGuard(items []*T) {`,
			`	if items[0] == nil { // I:1c-subslice-first`,
			`		return`,
			`	}`,
			`	sub := items[:1]`,
			`	sub[0] = nil`,
			`	if items[0] == nil { // E:1c-second-after-subslice-write`,
			`		return`,
			`	}`,
			`	_ = items[0].X // D:1c-second-after-subslice-write`,
			`	sub[0] = &T{}`,
			`	if items[0] == nil { // I:1c-second-after-subslice-nonnil`,
			`		return`,
			`	}`,
			`	_ = items[0].X`,
			`}`,
			``,
			// 1c(iii). Array-slice write nil kills non-nil -> immediate second guard is Eligible;
			// guaranteed non-nil write preserves non-nil -> second guard is Ineligible.
			`func ArraySliceWriteThenSecondGuard(xs [2]*T) {`,
			`	if xs[0] == nil { // I:1c-arrslice-first`,
			`		return`,
			`	}`,
			`	sub := xs[:]`,
			`	sub[0] = nil`,
			`	if xs[0] == nil { // E:1c-second-after-arrslice-write`,
			`		return`,
			`	}`,
			`	_ = xs[0].X // D:1c-second-after-arrslice-write`,
			`	sub[0] = &T{}`,
			`	if xs[0] == nil { // I:1c-second-after-arrslice-nonnil`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`}`,
			``,
			// 1c(iv). Reverse/sibling sub-slice writes kill non-nil -> immediate second guard is Eligible.
			`func ReverseAndSiblingSubSliceWrite(items []*T) {`,
			`	sub1 := items[:2]`,
			`	sub2 := items[1:]`,
			`	if sub1[0] == nil { // I:1c-rev-first`,
			`		return`,
			`	}`,
			`	items[0] = nil`,
			`	if sub1[0] == nil { // E:1c-rev-second`,
			`		return`,
			`	}`,
			`	_ = sub1[0].X // D:1c-rev-second`,
			`	if sub2[0] == nil { // I:1c-sib-first`,
			`		return`,
			`	}`,
			`	sub1[1] = nil`,
			`	if sub2[0] == nil { // E:1c-sib-second`,
			`		return`,
			`	}`,
			`	_ = sub2[0].X // D:1c-sib-second`,
			`}`,
			``,
			// Negative controls: disjoint const key on must-equal copy AND reassigned slice header do NOT invalidate.
			`func SliceCopyControls(items []*T) {`,
			`	if items[0] == nil { // E:1-ctrl-disjoint-key`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys[1] = nil`,
			`	_ = items[0].X // D:1-ctrl-disjoint-key`,
			`}`,
			``,
			`func SliceCopyReassignedHeaderControl(items []*T) {`,
			`	if items[0] == nil { // E:1-ctrl-reassigned-hdr`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys = make([]*T, 2)`,
			`	ys[0] = nil`,
			`	_ = items[0].X // D:1-ctrl-reassigned-hdr`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "slicealiases.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		// Verify eligible non-invalidated guards (including guaranteed-non-nil sub-slice writes and re-guards after nil writes).
		for _, marker := range []string{
			"E:1a-ys-guards-items",
			"E:1a-items-guards-ys",
			"E:1b-subslice-nonnil",
			"E:1c-second-after-copy-write",
			"E:1c-second-after-subslice-write",
			"E:1c-second-after-arrslice-write",
			"E:1c-rev-second",
			"E:1c-sib-second",
			"E:1-ctrl-disjoint-key",
			"E:1-ctrl-reassigned-hdr",
		} {
			ln := lineOf(marker)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from eligible targets (inelig=%q)", marker, ln, ineligByLine[ln])
				continue
			}
			if len(gt.postUses) == 0 || gt.postUses[0].invalidated {
				t.Errorf("%s (line %d) postUses = %+v, want non-empty with invalidated=false", marker, ln, gt.postUses)
			}
		}

		// Verify second guards after guaranteed non-nil may-alias writes are Ineligible.
		for _, marker := range []string{
			"I:1c-second-after-subslice-nonnil",
			"I:1c-second-after-arrslice-nonnil",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != "already guarded by dominating nil check" {
				t.Errorf("%s (line %d) inelig = %q, want %q", marker, ln, got, "already guarded by dominating nil check")
			}
		}

		// Verify exact-alias, may-alias nil writes, and clear() invalidations mark postUses[0].invalidated == true.
		invMarkers := []string{
			"INV:1b-cond-write",
			"INV:1b-dyn-write",
			"INV:1b-subslice-var",
			"INV:1b-subslice-inline",
			"INV:1b-arrslice-var",
			"INV:1b-arrslice-inline",
			"INV:1b-clear-subslice",
			"INV:1b-clear-arrslice",
		}
		for _, marker := range invMarkers {
			ln := lineOf(marker)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from eligible targets (inelig=%q)", marker, ln, ineligByLine[ln])
				continue
			}
			if len(gt.postUses) == 0 || !gt.postUses[0].invalidated {
				t.Errorf("%s (line %d) postUses = %+v, want invalidated=true", marker, ln, gt.postUses)
			}
		}

		// Verify unconditional direct must-equal overwrite is Ineligible ("reassigned before dereference").
		if got := ineligByLine[lineOf("I:1b-uncond-write")]; got != "reassigned before dereference" {
			t.Errorf("I:1b-uncond-write reason = %q, want %q", got, "reassigned before dereference")
		}

		// Run full oracle where baseline reports ALL hard-invalidated derefs (B:*) and mutated guards report D:*,
		// verifying ZERO BaselineConflict and 100% recall!
		baselineLines := map[int]string{
			lineOf("B:1b-cond-write"):      "items[0]",
			lineOf("B:1b-dyn-write"):       "items[0]",
			lineOf("B:1b-subslice-var"):    "items[0]",
			lineOf("B:1b-subslice-inline"): "items[0]",
			lineOf("B:1b-arrslice-var"):    "xs[0]",
			lineOf("B:1b-arrslice-inline"): "xs[0]",
			lineOf("B:1b-clear-subslice"):  "items[0]",
			lineOf("B:1b-clear-arrslice"):  "xs[0]",
		}
		mutRules := []struct {
			g, d   string
			target string
		}{
			{"E:1a-ys-guards-items", "D:1a-ys-guards-items", "items[0]"},
			{"E:1a-items-guards-ys", "D:1a-items-guards-ys", "ys[0]"},
			{"E:1b-subslice-nonnil", "D:1b-subslice-nonnil", "items[0]"},
			{"E:1c-second-after-copy-write", "D:1c-second-after-copy-write", "items[0]"},
			{"E:1c-second-after-subslice-write", "D:1c-second-after-subslice-write", "items[0]"},
			{"E:1c-second-after-arrslice-write", "D:1c-second-after-arrslice-write", "xs[0]"},
			{"E:1c-rev-second", "D:1c-rev-second", "sub1[0]"},
			{"E:1c-sib-second", "D:1c-sib-second", "sub2[0]"},
			{"E:1-ctrl-disjoint-key", "D:1-ctrl-disjoint-key", "items[0]"},
			{"E:1-ctrl-reassigned-hdr", "D:1-ctrl-reassigned-hdr", "items[0]"},
		}
		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "slice_alias_oracle",
				Doc:  "oracle for slice aliases and sub-slice invalidation",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutated := make(map[int]bool)
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
									mutated[tf.Line(ifStmt.Pos())] = true
								}
							}
							return true
						})
						for bl, tgt := range baselineLines {
							col := strings.Index(lines[bl-1], tgt+".")
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(bl) + token.Pos(col),
								Category: nilguard.CategoryIncompleteGuard,
								Message:  fmt.Sprintf("unguarded use of %q", tgt),
							})
						}
						for _, r := range mutRules {
							if mutated[lineOf(r.g)] {
								dl := lineOf(r.d)
								col := strings.Index(lines[dl-1], r.target+".")
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(dl) + token.Pos(col),
									Category: nilguard.CategoryUnguardedPath,
									Message:  fmt.Sprintf("unguarded use of %q", r.target),
								})
							}
						}
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.BaselineConflicts != 0 {
			t.Fatalf("BaselineConflicts = %d, want 0 (results=%+v)", rep.BaselineConflicts, rep.Results)
		}
		if rep.TotalGuards != len(mutRules) || rep.Detected != len(mutRules) || rep.Missed != 0 || rep.Errors != 0 {
			t.Fatalf("recall = Total:%d Detected:%d Missed:%d Errors:%d, want %d/%d/0/0",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, len(mutRules), len(mutRules))
		}
		if got := rep.IneligibleByReason["already reported in baseline"]; got != len(invMarkers) {
			t.Errorf("IneligibleByReason[already reported in baseline] = %d, want %d (all=%v)", got, len(invMarkers), rep.IneligibleByReason)
		}
	})

	t.Run("Item 2: Row-4a by-value slice ops demote hard -> soft while Row-4b maps/header-reaching ptr ops & Row-3 clear both", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/callelems\n\ngo 1.24\n")
		lines := []string{
			`package callelems`,
			``,
			`import "encoding/json"`,
			``,
			`type T struct{ X int }`,
			`type Sub struct{ Items []*T }`,
			`type Cfg struct{ Items []*T; M map[string]*T; Sub *Sub }`,
			`type MySlice []*T`,
			`func (c *Cfg) Reset() {}`,
			`func (s *MySlice) M() {}`,
			`func mutateMap(m map[string]*T) {}`,
			`func mutateCfgPtr(c *Cfg) {}`,
			`func mutateCfgVal(c Cfg) {}`,
			`func mutateSlice(s []*T) {}`,
			`func sinkBox(b struct{ M map[string]*T }) {}`,
			``,
			// Row-4b: map argument clears BOTH hard and soft allElemsNonNil -> Eligible.
			`func MutateMapArg() {`,
			`	m := map[string]*T{"a": {}}`,
			`	mutateMap(m)`,
			`	for _, v := range m {`,
			`		if v == nil { // E:map-arg`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Row-4b: aliased map argument clears original map -> Eligible.
			`func MutateAliasedMapArg() {`,
			`	m := map[string]*T{"a": {}}`,
			`	m2 := m`,
			`	mutateMap(m2)`,
			`	for _, v := range m {`,
			`		if v == nil { // E:aliased-map-arg`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Row-4b: pointer receiver Reset() clears cfg.Items hard+soft -> Eligible.
			`func MutatePtrReceiver(cfg *Cfg) {`,
			`	cfg.Items = []*T{{}}`,
			`	cfg.Reset()`,
			`	for _, v := range cfg.Items {`,
			`		if v == nil { // E:ptr-recv`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Row-4b: pointer argument clears cfg.Items & cfg.M hard+soft -> Eligible.
			`func MutatePtrArg(cfg *Cfg) {`,
			`	cfg.Items = []*T{{}}`,
			`	cfg.M = map[string]*T{"a": {}}`,
			`	mutateCfgPtr(cfg)`,
			`	for _, v := range cfg.Items {`,
			`		if v == nil { // E:ptr-arg-items`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range cfg.M {`,
			`		if v == nil { // E:ptr-arg-map`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Row-4a vs Row-4b on value-struct argument: direct slice field cfg.Items demotes hard -> soft
			// (header copied by value), while map field cfg.M & ptr-crossed cfg.Sub.Items clear both!
			`func MutateValStructArg(sub *Sub, other *T) {`,
			`	sub.Items = []*T{{}}`,
			`	cfg := Cfg{Items: []*T{{}}, M: map[string]*T{"a": {}}, Sub: sub}`,
			`	mutateCfgVal(cfg)`,
			`	for _, v := range cfg.Items {`,
			`		if v == nil { // I:val-struct-items`,
			`			if other == nil { // E:val-struct-items-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range cfg.M {`,
			`		if v == nil { // E:val-struct-map`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range cfg.Sub.Items {`,
			`		if v == nil { // E:val-struct-ptr-items`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Row-4a: array-slice argument demotes underlying array hard -> soft.
			`func MutateArraySliceArg(other *T) {`,
			`	arr := [1]*T{{}}`,
			`	mutateSlice(arr[:])`,
			`	for _, v := range arr {`,
			`		if v == nil { // I:arr-slice-arg`,
			`			if other == nil { // E:arr-slice-arg-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Row-4b: composite lit call argument clears embedded map -> Eligible.
			`func MutateCompositeLitCallArg() {`,
			`	m := map[string]*T{"a": {}}`,
			`	sinkBox(struct{ M map[string]*T }{M: m})`,
			`	for _, v := range m {`,
			`		if v == nil { // E:complit-arg`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Post-use mirroring: Row-4a by-value slice preserves optimistic allElemsNonNil (v stays valid),
			// while Row-4b (mutateMap(m), cfg.Reset()) and Row-3 (&m, (&cfg).Reset(), (*MySlice)(&xs).M())
			// clear allElemsNonNil and invalidate v!
			`func PostUseRow4aSliceKeepsValid(v *T, flag bool) {`,
			`	xs := []*T{{}}`,
			`	if v == nil { // E:post-slice-row4a-keeps-valid`,
			`		return`,
			`	}`,
			`	mutateSlice(xs)`,
			`	if flag {`,
			`		for _, v = range xs {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
			``,
			`func PostUseMutateMapMirror(v *T, flag bool) {`,
			`	m := map[string]*T{"a": {}}`,
			`	if v == nil { // E:post-map-row4b-invalidates`,
			`		return`,
			`	}`,
			`	mutateMap(m)`,
			`	if flag {`,
			`		for _, v = range m {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
			``,
			`func PostUsePtrRecvMirror(cfg *Cfg, v *T, flag bool) {`,
			`	cfg.Items = []*T{{}}`,
			`	if v == nil { // E:post-recv-row4b-invalidates`,
			`		return`,
			`	}`,
			`	cfg.Reset()`,
			`	if flag {`,
			`		for _, v = range cfg.Items {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
			``,
			`func PostUseRow3ClearsAllElems(b []byte, v *T, flag bool) {`,
			`	m := map[string]*T{"a": {}}`,
			`	if v == nil { // E:post-row3-unmarshal-map`,
			`		return`,
			`	}`,
			`	_ = json.Unmarshal(b, &m)`,
			`	if flag {`,
			`		for _, v = range m {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
			``,
			`func PostUseRow3ValueRecvReset(v *T, flag bool) {`,
			`	cfg := Cfg{Items: []*T{{}}}`,
			`	if v == nil { // E:post-row3-val-reset`,
			`		return`,
			`	}`,
			`	cfg.Reset()`,
			`	if flag {`,
			`		for _, v = range cfg.Items {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
			``,
			`func PostUseRow3SliceConvPtrRecv(v *T, flag bool) {`,
			`	xs := []*T{{}}`,
			`	if v == nil { // E:post-row3-conv-ptr-recv`,
			`		return`,
			`	}`,
			`	(*MySlice)(&xs).M()`,
			`	if flag {`,
			`		for _, v = range xs {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "callelems.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, marker := range []string{
			"I:val-struct-items",
			"I:arr-slice-arg",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; !strings.Contains(got, "all-non-nil") {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want all-non-nil", marker, ln, got, targetByLine[ln].site.Line == ln)
			}
		}
		for _, marker := range []string{
			"E:map-arg",
			"E:aliased-map-arg",
			"E:ptr-recv",
			"E:ptr-arg-items",
			"E:ptr-arg-map",
			"E:val-struct-items-not-pruned",
			"E:val-struct-map",
			"E:val-struct-ptr-items",
			"E:arr-slice-arg-not-pruned",
			"E:complit-arg",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		// Post-use mirroring checks: Row-4a by-value slice preserves optimistic allElemsNonNil (invalidated=false),
		// while Row-4b and Row-3 clear allElemsNonNil so post-loop `_ = v.X` MUST be invalidated=true!
		for _, marker := range []string{"E:post-slice-row4a-keeps-valid"} {
			ln := lineOf(marker)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", marker, ln, ineligByLine[ln])
				continue
			}
			for _, u := range gt.postUses {
				if u.invalidated {
					t.Errorf("%s (line %d) postUses = %+v, want invalidated=false across Row-4a range", marker, ln, gt.postUses)
				}
			}
		}
		for _, marker := range []string{
			"E:post-map-row4b-invalidates",
			"E:post-recv-row4b-invalidates",
			"E:post-row3-unmarshal-map",
			"E:post-row3-val-reset",
			"E:post-row3-conv-ptr-recv",
		} {
			ln := lineOf(marker)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", marker, ln, ineligByLine[ln])
				continue
			}
			sawInv := false
			for _, u := range gt.postUses {
				if u.invalidated {
					sawInv = true
				}
			}
			if !sawInv {
				t.Errorf("%s (line %d) postUses = %+v, want invalidated=true after Row-4b/Row-3 mutated range", marker, ln, gt.postUses)
			}
		}
	})

	t.Run("Item 3: NonTargetingOps demotion on channel recv, channel send, select comm clauses, and chan/func-iterator range", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/chantaint\n\ngo 1.24\n")
		lines := []string{
			`package chantaint`,
			``,
			`type Conn struct{ X int }`,
			`type Svc struct{ conn *Conn }`,
			`func load() *Conn { return nil }`,
			``,
			// Exact prompt channel receive analogue: dead-branch pruning MUST NOT prune `if s.conn == nil { s.conn = load() }`!
			`func ChanRecvDemotesHeap(s *Svc, ch <-chan struct{}) {`,
			`	if s.conn == nil { // I:recv-first`,
			`		return`,
			`	}`,
			`	<-ch`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:recv-final`,
			`		return`,
			`	}`,
			`	_ = s.conn.X`,
			`}`,
			``,
			// Channel receive inside expression/assignment.
			`func ChanRecvAssignDemotesHeap(s *Svc, ch <-chan int) int {`,
			`	if s.conn == nil { // I:recv-assign-first`,
			`		return 0`,
			`	}`,
			`	n := <-ch + 1`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:recv-assign-final`,
			`		return n`,
			`	}`,
			`	return s.conn.X + n`,
			`}`,
			``,
			// Channel send demotes hard non-nil on s.conn.
			`func ChanSendDemotesHeap(s *Svc, ch chan<- int) {`,
			`	if s.conn == nil { // I:send-first`,
			`		return`,
			`	}`,
			`	ch <- 1`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:send-final`,
			`		return`,
			`	}`,
			`	_ = s.conn.X`,
			`}`,
			``,
			// Select comm clauses (recv, recv-assign, send) demote hard non-nil on s.conn.
			`func SelectCommDemotesHeap(s *Svc, in <-chan int, out chan<- int) {`,
			`	if s.conn == nil { // I:select-first`,
			`		return`,
			`	}`,
			`	select {`,
			`	case <-in:`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:select-recv`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	case v := <-in:`,
			`		_ = v`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:select-recv-assign`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	case out <- 1:`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:select-send`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	default:`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // I:select-default-not-demoted`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	}`,
			`}`,
			``,
			// Channel for-range demotes on entry, back-edge, and loop exit.
			`func RangeChanDemotesEntryAndExit(s *Svc, ch <-chan int) {`,
			`	if s.conn == nil { // I:range-chan-pre`,
			`		return`,
			`	}`,
			`	for range ch {`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:range-chan-body`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:range-chan-exit`,
			`		return`,
			`	}`,
			`	_ = s.conn.X`,
			`}`,
			``,
			// Range-over-func iterator demotes on entry, back-edge, and loop exit (including break).
			`func RangeFuncIterDemotesEntryAndExit(s *Svc, seq func(func(int) bool)) {`,
			`	if s.conn == nil { // I:range-func-pre`,
			`		return`,
			`	}`,
			`	for range seq {`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:range-func-body`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`		break`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:range-func-exit`,
			`		return`,
			`	}`,
			`	_ = s.conn.X`,
			`}`,
			``,
			// Negative control: bare unescaped local is NOT demoted by <-ch (dead branch stays pruned -> already guarded).
			`func ChanRecvPreservesUnescapedLocal(c *Conn, ch <-chan struct{}) {`,
			`	if c == nil { // I:local-first`,
			`		return`,
			`	}`,
			`	<-ch`,
			`	if c == nil {`,
			`		c = load()`,
			`	}`,
			`	if c == nil { // I:local-final-still-guarded`,
			`		return`,
			`	}`,
			`	_ = c.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "chantaint.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, marker := range []string{
			"E:recv-final",
			"E:recv-assign-final",
			"E:send-final",
			"E:select-recv",
			"E:select-recv-assign",
			"E:select-send",
			"E:range-chan-body",
			"E:range-chan-exit",
			"E:range-func-body",
			"E:range-func-exit",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		if got := ineligByLine[lineOf("I:select-default-not-demoted")]; got != "already guarded by dominating nil check" {
			t.Errorf("I:select-default-not-demoted reason = %q, want already guarded", got)
		}
		if got := ineligByLine[lineOf("I:local-final-still-guarded")]; got != "already guarded by dominating nil check" {
			t.Errorf("I:local-final-still-guarded reason = %q, want already guarded", got)
		}
	})

	t.Run("Item 4: allElemsHardNonNil across append, safe/unsafe slicing, copies, empty containers, and NonTargetingOps", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/appendrange\n\ngo 1.24\n")
		lines := []string{
			`package appendrange`,
			``,
			`import "sync"`,
			``,
			`type T struct{ X int }`,
			`type Svc struct {`,
			`	mu    sync.Mutex`,
			`	items []*T`,
			`}`,
			`func maybeT() *T { return nil }`,
			`func nop() {}`,
			``,
			// Exact prompt case 1: append([]*T(nil), &T{}) -> Ineligible (all-non-nil range).
			`func AppendNilSliceHardNonNil() {`,
			`	xs := append([]*T(nil), &T{})`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:append-nil-hard`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Empty var + loop append of hard non-nil -> Ineligible.
			`func VarSliceLoopAppend(n int, p *T) {`,
			`	if p == nil { // E:guard-p`,
			`		return`,
			`	}`,
			`	var xs []*T`,
			`	for i := 0; i < n; i++ {`,
			`		xs = append(xs, &T{}, new(T), p)`,
			`	}`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:loop-append-hard`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	_ = p.X`,
			`}`,
			``,
			// Variadic append of two allElemsNonNil slices -> Ineligible.
			`func VariadicAppendAllNonNil() {`,
			`	a := []*T{{}}`,
			`	b := append([]*T{}, &T{})`,
			`	c := append(a, b...)`,
			`	for _, v := range c {`,
			`		if v == nil { // I:variadic-append`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Exact prompt case 2: make([]*T, 0, n); range xs[:n] -> Eligible (reslicing past len exposes nil capacity!).
			`func ReslicePastLenEligible(n int) {`,
			`	xs := make([]*T, 0, n)`,
			`	for _, v := range xs[:n] {`,
			`		if v == nil { // E:reslice-past-len-inline`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	ys := xs[:n]`,
			`	for _, v := range ys {`,
			`		if v == nil { // E:reslice-past-len-var`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Exact prompt case 3: direct copy ys := xs AND safe slices xs[0:], xs[:1] (known len 2), xs[:len(xs)-1], arr[:n] -> Ineligible.
			`func CopyAndSafeSlicesIneligible(n int) {`,
			`	xs := []*T{{}, {}}`,
			`	ys := xs`,
			`	for _, v := range ys {`,
			`		if v == nil { // I:direct-copy`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	s0 := xs[0:]`,
			`	for _, v := range s0 {`,
			`		if v == nil { // I:safe-slice-omitted-hi`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	s1 := xs[:1]`,
			`	for _, v := range s1 {`,
			`		if v == nil { // I:safe-slice-known-len`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	s2 := xs[:len(xs)-1]`,
			`	for _, v := range s2 {`,
			`		if v == nil { // I:safe-slice-len-sub`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	arr := [2]*T{{}, {}}`,
			`	for _, v := range arr[:n] {`,
			`		if v == nil { // I:safe-array-slice`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Append with non-hard-non-nil element stays Eligible.
			`func AppendMaybeNilEligible() {`,
			`	xs := append([]*T(nil), maybeT())`,
			`	for _, v := range xs {`,
			`		if v == nil { // E:append-maybe-nil`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// NonTargetingOp (s.mu.Lock()) demotes pointer-reached s.items and aliased local ys
			// from allElemsHardNonNil -> allElemsSoftNonNil (v is still optimistically non-nil so
			// `if v == nil` is Ineligible, while `if v == nil { ... }` is NOT pruned!), whereas
			// unescaped bare local `local` retains allElemsHardNonNil across nop() (pruning `if v == nil`).
			`func NonTargetingOpDemotesHeapContainerAllElems(s *Svc, other1, other2, other3 *T) {`,
			`	s.items = []*T{{}}`,
			`	ys := s.items`,
			`	local := []*T{{}}`,
			`	s.mu.Lock()`,
			`	nop()`,
			`	for _, v := range s.items {`,
			`		if v == nil { // I:lock-demotes-heap-items`,
			`			if other1 == nil { // E:heap-items-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other1.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range ys {`,
			`		if v == nil { // I:lock-demotes-aliased-local`,
			`			if other2 == nil { // E:aliased-local-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other2.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range local {`,
			`		if v == nil { // I:nop-keeps-unescaped-local`,
			`			if other3 == nil { // I:local-pruned-infeasible`,
			`				return`,
			`			}`,
			`			_ = other3.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "appendrange.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, marker := range []string{
			"I:append-nil-hard",
			"I:loop-append-hard",
			"I:variadic-append",
			"I:direct-copy",
			"I:safe-slice-omitted-hi",
			"I:safe-slice-known-len",
			"I:safe-slice-len-sub",
			"I:safe-array-slice",
			"I:lock-demotes-heap-items",
			"I:lock-demotes-aliased-local",
			"I:nop-keeps-unescaped-local",
		} {
			ln := lineOf(marker)
			got := ineligByLine[ln]
			if !strings.Contains(got, "all-non-nil") {
				t.Errorf("%s (line %d) inelig reason = %q, want all-non-nil (in targets=%v)", marker, ln, got, targetByLine[ln].site.Line != 0)
			}
		}
		if got := ineligByLine[lineOf("I:local-pruned-infeasible")]; got != ineligibleInfeasibleBranch {
			t.Errorf("I:local-pruned-infeasible reason = %q, want %q", got, ineligibleInfeasibleBranch)
		}
		for _, marker := range []string{
			"E:guard-p",
			"E:reslice-past-len-inline",
			"E:reslice-past-len-var",
			"E:append-maybe-nil",
			"E:heap-items-not-pruned",
			"E:aliased-local-not-pruned",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("Item 6: pointer-constrained type-parameter guards and no-subsequent-use guards", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/typeparam\n\ngo 1.24\n")
		lines := []string{
			`package typeparam`,
			``,
			`type T struct{ X int }`,
			`type U struct{ Y int }`,
			`type PtrOf[E any] interface{ ~*E }`,
			`func logDone() {}`,
			``,
			// Pointer-core type parameter guard: [P ~*T] -> Unsupported[type-parameter-guard].
			`func TypeParamPtrGuard[P ~*T](p P) int {`,
			`	if p == nil { // U:tp-ptr`,
			`		return 0`,
			`	}`,
			`	return (*T)(p).X`,
			`}`,
			``,
			// Union of pointer types: [P *T | *U] -> Unsupported[type-parameter-guard].
			`func TypeParamUnionPtrGuard[P *T | *U](p P) bool {`,
			`	if p == nil { // U:tp-union`,
			`		return false`,
			`	}`,
			`	return true`,
			`}`,
			``,
			// Named pointer constraint interface: [P PtrOf[T]] -> Unsupported[type-parameter-guard].
			`func TypeParamNamedConstraint[P PtrOf[T]](p P) int {`,
			`	if p == nil { // U:tp-named`,
			`		return 0`,
			`	}`,
			`	return (*T)(p).X`,
			`}`,
			``,
			// Map-constrained type parameter: [M ~map[string]int] -> Unsupported[type-parameter-guard].
			`func TypeParamMapGuard[M ~map[string]int](m M) {`,
			`	if m == nil { // U:tp-map`,
			`		return`,
			`	}`,
			`	m["a"] = 1`,
			`}`,
			``,
			// Compound condition with pointer type parameter -> Unsupported[compound-condition].
			`func TypeParamCompound[P ~*T](p P, flag bool) {`,
			`	if p == nil || flag { // U:tp-compound`,
			`		return`,
			`	}`,
			`	_ = (*T)(p).X`,
			`}`,
			``,
			// Non-pointer-core type parameter [E any] (error/any) -> NOT counted as type-parameter-guard.
			`func NonPtrAnyGuard(x any) {`,
			`	if x == nil {`,
			`		return`,
			`	}`,
			`	_ = x`,
			`}`,
			``,
			// Matched guards with no subsequent reference -> Ineligible[no-subsequent-use].
			`func NoSubsequentUseDirect(p *T) {`,
			`	if p == nil { // I:no-use-direct`,
			`		return`,
			`	}`,
			`	logDone()`,
			`}`,
			``,
			`func NoSubsequentUseEmptyTail(m map[string]int) {`,
			`	if m == nil { // I:no-use-empty-tail`,
			`		return`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "typeparam.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(targets) != 0 {
			t.Fatalf("targets = %+v, want 0", targets)
		}
		if got := unsupported[unsupportedTypeParameterGuard]; got != 4 {
			t.Errorf("unsupported[%s] = %d, want 4 (all=%v)", unsupportedTypeParameterGuard, got, unsupported)
		}
		if got := unsupported["compound-condition"]; got != 1 {
			t.Errorf("unsupported[compound-condition] = %d, want 1 (all=%v)", got, unsupported)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{"I:no-use-direct", "I:no-use-empty-tail"} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != ineligibleNoSubsequentUse {
				t.Errorf("%s (line %d) reason = %q, want %q", marker, ln, got, ineligibleNoSubsequentUse)
			}
		}
		if len(ineligible) != 2 {
			t.Errorf("ineligible len = %d (%+v), want 2", len(ineligible), ineligible)
		}
	})
}

func TestPR11ReviewFixesEdgeCases(t *testing.T) {
	t.Run("slice storage aliases, conversions, array-ptrs, sync IIFEs, loops, var decls, and branch joins", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/sliceedges\n\ngo 1.24\n")
		lines := []string{
			`package sliceedges`,
			``,
			`type T struct{ X int }`,
			`type TSlice []*T`,
			`type Box struct {`,
			`	Items []*T`,
			`	M     map[string]*T`,
			`}`,
			`func mutateSlice(s []*T) {}`,
			`func mutateBox(b Box) {}`,
			`func load() *T { return &T{X: 1} }`,
			``,
			// Slice conversion & array-pointer sub-slice writes demote hard -> soft (non-pruning reload reopens guard).
			`func SliceConvAndArrayPtrInvalidation(items []*T, arr [2]*T) int {`,
			`	if items[0] == nil { // I:slice-conv-first`,
			`		return 0`,
			`	}`,
			`	sub := TSlice(items[:1])`,
			`	sub[0] = nil`,
			`	if items[0] == nil {`,
			`		items[0] = load()`,
			`	}`,
			`	if items[0] == nil { // E:slice-conv-reopen`,
			`		return 0`,
			`	}`,
			`	if arr[0] == nil { // I:arr-ptr-slice-first`,
			`		return 0`,
			`	}`,
			`	asub := (&arr)[:1]`,
			`	asub[0] = nil`,
			`	if arr[0] == nil {`,
			`		arr[0] = load()`,
			`	}`,
			`	if arr[0] == nil { // E:arr-ptr-slice-reopen`,
			`		return 0`,
			`	}`,
			`	return items[0].X + arr[0].X`,
			`}`,
			``,
			// Transitive sub-slice, sibling sub-slice, branch union of sliceBases, and base reassignment.
			`func TransitiveSiblingAndBranchSliceBases(items, other []*T, cond bool) int {`,
			`	if items[0] == nil { // I:sibling-first`,
			`		return 0`,
			`	}`,
			`	a := items[:2]`,
			`	b := a[:1]`,
			`	c := b`,
			`	if cond {`,
			`		c = other[:1]`,
			`	}`,
			`	c[0] = nil`,
			`	if items[0] == nil { // I:sibling-reassigned`,
			`		return 0`,
			`	}`,
			`	items = other`,
			`	if items[0] == nil { // E:reassigned-base`,
			`		return 0`,
			`	}`,
			`	return items[0].X`,
			`}`,
			``,
			// Sync IIFE receives sub-slice, allElemsNonNil append, make(len>0), and composite lit; adopts sliceBases/knownLen back.
			`func SyncIIFESliceAndContainerAdoption(items []*T) int {`,
			`	if items[0] == nil { // I:iife-sub-first`,
			`		return 0`,
			`	}`,
			`	var outerSub []*T`,
			`	var outerClean []*T`,
			`	func(sub []*T, clean []*T, z []*T, b Box) {`,
			`		outerSub = sub`,
			`		outerClean = clean`,
			`		for _, v := range clean {`,
			`			if v == nil { // I:iife-clean-param`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`		for _, v := range z {`,
			`			if v == nil { // E:iife-zero-param`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`		for _, v := range b.Items {`,
			`			if v == nil { // I:iife-box-param`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}(items[:1], append([]*T(nil), &T{}), make([]*T, 2), Box{Items: []*T{{}}})`,
			`	outerSub[0] = nil`,
			`	if items[0] == nil {`,
			`		items[0] = load()`,
			`	}`,
			`	if items[0] == nil { // E:iife-adopted-reopen`,
			`		return 0`,
			`	}`,
			`	for _, v := range outerClean {`,
			`		if v == nil { // I:iife-adopted-clean`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	return items[0].X`,
			`}`,
			``,
			// DeclStmt (`var`) empty/initialized slice/map/array/Box/sub-slice in both post-use and loop body.
			`func VarDeclsInPostUseAndLoop(p *T, items []*T, cond bool) int {`,
			`	if p == nil { // E:vardecl-p`,
			`		return 0`,
			`	}`,
			`	var emptyM map[string]*T`,
			`	var emptyS []*T`,
			`	var emptyA [0]*T`,
			`	var sub = items[:1]`,
			`	var clean = []*T{{}}`,
			`	var box = Box{Items: []*T{{}}}`,
			`	sub[0] = nil`,
			`	for range 2 {`,
			`		var lm map[string]*T`,
			`		var ls []*T`,
			`		var la [0]*T`,
			`		var lsub = items[:1]`,
			`		var lbox = Box{Items: []*T{{}}}`,
			`		lsub[0] = nil`,
			`		_, _, _, _ = lm, ls, la, lbox`,
			`	}`,
			`	for _, v := range clean {`,
			`		if v == nil { // I:vardecl-clean`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	_, _, _, _ = emptyM, emptyS, emptyA, box`,
			`	return p.X`,
			`}`,
			``,
			// Post-use call arg clearing (slice-expr, value struct Box) + append/reslice forms + NonTargetingOp container demotion.
			`func PostUseCallsReslicesAndDemotion(p *T, ch <-chan int, items []*T, more []*T) int {`,
			`	if p == nil { // E:post-calls-p`,
			`		return 0`,
			`	}`,
			`	xs := []*T{{}, {}}`,
			`	ys := xs`,
			`	mutateSlice(xs[:1])`,
			`	mutateBox(Box{Items: []*T{{}}})`,
			`	zs := append(append([]*T(nil), &T{}), []*T{{}}...)`,
			`	for _, v := range zs[:len(zs)] {`,
			`		if v == nil { // I:reslice-len`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range zs[:len(zs)-1] {`,
			`		if v == nil { // I:reslice-len-sub`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	zsCopy := zs`,
			`	for _, v := range zs[:len(zsCopy)] {`,
			`		if v == nil { // I:reslice-eq-len`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range more[:0] {`,
			`		if v == nil { // I:reslice-zero`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	var nilSlice []*T = nil`,
			`	nilSlice = append(nilSlice, &T{})`,
			`	for _, v := range nilSlice {`,
			`		if v == nil { // I:direct-nil-append`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	var arr [2]*T = [2]*T{{}, {}}`,
			`	ap := &arr`,
			`	for _, v := range ap[:1] {`,
			`		if v == nil { // I:array-ptr-safe-slice`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	sub := items[:1]`,
			`	<-ch`,
			`	_ = ys`,
			`	_ = sub`,
			`	return p.X`,
			`}`,
			``,
			// Loop break exits for channel and range-over-func iterators.
			`func FuncIterAndChanBreak(s *struct{ conn *T }, ch <-chan int, iter func(func(int) bool), cond bool) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil { // I:iter-break-first`,
			`		return 0`,
			`	}`,
			`	for v := range iter {`,
			`		if cond && v > 0 {`,
			`			break`,
			`		}`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // I:iter-break-mid`,
			`		return 0`,
			`	}`,
			`	for v := range ch {`,
			`		if cond && v > 0 {`,
			`			break`,
			`		}`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:chan-break-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X`,
			`}`,
			``,
			// Goto fallback inside func-iterator range loop.
			`func FuncIterGotoFallback(s *struct{ conn *T }, iter func(func(int) bool)) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil {`,
			`		return 0`,
			`	}`,
			`	for v := range iter {`,
			`		if v < 0 {`,
			`			goto done`,
			`		}`,
			`	}`,
			`done:`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:goto-iter-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X`,
			`}`,
			``,
			// Generic channel and func-iterator type parameters.
			`func GenericChanAndIterRange[C ~<-chan int, F ~func(func(int) bool)](s *struct{ conn *T }, ch C, iter F) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil { // I:gen-first`,
			`		return 0`,
			`	}`,
			`	for range ch {`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // I:gen-chan-mid`,
			`		return 0`,
			`	}`,
			`	for range iter {`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:gen-iter-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X`,
			`}`,
			``,
			// Append variadic all-non-nil in facts + non-pointer type param negative control.
			`func AppendVariadicSelfAndNonPtrTP[N ~int](n N) int {`,
			`	xs := []*T{{}}`,
			`	xs = append(xs, []*T{{}}...)`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:append-variadic-self`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	return int(n)`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sliceedges.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, marker := range []string{
			"E:slice-conv-reopen",
			"E:arr-ptr-slice-reopen",
			"E:reassigned-base",
			"E:iife-zero-param",
			"E:iife-adopted-reopen",
			"E:vardecl-p",
			"E:post-calls-p",
			"E:chan-break-final",
			"E:goto-iter-final",
			"E:gen-iter-final",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:slice-conv-first",
			"I:arr-ptr-slice-first",
			"I:sibling-first",
			"I:sibling-reassigned",
			"I:iife-sub-first",
			"I:iife-clean-param",
			"I:iife-box-param",
			"I:iife-adopted-clean",
			"I:vardecl-clean",
			"I:reslice-len",
			"I:reslice-len-sub",
			"I:reslice-eq-len",
			"I:reslice-zero",
			"I:direct-nil-append",
			"I:array-ptr-safe-slice",
			"I:iter-break-first",
			"I:iter-break-mid",
			"I:gen-first",
			"I:gen-chan-mid",
			"I:append-variadic-self",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got == "" {
				t.Errorf("%s (line %d) expected Ineligible, got Eligible", marker, ln)
			}
		}
	})
}

func TestPR11ReviewSyncSuite(t *testing.T) {
	t.Run("Item 1: hard/soft containers, xs[i] lookup, init/softInitConstIndices, append soft, s[:0] filter", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item1sync\n\ngo 1.24\n")
		lines := []string{
			`package item1sync`,
			``,
			`type T struct{ X int }`,
			`func getT() (*T, error) { return &T{X: 1}, nil }`,
			``,
			// Slice indexing honors allElemsHardNonNil; arbitrary map indexing m[k] NEVER does.
			`func SliceIndexVsMapIndex(other *T, k string) {`,
			`	xs := append([]*T(nil), &T{})`,
			`	if xs[0] == nil { // I:slice-idx-hard`,
			`		if other == nil { // I:slice-idx-hard-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	m := map[string]*T{"k": &T{}}`,
			`	if m[k] == nil { // E:map-idx-not-container-proven`,
			`		return`,
			`	}`,
			`	_ = m[k].X`,
			`}`,
			``,
			// initConstIndices == {0,1} -> hard non-nil (prunes == nil).
			`func InitConstIndicesHard(i int, other *T) {`,
			`	xs := make([]*T, 2)`,
			`	xs[0] = &T{}`,
			`	xs[1] = &T{}`,
			`	if xs[i] == nil { // I:const-init-hard-idx`,
			`		if other == nil { // I:const-init-hard-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[i].X`,
			`}`,
			``,
			// softInitConstIndices == {0,1} (err == nil checked) -> soft non-nil (ineligible, non-pruning).
			`func SoftInitConstIndicesAndSoftAppend(i int, other1, other2, other3 *T) {`,
			`	c0, err0 := getT()`,
			`	if err0 != nil {`,
			`		return`,
			`	}`,
			`	c1, err1 := getT()`,
			`	if err1 != nil {`,
			`		return`,
			`	}`,
			`	xs := make([]*T, 2)`,
			`	xs[0] = c0`,
			`	xs[1] = c1`,
			`	if xs[i] == nil { // I:soft-const-init-idx`,
			`		if other1 == nil { // E:soft-const-init-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other1.X`,
			`		return`,
			`	}`,
			`	_ = xs[i].X`,
			`	ys := append([]*T(nil), c0)`,
			`	if ys[0] == nil { // I:soft-append-idx`,
			`		if other2 == nil { // E:soft-append-idx-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other2.X`,
			`		return`,
			`	}`,
			`	_ = ys[0].X`,
			`	for _, v := range ys {`,
			`		if v == nil { // I:soft-append-range`,
			`			if other3 == nil { // E:soft-append-range-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other3.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Empty reslice s[:0] and s[k:k] filter idioms -> allElemsHardNonNil.
			`func EmptyResliceFilterIdiom(items []*T, k int, p *T) {`,
			`	kept := items[:0]`,
			`	for _, x := range items {`,
			`		if x != nil {`,
			`			kept = append(kept, x)`,
			`		}`,
			`	}`,
			`	for _, v := range kept {`,
			`		if v == nil { // I:reslice-zero-filter-range`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	if kept[0] == nil { // I:reslice-zero-filter-idx`,
			`		return`,
			`	}`,
			`	_ = kept[0].X`,
			`	emptyK := items[k:k]`,
			`	emptyK = append(emptyK, &T{})`,
			`	if emptyK[0] == nil { // I:reslice-kk-idx`,
			`		return`,
			`	}`,
			`	_ = emptyK[0].X`,
			`	// Post-use reassignment from all-non-nil container index makes prior guard Ineligible.`,
			`	if p == nil { // I:post-use-reassigned-from-container-idx`,
			`		return`,
			`	}`,
			`	p = kept[0]`,
			`	_ = p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "item1.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:map-idx-not-container-proven",
			"E:soft-const-init-not-pruned",
			"E:soft-append-idx-not-pruned",
			"E:soft-append-range-not-pruned",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:slice-idx-hard",
			"I:const-init-hard-idx",
			"I:soft-const-init-idx",
			"I:soft-append-idx",
			"I:soft-append-range",
			"I:reslice-zero-filter-range",
			"I:reslice-zero-filter-idx",
			"I:reslice-kk-idx",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; !strings.Contains(got, "all-non-nil") {
				t.Errorf("%s (line %d) reason = %q, want all-non-nil (in targets=%v)", marker, ln, got, targetByLine[ln].site.Line != 0)
			}
		}
		for _, marker := range []string{
			"I:slice-idx-hard-pruned",
			"I:const-init-hard-pruned",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != ineligibleInfeasibleBranch {
				t.Errorf("%s (line %d) reason = %q, want %q", marker, ln, got, ineligibleInfeasibleBranch)
			}
		}
		if got := ineligByLine[lineOf("I:post-use-reassigned-from-container-idx")]; got != "reassigned before dereference" {
			t.Errorf("I:post-use-reassigned-from-container-idx reason = %q, want %q", got, "reassigned before dereference")
		}
	})

	t.Run("Item 2: unified index segment depth (+1 regardless of element type)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item2depth\n\ngo 1.24\n")
		src := `package item2depth

type T struct{ X int }
type SecCtx struct{ RunAsRoot *bool }
type Container struct{ SecurityContext *SecCtx }
type PodSpec struct{ Containers []Container }
type Pod struct{ Spec PodSpec }
type C struct{ Containers []Container }
type B struct{ C *C }
type A struct{ B *B }
type Box struct{ Ptr *T }

func DepthExamples(a *A, pod *Pod, grid [][]*T, m map[string]Box, items []*T, i, j int, k string) {
	if a != nil && a.B != nil && a.B.C != nil {
		if a.B.C.Containers[i].SecurityContext == nil { // U:depth-4
			return
		}
		_ = a.B.C.Containers[i].SecurityContext.RunAsRoot
	}
	if pod != nil {
		if pod.Spec.Containers[i].SecurityContext == nil { // E:depth-2-pod
			return
		}
		_ = pod.Spec.Containers[i].SecurityContext.RunAsRoot
	}
	if grid[i][j] == nil { // E:depth-2-grid
		return
	}
	_ = grid[i][j].X
	if m[k].Ptr == nil { // E:depth-2-map-box
		return
	}
	_ = m[k].Ptr.X
	if items[i] == nil { // E:depth-1-items
		return
	}
	_ = items[i].X
}
`
		writeTestFile(t, filepath.Join(dir, "depth.go"), src)
		pkgs, err := loadPackages(dir, []string{"./..."}, false, nil)
		if err != nil || len(pkgs) != 1 {
			t.Fatalf("loadPackages: err=%v len=%d", err, len(pkgs))
		}
		info := pkgs[0].TypesInfo
		wantDepth := map[string]struct {
			status pathStatus
			depth  int
		}{
			"a.B.C.Containers[i].SecurityContext":    {pathTooDeep, 0},
			"pod.Spec.Containers[i].SecurityContext": {pathOK, 2},
			"grid[i][j]":                             {pathOK, 2},
			"m[k].Ptr":                               {pathOK, 2},
			"items[i]":                               {pathOK, 1},
		}
		seen := make(map[string]bool)
		ast.Inspect(pkgs[0].Syntax[0], func(n ast.Node) bool {
			ifStmt, ok := n.(*ast.IfStmt)
			if !ok {
				return true
			}
			bin, ok := ifStmt.Cond.(*ast.BinaryExpr)
			if !ok || bin.Op != token.EQL {
				return true
			}
			lhs := otherSideOfNil(info, bin)
			if lhs == nil {
				return true
			}
			gp, st := resolveGuardPath(info, lhs)
			key := gp.display
			if st == pathTooDeep {
				key = "a.B.C.Containers[i].SecurityContext"
			}
			if want, tracked := wantDepth[key]; tracked {
				seen[key] = true
				if st != want.status || (st == pathOK && gp.depth != want.depth) {
					t.Errorf("resolveGuardPath(%s) = (status=%v, depth=%d), want (status=%v, depth=%d)",
						key, st, gp.depth, want.status, want.depth)
				}
			}
			return true
		})
		for k := range wantDepth {
			if !seen[k] {
				t.Errorf("depth test case %q was not visited", k)
			}
		}
		targets, _, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if unsupported["path-too-deep"] != 1 {
			t.Errorf("unsupported[path-too-deep] = %d, want 1 (all=%v)", unsupported["path-too-deep"], unsupported)
		}
		if len(targets) != 4 {
			t.Errorf("eligible targets len = %d, want 4", len(targets))
		}
	})

	t.Run("Item 3: mayAlias direct slice conversion & Go 1.17 array-ptr conversion follow RHS kills", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item3conv\n\ngo 1.24\n")
		lines := []string{
			`package item3conv`,
			``,
			`type T struct{ X int }`,
			`type TSlice []*T`,
			``,
			`func DirectSliceConv(items []*T) int {`,
			`	if items[0] == nil { // I:conv-first`,
			`		return 0`,
			`	}`,
			`	cs := TSlice(items)`,
			`	cs[0] = nil`,
			`	if items[0] == nil { // E:conv-nil-reopens`,
			`		return 0`,
			`	}`,
			`	_ = items[0].X`,
			`	cs[0] = &T{}`,
			`	if items[0] == nil { // I:conv-nonnil-preserves`,
			`		return 0`,
			`	}`,
			`	return items[0].X`,
			`}`,
			``,
			`func ArrPtrConv(items []*T) int {`,
			`	if items[0] == nil { // I:arrptr-first`,
			`		return 0`,
			`	}`,
			`	ap := (*[2]*T)(items)`,
			`	ap[0] = nil`,
			`	if items[0] == nil { // E:arrptr-nil-reopens`,
			`		return 0`,
			`	}`,
			`	_ = items[0].X`,
			`	ap[0] = &T{}`,
			`	if items[0] == nil { // I:arrptr-nonnil-preserves`,
			`		return 0`,
			`	}`,
			`	return items[0].X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "conv.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{"E:conv-nil-reopens", "E:arrptr-nil-reopens"} {
			if !targetByLine[lineOf(marker)] {
				t.Errorf("%s expected Eligible, got Ineligible=%q", marker, ineligByLine[lineOf(marker)])
			}
		}
		for _, marker := range []string{"I:conv-nonnil-preserves", "I:arrptr-nonnil-preserves"} {
			if got := ineligByLine[lineOf(marker)]; got != "already guarded by dominating nil check" {
				t.Errorf("%s reason = %q, want already guarded by dominating nil check", marker, got)
			}
		}
	})

	t.Run("Item 4: elemsZeroNilEvidence hasZeroedSpareCap, append exclusion, triggers (a) and (d)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item4zero\n\ngo 1.24\n")
		lines := []string{
			`package item4zero`,
			``,
			`import "net/http"`,
			``,
			`func makeReq() *http.Request { return nil }`,
			``,
			// Param reslice and slice-delete idiom: NO hasZeroedSpareCap -> trusted type stays Ineligible!
			`func ParamResliceTrusted(reqs []*http.Request, n, i int) {`,
			`	for _, r := range reqs[:n] {`,
			`		if r == nil { // I:param-reslice-trusted`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	reqs = append(reqs[:i], reqs[i+1:]...)`,
			`	for _, r := range reqs {`,
			`		if r == nil { // I:param-delete-idiom-trusted`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			// Local 3-arg make with spare cap -> reslice injects elemsZeroNilEvidence (Eligible);
			// 3-index cap clamp clears hasZeroedSpareCap (Ineligible).
			`func LocalSpareCapReslice(n int) {`,
			`	reqs := make([]*http.Request, 0, n)`,
			`	for _, r := range reqs[:n] {`,
			`		if r == nil { // E:spare-cap-reslice`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	capped := reqs[:0:0]`,
			`	for _, r := range capped[:n] {`,
			`		if r == nil { // I:cap-clamped-no-spare-cap`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			// append(reqs, r) does NOT clear elemsZeroNilEvidence on reqs or its exact alias!
			`func AppendDoesNotClearZeroInit(r *http.Request) {`,
			`	reqs := make([]*http.Request, 1)`,
			`	reqs = append(reqs, r)`,
			`	for _, x := range reqs {`,
			`		if x == nil { // E:append-preserves-zero-init`,
			`			return`,
			`		}`,
			`		_ = x.Method`,
			`	}`,
			`	reqs2 := make([]*http.Request, 1)`,
			`	alias := reqs2`,
			`	alias = append(alias, r)`,
			`	_ = alias`,
			`	for _, x := range reqs2 {`,
			`		if x == nil { // E:alias-append-preserves-zero-init`,
			`			return`,
			`		}`,
			`		_ = x.Method`,
			`	}`,
			`}`,
			``,
			// Trigger (a): population-loop exit clears elemsZeroNilEvidence; negative controls preserve it.
			`func PopulationLoopTriggerA(n int, skip, stop bool) {`,
			`	pop := make([]*http.Request, n)`,
			`	for i := range pop {`,
			`		pop[i] = makeReq()`,
			`	}`,
			`	for _, r := range pop {`,
			`		if r == nil { // I:trigger-a-populated`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	withContinue := make([]*http.Request, n)`,
			`	for i := range withContinue {`,
			`		if skip {`,
			`			continue`,
			`		}`,
			`		withContinue[i] = makeReq()`,
			`	}`,
			`	for _, r := range withContinue {`,
			`		if r == nil { // E:trigger-a-continue-unpopulated`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	withBreak := make([]*http.Request, n)`,
			`	for i := range withBreak {`,
			`		if stop {`,
			`			break`,
			`		}`,
			`		withBreak[i] = makeReq()`,
			`	}`,
			`	for _, r := range withBreak {`,
			`		if r == nil { // E:trigger-a-break-unpopulated`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	withAppend := make([]*http.Request, 1)`,
			`	for i := 0; i < n; i++ {`,
			`		withAppend = append(withAppend, makeReq())`,
			`	}`,
			`	for _, r := range withAppend {`,
			`		if r == nil { // E:trigger-a-append-excluded`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			// Trigger (d): complete constant-length overwrite clears elemsZeroNilEvidence; partial preserves it.
			`func CompleteConstOverwriteTriggerD() {`,
			`	full := make([]*http.Request, 2)`,
			`	full[0] = makeReq()`,
			`	full[1] = makeReq()`,
			`	for _, r := range full {`,
			`		if r == nil { // I:trigger-d-complete`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	partial := make([]*http.Request, 2)`,
			`	partial[0] = makeReq()`,
			`	for _, r := range partial {`,
			`		if r == nil { // E:trigger-d-partial`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "zeroinit.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"I:param-reslice-trusted",
			"I:param-delete-idiom-trusted",
			"I:cap-clamped-no-spare-cap",
			"I:trigger-a-populated",
			"I:trigger-d-complete",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; !strings.Contains(got, "trusted type") {
				t.Errorf("%s (line %d) reason = %q, want trusted type (in targets=%v)", marker, ln, got, targetByLine[ln])
			}
		}
		for _, marker := range []string{
			"E:spare-cap-reslice",
			"E:append-preserves-zero-init",
			"E:alias-append-preserves-zero-init",
			"E:trigger-a-continue-unpopulated",
			"E:trigger-a-break-unpopulated",
			"E:trigger-a-append-excluded",
			"E:trigger-d-partial",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("Item 5: isUnescapedLocalStorage (struct field, value array, pkg var) & {U,T,NT} link demotion", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item5storage\n\ngo 1.24\n")
		lines := []string{
			`package item5storage`,
			``,
			`type T struct{ X int }`,
			`type Config struct{ DB *T }`,
			`type Mutex struct{}`,
			`func (m *Mutex) Lock() {}`,
			`type Svc struct {`,
			`	mu   Mutex`,
			`	conn *T`,
			`}`,
			`var defaultCfg = &T{X: 7}`,
			`func logPrint() {}`,
			`func escapeCfg(c *Config) {}`,
			`func load() *T { return &T{X: 1} }`,
			``,
			// Unescaped local value-struct field, unescaped local value-array element,
			// and guaranteed unexported pkg var retain hard non-nil across logPrint() (pruning == nil).
			`func UnescapedLocalStorageRetainsHard(in Config, inArr [2]*T, o1, o2, o3, o4, o5 *T) {`,
			`	cfg := in`,
			`	if cfg.DB == nil { // E:cfg-db-guard`,
			`		return`,
			`	}`,
			`	logPrint()`,
			`	if cfg.DB == nil {`,
			`		if o1 == nil { // I:cfg-db-pruned`,
			`			return`,
			`		}`,
			`		_ = o1.X`,
			`	}`,
			`	_ = cfg.DB.X`,
			`	escCfg := in`,
			`	escapeCfg(&escCfg)`,
			`	if escCfg.DB == nil { // E:esc-cfg-guard`,
			`		return`,
			`	}`,
			`	logPrint()`,
			`	if escCfg.DB == nil {`,
			`		if o2 == nil { // E:esc-cfg-not-pruned`,
			`			return`,
			`		}`,
			`		_ = o2.X`,
			`	}`,
			`	_ = escCfg.DB.X`,
			`	arr := inArr`,
			`	if arr[0] == nil { // E:arr-guard`,
			`		return`,
			`	}`,
			`	logPrint()`,
			`	if arr[0] == nil {`,
			`		if o3 == nil { // I:arr-pruned`,
			`			return`,
			`		}`,
			`		_ = o3.X`,
			`	}`,
			`	_ = arr[0].X`,
			`	aliasedArr := inArr`,
			`	_ = aliasedArr[:]`,
			`	if aliasedArr[0] == nil { // E:aliased-arr-guard`,
			`		return`,
			`	}`,
			`	logPrint()`,
			`	if aliasedArr[0] == nil {`,
			`		if o4 == nil { // E:aliased-arr-not-pruned`,
			`			return`,
			`		}`,
			`		_ = o4.X`,
			`	}`,
			`	_ = aliasedArr[0].X`,
			`	logPrint()`,
			`	if defaultCfg == nil {`,
			`		if o5 == nil { // I:pkgvar-pruned`,
			`			return`,
			`		}`,
			`		_ = o5.X`,
			`	}`,
			`}`,
			``,
			// {NT} demoted eqAlias and boolGuardLink propagate ONLY softNonNil (reload branch NOT pruned!).
			`func DemotedLinksPropagateSoftOnly(s *Svc) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	conn := s.conn`,
			`	s.mu.Lock()`,
			`	if conn == nil { // E:demoted-eq-conn`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:demoted-eq-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X + conn.X`,
			`}`,
			``,
			`func DemotedBoolLinkPropagatesSoftOnly(s *Svc) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	missing := s.conn == nil`,
			`	s.mu.Lock()`,
			`	if missing {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:demoted-bool-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "storage.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{"I:cfg-db-pruned", "I:arr-pruned", "I:pkgvar-pruned"} {
			if got := ineligByLine[lineOf(marker)]; got != ineligibleInfeasibleBranch {
				t.Errorf("%s reason = %q, want %q", marker, got, ineligibleInfeasibleBranch)
			}
		}
		for _, marker := range []string{
			"E:esc-cfg-not-pruned",
			"E:aliased-arr-not-pruned",
			"E:demoted-eq-final",
			"E:demoted-bool-final",
		} {
			if !targetByLine[lineOf(marker)] {
				t.Errorf("%s expected Eligible, got Ineligible=%q", marker, ineligByLine[lineOf(marker)])
			}
		}
	})

	t.Run("Item 6: infeasible-branch accounting (if/else/switch/guard-body) & errors.As target.* baseline exclusion", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item6infeas\n\ngo 1.24\n")
		lines := []string{
			`package item6infeas`,
			``,
			`import "errors"`,
			``,
			`type Inner struct{ X int }`,
			`type MyErr struct{ Inner *Inner }`,
			`func (e *MyErr) Error() string { return "err" }`,
			``,
			`func InfeasibleBranchWalk(q1, q2, q3, q4 *Inner) {`,
			`	p := &Inner{X: 1}`,
			`	if p == nil {`,
			`		if q1 == nil { // I:infeas-then`,
			`			return`,
			`		}`,
			`		_ = q1.X`,
			`	}`,
			`	if p != nil {`,
			`		_ = p.X`,
			`	} else {`,
			`		if q2 == nil { // I:infeas-else`,
			`			return`,
			`		}`,
			`		_ = q2.X`,
			`	}`,
			`	switch {`,
			`	case p == nil:`,
			`		if q3 == nil { // I:infeas-switch`,
			`			return`,
			`		}`,
			`		_ = q3.X`,
			`	}`,
			`	if p == nil { // I:outer-nonnil-guard`,
			`		if q4 == nil { // I:infeas-guard-body`,
			`			return`,
			`		}`,
			`		_ = q4.X`,
			`		return`,
			`	}`,
			`	_ = p.X`,
			`}`,
			``,
			`func ErrorsAsInvalidatesSubPathBaseline(err error, t *MyErr) int {`,
			`	if t == nil {`,
			`		return 0`,
			`	}`,
			`	if t.Inner == nil { // INV:errors-as-bare`,
			`		return 0`,
			`	}`,
			`	_ = errors.As(err, &t)`,
			`	return t.Inner.X // B:errors-as-bare`,
			`}`,
			``,
			`func ErrorsAsBranchInvalidatesSubPathBaseline(err error, t *MyErr) int {`,
			`	if t == nil {`,
			`		return 0`,
			`	}`,
			`	if t.Inner == nil { // INV:errors-as-branch`,
			`		return 0`,
			`	}`,
			`	if errors.As(err, &t) {`,
			`		return t.Inner.X // B:errors-as-branch`,
			`	}`,
			`	return 0`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "infeas.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{"I:infeas-then", "I:infeas-else", "I:infeas-switch", "I:infeas-guard-body"} {
			if got := ineligByLine[lineOf(marker)]; got != ineligibleInfeasibleBranch {
				t.Errorf("%s reason = %q, want %q", marker, got, ineligibleInfeasibleBranch)
			}
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		for _, marker := range []string{"INV:errors-as-bare", "INV:errors-as-branch"} {
			gt, ok := targetByLine[lineOf(marker)]
			if !ok {
				t.Fatalf("%s missing from targets", marker)
			}
			if !gt.allPostUsesInvalidated() {
				t.Errorf("%s allPostUsesInvalidated = false, want true (postUses=%+v)", marker, gt.postUses)
			}
		}
		// Oracle emits mandated F2-17 baseline NG004 on t.Inner.X -> 0 BaselineConflicts!
		baselineLines := []int{lineOf("B:errors-as-bare"), lineOf("B:errors-as-branch")}
		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "errors_as_subpath_oracle",
				Doc:  "oracle for errors.As target.* baseline exclusion",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						for _, bl := range baselineLines {
							col := strings.Index(lines[bl-1], "t.Inner.")
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(bl) + token.Pos(col),
								Category: nilguard.CategoryIncompleteGuard,
								Message:  `pointer path "t.Inner" may be nil after errors.As`,
							})
						}
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.BaselineConflicts != 0 {
			t.Fatalf("BaselineConflicts = %d, want 0 (results=%+v)", rep.BaselineConflicts, rep.Results)
		}
		if got := rep.IneligibleByReason["already reported in baseline"]; got != 2 {
			t.Errorf("IneligibleByReason[already reported in baseline] = %d, want 2 (all=%v)", got, rep.IneligibleByReason)
		}
		if got := rep.IneligibleByReason[ineligibleInfeasibleBranch]; got != 4 {
			t.Errorf("IneligibleByReason[infeasible-branch] = %d, want 4 (all=%v)", got, rep.IneligibleByReason)
		}
	})

	t.Run("Coverage edge cases: population loops, copy/append/make caps, soft lits, const masks, demotion joins, require dominance", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/itemedge\n\ngo 1.24\n")
		if err := os.MkdirAll(filepath.Join(dir, "internal", "stretchr", "testify", "require"), 0o755); err != nil {
			t.Fatalf("mkdir require: %v", err)
		}
		writeTestFile(t, filepath.Join(dir, "internal", "stretchr", "testify", "require", "require.go"), `package require

type TestingT interface{}

func NoError(t TestingT, err error, msgAndArgs ...any) {}
func Nil(t TestingT, obj any, msgAndArgs ...any)       {}
func NotNil(t TestingT, obj any, msgAndArgs ...any)    {}
`)
		lines := []string{
			`package itemedge`,
			``,
			`import (`,
			`	"net/http"`,
			`	"example.com/itemedge/internal/stretchr/testify/require"`,
			`)`,
			``,
			`type T struct{ X int }`,
			`type ReqSlice []*http.Request`,
			`func (r *ReqSlice) Fill() {}`,
			`type Mutex struct{}`,
			`func (m *Mutex) Lock() {}`,
			`type Svc struct {`,
			`	mu   Mutex`,
			`	conn *T`,
			`}`,
			`func makeReq() *http.Request { return nil }`,
			`func getT() (*T, error)      { return &T{X: 1}, nil }`,
			`func maybeT() *T             { return nil }`,
			`func load() *T               { return &T{X: 1} }`,
			`func fillReqs(s []*http.Request) {}`,
			`func loadReqPtr(p **http.Request) {}`,
			`func logPrint() {}`,
			``,
			// Population loop variants: if/else, switch (with & without default), copy, fill, &xs[i], method recv,
			// labeled block, early return, disqualifiers (clear, nil write, reassign), and for-post.
			`func PopulationLoopVariants(n int, cond bool, kind int, src []*http.Request) {`,
			`	// 1. if/else both branches populate -> cleared (trusted type Ineligible).`,
			`	a := make([]*http.Request, n)`,
			`	for i := range a {`,
			`		if cond {`,
			`			a[i] = makeReq()`,
			`		} else {`,
			`			a[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range a {`,
			`		if r == nil { // I:pop-ifelse`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 2. switch with default all cases populate -> cleared.`,
			`	b := make([]*http.Request, n)`,
			`	for i := range b {`,
			`		switch kind {`,
			`		case 1:`,
			`			b[i] = makeReq()`,
			`		default:`,
			`			b[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range b {`,
			`		if r == nil { // I:pop-switch-default`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 3. switch without default -> not populated on all back-edges -> Eligible.`,
			`	c := make([]*http.Request, n)`,
			`	for i := range c {`,
			`		switch kind {`,
			`		case 1:`,
			`			c[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range c {`,
			`		if r == nil { // E:pop-switch-nodefault`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 4. copy(d, src) inside loop -> cleared.`,
			`	d := make([]*http.Request, n)`,
			`	for i := 0; i < n; i++ {`,
			`		if cond {`,
			`			return`,
			`		}`,
			`		copy(d, src)`,
			`	}`,
			`	for _, r := range d {`,
			`		if r == nil { // I:pop-copy`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 5. fillReqs(e) + loadReqPtr(&f[i]) + g.Fill() + labeled block.`,
			`	e := make([]*http.Request, n)`,
			`	for i := 0; i < n; i++ {`,
			`		fillReqs(e)`,
			`	}`,
			`	for _, r := range e {`,
			`		if r == nil { // I:pop-fill`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	f := make([]*http.Request, n)`,
			`	for i := range f {`,
			`		loadReqPtr(&f[i])`,
			`	}`,
			`	for _, r := range f {`,
			`		if r == nil { // I:pop-addr-elem`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	g := make(ReqSlice, n)`,
			`	for i := 0; i < n; i++ {`,
			`		if i < 0 {`,
			`			goto step`,
			`		}`,
			`	step:`,
			`		{`,
			`			g.Fill()`,
			`		}`,
			`		if cond {`,
			`			continue`,
			`		}`,
			`	}`,
			`	for _, r := range g {`,
			`		if r == nil { // I:pop-labeled-method`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 5b. for-init/switch-init + post-stmt population + early panic branch.`,
			`	g2 := make([]*http.Request, n)`,
			`	for i := 0; i < n; i++ {`,
			`		if x := i; x < 0 {`,
			`			panic("neg")`,
			`		}`,
			`		switch k2 := kind; k2 {`,
			`		case 1:`,
			`			g2[i] = makeReq()`,
			`		default:`,
			`			g2[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range g2 {`,
			`		if r == nil { // I:pop-switch-init-panic`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 6. Disqualifiers: literal nil write & clear(xs) & reassign inside loop.`,
			`	h := make([]*http.Request, n)`,
			`	for i := range h {`,
			`		if cond {`,
			`			h[i] = nil`,
			`		} else {`,
			`			h[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range h {`,
			`		if r == nil { // E:pop-disq-nil`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	k := make([]*http.Request, n)`,
			`	for i := range k {`,
			`		clear(k)`,
			`		k[i] = makeReq()`,
			`	}`,
			`	for _, r := range k {`,
			`		if r == nil { // E:pop-disq-clear`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	m := make([]*http.Request, n)`,
			`	for i := range m {`,
			`		m[i] = makeReq()`,
			`		m = make([]*http.Request, n)`,
			`	}`,
			`	for _, r := range m {`,
			`		if r == nil { // E:pop-disq-reassign`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			// Soft map/slice composite literals, sparse keyed literals, variadic/0-arg append,
			// make(len==cap), copy(dst, zeroSrc), full-cap 3-index append, const-index clear/rewrite,
			// and local value array vs aliased array across logPrint().
			`func ContainerLitCapCopyAndArrayEdges(n, j int, param []*T, other1, other2, other3 *T) {`,
			`	c0, err0 := getT()`,
			`	if err0 != nil {`,
			`		return`,
			`	}`,
			`	// Soft map & slice composite literals -> allElemsSoftNonNil (Ineligible, non-pruning).`,
			`	softMap := map[string]*T{"a": c0}`,
			`	for _, v := range softMap {`,
			`		if v == nil { // I:soft-map-lit`,
			`			if other1 == nil { // E:soft-map-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other1.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	nilMap := map[string]*T{"a": nil}`,
			`	for _, v := range nilMap {`,
			`		if v == nil { // E:nil-map-lit`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	softSlice := []*T{c0}`,
			`	softSlice = append(softSlice)`,
			`	softSlice = append(softSlice, []*T{c0}...)`,
			`	for _, v := range softSlice {`,
			`		if v == nil { // I:soft-variadic-append`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	sparse := []*T{1: &T{}}`,
			`	if sparse[0] == nil { // E:sparse-omitted`,
			`		return`,
			`	}`,
			`	_ = sparse[0].X`,
			`	// 3-arg make with cap <= len has NO hasZeroedSpareCap -> reslice stays trusted-type Ineligible.`,
			`	eqCap := make([]*http.Request, 2, 2)`,
			`	eqCap[0] = makeReq()`,
			`	eqCap[1] = makeReq()`,
			`	for _, r := range eqCap[:n] {`,
			`		if r == nil { // I:eqcap-const-reslice`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	sameCap := make([]*http.Request, 0, 0)`,
			`	for _, r := range sameCap[:n] {`,
			`		if r == nil { // I:samecap-zero-reslice`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// copy from zero-init src propagates elemsWrittenNilEvidence to dst.`,
			`	zsrc := make([]*http.Request, 2)`,
			`	zdst := make([]*http.Request, 2)`,
			`	copy(zdst, zsrc)`,
			`	for _, r := range zdst {`,
			`		if r == nil { // E:copy-from-zero-src`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// Full-cap 3-index slice append does not clobber parent container's allElemsHardNonNil.`,
			`	base := []*T{{}, {}}`,
			`	_ = append(base[:1:1], maybeT())`,
			`	if base[0] == nil { // I:fullcap-append-keeps-parent`,
			`		return`,
			`	}`,
			`	_ = base[0].X`,
			`	// Constant-index write nil clears bit; non-const write clears allElemsHard.`,
			`	cm := make([]*T, 2)`,
			`	cm[0] = &T{}`,
			`	cm[0] = nil`,
			`	cm[1] = &T{}`,
			`	if cm[j] == nil { // E:const-bit-cleared-by-nil`,
			`		return`,
			`	}`,
			`	_ = cm[j].X`,
			`	cm2 := []*T{{}, {}}`,
			`	cm2[j] = c0`,
			`	if cm2[0] == nil { // I:dyn-soft-write-demotes-hard-to-soft`,
			`		return`,
			`	}`,
			`	_ = cm2[0].X`,
			`	// Local value array retains allElemsHardNonNil across logPrint(); element-aliased array demotes.`,
			`	arrClean := [2]*T{{}, {}}`,
			`	logPrint()`,
			`	if arrClean[0] == nil { // I:arr-clean-hard`,
			`		if other2 == nil { // I:arr-clean-pruned`,
			`			return`,
			`		}`,
			`		_ = other2.X`,
			`		return`,
			`	}`,
			`	_ = arrClean[0].X`,
			`	arrAliased := [2]*T{{}, {}}`,
			`	_ = arrAliased[:]`,
			`	logPrint()`,
			`	if arrAliased[0] == nil { // I:arr-aliased-soft`,
			`		if other3 == nil { // E:arr-aliased-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other3.X`,
			`		return`,
			`	}`,
			`	_ = arrAliased[0].X`,
			`	// Parameter slice reslice is not localFreshContainer.`,
			`	ps := param[:0]`,
			`	ps = append(ps, &T{})`,
			`	logPrint()`,
			`	_ = ps`,
			`}`,
			``,
			// Branch join of {U} and {NT} demoted eqAlias + transitive demoted alias + post-use container index & append.
			`func DemotedJoinAndPostUseContainer(s *Svc, cond bool, p *T, q *T, tt require.TestingT) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	conn := s.conn`,
			`	if cond {`,
			`		s.mu.Lock()`,
			`	}`,
			`	conn2 := conn`,
			`	if conn2 == nil {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:joined-demoted-reload`,
			`		return 0`,
			`	}`,
			`	// require.NoError known-nil dominance & eqAlias propagation.`,
			`	res, err := getT()`,
			`	resAlias := res`,
			`	require.NoError(tt, err)`,
			`	if resAlias == nil { // I:require-noerror-alias`,
			`		return 0`,
			`	}`,
			`	_ = resAlias.X`,
			`	resNil, errNil := getT()`,
			`	require.Nil(tt, resNil)`,
			`	require.NoError(tt, errNil)`,
			`	if resNil == nil { // E:require-nil-dominates-noerror`,
			`		return 0`,
			`	}`,
			`	_ = resNil.X`,
			`	// Post-use container indexing & variadic append.`,
			`	if p == nil { // I:post-reassigned-from-slice-idx`,
			`		return 0`,
			`	}`,
			`	xs := append([]*T(nil), []*T{{}}...)`,
			`	p = xs[0]`,
			`	if q == nil { // E:post-q-with-nonnil-append`,
			`		return 0`,
			`	}`,
			`	xs = append(xs, q)`,
			`	_ = xs[0].X`,
			`	return s.conn.X + p.X + q.X`,
			`}`,
			``,
			// Closure writes to captured container clear/invalidate elements.
			`func ClosureWritesContainer() {`,
			`	xs := []*T{{}}`,
			`	fn := func() {`,
			`		xs[0] = nil`,
			`	}`,
			`	fn()`,
			`	if xs[0] == nil { // E:closure-wrote-nil`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "edge.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"I:pop-ifelse",
			"I:pop-switch-default",
			"I:pop-copy",
			"I:pop-fill",
			"I:pop-addr-elem",
			"I:eqcap-const-reslice",
			"I:samecap-zero-reslice",
			"I:soft-map-lit",
			"I:soft-variadic-append",
			"I:fullcap-append-keeps-parent",
			"I:dyn-soft-write-demotes-hard-to-soft",
			"I:arr-clean-hard",
			"I:arr-clean-pruned",
			"I:arr-aliased-soft",
			"I:require-noerror-alias",
			"I:post-reassigned-from-slice-idx",
		} {
			ln := lineOf(marker)
			if ineligByLine[ln] == "" {
				t.Errorf("%s (line %d) expected Ineligible, got Eligible", marker, ln)
			}
		}
		for _, marker := range []string{
			"E:pop-switch-nodefault",
			"E:pop-disq-nil",
			"E:pop-disq-clear",
			"E:pop-disq-reassign",
			"E:soft-map-not-pruned",
			"E:nil-map-lit",
			"E:sparse-omitted",
			"E:copy-from-zero-src",
			"E:const-bit-cleared-by-nil",
			"E:arr-aliased-not-pruned",
			"E:joined-demoted-reload",
			"E:require-nil-dominates-noerror",
			"E:post-q-with-nonnil-append",
			"E:closure-wrote-nil",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("Coverage edge cases 2: closure inc/range/chan, sub-slice append demotion, value-array range suppress, loop-break post-use", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/itemedge2\n\ngo 1.24\n")
		lines := []string{
			`package itemedge2`,
			``,
			`import "errors"`,
			``,
			`type T struct{ X int; Cnt int; Inner *T }`,
			`type MyErr struct{ Inner *T }`,
			`func (e *MyErr) Error() string { return "e" }`,
			`type Mutex struct{}`,
			`func (m *Mutex) Lock() {}`,
			`type Svc struct{ mu Mutex; conn *T }`,
			`type Arr2 [2]*T`,
			`func (a *Arr2) Touch() {}`,
			`func getT() (*T, error) { return &T{X: 1}, nil }`,
			`func maybeT() *T        { return nil }`,
			`func takeAddr(p **T)    {}`,
			`func takeArr(a *Arr2)   {}`,
			``,
			// Closure writes: IncDec on captured var & field, range reassignment of captured vars, &p, <-ch, ch <- 1.
			`func ClosureOpsOnCapturedVars(items []*T, ch chan int, s *T) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	i := 0`,
			`	var cur *T`,
			`	if items[i] == nil {`,
			`		return`,
			`	}`,
			`	cur = &T{X: 1}`,
			`	fn := func() {`,
			`		i++`,
			`		s.Cnt++`,
			`		for i, cur = range items {`,
			`			_ = i`,
			`			_ = cur`,
			`		}`,
			`		takeAddr(&cur)`,
			`		<-ch`,
			`		ch <- 1`,
			`	}`,
			`	fn()`,
			`	if cur == nil { // E:closure-range-addr-cur`,
			`		return`,
			`	}`,
			`	_ = cur.X`,
			`	if items[i] == nil { // E:closure-inc-idx`,
			`		return`,
			`	}`,
			`	_ = items[i].X`,
			`}`,
			``,
			// Sub-slice non-fresh append: nil arg, soft arg (demotes hard->soft!), variadic arg,
			// dynamic full-cap slice s[:k:k], and const-mask container demotion.
			`func SubSliceAppendDemotions(k int, more []*T, other *T) {`,
			`	c0, err := getT()`,
			`	if err != nil {`,
			`		return`,
			`	}`,
			`	// Soft append through sub-slice demotes parent allElemsHard -> allElemsSoft.`,
			`	b1 := []*T{{}, {}}`,
			`	s1 := b1[:1]`,
			`	_ = append(s1, c0)`,
			`	if b1[0] == nil { // I:subslice-soft-append-demotes`,
			`		if other == nil { // E:subslice-soft-append-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = b1[0].X`,
			`	// Nil append and variadic append through sub-slice clear allElems*.`,
			`	b2 := make([]*T, 2)`,
			`	b2[0] = &T{}`,
			`	s2 := b2[:1]`,
			`	_ = append(s2, nil)`,
			`	if b2[0] == nil { // I:subslice-nil-append-soft-elem`,
			`		return`,
			`	}`,
			`	_ = b2[0].X`,
			`	b3 := []*T{{}, {}}`,
			`	s3 := b3[:1]`,
			`	_ = append(s3, more...)`,
			`	if b3[k] == nil { // E:subslice-variadic-append-clears`,
			`		return`,
			`	}`,
			`	_ = b3[k].X`,
			`	// Dynamic full-cap 3-index slice append preserves parent.`,
			`	b4 := []*T{{}, {}}`,
			`	_ = append(b4[:k:k], maybeT())`,
			`	if b4[0] == nil { // I:dyn-fullcap-append-keeps`,
			`		return`,
			`	}`,
			`	_ = b4[0].X`,
			`}`,
			``,
			// Value-array range body-entry link suppression triggers (&arr, arr[:], arr.Touch(), arr[0] = ...).
			`func ValueArrayRangeSuppress(arr1, arr2, arr3, arr4 Arr2) {`,
			`	for i, v := range arr1 {`,
			`		takeArr(&arr1)`,
			`		if v == nil { // E:arr-range-addr`,
			`			return`,
			`		}`,
			`		_ = arr1[i].X`,
			`		_ = v.X`,
			`	}`,
			`	for i, v := range arr2 {`,
			`		_ = arr2[:]`,
			`		if v == nil { // E:arr-range-slice`,
			`			return`,
			`		}`,
			`		_ = arr2[i].X`,
			`		_ = v.X`,
			`	}`,
			`	for i, v := range arr3 {`,
			`		arr3.Touch()`,
			`		if v == nil { // E:arr-range-method`,
			`			return`,
			`		}`,
			`		_ = arr3[i].X`,
			`		_ = v.X`,
			`	}`,
			`	for i, v := range arr4 {`,
			`		arr4[0] = maybeT()`,
			`		if v == nil { // E:arr-range-write`,
			`			return`,
			`		}`,
			`		_ = arr4[i].X`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Enclosing loop break exits (for, range chan, range func-iter) for post-loop uses.
			`func EnclosingLoopBreakPostUses(p1, p2, p3 *T, ch <-chan int, iter func(func(int) bool), cond bool) int {`,
			`	for i := 0; i < 2; i++ {`,
			`		if p1 == nil { // I:break-for-non-dom`,
			`			return 0`,
			`		}`,
			`		if cond {`,
			`			break`,
			`		}`,
			`	}`,
			`	for range ch {`,
			`		if p2 == nil { // I:break-chan-non-dom`,
			`			return 0`,
			`		}`,
			`		if cond {`,
			`			break`,
			`		}`,
			`	}`,
			`	for range iter {`,
			`		if p3 == nil { // I:break-iter-non-dom`,
			`			return 0`,
			`		}`,
			`		if cond {`,
			`			break`,
			`		}`,
			`	}`,
			`	return p1.X + p2.X + p3.X`,
			`}`,
			``,
			// Post-use container element non-nil on slice vs map + prefix safety + err/errors.As compound conds + demoted prefix expansion.
			`func PostUseContainerElemAndMap(p *T, p2 *T, m map[string]*T, k string, err error, cond bool, svc *Svc) int {`,
			`	type Box struct{ Inner *T }`,
			`	if p == nil { // E:post-map-not-container-safe`,
			`		return 0`,
			`	}`,
			`	xs := []*Box{{Inner: &T{X: 1}}}`,
			`	_ = xs[0].Inner.X`,
			`	_ = m[k]`,
			`	if p2 == nil { // I:post-slice-alias-reassigned`,
			`		return 0`,
			`	}`,
			`	ys := []*T{{X: 1}}`,
			`	zs := ys`,
			`	p2 = zs[0]`,
			`	_ = p2.X`,
			`	// Compound err == nil and errors.As conditions.`,
			`	r1, e1 := getT()`,
			`	okE1 := e1 == nil`,
			`	if okE1 && cond {`,
			`		if r1 == nil { // I:compound-bool-err-nil`,
			`			return 0`,
			`		}`,
			`		_ = r1.X`,
			`	}`,
			`	r2, e2 := getT()`,
			`	if !(e2 != nil) {`,
			`		if r2 == nil { // I:negated-err-neq`,
			`			return 0`,
			`		}`,
			`		_ = r2.X`,
			`	}`,
			`	var te *MyErr`,
			`	okAs := errors.As(err, &te)`,
			`	if !okAs || !cond {`,
			`		_ = te`,
			`	}`,
			`	if cond && !errors.As(err, &te) {`,
			`		_ = te`,
			`	}`,
			`	// Demoted eqAlias prefix expansion: svc.conn == c -> c.Inner <-> svc.conn.Inner.`,
			`	if svc != nil {`,
			`		c := svc.conn`,
			`		svc.mu.Lock()`,
			`		if c != nil && c.Inner != nil {`,
			`			if svc.conn != nil && svc.conn.Inner == nil {`,
			`				svc.conn.Inner = maybeT()`,
			`			}`,
			`			if svc.conn != nil {`,
			`				if svc.conn.Inner == nil { // E:demoted-prefix-reload`,
			`					return 0`,
			`				}`,
			`				_ = svc.conn.Inner.X`,
			`			}`,
			`		}`,
			`	}`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "edge2.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:closure-range-addr-cur",
			"E:closure-inc-idx",
			"E:subslice-soft-append-not-pruned",
			"E:subslice-variadic-append-clears",
			"E:arr-range-addr",
			"E:arr-range-slice",
			"E:arr-range-method",
			"E:arr-range-write",
			"E:post-map-not-container-safe",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:subslice-soft-append-demotes",
			"I:dyn-fullcap-append-keeps",
			"I:break-for-non-dom",
			"I:break-chan-non-dom",
			"I:break-iter-non-dom",
		} {
			ln := lineOf(marker)
			if ineligByLine[ln] == "" {
				t.Errorf("%s (line %d) expected Ineligible, got Eligible", marker, ln)
			}
		}
	})
}

func TestPR11FinalPolishFixes(t *testing.T) {
	t.Run("1. Companion links preserved on known-nil rebuilds (http.Client.Do, pre-err check, comma-ok, AsType, testify)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item1links\n\ngo 1.25\n")
		if err := os.MkdirAll(filepath.Join(dir, "github.com/stretchr/testify/require"), 0o755); err != nil {
			t.Fatalf("MkdirAll: %v", err)
		}
		writeTestFile(t, filepath.Join(dir, "github.com/stretchr/testify/require/require.go"), `package require
type TestingT interface{}
func Nil(t TestingT, object any, msgAndArgs ...any) {}
func NoError(t TestingT, err error, msgAndArgs ...any) {}
`)
		lines := []string{
			`package item1links`,
			``,
			`import (`,
			`	"log"`,
			`	"net/http"`,
			`	"example.com/item1links/github.com/stretchr/testify/require"`,
			`)`,
			``,
			`type Res struct{ X int }`,
			`func open() (*Res, error) { return nil, nil }`,
			``,
			`func HTTPClientDoDeferClose(c *http.Client, req *http.Request) error {`,
			`	resp, err := c.Do(req)`,
			`	if resp != nil {`,
			`		defer resp.Body.Close()`,
			`	}`,
			`	if err != nil {`,
			`		return err`,
			`	}`,
			`	if resp == nil { // I:http-do-err-guarded`,
			`		return nil`,
			`	}`,
			`	_ = resp.StatusCode`,
			`	return nil`,
			`}`,
			``,
			`func PreErrNilCheckPreservesErrLink() error {`,
			`	res, err := open()`,
			`	if res == nil {`,
			`		log.Print()`,
			`	}`,
			`	if err != nil {`,
			`		return err`,
			`	}`,
			`	if res == nil { // I:pre-err-check-err-guarded`,
			`		return nil`,
			`	}`,
			`	_ = res.X`,
			`	return nil`,
			`}`,
			``,
			`func SameEdgeAndPostErrContrasts() error {`,
			`	res1, err1 := open()`,
			`	if res1 == nil && err1 == nil {`,
			`		if res1 == nil { // E:same-edge-known-nil-blocks-unlock`,
			`			return nil`,
			`		}`,
			`		_ = res1.X`,
			`	}`,
			`	res2, err2 := open()`,
			`	if res2 == nil && err2 == nil {`,
			`		log.Print()`,
			`	}`,
			`	if err2 != nil {`,
			`		return err2`,
			`	}`,
			`	if res2 == nil { // E:same-edge-fallthrough-clears-err-link`,
			`		return nil`,
			`	}`,
			`	_ = res2.X`,
			`	res3, err3 := open()`,
			`	if err3 != nil {`,
			`		return err3`,
			`	}`,
			`	if res3 == nil {`,
			`		log.Print()`,
			`	}`,
			`	if res3 == nil { // E:post-err-check-clears-err-guarded`,
			`		return nil`,
			`	}`,
			`	_ = res3.X`,
			`	return nil`,
			`}`,
			``,
			`func CommaOkPreCheckAndSameEdge(m map[string]*http.Request, k string) {`,
			`	v, ok := m[k]`,
			`	if v == nil {`,
			`		log.Print()`,
			`	}`,
			`	if !ok {`,
			`		return`,
			`	}`,
			`	if v.URL == nil { // I:comma-ok-precheck-trusted`,
			`		return`,
			`	}`,
			`	_ = v.URL.Path`,
			`	v2, ok2 := m[k]`,
			`	if v2 == nil && ok2 {`,
			`		if v2 == nil { // E:comma-ok-same-edge-known-nil`,
			`			return`,
			`		}`,
			`		_ = v2.Method`,
			`	}`,
			`}`,
			``,
			`func TestifyMarkNilPreservesAndBlocks(tt require.TestingT, flag bool) {`,
			`	r1, e1 := open()`,
			`	if flag {`,
			`		require.Nil(tt, r1)`,
			`	} else if r1 == nil {`,
			`		return`,
			`	}`,
			`	require.NoError(tt, e1)`,
			`	if r1 == nil { // I:testify-marknil-branch-join-err-guarded`,
			`		return`,
			`	}`,
			`	_ = r1.X`,
			`	r2, e2 := open()`,
			`	require.Nil(tt, r2)`,
			`	require.NoError(tt, e2)`,
			`	if r2 == nil { // E:testify-marknil-same-path-blocks-unlock`,
			`		return`,
			`	}`,
			`	_ = r2.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "links.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		wantInelig := map[string]string{
			"I:http-do-err-guarded":                     "pointer from error-checked (T, error) call",
			"I:pre-err-check-err-guarded":               "pointer from error-checked (T, error) call",
			"I:comma-ok-precheck-trusted":               "trusted type (*net/http.Request).URL",
			"I:testify-marknil-branch-join-err-guarded": "pointer from error-checked (T, error) call",
		}
		for marker, wantReason := range wantInelig {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != wantReason {
				t.Errorf("%s (line %d) Ineligible reason = %q (eligible=%v), want %q", marker, ln, got, targetByLine[ln], wantReason)
			}
		}
		for _, marker := range []string{
			"E:same-edge-known-nil-blocks-unlock",
			"E:same-edge-fallthrough-clears-err-link",
			"E:post-err-check-clears-err-guarded",
			"E:comma-ok-same-edge-known-nil",
			"E:testify-marknil-same-path-blocks-unlock",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}

		// Verify rebuildKnownNilFact preserves all three companion links (fromErrVar, fromAsTypeOk, fromCommaOk).
		vErr := types.NewVar(token.NoPos, nil, "err", types.Universe.Lookup("error").Type())
		vAsOk := types.NewVar(token.NoPos, nil, "asOk", types.Typ[types.Bool])
		vCommaOk := types.NewVar(token.NoPos, nil, "ok", types.Typ[types.Bool])
		rebuilt := rebuildKnownNilFact(ptrFacts{
			fromErrVar:   vErr,
			fromAsTypeOk: vAsOk,
			fromCommaOk:  vCommaOk,
			nilGuarded:   true,
			errGuarded:   true,
		})
		if !rebuilt.knownNil || !rebuilt.localNilEvidence || rebuilt.nilGuarded || rebuilt.errGuarded ||
			rebuilt.fromErrVar != vErr || rebuilt.fromAsTypeOk != vAsOk || rebuilt.fromCommaOk != vCommaOk {
			t.Errorf("rebuildKnownNilFact did not preserve companion links cleanly: %+v", rebuilt)
		}
	})

	t.Run("2. Gated unsafe-reslice elemsZeroNilEvidence (post-append idioms vs provable zeroed-cap exposure)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item2reslice\n\ngo 1.25\n")
		lines := []string{
			`package item2reslice`,
			``,
			`import "net/http"`,
			``,
			`func makeReq() *http.Request { return nil }`,
			``,
			`func PostAppendResliceIdioms(in []*http.Request, limit, i, end int) {`,
			`	out1 := make([]*http.Request, 0, len(in))`,
			`	for _, r := range in {`,
			`		out1 = append(out1, r)`,
			`	}`,
			`	out1 = out1[:limit]`,
			`	for _, r := range out1 {`,
			`		if r == nil { // I:post-append-truncate`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	out2 := make([]*http.Request, 0, len(in))`,
			`	for _, r := range in {`,
			`		out2 = append(out2, r)`,
			`	}`,
			`	batch := out2[i:end]`,
			`	for _, r := range batch {`,
			`		if r == nil { // I:post-append-batch`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	out3 := make([]*http.Request, 0, len(in))`,
			`	for _, r := range in {`,
			`		out3 = append(out3, r)`,
			`	}`,
			`	out3 = append(out3[:i], out3[i+1:]...)`,
			`	for _, r := range out3 {`,
			`		if r == nil { // I:post-append-delete`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			`func ProvableZeroedCapExposure(n int) {`,
			`	xs := make([]*http.Request, 0, n)`,
			`	for _, r := range xs[:n] {`,
			`		if r == nil { // E:len0-reslice-dynamic`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	ys := make([]*http.Request, 1, 4)`,
			`	ys[0] = makeReq()`,
			`	for _, r := range ys[:2] {`,
			`		if r == nil { // E:const-hi-gt-known-len`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	zs := make([]*http.Request, 1, 4)`,
			`	zs[0] = makeReq()`,
			`	for _, r := range zs[:n] {`,
			`		if r == nil { // I:len1-reslice-dynamic-not-provable`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "reslice.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"I:post-append-truncate",
			"I:post-append-batch",
			"I:post-append-delete",
			"I:len1-reslice-dynamic-not-provable",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible reason = %q (eligible=%v), want %q", marker, ln, got, targetByLine[ln], "trusted type *net/http.Request")
			}
		}
		for _, marker := range []string{
			"E:len0-reslice-dynamic",
			"E:const-hi-gt-known-len",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("3. Trigger (a) induction index validation & switch/select-local break", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item3loop\n\ngo 1.25\n")
		lines := []string{
			`package item3loop`,
			``,
			`import "net/http"`,
			``,
			`func makeReq() *http.Request { return nil }`,
			`func load(dst **http.Request) {}`,
			`func logPrint() {}`,
			``,
			`func TriggerANegatives(n, k, kind int, val any, ch <-chan int) {`,
			`	xsConst := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsConst); i++ {`,
			`		xsConst[0] = makeReq()`,
			`	}`,
			`	for _, r := range xsConst {`,
			`		if r == nil { // E:const-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsInvar := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsInvar); i++ {`,
			`		xsInvar[k] = makeReq()`,
			`	}`,
			`	for _, r := range xsInvar {`,
			`		if r == nil { // E:invariant-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsAddr0 := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsAddr0); i++ {`,
			`		load(&xsAddr0[0])`,
			`	}`,
			`	for _, r := range xsAddr0 {`,
			`		if r == nil { // E:addr-const-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsFreshLocal := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsFreshLocal); i++ {`,
			`		j := 0`,
			`		xsFreshLocal[j] = makeReq()`,
			`	}`,
			`	for _, r := range xsFreshLocal {`,
			`		if r == nil { // E:fresh-body-local-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSwBreak := make([]*http.Request, n)`,
			`	for i := range xsSwBreak {`,
			`		switch kind {`,
			`		case 1:`,
			`			break`,
			`		default:`,
			`			xsSwBreak[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsSwBreak {`,
			`		if r == nil { // E:switch-break-skips-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsTypeSwBreak := make([]*http.Request, n)`,
			`	for i := range xsTypeSwBreak {`,
			`		switch val.(type) {`,
			`		case int:`,
			`			break`,
			`		default:`,
			`			xsTypeSwBreak[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsTypeSwBreak {`,
			`		if r == nil { // E:typeswitch-break-skips-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSelBreak := make([]*http.Request, n)`,
			`	for i := range xsSelBreak {`,
			`		select {`,
			`		case <-ch:`,
			`			break`,
			`		default:`,
			`			xsSelBreak[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsSelBreak {`,
			`		if r == nil { // E:select-break-skips-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsLabeledSw := make([]*http.Request, n)`,
			`	for i := range xsLabeledSw {`,
			`	sw:`,
			`		switch kind {`,
			`		case 1:`,
			`			break sw`,
			`		default:`,
			`			xsLabeledSw[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsLabeledSw {`,
			`		if r == nil { // E:labeled-switch-break-skips-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			`func TriggerAPositives(n, kind int, flag bool, ch <-chan int) {`,
			`	xsRange := make([]*http.Request, n)`,
			`	for i := range xsRange {`,
			`		xsRange[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsRange {`,
			`		if r == nil { // I:range-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsFor := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsFor); i++ {`,
			`		xsFor[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsFor {`,
			`		if r == nil { // I:for-induction-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsAddr := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsAddr); i++ {`,
			`		load(&xsAddr[i])`,
			`	}`,
			`	for _, r := range xsAddr {`,
			`		if r == nil { // I:addr-induction-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSwThenPop := make([]*http.Request, n)`,
			`	for i := range xsSwThenPop {`,
			`		switch kind {`,
			`		case 1:`,
			`			if flag {`,
			`				break`,
			`			}`,
			`			logPrint()`,
			`		}`,
			`		xsSwThenPop[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsSwThenPop {`,
			`		if r == nil { // I:switch-break-then-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSelThenPop := make([]*http.Request, n)`,
			`	for i := range xsSelThenPop {`,
			`		select {`,
			`		case <-ch:`,
			`			break`,
			`		default:`,
			`			logPrint()`,
			`		}`,
			`		xsSelThenPop[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsSelThenPop {`,
			`		if r == nil { // I:select-break-then-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "loop.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:const-index",
			"E:invariant-index",
			"E:addr-const-index",
			"E:fresh-body-local-index",
			"E:switch-break-skips-pop",
			"E:typeswitch-break-skips-pop",
			"E:select-break-skips-pop",
			"E:labeled-switch-break-skips-pop",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:range-index",
			"I:for-induction-index",
			"I:addr-induction-index",
			"I:switch-break-then-pop",
			"I:select-break-then-pop",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible reason = %q (eligible=%v), want %q", marker, ln, got, targetByLine[ln], "trusted type *net/http.Request")
			}
		}
	})

	t.Run("4. Propagate elemsWrittenNilEvidence onto mayAlias parent containers", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item4mayalias\n\ngo 1.25\n")
		lines := []string{
			`package item4mayalias`,
			``,
			`import "net/http"`,
			``,
			`func MayAliasNilWrites(reqs1, reqs2, reqs3, reqs4, reqs5, reqs6, clean []*http.Request) {`,
			`	ys1 := reqs1[:1]`,
			`	ys1[0] = nil`,
			`	if reqs1[0] == nil { // E:subslice-explicit-nil`,
			`		return`,
			`	}`,
			`	_ = reqs1[0].Method`,
			``,
			`	var nilReq *http.Request`,
			`	ys2 := reqs2[:1]`,
			`	ys2[0] = nilReq`,
			`	for _, r := range reqs2 {`,
			`		if r == nil { // E:subslice-nilev-val`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	_ = append(reqs3[:0], nil)`,
			`	for _, r := range reqs3 {`,
			`		if r == nil { // E:append-subslice-nil`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	_ = append(reqs4[:0], nilReq)`,
			`	for _, r := range reqs4 {`,
			`		if r == nil { // E:append-subslice-nilev-val`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	srcWithNil := []*http.Request{nil}`,
			`	copy(reqs5[:1], srcWithNil)`,
			`	for _, r := range reqs5 {`,
			`		if r == nil { // E:copy-inline-subslice-nilsrc`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	ys6 := reqs6[:1]`,
			`	copy(ys6, srcWithNil)`,
			`	for _, r := range reqs6 {`,
			`		if r == nil { // E:copy-subslice-var-nilsrc`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	for _, r := range clean {`,
			`		if r == nil { // I:clean-trusted`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "mayalias.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:subslice-explicit-nil",
			"E:subslice-nilev-val",
			"E:append-subslice-nil",
			"E:append-subslice-nilev-val",
			"E:copy-inline-subslice-nilsrc",
			"E:copy-subslice-var-nilsrc",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		if ln := lineOf("I:clean-trusted"); ineligByLine[ln] != "trusted type *net/http.Request" {
			t.Errorf("I:clean-trusted (line %d) Ineligible=%q (eligible=%v), want trusted type *net/http.Request", ln, ineligByLine[ln], targetByLine[ln])
		}
	})

	t.Run("5. Deterministic closure/addr collection and order-independent joined write summaries (50 iterations)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item5det\n\ngo 1.25\n")
		lines := []string{
			`package item5det`,
			``,
			`import "net/http"`,
			``,
			`type hooks struct {`,
			`	A func()`,
			`	B func()`,
			`}`,
			``,
			`func load() *http.Request { return nil }`,
			`func run(h hooks) {}`,
			`func run2(a, b func()) {}`,
			``,
			`func DeterministicHooks(r1, r2, r3, r4 *http.Request) {`,
			`	h1 := hooks{A: func() { r1 = nil }, B: func() { r1 = load() }}`,
			`	g1 := h1`,
			`	run(g1)`,
			`	if r1 == nil { // E:hooks-ab`,
			`		return`,
			`	}`,
			`	_ = r1.Method`,
			``,
			`	h2 := hooks{B: func() { r2 = load() }, A: func() { r2 = nil }}`,
			`	g2 := h2`,
			`	run(g2)`,
			`	if r2 == nil { // E:hooks-ba`,
			`		return`,
			`	}`,
			`	_ = r2.Method`,
			``,
			`	var h3 hooks`,
			`	h3.A = func() { r3 = nil }`,
			`	h3.B = func() { r3 = load() }`,
			`	run(h3)`,
			`	if r3 == nil { // E:hooks-field-assign`,
			`		return`,
			`	}`,
			`	_ = r3.Method`,
			``,
			`	run2(func() { r4 = nil }, func() { r4 = load() })`,
			`	if r4 == nil { // E:multi-arg-closures`,
			`		return`,
			`	}`,
			`	_ = r4.Method`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "det.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		wantLines := []int{
			lineOf("E:hooks-ab"),
			lineOf("E:hooks-ba"),
			lineOf("E:hooks-field-assign"),
			lineOf("E:multi-arg-closures"),
		}
		pkgs, err := loadPackages(dir, []string{"./..."}, false, nil)
		if err != nil {
			t.Fatalf("loadPackages: %v", err)
		}
		pkg := selectPackages(pkgs)[0]
		f := pkg.Syntax[0]
		tf := pkg.Fset.File(f.Pos())
		trusted := buildTrustedTypeSet(nil)
		pkgNonNil := collectPkgNonNilVars(pkg)
		pkgNilEv := collectPkgNilEvidenceVars(pkg)
		pkgRecovers := collectPkgFuncRecovers(pkg)
		for iter := range 50 {
			targets, ineligible, _ := scanFileGuards(pkg, f, tf, dir, trusted, pkgNonNil, pkgNilEv, pkgRecovers, true)
			got := make([]int, 0, len(targets))
			for _, gt := range targets {
				got = append(got, gt.site.Line)
			}
			slices.Sort(got)
			if !slices.Equal(got, wantLines) {
				t.Fatalf("iter %d: got eligible lines %v (ineligible=%+v), want %v", iter, got, ineligible, wantLines)
			}
		}
	})

	t.Run("6. Phase-0 escapedContainers & range body-entry {U,T}/{U,NT} demotion", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item6escape\n\ngo 1.25\n")
		lines := []string{
			`package item6escape`,
			``,
			`type T struct{ X int }`,
			`func logPrint() {}`,
			`func sink(xs []*T) {}`,
			`func maybeT() *T { return nil }`,
			``,
			`func LaterReturnEscapes(other *T) []*T {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // E:later-return-prevents-pruning`,
			`			return nil`,
			`		}`,
			`		_ = other.X`,
			`		return nil`,
			`	}`,
			`	_ = xs[0].X`,
			`	return xs`,
			`}`,
			``,
			`func LaterSinkEscapes(other *T) {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // E:later-sink-prevents-pruning`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	sink(xs)`,
			`}`,
			``,
			`func LaterAliasSinkEscapes(other *T) {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // E:later-alias-sink-prevents-pruning`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	ys := xs[:1]`,
			`	sink(ys)`,
			`}`,
			``,
			`func LaterClosureCaptureEscapes(other *T) func() {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // E:later-closure-capture-prevents-pruning`,
			`			return nil`,
			`		}`,
			`		_ = other.X`,
			`		return nil`,
			`	}`,
			`	_ = xs[0].X`,
			`	return func() { _ = xs[0] }`,
			`}`,
			``,
			`func TrulyUnescapedStillPrunes(other *T) {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // I:unescaped-still-prunes`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`}`,
			``,
			`func RangeDemotedLinks(xs []*T, m map[string]*T, other1, other2, other3, other4 *T) {`,
			`	for i, v := range xs {`,
			`		if v != nil {`,
			`			if xs[i] == nil { // I:range-nt-soft-redundant`,
			`				if other1 == nil { // E:range-nt-not-pruned`,
			`					return`,
			`				}`,
			`				_ = other1.X`,
			`				return`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`		logPrint()`,
			`	}`,
			`	ys := xs[:1]`,
			`	for i, v := range xs {`,
			`		if v != nil {`,
			`			if xs[i] == nil {`,
			`				if other2 == nil { // E:range-t-not-pruned`,
			`					return`,
			`				}`,
			`				_ = other2.X`,
			`				return`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`		ys[0] = maybeT()`,
			`	}`,
			`	for k, v := range m {`,
			`		if v != nil {`,
			`			if m[k] == nil {`,
			`				if other3 == nil { // E:map-range-nt-not-pruned`,
			`					return`,
			`				}`,
			`				_ = other3.X`,
			`				return`,
			`			}`,
			`			_ = m[k].X`,
			`		}`,
			`		logPrint()`,
			`	}`,
			`	for i, v := range xs {`,
			`		if v != nil {`,
			`			if xs[i] == nil {`,
			`				if other4 == nil { // I:range-clean-still-prunes`,
			`					return`,
			`				}`,
			`				_ = other4.X`,
			`				return`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "escape.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:later-return-prevents-pruning",
			"E:later-sink-prevents-pruning",
			"E:later-alias-sink-prevents-pruning",
			"E:later-closure-capture-prevents-pruning",
			"E:range-nt-not-pruned",
			"E:range-t-not-pruned",
			"E:map-range-nt-not-pruned",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for marker, wantReason := range map[string]string{
			"I:unescaped-still-prunes":   "infeasible-branch",
			"I:range-clean-still-prunes": "infeasible-branch",
			"I:range-nt-soft-redundant":  "already guarded by dominating nil check",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != wantReason {
				t.Errorf("%s (line %d) Ineligible reason = %q (eligible=%v), want %q", marker, ln, got, targetByLine[ln], wantReason)
			}
		}
	})

	t.Run("7. Deletion-site BaselineConflict matches by *types.Var identity, not bare name", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item7shadow\n\ngo 1.25\n")
		lines := []string{
			`package item7shadow`,
			``,
			`type T struct{ X int }`,
			`func newDefault() *T { return nil }`,
			``,
			`func ShadowInnerVarInGuard(p *T) int {`,
			`	if p == nil { // guard-shadow`,
			`		p := newDefault()`,
			`		return p.X`, // baseline NG001 on inner p
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ShadowInnerVarSameLine(p *T) int {`,
			`	if p == nil { p := newDefault(); return p.X } // guard-shadow-sameline`,
			`	return p.X`,
			`}`,
			``,
			`func ShadowAliasInGuard(p *T) int {`,
			`	q := p`,
			`	_ = q`,
			`	if p == nil { // guard-shadow-alias`,
			`		q := newDefault()`,
			`		return q.X`, // baseline NG001 on inner q
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func GenuineSameVarConflict(p *T) int {`,
			`	if p == nil { // guard-same-var-conflict`,
			`		return p.X`, // oracle reports outer p here
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func GenuineLiveAliasConflict(p *T) int {`,
			`	q := p`,
			`	_ = q`,
			`	if p == nil { // guard-live-alias-conflict`,
			`		return q.X`, // oracle reports outer alias q here
			`	}`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "shadow.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		// 1. Real nilguard analyzer (flow-1): shadowing inner p / inner q produce
		// baseline NG001 inside the guard span and MUST register BaselineConflict=false,
		// while BOTH genuine conflicts inside the guard span (outer p in
		// GenuineSameVarConflict and outer alias q in GenuineLiveAliasConflict)
		// register BaselineConflict=true.
		shadowLine := lineOf("guard-shadow")
		sameLine := lineOf("guard-shadow-sameline")
		shadowAliasLine := lineOf("guard-shadow-alias")
		sameVarLine := lineOf("guard-same-var-conflict")
		liveAliasLine := lineOf("guard-live-alias-conflict")
		rep, err := RunGuardDeletion(dir, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion: %v", err)
		}
		if rep.TotalGuards != 5 || rep.Errors != 0 || rep.BaselineConflicts != 2 {
			t.Fatalf("real nilguard report = Total:%d Detected:%d Conflicts:%d Errors:%d (results=%+v)",
				rep.TotalGuards, rep.Detected, rep.BaselineConflicts, rep.Errors, rep.Results)
		}
		realConflictByLine := make(map[int]bool, len(rep.Results))
		for _, r := range rep.Results {
			realConflictByLine[r.Site.Line] = r.BaselineConflict
		}
		if realConflictByLine[shadowLine] || realConflictByLine[sameLine] || realConflictByLine[shadowAliasLine] {
			t.Errorf("shadowing guards had unexpected real BaselineConflict: %+v", realConflictByLine)
		}
		if !realConflictByLine[sameVarLine] {
			t.Errorf("GenuineSameVarConflict (line %d) expected real BaselineConflict=true", sameVarLine)
		}
		if !realConflictByLine[liveAliasLine] {
			t.Errorf("GenuineLiveAliasConflict (line %d) expected real BaselineConflict=true", liveAliasLine)
		}

		// 2. Oracle reporting baseline diagnostics inside every guard body's return expr:
		// shadowing inner p/q MUST remain BaselineConflict=false, while genuine same-var p
		// and live alias q inside the guard span MUST register BaselineConflict=true!
		factory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "shadow_varid_oracle",
				Doc:  "reports baseline diagnostics on every guard body's return selector",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok || ifStmt.Body == nil {
								return true
							}
							ast.Inspect(ifStmt.Body, func(bn ast.Node) bool {
								sel, isSel := bn.(*ast.SelectorExpr)
								if !isSel || sel.Sel.Name != "X" {
									return true
								}
								if id, isID := sel.X.(*ast.Ident); isID {
									pass.Report(analysis.Diagnostic{
										Pos:      sel.Pos(),
										Category: nilguard.CategoryUnguardedPointer,
										Message:  fmt.Sprintf(`pointer %q may be nil`, id.Name),
									})
								}
								return false
							})
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}
		oracleRep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{Strict: true}, factory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		conflictByLine := make(map[int]bool, len(oracleRep.Results))
		for _, r := range oracleRep.Results {
			conflictByLine[r.Site.Line] = r.BaselineConflict
		}
		if conflictByLine[shadowLine] {
			t.Errorf("ShadowInnerVarInGuard (line %d) BaselineConflict = true, want false", shadowLine)
		}
		if conflictByLine[sameLine] {
			t.Errorf("ShadowInnerVarSameLine (line %d) BaselineConflict = true, want false", sameLine)
		}
		if conflictByLine[shadowAliasLine] {
			t.Errorf("ShadowAliasInGuard (line %d) BaselineConflict = true, want false", shadowAliasLine)
		}
		if !conflictByLine[sameVarLine] {
			t.Errorf("GenuineSameVarConflict (line %d) BaselineConflict = false, want true", sameVarLine)
		}
		if !conflictByLine[liveAliasLine] {
			t.Errorf("GenuineLiveAliasConflict (line %d) BaselineConflict = false, want true", liveAliasLine)
		}
		if oracleRep.BaselineConflicts != 2 {
			t.Errorf("oracle BaselineConflicts = %d, want 2 (results=%+v)", oracleRep.BaselineConflicts, oracleRep.Results)
		}

		// Direct unit tests for resolveGuardSiteRootVars edge cases (col==0, sel.Sel pos, nil==p, (*p).X).
		targets, _, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		for _, gt := range targets {
			switch gt.site.Line {
			case shadowLine:
				// Line-only (col == 0) diagnostic on `return p.X` inside guard body resolves to inner p -> false!
				if gt.matchesGuardSiteFinding(shadowLine+2, 0, "p") {
					t.Errorf("col=0 finding on inner p.X should not match outer p")
				}
				// Line-only (col == 0) diagnostic on `if p == nil` resolves to outer p -> true!
				if !gt.matchesGuardSiteFinding(shadowLine, 0, "p") {
					t.Errorf("col=0 finding on outer if p == nil should match outer p")
				}
			case sameVarLine:
				// Diagnostic positioned at sel.Sel (`X` of `p.X`) resolves via sel.X to outer p -> true!
				var selPos token.Position
				ast.Inspect(gt.guardStmt.Body, func(n ast.Node) bool {
					if sel, ok := n.(*ast.SelectorExpr); ok && sel.Sel.Name == "X" {
						selPos = gt.basePkg.Fset.Position(sel.Sel.Pos())
						return false
					}
					return true
				})
				if !gt.matchesGuardSiteFinding(selPos.Line, selPos.Column, "p") {
					t.Errorf("sel.Sel.Pos() finding on outer p.X should match outer p")
				}
			}
		}
	})

	t.Run("8. Additional branch coverage for index conversions, switch fallthrough/nested loops, range fallback demotion, and root-var resolution", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item8cov\n\ngo 1.25\n")
		lines := []string{
			`package item8cov`,
			``,
			`import "net/http"`,
			``,
			`type T struct{ X int }`,
			`type ReqBox struct{ R *http.Request }`,
			`func (b *ReqBox) Fill() {}`,
			`type RecNode struct { Next *RecNode; Items []*T }`,
			`type ValBox struct { Items []*T; Arr [2]*T }`,
			`var globalSlice []*T`,
			`func makeReq() *http.Request { return nil }`,
			`func maybeT() *T { return nil }`,
			`func logPrint() {}`,
			`func sink(xs []*T) {}`,
			`func sinkAny(v any) {}`,
			``,
			`func LoopAndSwitchEdgeCases(n, kind int, flag bool, val any, ch chan int) {`,
			`	xsConv := make([]*http.Request, n)`,
			`	for i := uint(0); i < uint(len(xsConv)); i++ {`,
			`		xsConv[int(i)] = makeReq()`,
			`	}`,
			`	for _, r := range xsConv {`,
			`		if r == nil { // I:uint-conv-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsExprIdx := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsExprIdx); i++ {`,
			`		xsExprIdx[i+0] = makeReq()`,
			`	}`,
			`	for _, r := range xsExprIdx {`,
			`		if r == nil { // E:non-ident-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsFall := make([]*http.Request, n)`,
			`	for i := range xsFall {`,
			`		switch kind {`,
			`		case 1:`,
			`			fallthrough`,
			`		default:`,
			`			xsFall[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsFall {`,
			`		if r == nil { // I:switch-fallthrough`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsMultiBrk := make([]*http.Request, n)`,
			`	for i := range xsMultiBrk {`,
			`		switch kind {`,
			`		case 1:`,
			`			if flag {`,
			`				break`,
			`			}`,
			`			xsMultiBrk[i] = makeReq()`,
			`			break`,
			`		default:`,
			`			xsMultiBrk[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsMultiBrk {`,
			`		if r == nil { // E:multi-switch-break-one-unpop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsNested := make([]*http.Request, n)`,
			`outer:`,
			`	for i := range xsNested {`,
			`		for j := 0; j < 2; j++ {`,
			`			if flag {`,
			`				continue outer`,
			`			}`,
			`		}`,
			`		xsNested[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsNested {`,
			`		if r == nil { // E:nested-loop-continue-outer`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsTypeSw := make([]*http.Request, n)`,
			`	for i := range xsTypeSw {`,
			`		switch x := val; x.(type) {`,
			`		case int:`,
			`			xsTypeSw[i] = makeReq()`,
			`		default:`,
			`			xsTypeSw[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsTypeSw {`,
			`		if r == nil { // I:typeswitch-all-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSelSend := make([]*http.Request, n)`,
			`	for i := range xsSelSend {`,
			`		select {`,
			`		case ch <- i:`,
			`			xsSelSend[i] = makeReq()`,
			`		default:`,
			`			xsSelSend[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsSelSend {`,
			`		if r == nil { // I:select-send-all-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsPtrRecv := make([]ReqBox, n)`,
			`	for i := range xsPtrRecv {`,
			`		(&xsPtrRecv[i]).Fill()`,
			`	}`,
			`	for i := range xsPtrRecv {`,
			`		if xsPtrRecv[i].R == nil { // I:ptr-recv-elem-method`,
			`			return`,
			`		}`,
			`		_ = xsPtrRecv[i].R.Method`,
			`	}`,
			`	xsPtrRecv0 := make([]ReqBox, n)`,
			`	for i := 0; i < len(xsPtrRecv0); i++ {`,
			`		(&xsPtrRecv0[0]).Fill()`,
			`	}`,
			`	for i := range xsPtrRecv0 {`,
			`		if xsPtrRecv0[i].R == nil { // E:ptr-recv-const-index`,
			`			return`,
			`		}`,
			`		_ = xsPtrRecv0[i].R.Method`,
			`	}`,
			`}`,
			``,
			`func RangeFallbackAndEscapeEdgeCases(xs []*T, m map[string]*T, ch chan int, other *T, flag bool) (namedOut []*T) {`,
			`	for i, v := range xs {`,
			`		if v != nil {`,
			`			if xs[i] == nil {`,
			`				if other == nil { // E:range-reassigned-v-fallback-nt`,
			`					return nil`,
			`				}`,
			`				_ = other.X`,
			`				return nil`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`		v = maybeT()`,
			`		func() { sink(xs) }()`,
			`		_ = copy(xs, xs)`,
			`		xs[i] = maybeT()`,
			`		ch <- 1`,
			`		<-ch`,
			`		logPrint()`,
			`	}`,
			`	for k, v := range m {`,
			`		if v != nil {`,
			`			if m[k] == nil {`,
			`				if other == nil { // E:map-range-reassigned-v-delete`,
			`					return nil`,
			`				}`,
			`				_ = other.X`,
			`				return nil`,
			`			}`,
			`			_ = m[k].X`,
			`		}`,
			`		v = maybeT()`,
			`		delete(m, k)`,
			`	}`,
			`	for i, v := range xs {`,
			`		if flag {`,
			`			goto skip`,
			`		}`,
			`	skip:`,
			`		if v != nil {`,
			`			if xs[i] == nil {`,
			`				if other == nil { // E:goto-range-fallback`,
			`					return nil`,
			`				}`,
			`				_ = other.X`,
			`				return nil`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`		logPrint()`,
			`	}`,
			`	namedOut = []*T{{}, {}}`,
			`	logPrint()`,
			`	if namedOut[0] == nil {`,
			`		if other == nil { // E:named-return-escapes`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = namedOut[0].X`,
			`	locGlobal := []*T{{}, {}}`,
			`	var box ValBox`,
			`	var rec RecNode`,
			`	_ = rec`,
			`	box.Items = []*T{{}, {}}`,
			`	_ = &locGlobal[0]`,
			`	var anyHold any = locGlobal`,
			`	sinkAny(anyHold)`,
			`	globalSlice = locGlobal`,
			`	return`,
			`}`,
			``,
			`type wrap struct {`,
			`	S *T`,
			`	F func()`,
			`}`,
			`func runAny(v any) {}`,
			`func ClosureSubLitsAndShallowOrder(w *wrap, r *http.Request) {`,
			`	sub := func() { r = nil }`,
			`	fnSlice := []func(){func() { sub() }, func() { r = makeReq() }}`,
			`	runAny(fnSlice[0])`,
			`	if r == nil { // E:closure-sublit-index`,
			`		return`,
			`	}`,
			`	_ = r.Method`,
			`	w2 := wrap{F: func() { w = nil; w.S = nil }}`,
			`	runAny(w2.F)`,
			`	if w == nil { // E:closure-nested-nil-order`,
			`		return`,
			`	}`,
			`	_ = w.S`,
			`}`,
			``,
			`func RootVarExprForms(p *T, xs []*T, x any) {`,
			`	_ = (*p).X`,
			`	_ = *p`,
			`	_ = &p`,
			`	_ = xs[0]`,
			`	_ = xs[:1]`,
			`	_ = x.(*T)`,
			`	_ = (nil == p)`,
			`	_ = (*T)(p)`,
			`	_ = p == nil`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "cov8.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:non-ident-index",
			"E:multi-switch-break-one-unpop",
			"E:nested-loop-continue-outer",
			"E:ptr-recv-const-index",
			"E:range-reassigned-v-fallback-nt",
			"E:map-range-reassigned-v-delete",
			"E:goto-range-fallback",
			"E:named-return-escapes",
			"E:closure-sublit-index",
			"E:closure-nested-nil-order",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:uint-conv-index",
			"I:switch-fallthrough",
			"I:typeswitch-all-pop",
			"I:select-send-all-pop",
			"I:ptr-recv-elem-method",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want trusted type *net/http.Request", marker, ln, got, targetByLine[ln])
			}
		}

		// Exercise resolveExprRootVar and diagTargetRootName on every AST expression kind.
		if diagTargetRootName("s.P") != "s" || diagTargetRootName("xs[0]") != "xs" || diagTargetRootName("p") != "p" {
			t.Errorf("diagTargetRootName mismatch")
		}
		if resolveExprRootVar(nil, nil) != nil {
			t.Errorf("resolveExprRootVar(nil, nil) should be nil")
		}
		pkgs, err := loadPackages(dir, []string{"./..."}, false, nil)
		if err != nil {
			t.Fatalf("loadPackages: %v", err)
		}
		pkg := selectPackages(pkgs)[0]
		ast.Inspect(pkg.Syntax[0], func(n ast.Node) bool {
			fd, ok := n.(*ast.FuncDecl)
			if !ok || fd.Name.Name != "RootVarExprForms" {
				return true
			}
			for _, stmt := range fd.Body.List {
				if as, ok := stmt.(*ast.AssignStmt); ok && len(as.Rhs) == 1 {
					if v := resolveExprRootVar(pkg.TypesInfo, as.Rhs[0]); v == nil {
						t.Errorf("resolveExprRootVar returned nil for RHS %T", as.Rhs[0])
					}
				}
			}
			return false
		})
	})
}

func TestPR11OpusFinalFixesSuite(t *testing.T) {
	t.Run("1. Row-4a by-value slice ops demote hard -> soft, Row-4b maps/header-reaching ptr ops clear both, and empty maps are vacuously hard-clean", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/row4demote\n\ngo 1.25\n")
		lines := []string{
			`package row4demote`,
			``,
			`import "encoding/json"`,
			``,
			`type T struct{ X int }`,
			`type Svc struct{ items []*T }`,
			`func (s *Svc) connect() {}`,
			`type Cfg struct{ Items []*T; M map[string]*T }`,
			`type MySlice []*T`,
			`func (m *MySlice) M() {}`,
			`func fill(xs []*T) {}`,
			`func fillMap(m map[string]*T) {}`,
			``,
			`func Row4SliceRangeIndexAndSubslice(i int, other, softSeed *T) {`,
			`	xs := []*T{{}}`,
			`	fill(xs)`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:fill-range`,
			`			if other == nil { // E:fill-range-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	if xs[i] == nil { // I:fill-index`,
			`		if other == nil { // E:fill-index-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[i].X`,
			`	xs2 := []*T{{}}`,
			`	fill(xs2[:])`,
			`	for _, v := range xs2 {`,
			`		if v == nil { // I:fill-subslice-range`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	// Existing allElemsSoftNonNil is retained across Row-4a fill(soft).`,
			`	if softSeed == nil { // E:soft-seed`,
			`		return`,
			`	}`,
			`	fill(nil)`,
			`	soft := []*T{softSeed}`,
			`	fill(soft)`,
			`	for _, v := range soft {`,
			`		if v == nil { // I:fill-retains-soft`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	_ = softSeed.X`,
			`}`,
			``,
			`func Row4bPtrRecvAndPtrArg(s *Svc, cfg *Cfg, b []byte, i int) {`,
			`	s.items = []*T{{}}`,
			`	s.connect()`,
			`	for _, v := range s.items {`,
			`		if v == nil { // E:connect-items-range`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	if s.items[i] == nil { // E:connect-items-index`,
			`		return`,
			`	}`,
			`	_ = s.items[i].X`,
			`	cfg.Items = []*T{{}}`,
			`	_ = json.Unmarshal(b, cfg)`,
			`	for _, v := range cfg.Items {`,
			`		if v == nil { // E:unmarshal-cfg-ptr`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func Row3ContrastsClearAllElems(b []byte, i int) {`,
			`	xs := []*T{{}}`,
			`	_ = json.Unmarshal(b, &xs)`,
			`	for _, v := range xs {`,
			`		if v == nil { // E:row3-unmarshal-addr-slice`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	xs2 := []*T{{}}`,
			`	_ = json.Unmarshal(b, &xs2[i])`,
			`	for _, v := range xs2 {`,
			`		if v == nil { // E:row3-unmarshal-addr-elem`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	xs3 := []*T{{}}`,
			`	ys3 := xs3[:]`,
			`	_ = json.Unmarshal(b, &ys3[0])`,
			`	for _, v := range xs3 {`,
			`		if v == nil { // E:row3-unmarshal-alias-elem`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	xs4 := []*T{{}}`,
			`	(*MySlice)(&xs4).M()`,
			`	for _, v := range xs4 {`,
			`		if v == nil { // E:row3-conv-ptr-method`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	var ms MySlice = MySlice{{}}`,
			`	ms.M()`,
			`	for _, v := range ms {`,
			`		if v == nil { // E:row3-implicit-addr-method`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func EmptyMapsVacuouslyHardClean(other *T) {`,
			`	m1 := make(map[string]*T)`,
			`	for _, v := range m1 {`,
			`		if v == nil { // I:empty-make-map`,
			`			if other == nil { // I:empty-make-map-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	m2 := make(map[string]*T, 4)`,
			`	for _, v := range m2 {`,
			`		if v == nil { // I:empty-make-map-cap`,
			`			if other == nil { // I:empty-make-map-cap-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	var m3 map[string]*T`,
			`	for _, v := range m3 {`,
			`		if v == nil { // I:empty-var-map`,
			`			if other == nil { // I:empty-var-map-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	m4 := map[string]*T(nil)`,
			`	for _, v := range m4 {`,
			`		if v == nil { // I:empty-nil-conv-map`,
			`			if other == nil { // I:empty-nil-conv-map-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	m5 := make(map[string]*T, 4)`,
			`	fillMap(m5)`,
			`	for _, v := range m5 {`,
			`		if v == nil { // E:empty-make-map-row4b-cleared`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "row4.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:fill-range-not-pruned",
			"E:fill-index-not-pruned",
			"E:connect-items-range",
			"E:connect-items-index",
			"E:unmarshal-cfg-ptr",
			"E:row3-unmarshal-addr-slice",
			"E:row3-unmarshal-addr-elem",
			"E:row3-unmarshal-alias-elem",
			"E:row3-conv-ptr-method",
			"E:row3-implicit-addr-method",
			"E:empty-make-map-row4b-cleared",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for m, wantSubstr := range map[string]string{
			"I:fill-range":                "all-non-nil",
			"I:fill-index":                "all-non-nil",
			"I:fill-subslice-range":       "all-non-nil",
			"I:fill-retains-soft":         "all-non-nil",
			"I:empty-make-map":            "all-non-nil",
			"I:empty-make-map-pruned":     ineligibleInfeasibleBranch,
			"I:empty-make-map-cap":        "all-non-nil",
			"I:empty-make-map-cap-pruned": ineligibleInfeasibleBranch,
			"I:empty-var-map":             "all-non-nil",
			"I:empty-var-map-pruned":      ineligibleInfeasibleBranch,
			"I:empty-nil-conv-map":        "all-non-nil",
			"I:empty-nil-conv-map-pruned": ineligibleInfeasibleBranch,
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; !strings.Contains(got, wantSubstr) {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want containing %q", m, ln, got, targetByLine[ln], wantSubstr)
			}
		}
	})

	t.Run("2. Preserve elemsZeroNilEvidence on derived writes & append, clear hasZeroedSpareCap, and value-receiver container methods", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item2zero\n\ngo 1.25\n")
		lines := []string{
			`package item2zero`,
			``,
			`import "net/http"`,
			``,
			`type reqSlice []*http.Request`,
			`func (r reqSlice) Fill() {}`,
			`func (r reqSlice) Sort() {}`,
			``,
			`func DerivedSingleElemWriteAndAppendPreserveZeroInit(r *http.Request) {`,
			`	reqs := make([]*http.Request, 2)`,
			`	ys := reqs[:1]`,
			`	ys[0] = r`,
			`	if reqs[1] == nil { // E:derived-write-preserves-zero-init`,
			`		return`,
			`	}`,
			`	_ = reqs[1].URL`,
			``,
			`	reqs2 := make([]*http.Request, 2)`,
			`	_ = append(reqs2[:0], r)`,
			`	if reqs2[1] == nil { // E:append-reslice-preserves-zero-init`,
			`		return`,
			`	}`,
			`	_ = reqs2[1].URL`,
			``,
			`	reqs3 := make([]*http.Request, 2)`,
			`	reqs3[:1][0] = &http.Request{}`,
			`	for _, v := range reqs3 {`,
			`		if v == nil { // E:inline-reslice-hard-write-preserves-zero-init`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
			``,
			`func AppendAndResliceWritesClearZeroedSpareCap() {`,
			`	xs := make([]*http.Request, 0, 4)`,
			`	_ = append(xs, &http.Request{})`,
			`	for _, v := range xs[:1] {`,
			`		if v == nil { // I:append-clears-spare-cap`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	xs2 := make([]*http.Request, 0, 4)`,
			`	alias := xs2`,
			`	_ = append(alias, &http.Request{})`,
			`	for _, v := range xs2[:1] {`,
			`		if v == nil { // I:alias-append-clears-spare-cap`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	xs3 := make([]*http.Request, 0, 4)`,
			`	xs3[:2][0] = &http.Request{}`,
			`	for _, v := range xs3[:1] {`,
			`		if v == nil { // I:reslice-write-clears-spare-cap`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	xs4 := make([]*http.Request, 0, 4)`,
			`	_ = copy(xs4[:2], []*http.Request{&http.Request{}})`,
			`	for _, v := range xs4[:1] {`,
			`		if v == nil { // I:copy-reslice-clears-spare-cap`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
			``,
			`func ValueReceiverContainerMethodsClearZeroInit() {`,
			`	reqs := make(reqSlice, 2)`,
			`	reqs.Fill()`,
			`	for _, v := range reqs {`,
			`		if v == nil { // I:val-recv-fill-clears-zero-init`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	reqs2 := make(reqSlice, 2)`,
			`	reqs2.Sort()`,
			`	for _, v := range reqs2 {`,
			`		if v == nil { // I:val-recv-sort-clears-zero-init`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	reqs3 := make([]*http.Request, 2)`,
			`	reqSlice(reqs3).Fill()`,
			`	for _, v := range reqs3 {`,
			`		if v == nil { // I:val-recv-conv-fill-clears-zero-init`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	reqs4 := make(reqSlice, 2)`,
			`	for range reqs4 {`,
			`		reqs4.Fill()`,
			`	}`,
			`	for _, v := range reqs4 {`,
			`		if v == nil { // I:val-recv-loop-fill-clears-zero-init`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "item2zero.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:derived-write-preserves-zero-init",
			"E:append-reslice-preserves-zero-init",
			"E:inline-reslice-hard-write-preserves-zero-init",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for _, m := range []string{
			"I:append-clears-spare-cap",
			"I:alias-append-clears-spare-cap",
			"I:reslice-write-clears-spare-cap",
			"I:copy-reslice-clears-spare-cap",
			"I:val-recv-fill-clears-zero-init",
			"I:val-recv-sort-clears-zero-init",
			"I:val-recv-conv-fill-clears-zero-init",
			"I:val-recv-loop-fill-clears-zero-init",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want trusted type *net/http.Request", m, ln, got, targetByLine[ln])
			}
		}
	})

	t.Run("3. Zero-initialized and omitted pointer/map struct fields seed knownNil", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/structknownnil\n\ngo 1.25\n")
		lines := []string{
			`package structknownnil`,
			``,
			`type T struct{ X int }`,
			`type Config struct {`,
			`	Tag int`,
			`	DB  *T`,
			`	M   map[string]*T`,
			`}`,
			``,
			`func ZeroStructVarInfeasibleBranch(p *T) {`,
			`	var cfg Config`,
			`	if cfg.DB != nil {`,
			`		if p == nil { // I:var-cfg-db-infeasible`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`}`,
			``,
			`func OmittedStructFieldKnownNilComparison(p *T) {`,
			`	cfg := Config{}`,
			`	if p != cfg.DB {`,
			`		if p == nil { // I:omitted-cfg-db-neq-proves-p`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	cfg2 := Config{Tag: 1}`,
			`	if cfg2.DB != nil {`,
			`		if p == nil { // I:omitted-field-infeasible`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	if cfg2.M != nil {`,
			`		if p == nil { // I:omitted-map-infeasible`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	cfg3 := new(Config)`,
			`	if cfg3.DB != nil {`,
			`		if p == nil { // I:new-cfg-db-infeasible`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "structknownnil.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for m, wantReason := range map[string]string{
			"I:var-cfg-db-infeasible":       ineligibleInfeasibleBranch,
			"I:omitted-cfg-db-neq-proves-p": "already guarded by dominating nil check",
			"I:omitted-field-infeasible":    ineligibleInfeasibleBranch,
			"I:omitted-map-infeasible":      ineligibleInfeasibleBranch,
			"I:new-cfg-db-infeasible":       ineligibleInfeasibleBranch,
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != wantReason {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want %q", m, ln, got, targetByLine[ln], wantReason)
			}
		}
	})

	t.Run("4. Nested constraint interfaces expand recursively in constraintMayMatchType for division panic", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/nestedconstraint\n\ngo 1.25\n")
		lines := []string{
			`package nestedconstraint`,
			``,
			`type T struct{ X int }`,
			`type Signed interface{ ~int | ~int64 }`,
			`type Unsigned interface{ ~uint | ~uint64 }`,
			`type Integer interface{ Signed | Unsigned }`,
			`type DeepInteger interface{ Integer }`,
			`type Float interface{ ~float32 | ~float64 }`,
			`type DeepFloat interface{ Float }`,
			``,
			`func DivNestedUnionConstraint[N Integer](a, b N, p *T) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a / b`,
			`		p = &T{X: 1}`,
			`	}()`,
			`	if p == nil { // E:nested-union-div-may-panic`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func DivDeepNestedInterfaceConstraint[N DeepInteger](a, b N, p *T) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a / b`,
			`		p = &T{X: 2}`,
			`	}()`,
			`	if p == nil { // E:deep-embedded-div-may-panic`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func DivNestedFloatNeverPanics[F DeepFloat](a, b F, p *T) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a / b`,
			`		p = &T{X: 3}`,
			`	}()`,
			`	if p == nil { // I:nested-float-no-panic`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "nestedconstraint.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{"E:nested-union-div-may-panic", "E:deep-embedded-div-may-panic"} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible (division may panic -> pre-panic p in join), got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		lnFloat := lineOf("I:nested-float-no-panic")
		if got := ineligByLine[lnFloat]; !strings.Contains(got, "non-nil origin") {
			t.Errorf("I:nested-float-no-panic (line %d) Ineligible=%q (eligible=%v), want non-nil origin", lnFloat, got, targetByLine[lnFloat])
		}

		// Direct unit checks on constraintMayMatchType edge cases (nil, visited cycle guard).
		if !constraintMayMatchType(nil, typeMayBeInt) {
			t.Errorf("constraintMayMatchType(nil) = false, want true")
		}
		floatUnion := types.NewUnion([]*types.Term{types.NewTerm(true, types.Typ[types.Float64])})
		floatIface := types.NewInterfaceType(nil, []types.Type{floatUnion})
		floatIface.Complete()
		visited := map[types.Type]bool{floatIface: true}
		if constraintMayMatchTypeVisited(floatIface, typeMayBeInt, visited) {
			t.Errorf("constraintMayMatchTypeVisited(already-visited) = true, want false")
		}
	})
}

func TestSelectIncDecResliceAndFreshElemHardening(t *testing.T) {
	t.Run("1. Select evaluates all clause channel and send operands once on entry before branching", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/selectentry\n\ngo 1.25\n")
		lines := []string{
			`package selectentry`,
			``,
			`type P struct {`,
			`	done chan struct{}`,
			`	X    int`,
			`}`,
			`type Conn struct{ X int }`,
			`type Svc struct{ conn *Conn }`,
			`type Ctx interface{ Done() <-chan struct{} }`,
			`func loadConn() *Conn { return nil }`,
			`func mutateAndGetChan(pp **P) <-chan int { *pp = nil; return nil }`,
			``,
			`func SelectSiblingRecvOperandDeref(p *P, tick <-chan int) {`,
			`	select {`,
			`	case <-p.done:`,
			`		return`,
			`	case <-tick:`,
			`		if p == nil { // I:select-sibling-recv-deref`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`}`,
			``,
			`func SelectDefaultSeesSiblingSendOperandDeref(p *P, ch chan int) {`,
			`	select {`,
			`	case ch <- p.X:`,
			`		return`,
			`	default:`,
			`		if p == nil { // I:select-default-send-deref`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`}`,
			``,
			`func SelectDefaultSeesSiblingCallDemotion(s *Svc, ctx Ctx, p *P) {`,
			`	if s.conn == nil { // I:select-pre-conn`,
			`		return`,
			`	}`,
			`	select {`,
			`	case <-ctx.Done():`,
			`		return`,
			`	default:`,
			`		if s.conn == nil {`,
			`			s.conn = loadConn()`,
			`		}`,
			`		if s.conn == nil { // E:select-default-final-guard`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	}`,
			`	if p == nil { // I:select-pre-p`,
			`		return`,
			`	}`,
			`	_ = p.X`,
			`}`,
			``,
			`func SelectDefaultSeesSiblingCallNotInfeasible(s *Svc, ctx Ctx, p *P) {`,
			`	if s.conn == nil { // I:select-infeas-pre`,
			`		return`,
			`	}`,
			`	select {`,
			`	case <-ctx.Done():`,
			`		return`,
			`	default:`,
			`		if s.conn == nil {`,
			`			if p == nil { // E:select-default-not-infeasible`,
			`				return`,
			`			}`,
			`			_ = p.X`,
			`		}`,
			`	}`,
			`}`,
			``,
			`func SelectEntryOperandDominatesPostUse(p *P) {`,
			`	if p == nil { // E:select-entry-post-use`,
			`		return`,
			`	}`,
			`	select {`,
			`	case <-p.done:`,
			`		return`,
			`	default:`,
			`		return`,
			`	}`,
			`}`,
			``,
			`func SelectEntryOperandLoopDirty(p *P, cond bool, ch chan int, pch <-chan *P) {`,
			`	if p == nil { // I:select-loop-pre`,
			`		return`,
			`	}`,
			`	for cond {`,
			`		if p == nil { // E:select-loop-body-guard`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`		select {`,
			`		case <-mutateAndGetChan(&p):`,
			`		case ch <- 1:`,
			`		case p = <-pch:`,
			`		default:`,
			`		}`,
			`	}`,
			`}`,
			``,
			`func SelectPostGuardSendAndRecvAssign(p *P, ch chan int, pch <-chan *P) {`,
			`	if p == nil { // E:select-post-send-recv`,
			`		return`,
			`	}`,
			`	select {`,
			`	case ch <- p.X:`,
			`	case p = <-pch:`,
			`		return`,
			`	case <-pch:`,
			`	default:`,
			`	}`,
			`	_ = p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "selectentry.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for m, wantReason := range map[string]string{
			"I:select-sibling-recv-deref": "already dereferenced before guard",
			"I:select-default-send-deref": "already dereferenced before guard",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != wantReason {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want %q", m, ln, got, targetByLine[ln], wantReason)
			}
		}
		for _, m := range []string{
			"E:select-default-final-guard",
			"E:select-default-not-infeasible",
			"E:select-entry-post-use",
			"E:select-loop-body-guard",
			"E:select-post-send-recv",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("2. IncDecStmt full LHS invalidation, StarExpr mutation, and FuncLit scans in LHS/IncDec", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/incdec\n\ngo 1.25\n")
		lines := []string{
			`package incdec`,
			``,
			`type T struct {`,
			`	X int`,
			`	N int`,
			`}`,
			`func loadIdx(pp **T) int { *pp = nil; return 0 }`,
			``,
			`func IncDecAddrTakenMutation(p *T, counts []int) {`,
			`	if p == nil { // I:incdec-addr-first`,
			`		return`,
			`	}`,
			`	counts[loadIdx(&p)]++`,
			`	if p == nil { // E:incdec-addr-second`,
			`		return`,
			`	}`,
			`	_ = p.X`,
			`}`,
			``,
			`func IncDecStarIndexMutation(items []*T, i int) {`,
			`	if items[i] == nil { // I:incdec-star-first`,
			`		return`,
			`	}`,
			`	q := &i`,
			`	*q++`,
			`	if items[i] == nil { // E:incdec-star-second`,
			`		return`,
			`	}`,
			`	_ = items[i].X`,
			`}`,
			``,
			`func IncDecFuncLitInOperand(p *T, counts []int) {`,
			`	counts[func() int {`,
			`		if p == nil { // E:incdec-funclit`,
			`			return 0`,
			`		}`,
			`		return p.N`,
			`	}()]++`,
			`}`,
			``,
			`func AssignLHSFuncLitInIndex(p *T, counts []int) {`,
			`	counts[func() int {`,
			`		if p == nil { // E:assign-lhs-funclit`,
			`			return 0`,
			`		}`,
			`		return p.N`,
			`	}()] = 1`,
			`}`,
			``,
			`func ClosureStarIncDecInvalidatesIndex(items []*T, i int) {`,
			`	if items[i] == nil { // I:closure-star-first`,
			`		return`,
			`	}`,
			`	q := &i`,
			`	bump := func() { *q++ }`,
			`	bump()`,
			`	if items[i] == nil { // E:closure-star-second`,
			`		return`,
			`	}`,
			`	_ = items[i].X`,
			`}`,
			``,
			`func GotoLoopStarIncDecInvalidatesIndex(items []*T, i int, cond bool) {`,
			`	if items[i] == nil { // I:goto-star-first`,
			`		return`,
			`	}`,
			`	q := &i`,
			`	for cond {`,
			`		if cond {`,
			`			goto step`,
			`		}`,
			`	step:`,
			`		*q++`,
			`		cond = false`,
			`	}`,
			`	if items[i] == nil { // E:goto-star-second`,
			`		return`,
			`	}`,
			`	_ = items[i].X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "incdec.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:incdec-addr-second",
			"E:incdec-star-second",
			"E:incdec-funclit",
			"E:assign-lhs-funclit",
			"E:closure-star-second",
			"E:goto-star-second",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("3. Constant-index masks on reslices, array conversions, append, and per-slot written nil evidence", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/reslicemasks\n\ngo 1.25\n")
		lines := []string{
			`package reslicemasks`,
			``,
			`import "net/http"`,
			``,
			`type T struct{ X int }`,
			``,
			`func ReslicePrefixPromotesAllElemsHard() {`,
			`	xs := make([]*T, 4)`,
			`	xs[0] = &T{}`,
			`	xs[1] = &T{}`,
			`	for _, v := range xs[:2] {`,
			`		if v == nil { // I:reslice-prefix-hard`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func ResliceShiftedLoAndPartialControl() {`,
			`	xs := make([]*T, 4)`,
			`	xs[1] = &T{}`,
			`	xs[2] = &T{}`,
			`	ys := xs[1:3]`,
			`	if ys[0] == nil { // I:reslice-lo-idx0`,
			`		return`,
			`	}`,
			`	_ = ys[0].X`,
			`	for _, v := range ys {`,
			`		if v == nil { // I:reslice-lo-range`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	zs := xs[1:4]`,
			`	if zs[0] == nil { // I:reslice-partial-idx0`,
			`		return`,
			`	}`,
			`	_ = zs[0].X`,
			`	if zs[2] == nil { // E:reslice-partial-idx2`,
			`		return`,
			`	}`,
			`	_ = zs[2].X`,
			`	for _, v := range zs {`,
			`		if v == nil { // E:reslice-partial-range`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func ArrayConvPromotesAllElemsHard() {`,
			`	xs := make([]*T, 4)`,
			`	xs[0] = &T{}`,
			`	xs[1] = &T{}`,
			`	arr := [2]*T(xs)`,
			`	for _, v := range arr {`,
			`		if v == nil { // I:arrconv-range-hard`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func AppendPerIndexConstMasks() {`,
			`	xs := append([]*T(nil), &T{}, nil)`,
			`	if xs[0] == nil { // I:append-idx0-hard`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	if xs[1] == nil { // E:append-idx1-nil`,
			`		return`,
			`	}`,
			`	_ = xs[1].X`,
			`}`,
			``,
			`func TrustedPerSlotWrittenNilClearedByOverwrite(r0, r1 *http.Request) {`,
			`	reqs := make([]*http.Request, 2)`,
			`	reqs[0] = nil`,
			`	reqs[0] = r0`,
			`	reqs[1] = r1`,
			`	for _, v := range reqs {`,
			`		if v == nil { // I:trusted-slot-overwrite`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
			``,
			`func TrustedPerSlotIsolationAndResliceAndOverflow(r0, r1 *http.Request) {`,
			`	reqs := make([]*http.Request, 2)`,
			`	reqs[0] = nil`,
			`	reqs[1] = r1`,
			`	if reqs[0] == nil { // E:trusted-slot0-nil`,
			`		return`,
			`	}`,
			`	_ = reqs[0].URL`,
			`	if reqs[1] == nil { // I:trusted-slot1-clean`,
			`		return`,
			`	}`,
			`	_ = reqs[1].URL`,
			`	for _, v := range reqs {`,
			`		if v == nil { // E:trusted-range-still-nil`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	for _, v := range reqs[1:2] {`,
			`		if v == nil { // I:trusted-reslice-excludes-nil-slot`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	big := make([]*http.Request, 18)`,
			`	big[0] = nil`,
			`	big[0] = r0`,
			`	for _, v := range big {`,
			`		if v == nil { // E:trusted-overflow-keeps-nil`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
			``,
			`type Holder struct {`,
			`	p   *T`,
			`	req *http.Request`,
			`}`,
			`func noopCall() {}`,
			``,
			`func SoftAndOverwrittenPromotionsAndPostUse(h *Holder, r0 *http.Request, p *T, lo int, cond bool) {`,
			`	if h == nil || h.p == nil || h.req == nil {`,
			`		return`,
			`	}`,
			`	noopCall()`,
			`	xs := make([]*T, 4)`,
			`	xs[0] = h.p`,
			`	xs[1] = &T{}`,
			`	for _, v := range xs[:2] {`,
			`		if v == nil { // I:reslice-soft-promote`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	ys := make([]*T, 2)`,
			`	ys[0] = h.p`,
			`	ys[1] = &T{}`,
			`	for _, v := range ys {`,
			`		if v == nil { // I:hard-completes-soft`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	zs := make([]*http.Request, 2)`,
			`	zs[0] = r0`,
			`	zs[1] = &http.Request{}`,
			`	for _, v := range zs {`,
			`		if v == nil { // I:hard-completes-overwritten`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	ws := make([]*http.Request, 2)`,
			`	ws[0] = r0`,
			`	ws[1] = h.req`,
			`	for _, v := range ws {`,
			`		if v == nil { // I:soft-completes-overwritten`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	rs := make([]*http.Request, 2)`,
			`	rs[0] = nil`,
			`	rs[1] = r0`,
			`	for _, v := range rs[lo:] {`,
			`		if v == nil { // E:unknown-lo-overflows-written-nil`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	if p == nil { // E:post-const-init-branch`,
			`		return`,
			`	}`,
			`	app := append([]*T(nil), &T{}, nil)`,
			`	if cond {`,
			`		p = app[0]`,
			`	}`,
			`	_ = p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "reslicemasks.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for m, wantReason := range map[string]string{
			"I:reslice-prefix-hard":               "non-nil origin: all-non-nil composite literal range",
			"I:reslice-lo-idx0":                   "all-non-nil container element",
			"I:reslice-lo-range":                  "non-nil origin: all-non-nil composite literal range",
			"I:reslice-partial-idx0":              "all-non-nil container element",
			"I:arrconv-range-hard":                "non-nil origin: all-non-nil composite literal range",
			"I:append-idx0-hard":                  "all-non-nil container element",
			"I:trusted-slot-overwrite":            "trusted type *net/http.Request",
			"I:trusted-slot1-clean":               "trusted type *net/http.Request",
			"I:trusted-reslice-excludes-nil-slot": "trusted type *net/http.Request",
			"I:reslice-soft-promote":              "non-nil origin: all-non-nil composite literal range",
			"I:hard-completes-soft":               "non-nil origin: all-non-nil composite literal range",
			"I:hard-completes-overwritten":        "trusted type *net/http.Request",
			"I:soft-completes-overwritten":        "trusted type *net/http.Request",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != wantReason {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want %q", m, ln, got, targetByLine[ln], wantReason)
			}
		}
		for _, m := range []string{
			"E:reslice-partial-idx2",
			"E:reslice-partial-range",
			"E:append-idx1-nil",
			"E:trusted-slot0-nil",
			"E:trusted-range-still-nil",
			"E:trusted-overflow-keeps-nil",
			"E:unknown-lo-overflows-written-nil",
			"E:post-const-init-branch",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("4. Unescaped fresh local slice and map elements preserve hard non-nil across calls", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/freshelem\n\ngo 1.25\n")
		lines := []string{
			`package freshelem`,
			``,
			`import "log"`,
			``,
			`type T struct{ X int }`,
			`type KeyBox struct{ K string }`,
			`func sinkMap(m map[string]*T) { _ = m }`,
			`func keepElemPtr(pp **T) { _ = pp }`,
			`func keepIdxPtr(ip *int) { _ = ip }`,
			``,
			`func FreshMapElemInfeasibleAfterCall(p *T) {`,
			`	m := map[string]*T{"a": {}}`,
			`	log.Print()`,
			`	if m["a"] == nil {`,
			`		if p == nil { // I:fresh-map-infeasible`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	app := append([]*T(nil), &T{})`,
			`	log.Print()`,
			`	if app[0] == nil {`,
			`		if p == nil { // I:fresh-append-infeasible`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`}`,
			``,
			`func FreshSliceElemInfeasibleAfterCall(p *T) {`,
			`	xs := make([]*T, 2)`,
			`	xs[0] = &T{}`,
			`	log.Print()`,
			`	if xs[0] == nil {`,
			`		if p == nil { // I:fresh-slice-infeasible`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`}`,
			``,
			`func FreshSliceDynIdxInfeasibleAfterCall(p *T, i int, k string) {`,
			`	xs := make([]*T, 2)`,
			`	xs[i] = &T{}`,
			`	log.Print()`,
			`	if xs[i] == nil {`,
			`		if p == nil { // I:fresh-slice-dynidx-infeasible`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	m := make(map[string]*T)`,
			`	m[k] = &T{}`,
			`	log.Print()`,
			`	if m[k] == nil {`,
			`		if p == nil { // I:fresh-map-dynkey-infeasible`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`}`,
			``,
			`func NegativeControlsRemainEligible(param []*T, p *T, kb *KeyBox) {`,
			`	if kb == nil {`,
			`		return`,
			`	}`,
			`	mFieldKey := make(map[string]*T)`,
			`	mFieldKey[kb.K] = &T{}`,
			`	log.Print()`,
			`	if mFieldKey[kb.K] == nil {`,
			`		if p == nil { // E:field-key-not-unescaped`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	mEsc := map[string]*T{"a": {}}`,
			`	sinkMap(mEsc)`,
			`	log.Print()`,
			`	if mEsc["a"] == nil {`,
			`		if p == nil { // E:escaped-map`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	param[0] = &T{}`,
			`	log.Print()`,
			`	if param[0] == nil {`,
			`		if p == nil { // E:param-slice`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	xsAddrElem := make([]*T, 2)`,
			`	xsAddrElem[0] = &T{}`,
			`	keepElemPtr(&xsAddrElem[0])`,
			`	log.Print()`,
			`	if xsAddrElem[0] == nil {`,
			`		if p == nil { // E:addr-taken-elem`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	xsAddrIdx := make([]*T, 2)`,
			`	idx := 0`,
			`	xsAddrIdx[idx] = &T{}`,
			`	keepIdxPtr(&idx)`,
			`	log.Print()`,
			`	if xsAddrIdx[idx] == nil {`,
			`		if p == nil { // E:addr-taken-idx`,
			`			return`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "freshelem.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"I:fresh-map-infeasible",
			"I:fresh-append-infeasible",
			"I:fresh-slice-infeasible",
			"I:fresh-slice-dynidx-infeasible",
			"I:fresh-map-dynkey-infeasible",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != ineligibleInfeasibleBranch {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want %q", m, ln, got, targetByLine[ln], ineligibleInfeasibleBranch)
			}
		}
		for _, m := range []string{
			"E:field-key-not-unescaped",
			"E:escaped-map",
			"E:param-slice",
			"E:addr-taken-elem",
			"E:addr-taken-idx",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
	})
}

func TestPR11Row4SplitHeaderCopyTriggerEMaskSuite(t *testing.T) {
	t.Run("1. Row 4a vs Row 4b split for maps, header-reaching pointer/field ops, and by-value slices", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/row4split\n\ngo 1.25\n")
		lines := []string{
			`package row4split`,
			``,
			`type T struct{ X int }`,
			`type Svc struct {`,
			`	items []*T`,
			`	m     map[string]*T`,
			`	arr   [2]*T`,
			`}`,
			`func (s *Svc) load() {}`,
			`type MyMap map[string]*T`,
			`func (m MyMap) Load() {}`,
			`type MySlice []*T`,
			`func (xs MySlice) Fill() {}`,
			`func (xs MySlice) Sort() {}`,
			`func populate(m map[string]*T) {}`,
			`func fill(xs []*T) {}`,
			`func fillArrPtr(p *[2]*T) {}`,
			``,
			`func Row4bMapPopulateAndMethod() {`,
			`	m := make(map[string]*T)`,
			`	populate(m)`,
			`	for _, v := range m {`,
			`		if v == nil { // E:row4b-map-populate`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	mm := make(MyMap)`,
			`	mm.Load()`,
			`	for _, v := range mm {`,
			`		if v == nil { // E:row4b-map-method`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func Row4bPtrRecvEmptySliceAndArrayLen(s *Svc, other *T) {`,
			`	s.items = []*T{}`,
			`	s.load()`,
			`	for _, v := range s.items {`,
			`		if v == nil { // E:row4b-svc-items-load`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	// [N]*T keeps compile-time N=2 across Row 4b s.load() so writing both slots restores allElemsHardNonNil.`,
			`	s.arr = [2]*T{{}, {}}`,
			`	s.load()`,
			`	for _, v := range s.arr {`,
			`		if v == nil { // E:row4b-svc-arr-cleared`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	s.arr[0] = &T{}`,
			`	s.arr[1] = &T{}`,
			`	for _, v := range s.arr {`,
			`		if v == nil { // I:row4b-svc-arr-keeps-N`,
			`			if other == nil { // I:row4b-svc-arr-hard-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func Row4aSliceAndArrayPtrKeepSoft(other *T) {`,
			`	xs := []*T{{}}`,
			`	fill(xs)`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:row4a-fill-slice`,
			`			if other == nil { // E:row4a-fill-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	ms := MySlice{{}}`,
			`	ms.Fill()`,
			`	ms.Sort()`,
			`	for _, v := range ms {`,
			`		if v == nil { // I:row4a-slice-methods`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	ap := &[2]*T{{}, {}}`,
			`	fillArrPtr(ap)`,
			`	for _, v := range ap {`,
			`		if v == nil { // I:row4a-arrptr`,
			`			if other == nil { // E:row4a-arrptr-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func Row4bPostUseMirror(s *Svc, v *T, flag bool) {`,
			`	m := make(map[string]*T)`,
			`	if v == nil { // INV:row4b-post-map`,
			`		return`,
			`	}`,
			`	populate(m)`,
			`	if flag {`,
			`		for _, v = range m {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
			``,
			`func Row4bPostUsePtrRecvEmpty(s *Svc, v *T, flag bool) {`,
			`	s.items = []*T{}`,
			`	if v == nil { // INV:row4b-post-svc`,
			`		return`,
			`	}`,
			`	s.load()`,
			`	if flag {`,
			`		for _, v = range s.items {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
			``,
			`type ValBox struct {`,
			`	Items []*T`,
			`	M     map[string]*T`,
			`	Sub   *Svc`,
			`	Null  *T`,
			`}`,
			`func sinkValBox(b ValBox) {}`,
			``,
			`func Row4aAnd4bPostUseValStructAndArrPtr(sub *Svc, p, q, r, a *T, flag bool) {`,
			`	sub.items = append(make([]*T, 1), &T{}, nil)`,
			`	b := ValBox{`,
			`		Items: []*T{{}},`,
			`		M:     map[string]*T{"a": {}},`,
			`		Sub:   sub,`,
			`	}`,
			`	hasElem := b.Items[0] != nil`,
			`	if p == nil { // CLEAN:row4a-post-valstruct-slice`,
			`		return`,
			`	}`,
			`	sinkValBox(b)`,
			`	if flag {`,
			`		for _, p = range b.Items {`,
			`			_ = p.X`,
			`		}`,
			`	}`,
			`	_ = hasElem`,
			`	_ = p.X`,
			``,
			`	b2 := ValBox{`,
			`		Items: append(make([]*T, 1), &T{}, nil),`,
			`		M:     map[string]*T{"a": {}},`,
			`		Sub:   sub,`,
			`	}`,
			`	if q == nil { // INV:row4b-post-valstruct-map`,
			`		return`,
			`	}`,
			`	sinkValBox(b2)`,
			`	if flag {`,
			`		for _, q = range b2.M {`,
			`			_ = q.X`,
			`		}`,
			`	}`,
			`	_ = q.X`,
			``,
			`	sub.items = []*T{{}}`,
			`	b3 := ValBox{Sub: sub}`,
			`	if r == nil { // INV:row4b-post-valstruct-ptr`,
			`		return`,
			`	}`,
			`	sinkValBox(b3)`,
			`	if flag {`,
			`		for _, r = range b3.Sub.items {`,
			`			_ = r.X`,
			`		}`,
			`	}`,
			`	_ = r.X`,
			``,
			`	ap := &[2]*T{{}, {}}`,
			`	hasAp := ap[0] != nil`,
			`	if a == nil { // CLEAN:row4a-post-arrptr`,
			`		return`,
			`	}`,
			`	fillArrPtr(ap)`,
			`	if flag {`,
			`		for _, a = range ap {`,
			`			_ = a.X`,
			`		}`,
			`	}`,
			`	_ = hasAp`,
			`	_ = a.X`,
			`}`,
			``,
			`func Row4bPostUsePtrRecvConstInitAndBoolLink(s *Svc, p *T, flag bool) {`,
			`	s.items = append(make([]*T, 1), &T{}, nil)`,
			`	ok := s.items[1] != nil`,
			`	if p == nil { // INV:row4b-post-svc-constinit`,
			`		return`,
			`	}`,
			`	s.load()`,
			`	if flag {`,
			`		p = s.items[1]`,
			`	}`,
			`	_ = ok`,
			`	_ = p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "row4split.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:row4b-map-populate",
			"E:row4b-map-method",
			"E:row4b-svc-items-load",
			"E:row4b-svc-arr-cleared",
			"E:row4a-fill-not-pruned",
			"E:row4a-arrptr-not-pruned",
		} {
			ln := lineOf(m)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for m, want := range map[string]string{
			"I:row4b-svc-arr-keeps-N":     "all-non-nil",
			"I:row4b-svc-arr-hard-pruned": ineligibleInfeasibleBranch,
			"I:row4a-fill-slice":          "all-non-nil",
			"I:row4a-slice-methods":       "all-non-nil",
			"I:row4a-arrptr":              "all-non-nil",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; !strings.Contains(got, want) {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want containing %q", m, ln, got, targetByLine[ln].site.Line == ln, want)
			}
		}
		for _, m := range []string{
			"INV:row4b-post-map",
			"INV:row4b-post-svc",
			"INV:row4b-post-valstruct-map",
			"INV:row4b-post-valstruct-ptr",
			"INV:row4b-post-svc-constinit",
		} {
			ln := lineOf(m)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", m, ln, ineligByLine[ln])
				continue
			}
			if !gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=true, got %+v", m, ln, gt.postUses)
			}
		}
		for _, m := range []string{"CLEAN:row4a-post-valstruct-slice", "CLEAN:row4a-post-arrptr"} {
			ln := lineOf(m)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", m, ln, ineligByLine[ln])
				continue
			}
			if gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=false, got %+v", m, ln, gt.postUses)
			}
		}
	})

	t.Run("2. Unescaped local slice header demotes initConstIndices -> softInitConstIndices and keeps overwritten/writtenNil/constInitElems across NonTargetingOps", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/hdrslots\n\ngo 1.25\n")
		lines := []string{
			`package hdrslots`,
			``,
			`import (`,
			`	"log"`,
			`	"net/http"`,
			`)`,
			``,
			`type T struct{ X int }`,
			`type Box struct{ Items []*T }`,
			`func sinkPtr(p *[]*T) {}`,
			``,
			// Exact prompt fixture: escaped backing array via `return xs` keeps local header ->
			// log.Print() demotes slot 0 hard -> soft; writing slot 1 achieves allElemsSoftNonNil (non-pruning!).
			`func EscapedHeaderSoftCompletion(other *T) []*T {`,
			`	xs := make([]*T, 2)`,
			`	xs[0] = &T{}`,
			`	log.Print()`,
			`	xs[1] = &T{}`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:hdr-soft-complete`,
			`			if other == nil { // E:hdr-soft-not-pruned`,
			`				return nil`,
			`			}`,
			`			_ = other.X`,
			`			return nil`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	return xs`,
			`}`,
			``,
			// Escaped header preserves overwrittenConstIndices and per-slot elemsWrittenNilMask across log.Print()!
			`func EscapedHeaderKeepsWrittenNilMask(r0, r1 *http.Request) []*http.Request {`,
			`	reqs := make([]*http.Request, 2)`,
			`	reqs[0] = nil`,
			`	log.Print()`,
			`	reqs[0] = r0`,
			`	reqs[1] = r1`,
			`	for _, v := range reqs {`,
			`		if v == nil { // I:hdr-written-nil-overwritten`,
			`			return nil`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	return reqs`,
			`}`,
			``,
			// Post-guard mirror: constInitElems survives log.Print() on an unescaped local slice header
			// (using append(make([]*T, 1), &T{}, nil) so slot 1 is tracked purely via constInitElems).
			`func EscapedHeaderPostStateKeepsConstInit(p *T, flag bool) []*T {`,
			`	xs := append(make([]*T, 1), &T{}, nil)`,
			`	if p == nil { // CLEAN:hdr-post-constinit`,
			`		return xs`,
			`	}`,
			`	log.Print()`,
			`	if flag {`,
			`		p = xs[1]`,
			`	}`,
			`	_ = p.X`,
			`	return xs`,
			`}`,
			``,
			// Contrast: non-header pointer field b.Items loses knownConstLen (so range b.Items stays Eligible)
			// while RETAINING proven constant slots across log.Print(), whereas Row-3 &xs clears both!
			`func NonHeaderClearsSlots(b *Box, p, q *T, flag bool) {`,
			`	b.Items = make([]*T, 2)`,
			`	b.Items[0] = &T{}`,
			`	log.Print()`,
			`	b.Items[1] = &T{}`,
			`	for _, v := range b.Items {`,
			`		if v == nil { // E:nonhdr-field-cleared`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	xs := make([]*T, 2)`,
			`	xs[0] = &T{}`,
			`	sinkPtr(&xs)`,
			`	log.Print()`,
			`	xs[1] = &T{}`,
			`	for _, v := range xs {`,
			`		if v == nil { // E:nonhdr-addrtaken-cleared`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	b.Items = append(make([]*T, 1), &T{}, nil)`,
			`	if p == nil { // CLEAN:nonhdr-post-retained`,
			`		return`,
			`	}`,
			`	log.Print()`,
			`	if flag {`,
			`		p = b.Items[1]`,
			`	}`,
			`	_ = p.X`,
			`	xs2 := append(make([]*T, 1), &T{}, nil)`,
			`	if q == nil { // INV:addrtaken-post-cleared`,
			`		return`,
			`	}`,
			`	sinkPtr(&xs2)`,
			`	if flag {`,
			`		q = xs2[1]`,
			`	}`,
			`	_ = q.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "hdrslots.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:hdr-soft-not-pruned",
			"E:nonhdr-field-cleared",
			"E:nonhdr-addrtaken-cleared",
		} {
			ln := lineOf(m)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for m, want := range map[string]string{
			"I:hdr-soft-complete":           "all-non-nil",
			"I:hdr-written-nil-overwritten": "trusted type *net/http.Request",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; !strings.Contains(got, want) {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want containing %q", m, ln, got, targetByLine[ln].site.Line == ln, want)
			}
		}
		for _, m := range []string{"CLEAN:hdr-post-constinit", "CLEAN:nonhdr-post-retained"} {
			if gt, ok := targetByLine[lineOf(m)]; !ok {
				t.Errorf("%s missing from targets (inelig=%q)", m, ineligByLine[lineOf(m)])
			} else if gt.allPostUsesInvalidated() {
				t.Errorf("%s expected invalidated=false, got %+v", m, gt.postUses)
			}
		}
		if gt, ok := targetByLine[lineOf("INV:addrtaken-post-cleared")]; !ok {
			t.Errorf("INV:addrtaken-post-cleared missing from targets (inelig=%q)", ineligByLine[lineOf("INV:addrtaken-post-cleared")])
		} else if !gt.allPostUsesInvalidated() {
			t.Errorf("INV:addrtaken-post-cleared expected invalidated=true, got %+v", gt.postUses)
		}
	})

	t.Run("3. copy Trigger (b) clears elemsZeroNilEvidence ONLY on exactDst, never partial copy(reqs[:1], src)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/exactcopy\n\ngo 1.25\n")
		lines := []string{
			`package exactcopy`,
			``,
			`import "net/http"`,
			``,
			`func PartialVsFullCopy(src []*http.Request) {`,
			`	reqs := make([]*http.Request, 4)`,
			`	copy(reqs[:1], src)`,
			`	for _, v := range reqs {`,
			`		if v == nil { // E:partial-inline-copy`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	reqsVar := make([]*http.Request, 4)`,
			`	sub := reqsVar[:1]`,
			`	copy(sub, src)`,
			`	for _, v := range reqsVar {`,
			`		if v == nil { // E:partial-subslice-var-copy`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	for _, v := range sub {`,
			`		if v == nil { // I:exact-subslice-copy`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	reqsLoop := make([]*http.Request, 4)`,
			`	for range reqsLoop {`,
			`		copy(reqsLoop[:1], src)`,
			`	}`,
			`	for _, v := range reqsLoop {`,
			`		if v == nil { // E:partial-loop-copy`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	full := make([]*http.Request, 4)`,
			`	copy(full, src)`,
			`	for _, v := range full {`,
			`		if v == nil { // I:full-copy-control`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "exactcopy.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:partial-inline-copy",
			"E:partial-subslice-var-copy",
			"E:partial-loop-copy",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for _, m := range []string{"I:exact-subslice-copy", "I:full-copy-control"} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want trusted type *net/http.Request", m, ln, got, targetByLine[ln])
			}
		}
	})

	t.Run("4. Trigger (e) non-literal-nil element writes in stored/go closures clear elemsZeroNilEvidence and downgrade pre-existing nil slots without strong-updating const masks", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/triggere\n\ngo 1.25\n")
		lines := []string{
			`package triggere`,
			``,
			`import "net/http"`,
			``,
			`type T struct{ X int }`,
			`type Group struct{}`,
			`func (g *Group) Go(f func() error) {}`,
			`func (g *Group) Wait() error { return nil }`,
			`func build() *http.Request { return nil }`,
			``,
			// Exact errgroup trusted-type fan-out fixture -> Ineligible (trusted type).
			`func ErrgroupFanoutTrusted(n int) {`,
			`	var g Group`,
			`	reqs := make([]*http.Request, n)`,
			`	for i := range reqs {`,
			`		g.Go(func() error {`,
			`			reqs[i] = build()`,
			`			return nil`,
			`		})`,
			`	}`,
			`	_ = g.Wait()`,
			`	for _, v := range reqs {`,
			`		if v == nil { // I:errgroup-fanout-trusted`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
			``,
			// Literal-nil closure write contrast -> Eligible.
			`func ErrgroupFanoutLiteralNil(n int) {`,
			`	var g Group`,
			`	reqs := make([]*http.Request, n)`,
			`	for i := range reqs {`,
			`		g.Go(func() error {`,
			`			reqs[i] = nil`,
			`			return nil`,
			`		})`,
			`	}`,
			`	_ = g.Wait()`,
			`	for _, v := range reqs {`,
			`		if v == nil { // E:errgroup-fanout-nil`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
			``,
			// Nil-evidence RHS closure write contrast -> Eligible.
			`func ErrgroupFanoutNilEvidenceRHS(n int) {`,
			`	var g Group`,
			`	var nilReq *http.Request`,
			`	reqs := make([]*http.Request, n)`,
			`	for i := range reqs {`,
			`		g.Go(func() error {`,
			`			reqs[i] = nilReq`,
			`			return nil`,
			`		})`,
			`	}`,
			`	_ = g.Wait()`,
			`	for _, v := range reqs {`,
			`		if v == nil { // E:errgroup-fanout-nilev-rhs`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
			``,
			// Direct stored/go closure downgrades pre-existing literal-nil slots (non-loop),
			// while a closure with BOTH build() and nil keeps nil-evidence, and untrusted *T stays weak-update-only!
			`func ClosurePreExistingNilAndWeakUpdate(idx int) {`,
			`	var g Group`,
			`	reqs := make([]*http.Request, 2)`,
			`	reqs[0] = nil`,
			`	g.Go(func() error {`,
			`		reqs[idx] = build()`,
			`		return nil`,
			`	})`,
			`	_ = g.Wait()`,
			`	for _, v := range reqs {`,
			`		if v == nil { // I:closure-downgrades-preexisting-nil`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	reqsMix := make([]*http.Request, 2)`,
			`	g.Go(func() error {`,
			`		reqsMix[0] = build()`,
			`		reqsMix[1] = nil`,
			`		return nil`,
			`	})`,
			`	_ = g.Wait()`,
			`	for _, v := range reqsMix {`,
			`		if v == nil { // E:closure-mixed-nil-wins`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	xs := make([]*T, 1)`,
			`	g.Go(func() error {`,
			`		xs[0] = &T{}`,
			`		return nil`,
			`	})`,
			`	_ = g.Wait()`,
			`	if xs[0] == nil { // E:closure-weak-update-untrusted`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	reqsClear := make([]*http.Request, 2)`,
			`	g.Go(func() error {`,
			`		clear(reqsClear)`,
			`		reqsClear[0] = build()`,
			`		return nil`,
			`	})`,
			`	_ = g.Wait()`,
			`	for _, v := range reqsClear {`,
			`		if v == nil { // E:closure-clear-wins`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
			``,
			`func GoStmtLoopFanoutAndNilContrast(n int) {`,
			`	reqs := make([]*http.Request, n)`,
			`	for i := range reqs {`,
			`		go func() {`,
			`			reqs[i] = build()`,
			`		}()`,
			`	}`,
			`	for _, v := range reqs {`,
			`		if v == nil { // I:gostmt-fanout-trusted`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	reqsNil := make([]*http.Request, n)`,
			`	for i := range reqsNil {`,
			`		go func() {`,
			`			reqsNil[i] = nil`,
			`		}()`,
			`	}`,
			`	for _, v := range reqsNil {`,
			`		if v == nil { // E:gostmt-fanout-nil`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "triggere.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:errgroup-fanout-nil",
			"E:errgroup-fanout-nilev-rhs",
			"E:closure-mixed-nil-wins",
			"E:closure-weak-update-untrusted",
			"E:closure-clear-wins",
			"E:gostmt-fanout-nil",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for _, m := range []string{
			"I:errgroup-fanout-trusted",
			"I:closure-downgrades-preexisting-nil",
			"I:gostmt-fanout-trusted",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want trusted type *net/http.Request", m, ln, got, targetByLine[ln])
			}
		}
	})

	t.Run("5. 64-bit initConstIndices/softInitConstIndices/constInitElems reads up to maxZeroIndexedElems (index 17 vs 18)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/mask64\n\ngo 1.25\n")
		lines := []string{
			`package mask64`,
			``,
			`type T struct{ X int }`,
			``,
			`func Index17HardVsIndex18Nil(other *T) {`,
			`	xs := append(make([]*T, 17), &T{}, nil)`,
			`	if xs[17] == nil { // I:idx17-hard-init`,
			`		if other == nil { // I:idx17-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[17].X`,
			`	if xs[18] == nil { // E:idx18-nil`,
			`		return`,
			`	}`,
			`	_ = xs[18].X`,
			`}`,
			``,
			`// Post-guard mirror: p = xs[17] stays valid (invalidated=false), q = xs[18] invalidates (invalidated=true).`,
			`func PostGuardIndex17Vs18(p, q *T, flag bool) {`,
			`	xs := append(make([]*T, 17), &T{}, nil)`,
			`	if p == nil { // CLEAN:post-idx17`,
			`		return`,
			`	}`,
			`	if flag {`,
			`		p = xs[17]`,
			`	}`,
			`	_ = p.X`,
			`	if q == nil { // INV:post-idx18`,
			`		return`,
			`	}`,
			`	if flag {`,
			`		q = xs[18]`,
			`	}`,
			`	_ = q.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "mask64.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if got := ineligByLine[lineOf("I:idx17-hard-init")]; !strings.Contains(got, "all-non-nil") {
			t.Errorf("I:idx17-hard-init Ineligible=%q, want containing all-non-nil", got)
		}
		if got := ineligByLine[lineOf("I:idx17-pruned")]; got != ineligibleInfeasibleBranch {
			t.Errorf("I:idx17-pruned Ineligible=%q, want %q", got, ineligibleInfeasibleBranch)
		}
		if _, ok := targetByLine[lineOf("E:idx18-nil")]; !ok {
			t.Errorf("E:idx18-nil expected Eligible, got Ineligible=%q", ineligByLine[lineOf("E:idx18-nil")])
		}
		if gt, ok := targetByLine[lineOf("CLEAN:post-idx17")]; !ok {
			t.Errorf("CLEAN:post-idx17 missing from targets (inelig=%q)", ineligByLine[lineOf("CLEAN:post-idx17")])
		} else if gt.allPostUsesInvalidated() {
			t.Errorf("CLEAN:post-idx17 expected invalidated=false, got %+v", gt.postUses)
		}
		if gt, ok := targetByLine[lineOf("INV:post-idx18")]; !ok {
			t.Errorf("INV:post-idx18 missing from targets (inelig=%q)", ineligByLine[lineOf("INV:post-idx18")])
		} else if !gt.allPostUsesInvalidated() {
			t.Errorf("INV:post-idx18 expected invalidated=true, got %+v", gt.postUses)
		}
	})
}

func TestContainerClosureSoftInitAndTriggerFixes(t *testing.T) {
	t.Run("1. [R-COPY] Closure capture read-only vs mutated/escaped non-IIFE container inheritance (forward + post-guard)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/closcont\n\ngo 1.25\n")
		lines := []string{
			`package closcont`,
			``,
			`import "net/http"`,
			``,
			`type T struct{ X int }`,
			`func sink(xs []*T) {}`,
			``,
			`func ReadOnlyNonIIFEInheritsAllState(other *T) {`,
			`	xs := []*T{{}}`,
			`	go func() {`,
			`		for _, v := range xs {`,
			`			if v == nil { // I:ro-slice-all-nonnil`,
			`				if other == nil { // I:ro-slice-pruned`,
			`					return`,
			`				}`,
			`				_ = other.X`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}()`,
			``,
			`	partial := []*T{&T{}, nil}`,
			`	go func() {`,
			`		if partial[0] == nil { // I:ro-partial-slot0`,
			`			return`,
			`		}`,
			`		_ = partial[0].X`,
			`		if partial[1] == nil { // E:ro-partial-slot1`,
			`			return`,
			`		}`,
			`		_ = partial[1].X`,
			`	}()`,
			``,
			`	reqs := make([]*http.Request, 2)`,
			`	go func() {`,
			`		for _, v := range reqs {`,
			`			if v == nil { // E:ro-zero-init-trusted`,
			`				return`,
			`			}`,
			`			_ = v.URL`,
			`		}`,
			`	}()`,
			``,
			`	m := map[string]*T{"a": &T{}}`,
			`	go func() {`,
			`		for _, v := range m {`,
			`			if v == nil { // I:ro-map-all-nonnil`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}()`,
			`}`,
			``,
			`func MutatedOrEscapedNonIIFEStripsState(r0 *http.Request) []*T {`,
			`	mut := []*T{{}}`,
			`	go func() {`,
			`		for _, v := range mut {`,
			`			if v == nil { // E:mutated-elem-stripped`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}()`,
			`	mut[0] = &T{}`,
			``,
			`	escSink := []*T{{}}`,
			`	go func() {`,
			`		for _, v := range escSink {`,
			`			if v == nil { // E:escaped-sink-stripped`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}()`,
			`	sink(escSink)`,
			``,
			`	escRet := []*T{{}}`,
			`	go func() {`,
			`		for _, v := range escRet {`,
			`			if v == nil { // E:escaped-return-stripped`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}()`,
			``,
			`	derivedMut := []*T{{}}`,
			`	sub := derivedMut[:1]`,
			`	sub[0] = &T{}`,
			`	go func() {`,
			`		for _, v := range derivedMut {`,
			`			if v == nil { // E:derived-mutated-stripped`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}()`,
			``,
			`	postNil := []*http.Request{r0}`,
			`	go func() {`,
			`		for _, v := range postNil {`,
			`			if v == nil { // E:post-creation-nil-elem`,
			`				return`,
			`			}`,
			`			_ = v.URL`,
			`		}`,
			`	}()`,
			`	postNil[0] = nil`,
			`	return escRet`,
			`}`,
			``,
			`func PostGuardClosureContainerParity(p, q, r *T, flag bool) {`,
			`	ro := []*T{{}}`,
			`	if p == nil { // CLEAN:post-ro-all-nonnil`,
			`		return`,
			`	}`,
			`	go func() {`,
			`		local := p`,
			`		for _, v := range ro {`,
			`			if flag {`,
			`				local = v`,
			`			}`,
			`			_ = local.X`,
			`		}`,
			`	}()`,
			``,
			`	roPartial := []*T{&T{}, nil}`,
			`	if r == nil { // CLEAN:post-ro-const-init`,
			`		return`,
			`	}`,
			`	go func() {`,
			`		local := r`,
			`		if flag {`,
			`			local = roPartial[0]`,
			`		}`,
			`		_ = local.X`,
			`	}()`,
			``,
			`	esc := []*T{{}}`,
			`	if q == nil { // INV:post-escaped-stripped`,
			`		return`,
			`	}`,
			`	go func() {`,
			`		local := q`,
			`		for _, v := range esc {`,
			`			if flag {`,
			`				local = v`,
			`			}`,
			`			_ = local.X`,
			`		}`,
			`	}()`,
			`	sink(esc)`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "closcont.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:ro-partial-slot1",
			"E:ro-zero-init-trusted",
			"E:mutated-elem-stripped",
			"E:escaped-sink-stripped",
			"E:escaped-return-stripped",
			"E:derived-mutated-stripped",
			"E:post-creation-nil-elem",
		} {
			ln := lineOf(m)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for m, want := range map[string]string{
			"I:ro-slice-all-nonnil": "all-non-nil",
			"I:ro-slice-pruned":     ineligibleInfeasibleBranch,
			"I:ro-partial-slot0":    "all-non-nil",
			"I:ro-map-all-nonnil":   "all-non-nil",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; !strings.Contains(got, want) {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want containing %q", m, ln, got, targetByLine[ln].site.Line == ln, want)
			}
		}
		for _, m := range []string{"CLEAN:post-ro-all-nonnil", "CLEAN:post-ro-const-init"} {
			ln := lineOf(m)
			if gt, ok := targetByLine[ln]; !ok {
				t.Errorf("%s missing from targets (inelig=%q)", m, ineligByLine[ln])
			} else if gt.allPostUsesInvalidated() {
				t.Errorf("%s expected invalidated=false, got %+v", m, gt.postUses)
			}
		}
		if gt, ok := targetByLine[lineOf("INV:post-escaped-stripped")]; !ok {
			t.Errorf("INV:post-escaped-stripped missing from targets (inelig=%q)", ineligByLine[lineOf("INV:post-escaped-stripped")])
		} else if !gt.allPostUsesInvalidated() {
			t.Errorf("INV:post-escaped-stripped expected invalidated=true, got %+v", gt.postUses)
		}
	})

	t.Run("2. [R-COPY] Row 4a and NonTargetingOps softInit = softInit|init retention (forward + post-guard)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/softinit\n\ngo 1.25\n")
		lines := []string{
			`package softinit`,
			``,
			`import "log"`,
			``,
			`type T struct{ X int }`,
			`type Box struct{ Items []*T; Arr [2]*T }`,
			`func (b *Box) Load() {}`,
			`func fill(xs []*T) {}`,
			`func fillPtr(p *[]*T) {}`,
			``,
			`func Row4aSoftInitRetention(b *Box, other *T) {`,
			`	xs := make([]*T, 2)`,
			`	xs[0] = &T{}`,
			`	fill(xs)`,
			`	xs[1] = &T{}`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:row4a-soft-complete`,
			`			if other == nil { // E:row4a-soft-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// Contrast Row 3/4b (&xs): loses knownConstLen and softInit -> Eligible.`,
			`	xsPtr := make([]*T, 2)`,
			`	xsPtr[0] = &T{}`,
			`	fillPtr(&xsPtr)`,
			`	xsPtr[1] = &T{}`,
			`	for _, v := range xsPtr {`,
			`		if v == nil { // E:row4b-ptr-clears-softinit`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// Contrast non-header pointer field b.Items: Row 4a loses knownConstLen (so range cannot promote), while b.Items[0] stays softInit.`,
			`	b.Items = make([]*T, 2)`,
			`	b.Items[0] = &T{}`,
			`	fill(b.Items)`,
			`	b.Items[1] = &T{}`,
			`	for _, v := range b.Items {`,
			`		if v == nil { // E:row4a-nonheader-clears-softinit`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func PointerReachedArrayNonTargetingRetainsSoftInit(b *Box, p *[2]*T, other *T) {`,
			`	b.Arr[0] = &T{}`,
			`	log.Print()`,
			`	b.Arr[1] = &T{}`,
			`	for _, v := range b.Arr {`,
			`		if v == nil { // I:arr-field-nontargeting-soft`,
			`			if other == nil { // E:arr-field-nontargeting-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	p[0] = &T{}`,
			`	log.Print()`,
			`	p[1] = &T{}`,
			`	for _, v := range p {`,
			`		if v == nil { // I:arrptr-nontargeting-soft`,
			`			if other == nil { // E:arrptr-nontargeting-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// Contrast Row 4b b.Load() on [2]*T: clears softInit while keeping N=2 -> Eligible.`,
			`	b.Arr[0] = &T{}`,
			`	b.Load()`,
			`	b.Arr[1] = &T{}`,
			`	for _, v := range b.Arr {`,
			`		if v == nil { // E:arr-field-row4b-clears-softinit`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func PostGuardRow4aAndArrayNonTargeting(b *Box, p, q, r *T, flag bool) {`,
			`	xs := make([]*T, 2)`,
			`	xs[0] = &T{}`,
			`	if p == nil { // CLEAN:post-row4a-softinit`,
			`		return`,
			`	}`,
			`	fill(xs)`,
			`	xs[1] = &T{}`,
			`	for _, v := range xs {`,
			`		if flag {`,
			`			p = v`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			``,
			`	xsPtr := make([]*T, 2)`,
			`	xsPtr[0] = &T{}`,
			`	if q == nil { // INV:post-row4b-ptr-clears`,
			`		return`,
			`	}`,
			`	fillPtr(&xsPtr)`,
			`	if flag {`,
			`		q = xsPtr[0]`,
			`	}`,
			`	_ = q.X`,
			``,
			`	b.Arr[0] = &T{}`,
			`	if r == nil { // CLEAN:post-arr-nontargeting`,
			`		return`,
			`	}`,
			`	log.Print()`,
			`	if flag {`,
			`		r = b.Arr[0]`,
			`	}`,
			`	_ = r.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "softinit.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:row4a-soft-not-pruned",
			"E:row4b-ptr-clears-softinit",
			"E:row4a-nonheader-clears-softinit",
			"E:arr-field-nontargeting-not-pruned",
			"E:arrptr-nontargeting-not-pruned",
			"E:arr-field-row4b-clears-softinit",
		} {
			ln := lineOf(m)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for _, m := range []string{
			"I:row4a-soft-complete",
			"I:arr-field-nontargeting-soft",
			"I:arrptr-nontargeting-soft",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; !strings.Contains(got, "all-non-nil") {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want containing all-non-nil", m, ln, got, targetByLine[ln].site.Line == ln)
			}
		}
		for _, m := range []string{"CLEAN:post-row4a-softinit", "CLEAN:post-arr-nontargeting"} {
			ln := lineOf(m)
			if gt, ok := targetByLine[ln]; !ok {
				t.Errorf("%s missing from targets (inelig=%q)", m, ineligByLine[ln])
			} else if gt.allPostUsesInvalidated() {
				t.Errorf("%s expected invalidated=false, got %+v", m, gt.postUses)
			}
		}
		if gt, ok := targetByLine[lineOf("INV:post-row4b-ptr-clears")]; !ok {
			t.Errorf("INV:post-row4b-ptr-clears missing from targets (inelig=%q)", ineligByLine[lineOf("INV:post-row4b-ptr-clears")])
		} else if !gt.allPostUsesInvalidated() {
			t.Errorf("INV:post-row4b-ptr-clears expected invalidated=true, got %+v", gt.postUses)
		}
	})

	t.Run("3. [R-COPY]/[R-DOWNGRADE] Trigger (e) constant-index closure write scoping vs non-constant and loop", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/triggereconst\n\ngo 1.25\n")
		lines := []string{
			`package triggereconst`,
			``,
			`import "net/http"`,
			``,
			`func build() *http.Request { return nil }`,
			``,
			`func ConstIndexClosurePreservesSibling(i int, r0, r1 *http.Request, other []int) {`,
			`	reqs := make([]*http.Request, 2)`,
			`	go func() { reqs[0] = build() }()`,
			`	if reqs[0] == nil { // I:const-slot0-downgraded`,
			`		return`,
			`	}`,
			`	_ = reqs[0].URL`,
			`	if reqs[1] == nil { // E:const-slot1-preserved`,
			`		return`,
			`	}`,
			`	_ = reqs[1].URL`,
			`	for _, v := range reqs {`,
			`		if v == nil { // E:const-range-preserved`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			``,
			`	// Contrast: non-constant index write downgrades container-wide.`,
			`	reqsDyn := make([]*http.Request, 2)`,
			`	go func() { reqsDyn[i] = build() }()`,
			`	if reqsDyn[1] == nil { // I:nonconst-slot1-downgraded`,
			`		return`,
			`	}`,
			`	_ = reqsDyn[1].URL`,
			``,
			`	// Loop with constant-index closure write MUST NOT fire Trigger (a).`,
			`	reqsLoopConst := make([]*http.Request, 2)`,
			`	for range other {`,
			`		go func() { reqsLoopConst[0] = build() }()`,
			`	}`,
			`	if reqsLoopConst[1] == nil { // E:loop-const-closure-preserved`,
			`		return`,
			`	}`,
			`	_ = reqsLoopConst[1].URL`,
			`	for _, v := range reqsLoopConst {`,
			`		if v == nil { // E:loop-const-closure-range-preserved`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			``,
			`	// Contrast: loop with induction-var param closure write fires Trigger (a).`,
			`	reqsLoopParam := make([]*http.Request, 2)`,
			`	for idx := range reqsLoopParam {`,
			`		go func(k int) { reqsLoopParam[k] = build() }(idx)`,
			`	}`,
			`	for _, v := range reqsLoopParam {`,
			`		if v == nil { // I:loop-param-closure-downgraded`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			``,
			`	// Constant-index literal-nil closure write affects ONLY slot 0 (sibling slot 1 stays clean).`,
			`	cleanReqs := []*http.Request{r0, r1}`,
			`	go func() { cleanReqs[0] = nil }()`,
			`	if cleanReqs[0] == nil { // E:const-nil-slot0`,
			`		return`,
			`	}`,
			`	_ = cleanReqs[0].URL`,
			`	if cleanReqs[1] == nil { // I:const-nil-slot1-clean`,
			`		return`,
			`	}`,
			`	_ = cleanReqs[1].URL`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "triggereconst.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:const-slot1-preserved",
			"E:const-range-preserved",
			"E:loop-const-closure-preserved",
			"E:loop-const-closure-range-preserved",
			"E:const-nil-slot0",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for _, m := range []string{
			"I:const-slot0-downgraded",
			"I:nonconst-slot1-downgraded",
			"I:loop-param-closure-downgraded",
			"I:const-nil-slot1-clean",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want trusted type *net/http.Request", m, ln, got, targetByLine[ln])
			}
		}
	})

	t.Run("4. [R-DOWNGRADE] Triggers (a), (b), and (c) pre-trigger downgradeLocalNil + loop/src re-union", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/downgradeabc\n\ngo 1.25\n")
		lines := []string{
			`package downgradeabc`,
			``,
			`import "net/http"`,
			``,
			`type Holder struct{ Reqs []*http.Request }`,
			`func (h *Holder) Load() {}`,
			`func fill(xs []*http.Request) {}`,
			`func build() *http.Request { return nil }`,
			``,
			`func TriggersABCDowngradePreExistingNil(h *Holder, nonNilSrc []*http.Request) {`,
			`	// Trigger (c) Row 4a: fill(reqs) downgrades pre-existing reqs[0] = nil.`,
			`	reqsA := make([]*http.Request, 2)`,
			`	reqsA[0] = nil`,
			`	fill(reqsA)`,
			`	for _, v := range reqsA {`,
			`		if v == nil { // I:trigger-c-fill-range`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	if reqsA[0] == nil { // I:trigger-c-fill-slot0`,
			`		return`,
			`	}`,
			`	_ = reqsA[0].URL`,
			``,
			`	// Trigger (c) Row 4b: h.Load() downgrades pre-existing h.Reqs nil literal.`,
			`	h.Reqs = []*http.Request{nil}`,
			`	h.Load()`,
			`	for _, v := range h.Reqs {`,
			`		if v == nil { // I:trigger-c-row4b-range`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			``,
			`	// Trigger (b): exact copy(reqs, nonNilSrc) downgrades pre-existing nil.`,
			`	reqsB := make([]*http.Request, 2)`,
			`	reqsB[0] = nil`,
			`	copy(reqsB, nonNilSrc)`,
			`	for _, v := range reqsB {`,
			`		if v == nil { // I:trigger-b-copy-clean-range`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	if reqsB[0] == nil { // I:trigger-b-copy-clean-slot0`,
			`		return`,
			`	}`,
			`	_ = reqsB[0].URL`,
			``,
			`	// Trigger (b) contrast: copy(reqs, nilSrc) re-unions nilSrc nil-evidence -> Eligible.`,
			`	nilSrc := []*http.Request{nil}`,
			`	reqsBNil := make([]*http.Request, 2)`,
			`	reqsBNil[0] = nil`,
			`	copy(reqsBNil, nilSrc)`,
			`	for _, v := range reqsBNil {`,
			`		if v == nil { // E:trigger-b-copy-nilsrc`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			``,
			`	// Trigger (a): population loop downgrades pre-existing reqs[0] = nil.`,
			`	reqsLoop := make([]*http.Request, 2)`,
			`	reqsLoop[0] = nil`,
			`	for i := range reqsLoop {`,
			`		reqsLoop[i] = build()`,
			`	}`,
			`	for _, v := range reqsLoop {`,
			`		if v == nil { // I:trigger-a-loop-range`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`	if reqsLoop[0] == nil { // I:trigger-a-loop-slot0`,
			`		return`,
			`	}`,
			`	_ = reqsLoop[0].URL`,
			``,
			`	// Trigger (a) on literal-nil composite lit (elemsZeroNilEvidence == false, elemsWrittenNilMask != 0).`,
			`	reqsLit := []*http.Request{nil, nil}`,
			`	for i := range reqsLit {`,
			`		reqsLit[i] = build()`,
			`	}`,
			`	for _, v := range reqsLit {`,
			`		if v == nil { // I:trigger-a-lit-nil-loop`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			``,
			`	// Trigger (a) contrast: loop writing nil-evidence local re-unions loopBodyWritten -> Eligible.`,
			`	var nilReq *http.Request`,
			`	reqsLoopNilEv := make([]*http.Request, 2)`,
			`	reqsLoopNilEv[0] = nil`,
			`	for i := range reqsLoopNilEv {`,
			`		reqsLoopNilEv[i] = nilReq`,
			`	}`,
			`	for _, v := range reqsLoopNilEv {`,
			`		if v == nil { // E:trigger-a-loop-nilev-reunion`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			``,
			`	// Trigger (a) contrast: loop writing literal nil disqualifies trigger -> Eligible.`,
			`	reqsLoopLitNil := make([]*http.Request, 2)`,
			`	reqsLoopLitNil[0] = nil`,
			`	for i := range reqsLoopLitNil {`,
			`		reqsLoopLitNil[i] = nil`,
			`	}`,
			`	for _, v := range reqsLoopLitNil {`,
			`		if v == nil { // E:trigger-a-loop-litnil`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "downgradeabc.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{
			"E:trigger-b-copy-nilsrc",
			"E:trigger-a-loop-nilev-reunion",
			"E:trigger-a-loop-litnil",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for _, m := range []string{
			"I:trigger-c-fill-range",
			"I:trigger-c-fill-slot0",
			"I:trigger-c-row4b-range",
			"I:trigger-b-copy-clean-range",
			"I:trigger-b-copy-clean-slot0",
			"I:trigger-a-loop-range",
			"I:trigger-a-loop-slot0",
			"I:trigger-a-lit-nil-loop",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want trusted type *net/http.Request", m, ln, got, targetByLine[ln])
			}
		}
	})

	t.Run("5. [R-COPY] Direct non-constant write resets ov = 0 regardless of rhs", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/nonconstov\n\ngo 1.25\n")
		lines := []string{
			`package nonconstov`,
			``,
			`import "net/http"`,
			``,
			`func NonConstWriteResetsOverwrittenMask(a, b, c *http.Request, j int) {`,
			`	reqs := make([]*http.Request, 2)`,
			`	reqs[0] = a`,
			`	reqs[j] = b`,
			`	reqs[1] = c`,
			`	for _, v := range reqs {`,
			`		if v == nil { // E:nonconst-unknown-resets-ov`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			``,
			`	// Even guaranteed non-nil RHS (&http.Request{}) resets ov = 0 on non-const index.`,
			`	reqsHard := make([]*http.Request, 2)`,
			`	reqsHard[0] = a`,
			`	reqsHard[j] = &http.Request{}`,
			`	reqsHard[1] = c`,
			`	for _, v := range reqsHard {`,
			`		if v == nil { // E:nonconst-hard-resets-ov`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			``,
			`	// Control: without intervening non-const write, Trigger (d) clears elemsZeroNilEvidence.`,
			`	reqsCtrl := make([]*http.Request, 2)`,
			`	reqsCtrl[0] = a`,
			`	reqsCtrl[1] = c`,
			`	for _, v := range reqsCtrl {`,
			`		if v == nil { // I:const-control-fires-trigger-d`,
			`			return`,
			`		}`,
			`		_ = v.URL`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "nonconstov.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{"E:nonconst-unknown-resets-ov", "E:nonconst-hard-resets-ov"} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		if got := ineligByLine[lineOf("I:const-control-fires-trigger-d")]; got != "trusted type *net/http.Request" {
			t.Errorf("I:const-control-fires-trigger-d Ineligible=%q, want trusted type *net/http.Request", got)
		}
	})

	t.Run("6. Shared [R-COPY] transfer helpers table-driven unit checks", func(t *testing.T) {
		elemPtr := types.NewPointer(types.Typ[types.Int])
		sliceTyp := types.NewSlice(elemPtr)
		arrTyp := types.NewArray(elemPtr, 2)
		mapTyp := types.NewMap(types.Typ[types.String], elemPtr)
		localSliceVar := types.NewVar(token.NoPos, nil, "xs", sliceTyp)
		localArrVar := types.NewVar(token.NoPos, nil, "arr", arrTyp)
		localMapVar := types.NewVar(token.NoPos, nil, "m", mapTyp)
		boxStruct := types.NewStruct([]*types.Var{
			types.NewField(token.NoPos, nil, "Items", sliceTyp, false),
			types.NewField(token.NoPos, nil, "Arr", arrTyp, false),
		}, nil)
		boxPtrVar := types.NewVar(token.NoPos, nil, "b", types.NewPointer(boxStruct))

		localSliceGP := bareVarPath(localSliceVar)
		localArrGP := bareVarPath(localArrVar)
		localMapGP := bareVarPath(localMapVar)
		ptrSliceGP := guardPath{
			root:     boxPtrVar,
			segs:     []pathSeg{{kind: segField, field: boxStruct.Field(0)}},
			segTypes: []types.Type{sliceTyp},
			typ:      sliceTyp,
			depth:    1,
		}
		ptrArrGP := guardPath{
			root:     boxPtrVar,
			segs:     []pathSeg{{kind: segField, field: boxStruct.Field(1)}},
			segTypes: []types.Type{arrTyp},
			typ:      arrTyp,
			depth:    1,
		}

		scope := &funcScopeInfo{
			addrTaken:      map[*types.Var]bool{},
			addrTakenExact: map[*types.Var]bool{},
		}

		cases := []struct {
			name         string
			gp           guardPath
			op           string // "row4a", "row4b", "nontargeting"
			in           ptrFacts
			wantHard     bool
			wantSoft     bool
			wantInit     uint64
			wantSoftInit uint64
			wantOv       uint64
			wantLen      int
			wantZeroEv   bool
			wantMaskNil  uint16
			wantOverNil  bool
		}{
			{
				name: "Row 4a unescaped local slice retains knownLen and folds init->softInit + downgradeLocalNil",
				gp:   localSliceGP,
				op:   "row4a",
				in: ptrFacts{
					allElemsHardNonNil:      true,
					knownLenPlusOne:         3,
					initConstIndices:        0b01,
					softInitConstIndices:    0b10,
					overwrittenConstIndices: 0b01,
					elemsZeroNilEvidence:    true,
					elemsWrittenNilMask:     0b01,
					elemsOverflowWrittenNil: true,
					hasZeroedSpareCap:       true,
				},
				wantHard: false, wantSoft: true, wantInit: 0, wantSoftInit: 0b11, wantOv: 0,
				wantLen: 3, wantZeroEv: false, wantMaskNil: 0, wantOverNil: false,
			},
			{
				name: "Row 4a pointer-reached slice drops knownLen while retaining softInit|init + downgradeLocalNil",
				gp:   ptrSliceGP,
				op:   "row4a",
				in: ptrFacts{
					allElemsHardNonNil:   true,
					knownLenPlusOne:      3,
					initConstIndices:     0b01,
					softInitConstIndices: 0b10,
					elemsZeroNilEvidence: true,
					elemsWrittenNilMask:  0b01,
				},
				wantHard: false, wantSoft: true, wantInit: 0, wantSoftInit: 0b11, wantOv: 0,
				wantLen: 0, wantZeroEv: false, wantMaskNil: 0, wantOverNil: false,
			},
			{
				name: "NonTargetingOps pointer-reached slice drops knownLen and folds written-nil mask while retaining softInit|init",
				gp:   ptrSliceGP,
				op:   "nontargeting",
				in: ptrFacts{
					allElemsHardNonNil:      true,
					knownLenPlusOne:         3,
					initConstIndices:        0b01,
					softInitConstIndices:    0b10,
					overwrittenConstIndices: 0b01,
					elemsZeroNilEvidence:    true,
					elemsWrittenNilMask:     0b10,
				},
				wantHard: false, wantSoft: true, wantInit: 0, wantSoftInit: 0b11, wantOv: 0,
				wantLen: 0, wantZeroEv: true, wantMaskNil: 0, wantOverNil: true,
			},
			{
				name: "Row 4b map clears hard+soft+softInit+knownLen + downgradeLocalNil",
				gp:   localMapGP,
				op:   "row4b",
				in: ptrFacts{
					allElemsHardNonNil:      true,
					knownLenPlusOne:         3,
					initConstIndices:        0b01,
					softInitConstIndices:    0b10,
					elemsOverflowWrittenNil: true,
				},
				wantHard: false, wantSoft: false, wantInit: 0, wantSoftInit: 0, wantOv: 0,
				wantLen: 0, wantZeroEv: false, wantMaskNil: 0, wantOverNil: false,
			},
			{
				name: "NonTargetingOps pointer-reached [2]*T keeps softInit|init while folding written-nil mask and clearing ov",
				gp:   ptrArrGP,
				op:   "nontargeting",
				in: ptrFacts{
					allElemsHardNonNil:      true,
					knownLenPlusOne:         3,
					initConstIndices:        0b01,
					softInitConstIndices:    0b10,
					overwrittenConstIndices: 0b01,
					elemsZeroNilEvidence:    true,
					elemsWrittenNilMask:     0b01,
				},
				wantHard: false, wantSoft: true, wantInit: 0, wantSoftInit: 0b11, wantOv: 0,
				wantLen: 3, wantZeroEv: true, wantMaskNil: 0, wantOverNil: true,
			},
			{
				name: "NonTargetingOps local value [2]*T header retains ov and written-nil mask while demoting init->softInit",
				gp:   localArrGP,
				op:   "nontargeting",
				in: ptrFacts{
					allElemsHardNonNil:      true,
					knownLenPlusOne:         3,
					initConstIndices:        0b01,
					overwrittenConstIndices: 0b01,
					elemsWrittenNilMask:     0b10,
				},
				wantHard: false, wantSoft: true, wantInit: 0, wantSoftInit: 0b01, wantOv: 0b01,
				wantLen: 3, wantZeroEv: false, wantMaskNil: 0b10, wantOverNil: false,
			},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				pf := tc.in
				switch tc.op {
				case "row4a":
					applyContainerTargetingTransfer(scope, tc.gp, &pf, false, false, true)
				case "row4b":
					applyContainerTargetingTransfer(scope, tc.gp, &pf, true, false, true)
				case "nontargeting":
					applyNonTargetingContainerDemotion(scope, tc.gp, false, &pf)
				default:
					t.Fatalf("unknown op %q", tc.op)
				}
				if pf.allElemsHardNonNil != tc.wantHard ||
					pf.allElemsSoftNonNil != tc.wantSoft ||
					pf.initConstIndices != tc.wantInit ||
					pf.softInitConstIndices != tc.wantSoftInit ||
					pf.overwrittenConstIndices != tc.wantOv ||
					pf.knownLenPlusOne != tc.wantLen ||
					pf.elemsZeroNilEvidence != tc.wantZeroEv ||
					pf.elemsWrittenNilMask != tc.wantMaskNil ||
					pf.elemsOverflowWrittenNil != tc.wantOverNil {
					t.Errorf("got %+v, want hard=%v soft=%v init=%b softInit=%b ov=%b len=%d zeroEv=%v mask=%b overNil=%v",
						pf, tc.wantHard, tc.wantSoft, tc.wantInit, tc.wantSoftInit, tc.wantOv, tc.wantLen, tc.wantZeroEv, tc.wantMaskNil, tc.wantOverNil)
				}
			})
		}

		// Closure inheritance helper check: read-only vs mutated/escaped.
		src := ptrFacts{
			allElemsHardNonNil:      true,
			knownLenPlusOne:         3,
			initConstIndices:        0b01,
			softInitConstIndices:    0b11,
			overwrittenConstIndices: 0b01,
			elemsZeroNilEvidence:    true,
			elemsWrittenNilMask:     0b10,
			hasZeroedSpareCap:       true,
		}
		var roDst ptrFacts
		applyClosureContainerInheritance(&roDst, src, true, true, false)
		if !roDst.allElemsHardNonNil || roDst.knownLenPlusOne != 3 || roDst.initConstIndices != 0b01 ||
			roDst.softInitConstIndices != 0b11 || roDst.elemsWrittenNilMask != 0b10 || !roDst.hasZeroedSpareCap {
			t.Errorf("read-only closure inheritance lost container state: %+v", roDst)
		}
		var mutDst ptrFacts
		applyClosureContainerInheritance(&mutDst, src, true, false, false)
		if mutDst.allElemsHardNonNil || mutDst.allElemsSoftNonNil || mutDst.knownLenPlusOne != 0 ||
			mutDst.initConstIndices != 0 || mutDst.softInitConstIndices != 0 || mutDst.overwrittenConstIndices != 0 ||
			mutDst.hasZeroedSpareCap || !mutDst.elemsZeroNilEvidence || mutDst.elemsWrittenNilMask != 0 || !mutDst.elemsOverflowWrittenNil {
			t.Errorf("mutated/escaped closure inheritance mismatch: %+v", mutDst)
		}
	})
}

func TestPreOpusCarbonSixFindingsParity(t *testing.T) {
	assertParityMarkers := func(
		t *testing.T,
		lines []string,
		wantEligible []string,
		wantIneligSubstr map[string]string,
		wantClean []string,
		wantInv []string,
	) {
		t.Helper()
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/preopus\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(dir, "fixture.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range wantEligible {
			ln := lineOf(m)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for m, want := range wantIneligSubstr {
			ln := lineOf(m)
			_, isElig := targetByLine[ln]
			if got := ineligByLine[ln]; isElig || !strings.Contains(got, want) {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want containing %q", m, ln, got, isElig, want)
			}
		}
		for _, m := range wantClean {
			ln := lineOf(m)
			if gt, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", m, ln, ineligByLine[ln])
			} else if gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=false, got %+v", m, ln, gt.postUses)
			}
		}
		for _, m := range wantInv {
			ln := lineOf(m)
			if gt, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", m, ln, ineligByLine[ln])
			} else if !gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=true, got %+v", m, ln, gt.postUses)
			}
		}
	}

	t.Run("1. Row 4a & NonTargetingOps retain softInitConstIndices and post-guard constInitElems when knownConstLen -> top", func(t *testing.T) {
		lines := []string{
			`package preopus`,
			``,
			`import "sync"`,
			``,
			`type T struct{ X int }`,
			`type S struct {`,
			`	mu    sync.Mutex`,
			`	items []*T`,
			`}`,
			`func (s *S) Load() {}`,
			`func fill(xs []*T) {}`,
			``,
			`func ForwardRow4aAndNonTargeting(s *S, other *T) {`,
			`	s.items = append([]*T(nil), &T{}, nil)`,
			`	s.mu.Lock()`,
			`	if s.items[0] == nil { // I:nontargeting-slot0-softinit`,
			`		if other == nil { // E:nontargeting-slot0-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = s.items[0].X`,
			`	if s.items[1] == nil { // E:nontargeting-slot1-eligible`,
			`		return`,
			`	}`,
			`	_ = s.items[1].X`,
			``,
			`	s.items = append([]*T(nil), &T{}, nil)`,
			`	fill(s.items)`,
			`	if s.items[0] == nil { // I:row4a-slot0-softinit`,
			`		return`,
			`	}`,
			`	_ = s.items[0].X`,
			`	if s.items[1] == nil { // E:row4a-slot1-eligible`,
			`		return`,
			`	}`,
			`	_ = s.items[1].X`,
			``,
			`	s.items = append([]*T(nil), &T{}, nil)`,
			`	s.Load()`,
			`	if s.items[0] == nil { // E:row4b-clears-slot0`,
			`		return`,
			`	}`,
			`	_ = s.items[0].X`,
			`}`,
			``,
			`func PostGuardRow4aAndNonTargeting(s *S, p1, p2, q, r *T, flag bool) {`,
			`	s.items = append([]*T(nil), &T{}, nil)`,
			`	if p1 == nil { // CLEAN:post-nontargeting-slot0`,
			`		return`,
			`	}`,
			`	s.mu.Lock()`,
			`	if flag {`,
			`		p1 = s.items[0]`,
			`	}`,
			`	_ = p1.X`,
			``,
			`	s.items = append([]*T(nil), &T{}, nil)`,
			`	if p2 == nil { // CLEAN:post-row4a-slot0`,
			`		return`,
			`	}`,
			`	fill(s.items)`,
			`	if flag {`,
			`		p2 = s.items[0]`,
			`	}`,
			`	_ = p2.X`,
			``,
			`	s.items = append([]*T(nil), &T{}, nil)`,
			`	if q == nil { // INV:post-nontargeting-slot1`,
			`		return`,
			`	}`,
			`	s.mu.Lock()`,
			`	if flag {`,
			`		q = s.items[1]`,
			`	}`,
			`	_ = q.X`,
			``,
			`	s.items = append([]*T(nil), &T{}, nil)`,
			`	if r == nil { // INV:post-row4b-slot0`,
			`		return`,
			`	}`,
			`	s.Load()`,
			`	if flag {`,
			`		r = s.items[0]`,
			`	}`,
			`	_ = r.X`,
			`}`,
		}
		assertParityMarkers(
			t,
			lines,
			[]string{
				"E:nontargeting-slot0-not-pruned",
				"E:nontargeting-slot1-eligible",
				"E:row4a-slot1-eligible",
				"E:row4b-clears-slot0",
			},
			map[string]string{
				"I:nontargeting-slot0-softinit": "all-non-nil",
				"I:row4a-slot0-softinit":        "all-non-nil",
			},
			[]string{
				"CLEAN:post-nontargeting-slot0",
				"CLEAN:post-row4a-slot0",
			},
			[]string{
				"INV:post-nontargeting-slot1",
				"INV:post-row4b-slot0",
			},
		)
	})

	t.Run("2. initConstIndices & softInitConstIndices preserved when knownConstLen == top + non-const soft write + reslice + append + join", func(t *testing.T) {
		lines := []string{
			`package preopus`,
			``,
			`import "sync"`,
			``,
			`type T struct{ X int }`,
			`type S struct {`,
			`	mu    sync.Mutex`,
			`	p     *T`,
			`	items []*T`,
			`}`,
			``,
			`func TopLenConstWriteResliceAppendJoin(s *S, j, n int, cond bool, reset1, reset2, reset3, tail []*T, elem, o1, o2, o3, o4 *T) {`,
			`	// Direct xs[c] = hardRHS when knownConstLen == top.`,
			`	s.items[0] = &T{}`,
			`	if s.items[0] == nil { // I:top-direct-hard-slot0`,
			`		if o1 == nil { // I:top-direct-hard-pruned`,
			`			return`,
			`		}`,
			`		_ = o1.X`,
			`		return`,
			`	}`,
			`	_ = s.items[0].X`,
			`	subHard := s.items[0:]`,
			`	if subHard[0] == nil { // I:top-direct-hard-container-bit`,
			`		return`,
			`	}`,
			`	_ = subHard[0].X`,
			`	if s.items[1] == nil { // E:top-direct-slot1`,
			`		return`,
			`	}`,
			`	_ = s.items[1].X`,
			``,
			`	// Direct xs[c] = softRHS when knownConstLen == top.`,
			`	s.items = reset1`,
			`	s.p = &T{}`,
			`	s.mu.Lock()`,
			`	s.items[0] = s.p`,
			`	subSoft := s.items[0:]`,
			`	if subSoft[0] == nil { // I:top-direct-soft-slot0`,
			`		if o2 == nil { // E:top-direct-soft-not-pruned`,
			`			return`,
			`		}`,
			`		_ = o2.X`,
			`		return`,
			`	}`,
			`	_ = subSoft[0].X`,
			``,
			`	// Direct non-constant xs[j] = softRHS demotes allElemsHard -> allElemsSoft.`,
			`	s.p = &T{}`,
			`	s.mu.Lock()`,
			`	allHard := []*T{{}, {}}`,
			`	allHard[j] = s.p`,
			`	for _, v := range allHard {`,
			`		if v == nil { // I:nonconst-soft-demotes-allhard`,
			`			if o3 == nil { // E:nonconst-soft-allhard-not-pruned`,
			`				return`,
			`			}`,
			`			_ = o3.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// Direct non-constant partial[j] = softRHS folds init -> softInit.`,
			`	s.p = &T{}`,
			`	s.mu.Lock()`,
			`	partial := append([]*T(nil), &T{}, nil)`,
			`	partial[j] = s.p`,
			`	if partial[0] == nil { // I:nonconst-soft-folds-init-slot0`,
			`		if o4 == nil { // E:nonconst-soft-slot0-not-pruned`,
			`			return`,
			`		}`,
			`		_ = o4.X`,
			`		return`,
			`	}`,
			`	_ = partial[0].X`,
			`	if partial[1] == nil { // E:nonconst-soft-slot1-remains-unknown`,
			`		return`,
			`	}`,
			`	_ = partial[1].X`,
			``,
			`	// Safe reslice s.items[1:] when knownConstLen == top shifts slot 1 -> slot 0.`,
			`	s.items = reset2`,
			`	s.items[1] = &T{}`,
			`	sub := s.items[1:]`,
			`	if sub[0] == nil { // I:reslice-toplen-shifted-slot0`,
			`		return`,
			`	}`,
			`	_ = sub[0].X`,
			`	if sub[1] == nil { // E:reslice-toplen-slot1`,
			`		return`,
			`	}`,
			`	_ = sub[1].X`,
			``,
			`	// Single-element reslice (L' == 1 / outLen == 2) promotes to allElemsHard.`,
			`	two := []*T{nil, &T{}}`,
			`	one := two[1:2]`,
			`	for _, v := range one {`,
			`		if v == nil { // I:reslice-len1-promoted`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// Variadic append(base, tail...) preserves base initConstIndices.`,
			`	varBase := append([]*T(nil), &T{}, nil)`,
			`	grown := append(varBase, tail...)`,
			`	if grown[0] == nil { // I:variadic-append-preserves-slot0`,
			`		return`,
			`	}`,
			`	_ = grown[0].X`,
			`	if grown[1] == nil { // E:variadic-append-slot1`,
			`		return`,
			`	}`,
			`	_ = grown[1].X`,
			``,
			`	// Non-variadic append when knownConstLen == top preserves s.items[0] fact AND base initConstIndices.`,
			`	s.items = reset3`,
			`	s.items[0] = &T{}`,
			`	s.items = append(s.items, elem)`,
			`	if s.items[0] == nil { // I:nonvar-append-toplen-slot0`,
			`		return`,
			`	}`,
			`	_ = s.items[0].X`,
			`	subAppend := s.items[0:]`,
			`	if subAppend[0] == nil { // I:nonvar-append-toplen-container-slot0`,
			`		return`,
			`	}`,
			`	_ = subAppend[0].X`,
			`	if s.items[1] == nil { // E:nonvar-append-toplen-slot1`,
			`		return`,
			`	}`,
			`	_ = s.items[1].X`,
			``,
			`	// Overwriting slice field with fresh rhsNonNil slice clears prior initConstIndices.`,
			`	s.items = []*T{&T{}, &T{}, nil}`,
			`	s.items = append([]*T(nil), elem)`,
			`	if s.items[0] == nil { // E:field-overwrite-clears-prior-init`,
			`		return`,
			`	}`,
			`	_ = s.items[0].X`,
			``,
			`	// joinPtrFacts does NOT expand allElemsHard when knownConstLen == top or 0.`,
			`	var merged []*T`,
			`	if cond {`,
			`		merged = []*T{}`,
			`		for i := 0; i < n; i++ {`,
			`			merged = append(merged, &T{})`,
			`		}`,
			`	} else {`,
			`		merged = []*T{&T{}, nil}`,
			`	}`,
			`	if merged[0] == nil { // E:join-toplen-does-not-seed-slot0`,
			`		return`,
			`	}`,
			`	_ = merged[0].X`,
			`	if merged[1] == nil { // E:join-slot1-eligible`,
			`		return`,
			`	}`,
			`	_ = merged[1].X`,
			``,
			`	// Empty edge (knownConstLen == 0) + append(xs, nil) must remain eligible at slot 0.`,
			`	var xs []*T`,
			`	if cond {`,
			`		xs = []*T{&T{}, nil}`,
			`	}`,
			`	xs = append(xs, nil)`,
			`	if xs[0] == nil { // E:join-emptylen-append-nil-slot0`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			``,
			`	// Positive finite knownConstLen == 2 twin still seeds {0, 1} across join.`,
			`	xs2 := []*T{&T{}, &T{}}`,
			`	if cond {`,
			`		xs2 = []*T{&T{}, nil}`,
			`	}`,
			`	xs2 = append(xs2, nil)`,
			`	if xs2[0] == nil { // I:join-knownlen2-seeds-slot0`,
			`		return`,
			`	}`,
			`	_ = xs2[0].X`,
			`	sub2 := xs2[0:]`,
			`	if sub2[0] == nil { // I:join-knownlen2-container-slot0`,
			`		return`,
			`	}`,
			`	_ = sub2[0].X`,
			`	if xs2[1] == nil { // E:join-knownlen2-slot1-eligible`,
			`		return`,
			`	}`,
			`	_ = xs2[1].X`,
			`}`,
			``,
			`func PostGuardNonConstAndJoinParity(j, n int, cond, flag bool, p1, p2, p3, p4, p5, q1, q2 *T) {`,
			`	partialPG := []*T{&T{}, nil}`,
			`	if p1 == nil { // CLEAN:post-nonconst-preserves-constinit`,
			`		return`,
			`	}`,
			`	partialPG[j] = &T{}`,
			`	if flag {`,
			`		p1 = partialPG[0]`,
			`	}`,
			`	_ = p1.X`,
			``,
			`	allPG := []*T{{}, {}}`,
			`	if p2 == nil { // CLEAN:post-nonconst-preserves-allelems`,
			`		return`,
			`	}`,
			`	allPG[j] = &T{}`,
			`	if flag {`,
			`		p2 = allPG[1]`,
			`	}`,
			`	_ = p2.X`,
			``,
			`	var postMerged []*T`,
			`	if p3 == nil { // INV:post-join-slot0`,
			`		return`,
			`	}`,
			`	if q1 == nil { // INV:post-join-slot1`,
			`		return`,
			`	}`,
			`	if cond {`,
			`		postMerged = []*T{}`,
			`		for i := 0; i < n; i++ {`,
			`			postMerged = append(postMerged, &T{})`,
			`		}`,
			`	} else {`,
			`		postMerged = []*T{&T{}, nil}`,
			`	}`,
			`	if flag {`,
			`		p3 = postMerged[0]`,
			`		q1 = postMerged[1]`,
			`	}`,
			`	_ = p3.X`,
			`	_ = q1.X`,
			``,
			`	var postEmpty []*T`,
			`	if p4 == nil { // INV:post-join-emptylen-slot0`,
			`		return`,
			`	}`,
			`	if cond {`,
			`		postEmpty = []*T{&T{}, nil}`,
			`	}`,
			`	postEmpty = append(postEmpty, nil)`,
			`	if flag {`,
			`		p4 = postEmpty[0]`,
			`	}`,
			`	_ = p4.X`,
			``,
			`	postLen2 := []*T{&T{}, &T{}}`,
			`	if p5 == nil { // CLEAN:post-join-knownlen2-slot0`,
			`		return`,
			`	}`,
			`	if q2 == nil { // INV:post-join-knownlen2-slot1`,
			`		return`,
			`	}`,
			`	if cond {`,
			`		postLen2 = []*T{&T{}, nil}`,
			`	}`,
			`	postLen2 = append(postLen2, nil)`,
			`	if flag {`,
			`		p5 = postLen2[0]`,
			`		q2 = postLen2[1]`,
			`	}`,
			`	_ = p5.X`,
			`	_ = q2.X`,
			`}`,
		}
		assertParityMarkers(
			t,
			lines,
			[]string{
				"E:top-direct-slot1",
				"E:top-direct-soft-not-pruned",
				"E:nonconst-soft-allhard-not-pruned",
				"E:nonconst-soft-slot0-not-pruned",
				"E:nonconst-soft-slot1-remains-unknown",
				"E:reslice-toplen-slot1",
				"E:variadic-append-slot1",
				"E:nonvar-append-toplen-slot1",
				"E:field-overwrite-clears-prior-init",
				"E:join-toplen-does-not-seed-slot0",
				"E:join-slot1-eligible",
				"E:join-emptylen-append-nil-slot0",
				"E:join-knownlen2-slot1-eligible",
			},
			map[string]string{
				"I:top-direct-hard-slot0":                "non-nil",
				"I:top-direct-hard-container-bit":        "all-non-nil",
				"I:top-direct-hard-pruned":               ineligibleInfeasibleBranch,
				"I:top-direct-soft-slot0":                "all-non-nil",
				"I:nonconst-soft-demotes-allhard":        "all-non-nil",
				"I:nonconst-soft-folds-init-slot0":       "all-non-nil",
				"I:reslice-toplen-shifted-slot0":         "all-non-nil",
				"I:reslice-len1-promoted":                "all-non-nil",
				"I:variadic-append-preserves-slot0":      "all-non-nil",
				"I:nonvar-append-toplen-slot0":           "non-nil",
				"I:nonvar-append-toplen-container-slot0": "all-non-nil",
				"I:join-knownlen2-seeds-slot0":           "non-nil",
				"I:join-knownlen2-container-slot0":       "all-non-nil",
			},
			[]string{
				"CLEAN:post-nonconst-preserves-constinit",
				"CLEAN:post-nonconst-preserves-allelems",
				"CLEAN:post-join-knownlen2-slot0",
			},
			[]string{
				"INV:post-join-slot0",
				"INV:post-join-slot1",
				"INV:post-join-emptylen-slot0",
				"INV:post-join-knownlen2-slot1",
			},
		)
	})

	t.Run("3. Trigger (e) constant-index closure writes & Row-3 &xs[c] preserve sibling slots + &xs[i] nil-evidence downgrade", func(t *testing.T) {
		lines := []string{
			`package preopus`,
			``,
			`import "net/http"`,
			``,
			`type T struct{ X int }`,
			`type ReqHolder struct{ Ptr **http.Request }`,
			`func lookup() *T { return nil }`,
			`func mutate(p **T) {}`,
			`func loadReq(p **http.Request) {}`,
			``,
			`func ClosureAndRow3ConstSlotSiblingPreservation(idx int, other *T) {`,
			`	xs := append([]*T(nil), &T{}, &T{})`,
			`	go func() { xs[0] = lookup() }()`,
			`	if xs[0] == nil { // E:clos-const-slot0-cleared`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	if xs[1] == nil { // I:clos-const-slot1-preserved`,
			`		return`,
			`	}`,
			`	_ = xs[1].X`,
			``,
			`	ys := append([]*T(nil), &T{}, &T{})`,
			`	go func() { ys[0] = &T{} }()`,
			`	if ys[0] == nil { // I:clos-guar-slot0-soft`,
			`		if other == nil { // E:clos-guar-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = ys[0].X`,
			``,
			`	zs := append([]*T(nil), &T{}, &T{})`,
			`	mutate(&zs[0])`,
			`	if zs[0] == nil { // E:row3-addr-slot0-cleared`,
			`		return`,
			`	}`,
			`	_ = zs[0].X`,
			`	if zs[1] == nil { // I:row3-addr-slot1-preserved`,
			`		return`,
			`	}`,
			`	_ = zs[1].X`,
			``,
			`	// Single-element &reqs[0] / &reqs[idx] downgrades local nil-evidence (F2-17/POL-07).`,
			`	reqsArr := [2]*http.Request{}`,
			`	loadReq(&reqsArr[0])`,
			`	if reqsArr[0] == nil { // I:load-arr-slot0-downgraded`,
			`		return`,
			`	}`,
			`	_ = reqsArr[0].URL`,
			`	if reqsArr[1] == nil { // E:load-arr-slot1-zero-retained`,
			`		return`,
			`	}`,
			`	_ = reqsArr[1].URL`,
			``,
			`	reqsLit := []*http.Request{nil, nil}`,
			`	loadReq(&reqsLit[0])`,
			`	if reqsLit[0] == nil { // I:load-lit-slot0-downgraded`,
			`		return`,
			`	}`,
			`	_ = reqsLit[0].URL`,
			`	if reqsLit[1] == nil { // E:load-lit-slot1-retained`,
			`		return`,
			`	}`,
			`	_ = reqsLit[1].URL`,
			``,
			`	reqsDyn := [2]*http.Request{}`,
			`	loadReq(&reqsDyn[idx])`,
			`	if reqsDyn[idx] == nil { // I:load-dyn-slot-downgraded`,
			`		return`,
			`	}`,
			`	_ = reqsDyn[idx].URL`,
			``,
			`	reqsEsc := [2]*http.Request{}`,
			`	_ = ReqHolder{Ptr: &reqsEsc[0]}`,
			`	if reqsEsc[0] == nil { // I:holder-esc-slot0-downgraded`,
			`		return`,
			`	}`,
			`	_ = reqsEsc[0].URL`,
			`	if reqsEsc[1] == nil { // E:holder-esc-slot1-retained`,
			`		return`,
			`	}`,
			`	_ = reqsEsc[1].URL`,
			`}`,
			``,
			`func PostGuardClosureAndRow3ConstSlot(p1, p2, q1, q2 *T, flag bool) {`,
			`	pgClos := []*T{{}, {}}`,
			`	if p1 == nil { // INV:post-clos-slot0`,
			`		return`,
			`	}`,
			`	if p2 == nil { // CLEAN:post-clos-slot1`,
			`		return`,
			`	}`,
			`	go func() { pgClos[0] = lookup() }()`,
			`	if flag {`,
			`		p1 = pgClos[0]`,
			`		p2 = pgClos[1]`,
			`	}`,
			`	_ = p1.X`,
			`	_ = p2.X`,
			``,
			`	pgAddr := []*T{{}, {}}`,
			`	if q1 == nil { // INV:post-addr-slot0`,
			`		return`,
			`	}`,
			`	if q2 == nil { // CLEAN:post-addr-slot1`,
			`		return`,
			`	}`,
			`	mutate(&pgAddr[0])`,
			`	if flag {`,
			`		q1 = pgAddr[0]`,
			`		q2 = pgAddr[1]`,
			`	}`,
			`	_ = q1.X`,
			`	_ = q2.X`,
			`}`,
		}
		assertParityMarkers(
			t,
			lines,
			[]string{
				"E:clos-const-slot0-cleared",
				"E:clos-guar-not-pruned",
				"E:row3-addr-slot0-cleared",
				"E:load-arr-slot1-zero-retained",
				"E:load-lit-slot1-retained",
				"E:holder-esc-slot1-retained",
			},
			map[string]string{
				"I:clos-const-slot1-preserved":  "all-non-nil",
				"I:clos-guar-slot0-soft":        "all-non-nil",
				"I:row3-addr-slot1-preserved":   "all-non-nil",
				"I:load-arr-slot0-downgraded":   "trusted type *net/http.Request",
				"I:load-lit-slot0-downgraded":   "trusted type *net/http.Request",
				"I:load-dyn-slot-downgraded":    "trusted type *net/http.Request",
				"I:holder-esc-slot0-downgraded": "trusted type *net/http.Request",
			},
			[]string{
				"CLEAN:post-clos-slot1",
				"CLEAN:post-addr-slot1",
			},
			[]string{
				"INV:post-clos-slot0",
				"INV:post-addr-slot0",
			},
		)
	})

	t.Run("4. [R-ADDR] derivedBacking for nested containers (grid[i][0], sub[0][0], range row, range value-struct field, p := &arr)", func(t *testing.T) {
		lines := []string{
			`package preopus`,
			``,
			`type T struct{ X int }`,
			`type Box struct{ Items []*T }`,
			``,
			`func NestedDerivedBackingForward(i int, cond bool, otherMap map[string][]*T) {`,
			`	grid := [][]*T{{{}}, {{}}}`,
			`	grid[i][0] = nil`,
			`	if grid[0][0] == nil { // E:grid-dyn-invalidates-grid0`,
			`		return`,
			`	}`,
			`	_ = grid[0][0].X`,
			``,
			`	// Per [R-ADDR]: derivedBacking outer slice sub := grid2[1:] never exempts constant outer indices.`,
			`	grid2 := [][]*T{{{}}, {{}}}`,
			`	sub := grid2[1:]`,
			`	sub[0][0] = nil`,
			`	if grid2[1][0] == nil { // E:resliced-grid-invalidates-grid1`,
			`		return`,
			`	}`,
			`	_ = grid2[1][0].X`,
			`	if grid2[0][0] == nil { // E:resliced-grid-also-invalidates-grid0`,
			`		return`,
			`	}`,
			`	_ = grid2[0][0].X`,
			``,
			`	// Distinct constant indices on exact same outer container stay disjoint.`,
			`	grid3 := [][]*T{append([]*T(nil), &T{}), append([]*T(nil), &T{})}`,
			`	grid3[0][0] = nil`,
			`	if grid3[0][0] == nil { // E:const-grid0-cleared`,
			`		return`,
			`	}`,
			`	_ = grid3[0][0].X`,
			`	if grid3[1][0] == nil { // I:const-grid1-disjoint`,
			`		return`,
			`	}`,
			`	_ = grid3[1][0].X`,
			``,
			`	// Distinct constant keys on derivedBacking outer maps stay disjoint per [R-ADDR].`,
			`	mGrid := map[string][]*T{"a": append([]*T(nil), &T{}), "b": append([]*T(nil), &T{})}`,
			`	mAlias := mGrid`,
			`	if cond {`,
			`		mAlias = otherMap`,
			`	}`,
			`	mAlias["a"][0] = nil`,
			`	if mGrid["a"][0] == nil { // E:derived-map-same-key-invalidated`,
			`		return`,
			`	}`,
			`	_ = mGrid["a"][0].X`,
			`	if mGrid["b"][0] == nil { // I:derived-map-distinct-key-disjoint`,
			`		return`,
			`	}`,
			`	_ = mGrid["b"][0].X`,
			``,
			`	rGrid := [][]*T{{{}}, {{}}}`,
			`	for _, row := range rGrid {`,
			`		row[0] = nil`,
			`	}`,
			`	if rGrid[0][0] == nil { // E:range-row-invalidates-grid`,
			`		return`,
			`	}`,
			`	_ = rGrid[0][0].X`,
			``,
			`	valArrGrid := [][2]*T{{{}}, {{}}}`,
			`	for _, row := range valArrGrid {`,
			`		row[0] = nil`,
			`	}`,
			`	if valArrGrid[0][0] == nil { // I:range-value-array-independent`,
			`		return`,
			`	}`,
			`	_ = valArrGrid[0][0].X`,
			``,
			`	boxes := []Box{{Items: []*T{{}}}, {Items: []*T{{}}}}`,
			`	for _, b := range boxes {`,
			`		b.Items[0] = nil`,
			`	}`,
			`	if boxes[0].Items[0] == nil { // E:range-struct-slice-field-invalidates`,
			`		return`,
			`	}`,
			`	_ = boxes[0].Items[0].X`,
			``,
			`	// Per [R-ADDR]: p := &arr establishes derivedBacking(p, arr); p[0] = nil invalidates all indices of arr.`,
			`	arr := [2]*T{{}, {}}`,
			`	p := &arr`,
			`	p[0] = nil`,
			`	if arr[0] == nil { // E:arr-ptr-slot0-cleared`,
			`		return`,
			`	}`,
			`	_ = arr[0].X`,
			`	if arr[1] == nil { // E:arr-ptr-slot1-cleared-by-derived-backing`,
			`		return`,
			`	}`,
			`	_ = arr[1].X`,
			`	for _, v := range arr {`,
			`		if v == nil { // E:arr-ptr-range-eligible`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func NestedDerivedBackingPostGuard(i int, flag bool, p1, p2, p3, p4, p5, p6 *T) {`,
			`	grid := [][]*T{{{}}, {{}}}`,
			`	if p1 == nil { // INV:post-grid-dyn`,
			`		return`,
			`	}`,
			`	grid[i][0] = nil`,
			`	if flag {`,
			`		p1 = grid[0][0]`,
			`	}`,
			`	_ = p1.X`,
			``,
			`	gridConst := [][]*T{{{}}, {{}}}`,
			`	if p2 == nil { // CLEAN:post-grid-disjoint`,
			`		return`,
			`	}`,
			`	gridConst[0][0] = nil`,
			`	if flag {`,
			`		p2 = gridConst[1][0]`,
			`	}`,
			`	_ = p2.X`,
			``,
			`	rGrid := [][]*T{{{}}, {{}}}`,
			`	if p3 == nil { // INV:post-range-row`,
			`		return`,
			`	}`,
			`	for _, row := range rGrid {`,
			`		row[0] = nil`,
			`	}`,
			`	if flag {`,
			`		p3 = rGrid[0][0]`,
			`	}`,
			`	_ = p3.X`,
			``,
			`	boxes := []Box{{Items: []*T{{}}}, {Items: []*T{{}}}}`,
			`	if p4 == nil { // INV:post-range-box-items`,
			`		return`,
			`	}`,
			`	for _, b := range boxes {`,
			`		b.Items[0] = nil`,
			`	}`,
			`	if flag {`,
			`		p4 = boxes[0].Items[0]`,
			`	}`,
			`	_ = p4.X`,
			``,
			`	arr := [2]*T{{}, {}}`,
			`	if p5 == nil { // INV:post-arr-ptr-slot0`,
			`		return`,
			`	}`,
			`	if p6 == nil { // INV:post-arr-ptr-slot1`,
			`		return`,
			`	}`,
			`	pArr := &arr`,
			`	pArr[0] = nil`,
			`	if flag {`,
			`		p5 = arr[0]`,
			`		p6 = arr[1]`,
			`	}`,
			`	_ = p5.X`,
			`	_ = p6.X`,
			`}`,
		}
		assertParityMarkers(
			t,
			lines,
			[]string{
				"E:grid-dyn-invalidates-grid0",
				"E:resliced-grid-invalidates-grid1",
				"E:resliced-grid-also-invalidates-grid0",
				"E:const-grid0-cleared",
				"E:derived-map-same-key-invalidated",
				"E:range-row-invalidates-grid",
				"E:range-struct-slice-field-invalidates",
				"E:arr-ptr-slot0-cleared",
				"E:arr-ptr-slot1-cleared-by-derived-backing",
				"E:arr-ptr-range-eligible",
			},
			map[string]string{
				"I:const-grid1-disjoint":              "all-non-nil",
				"I:derived-map-distinct-key-disjoint": "all-non-nil",
				"I:range-value-array-independent":     "non-nil",
			},
			[]string{
				"CLEAN:post-grid-disjoint",
			},
			[]string{
				"INV:post-grid-dyn",
				"INV:post-range-row",
				"INV:post-range-box-items",
				"INV:post-arr-ptr-slot0",
				"INV:post-arr-ptr-slot1",
			},
		)
	})

	t.Run("5. Reachable explicit & demoted-link xs[i] == nil branch revokes softInitConstIndices/allElemsSoft & post-guard constInitElems/allElemsNonNil", func(t *testing.T) {
		lines := []string{
			`package preopus`,
			``,
			`import (`,
			`	"log"`,
			`	"sync"`,
			`)`,
			``,
			`type T struct{ X int }`,
			`type S struct {`,
			`	mu     sync.Mutex`,
			`	cached *T`,
			`	items  []*T`,
			`}`,
			``,
			`func ExplicitAndDemotedNilBranchRevocation(s *S) {`,
			`	// Exact requested fixture: s.items = []*T{{}}; s.mu.Lock(); if s.items[0] == nil { log.Print(); if s.items[0] == nil { return }; _ = s.items[0].X }`,
			`	s.items = []*T{{}}`,
			`	s.mu.Lock()`,
			`	if s.items[0] == nil {`,
			`		log.Print()`,
			`		if s.items[0] == nil { // E:inner-revoked-after-call`,
			`			return`,
			`		}`,
			`		_ = s.items[0].X`,
			`	}`,
			``,
			`	// Terminating outer branch + multi-slot sibling retention (pure container bits via append).`,
			`	s.items = append([]*T(nil), &T{}, &T{})`,
			`	s.mu.Lock()`,
			`	if s.items[0] == nil { // I:multi-outer-slot0`,
			`		log.Print()`,
			`		if s.items[0] == nil { // E:multi-inner-slot0-revoked`,
			`			return`,
			`		}`,
			`		_ = s.items[0].X`,
			`		if s.items[1] == nil { // I:multi-inner-slot1-retained`,
			`			return`,
			`		}`,
			`		_ = s.items[1].X`,
			`		return`,
			`	}`,
			`	_ = s.items[0].X`,
			``,
			`	// Demoted eq link (s.cached == s.items[0] demoted by s.mu.Lock()) revokes slot 0 while retaining slot 1.`,
			`	s.items = append([]*T(nil), &T{}, &T{})`,
			`	s.cached = s.items[0]`,
			`	s.mu.Lock()`,
			`	if s.cached == nil { // I:demoted-eq-outer`,
			`		log.Print()`,
			`		if s.items[0] == nil { // E:demoted-eq-revoked-slot0`,
			`			return`,
			`		}`,
			`		_ = s.items[0].X`,
			`		if s.items[1] == nil { // I:demoted-eq-retained-slot1`,
			`			return`,
			`		}`,
			`		_ = s.items[1].X`,
			`		return`,
			`	}`,
			`	_ = s.cached.X`,
			``,
			`	// Demoted bool link (missing := s.items[0] == nil demoted by s.mu.Lock()) revokes slot 0 while retaining slot 1.`,
			`	s.items = append([]*T(nil), &T{}, &T{})`,
			`	missing := s.items[0] == nil`,
			`	s.mu.Lock()`,
			`	if missing {`,
			`		log.Print()`,
			`		if s.items[0] == nil { // E:demoted-bool-revoked-slot0`,
			`			return`,
			`		}`,
			`		_ = s.items[0].X`,
			`		if s.items[1] == nil { // I:demoted-bool-retained-slot1`,
			`			return`,
			`		}`,
			`		_ = s.items[1].X`,
			`	}`,
			`}`,
			``,
			`func PostGuardNilBranchRevocation(s *S, flag bool, p1, p2, p3, p4 *T) {`,
			`	s.items = []*T{{}, {}}`,
			`	if p1 == nil { // INV:post-explicit-nil-revoked-slot0`,
			`		return`,
			`	}`,
			`	if p2 == nil { // CLEAN:post-explicit-nil-retained-slot1`,
			`		return`,
			`	}`,
			`	s.mu.Lock()`,
			`	if s.items[0] == nil {`,
			`		log.Print()`,
			`		if flag {`,
			`			p1 = s.items[0]`,
			`			p2 = s.items[1]`,
			`		}`,
			`	}`,
			`	_ = p1.X`,
			`	_ = p2.X`,
			``,
			`	s.items = []*T{{}, {}}`,
			`	missing := s.items[0] == nil`,
			`	if p3 == nil { // INV:post-demoted-bool-revoked-slot0`,
			`		return`,
			`	}`,
			`	if p4 == nil { // CLEAN:post-demoted-bool-retained-slot1`,
			`		return`,
			`	}`,
			`	s.mu.Lock()`,
			`	if missing {`,
			`		log.Print()`,
			`		if flag {`,
			`			p3 = s.items[0]`,
			`			p4 = s.items[1]`,
			`		}`,
			`	}`,
			`	_ = p3.X`,
			`	_ = p4.X`,
			`}`,
		}
		assertParityMarkers(
			t,
			lines,
			[]string{
				"E:inner-revoked-after-call",
				"E:multi-inner-slot0-revoked",
				"E:demoted-eq-revoked-slot0",
				"E:demoted-bool-revoked-slot0",
			},
			map[string]string{
				"I:multi-outer-slot0":           "all-non-nil",
				"I:multi-inner-slot1-retained":  "all-non-nil",
				"I:demoted-eq-outer":            "non-nil",
				"I:demoted-eq-retained-slot1":   "all-non-nil",
				"I:demoted-bool-retained-slot1": "all-non-nil",
			},
			[]string{
				"CLEAN:post-explicit-nil-retained-slot1",
				"CLEAN:post-demoted-bool-retained-slot1",
			},
			[]string{
				"INV:post-explicit-nil-revoked-slot0",
				"INV:post-demoted-bool-revoked-slot0",
			},
		)
	})

	t.Run("6. Direct go/defer func(q []*T){...}(xs) container argument seeding", func(t *testing.T) {
		lines := []string{
			`package preopus`,
			``,
			`type T struct{ X int }`,
			`func sink(xs []*T) {}`,
			``,
			`func DirectGoDeferContainerArgSeeding() {`,
			`	ro := []*T{{}, {}}`,
			`	go func(q []*T) {`,
			`		for _, v := range q {`,
			`			if v == nil { // I:go-ro-slice-allnonnil`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}(ro)`,
			``,
			`	partial := []*T{&T{}, nil}`,
			`	go func(q []*T) {`,
			`		if q[0] == nil { // I:go-ro-partial-slot0`,
			`			return`,
			`		}`,
			`		_ = q[0].X`,
			`		if q[1] == nil { // E:go-ro-partial-slot1`,
			`			return`,
			`		}`,
			`		_ = q[1].X`,
			`	}(partial)`,
			``,
			`	defRo := []*T{{}}`,
			`	defer func(q []*T) {`,
			`		for _, v := range q {`,
			`			if v == nil { // I:defer-ro-slice-allnonnil`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}(defRo)`,
			``,
			`	hdrOnly := []*T{{}}`,
			`	go func(q []*T) {`,
			`		for _, v := range q {`,
			`			if v == nil { // I:go-header-reassign-still-ro`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}(hdrOnly)`,
			`	hdrOnly = nil`,
			``,
			`	arr := [2]*T{{}, {}}`,
			`	go func(q [2]*T) {`,
			`		for _, v := range q {`,
			`			if v == nil { // I:go-val-array-unconditional`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}(arr)`,
			`	arr[0] = nil`,
			``,
			`	mutCaller := []*T{{}}`,
			`	go func(q []*T) {`,
			`		for _, v := range q {`,
			`			if v == nil { // E:go-mutated-caller-stripped`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}(mutCaller)`,
			`	mutCaller[0] = &T{}`,
			``,
			`	mutParam := []*T{{}}`,
			`	go func(q []*T) {`,
			`		for _, v := range q {`,
			`			if v == nil { // E:go-mutated-param-stripped`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`		q[0] = &T{}`,
			`	}(mutParam)`,
			``,
			`	escCaller := []*T{{}}`,
			`	go func(q []*T) {`,
			`		for _, v := range q {`,
			`			if v == nil { // E:go-escaped-caller-stripped`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}(escCaller)`,
			`	sink(escCaller)`,
			`}`,
			``,
			`func PostGuardDirectGoDeferContainerArgs(flag bool, p1, p2, p3, q1, q2 *T) {`,
			`	ro := []*T{{}}`,
			`	if p1 == nil { // CLEAN:post-go-ro-slice`,
			`		return`,
			`	}`,
			`	go func(q []*T) {`,
			`		local := p1`,
			`		for _, v := range q {`,
			`			if flag {`,
			`				local = v`,
			`			}`,
			`			_ = local.X`,
			`		}`,
			`	}(ro)`,
			``,
			`	roPart := []*T{&T{}, nil}`,
			`	if p2 == nil { // CLEAN:post-go-ro-partial-slot0`,
			`		return`,
			`	}`,
			`	go func(q []*T) {`,
			`		local := p2`,
			`		if flag {`,
			`			local = q[0]`,
			`		}`,
			`		_ = local.X`,
			`	}(roPart)`,
			``,
			`	arrPG := [2]*T{{}, {}}`,
			`	if p3 == nil { // CLEAN:post-go-val-array`,
			`		return`,
			`	}`,
			`	go func(q [2]*T) {`,
			`		local := p3`,
			`		for _, v := range q {`,
			`			if flag {`,
			`				local = v`,
			`			}`,
			`			_ = local.X`,
			`		}`,
			`	}(arrPG)`,
			`	arrPG[0] = nil`,
			``,
			`	mutPG := []*T{{}}`,
			`	if q1 == nil { // INV:post-go-mutated-slice`,
			`		return`,
			`	}`,
			`	go func(q []*T) {`,
			`		local := q1`,
			`		for _, v := range q {`,
			`			if flag {`,
			`				local = v`,
			`			}`,
			`			_ = local.X`,
			`		}`,
			`	}(mutPG)`,
			`	mutPG[0] = nil`,
			``,
			`	escPG := []*T{{}}`,
			`	if q2 == nil { // INV:post-go-escaped-slice`,
			`		return`,
			`	}`,
			`	go func(q []*T) {`,
			`		local := q2`,
			`		for _, v := range q {`,
			`			if flag {`,
			`				local = v`,
			`			}`,
			`			_ = local.X`,
			`		}`,
			`	}(escPG)`,
			`	sink(escPG)`,
			`}`,
		}
		assertParityMarkers(
			t,
			lines,
			[]string{
				"E:go-ro-partial-slot1",
				"E:go-mutated-caller-stripped",
				"E:go-mutated-param-stripped",
				"E:go-escaped-caller-stripped",
			},
			map[string]string{
				"I:go-ro-slice-allnonnil":       "all-non-nil",
				"I:go-ro-partial-slot0":         "all-non-nil",
				"I:defer-ro-slice-allnonnil":    "all-non-nil",
				"I:go-header-reassign-still-ro": "all-non-nil",
				"I:go-val-array-unconditional":  "all-non-nil",
			},
			[]string{
				"CLEAN:post-go-ro-slice",
				"CLEAN:post-go-ro-partial-slot0",
				"CLEAN:post-go-val-array",
			},
			[]string{
				"INV:post-go-mutated-slice",
				"INV:post-go-escaped-slice",
			},
		)
	})
}

func TestOpusPR11FiveFindingsParity(t *testing.T) {
	assertMarkers := func(
		t *testing.T,
		lines []string,
		wantEligible []string,
		wantIneligSubstr map[string]string,
		wantClean []string,
		wantInv []string,
	) {
		t.Helper()
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/opuspr11\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(dir, "fixture.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range wantEligible {
			ln := lineOf(m)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for m, want := range wantIneligSubstr {
			ln := lineOf(m)
			_, isElig := targetByLine[ln]
			if got := ineligByLine[ln]; isElig || !strings.Contains(got, want) {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want containing %q", m, ln, got, isElig, want)
			}
		}
		for _, m := range wantClean {
			ln := lineOf(m)
			if gt, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", m, ln, ineligByLine[ln])
			} else if gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=false, got %+v", m, ln, gt.postUses)
			}
		}
		for _, m := range wantInv {
			ln := lineOf(m)
			if gt, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", m, ln, ineligByLine[ln])
			} else if !gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=true, got %+v", m, ln, gt.postUses)
			}
		}
	}

	t.Run("1. joinPtrFacts soft-join finite knownLen vs empty/top", func(t *testing.T) {
		jEmpty := joinPtrFacts(
			ptrFacts{allElemsSoftNonNil: true, knownLenPlusOne: 1},
			ptrFacts{softInitConstIndices: 0b11, knownLenPlusOne: 3},
		)
		if jEmpty.softInitConstIndices != 0 || jEmpty.initConstIndices != 0 {
			t.Fatalf("empty soft join should seed 0, got %+v", jEmpty)
		}
		jTop := joinPtrFacts(
			ptrFacts{allElemsSoftNonNil: true, knownLenPlusOne: 0},
			ptrFacts{softInitConstIndices: 0b11, knownLenPlusOne: 3},
		)
		if jTop.softInitConstIndices != 0 || jTop.initConstIndices != 0 {
			t.Fatalf("unknown-len soft join should seed 0, got %+v", jTop)
		}
		jLen2 := joinPtrFacts(
			ptrFacts{allElemsSoftNonNil: true, knownLenPlusOne: 3},
			ptrFacts{softInitConstIndices: 0b01, knownLenPlusOne: 3},
		)
		if jLen2.softInitConstIndices != 0b01 {
			t.Fatalf("knownLen==2 soft join should preserve slot 0, got %+v", jLen2)
		}
	})

	t.Run("2. direct self-append preserves evaluated elements & check history while breaking header must-equal links", func(t *testing.T) {
		lines := []string{
			`package opuspr11`,
			``,
			`type T struct{ X int }`,
			`type Holder struct{ items []*T }`,
			`func maybeNil() *T { return nil }`,
			``,
			`func SingleAndRepeatedSelfAppend(s *Holder, idx, j int, extra *T, other []*T) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	s.items = make([]*T, 2)`,
			`	// Constant index: single guard across self-append.`,
			`	c1 := make([]*T, 1)`,
			`	if c1[0] == nil { // CLEAN:self-append-const-single`,
			`		return`,
			`	}`,
			`	c1 = append(c1, extra)`,
			`	_ = c1[0].X`,
			``,
			`	// Constant index: repeated guard after deref + self-append.`,
			`	c2 := make([]*T, 1)`,
			`	if c2[0] == nil { // CLEAN:self-append-const-first`,
			`		return`,
			`	}`,
			`	_ = c2[0].X`,
			`	c2 = append(c2, extra)`,
			`	if c2[0] == nil { // I:self-append-const-repeat`,
			`		return`,
			`	}`,
			`	_ = c2[0].X`,
			``,
			`	// Variable index: single guard across self-append.`,
			`	v1 := make([]*T, 2)`,
			`	if v1[idx] == nil { // CLEAN:self-append-var-single`,
			`		return`,
			`	}`,
			`	v1 = append(v1, extra)`,
			`	_ = v1[idx].X`,
			``,
			`	// Variable index: repeated guard after deref + self-append.`,
			`	v2 := make([]*T, 2)`,
			`	if v2[idx] == nil { // CLEAN:self-append-var-first`,
			`		return`,
			`	}`,
			`	_ = v2[idx].X`,
			`	v2 = append(v2, extra)`,
			`	if v2[idx] == nil { // I:self-append-var-repeat`,
			`		return`,
			`	}`,
			`	_ = v2[idx].X`,
			``,
			`	// Variable index mutated after self-append still excluded.`,
			`	vMut := make([]*T, 2)`,
			`	if vMut[j] == nil { // I:self-append-var-mutated-idx`,
			`		return`,
			`	}`,
			`	vMut = append(vMut, extra)`,
			`	j++`,
			`	_ = vMut[j].X`,
			``,
			`	// Field-rooted slice: single guard & repeated guard across s.items = append(s.items, ...).`,
			`	sSingle := &Holder{items: make([]*T, 1)}`,
			`	if sSingle.items[0] == nil { // CLEAN:self-append-field-single`,
			`		return`,
			`	}`,
			`	sSingle.items = append(sSingle.items, extra)`,
			`	_ = sSingle.items[0].X`,
			``,
			`	if s.items[0] == nil { // CLEAN:self-append-field-first`,
			`		return`,
			`	}`,
			`	_ = s.items[0].X`,
			`	s.items = append(s.items, extra)`,
			`	if s.items[0] == nil { // I:self-append-field-repeat`,
			`		return`,
			`	}`,
			`	_ = s.items[0].X`,
			``,
			`	if s.items[idx] == nil { // CLEAN:self-append-field-var-first`,
			`		return`,
			`	}`,
			`	_ = s.items[idx].X`,
			`	s.items = append(s.items, extra)`,
			`	if s.items[idx] == nil { // I:self-append-field-var-repeat`,
			`		return`,
			`	}`,
			`	_ = s.items[idx].X`,
			``,
			`	// Loop self-append preserves evaluated element across back-edges.`,
			`	loopItems := make([]*T, 1)`,
			`	if loopItems[0] == nil { // CLEAN:self-append-loop-first`,
			`		return`,
			`	}`,
			`	_ = loopItems[0].X`,
			`	for _, e := range other {`,
			`		loopItems = append(loopItems, e)`,
			`	}`,
			`	if loopItems[0] == nil { // I:self-append-loop-repeat`,
			`		return`,
			`	}`,
			`	_ = loopItems[0].X`,
			``,
			`	// Reslice x = append(x[:0], ...) MUST NOT preserve x[0].`,
			`	resl := make([]*T, 1)`,
			`	if resl[0] == nil { // I:reslice-append-invalidates-single`,
			`		return`,
			`	}`,
			`	resl = append(resl[:0], extra)`,
			`	_ = resl[0].X`,
			``,
			`	// Non-self x = append(other, ...) MUST NOT preserve x[0].`,
			`	diff := make([]*T, 1)`,
			`	if diff[0] == nil { // I:other-append-invalidates-single`,
			`		return`,
			`	}`,
			`	diff = append(other, extra)`,
			`	_ = diff[0].X`,
			``,
			`	// Header must-equal link MUST break on self-append.`,
			`	hdr := make([]*T, 1)`,
			`	alias := hdr`,
			`	hdr = append(hdr, nil)`,
			`	alias[0] = &T{}`,
			`	if hdr[0] == nil { // E:header-eq-broken-on-self-append`,
			`		return`,
			`	}`,
			`	_ = hdr[0].X`,
			`}`,
			``,
			`func ShadowedAppendMustInvalidate(extra *T) {`,
			`	append := func(xs []*T, x *T) []*T { return []*T{x} }`,
			`	sh := make([]*T, 1)`,
			`	if sh[0] == nil { // I:shadowed-append-invalidates`,
			`		return`,
			`	}`,
			`	sh = append(sh, extra)`,
			`	_ = sh[0].X`,
			`}`,
			``,
			`func IndexedAndCapturedSelfAppend(grid [][]*T, extra *T) {`,
			`	if grid[0][0] == nil { // CLEAN:self-append-grid-first`,
			`		return`,
			`	}`,
			`	_ = grid[0][0].X`,
			`	grid[0] = append(grid[0], extra)`,
			`	if grid[0][0] == nil { // I:self-append-grid-repeat`,
			`		return`,
			`	}`,
			`	_ = grid[0][0].X`,
			``,
			`	capItems := make([]*T, 1)`,
			`	if capItems[0] == nil { // CLEAN:self-append-closure-first`,
			`		return`,
			`	}`,
			`	_ = capItems[0].X`,
			`	func() {`,
			`		capItems = append(capItems, extra)`,
			`	}()`,
			`	if capItems[0] == nil { // I:self-append-closure-repeat`,
			`		return`,
			`	}`,
			`	_ = capItems[0].X`,
			`}`,
		}
		assertMarkers(
			t,
			lines,
			[]string{
				"CLEAN:self-append-const-single",
				"CLEAN:self-append-const-first",
				"CLEAN:self-append-var-single",
				"CLEAN:self-append-var-first",
				"CLEAN:self-append-field-single",
				"CLEAN:self-append-field-first",
				"CLEAN:self-append-field-var-first",
				"CLEAN:self-append-loop-first",
				"CLEAN:self-append-grid-first",
				"CLEAN:self-append-closure-first",
				"E:header-eq-broken-on-self-append",
			},
			map[string]string{
				"I:self-append-const-repeat":          "already guarded by dominating nil check",
				"I:self-append-var-repeat":            "already guarded by dominating nil check",
				"I:self-append-var-mutated-idx":       "reassigned before dereference",
				"I:self-append-field-repeat":          "already guarded by dominating nil check",
				"I:self-append-field-var-repeat":      "already guarded by dominating nil check",
				"I:self-append-loop-repeat":           "already guarded by dominating nil check",
				"I:self-append-grid-repeat":           "already guarded by dominating nil check",
				"I:self-append-closure-repeat":        "already guarded by dominating nil check",
				"I:reslice-append-invalidates-single": "reassigned before dereference",
				"I:other-append-invalidates-single":   "reassigned before dereference",
				"I:shadowed-append-invalidates":       "reassigned before dereference",
			},
			[]string{
				"CLEAN:self-append-const-single",
				"CLEAN:self-append-const-first",
				"CLEAN:self-append-var-single",
				"CLEAN:self-append-var-first",
				"CLEAN:self-append-field-single",
				"CLEAN:self-append-field-first",
				"CLEAN:self-append-field-var-first",
				"CLEAN:self-append-loop-first",
				"CLEAN:self-append-grid-first",
				"CLEAN:self-append-closure-first",
			},
			nil,
		)
	})

	t.Run("3. clear(map) resets exact & undemoted aliases to Empty-init while leaving demoted/may-alias maps unchanged", func(t *testing.T) {
		lines := []string{
			`package opuspr11`,
			``,
			`import "sync"`,
			``,
			`type T struct{ X int }`,
			`type MapBox struct {`,
			`	mu  sync.Mutex`,
			`	sub *MapBox`,
			`	m1  map[string]*T`,
			`	m2  map[string]*T`,
			`}`,
			``,
			`func ClearMapForward(box *MapBox, k string, idx int) {`,
			`	m := map[string]*T{"init": nil}`,
			`	alias := m`,
			`	clear(m)`,
			`	m[k] = &T{}`,
			`	for _, v := range m {`,
			`		if v == nil { // I:clear-map-exact-emptyinit`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range alias {`,
			`		if v == nil { // I:clear-map-undemoted-alias-emptyinit`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// delete(m, k) contrast: does NOT reset remaining nil entries.`,
			`	md := map[string]*T{"a": nil, "b": nil}`,
			`	delete(md, "a")`,
			`	md[k] = &T{}`,
			`	for _, v := range md {`,
			`		if v == nil { // E:delete-map-retains-nilev`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// Demoted map alias contrast: left unchanged.`,
			`	box.m1 = map[string]*T{"a": nil}`,
			`	box.m2 = box.m1`,
			`	box.mu.Lock()`,
			`	clear(box.m1)`,
			`	box.m1[k] = &T{}`,
			`	for _, v := range box.m2 {`,
			`		if v == nil { // E:clear-map-demoted-alias-unchanged`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// May-alias map contrast: left unchanged.`,
			`	ms := []map[string]*T{{"a": nil}, {"b": nil}}`,
			`	clear(ms[idx])`,
			`	for _, v := range ms[0] {`,
			`		if v == nil { // E:clear-map-mayalias-unchanged`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// Demoted struct-pointer prefix map contrast: subAlias := box.sub; Lock(); clear(box.sub.m1).`,
			`	if box.sub == nil {`,
			`		return`,
			`	}`,
			`	box.sub.m1 = map[string]*T{"a": nil}`,
			`	subAlias := box.sub`,
			`	box.mu.Lock()`,
			`	clear(box.sub.m1)`,
			`	box.sub.m1[k] = &T{}`,
			`	for _, v := range subAlias.m1 {`,
			`		if v == nil { // E:clear-map-demoted-prefix-unchanged`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func ClearGenericMap[M ~map[string]*T](m M, k string) {`,
			`	m["init"] = nil`,
			`	clear(m)`,
			`	m[k] = &T{}`,
			`	for _, v := range m {`,
			`		if v == nil { // I:clear-generic-map-emptyinit`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			`func ClearMapPostGuard(box *MapBox, k string, idx int, flag bool, p1, p2, q1, q2 *T) {`,
			`	m := map[string]*T{"init": nil}`,
			`	alias := m`,
			`	if p1 == nil { // CLEAN:post-clear-map-exact`,
			`		return`,
			`	}`,
			`	if p2 == nil { // CLEAN:post-clear-map-alias`,
			`		return`,
			`	}`,
			`	clear(m)`,
			`	m[k] = &T{}`,
			`	for _, v := range m {`,
			`		if flag {`,
			`			p1 = v`,
			`		}`,
			`	}`,
			`	for _, v := range alias {`,
			`		if flag {`,
			`			p2 = v`,
			`		}`,
			`	}`,
			`	_ = p1.X`,
			`	_ = p2.X`,
			``,
			`	box.m1 = map[string]*T{"a": nil}`,
			`	box.m2 = box.m1`,
			`	if q1 == nil { // INV:post-clear-map-demoted`,
			`		return`,
			`	}`,
			`	box.mu.Lock()`,
			`	clear(box.m1)`,
			`	for _, v := range box.m2 {`,
			`		if flag {`,
			`			q1 = v`,
			`		}`,
			`	}`,
			`	_ = q1.X`,
			``,
			`	ms := []map[string]*T{{"a": nil}, {"b": nil}}`,
			`	if q2 == nil { // INV:post-clear-map-mayalias`,
			`		return`,
			`	}`,
			`	clear(ms[idx])`,
			`	for _, v := range ms[0] {`,
			`		if flag {`,
			`			q2 = v`,
			`		}`,
			`	}`,
			`	_ = q2.X`,
			`}`,
		}
		assertMarkers(
			t,
			lines,
			[]string{
				"E:delete-map-retains-nilev",
				"E:clear-map-demoted-alias-unchanged",
				"E:clear-map-mayalias-unchanged",
				"E:clear-map-demoted-prefix-unchanged",
			},
			map[string]string{
				"I:clear-map-exact-emptyinit":           "all-non-nil",
				"I:clear-map-undemoted-alias-emptyinit": "all-non-nil",
				"I:clear-generic-map-emptyinit":         "all-non-nil",
			},
			[]string{
				"CLEAN:post-clear-map-exact",
				"CLEAN:post-clear-map-alias",
			},
			[]string{
				"INV:post-clear-map-demoted",
				"INV:post-clear-map-mayalias",
			},
		)
	})

	t.Run("4. new([N]*T) zero-init nil-evidence & derivedBacking loop population", func(t *testing.T) {
		lines := []string{
			`package opuspr11`,
			``,
			`import "net/http"`,
			``,
			`type U struct{ X int }`,
			`func buildReq() *http.Request { return nil }`,
			``,
			`func NewArrayPtrAndDerivedBackingLoop(n int, other []*http.Request) {`,
			`	// 4a: new([N]*http.Request) sets elemsZeroNilEvidence = true, knownLen = N.`,
			`	arrPtr := new([2]*http.Request)`,
			`	if arrPtr[0] == nil { // E:new-arrptr-zero-slot0`,
			`		return`,
			`	}`,
			`	_ = arrPtr[0].Method`,
			``,
			`	for _, r := range new([2]*http.Request) {`,
			`		if r == nil { // E:new-arrptr-inline-range`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	for _, v := range new([0]*U) {`,
			`		if v == nil { // I:new-arrptr-zero-len`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			``,
			`	// Complete constant-index overwrite clears new([2]*http.Request) zero nil-evidence.`,
			`	filled := new([2]*http.Request)`,
			`	filled[0] = buildReq()`,
			`	filled[1] = buildReq()`,
			`	if filled[0] == nil { // I:new-arrptr-overwritten-len2`,
			`		return`,
			`	}`,
			`	_ = filled[0].Method`,
			``,
			`	// 4b: derivedBacking alias loop population clears parent elemsZeroNilEvidence.`,
			`	xs := make([]*http.Request, n)`,
			`	ys := xs[:]`,
			`	for i := range ys {`,
			`		ys[i] = buildReq()`,
			`	}`,
			`	if xs[0] == nil { // I:derived-backing-slice-populated`,
			`		return`,
			`	}`,
			`	_ = xs[0].Method`,
			``,
			`	// Combined 4a + 4b: new([3]*http.Request) populated via derivedBacking slice.`,
			`	ap := new([3]*http.Request)`,
			`	apSlice := ap[:]`,
			`	for i := range apSlice {`,
			`		apSlice[i] = buildReq()`,
			`	}`,
			`	if ap[0] == nil { // I:new-arrptr-derived-populated`,
			`		return`,
			`	}`,
			`	_ = ap[0].Method`,
			``,
			`	// Negative 4b: reassigning derivedBacking alias inside loop must NOT clear parent.`,
			`	xsReassign := make([]*http.Request, n)`,
			`	ysReassign := xsReassign[:]`,
			`	for i := range xsReassign {`,
			`		ysReassign = other`,
			`		ysReassign[i] = buildReq()`,
			`	}`,
			`	if xsReassign[0] == nil { // E:derived-backing-reassigned-not-cleared`,
			`		return`,
			`	}`,
			`	_ = xsReassign[0].Method`,
			`}`,
		}
		assertMarkers(
			t,
			lines,
			[]string{
				"E:new-arrptr-zero-slot0",
				"E:new-arrptr-inline-range",
				"E:derived-backing-reassigned-not-cleared",
			},
			map[string]string{
				"I:new-arrptr-zero-len":             "all-non-nil",
				"I:new-arrptr-overwritten-len2":     "trusted type",
				"I:derived-backing-slice-populated": "trusted type",
				"I:new-arrptr-derived-populated":    "trusted type",
			},
			nil,
			nil,
		)
	})
}
