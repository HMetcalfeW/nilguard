package corpus

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"go/version"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/cfg"
)

func TestRunGuardDeletionClosureAndRangeEdgeCases(t *testing.T) {
	t.Run("Go 1.22+ per-iteration range loop var inherits non-nil while closure-mutated var does not", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureloop\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closureloop

type User struct{ Name string }

func LoopInheritSafe(users []*User) {
	for _, u := range users {
		if u != nil {
			go func() {
				if u == nil {
					return
				}
				_ = u.Name
			}()
		}
	}
}

func ClosureWritesVarDisqualifies(u *User) string {
	if u != nil {
		mut := func() { u = nil }
		fn := func() string {
			if u == nil {
				return ""
			}
			return u.Name
		}
		mut()
		return fn()
	}
	return ""
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(closureloop): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Ineligible != 1 {
			t.Fatalf("closureloop report = %+v, want Total=1 Detected=1 Ineligible=1", rep)
		}
		if rep.IneligibleGuards[0].Reason != "inherited non-nil from enclosing scope" {
			t.Errorf("IneligibleGuards[0].Reason = %q, want inherited non-nil from enclosing scope", rep.IneligibleGuards[0].Reason)
		}
	})

	t.Run("index variable mutation invalidates guarded index path", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/idxmut\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package idxmut

type User struct{ Name string }

func GuardAfterIndexInc(items []*User, i int) string {
	if items[i] == nil {
		return ""
	}
	i++
	if items[i] == nil {
		return ""
	}
	return items[i].Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(idxmut): %v", err)
		}
		// First guard is invalidated by `i++` before any deref (ineligible);
		// second guard is NOT marked redundant because `i++` cleared items[i]'s guard fact.
		if len(targets) != 1 || targets[0].site.Line != 10 {
			t.Fatalf("targets = %+v, want single eligible guard at line 10", targets)
		}
		if len(ineligible) != 1 || ineligible[0].Site.Line != 6 {
			t.Fatalf("ineligible = %+v, want single ineligible guard at line 6", ineligible)
		}
	})
}

func TestImplicitAddrTakenClosureOrderLoopBackEdgeAndSinglePropagation(t *testing.T) {
	t.Run("Finding 4: implicit (&x).M() calls, method values, and errors.As exemption", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/addrhelpers\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package addrhelpers

import "errors"

type DB struct{ X int }

type Config struct{ DB *DB }

func (c *Config) Load() { c.DB = nil }

type MyMap map[string]int

func (m *MyMap) Reset() { *m = nil }

type MyErr struct{ Msg string }

func (e *MyErr) Error() string { return e.Msg }

var pkgMap = make(MyMap)
var pkgErr = &MyErr{Msg: "pkg-init"}

func resetPkgMap() { pkgMap.Reset() }

func checkPkgErr(err error) bool { return errors.As(err, &pkgErr) }

func IneligiblePkgErrExemptFromErrorsAs(err error) string {
	_ = checkPkgErr(err)
	if pkgErr == nil {
		return ""
	}
	return pkgErr.Msg
}

func PostGuardImplicitAddrInvalidates(cfg Config) int {
	if cfg.DB == nil {
		return 0
	}
	cfg.Load()
	return cfg.DB.X
}

func ImplicitAddrClearsPriorGuard(cfg Config) int {
	if cfg.DB == nil {
		return 0
	}
	cfg.Load()
	if cfg.DB == nil {
		return 0
	}
	return cfg.DB.X
}

func ImplicitMethodCallBlocksClosureInherit() {
	m := make(MyMap)
	m.Reset()
	fn := func() {
		if m == nil {
			return
		}
		m["k"] = 1
	}
	fn()
}

func ImplicitMethodValueBlocksClosureInherit() {
	m := make(MyMap)
	reset := m.Reset
	fn := func() {
		if m == nil {
			return
		}
		m["k"] = 1
	}
	reset()
	fn()
}

func PkgVarPrunedByImplicitAddr() {
	resetPkgMap()
	if pkgMap == nil {
		return
	}
	pkgMap["k"] = 1
}

func ErrorsAsExemptFromAddrTakenAllowsClosureInherit(err error) {
	var t *MyErr
	if !errors.As(err, &t) {
		return
	}
	go func() {
		if t == nil {
			return
		}
		_ = t.Msg
	}()
}

func ErrorsAsAfterClosureStillBlocksInherit(err error) {
	t := &MyErr{Msg: "init"}
	fn := func() {
		if t == nil {
			return
		}
		_ = t.Msg
	}
	_ = errors.As(err, &t)
	fn()
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(addrhelpers): %v", err)
		}
		// Eligible:
		// - PostGuardImplicitAddrInvalidates (cfg.DB, hasPostInvalidation=true!)
		// - ImplicitAddrClearsPriorGuard (first cfg.DB hasPostInvalidation=true, second cfg.DB eligible!)
		//   Wait: in ImplicitAddrClearsPriorGuard, first cfg.DB is followed by `if cfg.DB == nil` before deref,
		//   so first cfg.DB is ineligible ("redundant before subsequent nil check") and second cfg.DB is eligible!
		// - ImplicitMethodCallBlocksClosureInherit (m)
		// - ImplicitMethodValueBlocksClosureInherit (m)
		// - PkgVarPrunedByImplicitAddr (pkgMap)
		// - ErrorsAsAfterClosureStillBlocksInherit (t)
		// Total eligible = 6.
		// Ineligible:
		// - ImplicitAddrClearsPriorGuard first cfg.DB ("redundant before subsequent nil check")
		// - ErrorsAsExemptFromAddrTakenAllowsClosureInherit inner t ("inherited non-nil from enclosing scope")
		if len(targets) != 6 {
			t.Fatalf("addrhelpers targets len=%d, want 6; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		foundPostGuardCfgDB := false
		for _, gt := range targets {
			if gt.site.Pointer == "cfg.DB" && gt.allPostUsesInvalidated() {
				foundPostGuardCfgDB = true
			}
		}
		if !foundPostGuardCfgDB {
			t.Errorf("expected PostGuardImplicitAddrInvalidates cfg.DB with allPostUsesInvalidated=true in targets; got=%+v", targets)
		}

		foundErrorsAsInherit := false
		foundPkgErrNonNil := false
		for _, ig := range ineligible {
			if ig.Site.Pointer == "t" && ig.Reason == "inherited non-nil from enclosing scope" {
				foundErrorsAsInherit = true
			}
			if ig.Site.Pointer == "pkgErr" && strings.Contains(ig.Reason, "non-nil package var") {
				foundPkgErrNonNil = true
			}
		}
		if !foundErrorsAsInherit {
			t.Errorf("expected ErrorsAsExemptFromAddrTakenAllowsClosureInherit inner t to be ineligible via closure inheritance; got=%+v", ineligible)
		}
		if !foundPkgErrNonNil {
			t.Errorf("expected pkgErr passed to errors.As to remain non-nil package var; got=%+v", ineligible)
		}

		// Verify cfg.Load() baseline NG004 becomes Ineligible ("already reported in baseline"), NOT BaselineConflict!
		cfgDBOnlyDir := t.TempDir()
		writeTestFile(t, filepath.Join(cfgDBOnlyDir, "go.mod"), "module example.com/cfgload\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(cfgDBOnlyDir, "sample.go"), `package cfgload

type DB struct{ X int }
type Config struct{ DB *DB }
func (c *Config) Load() { c.DB = nil }

func Use(cfg Config) int {
	if cfg.DB == nil {
		return 0
	}
	cfg.Load()
	return cfg.DB.X
}
`)
		baselineReporter := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "mock_cfgload",
				Doc:  "reports baseline NG004 at line 12 col 9 for cfg.DB",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(12) + 8, // `cfg.DB.X` at col 9 (`\treturn ` = 8 bytes)
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "cfg.DB" guard invalidated by implicit address-take`,
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(cfgDBOnlyDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, baselineReporter)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(cfgload): %v", err)
		}
		if rep.TotalGuards != 0 || rep.BaselineConflicts != 0 || rep.Ineligible != 1 {
			t.Fatalf("cfgload report = Total:%d Conflicts:%d Ineligible:%d; ineligible=%+v",
				rep.TotalGuards, rep.BaselineConflicts, rep.Ineligible, rep.IneligibleGuards)
		}
		if rep.IneligibleGuards[0].Reason != "already reported in baseline" {
			t.Errorf("cfgload ineligible reason = %q, want already reported in baseline", rep.IneligibleGuards[0].Reason)
		}
	})

	t.Run("Finding 5: closure write ordering uses statement End() and preserves sync IIFE inheritance", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureend\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closureend

type S struct{ X int }

func wrap(fn func()) *S {
	fn()
	return nil
}

func EligibleAssignEndAfterClosure() {
	srv := &S{X: 1}
	srv = wrap(func() {
		if srv == nil {
			return
		}
		_ = srv.X
	})
	_ = srv
}

func IneligibleSyncIIFENotBlockedByLaterWrite(s *S) {
	if s == nil {
		return
	}
	func() {
		if s == nil {
			return
		}
		_ = s.X
	}()
	s = nil
	_ = s
}

func EligibleDeferBlockedByLaterWrite(s *S) {
	if s == nil {
		return
	}
	defer func() {
		if s == nil {
			return
		}
		_ = s.X
	}()
	s = nil
	_ = s
}

func EligibleGoBlockedByLaterWrite(s *S) {
	if s == nil {
		return
	}
	go func() {
		if s == nil {
			return
		}
		_ = s.X
	}()
	s = nil
	_ = s
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(closureend): %v", err)
		}
		// Eligible:
		// - EligibleAssignEndAfterClosure inner srv (line 13)
		// - EligibleDeferBlockedByLaterWrite inner s (line 40)
		// - EligibleGoBlockedByLaterWrite inner s (line 54)
		// Ineligible:
		// - IneligibleSyncIIFENotBlockedByLaterWrite outer s (line 22, "subsequent dereference independently nil-guarded")
		// - IneligibleSyncIIFENotBlockedByLaterWrite inner s (line 26, "inherited non-nil from enclosing scope")
		// Unsupported:
		// - Outer `if s == nil` in EligibleDeferBlockedByLaterWrite (line 36) and EligibleGoBlockedByLaterWrite (line 50)
		//   fail closure inheritance due to later `s = nil` -> non-inheritable-closure-only-deref (2).
		if len(targets) != 3 {
			t.Fatalf("closureend targets len=%d, want 3; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		if len(ineligible) != 2 ||
			ineligible[0].Reason != "subsequent dereference independently nil-guarded" ||
			ineligible[1].Reason != "inherited non-nil from enclosing scope" {
			t.Fatalf("closureend ineligible = %+v, want outer independently nil-guarded + inner inherited non-nil", ineligible)
		}
		if unsupported["non-inheritable-closure-only-deref"] != 2 {
			t.Fatalf("closureend unsupported = %v, want non-inheritable-closure-only-deref=2", unsupported)
		}
	})

	t.Run("Findings 6 & 7: loop back-edge invalidation and single propagating post-guard use", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/backedge\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package backedge

import "errors"

type Node struct {
	Val  int
	Next *Node
}

type User struct {
	Name  string
	Other string
}

type Box struct{ User *User }

type MyErr struct{ Msg string }

func (e *MyErr) Error() string { return e.Msg }

func decode(dst **User) { _ = dst }

func LoopBackEdgeInvalidates(n *Node, k int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for i := 0; i < k; i++ {
		sum += n.Val
		n = n.Next
	}
	return sum
}

func PostLoopWriteDoesNotInvalidateLoopUse(n *Node, k int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for i := 0; i < k; i++ {
		sum += n.Val
	}
	n = n.Next
	return sum
}

func SameExprPropagatingDerefs(u *User) string {
	if u == nil {
		return ""
	}
	decode(&u)
	return u.Name + u.Other
}

func RangeLoopBackEdgeInvalidates(n, next *Node, xs []int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for _, x := range xs {
		sum += n.Val + x
		n = next
	}
	return sum
}

func PostGuardMapDeleteFieldAliasAndSliceInvalidations(
	m map[string]*User,
	a, b *Box,
	items []*User,
	i, j int,
	t *MyErr,
	err error,
) string {
	if a == nil || b == nil {
		return ""
	}
	if m["a"] == nil {
		return ""
	}
	delete(m, "a")
	_ = m["a"].Name

	if a.User == nil {
		return ""
	}
	b.User = nil
	_ = a.User.Name

	if items[i] == nil {
		return ""
	}
	items[j] = nil
	_ = items[i].Name

	if t == nil {
		return ""
	}
	_ = errors.As(err, &t)
	return t.Msg
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(backedge): %v", err)
		}
		if len(targets) != 8 {
			t.Fatalf("backedge targets len=%d, want 8; got=%+v", len(targets), targets)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		if !byLine[24].allPostUsesInvalidated() {
			t.Errorf("LoopBackEdgeInvalidates (line 24) allPostUsesInvalidated=false, want true")
		}
		if byLine[36].allPostUsesInvalidated() {
			t.Errorf("PostLoopWriteDoesNotInvalidateLoopUse (line 36) allPostUsesInvalidated=true, want false")
		}
		if !byLine[48].allPostUsesInvalidated() || len(byLine[48].postUses) != 1 {
			t.Errorf("SameExprPropagatingDerefs (line 48) allPostUsesInvalidated=%v postUses=%+v, want true and len 1",
				byLine[48].allPostUsesInvalidated(), byLine[48].postUses)
		}
		if !byLine[56].allPostUsesInvalidated() {
			t.Errorf("RangeLoopBackEdgeInvalidates (line 56) allPostUsesInvalidated=false, want true")
		}
		if !byLine[78].allPostUsesInvalidated() {
			t.Errorf("map delete m[\"a\"] (line 78) allPostUsesInvalidated=false, want true")
		}
		if !byLine[84].allPostUsesInvalidated() {
			t.Errorf("aliased field b.User=nil (line 84) allPostUsesInvalidated=false, want true")
		}
		if !byLine[90].allPostUsesInvalidated() {
			t.Errorf("slice elem items[j]=nil (line 90) allPostUsesInvalidated=false, want true")
		}
		if byLine[96].allPostUsesInvalidated() {
			t.Errorf("exempted errors.As(err, &t) (line 96) allPostUsesInvalidated=true, want false")
		}

		// End-to-end check on isolated package: when baseline reports NG004 at loop back-edge
		// and first propagating expr use ONLY, both become Ineligible ("already reported in baseline")
		// with BaselineConflicts == 0!
		e2eDir := t.TempDir()
		writeTestFile(t, filepath.Join(e2eDir, "go.mod"), "module example.com/backedgee2e\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(e2eDir, "sample.go"), `package backedgee2e

type Node struct {
	Val  int
	Next *Node
}

type User struct {
	Name  string
	Other string
}

func decode(dst **User) { _ = dst }

func LoopBackEdgeInvalidates(n *Node, k int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for i := 0; i < k; i++ {
		sum += n.Val
		n = n.Next
	}
	return sum
}

func PostLoopWriteDoesNotInvalidateLoopUse(n *Node, k int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for i := 0; i < k; i++ {
		sum += n.Val
	}
	n = n.Next
	return sum
}

func SameExprPropagatingDerefs(u *User) string {
	if u == nil {
		return ""
	}
	decode(&u)
	return u.Name + u.Other
}
`)
		mockFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "mock_backedge",
				Doc:  "reports baseline NG004 at loop back-edge and first propagating expr use",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 21: `\t\tsum += n.Val` -> col 10 (offset 9)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(21) + 9,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "n" guard invalidated on loop back-edge`,
						})
						// Line 44: `\treturn u.Name + u.Other` -> u.Name at col 9 (offset 8); u.Other suppressed by Policy §5!
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(44) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" guard invalidated by decode(&u)`,
						})
						// Line 28 deleted -> line 33 `\t\tsum += n.Val` (col 10) newly exposed!
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok || tf.Line(ifStmt.Pos()) != 28 {
								return true
							}
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(33) + 9,
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `pointer "n" is unguarded`,
								})
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(e2eDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, mockFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(backedgee2e): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.BaselineConflicts != 0 || rep.Ineligible != 2 || rep.Errors != 0 {
			t.Fatalf("backedgee2e report = Total:%d Detected:%d Conflicts:%d Ineligible:%d Errors:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.BaselineConflicts, rep.Ineligible, rep.Errors, rep.Results, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "already reported in baseline" {
				t.Errorf("backedgee2e ineligible reason = %q, want already reported in baseline", ig.Reason)
			}
		}
	})
}

func TestClosureAdmissionSelectBreaksFlowRHSAndPolicyAlignment(t *testing.T) {
	t.Run("Finding 1: inheritable closure-capture outer guards are admitted and detected", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureadmit\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closureadmit

type User struct{ X int }
type Req struct{ User *User }

func EligibleGoClosure(p *User) {
	if p == nil {
		return
	}
	go func() {
		_ = p.X
	}()
}

func EligibleDeferClosure(p *User) {
	if p == nil {
		return
	}
	defer func() {
		_ = p.X
	}()
}

func EligibleStoredClosure(p *User) func() int {
	if p == nil {
		return nil
	}
	return func() int {
		return p.X
	}
}

func EligibleSyncIIFE(p *User) {
	if p == nil {
		return
	}
	func() {
		_ = p.X
		p = nil
	}()
}

func EligibleCopyMediatedGoClosure(req *Req) {
	if req == nil {
		return
	}
	if req.User == nil {
		return
	}
	u := req.User
	go func() {
		_ = u.X
	}()
}

func UnsupportedCompoundPathClosure(req *Req) func() int {
	if req == nil {
		return nil
	}
	if req.User == nil {
		return nil
	}
	return func() int {
		return req.User.X
	}
}

func UnsupportedMutatedClosure(p *User) func() int {
	if p == nil {
		return nil
	}
	fn := func() int {
		return p.X
	}
	p = nil
	return fn
}

func UnsupportedAddrTakenClosure(p *User) func() int {
	if p == nil {
		return nil
	}
	_ = &p
	return func() int {
		return p.X
	}
}

func IneligibleClosureIndependentlyGuarded(p *User) {
	if p == nil {
		return
	}
	go func() {
		if p == nil {
			return
		}
		_ = p.X
	}()
}
`)
		// End-to-end with flow-aware analyzer (newTestFlowAnalyzer).
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closureadmit, flow): %v", err)
		}
		// Eligible: EligibleGoClosure(p), EligibleDeferClosure(p), EligibleStoredClosure(p),
		// EligibleSyncIIFE(p), EligibleCopyMediatedGoClosure(req, req.User),
		// UnsupportedCompoundPathClosure(req) = 7.
		//Wait: check UnsupportedCompoundPathClosure(req): `req.User` is in `if req.User == nil` -> direct use of `req` -> Eligible!
		if rep.TotalGuards != 7 || rep.Detected != 7 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("closureadmit flow report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v; ineligible=%+v; unsupported=%v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
		}
		if rep.UnsupportedByReason["non-inheritable-closure-only-deref"] != 3 {
			t.Errorf("closureadmit unsupported[non-inheritable-closure-only-deref] = %d, want 3 (all=%v)",
				rep.UnsupportedByReason["non-inheritable-closure-only-deref"], rep.UnsupportedByReason)
		}
		if rep.Ineligible != 2 {
			t.Errorf("closureadmit Ineligible = %d, want 2 (outer independently guarded + inner inherited non-nil); got=%+v",
				rep.Ineligible, rep.IneligibleGuards)
		}

		// Independent hand-written oracle verifying go/defer/stored/IIFE/copy closure matching.
		type rule struct {
			guardLine int
			diagLine  int
			diagCol   int
			target    string
		}
		rules := []rule{
			{guardLine: 7, diagLine: 11, diagCol: 7, target: "p"},
			{guardLine: 16, diagLine: 20, diagCol: 7, target: "p"},
			{guardLine: 25, diagLine: 29, diagCol: 10, target: "p"},
			{guardLine: 34, diagLine: 38, diagCol: 7, target: "p"},
			{guardLine: 44, diagLine: 47, diagCol: 5, target: "req"},
			{guardLine: 47, diagLine: 52, diagCol: 7, target: "u"},
			{guardLine: 57, diagLine: 60, diagCol: 5, target: "req"},
		}
		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "closure_oracle",
				Doc:  "independent closure-capture oracle",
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
						for _, r := range rules {
							if mutated[r.guardLine] {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  fmt.Sprintf("unguarded deref of %q", r.target),
								})
							}
						}
					}
					return nil, nil
				},
			}, nil
		}
		oracleRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closureadmit, oracle): %v", err)
		}
		if oracleRep.TotalGuards != 7 || oracleRep.Detected != 7 || oracleRep.Missed != 0 || oracleRep.BaselineConflicts != 0 || oracleRep.Errors != 0 {
			t.Fatalf("closureadmit oracle = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v",
				oracleRep.TotalGuards, oracleRep.Detected, oracleRep.Missed, oracleRep.BaselineConflicts, oracleRep.Errors, oracleRep.Results)
		}

		// Closure-level //nolint:nilguard suppression respected when DisableNoLint == false.
		nlDir := t.TempDir()
		writeTestFile(t, filepath.Join(nlDir, "go.mod"), "module example.com/closurenl\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(nlDir, "sample.go"), `package closurenl

type User struct{ X int }

func SuppressedClosureUse(p *User) {
	if p == nil {
		return
	}
	go func() {
		_ = p.X //nolint:nilguard
	}()
}
`)
		nlOffRep, err := runGuardDeletionPackages(nlDir, []string{"./..."}, nilguard.Config{DisableNoLint: false}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closurenl, DisableNoLint=false): %v", err)
		}
		if nlOffRep.TotalGuards != 0 || nlOffRep.Ineligible != 1 || nlOffRep.IneligibleGuards[0].Reason != "suppressed by nolint" {
			t.Fatalf("closurenl DisableNoLint=false = %+v, want Total=0 Ineligible=1 (suppressed by nolint)", nlOffRep)
		}
		nlOnRep, err := runGuardDeletionPackages(nlDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closurenl, DisableNoLint=true): %v", err)
		}
		if nlOnRep.TotalGuards != 1 || nlOnRep.Detected != 1 || nlOnRep.Missed != 0 {
			t.Fatalf("closurenl DisableNoLint=true = %+v, want Total=1 Detected=1", nlOnRep)
		}
	})

	t.Run("Finding 2: select CommClause break handling and goto untracked-control-flow invariant", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/selectbreak\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package selectbreak

type User struct{ X int }

func next() *User { return &User{X: 1} }

func SelectBreakReassignNonNil(a, b <-chan struct{}, done bool, u *User) int {
	if u == nil {
		return 0
	}
	select {
	case <-a:
		if done {
			break
		}
		u = &User{}
	case <-b:
		u = &User{}
	}
	return u.X
}

func SelectBreakReassignUnknown(a, b <-chan struct{}, done bool, u *User) int {
	if u == nil {
		return 0
	}
	select {
	case <-a:
		if done {
			break
		}
		u = next()
	case <-b:
		u = next()
	}
	return u.X
}

func GotoPastReturn(cond bool, u *User) int {
	if u == nil {
		return 0
	}
	if cond {
		goto use
	}
	return 0
use:
	return u.X
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(selectbreak): %v", err)
		}
		if len(targets) != 2 {
			t.Fatalf("selectbreak targets len=%d, want 2; targets=%+v; ineligible=%+v; unsupported=%v", len(targets), targets, ineligible, unsupported)
		}
		if len(ineligible) != 0 {
			t.Fatalf("selectbreak ineligible = %+v, want empty (goto-past-return must be Unsupported, not Ineligible)", ineligible)
		}
		if unsupported["untracked-control-flow"] != 1 {
			t.Fatalf("selectbreak unsupported = %v, want untracked-control-flow=1", unsupported)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// SelectBreakReassignNonNil (line 8): postUse at line 20 must have invalidated == false.
		if gt := byLine[8]; len(gt.postUses) != 1 || gt.postUses[0].invalidated {
			t.Errorf("SelectBreakReassignNonNil postUses = %+v, want 1 clean (invalidated=false) use", gt.postUses)
		}
		// SelectBreakReassignUnknown (line 24): postUse at line 36 must have invalidated == true.
		if gt := byLine[24]; len(gt.postUses) != 1 || !gt.postUses[0].invalidated {
			t.Errorf("SelectBreakReassignUnknown postUses = %+v, want 1 invalidated=true use", gt.postUses)
		}

		// End-to-end with flow-aware analyzer:
		// - SelectBreakReassignNonNil is Eligible & Detected (0 conflicts);
		// - SelectBreakReassignUnknown is already reported in baseline (invalidated=true -> Ineligible, 0 conflicts!).
		flowRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(selectbreak, flow): %v", err)
		}
		if flowRep.TotalGuards != 1 || flowRep.Detected != 1 || flowRep.Missed != 0 || flowRep.BaselineConflicts != 0 || flowRep.Errors != 0 {
			t.Fatalf("selectbreak flow report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v; ineligible=%+v",
				flowRep.TotalGuards, flowRep.Detected, flowRep.Missed, flowRep.BaselineConflicts, flowRep.Errors, flowRep.Results, flowRep.IneligibleGuards)
		}
		if flowRep.Ineligible != 1 || flowRep.IneligibleGuards[0].Reason != "already reported in baseline" {
			t.Errorf("selectbreak flow ineligible = %+v, want SelectBreakReassignUnknown already reported in baseline", flowRep.IneligibleGuards)
		}

		// Unit check: hasSwitchBreak handles *ast.CommClause (unlabeled break, nested loop break, labeled break).
		selWithBreak := &ast.BlockStmt{
			List: []ast.Stmt{
				&ast.CommClause{Body: []ast.Stmt{&ast.BranchStmt{Tok: token.BREAK}}},
			},
		}
		if !hasSwitchBreak(selWithBreak) {
			t.Errorf("hasSwitchBreak(select with unlabeled break) = false, want true")
		}
		selNestedLoopBreak := &ast.BlockStmt{
			List: []ast.Stmt{
				&ast.CommClause{Body: []ast.Stmt{
					&ast.ForStmt{Body: &ast.BlockStmt{List: []ast.Stmt{&ast.BranchStmt{Tok: token.BREAK}}}},
				}},
			},
		}
		if hasSwitchBreak(selNestedLoopBreak) {
			t.Errorf("hasSwitchBreak(select with nested loop unlabeled break) = true, want false")
		}
		selLabeledInnerBreak := &ast.BlockStmt{
			List: []ast.Stmt{
				&ast.CommClause{Body: []ast.Stmt{
					&ast.ForStmt{Body: &ast.BlockStmt{List: []ast.Stmt{&ast.BranchStmt{Tok: token.BREAK, Label: &ast.Ident{Name: "outer"}}}}},
				}},
			},
		}
		if !hasSwitchBreak(selLabeledInnerBreak) {
			t.Errorf("hasSwitchBreak(select with labeled break inside loop) = false, want true")
		}
	})

	t.Run("Finding 3: flow-proven RHS non-nil preserves clean state and flags BaselineConflict on faulty baseline", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/flowrhs\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package flowrhs

type Node struct {
	Val  int
	Next *Node
}

type User struct{ Name string }

func ForNextNonNil(n *Node) int {
	if n == nil {
		return 0
	}
	for n.Next != nil {
		n = n.Next
	}
	return n.Val
}

func IfAltNonNil(u, alt *User) string {
	if u == nil {
		return ""
	}
	if alt != nil {
		u = alt
	}
	return u.Name
}

func ForOtherNonNil(n, other *Node) int {
	if n == nil {
		return 0
	}
	for other != nil {
		_ = n.Val
		n = other
		other = other.Next
	}
	return n.Val
}

func ControlUnprovenAlt(flag bool, u, alt *User) string {
	if u == nil {
		return ""
	}
	if flag {
		u = alt
	}
	return u.Name
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(flowrhs): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		for _, tc := range []struct {
			name            string
			line            int
			wantInvalidated bool
		}{
			{"ForNextNonNil", 11, false},
			{"IfAltNonNil", 21, false},
			{"ForOtherNonNil", 31, false},
			{"ControlUnprovenAlt", 43, true},
		} {
			gt, ok := byLine[tc.line]
			if !ok || len(gt.postUses) == 0 {
				t.Fatalf("%s (line %d) missing target/postUses; targets=%+v", tc.name, tc.line, targets)
			}
			for _, u := range gt.postUses {
				if u.invalidated != tc.wantInvalidated {
					t.Errorf("%s (line %d) postUse %+v invalidated=%v, want %v", tc.name, tc.line, u, u.invalidated, tc.wantInvalidated)
				}
			}
		}

		// Faulty baseline reporting every post-use triggers BaselineConflict for all 3 flow-proven cases
		// and NOT for ControlUnprovenAlt.
		reportLines := map[int]string{
			14: "n", // for n.Next != nil
			27: "u", // return u.Name (IfAltNonNil)
			35: "n", // _ = n.Val (ForOtherNonNil)
			39: "n", // return n.Val (ForOtherNonNil)
			49: "u", // return u.Name (ControlUnprovenAlt)
		}
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_flowrhs",
				Doc:  "reports false baseline findings on flow-proven non-nil reassignments",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						ast.Inspect(f, func(n ast.Node) bool {
							sel, ok := n.(*ast.SelectorExpr)
							if !ok {
								return true
							}
							line := tf.Line(sel.Pos())
							if tgt, want := reportLines[line]; want {
								if id, isID := sel.X.(*ast.Ident); isID && id.Name == tgt {
									pass.Report(analysis.Diagnostic{
										Pos:      sel.Pos(),
										Category: nilguard.CategoryIncompleteGuard,
										Message:  fmt.Sprintf("falsely invalidated %q", tgt),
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
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(flowrhs, faulty): %v", err)
		}
		if rep.BaselineConflicts != 3 {
			t.Fatalf("flowrhs BaselineConflicts = %d, want 3 (ForNextNonNil, IfAltNonNil, ForOtherNonNil); results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		if rep.Ineligible != 1 || rep.IneligibleGuards[0].Site.Line != 43 || rep.IneligibleGuards[0].Reason != "already reported in baseline" {
			t.Errorf("flowrhs IneligibleGuards = %+v, want ControlUnprovenAlt (line 43) already reported in baseline", rep.IneligibleGuards)
		}
	})

	t.Run("Finding 4: loopBackEdgeSim handles SelectStmt CommClause and continue merges", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/loopselect\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package loopselect

type Node struct {
	Val  int
	Next *Node
}

func SelectContinueInvalidatesBackEdge(a <-chan struct{}, n *Node) {
	if n == nil {
		return
	}
	for {
		_ = n.Val
		select {
		case <-a:
			n = n.Next
			continue
		default:
		}
		n = n.Next
		if n == nil {
			return
		}
	}
}

func SwitchBreakAndContinueInvalidatesBackEdge(kind int, done bool, n *Node) {
	if n == nil {
		return
	}
	for {
		_ = n.Val
		switch kind {
		case 1:
			n = n.Next
			continue
		case 2:
			if done {
				break
			}
			n = &Node{}
		}
		n = n.Next
		if n == nil {
			return
		}
	}
}

func SelectContinueGuardedStaysClean(a <-chan struct{}, n *Node) {
	if n == nil {
		return
	}
	for {
		_ = n.Val
		select {
		case <-a:
			n = n.Next
			if n == nil {
				return
			}
			continue
		default:
		}
		n = n.Next
		if n == nil {
			return
		}
	}
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(loopselect): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		for _, tc := range []struct {
			name            string
			line            int
			wantInvalidated bool
		}{
			{"SelectContinueInvalidatesBackEdge", 9, true},
			{"SwitchBreakAndContinueInvalidatesBackEdge", 28, true},
			{"SelectContinueGuardedStaysClean", 51, false},
		} {
			gt, ok := byLine[tc.line]
			if !ok || len(gt.postUses) != 1 {
				t.Fatalf("%s (line %d) missing target/postUse; targets=%+v", tc.name, tc.line, targets)
			}
			if gt.postUses[0].invalidated != tc.wantInvalidated {
				t.Errorf("%s (line %d) invalidated=%v, want %v", tc.name, tc.line, gt.postUses[0].invalidated, tc.wantInvalidated)
			}
		}

		// Baseline reporting `_ = n.Val` on all 3 loops:
		// - first 2 are legitimately invalidated -> Ineligible (0 BaselineConflicts);
		// - third is clean -> BaselineConflict == 1!
		baselineFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "loopselect_baseline",
				Doc:  "reports n.Val on all three loop fixtures",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							if sel, ok := n.(*ast.SelectorExpr); ok && sel.Sel.Name == "Val" {
								pass.Report(analysis.Diagnostic{
									Pos:      sel.Pos(),
									Category: nilguard.CategoryIncompleteGuard,
									Message:  `pointer "n" invalidated across loop back-edge`,
								})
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
			t.Fatalf("runGuardDeletionPackages(loopselect, baseline): %v", err)
		}
		// Baseline reporting `_ = n.Val` on all 3 loops:
		// - first 2 pre-loop guards are legitimately invalidated -> Ineligible (already reported in baseline),
		//   and their tail guards (lines 21, 44) are non-dominating (bypassed by unguarded continue) -> Ineligible = 4;
		// - third (SelectContinueGuardedStaysClean) has 3 clean dominating guards (lines 51, 59, 66) -> BaselineConflicts == 3!
		if rep.BaselineConflicts != 3 {
			t.Fatalf("loopselect BaselineConflicts = %d, want 3 (all 3 clean guards in SelectContinueGuardedStaysClean); results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		if rep.Ineligible != 4 {
			t.Errorf("loopselect Ineligible = %d, want 4 (2 invalidated pre-loop + 2 non-dominating tail guards); got=%+v",
				rep.Ineligible, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 5: closure entry state (sync IIFE, defer vs sync stored, defer named results)", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closurepolicy\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closurepolicy

import "errors"

type Conn struct{ X int }

func (c *Conn) Close() {}
func register(fn func()) { _ = fn }

// (a) Sync IIFE writing captured p enters with call-site non-nil fact.
func SyncIIFESelfWrite(p *Conn) {
	if p == nil {
		return
	}
	func() {
		if p == nil { // line 16: Ineligible (inherited non-nil from enclosing scope)
			return
		}
		_ = p.X
		p = nil
		if p == nil { // line 21: Eligible (after self-write p = nil)
			return
		}
		_ = p.X
	}()
}

// (b) Defer closure write does NOT disqualify non-escaping sync stored closure,
//     but DOES disqualify go, escaping stored, and sibling defer closures.
func DeferWriteExemptsSyncStored() {
	c := &Conn{X: 1}
	defer func() { c = nil }()
	g := func() {
		if c == nil { // line 34: Ineligible (inherited non-nil)
			return
		}
		_ = c.X
	}
	g()
}

func StoredDeferWriteExemptsSyncStored() {
	c := &Conn{X: 1}
	cleanup := func() { c = nil }
	defer cleanup()
	g := func() {
		if c == nil { // line 47: Ineligible (inherited non-nil)
			return
		}
		_ = c.X
	}
	g()
}

func DeferWriteDisqualifiesGo() {
	c := &Conn{X: 1}
	defer func() { c = nil }()
	go func() {
		if c == nil { // line 59: Eligible
			return
		}
		_ = c.X
	}()
}

func DeferWriteDisqualifiesEscapingStored() {
	c := &Conn{X: 1}
	defer func() { c = nil }()
	g := func() {
		if c == nil { // line 70: Eligible
			return
		}
		_ = c.X
	}
	register(g)
}

func DeferWriteDisqualifiesSiblingDefer() {
	c := &Conn{X: 1}
	defer func() { c = nil }()
	defer func() {
		if c == nil { // line 82: Eligible
			return
		}
		_ = c.X
	}()
}

func GoWriteDisqualifiesSyncStored() {
	c := &Conn{X: 1}
	go func() { c = nil }()
	g := func() {
		if c == nil { // line 93: Eligible
			return
		}
		_ = c.X
	}
	g()
}

// (c) Inline defer named result with return nil, err under err == nil -> Unsupported.
func InlineDeferNamedResultErrBranch(bad bool) (c *Conn, err error) {
	c = &Conn{X: 1}
	defer func() {
		if err == nil {
			if c == nil { // line 106: Unsupported[defer-named-result]
				return
			}
			c.Close()
		}
	}()
	if bad {
		return nil, errors.New("bad")
	}
	return c, nil
}

// (d) Stored defer cleanup() (and aliased defer) on named result -> Unsupported;
//     naked-return-only stored defer stays Ineligible (inherited non-nil).
func StoredDeferNamedResult() (c *Conn, err error) {
	c = &Conn{X: 1}
	cleanup := func() {
		if c == nil { // line 123: Unsupported[defer-named-result]
			return
		}
		c.Close()
	}
	defer cleanup()
	return c, nil
}

func AliasedStoredDeferNamedResult() (c *Conn, err error) {
	c = &Conn{X: 1}
	cleanup := func() {
		if c == nil { // line 135: Unsupported[defer-named-result]
			return
		}
		c.Close()
	}
	alias := cleanup
	defer alias()
	return nil, nil
}

func StoredDeferNamedResultNakedReturnOnly() (c *Conn) {
	c = &Conn{X: 1}
	cleanup := func() {
		if c == nil { // line 148: Ineligible (inherited non-nil, no result-bearing return)
			return
		}
		c.Close()
	}
	defer cleanup()
	return
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(closurepolicy): %v", err)
		}
		targetLines := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetLines[gt.site.Line] = true
		}
		for _, wantLine := range []int{21, 59, 70, 82, 93} {
			if !targetLines[wantLine] {
				t.Errorf("expected guard at line %d to be Eligible; targets=%+v; ineligible=%+v; unsupported=%v",
					wantLine, targets, ineligible, unsupported)
			}
		}
		if len(targets) != 5 {
			t.Fatalf("closurepolicy targets len=%d, want 5; targets=%+v", len(targets), targets)
		}

		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, wantLine := range []int{16, 34, 47, 148} {
			if ineligByLine[wantLine] != "inherited non-nil from enclosing scope" {
				t.Errorf("guard at line %d ineligible reason = %q, want inherited non-nil from enclosing scope (all=%+v)",
					wantLine, ineligByLine[wantLine], ineligible)
			}
		}
		if ineligByLine[12] != "subsequent dereference independently nil-guarded" {
			t.Errorf("outer guard at line 12 ineligible reason = %q, want independently nil-guarded (all=%+v)",
				ineligByLine[12], ineligible)
		}
		if unsupported["defer-named-result"] != 3 {
			t.Errorf("closurepolicy unsupported[defer-named-result] = %d, want 3 (all=%v)",
				unsupported["defer-named-result"], unsupported)
		}
	})

	t.Run("Finding 6: tagless switch threads case-expression dereferences sequentially into remaining", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/switchcaseprop\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package switchcaseprop

type Box struct {
	X int
	Y int
	Z int
}

func decode(dst **Box) { _ = dst }

func PostGuardSwitchCaseProp(p *Box) int {
	if p == nil {
		return 0
	}
	decode(&p)
	switch {
	case p.X > 0:
		return 1
	case p.Y > 0:
		return 2
	}
	return 0
}

func ForwardSwitchCaseProp(p *Box) int {
	switch {
	case p.X > 0:
		return 1
	case p.Y > 0:
		if p == nil {
			return 0
		}
		return p.Z
	default:
		if p == nil {
			return 0
		}
		return p.Z
	}
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(switchcaseprop): %v", err)
		}
		if len(targets) != 1 || targets[0].site.Line != 12 {
			t.Fatalf("switchcaseprop targets = %+v, want single target at line 12", targets)
		}
		if len(targets[0].postUses) != 1 || targets[0].postUses[0].line != 17 || !targets[0].postUses[0].invalidated {
			t.Errorf("PostGuardSwitchCaseProp postUses = %+v, want single invalidated use at line 17 (p.X only, not p.Y)", targets[0].postUses)
		}
		if len(ineligible) != 2 {
			t.Fatalf("ForwardSwitchCaseProp ineligible = %+v, want 2 guards already dereferenced before guard", ineligible)
		}
		for _, ig := range ineligible {
			if ig.Reason != "already dereferenced before guard" {
				t.Errorf("ForwardSwitchCaseProp ineligible %+v reason = %q, want already dereferenced before guard", ig.Site, ig.Reason)
			}
		}

		// End-to-end with flow-aware analyzer: baseline reports p.X (propagating p non-nil to p.Y),
		// so PostGuardSwitchCaseProp is cleanly Ineligible ("already reported in baseline") with 0 Missed & 0 Conflicts!
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(switchcaseprop, flow): %v", err)
		}
		if rep.TotalGuards != 0 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.Ineligible != 3 {
			t.Fatalf("switchcaseprop flow report = Total:%d Missed:%d Conflicts:%d Errors:%d Ineligible:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 7: enclosing function //nolint:nilguard is preserved inside nested closures", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/encnolint\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package encnolint

type S struct{ X int }

//nolint:nilguard
func SuppressedOuterWithClosure(p *S) func() int {
	return func() int {
		if p == nil {
			return 0
		}
		return p.X
	}
}
`)
		offRep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(encnolint, DisableNoLint=false): %v", err)
		}
		if offRep.TotalGuards != 0 || offRep.Ineligible != 1 || offRep.IneligibleGuards[0].Reason != "suppressed by nolint" {
			t.Fatalf("encnolint DisableNoLint=false = %+v, want Total=0 Ineligible=1 (suppressed by nolint)", offRep)
		}

		onRep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(encnolint, DisableNoLint=true): %v", err)
		}
		if onRep.TotalGuards != 1 || onRep.Detected != 1 || onRep.Missed != 0 || onRep.Errors != 0 {
			t.Fatalf("encnolint DisableNoLint=true = %+v, want Total=1 Detected=1", onRep)
		}
	})

	t.Run("Finding 8: newStructElemType requires tv.IsType() and handles Go 1.26 new(expr)", func(t *testing.T) {
		t.Run("unit check on newStructElemType with type arg vs value arg", func(t *testing.T) {
			structType := types.NewStruct(nil, nil)
			ptrType := types.NewPointer(structType)
			newIdent := &ast.Ident{Name: "new"}
			argExpr := &ast.Ident{Name: "Config"}
			call := &ast.CallExpr{Fun: newIdent, Args: []ast.Expr{argExpr}}
			newBuiltin := types.Universe.Lookup("new")

			typeArgInfo := &types.Info{
				Uses: map[*ast.Ident]types.Object{newIdent: newBuiltin},
				Types: map[ast.Expr]types.TypeAndValue{
					call:    {Type: ptrType},
					argExpr: types.TypeAndValue{Type: structType}, // Type only -> IsType() == false until mode is typexpr
				},
			}
			// Without IsType (value/zero mode), newStructElemType must return nil!
			if got := newStructElemType(typeArgInfo, call); got != nil {
				t.Errorf("newStructElemType(value arg) = %v, want nil", got)
			}
			if !isBuiltinNewExprCall(typeArgInfo, call) {
				t.Errorf("isBuiltinNewExprCall(value arg) = false, want true")
			}

			// Verify real go/types parsing sets tv.IsType() == true for new(T).
			tmp := t.TempDir()
			writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/newtype\n\ngo 1.25\n")
			writeTestFile(t, filepath.Join(tmp, "sample.go"), `package newtype

type DB struct{ Host string }
type Config struct{ DB *DB }

func ZeroNew() string {
	cfg := new(Config)
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Host
}
`)
			targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
			if err != nil {
				t.Fatalf("findGuardTargets(newtype): %v", err)
			}
			if len(targets) != 1 || targets[0].site.Pointer != "cfg.DB" || len(ineligible) != 0 {
				t.Fatalf("newtype targets=%+v ineligible=%+v, want 1 eligible guard on cfg.DB", targets, ineligible)
			}
		})

		t.Run("end-to-end Go 1.26 new(expr) struct composite literal and copy propagation", func(t *testing.T) {
			if version.Compare(runtime.Version(), "go1.26") < 0 {
				t.Skipf("new(expr) requires Go 1.26+ (running %s)", runtime.Version())
			}
			tmp := t.TempDir()
			writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/newexpr126\n\ngo 1.26\n")
			writeTestFile(t, filepath.Join(tmp, "sample.go"), `package newexpr126

type DB struct{ Host string }
type Config struct {
	DB  *DB
	Alt *DB
}

func IneligibleNewExprLitField() string {
	cfg := new(Config{DB: &DB{Host: "ok"}})
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Host
}

func EligibleNewExprOmittedField() string {
	cfg := new(Config{DB: &DB{Host: "ok"}})
	if cfg.Alt == nil {
		return ""
	}
	return cfg.Alt.Host
}

func EligibleZeroNewType() string {
	cfg := new(Config)
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Host
}

func IneligibleNewExprStructCopy() string {
	orig := Config{DB: &DB{Host: "ok"}}
	cfg := new(orig)
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Host
}
`)
			targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
			if err != nil {
				t.Fatalf("findGuardTargets(newexpr126): %v", err)
			}
			if len(targets) != 2 {
				t.Fatalf("newexpr126 targets len=%d, want 2; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
			}
			if len(ineligible) != 2 {
				t.Fatalf("newexpr126 ineligible len=%d, want 2; got=%+v", len(ineligible), ineligible)
			}
			for _, ig := range ineligible {
				if !strings.Contains(ig.Reason, "non-nil origin") {
					t.Errorf("newexpr126 ineligible %+v reason = %q, want non-nil origin", ig.Site, ig.Reason)
				}
			}
		})
	})
}

func TestDepthFallbackAndClosurePropagation(t *testing.T) {
	t.Run("Finding 1: depth-4+ copy falls back to (default-trusted, 0) so depth 1..3 extensions stay eligible", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/deepfallback\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package deepfallback

type TooDeep struct{ Name string }
type Extra struct{ TooDeep *TooDeep }
type Leaf struct{ Extra *Extra }
type Sub struct{ Leaf *Leaf }
type Owner struct {
	Name string
	Sub  *Sub
}
type D struct{ Owner *Owner }
type C struct{ D *D }
type B struct{ C *C }
type Root struct{ B *B }

func DeepCopySubExtensionsEligible(root *Root) string {
	if root == nil || root.B == nil || root.B.C == nil || root.B.C.D == nil {
		return ""
	}
	owner := root.B.C.D.Owner
	if owner == nil {
		return ""
	}
	if owner.Sub == nil {
		return ""
	}
	if owner.Sub.Leaf == nil {
		return ""
	}
	if owner.Sub.Leaf.Extra == nil {
		return ""
	}
	if owner.Sub.Leaf.Extra.TooDeep == nil {
		return ""
	}
	return owner.Sub.Leaf.Extra.TooDeep.Name
}

func DeepCopyReassignVarAndParallel(root, alt *Root) string {
	if root == nil || root.B == nil || root.B.C == nil || root.B.C.D == nil || alt == nil {
		return ""
	}
	var v1 = root.B.C.D.Owner
	if v1 == nil {
		return ""
	}
	if v1.Sub == nil {
		return ""
	}
	_ = v1.Sub.Leaf

	var v2 *Owner
	v2 = root.B.C.D.Owner
	if v2 == nil {
		return ""
	}
	if v2.Sub == nil {
		return ""
	}
	_ = v2.Sub.Leaf

	v3, shallow := root.B.C.D.Owner, alt.B
	if v3 == nil {
		return ""
	}
	if v3.Sub == nil {
		return ""
	}
	_ = v3.Sub.Leaf

	if shallow == nil {
		return ""
	}
	if shallow.C == nil {
		return ""
	}
	if shallow.C.D == nil {
		return ""
	}
	// shallow has accumulated depth 1; shallow.C.D.Owner is 1+3=4 -> path-too-deep.
	if shallow.C.D.Owner == nil {
		return ""
	}
	return shallow.C.D.Owner.Name
}

func AccumulatedDepth4CopyResetsToZero(root *Root) string {
	if root == nil || root.B == nil {
		return ""
	}
	mid := root.B.C // depth 2
	if mid == nil || mid.D == nil {
		return ""
	}
	// mid.D.Owner has accumulated depth 2+2=4 -> owner falls back to (default-trusted, 0).
	owner := mid.D.Owner
	if owner == nil {
		return ""
	}
	if owner.Sub == nil {
		return ""
	}
	_ = owner.Sub.Leaf
	return owner.Name
}

func ValueStructCopyFromDepth4ResetsToZero(root *Root) *Leaf {
	if root == nil || root.B == nil || root.B.C == nil || root.B.C.D == nil || root.B.C.D.Owner == nil {
		return nil
	}
	val := *root.B.C.D.Owner
	if val.Sub == nil {
		return nil
	}
	return val.Sub.Leaf
}

func Depth3CopyStillAccumulates(root *Root) string {
	if root == nil || root.B == nil || root.B.C == nil {
		return ""
	}
	d := root.B.C.D // depth 3
	if d == nil {
		return ""
	}
	// d.Owner has accumulated depth 3+1=4 -> path-too-deep.
	if d.Owner == nil {
		return ""
	}
	return d.Owner.Name
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(deepfallback): %v", err)
		}
		// path-too-deep:
		//   1. DeepCopySubExtensionsEligible: owner.Sub.Leaf.Extra.TooDeep (path depth 4 from owner)
		// Per [R-PATH], copying into a bare local resets path depth to 0, so shallow.C.D.Owner
		// (path depth 3) and d.Owner (path depth 1) stay eligible in -strict mode.
		if unsupported["path-too-deep"] != 1 {
			t.Fatalf("deepfallback unsupported = %v, want path-too-deep=1; targets=%+v; ineligible=%+v",
				unsupported, targets, ineligible)
		}

		wantPointers := map[string]int{
			"owner":                2, // DeepCopySubExtensionsEligible + AccumulatedDepth4CopyResetsToZero
			"owner.Sub":            2, // DeepCopySubExtensionsEligible + AccumulatedDepth4CopyResetsToZero
			"owner.Sub.Leaf":       1,
			"owner.Sub.Leaf.Extra": 1,
			"v1":                   1,
			"v1.Sub":               1,
			"v2":                   1,
			"v2.Sub":               1,
			"v3":                   1,
			"v3.Sub":               1,
			"shallow":              1,
			"shallow.C":            1,
			"shallow.C.D":          1,
			"shallow.C.D.Owner":    1,
			"val.Sub":              1,
			"d":                    1,
			"d.Owner":              1,
		}
		gotPointers := make(map[string]int)
		for _, gt := range targets {
			gotPointers[gt.site.Pointer]++
		}
		for ptr, wantCount := range wantPointers {
			if gotPointers[ptr] != wantCount {
				t.Errorf("deepfallback eligible count for %q = %d, want %d; all=%v", ptr, gotPointers[ptr], wantCount, gotPointers)
			}
		}
		if len(targets) != 19 {
			t.Fatalf("deepfallback targets len = %d, want 19; got=%+v", len(targets), targets)
		}

		// End-to-end oracle verification with flow-aware strict analyzer.
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(deepfallback): %v", err)
		}
		if rep.TotalGuards != 19 || rep.Detected != 19 || rep.Missed != 0 || rep.Errors != 0 || rep.BaselineConflicts != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("deepfallback oracle report = Total:%d Detected:%d Missed:%d Errors:%d Conflicts:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.BaselineConflicts, rep.RecallRate, rep.Results)
		}
	})

	t.Run("Finding 2: clear(slice) invalidates slice elements in forward, post-guard, loop, and generic paths", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/clearslice\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package clearslice

type Item struct{ X int }

// (a) Second guard after clear(items) MUST be Eligible and Detected.
func ClearSliceReopensGuard(items []*Item, i int) int {
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

// (b) Single guard invalidated by clear(items) before deref: postUse is invalidated,
//     so end-to-end baseline reporting classifies it Ineligible with 0 BaselineConflicts.
func ClearSliceInvalidatesBeforeUse(items []*Item) int {
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}

// (c) []map[string]*Item: clear(ms) invalidates both ms[0] and ms[0]["k"],
//     whereas clear(ms[0]) preserves ms[0] header itself.
func ClearSliceOfMapsReopensMapGuard(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms)
	if ms[0] == nil {
		return
	}
	ms[0]["k"] = &Item{X: 1}
}

func ClearSliceOfMapsInvalidatesBeforeWrite(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms)
	ms[0]["k"] = &Item{X: 1}
}

func ClearSliceOfMapsReopensNestedElemGuard(ms []map[string]*Item) int {
	if ms[0]["k"] == nil {
		return 0
	}
	clear(ms)
	if ms[0]["k"] == nil {
		return 0
	}
	return ms[0]["k"].X
}

func ClearInnerMapPreservesSliceElemHeader(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms[0])
	ms[0]["k"] = &Item{X: 1}
}

// (d) Generic ~[]*Item constraint with builtin clear(items).
func ClearGenericSliceReopensGuard[S ~[]*Item](items S, i int) int {
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ClearGenericSliceInvalidatesBeforeUse[S ~[]*Item](items S) int {
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}

// (e) Loop back-edge invalidation via clear(items).
func ClearSliceInLoopInvalidatesBackEdge(items []*Item, n int) int {
	if items[0] == nil {
		return 0
	}
	sum := 0
	for i := 0; i < n; i++ {
		sum += items[0].X
		clear(items)
	}
	return sum
}

// (f) Shadowed clear := func([]*Item){} MUST NOT invalidate items[...].
func ShadowedClearDoesNotReopenGuard(items []*Item, i int) int {
	clear := func([]*Item) {}
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ShadowedClearDoesNotInvalidateBeforeUse(items []*Item) int {
	clear := func([]*Item) {}
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(clearslice): %v", err)
		}

		targetsByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetsByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		// Reopened guards + preserved guards that must stay clean (invalidated == false).
		for _, tc := range []struct {
			name string
			line int
			ptr  string
		}{
			{"ClearSliceReopensGuard second", 11, "items[i]"},
			{"ClearSliceOfMapsReopensMapGuard second", 34, "ms[0]"},
			{"ClearSliceOfMapsReopensNestedElemGuard second", 53, `ms[0]["k"]`},
			{"ClearInnerMapPreservesSliceElemHeader", 60, "ms[0]"},
			{"ClearGenericSliceReopensGuard second", 73, "items[i]"},
			{"ShadowedClearDoesNotInvalidateBeforeUse", 115, "items[0]"},
		} {
			gt, ok := targetsByLine[tc.line]
			if !ok {
				t.Errorf("%s (line %d) missing from targets; targets=%+v; ineligible=%+v", tc.name, tc.line, targets, ineligible)
				continue
			}
			if gt.site.Pointer != tc.ptr {
				t.Errorf("%s (line %d) pointer = %q, want %q", tc.name, tc.line, gt.site.Pointer, tc.ptr)
			}
			if gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) allPostUsesInvalidated = true, want false; postUses=%+v", tc.name, tc.line, gt.postUses)
			}
		}

		// Invalidated-before-use guards must have allPostUsesInvalidated() == true.
		for _, tc := range []struct {
			name string
			line int
		}{
			{"ClearSliceInvalidatesBeforeUse", 20},
			{"ClearSliceOfMapsInvalidatesBeforeWrite", 41},
			{"ClearGenericSliceInvalidatesBeforeUse", 80},
			{"ClearSliceInLoopInvalidatesBackEdge", 89},
		} {
			gt, ok := targetsByLine[tc.line]
			if !ok {
				t.Errorf("%s (line %d) missing from targets; targets=%+v; ineligible=%+v", tc.name, tc.line, targets, ineligible)
				continue
			}
			if !gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) allPostUsesInvalidated = false, want true; postUses=%+v", tc.name, tc.line, gt.postUses)
			}
		}

		// ShadowedClearDoesNotReopenGuard second guard MUST remain Ineligible ("already guarded").
		if got := ineligByLine[107]; got != "already guarded by dominating nil check" {
			t.Errorf("ShadowedClearDoesNotReopenGuard second guard (line 107) reason = %q, want already guarded by dominating nil check (all=%+v)", got, ineligible)
		}

		// End-to-end oracle test with flow-aware analyzer (excluding loop case from baseline check
		// since newTestFlowAnalyzer does not unroll ForStmt bodies).
		tmpE2E := t.TempDir()
		writeTestFile(t, filepath.Join(tmpE2E, "go.mod"), "module example.com/clearslicee2e\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmpE2E, "sample.go"), `package clearslicee2e

type Item struct{ X int }

func ClearSliceReopensGuard(items []*Item, i int) int {
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ClearSliceInvalidatesBeforeUse(items []*Item) int {
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}

func ClearSliceOfMapsReopensMapGuard(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms)
	if ms[0] == nil {
		return
	}
	ms[0]["k"] = &Item{X: 1}
}

func ClearSliceOfMapsInvalidatesBeforeWrite(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms)
	ms[0]["k"] = &Item{X: 1}
}

func ClearInnerMapPreservesSliceElemHeader(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms[0])
	ms[0]["k"] = &Item{X: 1}
}

func ClearGenericSliceReopensGuard[S ~[]*Item](items S, i int) int {
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ClearGenericSliceInvalidatesBeforeUse[S ~[]*Item](items S) int {
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}

func ShadowedClearDoesNotReopenGuard(items []*Item, i int) int {
	clear := func([]*Item) {}
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ShadowedClearDoesNotInvalidateBeforeUse(items []*Item) int {
	clear := func([]*Item) {}
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}
`)
		rep, err := runGuardDeletionPackages(tmpE2E, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(clearslicee2e): %v", err)
		}
		// 5 eligible guards:
		//   1. ClearSliceReopensGuard second (line 10)
		//   2. ClearSliceOfMapsReopensMapGuard second (line 29)
		//   3. ClearInnerMapPreservesSliceElemHeader (line 44)
		//   4. ClearGenericSliceReopensGuard second (line 56)
		//   5. ShadowedClearDoesNotInvalidateBeforeUse (line 84)
		// All 3 invalidated-before-use guards (ClearSliceInvalidatesBeforeUse,
		// ClearSliceOfMapsInvalidatesBeforeWrite, ClearGenericSliceInvalidatesBeforeUse)
		// must become Ineligible ("already reported in baseline") with 0 BaselineConflicts!
		if rep.TotalGuards != 5 || rep.Detected != 5 || rep.Missed != 0 || rep.Errors != 0 || rep.BaselineConflicts != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("clearslicee2e oracle report = Total:%d Detected:%d Missed:%d Errors:%d Conflicts:%d Recall:%.2f; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.BaselineConflicts, rep.RecallRate, rep.Results, rep.IneligibleGuards)
		}
		baselineIneligCount := 0
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason == "already reported in baseline" {
				baselineIneligCount++
			}
		}
		if baselineIneligCount != 3 {
			t.Errorf("clearslicee2e baseline-ineligible count = %d, want 3; ineligible=%+v", baselineIneligCount, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 3: scanFuncDecl does not leak funcSuppressed to subsequent package-level var closures", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nolintleak\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package nolintleak

type User struct{ ID int }

//nolint:nilguard
func SuppressedFunc(p *User) int {
	if p == nil {
		return 0
	}
	return p.ID
}

var h = func(p *User) int {
	if p == nil {
		return 0
	}
	return p.ID
}

//nolint:nilguard
var suppressedH = func(p *User) int {
	if p == nil {
		return 0
	}
	return p.ID
}

var h2 = func(p *User) int {
	if p == nil {
		return 0
	}
	return p.ID
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolintleak, DisableNoLint=false): %v", err)
		}
		// h (line 14) and h2 (line 29) MUST NOT be suppressed; SuppressedFunc (line 7)
		// and suppressedH (line 22) MUST remain Ineligible ("suppressed by nolint").
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("nolintleak DisableNoLint=false report = Total:%d Detected:%d Missed:%d Errors:%d Ineligible:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
		if rep.Ineligible != 2 {
			t.Fatalf("nolintleak Ineligible = %d, want 2; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "suppressed by nolint" {
				t.Errorf("nolintleak ineligible %+v reason = %q, want suppressed by nolint", ig.Site, ig.Reason)
			}
		}
		gotLines := []int{rep.Results[0].Site.Line, rep.Results[1].Site.Line}
		if !slices.Equal(gotLines, []int{14, 29}) {
			t.Errorf("nolintleak eligible lines = %v, want [14 29]", gotLines)
		}
	})

	t.Run("Finding 4: bool-stored nil comparisons guard paths and invalidate on bool/target mutation", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/boolnil\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package boolnil

type User struct{ X int }

func other() bool   { return true }
func next() *User   { return &User{X: 1} }
func mutateB(*bool) {}

func IneligibleValidNotNil(p *User) int {
	valid := p != nil
	if !valid {
		return 0
	}
	if p == nil { // line 14: Ineligible (already guarded)
		return 0
	}
	return p.X
}

func IneligibleIsNil(p *User) int {
	isNil := p == nil
	if isNil {
		return 0
	}
	if p == nil { // line 25: Ineligible (already guarded)
		return 0
	}
	return p.X
}

func IneligibleVarTypedNilNegatedAndBoolConsts(p *User) int {
	var valid = !(p == (*User)(nil))
	if valid == false {
		return 0
	}
	if p == nil { // line 36: Ineligible (already guarded)
		return 0
	}
	return p.X
}

func IneligibleBoolConstNeqTrueAndTrueBranch(p *User) int {
	valid := (p != nil)
	if valid != true {
		return 0
	}
	if valid == true {
		if p == nil { // line 48: Ineligible (already guarded)
			return 0
		}
		return p.X
	}
	return 0
}

func IneligibleExactJoinMatch(c bool, p *User) int {
	var valid bool
	if c {
		valid = p != nil
	} else {
		valid = !(p == nil)
	}
	if !valid {
		return 0
	}
	if p == nil { // line 66: Ineligible (exact match preserved across join)
		return 0
	}
	return p.X
}

func IneligibleRedundantBeforeBoolGuard(p *User) int {
	if p == nil { // line 73: Ineligible (subsequent deref independently guarded by !valid)
		return 0
	}
	valid := p != nil
	if !valid {
		return 0
	}
	return p.X
}

func EligibleBoolOverwritten(p *User) int {
	valid := p != nil
	valid = other()
	if !valid {
		return 0
	}
	if p == nil { // line 89: Eligible (bool overwritten)
		return 0
	}
	return p.X
}

func EligibleTargetOverwritten(p *User) int {
	valid := p != nil
	p = next()
	if !valid {
		return 0
	}
	if p == nil { // line 101: Eligible (target overwritten)
		return 0
	}
	return p.X
}

func EligibleJoinMismatchDropsLink(c bool, p, q *User) int {
	var valid bool
	if c {
		valid = p != nil
	} else {
		valid = q != nil
	}
	if !valid {
		return 0
	}
	if p == nil { // line 117: Eligible (join mismatch drops link)
		return 0
	}
	return p.X
}

func EligibleJoinPolarityMismatchDropsLink(c bool, p *User) int {
	var valid bool
	if c {
		valid = p != nil
	} else {
		valid = p == nil
	}
	if !valid {
		return 0
	}
	if p == nil { // line 133: Eligible (polarity mismatch drops link)
		return 0
	}
	return p.X
}

func EligibleParallelAssignTargetOverwritten(p *User) int {
	var valid bool
	p, valid = next(), p != nil
	if !valid {
		return 0
	}
	if p == nil { // line 145: Eligible (p overwritten in same parallel assign)
		return 0
	}
	return p.X
}

func EligibleClearSliceInvalidatesBoolLink(items []*User, i int) int {
	valid := items[i] != nil
	clear(items)
	if !valid {
		return 0
	}
	if items[i] == nil { // line 157: Eligible (clear(items) invalidated link)
		return 0
	}
	return items[i].X
}

func EligibleAddrTakenBoolMutated(p *User) int {
	valid := p != nil
	mutateB(&valid)
	if !valid {
		return 0
	}
	if p == nil { // line 169: Eligible (mutateB(&valid) invalidated link)
		return 0
	}
	return p.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(boolnil): %v", err)
		}

		gotEligibleLines := make([]int, 0, len(targets))
		for _, gt := range targets {
			gotEligibleLines = append(gotEligibleLines, gt.site.Line)
		}
		wantEligibleLines := []int{89, 101, 117, 133, 145, 157, 169}
		if !slices.Equal(gotEligibleLines, wantEligibleLines) {
			t.Fatalf("boolnil eligible lines = %v, want %v; targets=%+v; ineligible=%+v",
				gotEligibleLines, wantEligibleLines, targets, ineligible)
		}

		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, line := range []int{14, 25, 36, 48, 66} {
			if got := ineligByLine[line]; got != "already guarded by dominating nil check" {
				t.Errorf("boolnil line %d ineligible reason = %q, want already guarded by dominating nil check (all=%+v)",
					line, got, ineligible)
			}
		}
		if got := ineligByLine[73]; got != "subsequent dereference independently nil-guarded" {
			t.Errorf("boolnil line 73 ineligible reason = %q, want subsequent dereference independently nil-guarded (all=%+v)",
				got, ineligible)
		}

		// End-to-end oracle test with flow-aware analyzer.
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(boolnil): %v", err)
		}
		if rep.TotalGuards != 7 || rep.Detected != 7 || rep.Missed != 0 || rep.Errors != 0 || rep.BaselineConflicts != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("boolnil oracle report = Total:%d Detected:%d Missed:%d Errors:%d Conflicts:%d Recall:%.2f; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.BaselineConflicts, rep.RecallRate, rep.Results, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 2 & 4 edge cases: generic delete, bool-link copy/closure/star/aliased-nonnil/errors.As/loop", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/booledges\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package booledges

import "errors"

type Inner struct{ V int }
type Box struct{ U *Inner }
type MyErr struct{ Inner *Inner }

func (e *MyErr) Error() string { return "err" }

type Node struct {
	Val  int
	Next *Node
}

func mutateB(*bool) {}

func DeleteGenericMapReopensGuard[M ~map[string]*Inner](m M, k string) int {
	if m[k] == nil {
		return 0
	}
	delete(m, k)
	if m[k] == nil { // Eligible
		return 0
	}
	return m[k].V
}

func BoolCopyNegationAndConstLHS(p *Inner) int {
	v1 := (p == nil) == false
	v2 := !v1
	if false != v2 {
		return 0
	}
	if p == nil { // Ineligible (already guarded via copied/negated bool)
		return 0
	}
	return p.V
}

func ClosureInheritsBoolNilLink(p *Inner) func() int {
	valid := p != nil
	return func() int {
		if !valid {
			return 0
		}
		if p == nil { // Ineligible (inherited companion bool link)
			return 0
		}
		return p.V
	}
}

func IndirectStarWriteToBoolInvalidates(p *Inner) int {
	valid := p != nil
	bp := &valid
	*bp = false
	if !valid {
		return 0
	}
	if p == nil { // Eligible (*bp = false invalidated valid)
		return 0
	}
	return p.V
}

func AliasedNonNilFieldWriteClearsBoolLink(a, b *Box) int {
	if a == nil || b == nil {
		return 0
	}
	valid := a.U != nil
	b.U = &Inner{V: 1}
	if !valid {
		return 0
	}
	if a.U == nil { // Eligible (aliased write cleared companion bool link)
		return 0
	}
	return a.U.V
}

func AliasedNonNilSliceWriteClearsBoolLink(items []*Inner, i, j int) int {
	valid := items[i] != nil
	items[j] = &Inner{V: 1}
	if !valid {
		return 0
	}
	if items[i] == nil { // Eligible (aliased slice write cleared companion bool link)
		return 0
	}
	return items[i].V
}

func AliasedNonNilStarWriteClearsBoolLink(p *Inner) int {
	q := &p
	valid := p != nil
	*q = &Inner{V: 1}
	if !valid {
		return 0
	}
	if p == nil { // Eligible (*q = &Inner{} cleared companion bool link)
		return 0
	}
	return p.V
}

func PostGuardBoolInvalidatedByAddrAndErrorsAs(p *Inner, t *MyErr, err error) int {
	if p == nil { // Eligible: post-guard valid is invalidated by mutateB(&valid)
		return 0
	}
	valid := p != nil
	mutateB(&valid)
	if !valid {
		return 0
	}
	_ = p.V

	if t == nil {
		return 0
	}
	if t.Inner == nil { // Eligible: post-guard okInner is invalidated by errors.As(err, &t)
		return 0
	}
	okInner := t.Inner != nil
	_ = errors.As(err, &t)
	if !okInner {
		return 0
	}
	return t.Inner.V
}

func LoopBackEdgeGuardedByBool(n *Node) int {
	if n == nil { // Eligible and clean (invalidated=false because !ok guards back-edge)
		return 0
	}
	sum := 0
	for {
		sum += n.Val
		n = n.Next
		var ok = n != nil
		if !ok {
			return sum
		}
	}
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(booledges): %v", err)
		}

		byPtr := make(map[string]int)
		for _, gt := range targets {
			byPtr[gt.site.Pointer]++
		}
		if len(targets) != 9 {
			t.Fatalf("booledges targets len = %d, want 9; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		// Verify LoopBackEdgeGuardedByBool (n) is NOT marked invalidated.
		for _, gt := range targets {
			if gt.site.Pointer == "n" && gt.allPostUsesInvalidated() {
				t.Errorf("LoopBackEdgeGuardedByBool n unexpectedly invalidated; postUses=%+v", gt.postUses)
			}
		}
		// Verify BoolCopyNegationAndConstLHS and ClosureInheritsBoolNilLink are Ineligible ("already guarded").
		guardedCount := 0
		for _, ig := range ineligible {
			if ig.Reason == "already guarded by dominating nil check" {
				guardedCount++
			}
		}
		if guardedCount != 2 {
			t.Errorf("booledges already-guarded ineligible count = %d, want 2; ineligible=%+v", guardedCount, ineligible)
		}
	})
}

func TestClosureCFGReachabilityAndLoopControlFlow(t *testing.T) {
	t.Run("Finding 1: CFG reachability for post-creation closure writes", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f1cfg\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f1cfg`,             // 1
			``,                          // 2
			`import "net/http"`,         // 3
			``,                          // 4
			`type User struct{ X int }`, // 5
			`func normalize(u *User) *User { return u }`,               // 6
			`func normReq(r *http.Request) *http.Request { return r }`, // 7
			``, // 8
			// 1a: Early-return branch -> outer Eligible, redundant inner Ineligible.
			`func EarlyReturnUnreachableWrite(p *User, async bool) {`, // 9
			`	if p == nil {`,    // 10: Eligible
			`		return`,          // 11
			`	}`,                // 12
			`	if async {`,       // 13
			`		go func() {`,     // 14
			`			_ = p.X`,        // 15
			`		}()`,             // 16
			`		return`,          // 17
			`	}`,                // 18
			`	p = normalize(p)`, // 19
			`	_ = p`,            // 20
			`}`,                 // 21
			``,                  // 22
			`func EarlyReturnRedundantInnerGuard(p *User, async bool) {`, // 23
			`	if p == nil {`,    // 24: Ineligible (inner independently guards)
			`		return`,          // 25
			`	}`,                // 26
			`	if async {`,       // 27
			`		go func() {`,     // 28
			`			if p == nil {`,  // 29: Ineligible (inherited non-nil from enclosing scope)
			`				return`,        // 30
			`			}`,              // 31
			`			_ = p.X`,        // 32
			`		}()`,             // 33
			`		return`,          // 34
			`	}`,                // 35
			`	p = normalize(p)`, // 36
			`	_ = p`,            // 37
			`}`,                 // 38
			``,                  // 39
			// 1b: Mutually exclusive if/else -> outer Eligible, redundant inner Ineligible.
			`func IfElseMutuallyExclusiveWrite(p *User, async bool) {`, // 40
			`	if p == nil {`,     // 41: Eligible
			`		return`,           // 42
			`	}`,                 // 43
			`	if async {`,        // 44
			`		go func() {`,      // 45
			`			_ = p.X`,         // 46
			`		}()`,              // 47
			`	} else {`,          // 48
			`		p = normalize(p)`, // 49
			`		_ = p`,            // 50
			`	}`,                 // 51
			`}`,                  // 52
			``,                   // 53
			// 1c: Same-branch post-write negative control -> Unsupported[non-inheritable-closure-only-deref].
			`func SameBranchPostWrite(p *User, async bool) {`, // 54
			`	if p == nil {`,     // 55: Unsupported[non-inheritable-closure-only-deref]
			`		return`,           // 56
			`	}`,                 // 57
			`	if async {`,        // 58
			`		go func() {`,      // 59
			`			_ = p.X`,         // 60
			`		}()`,              // 61
			`		p = normalize(p)`, // 62
			`		_ = p`,            // 63
			`	}`,                 // 64
			`}`,                  // 65
			``,                   // 66
			// 1d: Loop-body local with early-continue and else write inside loop -> Eligible.
			`func LoopBodyLocalContinueAndElse(xs []*User, async bool) {`, // 67
			`	for i := range xs {`, // 68
			`		u := xs[i]`,         // 69
			`		if u == nil {`,      // 70: Eligible
			`			return`,            // 71
			`		}`,                  // 72
			`		if async {`,         // 73
			`			go func() {`,       // 74
			`				_ = u.X`,          // 75
			`			}()`,               // 76
			`			continue`,          // 77
			`		}`,                  // 78
			`		u = normalize(u)`,   // 79
			`		_ = u`,              // 80
			`	}`,                   // 81
			`}`,                    // 82
			``,                     // 83
			// 1e: Loop-body local with post-creation write in SAME iteration -> Unsupported.
			`func LoopBodyLocalSameIterPostWrite(xs []*User, async bool) {`, // 84
			`	for i := range xs {`, // 85
			`		u := xs[i]`,         // 86
			`		if u == nil {`,      // 87: Unsupported[non-inheritable-closure-only-deref]
			`			return`,            // 88
			`		}`,                  // 89
			`		if async {`,         // 90
			`			go func() {`,       // 91
			`				_ = u.X`,          // 92
			`			}()`,               // 93
			`			u = normalize(u)`,  // 94
			`			_ = u`,             // 95
			`		}`,                  // 96
			`	}`,                   // 97
			`}`,                    // 98
			``,                     // 99
			// 1f: Nested closures (local in outerLit + enclosing var in outer func + sync IIFE outerLit).
			`func NestedClosureCFG(p *User, async bool) {`, // 100
			`	outer := func(local *User) {`,                // 101
			`		if local == nil {`,                          // 102: Eligible (local to outerLit, unreachable write)
			`			return`,                                    // 103
			`		}`,                                          // 104
			`		if async {`,                                 // 105
			`			go func() {`,                               // 106
			`				_ = local.X`,                              // 107
			`			}()`,                                       // 108
			`			return`,                                    // 109
			`		}`,                                          // 110
			`		local = normalize(local)`,                   // 111
			`		_ = local`,                                  // 112
			`	}`,                                           // 113
			`	outer(p)`,                                    // 114
			`	if p == nil {`,                               // 115: Eligible (sync IIFE outerLit has unreachable write from innerLit)
			`		return`,                                     // 116
			`	}`,                                           // 117
			`	func() {`,                                    // 118
			`		if async {`,                                 // 119
			`			go func() {`,                               // 120
			`				_ = p.X`,                                  // 121
			`			}()`,                                       // 122
			`			return`,                                    // 123
			`		}`,                                          // 124
			`		p = normalize(p)`,                           // 125
			`		_ = p`,                                      // 126
			`	}()`,                                         // 127
			`}`,                                            // 128
			``,                                             // 129
			// 1g: Disjoint select case & range early return vs reachable range back-edge.
			`func SelectDisjointCaseAndRangeReturn(ch1, ch2 <-chan *User, xs []*User, p *User, async bool) {`, // 130
			`	if p == nil {`,         // 131: Eligible (select case 2 cannot reach case 1 write)
			`		return`,               // 132
			`	}`,                     // 133
			`	select {`,              // 134
			`	case p = <-ch1:`,       // 135
			`		_ = p`,                // 136
			`	case <-ch2:`,           // 137
			`		go func() {`,          // 138
			`			_ = p.X`,             // 139
			`		}()`,                  // 140
			`	}`,                     // 141
			`	var r *User`,           // 142
			`	for _, r = range xs {`, // 143
			`		if r == nil {`,        // 144: Eligible (returns immediately after go func, never loops back!)
			`			return`,              // 145
			`		}`,                    // 146
			`		if async {`,           // 147
			`			go func() {`,         // 148
			`				_ = r.X`,            // 149
			`			}()`,                 // 150
			`			return`,              // 151
			`		}`,                    // 152
			`	}`,                     // 153
			`}`,                      // 154
			``,                       // 155
			// 1h: classifyFailedClosureCaptureWrites CFG reachability: unreachable explicit nil does NOT inject localNilEvidence.
			`func FailedCaptureCFGReachability(req *http.Request, async bool) {`, // 156
			`	if async {`,          // 157
			`		h := func() {`,      // 158
			`			if req == nil {`,   // 159: Ineligible (trusted type: unreachable req=nil did NOT inject localNilEvidence)
			`				return`,           // 160
			`			}`,                 // 161
			`			_ = req.Method`,    // 162
			`		}`,                  // 163
			`		req = normReq(req)`, // 164: non-nil write -> fails inheritance without explicit nil
			`		h()`,                // 165
			`		return`,             // 166
			`	}`,                   // 167
			`	req = nil`,           // 168: UNREACHABLE from h!
			`	_ = req`,             // 169
			`}`,                    // 170
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f1cfg.go"), src)

		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f1cfg): %v", err)
		}
		eligLines := make([]int, 0, len(targets))
		for _, gt := range targets {
			eligLines = append(eligLines, gt.site.Line)
		}
		wantElig := []int{10, 41, 70, 102, 115, 131, 144}
		if !slices.Equal(eligLines, wantElig) {
			t.Fatalf("f1cfg eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v", eligLines, wantElig, ineligible, unsupported)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[24] != "subsequent dereference independently nil-guarded" {
			t.Errorf("line 24 reason = %q, want independently nil-guarded", ineligByLine[24])
		}
		if ineligByLine[29] != "inherited non-nil from enclosing scope" {
			t.Errorf("line 29 reason = %q, want inherited non-nil from enclosing scope", ineligByLine[29])
		}
		if ineligByLine[159] != "trusted type *net/http.Request" {
			t.Errorf("line 159 reason = %q, want trusted type *net/http.Request", ineligByLine[159])
		}
		if unsupported["non-inheritable-closure-only-deref"] != 2 {
			t.Errorf("f1cfg unsupported[non-inheritable-closure-only-deref] = %d, want 2 (all=%v)",
				unsupported["non-inheritable-closure-only-deref"], unsupported)
		}
	})

	t.Run("Finding 2: preserve caller unmutated eqAliases across applySyncIIFEFacts", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f2iife\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f2iife`,                  // 1
			``,                                // 2
			`import "errors"`,                 // 3
			``,                                // 4
			`type User struct{ X int }`,       // 5
			`type MyErr struct{ Msg string }`, // 6
			`func (e *MyErr) Error() string { return e.Msg }`, // 7
			`func load() *User { return &User{X: 1} }`,        // 8
			`func logPrint() {}`,                              // 9
			`func mutatePtr(pp **User) { _ = pp }`,            // 10
			``,                                                // 11
			`func PreservesUntouchedEqSingleGuard(p *User) int {`, // 12
			`	q := p`,        // 13
			`	func() {`,      // 14
			`		logPrint()`,   // 15
			`	}()`,           // 16
			`	if q == nil {`, // 17: Eligible (q == p preserved across IIFE!)
			`		return 0`,     // 18
			`	}`,             // 19
			`	return p.X`,    // 20
			`}`,              // 21
			``,               // 22
			`func PreservesUntouchedEqRedundantSecondGuard(p *User) int {`, // 23
			`	q := p`,        // 24
			`	func() {`,      // 25
			`		logPrint()`,   // 26
			`	}()`,           // 27
			`	if q == nil {`, // 28: Ineligible (independently guarded by line 31)
			`		return 0`,     // 29
			`	}`,             // 30
			`	if p == nil {`, // 31: Ineligible (already guarded by dominating nil check via q == p!)
			`		return 0`,     // 32
			`	}`,             // 33
			`	return p.X`,    // 34
			`}`,              // 35
			``,               // 36
			`func MutatedInIIFEBreaksEq(p *User) int {`, // 37
			`	q := p`,        // 38
			`	func() {`,      // 39
			`		p = load()`,   // 40
			`	}()`,           // 41
			`	if q == nil {`, // 42: not a guard for p (only q unused -> ignored)
			`		return 0`,     // 43
			`	}`,             // 44
			`	if p == nil {`, // 45: Eligible (q == p broken by p = load()!)
			`		return 0`,     // 46
			`	}`,             // 47
			`	return p.X`,    // 48
			`}`,              // 49
			``,               // 50
			`func MutatedByDeferAndAddrAndDeleteInIIFE(p *User, m map[string]*User, k string, t *MyErr, err error) int {`, // 51
			`	q := p`,                         // 52
			`	func() {`,                       // 53
			`		defer func() { p = load() }()`, // 54
			`	}()`,                            // 55
			`	if q == nil {`,                  // 56
			`		return 0`,                      // 57
			`	}`,                              // 58
			`	if p == nil {`,                  // 59: Eligible (defer inside IIFE broke q == p)
			`		return 0`,                      // 60
			`	}`,                              // 61
			`	p2 := p`,                        // 62
			`	func() {`,                       // 63
			`		mutatePtr(&p2)`,                // 64
			`	}()`,                            // 65
			`	if p2 == nil {`,                 // 66: Eligible (mutatePtr(&p2) broke p2 == p and p2 non-nil)
			`		return 0`,                      // 67
			`	}`,                              // 68
			`	u := m[k]`,                      // 69
			`	func() {`,                       // 70
			`		delete(m, k)`,                  // 71
			`	}()`,                            // 72
			`	if u == nil {`,                  // 73
			`		return 0`,                      // 74
			`	}`,                              // 75
			`	if m[k] == nil {`,               // 76: Eligible (delete(m, k) broke u == m[k])
			`		return 0`,                      // 77
			`	}`,                              // 78
			`	t2 := t`,                        // 79
			`	func() {`,                       // 80
			`		_ = errors.As(err, &t)`,        // 81
			`	}()`,                            // 82
			`	if t2 == nil {`,                 // 83
			`		return 0`,                      // 84
			`	}`,                              // 85
			`	if t == nil {`,                  // 86: Eligible (errors.As broke t2 == t)
			`		return 0`,                      // 87
			`	}`,                              // 88
			`	return p.X + p2.X + m[k].X + u.X + len(t.Msg) + len(t2.Msg)`, // 89
			`}`, // 90
			``,  // 91
			`func ThreeWayPartialMutationPreservesUntouchedPair(p *User) int {`, // 92
			`	q := p`,                                // 93
			`	r := p`,                                // 94
			`	func() {`,                              // 95
			`		r = load()`,                           // 96: breaks r, preserves q == p!
			`	}()`,                                   // 97
			`	if q == nil {`,                         // 98: Ineligible (line 101 guards p)
			`		return 0`,                             // 99
			`	}`,                                     // 100
			`	if p == nil {`,                         // 101: Ineligible (q == p survived!)
			`		return 0`,                             // 102
			`	}`,                                     // 103
			`	if r == nil {`,                         // 104: Eligible (r was broken)
			`		return 0`,                             // 105
			`	}`,                                     // 106
			`	return p.X + r.X`,                      // 107
			`}`,                                      // 108
			``,                                       // 109
			`type Holder struct {`,                   // 110
			`	U   *User`,                             // 111
			`	Ptr **User`,                            // 112
			`	Fn  func()`,                            // 113
			`}`,                                      // 114
			`func (h *Holder) Reset() { h.U = nil }`, // 115
			`func callFn(fn func()) { fn() }`,        // 116
			`func sinkAny(v any) { _ = v }`,          // 117
			``,                                       // 118
			`func IIFEKillEqPartitionEdgeBranches(xs []*User, i int, h Holder, ch chan **User, p1, p2, p3, p4, p5, p5b, p6 *User) int {`, // 119
			`	e0 := xs[i]`,                      // 120
			`	func() { i++ }()`,                 // 121: IncDecStmt invalidates index var i -> breaks e0 == xs[i]
			`	if e0 == nil { return 0 }`,        // 122
			`	if xs[i] == nil {`,                // 123: Eligible
			`		return 0`,                        // 124
			`	}`,                                // 125
			`	q1 := p1`,                         // 126
			`	func() {`,                         // 127
			`		for _, p1 = range xs {}`,         // 128: RangeStmt invalidates p1 -> breaks q1 == p1
			`	}()`,                              // 129
			`	if q1 == nil { return 0 }`,        // 130
			`	if p1 == nil {`,                   // 131: Eligible
			`		return 0`,                        // 132
			`	}`,                                // 133
			`	u0 := h.U`,                        // 134
			`	func() {`,                         // 135
			`		h.Reset()`,                       // 136: implicit &h pointer-receiver call -> breaks u0 == h.U
			`	}()`,                              // 137
			`	if u0 == nil { return 0 }`,        // 138
			`	if h.U == nil {`,                  // 139: Eligible
			`		return 0`,                        // 140
			`	}`,                                // 141
			`	q2 := p2`,                         // 142
			`	fn := func() { p2 = load() }`,     // 143
			`	func() {`,                         // 144
			`		fn()`,                            // 145: stored closure call breaks q2 == p2
			`	}()`,                              // 146
			`	if q2 == nil { return 0 }`,        // 147
			`	if p2 == nil {`,                   // 148: Eligible
			`		return 0`,                        // 149
			`	}`,                                // 150
			`	q3 := p3`,                         // 151
			`	box := &Holder{}`,                 // 152
			`	func() {`,                         // 153
			`		box.Fn = func() { p3 = load() }`, // 154: escaping AssignStmt RHS closure breaks q3 == p3
			`	}()`,                              // 155
			`	if q3 == nil { return 0 }`,        // 156
			`	if p3 == nil {`,                   // 157: Eligible
			`		return 0`,                        // 158
			`	}`,                                // 159
			`	q4 := p4`,                         // 160
			`	func() {`,                         // 161
			`		sinkAny(Holder{Ptr: &p4})`,       // 162: direct call receiving CompositeLit with &p4 breaks q4 == p4
			`	}()`,                              // 163
			`	if q4 == nil { return 0 }`,        // 164
			`	if p4 == nil {`,                   // 165: Eligible
			`		return 0`,                        // 166
			`	}`,                                // 167
			`	q5 := p5`,                         // 168
			`	func() {`,                         // 169
			`		ch <- &p5`,                       // 170: escape-by-storage alone preserves q5 == p5
			`	}()`,                              // 171
			`	if q5 == nil { return 0 }`,        // 172
			`	if p5 == nil {`,                   // 173: Ineligible (already guarded via preserved q5 == p5!)
			`		return 0`,                        // 174
			`	}`,                                // 175
			`	q5b := p5b`,                       // 176
			`	func() {`,                         // 177
			`		ch <- &p5b`,                      // 178: SendStmt records p5b on ch
			`		sinkAny(ch)`,                     // 179: subsequent call using ch breaks q5b == p5b
			`	}()`,                              // 180
			`	if q5b == nil { return 0 }`,       // 181
			`	if p5b == nil {`,                  // 182: Eligible
			`		return 0`,                        // 183
			`	}`,                                // 184
			`	q6 := p6`,                         // 185
			`	_ = func() **User {`,              // 186
			`		return &p6`,                      // 187: ReturnStmt escaping &p6 breaks q6 == p6
			`	}()`,                              // 188
			`	if q6 == nil { return 0 }`,        // 189
			`	if p6 == nil {`,                   // 190: Eligible
			`		return 0`,                        // 191
			`	}`,                                // 192
			`	return xs[i].X + p1.X + h.U.X + p2.X + p3.X + p4.X + p5.X + p5b.X + p6.X`, // 193
			`}`, // 194
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f2iife.go"), src)

		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f2iife): %v", err)
		}
		eligByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, line := range []int{17, 45, 59, 66, 76, 86, 104, 123, 131, 139, 148, 157, 165, 182, 190} {
			if !eligByLine[line] {
				t.Errorf("f2iife line %d expected Eligible; ineligible=%q", line, ineligByLine[line])
			}
		}
		if ineligByLine[173] != "already guarded by dominating nil check" {
			t.Errorf("f2iife line 173 reason = %q, want already guarded by dominating nil check", ineligByLine[173])
		}
		if ineligByLine[28] != "subsequent dereference independently nil-guarded" {
			t.Errorf("f2iife line 28 reason = %q, want independently nil-guarded", ineligByLine[28])
		}
		if ineligByLine[31] != "already guarded by dominating nil check" {
			t.Errorf("f2iife line 31 reason = %q, want already guarded by dominating nil check", ineligByLine[31])
		}
		if ineligByLine[101] != "already guarded by dominating nil check" {
			t.Errorf("f2iife line 101 reason = %q, want already guarded by dominating nil check", ineligByLine[101])
		}
	})

	t.Run("Finding 3: full whenTrue/whenFalse bool-stored guards (&&, ||, err==nil, errors.As)", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f3bools\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f3bools`,     // 1
			``,                    // 2
			`import "errors"`,     // 3
			``,                    // 4
			`type User struct {`,  // 5
			`	X      int`,         // 6
			`	Ready  bool`,        // 7
			`	Closed bool`,        // 8
			`}`,                   // 9
			`type MyErr struct {`, // 10
			`	Msg string`,         // 11
			`	Sub *User`,          // 12
			`}`,                   // 13
			`func (e *MyErr) Error() string { return e.Msg }`,            // 14
			`func loadUser() *User { return &User{X: 1} }`,               // 15
			`func loadPair() (*User, error) { return &User{X: 1}, nil }`, // 16
			`func loadMyErr() *MyErr { return &MyErr{Msg: "e"} }`,        // 17
			``, // 18
			// Form 1: ok := p != nil && p.Ready
			`func CompoundAndPositive(p *User) int {`, // 19
			`	ok := p != nil && p.Ready`,              // 20
			`	if !ok {`,                               // 21
			`		return 0`,                              // 22
			`	}`,                                      // 23
			`	if p == nil {`,                          // 24: Ineligible (already guarded by dominating nil check)
			`		return 0`,                              // 25
			`	}`,                                      // 26
			`	return p.X`,                             // 27
			`}`,                                       // 28
			``,                                        // 29
			`func CompoundAndPostGuardAndNegatives(p, q, r *User, flag bool) int {`, // 30
			`	if p == nil {`,              // 31: Ineligible (independently guarded by ok)
			`		return 0`,                  // 32
			`	}`,                          // 33
			`	ok := p != nil && p.Ready`,  // 34
			`	if !ok {`,                   // 35
			`		return 0`,                  // 36
			`	}`,                          // 37
			`	okQ := q != nil && q.Ready`, // 38
			`	okQ = flag`,                 // 39: overwrites bool -> invalidates link!
			`	if !okQ {`,                  // 40
			`		return 0`,                  // 41
			`	}`,                          // 42
			`	if q == nil {`,              // 43: Eligible (okQ was overwritten)
			`		return 0`,                  // 44
			`	}`,                          // 45
			`	okR := r != nil && r.Ready`, // 46
			`	r = loadUser()`,             // 47: overwrites target -> invalidates link!
			`	if !okR {`,                  // 48
			`		return 0`,                  // 49
			`	}`,                          // 50
			`	if r == nil {`,              // 51: Eligible (r was overwritten)
			`		return 0`,                  // 52
			`	}`,                          // 53
			`	return p.X + q.X + r.X // U:dead-then-uses`, // 54
			`}`, // 55
			``,  // 56
			// Form 2: bad := p == nil || p.Closed
			`func CompoundOrPositiveAndNegatives(p, q, r *User, flag bool) int {`, // 57
			`	bad := p == nil || p.Closed`,                                        // 58
			`	if bad {`,                                                           // 59
			`		return 0`,                                                          // 60
			`	}`,                                                                  // 61
			`	if p == nil {`,                                                      // 62: Ineligible (already guarded by dominating nil check)
			`		return 0`,                                                          // 63
			`	}`,                                                                  // 64
			`	badQ := q == nil || q.Closed`,                                       // 65
			`	badQ = flag`,                                                        // 66
			`	if badQ {`,                                                          // 67
			`		return 0`,                                                          // 68
			`	}`,                                                                  // 69
			`	if q == nil {`,                                                      // 70: Eligible (badQ overwritten)
			`		return 0`,                                                          // 71
			`	}`,                                                                  // 72
			`	badR := r == nil || r.Closed`,                                       // 73
			`	r = loadUser()`,                                                     // 74
			`	if badR {`,                                                          // 75
			`		return 0`,                                                          // 76
			`	}`,                                                                  // 77
			`	if r == nil {`,                                                      // 78: Eligible (r overwritten)
			`		return 0`,                                                          // 79
			`	}`,                                                                  // 80
			`	return p.X + q.X + r.X // U:dead-then-uses`, // 81
			`}`, // 82
			``,  // 83
			// Form 3: ok := err == nil (positive forward, post-guard, loop back-edge, and negatives)
			`func ErrNilBoolPositiveAndNegatives(flag bool, otherErr error) int {`, // 84
			`	val, err := loadPair()`,   // 85
			`	ok := err == nil`,         // 86
			`	if !ok {`,                 // 87
			`		return 0`,                // 88
			`	}`,                        // 89
			`	if val == nil {`,          // 90: Ineligible (pointer from error-checked (T, error) call)
			`		return 0`,                // 91
			`	}`,                        // 92
			`	val2, err2 := loadPair()`, // 93
			`	if val2 == nil {`,         // 94: Ineligible (independently guarded by ok2)
			`		return 0`,                // 95
			`	}`,                        // 96
			`	ok2 := err2 == nil`,       // 97
			`	if !ok2 {`,                // 98
			`		return 0`,                // 99
			`	}`,                        // 100
			`	val3, err3 := loadPair()`, // 101
			`	ok3 := err3 == nil`,       // 102
			`	ok3 = flag`,               // 103: bool overwritten!
			`	if !ok3 {`,                // 104
			`		return 0`,                // 105
			`	}`,                        // 106
			`	if val3 == nil {`,         // 107: Eligible (ok3 overwritten)
			`		return 0`,                // 108
			`	}`,                        // 109
			`	val4, err4 := loadPair()`, // 110
			`	ok4 := err4 == nil`,       // 111
			`	err4 = otherErr`,          // 112: err overwritten!
			`	if !ok4 {`,                // 113
			`		return 0`,                // 114
			`	}`,                        // 115
			`	if val4 == nil {`,         // 116: Eligible (err4 overwritten)
			`		return 0`,                // 117
			`	}`,                        // 118
			`	return val.X + val2.X + val3.X + val4.X`, // 119
			`}`, // 120
			``,  // 121
			`func ErrNilBoolLoopBackEdge(p *User) int {`, // 122
			`	if p == nil {`,        // 123: Eligible, invalidated=false
			`		return 0`,            // 124
			`	}`,                    // 125
			`	sum := 0`,             // 126
			`	for {`,                // 127
			`		sum += p.X`,          // 128
			`		var err error`,       // 129
			`		p, err = loadPair()`, // 130
			`		ok := err == nil`,    // 131
			`		if !ok {`,            // 132
			`			return sum`,         // 133
			`		}`,                   // 134
			`	}`,                    // 135
			`}`,                     // 136
			``,                      // 137
			// Form 4: ok := errors.As(err, &t) (positive, negated one-sided, kills t.* & eqAliases, negatives)
			`func ErrorsAsBoolPositiveAndNegatives(err error, flag bool, t0 *MyErr) int {`, // 138
			`	var t *MyErr`,                        // 139
			`	ok := errors.As(err, &t)`,            // 140
			`	if !ok {`,                            // 141
			`		return 0`,                           // 142
			`	}`,                                   // 143
			`	if t == nil {`,                       // 144: Ineligible (errors.As/errors.AsType target on true branch)
			`		return 0`,                           // 145
			`	}`,                                   // 146
			`	var tNeg *MyErr`,                     // 147
			`	notOk := !errors.As(err, &tNeg)`,     // 148
			`	if notOk {`,                          // 149
			`		if tNeg == nil {`,                   // 150: Eligible (errors.As is false when notOk is true!)
			`			return 0`,                          // 151
			`		}`,                                  // 152
			`		return len(tNeg.Msg)`,               // 153
			`	}`,                                   // 154
			`	if tNeg == nil {`,                    // 155: Ineligible (notOk is false -> errors.As was true!)
			`		return 0`,                           // 156
			`	}`,                                   // 157
			`	var tOverBool *MyErr`,                // 158
			`	okB := errors.As(err, &tOverBool)`,   // 159
			`	okB = flag`,                          // 160
			`	if !okB {`,                           // 161
			`		return 0`,                           // 162
			`	}`,                                   // 163
			`	if tOverBool == nil {`,               // 164: Eligible (okB overwritten)
			`		return 0`,                           // 165
			`	}`,                                   // 166
			`	var tOverTarget *MyErr`,              // 167
			`	okT := errors.As(err, &tOverTarget)`, // 168
			`	tOverTarget = loadMyErr()`,           // 169
			`	if !okT {`,                           // 170
			`		return 0`,                           // 171
			`	}`,                                   // 172
			`	if tOverTarget == nil {`,             // 173: Eligible (tOverTarget overwritten)
			`		return 0`,                           // 174
			`	}`,                                   // 175
			`	q0 := t0`,                            // 176
			`	ok0 := errors.As(err, &t0)`,          // 177
			`	if !ok0 {`,                           // 178
			`		return 0`,                           // 179
			`	}`,                                   // 180
			`	if q0 == nil {`,                      // 181: Eligible (errors.As broke q0 == t0)
			`		return 0`,                           // 182
			`	}`,                                   // 183
			`	if t0.Sub == nil {`,                  // 184: Eligible (t0.Sub killed)
			`		return 0`,                           // 185
			`	}`,                                   // 186
			`	return len(t.Msg) + len(tNeg.Msg) + len(tOverBool.Msg) + len(tOverTarget.Msg) + len(q0.Msg) + t0.Sub.X`, // 187
			`}`, // 188
			``,  // 189
			// CFG join intersection of compound bool links.
			`func BoolLinkJoinIntersection(c bool, p, q, r *User) int {`, // 190
			`	var ok bool`,                      // 191
			`	if c {`,                           // 192
			`		ok = p != nil && q != nil`,       // 193
			`	} else {`,                         // 194
			`		ok = p != nil && r != nil`,       // 195
			`	}`,                                // 196
			`	if !ok {`,                         // 197
			`		return 0`,                        // 198
			`	}`,                                // 199
			`	if p == nil {`,                    // 200: Ineligible (p survived join intersection!)
			`		return 0`,                        // 201
			`	}`,                                // 202
			`	if q == nil {`,                    // 203: Eligible (q dropped at join)
			`		return 0`,                        // 204
			`	}`,                                // 205
			`	return p.X + q.X`,                 // 206
			`}`,                                 // 207
			``,                                  // 208
			`type Wrap struct{ U *User }`,       // 209
			`func touchU(pp **User) { _ = pp }`, // 210
			``,                                  // 211
			`func PendingLinkClearAndJoinedErrLinksAndAddrBoolLink(c bool, w *Wrap, xs []*User, i int, p *User) int {`, // 212
			`	if w == nil {`,            // 213
			`		return 0`,                // 214
			`	}`,                        // 215
			`	var err error`,            // 216
			`	w.U, err = loadPair()`,    // 217: pending fromErrVar on w.U
			`	w.U = &User{X: 1}`,        // 218: non-nil field write clears pending link!
			`	if err == nil {`,          // 219
			`		_ = w.U.X`,               // 220
			`	}`,                        // 221
			`	xs[i], err = loadPair()`,  // 222: pending fromErrVar on xs[i]
			`	xs[i] = &User{X: 2}`,      // 223: non-nil index write clears pending link!
			`	if err == nil {`,          // 224
			`		_ = xs[i].X`,             // 225
			`	}`,                        // 226
			`	pp := &p`,                 // 227
			`	*pp = &User{X: 3}`,        // 228: non-nil star write
			`	var v *User`,              // 229
			`	var e2 error`,             // 230
			`	if v == nil {`,            // 231: Eligible (not guarded on all branches)
			`		return 0`,                // 232
			`	}`,                        // 233
			`	if c {`,                   // 234
			`		v, e2 = loadPair()`,      // 235
			`	} else {`,                 // 236
			`		v = &User{X: 4}`,         // 237: vacuous non-nil branch for joinErrLinks!
			`	}`,                        // 238
			`	okE := e2 == nil`,         // 239
			`	if !okE {`,                // 240
			`		return 0`,                // 241
			`	}`,                        // 242
			`	okW := w.U != nil`,        // 243
			`	touchU(&w.U)`,             // 244: addr-taken &w.U kills okW boolLink!
			`	if !okW {`,                // 245
			`		return 0`,                // 246
			`	}`,                        // 247
			`	if w.U == nil {`,          // 248: Eligible (okW & w.U invalidated by touchU(&w.U)!)
			`		return 0`,                // 249
			`	}`,                        // 250
			`	return w.U.X + v.X + p.X`, // 251
			`}`,                         // 252
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f3bools.go"), src)

		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f3bools): %v", err)
		}
		eligByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		wantInelig := map[int]string{
			24:  "already guarded by dominating nil check",
			31:  "subsequent dereference independently nil-guarded",
			62:  "already guarded by dominating nil check",
			90:  "pointer from error-checked (T, error) call",
			94:  "subsequent dereference independently nil-guarded",
			144: "errors.As/errors.AsType target on true branch",
			155: "errors.As/errors.AsType target on true branch",
			200: "already guarded by dominating nil check",
		}
		for line, want := range wantInelig {
			if got := ineligByLine[line]; got != want {
				t.Errorf("f3bools line %d ineligible reason = %q, want %q", line, got, want)
			}
		}
		for _, line := range []int{43, 51, 70, 78, 107, 116, 123, 150, 164, 173, 181, 184, 203, 248} {
			if _, ok := eligByLine[line]; !ok {
				t.Errorf("f3bools line %d expected Eligible; ineligible=%q", line, ineligByLine[line])
			}
		}
		if gt, ok := eligByLine[123]; ok && gt.allPostUsesInvalidated() {
			t.Errorf("ErrNilBoolLoopBackEdge line 123 unexpectedly invalidated; postUses=%+v", gt.postUses)
		}
	})

	t.Run("Finding 4: continue into ForStmt.Post and honest Unsupported[unclassified-use]", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f4post\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f4post`,                           // 1
			``,                                         // 2
			`type Iter struct{ Pos int }`,              // 3
			`func (it *Iter) Advance() { it.Pos++ }`,   // 4
			`func more() bool { return true }`,         // 5
			`func skip() bool { return true }`,         // 6
			`func loadIter() *Iter { return &Iter{} }`, // 7
			`func noop() {}`,                           // 8
			``,                                         // 9
			`func ContinueIntoForPostEligible(it *Iter) {`, // 10
			`	if it == nil {`,               // 11: Eligible!
			`		return`,                      // 12
			`	}`,                            // 13
			`	for ; more(); it.Advance() {`, // 14
			`		if skip() {`,                 // 15
			`			continue`,                   // 16
			`		}`,                           // 17
			`		return`,                      // 18
			`	}`,                            // 19
			`}`,                             // 20
			``,                              // 21
			`func LabeledContinueIntoForPostEligible(it *Iter) {`, // 22
			`	if it == nil {`,               // 23: Eligible!
			`		return`,                      // 24
			`	}`,                            // 25
			`outer:`,                        // 26
			`	for ; more(); it.Advance() {`, // 27
			`		for i := 0; i < 3; i++ {`,    // 28
			`			if skip() {`,                // 29
			`				continue outer`,            // 30
			`			}`,                          // 31
			`			return`,                     // 32
			`		}`,                           // 33
			`		return`,                      // 34
			`	}`,                            // 35
			`}`,                             // 36
			``,                              // 37
			`func GuardedContinueIntoForPostIneligible(it *Iter) {`, // 38
			`	if it == nil {`,               // 39: Ineligible (independently nil-guarded before continue!)
			`		return`,                      // 40
			`	}`,                            // 41
			`	for ; more(); it.Advance() {`, // 42
			`		if skip() {`,                 // 43
			`			if it == nil {`,             // 44: Ineligible (already guarded)
			`				return`,                    // 45
			`			}`,                          // 46
			`			continue`,                   // 47
			`		}`,                           // 48
			`		return`,                      // 49
			`	}`,                            // 50
			`}`,                             // 51
			``,                              // 52
			`func ReassignedContinueIntoForPostIneligible(it *Iter) {`, // 53
			`	if it == nil {`,               // 54: Ineligible (reassigned before dereference)
			`		return`,                      // 55
			`	}`,                            // 56
			`	for ; more(); it.Advance() {`, // 57
			`		if skip() {`,                 // 58
			`			it = loadIter()`,            // 59
			`			continue`,                   // 60
			`		}`,                           // 61
			`		return`,                      // 62
			`	}`,                            // 63
			`}`,                             // 64
			``,                              // 65
			`func UnreachableForPostIsUnclassified(it *Iter) {`, // 66
			`	if it == nil {`,               // 67: Unsupported[unclassified-use] (Post is unreachable, NOT guarded!)
			`		return`,                      // 68
			`	}`,                            // 69
			`	for ; more(); it.Advance() {`, // 70
			`		return`,                      // 71
			`	}`,                            // 72
			`}`,                             // 73
			``,                              // 74
			`func UnreachableAfterIfElseReturnIsUnclassified(it *Iter, flag bool) {`, // 75
			`	if it == nil {`, // 76: Unsupported[unclassified-use]
			`		return`,        // 77
			`	}`,              // 78
			`	if it != nil {`, // 79: guard on empty body (no use!) must NOT mask dead code!
			`		noop()`,        // 80
			`	}`,              // 81
			`	if flag {`,      // 82
			`		return`,        // 83
			`	} else {`,       // 84
			`		return`,        // 85
			`	}`,              // 86
			`	it.Advance()`,   // 87: unreachable dead code
			`}`,               // 88
			``,                // 89
			`func GuardedFallthroughToForPostIneligible(it *Iter) {`, // 90
			`	if it == nil {`,               // 91: Ineligible (independently nil-guarded before ForStmt.Post!)
			`		return`,                      // 92
			`	}`,                            // 93
			`	for ; more(); it.Advance() {`, // 94
			`		if it == nil {`,              // 95: Ineligible (already guarded by dominating nil check)
			`			return`,                     // 96
			`		}`,                           // 97
			`	}`,                            // 98
			`}`,                             // 99
			``,                              // 100
			`func ReassignedBeforeBreakPropagatesOut(it *Iter, flag bool) {`, // 101
			`	if it == nil {`,   // 102: Ineligible (reassigned before dereference via switch break!)
			`		return`,          // 103
			`	}`,                // 104
			`	switch {`,         // 105
			`	case flag:`,       // 106
			`		it = loadIter()`, // 107
			`		break`,           // 108: break in rest after reassign!
			`	default:`,         // 109
			`		return`,          // 110
			`	}`,                // 111
			`	it.Advance()`,     // 112
			`}`,                 // 113
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f4post.go"), src)

		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f4post): %v", err)
		}
		eligLines := make([]int, 0, len(targets))
		for _, gt := range targets {
			eligLines = append(eligLines, gt.site.Line)
		}
		wantElig := []int{11, 23}
		if !slices.Equal(eligLines, wantElig) {
			t.Fatalf("f4post eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v", eligLines, wantElig, ineligible, unsupported)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[39] != "subsequent dereference independently nil-guarded" {
			t.Errorf("f4post line 39 reason = %q, want independently nil-guarded", ineligByLine[39])
		}
		if ineligByLine[91] != "subsequent dereference independently nil-guarded" {
			t.Errorf("f4post line 91 reason = %q, want independently nil-guarded", ineligByLine[91])
		}
		if ineligByLine[102] != "reassigned before dereference" {
			t.Errorf("f4post line 102 reason = %q, want reassigned before dereference", ineligByLine[102])
		}
		if ineligByLine[44] != "already guarded by dominating nil check" {
			t.Errorf("f4post line 44 reason = %q, want already guarded by dominating nil check", ineligByLine[44])
		}
		if ineligByLine[95] != "already guarded by dominating nil check" {
			t.Errorf("f4post line 95 reason = %q, want already guarded by dominating nil check", ineligByLine[95])
		}
		if ineligByLine[54] != "reassigned before dereference" {
			t.Errorf("f4post line 54 reason = %q, want reassigned before dereference", ineligByLine[54])
		}
		if unsupported[unsupportedUnclassifiedUse] != 2 {
			t.Errorf("f4post unsupported[unclassified-use] = %d, want 2 (all=%v)",
				unsupported[unsupportedUnclassifiedUse], unsupported)
		}
	})

	t.Run("Finding 5: preserve bare non-nil across loops when all loop writes are guaranteed non-nil", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f5loop\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f5loop`,                     // 1
			``,                                   // 2
			`type Sub struct{ Y int }`,           // 3
			`type T struct {`,                    // 4
			`	X   int`,                           // 5
			`	Sub *Sub`,                          // 6
			`}`,                                  // 7
			`func load() *T { return &T{X: 1} }`, // 8
			`func mutateT(pp **T) { _ = pp }`,    // 9
			``,                                   // 10
			`func AllGuaranteedNonNilLoopWritesIneligible(n int, cond bool, xs []int) int {`, // 11
			`	u := &T{X: 1}`,            // 12
			`	sum := 0`,                 // 13
			`	for i := 0; i < n; i++ {`, // 14
			`		u = &T{X: i}`,            // 15
			`		if u == nil {`,           // 16: Ineligible (non-nil origin)
			`			return 0`,               // 17
			`		}`,                       // 18
			`		sum += u.X`,              // 19
			`	}`,                        // 20
			`	v := &T{X: 2}`,            // 21
			`	for i := 0; i < n; i++ {`, // 22
			`		if v == nil {`,           // 23: Ineligible (loop head preserved bare non-nil!)
			`			return 0`,               // 24
			`		}`,                       // 25
			`		sum += v.X`,              // 26
			`		if cond {`,               // 27
			`			v = &T{X: i}`,           // 28
			`		} else {`,                // 29
			`			v = v`,                  // 30: self-preserving!
			`		}`,                       // 31
			`	}`,                        // 32
			`	if v == nil {`,            // 33: Ineligible (preserved after loop!)
			`		return 0`,                // 34
			`	}`,                        // 35
			`	w := &T{X: 3}`,            // 36
			`	for range xs {`,           // 37
			`		if w == nil {`,           // 38: Ineligible (range loop preserves bare non-nil!)
			`			return 0`,               // 39
			`		}`,                       // 40
			`		sum += w.X`,              // 41
			`		w = new(T)`,              // 42
			`	}`,                        // 43
			`	return sum + v.X`,         // 44
			`}`,                         // 45
			``,                          // 46
			`func NegativeControlsLoopNonNil(n int, p *T) int {`, // 47
			`	u := &T{X: 1}`,             // 48
			`	sum := 0`,                  // 49
			`	for i := 0; i < n; i++ {`,  // 50
			`		u = load()`,               // 51: unproven write!
			`		if u == nil {`,            // 52: Eligible
			`			return 0`,                // 53
			`		}`,                        // 54
			`		sum += u.X`,               // 55
			`	}`,                         // 56
			`	u2 := &T{X: 1}`,            // 57
			`	for i := 0; i < n; i++ {`,  // 58
			`		if u2 == nil {`,           // 59: Eligible (back-edge write u2 = load() invalidates loop head!)
			`			return 0`,                // 60
			`		}`,                        // 61
			`		sum += u2.X`,              // 62
			`		u2 = load()`,              // 63
			`	}`,                         // 64
			`	u3 := &T{Sub: &Sub{Y: 1}}`, // 65
			`	for i := 0; i < n; i++ {`,  // 66
			`		if u3.Sub == nil {`,       // 67: Eligible (deeper u3.Sub MUST still be killed!)
			`			return 0`,                // 68
			`		}`,                        // 69
			`		sum += u3.Sub.Y`,          // 70
			`		u3 = &T{}`,                // 71
			`	}`,                         // 72
			`	u4 := &T{X: 1}`,            // 73
			`	pp := &u4`,                 // 74: address-taken!
			`	for i := 0; i < n; i++ {`,  // 75
			`		if u4 == nil {`,           // 76: Eligible (address-taken!)
			`			return 0`,                // 77
			`		}`,                        // 78
			`		sum += u4.X`,              // 79
			`		u4 = &T{}`,                // 80
			`		mutateT(pp)`,              // 81
			`	}`,                         // 82
			`	var u5 *T`,                 // 83: NOT proven non-nil on entry!
			`	for i := 0; i < n; i++ {`,  // 84
			`		if u5 == nil {`,           // 85: Eligible
			`			return 0`,                // 86
			`		}`,                        // 87
			`		sum += u5.X`,              // 88
			`		u5 = &T{}`,                // 89
			`	}`,                         // 90
			`	q := p`,                    // 91: eqAlias q == p must still be broken by p = &T{}!
			`	if p == nil {`,             // 92: guards both p and q at entry? No, guard AFTER loop!
			`		return 0`,                 // 93
			`	}`,                         // 94
			`	for i := 0; i < n; i++ {`,  // 95
			`		p = &T{X: i}`,             // 96: breaks q == p, preserves p non-nil!
			`		if p == nil {`,            // 97: Ineligible!
			`			return 0`,                // 98
			`		}`,                        // 99
			`		sum += p.X`,               // 100
			`	}`,                         // 101
			`	return sum + q.X`,          // 102
			`}`,                          // 103
			``,                           // 104
			`func LoopBreaksEqAndBoolLink(p *T, n int) int {`, // 105
			`	q := p`,                          // 106
			`	ok := p == nil`,                  // 107
			`	if p == nil {`,                   // 108: proves p (and q) non-nil
			`		return 0`,                       // 109
			`	}`,                               // 110
			`	p2 := load()`,                    // 111
			`	q2 := p2`,                        // 112: q2 == p2 (neither proven non-nil yet)
			`	for i := 0; i < n; i++ {`,        // 113
			`		p2 = &T{X: i}`,                  // 114: breaks q2 == p2
			`		_ = p2.X`,                       // 115
			`	}`,                               // 116
			`	if p2 == nil {`,                  // 117: Eligible (p2 not proven non-nil on entry)
			`		return 0`,                       // 118
			`	}`,                               // 119
			`	if q2 == nil {`,                  // 120: Eligible (q2 == p2 was broken in loop!)
			`		return 0`,                       // 121
			`	}`,                               // 122
			`	for i := 0; i < n; i++ {`,        // 123
			`		p = &T{X: i}`,                   // 124: kills ok boolLink referencing p!
			`	}`,                               // 125
			`	if !ok {`,                        // 126
			`		return p.X + q.X + p2.X + q2.X`, // 127
			`	}`,                               // 128
			`	return p.X + q.X + p2.X + q2.X`,  // 129
			`}`,                                // 130
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f5loop.go"), src)

		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f5loop): %v", err)
		}
		eligByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, line := range []int{16, 23, 33, 38, 97} {
			if ineligByLine[line] == "" {
				t.Errorf("f5loop line %d expected Ineligible; elig=%v", line, eligByLine[line])
			}
		}
		for _, line := range []int{52, 59, 67, 76, 85, 117, 120} {
			if !eligByLine[line] {
				t.Errorf("f5loop line %d expected Eligible; ineligible=%q", line, ineligByLine[line])
			}
		}
	})
}

func TestIndependentOracleClosureCFGAndLoopControlFlow(t *testing.T) {
	// Completely independent hand-written diagnostic-table oracle with ZERO
	// shared calls into guard_eligibility.go, verifying closure CFG reachability,
	// compound bool links, loop control flow, and IIFE alias preservation end-to-end.
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/cfglooporacle\n\ngo 1.25\n")
	src := strings.Join([]string{
		`package cfglooporacle`,                  // 1
		``,                                       // 2
		`import "errors"`,                        // 3
		``,                                       // 4
		`type User struct {`,                     // 5
		`	X      int`,                            // 6
		`	Ready  bool`,                           // 7
		`	Closed bool`,                           // 8
		`}`,                                      // 9
		`type Iter struct{ Pos int }`,            // 10
		`func (it *Iter) Advance() { it.Pos++ }`, // 11
		`type MyErr struct{ Msg string }`,        // 12
		`func (e *MyErr) Error() string { return e.Msg }`, // 13
		``, // 14
		`func normalize(u *User) *User { return u }`,                 // 15
		`func load() *User { return &User{X: 1} }`,                   // 16
		`func loadPair() (*User, error) { return &User{X: 1}, nil }`, // 17
		`func loadMyErr() *MyErr { return &MyErr{Msg: "e"} }`,        // 18
		`func more() bool { return true }`,                           // 19
		`func skip() bool { return true }`,                           // 20
		`func logPrint() {}`,                                         // 21
		``,                                                           // 22
		// --- Finding 1: CFG reachability for post-creation writes ---
		`func F1EarlyReturn(p *User, async bool) {`, // 23
		`	if p == nil {`,                       // 24: Eligible & Detected
		`		return`,                             // 25
		`	}`,                                   // 26
		`	if async {`,                          // 27
		`		go func() {`,                        // 28
		`			_ = p.X`,                           // 29 col 8: NG001 "p"
		`		}()`,                                // 30
		`		return`,                             // 31
		`	}`,                                   // 32
		`	p = normalize(p)`,                    // 33
		`	_ = p`,                               // 34
		`}`,                                    // 35
		``,                                     // 36
		`func F1IfElse(p *User, async bool) {`, // 37
		`	if p == nil {`,                       // 38: Eligible & Detected
		`		return`,                             // 39
		`	}`,                                   // 40
		`	if async {`,                          // 41
		`		go func() {`,                        // 42
		`			_ = p.X`,                           // 43 col 8: NG001 "p"
		`		}()`,                                // 44
		`	} else {`,                            // 45
		`		p = normalize(p)`,                   // 46
		`		_ = p`,                              // 47
		`	}`,                                   // 48
		`}`,                                    // 49
		``,                                     // 50
		`func F1SameBranchNeg(p *User, async bool) {`, // 51
		`	if p == nil {`,     // 52: Unsupported[non-inheritable-closure-only-deref]
		`		return`,           // 53
		`	}`,                 // 54
		`	if async {`,        // 55
		`		go func() {`,      // 56
		`			_ = p.X`,         // 57
		`		}()`,              // 58
		`		p = normalize(p)`, // 59
		`		_ = p`,            // 60
		`	}`,                 // 61
		`}`,                  // 62
		``,                   // 63
		// --- Finding 2: Preserve unmutated eqAliases across applySyncIIFEFacts ---
		`func F2SyncIIFEPreservesEq(p *User) int {`, // 64
		`	q := p`,        // 65
		`	func() {`,      // 66
		`		logPrint()`,   // 67
		`	}()`,           // 68
		`	if q == nil {`, // 69: Eligible & Detected
		`		return 0`,     // 70
		`	}`,             // 71
		`	return p.X`,    // 72 col 9: NG001 "p"
		`}`,              // 73
		``,               // 74
		`func F2SyncIIFERedundantSecond(p *User) int {`, // 75
		`	q := p`,        // 76
		`	func() {`,      // 77
		`		logPrint()`,   // 78
		`	}()`,           // 79
		`	if q == nil {`, // 80: Ineligible (independently guarded by line 83)
		`		return 0`,     // 81
		`	}`,             // 82
		`	if p == nil {`, // 83: Ineligible (already guarded by dominating nil check via q == p)
		`		return 0`,     // 84
		`	}`,             // 85
		`	return p.X`,    // 86
		`}`,              // 87
		``,               // 88
		`func F2SyncIIFEWriteBreaksEq(p *User) int {`, // 89
		`	q := p`,        // 90
		`	func() {`,      // 91
		`		p = load()`,   // 92
		`	}()`,           // 93
		`	if q == nil {`, // 94: unused q
		`		return 0`,     // 95
		`	}`,             // 96
		`	if p == nil {`, // 97: Eligible & Detected (q == p was broken!)
		`		return 0`,     // 98
		`	}`,             // 99
		`	return p.X`,    // 100 col 9: NG001 "p"
		`}`,              // 101
		``,               // 102
		// --- Finding 3: Full whenTrue/whenFalse bool-stored guards ---
		`func F3BoolStoredGuards(p, q *User, err error, flag bool) int {`, // 103
		`	okAnd := p != nil && p.Ready`,                                   // 104
		`	if !okAnd {`,                                                    // 105
		`		return 0`,                                                      // 106
		`	}`,                                                              // 107
		`	if p == nil {`,                                                  // 108: Ineligible (already guarded)
		`		return 0`,                                                      // 109
		`	}`,                                                              // 110
		`	badOr := q == nil || q.Closed`,                                  // 111
		`	if badOr {`,                                                     // 112
		`		return 0`,                                                      // 113
		`	}`,                                                              // 114
		`	if q == nil {`,                                                  // 115: Ineligible (already guarded)
		`		return 0`,                                                      // 116
		`	}`,                                                              // 117
		`	val, err1 := loadPair()`,                                        // 118
		`	okErr := err1 == nil`,                                           // 119
		`	if !okErr {`,                                                    // 120
		`		return 0`,                                                      // 121
		`	}`,                                                              // 122
		`	if val == nil {`,                                                // 123: Ineligible (error-checked)
		`		return 0`,                                                      // 124
		`	}`,                                                              // 125
		`	var t *MyErr`,                                                   // 126
		`	okAs := errors.As(err, &t)`,                                     // 127
		`	if !okAs {`,                                                     // 128
		`		return 0`,                                                      // 129
		`	}`,                                                              // 130
		`	if t == nil {`,                                                  // 131: Ineligible (errors.As true branch)
		`		return 0`,                                                      // 132
		`	}`,                                                              // 133
		`	var tNeg *MyErr`,                                                // 134
		`	okAsNeg := errors.As(err, &tNeg)`,                               // 135
		`	tNeg = loadMyErr()`,                                             // 136: overwrites tNeg!
		`	if !okAsNeg {`,                                                  // 137
		`		return 0`,                                                      // 138
		`	}`,                                                              // 139
		`	if tNeg == nil {`,                                               // 140: Eligible & Detected
		`		return 0`,                                                      // 141
		`	}`,                                                              // 142
		`	valNeg, errNeg := loadPair()`,                                   // 143
		`	okErrNeg := errNeg == nil`,                                      // 144
		`	okErrNeg = flag`,                                                // 145: overwrites okErrNeg!
		`	if !okErrNeg {`,                                                 // 146
		`		return 0`,                                                      // 147
		`	}`,                                                              // 148
		`	if valNeg == nil {`,                                             // 149: Eligible & Detected
		`		return 0`,                                                      // 150
		`	}`,                                                              // 151
		`	return p.X + q.X + val.X + len(t.Msg) + len(tNeg.Msg) + valNeg.X`, // 152 (tNeg@46, valNeg@58)
		`}`, // 153
		``,  // 154
		// --- Finding 4: Continue into ForStmt.Post + unclassified-use ---
		`func F4ContinueIntoForPost(it *Iter) {`, // 155
		`	if it == nil {`,                        // 156: Eligible & Detected
		`		return`,                               // 157
		`	}`,                                     // 158
		`	for ; more(); it.Advance() {`,          // 159 col 16: NG001 "it"
		`		if skip() {`,                          // 160
		`			continue`,                            // 161
		`		}`,                                    // 162
		`		return`,                               // 163
		`	}`,                                     // 164
		`}`,                                      // 165
		``,                                       // 166
		`func F4UnreachablePostUnclassified(it *Iter) {`, // 167
		`	if it == nil {`,               // 168: Unsupported[unclassified-use]
		`		return`,                      // 169
		`	}`,                            // 170
		`	for ; more(); it.Advance() {`, // 171
		`		return`,                      // 172
		`	}`,                            // 173
		`}`,                             // 174
		``,                              // 175
		// --- Finding 5: Preserve bare non-nil across loops ---
		`func F5LoopGuaranteedNonNil(n int) int {`, // 176
		`	u := &User{X: 1}`,                        // 177
		`	sum := 0`,                                // 178
		`	for i := 0; i < n; i++ {`,                // 179
		`		if u == nil {`,                          // 180: Ineligible (non-nil preserved across loop!)
		`			return 0`,                              // 181
		`		}`,                                      // 182
		`		sum += u.X`,                             // 183
		`		u = &User{X: i}`,                        // 184
		`	}`,                                       // 185
		`	return sum`,                              // 186
		`}`,                                        // 187
		``,                                         // 188
		`func F5LoopUnprovenWriteNeg(n int) int {`, // 189
		`	u := &User{X: 1}`,                        // 190
		`	sum := 0`,                                // 191
		`	for i := 0; i < n; i++ {`,                // 192
		`		u = load()`,                             // 193
		`		if u == nil {`,                          // 194: Eligible & Detected
		`			return 0`,                              // 195
		`		}`,                                      // 196
		`		sum += u.X`,                             // 197 col 10: NG001 "u"
		`	}`,                                       // 198
		`	return sum`,                              // 199
		`}`,                                        // 200
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "cfglooporacle.go"), src)

	type oracleRule struct {
		guardLine int
		diagLine  int
		diagCol   int
		category  string
		message   string
	}
	rules := []oracleRule{
		{guardLine: 24, diagLine: 29, diagCol: 8, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
		{guardLine: 38, diagLine: 43, diagCol: 8, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
		{guardLine: 69, diagLine: 72, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
		{guardLine: 97, diagLine: 100, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
		{guardLine: 140, diagLine: 152, diagCol: 46, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "tNeg"`},
		{guardLine: 149, diagLine: 152, diagCol: 58, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "valNeg"`},
		{guardLine: 156, diagLine: 159, diagCol: 16, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "it"`},
		{guardLine: 194, diagLine: 197, diagCol: 10, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "u"`},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "cfg_loop_handwritten_oracle",
			Doc:  "independent hand-written oracle for closure CFG reachability and loop control flow",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						ifStmt, ok := n.(*ast.IfStmt)
						if !ok {
							return true
						}
						if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
							mutatedLines[tf.Line(ifStmt.Pos())] = true
						}
						return true
					})
					for _, r := range rules {
						if mutatedLines[r.guardLine] {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
								Category: r.category,
								Message:  r.message,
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
		t.Fatalf("runGuardDeletionPackages(cfglooporacle): %v", err)
	}

	wantEligibleLines := []int{24, 38, 69, 97, 140, 149, 156, 194}
	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("cfglooporacle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
		rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("cfglooporacle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		80:  "subsequent dereference independently nil-guarded",
		83:  "already guarded by dominating nil check",
		94:  ineligibleNoSubsequentUse,
		108: "already guarded by dominating nil check",
		115: "already guarded by dominating nil check",
		123: "pointer from error-checked (T, error) call",
		131: "errors.As/errors.AsType target on true branch",
		180: "non-nil origin: address-of expression (&...)",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("cfglooporacle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("cfglooporacle Ineligible line %d reason = %q, want %q", line, got, wantReason)
		}
	}

	wantUnsupported := map[string]int{
		unsupportedNonInheritableClosureOnlyDeref: 1, // line 52
		unsupportedUnclassifiedUse:                1, // line 168
	}
	if rep.Unsupported != 2 {
		t.Fatalf("cfglooporacle Unsupported = %d, want 2; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
	}
	for reason, wantCount := range wantUnsupported {
		if got := rep.UnsupportedByReason[reason]; got != wantCount {
			t.Errorf("cfglooporacle UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
		}
	}
}

func TestBoolLinkAndCFGReachabilityHelperEdgeCases(t *testing.T) {
	// Fast direct unit tests for helper algebra and CFG reachability edge cases.
	pkg := types.NewPackage("example.com/helper", "helper")
	intT := types.Typ[types.Int]
	ptrT := types.NewPointer(intT)
	errT := types.Universe.Lookup("error").Type()
	vP := types.NewVar(token.NoPos, pkg, "p", ptrT)
	vQ := types.NewVar(token.NoPos, pkg, "q", ptrT)
	vErr1 := types.NewVar(token.NoPos, pkg, "err1", errT)
	vErr2 := types.NewVar(token.NoPos, pkg, "err2", errT)
	vB1 := types.NewVar(token.NoPos, pkg, "b1", types.Typ[types.Bool])
	vB2 := types.NewVar(token.NoPos, pkg, "b2", types.Typ[types.Bool])
	vIdx := types.NewVar(token.NoPos, pkg, "idx", intT)
	fldU := types.NewField(token.NoPos, pkg, "U", ptrT, false)

	pt := newPathTable()
	idP := pt.bareVar(vP)
	idQ := pt.bareVar(vQ)
	gpPU := guardPath{root: vP, segs: []pathSeg{{kind: segField, field: fldU}}}
	idPU := pt.intern(gpPU)
	gpPIdx := guardPath{root: vP, segs: []pathSeg{{kind: segIndexVar, indexVar: vIdx}}}
	idPIdx := pt.intern(gpPIdx)

	// boolGuardLink algebra: branch, swapped, unionVars, intersectVars, intersect/join/filter.
	var nilLink *boolGuardLink
	if !nilLink.branch(true).isEmpty() || nilLink.swapped() != nil {
		t.Fatal("nil boolGuardLink should return empty branch and nil swap")
	}
	linkA := newBoolGuardLink(pt,
		boolBranchFacts{nonNil: []pathID{idP, idPU}, errNil: []*types.Var{vErr1, vErr2}, errorsAs: []*types.Var{vQ}},
		boolBranchFacts{knownNil: []pathID{idP}},
	)
	linkB := newBoolGuardLink(pt,
		boolBranchFacts{nonNil: []pathID{idP}, errNil: []*types.Var{vErr2}, errorsAs: []*types.Var{vQ}},
		boolBranchFacts{knownNil: []pathID{idQ}},
	)
	if !slices.Equal(linkA.branch(false).knownNil, []pathID{idP}) {
		t.Fatalf("branch(false) = %v, want [%d]", linkA.branch(false).knownNil, idP)
	}
	if sw := linkA.swapped(); sw == nil || !slices.Equal(sw.whenFalse.errNil, []*types.Var{vErr1, vErr2}) {
		t.Fatalf("swapped() unexpected: %+v", sw)
	}
	if inter := intersectTwoBoolGuardLinks(pt, linkA, linkB); inter == nil ||
		!slices.Equal(inter.whenTrue.nonNil, []pathID{idP}) ||
		!slices.Equal(inter.whenTrue.errNil, []*types.Var{vErr2}) ||
		!slices.Equal(inter.whenTrue.errorsAs, []*types.Var{vQ}) {
		t.Fatalf("intersectTwoBoolGuardLinks = %+v", inter)
	}
	if intersectTwoBoolGuardLinks(pt, nilLink, linkA) != nil {
		t.Fatal("intersect with nil should be nil")
	}
	if joined := joinBoolNilLinkMaps(pt,
		map[*types.Var]*boolGuardLink{vB1: linkA},
		map[*types.Var]*boolGuardLink{vB2: linkB},
		map[pathID]bool{idP: true},
		map[pathID]bool{idPU: true},
	); joined == nil || joined[vB1] == nil || joined[vB2] == nil {
		t.Fatalf("joinBoolNilLinkMaps vacuous preservation failed: %+v", joined)
	}
	if filt := filterBoolGuardLink(pt, linkA,
		func(id pathID) bool { return id == idP },
		func(v *types.Var) bool { return v == vErr1 || v == vQ },
	); filt == nil || !slices.Equal(filt.whenTrue.nonNil, []pathID{idP}) ||
		!slices.Equal(filt.whenTrue.errNil, []*types.Var{vErr1}) ||
		!slices.Equal(filt.whenTrue.errorsAs, []*types.Var{vQ}) {
		t.Fatalf("filterBoolGuardLink = %+v", filt)
	}
	if filterBoolGuardLink(pt, nilLink, func(pathID) bool { return true }, func(*types.Var) bool { return true }) != nil {
		t.Fatal("filterBoolGuardLink(nil) should be nil")
	}

	// clearAllPendingLinksOnFact (both delete-empty and keep-non-empty).
	facts := map[pathID]ptrFacts{
		idP: {fromErrVar: vErr1, boolLink: linkA},
		idQ: {fromErrVar: vErr1, nilGuarded: true},
	}
	clearAllPendingLinksOnFact(facts, idP, facts[idP])
	if _, exists := facts[idP]; exists {
		t.Fatal("clearAllPendingLinksOnFact should delete empty fact")
	}
	clearAllPendingLinksOnFact(facts, idQ, facts[idQ])
	if pf, exists := facts[idQ]; !exists || pf.fromErrVar != nil || !pf.nilGuarded {
		t.Fatalf("clearAllPendingLinksOnFact should preserve nilGuarded: %+v", pf)
	}

	// joinErrLinks & joinAliasStopReasons.
	el := joinErrLinks(
		map[pathID]*types.Var{idP: vErr1, idQ: vErr2},
		map[pathID]*types.Var{idP: vErr1, idPU: vErr2},
		map[pathID]bool{idPU: true},
		map[pathID]bool{idQ: true},
	)
	if el[idP] != vErr1 || el[idQ] != vErr2 || el[idPU] != vErr2 {
		t.Fatalf("joinErrLinks = %v", el)
	}
	if joinAliasStopReasons(aliasStoppedByGuard, aliasStoppedByReassign) != aliasStoppedByGuard ||
		joinAliasStopReasons(aliasStoppedByExit, aliasStoppedByReassign) != aliasStoppedByReassign ||
		joinAliasStopReasons(aliasStoppedByExit, aliasStoppedByUse) != aliasStoppedByUse ||
		joinAliasStopReasons(aliasStoppedByExit, aliasNotStopped) != aliasStoppedByExit {
		t.Fatal("joinAliasStopReasons unexpected precedence")
	}

	// killBoolNilLinksForAddrPath / StrictSubPaths / Var & killErrLinksForAddrPath / StrictSubPaths.
	linkIdx := newBoolGuardLink(pt, boolBranchFacts{nonNil: []pathID{idPIdx}}, boolBranchFacts{})
	bmap := map[*types.Var]*boolGuardLink{vB1: linkA, vB2: linkIdx}
	killBoolNilLinksForAddrPath(pt, bareVarPath(vB1), bmap)
	if _, exists := bmap[vB1]; exists {
		t.Fatal("killBoolNilLinksForAddrPath should remove bool var itself")
	}
	killBoolNilLinksForAddrPath(pt, bareVarPath(vIdx), bmap)
	if _, exists := bmap[vB2]; exists {
		t.Fatal("killBoolNilLinksForAddrPath should remove link using index key prefix")
	}
	bmap = map[*types.Var]*boolGuardLink{vB1: linkA, vB2: linkIdx}
	killBoolNilLinksForAddrPath(pt, bareVarPath(vErr1), bmap)
	if _, exists := bmap[vB1]; exists {
		t.Fatal("killBoolNilLinksForAddrPath should remove link referencing err var")
	}
	killBoolNilLinksForStrictSubPaths(pt, vP, bmap)
	if _, exists := bmap[vB2]; exists {
		t.Fatal("killBoolNilLinksForStrictSubPaths should remove link referencing p[idx]")
	}
	bmap = map[*types.Var]*boolGuardLink{vB1: linkA, vB2: linkIdx}
	killBoolNilLinksForVar(pt, vB1, bmap)
	killBoolNilLinksForVar(pt, vP, bmap)
	if len(bmap) != 0 {
		t.Fatalf("killBoolNilLinksForVar left %v", bmap)
	}

	emap := map[pathID]*types.Var{idP: vErr1, idPU: vErr2, idPIdx: vErr2}
	killErrLinksForAddrPath(pt, bareVarPath(vErr1), emap)
	if _, exists := emap[idP]; exists {
		t.Fatal("killErrLinksForAddrPath should kill entry matching err var")
	}
	killErrLinksForStrictSubPaths(pt, vP, emap)
	if len(emap) != 0 {
		t.Fatalf("killErrLinksForStrictSubPaths left %v", emap)
	}

	// CFG reachability helpers: all 4 loop back-edge shapes & defensive fallbacks.
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "cfgtest.go", `package p
func f(xs []int, cond bool) {
	for i := 0; i < 3; i++ { _ = i }
	for cond { _ = cond }
	for { break }
	for range xs { _ = xs }
	_ = func() { _ = cond }
}
`, 0)
	if err != nil {
		t.Fatalf("ParseFile: %v", err)
	}
	fn := file.Decls[0].(*ast.FuncDecl)
	forPost := fn.Body.List[0].(*ast.ForStmt)
	forCond := fn.Body.List[1].(*ast.ForStmt)
	forBare := fn.Body.List[2].(*ast.ForStmt)
	rangeSt := fn.Body.List[3].(*ast.RangeStmt)
	lit := fn.Body.List[4].(*ast.AssignStmt).Rhs[0].(*ast.FuncLit)

	vForPost := types.NewVar(forPost.Body.Lbrace+1, pkg, "fp", ptrT)
	vForCond := types.NewVar(forCond.Body.Lbrace+1, pkg, "fc", ptrT)
	vForBare := types.NewVar(forBare.Body.Lbrace+1, pkg, "fb", ptrT)
	vRange := types.NewVar(rangeSt.Body.Lbrace+1, pkg, "fr", ptrT)
	scope := &funcScopeInfo{
		body:         fn.Body,
		go122LoopVar: true,
	}
	if isFreshLoopBackEdgeTarget(nil, vP, scope) {
		t.Fatal("nil block should not be fresh loop back-edge target")
	}
	if !isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindRangeLoop, Stmt: rangeSt}, vRange, scope) ||
		!isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindForPost, Stmt: forPost}, vForPost, scope) ||
		!isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindForLoop, Stmt: forCond}, vForCond, scope) ||
		!isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindForBody, Stmt: forBare}, vForBare, scope) ||
		isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindForLoop, Stmt: forPost}, vForPost, scope) {
		t.Fatal("isFreshLoopBackEdgeTarget mismatch across loop shapes")
	}
	if scope.isLitReachableFromSelf(vP, lit) {
		t.Fatal("straight-line lit should not be reachable from self")
	}
	if scope.isRangeLoopReachableFromLit(vP, lit, rangeSt, nil) {
		t.Fatal("prior rangeSt should not be reachable from later lit")
	}
	// Defensive fallback when scope has no CFG (body == nil).
	noCFG := &funcScopeInfo{hasGoto: false}
	if !noCFG.isLitReachableFromSelf(vP, lit) {
		t.Fatal("nil CFG should conservatively return true for isLitReachableFromSelf")
	}
	if !noCFG.isRangeLoopReachableFromLit(vP, lit, rangeSt, map[ast.Node]bool{rangeSt: true}) {
		t.Fatal("nil CFG should fall back to activeLoops for isRangeLoopReachableFromLit")
	}
	if noCFG.isWriteReachableFromLit(vP, lit, varWrite{pos: forPost.Pos(), forPostLoop: forPost}, nil) {
		t.Fatal("fallback should return false for prior write outside active loops")
	}
	if !noCFG.isWriteReachableFromLit(vP, lit, varWrite{pos: lit.Pos() + 1}, nil) {
		t.Fatal("fallback should return true for later lexical write")
	}
	if !noCFG.isWriteReachableFromLit(vP, lit, varWrite{pos: forPost.Pos(), loops: map[ast.Node]bool{forPost: true}}, map[ast.Node]bool{forPost: true}) {
		t.Fatal("fallback should return true for active loop write of non-fresh var")
	}
}

// TestIndependentOracleClosureInheritanceConversionsAndBreaks is an independent
// hand-written oracle test (sharing zero helpers with guard_deletion.go,
// guard_eligibility.go, or guard_paths.go) covering:
//   - [R-CLOSURE] / F2-20 / F2-22 closure model (IIFE full inline
//     inheritance + kept eqAliases, non-IIFE inheritable bare-local eqAliases,
//     compound/non-inheritable pair drops, and direct FuncLit param seeding for
//     IIFE / go / defer).
//   - classifyUnsupportedGuard routing break edges through
//     classifyEscapingBreakGuardUse even with zero intervening uses.
//   - Transparent non-unsafe pointer conversions ((*U)(p), SPtr(p)),
//     non-transparent unsafe.Pointer conversions, and slice-to-array-pointer
//     conversions ((*[N]T)(s) with N>0 vs N==0 vs nil).
//   - cond() unequal-edge knownNil transfer (F1-01) and strict
//     predeclared true/false literal-only constant folding.
func TestIndependentOracleClosureInheritanceConversionsAndBreaks(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureconvoracle\n\ngo 1.24\n")

	srcLines := []string{
		`package closureconvoracle`,
		``,
		`import "unsafe"`,
		``,
		`type User struct {`,
		`	X    int`,
		`	Name string`,
		`}`,
		`type UserAlias struct {`,
		`	X    int`,
		`	Name string`,
		`}`,
		`type UserPtr *User`,
		`type DB struct{ Host string }`,
		`type Req struct{ User *User }`,
		`type Config struct{ DB *DB }`,
		``,
		`func loadUser() *User            { return nil }`,
		`func openUser() (*User, error)   { return nil, nil }`,
		`func sinkAny(any)                {}`,
		``,
		// --- Finding 1a: IIFE & non-IIFE bare-local eqAliases ---
		`func F1IIFESoleEqGuardEligible(p *User) {`,
		`	q := p`,
		`	func() {`,
		`		if q == nil { // G:iife-sole-eq`,
		`			return`,
		`		}`,
		`		_ = p.X // D:iife-sole-eq`,
		`	}()`,
		`}`,
		``,
		`func F1IIFERedundantEqGuardIneligible(p *User) {`,
		`	q := p`,
		`	func() {`,
		`		if q == nil { // I:iife-eq-first`,
		`			return`,
		`		}`,
		`		if p == nil { // I:iife-eq-second`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}()`,
		`}`,
		``,
		`func F1GoSoleBareLocalEqEligible(p *User) {`,
		`	q := p`,
		`	go func() {`,
		`		if q == nil { // G:go-sole-eq`,
		`			return`,
		`		}`,
		`		_ = p.X // D:go-sole-eq`,
		`	}()`,
		`}`,
		``,
		`func F1GoCompoundEqDroppedEligible(req *Req) {`,
		`	if req == nil { // G:go-compound-outer-req`,
		`		return`,
		`	}`,
		`	u := req.User // D:go-compound-outer-req`,
		`	go func() {`,
		`		if u == nil {`,
		`			return`,
		`		}`,
		`		if req.User == nil { // G:go-compound-eq-dropped`,
		`			return`,
		`		}`,
		`		_ = req.User.Name // D:go-compound-eq-dropped`,
		`	}()`,
		`}`,
		``,
		`func F1GoNonInheritableBareEqDroppedEligible(p *User) {`,
		`	q := p`,
		`	go func() {`,
		`		if q == nil {`,
		`			return`,
		`		}`,
		`		if p == nil { // G:go-noninheritable-eq-dropped`,
		`			return`,
		`		}`,
		`		_ = p.X // D:go-noninheritable-eq-dropped`,
		`	}()`,
		`	p = nil`,
		`}`,
		``,
		// --- Finding 1b: Direct IIFE full inline inheritance ---
		`func F1IIFECompoundAndMapAndErrInheritance(req *Req, m map[string]*User, k string) {`,
		`	if req == nil { // G:iife-req-outer`,
		`		return`,
		`	}`,
		`	if req.User == nil { // I:iife-req-user-outer`,
		`		return`,
		`	}`,
		`	func() {`,
		`		if req.User == nil { // I:iife-req-user-inner`,
		`			return`,
		`		}`,
		`		_ = req.User.Name`,
		`	}()`,
		`	cfg := &Config{DB: &DB{Host: "localhost"}}`,
		`	func() {`,
		`		if cfg.DB == nil { // I:iife-cfg-db-inner`,
		`			return`,
		`		}`,
		`		_ = cfg.DB.Host`,
		`	}()`,
		`	if m[k] != nil {`,
		`		func() {`,
		`			if m[k] == nil { // I:iife-map-lookup-inner`,
		`				return`,
		`			}`,
		`			_ = m[k].X`,
		`		}()`,
		`	}`,
		`	res, err := openUser()`,
		`	func() {`,
		`		if err != nil {`,
		`			return`,
		`		}`,
		`		if res == nil { // I:iife-err-link-inner`,
		`			return`,
		`		}`,
		`		_ = res.X`,
		`	}()`,
		`}`,
		``,
		`func F1IIFEOuterCompoundGuardEligible(req *Req) {`,
		`	if req == nil { // G:iife-outer-req`,
		`		return`,
		`	}`,
		`	if req.User == nil { // G:iife-outer-req-user`,
		`		return`,
		`	}`,
		`	func() {`,
		`		_ = req.User.Name // D:iife-outer-req-user`,
		`	}()`,
		`}`,
		``,
		// --- Finding 1c: Direct FuncLit parameter seeding (IIFE, go, defer) ---
		`func F1GoParamSeedOuterEligible(p *User) {`,
		`	if p == nil { // G:go-param-outer`,
		`		return`,
		`	}`,
		`	go func(q *User) {`,
		`		_ = q.X // D:go-param-outer`,
		`	}(p)`,
		`	p = nil`,
		`}`,
		``,
		`func F1GoParamSeedRedundantInnerIneligible(p *User) {`,
		`	if p == nil { // I:go-param-red-outer`,
		`		return`,
		`	}`,
		`	go func(q *User) {`,
		`		if q == nil { // I:go-param-red-inner`,
		`			return`,
		`		}`,
		`		_ = q.X`,
		`	}(p)`,
		`	p = nil`,
		`}`,
		``,
		`func F1DeferParamSeedOuterEligible(p *User) {`,
		`	if p == nil { // G:defer-param-outer`,
		`		return`,
		`	}`,
		`	defer func(q *User) {`,
		`		_ = q.X // D:defer-param-outer`,
		`	}(p)`,
		`	p = nil`,
		`}`,
		``,
		`func F1DeferParamSeedRedundantInnerIneligible(p *User) {`,
		`	if p == nil { // I:defer-param-red-outer`,
		`		return`,
		`	}`,
		`	defer func(q *User) {`,
		`		if q == nil { // I:defer-param-red-inner`,
		`			return`,
		`		}`,
		`		_ = q.X`,
		`	}(p)`,
		`	p = nil`,
		`}`,
		``,
		`func F1GoCompoundParamSeedEligible(req *Req) {`,
		`	if req == nil { // G:go-comp-param-req`,
		`		return`,
		`	}`,
		`	if req.User == nil { // G:go-comp-param-user`,
		`		return`,
		`	}`,
		`	go func(u *User) {`,
		`		_ = u.Name // D:go-comp-param-user`,
		`	}(req.User)`,
		`}`,
		``,
		`func F1GoCompoundParamSeedRedundantIneligible(req *Req) {`,
		`	if req == nil { // G:go-comp-red-req`,
		`		return`,
		`	}`,
		`	if req.User == nil { // I:go-comp-red-outer`,
		`		return`,
		`	}`,
		`	go func(u *User) {`,
		`		if u == nil { // I:go-comp-red-inner`,
		`			return`,
		`		}`,
		`		_ = u.Name`,
		`	}(req.User)`,
		`}`,
		``,
		`func F1IIFEParamSeedWriteBackIneligible() {`,
		`	req := &Req{User: loadUser()}`,
		`	func(r *Req) {`,
		`		r.User = &User{Name: "ok"}`,
		`	}(req)`,
		`	if req.User == nil { // I:iife-param-writeback`,
		`		return`,
		`	}`,
		`	_ = req.User.Name`,
		`}`,
		``,
		`func F1GoParamLinkedToInheritableArgEligible(p *User) {`,
		`	go func(q *User) {`,
		`		if q == nil { // G:go-param-eq-arg`,
		`			return`,
		`		}`,
		`		_ = p.X // D:go-param-eq-arg`,
		`	}(p)`,
		`}`,
		``,
		// --- Finding 2: Enclosing break edges with NO intervening use ---
		`func F2ForBreakNoInterveningUse(p *User) int {`,
		`	for {`,
		`		if p == nil { // G:for-break-after`,
		`			return 0`,
		`		}`,
		`		break`,
		`	}`,
		`	return p.X // D:for-break-after`,
		`}`,
		``,
		`func F2SwitchBreakNoInterveningUse(p *User, k int) int {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // G:switch-break-after`,
		`			return 0`,
		`		}`,
		`		break`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X // D:switch-break-after`,
		`}`,
		``,
		`func F2LabeledNestedBreakNoInterveningUse(p *User) int {`,
		`outer:`,
		`	for {`,
		`		for {`,
		`			if p == nil { // G:labeled-break-after`,
		`				return 0`,
		`			}`,
		`			break outer`,
		`		}`,
		`	}`,
		`	return p.X // D:labeled-break-after`,
		`}`,
		``,
		`func F2NestedLoopBreakBackEdgeNoInterveningUse(p *User, c bool) int {`,
		`	for c {`,
		`		if c {`,
		`			_ = p.X`,
		`		}`,
		`		for {`,
		`			if p == nil { // I:nested-break-backedge`,
		`				return 0`,
		`			}`,
		`			break`,
		`		}`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		`func F2SelectBreakNoInterveningUse(p *User, ch <-chan struct{}) int {`,
		`	select {`,
		`	case <-ch:`,
		`		if p == nil { // G:select-break-after`,
		`			return 0`,
		`		}`,
		`		break`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X // D:select-break-after`,
		`}`,
		``,
		// --- Finding 3: Pointer conversions & slice-to-array-pointer conversions ---
		`func F3PtrConvTransparentRedundantIneligible(p *User) {`,
		`	if p == nil { // I:ptrconv-outer`,
		`		return`,
		`	}`,
		`	q := (*UserAlias)(p)`,
		`	if q == nil { // I:ptrconv-inner`,
		`		return`,
		`	}`,
		`	_ = q.X`,
		`}`,
		``,
		`func F3NamedPtrConvTransparentRedundantIneligible(p *User) {`,
		`	if p == nil { // I:named-ptrconv-outer`,
		`		return`,
		`	}`,
		`	q := UserPtr(p)`,
		`	if q == nil { // I:named-ptrconv-inner`,
		`		return`,
		`	}`,
		`	_ = q.X`,
		`}`,
		``,
		`func F3PtrConvReverseAliasEligible(p *User) {`,
		`	q := (*UserAlias)(p)`,
		`	if q == nil { // G:ptrconv-rev-alias`,
		`		return`,
		`	}`,
		`	_ = p.X // D:ptrconv-rev-alias`,
		`}`,
		``,
		`func F3PtrConvForwardAliasEligible(p *User) {`,
		`	if p == nil { // G:ptrconv-fwd-alias`,
		`		return`,
		`	}`,
		`	q := (*UserAlias)(p)`,
		`	_ = q.X // D:ptrconv-fwd-alias`,
		`}`,
		``,
		`func F3PtrConvAddrOfOriginIneligible() {`,
		`	q := (*UserAlias)(&User{X: 7})`,
		`	if q == nil { // I:ptrconv-addrof`,
		`		return`,
		`	}`,
		`	_ = q.X`,
		`}`,
		``,
		`func F3UnsafePtrConvNotTransparentEligible(p *User) {`,
		`	if p == nil { // U:unsafe-outer-untracked`,
		`		return`,
		`	}`,
		`	q := (*UserAlias)(unsafe.Pointer(p))`,
		`	if q == nil { // G:unsafe-ptrconv-inner`,
		`		return`,
		`	}`,
		`	_ = q.X // D:unsafe-ptrconv-inner`,
		`}`,
		``,
		`func F3SliceToArrayPtrConversions(s []byte) {`,
		`	a4 := (*[4]byte)(s)`,
		`	if a4 == nil { // I:slice-arr4`,
		`		return`,
		`	}`,
		`	_ = a4[0]`,
		`	a0 := (*[0]byte)(s)`,
		`	if a0 == nil { // G:slice-arr0`,
		`		return`,
		`	}`,
		`	_ = *a0 // D:slice-arr0`,
		`	aNil := (*[4]byte)(nil)`,
		`	if aNil == nil { // G:slice-arrnil`,
		`		return`,
		`	}`,
		`	_ = aNil[0] // D:slice-arrnil`,
		`}`,
		``,
		// --- Finding 5: cond() unequal-edge knownNil transfer & literal-only bool consts ---
		`func F5UnequalKnownNilAndChainIneligible(p, q *User) {`,
		`	if q == nil && p != q {`,
		`		if p == nil { // I:unequal-and-chain`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`}`,
		``,
		`func F5UnequalKnownNilOrExitIneligible(p, q *User) {`,
		`	if q != nil || p == q {`,
		`		return`,
		`	}`,
		`	if p == nil { // I:unequal-or-exit`,
		`		return`,
		`	}`,
		`	_ = p.X`,
		`}`,
		``,
		`func F5UnequalKnownNilPriorBranchAndEqIneligible(p, q *User) {`,
		`	r := p`,
		`	if q == nil {`,
		`		if p != q {`,
		`			if r == nil { // I:unequal-prior-eq`,
		`				return`,
		`			}`,
		`			_ = r.X`,
		`		}`,
		`	}`,
		`}`,
		``,
		`func F5UnequalKnownNilZeroVarIneligible(p *User) {`,
		`	var q *User`,
		`	if p != q {`,
		`		if p == nil { // I:unequal-zero-var`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`}`,
		``,
		`func F5UnequalMergedKnownNilNegEligible(p, q *User, c bool) {`,
		`	if c {`,
		`		if q != nil {`,
		`			return`,
		`		}`,
		`	}`,
		`	if p != q {`,
		`		if p == nil { // G:unequal-merged-neg`,
		`			return`,
		`		}`,
		`		_ = p.X // D:unequal-merged-neg`,
		`	}`,
		`}`,
		``,
		`func F5NamedBoolConstNotFoldedEligible(p *User) {`,
		`	const debug = false`,
		`	if debug {`,
		`		return`,
		`	}`,
		`	if p == nil { // G:named-const-debug`,
		`		return`,
		`	}`,
		`	_ = p.X // D:named-const-debug`,
		`}`,
		``,
		`func F5NamedBoolConstForTrueNotFoldedEligible(p *User) {`,
		`	const enabled = true`,
		`	for enabled {`,
		`		p = &User{X: 1}`,
		`		break`,
		`	}`,
		`	if p == nil { // G:named-const-for`,
		`		return`,
		`	}`,
		`	_ = p.X // D:named-const-for`,
		`}`,
		``,
		`func F5NamedBoolConstLinkCompareNotFoldedEligible(p *User) {`,
		`	const enabled = true`,
		`	valid := p != nil`,
		`	if valid == enabled {`,
		`		if p == nil { // G:named-const-link`,
		`			return`,
		`		}`,
		`		_ = p.X // D:named-const-link`,
		`	}`,
		`}`,
		``,
		`func F5PredeclaredBoolLiteralFoldedIneligible(p *User) {`,
		`	valid := p != nil`,
		`	if valid == !false {`,
		`		if p == nil { // I:predeclared-lit-link`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`}`,
		``,
		`func init() { sinkAny(loadUser) }`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "closureconvoracle.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}
	colOf := func(line int, tokenStr string) int {
		idx := strings.Index(srcLines[line-1], tokenStr)
		if idx < 0 {
			t.Fatalf("token %q not found on line %d (%q)", tokenStr, line, srcLines[line-1])
		}
		return idx + 1
	}

	type oracleRule struct {
		guardMarker string
		diagMarker  string
		diagToken   string
		category    string
		message     string
	}
	ruleSpecs := []oracleRule{
		// Finding 1a:
		{"G:iife-sole-eq", "D:iife-sole-eq", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:go-sole-eq", "D:go-sole-eq", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:go-compound-outer-req", "D:go-compound-outer-req", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:go-compound-eq-dropped", "D:go-compound-eq-dropped", "req.User.Name", nilguard.CategoryUnguardedPath, `unguarded use of path "req.User"`},
		{"G:go-noninheritable-eq-dropped", "D:go-noninheritable-eq-dropped", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		// Finding 1b:
		{"G:iife-req-outer", "I:iife-req-user-outer", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:iife-outer-req", "G:iife-outer-req-user", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:iife-outer-req-user", "D:iife-outer-req-user", "req.User.Name", nilguard.CategoryUnguardedPath, `unguarded use of path "req.User"`},
		// Finding 1c:
		{"G:go-param-outer", "D:go-param-outer", "q.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "q"`},
		{"G:defer-param-outer", "D:defer-param-outer", "q.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "q"`},
		{"G:go-comp-param-req", "G:go-comp-param-user", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:go-comp-param-user", "D:go-comp-param-user", "u.Name", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "u"`},
		{"G:go-comp-red-req", "I:go-comp-red-outer", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:go-param-eq-arg", "D:go-param-eq-arg", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		// Finding 2 (enclosing breaks into continuation):
		{"G:for-break-after", "D:for-break-after", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:switch-break-after", "D:switch-break-after", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:labeled-break-after", "D:labeled-break-after", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:select-break-after", "D:select-break-after", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		// Finding 3:
		{"G:ptrconv-rev-alias", "D:ptrconv-rev-alias", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:ptrconv-fwd-alias", "D:ptrconv-fwd-alias", "q.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "q"`},
		{"G:unsafe-ptrconv-inner", "D:unsafe-ptrconv-inner", "q.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "q"`},
		{"G:slice-arr0", "D:slice-arr0", "*a0", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "a0"`},
		{"G:slice-arrnil", "D:slice-arrnil", "aNil[0]", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "aNil"`},
		// Finding 5:
		{"G:unequal-merged-neg", "D:unequal-merged-neg", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:named-const-debug", "D:named-const-debug", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:named-const-for", "D:named-const-for", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:named-const-link", "D:named-const-link", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
	}

	type resolvedRule struct {
		guardLine int
		diagLine  int
		diagCol   int
		category  string
		message   string
	}
	rules := make([]resolvedRule, 0, len(ruleSpecs))
	wantEligibleLines := make([]int, 0, len(ruleSpecs))
	for _, spec := range ruleSpecs {
		gl := lineOf(spec.guardMarker)
		dl := lineOf(spec.diagMarker)
		dc := colOf(dl, spec.diagToken)
		rules = append(rules, resolvedRule{
			guardLine: gl,
			diagLine:  dl,
			diagCol:   dc,
			category:  spec.category,
			message:   spec.message,
		})
		wantEligibleLines = append(wantEligibleLines, gl)
	}
	slices.Sort(wantEligibleLines)

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "closure_conv_handwritten_oracle",
			Doc:  "independent hand-written policy oracle for closure inheritance, pointer conversions, break routing, and unequal-edge transfer",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						ifStmt, ok := n.(*ast.IfStmt)
						if !ok {
							return true
						}
						if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
							mutatedLines[tf.Line(ifStmt.Pos())] = true
						}
						return true
					})
					for _, r := range rules {
						if mutatedLines[r.guardLine] {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
								Category: r.category,
								Message:  r.message,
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
		t.Fatalf("runGuardDeletionPackages(closureconvoracle): %v", err)
	}

	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("closureconvoracle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
		rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("closureconvoracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:iife-eq-first"):         "subsequent dereference independently nil-guarded",
		lineOf("I:iife-eq-second"):        "already guarded by dominating nil check",
		61:                                ineligibleNoSubsequentUse,
		74:                                ineligibleNoSubsequentUse,
		lineOf("I:iife-req-user-outer"):   "subsequent dereference independently nil-guarded",
		lineOf("I:iife-req-user-inner"):   "inherited non-nil from enclosing scope",
		lineOf("I:iife-cfg-db-inner"):     "inherited non-nil from enclosing scope",
		lineOf("I:iife-map-lookup-inner"): "inherited non-nil from enclosing scope",
		lineOf("I:iife-err-link-inner"):   "pointer from error-checked (T, error) call",
		lineOf("I:go-param-red-outer"):    "subsequent dereference independently nil-guarded",
		lineOf("I:go-param-red-inner"):    "already guarded by dominating nil check",
		lineOf("I:defer-param-red-outer"): "subsequent dereference independently nil-guarded",
		lineOf("I:defer-param-red-inner"): "already guarded by dominating nil check",
		lineOf("I:go-comp-red-outer"):     "subsequent dereference independently nil-guarded",
		lineOf("I:go-comp-red-inner"):     "already guarded by dominating nil check",
		lineOf("I:iife-param-writeback"):  "non-nil origin: address-of expression (&...)",
		lineOf("I:nested-break-backedge"): "non-dominating branch guard: sibling path reaches use unguarded",
		lineOf("I:ptrconv-outer"):         "subsequent dereference independently nil-guarded",
		lineOf("I:ptrconv-inner"):         "already guarded by dominating nil check",
		lineOf("I:named-ptrconv-outer"):   "subsequent dereference independently nil-guarded",
		lineOf("I:named-ptrconv-inner"):   "already guarded by dominating nil check",
		lineOf("I:ptrconv-addrof"):        "non-nil origin: address-of expression (&...)",
		lineOf("I:slice-arr4"):            "non-nil origin: slice-to-array-pointer conversion",
		lineOf("I:unequal-and-chain"):     "already guarded by dominating nil check",
		lineOf("I:unequal-or-exit"):       "already guarded by dominating nil check",
		lineOf("I:unequal-prior-eq"):      "already guarded by dominating nil check",
		lineOf("I:unequal-zero-var"):      "already guarded by dominating nil check",
		lineOf("I:predeclared-lit-link"):  "already guarded by dominating nil check",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("closureconvoracle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("closureconvoracle Ineligible line %d (%q) reason = %q, want %q", line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}

	wantUnsupported := map[string]int{
		"untracked-subsequent-use": 1, // U:unsafe-outer-untracked
	}
	if rep.Unsupported != 1 {
		t.Fatalf("closureconvoracle Unsupported = %d, want 1; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
	}
	for reason, wantCount := range wantUnsupported {
		if got := rep.UnsupportedByReason[reason]; got != wantCount {
			t.Errorf("closureconvoracle UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
		}
	}
}

func TestClosureParamSeedingAndConversionEdgeCases(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureconvedges\n\ngo 1.24\n")

	srcLines := []string{
		`package closureconvedges`,
		``,
		`type User struct {`,
		`	X    int`,
		`	Name string`,
		`}`,
		`type Inner struct{ User *User }`,
		`type Req struct {`,
		`	User  *User`,
		`	Inner *Inner`,
		`}`,
		``,
		`func openUser() (*User, error) { return nil, nil }`,
		``,
		// 1. Bool guard links with unequal-edge knownNil + equal-pair chains (propagateUnequalPairsInBranchFacts)
		`func BoolLinkUnequalChains(p, q, r *User) {`,
		`	ok1 := q == nil && p != q`,
		`	if ok1 {`,
		`		if p == nil { // I:blink-unequal-1`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	ok2 := q == r && q == nil && p != r`,
		`	if ok2 {`,
		`		if p == nil { // I:blink-unequal-2`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	ok3 := r == q && q == nil && r != p`,
		`	if ok3 {`,
		`		if p == nil { // I:blink-unequal-3`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	q2 := q`,
		`	if q2 == nil {`,
		`		if p != q {`,
		`			if p == nil { // I:knownnil-eq-alias`,
		`				return`,
		`			}`,
		`			_ = p.X`,
		`		}`,
		`	}`,
		`}`,
		``,
		// 2. Predeclared bool literal compound folding & shadowed true/false
		`func PredeclaredBoolLiteralOpsAndShadowing(p *User, cond bool) {`,
		`	valid := p != nil`,
		`	if valid == (true && !false) {`,
		`		if p == nil { // I:lit-and`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	if valid == (false || true) {`,
		`		if p == nil { // I:lit-or`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	if valid == (true == true) {`,
		`		if p == nil { // I:lit-eq`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	if valid == (true != false) {`,
		`		if p == nil { // I:lit-neq`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	true := cond`,
		`	if true {`,
		`		return`,
		`	}`,
		`	if p == nil { // E:shadowed-true`,
		`		return`,
		`	}`,
		`	_ = p.X`,
		`}`,
		``,
		// 3. Direct FuncLit parameter seeding: bool links, closures, composite lits, new(T), value structs, map lookups, variadic/blank
		`func DirectFuncLitParamSeedingVariants(p, q *User, cfg Req, m map[string]*User, k string) {`,
		`	valid := p != nil`,
		`	go func(ok bool) {`,
		`		if ok {`,
		`			if p == nil { // I:go-bool-param-inheritable`,
		`				return`,
		`			}`,
		`			_ = p.X`,
		`		}`,
		`	}(valid)`,
		`	validQ := q != nil`,
		`	go func(ok bool) {`,
		`		if ok {`,
		`			if q == nil { // E:go-bool-param-noninheritable`,
		`				return`,
		`			}`,
		`			_ = q.X`,
		`		}`,
		`	}(validQ)`,
		`	q = nil`,
		`	target := &User{X: 1}`,
		`	mut := func() { target = nil }`,
		`	func(fn func()) {`,
		`		fn()`,
		`	}(mut)`,
		`	if target == nil { // E:iife-closure-param`,
		`		return`,
		`	}`,
		`	_ = target.X`,
		`	func(r *Req) {`,
		`		if r.User == nil { // I:iife-complit-param`,
		`			return`,
		`		}`,
		`		_ = r.User.Name`,
		`	}(&Req{User: &User{Name: "a"}})`,
		`	func(r *Req) {`,
		`		if r.User == nil { // E:iife-new-param`,
		`			return`,
		`		}`,
		`		_ = r.User.Name`,
		`	}(new(Req))`,
		`	if cfg.User != nil {`,
		`		func(c Req) {`,
		`			if c.User == nil { // I:iife-valstruct-param`,
		`				return`,
		`			}`,
		`			_ = c.User.Name`,
		`		}(cfg)`,
		`	}`,
		`	if m[k] != nil {`,
		`		func(u *User) {`,
		`			if u == nil { // I:iife-maplookup-param`,
		`				return`,
		`			}`,
		`			_ = u.Name`,
		`		}(m[k])`,
		`	}`,
		`	func(_ *User, xs ...*User) {`,
		`		_ = len(xs)`,
		`	}(p, p)`,
		`}`,
		``,
		// 4. Post-guard collector: IIFE sub-path param binding, stopped-alias param use, and non-IIFE closure links
		`func PostGuardClosureParamAndLinks(req *Req, p, q *User, c bool) {`,
		`	if req == nil {`,
		`		return`,
		`	}`,
		`	if req.Inner == nil {`,
		`		return`,
		`	}`,
		`	if req.Inner.User == nil { // E:iife-deep-subpath-param`,
		`		return`,
		`	}`,
		`	func(r *Req) {`,
		`		_ = r.Inner.User.Name`,
		`	}(req)`,
		`	if req.User == nil { // I:iife-stopped-subpath-param`,
		`		return`,
		`	}`,
		`	req.User = &User{Name: "fresh"}`,
		`	func(r *Req) {`,
		`		_ = r.User.Name`,
		`	}(req)`,
		`	if p == nil { // I:go-knownnil-link-guarded`,
		`		return`,
		`	}`,
		`	var z *User`,
		`	z2 := z`,
		`	if c {`,
		`		z2 = &User{}`,
		`		_ = z2`,
		`	}`,
		`	validQ := q != nil`,
		`	res, err := openUser()`,
		`	go func() {`,
		`		if z == nil && p != z {`,
		`			_ = p.X`,
		`		}`,
		`		if validQ {`,
		`			_ = q.X`,
		`		}`,
		`		if err == nil {`,
		`			_ = res.X`,
		`		}`,
		`	}()`,
		`}`,
		``,
		// 5. Switch at end of function with fallthrough and zero trailing statements after switch
		`func SwitchEndFallthroughNoContinuation(p *User, k int) {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // U:switch-end-fallthrough`,
		`			return`,
		`		}`,
		`		fallthrough`,
		`	case 2:`,
		`		_ = p.X`,
		`	}`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "closureconvedges.go"), src)

	targets, inelig, unsup, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(closureconvedges): %v", err)
	}

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	eligLines := make(map[int]bool, len(targets))
	for _, tg := range targets {
		eligLines[tg.site.Line] = true
	}
	ineligByLine := make(map[int]string, len(inelig))
	for _, ig := range inelig {
		ineligByLine[ig.Site.Line] = ig.Reason
	}

	for _, marker := range []string{
		"E:shadowed-true",
		"E:go-bool-param-noninheritable",
		"E:iife-closure-param",
		"E:iife-new-param",
		"E:iife-deep-subpath-param",
	} {
		ln := lineOf(marker)
		if !eligLines[ln] {
			t.Errorf("line %d (%s) expected Eligible; inelig=%q", ln, marker, ineligByLine[ln])
		}
	}

	for _, marker := range []string{
		"I:blink-unequal-1",
		"I:blink-unequal-2",
		"I:blink-unequal-3",
		"I:knownnil-eq-alias",
		"I:lit-and",
		"I:lit-or",
		"I:lit-eq",
		"I:lit-neq",
		"I:go-bool-param-inheritable",
		"I:iife-complit-param",
		"I:iife-valstruct-param",
		"I:iife-maplookup-param",
		"I:iife-stopped-subpath-param",
		"I:go-knownnil-link-guarded",
	} {
		ln := lineOf(marker)
		if _, ok := ineligByLine[ln]; !ok {
			t.Errorf("line %d (%s) expected Ineligible; elig=%v", ln, marker, eligLines[ln])
		}
	}

	if got := ineligByLine[lineOf("U:switch-end-fallthrough")]; got != "non-dominating branch guard: sibling path reaches use unguarded" {
		t.Errorf("switch-end fallthrough reason = %q, want non-dominating branch guard", got)
	}
	if len(unsup) != 0 {
		t.Errorf("expected no unsupported guards for switch-end fallthrough, got %v", unsup)
	}
}

func TestShortCircuitCondSyncIIFEAndMixedExitOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/shortcircuit\n\ngo 1.24\n")

	srcLines := []string{
		`package shortcircuit`,
		``,
		`import "encoding/json"`,
		``,
		`type T struct {`,
		`	X int`,
		`	Y int`,
		`}`,
		``,
		// 1a. Item 1 (||): short-circuit left-to-right order invalidates p on RHS after p == nil false edge.
		`func CondOrUnmarshalInvalidates(b []byte, p *T) int {`,
		`	if p == nil || json.Unmarshal(b, &p) != nil {`,
		`		return 0`,
		`	}`,
		`	if p == nil { // G:cond-or`,
		`		return 0`,
		`	}`,
		`	return p.X // U:cond-or`,
		`}`,
		``,
		// 1b. Item 1 (&&): short-circuit left-to-right order invalidates p on RHS after p != nil true edge.
		`func CondAndUnmarshalInvalidates(b []byte, p *T) int {`,
		`	if p != nil && json.Unmarshal(b, &p) == nil {`,
		`		if p == nil { // G:cond-and`,
		`			return 0`,
		`		}`,
		`		return p.X // U:cond-and`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 1c. Item 1 (!): negated || flips (whenFalse, whenTrue) preserving RHS invalidation.
		`func CondNotOrUnmarshalInvalidates(b []byte, p *T) int {`,
		`	if !(p == nil || json.Unmarshal(b, &p) != nil) {`,
		`		if p == nil { // G:cond-not-or`,
		`			return 0`,
		`		}`,
		`		return p.X // U:cond-not-or`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 1d. Item 1 positive control (&&): len(b) > 0 && p != nil STILL dominates inner guard.
		`func CondAndCleanDominates(b []byte, p *T) int {`,
		`	if len(b) > 0 && p != nil {`,
		`		if p == nil { // I:cond-and-clean`,
		`			return 0`,
		`		}`,
		`		return p.X`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 1e. Item 1 (||) with sync IIFE mutation on RHS after p == nil false edge.
		`func CondOrSyncIIFENilInvalidates(p *T) int {`,
		`	if p == nil || func() bool { p = nil; return false }() {`,
		`		return 0`,
		`	}`,
		`	if p == nil { // G:cond-or-iife`,
		`		return 0`,
		`	}`,
		`	return p.X // U:cond-or-iife`,
		`}`,
		``,
		// 2a. Item 2 (&&): RHS &p invalidation joins back into post-guard state (invalidated=true).
		`func PostAndRHSAddrTaken(b []byte, p *T) int {`,
		`	if p == nil { // I:post-and-addr`,
		`		return 0`,
		`	}`,
		`	if len(b) > 0 && json.Unmarshal(b, &p) != nil {`,
		`		return 0`,
		`	}`,
		`	return p.X // B:post-and-addr`,
		`}`,
		``,
		// 2b. Item 2 (||): RHS &p invalidation joins back into post-guard state (invalidated=true).
		`func PostOrRHSAddrTaken(ready bool, b []byte, p *T) int {`,
		`	if p == nil { // I:post-or-addr`,
		`		return 0`,
		`	}`,
		`	if ready || json.Unmarshal(b, &p) != nil {`,
		`		_ = ready`,
		`	}`,
		`	return p.X // B:post-or-addr`,
		`}`,
		``,
		// 2c. Item 2 positive control: short-circuit p != nil && p.X > 0 leaves post-guard p.Y clean.
		`func PostAndGuardedRHSControl(p *T) int {`,
		`	if p == nil { // G:post-and-clean`,
		`		return 0`,
		`	}`,
		`	if p != nil && p.X > 0 {`,
		`		return p.X`,
		`	}`,
		`	return p.Y // U:post-and-clean`,
		`}`,
		``,
		// 3a. Item 3: direct sync IIFE unconditional non-nil reassign drops outer guard (Ineligible).
		`func SyncIIFEReassignBeforeUse(p *T) int {`,
		`	if p == nil { // I:iife-reassign`,
		`		return 0`,
		`	}`,
		`	func() {`,
		`		p = &T{X: 1}`,
		`	}()`,
		`	return p.X`,
		`}`,
		``,
		// 3b. Item 3: direct sync IIFE unrecovered panic guard drops outer guard (Ineligible).
		`func SyncIIFEPanicGuardBeforeUse(p *T) int {`,
		`	if p == nil { // I:iife-panic`,
		`		return 0`,
		`	}`,
		`	func() {`,
		`		if p == nil {`,
		`			panic("nil")`,
		`		}`,
		`	}()`,
		`	return p.X`,
		`}`,
		``,
		// 3c. Item 3 negative control: conditional reassign inside sync IIFE keeps outer guard Eligible.
		`func SyncIIFEConditionalReassignEligible(c bool, p *T) int {`,
		`	if p == nil { // G:iife-cond`,
		`		return 0`,
		`	}`,
		`	func() {`,
		`		if c {`,
		`			p = &T{X: 1}`,
		`		}`,
		`	}()`,
		`	return p.X // U:iife-cond`,
		`}`,
		``,
		// 3d. Item 3 negative control: recovering defer inside sync IIFE keeps outer guard Eligible.
		`func SyncIIFERecoveringDeferEligible(p *T) int {`,
		`	if p == nil { // G:iife-recover`,
		`		return 0`,
		`	}`,
		`	func() {`,
		`		defer func() { recover() }()`,
		`		if p == nil {`,
		`			panic("nil")`,
		`		}`,
		`	}()`,
		`	return p.X // U:iife-recover`,
		`}`,
		``,
		// 3e. Item 3 forward-pass control: recovering defer BEFORE guard also keeps guard Eligible.
		`func SyncIIFERecoveringDeferBeforeGuardEligible(p *T) int {`,
		`	func() {`,
		`		defer func() { recover() }()`,
		`		if p == nil {`,
		`			panic("nil")`,
		`		}`,
		`	}()`,
		`	if p == nil { // G:iife-recover-pre`,
		`		return 0`,
		`	}`,
		`	return p.X // U:iife-recover-pre`,
		`}`,
		``,
		// 3f. Item 3: stored closure and go closure keep coarse write summary (outer guard stays Eligible).
		`func StoredAndGoClosureKeepCoarseSummary(p, q *T) int {`,
		`	if p == nil { // G:stored-closure`,
		`		return 0`,
		`	}`,
		`	setP := func() { p = &T{X: 1} }`,
		`	setP()`,
		`	if q == nil { // G:go-closure`,
		`		return 0`,
		`	}`,
		`	go func() { q = &T{X: 2} }()`,
		`	return p.X + q.X // U:stored-go`,
		`}`,
		``,
		// 4a. Item 4: mixed break + return guard body MUST be Unsupported (non-return-exit).
		`func MixedBreakReturnGuardUnsupported(cond, done bool, p *T) int {`,
		`	for cond {`,
		`		if p == nil { // NRE:mixed-break`,
		`			if done {`,
		`				break`,
		`			}`,
		`			return 0`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	return p.Y`,
		`}`,
		``,
		// 4b. Item 4: mixed continue + return guard body MUST be Unsupported (non-return-exit).
		`func MixedContinueReturnGuardUnsupported(cond, done bool, p *T) int {`,
		`	for cond {`,
		`		if p == nil { // NRE:mixed-continue`,
		`			if done {`,
		`				continue`,
		`			}`,
		`			return 0`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 4c. Item 4 positive control: break bound to an inner loop inside the guard body stays Eligible.
		`func InnerLoopBreakInsideGuardBodyEligible(done bool, p *T) int {`,
		`	if p == nil { // G:inner-loop-break`,
		`		for i := 0; i < 2; i++ {`,
		`			if done {`,
		`				break`,
		`			}`,
		`		}`,
		`		return 0`,
		`	}`,
		`	return p.X // U:inner-loop-break`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "shortcircuit.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}
	colOf := func(line int, tok string) int {
		idx := strings.Index(srcLines[line-1], tok)
		if idx < 0 {
			t.Fatalf("token %q not found on line %d (%q)", tok, line, srcLines[line-1])
		}
		return idx + 1
	}

	targets, rawInelig, rawUnsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(shortcircuit): %v", err)
	}

	targetByLine := make(map[int]guardTarget, len(targets))
	for _, tgt := range targets {
		targetByLine[tgt.site.Line] = tgt
	}
	ineligByLine := make(map[int]string, len(rawInelig))
	for _, ig := range rawInelig {
		ineligByLine[ig.Site.Line] = ig.Reason
	}

	// Verify Item 4 unsupported classification (2 mixed break/continue guards, 0 eligible)
	// and sync-IIFE caller-use classification (3 inner panic guards in SyncIIFEPanicGuardBeforeUse,
	// SyncIIFERecoveringDeferEligible, SyncIIFERecoveringDeferBeforeGuardEligible).
	if got := rawUnsupported["non-return-exit"]; got != 2 {
		t.Errorf("unsupported[non-return-exit] = %d, want 2 (all=%v)", got, rawUnsupported)
	}
	if got := rawUnsupported[unsupportedSyncIIFECallerUse]; got != 3 {
		t.Errorf("unsupported[%s] = %d, want 3 (all=%v)", unsupportedSyncIIFECallerUse, got, rawUnsupported)
	}
	for _, m := range []string{"NRE:mixed-break", "NRE:mixed-continue"} {
		if _, ok := targetByLine[lineOf(m)]; ok {
			t.Errorf("mixed-exit guard %s (line %d) must NOT be in targets", m, lineOf(m))
		}
	}

	// Verify Item 1 & Item 3 raw Ineligible guards.
	if got := ineligByLine[lineOf("I:cond-and-clean")]; got != "already guarded by dominating nil check" {
		t.Errorf("I:cond-and-clean reason = %q, want already guarded by dominating nil check", got)
	}
	if got := ineligByLine[lineOf("I:iife-reassign")]; got != "reassigned before dereference" {
		t.Errorf("I:iife-reassign reason = %q, want reassigned before dereference", got)
	}
	if got := ineligByLine[lineOf("I:iife-panic")]; got != "subsequent dereference independently nil-guarded" {
		t.Errorf("I:iife-panic reason = %q, want subsequent dereference independently nil-guarded", got)
	}

	// Verify Item 2 targets have allPostUsesInvalidated() == true.
	for _, m := range []string{"I:post-and-addr", "I:post-or-addr"} {
		tgt, ok := targetByLine[lineOf(m)]
		if !ok {
			t.Fatalf("expected %s (line %d) in raw targets before baseline check; inelig=%+v", m, lineOf(m), rawInelig)
		}
		if !tgt.allPostUsesInvalidated() {
			t.Errorf("expected %s (line %d) to have allPostUsesInvalidated=true; postUses=%+v", m, lineOf(m), tgt.postUses)
		}
	}

	// Independent hand-written -strict policy oracle covering every site.
	type guardOracle struct {
		guardMarker string
		useMarker   string
		tok         string
		ptrName     string
	}
	eligibleOracles := []guardOracle{
		{"G:cond-or", "U:cond-or", "p.X", "p"},
		{"G:cond-and", "U:cond-and", "p.X", "p"},
		{"G:cond-not-or", "U:cond-not-or", "p.X", "p"},
		{"G:cond-or-iife", "U:cond-or-iife", "p.X", "p"},
		{"G:post-and-clean", "U:post-and-clean", "p.Y", "p"},
		{"G:iife-cond", "U:iife-cond", "p.X", "p"},
		{"G:iife-recover", "U:iife-recover", "p.X", "p"},
		{"G:iife-recover-pre", "U:iife-recover-pre", "p.X", "p"},
		{"G:stored-closure", "U:stored-go", "p.X", "p"},
		{"G:go-closure", "U:stored-go", "q.X", "q"},
		{"G:inner-loop-break", "U:inner-loop-break", "p.X", "p"},
	}
	baselineInvalidated := []struct {
		useMarker string
		tok       string
	}{
		{"B:post-and-addr", "p.X"},
		{"B:post-or-addr", "p.X"},
	}

	for _, g := range eligibleOracles {
		if _, ok := targetByLine[lineOf(g.guardMarker)]; !ok {
			t.Errorf("expected %s (line %d) to be eligible; inelig=%q", g.guardMarker, lineOf(g.guardMarker), ineligByLine[lineOf(g.guardMarker)])
		}
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "shortcircuit_strict_oracle",
			Doc:  "independent -strict oracle for short-circuit conds, sync IIFEs, and mixed exits",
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
					report := func(line int, tok, ptrName string) {
						col := colOf(line, tok)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(line) + token.Pos(col-1),
							Category: nilguard.CategoryUnguardedPointer,
							Message:  fmt.Sprintf(`unguarded use of pointer %q`, ptrName),
						})
					}
					// Baseline diagnostics on invalidated RHS short-circuit uses.
					for _, b := range baselineInvalidated {
						report(lineOf(b.useMarker), b.tok, "p")
					}
					// Baseline diagnostic on MixedBreakReturnGuardUnsupported's return p.Y (unreachable nil via break).
					for _, g := range eligibleOracles {
						if mutatedLines[lineOf(g.guardMarker)] {
							report(lineOf(g.useMarker), g.tok, g.ptrName)
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(shortcircuit oracle): %v", err)
	}
	wantTotal := len(eligibleOracles)
	if rep.TotalGuards != wantTotal || rep.Detected != wantTotal || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("shortcircuit oracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v; inelig=%+v; unsupported=%v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	// 3 raw ineligible + 2 baseline-reported invalidated RHS short-circuit guards = 5 ineligible.
	if rep.Ineligible != 5 {
		t.Errorf("shortcircuit oracle Ineligible = %d, want 5; got=%+v", rep.Ineligible, rep.IneligibleGuards)
	}
	if rep.UnsupportedByReason["non-return-exit"] != 2 {
		t.Errorf("shortcircuit oracle Unsupported[non-return-exit] = %d, want 2 (all=%v)",
			rep.UnsupportedByReason["non-return-exit"], rep.UnsupportedByReason)
	}
	if rep.UnsupportedByReason[unsupportedSyncIIFECallerUse] != 3 {
		t.Errorf("shortcircuit oracle Unsupported[%s] = %d, want 3 (all=%v)",
			unsupportedSyncIIFECallerUse, rep.UnsupportedByReason[unsupportedSyncIIFECallerUse], rep.UnsupportedByReason)
	}

	t.Run("edge cases: const short-circuit, eq-pair filtering, defer/recover variants, sync IIFE adoption, and goto guard bodies", func(t *testing.T) {
		edgeDir := t.TempDir()
		writeTestFile(t, filepath.Join(edgeDir, "go.mod"), "module example.com/scedge\n\ngo 1.24\n")
		edgeLines := []string{
			`package scedge`,
			``,
			`import (`,
			`	"encoding/json"`,
			`	"errors"`,
			`	"log"`,
			`	"os"`,
			`)`,
			``,
			`type T struct {`,
			`	X int`,
			`}`,
			`type myErr struct{ Msg string }`,
			`func (e *myErr) Error() string { return e.Msg }`,
			`func helperRecover() { _ = recover() }`,
			`func loadPair() (*T, error) { return nil, nil }`,
			``,
			// Literal short-circuit folding in both forward conds and post-guard collector.
			`func ConstShortCircuitConds(b []byte, p *T) int {`,
			`	if p == nil { // G:const-post`,
			`		return 0`,
			`	}`,
			`	if false && json.Unmarshal(b, &p) != nil {`,
			`		return 0`,
			`	}`,
			`	if true || json.Unmarshal(b, &p) != nil {`,
			`		_ = b`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ConstTrueAndFalseOrConds(b []byte, p, q, r *T) int {`,
			`	if true && p != nil {`,
			`		if p == nil { // I:const-true-and`,
			`			return 0`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	if false || q != nil {`,
			`		if q == nil { // I:const-false-or`,
			`			return 0`,
			`		}`,
			`		_ = q.X`,
			`	}`,
			`	if (r == nil || json.Unmarshal(b, &r) != nil) == false {`,
			`		if r == nil { // G:const-eq-false`,
			`			return 0`,
			`		}`,
			`		_ = r.X`,
			`	}`,
			`	return 0`,
			`}`,
			``,
			// eqPairs / uneqPairs with pure builtins/type-convs, mutating calls, errors.As, joins, and knownNil propagation.
			`func EqPairsCallsAndErrorsAs(b []byte, err error, c, d bool, p, q *T, e1, e2 *myErr) int {`,
			`	if p == q && len(b) > 0 && (*T)(q) == q && q != nil {`,
			`		if p == nil { // I:eq-pure-call`,
			`			return 0`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	if p == q && json.Unmarshal(b, &p) == nil && q != nil {`,
			`		if p == nil { // G:eq-mutating-call`,
			`			return 0`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	if e1 == e2 && errors.As(err, &e1) {`,
			`		if e2 == nil { // G:eq-errors-as-killed`,
			`			return 0`,
			`		}`,
			`		_ = e2.Msg`,
			`	}`,
			`	if p == q && errors.As(err, &e1) && q != nil {`,
			`		if p == nil { // I:eq-errors-as-unrelated`,
			`			return 0`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	if (p == q && c) || (q == p && d) {`,
			`		if q != nil {`,
			`			_ = p`,
			`		}`,
			`	}`,
			`	if p == q && q == nil {`,
			`		_ = p`,
			`	}`,
			`	return 0`,
			`}`,
			``,
			// Sync IIFE defer/recover/panic variants, return exits, goto fallback, infinite loop, and captured state adoption.
			`func SyncIIFERecoverLogPanic(p *T) int {`,
			`	if p == nil { // G:iife-log-panic-recover`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer helperRecover()`,
			`		if p == nil {`,
			`			log.Panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func SyncIIFENonRecoverBuiltinDeferAndOsExit(ch chan int, p *T) int {`,
			`	if p == nil { // I:iife-os-exit`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer close(ch)`,
			`		if p == nil {`,
			`			os.Exit(1)`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func SyncIIFENestedFuncLitRecoverDoesNotRecover(p *T) int {`,
			`	if p == nil { // I:iife-nested-recover`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer func() {`,
			`			fn := func() { _ = recover() }`,
			`			_ = fn`,
			`		}()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func SyncIIFEReturnExitsAllReassign(c bool, p *T) int {`,
			`	if p == nil { // I:iife-ret-all`,
			`		return 0`,
			`	}`,
			`	_ = func() int {`,
			`		if c {`,
			`			p = &T{X: 1}`,
			`			return 1`,
			`		}`,
			`		p = &T{X: 2}`,
			`		return 2`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func SyncIIFEGotoAndInfiniteLoop(c bool, p, q *T) int {`,
			`	if p == nil { // G:iife-goto`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		if c {`,
			`			goto skip`,
			`		}`,
			`		p = &T{X: 1}`,
			`	skip:`,
			`	}()`,
			`	if q == nil { // G:iife-inf`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		func() {`,
			`			for {`,
			`			}`,
			`		}()`,
			`	}`,
			`	return p.X + q.X`,
			`}`,
			``,
			`func SyncIIFECapturedStateAdoption(p, q *T, m map[int]*T) int {`,
			`	if p == nil { // G:iife-adopt`,
			`		return 0`,
			`	}`,
			`	var outerFn func()`,
			`	var outerAddr **T`,
			`	var outerOk bool`,
			`	var outerV *T`,
			`	var outerErr error`,
			`	func() {`,
			`		localKey := 1`,
			`		if m != nil {`,
			`			m[localKey] = p`,
			`		}`,
			`		localFn := func() {}`,
			`		localAddr := &q`,
			`		localOk := q != nil`,
			`		localV, localErr := loadPair()`,
			`		outerFn = func() {}`,
			`		outerAddr = &q`,
			`		outerOk = q != nil`,
			`		outerV, outerErr = loadPair()`,
			`		_, _, _, _, _ = localFn, localAddr, localOk, localV, localErr`,
			`	}()`,
			`	_, _, _, _, _ = outerFn, outerAddr, outerOk, outerV, outerErr`,
			`	return p.X`,
			`}`,
			``,
			// Escaping goto vs local goto inside guard body.
			`func GuardBodyEscapingAndLocalGoto(done bool, p, q *T) int {`,
			`	if p == nil { // NRE:escaping-goto`,
			`		if done {`,
			`			goto fail`,
			`		}`,
			`		return 0`,
			`	}`,
			`	if q == nil { // G:local-goto`,
			`		if done {`,
			`			fn := func() {`,
			`			inner:`,
			`				goto inner`,
			`			}`,
			`			_ = fn`,
			`			goto clean`,
			`		}`,
			`	clean:`,
			`		return 0`,
			`	}`,
			`	return p.X + q.X`,
			`fail:`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(edgeDir, "edge.go"), strings.Join(edgeLines, "\n")+"\n")
		edgeLineOf := func(marker string) int {
			for i, line := range edgeLines {
				if strings.Contains(line, marker) {
					return i + 1
				}
			}
			t.Fatalf("edge marker %q not found", marker)
			return 0
		}

		eTargets, eInelig, eUnsupported, err := findGuardTargets(edgeDir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets(scedge): %v", err)
		}
		eTargetByLine := make(map[int]guardTarget, len(eTargets))
		for _, tgt := range eTargets {
			eTargetByLine[tgt.site.Line] = tgt
		}
		eIneligByLine := make(map[int]string, len(eInelig))
		for _, ig := range eInelig {
			eIneligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:const-post",
			"G:const-eq-false",
			"G:eq-mutating-call",
			"G:eq-errors-as-killed",
			"G:iife-log-panic-recover",
			"G:iife-goto",
			"G:iife-inf",
			"G:iife-adopt",
			"G:local-goto",
		} {
			ln := edgeLineOf(m)
			tgt, ok := eTargetByLine[ln]
			if !ok {
				t.Errorf("expected %s (line %d) to be eligible; inelig=%q", m, ln, eIneligByLine[ln])
				continue
			}
			if m == "G:const-post" && tgt.allPostUsesInvalidated() {
				t.Errorf("G:const-post must NOT be invalidated by dead false&& / true|| RHS")
			}
		}
		for _, tc := range []struct {
			marker string
			want   string
		}{
			{"I:const-true-and", "already guarded by dominating nil check"},
			{"I:const-false-or", "already guarded by dominating nil check"},
			{"I:eq-pure-call", "already guarded by dominating nil check"},
			{"I:eq-errors-as-unrelated", "already guarded by dominating nil check"},
			{"I:iife-os-exit", "subsequent dereference independently nil-guarded"},
			{"I:iife-nested-recover", "subsequent dereference independently nil-guarded"},
			{"I:iife-ret-all", "reassigned before dereference"},
		} {
			ln := edgeLineOf(tc.marker)
			if got := eIneligByLine[ln]; got != tc.want {
				t.Errorf("%s (line %d) inelig reason = %q, want %q", tc.marker, ln, got, tc.want)
			}
		}
		// 3 non-return-exit guards: log.Panic in SyncIIFERecoverLogPanic, os.Exit in
		// SyncIIFENonRecoverBuiltinDeferAndOsExit, and NRE:escaping-goto.
		if got := eUnsupported["non-return-exit"]; got != 3 {
			t.Errorf("scedge unsupported[non-return-exit] = %d, want 3 (all=%v)", got, eUnsupported)
		}
		if _, ok := eTargetByLine[edgeLineOf("NRE:escaping-goto")]; ok {
			t.Errorf("NRE:escaping-goto must NOT be in targets")
		}
	})
}
