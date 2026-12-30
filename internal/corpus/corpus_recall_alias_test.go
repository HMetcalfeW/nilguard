package corpus

import (
	"fmt"
	"go/ast"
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

func TestGuardEligibilityPathAliasingAndPostGuardShapes(t *testing.T) {
	t.Run("field-aliasing, slice/map invalidation, promoted method value, and post-guard control flow", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/aliasing\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package aliasing

type User struct {
	Name string
	V    int
}

type Box struct {
	User *User
}

type Srv struct{ Name string }

func (s *Srv) Handle() {}

type ValueOuter struct {
	*Srv
}

func register(fn func()) { _ = fn }
func useName(s string)   { _ = s }

func FieldAliasingNilInvalidates(a, b *Box) string {
	if a == nil {
		return ""
	}
	if a.User == nil {
		return ""
	}
	b.User = nil
	if a.User == nil {
		return ""
	}
	return a.User.Name
}

func FieldAliasingNonNilPreserves(a, b *Box) string {
	if a == nil {
		return ""
	}
	if a.User == nil {
		return ""
	}
	b.User = &User{Name: "safe"}
	if a.User == nil {
		return ""
	}
	return a.User.Name
}

func MapDeleteInvalidatesMapPath(m map[string]*User, k string) string {
	if m[k] == nil {
		return ""
	}
	delete(m, k)
	if m[k] == nil {
		return ""
	}
	return m[k].Name
}

func SliceElemNilInvalidates(items []*User, i, j int) string {
	if items[i] == nil {
		return ""
	}
	items[j] = nil
	if items[i] == nil {
		return ""
	}
	return items[i].Name
}

func PromotedPtrMethodValueNonPanicking(o ValueOuter) {
	if o.Srv == nil {
		return
	}
	register(o.Handle)
}

func PostGuardSwitch(u *User, kind int) {
	if u == nil {
		return
	}
	switch kind {
	case 1:
		defer useName(u.Name)
	default:
		go useName(u.Name)
	}
}

func PostGuardTypeSwitch(u *User, v any, ch chan string) {
	if u == nil {
		return
	}
	switch v.(type) {
	case int:
		ch <- u.Name
	}
}

func PostGuardSelect(u *User, ch chan string) {
	if u == nil {
		return
	}
	select {
	case ch <- u.Name:
	default:
	}
}

func PostGuardForAndDecl(u *User, n int) {
	if u == nil {
		return
	}
	for i := 0; i < n; i++ {
		var name = u.Name
		_ = name
	}
}

func PostGuardIfElseBothStop(u *User, flag bool) string {
	if u == nil {
		return ""
	}
	if flag {
		return u.Name
	} else {
		return u.Name
	}
}

func PostGuardLabeledAndRangeMap(m map[string]int, u *User) int {
	if u == nil {
		return 0
	}
lbl:
	for k := range m {
		if k == u.Name {
			break lbl
		}
	}
	return u.V
}

func IneligibleMapRangeOnly(m map[string]int) int {
	if m == nil {
		return 0
	}
	n := 0
	for range m {
		n++
	}
	return n
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(aliasing): %v", err)
		}

		// Verify FieldAliasingNilInvalidates keeps second `if a.User == nil` eligible,
		// FieldAliasingNonNilPreserves marks second `if a.User == nil` ineligible,
		// MapDeleteInvalidatesMapPath & SliceElemNilInvalidates keep second guards eligible,
		// PromotedPtrMethodValueNonPanicking & IneligibleMapRangeOnly are ineligible.
		var eligiblePtrs []string
		for _, gt := range targets {
			eligiblePtrs = append(eligiblePtrs, fmt.Sprintf("%s@%d", gt.site.Pointer, gt.site.Line))
		}
		if len(targets) < 6 {
			t.Fatalf("expected >= 6 eligible guards, got %d: %v (ineligible=%+v)", len(targets), eligiblePtrs, ineligible)
		}

		foundNonNilPreserved := false
		foundNonPanicking := 0
		for _, ig := range ineligible {
			if ig.Site.Pointer == "a.User" && ig.Reason == "already guarded by dominating nil check" {
				foundNonNilPreserved = true
			}
			if ig.Reason == "only used in non-panicking operation" {
				foundNonPanicking++
			}
		}
		if !foundNonNilPreserved {
			t.Errorf("expected FieldAliasingNonNilPreserves second guard to be ineligible (already guarded); ineligible=%+v", ineligible)
		}
		if foundNonPanicking < 2 {
			t.Errorf("expected >= 2 non-panicking ineligible guards (promoted method value + map range), got %d; ineligible=%+v", foundNonPanicking, ineligible)
		}
	})

	t.Run("Go 1.21 loop-var semantics disqualify closure inheritance in for and range loops", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/go121loop\n\ngo 1.21\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package go121loop

type User struct{ Name string }

func RangeLoopGo121(users []*User) {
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

func ForInitLoopGo121(users []*User) {
	for i := 0; i < len(users); i++ {
		if u := users[i]; u != nil {
			go func() {
				if u == nil {
					return
				}
				_ = u.Name
			}()
		}
	}
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(go121loop): %v", err)
		}
		// Under go 1.21, range var `u` is NOT inherited into the goroutine closure (stays eligible),
		// while block-scoped `if u := users[i]` is fresh per iteration (inherited -> ineligible).
		if len(targets) != 1 || targets[0].site.Line != 9 {
			t.Fatalf("targets = %+v, want single eligible guard at line 9", targets)
		}
		if len(ineligible) != 1 || ineligible[0].Reason != "inherited non-nil from enclosing scope" {
			t.Fatalf("ineligible = %+v, want single inherited ineligible guard", ineligible)
		}
	})

	t.Run("ignoredPathAffectsGoBuild inspects ignored directories containing Go vs non-Go files", func(t *testing.T) {
		tmp := t.TempDir()
		goSub := filepath.Join(tmp, "gen_pkg")
		binSub := filepath.Join(tmp, "bin_out")
		if err := os.MkdirAll(goSub, 0o755); err != nil {
			t.Fatalf("mkdir gen_pkg: %v", err)
		}
		if err := os.MkdirAll(binSub, 0o755); err != nil {
			t.Fatalf("mkdir bin_out: %v", err)
		}
		writeTestFile(t, filepath.Join(goSub, "extra.go"), "package gen\n")
		writeTestFile(t, filepath.Join(binSub, "app"), "binary")

		dirty, err := ignoredPathAffectsGoBuild(tmp, "gen_pkg/")
		if err != nil || !dirty {
			t.Errorf("ignoredPathAffectsGoBuild(gen_pkg/) = (%v, %v), want (true, nil)", dirty, err)
		}
		clean, err := ignoredPathAffectsGoBuild(tmp, "bin_out/")
		if err != nil || clean {
			t.Errorf("ignoredPathAffectsGoBuild(bin_out/) = (%v, %v), want (false, nil)", clean, err)
		}
	})

	t.Run("struct pointer passed to call downgrades sub-field local nil-evidence", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/subdowngrade\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package subdowngrade

import "net/http"

type Holder struct {
	Req *http.Request
}

func populate(h *Holder) { _ = h }

func SubFieldDowngraded(h *Holder) string {
	if h == nil {
		return ""
	}
	h.Req = nil
	populate(h)
	if h.Req == nil {
		return ""
	}
	return h.Req.URL.Path
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(subdowngrade): %v", err)
		}
		if len(targets) != 1 || targets[0].site.Pointer != "h" {
			t.Fatalf("targets = %+v, want only outer guard on h", targets)
		}
		if len(ineligible) != 1 || ineligible[0].Site.Pointer != "h.Req" || !strings.Contains(ineligible[0].Reason, "trusted type *net/http.Request") {
			t.Fatalf("ineligible = %+v, want h.Req trusted type *net/http.Request", ineligible)
		}
	})
}

func TestSelectorKeyAliasingAndNoLintPreGuardDeref(t *testing.T) {
	t.Run("Finding 6: selector-chain map key handles promoted fields, aliased writes, and root writes", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/selkey\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package selkey

type User struct{ Name string }
type Meta struct{ ID string }
type Req struct{ Meta }

func PromotedSelectorKeyMatch(m map[string]*User, req *Req) string {
	if req == nil {
		return ""
	}
	if m[req.ID] == nil {
		return ""
	}
	return m[req.Meta.ID].Name
}

func AliasedFieldWriteInvalidatesKey(m map[string]*User, req, other *Req) string {
	if req == nil {
		return ""
	}
	if other == nil {
		return ""
	}
	if m[req.ID] == nil {
		return ""
	}
	other.ID = "changed"
	if m[req.ID] == nil {
		return ""
	}
	return m[req.ID].Name
}

func RootReassignInvalidatesKey(m map[string]*User, req, other Req) string {
	if m[req.ID] == nil {
		return ""
	}
	req = other
	if m[req.ID] == nil {
		return ""
	}
	return m[req.ID].Name
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(selkey): %v", err)
		}
		// Eligible:
		// PromotedSelectorKeyMatch: req, m[req.ID] (2)
		// AliasedFieldWriteInvalidatesKey: req, other, second m[req.ID] (3; first m[req.ID] ineligible due to other.ID = "changed")
		// RootReassignInvalidatesKey: second m[req.ID] (1; first m[req.ID] ineligible due to req = other)
		// Total = 6 eligible, all 6 detected!
		if rep.TotalGuards != 6 || rep.Detected != 6 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("selkey report = Total:%d Detected:%d Missed:%d Errors:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.RecallRate, rep.Results)
		}
		if rep.Ineligible != 2 {
			t.Fatalf("selkey Ineligible=%d, want 2; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 7: nolint blocks markPathDereferenced in standalone and plugin modes", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nolintpre\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package nolintpre

type User struct {
	X int
	Y int
}

func StrictNoLintBeforeGuard(p *User) int {
	_ = p.X //nolint:nilguard
	if p == nil {
		return 0
	}
	return p.Y
}

func BareNoLintBeforeGuard(p *User) int {
	_ = p.X //nolint
	if p == nil {
		return 0
	}
	return p.Y
}

func AllNoLintBeforeGuard(p *User) int {
	_ = p.X //nolint:all
	if p == nil {
		return 0
	}
	return p.Y
}

func StandaloneBlockNoLintBeforeGuard(p *User) int {
	//nolint
	{
		_ = p.X
	}
	if p == nil {
		return 0
	}
	return p.Y
}
`)
		// Standalone mode (DisableNoLint=false): only StrictNoLintBeforeGuard stays eligible;
		// bare //nolint, //nolint:all, and standalone block //nolint are NOT strict directives,
		// so p is marked dereferenced before the guard (3 ineligible).
		standaloneRep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolintpre, standalone): %v", err)
		}
		if standaloneRep.TotalGuards != 1 || standaloneRep.Detected != 1 || standaloneRep.Missed != 0 || standaloneRep.Ineligible != 3 {
			t.Fatalf("standalone report = Total:%d Detected:%d Missed:%d Ineligible:%d; results=%+v; ineligible=%+v",
				standaloneRep.TotalGuards, standaloneRep.Detected, standaloneRep.Missed, standaloneRep.Ineligible,
				standaloneRep.Results, standaloneRep.IneligibleGuards)
		}
		for _, ig := range standaloneRep.IneligibleGuards {
			if ig.Reason != "already dereferenced before guard" {
				t.Errorf("standalone ineligible reason = %q, want already dereferenced before guard", ig.Reason)
			}
		}

		// Plugin mode (DisableNoLint=true): ALL 4 directives suppress pre-guard non-nil propagation,
		// so ALL 4 guards remain eligible and are detected by real nilguard!
		pluginRep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolintpre, plugin): %v", err)
		}
		if pluginRep.TotalGuards != 4 || pluginRep.Detected != 4 || pluginRep.Missed != 0 || pluginRep.Ineligible != 0 || pluginRep.RecallRate != 1.0 {
			t.Fatalf("plugin report = Total:%d Detected:%d Missed:%d Ineligible:%d Recall:%.2f; results=%+v; ineligible=%+v",
				pluginRep.TotalGuards, pluginRep.Detected, pluginRep.Missed, pluginRep.Ineligible, pluginRep.RecallRate,
				pluginRep.Results, pluginRep.IneligibleGuards)
		}
	})

	t.Run("unit coverage for joinPtrFacts, plugin nolint grammar, and switch break/fallthrough", func(t *testing.T) {
		errVar := types.NewVar(token.NoPos, nil, "err", types.Universe.Lookup("error").Type())
		okVar := types.NewVar(token.NoPos, nil, "ok", types.Typ[types.Bool])

		// Same nonNilOrigin vs differing nonNilOrigin.
		jSame := joinPtrFacts(ptrFacts{nonNilOrigin: "a"}, ptrFacts{nonNilOrigin: "a"})
		if jSame.nonNilOrigin != "a" {
			t.Errorf("joinPtrFacts(same origin) = %+v", jSame)
		}
		jDiff := joinPtrFacts(ptrFacts{nonNilOrigin: "a"}, ptrFacts{nonNilOrigin: "b"})
		if jDiff.nonNilOrigin != "non-nil on all branches" {
			t.Errorf("joinPtrFacts(diff origin) = %+v", jDiff)
		}
		// Specific must-fact intersections.
		if !joinPtrFacts(ptrFacts{errGuarded: true}, ptrFacts{errGuarded: true}).errGuarded {
			t.Errorf("expected errGuarded intersection")
		}
		if !joinPtrFacts(ptrFacts{errorsAsGuarded: true}, ptrFacts{errorsAsGuarded: true}).errorsAsGuarded {
			t.Errorf("expected errorsAsGuarded intersection")
		}
		if !joinPtrFacts(ptrFacts{inheritedNonNil: true}, ptrFacts{inheritedNonNil: true}).inheritedNonNil {
			t.Errorf("expected inheritedNonNil intersection")
		}
		// Vacuous link join from both sides for err, errors.AsType ok, and comma-ok.
		if joinPtrFacts(ptrFacts{nilGuarded: true}, ptrFacts{fromErrVar: errVar, localNilEvidence: true}).fromErrVar != errVar {
			t.Errorf("expected vacuous fromErrVar join from right")
		}
		if joinPtrFacts(ptrFacts{fromAsTypeOk: okVar}, ptrFacts{nilGuarded: true}).fromAsTypeOk != okVar {
			t.Errorf("expected vacuous fromAsTypeOk join from left")
		}
		if joinPtrFacts(ptrFacts{nilGuarded: true}, ptrFacts{fromAsTypeOk: okVar}).fromAsTypeOk != okVar {
			t.Errorf("expected vacuous fromAsTypeOk join from right")
		}
		if joinPtrFacts(ptrFacts{fromCommaOk: okVar, localNilEvidence: true}, ptrFacts{}).fromCommaOk != okVar {
			t.Errorf("expected vacuous fromCommaOk join from left")
		}
		if joinPtrFacts(ptrFacts{}, ptrFacts{fromCommaOk: okVar, localNilEvidence: true}).fromCommaOk != okVar {
			t.Errorf("expected vacuous fromCommaOk join from right")
		}

		// Plugin-mode nolint parser cases.
		for _, tc := range []struct {
			text string
			want bool
		}{
			{"//nolint", true},
			{"// nolint // reason", true},
			{"//nolint:all", true},
			{"//nolint:errcheck, nilguard // reason", true},
			{"//nolint:errcheck, ALL", true},
			{"/// nolint:nilguard", true},
			{"//nolint:errcheck", false},
			{"//nolintx", false},
			{"/* nolint */", false},
		} {
			if got := isPluginNoLintNilguardComment(tc.text); got != tc.want {
				t.Errorf("isPluginNoLintNilguardComment(%q) = %v, want %v", tc.text, got, tc.want)
			}
		}

		// Switch break, fallthrough, type-switch break, bool comparison, &req.ID, ctx.Req.URL, and zero-value struct decl.
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/swcases\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package swcases

import "net/http"

type Res struct{ X int }
type Inner struct{ R *Res }
type Holder struct {
	Inner
	Req *http.Request
}
type Key struct{ ID string }

func mutateStr(s *string) { _ = s }

func SwitchWithBreak(kind int, r *Res) int {
	switch kind {
	case 1:
		if r == nil {
			break
		}
		r = &Res{X: 1}
	default:
		r = &Res{X: 2}
	}
	if r == nil {
		return 0
	}
	return r.X
}

func SwitchWithFallthrough(kind int, r *Res) int {
	switch kind {
	case 1:
		fallthrough
	default:
		r = &Res{X: 2}
	}
	if r == nil {
		return 0
	}
	return r.X
}

func TypeSwitchDefaultExits(v any, r *Res) int {
	switch v.(type) {
	case int:
		r = &Res{X: 1}
	default:
		return 0
	}
	if r == nil {
		return 0
	}
	return r.X
}

func TypeSwitchWithBreak(v any, r *Res) int {
	switch x := v.(type) {
	case int:
		_ = x
		if r == nil {
			break
		}
		r = &Res{X: 1}
	default:
		r = &Res{X: 2}
	}
	if r == nil {
		return 0
	}
	return r.X
}

func TrustedDepth2RequestURL(h *Holder) string {
	if h == nil {
		return ""
	}
	if h.Req.URL == nil {
		return ""
	}
	return h.Req.URL.Path
}

func ZeroValueStructDeclAndNestedOmit() int {
	var h Holder
	if h.R == nil {
		return 0
	}
	return h.R.X
}

func CommaOkExplicitBoolCompare(m map[string]*http.Request, k string) string {
	r, ok := m[k]
	if ok == false {
		return ""
	}
	if r == nil {
		return ""
	}
	return r.Method
}

func CommaOkExplicitTrueCompare(m map[string]*http.Request, k string) string {
	if r, ok := m[k]; true == ok {
		if r == nil {
			return ""
		}
		return r.Method
	}
	return ""
}

func AddrOfSelectorKeyFieldInvalidates(m map[string]*Res, key Key) int {
	if m[key.ID] == nil {
		return 0
	}
	mutateStr(&key.ID)
	if m[key.ID] == nil {
		return 0
	}
	return m[key.ID].X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(swcases): %v", err)
		}
		// Eligible: SwitchWithBreak (r), TypeSwitchWithBreak (r),
		// TrustedDepth2RequestURL (h), ZeroValueStructDeclAndNestedOmit (h.R),
		// AddrOfSelectorKeyFieldInvalidates (second m[key.ID], NOT redundant because &key.ID
		// invalidated the first guard!) -> 5 eligible, 6 ineligible
		// (SwitchWithFallthrough r via joined fallthrough -> non-nil origin,
		// TypeSwitchDefaultExits r, TrustedDepth2RequestURL h.Req.URL, CommaOkExplicitBoolCompare r,
		// CommaOkExplicitTrueCompare r, AddrOfSelectorKeyFieldInvalidates first m[key.ID]).
		if len(targets) != 5 || len(ineligible) != 6 {
			t.Fatalf("swcases targets=%d ineligible=%d, want 5 and 6; targets=%+v ineligible=%+v",
				len(targets), len(ineligible), targets, ineligible)
		}

		// Direct check for matchesGuardTarget fallback when diagTarget is empty.
		gt := guardTarget{
			site:         GuardSite{Pointer: `m["k"]`},
			matchTargets: []string{`m["k"]`},
		}
		if !matchesGuardTarget(`unguarded "m["k"]" here`, "", gt) {
			t.Errorf("expected matchesGuardTarget fallback to match raw quoted candidate")
		}
		if !matchesGuardTarget(`unguarded "m[\"k\"]" here`, "", gt) {
			t.Errorf("expected matchesGuardTarget fallback to match percent-q quoted candidate")
		}
		if matchesGuardTarget(`unguarded other here`, "", gt) {
			t.Errorf("expected matchesGuardTarget fallback to reject unrelated message")
		}
	})
}

func TestOuterPrefixMaskingCompoundAssignAndMapWritePrefix(t *testing.T) {
	t.Run("Finding 2: unguarded outer prefix masks guard only when no unmasked post-guard use remains", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/prefixmask\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package prefixmask

type DB struct{ Host string }

func (d *DB) Ping()  {}
func (d *DB) Close() {}

type Svc struct {
	db *DB
}

func EligibleTwoUsesUnmasksSecond(s *Svc) {
	if s.db == nil {
		return
	}
	s.db.Ping()
	s.db.Close()
}

func IneligibleSingleUseMasked(s *Svc) {
	if s.db == nil {
		return
	}
	s.db.Ping()
}

func IneligibleConditionalFirstUseStaysMasked(s *Svc, flag bool) {
	if s.db == nil {
		return
	}
	if flag {
		s.db.Ping()
	}
	s.db.Close()
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(prefixmask): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("prefixmask report = Total:%d Detected:%d Missed:%d Errors:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.RecallRate, rep.Results)
		}
		if rep.Ineligible != 2 {
			t.Fatalf("prefixmask Ineligible=%d, want 2; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if !strings.Contains(ig.Reason, "outer pointer prefix s is unguarded") {
				t.Errorf("unexpected ineligible reason: %+v", ig)
			}
		}
	})

	t.Run("Finding 3: compound assignments invalidate index vars and selector keys", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/compoundkey\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package compoundkey

type User struct{ Name string }
type KeyReq struct{ ID string }

func CompoundIndexVarInvalidates(items []*User, i int) string {
	if items[i] == nil {
		return ""
	}
	i += 1
	if items[i] == nil {
		return ""
	}
	return items[i].Name
}

func CompoundSelectorKeyInvalidates(m map[string]*User, req KeyReq) string {
	if m[req.ID] == nil {
		return ""
	}
	req.ID += "x"
	if m[req.ID] == nil {
		return ""
	}
	return m[req.ID].Name
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(compoundkey): %v", err)
		}
		// Both first guards are invalidated before deref (ineligible: reassigned before dereference);
		// both second guards stay eligible and are detected.
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Missed != 0 || rep.Errors != 0 || rep.Ineligible != 2 {
			t.Fatalf("compoundkey report = Total:%d Detected:%d Missed:%d Errors:%d Ineligible:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "reassigned before dereference" {
				t.Errorf("compoundkey ineligible reason = %q, want reassigned before dereference", ig.Reason)
			}
		}
	})

	t.Run("Finding 4: map writes record outer prefix dereferences on AssignStmt and IncDecStmt", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/mapwritepref\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package mapwritepref

type DB struct{}

func (d *DB) Ping() {}

type Svc struct {
	Name  string
	cache map[string]string
	n     map[string]int
	db    *DB
}

func IneligibleMapAssignDerefsPrefix(s *Svc, k, v string) string {
	s.cache[k] = v
	if s == nil {
		return ""
	}
	return s.Name
}

func IneligibleMapIncDecDerefsPrefix(s *Svc, k string) string {
	s.n[k]++
	if s == nil {
		return ""
	}
	return s.Name
}

func EligibleSubFieldGuardAfterMapWrite(s *Svc, k, v string) {
	s.cache[k] = v
	if s.db == nil {
		return
	}
	s.db.Ping()
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(mapwritepref): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.Errors != 0 || rep.Ineligible != 2 {
			t.Fatalf("mapwritepref report = Total:%d Detected:%d Missed:%d Errors:%d Ineligible:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "already dereferenced before guard" {
				t.Errorf("mapwritepref ineligible reason = %q, want already dereferenced before guard", ig.Reason)
			}
		}
	})
}

func TestAccumulatedDepthRebaseClosureLinksAndFlowRefinements(t *testing.T) {
	t.Run("Finding 5: accumulatedDepth tracks copy chains and caps at depth 3", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/accumdepth\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package accumdepth

type Owner struct{ Name string }
type Addr struct{ Owner *Owner }
type Profile struct{ Addr *Addr }
type User struct{ Profile *Profile }
type Req struct{ User *User }

type Node struct {
	Next *Node
	Val  int
}

func CopyExceedsDepth3(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User.Profile
	if u == nil {
		return ""
	}
	if u.Addr == nil {
		return ""
	}
	if u.Addr.Owner == nil {
		return ""
	}
	return u.Addr.Owner.Name
}

func SequentialNextChainExceedsDepth3(n *Node) int {
	if n == nil {
		return 0
	}
	n = n.Next
	if n == nil {
		return 0
	}
	n = n.Next
	if n == nil {
		return 0
	}
	n = n.Next
	if n == nil {
		return 0
	}
	if n.Next == nil {
		return 0
	}
	return n.Next.Val
}

func BareLocalFromDeepPathStaysEligible(req *Req) string {
	if req == nil || req.User == nil || req.User.Profile == nil || req.User.Profile.Addr == nil {
		return ""
	}
	owner := req.User.Profile.Addr.Owner
	if owner == nil {
		return ""
	}
	return owner.Name
}

func BranchMinDepthStaysInScope(flag bool, req *Req, fresh *Profile) string {
	if req == nil || req.User == nil {
		return ""
	}
	var u *Profile
	if flag {
		u = req.User.Profile
	} else {
		u = fresh
	}
	if u == nil {
		return ""
	}
	if u.Addr == nil {
		return ""
	}
	if u.Addr.Owner == nil {
		return ""
	}
	return u.Addr.Owner.Name
}
`)
		targets, _, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(accumdepth): %v", err)
		}
		// Per [R-PATH], copying into a bare local resets path depth to 0 (provenance
		// exportedDepth is separate from path depth and Gate 4 runs in -strict mode):
		// - CopyExceedsDepth3: u.Addr.Owner has path depth 2 <= 3 -> eligible.
		// - SequentialNextChainExceedsDepth3: n.Next has path depth 1 <= 3 -> eligible.
		// - BareLocalFromDeepPathStaysEligible: bare local `owner` has path depth 0 -> eligible.
		// - BranchMinDepthStaysInScope: u.Addr.Owner has path depth 2 <= 3 -> eligible.
		if unsupported["path-too-deep"] != 0 {
			t.Fatalf("accumdepth unsupported = %v, want path-too-deep=0", unsupported)
		}
		foundOwnerCount := 0
		foundBareOwner := false
		foundNext := false
		for _, gt := range targets {
			if gt.site.Pointer == "u.Addr.Owner" {
				foundOwnerCount++
			}
			if gt.site.Pointer == "owner" {
				foundBareOwner = true
			}
			if gt.site.Pointer == "n.Next" {
				foundNext = true
			}
		}
		if foundOwnerCount != 2 {
			t.Errorf("expected both u.Addr.Owner guards eligible (path depth 2 <= 3), got %d; targets=%+v", foundOwnerCount, targets)
		}
		if !foundNext {
			t.Errorf("expected SequentialNextChainExceedsDepth3 n.Next (path depth 1 <= 3) eligible; targets=%+v", targets)
		}
		if !foundBareOwner {
			t.Errorf("expected BareLocalFromDeepPathStaysEligible bare local `owner` to remain eligible; targets=%+v", targets)
		}

		// Verify bare local copied from depth-4 path is detected end-to-end.
		flowRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(accumdepth): %v", err)
		}
		detectedBareOwner := false
		for _, res := range flowRep.Results {
			if res.Site.Pointer == "owner" && res.Detected {
				detectedBareOwner = true
			}
		}
		if !detectedBareOwner {
			t.Errorf("expected BareLocalFromDeepPathStaysEligible `owner` guard to be detected; results=%+v", flowRep.Results)
		}
	})

	t.Run("Finding 6: struct/pointer copy rebases sub-path facts and closures inherit companion links", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/copyclosure\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package copyclosure

import "net/http"

type DB struct{ Name string }
type Config struct{ DB *DB }
type Res struct{ Name string }

func fetch() (*Res, error) { return &Res{Name: "ok"}, nil }

func IneligibleStructDerefCopyRebase(in *Config) string {
	if in == nil || in.DB == nil {
		return ""
	}
	cfg := *in
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func EligibleRebasedLocalNilEvidence() string {
	r := &http.Request{}
	r2 := r
	if r2.URL == nil {
		return ""
	}
	return r2.URL.Path
}

func IneligibleClosureInheritedErrLink() {
	res, err := fetch()
	defer func() {
		if err == nil {
			if res == nil {
				return
			}
			_ = res.Name
		}
	}()
}

func EligibleClosureMutatedErrCompanion() {
	res, err := fetch()
	defer func() {
		if err == nil {
			if res == nil {
				return
			}
			_ = res.Name
		}
	}()
	err = nil
}

func IneligibleClosureInheritedCommaOk(m map[string]*http.Request, k string) string {
	r, ok := m[k]
	fn := func() string {
		if ok {
			if r == nil {
				return ""
			}
			return r.Method
		}
		return ""
	}
	return fn()
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(copyclosure): %v", err)
		}
		// Eligible: r2.URL in EligibleRebasedLocalNilEvidence, res in EligibleClosureMutatedErrCompanion = 2.
		// Ineligible: cfg.DB (rebased nilGuarded), res (inherited err link), r (inherited comma-ok -> trusted) = 3.
		if len(targets) != 2 || len(ineligible) != 3 {
			t.Fatalf("copyclosure targets=%d ineligible=%d, want 2 and 3; targets=%+v; ineligible=%+v",
				len(targets), len(ineligible), targets, ineligible)
		}
		var reasons strings.Builder
		for _, ig := range ineligible {
			reasons.WriteString(ig.Reason + "\n")
		}
		for _, wantSub := range []string{
			"already guarded by dominating nil check",
			"error-checked (T, error) call",
			"trusted type *net/http.Request",
		} {
			if !strings.Contains(reasons.String(), wantSub) {
				t.Errorf("copyclosure ineligible reasons missing %q:\n%s", wantSub, reasons.String())
			}
		}
	})

	t.Run("Finding 7: non-goto labels, switch condition cases, and distinct constant indices/keys", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/flowrefine\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package flowrefine

type User struct{ Name string }

func fetch() (*User, error) { return &User{Name: "a"}, nil }

func IneligibleNonGotoLabelPreservesFact(u *User, xs []int) string {
	if u == nil {
		return ""
	}
outer:
	for _, x := range xs {
		if x < 0 {
			break outer
		}
		if u == nil {
			return ""
		}
		return u.Name
	}
	return u.Name
}

func IneligibleTaglessSwitchErrGuard() (string, error) {
	res, err := fetch()
	switch {
	case err != nil:
		return "", err
	}
	if res == nil {
		return "", nil
	}
	return res.Name, nil
}

func IneligibleTaglessSwitchDefaultErrGuard() (string, error) {
	res, err := fetch()
	switch {
	case err != nil:
		return "", err
	default:
		if res == nil {
			return "", nil
		}
		return res.Name, nil
	}
}

func IneligibleTaggedSwitchNilCase(u *User) string {
	switch u {
	case nil:
		return ""
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleDistinctConstSliceIndex(items []*User) string {
	if items[1] == nil {
		return ""
	}
	items[0] = nil
	if items[1] == nil {
		return ""
	}
	return items[1].Name
}

func IneligibleDistinctConstMapDelete(m map[string]*User) string {
	if m["b"] == nil {
		return ""
	}
	delete(m, "a")
	if m["b"] == nil {
		return ""
	}
	return m["b"].Name
}

func EligibleClearMapInvalidatesConstKey(m map[string]*User) string {
	if m["b"] == nil {
		return ""
	}
	clear(m)
	if m["b"] == nil {
		return ""
	}
	return m["b"].Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(flowrefine): %v", err)
		}
		// Ineligible guards at lines 16, 30, 42, 54, 65, 76 cover non-goto label
		// preservation, tagless/tagged switch err/nil guards, and distinct constant
		// slice-index / map-delete preservation. In IneligibleDistinctConstSliceIndex
		// and IneligibleDistinctConstMapDelete, the first guard is redundant before
		// the second, and the second is already guarded by the dominating first check.
		// EligibleClearMapInvalidatesConstKey keeps the second guard at line 87 eligible.
		ineligibleByLine := make(map[int]IneligibleGuard)
		for _, ig := range ineligible {
			ineligibleByLine[ig.Site.Line] = ig
		}
		for _, wantLine := range []int{16, 30, 42, 54, 65, 76} {
			if _, ok := ineligibleByLine[wantLine]; !ok {
				t.Errorf("expected guard at line %d to be ineligible; targets=%+v; ineligible=%+v", wantLine, targets, ineligible)
			}
		}
		foundClearSecond := false
		for _, gt := range targets {
			if gt.site.Line == 87 && gt.site.Pointer == `m["b"]` {
				foundClearSecond = true
			}
		}
		if !foundClearSecond {
			t.Errorf("expected EligibleClearMapInvalidatesConstKey second guard at line 87 to remain eligible; targets=%+v", targets)
		}
	})
}

func TestTypeFilteredStarClosureWritesAliasingOriginJoinAndSelectorErrLink(t *testing.T) {
	t.Run("Finding 1: *q = v type-filters invalidation for unrelated vs matching pointer types", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/starfilter\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package starfilter

type C struct{ Name string }
type B struct{ C *C }
type A struct{ B *B }
type WrapA struct{ Inner A }

func UnrelatedIntPtrLeavesPrefixIntact(a *A, n *int) string {
	if a == nil {
		return ""
	}
	if a.B == nil {
		return ""
	}
	*n = 1
	if a.B.C == nil {
		return ""
	}
	return a.B.C.Name
}

func MatchingStructPtrInvalidatesPrefix(a, pA *A) string {
	if a == nil || pA == nil {
		return ""
	}
	if a.B == nil {
		return ""
	}
	*pA = A{}
	if a.B == nil {
		return ""
	}
	return a.B.C.Name
}

func MatchingOuterStructPtrInvalidatesNestedPrefix(a *A, w *WrapA) string {
	if a == nil || w == nil {
		return ""
	}
	if a.B == nil {
		return ""
	}
	*w = WrapA{}
	if a.B == nil {
		return ""
	}
	return a.B.C.Name
}

func MatchingBareAddrTakenVarInvalidated(u *C) string {
	q := &u
	if u == nil {
		return ""
	}
	*q = nil
	if u == nil {
		return ""
	}
	return u.Name
}

func UnrelatedStarWriteLeavesBareAddrTakenVar(u *C, n *int) string {
	_ = &u
	if u == nil {
		return ""
	}
	*n = 1
	if u == nil {
		return ""
	}
	return u.Name
}

type KeyStruct struct{ ID string }

func StarWriteMatchesIndexVarAndKeyPathAndSlice(
	items []*C,
	m map[string]*C,
	i int,
	key *KeyStruct,
	pKey *KeyStruct,
	pElem **C,
) string {
	if key == nil || pKey == nil || pElem == nil {
		return ""
	}
	pi := &i
	if items[i] == nil {
		return ""
	}
	*pi = 0
	if items[i] == nil {
		return ""
	}
	*pElem = nil
	if items[i] == nil {
		return ""
	}
	if m[key.ID] == nil {
		return ""
	}
	*pKey = KeyStruct{ID: "other"}
	if m[key.ID] == nil {
		return ""
	}
	return items[i].Name + m[key.ID].Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(starfilter): %v", err)
		}
		// UnrelatedIntPtrLeavesPrefixIntact: a, a.B, a.B.C ALL eligible (a.B NOT cleared by *n = 1)!
		// MatchingStructPtrInvalidatesPrefix: second `if a.B == nil` eligible (NOT redundant because *pA = A{} cleared first!).
		// MatchingOuterStructPtrInvalidatesNestedPrefix: second `if a.B == nil` eligible (*w = WrapA{} cleared first!).
		// MatchingBareAddrTakenVarInvalidated: second `if u == nil` eligible (*q = nil cleared first!).
		// UnrelatedStarWriteLeavesBareAddrTakenVar: second `if u == nil` INELIGIBLE (already guarded, *n = 1 didn't clear u!).
		// StarWriteMatchesIndexVarAndKeyPathAndSlice: *pi=0 clears items[i], *pElem=nil clears items[i], *pKey=KeyStruct{} clears m[key.ID]!
		eligibleKeys := make(map[string]bool)
		for _, gt := range targets {
			eligibleKeys[fmt.Sprintf("%s@%d", gt.site.Pointer, gt.site.Line)] = true
		}
		for _, want := range []string{"a@9", "a.B@12", "a.B.C@16", "a.B@30", "a.B@44", "u@56", "items[i]@96", "m[key.ID]@103"} {
			if !eligibleKeys[want] {
				t.Errorf("expected %s to be eligible; targets=%+v; ineligible=%+v", want, targets, ineligible)
			}
		}
		foundBareUnrelatedDominated := false
		for _, ig := range ineligible {
			if ig.Site.Pointer == "u" && ig.Site.Line == 68 && ig.Reason == "already guarded by dominating nil check" {
				foundBareUnrelatedDominated = true
			}
		}
		if !foundBareUnrelatedDominated {
			t.Errorf("expected UnrelatedStarWriteLeavesBareAddrTakenVar second u (line 68) to stay dominated after *n=1; ineligible=%+v", ineligible)
		}
		// Ensure *n = 1 in UnrelatedIntPtrLeavesPrefixIntact does NOT set per-use invalidated on a.B!
		for _, gt := range targets {
			if gt.site.Pointer == "a.B" && gt.site.Line == 12 && gt.allPostUsesInvalidated() {
				t.Errorf("UnrelatedIntPtrLeavesPrefixIntact a.B allPostUsesInvalidated=true, want false")
			}
		}
	})

	t.Run("Finding 2: closure writes update enclosing scope facts (explicit nil, unknown downgrade, guaranteed non-nil)", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureenclosing\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closureenclosing

import "net/http"

type User struct{ Name string }

func loadReq() *http.Request { return &http.Request{} }

func EligibleClosureWritesNil() string {
	u := &User{Name: "init"}
	func() { u = nil }()
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleClosureWritesUnknownDowngradesTrusted() string {
	var req *http.Request
	fill := func() { req = loadReq() }
	fill()
	if req == nil {
		return ""
	}
	return req.URL.Path
}

func IneligibleClosureWritesGuaranteedNonNilPreservesNonNil() string {
	u := &User{Name: "init"}
	func() { u = &User{Name: "updated"} }()
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleClosureWritesNonNilDowngradesZeroTrusted() string {
	var req *http.Request
	func() { req = &http.Request{} }()
	if req == nil {
		return ""
	}
	return req.URL.Path
}

type Holder struct{ U *User }

func (h *Holder) Reload() { h.U = nil }

func EligibleClosureFieldIndexAndAddrMutations(items []*User, i int, h Holder, pH *Holder) string {
	if items[i] == nil {
		return ""
	}
	func() {
		i++
		items[0] = nil
		h.Reload()
		*pH = Holder{}
	}()
	if items[i] == nil {
		return ""
	}
	if h.U == nil {
		return ""
	}
	return items[i].Name + h.U.Name
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closureenclosing): %v", err)
		}
		// Eligible:
		// - EligibleClosureWritesNil (u)
		// - EligibleClosureFieldIndexAndAddrMutations (second items[i], h.U)
		// (First items[i] is followed by second items[i] before deref -> redundant before subsequent nil check.)
		// Ineligible:
		// - IneligibleClosureWritesUnknownDowngradesTrusted (req -> trusted type *net/http.Request)
		// - IneligibleClosureWritesGuaranteedNonNilPreservesNonNil (u -> non-nil origin)
		// - IneligibleClosureWritesNonNilDowngradesZeroTrusted (req -> trusted type *net/http.Request)
		// - EligibleClosureFieldIndexAndAddrMutations first items[i] (redundant before subsequent nil check)
		if rep.TotalGuards != 3 || rep.Detected != 3 || rep.Missed != 0 || rep.Errors != 0 {
			t.Fatalf("closureenclosing report = Total:%d Detected:%d Missed:%d Errors:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Results, rep.IneligibleGuards)
		}
		if rep.Ineligible != 4 {
			t.Fatalf("closureenclosing Ineligible=%d, want 4; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		trustedCount, nonNilCount := 0, 0
		for _, ig := range rep.IneligibleGuards {
			switch {
			case strings.Contains(ig.Reason, "trusted type *net/http.Request"):
				trustedCount++
			case strings.Contains(ig.Reason, "non-nil origin"):
				nonNilCount++
			}
		}
		if trustedCount != 2 || nonNilCount != 1 {
			t.Errorf("closureenclosing ineligible breakdown: trusted=%d nonNil=%d, want 2 and 1; got=%+v",
				trustedCount, nonNilCount, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 3: Policy §4 non-aliasing struct copy and guaranteed non-nil aliased write trigger BaselineConflicts on faulty baseline", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/aliasconflict\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package aliasconflict

type DB struct{ Host string }
type Config struct{ DB *DB }
type Profile struct{ Name string }
type User struct {
	Name    string
	Profile *Profile
}
type Box struct{ User *User }

func NonAliasingStructCopyGuard(good Config) string {
	if good.DB == nil {
		return ""
	}
	bad := good
	bad.DB = nil
	return good.DB.Host
}

func GuaranteedNonNilAliasedWriteGuard(a, b *Box) string {
	if a == nil || b == nil {
		return ""
	}
	if a.User == nil {
		return ""
	}
	b.User = &User{Name: "safe"}
	return a.User.Name
}

func GuaranteedNonNilStillInvalidatesDeeperSubPath(a, b *Box) string {
	if a == nil || b == nil {
		return ""
	}
	if a.User == nil {
		return ""
	}
	if a.User.Profile == nil {
		return ""
	}
	b.User = &User{Name: "safe"}
	return a.User.Profile.Name
}

func NonAliasingStructCopyDoesNotClearPriorGuard(good Config) string {
	if good.DB == nil {
		return ""
	}
	bad := good
	bad.DB = nil
	if good.DB == nil {
		return ""
	}
	return good.DB.Host
}

type KeyVal struct{ ID string }

func NonAliasingStructCopyIndexKey(m map[string]*User, good KeyVal) string {
	if m[good.ID] == nil {
		return ""
	}
	bad := good
	bad.ID = "changed"
	if m[good.ID] == nil {
		return ""
	}
	return m[good.ID].Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(aliasconflict): %v", err)
		}
		// Check NonAliasingStructCopyDoesNotClearPriorGuard (line 52) and
		// NonAliasingStructCopyIndexKey (line 66): second guards MUST stay dominated!
		foundSecondGoodIneligible := false
		foundSecondKeyIneligible := false
		for _, ig := range ineligible {
			if ig.Site.Line == 52 && ig.Reason == "already guarded by dominating nil check" {
				foundSecondGoodIneligible = true
			}
			if ig.Site.Line == 66 && ig.Reason == "already guarded by dominating nil check" {
				foundSecondKeyIneligible = true
			}
		}
		if !foundSecondGoodIneligible {
			t.Errorf("expected second good.DB guard (line 52) to stay dominated after bad.DB=nil; ineligible=%+v", ineligible)
		}
		if !foundSecondKeyIneligible {
			t.Errorf("expected second m[good.ID] guard (line 66) to stay dominated after bad.ID=\"changed\"; ineligible=%+v", ineligible)
		}

		// Verify per-use invalidated flags:
		// - line 13 (`good.DB`): false (`bad.DB = nil` does NOT alias `good.DB`!)
		// - line 25 (`a.User`): false (`b.User = &User{}` is guaranteed non-nil at final segment!)
		// - line 39 (`a.User.Profile`): true (`b.User = &User{}` invalidates deeper sub-path `a.User.Profile`!)
		byLine := make(map[int]guardTarget)
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		if byLine[13].allPostUsesInvalidated() {
			t.Errorf("NonAliasingStructCopyGuard (line 13) allPostUsesInvalidated=true, want false")
		}
		if byLine[25].allPostUsesInvalidated() {
			t.Errorf("GuaranteedNonNilAliasedWriteGuard (line 25) allPostUsesInvalidated=true, want false")
		}
		if !byLine[39].allPostUsesInvalidated() {
			t.Errorf("GuaranteedNonNilStillInvalidatesDeeperSubPath (line 39) allPostUsesInvalidated=false, want true")
		}

		// Faulty baseline analyzer reporting all three uses:
		// - line 18 (`good.DB.Host`) & line 29 (`a.User.Name`) MUST become BaselineConflicts (2)!
		// - line 43 (`a.User.Profile.Name`) legitimately has post-guard invalidation -> Ineligible ("already reported in baseline")!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_alias",
				Doc:  "reports baseline diagnostics on good.DB, a.User, and a.User.Profile",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 18: `\treturn good.DB.Host` -> col 9 (offset 8)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(18) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "good.DB" unguarded`,
						})
						// Line 29: `\treturn a.User.Name` -> col 9 (offset 8)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(29) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "a.User" unguarded`,
						})
						// Line 43: `\treturn a.User.Profile.Name` -> col 9 (offset 8)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(43) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "a.User.Profile" invalidated`,
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(aliasconflict): %v", err)
		}
		if rep.BaselineConflicts != 2 {
			t.Fatalf("aliasconflict BaselineConflicts = %d, want 2 (good.DB + a.User); results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		foundDeeperBaselineIneligible := false
		for _, ig := range rep.IneligibleGuards {
			if ig.Site.Line == 39 && ig.Reason == "already reported in baseline" {
				foundDeeperBaselineIneligible = true
			}
		}
		if !foundDeeperBaselineIneligible {
			t.Errorf("expected a.User.Profile (line 39) to be classified already reported in baseline; ineligible=%+v", rep.IneligibleGuards)
		}
	})

	t.Run("Finding 5: pairwise (originExported, accumulatedDepth) join preserves exported depth across default-trusted join", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/originjoin\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package originjoin

type Owner struct{ Name string }
type Addr struct{ Owner *Owner }
type Profile struct{ Addr *Addr }
type User struct{ Profile *Profile }
type Req struct{ User *User }

func lookupProfile() *Profile { return &Profile{} }

func ExportedMixedJoinKeepsExportedDepth(c bool, req *Req) string {
	if req == nil || req.User == nil {
		return ""
	}
	p := req.User.Profile
	if c {
		p = lookupProfile()
	}
	if p == nil {
		return ""
	}
	if p.Addr == nil {
		return ""
	}
	if p.Addr.Owner == nil {
		return ""
	}
	return p.Addr.Owner.Name
}

func ExportedBothExportedTakesMinDepth(c bool, req *Req, fresh *Profile) string {
	if req == nil || req.User == nil {
		return ""
	}
	p := req.User.Profile
	if c {
		p = fresh
	}
	if p == nil {
		return ""
	}
	if p.Addr == nil {
		return ""
	}
	if p.Addr.Owner == nil {
		return ""
	}
	return p.Addr.Owner.Name
}
`)
		targets, _, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(originjoin): %v", err)
		}
		// Per [R-PATH], copying into bare local `p` resets path depth to 0 in -strict mode,
		// so p.Addr (depth 1) and p.Addr.Owner (depth 2) both remain eligible regardless of
		// provenance exportedDepth joins.
		if unsupported["path-too-deep"] != 0 {
			t.Fatalf("originjoin unsupported = %v, want path-too-deep=0", unsupported)
		}
		eligibleLines := make(map[int]string)
		for _, gt := range targets {
			eligibleLines[gt.site.Line] = gt.site.Pointer
		}
		if eligibleLines[22] != "p.Addr" {
			t.Errorf("expected ExportedMixedJoinKeepsExportedDepth p.Addr (line 22) eligible; targets=%+v", targets)
		}
		if eligibleLines[25] != "p.Addr.Owner" {
			t.Errorf("expected ExportedMixedJoinKeepsExportedDepth p.Addr.Owner (line 25) eligible; targets=%+v", targets)
		}
		if eligibleLines[45] != "p.Addr.Owner" {
			t.Errorf("expected ExportedBothExportedTakesMinDepth p.Addr.Owner (line 45) eligible; targets=%+v", targets)
		}
	})

	t.Run("Finding 6: applyMultiReturnCallFacts links trackable selector paths to err", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/selerrlink\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package selerrlink

import "net/http"

type DB struct{}

func (d *DB) Ping() {}

type Svc struct {
	db  *DB
	req *http.Request
}

func openDB() (*DB, error)         { return &DB{}, nil }
func loadReq() (*http.Request, error) { return &http.Request{}, nil }

func IneligibleSelectorErrChecked(s *Svc) error {
	if s == nil {
		return nil
	}
	var err error
	s.db, err = openDB()
	if err != nil {
		return err
	}
	if s.db == nil {
		return nil
	}
	s.db.Ping()
	return nil
}

func EligibleSelectorDiscardedErr(s *Svc) string {
	if s == nil {
		return ""
	}
	s.req, _ = loadReq()
	if s.req == nil {
		return ""
	}
	return s.req.Method
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(selerrlink): %v", err)
		}
		// Eligible: IneligibleSelectorErrChecked outer `s`, EligibleSelectorDiscardedErr outer `s` & `s.req` (3).
		// Ineligible: IneligibleSelectorErrChecked `s.db` ("pointer from error-checked (T, error) call") (1).
		if len(targets) != 3 {
			t.Fatalf("selerrlink targets len=%d, want 3; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		if len(ineligible) != 1 || ineligible[0].Site.Pointer != "s.db" || ineligible[0].Reason != "pointer from error-checked (T, error) call" {
			t.Fatalf("selerrlink ineligible = %+v, want s.db error-checked (T, error) call", ineligible)
		}
	})
}

func TestCopyMediatedPerUseInvalidationClosuresUnifiedRHSAndLoopExitFacts(t *testing.T) {
	t.Run("Finding 1: copy-mediated derefs stay eligible and zero guards are silently dropped", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/copymediated\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package copymediated

type DB struct{ Host string }
type Config struct{ DB *DB }
type User struct{ Name string }
type Req struct{ User *User }
type Box struct{ U *User }

func (u *User) Handle() {}
func sink(fn func())    { _ = fn }
func passUser(u *User) string {
	_ = u
	return ""
}

func EligibleDirectFieldCopy(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	return u.Name
}

func EligiblePrefixStructPtrCopy(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	r := req
	return r.User.Name
}

func EligibleDerefStructCopy(in *Config) string {
	if in == nil {
		return ""
	}
	if in.DB == nil {
		return ""
	}
	cfg := *in
	return cfg.DB.Host
}

type DeepC struct{ Name string }
type DeepB struct{ C *DeepC }
type DeepA struct{ B *DeepB }

func EligibleVarDeclAndDepth2PrefixCopy(req *Req, a *DeepA) string {
	if req == nil || a == nil || a.B == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	var u = req.User
	if a.B.C == nil {
		return ""
	}
	x := a
	return u.Name + x.B.C.Name
}

func EligibleCopySurvivesOriginalReassign(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	req.User = nil
	return u.Name
}

func IneligibleCopyReassignedBeforeUse(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	u = &User{Name: "fresh"}
	return u.Name
}

func IneligibleCopyIndependentlyGuarded(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleCopyNonPanickingMethodVal(req *Req) {
	if req == nil {
		return
	}
	if req.User == nil {
		return
	}
	u := req.User
	sink(u.Handle)
}

func EligibleCopyClosureInheritable(req *Req) func() string {
	if req == nil {
		return nil
	}
	if req.User == nil {
		return nil
	}
	u := req.User
	return func() string {
		return u.Name
	}
}

func UnsupportedDirectPathClosureOnly(req *Req) func() string {
	if req == nil {
		return nil
	}
	if req.User == nil {
		return nil
	}
	return func() string {
		return req.User.Name
	}
}

func UnsupportedIndirectSubsequentUse(u *User) string {
	if u == nil {
		return ""
	}
	b := Box{U: u}
	return b.U.Name
}

func UnsupportedPassOnly(u *User) string {
	if u == nil {
		return ""
	}
	return passUser(u)
}

func UnsupportedComplexCondition(u *User) string {
	if (u == nil) == true {
		return ""
	}
	return u.Name
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(copymediated): %v", err)
		}

		// Eligible:
		// - EligibleDirectFieldCopy: req (line 17), req.User (line 20)
		// - EligiblePrefixStructPtrCopy: req (line 28), req.User (line 31)
		// - EligibleDerefStructCopy: in (line 39), in.DB (line 42)
		// - EligibleCopySurvivesOriginalReassign: req (line 50), req.User (line 53)
		// - IneligibleCopyReassignedBeforeUse: req (line 62)
		// - IneligibleCopyIndependentlyGuarded: req (line 74), inner u (line 81)
		// - IneligibleCopyNonPanickingMethodVal: req (line 88)
		// - UnsupportedCopyClosureOnly: req (line 99)
		// Total = 13 eligible guards.
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		for _, tc := range []struct {
			line      int
			ptr       string
			wantMatch string
		}{
			{20, "req.User", "u"},
			{31, "req.User", "r.User"},
			{42, "in.DB", "cfg.DB"},
			{57, "req.User", "u"},
			{61, "a.B.C", "x.B.C"},
			{72, "req.User", "u"},
			{121, "req.User", "u"},
		} {
			gt, ok := byLine[tc.line]
			if !ok || gt.site.Pointer != tc.ptr {
				t.Fatalf("expected eligible guard %s@%d; targets=%+v; ineligible=%+v; unsupported=%v",
					tc.ptr, tc.line, targets, ineligible, unsupported)
			}
			if !gt.matchesDiagTarget(tc.wantMatch) {
				t.Errorf("guard %s@%d matchTargets=%v missing alias %q", tc.ptr, tc.line, gt.matchTargets, tc.wantMatch)
			}
		}

		// End-to-end deletion detection on the direct copy fixture via newTestFlowAnalyzer.
		copyDir := t.TempDir()
		writeTestFile(t, filepath.Join(copyDir, "go.mod"), "module example.com/copye2e\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(copyDir, "sample.go"), `package copye2e

type User struct{ Name string }
type Req struct{ User *User }

func DirectCopy(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	return u.Name
}
`)
		rep, err := runGuardDeletionPackages(copyDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(copye2e): %v", err)
		}
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 {
			t.Fatalf("copye2e report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Results)
		}

		// Ineligible copy cases:
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[84] == "" {
			t.Errorf("expected IneligibleCopyReassignedBeforeUse req.User (line 84) ineligible; got=%+v", ineligible)
		}
		if ineligByLine[96] != "subsequent dereference independently nil-guarded" {
			t.Errorf("IneligibleCopyIndependentlyGuarded req.User (line 96) reason = %q, want independently nil-guarded", ineligByLine[96])
		}
		if ineligByLine[110] != "only used in non-panicking operation" {
			t.Errorf("IneligibleCopyNonPanickingMethodVal req.User (line 110) reason = %q, want non-panicking operation", ineligByLine[110])
		}
		if ineligByLine[151] != "pass-only" {
			t.Errorf("UnsupportedPassOnly u (line 151) reason = %q, want pass-only", ineligByLine[151])
		}

		// Catch-all invariant: none of the unsupported patterns were silently dropped.
		if unsupported["non-inheritable-closure-only-deref"] != 1 {
			t.Errorf("unsupported[non-inheritable-closure-only-deref] = %d, want 1 (all=%v)", unsupported["non-inheritable-closure-only-deref"], unsupported)
		}
		if unsupported["untracked-subsequent-use"] != 1 {
			t.Errorf("unsupported[untracked-subsequent-use] = %d, want 1 (all=%v)", unsupported["untracked-subsequent-use"], unsupported)
		}
		if unsupported["complex-condition"] != 1 {
			t.Errorf("unsupported[complex-condition] = %d, want 1 (all=%v)", unsupported["complex-condition"], unsupported)
		}
	})

	t.Run("Finding 2: per-use branch-aware invalidation and package-var field call rule trigger BaselineConflicts", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/peruseinv\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package peruseinv

type User struct {
	Name  string
	Other string
}
type DB struct{ Host string }
type Config struct{ DB *DB }

var pkgCfg Config
var pkgUser *User

func decode(dst **User) { _ = dst }
func unrelatedCall()    {}

func PartialBaselineBranchStaysEligible(cond bool, u *User) string {
	if u == nil {
		return ""
	}
	if cond {
		decode(&u)
		return u.Name
	}
	return u.Other
}

func PkgFieldWithUnrelatedCall() string {
	if pkgCfg.DB == nil {
		return ""
	}
	unrelatedCall()
	return pkgCfg.DB.Host
}

func BarePkgVarWithCall() string {
	if pkgUser == nil {
		return ""
	}
	unrelatedCall()
	return pkgUser.Name
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(peruseinv): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// PartialBaselineBranchStaysEligible (line 17): u.Name (line 22) invalidated=true, u.Other (line 24) invalidated=false!
		partial := byLine[17]
		if len(partial.postUses) != 2 {
			t.Fatalf("PartialBaselineBranchStaysEligible postUses = %+v, want 2", partial.postUses)
		}
		if !partial.postUses[0].invalidated || partial.postUses[1].invalidated {
			t.Errorf("PartialBaselineBranchStaysEligible postUses invalidated = [%v, %v], want [true, false]",
				partial.postUses[0].invalidated, partial.postUses[1].invalidated)
		}
		// PkgFieldWithUnrelatedCall (line 28): pkgCfg.DB.Host has invalidated=false!
		if byLine[28].allPostUsesInvalidated() {
			t.Errorf("PkgFieldWithUnrelatedCall (line 28) invalidated=true, want false (unrelated call does not invalidate field facts)")
		}
		// BarePkgVarWithCall (line 36): bare pkgUser ALSO has invalidated=false
		// (Policy §4: arbitrary unrelated calls do not invalidate bare package vars).
		if byLine[36].allPostUsesInvalidated() {
			t.Errorf("BarePkgVarWithCall (line 36) invalidated=true, want false")
		}

		// Faulty analyzer reports BOTH branches of PartialBaselineBranchStaysEligible,
		// PLUS PkgFieldWithUnrelatedCall, PLUS BarePkgVarWithCall in baseline:
		// ALL THREE MUST trigger BaselineConflicts (3) with Ineligible == 0!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_peruse",
				Doc:  "falsely reports clean branch and package-var uses in baseline",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(22) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" invalidated in cond branch`,
						})
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(24) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" falsely reported after returning branch`,
						})
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(32) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "pkgCfg.DB" falsely invalidated by unrelated call`,
						})
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(40) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "pkgUser" falsely invalidated by unrelated call`,
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(peruseinv): %v", err)
		}
		if rep.TotalGuards != 3 || rep.BaselineConflicts != 3 || rep.Ineligible != 0 {
			t.Fatalf("peruseinv report = Total:%d Conflicts:%d Ineligible:%d, want Total:3 Conflicts:3 Ineligible:0; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.BaselineConflicts, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
		for _, res := range rep.Results {
			if !res.BaselineConflict {
				t.Errorf("expected BaselineConflict=true for %+v", res.Site)
			}
		}
	})

	t.Run("Finding 3: stored-closure write summaries apply at invocation, not creation, and defer does not invalidate body", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/storedclosure\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package storedclosure

type User struct{ X int }

func run(fn func()) { fn() }

func EligibleResetInvokedAfterInit(u *User) int {
	reset := func() { u = nil }
	u = &User{X: 1}
	reset()
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleCopiedClosureInvoked(u *User) int {
	reset := func() { u = nil }
	f2 := reset
	u = &User{X: 1}
	f2()
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleStoredClosurePassedToCall(u *User) int {
	reset := func() { u = nil }
	u = &User{X: 1}
	run(reset)
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleBranchJoinedClosure(cond bool, u *User) int {
	var f func()
	if cond {
		f = func() { u = nil }
	} else {
		f = func() {}
	}
	u = &User{X: 1}
	f()
	if u == nil {
		return 0
	}
	return u.X
}

func IneligibleUninvokedStoredClosure() int {
	u := &User{X: 1}
	f := func() { u = nil }
	_ = f
	if u == nil {
		return 0
	}
	return u.X
}

func IneligibleReassignedStoredClosure() int {
	u := &User{X: 1}
	f := func() { u = nil }
	f = func() {}
	f()
	if u == nil {
		return 0
	}
	return u.X
}

func IneligibleDeferredStoredClosure() int {
	u := &User{X: 1}
	reset := func() { u = nil }
	defer reset()
	if u == nil {
		return 0
	}
	return u.X
}

func PostGuardStoredClosureInvalidates(u *User) int {
	reset := func() { u = nil }
	if u == nil {
		return 0
	}
	reset()
	return u.X
}

func PostGuardDeferredClosureDoesNotInvalidate(u *User) int {
	reset := func() { u = nil }
	if u == nil {
		return 0
	}
	defer reset()
	return u.X
}

func PostGuardUninvokedClosureDoesNotInvalidate(u *User) int {
	if u == nil {
		return 0
	}
	f := func() { u = nil }
	_ = f
	return u.X
}

func PostGuardGoClosureInvalidates(u *User) int {
	reset := func() { u = nil }
	if u == nil {
		return 0
	}
	go reset()
	return u.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(storedclosure): %v", err)
		}
		// Eligible targets: 4 pre-guard invoked/passed/joined + 4 post-guard = 8.
		// Ineligible: IneligibleUninvokedStoredClosure, IneligibleReassignedStoredClosure, IneligibleDeferredStoredClosure = 3.
		if len(targets) != 8 || len(ineligible) != 3 {
			t.Fatalf("storedclosure targets=%d ineligible=%d, want 8 and 3; targets=%+v; ineligible=%+v",
				len(targets), len(ineligible), targets, ineligible)
		}
		for _, ig := range ineligible {
			if !strings.Contains(ig.Reason, "non-nil origin") {
				t.Errorf("unexpected ineligible reason for %+v: %q", ig.Site, ig.Reason)
			}
		}

		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// PostGuardStoredClosureInvalidates (line 86): invalidated=true!
		if !byLine[86].allPostUsesInvalidated() {
			t.Errorf("PostGuardStoredClosureInvalidates (line 86) invalidated=false, want true")
		}
		// PostGuardDeferredClosureDoesNotInvalidate (line 95): invalidated=false!
		if byLine[95].allPostUsesInvalidated() {
			t.Errorf("PostGuardDeferredClosureDoesNotInvalidate (line 95) invalidated=true, want false")
		}
		// PostGuardUninvokedClosureDoesNotInvalidate (line 103): invalidated=false!
		if byLine[103].allPostUsesInvalidated() {
			t.Errorf("PostGuardUninvokedClosureDoesNotInvalidate (line 103) invalidated=true, want false")
		}
		// PostGuardGoClosureInvalidates (line 113): invalidated=true!
		if !byLine[113].allPostUsesInvalidated() {
			t.Errorf("PostGuardGoClosureInvalidates (line 113) invalidated=false, want true")
		}

		// End-to-end check on isolated (a), (b), (c) fixtures from Finding 3:
		// (a) reset := func() { u = nil }; u = &User{}; reset(); if u == nil { return }; _ = u.X -> Eligible & Detected!
		// (b) reset := func() { u = nil }; if u == nil { return }; reset(); _ = u.X -> baseline NG004 becomes Ineligible ("already reported in baseline"), NOT BaselineConflict!
		// (c) u := &User{}; f := func() { u = nil }; _ = f; if u == nil { return }; _ = u.X -> Ineligible ("non-nil origin")!
		e2eDir := t.TempDir()
		writeTestFile(t, filepath.Join(e2eDir, "go.mod"), "module example.com/closuree2e\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(e2eDir, "sample.go"), `package closuree2e

type User struct{ X int }

func CaseA(u *User) int {
	reset := func() { u = nil }
	u = &User{X: 1}
	reset()
	if u == nil {
		return 0
	}
	return u.X
}

func CaseB(u *User) int {
	reset := func() { u = nil }
	if u == nil {
		return 0
	}
	reset()
	return u.X
}

func CaseC() int {
	u := &User{X: 1}
	f := func() { u = nil }
	_ = f
	if u == nil {
		return 0
	}
	return u.X
}
`)
		mockFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "mock_stored_closure",
				Doc:  "reports CaseB baseline NG004 and CaseA on guard deletion",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// CaseB line 21: `\treturn u.X` -> col 9 (offset 8) always reported in baseline.
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(21) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" guard invalidated by reset()`,
						})
						// CaseA line 9 deleted -> line 12 `\treturn u.X` (col 9) exposed.
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok || tf.Line(ifStmt.Pos()) != 9 {
								return true
							}
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(12) + 8,
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `pointer "u" is unguarded`,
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
			t.Fatalf("runGuardDeletionPackages(closuree2e): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Ineligible != 2 || rep.Errors != 0 {
			t.Fatalf("closuree2e report = Total:%d Detected:%d Missed:%d Conflicts:%d Ineligible:%d Errors:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Ineligible, rep.Errors, rep.Results, rep.IneligibleGuards)
		}
		reasons := map[int]string{}
		for _, ig := range rep.IneligibleGuards {
			reasons[ig.Site.Line] = ig.Reason
		}
		if reasons[17] != "already reported in baseline" {
			t.Errorf("CaseB (line 17) reason = %q, want already reported in baseline", reasons[17])
		}
		if !strings.Contains(reasons[28], "non-nil origin") {
			t.Errorf("CaseC (line 28) reason = %q, want non-nil origin", reasons[28])
		}
	})

	t.Run("Finding 4: unified guaranteed-non-nil RHS for field/index/star writes and separated &u addrAliases", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/unifiedrhs\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package unifiedrhs

type Inner struct{ V int }
type User struct {
	X     int
	Inner *Inner
}

func decode(dst **User) { _ = dst }

func IneligibleStarWriteGuaranteedNonNil(u *User) int {
	q := &u
	if u == nil {
		return 0
	}
	*q = &User{X: 1}
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleStarWriteGuaranteedNonNilInvalidatesDeeper(u *User) int {
	q := &u
	if u == nil {
		return 0
	}
	if u.Inner == nil {
		return 0
	}
	*q = &User{X: 1}
	if u.Inner == nil {
		return 0
	}
	return u.Inner.V
}

func IndexWriteGuaranteedNonNilPreservesSameLevel(items []*User, i, j int) int {
	if items[i] == nil {
		return 0
	}
	items[j] = &User{X: 1}
	return items[i].X
}

func IndexWriteGuaranteedNonNilInvalidatesDeeper(items []*User, i, j int) int {
	if items[i] == nil {
		return 0
	}
	if items[i].Inner == nil {
		return 0
	}
	items[j] = &User{X: 1}
	return items[i].Inner.V
}

func IneligibleUnusedAddrTakenDoesNotClearGuard(u *User) int {
	if u == nil {
		return 0
	}
	q := &u
	_ = q
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleAddrAliasPassedToCallClearsGuard(u *User) int {
	if u == nil {
		return 0
	}
	q := &u
	decode(q)
	if u == nil {
		return 0
	}
	return u.X
}

func DeferAddrTakenDoesNotInvalidate(u *User) int {
	if u == nil {
		return 0
	}
	defer decode(&u)
	return u.X
}

func BranchJoinedAddrAliasAndLoopCall(cond bool, n int, u, v *User) int {
	if u == nil || v == nil {
		return 0
	}
	var q **User
	if cond {
		q = &u
	} else {
		q = &v
	}
	decode(q)
	for i := 0; i < n; i++ {
		decode(&u)
	}
	if u == nil {
		return 0
	}
	if v == nil {
		return 0
	}
	return u.X + v.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(unifiedrhs): %v", err)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		// IneligibleStarWriteGuaranteedNonNil 2nd guard (line 17): dominated!
		if ineligByLine[17] != "already guarded by dominating nil check" {
			t.Errorf("IneligibleStarWriteGuaranteedNonNil 2nd guard (line 17) = %q, want dominating nil check (all=%+v)", ineligByLine[17], ineligible)
		}
		// IneligibleUnusedAddrTakenDoesNotClearGuard 2nd guard (line 63): dominated!
		if ineligByLine[63] != "already guarded by dominating nil check" {
			t.Errorf("IneligibleUnusedAddrTakenDoesNotClearGuard 2nd guard (line 63) = %q, want dominating nil check (all=%+v)", ineligByLine[63], ineligible)
		}

		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// EligibleStarWriteGuaranteedNonNilInvalidatesDeeper 2nd u.Inner guard (line 32): Eligible!
		if _, ok := byLine[32]; !ok {
			t.Errorf("expected EligibleStarWriteGuaranteedNonNilInvalidatesDeeper 2nd u.Inner (line 32) eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// EligibleAddrAliasPassedToCallClearsGuard 2nd guard (line 75): Eligible!
		if _, ok := byLine[75]; !ok {
			t.Errorf("expected EligibleAddrAliasPassedToCallClearsGuard 2nd u (line 75) eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// IndexWriteGuaranteedNonNilPreservesSameLevel (line 39): invalidated=false!
		if byLine[39].allPostUsesInvalidated() {
			t.Errorf("IndexWriteGuaranteedNonNilPreservesSameLevel (line 39) invalidated=true, want false")
		}
		// IndexWriteGuaranteedNonNilInvalidatesDeeper (line 50): invalidated=true!
		if !byLine[50].allPostUsesInvalidated() {
			t.Errorf("IndexWriteGuaranteedNonNilInvalidatesDeeper (line 50) invalidated=false, want true")
		}
		// DeferAddrTakenDoesNotInvalidate (line 82): invalidated=false!
		if byLine[82].allPostUsesInvalidated() {
			t.Errorf("DeferAddrTakenDoesNotInvalidate (line 82) invalidated=true, want false")
		}
		// BranchJoinedAddrAliasAndLoopCall: both u (line 103) and v (line 106) eligible after decode(q) & loop decode(&u)!
		if _, ok := byLine[103]; !ok {
			t.Errorf("expected BranchJoinedAddrAliasAndLoopCall u (line 103) eligible; targets=%+v", targets)
		}
		if _, ok := byLine[106]; !ok {
			t.Errorf("expected BranchJoinedAddrAliasAndLoopCall v (line 106) eligible; targets=%+v", targets)
		}

		// Faulty baseline analyzer reporting IndexWriteGuaranteedNonNilPreservesSameLevel (line 43)
		// AND IndexWriteGuaranteedNonNilInvalidatesDeeper (line 54):
		// - line 39 (`items[i]`) MUST record BaselineConflict (invalidated=false)!
		// - line 50 (`items[i].Inner`) becomes Ineligible ("already reported in baseline")!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_index_rhs",
				Doc:  "reports both items[i].X and items[i].Inner.V in baseline",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(43) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "items[i]" falsely invalidated`,
						})
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(54) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "items[i].Inner" invalidated`,
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(unifiedrhs): %v", err)
		}
		if rep.BaselineConflicts != 1 {
			t.Fatalf("unifiedrhs BaselineConflicts = %d, want 1; results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		foundDeeperIneligible := false
		for _, ig := range rep.IneligibleGuards {
			if ig.Site.Line == 50 && ig.Reason == "already reported in baseline" {
				foundDeeperIneligible = true
			}
		}
		if !foundDeeperIneligible {
			t.Errorf("expected items[i].Inner (line 50) already reported in baseline; ineligible=%+v", rep.IneligibleGuards)
		}
	})

	t.Run("Finding 5: loop-exit facts for cond-false edge and break edges", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/loopexit\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package loopexit

type User struct{ X int }
type Conn struct{ X int }

func next() *User          { return &User{X: 1} }
func dial() (*Conn, error) { return &Conn{X: 1}, nil }

func IneligibleForCondFalseNonNil(u *User) int {
	for u == nil {
		u = next()
	}
	if u == nil {
		return 0
	}
	return u.X
}

func IneligibleInfiniteForErrBreakNonNil() int {
	var c *Conn
	var err error
	for {
		c, err = dial()
		if err == nil {
			break
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}

func EligibleBreakExitsWithNil(n int, c *Conn) int {
	for i := 0; i < n; i++ {
		if c == nil {
			break
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}

func EligibleSecondBreakExitsUnchecked(abort bool) int {
	var c *Conn
	var err error
	for {
		c, err = dial()
		if err == nil {
			break
		}
		if abort {
			break
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}

func IneligibleLabeledBreakFromSwitch(kind int) int {
	var c *Conn
outer:
	for {
		switch kind {
		case 1:
			c = &Conn{X: 1}
			break outer
		default:
			break
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}

func EligibleInnerLoopBreakDoesNotLeakToOuter(c *Conn) int {
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			if c != nil {
				break
			}
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(loopexit): %v", err)
		}
		// Eligible:
		// - EligibleBreakExitsWithNil (line 40)
		// - EligibleSecondBreakExitsUnchecked (line 58)
		// - EligibleInnerLoopBreakDoesNotLeakToOuter (line 90)
		// Ineligible:
		// - IneligibleForCondFalseNonNil (line 13: already guarded by dominating nil check)
		// - IneligibleInfiniteForErrBreakNonNil (line 28: pointer from error-checked (T, error) call)
		// - IneligibleLabeledBreakFromSwitch (line 76: non-nil origin)
		// Unsupported:
		// - `if c == nil { break }` inside EligibleBreakExitsWithNil (non-return-exit: 1)
		if len(targets) != 3 {
			t.Fatalf("loopexit targets len=%d, want 3; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		gotLines := []int{targets[0].site.Line, targets[1].site.Line, targets[2].site.Line}
		wantLines := []int{40, 58, 90}
		if !slices.Equal(gotLines, wantLines) {
			t.Errorf("loopexit eligible lines = %v, want %v", gotLines, wantLines)
		}
		if len(ineligible) != 3 {
			t.Fatalf("loopexit ineligible len=%d, want 3; got=%+v", len(ineligible), ineligible)
		}
		ineligByLine := map[int]string{}
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[13] != "already guarded by dominating nil check" {
			t.Errorf("IneligibleForCondFalseNonNil (line 13) reason = %q, want dominating nil check", ineligByLine[13])
		}
		if ineligByLine[28] != "pointer from error-checked (T, error) call" {
			t.Errorf("IneligibleInfiniteForErrBreakNonNil (line 28) reason = %q, want error-checked (T, error) call", ineligByLine[28])
		}
		if !strings.Contains(ineligByLine[76], "non-nil origin") {
			t.Errorf("IneligibleLabeledBreakFromSwitch (line 76) reason = %q, want non-nil origin", ineligByLine[76])
		}
		if unsupported["non-return-exit"] != 1 {
			t.Errorf("loopexit unsupported = %v, want non-return-exit=1", unsupported)
		}
	})

	t.Run("edge cases: nested closure/defer/channel/loop-body bindings, post-guard branch joins, and goto fallback", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/edgecov\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package edgecov

type User struct{ X int }
type Req struct{ User *User }
type Holder struct {
	Ptr **User
	CB  func()
}
type Cfg struct{ U *User }

func (c *Cfg) Reload() { c.U = nil }

func decode(dst **User)      { _ = dst }
func logVal(v int)           { _ = v }
func run(fn func())          { fn() }
func next() *User            { return &User{X: 1} }
func sinkPtr(fn func())      { _ = fn }

func PostGuardClosureDeferAndNonNil(u, v *User, cond bool, ch chan<- **User, fch chan<- func(), h *Holder, users []*User) int {
	if h == nil || u == nil || v == nil {
		return 0
	}
	if u == nil {
		return 0
	}
	return u.X
}

func PostGuardBranchJoinedClosuresAndAddrs(cond bool, u, v *User, ch chan<- **User, h *Holder, items []*User, i int) int {
	if h == nil {
		return 0
	}
	if u == nil {
		return 0
	}
	var f func()
	var q **User
	if cond {
		f = func() {
			defer func() { u = nil }()
		}
		q = &u
	} else {
		f = func() { u = &User{X: 2} }
		q = &v
	}
	f()
	decode(q)
	ch <- &u
	_ = Holder{Ptr: &u}
	h.Ptr = &u
	_ = items[i]
	return u.X
}

func PostGuardClosureNonNilOnlyPreservesGuard(u *User) int {
	if u == nil {
		return 0
	}
	keep := func() { u = &User{X: 3} }
	keep()
	return u.X
}

func PostGuardNestedDeferArgCallInvalidates(u *User) int {
	reset := func() int {
		u = nil
		return 1
	}
	if u == nil {
		return 0
	}
	defer logVal(reset())
	return u.X
}

func PreGuardChannelAndSelectorClosureAndMethodVal(fch chan<- func(), h *Holder, cfg Cfg) int {
	if h == nil {
		return 0
	}
	u := &User{X: 1}
	reset := func() { u = nil }
	fch <- reset
	if u == nil {
		return 0
	}
	v := &User{X: 2}
	h.CB = func() { v = nil }
	h.CB()
	if v == nil {
		return 0
	}
	if cfg.U == nil {
		return 0
	}
	rel := cfg.Reload
	rel()
	if cfg.U == nil {
		return 0
	}
	return u.X + v.X + cfg.U.X
}

func LoopBodyVarDeclClosureAndAddr(n int, ch chan<- **User, h *Holder) int {
	if h == nil {
		return 0
	}
	u := &User{X: 1}
	v := &User{X: 2}
	w := &User{X: 3}
	for i := 0; i < n; i++ {
		var r = func() { u = nil }
		r2 := r
		r2()
		var q = &v
		q2 := q
		decode(q2)
		run(func() { w = nil })
		ch <- &w
		_ = Holder{Ptr: &w}
		h.Ptr = &w
		defer logVal(func() int { return 0 }())
	}
	if u == nil {
		return 0
	}
	if v == nil {
		return 0
	}
	if w == nil {
		return 0
	}
	return u.X + v.X + w.X
}

func PostGuardLoopWithIncDecAndRange(u *User, items []*User, i int, users []*User) int {
	if items[i] == nil {
		return 0
	}
	for k := 0; k < 2; k++ {
		_ = items[i].X
		i++
	}
	if u == nil {
		return 0
	}
	for _, u = range users {
		_ = u.X
	}
	return 0
}

func GotoLoopConservativeFallback(u *User, flag bool) int {
	if flag {
		goto after
	}
	for u == nil {
		u = next()
	}
after:
	_ = flag
	if u == nil {
		return 0
	}
	return u.X
}

func CopyAllReassignedAndAllGuarded(req *Req) int {
	if req == nil {
		return 0
	}
	if req.User == nil {
		return 0
	}
	u := req.User
	u = &User{X: 1}
	req.User = &User{X: 2}
	_ = u.X + req.User.X
	return 0
}

func CopyBothGuarded(req *Req) int {
	if req == nil {
		return 0
	}
	if req.User == nil {
		return 0
	}
	var u = req.User
	if u == nil {
		return 0
	}
	if req.User == nil {
		return 0
	}
	return u.X + req.User.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(edgecov): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// PostGuardBranchJoinedClosuresAndAddrs u (line 33): invalidated=true!
		if !byLine[33].allPostUsesInvalidated() {
			t.Errorf("PostGuardBranchJoinedClosuresAndAddrs (line 33) invalidated=false, want true")
		}
		// PostGuardClosureNonNilOnlyPreservesGuard u (line 57): invalidated=false!
		if byLine[57].allPostUsesInvalidated() {
			t.Errorf("PostGuardClosureNonNilOnlyPreservesGuard (line 57) invalidated=true, want false")
		}
		// PostGuardNestedDeferArgCallInvalidates u (line 70): invalidated=true!
		if !byLine[70].allPostUsesInvalidated() {
			t.Errorf("PostGuardNestedDeferArgCallInvalidates (line 70) invalidated=false, want true")
		}
		// PreGuardChannelAndSelectorClosureAndMethodVal: u (84), v (90), 2nd cfg.U (98) ALL eligible!
		for _, line := range []int{84, 90, 98} {
			if _, ok := byLine[line]; !ok {
				t.Errorf("expected PreGuardChannelAndSelectorClosureAndMethodVal guard at line %d eligible; targets=%+v; ineligible=%+v", line, targets, ineligible)
			}
		}
		// LoopBodyVarDeclClosureAndAddr: u (124), v (127), w (130) ALL eligible!
		for _, line := range []int{124, 127, 130} {
			if _, ok := byLine[line]; !ok {
				t.Errorf("expected LoopBodyVarDeclClosureAndAddr guard at line %d eligible; targets=%+v; ineligible=%+v", line, targets, ineligible)
			}
		}
		// PostGuardLoopWithIncDecAndRange: items[i] (137) and u (144) invalidated=true!
		if !byLine[137].allPostUsesInvalidated() || !byLine[144].allPostUsesInvalidated() {
			t.Errorf("PostGuardLoopWithIncDecAndRange invalidated=[%v,%v], want [true,true]",
				byLine[137].allPostUsesInvalidated(), byLine[144].allPostUsesInvalidated())
		}
		// GotoLoopConservativeFallback (line 162): stays eligible because goto disables loop-exit non-nil fact!
		if _, ok := byLine[162]; !ok {
			t.Errorf("expected GotoLoopConservativeFallback guard at line 162 eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// CopyAllReassignedAndAllGuarded (line 172): Ineligible ("reassigned to address-of expression")!
		// CopyBothGuarded (line 186): Ineligible ("redundant before subsequent nil check")!
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if !strings.Contains(ineligByLine[172], "reassigned to address-of expression") {
			t.Errorf("CopyAllReassignedAndAllGuarded (line 172) reason = %q, want reassigned to address-of expression", ineligByLine[172])
		}
		if ineligByLine[186] != "redundant before subsequent nil check" {
			t.Errorf("CopyBothGuarded (line 186) reason = %q, want redundant before subsequent nil check", ineligByLine[186])
		}
	})
}

// TestIndependentOracleSubPathAliasAndSwitchJoins is an independent hand-written
// oracle test (sharing zero helpers with guard_deletion.go, guard_eligibility.go,
// or guard_paths.go) covering sub-path alias writes, all 4 map-base proofs,
// package-var index rejection, switch/select joins, `p == q` equal-edge transfer,
// and `== true`/`== false` normalization.
func TestIndependentOracleSubPathAliasAndSwitchJoins(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/subpathjoinoracle\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package subpathjoinoracle`,         // 1
		``,                                  // 2
		`import "errors"`,                   // 3
		``,                                  // 4
		`type User struct{ Name string }`,   // 5
		`type Req struct{ User *User }`,     // 6
		`type DB struct{ Host string }`,     // 7
		`type Config struct{ DB *DB }`,      // 8
		`type Conn struct{ X int }`,         // 9
		``,                                  // 10
		`var (`,                             // 11
		`	pkgCur    int`,                    // 12
		`	pkgKey    string`,                 // 13
		`	errCancel = errors.New("cancel")`, // 14
		`	errNil    = errors.New("nil")`,    // 15
		`)`,                                 // 16
		``,                                  // 17
		`const pkgConstKey = "k"`,           // 18
		``,                                  // 19
		`func sink(*User)           {}`,     // 20
		`func nextKey() string      { return "k" }`,              // 21
		`func dial() (*Conn, error) { return &Conn{X: 1}, nil }`, // 22
		``, // 23
		// --- Finding 1: Must-equal sub-path propagation & pointer/map-base writes ---
		`func F1SubPathAliasGuard(req *Req) string {`, // 24
		`	if req == nil {`,      // 25: Eligible & Detected (line 29 col 5: r.User)
		`		return ""`,           // 26
		`	}`,                    // 27
		`	r := req`,             // 28
		`	if r.User == nil {`,   // 29: Eligible & Detected (line 32 col 9: req.User.Name)
		`		return ""`,           // 30
		`	}`,                    // 31
		`	return req.User.Name`, // 32
		`}`,                     // 33
		``,                      // 34
		`func F1SubPathAliasRedundant(req *Req) {`, // 35
		`	if req == nil {`,                         // 36: Eligible & Detected (line 40 col 5: r.User)
		`		return`,                                 // 37
		`	}`,                                       // 38
		`	r := req`,                                // 39
		`	if r.User == nil {`,                      // 40: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                                 // 41
		`	}`,                                       // 42
		`	if req.User == nil {`,                    // 43: Ineligible (already guarded by dominating nil check)
		`		return`,                                 // 44
		`	}`,                                       // 45
		`	_ = req.User.Name`,                       // 46
		`}`,                                        // 47
		``,                                         // 48
		`func F1PtrBaseWriteNonNil(req *Req) {`,    // 49
		`	if req == nil {`,                         // 50: Eligible & Detected (line 54 col 2: r.User = ...)
		`		return`,                                 // 51
		`	}`,                                       // 52
		`	r := req`,                                // 53
		`	r.User = &User{}`,                        // 54
		`	if req.User == nil {`,                    // 55: Ineligible (non-nil origin via pointer alias write)
		`		return`,                                 // 56
		`	}`,                                       // 57
		`	_ = req.User.Name`,                       // 58
		`}`,                                        // 59
		``,                                         // 60
		`func F1StructValueCopyWrite(cfg Config) {`, // 61
		`	c2 := cfg`,          // 62
		`	c2.DB = &DB{}`,      // 63
		`	if cfg.DB == nil {`, // 64: Eligible & Detected (line 67 col 6: cfg.DB.Host)
		`		return`,            // 65
		`	}`,                  // 66
		`	_ = cfg.DB.Host`,    // 67
		`}`,                   // 68
		``,                    // 69
		`func F1StructValueCopyRead(cfg Config) string {`, // 70
		`	c2 := cfg`,          // 71
		`	if c2.DB == nil {`,  // 72: Eligible & Detected (line 75 col 9: cfg.DB.Host)
		`		return ""`,         // 73
		`	}`,                  // 74
		`	return cfg.DB.Host`, // 75
		`}`,                   // 76
		``,                    // 77
		`func F1PtrBaseWriteNilInvalidates(req *Req) {`, // 78
		`	if req == nil {`,      // 79: Eligible & Detected (line 82 col 5: req.User)
		`		return`,              // 80
		`	}`,                    // 81
		`	if req.User == nil {`, // 82: Ineligible (reassigned before dereference via r.User = nil)
		`		return`,              // 83
		`	}`,                    // 84
		`	r := req`,             // 85
		`	r.User = nil`,         // 86
		`	if req.User == nil {`, // 87: Eligible & Detected (line 90 col 6: req.User.Name)
		`		return`,              // 88
		`	}`,                    // 89
		`	_ = req.User.Name`,    // 90
		`}`,                     // 91
		``,                      // 92
		`func F1MapBaseWriteNonNil(m map[string]*User, k string) {`, // 93
		`	if m == nil {`,    // 94: Eligible & Detected (line 98 col 2: m2[k] = ...)
		`		return`,          // 95
		`	}`,                // 96
		`	m2 := m`,          // 97
		`	m2[k] = &User{}`,  // 98
		`	if m[k] == nil {`, // 99: Ineligible (non-nil origin via map alias write)
		`		return`,          // 100
		`	}`,                // 101
		`	_ = m[k].Name`,    // 102
		`}`,                 // 103
		``,                  // 104
		`func F1SubPathAliasPassOnly(req *Req) {`, // 105
		`	if req == nil {`,                        // 106: Eligible & Detected (line 110 col 5: r.User)
		`		return`,                                // 107
		`	}`,                                      // 108
		`	r := req`,                               // 109
		`	if r.User == nil {`,                     // 110: Ineligible (pass-only)
		`		return`,                                // 111
		`	}`,                                      // 112
		`	sink(req.User)`,                         // 113
		`}`,                                       // 114
		``,                                        // 115
		// --- Finding 2: All 4 [R-JOIN] map-base proofs (m[key] != nil & non-zero len(m)) ---
		`func F2MapLenZeroPost(m map[string]int, k string) {`, // 116
		`	if m == nil {`,    // 117: Ineligible (subsequent deref independently nil-guarded)
		`		return`,          // 118
		`	}`,                // 119
		`	if len(m) == 0 {`, // 120
		`		return`,          // 121
		`	}`,                // 122
		`	m[k] = 1`,         // 123
		`}`,                 // 124
		``,                  // 125
		`func F2MapElemNotNilPost(m map[string]*User, k string) {`, // 126
		`	if m == nil {`,    // 127: Ineligible (subsequent deref independently nil-guarded)
		`		return`,          // 128
		`	}`,                // 129
		`	if m[k] != nil {`, // 130
		`		m[k] = &User{}`,  // 131
		`	}`,                // 132
		`}`,                 // 133
		``,                  // 134
		`func F2MapElemNonStableKeyPost(m map[string]*User) {`, // 135
		`	if m == nil {`,            // 136: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                  // 137
		`	}`,                        // 138
		`	if m[nextKey()] != nil {`, // 139
		`		m["a"] = &User{}`,        // 140
		`	}`,                        // 141
		`}`,                         // 142
		``,                          // 143
		`func F2BoolStoredLenAndElem(m map[string]*User) {`, // 144
		`	hasEntries := len(m) > 0`,                         // 145
		`	if !hasEntries {`,                                 // 146
		`		return`,                                          // 147
		`	}`,                                                // 148
		`	if m == nil {`,                                    // 149: Ineligible (already guarded by dominating nil check)
		`		return`,                                          // 150
		`	}`,                                                // 151
		`	m["a"] = &User{}`,                                 // 152
		`}`,                                                 // 153
		``,                                                  // 154
		`func F2ShadowedLenNeg(m map[string]int, k string) {`, // 155
		`	len := func(map[string]int) int { return 1 }`,       // 156
		`	if len(m) > 0 {`, // 157
		`		if m == nil {`,  // 158: Eligible & Detected (line 161 col 3: m[k] = 1)
		`			return`,        // 159
		`		}`,              // 160
		`		m[k] = 1`,       // 161
		`	}`,               // 162
		`}`,                // 163
		``,                 // 164
		// --- Finding 3: Reject package-scope index vars ---
		`func F3PkgScopeIndex(items []*User, m map[string]*User) {`, // 165
		`	if items[pkgCur] == nil {`,                                // 166: Unsupported[non-stable-path]
		`		return`,                                                  // 167
		`	}`,                                                        // 168
		`	_ = items[pkgCur].Name`,                                   // 169
		`	if m == nil {`,                                            // 170: Ineligible (only used in non-panicking operation)
		`		return`,                                                  // 171
		`	}`,                                                        // 172
		`	if m[pkgKey] == nil {`,                                    // 173: Unsupported[non-stable-path]
		`		return`,                                                  // 174
		`	}`,                                                        // 175
		`	_ = m[pkgKey].Name`,                                       // 176
		`	if m[pkgConstKey] == nil {`,                               // 177: Eligible & Detected (line 180 col 6: m[pkgConstKey].Name)
		`		return`,                                                  // 178
		`	}`,                                                        // 179
		`	_ = m[pkgConstKey].Name`,                                  // 180
		`}`,                                                         // 181
		``,                                                          // 182
		// --- Finding 4: Forward select/switch/type switch exit & break-edge joins ---
		`func F4SelectErrLink(ctxDone <-chan struct{}) error {`, // 183
		`	var c *Conn`,       // 184
		`	var err error`,     // 185
		`	select {`,          // 186
		`	case <-ctxDone:`,   // 187
		`		return errCancel`, // 188
		`	default:`,          // 189
		`		c, err = dial()`,  // 190
		`	}`,                 // 191
		`	if err != nil {`,   // 192
		`		return err`,       // 193
		`	}`,                 // 194
		`	if c == nil {`,     // 195: Ineligible (pointer from error-checked (T, error) call)
		`		return errNil`,    // 196
		`	}`,                 // 197
		`	_ = c.X`,           // 198
		`	return nil`,        // 199
		`}`,                  // 200
		``,                   // 201
		`func F4SwitchBreakErrLink(n int, flag bool) error {`, // 202
		`	var c *Conn`,      // 203
		`	var err error`,    // 204
		`	switch n {`,       // 205
		`	case 1:`,          // 206
		`		c, err = dial()`, // 207
		`		if flag {`,       // 208
		`			break`,          // 209
		`		}`,               // 210
		`	default:`,         // 211
		`		c, err = dial()`, // 212
		`		break`,           // 213
		`	}`,                // 214
		`	if err != nil {`,  // 215
		`		return err`,      // 216
		`	}`,                // 217
		`	if c == nil {`,    // 218: Ineligible (pointer from error-checked (T, error) call)
		`		return errNil`,   // 219
		`	}`,                // 220
		`	_ = c.X`,          // 221
		`	return nil`,       // 222
		`}`,                 // 223
		``,                  // 224
		`func F4TypeSwitchBreakErrLink(v any, flag bool) error {`, // 225
		`	var c *Conn`,       // 226
		`	var err error`,     // 227
		`	switch v.(type) {`, // 228
		`	case int:`,         // 229
		`		c, err = dial()`,  // 230
		`		if flag {`,        // 231
		`			break`,           // 232
		`		}`,                // 233
		`	default:`,          // 234
		`		c, err = dial()`,  // 235
		`		break`,            // 236
		`	}`,                 // 237
		`	if err != nil {`,   // 238
		`		return err`,       // 239
		`	}`,                 // 240
		`	if c == nil {`,     // 241: Ineligible (pointer from error-checked (T, error) call)
		`		return errNil`,    // 242
		`	}`,                 // 243
		`	_ = c.X`,           // 244
		`	return nil`,        // 245
		`}`,                  // 246
		``,                   // 247
		// --- Finding 5 (PR #7 Sync): p == q equal-edge & == true/== false ---
		`func F5CommaOkEqFalse(m map[string]int, k string) {`, // 248
		`	_, ok := m[k]`,                        // 249
		`	if ok == false {`,                     // 250
		`		return`,                              // 251
		`	}`,                                    // 252
		`	if m == nil {`,                        // 253: Ineligible (already guarded by dominating nil check)
		`		return`,                              // 254
		`	}`,                                    // 255
		`	m[k] = 1`,                             // 256
		`}`,                                     // 257
		``,                                      // 258
		`func F5PtrEqForward(p, q *User) {`,     // 259
		`	if q == nil || p != q {`,              // 260
		`		return`,                              // 261
		`	}`,                                    // 262
		`	if p == nil {`,                        // 263: Ineligible (already guarded by dominating nil check)
		`		return`,                              // 264
		`	}`,                                    // 265
		`	_ = p.Name`,                           // 266
		`}`,                                     // 267
		``,                                      // 268
		`func F5PtrEqPost(p, q *User) {`,        // 269
		`	if p == nil {`,                        // 270: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                              // 271
		`	}`,                                    // 272
		`	if q == nil || p != q {`,              // 273
		`		return`,                              // 274
		`	}`,                                    // 275
		`	_ = p.Name`,                           // 276
		`}`,                                     // 277
		``,                                      // 278
		`func F5PtrEqUnprovenNeg(p, q *User) {`, // 279
		`	if p == nil {`,                        // 280: Eligible & Detected (line 284 col 7: p.Name)
		`		return`,                              // 281
		`	}`,                                    // 282
		`	if p == q {`,                          // 283
		`		_ = p.Name`,                          // 284
		`	}`,                                    // 285
		`}`,                                     // 286
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "subpathjoinoracle.go"), src)

	type oracleRule struct {
		guardLine int
		diagLine  int
		diagCol   int
		category  string
		message   string
	}
	rules := []oracleRule{
		{guardLine: 25, diagLine: 29, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
		{guardLine: 29, diagLine: 32, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "req.User"`},
		{guardLine: 36, diagLine: 40, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
		{guardLine: 50, diagLine: 54, diagCol: 2, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
		{guardLine: 64, diagLine: 67, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.DB"`},
		{guardLine: 72, diagLine: 75, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.DB"`},
		{guardLine: 79, diagLine: 82, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
		{guardLine: 87, diagLine: 90, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "req.User"`},
		{guardLine: 94, diagLine: 98, diagCol: 2, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m2"`},
		{guardLine: 106, diagLine: 110, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
		{guardLine: 158, diagLine: 161, diagCol: 3, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m"`},
		{guardLine: 177, diagLine: 180, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "m[pkgConstKey]"`},
		{guardLine: 280, diagLine: 284, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "subpath_join_handwritten_oracle",
			Doc:  "independent hand-written oracle for sub-path alias writes, map proofs, and switch/select joins",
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
		t.Fatalf("runGuardDeletionPackages(subpathjoinoracle): %v", err)
	}

	wantEligibleLines := []int{25, 29, 36, 50, 64, 72, 79, 87, 94, 106, 158, 177, 280}
	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("subpathjoinoracle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
		rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("subpathjoinoracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		40:  "subsequent dereference independently nil-guarded",
		43:  "already guarded by dominating nil check",
		55:  "non-nil origin: address-of expression (&...)",
		82:  "redundant before subsequent nil check",
		99:  "non-nil origin: address-of expression (&...)",
		117: "redundant before subsequent nil check",
		127: "subsequent dereference independently nil-guarded",
		136: "subsequent dereference independently nil-guarded",
		149: "already guarded by dominating nil check",
		170: "only used in non-panicking operation",
		195: "pointer from error-checked (T, error) call",
		218: "pointer from error-checked (T, error) call",
		241: "pointer from error-checked (T, error) call",
		110: "pass-only",
		253: "already guarded by dominating nil check",
		263: "already guarded by dominating nil check",
		270: "redundant before subsequent nil check",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("subpathjoinoracle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("subpathjoinoracle Ineligible line %d reason = %q, want %q", line, got, wantReason)
		}
	}

	wantUnsupported := map[string]int{
		"non-stable-path":    2, // lines 166, 173
		"compound-condition": 2, // lines 260, 273
	}
	if rep.Unsupported != 4 {
		t.Fatalf("subpathjoinoracle Unsupported = %d, want 4; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
	}
	for reason, wantCount := range wantUnsupported {
		if got := rep.UnsupportedByReason[reason]; got != wantCount {
			t.Errorf("subpathjoinoracle UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
		}
	}
}

func TestSubPathAliasAndSwitchJoinEdgeCases(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/subpathjoinedges\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package subpathjoinedges`,          // 1
		``,                                  // 2
		`import "errors"`,                   // 3
		``,                                  // 4
		`type Profile struct{ Bio string }`, // 5
		`type User struct{ Name string; Profile *Profile }`,          // 6
		`type Req struct{ User *User }`,                              // 7
		`type Config struct{ User *User; Inner struct{ DB *User } }`, // 8
		`type Conn struct{ X int }`,                                  // 9
		``,                                                           // 10
		`var (`,                                                      // 11
		`	sentinel  User`,                                            // 12
		`	errCancel = errors.New("cancel")`,                          // 13
		`	errNil    = errors.New("nil")`,                             // 14
		`)`,                                                          // 15
		``,                                                           // 16
		`func nextKey() string      { return "k" }`,              // 17
		`func dial() (*Conn, error) { return &Conn{X: 1}, nil }`, // 18
		`func mutate(u **User)      { *u = nil }`,                // 19
		`func loadUser() *User      { return nil }`,              // 20
		``, // 21
		// Star-alias write preserving struct literal field & zero invalidation
		`func StarAliasWriteLit() {`,     // 22
		`	req := &Req{User: loadUser()}`, // 23
		`	r := req`,                      // 24
		`	*r = Req{User: &User{}}`,       // 25
		`	if req.User == nil {`,          // 26: Ineligible (non-nil origin)
		`		return`,                       // 27
		`	}`,                             // 28
		`	_ = req.User.Name`,             // 29
		`}`,                              // 30
		``,                               // 31
		`func StarAliasWriteZero() {`,    // 32
		`	req := &Req{User: loadUser()}`, // 33
		`	if req.User == nil {`,          // 34: Ineligible (reassigned before dereference)
		`		return`,                       // 35
		`	}`,                             // 36
		`	r := req`,                      // 37
		`	*r = Req{}`,                    // 38
		`	if req.User == nil {`,          // 39: Eligible
		`		return`,                       // 40
		`	}`,                             // 41
		`	_ = req.User.Name`,             // 42
		`}`,                              // 43
		``,                               // 44
		// Map delete & clear through alias
		`func MapAliasDeleteAndClear(k string) {`, // 45
		`	m := make(map[string]*User)`,            // 46
		`	if m[k] == nil {`,                       // 47: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                                // 48
		`	}`,                                      // 49
		`	m2 := m`,                                // 50
		`	delete(m2, k)`,                          // 51
		`	if m[k] == nil {`,                       // 52: Eligible
		`		return`,                                // 53
		`	}`,                                      // 54
		`	_ = m[k].Name`,                          // 55
		`	clear(m2)`,                              // 56
		`	if m[k] == nil {`,                       // 57: Eligible
		`		return`,                                // 58
		`	}`,                                      // 59
		`	_ = m[k].Name`,                          // 60
		`}`,                                       // 61
		``,                                        // 61
		// Address-of sub-path alias write invalidation & pre-deref sub-path alias
		`func AddrOfAliasFieldInvalidates() {`, // 62
		`	req := &Req{User: loadUser()}`,       // 63
		`	if req.User == nil {`,                // 64: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                             // 65
		`	}`,                                   // 66
		`	r := req`,                            // 67
		`	mutate(&r.User)`,                     // 68
		`	if req.User == nil {`,                // 69: Eligible
		`		return`,                             // 70
		`	}`,                                   // 71
		`	_ = req.User.Name`,                   // 72
		`}`,                                    // 73
		``,                                     // 74
		`func PreDerefSubPathAlias() {`,        // 75
		`	req := &Req{User: loadUser()}`,       // 76
		`	r := req`,                            // 77
		`	_ = r.User.Name`,                     // 78
		`	if req.User == nil {`,                // 79: Ineligible (already dereferenced before guard)
		`		return`,                             // 80
		`	}`,                                   // 81
		`	_ = req.User.Name`,                   // 82
		`}`,                                    // 83
		``,                                     // 84
		// Struct value copy with pointer field: writing c2.User.Profile DOES propagate!
		`func StructValCopyPtrFieldWrite(cfg Config) {`, // 85
		`	if cfg.User == nil {`,                         // 86: Eligible
		`		return`,                                      // 87
		`	}`,                                            // 88
		`	c2 := cfg`,                                    // 89
		`	c2.User.Profile = &Profile{}`,                 // 90
		`	if cfg.User.Profile == nil {`,                 // 91: Ineligible (non-nil origin)
		`		return`,                                      // 92
		`	}`,                                            // 93
		`	_ = cfg.User.Profile.Bio`,                     // 94
		`}`,                                             // 95
		``,                                              // 96
		// All len(m) relational ops & operand orders + negative controls
		`func MapLenAllForms(m1, m2, m3, m4, m5, m6, m7, m8, m9 map[string]int, k string) {`, // 97
		`	if len(m1) != 0 {`, // 98
		`		if m1 == nil {`,   // 99: Ineligible
		`			return`,          // 100
		`		}`,                // 101
		`		m1[k] = 1`,        // 102
		`	}`,                 // 103
		`	if 0 < len(m2) {`,  // 104
		`		if m2 == nil {`,   // 105: Ineligible
		`			return`,          // 106
		`		}`,                // 107
		`		m2[k] = 1`,        // 108
		`	}`,                 // 109
		`	if 1 <= len(m3) {`, // 110
		`		if m3 == nil {`,   // 111: Ineligible
		`			return`,          // 112
		`		}`,                // 113
		`		m3[k] = 1`,        // 114
		`	}`,                 // 115
		`	if len(m4) <= 0 {`, // 116
		`		return`,           // 117
		`	}`,                 // 118
		`	if m4 == nil {`,    // 119: Ineligible
		`		return`,           // 120
		`	}`,                 // 121
		`	m4[k] = 1`,         // 122
		`	if 1 > len(m5) {`,  // 123
		`		return`,           // 124
		`	}`,                 // 125
		`	if m5 == nil {`,    // 126: Ineligible
		`		return`,           // 127
		`	}`,                 // 128
		`	m5[k] = 1`,         // 129
		`	if len(m6) == 2 {`, // 130
		`		if m6 == nil {`,   // 131: Ineligible
		`			return`,          // 132
		`		}`,                // 133
		`		m6[k] = 1`,        // 134
		`	}`,                 // 135
		`	if len(m7) != 2 {`, // 136
		`		return`,           // 137
		`	}`,                 // 138
		`	if m7 == nil {`,    // 139: Ineligible
		`		return`,           // 140
		`	}`,                 // 141
		`	m7[k] = 1`,         // 142
		`	if len(m8) >= 0 {`, // 143: negative control (zero length allowed)
		`		if m8 == nil {`,   // 144: Eligible
		`			return`,          // 145
		`		}`,                // 146
		`		m8[k] = 1`,        // 147
		`	}`,                 // 148
		`	if 0 != len(m9) {`, // 149
		`		if m9 == nil {`,   // 150: Ineligible
		`			return`,          // 151
		`		}`,                // 152
		`		m9[k] = 1`,        // 153
		`	}`,                 // 154
		`}`,                  // 155
		``,                   // 156
		// Nested map m[k1][k2] != nil & bool-stored m[fn()] != nil & typed nil
		`func MapElemNestedAndBoolStored(mm map[string]map[string]*User, m map[string]*User) {`, // 157
		`	if mm[nextKey()][nextKey()] != (*User)(nil) {`,                                        // 158
		`		if mm == nil {`,              // 159: Ineligible
		`			return`,                     // 160
		`		}`,                           // 161
		`		mm["a"] = nil`,               // 162
		`	}`,                            // 163
		`	found := m[nextKey()] != nil`, // 164
		`	if found == false {`,          // 165
		`		return`,                      // 166
		`	}`,                            // 167
		`	if m == nil {`,                // 168: Ineligible
		`		return`,                      // 169
		`	}`,                            // 170
		`	m["a"] = &User{}`,             // 171
		`}`,                             // 172
		``,                              // 173
		// Select with break, switch with fallthrough, switch without default, nested loop break
		`func SelectAndSwitchEdgeCases(ctxDone <-chan struct{}, n int, flag bool, cIn *Conn) error {`, // 174
		`	var c1 *Conn`,              // 175
		`	var err1 error`,            // 176
		`	select {`,                  // 177
		`	case <-ctxDone:`,           // 178
		`		return errCancel`,         // 179
		`	default:`,                  // 180
		`		c1, err1 = dial()`,        // 181
		`		if flag {`,                // 182
		`			break`,                   // 183
		`		}`,                        // 184
		`	}`,                         // 185
		`	if err1 != nil {`,          // 186
		`		return err1`,              // 187
		`	}`,                         // 188
		`	if c1 == nil {`,            // 189: Ineligible (err-checked)
		`		return errNil`,            // 190
		`	}`,                         // 191
		`	_ = c1.X`,                  // 192
		`	var c2 *Conn`,              // 194
		`	switch {`,                  // 195
		`	case c2 == nil:`,           // 196
		`		c2 = &Conn{X: 1}`,         // 197
		`		fallthrough`,              // 198
		`	default:`,                  // 199
		`		for i := 0; i < 2; i++ {`, // 200
		`			if flag {`,               // 201
		`				break`,                  // 202 (breaks loop, not switch!)
		`			}`,                       // 203
		`		}`,                        // 204
		`		if c2 == nil {`,           // 205: Ineligible (already guarded by dominating nil check)
		`			return errNil`,           // 206
		`		}`,                        // 207
		`		_ = c2.X`,                 // 208
		`	}`,                         // 209
		`	if c2 == nil {`,            // 210: Ineligible (already guarded by dominating nil check)
		`		return errNil`,            // 211
		`	}`,                         // 212
		`	_ = c2.X`,                  // 213
		`	var err3 error`,            // 214
		`	switch n {`,                // 215
		`	case 1:`,                   // 216
		`		cIn, err3 = dial()`,       // 217
		`		break`,                    // 218
		`	}`,                         // 219 (no default -> cIn still unlinked!)
		`	if err3 != nil {`,          // 220
		`		return err3`,              // 221
		`	}`,                         // 222
		`	if cIn == nil {`,           // 223: Eligible
		`		return errNil`,            // 224
		`	}`,                         // 225
		`	_ = cIn.X`,                 // 226
		`	return nil`,                // 227
		`}`,                          // 228
		``,                           // 229
		// p == q prior fact, p == &sentinel, and true != ok post-guard
		`func PtrEqAndBoolConstExtras(p, q, r *User, m map[string]int, k string) {`, // 230
		`	if q == nil {`,       // 231
		`		return`,             // 232
		`	}`,                   // 233
		`	if p != q {`,         // 234
		`		return`,             // 235
		`	}`,                   // 236
		`	if p == nil {`,       // 237: Ineligible (already guarded by dominating nil check)
		`		return`,             // 238
		`	}`,                   // 239
		`	_ = p.Name`,          // 240
		`	if r == &sentinel {`, // 241
		`		if r == nil {`,      // 242: Ineligible (already guarded by dominating nil check)
		`			return`,            // 243
		`		}`,                  // 244
		`		_ = r.Name`,         // 245
		`	}`,                   // 246
		`	if m == nil {`,       // 247: Ineligible (subsequent deref independently nil-guarded)
		`		return`,             // 248
		`	}`,                   // 249
		`	_, ok := m[k]`,       // 250
		`	if true != ok {`,     // 251
		`		return`,             // 252
		`	}`,                   // 253
		`	m[k] = 1`,            // 254
		`}`,                    // 255
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "edges.go"), src)

	targets, inelig, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets: %v", err)
	}
	var gotEligible []int
	gotIneligible := make(map[int]string)
	for _, tg := range targets {
		gotEligible = append(gotEligible, tg.site.Line)
	}
	for _, ig := range inelig {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	slices.Sort(gotEligible)
	wantEligible := []int{39, 52, 57, 70, 87, 145, 223}
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("edges eligible lines = %v, want %v; ineligible=%+v", gotEligible, wantEligible, gotIneligible)
	}
	wantIneligibleReasons := map[int]string{
		26:  "non-nil origin: address-of expression (&...)",
		34:  "reassigned before dereference",
		47:  "subsequent dereference independently nil-guarded",
		65:  "subsequent dereference independently nil-guarded",
		80:  "already dereferenced before guard",
		92:  "non-nil origin: address-of expression (&...)",
		100: "already guarded by dominating nil check",
		106: "already guarded by dominating nil check",
		112: "already guarded by dominating nil check",
		120: "already guarded by dominating nil check",
		127: "already guarded by dominating nil check",
		132: "already guarded by dominating nil check",
		140: "already guarded by dominating nil check",
		151: "already guarded by dominating nil check",
		160: "already guarded by dominating nil check",
		169: "already guarded by dominating nil check",
		190: "pointer from error-checked (T, error) call",
		205: "non-nil origin: address-of expression (&...)",
		210: "non-nil origin: address-of expression (&...)",
		237: "already guarded by dominating nil check",
		242: "already guarded by dominating nil check",
		247: "subsequent dereference independently nil-guarded",
	}
	for line, want := range wantIneligibleReasons {
		if got := gotIneligible[line]; got != want {
			t.Errorf("edges Ineligible line %d = %q, want %q", line, got, want)
		}
	}

	// Direct unit tests for round-2 algebra helpers.
	pkg := types.NewPackage("example.com/r2helper", "r2helper")
	intT := types.Typ[types.Int]
	ptrIntT := types.NewPointer(intT)
	innerStruct := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, pkg, "P", ptrIntT, false),
	}, nil)
	outerStruct := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, pkg, "Inner", innerStruct, false),
		types.NewField(token.NoPos, pkg, "Ptr", types.NewPointer(innerStruct), false),
	}, nil)
	ptrOuterT := types.NewPointer(outerStruct)

	vR := types.NewVar(token.NoPos, pkg, "r", ptrOuterT)
	vReq := types.NewVar(token.NoPos, pkg, "req", ptrOuterT)
	vC1 := types.NewVar(token.NoPos, pkg, "c1", outerStruct)
	vC2 := types.NewVar(token.NoPos, pkg, "c2", outerStruct)
	fldInner := outerStruct.Field(0)
	fldPtr := outerStruct.Field(1)
	fldP := innerStruct.Field(0)

	pt := newPathTable()
	idR := pt.bareVar(vR)
	idReq := pt.bareVar(vReq)
	idC1 := pt.bareVar(vC1)
	idC2 := pt.bareVar(vC2)

	gpRInnerP := bareVarPath(vR).appendField(fldInner).appendField(fldP)
	gpC1InnerP := bareVarPath(vC1).appendField(fldInner).appendField(fldP)
	gpC1Ptr := bareVarPath(vC1).appendField(fldPtr)
	gpC1PtrP := bareVarPath(vC1).appendField(fldPtr).appendField(fldP)
	if !suffixCrossesPtrOrMap(gpRInnerP, 0) {
		t.Fatal("r.Inner.P crosses pointer root r")
	}
	if suffixCrossesPtrOrMap(gpC1InnerP, 0) {
		t.Fatal("c1.Inner.P does NOT cross pointer/map before final field P")
	}
	if !suffixCrossesPtrOrMap(gpC1PtrP, 0) {
		t.Fatal("c1.Ptr.P crosses pointer field Ptr")
	}

	var eq eqPartition
	linkEqPartitionGroup(&eq, []pathID{idR, idReq})
	linkEqPartitionGroup(&eq, []pathID{idC1, idC2})

	if targets := expandStorageWriteTargets(pt, eq, gpRInnerP); len(targets) != 2 {
		t.Fatalf("expandStorageWriteTargets(r.Inner.P) len = %d, want 2", len(targets))
	}
	if targets := expandStorageWriteTargets(pt, eq, gpC1InnerP); len(targets) != 1 {
		t.Fatalf("expandStorageWriteTargets(c1.Inner.P) len = %d, want 1 (value-struct copy excluded)", len(targets))
	}
	if targets := expandStorageWriteTargets(pt, eq, gpC1PtrP); len(targets) != 2 {
		t.Fatalf("expandStorageWriteTargets(c1.Ptr.P) len = %d, want 2 (crosses Ptr)", len(targets))
	}
	if expanded := expandEqPathsWithPrefixes(pt, eq, pt.intern(gpC1InnerP)); len(expanded) != 2 {
		t.Fatalf("expandEqPathsWithPrefixes(c1.Inner.P) len = %d, want 2 (unmodified struct read alias)", len(expanded))
	}
	recordValueStructDivergenceInPartition(pt, &eq, gpC1InnerP)
	if expanded := expandEqPathsWithPrefixes(pt, eq, pt.intern(gpC1InnerP)); len(expanded) != 1 {
		t.Fatalf("expandEqPathsWithPrefixes(c1.Inner.P) after divergence = %v, want only c1.Inner.P", expanded)
	}
	if expanded := expandEqPathsWithPrefixes(pt, eq, idC1); len(expanded) != 1 {
		t.Fatalf("expandEqPathsWithPrefixes(c1) after divergence = %v, want only c1 (whole struct diverged)", expanded)
	}
	if expanded := expandEqPathsWithPrefixes(pt, eq, pt.intern(gpC1Ptr)); len(expanded) != 2 {
		t.Fatalf("expandEqPathsWithPrefixes(c1.Ptr) after c1.Inner.P divergence = %v, want 2 (sibling preserved)", expanded)
	}
	if targets := expandStorageWriteTargets(pt, eq, gpC1PtrP); len(targets) != 2 {
		t.Fatalf("expandStorageWriteTargets(c1.Ptr.P) after c1.Inner.P divergence len = %d, want 2 (sibling Ptr preserved)", len(targets))
	}
	recordValueStructDivergenceInPartition(pt, &eq, gpC1Ptr)
	if targets := expandStorageWriteTargets(pt, eq, gpC1PtrP); len(targets) != 1 {
		t.Fatalf("expandStorageWriteTargets(c1.Ptr.P) after c1.Ptr divergence len = %d, want 1", len(targets))
	}

	facts := make(map[pathID]ptrFacts)
	linkEqGroup(facts, []pathID{idC1, idC2})
	recordValueStructDivergenceInFacts(pt, facts, gpC1InnerP)
	if expanded := expandFactsEqPathsWithPrefixes(pt, facts, pt.intern(gpC1InnerP)); len(expanded) != 1 {
		t.Fatalf("expandFactsEqPathsWithPrefixes(c1.Inner.P) after divergence = %v, want 1", expanded)
	}
	if expanded := expandFactsEqPathsWithPrefixes(pt, facts, idC1); len(expanded) != 1 {
		t.Fatalf("expandFactsEqPathsWithPrefixes(c1) after divergence = %v, want 1", expanded)
	}
	if expanded := expandFactsEqPathsWithPrefixes(pt, facts, pt.intern(gpC1Ptr)); len(expanded) != 2 {
		t.Fatalf("expandFactsEqPathsWithPrefixes(c1.Ptr) after c1.Inner.P divergence = %v, want 2 (sibling preserved)", expanded)
	}

	// pathInvalidatedByIndexedContainerAliases & expandContainerAliases.
	mapT := types.NewMap(types.Typ[types.String], ptrIntT)
	vM1 := types.NewVar(token.NoPos, pkg, "m1", mapT)
	vM2 := types.NewVar(token.NoPos, pkg, "m2", mapT)
	gpM1 := bareVarPath(vM1)
	gpM2 := bareVarPath(vM2)
	gpM1A := guardPath{
		root:     vM1,
		segs:     []pathSeg{{kind: segIndexConst, indexKey: `"a"`, isMapIndex: true}},
		segNames: []string{`["a"]`},
		segTypes: []types.Type{ptrIntT},
		typ:      ptrIntT,
		depth:    1,
		display:  `m1["a"]`,
	}
	var mapEq eqPartition
	linkEqPartitionGroup(&mapEq, []pathID{pt.bareVar(vM1), pt.bareVar(vM2)})
	containers := expandContainerAliases(pt, mapEq, gpM2)
	if len(containers) != 2 {
		t.Fatalf("expandContainerAliases(m2) len = %d, want 2", len(containers))
	}
	if pathInvalidatedByIndexedContainerAliases(gpM1, containers, `"a"`, true) {
		t.Fatal("map header m1 should not be invalidated by element write")
	}
	if pathInvalidatedByIndexedContainerAliases(gpM1A, containers, `"b"`, true) {
		t.Fatal("distinct const key \"b\" should not invalidate m1[\"a\"]")
	}
	if !pathInvalidatedByIndexedContainerAliases(gpM1A, containers, `"a"`, true) {
		t.Fatal("matching const key \"a\" should invalidate m1[\"a\"] via alias m2")
	}
	if !pathInvalidatedByIndexedContainerAliases(gpM1A, containers, "", false) {
		t.Fatal("dynamic key should invalidate m1[\"a\"] via alias m2")
	}

	// propagateEqualPairsIntoMap & propagateEqualPairsInBranchFacts (both directions).
	vA := types.NewVar(token.NoPos, pkg, "a", ptrIntT)
	vB := types.NewVar(token.NoPos, pkg, "b", ptrIntT)
	vC := types.NewVar(token.NoPos, pkg, "c", ptrIntT)
	gpA, gpB, gpC := bareVarPath(vA), bareVarPath(vB), bareVarPath(vC)
	nnMap := map[pathID]bool{pt.bareVar(vA): true}
	added := propagateEqualPairsIntoMap(pt, [][2]guardPath{{gpA, gpB}, {gpC, gpB}}, nnMap, nil, eqPartition{})
	if len(added) != 2 || !nnMap[pt.bareVar(vB)] || !nnMap[pt.bareVar(vC)] {
		t.Fatalf("propagateEqualPairsIntoMap = %v, map=%v", added, nnMap)
	}
	bf := boolBranchFacts{nonNil: []pathID{pt.bareVar(vA)}}
	propagateEqualPairsInBranchFacts(pt, [][2]guardPath{{gpA, gpB}, {gpC, gpB}}, &bf, nil, nil)
	if !slices.Contains(bf.nonNil, pt.bareVar(vB)) || !slices.Contains(bf.nonNil, pt.bareVar(vC)) {
		t.Fatalf("propagateEqualPairsInBranchFacts = %v", bf.nonNil)
	}

	// sortIneligibleGuards deterministic ordering across file, line, pointer, reason.
	igs := []IneligibleGuard{
		{Site: GuardSite{File: "b.go", Line: 10, Pointer: "p"}, Reason: "r2"},
		{Site: GuardSite{File: "a.go", Line: 20, Pointer: "q"}, Reason: "r1"},
		{Site: GuardSite{File: "a.go", Line: 10, Pointer: "q"}, Reason: "r2"},
		{Site: GuardSite{File: "a.go", Line: 10, Pointer: "p"}, Reason: "r2"},
		{Site: GuardSite{File: "a.go", Line: 10, Pointer: "p"}, Reason: "r1"},
	}
	sortIneligibleGuards(igs)
	if igs[0].Site.File != "a.go" || igs[0].Site.Line != 10 || igs[0].Site.Pointer != "p" || igs[0].Reason != "r1" ||
		igs[4].Site.File != "b.go" {
		t.Fatalf("sortIneligibleGuards unexpected order: %+v", igs)
	}
}

func TestDeepFlowAndLoopBackEdgeCoverage(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/deepflowloop\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package deepflowloop`,
		``,
		`import "errors"`,
		``,
		`type Profile struct{ Bio string }`,
		`type User struct{ Name string; Profile *Profile }`,
		`type Inner struct{ DB *User }`,
		`type Req struct{ User *User; Inner Inner }`,
		`type Box struct{ V any }`,
		`type Conn struct{ X int }`,
		``,
		`var (`,
		`	sentinel  User`,
		`	errCancel = errors.New("cancel")`,
		`	errNil    = errors.New("nil")`,
		`)`,
		``,
		`func nextKey() string      { return "k" }`,
		`func loadUser() *User      { return nil }`,
		`func dial() (*Conn, error) { return &Conn{X: 1}, nil }`,
		``,
		// 1. Bool-stored p == q, p == &sentinel, len(m) == 0, m[k] == nil, bool-const eq
		`func BoolStoredPtrEqAndMap(p, q, r *User, m1, m2 map[string]*User, k string) {`,
		`	ok1 := q != nil && p == q`,
		`	if !ok1 {`,
		`		return`,
		`	}`,
		`	if p == nil { // M:bool-p-inelig`,
		`		return`,
		`	}`,
		`	_ = p.Name`,
		`	ok2 := p == r`,
		`	if ok2 == false {`,
		`		return`,
		`	}`,
		`	if r == nil { // M:bool-r-inelig`,
		`		return`,
		`	}`,
		`	_ = r.Name`,
		`	empty := len(m1) == 0`,
		`	if empty == true {`,
		`		return`,
		`	}`,
		`	if m1 == nil { // M:bool-m1-inelig`,
		`		return`,
		`	}`,
		`	m1[k] = &User{}`,
		`	missing := m2[nextKey()] == nil`,
		`	if missing {`,
		`		return`,
		`	}`,
		`	if m2 == nil { // M:bool-m2-inelig`,
		`		return`,
		`	}`,
		`	m2[k] = &User{}`,
		`}`,
		``,
		// 2. Transitive & reverse-order p == q equal-edge fixpoint + post-guard
		`func TransitivePtrEqFixpoint(p, q, r *User) {`,
		`	if p == q && q == r && r != nil {`,
		`		if p == nil { // M:trans-p-inelig`,
		`			return`,
		`		}`,
		`		_ = p.Name`,
		`	}`,
		`	if p == nil { // M:trans-post-inelig`,
		`		return`,
		`	}`,
		`	if p != q || q != r || r == nil {`,
		`		return`,
		`	}`,
		`	_ = p.Name`,
		`}`,
		``,
		// 3. Positional & nested composite literals via *r in post-guard & loop back-edge
		`func StarCompositeLitPositionalAndNested(n int) {`,
		`	req := &Req{User: loadUser(), Inner: Inner{DB: loadUser()}}`,
		`	if req.User == nil { // M:star-pos-inelig`,
		`		return`,
		`	}`,
		`	r := req`,
		`	*r = Req{&User{}, Inner{&User{}}}`,
		`	_ = req.User.Name`,
		`	req2 := &Req{User: loadUser(), Inner: Inner{DB: loadUser()}}`,
		`	if req2.Inner.DB == nil { // M:star-nested-inelig`,
		`		return`,
		`	}`,
		`	r2 := req2`,
		`	*r2 = Req{User: &User{}, Inner: Inner{DB: &User{}}}`,
		`	_ = req2.Inner.DB.Name`,
		`	req3 := &Req{User: loadUser()}`,
		`	for i := 0; i < n; i++ {`,
		`		if req3.User == nil { // M:star-loop-zero-elig`,
		`			return`,
		`		}`,
		`		_ = req3.User.Name`,
		`		r3 := req3`,
		`		*r3 = Req{}`,
		`	}`,
		`	req4 := &Req{User: loadUser()}`,
		`	for i := 0; i < n; i++ {`,
		`		if req4.User == nil { // M:star-loop-nonnil-elig`,
		`			return`,
		`		}`,
		`		_ = req4.User.Name`,
		`		r4 := req4`,
		`		r4.User = &User{}`,
		`	}`,
		`}`,
		``,
		// 4. Map alias element writes: distinct const key, dynamic key, non-nil element, deeper sub-path
		`func MapAliasElementWrites(k, k2 string) {`,
		`	m := make(map[string]*User)`,
		`	if m["a"] == nil { // M:map-const-elig`,
		`		return`,
		`	}`,
		`	m2 := m`,
		`	m2["b"] = nil`,
		`	_ = m["a"].Name`,
		`	if m[k] == nil { // M:map-nonnil-inelig`,
		`		return`,
		`	}`,
		`	m2[k] = &User{}`,
		`	_ = m[k].Name`,
		`	if m[k].Profile == nil {`,
		`		return`,
		`	}`,
		`	m2[k] = &User{}`,
		`	if m[k].Profile == nil { // M:map-deep-elig`,
		`		return`,
		`	}`,
		`	_ = m[k].Profile.Bio`,
		`	if m[k] == nil {`,
		`		return`,
		`	}`,
		`	m2[k2] = nil`,
		`	if m[k] == nil { // M:map-dyn-elig`,
		`		return`,
		`	}`,
		`	_ = m[k].Name`,
		`}`,
		``,
		// 5. Loop back-edge with map alias delete/clear, len(m), m[fn()] != nil, p == q, struct copy
		`func LoopBackEdgeMapAliasAndStructCopy(n int, k string, cfg Req, q *User) {`,
		`	m := make(map[string]*User)`,
		`	for i := 0; i < n; i++ {`,
		`		if m[k] == nil {`,
		`			return`,
		`		}`,
		`		_ = m[k].Name`,
		`		m2 := m`,
		`		delete(m2, k)`,
		`	}`,
		`	for i := 0; i < n; i++ {`,
		`		if m[k] == nil {`,
		`			return`,
		`		}`,
		`		_ = m[k].Name`,
		`		m2 := m`,
		`		clear(m2)`,
		`	}`,
		`	var mNil map[string]*User`,
		`	for i := 0; i < n; i++ {`,
		`		if mNil == nil { // M:loop-len-inelig`,
		`			return`,
		`		}`,
		`		if len(mNil) == 0 {`,
		`			return`,
		`		}`,
		`		mNil[k] = &User{}`,
		`	}`,
		`	for i := 0; i < n; i++ {`,
		`		if cfg.User == nil { // M:loop-struct-elig`,
		`			return`,
		`		}`,
		`		_ = cfg.User.Name`,
		`		c2 := cfg`,
		`		c2.User = &User{}`,
		`	}`,
		`	p := loadUser()`,
		`	for i := 0; i < n; i++ {`,
		`		if p == nil { // M:loop-ptreq-inelig`,
		`			return`,
		`		}`,
		`		if q == nil || p != q {`,
		`			return`,
		`		}`,
		`		_ = p.Name`,
		`	}`,
		`}`,
		``,
		// 6. Goto + break in switch, type switch (with deref in Assign), and select + empty select + labeled break
		`func GotoBreakSwitchTypeSwitchSelect(n int, flag bool, b *Box, ch <-chan struct{}) error {`,
		`	var c *Conn`,
		`	var err error`,
		`	if flag {`,
		`		goto afterSwitch`,
		`	}`,
		`	switch n {`,
		`	case 1:`,
		`		c, err = dial()`,
		`		break`,
		`	default:`,
		`		c, err = dial()`,
		`	}`,
		`afterSwitch:`,
		`	if err != nil {`,
		`		return err`,
		`	}`,
		`	if c == nil { // M:goto-switch-elig`,
		`		return errNil`,
		`	}`,
		`	_ = c.X`,
		`	if flag {`,
		`		goto afterTypeSwitch`,
		`	}`,
		`	switch x := b.V.(type) {`,
		`	case int:`,
		`		_ = x`,
		`		c, err = dial()`,
		`		break`,
		`	default:`,
		`		c, err = dial()`,
		`	}`,
		`afterTypeSwitch:`,
		`	if flag {`,
		`		goto afterSelect`,
		`	}`,
		`	select {`,
		`	case <-ch:`,
		`		c, err = dial()`,
		`		break`,
		`	default:`,
		`		c, err = dial()`,
		`	}`,
		`afterSelect:`,
		`	if flag {`,
		`		select {}`,
		`	}`,
		`	return nil`,
		`}`,
		``,
		`func LabeledBreakSwitchNoGoto(n int) error {`,
		`	var c2 *Conn`,
		`	var err2 error`,
		`outer:`,
		`	switch n {`,
		`	case 1:`,
		`		for i := 0; i < 2; i++ {`,
		`			c2, err2 = dial()`,
		`			break outer`,
		`		}`,
		`		return errCancel`,
		`	default:`,
		`		c2, err2 = dial()`,
		`	}`,
		`	if err2 != nil {`,
		`		return err2`,
		`	}`,
		`	if c2 == nil { // M:labeled-break-inelig`,
		`		return errNil`,
		`	}`,
		`	_ = c2.X`,
		`	return nil`,
		`}`,
		``,
		// 7. Sync IIFE (eq kept on closure entry per [R-CLOSURE]) & stored closure writes (applyClosureWritesToEnclosingFactsVisited)
		`func SyncIIFEAndStoredClosureAliasWrites(k string, cfg Req) {`,
		`	req := &Req{User: loadUser()}`,
		`	r := req`,
		`	func() {`,
		`		r.User = &User{}`,
		`	}()`,
		`	if req.User == nil { // M:iife-eq-kept-inelig`,
		`		return`,
		`	}`,
		`	_ = req.User.Name`,
		`	reqDirect := &Req{User: loadUser()}`,
		`	func() {`,
		`		reqDirect.User = &User{}`,
		`	}()`,
		`	if reqDirect.User == nil { // M:iife-direct-inelig`,
		`		return`,
		`	}`,
		`	_ = reqDirect.User.Name`,
		`	m := make(map[string]*User)`,
		`	if m[k] == nil {`,
		`		return`,
		`	}`,
		`	m2 := m`,
		`	req2 := &Req{User: loadUser()}`,
		`	if req2.User == nil {`,
		`		return`,
		`	}`,
		`	r2 := req2`,
		`	c2 := cfg`,
		`	mut := func() {`,
		`		delete(m2, k)`,
		`		r2.User = nil`,
		`		c2.User = &User{}`,
		`		m2[k] = nil`,
		`		*r2 = Req{}`,
		`	}`,
		`	mut()`,
		`	if m[k] == nil { // M:closure-map-elig`,
		`		return`,
		`	}`,
		`	_ = m[k].Name`,
		`	if req2.User == nil { // M:closure-ptr-elig`,
		`		return`,
		`	}`,
		`	_ = req2.User.Name`,
		`	if cfg.User == nil { // M:closure-struct-elig`,
		`		return`,
		`	}`,
		`	_ = cfg.User.Name`,
		`}`,
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "deep.go"), src)

	targets, inelig, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(deep): %v", err)
	}
	if len(targets) == 0 {
		t.Fatal("expected eligible guard targets in deep.go")
	}
	ineligByLine := make(map[int]string, len(inelig))
	for _, ig := range inelig {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	eligLines := make(map[int]bool, len(targets))
	for _, tg := range targets {
		eligLines[tg.site.Line] = true
	}

	lines := strings.Split(src, "\n")
	lineOf := func(substr string) int {
		for i, l := range lines {
			if strings.Contains(l, substr) {
				return i + 1
			}
		}
		t.Fatalf("line containing %q not found", substr)
		return 0
	}
	mustIneligible := []string{
		"M:bool-p-inelig",
		"M:bool-r-inelig",
		"M:bool-m1-inelig",
		"M:bool-m2-inelig",
		"M:trans-p-inelig",
		"M:trans-post-inelig",
		"M:star-pos-inelig",
		"M:star-nested-inelig",
		"M:map-nonnil-inelig",
		"M:loop-len-inelig",
		"M:loop-ptreq-inelig",
		"M:labeled-break-inelig",
		"M:iife-eq-kept-inelig",
		"M:iife-direct-inelig",
	}
	for _, marker := range mustIneligible {
		ln := lineOf(marker)
		if _, ok := ineligByLine[ln]; !ok {
			t.Errorf("line %d (%s) expected Ineligible; elig=%v inelig=%v", ln, marker, eligLines[ln], ineligByLine)
		}
	}
	mustEligible := []string{
		"M:star-loop-zero-elig",
		"M:star-loop-nonnil-elig",
		"M:map-const-elig",
		"M:map-deep-elig",
		"M:map-dyn-elig",
		"M:loop-struct-elig",
		"M:goto-switch-elig",
		"M:closure-map-elig",
		"M:closure-ptr-elig",
		"M:closure-struct-elig",
	}
	for _, marker := range mustEligible {
		ln := lineOf(marker)
		if !eligLines[ln] {
			t.Errorf("line %d (%s) expected Eligible; ineligReason=%q", ln, marker, ineligByLine[ln])
		}
	}
}

// TestIndependentOracleEnclosingUseAndStructDivergence is an independent
// hand-written oracle test (sharing zero helpers with guard_deletion.go,
// guard_eligibility.go, or guard_paths.go) covering enclosing-block and
// loop-back-edge uses before trailing-only Ineligible and per-suffix
// divergence tracking on struct-value copies.
func TestIndependentOracleEnclosingUseAndStructDivergence(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/enclosingdivoracle\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package enclosingdivoracle`,               // 1
		``,                                         // 2
		`type S struct{ Name string }`,             // 3
		`func (s *S) Handle() {}`,                  // 4
		``,                                         // 5
		`type DB struct{ Host string }`,            // 6
		`type Logger struct{ Name string }`,        // 7
		`type Cache struct{ Key string }`,          // 8
		`type Profile struct{ Bio string }`,        // 9
		`type User struct{ Profile *Profile }`,     // 10
		`type Inner struct{ DB *DB; Log *Logger }`, // 11
		`type Config struct {`,                     // 12
		`	DB    *DB`,                               // 13
		`	Log   *Logger`,                           // 14
		`	Cache *Cache`,                            // 15
		`	User  *User`,                             // 16
		`	Inner Inner`,                             // 17
		`}`,                                        // 18
		``,                                         // 19
		`func register(func()) {}`,                 // 20
		`func loadDB() *DB     { return nil }`,     // 21
		``,                                         // 22
		// --- Finding 1: Enclosing-block & loop-back-edge uses before trailing-only Ineligible ---
		`func F1SwitchNonPanickingThenUse(k int, s *S) string {`, // 23
		`	switch k {`,          // 24
		`	case 1:`,             // 25
		`		if s == nil {`,      // 26: Eligible (enclosing continuation deref s.Name at line 33)
		`			return ""`,         // 27
		`		}`,                  // 28
		`		register(s.Handle)`, // 29
		`	default:`,            // 30
		`		return ""`,          // 31
		`	}`,                   // 32
		`	return s.Name`,       // 33
		`}`,                    // 34
		``,                     // 35
		`func F1BareBlockNonPanickingThenUse(s *S) string {`, // 36
		`	{`,                   // 37
		`		if s == nil {`,      // 38: Eligible (enclosing continuation deref s.Name at line 43)
		`			return ""`,         // 39
		`		}`,                  // 40
		`		register(s.Handle)`, // 41
		`	}`,                   // 42
		`	return s.Name`,       // 43
		`}`,                    // 44
		``,                     // 45
		`func F1LoopTailNonPanickingPtr(n *S, count int) {`, // 46
		`	for i := 0; i < count; i++ {`,                     // 47
		`		if i > 0 {`,                                      // 48
		`			_ = n.Name`,                                     // 49
		`		}`,                                               // 50
		`		if n == nil {`,                                   // 51: Ineligible (non-dominating branch guard via loop back-edge)
		`			return`,                                         // 52
		`		}`,                                               // 53
		`		register(n.Handle)`,                              // 54
		`	}`,                                                // 55
		`}`,                                                 // 56
		``,                                                  // 57
		`func F1LoopTailNonPanickingMap(m map[string]int, count int) {`, // 58
		`	for i := 0; i < count; i++ {`,                                 // 59
		`		if i > 0 {`,                                                  // 60
		`			m["k"] = 1`,                                                 // 61
		`		}`,                                                           // 62
		`		if m == nil {`,                                               // 63: Ineligible (non-dominating branch guard via loop back-edge)
		`			return`,                                                     // 64
		`		}`,                                                           // 65
		`		_ = len(m)`,                                                  // 66
		`	}`,                                                            // 67
		`}`,                                                             // 68
		``,                                                              // 69
		`func F1SwitchUncondReassignNeg(k int, s *S) string {`, // 70
		`	switch k {`,               // 71
		`	case 1:`,                  // 72
		`		if s == nil {`,           // 73: Ineligible (only used in non-panicking operation)
		`			return ""`,              // 74
		`		}`,                       // 75
		`		register(s.Handle)`,      // 76
		`		s = &S{Name: "default"}`, // 77
		`	default:`,                 // 78
		`		return ""`,               // 79
		`	}`,                        // 80
		`	return s.Name`,            // 81
		`}`,                         // 82
		``,                          // 83
		`func F1SwitchCondReguardThenUse(k int, flag bool, s *S) string {`, // 84
		`	switch k {`,      // 85
		`	case 1:`,         // 86
		`		if s == nil {`,  // 87: Eligible (enclosing continuation deref s.Name at line 98)
		`			return ""`,     // 88
		`		}`,              // 89
		`		if flag {`,      // 90
		`			if s != nil {`, // 91
		`				_ = s.Name`,   // 92
		`			}`,             // 93
		`		}`,              // 94
		`	default:`,        // 95
		`		return ""`,      // 96
		`	}`,               // 97
		`	return s.Name`,   // 98
		`}`,                // 99
		``,                 // 100
		// --- Finding 4: Per-suffix invalidation on struct-value copy links ---
		`func F4StructCopySiblingGuardEligible(cfg Config) string {`, // 101
		`	c2 := cfg`,           // 102
		`	c2.DB = &DB{}`,       // 103
		`	if c2.Log == nil {`,  // 104: Eligible & Detected (line 107 col 9: cfg.Log.Name)
		`		return ""`,          // 105
		`	}`,                   // 106
		`	return cfg.Log.Name`, // 107
		`}`,                    // 108
		``,                     // 109
		`func F4StructCopySiblingRedundant(cfg Config) string {`, // 110
		`	c2 := cfg`,           // 111
		`	c2.DB = &DB{}`,       // 112
		`	if c2.Log == nil {`,  // 113: Ineligible (subsequent dereference independently nil-guarded)
		`		return ""`,          // 114
		`	}`,                   // 115
		`	if cfg.Log == nil {`, // 116: Ineligible (already guarded by dominating nil check)
		`		return ""`,          // 117
		`	}`,                   // 118
		`	return cfg.Log.Name`, // 119
		`}`,                    // 120
		``,                     // 121
		`func F4StructCopyDivergedFieldNeg(cfg Config) string {`, // 122
		`	c2 := cfg`,          // 123
		`	c2.DB = &DB{}`,      // 124
		`	if c2.DB == nil {`,  // 125: NOT linked to cfg.DB (no use of c2.DB -> neither Eligible nor Ineligible)
		`		return ""`,         // 126
		`	}`,                  // 127
		`	return cfg.DB.Host`, // 128
		`}`,                   // 129
		``,                    // 130
		`func F4StructCopyDivergedFieldBothEligible(cfg Config) string {`, // 131
		`	c2 := cfg`,          // 132
		`	c2.DB = loadDB()`,   // 133
		`	if c2.DB == nil {`,  // 134: Eligible & Detected (line 137 col 6: c2.DB.Host)
		`		return ""`,         // 135
		`	}`,                  // 136
		`	_ = c2.DB.Host`,     // 137
		`	if cfg.DB == nil {`, // 138: Eligible & Detected (line 141 col 9: cfg.DB.Host)
		`		return ""`,         // 139
		`	}`,                  // 140
		`	return cfg.DB.Host`, // 141
		`}`,                   // 142
		``,                    // 143
		`func F4StructCopyNestedAndJoin(cfg Config, flag bool) string {`, // 144
		`	o2 := cfg`,                // 145
		`	o2.Inner.DB = &DB{}`,      // 146
		`	if o2.Inner.Log == nil {`, // 147: Eligible & Detected (line 150 col 6: cfg.Inner.Log.Name)
		`		return ""`,               // 148
		`	}`,                        // 149
		`	_ = cfg.Inner.Log.Name`,   // 150
		`	c2 := cfg`,                // 151
		`	if flag {`,                // 152
		`		c2.DB = &DB{}`,           // 153
		`	} else {`,                 // 154
		`		c2.Log = &Logger{}`,      // 155
		`	}`,                        // 156
		`	if c2.Cache == nil {`,     // 157: Eligible & Detected (line 160 col 9: cfg.Cache.Key)
		`		return ""`,               // 158
		`	}`,                        // 159
		`	return cfg.Cache.Key`,     // 160
		`}`,                         // 161
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "enclosingdivoracle.go"), src)

	type oracleRule struct {
		guardLine int
		diagLine  int
		diagCol   int
		category  string
		message   string
	}
	rules := []oracleRule{
		{guardLine: 26, diagLine: 33, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
		{guardLine: 38, diagLine: 43, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
		{guardLine: 87, diagLine: 98, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
		{guardLine: 104, diagLine: 107, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.Log"`},
		{guardLine: 134, diagLine: 137, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "c2.DB"`},
		{guardLine: 138, diagLine: 141, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.DB"`},
		{guardLine: 147, diagLine: 150, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.Inner.Log"`},
		{guardLine: 157, diagLine: 160, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.Cache"`},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "enclosing_div_handwritten_oracle",
			Doc:  "independent hand-written oracle for enclosing-block uses and per-suffix struct divergence",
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
		t.Fatalf("runGuardDeletionPackages(enclosingdivoracle): %v", err)
	}

	wantEligibleLines := []int{26, 38, 87, 104, 134, 138, 147, 157}
	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("enclosingdivoracle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
		rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("enclosingdivoracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		51:  "non-dominating branch guard: sibling path reaches use unguarded",
		63:  "non-dominating branch guard: sibling path reaches use unguarded",
		73:  "reassigned to address-of expression (&...) before dereference",
		113: "subsequent dereference independently nil-guarded",
		116: "already guarded by dominating nil check",
		125: ineligibleNoSubsequentUse,
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("enclosingdivoracle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("enclosingdivoracle Ineligible line %d reason = %q, want %q", line, got, wantReason)
		}
	}

	if rep.Unsupported != 0 {
		t.Fatalf("enclosingdivoracle Unsupported = %d, want 0; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestEnclosingUseAndDivergenceAlgebraEdgeCases(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/divergenceedges\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package divergenceedges`,
		``,
		`type S struct{ Name string }`,
		`func (s *S) Handle() {}`,
		`type DB struct{ Host string }`,
		`type Logger struct{ Name string }`,
		`type Profile struct{ Bio string }`,
		`type User struct{ Profile *Profile }`,
		`type Config struct {`,
		`	DB   *DB`,
		`	Log  *Logger`,
		`	User *User`,
		`	Arr  [2]*DB`,
		`}`,
		``,
		`func register(func()) {}`,
		`func loadDB() *DB     { return nil }`,
		`func nextIdx() int    { return 0 }`,
		``,
		// 1. Escaping break (unlabeled & labeled) and continue (unlabeled & labeled) after non-panicking use
		`func EscapingSwitchBreak(k int, flag bool, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // M:switch-break-unsup`,
		`			return ""`,
		`		}`,
		`		if flag {`,
		`			register(s.Handle)`,
		`			break`,
		`		}`,
		`		return ""`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func EscapingLabeledSwitchBreak(k int, s *S) string {`,
		`outerSwitch:`,
		`	switch k {`,
		`	case 1:`,
		`		for i := 0; i < 1; i++ {`,
		`			if s == nil { // M:labeled-break-unsup`,
		`				return ""`,
		`			}`,
		`			register(s.Handle)`,
		`			break outerSwitch`,
		`		}`,
		`		return ""`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func EscapingContinueAndLabeledContinue(flag bool, n1, n2 *S, count int) string {`,
		`	for i := 0; i < count; i++ {`,
		`		if i > 0 {`,
		`			_ = n1.Name`,
		`		}`,
		`		if flag {`,
		`			if n1 == nil { // M:continue-unsup`,
		`				return ""`,
		`			}`,
		`			register(n1.Handle)`,
		`			continue`,
		`		}`,
		`		return ""`,
		`	}`,
		`outerLoop:`,
		`	for i := 0; i < count; i++ {`,
		`		if i > 0 {`,
		`			_ = n2.Name`,
		`		}`,
		`		for j := 0; j < 1; j++ {`,
		`			if n2 == nil { // M:labeled-continue-unsup`,
		`				return ""`,
		`			}`,
		`			register(n2.Handle)`,
		`			continue outerLoop`,
		`		}`,
		`		return ""`,
		`	}`,
		`	return ""`,
		`}`,
		``,
		// 2. Conditional reassign vs branch-wise unconditional reassign, unconditional return, and pre-guard non-nil
		`func CondReassignThenEnclosingUse(k int, flag bool, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // M:cond-reassign-unsup`,
		`			return ""`,
		`		}`,
		`		if flag {`,
		`			s = &S{Name: "a"}`,
		`			_ = s.Name`,
		`		}`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func BranchUncondReassignNeg(k int, flag bool, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // M:branch-uncond-reassign-inelig`,
		`			return ""`,
		`		}`,
		`		if flag {`,
		`			s = &S{Name: "a"}`,
		`		} else {`,
		`			s = &S{Name: "b"}`,
		`		}`,
		`		register(s.Handle)`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func UncondReturnNeg(k int, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // M:uncond-return-inelig`,
		`			return ""`,
		`		}`,
		`		register(s.Handle)`,
		`		return ""`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func PreGuardNonNilNeg() string {`,
		`	known := &S{Name: "ok"}`,
		`	{`,
		`		if known == nil { // M:preguard-nonnil-inelig`,
		`			return ""`,
		`		}`,
		`		register(known.Handle)`,
		`	}`,
		`	return known.Name`,
		`}`,
		``,
		// 3. Copy chains (c3 := c2), diverged pointer-field write isolation, closure & sync IIFE & array field divergence
		`func StructCopyChainDivergence(cfg Config) string {`,
		`	c2 := cfg`,
		`	c2.DB = loadDB()`,
		`	c3 := c2`,
		`	if c3.Log == nil { // M:chain-sibling-elig`,
		`		return ""`,
		`	}`,
		`	_ = cfg.Log.Name`,
		`	if c3.DB == nil { // M:chain-c3-db-elig`,
		`		return ""`,
		`	}`,
		`	_ = c2.DB.Host`,
		`	if cfg.DB == nil { // M:chain-cfg-db-elig`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		`func StructCopyDivergedPtrWriteIsolated(cfg Config) string {`,
		`	if cfg.User == nil {`,
		`		return ""`,
		`	}`,
		`	c4 := cfg`,
		`	c4.User = &User{}`,
		`	c4.User.Profile = &Profile{}`,
		`	if cfg.User.Profile == nil { // M:diverged-ptr-write-elig`,
		`		return ""`,
		`	}`,
		`	return cfg.User.Profile.Bio`,
		`}`,
		``,
		`func StructCopyClosureIIFEAndArrayDivergence(cfg1, cfg2, cfg3 Config) string {`,
		`	c5 := cfg1`,
		`	mut := func() { c5.DB = &DB{} }`,
		`	mut()`,
		`	if c5.Log == nil { // M:closure-sibling-elig`,
		`		return ""`,
		`	}`,
		`	_ = cfg1.Log.Name`,
		``,
		`	c6 := cfg2`,
		`	func() { c6.DB = &DB{} }()`,
		`	if c6.Log == nil { // M:iife-sibling-elig`,
		`		return ""`,
		`	}`,
		`	_ = cfg2.Log.Name`,
		``,
		`	c7 := cfg3`,
		`	c7.Arr[nextIdx()] = &DB{}`,
		`	if c7.Log == nil { // M:arr-sibling-elig`,
		`		return ""`,
		`	}`,
		`	return cfg3.Log.Name`,
		`}`,
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "edges3.go"), src)

	targets, inelig, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(edges3): %v", err)
	}
	eligLines := make(map[int]bool, len(targets))
	for _, tg := range targets {
		eligLines[tg.site.Line] = true
	}
	ineligByLine := make(map[int]string, len(inelig))
	for _, ig := range inelig {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	lines := strings.Split(src, "\n")
	lineOf := func(substr string) int {
		for i, l := range lines {
			if strings.Contains(l, substr) {
				return i + 1
			}
		}
		t.Fatalf("line containing %q not found", substr)
		return 0
	}

	for _, marker := range []string{
		"M:switch-break-unsup",
		"M:labeled-break-unsup",
		"M:cond-reassign-unsup",
	} {
		ln := lineOf(marker)
		if !eligLines[ln] {
			t.Errorf("line %d (%s) expected Eligible; inelig=%q unsupported=%v", ln, marker, ineligByLine[ln], unsupported)
		}
	}
	if len(unsupported) != 0 {
		t.Errorf("edges3 unsupported = %v, want empty", unsupported)
	}

	for _, tc := range []struct {
		marker string
		want   string
	}{
		{"M:continue-unsup", "non-dominating branch guard: sibling path reaches use unguarded"},
		{"M:labeled-continue-unsup", "non-dominating branch guard: sibling path reaches use unguarded"},
		{"M:branch-uncond-reassign-inelig", "reassigned before dereference"},
		{"M:uncond-return-inelig", "only used in non-panicking operation"},
		{"M:preguard-nonnil-inelig", "non-nil origin: address-of expression (&...)"},
	} {
		ln := lineOf(tc.marker)
		if got := ineligByLine[ln]; got != tc.want {
			t.Errorf("line %d (%s) Ineligible reason = %q, want %q", ln, tc.marker, got, tc.want)
		}
	}

	for _, marker := range []string{
		"M:chain-sibling-elig",
		"M:chain-c3-db-elig",
		"M:chain-cfg-db-elig",
		"M:diverged-ptr-write-elig",
		"M:closure-sibling-elig",
		"M:iife-sibling-elig",
		"M:arr-sibling-elig",
	} {
		ln := lineOf(marker)
		if !eligLines[ln] {
			t.Errorf("line %d (%s) expected Eligible; inelig=%q", ln, marker, ineligByLine[ln])
		}
	}

	// Direct algebra unit tests for diverged suffix normalization, joins, and bridged merges.
	pkg := types.NewPackage("example.com/divalg", "divalg")
	intT := types.Typ[types.Int]
	ptrIntT := types.NewPointer(intT)
	innerSt := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, pkg, "DB", ptrIntT, false),
		types.NewField(token.NoPos, pkg, "Log", ptrIntT, false),
	}, nil)
	outerSt := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, pkg, "Inner", innerSt, false),
		types.NewField(token.NoPos, pkg, "Cache", ptrIntT, false),
	}, nil)
	segInner := pathSeg{kind: segField, field: outerSt.Field(0)}
	segCache := pathSeg{kind: segField, field: outerSt.Field(1)}
	segDB := pathSeg{kind: segField, field: innerSt.Field(0)}
	segLog := pathSeg{kind: segField, field: innerSt.Field(1)}

	// Prefix subsumption & deduplication in addDivergedSuffix.
	d := addDivergedSuffix(nil, []pathSeg{segInner, segDB})
	d = addDivergedSuffix(d, []pathSeg{segInner, segDB})
	if len(d) != 1 {
		t.Fatalf("duplicate suffix len = %d, want 1", len(d))
	}
	d = addDivergedSuffix(d, []pathSeg{segInner})
	if len(d) != 1 || len(d[0]) != 1 || !d[0][0].equal(segInner) {
		t.Fatalf("shorter prefix should subsume longer suffix, got %+v", d)
	}
	d = addDivergedSuffix(d, []pathSeg{segInner, segLog})
	if len(d) != 1 {
		t.Fatalf("already-covered longer suffix should be skipped, got %+v", d)
	}
	d = unionDivergedSuffixes(d, [][]pathSeg{{segCache}})
	if len(d) != 2 {
		t.Fatalf("unionDivergedSuffixes len = %d, want 2", len(d))
	}

	// intersectEqPartitions unions diverged suffixes on surviving pairs.
	pt := newPathTable()
	v1 := types.NewVar(token.NoPos, pkg, "c1", outerSt)
	v2 := types.NewVar(token.NoPos, pkg, "c2", outerSt)
	v3 := types.NewVar(token.NoPos, pkg, "c3", outerSt)
	id1, id2, id3 := pt.bareVar(v1), pt.bareVar(v2), pt.bareVar(v3)
	var eqA, eqB eqPartition
	linkEqPartitionGroup(&eqA, []pathID{id1, id2})
	eqA.divergeSuffix(id1, []pathSeg{segInner, segDB})
	linkEqPartitionGroup(&eqB, []pathID{id1, id2})
	eqB.divergeSuffix(id2, []pathSeg{segInner, segLog})
	joined := intersectEqPartitions(eqA, eqB)
	if !suffixOverlapsDiverged(joined.divergedSuffixes(id1, id2), []pathSeg{segInner, segDB}) ||
		!suffixOverlapsDiverged(joined.divergedSuffixes(id1, id2), []pathSeg{segInner, segLog}) ||
		suffixOverlapsDiverged(joined.divergedSuffixes(id1, id2), []pathSeg{segCache}) {
		t.Fatalf("intersectEqPartitions unexpected diverged suffixes: %+v", joined.divergedSuffixes(id1, id2))
	}

	// mergeEqPartitionIntoFacts bridges existing facts class {id2, id3} with saved {id1, id2} carrying divergence.
	facts := make(map[pathID]ptrFacts)
	linkEqGroup(facts, []pathID{id2, id3})
	mergeEqPartitionIntoFacts(facts, eqA)
	gp1DB := bareVarPath(v1).appendField(outerSt.Field(0)).appendField(innerSt.Field(0))
	gp1Cache := bareVarPath(v1).appendField(outerSt.Field(1))
	if exp := expandFactsEqPathsWithPrefixes(pt, facts, pt.intern(gp1DB)); len(exp) != 1 {
		t.Fatalf("bridged merge diverged c1.Inner.DB expanded to %v, want len 1", exp)
	}
	if exp := expandFactsEqPathsWithPrefixes(pt, facts, pt.intern(gp1Cache)); len(exp) != 3 {
		t.Fatalf("bridged merge sibling c1.Cache expanded to %v, want len 3", exp)
	}
}

func TestPointerReceiverAddrAliasAndSubPathDowngradeOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/ptrrecvalias\n\ngo 1.24\n")

	srcLines := []string{
		`package ptrrecvalias`,
		``,
		`import "net/http"`,
		``,
		`type DB struct{ Host string }`,
		`type Config struct{ DB *DB }`,
		`func (c *Config) Reset() { c.DB = nil }`,
		``,
		`type Inner struct{ DB *DB }`,
		`func (in *Inner) Reset() { in.DB = nil }`,
		`type OuterVal struct{ Inner }`,
		``,
		`type Server struct{ Req *http.Request }`,
		`func (s *Server) init() { s.Req = newReq() }`,
		`func (s Server) readOnly() {}`,
		``,
		`type OuterPtr struct {`,
		`	*Server`,
		`	OtherReq *http.Request`,
		`}`,
		``,
		`func newReq() *http.Request { return nil }`,
		`func register(fn func())    { _ = fn }`,
		``,
		// 1. F2-17 forward invalidation via pointer-receiver call on local address alias (q := &cfg; q.Reset()).
		`func ForwardPtrRecvAddrAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:fwd-alias-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	q.Reset()`,
		`	if cfg.DB == nil { // E:fwd-alias-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		// 2. F2-17 post-guard invalidation: baseline reports cfg.DB.Host (invalidated by q.Reset()) ->
		// classified Ineligible (already reported in baseline), NOT BaselineConflict+Miss.
		`func PostGuardPtrRecvAddrAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:post-alias-baseline`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	q.Reset()`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		// 3. Method value form (fn := q.Reset; fn()) forward and post-guard invalidation,
		// plus negative control where method value is captured without calling or escaping.
		`func ForwardMethodValueAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:fwd-mv-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	fn := q.Reset`,
		`	fn()`,
		`	if cfg.DB == nil { // E:fwd-mv-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		`func PostGuardMethodValueAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:post-mv-baseline`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	fn := q.Reset`,
		`	fn()`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		`func UncalledMethodValueAliasDoesNotInvalidate(cfg Config) string {`,
		`	if cfg.DB == nil { // I:uncalled-mv-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	fn := q.Reset`,
		`	_ = fn`,
		`	if cfg.DB == nil { // I:uncalled-mv-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		`func EscapingMethodValueAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:escape-mv-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	register(q.Reset)`,
		`	if cfg.DB == nil { // E:escape-mv-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		// 4. Promoted pointer-receiver method through address alias (OuterVal embeds Inner by value).
		`func PromotedPtrRecvAliasInvalidates(outer OuterVal) string {`,
		`	if outer.DB == nil { // I:promoted-first`,
		`		return ""`,
		`	}`,
		`	q := &outer`,
		`	q.Reset()`,
		`	if outer.DB == nil { // E:promoted-second`,
		`		return ""`,
		`	}`,
		`	return outer.DB.Host`,
		`}`,
		``,
		`func PromotedPtrRecvPostGuardInvalidates(outer OuterVal) string {`,
		`	if outer.DB == nil { // I:promoted-post-baseline`,
		`		return ""`,
		`	}`,
		`	q := &outer`,
		`	q.Reset()`,
		`	return outer.DB.Host`,
		`}`,
		``,
		// 5. Loop-body invalidation via invalidateMutatedVars on pointer-receiver alias call.
		`func LoopBodyPtrRecvAliasInvalidates(cfg Config, n int) string {`,
		`	if cfg.DB == nil { // I:loop-outer`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	var host string`,
		`	for i := 0; i < n; i++ {`,
		`		if cfg.DB == nil { // E:loop-inner`,
		`			return ""`,
		`		}`,
		`		host = cfg.DB.Host`,
		`		q.Reset()`,
		`	}`,
		`	return host`,
		`}`,
		``,
		// 6. Closure capturing q and invoking q.Reset().
		`func ClosurePtrRecvAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:closure-alias-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	run := func() { q.Reset() }`,
		`	run()`,
		`	if cfg.DB == nil { // E:closure-alias-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		// 7. [R-DOWNGRADE] item 3: pointer-receiver s.init() downgrades sub-path nil-evidence
		// on trusted-type fields (direct call, method value, eq-alias, promoted pointer field,
		// closure, escaping method value), while value-receiver s.readOnly() does not.
		`func DirectPtrRecvDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	s.init()`,
		`	if s.Req == nil { // I:downgrade-direct`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func MethodValuePtrRecvDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	fn := s.init`,
		`	fn()`,
		`	if s.Req == nil { // I:downgrade-mv`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func EscapingMethodValueDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	register(s.init)`,
		`	if s.Req == nil { // I:downgrade-escape`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func EqAliasPtrRecvDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	alias := s`,
		`	alias.init()`,
		`	if s.Req == nil { // I:downgrade-eqalias`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func PromotedPtrRecvDowngradesOnlyReceiverSubPaths() string {`,
		`	o := &OuterPtr{Server: &Server{}}`,
		`	o.init()`,
		`	if o.Req == nil { // I:downgrade-promoted`,
		`		return ""`,
		`	}`,
		`	if o.OtherReq == nil { // E:sibling-field-kept`,
		`		return ""`,
		`	}`,
		`	return o.Req.Method + o.OtherReq.Method`,
		`}`,
		``,
		`func ClosurePtrRecvDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	run := func() { s.init() }`,
		`	run()`,
		`	if s.Req == nil { // I:downgrade-closure`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func ValueRecvDoesNotDowngradeNilEvidence() string {`,
		`	s := Server{}`,
		`	s.readOnly()`,
		`	if s.Req == nil { // E:value-recv-control`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "ptrrecvalias.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	// First check findGuardTargets directly to confirm post-guard invalidation flags.
	rawTargets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(ptrrecvalias): %v", err)
	}
	targetByLine := make(map[int]guardTarget, len(rawTargets))
	for _, tgt := range rawTargets {
		targetByLine[tgt.site.Line] = tgt
	}
	for _, m := range []string{"I:post-alias-baseline", "I:post-mv-baseline", "I:promoted-post-baseline"} {
		ln := lineOf(m)
		tgt, ok := targetByLine[ln]
		if !ok {
			t.Fatalf("expected post-guard target at line %d (%s) before baseline filtering", ln, m)
		}
		if !tgt.allPostUsesInvalidated() {
			t.Errorf("line %d (%s) allPostUsesInvalidated() = false, want true (postUses=%+v)", ln, m, tgt.postUses)
		}
	}

	// Independent oracle that reports baseline NG004 diagnostics on the three
	// invalidated post-guard derefs and reports NG002 diagnostics on each
	// eligible guard when mutated.
	type baselineDiag struct {
		guardMarker string
		diagOffset  int
		target      string
	}
	baselineDiags := []baselineDiag{
		{"I:post-alias-baseline", 5, "cfg.DB"},
		{"I:post-mv-baseline", 6, "cfg.DB"},
		{"I:promoted-post-baseline", 5, "outer.DB"},
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
		derefExpr   string
		category    string
	}
	rules := []oracleRule{
		{"E:fwd-alias-second", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:fwd-mv-second", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:escape-mv-second", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:promoted-second", 3, "outer.DB", "outer.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:loop-inner", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:closure-alias-second", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:sibling-field-kept", 3, "o.OtherReq", "o.OtherReq.Method", nilguard.CategoryUnguardedPath},
		{"E:value-recv-control", 3, "s.Req", "s.Req.Method", nilguard.CategoryUnguardedPath},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "ptr_recv_alias_oracle",
			Doc:  "independent oracle for pointer-receiver address aliases and sub-path downgrade",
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
					for _, bd := range baselineDiags {
						diagLine := lineOf(bd.guardMarker) + bd.diagOffset
						colOff := strings.Index(srcLines[diagLine-1], bd.target+".")
						if colOff < 0 {
							t.Fatalf("baseline deref %q not found on line %d", bd.target+".", diagLine)
						}
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
							Category: nilguard.CategoryIncompleteGuard,
							Message:  fmt.Sprintf("guard invalidated before use of %q", bd.target),
						})
					}
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.derefExpr)
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.derefExpr, diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: r.category,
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
		t.Fatalf("runGuardDeletionPackages(ptrrecvalias): %v", err)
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
		t.Fatalf("ptrrecvalias eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("ptrrecvalias report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:fwd-alias-first"):        "subsequent dereference independently nil-guarded",
		lineOf("I:post-alias-baseline"):    "already reported in baseline",
		lineOf("I:fwd-mv-first"):           "subsequent dereference independently nil-guarded",
		lineOf("I:post-mv-baseline"):       "already reported in baseline",
		lineOf("I:uncalled-mv-first"):      "subsequent dereference independently nil-guarded",
		lineOf("I:uncalled-mv-second"):     "already guarded by dominating nil check",
		lineOf("I:escape-mv-first"):        "subsequent dereference independently nil-guarded",
		lineOf("I:promoted-first"):         "subsequent dereference independently nil-guarded",
		lineOf("I:promoted-post-baseline"): "already reported in baseline",
		lineOf("I:loop-outer"):             "subsequent dereference independently nil-guarded",
		lineOf("I:closure-alias-first"):    "subsequent dereference independently nil-guarded",
		lineOf("I:downgrade-direct"):       "trusted type *net/http.Request",
		lineOf("I:downgrade-mv"):           "trusted type *net/http.Request",
		lineOf("I:downgrade-escape"):       "trusted type *net/http.Request",
		lineOf("I:downgrade-eqalias"):      "trusted type *net/http.Request",
		lineOf("I:downgrade-promoted"):     "trusted type *net/http.Request",
		lineOf("I:downgrade-closure"):      "trusted type *net/http.Request",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("ptrrecvalias Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("ptrrecvalias Ineligible line %d (%q) reason = %q, want %q",
				line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("ptrrecvalias Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestPostStopAliasReassignAndInvalidationOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/poststop\n\ngo 1.24\n")

	srcLines := []string{
		`package poststop`,
		``,
		`type S struct {`,
		`	X int`,
		`	Y int`,
		`}`,
		`func lookup() *S { return nil }`,
		`func mutate(pp **S) { *pp = nil }`,
		`func nextFrom(x int) *S { _ = x; return nil }`,
		`func useAndMutate(x int, pp **S) int { *pp = nil; return x }`,
		``,
		// 1. Raw reassignment AFTER aliasStoppedByUse -> p.X clean (invalidated=false), p.Y invalidated=true.
		`func PostUseReassignRaw(c bool, p *S) int {`,
		`	if p == nil { // G:reassign`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = p.X // U1:reassign`,
		`		p = lookup()`,
		`	}`,
		`	return p.Y // U2:reassign`,
		`}`,
		``,
		// 2. Addr-taken invalidation AFTER aliasStoppedByUse -> p.X clean (invalidated=false), p.Y invalidated=true.
		`func PostUseMutateAddr(c bool, p *S) int {`,
		`	if p == nil { // G:mutate`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = p.X // U1:mutate`,
		`		mutate(&p)`,
		`	}`,
		`	return p.Y // U2:mutate`,
		`}`,
		``,
		// 3. Negative control: guaranteed non-nil reassignment `&S{}` AFTER aliasStoppedByUse -> BOTH p.X and p.Y clean (invalidated=false).
		`func PostUseReassignNonNilControl(c bool, p *S) int {`,
		`	if p == nil { // G:nonnil`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = p.X // U1:nonnil`,
		`		p = &S{}`,
		`	}`,
		`	return p.Y // U2:nonnil`,
		`}`,
		``,
		// 4. Same-statement RHS deref + LHS raw reassignment -> p.X clean, p.Y invalidated=true.
		`func PostUseSameStmtReassign(c bool, p *S) int {`,
		`	if p == nil { // G:samestmt`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		p = nextFrom(p.X) // U1:samestmt`,
		`	}`,
		`	return p.Y // U2:samestmt`,
		`}`,
		``,
		// 5. Same-call arg0 deref + arg1 &p invalidation -> p.X clean, p.Y invalidated=true.
		`func PostUseSameCallMutate(c bool, p *S) int {`,
		`	if p == nil { // G:samecall`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = useAndMutate(p.X, &p) // U1:samecall`,
		`	}`,
		`	return p.Y // U2:samecall`,
		`}`,
		``,
		// 6. Post-use raw reassignment followed by re-guard before branch exit -> BOTH p.X and p.Y clean.
		`func PostUseReassignThenReguard(c bool, p *S) int {`,
		`	if p == nil { // G:reguard`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = p.X // U1:reguard`,
		`		p = lookup()`,
		`		if p == nil { // G:reguard-inner`,
		`			return 0`,
		`		}`,
		`	}`,
		`	return p.Y // U2:reguard`,
		`}`,
		``,
		// 7. Post-use raw reassignment before escaping switch break -> p.X clean, p.Y invalidated=true.
		`func PostUseSwitchBreakReassign(k int, c bool, p *S) int {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // G:swbreak`,
		`			return 0`,
		`		}`,
		`		if c {`,
		`			_ = p.X // U1:swbreak`,
		`			p = lookup()`,
		`			break`,
		`		}`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.Y // U2:swbreak`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "poststop.go"), src)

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
		t.Fatalf("findGuardTargets(poststop): %v", err)
	}
	if len(rawInelig) != 0 || len(rawUnsupported) != 0 {
		t.Fatalf("poststop unexpected rawInelig=%+v rawUnsupported=%v", rawInelig, rawUnsupported)
	}
	targetByLine := make(map[int]guardTarget, len(targets))
	for _, tgt := range targets {
		targetByLine[tgt.site.Line] = tgt
	}

	type useExpect struct {
		guardMarker string
		u1Marker    string
		u2Marker    string
		u2Inval     bool
	}
	expects := []useExpect{
		{"G:reassign", "U1:reassign", "U2:reassign", true},
		{"G:mutate", "U1:mutate", "U2:mutate", true},
		{"G:nonnil", "U1:nonnil", "U2:nonnil", false},
		{"G:samestmt", "U1:samestmt", "U2:samestmt", true},
		{"G:samecall", "U1:samecall", "U2:samecall", true},
		{"G:reguard", "U1:reguard", "U2:reguard", false},
		{"G:swbreak", "U1:swbreak", "U2:swbreak", true},
	}
	for _, tc := range expects {
		gl := lineOf(tc.guardMarker)
		u1l := lineOf(tc.u1Marker)
		u2l := lineOf(tc.u2Marker)
		tgt, ok := targetByLine[gl]
		if !ok {
			t.Fatalf("guard %s (line %d) missing from findGuardTargets", tc.guardMarker, gl)
		}
		if len(tgt.postUses) != 2 {
			t.Fatalf("guard %s (line %d) postUses len = %d (%+v), want 2", tc.guardMarker, gl, len(tgt.postUses), tgt.postUses)
		}
		if tgt.postUses[0].line != u1l || tgt.postUses[0].invalidated {
			t.Errorf("guard %s postUses[0] = (line=%d, invalidated=%v), want (line=%d, invalidated=false)",
				tc.guardMarker, tgt.postUses[0].line, tgt.postUses[0].invalidated, u1l)
		}
		if tgt.postUses[1].line != u2l || tgt.postUses[1].invalidated != tc.u2Inval {
			t.Errorf("guard %s postUses[1] = (line=%d, invalidated=%v), want (line=%d, invalidated=%v)",
				tc.guardMarker, tgt.postUses[1].line, tgt.postUses[1].invalidated, u2l, tc.u2Inval)
		}
	}

	// Independent -strict [R-JOIN] oracle: reports baseline U2 whenever u2Inval=true,
	// and reports deleted-guard U1 (plus U2 when clean) when each guard is deleted.
	reguardInnerLine := lineOf("G:reguard-inner")
	reguardU2Line := lineOf("U2:reguard")
	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "poststop_strict_oracle",
			Doc:  "independent -strict oracle for post-stop reassignments and invalidations",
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
					report := func(line int, tok string) {
						col := colOf(line, tok)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(line) + token.Pos(col-1),
							Category: nilguard.CategoryUnguardedPointer,
							Message:  `unguarded use of pointer "p"`,
						})
					}
					for _, tc := range expects {
						gl := lineOf(tc.guardMarker)
						u1l := lineOf(tc.u1Marker)
						u2l := lineOf(tc.u2Marker)
						if tc.u2Inval {
							report(u2l, "p.Y")
						}
						if mutatedLines[gl] {
							report(u1l, "p.X")
							if !tc.u2Inval {
								report(u2l, "p.Y")
							}
						}
					}
					if mutatedLines[reguardInnerLine] {
						report(reguardU2Line, "p.Y")
					}
				}
				return nil, nil
			},
		}, nil
	}

	oracleRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(poststop oracle): %v", err)
	}
	wantTotal := len(expects) + 1 // 7 outer guards + G:reguard-inner
	if oracleRep.TotalGuards != wantTotal || oracleRep.Detected != wantTotal || oracleRep.Missed != 0 ||
		oracleRep.BaselineConflicts != 0 || oracleRep.Errors != 0 || oracleRep.RecallRate != 1.0 {
		t.Fatalf("poststop oracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			oracleRep.TotalGuards, oracleRep.Detected, oracleRep.Missed, oracleRep.BaselineConflicts, oracleRep.Errors, oracleRep.RecallRate, oracleRep.Results)
	}

	realRep, err := RunGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("RunGuardDeletionPackages(poststop real): %v", err)
	}
	if realRep.BaselineConflicts != 0 || realRep.Errors != 0 {
		t.Fatalf("RunGuardDeletionPackages(poststop real) = Conflicts:%d Errors:%d; results=%+v",
			realRep.BaselineConflicts, realRep.Errors, realRep.Results)
	}
}

func TestOptimisticCopyAndEscapeByStorageOracle(t *testing.T) {
	dir := t.TempDir()
	writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/copyescape\n\ngo 1.25\n")

	lines := []string{
		`package copyescape`,
		``,
		`import "net/http"`,
		``,
		`type User struct{ X int }`,
		`type Holder struct {`,
		`	Ptr    **User`,
		`	ReqPtr **http.Request`,
		`	Any    any`,
		`}`,
		`type OuterHolder struct{ H Holder }`,
		`func (h Holder) UseVal() { _ = h }`,
		`func useHolder(h Holder) { _ = h }`,
		`func useHolderPtr(h *Holder) { _ = h }`,
		`func usePtrPtr(p **User) { _ = p }`,
		`func useSlice(s []**User) { _ = s }`,
		`func useMap(m map[string]**User) { _ = m }`,
		`func drainChan(ch chan **User) { _ = ch }`,
		`func sinkAny(v any) { _ = v }`,
		`func getKey() string { return "k" }`,
		``,
		// 1. copy(dst, src) with unproven src kills non-nil (second guard Eligible);
		//    copy(dst, []*User{&User{}}) preserves hard non-nil (second guard Ineligible).
		`func CopyKillsOrPreservesBySrc(items, src []*User) {`,
		`	if items[0] == nil { // I:copy-first`,
		`		return`,
		`	}`,
		`	copy(items, src)`,
		`	if items[0] == nil { // E:copy-second`,
		`		return`,
		`	}`,
		`	_ = items[0].X`,
		`	copy(items, []*User{&User{}})`,
		`	if items[0] == nil { // I:copy-nonnil-second`,
		`		return`,
		`	}`,
		`	_ = items[0].X`,
		`}`,
		``,
		// 2. copy(dst, src) with unproven src marks post-use invalidated=true.
		`func CopyPostGuardInvalidated(items, src []*User) {`,
		`	if items[0] == nil { // E:copy-post`,
		`		return`,
		`	}`,
		`	copy(items, src)`,
		`	_ = items[0].X // U:copy-post`,
		`}`,
		``,
		// 3. append on non-fresh slice keeps proven non-nil on elements optimistically.
		`func AppendRetainsNonNil(items []*User) {`,
		`	if items[0] == nil { // I:append-first`,
		`		return`,
		`	}`,
		`	_ = append(items[:0], &User{})`,
		`	if items[0] == nil { // I:append-second`,
		`		return`,
		`	}`,
		`	_ = items[0].X`,
		`}`,
		``,
		// 4. copy(items, src) clears knownNil & localNilEvidence on trusted elements.
		`func CopyClearsZeroNilEvidence(src []*http.Request, n int) {`,
		`	items := make([]*http.Request, n)`,
		`	copy(items, src)`,
		`	if items[0] == nil { // I:copy-clears-zero`,
		`		return`,
		`	}`,
		`	_ = items[0].Method`,
		`	litItems := []*http.Request{nil}`,
		`	copy(litItems, src)`,
		`	if litItems[0] == nil { // I:copy-clears-known-nil`,
		`		return`,
		`	}`,
		`	_ = litItems[0].Method`,
		`}`,
		``,
		// 4b. copy(dst, src) propagates addrTargets from src to dst so useSlice(dst) invalidates!
		`func CopyPropagatesAddrHolders(u *User, dst []**User) {`,
		`	if u == nil { // E:copy-addr-prop`,
		`		return`,
		`	}`,
		`	src := []**User{&u}`,
		`	copy(dst, src)`,
		`	useSlice(dst)`,
		`	_ = u.X`,
		`}`,
		``,
		// 4c. Map, slice, and nested-struct composite literal field/element addrs.
		`func CompositeLitMapSliceNestedAddrs(u1, u2, u3 *User) {`,
		`	if u1 == nil { // E:comp-map-elem`,
		`		return`,
		`	}`,
		`	mp := map[string]**User{"k": &u1}`,
		`	usePtrPtr(mp["k"])`,
		`	_ = u1.X`,
		`	if u2 == nil { // E:comp-slice-elem`,
		`		return`,
		`	}`,
		`	sl := []**User{&u2}`,
		`	usePtrPtr(sl[0])`,
		`	_ = u2.X`,
		`	if u3 == nil { // E:comp-nested-struct`,
		`		return`,
		`	}`,
		`	oh := OuterHolder{H: Holder{Ptr: &u3}}`,
		`	usePtrPtr(oh.H.Ptr)`,
		`	_ = u3.X`,
		`}`,
		``,
		// 5. Contrast: clear(items) STILL invalidates proven non-nil facts.
		`func ClearStillInvalidates(items []*User) {`,
		`	if items[0] == nil { // E:clear-first`,
		`		return`,
		`	}`,
		`	clear(items)`,
		`	_ = items[0].X`,
		`}`,
		``,
		// 6. Escape-by-storage (h.Ptr = &u, Holder{Ptr: &u}, ch <- &u, ptrs[0] = &u, m[k] = &u, append, any(&u)):
		//    keeps non-nil facts AND invalidated=false!
		`func EscapeByStorageFieldNoCall(u *User, h Holder) {`,
		`	if u == nil { // E:esc-field`,
		`		return`,
		`	}`,
		`	h.Ptr = &u`,
		`	_ = u.X // U:esc-field`,
		`}`,
		``,
		`func EscapeByStorageFieldSecondGuardIneligible(u *User, h Holder) {`,
		`	if u == nil { // I:esc-field-first`,
		`		return`,
		`	}`,
		`	h.Ptr = &u`,
		`	if u == nil { // I:esc-field-second`,
		`		return`,
		`	}`,
		`	_ = u.X`,
		`}`,
		``,
		`func EscapeByStorageCompositeAndChanAndSliceAndMap(u1, u2, u3, u4, u5, u6 *User, ch chan **User, ptrs []**User, m map[string]**User, h Holder) {`,
		`	if u1 == nil { // E:esc-comp`,
		`		return`,
		`	}`,
		`	h1 := Holder{Ptr: &u1}`,
		`	_ = h1`,
		`	_ = u1.X // U:esc-comp`,
		`	if u2 == nil { // E:esc-chan`,
		`		return`,
		`	}`,
		`	ch <- &u2`,
		`	_ = u2.X // U:esc-chan`,
		`	if u3 == nil { // E:esc-slice`,
		`		return`,
		`	}`,
		`	ptrs[0] = &u3`,
		`	_ = u3.X // U:esc-slice`,
		`	if u4 == nil { // E:esc-map`,
		`		return`,
		`	}`,
		`	m[getKey()] = &u4`,
		`	_ = u4.X // U:esc-map`,
		`	if u5 == nil { // E:esc-append`,
		`		return`,
		`	}`,
		`	ptrs = append(ptrs, &u5)`,
		`	_ = u5.X // U:esc-append`,
		`	if u6 == nil { // E:esc-typeconv`,
		`		return`,
		`	}`,
		`	h.Any = any(&u6)`,
		`	_ = u6.X // U:esc-typeconv`,
		`}`,
		``,
		// 7. [R-DOWNGRADE] item 5: escape-by-storage clears zero-value localNilEvidence on trusted type.
		`func EscapeByStorageDowngradesTrustedNilEvidence(h Holder, ch chan **http.Request) {`,
		`	var r1 *http.Request`,
		`	h.ReqPtr = &r1`,
		`	if r1 == nil { // I:downgrade-field`,
		`		return`,
		`	}`,
		`	_ = r1.Method`,
		`	var r2 *http.Request`,
		`	_ = Holder{ReqPtr: &r2}`,
		`	if r2 == nil { // I:downgrade-comp`,
		`		return`,
		`	}`,
		`	_ = r2.Method`,
		`	var r3 *http.Request`,
		`	ch <- &r3`,
		`	if r3 == nil { // I:downgrade-chan`,
		`		return`,
		`	}`,
		`	_ = r3.Method`,
		`}`,
		``,
		// 8. Contrasts: subsequent call use(h), use(&h), h.UseVal(), *h.Ptr = nil,
		//    h := Holder{Ptr: &u}; use(h)/use(h.Ptr), sink(Holder{Ptr: &u}),
		//    mutate(&u), useSlice(ptrs), useMap(m), drainChan(ch) ALL invalidate u!
		`func EscapeThenCallInvalidates(u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11 *User, h Holder, ptrs []**User, m map[string]**User, ch chan **User) {`,
		`	if u1 == nil { // E:call-use-h`,
		`		return`,
		`	}`,
		`	h.Ptr = &u1`,
		`	useHolder(h)`,
		`	_ = u1.X`,
		`	if u2 == nil { // E:call-use-addr-h`,
		`		return`,
		`	}`,
		`	h.Ptr = &u2`,
		`	useHolderPtr(&h)`,
		`	_ = u2.X`,
		`	if u3 == nil { // E:call-val-method`,
		`		return`,
		`	}`,
		`	h.Ptr = &u3`,
		`	h.UseVal()`,
		`	_ = u3.X`,
		`	if u4 == nil { // E:star-write`,
		`		return`,
		`	}`,
		`	h.Ptr = &u4`,
		`	*h.Ptr = nil`,
		`	_ = u4.X`,
		`	if u5 == nil { // E:comp-then-use-h`,
		`		return`,
		`	}`,
		`	h5 := Holder{Ptr: &u5}`,
		`	useHolder(h5)`,
		`	_ = u5.X`,
		`	if u6 == nil { // E:comp-then-use-field`,
		`		return`,
		`	}`,
		`	h6 := Holder{Ptr: &u6}`,
		`	usePtrPtr(h6.Ptr)`,
		`	_ = u6.X`,
		`	if u7 == nil { // E:direct-sink-comp`,
		`		return`,
		`	}`,
		`	sinkAny(Holder{Ptr: &u7})`,
		`	_ = u7.X`,
		`	if u8 == nil { // E:direct-mutate`,
		`		return`,
		`	}`,
		`	usePtrPtr(&u8)`,
		`	_ = u8.X`,
		`	if u9 == nil { // E:slice-then-call`,
		`		return`,
		`	}`,
		`	ptrs[0] = &u9`,
		`	useSlice(ptrs)`,
		`	_ = u9.X`,
		`	if u10 == nil { // E:map-then-call`,
		`		return`,
		`	}`,
		`	m[getKey()] = &u10`,
		`	useMap(m)`,
		`	_ = u10.X`,
		`	if u11 == nil { // E:chan-then-call`,
		`		return`,
		`	}`,
		`	ch <- &u11`,
		`	drainChan(ch)`,
		`	_ = u11.X`,
		`}`,
		``,
		// 9. Forward pass: second guard after h.Ptr = &u; use(h) IS Eligible!
		`func ForwardPassEscapeThenCallSecondGuardEligible(u *User, h Holder) {`,
		`	if u == nil { // I:fwd-use-first`,
		`		return`,
		`	}`,
		`	h.Ptr = &u`,
		`	useHolder(h)`,
		`	if u == nil { // E:fwd-use-second`,
		`		return`,
		`	}`,
		`	_ = u.X`,
		`}`,
		``,
		// 10. Loop pass: h.Ptr = &u alone preserves non-nil; h.Ptr = &u; useHolder(h) invalidates!
		`func LoopEscapeStorageVsCall(u1, u2 *User, h Holder, cond bool) {`,
		`	if u1 == nil { // E:loop-esc-only`,
		`		return`,
		`	}`,
		`	for cond {`,
		`		h.Ptr = &u1`,
		`		_ = u1.X`,
		`	}`,
		`	if u2 == nil { // E:loop-esc-call`,
		`		return`,
		`	}`,
		`	for cond {`,
		`		h.Ptr = &u2`,
		`		useHolder(h)`,
		`		_ = u2.X`,
		`	}`,
		`}`,
	}
	src := strings.Join(lines, "\n") + "\n"
	writeTestFile(t, filepath.Join(dir, "copyescape.go"), src)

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

	// Verify guaranteed-non-nil copy/append and escape-by-storage second guards are Ineligible ("already guarded by dominating nil check").
	for _, m := range []string{"I:copy-nonnil-second", "I:append-second", "I:esc-field-second"} {
		ln := lineOf(m)
		if got := ineligByLine[ln]; got != "already guarded by dominating nil check" {
			t.Errorf("%s (line %d) reason = %q, want %q", m, ln, got, "already guarded by dominating nil check")
		}
	}
	// Verify unproven copy kills non-nil so the re-guard is Eligible!
	if _, ok := byLine[lineOf("E:copy-second")]; !ok {
		t.Errorf("E:copy-second expected Eligible; inelig=%q", ineligByLine[lineOf("E:copy-second")])
	}
	// Verify copy & escape-by-storage clear zero-value localNilEvidence on trusted *http.Request.
	for _, m := range []string{"I:copy-clears-zero", "I:copy-clears-known-nil", "I:downgrade-field", "I:downgrade-comp", "I:downgrade-chan"} {
		ln := lineOf(m)
		if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
			t.Errorf("%s (line %d) reason = %q, want %q", m, ln, got, "trusted type *net/http.Request")
		}
	}
	// Verify escape-by-storage guards stay Eligible with invalidated=false.
	for _, m := range []string{
		"E:esc-field", "E:esc-comp", "E:esc-chan",
		"E:esc-slice", "E:esc-map", "E:esc-append", "E:esc-typeconv", "E:loop-esc-only",
	} {
		ln := lineOf(m)
		gt, ok := byLine[ln]
		if !ok {
			t.Errorf("%s (line %d) expected Eligible; inelig=%q", m, ln, ineligByLine[ln])
			continue
		}
		if gt.allPostUsesInvalidated() {
			t.Errorf("%s (line %d) expected invalidated=false, got true (uses=%+v)", m, ln, gt.postUses)
		}
	}
	// Verify unproven copy, clear, & direct/holder-call contrasts set invalidated=true!
	for _, m := range []string{
		"E:copy-post", "E:clear-first", "E:copy-addr-prop", "E:comp-map-elem", "E:comp-slice-elem", "E:comp-nested-struct",
		"E:call-use-h", "E:call-use-addr-h", "E:call-val-method",
		"E:star-write", "E:comp-then-use-h", "E:comp-then-use-field",
		"E:direct-sink-comp", "E:direct-mutate", "E:slice-then-call",
		"E:map-then-call", "E:chan-then-call", "E:loop-esc-call",
	} {
		ln := lineOf(m)
		gt, ok := byLine[ln]
		if !ok {
			t.Errorf("%s (line %d) expected Eligible; inelig=%q", m, ln, ineligByLine[ln])
			continue
		}
		if !gt.allPostUsesInvalidated() {
			t.Errorf("%s (line %d) expected invalidated=true, got false (uses=%+v)", m, ln, gt.postUses)
		}
	}
	// Verify forward pass second guard after h.Ptr = &u; useHolder(h) IS Eligible!
	if _, ok := byLine[lineOf("E:fwd-use-second")]; !ok {
		t.Errorf("E:fwd-use-second expected Eligible; inelig=%q", ineligByLine[lineOf("E:fwd-use-second")])
	}

	// End-to-end BaselineConflict verification: a faulty analyzer that wrongly reports
	// `u.X` in `EscapeByStorageFieldNoCall` (line U:esc-field) on the unmodified baseline
	// MUST produce a BaselineConflict (NOT hide the guard as "already reported in baseline")!
	// By contrast, a baseline report on `u1.X` in `EscapeThenCallInvalidates` (after useHolder(h))
	// IS explained by invalidation -> "already reported in baseline", NOT BaselineConflict.
	t.Run("faulty baseline on escape-by-storage produces BaselineConflict", func(t *testing.T) {
		escDir := t.TempDir()
		writeTestFile(t, filepath.Join(escDir, "go.mod"), "module example.com/escconflict\n\ngo 1.25\n")
		escSrc := strings.Join([]string{
			`package escconflict`,
			``,
			`type User struct{ X int }`,
			`type Holder struct{ Ptr **User }`,
			`func useHolder(h Holder) { _ = h }`,
			``,
			`func FaultyBaselineStorage(u *User, h Holder) int {`,
			`	if u == nil {`, // line 8: Eligible, invalidated=false -> BaselineConflict!
			`		return 0`,
			`	}`,
			`	h.Ptr = &u`,
			`	return u.X`, // line 12: faulty baseline reports here
			`}`,
			``,
			`func ConformingBaselineAfterUse(u *User, h Holder) int {`,
			`	if u == nil {`, // line 16: invalidated=true -> "already reported in baseline" (NO conflict)
			`		return 0`,
			`	}`,
			`	h.Ptr = &u`,
			`	useHolder(h)`,
			`	return u.X`, // line 21: conforming baseline reports here
			`}`,
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(escDir, "esc.go"), escSrc)

		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_storage_oracle",
				Doc:  "reports u.X on line 12 and line 21 even in unmodified baseline",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							sel, ok := n.(*ast.SelectorExpr)
							if !ok || sel.Sel.Name != "X" {
								return true
							}
							line := pass.Fset.Position(sel.Pos()).Line
							if line == 12 || line == 21 {
								pass.Report(analysis.Diagnostic{
									Pos:      sel.Pos(),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `pointer "u" may be nil`,
								})
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(escDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.TotalGuards != 1 || rep.BaselineConflicts != 1 {
			t.Fatalf("TotalGuards=%d BaselineConflicts=%d, want 1, 1 (results=%+v inelig=%+v)",
				rep.TotalGuards, rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		if rep.Results[0].Site.Line != 8 || !rep.Results[0].BaselineConflict {
			t.Errorf("Results[0] = %+v, want Line=8 BaselineConflict=true", rep.Results[0])
		}
		if rep.Ineligible != 1 || rep.IneligibleByReason["already reported in baseline"] != 1 {
			t.Errorf("Ineligible=%d IneligibleByReason=%v, want 1 already reported in baseline",
				rep.Ineligible, rep.IneligibleByReason)
		}
	})
}
