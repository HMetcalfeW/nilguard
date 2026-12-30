package analyzer

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
	"golang.org/x/tools/go/cfg"
)

func expectedDiagCategory(msg string) string {
	if cat, ok := inferCategoryFromMessagePattern(msg); ok {
		return cat
	}
	return CategoryUnguardedPointer
}

func TestFlow2GoldenFixtures(t *testing.T) {
	testdata := analysistest.TestData()

	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run("flow2ok/"+mode, func(t *testing.T) {
			results := analysistest.Run(t, testdata, NewAnalyzer(Config{Strict: strict}), "flow2ok")
			if len(results) != 1 {
				t.Fatalf("got %d results, want 1", len(results))
			}
			if got := len(results[0].Diagnostics); got != 0 {
				t.Fatalf("flow2ok (%s): got %d diagnostics, want 0: %+v", mode, got, results[0].Diagnostics)
			}
		})
	}

	t.Run("flow2bad", func(t *testing.T) {
		results := analysistest.Run(t, testdata, NewAnalyzer(Config{Strict: true}), "flow2bad")
		if len(results) != 1 {
			t.Fatalf("got %d results, want 1", len(results))
		}
		for _, d := range results[0].Diagnostics {
			if want := expectedDiagCategory(d.Message); d.Category != want {
				t.Errorf("flow2bad (strict): diagnostic %q category = %q, want %q", d.Message, d.Category, want)
			}
		}
		defaultSnaps := assertDefaultSubsetOfStrict(t, results[0].Pass, results[0].Diagnostics)
		if len(defaultSnaps) == 0 {
			t.Fatal("flow2bad (default): expected default-mode diagnostics on local nil-evidence cases, got 0")
		}
	})

	t.Run("flow2strict/default", func(t *testing.T) {
		// Copy flow2strict without // want comments by running directly on a clean pass.
		results := analysistest.Run(t, testdata, NewAnalyzer(Config{Strict: true}), "flow2strict")
		if len(results) != 1 {
			t.Fatalf("got %d results, want 1", len(results))
		}
		if len(results[0].Diagnostics) == 0 {
			t.Fatal("flow2strict (strict): expected diagnostics, got 0")
		}
		for _, d := range results[0].Diagnostics {
			if want := expectedDiagCategory(d.Message); d.Category != want {
				t.Errorf("flow2strict (strict): diagnostic %q category = %q, want %q", d.Message, d.Category, want)
			}
		}

		// Verify 0 diagnostics in default mode on the exact same source.
		pass := results[0].Pass
		var defaultDiags []analysis.Diagnostic
		defaultPass := &analysis.Pass{
			Analyzer:  NewAnalyzer(DefaultConfig()),
			Fset:      pass.Fset,
			Files:     pass.Files,
			Pkg:       pass.Pkg,
			TypesInfo: pass.TypesInfo,
			ResultOf:  pass.ResultOf,
			Report: func(d analysis.Diagnostic) {
				defaultDiags = append(defaultDiags, d)
			},
		}
		if _, err := defaultPass.Analyzer.Run(defaultPass); err != nil {
			t.Fatalf("default run on flow2strict failed: %v", err)
		}
		if len(defaultDiags) != 0 {
			t.Fatalf("flow2strict (default): got %d diagnostics, want 0: %+v", len(defaultDiags), defaultDiags)
		}
	})
}

func TestFlow2Determinism(t *testing.T) {
	testdata := analysistest.TestData()
	for _, tc := range []struct {
		pkg    string
		strict bool
	}{
		{"flow2ok", false},
		{"flow2ok", true},
		{"flow2bad", true},
		{"flow2strict", true},
	} {
		name := tc.pkg + "/default"
		if tc.strict {
			name = tc.pkg + "/strict"
		}
		t.Run(name, func(t *testing.T) {
			var baseline, defaultBaseline []diagSnapshot
			for iter := range 5 {
				results := analysistest.Run(t, testdata, NewAnalyzer(Config{Strict: tc.strict}), tc.pkg)
				if len(results) != 1 {
					t.Fatalf("iter %d: got %d results, want 1", iter, len(results))
				}
				snap := snapshotDiagnostics(results[0])
				var defSnap []diagSnapshot
				if tc.pkg == "flow2bad" {
					defSnap = assertDefaultSubsetOfStrict(t, results[0].Pass, results[0].Diagnostics)
				}
				if iter == 0 {
					baseline = snap
					defaultBaseline = defSnap
					continue
				}
				if !slices.Equal(snap, baseline) {
					t.Fatalf("iter %d: non-deterministic diagnostics:\ngot:  %+v\nwant: %+v", iter, snap, baseline)
				}
				if tc.pkg == "flow2bad" && !slices.Equal(defSnap, defaultBaseline) {
					t.Fatalf("iter %d: non-deterministic default diagnostics:\ngot:  %+v\nwant: %+v", iter, defSnap, defaultBaseline)
				}
			}
		})
	}
}

func TestFlow2Go121VsGo122LoopHeaderClosureCapture(t *testing.T) {
	src := `package loopver

type Item struct{ X int }

func loopRangeCapture(items []*Item) {
	for _, v := range items {
		if v == nil {
			continue
		}
		go func() {
			_ = v.X
		}()
	}
}

func loopInitCapture(head *Item, next func(*Item) *Item) {
	for v := head; v != nil; v = next(v) {
		go func() {
			_ = v.X
		}()
	}
}
`
	runWithGoVersion := func(t *testing.T, goVer string) []analysis.Diagnostic {
		t.Helper()
		fset := token.NewFileSet()
		af, err := parser.ParseFile(fset, "loopver.go", src, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse: %v", err)
		}
		files := []*ast.File{af}
		info := &types.Info{
			Types:        make(map[ast.Expr]types.TypeAndValue),
			Defs:         make(map[*ast.Ident]types.Object),
			Uses:         make(map[*ast.Ident]types.Object),
			Implicits:    make(map[ast.Node]types.Object),
			Selections:   make(map[*ast.SelectorExpr]*types.Selection),
			FileVersions: make(map[*ast.File]string),
		}
		conf := &types.Config{GoVersion: goVer}
		pkg, err := conf.Check("loopver", fset, files, info)
		if err != nil {
			t.Fatalf("type-check (%s): %v", goVer, err)
		}
		a := NewAnalyzer(DefaultConfig())
		var diags []analysis.Diagnostic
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
				diags = append(diags, d)
			},
		}
		if _, err := a.Run(pass); err != nil {
			t.Fatalf("Run (%s): %v", goVer, err)
		}
		return diags
	}

	if got := runWithGoVersion(t, "go1.22"); len(got) != 0 {
		t.Fatalf("go1.22 loop-header capture: got %d diags, want 0: %+v", len(got), got)
	}
	// In go1.21, loop-header `v` is shared across iterations and reassigned by the loop back-edge.
	if got := runWithGoVersion(t, "go1.21"); len(got) == 0 {
		t.Fatalf("go1.21 loop-header capture: expected diagnostics for shared loop-header var, got 0")
	}
}

func TestFlow2LatticeUnits(t *testing.T) {
	ptrType := types.NewPointer(types.Typ[types.Int])
	vA := types.NewVar(token.NoPos, nil, "a", ptrType)
	vB := types.NewVar(token.NoPos, nil, "b", ptrType)
	vOk := types.NewVar(token.NoPos, nil, "ok", types.Typ[types.Bool])
	vOk2 := types.NewVar(token.NoPos, nil, "ok2", types.Typ[types.Bool])

	// 1. pathTable edge cases: out-of-range IDs, displayOf, remapPath, objOf/rootOf.
	pt1 := newPathTable()
	idA := pt1.internVar(vA)
	idB := pt1.internVar(vB)
	if pt1.displayOf(idA) != "a" || pt1.displayOf(99) != "" {
		t.Fatalf("unexpected displayOf: %q / %q", pt1.displayOf(idA), pt1.displayOf(99))
	}
	if pt1.objOf(99) != nil || pt1.rootOf(99) != nil || pt1.pathOf(99).root != nil {
		t.Fatal("expected nil/zero for out-of-range pathID")
	}
	pt2 := newPathTable()
	if _, ok := pt2.remapPath(pt1, idA, false); ok {
		t.Fatal("remapPath(internMissing=false) should return false for absent path")
	}
	if got, ok := pt2.remapPath(pt1, idA, true); !ok || pt2.objOf(got) != vA {
		t.Fatalf("remapPath(internMissing=true) failed: got=%d ok=%v", got, ok)
	}
	if _, ok := pt2.remapPath(pt1, 99, true); ok {
		t.Fatal("remapPath out-of-range should return false")
	}
	_ = idB

	// 2. errorsAsSubRestore & errorsAsRestore lattice operations (hardProjection,
	// clamp, demote, clearKnownNil, clearPolicyTrusted, clearTargets, apply).
	subHard := errorsAsSubRestore{hardProvenNonNil: true, priorNilCheck: true}
	subKN := errorsAsSubRestore{knownNil: true, transferredPriorCheck: true}
	subPT := errorsAsSubRestore{policyTrusted: true, postReportNonNil: true}
	if !subHard.hardProjection().hardProvenNonNil || subHard.hardProjection().priorNilCheck {
		t.Fatalf("unexpected subHard.hardProjection: %+v", subHard.hardProjection())
	}
	if !subKN.hardProjection().knownNil || !subPT.hardProjection().isEmpty() {
		t.Fatalf("unexpected subKN/subPT hardProjection: %+v / %+v", subKN.hardProjection(), subPT.hardProjection())
	}

	r1 := errorsAsRestore{
		target:           0,
		hardProvenNonNil: true,
		subPaths:         map[pathID]errorsAsSubRestore{1: subHard, 2: subKN, 3: subPT},
		savedAliases:     aliasMap{makeAliasPair(0, 4): linkU},
	}
	rHP := r1.hardProjection()
	if !rHP.hardProvenNonNil || len(rHP.subPaths) != 2 || len(rHP.savedAliases) != 1 {
		t.Fatalf("unexpected errorsAsRestore.hardProjection: %+v", rHP)
	}
	m := map[types.Object]errorsAsRestore{
		vOk:  r1.clone(),
		vOk2: {target: 5, knownNil: true, subPaths: map[pathID]errorsAsSubRestore{6: subKN, 7: subPT}},
	}
	demoteErrorsAsRestoreTargets(&m, singleBit(1), true)
	if m[vOk].subPaths[1].hardProvenNonNil {
		t.Fatalf("hard demote should clear hardProvenNonNil on subPath 1: %+v", m[vOk].subPaths)
	}
	demoteErrorsAsRestoreTargets(&m, singleBit(0), false)
	if m[vOk].hardProvenNonNil || !m[vOk].policyTrusted {
		t.Fatalf("soft demote should demote target 0 to policyTrusted: %+v", m[vOk])
	}
	clearKnownNilInErrorsAsRestores(&m, 2)
	if _, exists := m[vOk].subPaths[2]; exists && m[vOk].subPaths[2].knownNil {
		t.Fatalf("clearKnownNilInErrorsAsRestores did not clear subPath 2: %+v", m[vOk].subPaths)
	}
	clearPolicyTrustedInErrorsAsRestores(&m, 3)
	if m[vOk].subPaths[3].policyTrusted {
		t.Fatalf("clearPolicyTrustedInErrorsAsRestores did not clear subPath 3: %+v", m[vOk].subPaths)
	}
	var clearSet bitSet
	clearSet.set(4)
	clearSet.set(6)
	clearTargetsInErrorsAsRestores(m, clearSet)
	if len(m[vOk].savedAliases) != 0 {
		t.Fatalf("clearTargetsInErrorsAsRestores should drop alias touching 4: %+v", m[vOk].savedAliases)
	}
	// Apply errorsAsRestore with subPaths (hard, knownNil, policyTrusted, contradictions).
	st := flowState{reachable: true}
	st.applyErrorsAsRestore(r1, false)
	if !st.isHardProvenNonNil(0) || !st.isHardProvenNonNil(1) || !st.knownNil.has(2) || !st.policyTrusted.has(3) || len(st.aliases) != 1 {
		t.Fatalf("applyErrorsAsRestore failed: %+v", st)
	}
	stContra1 := flowState{reachable: true}
	stContra1.knownNil.set(1)
	stContra1.applyErrorsAsRestore(r1, false)
	if stContra1.reachable {
		t.Fatal("applyErrorsAsRestore should prune on hardProven subPath vs knownNil")
	}
	stContra2 := flowState{reachable: true}
	stContra2.setProvenNonNil(2)
	stContra2.applyErrorsAsRestore(r1, false)
	if stContra2.reachable {
		t.Fatal("applyErrorsAsRestore should prune on knownNil subPath vs hardProven")
	}

	// 3. containerFact & containerTable edge cases.
	ct1 := newContainerTable()
	ct2 := newContainerTable()
	if ct1.pathOf(99).root != nil {
		t.Fatal("expected zero path for out-of-range container ID")
	}
	cA := ct1.intern(bareVarPath(vA))
	cB := ct1.intern(bareVarPath(vB))
	var init01 bitSet
	init01.set(0)
	init01.set(1)
	fHard := containerFact{knownLen: 2, initConst: init01.clone()}
	fHard.promoteIfComplete()
	if !fHard.allElemsHard {
		t.Fatalf("promoteIfComplete hard failed: %+v", fHard)
	}
	fSoft := containerFact{knownLen: 2, softInitConst: init01.clone()}
	fSoft.promoteIfComplete()
	if !fSoft.allElemsSoft || fSoft.allElemsHard {
		t.Fatalf("promoteIfComplete soft failed: %+v", fSoft)
	}
	cm1 := containerStateMap{cA: fHard, cB: fSoft}
	cm2 := containerStateMap{cA: fSoft}
	mCM := meetContainerMaps(cm1, cm2)
	if !mCM[cA].allElemsSoft || mCM[cA].allElemsHard {
		t.Fatalf("meetContainerMaps(hard, soft) = %+v, want soft", mCM[cA])
	}
	hpCM := hardProjectContainers(cm1)
	if !hpCM[cA].allElemsHard || hpCM[cB].allElemsSoft || !hpCM[cB].softInitConst.isEmpty() || hpCM[cB].knownLen != 2 {
		t.Fatalf("hardProjectContainers = %+v", hpCM)
	}
	clampContainers(&cm1, hpCM)
	if !cm1[cB].allElemsSoft {
		t.Fatalf("clampContainers dropped soft container fact: %+v", cm1)
	}
	remapped := remapContainerMap(cm1, ct1, ct2, map[types.Object]bool{vB: true}, true)
	if len(remapped) != 1 {
		t.Fatalf("remapContainerMap with skipObjs = %+v, want len 1", remapped)
	}
}

func TestFlow2EdgeBranchesAndCoverage(t *testing.T) {
	files := map[string]string{
		"flow2edge/flow2edge.go": `package flow2edge

import (
	"errors"
	"io"
	"log"
	"sync"
)

type Item struct{ X int }
type User struct{ Name string }
type Req struct{ User *User }
type Srv struct {
	mu sync.Mutex
	m  map[string]*Item
}
type myStrErr string

func (e myStrErr) Error() string { return string(e) }

type MyPtrErr struct{ Msg string }

func (e *MyPtrErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func fill(_ []*Item)         {}
func lookupUser() *User      { return nil }
func lookupItem() *Item      { return nil }
func dial() (*Item, error)   { return &Item{}, nil }
func someErr() error         { return nil }

// Package-level address-take and package-level closure write disqualify unexported pkg vars.
var (
	addrTakenPkg = &Item{}
	addrHolder   = &addrTakenPkg
	closWritePkg = &Item{}
	closHolder   = func() { closWritePkg = nil }
	errPkgSent   = errors.New("pkg err")
)

func pkgVarDisqualifiedEdge() {
	_ = addrHolder
	_ = closHolder
	_ = addrTakenPkg.X // want "unguarded use of (pointer|non-stable expression) \"addrTakenPkg\""
	_ = closWritePkg.X // want "unguarded use of (pointer|non-stable expression) \"closWritePkg\""
}

func lenCompareMapProofVariants(m1, m2, m3, m4, m5, m6 map[string]int, k string) {
	if len(m1) == 0 {
		return
	}
	m1[k] = 1
	if len(m2) < 1 {
		return
	}
	m2[k] = 1
	if len(m3) <= 0 {
		return
	}
	m3[k] = 1
	if 0 != len(m4) {
		m4[k] = 1
	}
	if 1 <= len(m5) {
		m5[k] = 1
	}
	if 0 >= len(m6) {
		return
	}
	m6[k] = 1
}

func containerAppendResliceCopyAndRevokeEdge(items []*Item, n, k int, cond bool) {
	// Variadic append of two all-non-nil slices.
	a := []*Item{1: {}, 0: {}}
	b := make([]*Item, 0)
	b = append(b, &Item{})
	c := append(a, b...)
	for _, v := range c {
		_ = v.X
	}

	// new([2]*Item) and new([0]*Item).
	np0 := new([0]*Item)
	for _, v := range np0 {
		_ = v.X
	}
	np2 := new([2]*Item)
	_ = np2[0].X // want "unguarded use of (path|non-stable map lookup) \"np2\\[0\\]\""

	// Safe reslices: len(xs), len(xs)-1, xs[k:k], and unsafe reslice xs[:n].
	for _, v := range a[0:len(a)] {
		_ = v.X
	}
	for _, v := range a[0 : len(a)-1] {
		_ = v.X
	}
	for _, v := range a[k:k] {
		_ = v.X
	}
	un := a[:n]
	for _, v := range un {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}

	// copy(dst, nilSrc) and copy(dst, allNonNilSrc).
	dst1 := []*Item{{}}
	nilSrc := []*Item{nil}
	copy(dst1, nilSrc)
	for _, v := range dst1 {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}
	dst2 := []*Item{{}}
	copy(dst2, a)
	for _, v := range dst2 {
		_ = v.X
	}

	// Non-fresh append onto sub-slice affecting backing container.
	bak := []*Item{{}}
	_ = append(bak[:0], nil)
	for _, v := range bak {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}
	bak2 := []*Item{{}}
	_ = append(bak2[:0], &Item{})
	for _, v := range bak2 {
		_ = v.X
	}

	// revokeContainerSoftElemOnNilCheck: fill(xs) demotes to soft, then if xs[0] == nil revokes soft.
	sf := []*Item{{}}
	fill(sf)
	if sf[0] == nil {
		log.Print()
		_ = sf[0].X // want "unguarded (use of (pointer|path)|write to map) \"sf\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	_ = items
	_ = cond
}

func sharedStorageDemotedAndRangeDemotingEdge(s *Srv, req *Req, ch chan int, items []*Item) {
	// Demoted map link constant-key write: m2["a"] = nil preserves m["b"] and invalidates m["a"].
	if s != nil && s.m["a"] != nil && s.m["b"] != nil {
		m2 := s.m
		s.mu.Lock()
		m2["a"] = nil
		_ = s.m["b"].X
		_ = s.m["a"].X // want "unguarded (use of (pointer|path)|write to map) \"s\\.m\\[\\\\\"a\\\\\"\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Undemoted shared storage non-nil and unproven writes.
	if req != nil {
		r := req
		r.User = &User{}
		_ = req.User.Name
		r.User = lookupUser()
		_ = req.User.Name // want "unguarded use of (path|non-stable map lookup) \"req\\.User\""
	}

	// Range body with channel send/go (bodyHasDemotingOp).
	for i, v := range items {
		if v == nil {
			continue
		}
		go func() {}()
		ch <- i
		_ = items[i].X
	}
}

func namedDeferErrStatusAndDirectArgsEdge(mode int, ro []*Item, p *Item, cond bool) (res *Item, err error) {
	defer func() {
		if err == nil {
			_ = res.X
		}
	}()
	// Direct non-IIFE go/defer args covering container, &Item{}, nil, soft, blank, variadic.
	roLocal := []*Item{{}}
	softP, sErr := dial()
	if sErr == nil {
		go func(xs []*Item, a, b, c *Item, _ int) {
			for _, v := range xs {
				_ = v.X
			}
			_ = a.X
			_ = c.X
			if b != nil {
				_ = b.X
			}
		}(roLocal, &Item{}, nil, softP, 1)
		go func(_ ...*Item) {}(softP)
	}
	// Post-creation container mutations (clear, copy, delete, fill, sibling closure clear).
	xsClr := []*Item{{}}
	go func() {
		for _, v := range xsClr {
			_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
		}
	}()
	clear(xsClr)

	xsCpy := []*Item{{}}
	go func() {
		for _, v := range xsCpy {
			_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
		}
	}()
	copy(xsCpy, ro)

	xsFill := []*Item{{}}
	go func() {
		for _, v := range xsFill {
			_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
		}
	}()
	fill(xsFill)

	xsSib := []*Item{{}}
	go func() {
		for _, v := range xsSib {
			_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
		}
	}()
	go func() {
		clear(xsSib)
	}()

	var e1 error = io.EOF
	var e2 error
	_ = e2
	switch mode {
	case 1:
		err = myStrErr("val conv")
		return nil, err
	case 2:
		err = error(&MyPtrErr{Msg: "iface conv"})
		return nil, err
	case 3:
		err = e1
		return nil, err
	case 4:
		func() {
			err = errPkgSent
		}()
		return nil, err
	case 5:
		if cond {
			_, err = dial()
		}
		if err != nil {
			return nil, err
		}
		res = &Item{}
		return res, nil
	default:
		_ = p
		_ = someErr()
		res = &Item{}
		return res, nil
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "flow2edge")
}

func TestCarbonSlice1And2BothModesRegressions(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func True(_ TestingT, _ bool, _ ...any) bool  { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool { return true }
`,
		"carbonboth/carbonboth.go": `package carbonboth

import (
	"log"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
)

type T struct{ X int }
type DB struct{ Host string }
type Inner struct{ DB *DB }
type Config struct{ Inner Inner }
type Resp struct {
	User  *T
	Items []*T
}
type Box struct {
	Ptr   *T
	Items []*T
}
type MyMap map[string]*T

func (*MyMap) Reset() {}

type Client struct {
	sync.Mutex
	items []*T
}

type S struct{ F *int }
type SPtr *S

type AliasPtr = *T
type AliasMap = map[string]*T
type AliasSlice = []*T
type AliasErr = error
type AliasBool = bool

type Holder struct {
	mu    sync.Mutex
	conn  *T
	ptr   *MapHolder
	items []*T
}

type MapHolder struct {
	m map[string]int
}

func (*Holder) reset()          {}
func (*Holder) resetBool() bool { return true }

type Registry struct{ fn func() }

func (r *Registry) Register(fn func()) {
	if r != nil {
		r.fn = fn
	}
}

func (r *Registry) Trigger() {
	if r != nil && r.fn != nil {
		r.fn()
	}
}

func fill(_ []*T)                         {}
func lookupT() *T                         { return nil }
func dial() (*T, error)                   { return &T{}, nil }
func dialAlias() (AliasPtr, AliasErr)     { return &T{}, nil }
func mutatePtr(_ **T)                     {}
func mutateBool(_ **T) bool               { return true }
func killMapHolderRetInt(_ **MapHolder) int { return 1 }
func useInt(_ int) bool                   { return true }
func sideEffectInt() int                  { return 1 }

// Item 1: meetContainerFacts vacuous knownLen == 0 join + append.
func item1MeetEmptyAndPartialSlice(c bool) int {
	var xs []*T
	if c {
		xs = []*T{&T{}, nil}
	}
	xs = append(xs, nil)
	return xs[0].X // want "unguarded use of (path|non-stable map lookup) \"xs\\[0\\]\""
}

// Item 2: clear(xs[:1]), clear(empty)+append, and direct self-append inBounds.
func item2ClearAndDirectSelfAppendInBounds(h *Holder, other *T, i int) {
	xs1 := []*T{&T{}}
	clear(xs1[:1])
	_ = xs1[0].X // want "unguarded use of (path|non-stable map lookup) \"xs1\\[0\\]\""

	var xs2 []*T
	clear(xs2)
	xs2 = append(xs2, &T{})
	if xs2[0] != nil {
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}

	// Positive inBounds: unescaped local xs3[i] guarded before log.Print() + direct self-append preserves nonNil.
	xs3 := []*T{&T{}}
	if xs3[i] != nil {
		log.Print()
		xs3 = append(xs3, nil)
		_ = xs3[i].X
	}

	// Negative !inBounds: non-unescaped header h.items loses inBounds across NonTargetingOp,
	// so subsequent direct self-append(..., nil) weak-updates h.items[i]!
	if h != nil && h.items[i] != nil {
		h.mu.Lock()
		h.items = append(h.items, nil)
		_ = h.items[i].X // want "unguarded (use of (pointer|path)|write to map) \"h\\.items\\[i\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

// Item 3 (both-modes part): *(*int)(nil) and (map[string]int)(nil)["a"] = 1.
func item3TypedNilPtrAndMapConv() {
	_ = *(*int)(nil) // want "unguarded use of (pointer|non-stable expression) \"\\(\\*int\\)\\(nil\\)\""
	(map[string]int)(nil)["a"] = 1 // want "unguarded write to map \"\\(map\\[string\\]int\\)\\(nil\\)\""
}

// Item 4 (both-modes part): promoted c.Lock() does NOT target sibling c.items.
func item4PromotedMutexLockPreservesItems() int {
	c := &Client{items: []*T{&T{}}}
	c.Lock()
	defer c.Unlock()
	return c.items[0].X
}

// Item 5: copy(xs[:1], []*T{nil}), copy clearing knownNil, and derivedBacking copy.
func item5BuiltinCopyPartialKnownNilAndBacking(other *T) {
	xs := []*T{&T{}, &T{}}
	copy(xs[:1], []*T{nil})
	_ = xs[0].X // want "unguarded use of (path|non-stable map lookup) \"xs\\[0\\]\""

	kn := []*T{nil}
	good := []*T{&T{}}
	copy(kn, good)
	if kn[0] != nil {
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}

	orig := []*T{&T{}}
	sub := orig[:]
	copy(sub, []*T{nil})
	_ = orig[0].X // want "unguarded use of (path|non-stable map lookup) \"orig\\[0\\]\""
}

// Item 6: Phase-0 [R-ADDR] range box rebasing, 2D subslice derivedBacking, (*[N]*T)(s), var b = a.
func item6Phase0BackingAndRebase() {
	boxes := []Box{{Items: []*T{&T{}}}}
	for _, b := range boxes {
		b.Items[0] = nil
	}
	_ = boxes[0].Items[0].X // want "unguarded use of (path|non-stable map lookup) \"boxes\\[0\\]\\.Items\\[0\\]\""

	boxes2 := []Box{{Items: []*T{&T{}}}}
	subBoxes := boxes2[:]
	for _, b := range subBoxes {
		b.Items[0] = nil
	}
	_ = boxes2[0].Items[0].X // want "unguarded use of (path|non-stable map lookup) \"boxes2\\[0\\]\\.Items\\[0\\]\""

	grid := [][]*T{{&T{}}, {&T{}}}
	sub := grid[1:]
	sub[0][0] = nil
	_ = grid[1][0].X // want "unguarded use of (path|non-stable map lookup) \"grid\\[1\\]\\[0\\]\""

	s := []*T{&T{}, &T{}}
	ap := (*[2]*T)(s)
	ap[0] = nil
	_ = s[0].X // want "unguarded use of (path|non-stable map lookup) \"s\\[0\\]\""

	a := []*T{&T{}}
	var b = a
	b[0] = nil
	_ = a[0].X // want "unguarded use of (path|non-stable map lookup) \"a\\[0\\]\""

	// Row 4a unwrap of arr[:] demotes allElemsHard -> allElemsSoft so nil check is reachable.
	arr := [2]*T{&T{}, &T{}}
	fill(arr[:])
	if arr[0] == nil {
		log.Print()
		_ = arr[0].X // want "unguarded (use of (pointer|path)|write to map) \"arr\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

// Item 7: applyFieldAliasingInvalidation with address-taken intermediate value struct (F2-15).
func item7FieldAliasingInvalidation() string {
	var c1, c2 Config
	c1.Inner.DB = &DB{}
	c2.Inner.DB = nil
	_ = c1.Inner.DB.Host

	var good Config
	good.Inner.DB = &DB{}
	q := &good.Inner
	q.DB = nil
	return good.Inner.DB.Host // want "unguarded use of (path|non-stable map lookup) \"good\\.Inner\\.DB\""
}

// Item 8: applyRangeCopyAlias suppression on (&m).Reset() and aliased value-array mutation.
func item8RangeCopyAliasSuppression() {
	m := MyMap{"a": &T{}}
	for k, v := range m {
		if v == nil {
			continue
		}
		m.Reset()
		_ = m[k].X // want "unguarded use of (path|non-stable map lookup) \"m\\[k\\]\""
	}

	arr := [2]*T{&T{}, &T{}}
	sub := arr[:]
	for i, v := range arr {
		if v == nil {
			continue
		}
		sub[i] = nil
		_ = arr[i].X // want "unguarded use of (path|non-stable map lookup) \"arr\\[i\\]\""
	}
}

// Item 9: derefType defined pointer type (*x = S{}; return *x.F) and Go type aliases.
func item9DefinedPtrDerefAndTypeAliases(x SPtr, am AliasMap) int {
	p, err := dialAlias()
	var ok AliasBool = err == nil
	if ok {
		_ = p.X
	}
	var xs AliasSlice = AliasSlice{&T{}}
	_ = xs[0].X
	if am != nil && am["k"] != nil {
		_ = am["k"].X
	}
	if x != nil {
		*x = S{}
		return *x.F // want "unguarded use of (path|non-stable map lookup) \"x\\.F\""
	}
	return 0
}

// Item 10: (*[N]*T)(nil) is NOT vacuously allElemsHard; [N]*T(slice) convertContainerFact.
func item10ArrayPtrNilAndArrayConv() {
	arr := [2]*T([]*T{&T{}, &T{}})
	_ = arr[0].X
	_ = arr[1].X

	apNil := (*[2]*T)(nil)
	for _, v := range apNil { // want "unguarded use of (pointer|non-stable expression) \"apNil\""
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}
}

// Item 11: shared-storage write re-adds alias & slice-header alias propagation / break on append.
func item11PrefixAndSliceHeaderAliases(req *Resp, items []*T) {
	if req != nil {
		r := req
		r.User = lookupT()
		if r.User != nil {
			_ = req.User.X
		}
	}

	ys := items
	if ys[0] != nil {
		_ = items[0].X
	}
	ys = append(ys, &T{})
	if ys[1] != nil {
		_ = items[1].X // want "unguarded use of (path|non-stable map lookup) \"items\\[1\\]\""
	}
}

// Item 12: (*x).F / (*arrPtr)[0] in decomposePath, typed map[any]*T const keys, generic underlyingMapType.
type MapBaseConstraint interface{ ~map[string]*T }
type MapEmbedConstraint interface{ MapBaseConstraint }
type MapMixedConstraint interface {
	~map[string]*T | ~map[int]*T
}
type MapFloatConstraint interface{ ~map[float64]*T }

func item12GenericEmbedMap[M MapEmbedConstraint](m M, k string) {
	if m != nil && m[k] != nil {
		_ = m[k].X
	}
}

func item12GenericMixedAndFloat[M1 MapMixedConstraint, M2 MapFloatConstraint](m1 M1, m2 M2) {
	_ = m1
	if m2 != nil {
		_ = m2[1.5].X // want "unguarded use of (path|non-stable map lookup) \"m2\\[3/2\\]\""
	}
}

func item12StarDecomposeAndAnyMapConstKeys(x *S, arrPtr *[2]*T) {
	if x != nil {
		v := 7
		(*x).F = &v
		_ = *x.F
	}
	if arrPtr != nil {
		(*arrPtr)[0] = &T{X: 1}
		_ = arrPtr[0].X
	}

	m := map[any]*T{1: &T{X: 9}}
	delete(m, int64(1))
	_ = m[1].X
	delete(m, 1)
	_ = m[1].X // want "unguarded use of (path|non-stable map lookup) \"m\\[1\\]\""
}

// Item 13: seedZeroValueSubPaths on &Resp{} and new(Resp).
func item13NewStructAndOmittedSliceField(c bool) int {
	r1 := &Resp{}
	r1.Items = append(r1.Items, &T{X: 1})
	_ = r1.Items[0].X

	r2 := new(Resp)
	r2.Items = append(r2.Items, &T{X: 2})
	if c {
		return r2.User.X // want "unguarded use of (path|non-stable map lookup) \"r2\\.User\""
	}
	return r2.Items[0].X
}

// Item 15: non-IIFE closure compound/container/map/error writes & [R-COPY] Trigger (e).
func item15ClosureCompoundAndContainerWrites(idx int) {
	h := &Holder{conn: &T{}}
	killConn := func() { h.conn = nil }
	killConn()
	_ = h.conn.X // want "unguarded use of (path|non-stable map lookup) \"h\\.conn\""

	var box Box
	box.Ptr = &T{}
	reg := &Registry{}
	reg.Register(func() { box.Ptr = nil })
	reg.Trigger()
	_ = box.Ptr.X // want "unguarded use of (path|non-stable map lookup) \"box\\.Ptr\""

	m := map[string]*T{"a": &T{}}
	killMap := func() { m["a"] = nil }
	killMap()
	_ = m["a"].X // want "unguarded use of (path|non-stable map lookup) \"m\\[\\\\\"a\\\\\"\\]\""

	// Trigger (e): constant index write in closure invalidates slot 0 ONLY, preserving slot 1!
	xs := []*T{&T{}, &T{}}
	writeSlot0 := func() { xs[0] = nil }
	writeSlot0()
	_ = xs[1].X
	_ = xs[0].X // want "unguarded use of (path|non-stable map lookup) \"xs\\[0\\]\""

	// Non-constant index write in closure invalidates all slots.
	xs2 := []*T{&T{}, &T{}}
	writeVar := func() { xs2[idx] = nil }
	writeVar()
	_ = xs2[1].X // want "unguarded use of (path|non-stable map lookup) \"xs2\\[1\\]\""
}

// Item 16: restoreUnmutatedPolicyTrusted & restoreUnmutatedPostReportNonNil honor killedPaths
// across &&/||, bool assignment RHS, and testify assert.True / assert.NotNil calls.
func item16KilledPathsNotRestored(tb *testing.T, h *Holder, cond bool) {
	if h == nil {
		return
	}
	_ = h.conn.X // want "unguarded use of (path|non-stable map lookup) \"h\\.conn\""
	_ = cond && mutateBool(&h.conn)
	_ = h.conn.X // want "unguarded use of (path|non-stable map lookup) \"h\\.conn\""
	_ = assert.True(tb, cond, mutateBool(&h.conn))
	_ = h.conn.X // want "unguarded use of (path|non-stable map lookup) \"h\\.conn\""

	c, err := dial()
	if err == nil {
		h.conn = c
		ok := cond && mutateBool(&h.conn)
		_ = ok
		_ = h.conn.X // want "unguarded use of (path|non-stable map lookup) \"h\\.conn\""
	}
	c2, err2 := dial()
	if err2 == nil {
		h.conn = c2
		_ = assert.NotNil(tb, c2, mutateBool(&h.conn))
		_ = h.conn.X // want "unguarded use of (path|non-stable map lookup) \"h\\.conn\""
	}
}

// Item 17: callTargetsCompoundPath breaks [R-CHECK] kinds (b) and (c) (emits NG002, NOT NG004!).
func item17InterveningTargetingCallBreaksForwardAndSameExprCheck(h1, h2, h3 *Holder) {
	if h1 != nil {
		_ = h1.conn.X // want "unguarded use of (path|non-stable map lookup) \"h1\\.conn\""
		h1.reset()
		if h1.conn == nil {
			return
		}
	}
	if h2 != nil {
		_ = h2.conn.X // want "unguarded use of (path|non-stable map lookup) \"h2\\.conn\""
		mutatePtr(&h2.conn)
		if h2.conn == nil {
			return
		}
	}
	if h3 != nil {
		if useInt(h3.conn.X) && h3.resetBool() && h3.conn != nil { // want "unguarded use of (path|non-stable map lookup) \"h3\\.conn\""
			log.Print()
		}
	}
}

// Item 18: demoted bool-stored nil-check links & aliased allElemsSoft revocation.
func item18DemotedBoolNilCheckLinksAndAliasedSoftRevoke(h *Holder, other *T) {
	if h != nil {
		c, err := dial()
		if err == nil {
			h.conn = c
			missing := h.conn == nil
			h.mu.Lock()
			stillMissing := missing
			if stillMissing {
				_ = h.conn.X // want "unguarded (use of (pointer|path)|write to map) \"h\\.conn\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
				if h.conn != nil {
					_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
				}
			}
		}
	}

	xs := []*T{&T{}}
	fill(xs)
	p := xs[0]
	if p == nil {
		log.Print()
		_ = xs[0].X // want "unguarded (use of (pointer|path)|write to map) \"xs\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

// Item 19: container element copy (p := xs[0], p := ys[i+1], knownNil), v, ok := m[k] on all-non-nil map, err = dErr.
func item19ContainerElemCopyAllNonNilMapOkAndErrCopy(i int, k string, other *T) {
	xs := []*T{&T{}}
	p1 := xs[0]
	_ = p1.X

	ys := []*T{&T{}, &T{}}
	p2 := ys[i+1]
	_ = p2.X

	zs := make([]*T, 2)
	pNil := zs[0]
	if pNil != nil {
		// Dead branch because zs is allElemsKnownNil!
		_ = other.X
	}
	_ = pNil.X // want "unguarded (use of (pointer|path)|write to map) \"pNil\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	m := map[string]*T{"a": &T{}}
	if v, ok := m[k]; ok {
		_ = v.X
		_ = m[k].X
	}

	conn, dErr := dial()
	var err error
	err = dErr
	if err == nil {
		_ = conn.X
	}
}

// Item 20: applyRangeMapBodyProofs suppression & map proof alias propagation.
func item20MapProofAliasesAndRangeMapBodyWrites(m1, m2, m3, m4 map[string]int, mp map[string]*T, k string) {
	a1 := m1
	if len(m1) > 0 {
		a1[k] = 1
	}

	a2 := mp
	if mp[k] != nil {
		a2["other"] = &T{}
	}

	a3 := m2
	for range m2 {
		a3[k] = 1
	}

	for rk := range m3 {
		m3 = nil
		m3[rk] = 1 // want "unguarded write to map \"m3\""
	}

	for rk := range mp {
		mp["x"] = nil
		_ = mp[rk].X // want "unguarded use of (path|non-stable map lookup) \"mp\\[rk\\]\""
	}
	_ = m4
}

// Item 21: phased compound map assignment s.ptr.m[k] += f() suppresses cascade NG003
// and honors Phase-1 kills on LHS dereference in Phase 2.
func item21PhasedCompoundMapAssignCascade(h1, h2 *Holder) {
	if h1 != nil {
		h1.ptr.m["a"] += sideEffectInt() // want "unguarded use of (path|non-stable map lookup) \"h1\\.ptr\""
	}
	if h2 != nil && h2.ptr != nil && h2.ptr.m != nil {
		h2.ptr.m["a"] += killMapHolderRetInt(&h2.ptr) // want "unguarded (use of (pointer|path)|write to map) \"h2\\.ptr\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "carbonboth")
}

func TestCarbonSlice1And2StrictModeRegressions(t *testing.T) {
	files := map[string]string{
		"carbonstrict/carbonstrict.go": `package carbonstrict

import (
	"log"
	"unsafe"
)

type T struct{ X int }
type DB struct{ Host string }
type Cfg struct{ DB *DB }

func (*Cfg) Reset() {}

type MyMap map[string]int

func (*MyMap) Reset() {}

type Srv struct {
	m   MyMap
	cfg Cfg
}

type LocalPair struct {
	A *T
	B *T
}

func lookupT() *T     { return nil }
func mutatePtr(_ **T) {}

// Item 3 (strict-only non-stable conversions): *(*[0]byte)(s) and (*T)(unsafe.Pointer(p)).X.
func item3StrictNonStableConvs(s []byte, p *int) {
	_ = *(*[0]byte)(s) // want "unguarded use of (pointer|non-stable expression) \"\\(\\*\\[0\\]byte\\)\\(s\\)\""
	if p != nil {
		_ = (*T)(unsafe.Pointer(p)).X // want "unguarded use of (pointer|non-stable expression) \"\\(\\*T\\)\\(unsafe.Pointer\\(p\\)\\)\""
	}
}

// Item 4: mutate(&xs[0]), s.m.Reset(), s.cfg.Reset(), and items[0].Reset().
func item4AddrElemAndImplicitPtrRecv(s *Srv) {
	xs := []*T{&T{}, &T{}}
	sub := xs[:]
	mutatePtr(&xs[0])
	_ = xs[1].X
	_ = xs[0].X // want "unguarded use of (path|non-stable map lookup) \"xs\\[0\\]\""
	_ = sub[0].X // want "unguarded use of (path|non-stable map lookup) \"sub\\[0\\]\""

	items := []Cfg{{DB: &DB{}}}
	items[0].Reset()
	_ = items[0].DB.Host // want "unguarded use of (path|non-stable map lookup) \"items\\[0\\]\\.DB\""

	if s != nil {
		s.m = MyMap{}
		s.m.Reset()
		s.m["a"] = 1 // want "unguarded write to map \"s\\.m\""

		s.cfg.DB = &DB{}
		s.cfg.Reset()
		_ = s.cfg.DB.Host // want "unguarded use of (path|non-stable map lookup) \"s\\.cfg\\.DB\""
	}
}

// Item 6e & 15: closureMutatedFields field granularity & Trigger (e) constant slot soft write.
func item6eAnd15ClosureFieldGranularity(other, deadOther *T) {
	var lp1 LocalPair
	lp1.A = &T{}
	lp1.B = &T{}
	uninvoked := func() { lp1.A = lookupT() }
	_ = uninvoked
	log.Print()
	if lp1.A == nil {
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}
	if lp1.B == nil {
		// Dead branch: lp1.B is NOT closure-mutated so hardProvenNonNil survives log.Print()!
		_ = deadOther.X
	}

	var lp2 LocalPair
	lp2.A = &T{}
	lp2.B = &T{}
	fn := func() { lp2.A = lookupT() }
	go fn()
	log.Print()
	_ = lp2.B.X
	_ = lp2.A.X // want "unguarded use of (path|non-stable map lookup) \"lp2\\.A\""

	xs := []*T{&T{}, &T{}}
	writeSoft0 := func() { xs[0] = lookupT() }
	writeSoft0()
	_ = xs[1].X
	_ = xs[0].X // want "unguarded use of (path|non-stable map lookup) \"xs\\[0\\]\""
}
`,
	}
	runFlowPackage(t, files, "carbonstrict", Config{Strict: true})
}

func TestCarbonItem22NilSwitchAndSelectionGuards(t *testing.T) {
	// CaseClause mapped to nil *ast.SwitchStmt (sw == nil) in dispatchEdges and nodeHasNilCheck.
	vP := types.NewVar(token.NoPos, nil, "p", types.NewPointer(types.Typ[types.Int]))
	pPath := bareVarPath(vP)
	cc := &ast.CaseClause{List: []ast.Expr{ast.NewIdent("true")}}
	f := &funcFlow{
		info: &types.Info{
			Types:      make(map[ast.Expr]types.TypeAndValue),
			Defs:       make(map[*ast.Ident]types.Object),
			Uses:       make(map[*ast.Ident]types.Object),
			Selections: make(map[*ast.SelectorExpr]*types.Selection),
		},
		paths:            newPathTable(),
		containers:       newContainerTable(),
		mutVars:          newPathTable(),
		caseToSwitch:     map[*ast.CaseClause]*ast.SwitchStmt{cc: nil},
		caseToTypeSwitch: make(map[*ast.CaseClause]*ast.TypeSwitchStmt),
	}
	f.paths.internPath(pPath)
	blk := &cfg.Block{
		Live:  true,
		Nodes: []ast.Node{ast.NewIdent("true")},
		Succs: []*cfg.Block{
			{Live: true, Kind: cfg.KindSwitchCaseBody, Stmt: cc},
			{Live: true, Kind: cfg.KindSwitchNextCase},
		},
	}
	edges := f.dispatchEdges(blk, branchSwitch, flowState{reachable: true}, nil)
	if edges[0].reachable || edges[1].reachable {
		t.Fatalf("expected unreachable zero edges when sw == nil, got %+v", edges)
	}
	if f.nodeHasNilCheck(blk, 0, pPath) {
		t.Fatal("expected false for CaseClause with sw == nil in nodeHasNilCheck")
	}

	// Missing/nil *types.Selection entries in paths.go helpers must never panic.
	idX := ast.NewIdent("p")
	f.info.Uses[idX] = vP
	sel := &ast.SelectorExpr{X: idX, Sel: ast.NewIdent("F")}
	f.info.Selections[sel] = nil

	if _, st := decomposePath(f.info, sel); st != pathNonStable {
		t.Fatalf("decomposePath with nil selection = %v, want pathNonStable", st)
	}
	if _, _, _, _, ok := resolveSelectorKeyChain(f.info, sel); ok {
		t.Fatal("resolveSelectorKeyChain with nil selection should return false")
	}
	if d := exprSegmentDepth(f.info, sel); d != 0 {
		t.Fatalf("exprSegmentDepth with nil selection = %d, want 0", d)
	}
	if _, ok := selectorDerefSteps(f.info, sel, false); ok {
		t.Fatal("selectorDerefSteps with nil selection should return false")
	}
	if isDirectPtrMethodVal(f.info, sel) {
		t.Fatal("isDirectPtrMethodVal with nil selection should return false")
	}
}

func TestCarbonAdditionalBranchCoverage(t *testing.T) {
	files := map[string]string{
		"carboncov/carboncov.go": `package carboncov

import (
	"errors"
	"log"
	"sync"
)

type T struct{ X int }
type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

type ValMap map[string]*T

func (ValMap) Load() {}

type ValSlice []*T

func (ValSlice) Mut() {}

type SubHolder struct {
	Ptr   *T
	Items []*T
}

type Holder struct {
	mu    sync.Mutex
	sub   *SubHolder
	errP  *MyErr
	items []*T
	m     ValMap
	key   string
}

func (*SubHolder) Reset() {}

type Box struct {
	Ptr   *T
	Items []*T
}

func fill(_ []*T)         {}
func populate(_ ValMap)   {}
func mutatePtr(_ **T)     {}
func lookupT() *T         { return nil }

// 1. Closure compound mutations: local index sanitization, delete/clear map,
// slice aliases, derivedBacking, speculativeExternalAlias, *deref, errors.As,
// guaranteedNonNil writes.
func closureCompoundBranches(
	extS1, extS2 []*T,
	extM1, extM2 map[string]*T,
	h *Holder,
	err error,
	dynKey string,
	idx int,
) {
	// Closure with local index variable sanitizing compound path + rebuildMutPathCanon.
	boxes := []Box{{Ptr: &T{}}}
	fnLocalIdx := func() {
		localK := 0
		boxes[localK].Ptr = nil
		if h != nil {
			boxes[0].Items = nil
			_ = h.key
		}
	}
	fnLocalIdx()
	_ = boxes[0].Ptr.X // want "unguarded use of (path|non-stable map lookup) \"boxes\\[0\\]\\.Ptr\""

	// Closure delete(m, "a"), delete(m, dynKey), clear(m) with map alias & external speculative alias.
	m := map[string]*T{"a": &T{}, "b": &T{}}
	mAlias := m
	delConst := func() { delete(m, "a") }
	delConst()
	_ = m["b"].X
	_ = mAlias["a"].X // want "unguarded use of (path|non-stable map lookup) \"mAlias\\[\\\\\"a\\\\\"\\]\""

	delDyn := func() { delete(m, dynKey) }
	delDyn()
	_ = m["b"].X // want "unguarded use of (path|non-stable map lookup) \"m\\[\\\\\"b\\\\\"\\]\""

	m["b"] = &T{}
	clrMap := func() { clear(m) }
	clrMap()
	_ = m["b"].X // want "unguarded use of (path|non-stable map lookup) \"m\\[\\\\\"b\\\\\"\\]\""

	if extM1["a"] != nil && extM2["a"] != nil {
		fnExtMap := func() {
			extM1["a"] = &T{}
			delete(extM1, "a")
		}
		fnExtMap()
		_ = extM2["a"].X
		delete(extM1, "a")
		clear(extM1)
		_ = extM2["a"].X
	}

	// Closure guaranteed-non-nil slice/map writes with sliceAliases, derivedBacking, speculativeExternalAlias.
	xs := []*T{&T{}, &T{}}
	ys := xs
	sub := xs[:]
	fnNonNil := func() {
		xs[0] = &T{}
		xs[idx] = &T{}
	}
	fnNonNil()
	_ = ys[0].X
	_ = sub[0].X

	if len(extS1) > 0 && len(extS2) > 0 && extS1[0] != nil && extS2[0] != nil {
		fnExtSlice := func() {
			extS1[0] = &T{}
			_ = append(extS1[:0], &T{})
			copy(extS1, xs)
		}
		fnExtSlice()
		if extS2[0] == nil {
			log.Print()
			_ = extS2[0].X // want "unguarded (use of (pointer|path)|write to map) \"extS2\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}
	}

	// Closure *deref sentinel (h.sub.Reset()) and errors.As(&h.errP).
	if h != nil && h.sub != nil {
		h.sub.Ptr = &T{}
		h.sub.Items = []*T{&T{}}
		h.errP = &MyErr{Msg: "ok"}
		fnDerefAndEA := func() {
			if h != nil && h.sub != nil {
				h.sub.Reset()
				_ = errors.As(err, &h.errP)
			}
		}
		fnDerefAndEA()
		_ = h.errP.Msg // want "unguarded use of (path|non-stable map lookup) \"h\\.errP\""
		_ = h.sub.Ptr.X // want "unguarded use of (path|non-stable map lookup) \"h\\.sub\\.Ptr\""
	}
}

// 2. callTargetsCompoundPath branches: delete, clear, copy, non-fresh append,
// map value receiver, slice value receiver, errors.As(&sub), &xs[0].
func interveningTargetingCallsBreakChecks(h *Holder, err error, k string) {
	m1 := ValMap{"a": &T{}}
	_ = m1[k].X // want "unguarded use of (path|non-stable map lookup) \"m1\\[k\\]\""
	delete(m1, "a")
	if m1[k] == nil {
		log.Print()
	}

	m2 := ValMap{"a": &T{}}
	_ = m2[k].X // want "unguarded use of (path|non-stable map lookup) \"m2\\[k\\]\""
	clear(m2)
	if m2[k] == nil {
		log.Print()
	}

	m3 := ValMap{"a": &T{}}
	_ = m3[k].X // want "unguarded use of (path|non-stable map lookup) \"m3\\[k\\]\""
	m3.Load()
	if m3[k] == nil {
		log.Print()
	}

	xs1 := make(ValSlice, 1)
	_ = xs1[0].X // want "unguarded use of (path|non-stable map lookup) \"xs1\\[0\\]\""
	clear(xs1)
	if xs1[0] == nil {
		log.Print()
	}

	xs2 := make(ValSlice, 1)
	_ = xs2[0].X // want "unguarded use of (path|non-stable map lookup) \"xs2\\[0\\]\""
	copy(xs2, []*T{nil})
	if xs2[0] == nil {
		log.Print()
	}

	xs3 := make(ValSlice, 1)
	sub3 := xs3[:]
	_ = sub3[0].X // want "unguarded use of (path|non-stable map lookup) \"sub3\\[0\\]\""
	_ = append(xs3[:0], nil)
	if sub3[0] == nil {
		log.Print()
	}

	xs4 := make(ValSlice, 1)
	_ = xs4[0].X // want "unguarded use of (path|non-stable map lookup) \"xs4\\[0\\]\""
	xs4.Mut()
	if xs4[0] == nil {
		log.Print()
	}

	xs5 := make([]*T, 1)
	_ = xs5[0].X // want "unguarded use of (path|non-stable map lookup) \"xs5\\[0\\]\""
	ValSlice(xs5).Mut()
	if xs5[0] == nil {
		log.Print()
	}

	xs6 := make([]*T, 1)
	_ = xs6[0].X // want "unguarded use of (path|non-stable map lookup) \"xs6\\[0\\]\""
	mutatePtr(&xs6[0])
	if xs6[0] == nil {
		log.Print()
	}

	if h != nil {
		_ = h.errP.Msg // want "unguarded use of (path|non-stable map lookup) \"h\\.errP\""
		_ = errors.As(err, &h.errP)
		if h.errP == nil {
			log.Print()
		}
	}
}

// 3. Container literals, fresh append bases, demoted sliceAliases, map range body mutations,
// and value-array range mutations.
func containerFreshAppendAndRangeBranches(
	h *Holder,
	chMap chan ValMap,
	m1, m2, m3 ValMap,
	mInt map[string]int,
	n int,
) {
	// Keyed composite literal, partial array literal, &CompositeLit, fresh append bases.
	keyed := []*T{1: &T{}, 0: &T{}}
	_ = keyed[0].X
	partialArr := [2]*T{0: &T{}}
	_ = partialArr[0].X
	_ = partialArr[1].X // want "unguarded use of (path|non-stable map lookup) \"partialArr\\[1\\]\""

	ptrArrLit := &[2]*T{&T{}, &T{}}
	_ = ptrArrLit[0].X

	// Provably fresh append bases do NOT invalidate backing containers!
	base := []*T{&T{}, &T{}}
	_ = append(([]*T)(nil), nil)
	_ = append([]*T{&T{}}, nil)
	_ = append(make([]*T, 1), nil)
	_ = append(make([]*T, 1, 1), nil)
	_ = append(base[:1:1], nil)
	if n == 1 {
		_ = append(base[:n:n], nil)
	}
	_ = base[0].X

	// Demoted sliceAliases (isDemoted()): write and &elem through demoted slice header alias.
	if h != nil && len(h.items) > 1 && h.items[0] != nil && h.items[1] != nil {
		aliasItems := h.items
		h.mu.Lock()
		aliasItems[0] = nil
		mutatePtr(&aliasItems[1])
		_ = h.items[0].X // want "unguarded (use of (pointer|path)|write to map) \"h\\.items\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		_ = h.items[1].X // want "unguarded (use of (pointer|path)|write to map) \"h\\.items\\[1\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Map range body mutations: select comm, *pm = nil, populate(m), m.Load(), mInt[k]++.
	for rk := range m1 {
		select {
		case m1 = <-chMap:
		default:
		}
		m1[rk] = &T{} // want "unguarded write to map \"m1\""
	}
	pm2 := &m2
	for rk := range m2 {
		*pm2 = nil
		m2[rk] = &T{} // want "unguarded write to map \"m2\""
	}
	for rk := range m3 {
		populate(m3)
		_ = m3[rk].X // want "unguarded use of (path|non-stable map lookup) \"m3\\[rk\\]\""
	}
	for rk := range mInt {
		mInt[rk]++
	}

	// Value-array range body mutations: &arr[0], clear(arr[:]), copy(arr[:], ...), fill(arr[:]).
	arr1 := [2]*T{&T{}, &T{}}
	for i, v := range arr1 {
		if v == nil {
			continue
		}
		mutatePtr(&arr1[0])
		_ = arr1[i].X // want "unguarded use of (path|non-stable map lookup) \"arr1\\[i\\]\""
	}
	arr2 := [2]*T{&T{}, &T{}}
	for i, v := range arr2 {
		if v == nil {
			continue
		}
		clear(arr2[:])
		_ = arr2[i].X // want "unguarded use of (path|non-stable map lookup) \"arr2\\[i\\]\""
	}
	arr3 := [2]*T{&T{}, &T{}}
	for i, v := range arr3 {
		if v == nil {
			continue
		}
		copy(arr3[:], []*T{nil})
		_ = arr3[i].X // want "unguarded use of (path|non-stable map lookup) \"arr3\\[i\\]\""
	}
	arr4 := [2]*T{&T{}, &T{}}
	for i, v := range arr4 {
		if v == nil {
			continue
		}
		fill(arr4[:])
		log.Print()
		_ = arr4[i].X
	}

	// 4. Closure map writes with derivedBacking, live map aliases, speculativeExternalAlias,
	// and closure compound field writes with aliased struct pointer prefixes.
	mBase := ValMap{"a": &T{}}
	var mDerived ValMap
	mDerived = mBase
	if n > 0 {
		mDerived = ValMap{"a": &T{}}
	}
	mLive := mBase
	if mDerived["a"] != nil && mLive["a"] != nil {
		writeMapNonNil := func() {
			mBase["a"] = &T{}
		}
		writeMapNonNil()
		_ = mDerived["a"].X
		_ = mLive["a"].X
	}

	if h != nil {
		hAlias := h
		h.sub = &SubHolder{Ptr: &T{}, Items: []*T{&T{}}}
		writeSub := func() {
			if h != nil {
				h.sub = &SubHolder{}
			}
		}
		writeSub()
		_ = hAlias.sub.Items
		_ = hAlias.sub.Ptr.X // want "unguarded use of (path|non-stable map lookup) \"hAlias\\.sub\\.Ptr\""
	}

	// 5. Direct clear/delete/populate with map aliases, derivedBacking, and evalContainerExprFact literals.
	mClr := ValMap{"a": &T{}}
	mClrAlias := mClr
	var mClrDerived ValMap
	mClrDerived = mClr
	populate(mClr)
	_ = mClrDerived
	clear(mClr)
	_ = mClrAlias["a"].X // want "unguarded use of (path|non-stable map lookup) \"mClrAlias\\[\\\\\"a\\\\\"\\]\""

	// evalContainerExprFact on keyed slice literal in copy/append & map composite lit in comma-ok.
	dst := make([]*T, 2)
	copy(dst, []*T{1: &T{}, 0: lookupT()})
	_ = append(dst, []*T{0: &T{}}...)
	if v, ok := (map[string]*T{"a": &T{}})["a"]; ok {
		_ = v.X
	}

	// Range over map where body rebinds map via nested range over channel or calls m.Load() / writes via alias.
	var mRangeRebind ValMap
	for rk := range mRangeRebind {
		for mRangeRebind = range chMap {
		}
		mRangeRebind[rk] = &T{} // want "unguarded write to map \"mRangeRebind\""
	}
	mRangeLoad := ValMap{"a": &T{}}
	for rk := range mRangeLoad {
		mRangeLoad.Load()
		_ = mRangeLoad[rk].X // want "unguarded use of (path|non-stable map lookup) \"mRangeLoad\\[rk\\]\""
	}
	mRangeAlias := ValMap{"a": &T{}}
	mRangeAlias2 := mRangeAlias
	for rk := range mRangeAlias {
		mRangeAlias2["x"] = nil
		_ = mRangeAlias[rk].X // want "unguarded use of (path|non-stable map lookup) \"mRangeAlias\\[rk\\]\""
	}

	// Whole-array assignment through pointer (*arrPtr = ...), shared-storage conversion
	// element writes (ValSlice(xs)[0] = nil, ValSlice(xs)[n+1] = nil), and non-stable soft/knownNil elem copy.
	arrBox := &[2]*T{nil, nil}
	*arrBox = [2]*T{&T{}, &T{}}
	_ = arrBox[0].X

	convS := []*T{&T{}, &T{}}
	ValSlice(convS)[0] = nil
	_ = convS[1].X
	ValSlice(convS)[n+1] = nil
	_ = convS[1].X // want "unguarded use of (path|non-stable map lookup) \"convS\\[1\\]\""

	softS := []*T{&T{}, &T{}}
	fill(softS)
	pSoft := softS[n+1]
	_ = pSoft.X

	zeroS := make([]*T, 2)
	pZero := zeroS[n+1]
	_ = pZero.X // want "unguarded use of (pointer|non-stable expression) \"pZero\""
}
`,
	}
	runFlowPackageBothModes(t, files, "carboncov")
}

// TestAstraFlow2CrashRegressions verifies fixes for the three crash-reproduced
// Astra review findings:
//  1. killPathPrefix and killVar clear stale state.containers entries on prefix,
//     variable, and index-key rebindings.
//  2. Map composite literals invalidate earlier constant keys on later
//     non-constant keys; reslices reject non-pure bounds (calls/receives) for
//     empty-reslice checks and never inherit allElemsHard past knownLen.
//  3. len/cap and array/array-pointer range expressions follow Go spec
//     evaluation rules for non-constant builtin calls and two-variable ranges.
func TestAstraFlow2CrashRegressions(t *testing.T) {
	t.Run("kill_path_prefix_and_var_clears_containers", func(t *testing.T) {
		bothModesFiles := map[string]string{
			"killcont/killcont.go": `package killcont

type T struct {
	X int
	S []*T
}

type Wrap struct {
	Sub T
}

type Key struct {
	ID string
}

func getNilBox() *T {
	return &T{S: []*T{nil}}
}

func getValBox() T {
	return T{S: []*T{nil}}
}

func A() int {
	xs := [][]*T{{{}}, {nil}}
	i := 0
	xs[i] = []*T{{}}
	i = 1
	return xs[i][0].X // want "possibly unguarded use of path \"xs\\[i\\]\\[0\\]\" \\(local variable\\): \"xs\\[i\\]\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 27\\); re-check for nil before dereferencing"
}

func B() int {
	p := &T{S: []*T{{}}}
	p = getNilBox()
	if p == nil {
		return 0
	}
	return p.S[0].X // want "unguarded use of path \"p\\.S\\[0\\]\" \\(element of slice/array\\): no nil check on \"p\\.S\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func C() int {
	var x T
	x.S = []*T{{}}
	x = T{S: []*T{nil}}
	return x.S[0].X // want "unguarded use of path \"x\\.S\\[0\\]\" \\(explicit nil\\): no nil check on \"x\\.S\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func DVal() int {
	var x T
	x.S = []*T{{}}
	x = getValBox()
	return x.S[0].X // want "unguarded use of path \"x\\.S\\[0\\]\" \\(element of slice/array\\): no nil check on \"x\\.S\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func KillPathPrefixStructAndKey() int {
	var w Wrap
	w.Sub.S = []*T{{}}
	w.Sub = getValBox()
	sum := w.Sub.S[0].X // want "unguarded use of path \"w\\.Sub\\.S\\[0\\]\" \\(element of slice/array\\): no nil check on \"w\\.Sub\\.S\\[0\\]\" dominates this use; check for nil before dereferencing"

	m := map[string][]*T{"a": {{}}, "b": {nil}}
	k := Key{ID: "a"}
	m[k.ID] = []*T{{}}
	k.ID = "b"
	sum += m[k.ID][0].X // want "possibly unguarded use of path \"m\\[k\\.ID\\]\\[0\\]\" \\(local variable\\): \"m\\[k\\.ID\\]\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 63\\); re-check for nil before dereferencing"

	xs := [][]*T{{{}}, {nil}}
	i := 0
	xs[i] = []*T{{}}
	i++
	sum += xs[i][0].X // want "possibly unguarded use of path \"xs\\[i\\]\\[0\\]\" \\(local variable\\): \"xs\\[i\\]\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 69\\); re-check for nil before dereferencing"

	xs2 := [][]*T{{{}}, {nil}}
	j := 0
	xs2[j] = []*T{{}}
	func(q *T, _ int) {
		sum += q.X // want "possibly unguarded use of pointer \"q\" \\(local variable\\): \"q\" may be nil before dereference \\(possible aliasing write at line 75\\); re-check for nil before dereferencing"
	}(xs2[j][0], func() int { j = 1; return 0 }())

	return sum
}

func PositiveControls() int {
	xs := [][]*T{{{}}, {nil}}
	i := 0
	xs[i] = []*T{{}}
	sum := xs[i][0].X

	var x T
	x.S = []*T{{}}
	x = T{S: []*T{{}}}
	sum += x.S[0].X
	return sum
}
`,
		}
		runFlowPackageBothModes(t, bothModesFiles, "killcont")

		// In default mode, same-package getNilBox() is summarized as non-nil
		// (pkg_summary), getMaybeNilBox(ok) has default-trusted call-result
		// origin, and after killVar/killPathPrefix clears stale container facts
		// on x.S and w.Sub.S, x.S[0] and w.Sub.S[0] have default-trusted
		// element-of-slice/array origin (0 diagnostics).
		derefRebindDefault := map[string]string{
			"killcontderef/killcontderef.go": `package killcontderef

type T struct {
	X int
	S []*T
}

type Wrap struct {
	Sub T
}

func getNilBox() *T {
	return &T{S: []*T{nil}}
}

func getMaybeNilBox(ok bool) *T {
	if !ok {
		return nil
	}
	return &T{S: []*T{nil}}
}

func D() int {
	var x T
	x.S = []*T{{}}
	x = *getNilBox()
	return x.S[0].X
}

func DPrefix() int {
	var w Wrap
	w.Sub.S = []*T{{}}
	w.Sub = *getNilBox()
	return w.Sub.S[0].X
}

func DOpaque(ok bool) int {
	var x T
	x.S = []*T{{}}
	x = *getMaybeNilBox(ok)
	return x.S[0].X
}

func DPrefixOpaque(ok bool) int {
	var w Wrap
	w.Sub.S = []*T{{}}
	w.Sub = *getMaybeNilBox(ok)
	return w.Sub.S[0].X
}
`,
		}
		runFlowPackage(t, derefRebindDefault, "killcontderef", DefaultConfig())

		// In -strict mode, same-package getNilBox() stays proven non-nil while
		// killVar/killPathPrefix still clear stale container facts on x.S and
		// w.Sub.S; nullable getMaybeNilBox(ok) flags both the deref and element.
		derefRebindStrict := map[string]string{
			"killcontderefstrict/killcontderefstrict.go": `package killcontderefstrict

type T struct {
	X int
	S []*T
}

type Wrap struct {
	Sub T
}

func getNilBox() *T {
	return &T{S: []*T{nil}}
}

func getMaybeNilBox(ok bool) *T {
	if !ok {
		return nil
	}
	return &T{S: []*T{nil}}
}

func D() int {
	var x T
	x.S = []*T{{}}
	x = *getNilBox()
	return x.S[0].X // want "unguarded use of path \"x\\.S\\[0\\]\" \\(element of slice/array\\): no nil check on \"x\\.S\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func DPrefix() int {
	var w Wrap
	w.Sub.S = []*T{{}}
	w.Sub = *getNilBox()
	return w.Sub.S[0].X // want "unguarded use of path \"w\\.Sub\\.S\\[0\\]\" \\(element of slice/array\\): no nil check on \"w\\.Sub\\.S\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func DOpaque(ok bool) int {
	var x T
	x.S = []*T{{}}
	x = *getMaybeNilBox(ok) // want "unguarded use of pointer \"getMaybeNilBox\\(ok\\)\" \\(call result\\): no nil check dominates this use; check for nil before dereferencing"
	return x.S[0].X         // want "unguarded use of path \"x\\.S\\[0\\]\" \\(element of slice/array\\): no nil check on \"x\\.S\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func DPrefixOpaque(ok bool) int {
	var w Wrap
	w.Sub.S = []*T{{}}
	w.Sub = *getMaybeNilBox(ok) // want "unguarded use of pointer \"getMaybeNilBox\\(ok\\)\" \\(call result\\): no nil check dominates this use; check for nil before dereferencing"
	return w.Sub.S[0].X         // want "unguarded use of path \"w\\.Sub\\.S\\[0\\]\" \\(element of slice/array\\): no nil check on \"w\\.Sub\\.S\\[0\\]\" dominates this use; check for nil before dereferencing"
}
`,
		}
		runFlowPackage(t, derefRebindStrict, "killcontderefstrict", Config{Strict: true})
	})

	t.Run("map_lit_non_const_keys_and_reslice_bounds", func(t *testing.T) {
		files := map[string]string{
			"mapreslice/mapreslice.go": `package mapreslice

type T struct{ X int }

var counter int

func next() int {
	v := counter
	counter++
	return v
}

func getSlice() []*T {
	return []*T{nil}
}

func mutate() int {
	return 0
}

func fMap(k string) {
	m := map[string]*T{"x": {}, k: nil}
	_ = m["x"].X // want "unguarded use of path \"m\\[\\\\\"x\\\\\"\\]\" \\(map lookup\\): no nil check on \"m\\[\\\\\"x\\\\\"\\]\" dominates this use; check for nil before dereferencing"
}

func fMapReverse(k string) {
	m := map[string]*T{"x": nil, k: {}}
	if m["x"] != nil {
		var p *T
		_ = p.X // want "unguarded use of pointer \"p\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func fMapControls(k string) {
	m1 := map[string]*T{k: nil, "x": {}}
	_ = m1["x"].X

	m2 := map[string]*T{"x": {}, k: {}}
	_ = m2["x"].X

	m3 := map[string]*T{"x": nil, k: nil}
	if m3["x"] != nil {
		var p *T
		_ = p.X
	}
}

func fCall(s []*T, a, b []int) {
	v := s[next():next()]
	_ = v[0].X // want "unguarded use of path \"v\\[0\\]\" \\(element of slice/array\\): no nil check on \"v\\[0\\]\" dominates this use; check for nil before dereferencing"

	s0 := make([]*T, 0, 1)
	v0 := s0[next():next()]
	_ = v0[0].X // want "unguarded use of path \"v0\\[0\\]\" \\(element of slice/array\\): no nil check on \"v0\\[0\\]\" dominates this use; check for nil before dereferencing"

	vCopy := s[copy(a, b):copy(a, b)]
	_ = vCopy[0].X // want "unguarded use of path \"vCopy\\[0\\]\" \\(element of slice/array\\): no nil check on \"vCopy\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func fRecv(s []*T, ch <-chan int) {
	v := s[<-ch:<-ch]
	_ = v[0].X // want "unguarded use of path \"v\\[0\\]\" \\(element of slice/array\\): no nil check on \"v\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func fSpareCap(k int, u uint, idx []int, kp *int, cfg *T, anyVal any) {
	s := make([]*T, 0, 1)
	t := s[:1]
	_ = t[0].X // want "unguarded use of path \"t\\[0\\]\" \\(element of slice/array\\): no nil check on \"t\\[0\\]\" dominates this use; check for nil before dereferencing"
	for _, v := range t {
		_ = v.X // want "unguarded use of pointer \"v\" \\(range element\\): no nil check dominates this use; check for nil before dereferencing"
	}

	s2 := make([]*T, 0, 2)
	s2 = append(s2, &T{})
	t2 := s2[:2]
	_ = t2[1].X // want "unguarded use of path \"t2\\[1\\]\" \\(element of slice/array\\): no nil check on \"t2\\[1\\]\" dominates this use; check for nil before dereferencing"

	s3 := make([]*T, 0, 1)
	t3 := s3[:cap(s3)]
	_ = t3[0].X // want "unguarded use of path \"t3\\[0\\]\" \\(element of slice/array\\): no nil check on \"t3\\[0\\]\" dominates this use; check for nil before dereferencing"

	vCallBase := getSlice()[k:k]
	_ = vCallBase[0].X // want "unguarded use of path \"vCallBase\\[0\\]\" \\(element of slice/array\\): no nil check on \"vCallBase\\[0\\]\" dominates this use; check for nil before dereferencing"

	s4 := make([]*T, 0, 1)
	vMutLo := s4[mutate():len(s4)]
	_ = vMutLo[0].X // want "unguarded use of path \"vMutLo\\[0\\]\" \\(element of slice/array\\): no nil check on \"vMutLo\\[0\\]\" dominates this use; check for nil before dereferencing"

	vTypeAssert := s[anyVal.(int):anyVal.(int)]
	_ = vTypeAssert[0].X // want "unguarded use of path \"vTypeAssert\\[0\\]\" \\(element of slice/array\\): no nil check on \"vTypeAssert\\[0\\]\" dominates this use; check for nil before dereferencing"

	// Positive controls: pure identical bounds and in-bounds reslice after append.
	if kp != nil && cfg != nil {
		v1 := s[k:k]
		_ = v1[0].X
		v2 := s[len(s):len(s)]
		_ = v2[0].X
		v3 := s[k+1:k+1]
		_ = v3[0].X
		v4 := s[int(u):int(u)]
		_ = v4[0].X
		v5 := s[idx[0]:idx[0]]
		_ = v5[0].X
		v6 := s[*kp:*kp]
		_ = v6[0].X
		v7 := s[-k:-k]
		_ = v7[0].X
		v8 := s[cfg.X:cfg.X]
		_ = v8[0].X
	}

	sOk := make([]*T, 0, 1)
	sOk = append(sOk, &T{})
	tOk := sOk[:1]
	_ = tOk[0].X
}
`,
		}
		runFlowPackageBothModes(t, files, "mapreslice")
	})

	t.Run("map_lit_non_const_soft_demotion", func(t *testing.T) {
		files := map[string]string{
			"mapsoft/mapsoft.go": `package mapsoft

type T struct{ X int }

func fMapSoftDemote(src map[string]*T, k string) {
	soft, ok := src["a"]
	if !ok {
		return
	}
	m := map[string]*T{"x": {}, k: soft}
	// In default mode soft is policyTrusted so m["x"] is demoted to soft (covered),
	// while its hard proof is cleared so m["x"] == nil is NOT pruned.
	_ = m["x"].X
	if m["x"] == nil {
		var p *T
		_ = p.X // want "unguarded use of pointer \"p\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
	}
}
`,
		}
		runFlowPackage(t, files, "mapsoft", DefaultConfig())

		strictFiles := map[string]string{
			"mapsoftstrict/mapsoftstrict.go": `package mapsoftstrict

type T struct{ X int }

func fMapSoftDemoteStrict(src map[string]*T, k string) {
	soft, ok := src["a"]
	if !ok {
		return
	}
	m := map[string]*T{"x": {}, k: soft}
	_ = m["x"].X // want "unguarded use of path \"m\\[\\\\\"x\\\\\"\\]\" \\(map lookup\\): nil check at line 12 occurs after this use; move the nil check before the dereference"
	if m["x"] == nil {
		var p *T
		_ = p.X // want "unguarded use of pointer \"p\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
	}
}
`,
		}
		runFlowPackage(t, strictFiles, "mapsoftstrict", Config{Strict: true})
	})

	t.Run("len_and_range_array_eval_semantics", func(t *testing.T) {
		files := map[string]string{
			"arrayeval/arrayeval.go": `package arrayeval

import "unsafe"

type T struct {
	X int
	S []int
	A [1]int
}

type Q struct {
	Z *[0]int
	A *[1]int
}

func fBuiltin() {
	var p *T
	_ = len([1]int{len(p.S)}) // want "unguarded use of pointer \"p\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"

	var p2 *T
	_ = cap([1]int{len(p2.S)}) // want "unguarded use of pointer \"p2\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"

	var p3 *T
	_ = len([1]int{min(p3.X, 1)}) // want "unguarded use of pointer \"p3\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
}

func fRange() {
	var p *T
	for range [1]int{len(p.S)} { // want "unguarded use of pointer \"p\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func fRangePtr() {
	var p *T
	for range &[1]int{len(p.S)} { // want "unguarded use of pointer \"p\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func fGood() {
	var p *T
	_ = len(p.A)
	_ = cap(p.A)
	_ = len([1]int{len(p.A)})
	_ = len([1]int{int(p.X)})
	_ = len([1]int{int(unsafe.Sizeof(p.X))})
	_ = len([1]int{min(1, 2)})
	for range p.A {
	}
	for i := range p.A {
		_ = i
	}
	var q *Q
	for range q.Z {
	}
	for i := range q.Z {
		_ = i
	}
	var z *[0]int
	for _, v := range z {
		_ = v
	}
	var a *[1]int
	for _, _ = range a {
	}
	q2 := &Q{}
	for _, v := range q2.Z {
		_ = v
	}
	for _, _ = range q2.A {
	}
}

func fBad() {
	var q *Q
	for _, v := range q.Z { // want "unguarded use of pointer \"q\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
		_ = v
	}
	var q2 *Q
	for _, _ = range q2.Z { // want "unguarded use of pointer \"q2\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
	}
	var q3 *Q
	for _, _ = range q3.A { // want "unguarded use of pointer \"q3\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
	}
	var p *T
	for _, _ = range p.A { // want "unguarded use of pointer \"p\" \\(zero-initialized local\\): no nil check dominates this use; check for nil before dereferencing"
	}
}
`,
		}
		runFlowPackageBothModes(t, files, "arrayeval")
	})
}
