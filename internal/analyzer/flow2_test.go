package analyzer

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
)

func expectedDiagCategory(msg string) string {
	switch {
	case strings.Contains(msg, "may not cover"):
		return CategoryIncompleteGuard
	case strings.Contains(msg, "map ") && strings.Contains(msg, "is written to"):
		return CategoryNilMapWrite
	case strings.Contains(msg, "path ") && strings.Contains(msg, "never nil-checked"):
		return CategoryUnguardedPath
	default:
		return CategoryUnguardedPointer
	}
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

		t.Run("flow2bad/"+mode, func(t *testing.T) {
			results := analysistest.Run(t, testdata, NewAnalyzer(Config{Strict: strict}), "flow2bad")
			if len(results) != 1 {
				t.Fatalf("got %d results, want 1", len(results))
			}
			for _, d := range results[0].Diagnostics {
				if want := expectedDiagCategory(d.Message); d.Category != want {
					t.Errorf("flow2bad (%s): diagnostic %q category = %q, want %q", mode, d.Message, d.Category, want)
				}
			}
		})
	}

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
		{"flow2bad", false},
		{"flow2bad", true},
		{"flow2strict", true},
	} {
		name := tc.pkg + "/default"
		if tc.strict {
			name = tc.pkg + "/strict"
		}
		t.Run(name, func(t *testing.T) {
			var baseline []diagSnapshot
			for iter := range 5 {
				results := analysistest.Run(t, testdata, NewAnalyzer(Config{Strict: tc.strict}), tc.pkg)
				if len(results) != 1 {
					t.Fatalf("iter %d: got %d results, want 1", iter, len(results))
				}
				snap := snapshotDiagnostics(results[0])
				if iter == 0 {
					baseline = snap
					continue
				}
				if !slices.Equal(snap, baseline) {
					t.Fatalf("iter %d: non-deterministic diagnostics:\ngot:  %+v\nwant: %+v", iter, snap, baseline)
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
	_ = addrTakenPkg.X // want "pointer \"addrTakenPkg\" is used in this function but never nil-checked"
	_ = closWritePkg.X // want "pointer \"closWritePkg\" is used in this function but never nil-checked"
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
	_ = np2[0].X // want "path \"np2\\[0\\]\" is used in this function but never nil-checked"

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
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}

	// copy(dst, nilSrc) and copy(dst, allNonNilSrc).
	dst1 := []*Item{{}}
	nilSrc := []*Item{nil}
	copy(dst1, nilSrc)
	for _, v := range dst1 {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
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
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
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
		_ = sf[0].X // want "path \"sf\\[0\\]\" has a nil check that may not cover this use"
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
		_ = s.m["a"].X // want "path \"s\\.m\\[\\\\\"a\\\\\"\\]\" has a nil check that may not cover this use"
	}

	// Undemoted shared storage non-nil and unproven writes.
	if req != nil {
		r := req
		r.User = &User{}
		_ = req.User.Name
		r.User = lookupUser()
		_ = req.User.Name // want "path \"req\\.User\" is used in this function but never nil-checked"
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
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	clear(xsClr)

	xsCpy := []*Item{{}}
	go func() {
		for _, v := range xsCpy {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	copy(xsCpy, ro)

	xsFill := []*Item{{}}
	go func() {
		for _, v := range xsFill {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	fill(xsFill)

	xsSib := []*Item{{}}
	go func() {
		for _, v := range xsSib {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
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
