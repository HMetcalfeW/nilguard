package analyzer

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"path/filepath"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
)

func checkFunc(pass *analysis.Pass, body *ast.BlockStmt, cfgOpts Config, noLint *noLintIndex, fileIndex map[string]bool, inCgoFile bool) []pendingDiagnostic {
	return checkFuncWithCache(pass, body, nil, cfgOpts, noLint, fileIndex, inCgoFile, nil, nil, nil, nil, nil).diags
}

type mapImporter struct {
	pkgs     map[string]*types.Package
	fallback types.Importer
}

func (m mapImporter) Import(path string) (*types.Package, error) {
	if p, ok := m.pkgs[path]; ok {
		return p, nil
	}
	return m.fallback.Import(path)
}

func inferCategoryFromMessagePattern(s string) (string, bool) {
	isIncomplete := strings.Contains(s, "may not cover") ||
		strings.Contains(s, "does not cover this use") ||
		strings.Contains(s, "does not cover this write") ||
		strings.Contains(s, "does not cover this non-stable") ||
		strings.Contains(s, "non-stable map lookup may not refer to the same entry") ||
		strings.Contains(s, "does not prevent fall-through") ||
		strings.Contains(s, "was invalidated by direct write") ||
		strings.Contains(s, "occurs after this use") ||
		strings.Contains(s, "occurs after this write") ||
		strings.Contains(s, "is on another branch") ||
		strings.Contains(s, "is nil on this branch (checked at line") ||
		strings.Contains(s, "is nil on this branch \\(checked at line") ||
		strings.Contains(s, "outer nil guard") ||
		strings.Contains(s, "enclosing nil check") ||
		strings.Contains(s, "prior nil check") ||
		strings.Contains(s, ": nil check at line")
	if isIncomplete {
		return CategoryIncompleteGuard, true
	}
	if strings.Contains(s, "unguarded write to map") || (strings.Contains(s, "map ") && strings.Contains(s, "is written to")) {
		return CategoryNilMapWrite, true
	}
	if strings.Contains(s, "unguarded use of path") || strings.Contains(s, "unguarded use of (path") || strings.Contains(s, "unguarded use of non-stable map lookup") || (strings.Contains(s, "path ") && strings.Contains(s, "never nil-checked")) {
		return CategoryUnguardedPath, true
	}
	if strings.Contains(s, "unguarded use of pointer") || strings.Contains(s, "unguarded use of (pointer") || strings.Contains(s, "unguarded use of non-stable expression") || strings.Contains(s, "never nil-checked") {
		return CategoryUnguardedPointer, true
	}
	return "", false
}
func parseWantLineCategories(t *testing.T, line string) []string {
	t.Helper()
	idx := strings.Index(line, "// want")
	if idx < 0 {
		return nil
	}
	rest := line[idx+len("// want"):]
	var cats []string
	for len(rest) > 0 {
		q := strings.IndexByte(rest, '"')
		if q < 0 {
			break
		}
		rest = rest[q:]
		end := 1
		for end < len(rest) {
			if rest[end] == '\\' && end+1 < len(rest) {
				end += 2
				continue
			}
			if rest[end] == '"' {
				break
			}
			end++
		}
		if end >= len(rest) {
			t.Fatalf("unterminated // want string literal in %q", line)
		}
		unquoted, err := strconv.Unquote(rest[:end+1])
		if err != nil {
			t.Fatalf("invalid // want string literal %q: %v", rest[:end+1], err)
		}
		if cat, ok := inferCategoryFromMessagePattern(unquoted); ok {
			cats = append(cats, cat)
		} else {
			t.Fatalf("unrecognized // want pattern %q in line %q", unquoted, line)
		}
		rest = rest[end+1:]
	}
	return cats
}

// assertWantCategories validates that every diagnostic in res matches the
// NG001/NG004 category expected by the inline `// want` comments at its exact
// file and line, and that no diagnostics are missing or extra.
func assertWantCategories(t *testing.T, res *analysistest.Result, files map[string]string) {
	t.Helper()
	type fileLine struct {
		rel  string
		line int
	}
	wantByLine := make(map[fileLine][]string)
	wantTotal := 0
	for relPath, src := range files {
		normRel := filepath.ToSlash(relPath)
		for idx, line := range strings.Split(src, "\n") {
			cats := parseWantLineCategories(t, line)
			if len(cats) == 0 {
				continue
			}
			key := fileLine{rel: normRel, line: idx + 1}
			wantByLine[key] = append(wantByLine[key], cats...)
			wantTotal += len(cats)
		}
	}
	if len(res.Diagnostics) != wantTotal {
		t.Fatalf("got %d diagnostics (%+v), want %d", len(res.Diagnostics), res.Diagnostics, wantTotal)
	}
	used := make(map[fileLine]int)
	for _, d := range res.Diagnostics {
		pos := res.Pass.Fset.Position(d.Pos)
		normFile := filepath.ToSlash(pos.Filename)
		matchedRel := ""
		for relPath := range files {
			normRel := filepath.ToSlash(relPath)
			if normFile == normRel || strings.HasSuffix(normFile, "/"+normRel) {
				matchedRel = normRel
				break
			}
		}
		key := fileLine{rel: matchedRel, line: pos.Line}
		wants := wantByLine[key]
		n := used[key]
		if n >= len(wants) {
			t.Errorf("%s:%d: unexpected diagnostic %q (category=%q)", normFile, pos.Line, d.Message, d.Category)
			continue
		}
		used[key] = n + 1
		if d.Category != wants[n] {
			t.Errorf("%s:%d: diagnostic %q category = %q, want %q", normFile, pos.Line, d.Message, d.Category, wants[n])
		}
	}
}

func runFlowPackage(t *testing.T, files map[string]string, pkg string, cfg Config) {
	t.Helper()
	dir := writeTestFiles(t, files)
	results := analysistest.Run(t, dir, NewAnalyzer(cfg), pkg)
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	assertWantCategories(t, results[0], files)
}

func assertDefaultSubsetOfStrict(t *testing.T, pass *analysis.Pass, strictDiags []analysis.Diagnostic) []diagSnapshot {
	t.Helper()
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
		t.Fatalf("default-mode pass failed: %v", err)
	}
	strictByPos := make(map[token.Pos]string, len(strictDiags))
	for _, sd := range strictDiags {
		strictByPos[sd.Pos] = sd.Category
	}
	snaps := make([]diagSnapshot, len(defaultDiags))
	for i, d := range defaultDiags {
		pos := pass.Fset.Position(d.Pos)
		snaps[i] = diagSnapshot{
			pos:      fmt.Sprintf("%s:%d:%d", filepath.Base(pos.Filename), pos.Line, pos.Column),
			category: d.Category,
			message:  d.Message,
		}
		if wantCat, ok := strictByPos[d.Pos]; !ok {
			t.Errorf("default mode reported diagnostic not present in -strict at %s:%d: %q (%s)", filepath.Base(pos.Filename), pos.Line, d.Message, d.Category)
		} else if d.Category != wantCat {
			t.Errorf("default mode category mismatch at %s:%d: got %q, strict %q (%q)", filepath.Base(pos.Filename), pos.Line, d.Category, wantCat, d.Message)
		}
	}
	return snaps
}

func runFlowPackageBothModes(t *testing.T, files map[string]string, pkg string) {
	t.Helper()
	dir := writeTestFiles(t, files)
	results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), pkg)
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	assertWantCategories(t, results[0], files)
	assertDefaultSubsetOfStrict(t, results[0].Pass, results[0].Diagnostics)
}

type diagSnapshot struct {
	pos      string
	category string
	message  string
}

func snapshotDiagnostics(res *analysistest.Result) []diagSnapshot {
	out := make([]diagSnapshot, len(res.Diagnostics))
	for i, d := range res.Diagnostics {
		pos := res.Pass.Fset.Position(d.Pos)
		out[i] = diagSnapshot{
			pos:      fmt.Sprintf("%s:%d:%d", filepath.Base(pos.Filename), pos.Line, pos.Column),
			category: d.Category,
			message:  d.Message,
		}
	}
	return out
}

func runFlowPackageBothModesDeterministic(t *testing.T, files map[string]string, pkg string, iters int) {
	t.Helper()
	dir := writeTestFiles(t, files)
	var strictBaseline, defaultBaseline []diagSnapshot
	for iter := range iters {
		results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), pkg)
		if len(results) != 1 {
			t.Fatalf("iter %d: got %d results, want 1", iter, len(results))
		}
		assertWantCategories(t, results[0], files)
		gotStrict := snapshotDiagnostics(results[0])
		gotDefault := assertDefaultSubsetOfStrict(t, results[0].Pass, results[0].Diagnostics)
		if iter == 0 {
			strictBaseline = gotStrict
			defaultBaseline = gotDefault
			continue
		}
		if !slices.Equal(gotStrict, strictBaseline) {
			t.Fatalf("iter %d: non-deterministic strict diagnostics:\ngot:  %+v\nwant: %+v", iter, gotStrict, strictBaseline)
		}
		if !slices.Equal(gotDefault, defaultBaseline) {
			t.Fatalf("iter %d: non-deterministic default diagnostics:\ngot:  %+v\nwant: %+v", iter, gotDefault, defaultBaseline)
		}
	}
}

func (s *flowState) addFalseOkLink(okObj types.Object, pid pathID) {
	if s.falseOkLinks == nil {
		s.falseOkLinks = make(map[types.Object]bitSet)
	}
	bs := s.falseOkLinks[okObj]
	bs.set(pid)
	s.falseOkLinks[okObj] = bs
}

func (s *flowState) addProvenFalseOkLink(okObj types.Object, pid pathID) {
	if s.provenFalseOkLinks == nil {
		s.provenFalseOkLinks = make(map[types.Object]bitSet)
	}
	bs := s.provenFalseOkLinks[okObj]
	bs.set(pid)
	s.provenFalseOkLinks[okObj] = bs
}

func (s *flowState) addHolderMutates(key holderKey, mut bitSet) {
	if key.isZero() {
		return
	}
	addBitSetToMap(&s.holderMutates, capHolderKey(key), mut)
}

func (s *flowState) setHolderMutates(key holderKey, mut bitSet) {
	if key.isZero() {
		return
	}
	setBitSetInMap(&s.holderMutates, capHolderKey(key), mut)
}

func (s *flowState) setHolderTaint(key holderKey, taint holderTaint) {
	if key.isZero() {
		return
	}
	key = capHolderKey(key)
	setBitSetInMap(&s.holderMutates, key, taint.mut)
	setBitSetInMap(&s.holderErrorsAsWrites, key, taint.errorsAsWrites)
	setBitSetInMap(&s.holderNonNilWrites, key, taint.nonNilWrites)
	setBitSetInMap(&s.holderRefs, key, taint.refs)
	setBitSetInMap(&s.holderRetRefs, key, taint.retRefs)
	setHolderWrites(&s.holderWrites, key, taint.writes)
	if taint.returns == nil || taint.returns.isEmpty() {
		delete(s.holderReturns, key)
	} else {
		addHolderReturns(&s.holderReturns, key, *taint.returns)
	}
}

func setHolderWrites(m *map[holderKey]closureWriteMap, key holderKey, writes closureWriteMap) {
	if key.isZero() {
		return
	}
	cloned := cloneWriteMap(writes)
	if len(cloned) == 0 {
		delete(*m, key)
		return
	}
	if *m == nil {
		*m = make(map[holderKey]closureWriteMap)
	}
	(*m)[key] = cloned
}

func TestFlowStateLattice(t *testing.T) {
	vErr := types.NewVar(token.NoPos, nil, "err", types.Universe.Lookup("error").Type())
	vOk := types.NewVar(token.NoPos, nil, "ok", types.Typ[types.Bool])

	var bottom flowState
	if !bottom.equal(bottom.clone()) {
		t.Fatal("bottom should equal cloned bottom")
	}

	s1 := flowState{reachable: true}
	s1.nonNil.set(0)
	s1.nonNil.set(1)
	s1.addErrLink(vErr, 2)
	s1.addOkLink(vOk, 3)

	s2 := flowState{reachable: true}
	s2.nonNil.set(1)
	s2.nonNil.set(4)
	s2.addErrLink(vErr, 2)
	s2.addErrLink(vErr, 5)
	s2.addOkLink(vOk, 6)

	if bottom.equal(s1) || s1.equal(s2) {
		t.Fatal("distinct states should not be equal")
	}
	if !meetFlowState(bottom, s1).equal(s1) {
		t.Fatal("meet(bottom, s1) should equal s1")
	}
	if !meetFlowState(s1, bottom).equal(s1) {
		t.Fatal("meet(s1, bottom) should equal s1")
	}

	m := meetFlowState(s1, s2)
	if !m.reachable || m.nonNil.has(0) || !m.nonNil.has(1) || m.nonNil.has(4) {
		t.Fatalf("unexpected meet nonNil: %+v", m.nonNil)
	}
	if !m.errLinks[vErr].has(2) || m.errLinks[vErr].has(5) {
		t.Fatalf("unexpected meet errLinks: %+v", m.errLinks)
	}
	if len(m.okLinks) != 0 {
		t.Fatalf("expected disjoint okLinks to drop, got %+v", m.okLinks)
	}

	m.promoteErrLink(vErr)
	if !m.nonNil.has(2) || !m.errLinks[vErr].has(2) {
		t.Fatalf("promoteErrLink should promote bit and preserve link: %+v", m)
	}

	// Verify meetFlowState treats nonNil on one branch as satisfying a link on
	// the other branch, and canonicalizes links against out.nonNil.
	branchLink := flowState{reachable: true}
	branchLink.addErrLink(vErr, 2)
	branchLink.addOkLink(vOk, 3)
	branchLink.addFalseOkLink(vOk, 4)

	branchNonNil := flowState{reachable: true}
	branchNonNil.nonNil.set(2)
	branchNonNil.nonNil.set(3)
	branchNonNil.nonNil.set(4)

	bridged := meetFlowState(branchLink, branchNonNil)
	if !bridged.nonNil.isEmpty() {
		t.Fatalf("bridged nonNil should be empty, got %+v", bridged.nonNil)
	}
	if !bridged.errLinks[vErr].has(2) || !bridged.okLinks[vOk].has(3) || !bridged.falseOkLinks[vOk].has(4) {
		t.Fatalf("bridged meet lost links satisfied by nonNil: %+v", bridged)
	}
	bridgedSym := meetFlowState(branchNonNil, branchLink)
	if !bridged.equal(bridgedSym) {
		t.Fatalf("meetFlowState not symmetric: %+v vs %+v", bridged, bridgedSym)
	}

	// Verify promoteOkLink and promoteFalseOkLink keep links intact.
	bridged.promoteOkLink(vOk, false)
	if !bridged.nonNil.has(3) || !bridged.okLinks[vOk].has(3) {
		t.Fatalf("promoteOkLink failed: %+v", bridged)
	}
	bridged.promoteFalseOkLink(vOk, false)
	if !bridged.nonNil.has(4) || !bridged.falseOkLinks[vOk].has(4) {
		t.Fatalf("promoteFalseOkLink failed: %+v", bridged)
	}

	// Verify holderMutates and priorNilCheck union across meet and participate in equal/clone.
	kOk := holderKey{root: vOk}
	kErr := holderKey{root: vErr}
	kOkStore := holderKey{root: vOk, fields: "store"}
	kOkLog := holderKey{root: vOk, fields: "log"}
	kOkStoreSub := holderKey{root: vOk, fields: "store.sub"}
	if !kOk.isPrefixOf(kOkStore) || !kOkStore.isPrefixOf(kOkStoreSub) || kOkStore.isPrefixOf(kOkLog) || kOkStore.overlaps(kOkLog) {
		t.Fatal("holderKey prefix/overlap logic mismatch")
	}
	if kOkStore.isPrefixOf(holderKey{root: vOk, fields: "store2"}) {
		t.Fatal("holderKey prefix must enforce dot boundary")
	}
	if got := kOkStore.relativeSuffix(kOkStoreSub); got != "sub" {
		t.Fatalf("relativeSuffix = %q, want %q", got, "sub")
	}
	if got := kOkStore.join("sub"); got != kOkStoreSub {
		t.Fatalf("join = %+v, want %+v", got, kOkStoreSub)
	}
	kDeep := kOk.join("a.b.c.d.e")
	if kDeep.fields != "a.b.c" {
		t.Fatalf("capHolderKey via join = %q, want %q", kDeep.fields, "a.b.c")
	}
	if kDeepAgain := kDeep.join("f"); kDeepAgain != kDeep {
		t.Fatalf("joining onto depth-capped key grew to %+v, want %+v", kDeepAgain, kDeep)
	}
	var mutA, mutB bitSet
	mutA.set(0)
	mutB.set(1)
	e1 := flowState{reachable: true}
	e1.priorNilCheck.set(0)
	e1.maskedPriorCheck.set(0)
	e1.addHolderMutates(kOk, mutA)
	e2 := flowState{reachable: true}
	e2.priorNilCheck.set(1)
	e2.maskedPriorCheck.set(1)
	e2.addHolderMutates(kOk, mutB)
	e2.setHolderMutates(kErr, mutA)
	if e1.equal(e2) {
		t.Fatal("distinct holderMutates/priorNilCheck states should not be equal")
	}
	eMerged := meetFlowState(e1, e2)
	if !eMerged.priorNilCheck.has(0) || !eMerged.priorNilCheck.has(1) {
		t.Fatalf("meetFlowState should union priorNilCheck, got %+v", eMerged.priorNilCheck)
	}
	if !eMerged.maskedPriorCheck.has(0) || !eMerged.maskedPriorCheck.has(1) {
		t.Fatalf("meetFlowState should union maskedPriorCheck, got %+v", eMerged.maskedPriorCheck)
	}
	if !eMerged.holderMutates[kOk].has(0) || !eMerged.holderMutates[kOk].has(1) {
		t.Fatalf("meetFlowState should union holderMutates[kOk], got %+v", eMerged.holderMutates[kOk])
	}
	if !eMerged.holderMutates[kErr].has(0) {
		t.Fatalf("meetFlowState should preserve holderMutates[kErr], got %+v", eMerged.holderMutates[kErr])
	}
	if !eMerged.equal(eMerged.clone()) {
		t.Fatal("cloned state with holderMutates/priorNilCheck should equal original")
	}
	eMerged.setHolderMutates(kErr, bitSet{})
	if _, ok := eMerged.holderMutates[kErr]; ok {
		t.Fatalf("setHolderMutates with empty bitSet should delete entry, got %+v", eMerged.holderMutates)
	}

	// Verify linkMapsEqual detects different keys and different bitsets.
	aMap := map[types.Object]bitSet{vErr: s1.nonNil.clone()}
	bMap := map[types.Object]bitSet{vOk: s1.nonNil.clone()}
	cMap := map[types.Object]bitSet{vErr: s2.nonNil.clone()}
	if linkMapsEqual(aMap, bMap) || linkMapsEqual(aMap, cMap) {
		t.Fatal("linkMapsEqual returned true for unequal maps")
	}

	// Verify clearBitInLinkMap removes empty entries and keeps remaining bits.
	bs := bitSet{}
	bs.set(2)
	bs.set(3)
	lm := map[types.Object]bitSet{vErr: bs}
	clearBitInLinkMap(lm, 2)
	if !lm[vErr].has(3) || lm[vErr].has(2) {
		t.Fatalf("clearBitInLinkMap partial clear failed: %+v", lm)
	}
	clearBitInLinkMap(lm, 3)
	if len(lm) != 0 {
		t.Fatalf("clearBitInLinkMap should delete empty entry, got %+v", lm)
	}

	// Verify policyTrusted lattice behavior (Proven <= PolicyTrusted <= Unknown).
	ptProven := flowState{reachable: true}
	ptProven.setProvenNonNil(0)
	ptProven.setPolicyTrustedNonNil(0) // must not downgrade already-proven bit
	if ptProven.policyTrusted.has(0) || !ptProven.nonNil.has(0) {
		t.Fatalf("setPolicyTrustedNonNil downgraded proven bit: %+v", ptProven)
	}
	ptTrusted := flowState{reachable: true}
	ptTrusted.setPolicyTrustedNonNil(0)
	ptTrusted.setPolicyTrustedNonNil(1)
	if ptProven.equal(ptTrusted) {
		t.Fatal("proven and policyTrusted states must not be equal")
	}
	ptMeet := meetFlowState(ptProven, ptTrusted)
	if !ptMeet.nonNil.has(0) || !ptMeet.policyTrusted.has(0) || ptMeet.nonNil.has(1) || ptMeet.policyTrusted.has(1) {
		t.Fatalf("unexpected meet of proven and policyTrusted: %+v", ptMeet)
	}
	ptMeet.addErrLink(vErr, 0)
	ptMeet.addOkLink(vOk, 0)
	ptMeet.addFalseOkLink(vOk, 0)
	ptMeet.revokePolicyTrusted(0)
	if ptMeet.nonNil.has(0) || ptMeet.policyTrusted.has(0) || len(ptMeet.errLinks) != 0 || len(ptMeet.okLinks) != 0 || len(ptMeet.falseOkLinks) != 0 {
		t.Fatalf("revokePolicyTrusted failed to clear policy-trusted bit and links: %+v", ptMeet)
	}
	ptProven.revokePolicyTrusted(0)
	if !ptProven.nonNil.has(0) {
		t.Fatalf("revokePolicyTrusted cleared proven bit: %+v", ptProven)
	}

	// Verify provenOkLinks / provenFalseOkLinks, addrHolders, and knownNil in clone/equal/meet.
	var plA, plB flowState
	plA.reachable, plB.reachable = true, true
	plA.addOkLink(vOk, 0)
	plA.addProvenOkLink(vOk, 0)
	plA.addFalseOkLink(vOk, 1)
	plA.addProvenFalseOkLink(vOk, 1)
	plA.addAddrHolders(kErr, mutA)
	plB.setProvenNonNil(0)
	plB.setProvenNonNil(1)
	plB.addAddrHolders(kErr, mutB)
	plMeet := meetFlowState(plA, plB)
	if !plMeet.provenOkLinks[vOk].has(0) || !plMeet.provenFalseOkLinks[vOk].has(1) {
		t.Fatalf("meetFlowState lost proven ok links: %+v", plMeet)
	}
	if !plMeet.addrHolders[kErr].has(0) || !plMeet.addrHolders[kErr].has(1) {
		t.Fatalf("meetFlowState failed to union addrHolders: %+v", plMeet.addrHolders)
	}
	if !plMeet.equal(plMeet.clone()) {
		t.Fatal("cloned state with provenOkLinks/addrHolders should equal original")
	}
	plMeet.promoteOkLink(vOk, false)
	if !plMeet.nonNil.has(0) || plMeet.policyTrusted.has(0) {
		t.Fatalf("promoteOkLink should restore Proven status: %+v", plMeet)
	}
	plMeet.promoteFalseOkLink(vOk, false)
	if !plMeet.nonNil.has(1) || plMeet.policyTrusted.has(1) {
		t.Fatalf("promoteFalseOkLink should restore Proven status: %+v", plMeet)
	}
	plMeet.deleteAddrSubtree(kErr)
	if len(plMeet.addrHolders) != 0 {
		t.Fatalf("deleteAddrSubtree failed: %+v", plMeet.addrHolders)
	}

	// Verify knownNil intersects on meet, blocks policy-trusted err/ok promotion,
	// and never blocks provenOkLinks / provenFalseOkLinks.
	knA := flowState{reachable: true}
	knA.knownNil.set(0)
	knA.knownNil.set(1)
	knA.addErrLink(vErr, 0)
	knA.addOkLink(vOk, 0)
	knA.addFalseOkLink(vOk, 1)
	knB := flowState{reachable: true}
	knB.knownNil.set(0)
	if knA.equal(knB) {
		t.Fatal("distinct knownNil states should not be equal")
	}
	knMeet := meetFlowState(knA, knB)
	if !knMeet.knownNil.has(0) || knMeet.knownNil.has(1) {
		t.Fatalf("meetFlowState should intersect knownNil, got %+v", knMeet.knownNil)
	}
	if !knMeet.equal(knMeet.clone()) {
		t.Fatal("cloned state with knownNil should equal original")
	}
	knA.promoteErrLink(vErr)
	knA.promoteOkLink(vOk, false)
	knA.promoteFalseOkLink(vOk, false)
	if !knA.nonNil.isEmpty() {
		t.Fatalf("knownNil must block policy-trusted err/ok promotion, got nonNil=%+v", knA.nonNil)
	}
	// Proven bool-alias links contradicting knownNil prune the infeasible edge per [R-COND].
	knContraTrue := knA.clone()
	knContraTrue.addProvenOkLink(vOk, 0)
	knContraTrue.promoteOkLink(vOk, false)
	if knContraTrue.reachable {
		t.Fatalf("provenOkLinks contradicting knownNil must prune to unreachable: %+v", knContraTrue)
	}
	knContraFalse := knA.clone()
	knContraFalse.addProvenFalseOkLink(vOk, 1)
	knContraFalse.promoteFalseOkLink(vOk, false)
	if knContraFalse.reachable {
		t.Fatalf("provenFalseOkLinks contradicting knownNil must prune to unreachable: %+v", knContraFalse)
	}

	// Verify trueNilLinks / falseNilLinks bridge across meet with knownNil.
	var nlA, nlB flowState
	nlA.reachable, nlB.reachable = true, true
	var bit0, bit1 bitSet
	bit0.set(0)
	bit1.set(1)
	nlA.setTrueNilLinkSet(vOk, bit0)
	nlA.setFalseNilLinkSet(vOk, bit1)
	nlB.knownNil.set(0)
	nlB.knownNil.set(1)
	nlMeet := meetFlowState(nlA, nlB)
	if !nlMeet.trueNilLinks[vOk].has(0) || !nlMeet.falseNilLinks[vOk].has(1) {
		t.Fatalf("meetFlowState lost bridged nil links: %+v", nlMeet)
	}
	if !nlMeet.equal(nlMeet.clone()) {
		t.Fatal("cloned state with nil links should equal original")
	}
	nlMeet.setPolicyTrustedNonNil(0)
	nlNoCheck := nlMeet.clone()
	nlNoCheck.applyNilLinks(nlNoCheck.trueNilLinks, nlNoCheck.trueNilCheckLinks, vOk, false, false)
	if nlNoCheck.nonNil.has(0) || !nlNoCheck.knownNil.has(0) || nlNoCheck.priorNilCheck.has(0) {
		t.Fatalf("applyNilLinks without checkLinks must revoke policy-trusted and set knownNil WITHOUT setting priorNilCheck: %+v", nlNoCheck)
	}
	nlMeet.setTrueNilCheckLinkSet(vOk, bit0)
	nlMeet.applyNilLinks(nlMeet.trueNilLinks, nlMeet.trueNilCheckLinks, vOk, false, false)
	if nlMeet.nonNil.has(0) || !nlMeet.knownNil.has(0) || !nlMeet.priorNilCheck.has(0) {
		t.Fatalf("applyNilLinks with checkLinks failed to revoke policy-trusted and set knownNil/priorNilCheck: %+v", nlMeet)
	}
	nlContra := nlMeet.clone()
	nlContra.setProvenNonNil(0)
	nlContra.applyNilLinks(nlContra.trueNilLinks, nlContra.trueNilCheckLinks, vOk, false, false)
	if nlContra.reachable {
		t.Fatalf("applyNilLinks contradicting hardProvenNonNil must prune to unreachable: %+v", nlContra)
	}
	// TOP-synthesized knownNil links must NOT synthesize trueNilCheckLinks/falseNilCheckLinks.
	nlTop := flowState{reachable: true}
	nlTop.setInfeasibleTrueBool(vOk)
	nlKnown := flowState{reachable: true}
	nlKnown.knownNil.set(0)
	nlTopKnown := meetFlowState(nlTop, nlKnown)
	if !nlTopKnown.trueNilLinks[vOk].has(0) || len(nlTopKnown.trueNilCheckLinks) != 0 {
		t.Fatalf("TOP + knownNil meet must synthesize trueNilLinks without trueNilCheckLinks: %+v", nlTopKnown)
	}
	nlRealCheck := flowState{reachable: true}
	nlRealCheck.setTrueNilLinkSet(vOk, bit0)
	nlRealCheck.setTrueNilCheckLinkSet(vOk, bit0)
	nlTopReal := meetFlowState(nlTop, nlRealCheck)
	if !nlTopReal.trueNilLinks[vOk].has(0) || !nlTopReal.trueNilCheckLinks[vOk].has(0) {
		t.Fatalf("TOP + real comparison meet must preserve trueNilCheckLinks: %+v", nlTopReal)
	}

	// Verify revokeAndMarkKnownNil handles err/ok links monotonically whether
	// pid is PolicyTrusted or Unknown, and meetFlowState preserves err/ok links
	// across PolicyTrusted merges.
	var monoUnk, monoPT flowState
	monoUnk.reachable, monoPT.reachable = true, true
	monoUnk.addErrLink(vErr, 0)
	monoUnk.addOkLink(vOk, 0)
	monoUnk.addFalseOkLink(vOk, 0)
	monoPT.addErrLink(vErr, 0)
	monoPT.addOkLink(vOk, 0)
	monoPT.addFalseOkLink(vOk, 0)
	monoPT.setPolicyTrustedNonNil(0)
	monoMerged := meetFlowState(monoPT, monoPT.clone())
	if !monoMerged.nonNil.has(0) || !monoMerged.policyTrusted.has(0) ||
		!monoMerged.errLinks[vErr].has(0) || !monoMerged.okLinks[vOk].has(0) || !monoMerged.falseOkLinks[vOk].has(0) {
		t.Fatalf("meetFlowState(PT, PT) dropped policy links: %+v", monoMerged)
	}
	monoUnk.revokeAndMarkKnownNil(0)
	monoMerged.revokeAndMarkKnownNil(0)
	if !monoUnk.equal(monoMerged) {
		t.Fatalf("revokeAndMarkKnownNil not monotone between Unknown and PolicyTrusted: %+v vs %+v", monoUnk, monoMerged)
	}

	// Per [R-JOIN], ONLY hardProvenNonNil vacuously satisfies non-nil-concluding
	// links (PolicyTrusted NEVER vacuously satisfies any link map), and outNonNil
	// / outKnownNil are NEVER subtracted from joined links.
	ptOnly := flowState{reachable: true}
	ptOnly.setPolicyTrustedNonNil(0)
	hardOnlyState := flowState{reachable: true}
	hardOnlyState.setProvenNonNil(0)
	linkOnly := flowState{reachable: true}
	linkOnly.addErrLink(vErr, 0)
	linkOnly.addOkLink(vOk, 0)
	linkOnly.addFalseOkLink(vOk, 0)
	linkOnly.addProvenOkLink(vOk, 0)
	linkOnly.addProvenFalseOkLink(vOk, 0)
	ptLinkMeet := meetFlowState(ptOnly, linkOnly)
	if ptLinkMeet.nonNil.has(0) || ptLinkMeet.policyTrusted.has(0) {
		t.Fatalf("meet(PolicyTrusted, linkOnly) should drop nonNil: %+v", ptLinkMeet)
	}
	if len(ptLinkMeet.errLinks) != 0 || len(ptLinkMeet.okLinks) != 0 || len(ptLinkMeet.falseOkLinks) != 0 ||
		len(ptLinkMeet.provenOkLinks) != 0 || len(ptLinkMeet.provenFalseOkLinks) != 0 {
		t.Fatalf("meet(PolicyTrusted, linkOnly) must NOT vacuously satisfy links: %+v", ptLinkMeet)
	}
	if !ptLinkMeet.equal(meetFlowState(linkOnly, ptOnly)) {
		t.Fatalf("meet(PolicyTrusted, linkOnly) not commutative")
	}

	hardLinkMeet := meetFlowState(hardOnlyState, linkOnly)
	if hardLinkMeet.nonNil.has(0) ||
		!hardLinkMeet.errLinks[vErr].has(0) || !hardLinkMeet.okLinks[vOk].has(0) || !hardLinkMeet.falseOkLinks[vOk].has(0) ||
		!hardLinkMeet.provenOkLinks[vOk].has(0) || !hardLinkMeet.provenFalseOkLinks[vOk].has(0) {
		t.Fatalf("meet(HardProven, linkOnly) lost bridged links: %+v", hardLinkMeet)
	}

	// Verify ZERO subtraction of outNonNil when PolicyTrusted+link meets HardProven.
	ptWithLinks := linkOnly.clone()
	ptWithLinks.setPolicyTrustedNonNil(0)
	ptHardMeet := meetFlowState(ptWithLinks, hardOnlyState)
	if !ptHardMeet.nonNil.has(0) || !ptHardMeet.policyTrusted.has(0) ||
		!ptHardMeet.errLinks[vErr].has(0) || !ptHardMeet.okLinks[vOk].has(0) || !ptHardMeet.falseOkLinks[vOk].has(0) {
		t.Fatalf("meet(PT+links, HardProven) must keep policyTrusted AND links without subtraction: %+v", ptHardMeet)
	}

	// Verify ZERO subtraction of outKnownNil when KnownNil+nilLinks meets KnownNil.
	knWithLinks := flowState{reachable: true}
	knWithLinks.knownNil.set(0)
	knWithLinks.setTrueNilLinkSet(vOk, bit0)
	knWithLinks.setFalseNilLinkSet(vOk, bit0)
	knOnly := flowState{reachable: true}
	knOnly.knownNil.set(0)
	knLinkMeet := meetFlowState(knWithLinks, knOnly)
	if !knLinkMeet.knownNil.has(0) || !knLinkMeet.trueNilLinks[vOk].has(0) || !knLinkMeet.falseNilLinks[vOk].has(0) {
		t.Fatalf("meet(KN+nilLinks, KN) must keep knownNil AND nil links without subtraction: %+v", knLinkMeet)
	}

	// Verify revokeAndMarkKnownNil handles unreachable (no-op) and HardProven (prunes to bottom).
	unreachRevoke := flowState{}
	unreachRevoke.revokeAndMarkKnownNil(0)
	if unreachRevoke.reachable {
		t.Fatalf("revokeAndMarkKnownNil on unreachable state must stay unreachable: %+v", unreachRevoke)
	}
	hardRevoke := hardOnlyState.clone()
	hardRevoke.revokeAndMarkKnownNil(0)
	if hardRevoke.reachable {
		t.Fatalf("revokeAndMarkKnownNil on HardProven must prune to unreachable: %+v", hardRevoke)
	}

	// Exhaustive semilattice laws (idempotence, commutativity, associativity),
	// promote monotonicity, AND revokeAndMarkKnownNil monotonicity across EVERY
	// ordered pair s1 <= s2 over all valid 1-bit (bottom + nonNil, policyTrusted,
	// postReportNonNil, knownNil, err/ok/provenOk links) states.
	states := []flowState{{}} // include unreachable bottom
	for kind := range 3 {     // 0=Unknown, 1=PolicyTrusted, 2=Proven
		for pr := range 2 {
			for kn := range 2 {
				for hasErr := range 2 {
					s := flowState{reachable: true}
					switch kind {
					case 1:
						s.setPolicyTrustedNonNil(0)
					case 2:
						s.setProvenNonNil(0)
					}
					if pr == 1 {
						s.postReportNonNil.set(0)
					}
					if kn == 1 {
						if kind != 0 {
							continue // nonNil (hardProven or PolicyTrusted) and knownNil are disjoint in every reachable state
						}
						s.knownNil.set(0)
					}
					if hasErr == 1 {
						s.addErrLink(vErr, 0)
						s.addOkLink(vOk, 0)
						s.addFalseOkLink(vOk, 0)
						if kind != 1 {
							s.addProvenOkLink(vOk, 0)
							s.addProvenFalseOkLink(vOk, 0)
						}
					}
					states = append(states, s)
				}
			}
		}
	}
	for i, a := range states {
		if !meetFlowState(a, a).equal(a) {
			t.Fatalf("meetFlowState not idempotent on state[%d]: %+v", i, a)
		}
		for j, b := range states {
			ab := meetFlowState(a, b)
			ba := meetFlowState(b, a)
			if !ab.equal(ba) {
				t.Fatalf("meetFlowState not commutative on (%d,%d): %+v vs %+v", i, j, ab, ba)
			}
			// Verify revokeAndMarkKnownNil monotonicity for EVERY ordered pair a <= b:
			// a <= b => revokeAndMarkKnownNil(a) <= revokeAndMarkKnownNil(b).
			if ab.equal(b) {
				ra, rb := a.clone(), b.clone()
				ra.revokeAndMarkKnownNil(0)
				rb.revokeAndMarkKnownNil(0)
				if got := meetFlowState(ra, rb); !got.equal(rb) {
					t.Fatalf("revokeAndMarkKnownNil not monotone on (%d<=%d): a=%+v b=%+v => ra=%+v rb=%+v meet=%+v",
						i, j, a, b, ra, rb, got)
				}
				for _, ho := range []bool{false, true} {
					na, nb := a.clone(), b.clone()
					na.clearKnownNilForNonTargetingCall(0, ho)
					nb.clearKnownNilForNonTargetingCall(0, ho)
					if got := meetFlowState(na, nb); !got.equal(nb) {
						t.Fatalf("clearKnownNilForNonTargetingCall(hardOnly=%v) not monotone on (%d<=%d): a=%+v b=%+v => na=%+v nb=%+v meet=%+v",
							ho, i, j, a, b, na, nb, got)
					}
				}
			}
			// Check non-nil / policy-trust monotonicity of promoteErrLink,
			// promoteOkLink, and promoteFalseOkLink, plus Phase-1b monotonicity of
			// clearKnownNilOnPossibleNonNilWrite when a <= b with identical frozen knownNil.
			if ab.equal(b) && a.knownNil.equal(b.knownNil) {
				nonNilRank := func(s flowState) int {
					if !s.reachable {
						return -1 // Bottom (infeasible contradictory edge)
					}
					if !s.nonNil.has(0) {
						return 2 // Unknown
					}
					if s.policyTrusted.has(0) {
						return 1 // PolicyTrusted
					}
					return 0 // Proven
				}
				pa, pb := a.clone(), b.clone()
				pa.promoteErrLink(vErr)
				pb.promoteErrLink(vErr)
				if nonNilRank(pa) > nonNilRank(pb) {
					t.Fatalf("promoteErrLink nonNil rank not monotone on (%d<=%d): pa=%+v pb=%+v", i, j, pa, pb)
				}
				qa, qb := a.clone(), b.clone()
				qa.promoteOkLink(vOk, false)
				qb.promoteOkLink(vOk, false)
				if nonNilRank(qa) > nonNilRank(qb) {
					t.Fatalf("promoteOkLink nonNil rank not monotone on (%d<=%d): qa=%+v qb=%+v", i, j, qa, qb)
				}
				fa, fb := a.clone(), b.clone()
				fa.promoteFalseOkLink(vOk, false)
				fb.promoteFalseOkLink(vOk, false)
				if nonNilRank(fa) > nonNilRank(fb) {
					t.Fatalf("promoteFalseOkLink nonNil rank not monotone on (%d<=%d): fa=%+v fb=%+v", i, j, fa, fb)
				}
				ca, cb := a.clone(), b.clone()
				ca.clearKnownNilOnPossibleNonNilWrite(0)
				cb.clearKnownNilOnPossibleNonNilWrite(0)
				if got := meetFlowState(ca, cb); !got.equal(cb) {
					t.Fatalf("clearKnownNilOnPossibleNonNilWrite (Phase 1b) not monotone on (%d<=%d): ca=%+v cb=%+v meet=%+v",
						i, j, ca, cb, got)
				}
			}
			// Check Phase-1b soft bool-link differential monotonicity when a <= b
			// with identical frozen Phase-1a hard facts (hardProvenNonNil & knownNil):
			// stripping policyTrusted before computing ok := err == nil outcomes
			// ensures okNonNil / falseNonNil stay monotone across iterations.
			if ab.equal(b) && a.provenNonNil().equal(b.provenNonNil()) && a.knownNil.equal(b.knownNil) {
				evalErrEqNilDiff := func(s flowState) flowState {
					out := s.clone()
					if !out.reachable {
						return out
					}
					baseNoSoft := s.withoutPolicyTrusted()
					tNoSoft, fNoSoft := baseNoSoft.clone(), baseNoSoft.clone()
					tNoSoft.promoteErrLink(vErr)
					facts := diffBoolOutcomeFacts(baseNoSoft, tNoSoft, fNoSoft, false)
					out.setOkLinkSet(vOk, facts.okNonNil)
					out.setFalseOkLinkSet(vOk, facts.falseNonNil)
					return out
				}
				da := evalErrEqNilDiff(a)
				db := evalErrEqNilDiff(b)
				if got := meetFlowState(da, db); !got.equal(db) {
					t.Fatalf("diffBoolOutcomeFacts(withoutPolicyTrusted) not monotone on (%d<=%d): da=%+v db=%+v meet=%+v",
						i, j, da, db, got)
				}
			}
			for k, c := range states {
				lhs := meetFlowState(ab, c)
				rhs := meetFlowState(a, meetFlowState(b, c))
				if !lhs.equal(rhs) {
					t.Fatalf("meetFlowState not associative on (%d,%d,%d): %+v vs %+v", i, j, k, lhs, rhs)
				}
				// Verify semilattice meet monotonicity: a <= b => meet(a,c) <= meet(b,c).
				if ab.equal(b) {
					ac := meetFlowState(a, c)
					bc := meetFlowState(b, c)
					if !meetFlowState(ac, bc).equal(bc) {
						t.Fatalf("meetFlowState not monotone on (%d<=%d, c=%d): ac=%+v bc=%+v", i, j, k, ac, bc)
					}
				}
			}
		}
	}

	// Exhaustive semilattice laws across all 1-bit (knownNil, trueNilLinks, falseNilLinks) states.
	nilLinkStates := []flowState{{}}
	for kn := range 2 {
		for hasTrueNil := range 2 {
			for hasFalseNil := range 2 {
				s := flowState{reachable: true}
				if kn == 1 {
					s.knownNil.set(0)
				}
				if hasTrueNil == 1 {
					s.setTrueNilLinkSet(vOk, bit0)
				}
				if hasFalseNil == 1 {
					s.setFalseNilLinkSet(vOk, bit0)
				}
				nilLinkStates = append(nilLinkStates, s)
			}
		}
	}
	for i, a := range nilLinkStates {
		if !meetFlowState(a, a).equal(a) {
			t.Fatalf("nil-link meet not idempotent on [%d]: %+v", i, a)
		}
		for j, b := range nilLinkStates {
			ab := meetFlowState(a, b)
			if !ab.equal(meetFlowState(b, a)) {
				t.Fatalf("nil-link meet not commutative on (%d,%d)", i, j)
			}
			if ab.equal(b) {
				ca, cb := a.clone(), b.clone()
				ca.clearKnownNilOnPossibleNonNilWrite(0)
				cb.clearKnownNilOnPossibleNonNilWrite(0)
				if got := meetFlowState(ca, cb); !got.equal(cb) {
					t.Fatalf("clearKnownNilOnPossibleNonNilWrite not monotone on nilLinkStates (%d<=%d): ca=%+v cb=%+v meet=%+v",
						i, j, ca, cb, got)
				}
				for _, ho := range []bool{false, true} {
					na, nb := a.clone(), b.clone()
					na.clearKnownNilForNonTargetingCall(0, ho)
					nb.clearKnownNilForNonTargetingCall(0, ho)
					if got := meetFlowState(na, nb); !got.equal(nb) {
						t.Fatalf("clearKnownNilForNonTargetingCall(hardOnly=%v) not monotone on nilLinkStates (%d<=%d): na=%+v nb=%+v meet=%+v",
							ho, i, j, na, nb, got)
					}
				}
			}
			for k, c := range nilLinkStates {
				if !meetFlowState(ab, c).equal(meetFlowState(a, meetFlowState(b, c))) {
					t.Fatalf("nil-link meet not associative on (%d,%d,%d)", i, j, k)
				}
			}
		}
	}

	// Exhaustive Phase-1a monotonicity check for clearKnownNilOnPossibleNonNilWrite:
	// across EVERY ordered pair s1 <= s2 over all valid 1-bit Phase-1a states
	// (bottom + Unknown/HardProven/KnownNil x provenOk x provenFalseOk x trueNil x
	// falseNil x hard errorsAsRestore), s1 <= s2 => T(s1) <= T(s2) unconditionally.
	phase1aStates := []flowState{{}}
	for valKind := range 3 { // 0=Unknown, 1=HardProven, 2=KnownNil
		for pOk := range 2 {
			for pFalseOk := range 2 {
				for tNil := range 2 {
					for fNil := range 2 {
						for eaKind := range 3 { // 0=none, 1=hardProven, 2=knownNil
							s := flowState{reachable: true}
							switch valKind {
							case 1:
								s.setProvenNonNil(0)
							case 2:
								s.knownNil.set(0)
							}
							if pOk == 1 {
								s.addProvenOkLink(vOk, 0)
							}
							if pFalseOk == 1 {
								s.addProvenFalseOkLink(vOk, 0)
							}
							if tNil == 1 {
								s.setTrueNilLinkSet(vOk, bit0)
							}
							if fNil == 1 {
								s.setFalseNilLinkSet(vOk, bit0)
							}
							switch eaKind {
							case 1:
								s.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, hardProvenNonNil: true})
							case 2:
								s.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, knownNil: true})
							}
							phase1aStates = append(phase1aStates, s)
						}
					}
				}
			}
		}
	}
	for i, s1 := range phase1aStates {
		for j, s2 := range phase1aStates {
			if !meetFlowState(s1, s2).equal(s2) {
				continue
			}
			c1, c2 := s1.clone(), s2.clone()
			c1.clearKnownNilOnPossibleNonNilWrite(0)
			c2.clearKnownNilOnPossibleNonNilWrite(0)
			if got := meetFlowState(c1, c2); !got.equal(c2) {
				t.Fatalf("clearKnownNilOnPossibleNonNilWrite not monotone on Phase-1a (%d<=%d): s1=%+v s2=%+v => c1=%+v c2=%+v meet=%+v",
					i, j, s1, s2, c1, c2, got)
			}
			n1, n2 := s1.clone(), s2.clone()
			n1.clearKnownNilForNonTargetingCall(0, true)
			n2.clearKnownNilForNonTargetingCall(0, true)
			if got := meetFlowState(n1, n2); !got.equal(n2) {
				t.Fatalf("clearKnownNilForNonTargetingCall not monotone on Phase-1a (%d<=%d): s1=%+v s2=%+v => n1=%+v n2=%+v meet=%+v",
					i, j, s1, s2, n1, n2, got)
			}
		}
	}

	// Verify clearPolicyTrustedInErrorsAsRestores clears soft policyTrusted on knownNil
	// while preserving hardProvenNonNil and other restore flags.
	eaClear := flowState{reachable: true}
	eaClear.knownNil.set(0)
	eaClear.addProvenOkLink(vOk, 0)
	eaClear.addProvenFalseOkLink(vOk, 0)
	eaClear.addErrLink(vErr, 0)
	eaClear.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, policyTrusted: true})
	eaClear.setErrorsAsRestore(vErr, errorsAsRestore{target: 0, policyTrusted: true, postReportNonNil: true})
	eaClear.clearKnownNilOnPossibleNonNilWrite(0)
	if eaClear.knownNil.has(0) || len(eaClear.errLinks) != 0 {
		t.Fatalf("clearKnownNilOnPossibleNonNilWrite failed to clear knownNil/errLinks: %+v", eaClear)
	}
	if !eaClear.provenOkLinks[vOk].has(0) || !eaClear.provenFalseOkLinks[vOk].has(0) {
		t.Fatalf("clearKnownNilOnPossibleNonNilWrite must preserve provenOkLinks/provenFalseOkLinks: %+v", eaClear)
	}
	if _, exists := eaClear.errorsAsRestores[vOk]; exists {
		t.Fatalf("clearKnownNilOnPossibleNonNilWrite did not delete policyTrusted-only restore: %+v", eaClear.errorsAsRestores)
	}
	if r := eaClear.errorsAsRestores[vErr]; r.policyTrusted || !r.postReportNonNil {
		t.Fatalf("clearKnownNilOnPossibleNonNilWrite did not preserve non-policyTrusted restore bits: %+v", r)
	}
	eaNilMap := flowState{reachable: true}
	eaNilMap.knownNil.set(0)
	eaNilMap.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, policyTrusted: true})
	eaNilMap.clearKnownNilOnPossibleNonNilWrite(0)
	if eaNilMap.errorsAsRestores != nil {
		t.Fatalf("clearKnownNilOnPossibleNonNilWrite did not nil out empty errorsAsRestores: %+v", eaNilMap.errorsAsRestores)
	}

	// Verify clearKnownNilForNonTargetingCall clears knownNil, nil-alias links,
	// and knownNil restore bits while preserving non-nil companion links
	// (errLinks/okLinks/falseOkLinks/provenOkLinks/provenFalseOkLinks) and
	// non-knownNil errorsAsRestores.
	ntClear := flowState{reachable: true}
	ntClear.knownNil.set(0)
	ntClear.addErrLink(vErr, 0)
	ntClear.addOkLink(vOk, 0)
	ntClear.addFalseOkLink(vOk, 0)
	ntClear.addProvenOkLink(vOk, 0)
	ntClear.addProvenFalseOkLink(vOk, 0)
	ntClear.setTrueNilLinkSet(vOk, bit0)
	ntClear.setFalseNilLinkSet(vOk, bit0)
	ntClear.setTrueNilCheckLinkSet(vOk, bit0)
	ntClear.setFalseNilCheckLinkSet(vOk, bit0)
	ntClear.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, knownNil: true})
	ntClear.setErrorsAsRestore(vErr, errorsAsRestore{target: 0, knownNil: true, policyTrusted: true, postReportNonNil: true})
	ntClear.clearKnownNilForNonTargetingCall(0, false)
	if ntClear.knownNil.has(0) ||
		len(ntClear.trueNilLinks) != 0 || len(ntClear.falseNilLinks) != 0 ||
		len(ntClear.trueNilCheckLinks) != 0 || len(ntClear.falseNilCheckLinks) != 0 {
		t.Fatalf("clearKnownNilForNonTargetingCall failed to clear knownNil/nil-links: %+v", ntClear)
	}
	if !ntClear.demotedTrueNilLinks[vOk].has(0) || !ntClear.demotedFalseNilLinks[vOk].has(0) {
		t.Fatalf("clearKnownNilForNonTargetingCall(hardOnly=false) must move cleared nil-links to demoted*NilLinks: %+v", ntClear)
	}
	if !ntClear.errLinks[vErr].has(0) || !ntClear.okLinks[vOk].has(0) || !ntClear.falseOkLinks[vOk].has(0) ||
		!ntClear.provenOkLinks[vOk].has(0) || !ntClear.provenFalseOkLinks[vOk].has(0) {
		t.Fatalf("clearKnownNilForNonTargetingCall must preserve non-nil companion links: %+v", ntClear)
	}
	if _, exists := ntClear.errorsAsRestores[vOk]; exists {
		t.Fatalf("clearKnownNilForNonTargetingCall did not delete knownNil-only restore: %+v", ntClear.errorsAsRestores)
	}
	if r := ntClear.errorsAsRestores[vErr]; r.knownNil || !r.policyTrusted || !r.postReportNonNil {
		t.Fatalf("clearKnownNilForNonTargetingCall did not preserve non-knownNil restore bits: %+v", r)
	}
	ntNilMap := flowState{reachable: true}
	ntNilMap.knownNil.set(0)
	ntNilMap.setErrorsAsRestore(vOk, errorsAsRestore{target: 0, knownNil: true})
	ntNilMap.clearKnownNilForNonTargetingCall(0, true)
	if ntNilMap.errorsAsRestores != nil {
		t.Fatalf("clearKnownNilForNonTargetingCall did not nil out empty errorsAsRestores: %+v", ntNilMap.errorsAsRestores)
	}

	// Verify holderWrites map operations in clone/equal/meet/set/delete.
	var wtA, wtB writeTaint
	wtA.mut.set(0)
	wtB.refs.set(1)
	hw1 := flowState{reachable: true}
	hw1.addHolderTaint(kOkStore, holderTaint{writes: closureWriteMap{kErr: wtA}})
	hw1.addHolderTaint(kOkLog, holderTaint{mut: mutA})
	hw2 := flowState{reachable: true}
	hw2.addHolderTaint(kOkStore, holderTaint{writes: closureWriteMap{kErr: wtB}})
	if hw1.equal(hw2) {
		t.Fatal("distinct holderWrites states should not be equal")
	}
	hwMerged := meetFlowState(hw1, hw2)
	if !hwMerged.holderWrites[kOkStore][kErr].mut.has(0) || !hwMerged.holderWrites[kOkStore][kErr].refs.has(1) {
		t.Fatalf("meetFlowState failed to union holderWrites: %+v", hwMerged.holderWrites)
	}
	if !hwMerged.equal(hwMerged.clone()) {
		t.Fatal("cloned state with holderWrites should equal original")
	}
	hwMerged.setHolderTaint(kOkStore, holderTaint{})
	if len(hwMerged.holderWrites) != 0 {
		t.Fatalf("setHolderTaint with empty writes should delete entry: %+v", hwMerged.holderWrites)
	}
	hw1.deleteHolderSubtree(kOkStore)
	if len(hw1.holderWrites) != 0 || !hw1.holderMutates[kOkLog].has(0) {
		t.Fatalf("deleteHolderSubtree(store) should clear store only and keep sibling log: writes=%+v mut=%+v", hw1.holderWrites, hw1.holderMutates)
	}
	hw1.deleteHolderSubtree(kOk)
	if len(hw1.holderMutates) != 0 {
		t.Fatalf("deleteHolderSubtree(root) should clear all descendants: %+v", hw1.holderMutates)
	}

	// Verify holderReturns, holderRetRefs, depth capping, and write collapsing.
	var mutC bitSet
	mutC.set(2)
	retA := holderTaint{mut: mutA}
	retB := holderTaint{mut: mutB, refs: mutA}
	hr1 := flowState{reachable: true}
	hr1.addHolderTaint(kOkStore, holderTaint{retRefs: mutA, returns: &retA})
	hr2 := flowState{reachable: true}
	hr2.addHolderTaint(kOkStore, holderTaint{retRefs: mutB, returns: &retB})
	hr2.addHolderTaint(kOkLog, holderTaint{returns: &holderTaint{mut: mutC}})
	if hr1.equal(hr2) {
		t.Fatal("distinct holderReturns/holderRetRefs states should not be equal")
	}
	hrMerged := meetFlowState(hr1, hr2)
	if !hrMerged.holderRetRefs[kOkStore].has(0) || !hrMerged.holderRetRefs[kOkStore].has(1) {
		t.Fatalf("meetFlowState failed to union holderRetRefs: %+v", hrMerged.holderRetRefs)
	}
	if !hrMerged.holderReturns[kOkStore].mut.has(0) || !hrMerged.holderReturns[kOkStore].mut.has(1) || !hrMerged.holderReturns[kOkLog].mut.has(2) {
		t.Fatalf("meetFlowState failed to union holderReturns: %+v", hrMerged.holderReturns)
	}
	if !hrMerged.equal(hrMerged.clone()) {
		t.Fatal("cloned state with holderReturns/holderRetRefs should equal original")
	}
	hrMerged.deleteHolderSubtree(kOkStore)
	if _, ok := hrMerged.holderReturns[kOkStore]; ok || !hrMerged.holderReturns[kOkLog].mut.has(2) {
		t.Fatalf("deleteHolderSubtree(store) should delete store returns only: %+v", hrMerged.holderReturns)
	}
	hrMerged.setHolderTaint(kOkLog, holderTaint{})
	if len(hrMerged.holderReturns) != 0 {
		t.Fatalf("setHolderTaint with empty returns should delete entry: %+v", hrMerged.holderReturns)
	}

	// Verify deep write/return chains collapse conservatively at depth cap.
	deepLeaf := writeTaint{holderTaint: holderTaint{mut: mutC, returns: &holderTaint{mut: mutB, writes: closureWriteMap{kErr: {holderTaint: holderTaint{mut: mutA}}}}}}
	deepNested := holderTaint{
		writes: closureWriteMap{
			kOk: {
				holderTaint: holderTaint{
					writes: closureWriteMap{
						kOkStore: {
							holderTaint: holderTaint{
								writes: closureWriteMap{kOkLog: deepLeaf},
							},
						},
					},
				},
			},
		},
		returns: &holderTaint{
			returns: &holderTaint{
				returns: &holderTaint{
					mut:    mutC,
					writes: closureWriteMap{kErr: {holderTaint: holderTaint{mut: mutA}}},
				},
			},
		},
	}
	capped := capHolderTaint(deepNested, maxReturnTaintDepth, maxWriteTaintDepth)
	if !capped.writes[kOk].writes[kOkStore].mut.has(2) || !capped.writes[kOk].writes[kOkStore].mut.has(1) || !capped.writes[kOk].writes[kOkStore].mut.has(0) {
		t.Fatalf("capHolderTaint failed to collapse deep writes: %+v", capped.writes)
	}
	if capped.returns == nil || capped.returns.returns == nil || !capped.returns.returns.mut.has(2) || capped.returns.returns.returns != nil {
		t.Fatalf("capHolderTaint failed to collapse deep returns: %+v", capped.returns)
	}
	zeroCapped := capHolderTaint(holderTaint{returns: &holderTaint{writes: closureWriteMap{kErr: {holderTaint: holderTaint{mut: mutA}}}}}, 0, 0)
	if !zeroCapped.mut.has(0) || zeroCapped.returns != nil || len(zeroCapped.writes) != 0 {
		t.Fatalf("capHolderTaint(0, 0) failed to collapse return writes: %+v", zeroCapped)
	}

	// Verify holderAliases in clone/equal/meet/delete.
	ha1 := flowState{reachable: true}
	ha1.addHolderAliases(kOkStore, mutA)
	ha2 := flowState{reachable: true}
	ha2.addHolderAliases(kOkStore, mutB)
	if ha1.equal(ha2) {
		t.Fatal("distinct holderAliases states should not be equal")
	}
	haMerged := meetFlowState(ha1, ha2)
	if !haMerged.holderAliases[kOkStore].has(0) || !haMerged.holderAliases[kOkStore].has(1) {
		t.Fatalf("meetFlowState failed to union holderAliases: %+v", haMerged.holderAliases)
	}
	if !haMerged.equal(haMerged.clone()) {
		t.Fatal("cloned state with holderAliases should equal original")
	}
	haMerged.deleteHolderAliasSubtree(kOkStore)
	if len(haMerged.holderAliases) != 0 {
		t.Fatalf("deleteHolderAliasSubtree failed: %+v", haMerged.holderAliases)
	}

	// Verify setInfeasibleTrueBool / setInfeasibleFalseBool nil-safety, canonical
	// link clearing, objSetsEqual / intersectObjSets / remapObjSet edge cases.
	vOk2 := types.NewVar(token.NoPos, nil, "ok2", types.Typ[types.Bool])
	var infS flowState
	infS.reachable = true
	infS.setInfeasibleTrueBool(nil)
	infS.setInfeasibleFalseBool(nil)
	infS.addOkLink(vOk, 0)
	infS.addProvenOkLink(vOk, 0)
	infS.setTrueNilLinkSet(vOk, bit0)
	infS.setTrueNilCheckLinkSet(vOk, bit0)
	infS.setInfeasibleTrueBool(vOk)
	if len(infS.okLinks) != 0 || len(infS.provenOkLinks) != 0 || len(infS.trueNilLinks) != 0 || len(infS.trueNilCheckLinks) != 0 {
		t.Fatalf("setInfeasibleTrueBool must clear redundant true-outcome links: %+v", infS)
	}
	infS.addFalseOkLink(vOk2, 1)
	infS.addProvenFalseOkLink(vOk2, 1)
	infS.setFalseNilLinkSet(vOk2, bit1)
	infS.setFalseNilCheckLinkSet(vOk2, bit1)
	infS.setInfeasibleFalseBool(vOk2)
	if len(infS.falseOkLinks) != 0 || len(infS.provenFalseOkLinks) != 0 || len(infS.falseNilLinks) != 0 || len(infS.falseNilCheckLinks) != 0 {
		t.Fatalf("setInfeasibleFalseBool must clear redundant false-outcome links: %+v", infS)
	}
	if objSetsEqual(map[types.Object]struct{}{vOk: {}}, map[types.Object]struct{}{vOk2: {}}) {
		t.Fatal("objSetsEqual must reject distinct keys of equal length")
	}
	if got := intersectObjSets(map[types.Object]struct{}{vOk: {}, vOk2: {}}, map[types.Object]struct{}{vOk2: {}}); len(got) != 1 {
		t.Fatalf("intersectObjSets(larger, smaller) = %+v, want {vOk2}", got)
	}
	if got := remapObjSet(map[types.Object]struct{}{vOk: {}, vOk2: {}}, map[types.Object]bool{vOk: true}); len(got) != 1 {
		t.Fatalf("remapObjSet(skip vOk) = %+v, want {vOk2}", got)
	}

	// Exhaustive semilattice laws (idempotence, commutativity, associativity,
	// meet monotonicity) across canonical 1-pointer + infeasible-bool states.
	infStates := []flowState{{}}
	for valKind := range 4 { // 0=Unknown, 1=PolicyTrusted, 2=HardProven, 3=KnownNil
		for trueKind := range 5 { // 0=none, 1=infeasibleTrue, 2=provenOk+ok, 3=okOnly, 4=trueNil
			for falseKind := range 3 { // 0=none, 1=infeasibleFalse, 2=provenFalseOk
				if trueKind == 1 && falseKind == 1 {
					continue // both outcomes infeasible => unreachable bottom
				}
				s := flowState{reachable: true}
				switch valKind {
				case 1:
					s.setPolicyTrustedNonNil(0)
				case 2:
					s.setProvenNonNil(0)
				case 3:
					s.knownNil.set(0)
				}
				switch trueKind {
				case 1:
					s.setInfeasibleTrueBool(vOk)
				case 2:
					s.addProvenOkLink(vOk, 0)
					s.addOkLink(vOk, 0)
				case 3:
					s.addOkLink(vOk, 0)
				case 4:
					s.setTrueNilLinkSet(vOk, bit0)
				}
				switch falseKind {
				case 1:
					s.setInfeasibleFalseBool(vOk)
				case 2:
					s.addProvenFalseOkLink(vOk, 0)
					s.addFalseOkLink(vOk, 0)
				}
				infStates = append(infStates, s)
			}
		}
	}
	for i, a := range infStates {
		if !meetFlowState(a, a).equal(a) {
			t.Fatalf("infeasible-bool meet not idempotent on [%d]: %+v", i, a)
		}
		for j, b := range infStates {
			ab := meetFlowState(a, b)
			if !ab.equal(meetFlowState(b, a)) {
				t.Fatalf("infeasible-bool meet not commutative on (%d,%d): %+v vs %+v", i, j, ab, meetFlowState(b, a))
			}
			for k, c := range infStates {
				lhs := meetFlowState(ab, c)
				rhs := meetFlowState(a, meetFlowState(b, c))
				if !lhs.equal(rhs) {
					t.Fatalf("infeasible-bool meet not associative on (%d,%d,%d):\na=%+v\nb=%+v\nc=%+v\nlhs=%+v\nrhs=%+v",
						i, j, k, a, b, c, lhs, rhs)
				}
				if ab.equal(b) {
					ac := meetFlowState(a, c)
					bc := meetFlowState(b, c)
					if !meetFlowState(ac, bc).equal(bc) {
						t.Fatalf("infeasible-bool meet not monotone on (%d<=%d, c=%d): ac=%+v bc=%+v", i, j, k, ac, bc)
					}
				}
			}
		}
	}

	// Exhaustive 2-pointer (p0=0, p1=1) Phase-1a monotonicity with
	// infeasibleTrueBools / infeasibleFalseBools across compound && / || guards,
	// bool copy/negation, branching condIdent, and clearKnownNilOnPossibleNonNilWrite.
	const (
		p0 pathID = 0
		p1 pathID = 1
	)
	setPtrPhase1a := func(s *flowState, pid pathID, kind int) {
		switch kind {
		case 1:
			s.setProvenNonNil(pid)
		case 2:
			s.knownNil.set(pid)
		}
	}
	applyBoolFactsPhase1a := func(out *flowState, dst types.Object, facts boolOutcomeFacts) {
		delete(out.provenOkLinks, dst)
		delete(out.provenFalseOkLinks, dst)
		delete(out.trueNilLinks, dst)
		delete(out.falseNilLinks, dst)
		delete(out.infeasibleTrueBools, dst)
		delete(out.infeasibleFalseBools, dst)
		if facts.infeasibleTrue {
			out.setInfeasibleTrueBool(dst)
		} else {
			out.setProvenOkLinkSet(dst, facts.okProven)
			out.setTrueNilLinkSet(dst, facts.trueNil)
		}
		if facts.infeasibleFalse {
			out.setInfeasibleFalseBool(dst)
		} else {
			out.setProvenFalseOkLinkSet(dst, facts.falseProven)
			out.setFalseNilLinkSet(dst, facts.falseNil)
		}
	}
	condNilNeq := func(in flowState, pid pathID) (flowState, flowState) {
		if !in.reachable {
			return flowState{}, flowState{}
		}
		tS, fS := in.clone(), in.clone()
		if in.knownNil.has(pid) {
			tS = flowState{}
		} else {
			tS.setProvenNonNil(pid)
		}
		if in.isHardProvenNonNil(pid) {
			fS = flowState{}
		} else {
			fS.revokeAndMarkKnownNil(pid)
		}
		return tS, fS
	}
	condBoolPhase1a := func(in flowState, obj types.Object) (flowState, flowState) {
		if !in.reachable {
			return flowState{}, flowState{}
		}
		tS, fS := in.clone(), in.clone()
		if _, inf := in.infeasibleTrueBools[obj]; inf {
			tS = flowState{}
		} else {
			tS.applyNilLinks(tS.trueNilLinks, tS.trueNilCheckLinks, obj, true, false)
			tS.promoteOkLink(obj, true)
		}
		if _, inf := in.infeasibleFalseBools[obj]; inf {
			fS = flowState{}
		} else {
			fS.applyNilLinks(fS.falseNilLinks, fS.falseNilCheckLinks, obj, true, false)
			fS.promoteFalseOkLink(obj, true)
		}
		return tS, fS
	}
	evalCompoundAnd := func(in flowState) flowState {
		if !in.reachable {
			return flowState{}
		}
		tA, fA := condNilNeq(in, p0)
		tB, fB := condNilNeq(tA, p1)
		fAll := meetFlowState(fA, fB)
		facts := diffBoolOutcomeFacts(in, tB, fAll, false)
		out := meetFlowState(tB, fAll)
		if !out.reachable {
			return flowState{}
		}
		applyBoolFactsPhase1a(&out, vOk2, facts)
		return out
	}
	evalCompoundOrNil := func(in flowState) flowState {
		if !in.reachable {
			return flowState{}
		}
		fA, tA := condNilNeq(in, p0) // p0 == nil
		fB, tB := condNilNeq(fA, p1) // p1 == nil
		tAll := meetFlowState(tA, tB)
		facts := diffBoolOutcomeFacts(in, tAll, fB, false)
		out := meetFlowState(tAll, fB)
		if !out.reachable {
			return flowState{}
		}
		applyBoolFactsPhase1a(&out, vOk2, facts)
		return out
	}
	evalBoolCopy := func(in flowState, negate bool) flowState {
		if !in.reachable {
			return flowState{}
		}
		tS, fS := condBoolPhase1a(in, vOk)
		if negate {
			tS, fS = fS, tS
		}
		facts := diffBoolOutcomeFacts(in, tS, fS, false)
		out := meetFlowState(tS, fS)
		if !out.reachable {
			return flowState{}
		}
		applyBoolFactsPhase1a(&out, vOk2, facts)
		return out
	}

	var bit01 bitSet
	bit01.set(p0)
	bit01.set(p1)
	twoPtrStates := []flowState{{}}
	for k0 := range 3 {
		for k1 := range 3 {
			for bMode := range 9 {
				s := flowState{reachable: true}
				setPtrPhase1a(&s, p0, k0)
				setPtrPhase1a(&s, p1, k1)
				switch bMode {
				case 1:
					s.setInfeasibleTrueBool(vOk)
				case 2:
					s.setInfeasibleFalseBool(vOk)
				case 3:
					s.setProvenOkLinkSet(vOk, bit0)
				case 4:
					s.setProvenOkLinkSet(vOk, bit01)
				case 5:
					s.setProvenFalseOkLinkSet(vOk, bit01)
				case 6:
					s.setTrueNilLinkSet(vOk, bit0)
				case 7:
					s.setFalseNilLinkSet(vOk, bit1)
				case 8:
					s.setProvenOkLinkSet(vOk, bit01)
					s.setFalseNilLinkSet(vOk, bit0)
				}
				twoPtrStates = append(twoPtrStates, s)
			}
		}
	}
	checkMono := func(name string, i, j int, r1, r2 flowState) {
		if got := meetFlowState(r1, r2); !got.equal(r2) {
			t.Fatalf("2-ptr Phase-1a %s not monotone on (%d<=%d):\ns1=%+v\ns2=%+v\nr1=%+v\nr2=%+v\nmeet=%+v",
				name, i, j, twoPtrStates[i], twoPtrStates[j], r1, r2, got)
		}
	}
	checkSemanticMono := func(name string, i, j int, r1, r2 flowState) {
		if !r1.reachable {
			return // bottom <= anything
		}
		if !r2.reachable {
			t.Fatalf("2-ptr Phase-1a %s not monotone (r1 reachable while r2 bottom) on (%d<=%d):\ns1=%+v\ns2=%+v\nr1=%+v\nr2=%+v",
				name, i, j, twoPtrStates[i], twoPtrStates[j], r1, r2)
		}
		p1nn, p2nn := r1.provenNonNil(), r2.provenNonNil()
		diffNN := p2nn.clone()
		diffNN.andNot(p1nn)
		diffKN := r2.knownNil.clone()
		diffKN.andNot(r1.knownNil)
		if !diffNN.isEmpty() || !diffKN.isEmpty() {
			t.Fatalf("2-ptr Phase-1a %s lost hard facts on (%d<=%d):\nr1=%+v\nr2=%+v", name, i, j, r1, r2)
		}
		checkEff := func(label string, m1, m2 map[types.Object]bitSet, sat1, sat2 bitSet, top1, top2 map[types.Object]struct{}) {
			for _, key := range []types.Object{vOk, vOk2} {
				_, t1 := top1[key]
				_, t2 := top2[key]
				if t2 && !t1 {
					t.Fatalf("2-ptr Phase-1a %s lost %s TOP on (%d<=%d):\nr1=%+v\nr2=%+v", name, label, i, j, r1, r2)
				}
				if t1 {
					continue
				}
				e1 := m1[key].clone()
				e1.union(sat1)
				e2 := m2[key].clone()
				e2.union(sat2)
				missing := e2.clone()
				missing.andNot(e1)
				if !missing.isEmpty() {
					t.Fatalf("2-ptr Phase-1a %s lost %s effective links on (%d<=%d):\nr1=%+v\nr2=%+v", name, label, i, j, r1, r2)
				}
			}
		}
		checkEff("provenOkLinks", r1.provenOkLinks, r2.provenOkLinks, p1nn, p2nn, r1.infeasibleTrueBools, r2.infeasibleTrueBools)
		checkEff("provenFalseOkLinks", r1.provenFalseOkLinks, r2.provenFalseOkLinks, p1nn, p2nn, r1.infeasibleFalseBools, r2.infeasibleFalseBools)
		checkEff("trueNilLinks", r1.trueNilLinks, r2.trueNilLinks, r1.knownNil, r2.knownNil, r1.infeasibleTrueBools, r2.infeasibleTrueBools)
		checkEff("falseNilLinks", r1.falseNilLinks, r2.falseNilLinks, r1.knownNil, r2.knownNil, r1.infeasibleFalseBools, r2.infeasibleFalseBools)
	}
	for i, s1 := range twoPtrStates {
		if !meetFlowState(s1, s1).equal(s1) {
			t.Fatalf("2-ptr meet not idempotent on [%d]: %+v", i, s1)
		}
		for j, s2 := range twoPtrStates {
			ab := meetFlowState(s1, s2)
			if !ab.equal(meetFlowState(s2, s1)) {
				t.Fatalf("2-ptr meet not commutative on (%d,%d)", i, j)
			}
			if !ab.equal(s2) {
				continue
			}
			checkMono("compound_and", i, j, evalCompoundAnd(s1), evalCompoundAnd(s2))
			checkMono("compound_or_nil", i, j, evalCompoundOrNil(s1), evalCompoundOrNil(s2))
			checkMono("bool_copy", i, j, evalBoolCopy(s1, false), evalBoolCopy(s2, false))
			checkMono("bool_neg", i, j, evalBoolCopy(s1, true), evalBoolCopy(s2, true))
			t1, f1 := condBoolPhase1a(s1, vOk)
			t2, f2 := condBoolPhase1a(s2, vOk)
			checkSemanticMono("condIdent_true", i, j, t1, t2)
			checkSemanticMono("condIdent_false", i, j, f1, f2)
			c1, c2 := s1.clone(), s2.clone()
			c1.clearKnownNilOnPossibleNonNilWrite(p0)
			c2.clearKnownNilOnPossibleNonNilWrite(p0)
			checkMono("clearKnownNil(p0)", i, j, c1, c2)
			n1, n2 := s1.clone(), s2.clone()
			n1.clearKnownNilForNonTargetingCall(p0, true)
			n2.clearKnownNilForNonTargetingCall(p0, true)
			checkMono("clearKnownNilForNonTargetingCall(p0)", i, j, n1, n2)
		}
	}
}

func TestFlowStateFieldExhaustiveness(t *testing.T) {
	ptrType := types.NewPointer(types.Typ[types.Int])
	fnType := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	vDummy := types.NewVar(token.NoPos, nil, "dummy", ptrType)
	vPtr := types.NewVar(token.NoPos, nil, "p", ptrType)
	vPtr2 := types.NewVar(token.NoPos, nil, "p2", ptrType)
	vSliceDummy := types.NewVar(token.NoPos, nil, "xsDummy", types.NewSlice(ptrType))
	vSlice := types.NewVar(token.NoPos, nil, "xs", types.NewSlice(ptrType))
	vErr := types.NewVar(token.NoPos, nil, "err", errorType)
	vOk := types.NewVar(token.NoPos, nil, "ok", types.Typ[types.Bool])
	vHolder := types.NewVar(token.NoPos, nil, "h", fnType)
	vHolder2 := types.NewVar(token.NoPos, nil, "h2", fnType)
	vLocal := types.NewVar(token.NoPos, nil, "local", fnType)

	kDummy := holderKey{root: vDummy}
	kHolder := holderKey{root: vHolder}
	kHolder2 := holderKey{root: vHolder2}
	skDummy := starWriteKey{ref: kDummy, elemType: ptrType}
	skTarget := starWriteKey{ref: kHolder, elemType: ptrType}

	// Explicitly documented non-link fields exempt from killVar/applyPhasedArgMask link clearing checks.
	nonLinkFields := map[string]string{
		"reachable":             "control-flow reachability flag, not a companion/bool link map",
		"nonNil":                "per-path non-nil bitSet, not a companion/bool link map",
		"policyTrusted":         "per-path policy-trusted bitSet, not a companion/bool link map",
		"defaultOnlyTrusted":    "per-path default-mode-only policy-trusted subset bitSet, not a companion/bool link map",
		"postReportNonNil":      "per-path deduplication bitSet, not a companion/bool link map",
		"knownNil":              "per-path known-nil bitSet, not a companion/bool link map",
		"inBounds":              "per-path must-in-bounds bitSet, not a companion/bool link map",
		"priorNilCheck":         "per-path check history bitSet, not a companion/bool link map",
		"transferredPriorCheck": "per-path transferred check history bitSet, not a companion/bool link map",
		"maskedPriorCheck":      "per-path loop-masked check history bitSet, not a companion/bool link map",
		"nonStableLitNil":       "non-stable reaching literal-nil bitSet, not a companion/bool link map",
		"nonStableCovered":      "non-stable coverage bitSet, not a companion/bool link map",
		"nonStableChecked":      "non-stable check history bitSet, not a companion/bool link map",
		"nonStablePos":          "non-stable check/write position metadata map, not a companion/bool link map",
		"aliases":               "must-equal copy-alias partition map, cleared by killPaths/removeAliases, not keyed by companion bool/err",
		"sliceAliases":          "must-equal slice-header copy-alias map, cleared by killPathPrefix/killVar, not keyed by companion bool/err",
		"containers":            "per-container element non-nil summary map, not keyed by companion bool/err",
		"pathPolicy":            "per-path Phase-2 origin, local-nil-evidence, 6-bit check history, and [R-MSG] tier map, not keyed by companion bool/err",
		"holderState":           "closure/address-holder taint state, not a companion/bool link map",
	}

	// Verify linkMaps() registers every map[types.Object]bitSet field on flowState.
	var probeState flowState
	linkMapType := reflect.TypeOf(map[types.Object]bitSet(nil))
	reflectedLinkMaps := 0
	for i := range reflect.TypeOf(flowState{}).NumField() {
		if reflect.TypeOf(flowState{}).Field(i).Type == linkMapType {
			reflectedLinkMaps++
		}
	}
	if got := len(probeState.linkMaps()); got != reflectedLinkMaps {
		t.Fatalf("flowState.linkMaps() has %d entries, but flowState has %d map[types.Object]bitSet fields", got, reflectedLinkMaps)
	}

	// Explicitly documented fields intentionally omitted by remapStateToSub.
	remapOmittedFields := map[string]string{
		"inBounds":             "IIFE inline remapping lives in flow_iife.go (owned by parallel closure workstream); inBounds is re-derived per CFG",
		"sliceAliases":         "IIFE inline remapping lives in flow_iife.go (owned by parallel closure workstream); sliceAliases is scoped per CFG",
		"demotedTrueNilLinks":  "IIFE inline remapping lives in flow_iife.go (owned by parallel closure workstream); demoted nil-links are scoped per CFG",
		"demotedFalseNilLinks": "IIFE inline remapping lives in flow_iife.go (owned by parallel closure workstream); demoted nil-links are scoped per CFG",
	}

	// Explicitly documented fields intentionally omitted by adoptIIFEExitState.
	adoptOmittedFields := map[string]string{
		"reachable":            "callers handle unreachable IIFE exits before calling adoptIIFEExitState; adoptIIFEExitState leaves outer reachability untouched",
		"inBounds":             "IIFE exit projection lives in flow_iife.go (owned by parallel closure workstream); inBounds is re-derived per CFG",
		"sliceAliases":         "IIFE exit projection lives in flow_iife.go (owned by parallel closure workstream); sliceAliases is scoped per CFG",
		"demotedTrueNilLinks":  "IIFE exit projection lives in flow_iife.go (owned by parallel closure workstream); demoted nil-links are scoped per CFG",
		"demotedFalseNilLinks": "IIFE exit projection lives in flow_iife.go (owned by parallel closure workstream); demoted nil-links are scoped per CFG",
	}

	// Explicitly documented non-holder flow/guard/link fields never seeded by seedEnclosingKills.
	enclosingNonHolderFields := map[string]string{
		"reachable":             "enclosingKillSummary never seeds reachability",
		"nonNil":                "enclosingKillSummary never carries non-nil proofs into nested FuncLits",
		"policyTrusted":         "enclosingKillSummary never carries policy-trusted proofs into nested FuncLits",
		"defaultOnlyTrusted":    "enclosingKillSummary never carries default-mode-only policy-trusted proofs into nested FuncLits",
		"postReportNonNil":      "enclosingKillSummary never carries post-report deduplication bits into non-IIFE FuncLits",
		"knownNil":              "enclosingKillSummary never carries known-nil facts into nested FuncLits",
		"inBounds":              "enclosingKillSummary never carries inBounds facts into nested FuncLits",
		"priorNilCheck":         "nested FuncLits track their own priorNilCheck independently",
		"transferredPriorCheck": "nested FuncLits track their own transferredPriorCheck independently",
		"maskedPriorCheck":      "nested FuncLits track their own loop-masked priorNilCheck independently",
		"nonStableLitNil":       "enclosingKillSummary never carries non-stable literal-nil facts into nested FuncLits",
		"nonStableCovered":      "enclosingKillSummary never carries non-stable coverage into nested FuncLits",
		"nonStableChecked":      "enclosingKillSummary never carries non-stable check history into nested FuncLits",
		"nonStablePos":          "enclosingKillSummary never carries non-stable check/write positions into nested FuncLits",
		"aliases":               "enclosingKillSummary never carries copy-alias partitions into nested FuncLits",
		"sliceAliases":          "enclosingKillSummary never carries slice-header copy-alias partitions into nested FuncLits",
		"containers":            "enclosingKillSummary never carries container element summaries into nested FuncLits",
		"pathPolicy":            "enclosingKillSummary never carries Phase-2 pathPolicy annotations into nested FuncLits",
		"errLinks":              "enclosingKillSummary never carries errLinks into nested FuncLits",
		"errNotNilLinks":        "enclosingKillSummary never carries errNotNilLinks into nested FuncLits",
		"defaultErrLinks":       "enclosingKillSummary never carries defaultErrLinks into nested FuncLits",
		"defaultErrNotNilLinks": "enclosingKillSummary never carries defaultErrNotNilLinks into nested FuncLits",
		"okLinks":               "enclosingKillSummary never carries okLinks into nested FuncLits",
		"falseOkLinks":          "enclosingKillSummary never carries falseOkLinks into nested FuncLits",
		"defaultOkLinks":        "enclosingKillSummary never carries defaultOkLinks into nested FuncLits",
		"defaultFalseOkLinks":   "enclosingKillSummary never carries defaultFalseOkLinks into nested FuncLits",
		"provenOkLinks":         "enclosingKillSummary never carries provenOkLinks into nested FuncLits",
		"provenFalseOkLinks":    "enclosingKillSummary never carries provenFalseOkLinks into nested FuncLits",
		"trueNilLinks":          "enclosingKillSummary never carries trueNilLinks into nested FuncLits",
		"falseNilLinks":         "enclosingKillSummary never carries falseNilLinks into nested FuncLits",
		"trueNilCheckLinks":     "enclosingKillSummary never carries trueNilCheckLinks into nested FuncLits",
		"falseNilCheckLinks":    "enclosingKillSummary never carries falseNilCheckLinks into nested FuncLits",
		"demotedTrueNilLinks":   "enclosingKillSummary never carries demotedTrueNilLinks into nested FuncLits",
		"demotedFalseNilLinks":  "enclosingKillSummary never carries demotedFalseNilLinks into nested FuncLits",
		"infeasibleTrueBools":   "enclosingKillSummary never carries infeasibleTrueBools into nested FuncLits",
		"infeasibleFalseBools":  "enclosingKillSummary never carries infeasibleFalseBools into nested FuncLits",
		"errorsAsRestores":      "enclosingKillSummary never carries errors.As restore links into nested FuncLits",
	}

	// Use bit >= 64 (overflow hi slice) in clone/equal checks to verify bitSet
	// heap slices are deep-copied as well as inline lo words and maps.
	const (
		hiBitA pathID = 65
		hiBitB pathID = 66
	)
	makeHiSet := func(ids ...pathID) bitSet {
		var bs bitSet
		for _, id := range ids {
			bs.set(id)
		}
		return bs
	}
	makeZeroSet := func() bitSet {
		var bs bitSet
		bs.set(0)
		return bs
	}

	type fieldSpec struct {
		// base returns the baseline reachable state for equal/clone testing.
		base func() flowState
		// set perturbs ONLY this field from base (preserving invariants).
		set func(s *flowState)
		// mutate mutates this field's backing storage on a cloned state so
		// aliasing bugs in clone() corrupt the original state.
		mutate func(s *flowState)
		// checkMeet verifies meetFlowState semantics for this field.
		checkMeet func(t *testing.T)
		// setForRemap populates this field on an outer state using ID 0 from
		// outer's tables (vPtr / kHolder / skTarget).
		setForRemap func(s *flowState)
		// verifyRemap checks that remapStateToSub translated outer ID 0 to sub ID 1.
		verifyRemap func(t *testing.T, got flowState, sub *funcFlow)
		// setForAdopt populates this field on a sub-function exit state using
		// ID 0 from sub's tables (vPtr / kHolder2 / skTarget); defaults to
		// setForRemap when nil.
		setForAdopt func(s *flowState)
		// verifyAdopt checks that adoptIIFEExitState translated sub ID 0 to outer ID 1.
		verifyAdopt func(t *testing.T, got flowState, outer *funcFlow)
		// seedSummary populates ONLY this holder field on an enclosingKillSummary
		// (nil for fields in enclosingNonHolderFields).
		seedSummary func(enc *enclosingKillSummary)
		// verifySeed checks that seedEnclosingKills translated outer ID 0 to child ID 1.
		verifySeed func(t *testing.T, dst flowState, child *funcFlow)
	}

	defaultBase := func() flowState { return flowState{reachable: true} }

	specs := map[string]fieldSpec{
		"reachable": {
			base:   defaultBase,
			set:    func(s *flowState) { s.reachable = false },
			mutate: func(s *flowState) { s.reachable = true },
			checkMeet: func(t *testing.T) {
				s := flowState{reachable: true, nonNil: makeHiSet(hiBitA)}
				if !meetFlowState(flowState{}, s).equal(s) || !meetFlowState(s, flowState{}).equal(s) {
					t.Fatal("meetFlowState with unreachable bottom must return the reachable operand")
				}
			},
			setForRemap: func(s *flowState) { s.reachable = true },
			verifyRemap: func(t *testing.T, got flowState, _ *funcFlow) {
				if !got.reachable {
					t.Fatal("remapStateToSub lost reachable=true")
				}
			},
		},
		"nonNil": {
			base:   defaultBase,
			set:    func(s *flowState) { s.nonNil = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.nonNil.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, nonNil: makeHiSet(0, 1)}
				b := flowState{reachable: true, nonNil: makeHiSet(1, 2)}
				m := meetFlowState(a, b)
				if m.nonNil.has(0) || !m.nonNil.has(1) || m.nonNil.has(2) {
					t.Fatalf("meetFlowState nonNil = %+v, want {1}", m.nonNil)
				}
			},
			setForRemap: func(s *flowState) { s.nonNil = makeZeroSet() },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.nonNil.has(id) {
					t.Fatalf("remapStateToSub nonNil = %+v, want bit %d", got.nonNil, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.nonNil.has(id) || got.nonNil.has(0) {
					t.Fatalf("adoptIIFEExitState nonNil = %+v, want bit %d only", got.nonNil, id)
				}
			},
		},
		"policyTrusted": {
			base: func() flowState {
				return flowState{reachable: true, nonNil: makeHiSet(hiBitA)}
			},
			set:    func(s *flowState) { s.policyTrusted = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.policyTrusted.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				proven := flowState{reachable: true, nonNil: makeHiSet(0, 1)}
				trusted := flowState{reachable: true, nonNil: makeHiSet(0), policyTrusted: makeHiSet(0)}
				m := meetFlowState(proven, trusted)
				if !m.nonNil.has(0) || !m.policyTrusted.has(0) || m.nonNil.has(1) || m.policyTrusted.has(1) {
					t.Fatalf("meetFlowState policyTrusted = %+v", m)
				}
			},
			setForRemap: func(s *flowState) {
				s.nonNil = makeZeroSet()
				s.policyTrusted = makeZeroSet()
			},
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.policyTrusted.has(id) {
					t.Fatalf("remapStateToSub policyTrusted = %+v, want bit %d", got.policyTrusted, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.policyTrusted.has(id) || got.policyTrusted.has(0) {
					t.Fatalf("adoptIIFEExitState policyTrusted = %+v, want bit %d only", got.policyTrusted, id)
				}
			},
		},
		"defaultOnlyTrusted": {
			base: func() flowState {
				return flowState{reachable: true, nonNil: makeHiSet(hiBitA), policyTrusted: makeHiSet(hiBitA)}
			},
			set:    func(s *flowState) { s.defaultOnlyTrusted = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.defaultOnlyTrusted.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				proven := flowState{reachable: true, nonNil: makeHiSet(0, 1)}
				defOnly := flowState{reachable: true, nonNil: makeHiSet(0), policyTrusted: makeHiSet(0), defaultOnlyTrusted: makeHiSet(0)}
				m := meetFlowState(proven, defOnly)
				if !m.nonNil.has(0) || !m.policyTrusted.has(0) || !m.defaultOnlyTrusted.has(0) || m.defaultOnlyTrusted.has(1) {
					t.Fatalf("meetFlowState defaultOnlyTrusted = %+v", m)
				}
			},
			setForRemap: func(s *flowState) {
				s.nonNil = makeZeroSet()
				s.policyTrusted = makeZeroSet()
				s.defaultOnlyTrusted = makeZeroSet()
			},
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultOnlyTrusted.has(id) {
					t.Fatalf("remapStateToSub defaultOnlyTrusted = %+v, want bit %d", got.defaultOnlyTrusted, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultOnlyTrusted.has(id) || got.defaultOnlyTrusted.has(0) {
					t.Fatalf("adoptIIFEExitState defaultOnlyTrusted = %+v, want bit %d only", got.defaultOnlyTrusted, id)
				}
			},
		},
		"postReportNonNil": {
			base:   defaultBase,
			set:    func(s *flowState) { s.postReportNonNil = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.postReportNonNil.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, postReportNonNil: makeHiSet(0, 1)}
				b := flowState{reachable: true, postReportNonNil: makeHiSet(1, 2), nonNil: makeHiSet(0)}
				m := meetFlowState(a, b)
				if m.postReportNonNil.has(0) || !m.postReportNonNil.has(1) || m.postReportNonNil.has(2) || m.nonNil.has(0) {
					t.Fatalf("meetFlowState postReportNonNil = %+v, nonNil = %+v, want strict intersection pr={1} nn={}", m.postReportNonNil, m.nonNil)
				}
			},
			setForRemap: func(s *flowState) { s.postReportNonNil = makeZeroSet() },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.postReportNonNil.has(id) {
					t.Fatalf("remapStateToSub postReportNonNil = %+v, want bit %d", got.postReportNonNil, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.postReportNonNil.has(id) || got.postReportNonNil.has(0) {
					t.Fatalf("adoptIIFEExitState postReportNonNil = %+v, want bit %d only", got.postReportNonNil, id)
				}
			},
		},
		"knownNil": {
			base:   defaultBase,
			set:    func(s *flowState) { s.knownNil = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.knownNil.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, knownNil: makeHiSet(0, 1)}
				b := flowState{reachable: true, knownNil: makeHiSet(1, 2)}
				m := meetFlowState(a, b)
				if m.knownNil.has(0) || !m.knownNil.has(1) || m.knownNil.has(2) {
					t.Fatalf("meetFlowState knownNil = %+v, want {1}", m.knownNil)
				}
			},
			setForRemap: func(s *flowState) { s.knownNil = makeZeroSet() },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.knownNil.has(id) {
					t.Fatalf("remapStateToSub knownNil = %+v, want bit %d", got.knownNil, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.knownNil.has(id) || got.knownNil.has(0) {
					t.Fatalf("adoptIIFEExitState knownNil = %+v, want bit %d only", got.knownNil, id)
				}
			},
		},
		"inBounds": {
			base:   defaultBase,
			set:    func(s *flowState) { s.inBounds = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.inBounds.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, inBounds: makeHiSet(0, 1)}
				b := flowState{reachable: true, inBounds: makeHiSet(1, 2)}
				m := meetFlowState(a, b)
				if m.inBounds.has(0) || !m.inBounds.has(1) || m.inBounds.has(2) {
					t.Fatalf("meetFlowState inBounds = %+v, want {1}", m.inBounds)
				}
			},
			setForRemap: func(s *flowState) { s.inBounds = makeZeroSet() },
		},
		"priorNilCheck": {
			base:   defaultBase,
			set:    func(s *flowState) { s.priorNilCheck = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.priorNilCheck.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, priorNilCheck: makeHiSet(0)}
				b := flowState{reachable: true, priorNilCheck: makeHiSet(1)}
				m := meetFlowState(a, b)
				if !m.priorNilCheck.has(0) || !m.priorNilCheck.has(1) {
					t.Fatalf("meetFlowState priorNilCheck = %+v, want {0,1}", m.priorNilCheck)
				}
			},
			setForRemap: func(s *flowState) { s.priorNilCheck = makeZeroSet() },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.priorNilCheck.has(id) {
					t.Fatalf("remapStateToSub priorNilCheck = %+v, want bit %d", got.priorNilCheck, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.priorNilCheck.has(id) || got.priorNilCheck.has(0) {
					t.Fatalf("adoptIIFEExitState priorNilCheck = %+v, want bit %d only", got.priorNilCheck, id)
				}
			},
		},
		"transferredPriorCheck": {
			base:   defaultBase,
			set:    func(s *flowState) { s.transferredPriorCheck = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.transferredPriorCheck.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, transferredPriorCheck: makeHiSet(0)}
				b := flowState{reachable: true, transferredPriorCheck: makeHiSet(1)}
				m := meetFlowState(a, b)
				if !m.transferredPriorCheck.has(0) || !m.transferredPriorCheck.has(1) {
					t.Fatalf("meetFlowState transferredPriorCheck = %+v, want {0,1}", m.transferredPriorCheck)
				}
			},
			setForRemap: func(s *flowState) { s.transferredPriorCheck = makeZeroSet() },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.transferredPriorCheck.has(id) {
					t.Fatalf("remapStateToSub transferredPriorCheck = %+v, want bit %d", got.transferredPriorCheck, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.transferredPriorCheck.has(id) || got.transferredPriorCheck.has(0) {
					t.Fatalf("adoptIIFEExitState transferredPriorCheck = %+v, want bit %d only", got.transferredPriorCheck, id)
				}
			},
		},
		"aliases": {
			base: defaultBase,
			set: func(s *flowState) {
				s.aliases = aliasMap{makeAliasPair(hiBitA, hiBitB): linkU}
			},
			mutate: func(s *flowState) {
				s.aliases[makeAliasPair(hiBitA, hiBitB)] = linkNT
			},
			checkMeet: func(t *testing.T) {
				p := makeAliasPair(0, 1)
				a := flowState{reachable: true, aliases: aliasMap{p: linkU, makeAliasPair(0, 2): linkU}}
				b := flowState{reachable: true, aliases: aliasMap{p: linkNT}}
				m := meetFlowState(a, b)
				if len(m.aliases) != 1 || m.aliases[p] != (linkU|linkNT) {
					t.Fatalf("meetFlowState aliases = %+v, want {%v: U|NT}", m.aliases, p)
				}
			},
			setForRemap: func(s *flowState) {
				s.aliases = aliasMap{makeAliasPair(0, 1): linkU}
			},
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				id1, ok1 := sub.paths.lookupVar(vPtr)
				id2, ok2 := sub.paths.lookupVar(vPtr2)
				if !ok1 || !ok2 || got.aliases[makeAliasPair(id1, id2)] != linkU {
					t.Fatalf("remapStateToSub aliases = %+v, want (%d,%d)=U", got.aliases, id1, id2)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				id1, ok1 := outer.paths.lookupVar(vPtr)
				id2, ok2 := outer.paths.lookupVar(vPtr2)
				if !ok1 || !ok2 || got.aliases[makeAliasPair(id1, id2)] != linkU {
					t.Fatalf("adoptIIFEExitState aliases = %+v, want (%d,%d)=U", got.aliases, id1, id2)
				}
			},
		},
		"sliceAliases": {
			base: defaultBase,
			set: func(s *flowState) {
				s.sliceAliases = aliasMap{makeAliasPair(hiBitA, hiBitB): linkU}
			},
			mutate: func(s *flowState) {
				s.sliceAliases[makeAliasPair(hiBitA, hiBitB)] = linkNT
			},
			checkMeet: func(t *testing.T) {
				p := makeAliasPair(0, 1)
				a := flowState{reachable: true, sliceAliases: aliasMap{p: linkU, makeAliasPair(0, 2): linkU}}
				b := flowState{reachable: true, sliceAliases: aliasMap{p: linkNT}}
				m := meetFlowState(a, b)
				if len(m.sliceAliases) != 1 || m.sliceAliases[p] != (linkU|linkNT) {
					t.Fatalf("meetFlowState sliceAliases = %+v, want {%v: U|NT}", m.sliceAliases, p)
				}
			},
			setForRemap: func(s *flowState) {
				s.sliceAliases = aliasMap{makeAliasPair(0, 1): linkU}
			},
		},
		"containers": {
			base: defaultBase,
			set: func(s *flowState) {
				s.containers = containerStateMap{hiBitA: {allElemsHard: true, knownLen: 2, initConst: makeHiSet(0, 1)}}
			},
			mutate: func(s *flowState) {
				f := s.containers[hiBitA]
				f.initConst.set(hiBitB)
				s.containers[hiBitA] = f
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, containers: containerStateMap{0: {allElemsHard: true, knownLen: 2}}}
				b := flowState{reachable: true, containers: containerStateMap{0: {allElemsSoft: true, knownLen: 2}}}
				m := meetFlowState(a, b)
				if f := m.containers[0]; f.allElemsHard || !f.allElemsSoft || f.knownLen != 2 {
					t.Fatalf("meetFlowState containers = %+v, want {allElemsSoft:true, knownLen:2}", f)
				}
			},
			setForRemap: func(s *flowState) {
				s.containers = containerStateMap{0: {allElemsHard: true, knownLen: 1}}
			},
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.containers.lookup(bareVarPath(vSlice)); !ok || id != 1 || !got.containers[id].allElemsHard {
					t.Fatalf("remapStateToSub containers = %+v, want id %d allElemsHard", got.containers, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.containers.lookup(bareVarPath(vSlice)); !ok || id != 1 || !got.containers[id].allElemsHard || got.containers[0].allElemsHard {
					t.Fatalf("adoptIIFEExitState containers = %+v, want id %d allElemsHard only", got.containers, id)
				}
			},
		},
		"maskedPriorCheck": {
			base:   defaultBase,
			set:    func(s *flowState) { s.maskedPriorCheck = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.maskedPriorCheck.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, maskedPriorCheck: makeHiSet(0)}
				b := flowState{reachable: true, maskedPriorCheck: makeHiSet(1)}
				m := meetFlowState(a, b)
				if !m.maskedPriorCheck.has(0) || !m.maskedPriorCheck.has(1) {
					t.Fatalf("meetFlowState maskedPriorCheck = %+v, want {0,1}", m.maskedPriorCheck)
				}
			},
			setForRemap: func(s *flowState) { s.maskedPriorCheck = makeZeroSet() },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.maskedPriorCheck.has(id) {
					t.Fatalf("remapStateToSub maskedPriorCheck = %+v, want bit %d", got.maskedPriorCheck, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.maskedPriorCheck.has(id) || got.maskedPriorCheck.has(0) {
					t.Fatalf("adoptIIFEExitState maskedPriorCheck = %+v, want bit %d only", got.maskedPriorCheck, id)
				}
			},
		},
		"nonStableLitNil": {
			base:   defaultBase,
			set:    func(s *flowState) { s.nonStableLitNil = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.nonStableLitNil.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, nonStableLitNil: makeHiSet(0)}
				b := flowState{reachable: true, nonStableLitNil: makeHiSet(1)}
				m := meetFlowState(a, b)
				if !m.nonStableLitNil.has(0) || !m.nonStableLitNil.has(1) {
					t.Fatalf("meetFlowState nonStableLitNil = %+v, want {0,1}", m.nonStableLitNil)
				}
			},
			setForRemap: func(s *flowState) { s.nonStableLitNil = makeZeroSet() },
			verifyRemap: func(t *testing.T, got flowState, _ *funcFlow) {
				if !got.nonStableLitNil.has(1) || got.nonStableLitNil.has(0) {
					t.Fatalf("remapStateToSub nonStableLitNil = %+v, want bit 1 only", got.nonStableLitNil)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, _ *funcFlow) {
				if !got.nonStableLitNil.has(1) || got.nonStableLitNil.has(0) {
					t.Fatalf("adoptIIFEExitState nonStableLitNil = %+v, want bit 1 only", got.nonStableLitNil)
				}
			},
		},
		"nonStableCovered": {
			base:   defaultBase,
			set:    func(s *flowState) { s.nonStableCovered = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.nonStableCovered.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, nonStableCovered: makeHiSet(0, 1)}
				b := flowState{reachable: true, nonStableCovered: makeHiSet(1, 2)}
				m := meetFlowState(a, b)
				if m.nonStableCovered.has(0) || !m.nonStableCovered.has(1) || m.nonStableCovered.has(2) {
					t.Fatalf("meetFlowState nonStableCovered = %+v, want {1}", m.nonStableCovered)
				}
			},
			setForRemap: func(s *flowState) { s.nonStableCovered = makeZeroSet() },
			verifyRemap: func(t *testing.T, got flowState, _ *funcFlow) {
				if !got.nonStableCovered.has(1) || got.nonStableCovered.has(0) {
					t.Fatalf("remapStateToSub nonStableCovered = %+v, want bit 1 only", got.nonStableCovered)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, _ *funcFlow) {
				if !got.nonStableCovered.has(1) || got.nonStableCovered.has(0) {
					t.Fatalf("adoptIIFEExitState nonStableCovered = %+v, want bit 1 only", got.nonStableCovered)
				}
			},
		},
		"nonStableChecked": {
			base:   defaultBase,
			set:    func(s *flowState) { s.nonStableChecked = makeHiSet(hiBitA) },
			mutate: func(s *flowState) { s.nonStableChecked.set(hiBitB) },
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, nonStableChecked: makeHiSet(0)}
				b := flowState{reachable: true, nonStableChecked: makeHiSet(1)}
				m := meetFlowState(a, b)
				if !m.nonStableChecked.has(0) || !m.nonStableChecked.has(1) {
					t.Fatalf("meetFlowState nonStableChecked = %+v, want {0,1}", m.nonStableChecked)
				}
			},
			setForRemap: func(s *flowState) { s.nonStableChecked = makeZeroSet() },
			verifyRemap: func(t *testing.T, got flowState, _ *funcFlow) {
				if !got.nonStableChecked.has(1) || got.nonStableChecked.has(0) {
					t.Fatalf("remapStateToSub nonStableChecked = %+v, want bit 1 only", got.nonStableChecked)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, _ *funcFlow) {
				if !got.nonStableChecked.has(1) || got.nonStableChecked.has(0) {
					t.Fatalf("adoptIIFEExitState nonStableChecked = %+v, want bit 1 only", got.nonStableChecked)
				}
			},
		},
		"nonStablePos": {
			base:   defaultBase,
			set:    func(s *flowState) { s.nonStablePos = map[pathID]nonStablePos{hiBitA: {checkPos: token.Pos(10)}} },
			mutate: func(s *flowState) { s.nonStablePos[hiBitB] = nonStablePos{writePos: token.Pos(20)} },
			checkMeet: func(t *testing.T) {
				a := flowState{
					reachable:        true,
					nonStableChecked: makeHiSet(0),
					nonStableCovered: makeHiSet(1),
					nonStablePos: map[pathID]nonStablePos{
						0: {checkPos: token.Pos(30)},
						1: {writePos: token.Pos(15)},
					},
				}
				b := flowState{
					reachable:        true,
					nonStableChecked: makeHiSet(0),
					nonStableCovered: makeHiSet(1),
					nonStablePos: map[pathID]nonStablePos{
						0: {checkPos: token.Pos(12)},
						1: {writePos: token.Pos(25)},
					},
				}
				m := meetFlowState(a, b)
				if m.nonStablePos[0].checkPos != token.Pos(12) || m.nonStablePos[1].writePos != token.Pos(15) {
					t.Fatalf("meetFlowState nonStablePos = %+v, want 0.check=12 1.write=15", m.nonStablePos)
				}
			},
			setForRemap: func(s *flowState) { s.nonStablePos = map[pathID]nonStablePos{0: {checkPos: token.Pos(42)}} },
			verifyRemap: func(t *testing.T, got flowState, _ *funcFlow) {
				if got.nonStablePos[1].checkPos != token.Pos(42) || got.nonStablePos[0].checkPos != token.NoPos {
					t.Fatalf("remapStateToSub nonStablePos = %+v, want key 1 checkPos=42", got.nonStablePos)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, _ *funcFlow) {
				if got.nonStablePos[1].checkPos != token.Pos(42) || got.nonStablePos[0].checkPos != token.NoPos {
					t.Fatalf("adoptIIFEExitState nonStablePos = %+v, want key 1 checkPos=42", got.nonStablePos)
				}
			},
		},
		"pathPolicy": {
			base: defaultBase,
			set: func(s *flowState) {
				s.setPathPolicy(hiBitA, pathPolicyState{
					slot:    makeSlotFromToken(OriginToken{Kind: OriginExportedParam, Depth: ExportedDepth0}, false),
					hasSlot: true,
				})
			},
			mutate: func(s *flowState) {
				s.setPathPolicy(hiBitB, pathPolicyState{
					slot:    makeSlotFromToken(OriginToken{Kind: OriginLocalVar, Depth: ExportedDepthInf}, false),
					hasSlot: true,
				})
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true}
				a.setPathPolicy(0, pathPolicyState{
					slot:    makeSlotFromToken(OriginToken{Kind: OriginExportedParam, Depth: ExportedDepth0}, false),
					hasSlot: true,
				})
				b := flowState{reachable: true}
				b.setPathPolicy(0, pathPolicyState{
					slot:    makeSlotFromToken(OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, LocalNilEv: true}, false),
					hasSlot: true,
				})
				m := meetFlowState(a, b)
				ps, ok := m.getPathPolicy(0)
				if !ok || !ps.slot.LocalNilEv || !ps.slot.Unguarded.Has(OriginExportedParam) || !ps.slot.Unguarded.Has(OriginExplicitNilAssign) {
					t.Fatalf("meetFlowState pathPolicy[0] = %+v, want joined LocalNilEv and origins", ps)
				}
			},
			setForRemap: func(s *flowState) {
				s.setPathPolicy(0, pathPolicyState{
					slot:    makeSlotFromToken(OriginToken{Kind: OriginExportedParam, Depth: ExportedDepth0}, false),
					hasSlot: true,
				})
			},
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				id, ok := sub.paths.lookupVar(vPtr)
				ps, _ := got.getPathPolicy(id)
				if !ok || id != 1 || !ps.slot.Unguarded.Has(OriginExportedParam) {
					t.Fatalf("remapStateToSub pathPolicy = %+v, want OriginExportedParam at id %d", got.pathPolicy, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				id, ok := outer.paths.lookupVar(vPtr)
				ps, _ := got.getPathPolicy(id)
				ps0, _ := got.getPathPolicy(0)
				if !ok || id != 1 || !ps.slot.Unguarded.Has(OriginExportedParam) || ps0.hasSlot {
					t.Fatalf("adoptIIFEExitState pathPolicy = %+v, want OriginExportedParam at id %d only", got.pathPolicy, id)
				}
			},
		},
		"errLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.errLinks = map[types.Object]bitSet{vErr: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.errLinks[vErr]
				bs.set(hiBitB)
				s.errLinks[vErr] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, errLinks: map[types.Object]bitSet{vErr: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(1), errLinks: map[types.Object]bitSet{vErr: makeHiSet(0)}}
				m := meetFlowState(a, b)
				if !m.errLinks[vErr].has(0) || !m.errLinks[vErr].has(1) {
					t.Fatalf("meetFlowState errLinks = %+v, want {0,1}", m.errLinks)
				}
			},
			setForRemap: func(s *flowState) { s.errLinks = map[types.Object]bitSet{vErr: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.errLinks[vErr].has(id) {
					t.Fatalf("remapStateToSub errLinks = %+v, want bit %d", got.errLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.errLinks[vErr].has(id) || got.errLinks[vErr].has(0) {
					t.Fatalf("adoptIIFEExitState errLinks = %+v, want bit %d only", got.errLinks, id)
				}
			},
		},
		"errNotNilLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.errNotNilLinks = map[types.Object]bitSet{vErr: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.errNotNilLinks[vErr]
				bs.set(hiBitB)
				s.errNotNilLinks[vErr] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, errNotNilLinks: map[types.Object]bitSet{vErr: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(1), errNotNilLinks: map[types.Object]bitSet{vErr: makeHiSet(0)}}
				m := meetFlowState(a, b)
				if !m.errNotNilLinks[vErr].has(0) || !m.errNotNilLinks[vErr].has(1) {
					t.Fatalf("meetFlowState errNotNilLinks = %+v, want {0,1}", m.errNotNilLinks)
				}
			},
			setForRemap: func(s *flowState) { s.errNotNilLinks = map[types.Object]bitSet{vErr: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.errNotNilLinks[vErr].has(id) {
					t.Fatalf("remapStateToSub errNotNilLinks = %+v, want bit %d", got.errNotNilLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.errNotNilLinks[vErr].has(id) || got.errNotNilLinks[vErr].has(0) {
					t.Fatalf("adoptIIFEExitState errNotNilLinks = %+v, want bit %d only", got.errNotNilLinks, id)
				}
			},
		},
		"defaultErrLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.defaultErrLinks = map[types.Object]bitSet{vErr: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.defaultErrLinks[vErr]
				bs.set(hiBitB)
				s.defaultErrLinks[vErr] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, defaultErrLinks: map[types.Object]bitSet{vErr: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(1), defaultErrLinks: map[types.Object]bitSet{vErr: makeHiSet(0)}}
				m := meetFlowState(a, b)
				if !m.defaultErrLinks[vErr].has(0) || !m.defaultErrLinks[vErr].has(1) {
					t.Fatalf("meetFlowState defaultErrLinks = %+v, want {0,1}", m.defaultErrLinks)
				}
			},
			setForRemap: func(s *flowState) { s.defaultErrLinks = map[types.Object]bitSet{vErr: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultErrLinks[vErr].has(id) {
					t.Fatalf("remapStateToSub defaultErrLinks = %+v, want bit %d", got.defaultErrLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultErrLinks[vErr].has(id) || got.defaultErrLinks[vErr].has(0) {
					t.Fatalf("adoptIIFEExitState defaultErrLinks = %+v, want bit %d only", got.defaultErrLinks, id)
				}
			},
		},
		"defaultErrNotNilLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.defaultErrNotNilLinks = map[types.Object]bitSet{vErr: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.defaultErrNotNilLinks[vErr]
				bs.set(hiBitB)
				s.defaultErrNotNilLinks[vErr] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, defaultErrNotNilLinks: map[types.Object]bitSet{vErr: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(1), defaultErrNotNilLinks: map[types.Object]bitSet{vErr: makeHiSet(0)}}
				m := meetFlowState(a, b)
				if !m.defaultErrNotNilLinks[vErr].has(0) || !m.defaultErrNotNilLinks[vErr].has(1) {
					t.Fatalf("meetFlowState defaultErrNotNilLinks = %+v, want {0,1}", m.defaultErrNotNilLinks)
				}
			},
			setForRemap: func(s *flowState) { s.defaultErrNotNilLinks = map[types.Object]bitSet{vErr: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultErrNotNilLinks[vErr].has(id) {
					t.Fatalf("remapStateToSub defaultErrNotNilLinks = %+v, want bit %d", got.defaultErrNotNilLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultErrNotNilLinks[vErr].has(id) || got.defaultErrNotNilLinks[vErr].has(0) {
					t.Fatalf("adoptIIFEExitState defaultErrNotNilLinks = %+v, want bit %d only", got.defaultErrNotNilLinks, id)
				}
			},
		},
		"okLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.okLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.okLinks[vOk]
				bs.set(hiBitB)
				s.okLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, okLinks: map[types.Object]bitSet{vOk: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(1), okLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				m := meetFlowState(a, b)
				if !m.okLinks[vOk].has(0) || !m.okLinks[vOk].has(1) {
					t.Fatalf("meetFlowState okLinks = %+v, want {0,1}", m.okLinks)
				}
			},
			setForRemap: func(s *flowState) { s.okLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.okLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub okLinks = %+v, want bit %d", got.okLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.okLinks[vOk].has(id) || got.okLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState okLinks = %+v, want bit %d only", got.okLinks, id)
				}
			},
		},
		"falseOkLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.falseOkLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.falseOkLinks[vOk]
				bs.set(hiBitB)
				s.falseOkLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, falseOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(1), falseOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				m := meetFlowState(a, b)
				if !m.falseOkLinks[vOk].has(0) || !m.falseOkLinks[vOk].has(1) {
					t.Fatalf("meetFlowState falseOkLinks = %+v, want {0,1}", m.falseOkLinks)
				}
			},
			setForRemap: func(s *flowState) { s.falseOkLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.falseOkLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub falseOkLinks = %+v, want bit %d", got.falseOkLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.falseOkLinks[vOk].has(id) || got.falseOkLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState falseOkLinks = %+v, want bit %d only", got.falseOkLinks, id)
				}
			},
		},
		"defaultOkLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.defaultOkLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.defaultOkLinks[vOk]
				bs.set(hiBitB)
				s.defaultOkLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, defaultOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(1), defaultOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				m := meetFlowState(a, b)
				if !m.defaultOkLinks[vOk].has(0) || !m.defaultOkLinks[vOk].has(1) {
					t.Fatalf("meetFlowState defaultOkLinks = %+v, want {0,1}", m.defaultOkLinks)
				}
			},
			setForRemap: func(s *flowState) { s.defaultOkLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultOkLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub defaultOkLinks = %+v, want bit %d", got.defaultOkLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultOkLinks[vOk].has(id) || got.defaultOkLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState defaultOkLinks = %+v, want bit %d only", got.defaultOkLinks, id)
				}
			},
		},
		"defaultFalseOkLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.defaultFalseOkLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.defaultFalseOkLinks[vOk]
				bs.set(hiBitB)
				s.defaultFalseOkLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, defaultFalseOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(1), defaultFalseOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				m := meetFlowState(a, b)
				if !m.defaultFalseOkLinks[vOk].has(0) || !m.defaultFalseOkLinks[vOk].has(1) {
					t.Fatalf("meetFlowState defaultFalseOkLinks = %+v, want {0,1}", m.defaultFalseOkLinks)
				}
			},
			setForRemap: func(s *flowState) { s.defaultFalseOkLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultFalseOkLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub defaultFalseOkLinks = %+v, want bit %d", got.defaultFalseOkLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.defaultFalseOkLinks[vOk].has(id) || got.defaultFalseOkLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState defaultFalseOkLinks = %+v, want bit %d only", got.defaultFalseOkLinks, id)
				}
			},
		},
		"provenOkLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.provenOkLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.provenOkLinks[vOk]
				bs.set(hiBitB)
				s.provenOkLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, provenOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(0, 1), policyTrusted: makeHiSet(1)}
				m := meetFlowState(a, b)
				if !m.provenOkLinks[vOk].has(0) || m.provenOkLinks[vOk].has(1) {
					t.Fatalf("meetFlowState provenOkLinks = %+v, want {0} only", m.provenOkLinks)
				}
			},
			setForRemap: func(s *flowState) { s.provenOkLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.provenOkLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub provenOkLinks = %+v, want bit %d", got.provenOkLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.provenOkLinks[vOk].has(id) || got.provenOkLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState provenOkLinks = %+v, want bit %d only", got.provenOkLinks, id)
				}
			},
		},
		"provenFalseOkLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.provenFalseOkLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.provenFalseOkLinks[vOk]
				bs.set(hiBitB)
				s.provenFalseOkLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, provenFalseOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0, 1)}}
				b := flowState{reachable: true, nonNil: makeHiSet(0, 1), policyTrusted: makeHiSet(1)}
				m := meetFlowState(a, b)
				if !m.provenFalseOkLinks[vOk].has(0) || m.provenFalseOkLinks[vOk].has(1) {
					t.Fatalf("meetFlowState provenFalseOkLinks = %+v, want {0} only", m.provenFalseOkLinks)
				}
			},
			setForRemap: func(s *flowState) { s.provenFalseOkLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.provenFalseOkLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub provenFalseOkLinks = %+v, want bit %d", got.provenFalseOkLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.provenFalseOkLinks[vOk].has(id) || got.provenFalseOkLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState provenFalseOkLinks = %+v, want bit %d only", got.provenFalseOkLinks, id)
				}
			},
		},
		"trueNilLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.trueNilLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.trueNilLinks[vOk]
				bs.set(hiBitB)
				s.trueNilLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, trueNilLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				b := flowState{reachable: true, knownNil: makeHiSet(0)}
				m := meetFlowState(a, b)
				if !m.trueNilLinks[vOk].has(0) {
					t.Fatalf("meetFlowState trueNilLinks = %+v, want {0}", m.trueNilLinks)
				}
			},
			setForRemap: func(s *flowState) { s.trueNilLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.trueNilLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub trueNilLinks = %+v, want bit %d", got.trueNilLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.trueNilLinks[vOk].has(id) || got.trueNilLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState trueNilLinks = %+v, want bit %d only", got.trueNilLinks, id)
				}
			},
		},
		"falseNilLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.falseNilLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.falseNilLinks[vOk]
				bs.set(hiBitB)
				s.falseNilLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, falseNilLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				b := flowState{reachable: true, knownNil: makeHiSet(0)}
				m := meetFlowState(a, b)
				if !m.falseNilLinks[vOk].has(0) {
					t.Fatalf("meetFlowState falseNilLinks = %+v, want {0}", m.falseNilLinks)
				}
			},
			setForRemap: func(s *flowState) { s.falseNilLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.falseNilLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub falseNilLinks = %+v, want bit %d", got.falseNilLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.falseNilLinks[vOk].has(id) || got.falseNilLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState falseNilLinks = %+v, want bit %d only", got.falseNilLinks, id)
				}
			},
		},
		"trueNilCheckLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.trueNilCheckLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.trueNilCheckLinks[vOk]
				bs.set(hiBitB)
				s.trueNilCheckLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, trueNilCheckLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				b := flowState{reachable: true, trueNilCheckLinks: map[types.Object]bitSet{vOk: makeHiSet(1)}}
				m := meetFlowState(a, b)
				if !m.trueNilCheckLinks[vOk].has(0) || !m.trueNilCheckLinks[vOk].has(1) {
					t.Fatalf("meetFlowState trueNilCheckLinks = %+v, want {0,1}", m.trueNilCheckLinks)
				}
			},
			setForRemap: func(s *flowState) { s.trueNilCheckLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.trueNilCheckLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub trueNilCheckLinks = %+v, want bit %d", got.trueNilCheckLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.trueNilCheckLinks[vOk].has(id) || got.trueNilCheckLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState trueNilCheckLinks = %+v, want bit %d only", got.trueNilCheckLinks, id)
				}
			},
		},
		"falseNilCheckLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.falseNilCheckLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.falseNilCheckLinks[vOk]
				bs.set(hiBitB)
				s.falseNilCheckLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, falseNilCheckLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				b := flowState{reachable: true, falseNilCheckLinks: map[types.Object]bitSet{vOk: makeHiSet(1)}}
				m := meetFlowState(a, b)
				if !m.falseNilCheckLinks[vOk].has(0) || !m.falseNilCheckLinks[vOk].has(1) {
					t.Fatalf("meetFlowState falseNilCheckLinks = %+v, want {0,1}", m.falseNilCheckLinks)
				}
			},
			setForRemap: func(s *flowState) { s.falseNilCheckLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || !got.falseNilCheckLinks[vOk].has(id) {
					t.Fatalf("remapStateToSub falseNilCheckLinks = %+v, want bit %d", got.falseNilCheckLinks, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || !got.falseNilCheckLinks[vOk].has(id) || got.falseNilCheckLinks[vOk].has(0) {
					t.Fatalf("adoptIIFEExitState falseNilCheckLinks = %+v, want bit %d only", got.falseNilCheckLinks, id)
				}
			},
		},
		"demotedTrueNilLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.demotedTrueNilLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.demotedTrueNilLinks[vOk]
				bs.set(hiBitB)
				s.demotedTrueNilLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, demotedTrueNilLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				b := flowState{reachable: true, demotedTrueNilLinks: map[types.Object]bitSet{vOk: makeHiSet(1)}}
				m := meetFlowState(a, b)
				if !m.demotedTrueNilLinks[vOk].has(0) || !m.demotedTrueNilLinks[vOk].has(1) {
					t.Fatalf("meetFlowState demotedTrueNilLinks = %+v, want {0,1}", m.demotedTrueNilLinks)
				}
			},
			setForRemap: func(s *flowState) { s.demotedTrueNilLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
		},
		"demotedFalseNilLinks": {
			base: defaultBase,
			set:  func(s *flowState) { s.demotedFalseNilLinks = map[types.Object]bitSet{vOk: makeHiSet(hiBitA)} },
			mutate: func(s *flowState) {
				bs := s.demotedFalseNilLinks[vOk]
				bs.set(hiBitB)
				s.demotedFalseNilLinks[vOk] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, demotedFalseNilLinks: map[types.Object]bitSet{vOk: makeHiSet(0)}}
				b := flowState{reachable: true, demotedFalseNilLinks: map[types.Object]bitSet{vOk: makeHiSet(1)}}
				m := meetFlowState(a, b)
				if !m.demotedFalseNilLinks[vOk].has(0) || !m.demotedFalseNilLinks[vOk].has(1) {
					t.Fatalf("meetFlowState demotedFalseNilLinks = %+v, want {0,1}", m.demotedFalseNilLinks)
				}
			},
			setForRemap: func(s *flowState) { s.demotedFalseNilLinks = map[types.Object]bitSet{vOk: makeZeroSet()} },
		},
		"infeasibleTrueBools": {
			base: defaultBase,
			set:  func(s *flowState) { s.setInfeasibleTrueBool(vOk) },
			mutate: func(s *flowState) {
				s.setInfeasibleTrueBool(vErr)
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true}
				a.setInfeasibleTrueBool(vOk)
				b := flowState{reachable: true, provenOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0, 1)}}
				m := meetFlowState(a, b)
				if _, stillInf := m.infeasibleTrueBools[vOk]; stillInf || !m.provenOkLinks[vOk].has(0) || !m.provenOkLinks[vOk].has(1) {
					t.Fatalf("meetFlowState infeasibleTrueBools TOP = %+v", m)
				}
				mBoth := meetFlowState(a, a.clone())
				if _, stillInf := mBoth.infeasibleTrueBools[vOk]; !stillInf {
					t.Fatalf("meetFlowState infeasibleTrueBools intersection = %+v, want vOk", mBoth.infeasibleTrueBools)
				}
			},
			setForRemap: func(s *flowState) { s.setInfeasibleTrueBool(vOk) },
			verifyRemap: func(t *testing.T, got flowState, _ *funcFlow) {
				if _, ok := got.infeasibleTrueBools[vOk]; !ok {
					t.Fatalf("remapStateToSub infeasibleTrueBools = %+v, want vOk", got.infeasibleTrueBools)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, _ *funcFlow) {
				if _, ok := got.infeasibleTrueBools[vOk]; !ok {
					t.Fatalf("adoptIIFEExitState infeasibleTrueBools = %+v, want vOk", got.infeasibleTrueBools)
				}
			},
		},
		"infeasibleFalseBools": {
			base: defaultBase,
			set:  func(s *flowState) { s.setInfeasibleFalseBool(vOk) },
			mutate: func(s *flowState) {
				s.setInfeasibleFalseBool(vErr)
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true}
				a.setInfeasibleFalseBool(vOk)
				b := flowState{reachable: true, provenFalseOkLinks: map[types.Object]bitSet{vOk: makeHiSet(0, 1)}}
				m := meetFlowState(a, b)
				if _, stillInf := m.infeasibleFalseBools[vOk]; stillInf || !m.provenFalseOkLinks[vOk].has(0) || !m.provenFalseOkLinks[vOk].has(1) {
					t.Fatalf("meetFlowState infeasibleFalseBools TOP = %+v", m)
				}
				mBoth := meetFlowState(a, a.clone())
				if _, stillInf := mBoth.infeasibleFalseBools[vOk]; !stillInf {
					t.Fatalf("meetFlowState infeasibleFalseBools intersection = %+v, want vOk", mBoth.infeasibleFalseBools)
				}
			},
			setForRemap: func(s *flowState) { s.setInfeasibleFalseBool(vOk) },
			verifyRemap: func(t *testing.T, got flowState, _ *funcFlow) {
				if _, ok := got.infeasibleFalseBools[vOk]; !ok {
					t.Fatalf("remapStateToSub infeasibleFalseBools = %+v, want vOk", got.infeasibleFalseBools)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, _ *funcFlow) {
				if _, ok := got.infeasibleFalseBools[vOk]; !ok {
					t.Fatalf("adoptIIFEExitState infeasibleFalseBools = %+v, want vOk", got.infeasibleFalseBools)
				}
			},
		},
		"errorsAsRestores": {
			base: defaultBase,
			set: func(s *flowState) {
				s.errorsAsRestores = map[types.Object]errorsAsRestore{
					vOk: {target: hiBitA, hardProvenNonNil: true},
				}
			},
			mutate: func(s *flowState) {
				r := s.errorsAsRestores[vOk]
				r.postReportNonNil = true
				s.errorsAsRestores[vOk] = r
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, errorsAsRestores: map[types.Object]errorsAsRestore{
					vOk: {target: 0, hardProvenNonNil: true, postReportNonNil: true},
				}}
				b := flowState{reachable: true, errorsAsRestores: map[types.Object]errorsAsRestore{
					vOk: {target: 0, policyTrusted: true},
				}}
				m := meetFlowState(a, b)
				got, ok := m.errorsAsRestores[vOk]
				if !ok || got.hardProvenNonNil || !got.policyTrusted || got.postReportNonNil {
					t.Fatalf("meetFlowState errorsAsRestores = %+v, want policyTrusted without postReportNonNil", m.errorsAsRestores)
				}
				bBoth := flowState{reachable: true, errorsAsRestores: map[types.Object]errorsAsRestore{
					vOk: {target: 0, policyTrusted: true, postReportNonNil: true},
				}}
				mBoth := meetFlowState(a, bBoth)
				gotBoth, okBoth := mBoth.errorsAsRestores[vOk]
				if !okBoth || gotBoth.hardProvenNonNil || !gotBoth.policyTrusted || !gotBoth.postReportNonNil {
					t.Fatalf("meetFlowState errorsAsRestores(both PR) = %+v, want policyTrusted+postReportNonNil", mBoth.errorsAsRestores)
				}
			},
			setForRemap: func(s *flowState) {
				s.errorsAsRestores = map[types.Object]errorsAsRestore{
					vOk: {target: 0, hardProvenNonNil: true},
				}
			},
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.paths.lookupVar(vPtr); !ok || id != 1 || got.errorsAsRestores[vOk].target != id || !got.errorsAsRestores[vOk].hardProvenNonNil {
					t.Fatalf("remapStateToSub errorsAsRestores = %+v, want target %d", got.errorsAsRestores, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.paths.lookupVar(vPtr); !ok || id != 1 || got.errorsAsRestores[vOk].target != id || !got.errorsAsRestores[vOk].hardProvenNonNil {
					t.Fatalf("adoptIIFEExitState errorsAsRestores = %+v, want target %d", got.errorsAsRestores, id)
				}
			},
		},
		"holderState": {
			base: defaultBase,
			set: func(s *flowState) {
				s.holderState = holderState{holderMutates: map[holderKey]bitSet{kHolder: makeHiSet(hiBitA)}}
			},
			mutate: func(s *flowState) {
				bs := s.holderMutates[kHolder]
				bs.set(hiBitB)
				s.holderMutates[kHolder] = bs
			},
			checkMeet: func(t *testing.T) {
				a := flowState{reachable: true, holderState: holderState{holderMutates: map[holderKey]bitSet{kHolder: makeHiSet(0)}}}
				b := flowState{reachable: true, holderState: holderState{holderMutates: map[holderKey]bitSet{kHolder: makeHiSet(1)}}}
				m := meetFlowState(a, b)
				if !m.holderMutates[kHolder].has(0) || !m.holderMutates[kHolder].has(1) {
					t.Fatalf("meetFlowState holderState = %+v", m.holderState)
				}
			},
			setForRemap: func(s *flowState) {
				s.holderState = holderState{holderMutates: map[holderKey]bitSet{kHolder: makeZeroSet()}}
			},
			verifyRemap: func(t *testing.T, got flowState, sub *funcFlow) {
				if id, ok := sub.mutVars.lookupVar(vPtr); !ok || id != 1 || !got.holderMutates[kHolder].has(id) {
					t.Fatalf("remapStateToSub holderState = %+v, want bit %d", got.holderState, id)
				}
			},
			verifyAdopt: func(t *testing.T, got flowState, outer *funcFlow) {
				if id, ok := outer.mutVars.lookupVar(vPtr); !ok || id != 1 || !got.holderMutates[kHolder].has(id) || got.holderMutates[kHolder].has(0) {
					t.Fatalf("adoptIIFEExitState holderState = %+v, want bit %d only", got.holderState, id)
				}
			},
			seedSummary: func(enc *enclosingKillSummary) {
				enc.holderState = holderState{holderMutates: map[holderKey]bitSet{kHolder: makeZeroSet()}}
			},
			verifySeed: func(t *testing.T, dst flowState, child *funcFlow) {
				if id, ok := child.mutVars.lookupVar(vPtr); !ok || id != 1 || !dst.holderMutates[kHolder].has(id) {
					t.Fatalf("seedEnclosingKills holderState = %+v, want bit %d", dst.holderState, id)
				}
			},
		},
	}

	rt := reflect.TypeOf(flowState{})
	if rt.NumField() == 0 || !rt.Field(rt.NumField()-1).Anonymous || rt.Field(rt.NumField()-1).Type != reflect.TypeOf(holderState{}) {
		t.Fatalf("flowState must embed holderState as an anonymous field")
	}
	encRT := reflect.TypeOf(enclosingKillSummary{})
	hasEmbeddedHolderState := false
	for i := range encRT.NumField() {
		sf := encRT.Field(i)
		if sf.Anonymous && sf.Type == reflect.TypeOf(holderState{}) {
			hasEmbeddedHolderState = true
			break
		}
	}
	if !hasEmbeddedHolderState {
		t.Fatalf("enclosingKillSummary must embed holderState as an anonymous field")
	}
	if len(specs) != rt.NumField() {
		t.Fatalf("flowState has %d fields, exhaustiveness spec has %d (wire any added/removed field in clone, equal, meetFlowState, remapStateToSub, adoptIIFEExitState, seedEnclosingKills, and this test)", rt.NumField(), len(specs))
	}

	for i := range rt.NumField() {
		fieldName := rt.Field(i).Name
		spec, ok := specs[fieldName]
		if !ok {
			t.Fatalf("flowState field %q is missing from TestFlowStateFieldExhaustiveness", fieldName)
		}

		t.Run(fieldName, func(t *testing.T) {
			// 1 & 2. equal() and clone() isolation.
			base := spec.base()
			perturbed := spec.base()
			spec.set(&perturbed)
			if base.equal(perturbed) || perturbed.equal(base) {
				t.Fatalf("equal() failed to distinguish perturbation on field %q", fieldName)
			}
			orig := perturbed.clone()
			if !orig.equal(perturbed) {
				t.Fatalf("clone() did not preserve field %q", fieldName)
			}
			cloned := orig.clone()
			spec.mutate(&cloned)
			if orig.equal(cloned) {
				t.Fatalf("mutating cloned field %q did not diverge from original", fieldName)
			}
			if !orig.equal(perturbed) {
				t.Fatalf("mutating cloned field %q aliased original state", fieldName)
			}

			// 3. meetFlowState().
			spec.checkMeet(t)

			// 4. remapStateToSub().
			nsDummy := nonStableEntry{display: "nsDummy", vars: map[types.Object]bool{vDummy: true}}
			nsTarget := nonStableEntry{display: "nsTarget", vars: map[types.Object]bool{vPtr: true}}
			outer := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			outer.paths.internVar(vPtr)
			outer.paths.internVar(vPtr2)
			outer.containers.intern(bareVarPath(vSlice))
			outer.nonStable.internEntry(nsTarget)
			outer.mutVars.internVar(vPtr)
			outer.refKeys.internKey(kHolder)
			outer.starKeys.internKey(skTarget)

			sub := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			sub.paths.internVar(vDummy)
			sub.containers.intern(bareVarPath(vSliceDummy))
			sub.nonStable.internEntry(nsDummy)
			sub.mutVars.internVar(vDummy)
			sub.refKeys.internKey(kDummy)
			sub.starKeys.internKey(skDummy)

			outerState := flowState{reachable: true}
			spec.setForRemap(&outerState)
			remapped := outer.remapStateToSub(outerState, sub)
			remappedVal := reflect.ValueOf(remapped).FieldByName(fieldName)
			if reason, omitted := remapOmittedFields[fieldName]; omitted {
				if reason == "" {
					t.Fatalf("remapOmittedFields[%q] must document rationale", fieldName)
				}
				if !remappedVal.IsZero() {
					t.Fatalf("field %q is listed in remapOmittedFields (%s) but remapStateToSub populated it", fieldName, reason)
				}
			} else {
				if remappedVal.IsZero() {
					t.Fatalf("remapStateToSub dropped field %q without listing it in remapOmittedFields", fieldName)
				}
				spec.verifyRemap(t, remapped, sub)
			}

			// 5. adoptIIFEExitState() with shifted IDs (sub ID 0 -> outer ID 1)
			// under both empty and non-empty localDefs.
			for _, tc := range []struct {
				name      string
				localDefs map[types.Object]bool
			}{
				{name: "empty_localDefs", localDefs: nil},
				{name: "nonempty_localDefs", localDefs: map[types.Object]bool{vLocal: true}},
			} {
				adoptSub := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
				adoptSub.paths.internVar(vPtr)
				adoptSub.paths.internVar(vPtr2)
				adoptSub.containers.intern(bareVarPath(vSlice))
				adoptSub.nonStable.internEntry(nsTarget)
				adoptSub.mutVars.internVar(vPtr)
				adoptSub.refKeys.internKey(kHolder2)
				adoptSub.starKeys.internKey(skTarget)

				adoptOuter := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
				adoptOuter.paths.internVar(vDummy)
				adoptOuter.paths.internVar(vPtr)
				adoptOuter.paths.internVar(vPtr2)
				adoptOuter.containers.intern(bareVarPath(vSliceDummy))
				adoptOuter.containers.intern(bareVarPath(vSlice))
				adoptOuter.nonStable.internEntry(nsDummy)
				adoptOuter.nonStable.internEntry(nsTarget)
				adoptOuter.mutVars.internVar(vDummy)
				adoptOuter.mutVars.internVar(vPtr)
				adoptOuter.refKeys.internKey(kDummy)
				adoptOuter.refKeys.internKey(kHolder2)
				adoptOuter.starKeys.internKey(skDummy)
				adoptOuter.starKeys.internKey(skTarget)

				subExit := flowState{reachable: true}
				if spec.setForAdopt != nil {
					spec.setForAdopt(&subExit)
				} else {
					spec.setForRemap(&subExit)
				}
				dst := flowState{}
				adoptOuter.adoptIIFEExitState(subExit, adoptSub, tc.localDefs, nil, &dst, nil, nil, nil)
				adoptedVal := reflect.ValueOf(dst).FieldByName(fieldName)
				if reason, omitted := adoptOmittedFields[fieldName]; omitted {
					if reason == "" {
						t.Fatalf("adoptOmittedFields[%q] must document rationale", fieldName)
					}
					if !adoptedVal.IsZero() {
						t.Fatalf("adoptIIFEExitState(%s): field %q is listed in adoptOmittedFields (%s) but was populated", tc.name, fieldName, reason)
					}
				} else {
					if spec.verifyAdopt == nil {
						t.Fatalf("field %q must define verifyAdopt or be listed in adoptOmittedFields", fieldName)
					}
					if adoptedVal.IsZero() {
						t.Fatalf("adoptIIFEExitState(%s) dropped field %q without listing it in adoptOmittedFields", tc.name, fieldName)
					}
					spec.verifyAdopt(t, dst, adoptOuter)
				}
			}

			// 6. seedEnclosingKills().
			if reason, nonHolder := enclosingNonHolderFields[fieldName]; nonHolder {
				if reason == "" {
					t.Fatalf("enclosingNonHolderFields[%q] must document rationale", fieldName)
				}
				if spec.seedSummary != nil {
					t.Fatalf("field %q is in enclosingNonHolderFields but also defines seedSummary", fieldName)
				}
			} else {
				if spec.seedSummary == nil || spec.verifySeed == nil {
					t.Fatalf("holder field %q must define seedSummary and verifySeed", fieldName)
				}
				enc := &enclosingKillSummary{
					mutVars:  outer.mutVars,
					refKeys:  outer.refKeys,
					starKeys: outer.starKeys,
				}
				spec.seedSummary(enc)
				child := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
				child.mutVars.internVar(vDummy)
				child.refKeys.internKey(kDummy)
				child.starKeys.internKey(skDummy)
				child.usedVars[vHolder] = true

				dst := flowState{reachable: true}
				child.seedEnclosingKills(enc, &dst, true)
				if reflect.ValueOf(dst).FieldByName(fieldName).IsZero() {
					t.Fatalf("seedEnclosingKills dropped holder field %q", fieldName)
				}
				spec.verifySeed(t, dst, child)
			}

			// 7 & 8. killVar() and applyPhasedArgMask() clear every link field
			// (both when killing the target pointer and when killing the companion key).
			if reason, nonLink := nonLinkFields[fieldName]; nonLink {
				if reason == "" {
					t.Fatalf("nonLinkFields[%q] must document rationale", fieldName)
				}
			} else {
				linkKey := vOk
				if fieldName == "errLinks" || fieldName == "errNotNilLinks" || fieldName == "defaultErrLinks" || fieldName == "defaultErrNotNilLinks" {
					linkKey = vErr
				}
				hasTarget := fieldName != "infeasibleTrueBools" && fieldName != "infeasibleFalseBools"

				checkCleared := func(opName string, clearFn func(ff *funcFlow, st *flowState, obj types.Object)) {
					ff := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
					ff.paths.internVar(vPtr)
					st := flowState{reachable: true}
					spec.setForRemap(&st)
					if reflect.ValueOf(st).FieldByName(fieldName).IsZero() {
						t.Fatalf("%s setup: field %q was zero after setForRemap", opName, fieldName)
					}
					clearFn(ff, &st, linkKey)
					if fv := reflect.ValueOf(st).FieldByName(fieldName); fv.Len() != 0 {
						t.Fatalf("%s(key) did not clear link field %q (remaining len=%d)", opName, fieldName, fv.Len())
					}
					if hasTarget {
						st2 := flowState{reachable: true}
						spec.setForRemap(&st2)
						clearFn(ff, &st2, vPtr)
						if fv := reflect.ValueOf(st2).FieldByName(fieldName); fv.Len() != 0 {
							t.Fatalf("%s(target) did not clear link field %q (remaining len=%d)", opName, fieldName, fv.Len())
						}
					}
				}

				checkCleared("killVar", func(ff *funcFlow, st *flowState, obj types.Object) {
					ff.killVar(st, obj, nil)
				})
				checkCleared("applyPhasedArgMask", func(ff *funcFlow, st *flowState, obj types.Object) {
					ff.applyPhasedArgMask(st, phasedArgMask{mutated: map[types.Object]bool{obj: true}})
				})
			}
		})
	}

	// Exhaustive reflection coverage over every field of holderState across
	// isEmpty, hasClosureTaint, enclosingKillSummary.hasHolderEffect/hasEffect,
	// clone, equal, union, remap, meetFlowState, remapStateToSub,
	// adoptIIFEExitState, computeFlowInsensitiveHolders, seedEnclosingKills,
	// getIIFEEntry, and applyIIFEDefers.
	const deferSrc = `package deferexh
func f(h any, out any, t0 any, t1 any, p0 *int, p1 *int) {
	func() {
		defer func(a any) {
			out = a
		}(h)
	}()
}
`
	deferFset := token.NewFileSet()
	deferFile, err := parser.ParseFile(deferFset, "deferexh.go", deferSrc, 0)
	if err != nil {
		t.Fatalf("parse deferexh: %v", err)
	}
	deferInfo := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	deferConf := types.Config{}
	if _, err := deferConf.Check("deferexh", deferFset, []*ast.File{deferFile}, deferInfo); err != nil {
		t.Fatalf("typecheck deferexh: %v", err)
	}
	var deferOuterLit *ast.FuncLit
	var deferParams [6]types.Object
	for _, decl := range deferFile.Decls {
		fd, ok := decl.(*ast.FuncDecl)
		if !ok || fd.Name.Name != "f" {
			continue
		}
		for i, fl := range fd.Type.Params.List {
			deferParams[i] = deferInfo.Defs[fl.Names[0]]
		}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if lit, ok := n.(*ast.FuncLit); ok && deferOuterLit == nil {
				deferOuterLit = lit
				return false
			}
			return true
		})
	}
	if deferOuterLit == nil {
		t.Fatal("failed to locate outer IIFE in deferexh")
	}
	var (
		dH    = deferParams[0]
		dOut  = deferParams[1]
		dT0   = deferParams[2]
		dT1   = deferParams[3]
		dP0   = deferParams[4]
		dP1   = deferParams[5]
		kDH   = holderKey{root: dH}
		kDOut = holderKey{root: dOut}
		kDT0  = holderKey{root: dT0}
		kDT1  = holderKey{root: dT1}
		skDT0 = starWriteKey{ref: kDT0, elemType: ptrType}
		skDT1 = starWriteKey{ref: kDT1, elemType: ptrType}
	)

	type holderStateFieldSpec struct {
		expectClosureTaint bool
		setAt              func(hs *holderState, key holderKey, bit pathID)
		mutate             func(hs *holderState)
		verifyBitAt        func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string)
		verifyRemapped     func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, wantTarget types.Object, wantKey holderKey, wantStar starWriteKey, forbidZero bool, label string)
	}

	hsSpecs := map[string]holderStateFieldSpec{
		"holderMutates": {
			expectClosureTaint: true,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.holderMutates = map[holderKey]bitSet{key: makeHiSet(bit)}
			},
			mutate: func(hs *holderState) {
				bs := hs.holderMutates[kHolder]
				bs.set(hiBitB)
				hs.holderMutates[kHolder] = bs
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				if !hs.holderMutates[key].has(want) || (forbidZero && hs.holderMutates[key].has(0)) {
					t.Fatalf("%s holderMutates[%v] = %+v, want bit %d", label, key, hs.holderMutates[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, wantTarget types.Object, _ holderKey, _ starWriteKey, forbidZero bool, label string) {
				id, ok := dst.mutVars.lookupVar(wantTarget)
				if !ok || id != 1 || !hs.holderMutates[key].has(id) || (forbidZero && hs.holderMutates[key].has(0)) {
					t.Fatalf("%s holderMutates = %+v, want bit %d", label, hs.holderMutates, id)
				}
			},
		},
		"holderErrorsAsWrites": {
			expectClosureTaint: true,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.holderErrorsAsWrites = map[holderKey]bitSet{key: makeHiSet(bit)}
			},
			mutate: func(hs *holderState) {
				bs := hs.holderErrorsAsWrites[kHolder]
				bs.set(hiBitB)
				hs.holderErrorsAsWrites[kHolder] = bs
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				if !hs.holderErrorsAsWrites[key].has(want) || (forbidZero && hs.holderErrorsAsWrites[key].has(0)) {
					t.Fatalf("%s holderErrorsAsWrites[%v] = %+v, want bit %d", label, key, hs.holderErrorsAsWrites[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, wantTarget types.Object, _ holderKey, _ starWriteKey, forbidZero bool, label string) {
				id, ok := dst.mutVars.lookupVar(wantTarget)
				if !ok || id != 1 || !hs.holderErrorsAsWrites[key].has(id) || (forbidZero && hs.holderErrorsAsWrites[key].has(0)) {
					t.Fatalf("%s holderErrorsAsWrites = %+v, want bit %d", label, hs.holderErrorsAsWrites, id)
				}
			},
		},
		"holderNonNilWrites": {
			expectClosureTaint: true,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.holderNonNilWrites = map[holderKey]bitSet{key: makeHiSet(bit)}
			},
			mutate: func(hs *holderState) {
				bs := hs.holderNonNilWrites[kHolder]
				bs.set(hiBitB)
				hs.holderNonNilWrites[kHolder] = bs
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				if !hs.holderNonNilWrites[key].has(want) || (forbidZero && hs.holderNonNilWrites[key].has(0)) {
					t.Fatalf("%s holderNonNilWrites[%v] = %+v, want bit %d", label, key, hs.holderNonNilWrites[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, wantTarget types.Object, _ holderKey, _ starWriteKey, forbidZero bool, label string) {
				id, ok := dst.mutVars.lookupVar(wantTarget)
				if !ok || id != 1 || !hs.holderNonNilWrites[key].has(id) || (forbidZero && hs.holderNonNilWrites[key].has(0)) {
					t.Fatalf("%s holderNonNilWrites = %+v, want bit %d", label, hs.holderNonNilWrites, id)
				}
			},
		},
		"holderRefs": {
			expectClosureTaint: true,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.holderRefs = map[holderKey]bitSet{key: makeHiSet(bit)}
			},
			mutate: func(hs *holderState) {
				bs := hs.holderRefs[kHolder]
				bs.set(hiBitB)
				hs.holderRefs[kHolder] = bs
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				if !hs.holderRefs[key].has(want) || (forbidZero && hs.holderRefs[key].has(0)) {
					t.Fatalf("%s holderRefs[%v] = %+v, want bit %d", label, key, hs.holderRefs[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, _ types.Object, wantKey holderKey, _ starWriteKey, forbidZero bool, label string) {
				id := dst.refKeys.internKey(wantKey)
				if id != 1 || !hs.holderRefs[key].has(id) || (forbidZero && hs.holderRefs[key].has(0)) {
					t.Fatalf("%s holderRefs = %+v, want bit %d", label, hs.holderRefs, id)
				}
			},
		},
		"holderRetRefs": {
			expectClosureTaint: true,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.holderRetRefs = map[holderKey]bitSet{key: makeHiSet(bit)}
			},
			mutate: func(hs *holderState) {
				bs := hs.holderRetRefs[kHolder]
				bs.set(hiBitB)
				hs.holderRetRefs[kHolder] = bs
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				if !hs.holderRetRefs[key].has(want) || (forbidZero && hs.holderRetRefs[key].has(0)) {
					t.Fatalf("%s holderRetRefs[%v] = %+v, want bit %d", label, key, hs.holderRetRefs[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, _ types.Object, wantKey holderKey, _ starWriteKey, forbidZero bool, label string) {
				id := dst.refKeys.internKey(wantKey)
				if id != 1 || !hs.holderRetRefs[key].has(id) || (forbidZero && hs.holderRetRefs[key].has(0)) {
					t.Fatalf("%s holderRetRefs = %+v, want bit %d", label, hs.holderRetRefs, id)
				}
			},
		},
		"holderStarWrites": {
			expectClosureTaint: true,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.holderStarWrites = map[holderKey]bitSet{key: makeHiSet(bit)}
			},
			mutate: func(hs *holderState) {
				bs := hs.holderStarWrites[kHolder]
				bs.set(hiBitB)
				hs.holderStarWrites[kHolder] = bs
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				if !hs.holderStarWrites[key].has(want) || (forbidZero && hs.holderStarWrites[key].has(0)) {
					t.Fatalf("%s holderStarWrites[%v] = %+v, want bit %d", label, key, hs.holderStarWrites[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, _ types.Object, _ holderKey, wantStar starWriteKey, forbidZero bool, label string) {
				id := dst.starKeys.internKey(wantStar)
				if id != 1 || !hs.holderStarWrites[key].has(id) || (forbidZero && hs.holderStarWrites[key].has(0)) {
					t.Fatalf("%s holderStarWrites = %+v, want bit %d", label, hs.holderStarWrites, id)
				}
			},
		},
		"holderWrites": {
			expectClosureTaint: true,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.holderWrites = map[holderKey]closureWriteMap{
					key: {kHolder2: {holderTaint: holderTaint{mut: makeHiSet(bit)}}},
				}
			},
			mutate: func(hs *holderState) {
				if inner := hs.holderWrites[kHolder]; inner != nil {
					wt := inner[kHolder2]
					wt.mut.set(hiBitB)
					inner[kHolder2] = wt
				}
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				got := hs.holderWrites[key][kHolder2].mut
				if !got.has(want) || (forbidZero && got.has(0)) {
					t.Fatalf("%s holderWrites[%v] = %+v, want bit %d", label, key, hs.holderWrites[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, wantTarget types.Object, _ holderKey, _ starWriteKey, forbidZero bool, label string) {
				id, ok := dst.mutVars.lookupVar(wantTarget)
				got := hs.holderWrites[key][kHolder2].mut
				if !ok || id != 1 || !got.has(id) || (forbidZero && got.has(0)) {
					t.Fatalf("%s holderWrites = %+v, want bit %d", label, hs.holderWrites, id)
				}
			},
		},
		"holderReturns": {
			expectClosureTaint: true,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.holderReturns = map[holderKey]holderTaint{
					key: {mut: makeHiSet(bit)},
				}
			},
			mutate: func(hs *holderState) {
				ret := hs.holderReturns[kHolder]
				ret.mut.set(hiBitB)
				hs.holderReturns[kHolder] = ret
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				got := hs.holderReturns[key].mut
				if !got.has(want) || (forbidZero && got.has(0)) {
					t.Fatalf("%s holderReturns[%v] = %+v, want bit %d", label, key, hs.holderReturns[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, wantTarget types.Object, _ holderKey, _ starWriteKey, forbidZero bool, label string) {
				id, ok := dst.mutVars.lookupVar(wantTarget)
				got := hs.holderReturns[key].mut
				if !ok || id != 1 || !got.has(id) || (forbidZero && got.has(0)) {
					t.Fatalf("%s holderReturns = %+v, want bit %d", label, hs.holderReturns, id)
				}
			},
		},
		"addrHolders": {
			expectClosureTaint: false,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.addrHolders = map[holderKey]bitSet{key: makeHiSet(bit)}
			},
			mutate: func(hs *holderState) {
				bs := hs.addrHolders[kHolder]
				bs.set(hiBitB)
				hs.addrHolders[kHolder] = bs
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				if !hs.addrHolders[key].has(want) || (forbidZero && hs.addrHolders[key].has(0)) {
					t.Fatalf("%s addrHolders[%v] = %+v, want bit %d", label, key, hs.addrHolders[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, wantTarget types.Object, _ holderKey, _ starWriteKey, forbidZero bool, label string) {
				id, ok := dst.mutVars.lookupVar(wantTarget)
				if !ok || id != 1 || !hs.addrHolders[key].has(id) || (forbidZero && hs.addrHolders[key].has(0)) {
					t.Fatalf("%s addrHolders = %+v, want bit %d", label, hs.addrHolders, id)
				}
			},
		},
		"holderAliases": {
			expectClosureTaint: false,
			setAt: func(hs *holderState, key holderKey, bit pathID) {
				hs.holderAliases = map[holderKey]bitSet{key: makeHiSet(bit)}
			},
			mutate: func(hs *holderState) {
				bs := hs.holderAliases[kHolder]
				bs.set(hiBitB)
				hs.holderAliases[kHolder] = bs
			},
			verifyBitAt: func(t *testing.T, hs holderState, key holderKey, want pathID, forbidZero bool, label string) {
				if !hs.holderAliases[key].has(want) || (forbidZero && hs.holderAliases[key].has(0)) {
					t.Fatalf("%s holderAliases[%v] = %+v, want bit %d", label, key, hs.holderAliases[key], want)
				}
			},
			verifyRemapped: func(t *testing.T, hs holderState, dst *funcFlow, key holderKey, _ types.Object, wantKey holderKey, _ starWriteKey, forbidZero bool, label string) {
				id := dst.refKeys.internKey(wantKey)
				if id != 1 || !hs.holderAliases[key].has(id) || (forbidZero && hs.holderAliases[key].has(0)) {
					t.Fatalf("%s holderAliases = %+v, want bit %d", label, hs.holderAliases, id)
				}
			},
		},
	}

	hsRT := reflect.TypeOf(holderState{})
	if len(hsSpecs) != hsRT.NumField() {
		t.Fatalf("holderState has %d fields, exhaustiveness spec has %d (wire any added/removed field in holderState methods and this test)", hsRT.NumField(), len(hsSpecs))
	}

	if nilRecv[enclosingKillSummary]().hasHolderEffect() || (&enclosingKillSummary{}).hasHolderEffect() || (&enclosingKillSummary{}).hasEffect() {
		t.Fatal("nil or zero enclosingKillSummary must report false for hasHolderEffect and hasEffect")
	}

	for i := range hsRT.NumField() {
		fieldName := hsRT.Field(i).Name
		spec, ok := hsSpecs[fieldName]
		if !ok {
			t.Fatalf("holderState field %q is missing from TestFlowStateFieldExhaustiveness", fieldName)
		}

		t.Run("holderState/"+fieldName, func(t *testing.T) {
			var zero, perturbed, alt holderState
			spec.setAt(&perturbed, kHolder, hiBitA)
			spec.setAt(&alt, kHolder, hiBitB)

			// 1. isEmpty, hasClosureTaint, and enclosingKillSummary.hasHolderEffect/hasEffect.
			if !zero.isEmpty() || perturbed.isEmpty() {
				t.Fatalf("holderState.isEmpty() failed for %s", fieldName)
			}
			if got := perturbed.hasClosureTaint(); got != spec.expectClosureTaint {
				t.Fatalf("holderState.hasClosureTaint() for %s = %v, want %v", fieldName, got, spec.expectClosureTaint)
			}
			encOnly := &enclosingKillSummary{holderState: perturbed}
			if !encOnly.hasHolderEffect() || !encOnly.hasEffect() {
				t.Fatalf("enclosingKillSummary.hasHolderEffect/hasEffect failed for holderState.%s", fieldName)
			}

			// 2. equal() and clone() isolation.
			if zero.equal(perturbed) || perturbed.equal(zero) {
				t.Fatalf("holderState.equal() failed to distinguish %s", fieldName)
			}
			orig := perturbed.clone()
			if !orig.equal(perturbed) {
				t.Fatalf("holderState.clone() did not preserve %s", fieldName)
			}
			cloned := orig.clone()
			spec.mutate(&cloned)
			if orig.equal(cloned) {
				t.Fatalf("mutating cloned holderState.%s did not diverge", fieldName)
			}
			if !orig.equal(perturbed) {
				t.Fatalf("mutating cloned holderState.%s aliased original", fieldName)
			}

			// 3. union() (empty left/right, both non-empty, and isolation) + meetFlowState.
			if !zero.union(perturbed).equal(perturbed) || !perturbed.union(zero).equal(perturbed) {
				t.Fatalf("holderState.union() with zero failed for %s", fieldName)
			}
			u := perturbed.union(alt)
			spec.verifyBitAt(t, u, kHolder, hiBitA, false, "holderState.union")
			spec.verifyBitAt(t, u, kHolder, hiBitB, false, "holderState.union")
			m := meetFlowState(flowState{reachable: true, holderState: perturbed}, flowState{reachable: true, holderState: alt})
			spec.verifyBitAt(t, m.holderState, kHolder, hiBitA, false, "meetFlowState")
			spec.verifyBitAt(t, m.holderState, kHolder, hiBitB, false, "meetFlowState")

			// 4. remap() (unfiltered + filtered) and remapStateToSub().
			outer := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			outer.mutVars.internVar(vPtr)
			outer.refKeys.internKey(kHolder)
			outer.starKeys.internKey(skTarget)

			sub := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			sub.mutVars.internVar(vDummy)
			sub.refKeys.internKey(kDummy)
			sub.starKeys.internKey(skDummy)

			var idHS holderState
			spec.setAt(&idHS, kHolder, 0)
			if !zero.remap(outer.holderTables(), sub.holderTables(), nil).isEmpty() {
				t.Fatalf("holderState.remap() on zero must be empty")
			}
			filteredEmpty := idHS.remap(outer.holderTables(), sub.holderTables(), func(holderKey) bool { return false })
			if !filteredEmpty.isEmpty() {
				t.Fatalf("holderState.remap() keep=false must drop %s", fieldName)
			}
			remapped := outer.remapStateToSub(flowState{reachable: true, holderState: idHS}, sub)
			if reflect.ValueOf(remapped.holderState).FieldByName(fieldName).IsZero() {
				t.Fatalf("remapStateToSub dropped holderState.%s", fieldName)
			}
			spec.verifyRemapped(t, remapped.holderState, sub, kHolder, vPtr, kHolder, skTarget, true, "remapStateToSub")

			// 5. adoptIIFEExitState() under empty and non-empty localDefs.
			for _, tc := range []struct {
				name      string
				localDefs map[types.Object]bool
			}{
				{name: "empty_localDefs", localDefs: nil},
				{name: "nonempty_localDefs", localDefs: map[types.Object]bool{vLocal: true}},
			} {
				adoptSub := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
				adoptSub.mutVars.internVar(vPtr)
				adoptSub.refKeys.internKey(kHolder2)
				adoptSub.starKeys.internKey(skTarget)

				adoptOuter := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
				adoptOuter.mutVars.internVar(vDummy)
				adoptOuter.mutVars.internVar(vPtr)
				adoptOuter.refKeys.internKey(kDummy)
				adoptOuter.refKeys.internKey(kHolder2)
				adoptOuter.starKeys.internKey(skDummy)
				adoptOuter.starKeys.internKey(skTarget)

				dst := flowState{}
				adoptOuter.adoptIIFEExitState(flowState{reachable: true, holderState: idHS}, adoptSub, tc.localDefs, nil, &dst, nil, nil, nil)
				if reflect.ValueOf(dst.holderState).FieldByName(fieldName).IsZero() {
					t.Fatalf("adoptIIFEExitState(%s) dropped holderState.%s", tc.name, fieldName)
				}
				spec.verifyRemapped(t, dst.holderState, adoptOuter, kHolder, vPtr, kHolder2, skTarget, true, "adoptIIFEExitState("+tc.name+")")
			}

			// 6. seedEnclosingKills() and computeFlowInsensitiveHolders() with ONLY this field set.
			enc := &enclosingKillSummary{
				mutVars:     outer.mutVars,
				refKeys:     outer.refKeys,
				starKeys:    outer.starKeys,
				holderState: idHS,
			}
			child := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			child.mutVars.internVar(vDummy)
			child.refKeys.internKey(kDummy)
			child.starKeys.internKey(skDummy)
			child.usedVars[vHolder] = true

			seeded := flowState{reachable: true}
			child.seedEnclosingKills(enc, &seeded, true)
			if reflect.ValueOf(seeded.holderState).FieldByName(fieldName).IsZero() {
				t.Fatalf("seedEnclosingKills dropped holderState.%s", fieldName)
			}
			spec.verifyRemapped(t, seeded.holderState, child, kHolder, vPtr, kHolder, skTarget, true, "seedEnclosingKills")

			fiChild := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			fiChild.mutVars.internVar(vDummy)
			fiChild.refKeys.internKey(kDummy)
			fiChild.starKeys.internKey(skDummy)
			fiState, fiSummary := fiChild.computeFlowInsensitiveHolders(&ast.BlockStmt{}, enc)
			if fiSummary == nil || !fiSummary.hasHolderEffect() {
				t.Fatalf("computeFlowInsensitiveHolders returned nil/empty summary for holderState.%s", fieldName)
			}
			spec.verifyRemapped(t, fiState.holderState, fiChild, kHolder, vPtr, kHolder, skTarget, true, "computeFlowInsensitiveHolders(state)")
			spec.verifyRemapped(t, fiSummary.holderState, fiChild, kHolder, vPtr, kHolder, skTarget, true, "computeFlowInsensitiveHolders(summary)")

			// 7. getIIFEEntry() propagates ONLY this field into sub.mayFlowTaint.
			iifeOuter := newFuncFlow(nil, deferInfo, DefaultConfig(), nil, nil, false, nil)
			iifeOuter.mutVars.internVar(dP0)
			iifeOuter.refKeys.internKey(kDT0)
			iifeOuter.starKeys.internKey(skDT0)
			var iifeHS holderState
			spec.setAt(&iifeHS, kDH, 0)
			iifeOuter.mayFlowTaint = flowState{reachable: true, holderState: iifeHS}
			entry := iifeOuter.getIIFEEntry(deferOuterLit)
			if entry == nil || entry.sub == nil || reflect.ValueOf(entry.sub.mayFlowTaint.holderState).FieldByName(fieldName).IsZero() {
				t.Fatalf("getIIFEEntry dropped holderState.%s from sub.mayFlowTaint", fieldName)
			}

			// 8. applyIIFEDefers() unions regState and exit holderState across all 9 maps.
			defFlow := newFuncFlow(nil, deferInfo, DefaultConfig(), nil, nil, false, nil)
			defEntry := defFlow.getIIFEEntry(deferOuterLit)
			if defEntry == nil || defEntry.g == nil {
				t.Fatalf("getIIFEEntry failed for deferexh")
			}
			defSub := defEntry.sub
			idP0 := defSub.mutVars.internVar(dP0)
			idP1 := defSub.mutVars.internVar(dP1)
			idT0 := defSub.refKeys.internKey(kDT0)
			idT1 := defSub.refKeys.internKey(kDT1)
			idS0 := defSub.starKeys.internKey(skDT0)
			idS1 := defSub.starKeys.internKey(skDT1)
			bit0 := idP0
			bit1 := idP1
			switch fieldName {
			case "holderRefs", "holderRetRefs", "holderAliases":
				bit0, bit1 = idT0, idT1
			case "holderStarWrites":
				bit0, bit1 = idS0, idS1
			}
			var regHS, exitHS holderState
			spec.setAt(&regHS, kDH, bit0)
			spec.setAt(&exitHS, kDH, bit1)
			inStates := make([]flowState, len(defEntry.g.Blocks))
			for bi := range inStates {
				inStates[bi] = flowState{reachable: true, holderState: regHS.clone()}
			}
			deferPlan := computeIIFEDeferPlan(defEntry, inStates, false)
			var uncond bitSet
			uncond.set(0)
			exitState := flowState{reachable: true, holderState: exitHS}
			defSub.applyIIFEDefers(defEntry, inStates, deferPlan, uncond, &exitState, &evalCtx{}, nil)
			spec.verifyBitAt(t, exitState.holderState, kDOut, bit0, false, "applyIIFEDefers(from regState)")
			spec.verifyBitAt(t, exitState.holderState, kDOut, bit1, false, "applyIIFEDefers(from exit)")
		})
	}

	// Exhaustive reflection coverage over every field of holderTaint across
	// isEmpty, clone, equal, union, absorb (resolveTaintFixpoint), capHolderTaint,
	// and remapHolderTaint.
	type holderTaintFieldSpec struct {
		set          func(ht *holderTaint)
		setAlt       func(ht *holderTaint)
		mutate       func(ht *holderTaint)
		setForIDs    func(ht *holderTaint)
		verifyAbsorb func(t *testing.T, got holderTaint)
		verifyRemap  func(t *testing.T, got holderTaint, dst *funcFlow)
	}

	htSpecs := map[string]holderTaintFieldSpec{
		"mut": {
			set:       func(ht *holderTaint) { ht.mut = makeHiSet(hiBitA) },
			setAlt:    func(ht *holderTaint) { ht.mut = makeHiSet(hiBitB) },
			mutate:    func(ht *holderTaint) { ht.mut.set(hiBitB) },
			setForIDs: func(ht *holderTaint) { ht.mut = makeZeroSet() },
			verifyAbsorb: func(t *testing.T, got holderTaint) {
				if !got.mut.has(0) {
					t.Fatalf("absorb dropped holderTaint.mut: %+v", got)
				}
			},
			verifyRemap: func(t *testing.T, got holderTaint, dst *funcFlow) {
				if id, ok := dst.mutVars.lookupVar(vPtr); !ok || id != 1 || !got.mut.has(id) || got.mut.has(0) {
					t.Fatalf("remapHolderTaint mut = %+v, want bit %d only", got.mut, id)
				}
			},
		},
		"errorsAsWrites": {
			set:       func(ht *holderTaint) { ht.errorsAsWrites = makeHiSet(hiBitA) },
			setAlt:    func(ht *holderTaint) { ht.errorsAsWrites = makeHiSet(hiBitB) },
			mutate:    func(ht *holderTaint) { ht.errorsAsWrites.set(hiBitB) },
			setForIDs: func(ht *holderTaint) { ht.errorsAsWrites = makeZeroSet() },
			verifyAbsorb: func(t *testing.T, got holderTaint) {
				if !got.errorsAsWrites.has(0) {
					t.Fatalf("absorb dropped holderTaint.errorsAsWrites: %+v", got)
				}
			},
			verifyRemap: func(t *testing.T, got holderTaint, dst *funcFlow) {
				if id, ok := dst.mutVars.lookupVar(vPtr); !ok || id != 1 || !got.errorsAsWrites.has(id) || got.errorsAsWrites.has(0) {
					t.Fatalf("remapHolderTaint errorsAsWrites = %+v, want bit %d only", got.errorsAsWrites, id)
				}
			},
		},
		"nonNilWrites": {
			set:       func(ht *holderTaint) { ht.nonNilWrites = makeHiSet(hiBitA) },
			setAlt:    func(ht *holderTaint) { ht.nonNilWrites = makeHiSet(hiBitB) },
			mutate:    func(ht *holderTaint) { ht.nonNilWrites.set(hiBitB) },
			setForIDs: func(ht *holderTaint) { ht.nonNilWrites = makeZeroSet() },
			verifyAbsorb: func(t *testing.T, got holderTaint) {
				if !got.nonNilWrites.has(0) {
					t.Fatalf("absorb dropped holderTaint.nonNilWrites: %+v", got)
				}
			},
			verifyRemap: func(t *testing.T, got holderTaint, dst *funcFlow) {
				if id, ok := dst.mutVars.lookupVar(vPtr); !ok || id != 1 || !got.nonNilWrites.has(id) || got.nonNilWrites.has(0) {
					t.Fatalf("remapHolderTaint nonNilWrites = %+v, want bit %d only", got.nonNilWrites, id)
				}
			},
		},
		"refs": {
			set:       func(ht *holderTaint) { ht.refs = makeHiSet(hiBitA) },
			setAlt:    func(ht *holderTaint) { ht.refs = makeHiSet(hiBitB) },
			mutate:    func(ht *holderTaint) { ht.refs.set(hiBitB) },
			setForIDs: func(ht *holderTaint) { ht.refs = makeZeroSet() },
			verifyAbsorb: func(t *testing.T, got holderTaint) {
				if !got.refs.has(0) {
					t.Fatalf("absorb dropped holderTaint.refs: %+v", got)
				}
			},
			verifyRemap: func(t *testing.T, got holderTaint, dst *funcFlow) {
				if id := dst.refKeys.internKey(kHolder); id != 1 || !got.refs.has(id) || got.refs.has(0) {
					t.Fatalf("remapHolderTaint refs = %+v, want bit %d only", got.refs, id)
				}
			},
		},
		"retRefs": {
			set:       func(ht *holderTaint) { ht.retRefs = makeHiSet(hiBitA) },
			setAlt:    func(ht *holderTaint) { ht.retRefs = makeHiSet(hiBitB) },
			mutate:    func(ht *holderTaint) { ht.retRefs.set(hiBitB) },
			setForIDs: func(ht *holderTaint) { ht.retRefs = makeZeroSet() },
			verifyAbsorb: func(t *testing.T, got holderTaint) {
				if !got.retRefs.has(0) {
					t.Fatalf("absorb dropped holderTaint.retRefs: %+v", got)
				}
			},
			verifyRemap: func(t *testing.T, got holderTaint, dst *funcFlow) {
				if id := dst.refKeys.internKey(kHolder); id != 1 || !got.retRefs.has(id) || got.retRefs.has(0) {
					t.Fatalf("remapHolderTaint retRefs = %+v, want bit %d only", got.retRefs, id)
				}
			},
		},
		"starWrites": {
			set:       func(ht *holderTaint) { ht.starWrites = makeHiSet(hiBitA) },
			setAlt:    func(ht *holderTaint) { ht.starWrites = makeHiSet(hiBitB) },
			mutate:    func(ht *holderTaint) { ht.starWrites.set(hiBitB) },
			setForIDs: func(ht *holderTaint) { ht.starWrites = makeZeroSet() },
			verifyAbsorb: func(t *testing.T, got holderTaint) {
				if !got.starWrites.has(0) {
					t.Fatalf("absorb dropped holderTaint.starWrites: %+v", got)
				}
			},
			verifyRemap: func(t *testing.T, got holderTaint, dst *funcFlow) {
				if id := dst.starKeys.internKey(skTarget); id != 1 || !got.starWrites.has(id) || got.starWrites.has(0) {
					t.Fatalf("remapHolderTaint starWrites = %+v, want bit %d only", got.starWrites, id)
				}
			},
		},
		"writes": {
			set: func(ht *holderTaint) {
				ht.writes = closureWriteMap{kHolder2: {holderTaint: holderTaint{mut: makeHiSet(hiBitA)}}}
			},
			setAlt: func(ht *holderTaint) {
				ht.writes = closureWriteMap{kHolder2: {holderTaint: holderTaint{mut: makeHiSet(hiBitB)}}}
			},
			mutate: func(ht *holderTaint) {
				wt := ht.writes[kHolder2]
				wt.mut.set(hiBitB)
				ht.writes[kHolder2] = wt
			},
			setForIDs: func(ht *holderTaint) {
				ht.writes = closureWriteMap{kHolder2: {holderTaint: holderTaint{mut: makeZeroSet()}}}
			},
			verifyAbsorb: func(t *testing.T, got holderTaint) {
				if !got.writes[kHolder2].mut.has(0) {
					t.Fatalf("absorb dropped holderTaint.writes: %+v", got)
				}
			},
			verifyRemap: func(t *testing.T, got holderTaint, dst *funcFlow) {
				if id, ok := dst.mutVars.lookupVar(vPtr); !ok || id != 1 || !got.writes[kHolder2].mut.has(id) || got.writes[kHolder2].mut.has(0) {
					t.Fatalf("remapHolderTaint writes = %+v, want bit %d only", got.writes, id)
				}
			},
		},
		"returns": {
			set:    func(ht *holderTaint) { ht.returns = &holderTaint{mut: makeHiSet(hiBitA)} },
			setAlt: func(ht *holderTaint) { ht.returns = &holderTaint{mut: makeHiSet(hiBitB)} },
			mutate: func(ht *holderTaint) { ht.returns.mut.set(hiBitB) },
			setForIDs: func(ht *holderTaint) {
				ht.returns = &holderTaint{mut: makeZeroSet()}
			},
			verifyAbsorb: func(t *testing.T, got holderTaint) {
				if got.returns == nil || !got.returns.mut.has(0) {
					t.Fatalf("absorb dropped holderTaint.returns: %+v", got)
				}
			},
			verifyRemap: func(t *testing.T, got holderTaint, dst *funcFlow) {
				if id, ok := dst.mutVars.lookupVar(vPtr); !ok || id != 1 || got.returns == nil || !got.returns.mut.has(id) || got.returns.mut.has(0) {
					t.Fatalf("remapHolderTaint returns = %+v, want bit %d only", got.returns, id)
				}
			},
		},
	}

	htRT := reflect.TypeOf(holderTaint{})
	if len(htSpecs) != htRT.NumField() {
		t.Fatalf("holderTaint has %d fields, exhaustiveness spec has %d (wire any added/removed field in isEmpty, clone, equal, union, absorb, capHolderTaint, remapHolderTaint, and this test)", htRT.NumField(), len(htSpecs))
	}
	for i := range htRT.NumField() {
		fieldName := htRT.Field(i).Name
		spec, ok := htSpecs[fieldName]
		if !ok {
			t.Fatalf("holderTaint field %q is missing from TestFlowStateFieldExhaustiveness", fieldName)
		}
		t.Run("holderTaint/"+fieldName, func(t *testing.T) {
			var zero, perturbed, alt holderTaint
			spec.set(&perturbed)
			spec.setAlt(&alt)

			if !zero.isEmpty() || perturbed.isEmpty() {
				t.Fatalf("isEmpty() failed for holderTaint.%s", fieldName)
			}
			if zero.equal(perturbed) || perturbed.equal(zero) {
				t.Fatalf("equal() failed to distinguish holderTaint.%s", fieldName)
			}
			orig := perturbed.clone()
			if !orig.equal(perturbed) {
				t.Fatalf("clone() did not preserve holderTaint.%s", fieldName)
			}
			cloned := orig.clone()
			spec.mutate(&cloned)
			if orig.equal(cloned) {
				t.Fatalf("mutating cloned holderTaint.%s did not diverge", fieldName)
			}
			if !orig.equal(perturbed) {
				t.Fatalf("mutating cloned holderTaint.%s aliased original", fieldName)
			}

			var merged holderTaint
			merged.union(perturbed)
			if !merged.equal(perturbed) {
				t.Fatalf("union() did not preserve holderTaint.%s", fieldName)
			}
			spec.mutate(&merged)
			if !orig.equal(perturbed) {
				t.Fatalf("union() aliased source holderTaint.%s", fieldName)
			}
			combined := perturbed.clone()
			combined.union(alt)
			if combined.equal(perturbed) || combined.equal(alt) {
				t.Fatalf("union() failed to combine distinct values for holderTaint.%s", fieldName)
			}

			srcFlow := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			srcFlow.mutVars.internVar(vPtr)
			srcFlow.refKeys.internKey(kHolder)
			srcFlow.starKeys.internKey(skTarget)

			var idVal holderTaint
			spec.setForIDs(&idVal)
			absorbed := srcFlow.resolveTaintFixpoint(idVal, taintFixpointConfig{}).out
			if reflect.ValueOf(absorbed).FieldByName(fieldName).IsZero() {
				t.Fatalf("resolveTaintFixpoint/absorb dropped holderTaint.%s", fieldName)
			}
			spec.verifyAbsorb(t, absorbed)

			capped := capHolderTaint(perturbed, maxReturnTaintDepth, maxWriteTaintDepth)
			if reflect.ValueOf(capped).FieldByName(fieldName).IsZero() {
				t.Fatalf("capHolderTaint dropped holderTaint.%s", fieldName)
			}
			spec.mutate(&capped)
			if !orig.equal(perturbed) {
				t.Fatalf("capHolderTaint aliased original holderTaint.%s", fieldName)
			}

			dstFlow := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			dstFlow.mutVars.internVar(vDummy)
			dstFlow.refKeys.internKey(kDummy)
			dstFlow.starKeys.internKey(skDummy)
			remapped := remapHolderTaint(idVal, srcFlow.mutVars, srcFlow.refKeys, srcFlow.starKeys, dstFlow.mutVars, dstFlow.refKeys, dstFlow.starKeys)
			if reflect.ValueOf(remapped).FieldByName(fieldName).IsZero() {
				t.Fatalf("remapHolderTaint dropped holderTaint.%s", fieldName)
			}
			spec.verifyRemap(t, remapped, dstFlow)
		})
	}

	// Exhaustive reflection coverage over every field of writeTaint (including
	// its embedded holderTaint) across isEmpty, hasClosureTaint, clone, equal,
	// union, capWriteTaint, and remapWriteMap.
	type writeTaintFieldSpec struct {
		expectClosureTaint bool
		set                func(wt *writeTaint)
		setAlt             func(wt *writeTaint)
		mutate             func(wt *writeTaint)
		setForIDs          func(wt *writeTaint)
		verifyRemap        func(t *testing.T, got writeTaint, dst *funcFlow)
	}

	wtSpecs := map[string]writeTaintFieldSpec{
		"holderTaint": {
			expectClosureTaint: true,
			set:                func(wt *writeTaint) { wt.mut = makeHiSet(hiBitA) },
			setAlt:             func(wt *writeTaint) { wt.mut = makeHiSet(hiBitB) },
			mutate:             func(wt *writeTaint) { wt.mut.set(hiBitB) },
			setForIDs:          func(wt *writeTaint) { wt.mut = makeZeroSet() },
			verifyRemap: func(t *testing.T, got writeTaint, dst *funcFlow) {
				if id, ok := dst.mutVars.lookupVar(vPtr); !ok || id != 1 || !got.mut.has(id) || got.mut.has(0) {
					t.Fatalf("remapWriteMap holderTaint.mut = %+v, want bit %d only", got.mut, id)
				}
			},
		},
		"addrs": {
			expectClosureTaint: false,
			set:                func(wt *writeTaint) { wt.addrs = makeHiSet(hiBitA) },
			setAlt:             func(wt *writeTaint) { wt.addrs = makeHiSet(hiBitB) },
			mutate:             func(wt *writeTaint) { wt.addrs.set(hiBitB) },
			setForIDs:          func(wt *writeTaint) { wt.addrs = makeZeroSet() },
			verifyRemap: func(t *testing.T, got writeTaint, dst *funcFlow) {
				if id, ok := dst.mutVars.lookupVar(vPtr); !ok || id != 1 || !got.addrs.has(id) || got.addrs.has(0) {
					t.Fatalf("remapWriteMap addrs = %+v, want bit %d only", got.addrs, id)
				}
			},
		},
		"addrRefs": {
			expectClosureTaint: false,
			set:                func(wt *writeTaint) { wt.addrRefs = makeHiSet(hiBitA) },
			setAlt:             func(wt *writeTaint) { wt.addrRefs = makeHiSet(hiBitB) },
			mutate:             func(wt *writeTaint) { wt.addrRefs.set(hiBitB) },
			setForIDs:          func(wt *writeTaint) { wt.addrRefs = makeZeroSet() },
			verifyRemap: func(t *testing.T, got writeTaint, dst *funcFlow) {
				if id := dst.refKeys.internKey(kHolder); id != 1 || !got.addrRefs.has(id) || got.addrRefs.has(0) {
					t.Fatalf("remapWriteMap addrRefs = %+v, want bit %d only", got.addrRefs, id)
				}
			},
		},
	}

	wtRT := reflect.TypeOf(writeTaint{})
	if wtRT.NumField() == 0 || !wtRT.Field(0).Anonymous || wtRT.Field(0).Type != htRT {
		t.Fatalf("writeTaint must embed holderTaint as its first anonymous field")
	}
	if len(wtSpecs) != wtRT.NumField() {
		t.Fatalf("writeTaint has %d fields, exhaustiveness spec has %d (wire any added/removed field in isEmpty, clone, equal, union, capWriteTaint, remapWriteMap, and this test)", wtRT.NumField(), len(wtSpecs))
	}
	for i := range wtRT.NumField() {
		fieldName := wtRT.Field(i).Name
		spec, ok := wtSpecs[fieldName]
		if !ok {
			t.Fatalf("writeTaint field %q is missing from TestFlowStateFieldExhaustiveness", fieldName)
		}
		t.Run("writeTaint/"+fieldName, func(t *testing.T) {
			var zero, perturbed, alt writeTaint
			spec.set(&perturbed)
			spec.setAlt(&alt)

			if !zero.isEmpty() || perturbed.isEmpty() {
				t.Fatalf("isEmpty() failed for writeTaint.%s", fieldName)
			}
			if got := perturbed.hasClosureTaint(); got != spec.expectClosureTaint {
				t.Fatalf("hasClosureTaint() for writeTaint.%s = %v, want %v", fieldName, got, spec.expectClosureTaint)
			}
			if zero.equal(perturbed) || perturbed.equal(zero) {
				t.Fatalf("equal() failed to distinguish writeTaint.%s", fieldName)
			}
			orig := perturbed.clone()
			if !orig.equal(perturbed) {
				t.Fatalf("clone() did not preserve writeTaint.%s", fieldName)
			}
			cloned := orig.clone()
			spec.mutate(&cloned)
			if orig.equal(cloned) {
				t.Fatalf("mutating cloned writeTaint.%s did not diverge", fieldName)
			}
			if !orig.equal(perturbed) {
				t.Fatalf("mutating cloned writeTaint.%s aliased original", fieldName)
			}

			var merged writeTaint
			merged.union(perturbed)
			if !merged.equal(perturbed) {
				t.Fatalf("union() did not preserve writeTaint.%s", fieldName)
			}
			spec.mutate(&merged)
			if !orig.equal(perturbed) {
				t.Fatalf("union() aliased source writeTaint.%s", fieldName)
			}
			combined := perturbed.clone()
			combined.union(alt)
			if combined.equal(perturbed) || combined.equal(alt) {
				t.Fatalf("union() failed to combine distinct values for writeTaint.%s", fieldName)
			}

			capped := capWriteTaint(perturbed, maxReturnTaintDepth, maxWriteTaintDepth)
			if reflect.ValueOf(capped).FieldByName(fieldName).IsZero() {
				t.Fatalf("capWriteTaint dropped writeTaint.%s", fieldName)
			}
			spec.mutate(&capped)
			if !orig.equal(perturbed) {
				t.Fatalf("capWriteTaint aliased original writeTaint.%s", fieldName)
			}

			srcFlow := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			srcFlow.mutVars.internVar(vPtr)
			srcFlow.refKeys.internKey(kHolder)
			srcFlow.starKeys.internKey(skTarget)

			dstFlow := newFuncFlow(nil, nil, DefaultConfig(), nil, nil, false, nil)
			dstFlow.mutVars.internVar(vDummy)
			dstFlow.refKeys.internKey(kDummy)
			dstFlow.starKeys.internKey(skDummy)

			var idVal writeTaint
			spec.setForIDs(&idVal)
			remappedMap := remapWriteMap(closureWriteMap{kHolder: idVal}, srcFlow.mutVars, srcFlow.refKeys, srcFlow.starKeys, dstFlow.mutVars, dstFlow.refKeys, dstFlow.starKeys)
			remappedWT, ok := remappedMap[kHolder]
			if !ok || reflect.ValueOf(remappedWT).FieldByName(fieldName).IsZero() {
				t.Fatalf("remapWriteMap dropped writeTaint.%s: %+v", fieldName, remappedMap)
			}
			spec.verifyRemap(t, remappedWT, dstFlow)
		})
	}
}

func TestTypeMayBeChan(t *testing.T) {
	src := `package chantypes

type NamedCh chan int
type AliasCh = <-chan string
type NamedChConstraint interface {
	NamedCh
}
type UnionChConstraint interface {
	~chan int | ~<-chan int
}
type SliceConstraint interface {
	~[]int
}

var (
	vInt   int
	vSlice []int
	vMap   map[string]int
	vAny   any
	vCh    chan int
	vRCh   <-chan int
	vNCh   NamedCh
	vACh   AliasCh
)

func genUnion[C UnionChConstraint](c C)  { _ = c }
func genNamed[C NamedChConstraint](c C)  { _ = c }
func genDirect[C chan int](c C)          { _ = c }
func genSlice[S SliceConstraint](s S)    { _ = s }
func genAny[T any](x T)                  { _ = x }
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "chantypes.go", src, 0)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	pkg, err := (&types.Config{Importer: importer.Default()}).Check("chantypes", fset, []*ast.File{file}, nil)
	if err != nil {
		t.Fatalf("typecheck: %v", err)
	}
	varType := func(name string) types.Type {
		t.Helper()
		obj := pkg.Scope().Lookup(name)
		if obj == nil {
			t.Fatalf("missing symbol %q", name)
		}
		return obj.Type()
	}
	paramType := func(fnName string) types.Type {
		t.Helper()
		sig := varType(fnName).(*types.Signature)
		return sig.TypeParams().At(0)
	}

	tests := []struct {
		name string
		typ  types.Type
		want bool
	}{
		{name: "nil", typ: nil, want: false},
		{name: "int", typ: varType("vInt"), want: false},
		{name: "slice", typ: varType("vSlice"), want: false},
		{name: "map", typ: varType("vMap"), want: false},
		{name: "any", typ: varType("vAny"), want: false},
		{name: "chan int", typ: varType("vCh"), want: true},
		{name: "<-chan int", typ: varType("vRCh"), want: true},
		{name: "named chan", typ: varType("vNCh"), want: true},
		{name: "alias chan", typ: varType("vACh"), want: true},
		{name: "type param union chan", typ: paramType("genUnion"), want: true},
		{name: "type param named chan", typ: paramType("genNamed"), want: true},
		{name: "type param direct chan", typ: paramType("genDirect"), want: true},
		{name: "type param slice", typ: paramType("genSlice"), want: false},
		{name: "type param any", typ: paramType("genAny"), want: false},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := typeMayBeChan(tc.typ); got != tc.want {
				t.Errorf("typeMayBeChan(%v) = %v, want %v", tc.typ, got, tc.want)
			}
		})
	}
}

func TestTypeMayBeFunc(t *testing.T) {
	src := `package functypes

type NamedSeq func(func() bool)
type AliasSeq = func(func() bool)
type AliasNamedSeq = NamedSeq
type NamedSeqConstraint interface {
	NamedSeq
}
type UnionFuncSliceConstraint interface {
	~func(func() bool) | []int
}
type UnionSliceFuncConstraint interface {
	[]int | ~func(func() bool)
}
type SliceConstraint interface {
	~[]int
}

var (
	vInt   int
	vSlice []int
	vCh    chan int
	vAny   any
	vFn    func(func() bool)
	vNFn   NamedSeq
	vAFn   AliasSeq
	vANFn  AliasNamedSeq
)

func genTilde[Seq ~func(func() bool)](seq Seq)             { _ = seq }
func genUnionFuncFirst[Seq UnionFuncSliceConstraint](s Seq) { _ = s }
func genUnionFuncLast[Seq UnionSliceFuncConstraint](s Seq)  { _ = s }
func genNamed[Seq NamedSeqConstraint](seq Seq)              { _ = seq }
func genDirect[Seq func(func() bool)](seq Seq)              { _ = seq }
func genSlice[S SliceConstraint](s S)                       { _ = s }
func genAny[T any](x T)                                     { _ = x }
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "functypes.go", src, 0)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	pkg, err := (&types.Config{Importer: importer.Default()}).Check("functypes", fset, []*ast.File{file}, nil)
	if err != nil {
		t.Fatalf("typecheck: %v", err)
	}
	varType := func(name string) types.Type {
		t.Helper()
		obj := pkg.Scope().Lookup(name)
		if obj == nil {
			t.Fatalf("missing symbol %q", name)
		}
		return obj.Type()
	}
	paramType := func(fnName string) types.Type {
		t.Helper()
		sig := varType(fnName).(*types.Signature)
		return sig.TypeParams().At(0)
	}

	tests := []struct {
		name string
		typ  types.Type
		want bool
	}{
		{name: "nil", typ: nil, want: false},
		{name: "int", typ: varType("vInt"), want: false},
		{name: "slice", typ: varType("vSlice"), want: false},
		{name: "chan", typ: varType("vCh"), want: false},
		{name: "any", typ: varType("vAny"), want: false},
		{name: "func", typ: varType("vFn"), want: true},
		{name: "named func", typ: varType("vNFn"), want: true},
		{name: "alias func", typ: varType("vAFn"), want: true},
		{name: "alias named func", typ: varType("vANFn"), want: true},
		{name: "type param tilde func", typ: paramType("genTilde"), want: true},
		{name: "type param union func first", typ: paramType("genUnionFuncFirst"), want: true},
		{name: "type param union func last", typ: paramType("genUnionFuncLast"), want: true},
		{name: "type param named func", typ: paramType("genNamed"), want: true},
		{name: "type param direct func", typ: paramType("genDirect"), want: true},
		{name: "type param slice", typ: paramType("genSlice"), want: false},
		{name: "type param any", typ: paramType("genAny"), want: false},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := typeMayBeFunc(tc.typ); got != tc.want {
				t.Errorf("typeMayBeFunc(%v) = %v, want %v", tc.typ, got, tc.want)
			}
		})
	}
}

func TestTerminatorAndHelperNilSafety(t *testing.T) {
	if !mayReturn(nil, nil) {
		t.Error("mayReturn(nil, nil) should be true")
	}
	if kind, arg := classifyTestifyCall(nil, nil); kind != testifyGuardNone || arg != nil {
		t.Errorf("classifyTestifyCall(nil, nil) = (%v, %v), want (none, nil)", kind, arg)
	}
	if errorsAsTarget(nil, nil) != nil {
		t.Error("errorsAsTarget(nil, nil) should be nil")
	}
	if isErrorsAsTypeCall(nil, nil) {
		t.Error("isErrorsAsTypeCall(nil, nil) should be false")
	}
	if isUnsafeNoEvalCall(nil, nil) {
		t.Error("isUnsafeNoEvalCall(nil, nil) should be false")
	}
	if isBuiltinCall(nil, nil, "panic") {
		t.Error("isBuiltinCall(nil, nil) should be false")
	}
	if fn, sel := calleeFunc(nil, nil); fn != nil || sel != nil {
		t.Errorf("calleeFunc(nil, nil) = (%v, %v), want (nil, nil)", fn, sel)
	}
	if isTestingPointerType(nil) {
		t.Error("isTestingPointerType(nil) should be false")
	}
	if isTestifyAssertCall(nil, nil) || bareTestifyAssertCall(nil, nil) != nil {
		t.Error("assert helpers should return false/nil for nil")
	}
	if implementsError(nil) || isBoolType(nil) || isIntegerType(nil) || isSignedIntegerType(nil) || isInterfaceType(nil) || typeMayContainInterface(nil) || typeMayBeChan(nil) || typeMayBeFunc(nil) || (&funcFlow{}).isRangeOverFunc(nil) || (&funcFlow{}).isRangeOverChan(nil) || isSliceToArrayConversion(nil, nil, nil) || selectionDerefsEmbeddedPtr(nil) || typeCanHoldClosure(nil) || typeCanHoldAddr(nil, nil) || typeHasMutableAddrContainer(nil, nil) || isContainerIndexExpr(nil, nil) || isDirectUnsafePointer(nil) || isNilExpr(nil, nil) || isNilInterfaceExpr(nil, nil) || isNilForCompare(nil, nil, nil) || (&funcFlow{}).deferCallMayRecover(nil) || (&funcFlow{}).deferHasExplicitRecover(nil) || nilRecv[funcFlow]().deferCallMayRecover(nil) || nilRecv[funcFlow]().deferHasExplicitRecover(nil) || (&funcFlow{}).implicitPtrRecvAddrObj(nil) != nil || nilRecv[funcFlow]().implicitPtrRecvAddrObj(nil) != nil || isRecoverablePanicCall(nil, nil) || isUnrecoverableTerminatorCall(nil, nil) || isRefHolderType(nil) || isContextCancelFuncType(nil) || isContextCancelCall(nil, nil) || isFuncVarObj(nil) || unwrapFuncExpr(nil, nil) != nil {
		t.Error("type predicates should return false for nil")
	}
	if _, ok := boolConstVal(nil, nil); ok {
		t.Error("boolConstVal(nil, nil) should be false")
	}
	if checkFunc(nil, nil, DefaultConfig(), nil, nil, false) != nil {
		t.Error("checkFunc(nil, nil, ...) should be nil")
	}
	if forLoopEntersFirstIter(nil, nil) {
		t.Error("forLoopEntersFirstIter(nil, nil) should be false")
	}
	if rangeLoopEntersFirstIter(nil, nil) {
		t.Error("rangeLoopEntersFirstIter(nil, nil) should be false")
	}
	if isRealCall(nil, nil) {
		t.Error("isRealCall(nil, nil) should be false")
	}

	t.Run("stripVendor", func(t *testing.T) {
		tests := []struct {
			in, want string
		}{
			{in: "os", want: "os"},
			{in: "vendor/github.com/stretchr/testify/require", want: "github.com/stretchr/testify/require"},
			{in: "example.com/app/vendor/github.com/stretchr/testify/assert", want: "github.com/stretchr/testify/assert"},
		}
		for _, tc := range tests {
			if got := stripVendor(tc.in); got != tc.want {
				t.Errorf("stripVendor(%q) = %q, want %q", tc.in, got, tc.want)
			}
		}
	})
}

func TestTypeCanHoldClosure(t *testing.T) {
	foreignSrc := `package foreign

type OpaqueWithFn struct {
	fn func()
}

type OpaquePlain struct {
	id int
}

type ExportedWithFn struct {
	Fn func()
}
`
	src := `package typecheck

import (
	"foreign"
	"log"
	"net/http"
	"os"
	"testing"
)

type ErrAlias = error
type NamedInt int
type PlainErr struct{ Msg string }
func (PlainErr) Error() string { return "" }

type RecNoClosure struct {
	Next *RecNoClosure
	Val  int
}

type RecWithClosure struct {
	Next *RecWithClosure
	CB   func()
}

type HasInterface struct {
	V any
}

type GenericBox[T any] struct {
	Item T
}

var (
	vInt        int
	vStr        string
	vBool       bool
	vErr        error
	vErrAlias   ErrAlias
	vPlainErr   PlainErr
	vNamedInt   NamedInt
	vTestingT     *testing.T
	vTestingTB    testing.TB
	vTestingM     *testing.M
	vTestingPB    *testing.PB
	vOSFile       *os.File
	vLogger       *log.Logger
	vServeMux     *http.ServeMux
	vForeignOpq   *foreign.OpaqueWithFn
	vForeignPlain *foreign.OpaquePlain
	vForeignExp   *foreign.ExportedWithFn
	vFunc       func()
	vAny        any
	vPtrInt     *int
	vPtrFunc    *func()
	vSliceInt   []int
	vSliceFunc  []func()
	vArrInt     [2]int
	vArrFunc    [2]func()
	vChanInt    chan int
	vChanFunc   chan func()
	vMapPlain   map[string]int
	vMapValFn   map[string]func()
	vMapKeyAny  map[any]int
	vRecPlain   *RecNoClosure
	vRecFn      *RecWithClosure
	vHasIface   HasInterface
)

func genericParam[T any](x T) { _ = x }
`
	fset := token.NewFileSet()
	foreignFile, err := parser.ParseFile(fset, "foreign.go", foreignSrc, 0)
	if err != nil {
		t.Fatalf("parse foreign: %v", err)
	}
	foreignPkg, err := (&types.Config{}).Check("foreign", fset, []*ast.File{foreignFile}, nil)
	if err != nil {
		t.Fatalf("typecheck foreign: %v", err)
	}
	file, err := parser.ParseFile(fset, "typecheck.go", src, 0)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	imp := mapImporter{pkgs: map[string]*types.Package{"foreign": foreignPkg}, fallback: importer.Default()}
	pkg, err := (&types.Config{Importer: imp}).Check("typecheck", fset, []*ast.File{file}, nil)
	if err != nil {
		t.Fatalf("typecheck: %v", err)
	}

	varType := func(name string) types.Type {
		t.Helper()
		obj := pkg.Scope().Lookup(name)
		if obj == nil {
			t.Fatalf("missing symbol %q", name)
		}
		return obj.Type()
	}

	genericFn := pkg.Scope().Lookup("genericParam").(*types.Func)
	tp := genericFn.Type().(*types.Signature).TypeParams().At(0)

	plainTuple := types.NewTuple(
		types.NewVar(token.NoPos, pkg, "code", types.Typ[types.Int]),
		types.NewVar(token.NoPos, pkg, "err", errorType),
	)
	closureTuple := types.NewTuple(
		types.NewVar(token.NoPos, pkg, "fn", varType("vFunc")),
		types.NewVar(token.NoPos, pkg, "err", errorType),
	)

	tests := []struct {
		name string
		typ  types.Type
		want bool
	}{
		{name: "nil", typ: nil, want: false},
		{name: "int", typ: varType("vInt"), want: false},
		{name: "string", typ: varType("vStr"), want: false},
		{name: "bool", typ: varType("vBool"), want: false},
		{name: "error", typ: varType("vErr"), want: false},
		{name: "error alias", typ: varType("vErrAlias"), want: false},
		{name: "plain error struct", typ: varType("vPlainErr"), want: false},
		{name: "named int", typ: varType("vNamedInt"), want: false},
		{name: "*testing.T", typ: varType("vTestingT"), want: false},
		{name: "testing.TB", typ: varType("vTestingTB"), want: false},
		{name: "*testing.M", typ: varType("vTestingM"), want: false},
		{name: "*testing.PB", typ: varType("vTestingPB"), want: false},
		{name: "*os.File", typ: varType("vOSFile"), want: false},
		{name: "*log.Logger", typ: varType("vLogger"), want: true},
		{name: "*http.ServeMux", typ: varType("vServeMux"), want: true},
		{name: "foreign unexported func field", typ: varType("vForeignOpq"), want: true},
		{name: "foreign unexported plain field", typ: varType("vForeignPlain"), want: false},
		{name: "foreign exported func field", typ: varType("vForeignExp"), want: true},
		{name: "func", typ: varType("vFunc"), want: true},
		{name: "any", typ: varType("vAny"), want: true},
		{name: "type param", typ: tp, want: true},
		{name: "*int", typ: varType("vPtrInt"), want: false},
		{name: "*func()", typ: varType("vPtrFunc"), want: true},
		{name: "[]int", typ: varType("vSliceInt"), want: false},
		{name: "[]func()", typ: varType("vSliceFunc"), want: true},
		{name: "[2]int", typ: varType("vArrInt"), want: false},
		{name: "[2]func()", typ: varType("vArrFunc"), want: true},
		{name: "chan int", typ: varType("vChanInt"), want: false},
		{name: "chan func()", typ: varType("vChanFunc"), want: true},
		{name: "map[string]int", typ: varType("vMapPlain"), want: false},
		{name: "map[string]func()", typ: varType("vMapValFn"), want: true},
		{name: "map[any]int", typ: varType("vMapKeyAny"), want: true},
		{name: "recursive struct without closure", typ: varType("vRecPlain"), want: false},
		{name: "recursive struct with closure", typ: varType("vRecFn"), want: true},
		{name: "struct with interface", typ: varType("vHasIface"), want: true},
		{name: "tuple (int, error)", typ: plainTuple, want: false},
		{name: "tuple (func(), error)", typ: closureTuple, want: true},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := typeCanHoldClosure(tc.typ); got != tc.want {
				t.Errorf("typeCanHoldClosure(%v) = %v, want %v", tc.typ, got, tc.want)
			}
		})
	}
}

func TestTypeMayContainPtrTo(t *testing.T) {
	src := `package ptrcontain

import (
	"log"
	"os"
	"testing"
	"unsafe"
)

type S struct {
	X    int
	Next *S
}

type NamedPP **S

type HolderPP struct {
	PP **S
}

type NestedUnsafe struct {
	U unsafe.Pointer
}

type RecNoPP struct {
	Next *RecNoPP
	P    *S
}

type RecWithPP struct {
	Next *RecWithPP
	PP   **S
}

var (
	vTarget       *S
	vInt          int
	vPtrS         *S
	vPP           **S
	vNamedPP      NamedPP
	vUnsafe       unsafe.Pointer
	vNestedUnsafe NestedUnsafe
	vOSFile       *os.File
	vLogger       *log.Logger
	vSlicePP      []**S
	vSlicePtr     []*S
	vArrPP        [2]**S
	vChanPP       chan **S
	vMapValPP     map[string]**S
	vMapKeyPP     map[**S]int
	vHolder       HolderPP
	vPtrHolder    *HolderPP
	vRecNoPP      *RecNoPP
	vRecWithPP    *RecWithPP
	vTestingT     *testing.T
	vAny          any
)
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "ptrcontain.go", src, 0)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	pkg, err := (&types.Config{Importer: importer.Default()}).Check("ptrcontain", fset, []*ast.File{file}, nil)
	if err != nil {
		t.Fatalf("typecheck: %v", err)
	}
	varType := func(name string) types.Type {
		t.Helper()
		obj := pkg.Scope().Lookup(name)
		if obj == nil {
			t.Fatalf("missing symbol %q", name)
		}
		return obj.Type()
	}
	target := varType("vTarget")
	tupleNoPP := types.NewTuple(types.NewVar(token.NoPos, pkg, "a", varType("vPtrS")))
	tupleWithPP := types.NewTuple(types.NewVar(token.NoPos, pkg, "a", varType("vPP")))

	tests := []struct {
		name string
		typ  types.Type
		want bool
	}{
		{name: "nil", typ: nil, want: false},
		{name: "int", typ: varType("vInt"), want: false},
		{name: "*S", typ: varType("vPtrS"), want: false},
		{name: "**S", typ: varType("vPP"), want: true},
		{name: "named **S", typ: varType("vNamedPP"), want: true},
		{name: "direct unsafe.Pointer", typ: varType("vUnsafe"), want: true},
		{name: "nested unsafe.Pointer in struct", typ: varType("vNestedUnsafe"), want: false},
		{name: "*os.File", typ: varType("vOSFile"), want: false},
		{name: "*log.Logger", typ: varType("vLogger"), want: false},
		{name: "[]**S", typ: varType("vSlicePP"), want: true},
		{name: "[]*S", typ: varType("vSlicePtr"), want: false},
		{name: "[2]**S", typ: varType("vArrPP"), want: true},
		{name: "chan **S", typ: varType("vChanPP"), want: true},
		{name: "map[string]**S", typ: varType("vMapValPP"), want: true},
		{name: "map[**S]int", typ: varType("vMapKeyPP"), want: true},
		{name: "struct with **S", typ: varType("vHolder"), want: true},
		{name: "*struct with **S", typ: varType("vPtrHolder"), want: true},
		{name: "recursive struct without **S", typ: varType("vRecNoPP"), want: false},
		{name: "recursive struct with **S", typ: varType("vRecWithPP"), want: true},
		{name: "*testing.T", typ: varType("vTestingT"), want: false},
		{name: "any", typ: varType("vAny"), want: false},
		{name: "tuple without **S", typ: tupleNoPP, want: false},
		{name: "tuple with **S", typ: tupleWithPP, want: true},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := typeMayContainPtrTo(tc.typ, target, pkg); got != tc.want {
				t.Errorf("typeMayContainPtrTo(%v, %v) = %v, want %v", tc.typ, target, got, tc.want)
			}
		})
	}
	if typeMayContainPtrTo(varType("vPP"), nil, pkg) {
		t.Error("typeMayContainPtrTo with nil target should be false")
	}
}

func TestTypeCanHoldAddr(t *testing.T) {
	src := `package addrtypes

import (
	"database/sql"
	"encoding/json"
	"log"
	"os"
	"sync"
	"testing"
	"unsafe"
)

type S struct{ X int }
type NamedPP **S
type ValErr struct{ Msg string }
func (ValErr) Error() string { return "" }
type PtrErr struct{ Msg string }
func (*PtrErr) Error() string { return "" }

type LocalPP struct{ pp **S }
type LocalOnlyInt struct{ x int }
type RecNoAddr struct {
	next *RecNoAddr
	x    int
}
type RecWithAddr struct {
	next *RecWithAddr
	pp   **S
}
type Box[T any] struct{ V T }

var (
	vInt         int
	vBool        bool
	vErr         error
	vUnsafe      unsafe.Pointer
	vAny         any
	vPtrS        *S
	vPP          **S
	vNamedPP     NamedPP
	vPtrErr      *error
	vPtrBool     *bool
	vPtrValErr   *ValErr
	vPtrPtrErr   *PtrErr
	vPPPtrErr    **PtrErr
	vDecoder     *json.Decoder
	vSQLRow      *sql.Row
	vOSFile      *os.File
	vLogger      *log.Logger
	vOnce        *sync.Once
	vTestingT    *testing.T
	vVoidFn      func()
	vRetPPFn     func() **S
	vSlicePP     []**S
	vSlicePtr    []*S
	vArrPP       [2]**S
	vChanPP      chan **S
	vMapValPP    map[string]**S
	vMapKeyPP    map[**S]int
	vLocalPP     *LocalPP
	vLocalInt    *LocalOnlyInt
	vRecNoAddr   *RecNoAddr
	vRecWithAddr *RecWithAddr
)

func genericParam[T any](x T) { _ = x }
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "addrtypes.go", src, 0)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	pkg, err := (&types.Config{Importer: importer.Default()}).Check("addrtypes", fset, []*ast.File{file}, nil)
	if err != nil {
		t.Fatalf("typecheck: %v", err)
	}
	varType := func(name string) types.Type {
		t.Helper()
		obj := pkg.Scope().Lookup(name)
		if obj == nil {
			t.Fatalf("missing symbol %q", name)
		}
		return obj.Type()
	}
	tpSig := pkg.Scope().Lookup("genericParam").Type().(*types.Signature)
	tpType := tpSig.TypeParams().At(0)
	tupleNoAddr := types.NewTuple(types.NewVar(token.NoPos, pkg, "a", varType("vInt")))
	tupleWithAddr := types.NewTuple(types.NewVar(token.NoPos, pkg, "a", varType("vPP")))

	tests := []struct {
		name string
		typ  types.Type
		want bool
	}{
		{name: "nil", typ: nil, want: false},
		{name: "int", typ: varType("vInt"), want: false},
		{name: "bool", typ: varType("vBool"), want: false},
		{name: "error", typ: varType("vErr"), want: false},
		{name: "unsafe.Pointer", typ: varType("vUnsafe"), want: true},
		{name: "any", typ: varType("vAny"), want: true},
		{name: "type param", typ: tpType, want: true},
		{name: "*S", typ: varType("vPtrS"), want: false},
		{name: "**S", typ: varType("vPP"), want: true},
		{name: "named **S", typ: varType("vNamedPP"), want: true},
		{name: "*error", typ: varType("vPtrErr"), want: true},
		{name: "*bool", typ: varType("vPtrBool"), want: true},
		{name: "*ValErr", typ: varType("vPtrValErr"), want: true},
		{name: "*PtrErr", typ: varType("vPtrPtrErr"), want: false},
		{name: "**PtrErr", typ: varType("vPPPtrErr"), want: true},
		{name: "*json.Decoder", typ: varType("vDecoder"), want: false},
		{name: "*sql.Row", typ: varType("vSQLRow"), want: false},
		{name: "*os.File", typ: varType("vOSFile"), want: false},
		{name: "*log.Logger", typ: varType("vLogger"), want: false},
		{name: "*sync.Once", typ: varType("vOnce"), want: false},
		{name: "*testing.T", typ: varType("vTestingT"), want: false},
		{name: "func()", typ: varType("vVoidFn"), want: false},
		{name: "func() **S", typ: varType("vRetPPFn"), want: true},
		{name: "[]**S", typ: varType("vSlicePP"), want: true},
		{name: "[]*S", typ: varType("vSlicePtr"), want: false},
		{name: "[2]**S", typ: varType("vArrPP"), want: true},
		{name: "chan **S", typ: varType("vChanPP"), want: true},
		{name: "map[string]**S", typ: varType("vMapValPP"), want: true},
		{name: "map[**S]int", typ: varType("vMapKeyPP"), want: true},
		{name: "local struct with unexported **S", typ: varType("vLocalPP"), want: true},
		{name: "local struct with int", typ: varType("vLocalInt"), want: false},
		{name: "recursive without addr", typ: varType("vRecNoAddr"), want: false},
		{name: "recursive with addr", typ: varType("vRecWithAddr"), want: true},
		{name: "tuple without addr", typ: tupleNoAddr, want: false},
		{name: "tuple with addr", typ: tupleWithAddr, want: true},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := typeCanHoldAddr(tc.typ, pkg); got != tc.want {
				t.Errorf("typeCanHoldAddr(%v) = %v, want %v", tc.typ, got, tc.want)
			}
		})
	}
}

func TestHolderKeyDepthCapTerminatesOnLinkedListLoops(t *testing.T) {
	src := `package listloop

type node struct {
	next   *node
	parent *node
	fn     func()
}

type S struct{ X int }

func prependLinkedListLoop(items []int, p *S) {
	if p == nil {
		return
	}
	var head *node
	for range items {
		n := &node{fn: func() { p = nil }}
		n.next = head
		head = n
	}
	if head != nil && head.next != nil && head.next.next != nil && head.next.next.next != nil && head.next.next.next.next != nil && head.next.next.next.next.fn != nil {
		head.next.next.next.next.fn()
	}
	_ = p.X
}

func parentPointerLoop(items []int, p *S) {
	if p == nil {
		return
	}
	cur := &node{fn: func() { p = nil }}
	for range items {
		child := &node{}
		child.parent = cur
		cur = child
	}
	if cur != nil && cur.parent != nil && cur.parent.fn != nil {
		cur.parent.fn()
	}
	_ = p.X
}

func selfLinkLoop(items []int, p *S) {
	if p == nil {
		return
	}
	n := &node{fn: func() { p = nil }}
	for range items {
		n.next = n
	}
	if n.next != nil && n.next.fn != nil {
		n.next.fn()
	}
	_ = p.X
}

func depthFourWeakUpdatePreservesSibling(p *S) {
	type L4 struct {
		d1 func()
		d2 func()
	}
	type L3 struct{ c *L4 }
	type L2 struct{ b *L3 }
	type L1 struct{ a *L2 }
	if p == nil {
		return
	}
	root := &L1{a: &L2{b: &L3{c: &L4{}}}}
	if root.a != nil && root.a.b != nil && root.a.b.c != nil {
		root.a.b.c.d1 = func() { p = nil }
		root.a.b.c.d2 = func() {}
		root.a.b.c.d1()
	}
	_ = p.X
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "listloop.go", src, parser.ParseComments)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	pkg, err := (&types.Config{Importer: importer.Default()}).Check("listloop", fset, []*ast.File{file}, info)
	if err != nil {
		t.Fatalf("typecheck: %v", err)
	}

	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			a := NewAnalyzer(Config{Strict: strict})
			done := make(chan []analysis.Diagnostic, 1)
			errCh := make(chan error, 1)
			go func() {
				var diags []analysis.Diagnostic
				pass := &analysis.Pass{
					Analyzer:  a,
					Fset:      fset,
					Files:     []*ast.File{file},
					Pkg:       pkg,
					TypesInfo: info,
					ResultOf: map[*analysis.Analyzer]any{
						inspect.Analyzer: inspector.New([]*ast.File{file}),
					},
					Report: func(d analysis.Diagnostic) {
						diags = append(diags, d)
					},
				}
				if _, runErr := a.Run(pass); runErr != nil {
					errCh <- runErr
					return
				}
				done <- diags
			}()

			select {
			case runErr := <-errCh:
				t.Fatalf("strict=%v: analyzer run failed: %v", strict, runErr)
			case diags := <-done:
				if len(diags) != 4 {
					t.Fatalf("strict=%v: got %d diagnostics (%+v), want 4", strict, len(diags), diags)
				}
				for i, d := range diags {
					if d.Category != CategoryIncompleteGuard {
						t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, CategoryIncompleteGuard)
					}
				}
			case <-time.After(5 * time.Second):
				t.Fatalf("strict=%v: fixpoint analysis hung on linked-list loop", strict)
			}
		})
	}
}

func TestFlowResolveSelfWrittenTaintDeterminism(t *testing.T) {
	src := `package selfwrite

type S struct{ X int }

type Holder struct {
	init func()
	fn   func()
}

func (h *Holder) run() {
	if h != nil && h.fn != nil {
		h.fn()
	}
}

func chainedSelfWriteVarsKills(p *S) {
	if p == nil {
		return
	}
	var a, b func()
	setup := func() {
		a = func() {
			b = func() { p = nil }
		}
		a()
		b()
	}
	setup()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func chainedSelfWriteStructFieldsDeterministic(p *S) {
	if p == nil {
		return
	}
	var h Holder
	setup := func() {
		h.init = func() {
			h.fn = func() { p = nil }
		}
		h.init()
		h.run()
	}
	setup()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func chainedSelfWriteReturnedClosureKills(p *S) {
	if p == nil {
		return
	}
	var a, b func()
	makeRun := func() func() {
		a = func() {
			b = func() { p = nil }
		}
		return func() {
			a()
			b()
		}
	}
	fn := makeRun()
	_ = p.X
	fn()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func chainedSelfWriteFactoryReturnKills(p *S) {
	if p == nil {
		return
	}
	var a func() func()
	var b func()
	setup := func() {
		a = func() func() {
			return func() {
				b = func() { p = nil }
			}
		}
		f := a()
		f()
		b()
	}
	setup()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func expandTaintSiblingSetupCleanupDeterministic(p *S) {
	if p == nil {
		return
	}
	var cleanup func()
	setup := func() { cleanup = func() { p = nil } }
	run := func() { setup(); cleanup() }
	run()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func iifeThreeLevelLocalChainDeterministic(p *S) {
	if p == nil {
		return
	}
	var run func()
	func() {
		var b, c func()
		a := func() {
			b = func() {
				c = func() { p = nil }
			}
		}
		run = func() { a(); b(); c() }
	}()
	run()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}
`
	runFlowPackageBothModesDeterministic(t, map[string]string{"selfwrite/selfwrite.go": src}, "selfwrite", 5)
}

func TestCarbonSlice1And2LatticeRegressions(t *testing.T) {
	// Item 1: meetContainerFacts never expands vacuous knownLen <= 0 allElemsHard/Soft
	// into initConst / softInitConst.
	emptyHard := containerFact{allElemsHard: true, knownLen: 0}
	partialTwo := containerFact{knownLen: 2, initConst: singleBit(0), knownZeroInit: true}
	gotEmptyMeet := meetContainerFacts(emptyHard, partialTwo)
	if gotEmptyMeet.allElemsHard || gotEmptyMeet.allElemsSoft || gotEmptyMeet.initConst.has(0) || gotEmptyMeet.softInitConst.has(0) {
		t.Fatalf("meetContainerFacts(knownLen=0 allElemsHard, [nonNil, nil]) leaked slot 0: %+v", gotEmptyMeet)
	}
	if !gotEmptyMeet.knownZeroInit || gotEmptyMeet.knownLen != -1 {
		t.Fatalf("meetContainerFacts expected knownZeroInit=true, knownLen=-1; got %+v", gotEmptyMeet)
	}

	unknownHard := containerFact{allElemsHard: true, knownLen: -1}
	gotUnknownMeet := meetContainerFacts(unknownHard, partialTwo)
	if gotUnknownMeet.initConst.has(0) || gotUnknownMeet.softInitConst.has(0) {
		t.Fatalf("meetContainerFacts(knownLen=-1 allElemsHard, [nonNil, nil]) leaked slot 0: %+v", gotUnknownMeet)
	}

	emptySoft := containerFact{allElemsSoft: true, knownLen: 0}
	partialSoft := containerFact{knownLen: 2, softInitConst: singleBit(0), knownZeroInit: true}
	gotEmptySoftMeet := meetContainerFacts(emptySoft, partialSoft)
	if gotEmptySoftMeet.softInitConst.has(0) || gotEmptySoftMeet.initConst.has(0) {
		t.Fatalf("meetContainerFacts(knownLen=0 allElemsSoft, soft[0]) leaked slot 0: %+v", gotEmptySoftMeet)
	}

	nonEmptyHard := containerFact{allElemsHard: true, knownLen: 2}
	nonEmptyHard.normalize()
	var init01 bitSet
	init01.set(0)
	init01.set(1)
	partialThree := containerFact{knownLen: 3, initConst: init01.clone(), knownZeroInit: true}
	gotNonEmptyMeet := meetContainerFacts(nonEmptyHard, partialThree)
	if !gotNonEmptyMeet.initConst.equal(init01) || gotNonEmptyMeet.allElemsHard {
		t.Fatalf("meetContainerFacts(knownLen=2 allElemsHard, [nonNil, nonNil, nil]) = %+v, want initConst={0,1}", gotNonEmptyMeet)
	}

	// Item 11: monotone two-sided addAlias neighborhood closure, distributive
	// demoteAliases (linkT vs linkNT), and applyErrorsAsRestore addAlias closure.
	sAlias := flowState{reachable: true}
	sAlias.addAlias(0, 1, linkU)
	sAlias.addAlias(2, 3, linkU|linkNT)
	sAlias.addAlias(1, 2, linkU)
	if got := sAlias.aliases[makeAliasPair(0, 3)]; got != (linkU | linkNT) {
		t.Fatalf("two-sided addAlias closure on (0~3) = %v, want linkU|linkNT (%v)", got, linkU|linkNT)
	}
	if got := sAlias.aliases[makeAliasPair(0, 2)]; got != linkU {
		t.Fatalf("two-sided addAlias closure on (0~2) = %v, want linkU (%v)", got, linkU)
	}

	sDemNT := sAlias.clone()
	sDemNT.demoteAliases(singleBit(0), linkNT)
	if got := sDemNT.aliases[makeAliasPair(0, 2)]; got != linkNT {
		t.Fatalf("demoteAliases(linkNT) on (0~2) = %v, want linkNT (%v)", got, linkNT)
	}
	sDemT := sAlias.clone()
	sDemT.demoteAliases(singleBit(0), linkT)
	if got := sDemT.aliases[makeAliasPair(0, 3)]; got != linkT {
		t.Fatalf("demoteAliases(linkT) on (0~3) = %v, want linkT (%v)", got, linkT)
	}
	// Once demoted to linkT (linkU cleared), a subsequent linkNT demotion must NOT
	// overwrite linkT or resurrect linkNT on non-undemoted pairs.
	sDemT.demoteAliases(singleBit(0), linkNT)
	if got := sDemT.aliases[makeAliasPair(0, 3)]; got != linkT {
		t.Fatalf("demoteAliases(linkNT) after linkT mutated pair (0~3) = %v, want linkT (%v)", got, linkT)
	}

	// applyErrorsAsRestore must call addAlias to close transitively with existing aliases.
	sEA := flowState{reachable: true}
	sEA.addAlias(1, 2, linkU)
	sEA.applyErrorsAsRestore(errorsAsRestore{
		target:           0,
		hardProvenNonNil: true,
		savedAliases:     aliasMap{makeAliasPair(0, 1): linkU},
	}, false)
	if got := sEA.aliases[makeAliasPair(0, 2)]; got != linkU {
		t.Fatalf("applyErrorsAsRestore did not transitively close savedAliases via addAlias: got (0~2)=%v, want linkU", got)
	}

	// Item 14: demoteEscapedBoolLinkKeys demotes subPaths (hardProvenNonNil -> policyTrusted,
	// knownNil = false) and savedAliases (linkU -> linkNT).
	vEscBool := types.NewVar(token.NoPos, nil, "escOk", types.Typ[types.Bool])
	sEsc := flowState{reachable: true}
	sEsc.setErrorsAsRestore(vEscBool, errorsAsRestore{
		target:           0,
		hardProvenNonNil: true,
		knownNil:         true,
		subPaths: map[pathID]errorsAsSubRestore{
			1: {hardProvenNonNil: true, knownNil: true},
			2: {knownNil: true},
		},
		savedAliases: aliasMap{
			makeAliasPair(0, 1): linkU,
			makeAliasPair(0, 3): linkT,
		},
	})
	sEsc.demoteEscapedBoolLinkKeys(map[types.Object]bool{vEscBool: true}, false)
	restored, exists := sEsc.errorsAsRestores[vEscBool]
	if !exists {
		t.Fatal("demoteEscapedBoolLinkKeys unexpectedly deleted restore with demoted policyTrusted facts")
	}
	if restored.hardProvenNonNil || !restored.policyTrusted || restored.knownNil {
		t.Fatalf("demoteEscapedBoolLinkKeys target flags = %+v, want policyTrusted only", restored)
	}
	sub1, okSub1 := restored.subPaths[1]
	if !okSub1 || sub1.hardProvenNonNil || !sub1.policyTrusted || sub1.knownNil {
		t.Fatalf("demoteEscapedBoolLinkKeys subPaths[1] = %+v (ok=%v), want policyTrusted only", sub1, okSub1)
	}
	if _, okSub2 := restored.subPaths[2]; okSub2 {
		t.Fatalf("demoteEscapedBoolLinkKeys did not prune knownNil-only subPath 2: %+v", restored.subPaths)
	}
	if got := restored.savedAliases[makeAliasPair(0, 1)]; got != linkNT {
		t.Fatalf("demoteEscapedBoolLinkKeys savedAliases[0~1] = %v, want linkNT (%v)", got, linkNT)
	}
	if got := restored.savedAliases[makeAliasPair(0, 3)]; got != linkT {
		t.Fatalf("demoteEscapedBoolLinkKeys savedAliases[0~3] = %v, want linkT (%v)", got, linkT)
	}

	// Additional unit coverage for clampErrorsAsRestores, meetErrorsAsRestores,
	// remapErrorsAsRestores, rebuildMutPathCanon, usesStrictIndexKeyPrefix, and mayEqualContainerPath.
	ptrT := types.NewPointer(types.Typ[types.Int])
	vX := types.NewVar(token.NoPos, nil, "x", ptrT)
	vY := types.NewVar(token.NoPos, nil, "y", ptrT)
	vK := types.NewVar(token.NoPos, nil, "k", types.Typ[types.Int])
	vFldA := types.NewField(token.NoPos, nil, "A", ptrT, false)
	vFldB := types.NewField(token.NoPos, nil, "B", ptrT, false)
	vBool1 := types.NewVar(token.NoPos, nil, "b1", types.Typ[types.Bool])
	vBool2 := types.NewVar(token.NoPos, nil, "b2", types.Typ[types.Bool])

	// rebuildMutPathCanon across all 4 pathSeg kinds (field, constIdx, varIdx named & wildcard, selKey).
	var pMut canonPath
	pMut.root = vX
	pMut.segs = []pathSeg{
		{kind: pathSegField, field: vFldA},
		{kind: pathSegConstIdx, indexKey: "0"},
		{kind: pathSegVarIdx, indexVar: vK},
		{kind: pathSegVarIdx},
		{kind: pathSegSelKey, indexKey: "h.key"},
	}
	if gotCanon := rebuildMutPathCanon(pMut); gotCanon != "x.A[0][k][*][h.key]" {
		t.Fatalf("rebuildMutPathCanon = %q, want %q", gotCanon, "x.A[0][k][*][h.key]")
	}

	// usesStrictIndexKeyPrefix: pKey uses x.A as selector key; strict prefix x matches, x.A itself does not.
	pBaseX := bareVarPath(vX)
	pXA := pBaseX.appendField(vFldA)
	pUsingXA := bareVarPath(vY).appendSeg(
		pathSeg{kind: pathSegSelKey, indexVar: vX, indexFields: []*types.Var{vFldA}, indexKey: "x.A"},
		"[x.A]", "[x.A]", ptrT,
	)
	if !pUsingXA.usesStrictIndexKeyPrefix(pBaseX) {
		t.Fatal("expected pUsingXA.usesStrictIndexKeyPrefix(x) == true")
	}
	if pUsingXA.usesStrictIndexKeyPrefix(pXA) {
		t.Fatal("expected pUsingXA.usesStrictIndexKeyPrefix(x.A) == false (not strict)")
	}

	// clampErrorsAsRestores & remapErrorsAsRestores with subPaths and skipKeys.
	frozenEA := map[types.Object]errorsAsRestore{
		vBool1: {
			target: 0,
			onTrue: true,
			subPaths: map[pathID]errorsAsSubRestore{
				1: {hardProvenNonNil: true},
			},
		},
	}
	dstEA := map[types.Object]errorsAsRestore{
		vBool1: {
			target:           0,
			onTrue:           true,
			policyTrusted:    true,
			postReportNonNil: true,
			subPaths: map[pathID]errorsAsSubRestore{
				1: {postReportNonNil: true, priorNilCheck: true},
				2: {hardProvenNonNil: true, transferredPriorCheck: true},
			},
		},
		vBool2: {
			target:           0,
			hardProvenNonNil: true,
			knownNil:         true,
			subPaths: map[pathID]errorsAsSubRestore{
				1: {hardProvenNonNil: true, knownNil: true},
				2: {knownNil: true},
			},
			savedAliases: aliasMap{makeAliasPair(0, 1): linkU},
		},
	}
	clampErrorsAsRestores(&dstEA, frozenEA)
	if !dstEA[vBool1].policyTrusted || !dstEA[vBool1].subPaths[2].policyTrusted {
		t.Fatalf("clampErrorsAsRestores failed on vBool1: %+v", dstEA[vBool1])
	}
	if dstEA[vBool2].hardProvenNonNil || !dstEA[vBool2].policyTrusted || len(dstEA[vBool2].savedAliases) != 0 || !dstEA[vBool2].subPaths[1].policyTrusted {
		t.Fatalf("clampErrorsAsRestores failed on soft-only vBool2: %+v", dstEA[vBool2])
	}

	srcPT := newPathTable()
	idX := srcPT.internPath(pBaseX)
	idXA := srcPT.internPath(pXA)
	idY := srcPT.internPath(bareVarPath(vY))
	dstPT := newPathTable()
	toRemap := map[types.Object]errorsAsRestore{
		vBool1: {
			target:           idX,
			hardProvenNonNil: true,
			subPaths: map[pathID]errorsAsSubRestore{
				idXA: {policyTrusted: true},
				idY:  {knownNil: true},
			},
			savedAliases: aliasMap{makeAliasPair(idX, idXA): linkU},
		},
		vBool2: {
			target:   idY,
			knownNil: true,
		},
	}
	remappedEA := remapErrorsAsRestores(toRemap, srcPT, dstPT, map[types.Object]bool{vY: true}, true)
	if len(remappedEA) != 1 || len(remappedEA[vBool1].subPaths) != 1 {
		t.Fatalf("remapErrorsAsRestores with skipKeys(vY) = %+v, want only vBool1 with subPath x.A", remappedEA)
	}

	// mayEqualContainerPath same-root and derivedBacking multi-segment branches.
	sliceT := types.NewSlice(ptrT)
	mapT := types.NewMap(types.Typ[types.String], sliceT)
	vM1 := types.NewVar(token.NoPos, nil, "m1", mapT)
	vM2 := types.NewVar(token.NoPos, nil, "m2", mapT)
	pM1 := bareVarPath(vM1)
	pM2 := bareVarPath(vM2)
	ff := &funcFlow{
		containers: newContainerTable(),
		cMeta: &containerMeta{
			backingAncestors: make(map[pathID]bitSet),
		},
	}
	cM1 := ff.containers.intern(pM1)
	cM2 := ff.containers.intern(pM2)
	ff.cMeta.backingAncestors[cM2] = singleBit(cM1)

	pM1A := pM1.appendSeg(pathSeg{kind: pathSegConstIdx, isMapIndex: true, indexKey: "string:\"a\""}, "[\"a\"]", "[\"a\"]", sliceT)
	pM1K := pM1.appendSeg(pathSeg{kind: pathSegVarIdx, isMapIndex: true, indexVar: vK}, "[k]", "[k]", sliceT)
	pM2A := pM2.appendSeg(pathSeg{kind: pathSegConstIdx, isMapIndex: true, indexKey: "string:\"a\""}, "[\"a\"]", "[\"a\"]", sliceT)
	pM2B := pM2.appendSeg(pathSeg{kind: pathSegConstIdx, isMapIndex: true, indexKey: "string:\"b\""}, "[\"b\"]", "[\"b\"]", sliceT)
	if !ff.mayEqualContainerPath(pM1A, pM1K) {
		t.Fatal("same-root map const vs var key must mayEqualContainerPath")
	}
	if !ff.mayEqualContainerPath(pM1A, pM2A) {
		t.Fatal("derivedBacking map same const key must mayEqualContainerPath")
	}
	if ff.mayEqualContainerPath(pM1A, pM2B) {
		t.Fatal("derivedBacking map distinct const keys must NOT mayEqualContainerPath")
	}
	if ff.mayEqualContainerPath(pBaseX.appendField(vFldA), pBaseX.appendField(vFldB)) {
		t.Fatal("distinct fields on same root must NOT mayEqualContainerPath")
	}
	pM1A0 := pM1A.appendSeg(pathSeg{kind: pathSegConstIdx, indexKey: "0"}, "[0]", "[0]", ptrT)
	pM2A1 := pM2A.appendSeg(pathSeg{kind: pathSegConstIdx, indexKey: "1"}, "[1]", "[1]", ptrT)
	if ff.mayEqualContainerPath(pM1A0, pM2A1) {
		t.Fatal("distinct tail const indices under same map key must NOT mayEqualContainerPath")
	}
}
