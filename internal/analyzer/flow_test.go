package analyzer

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"go/version"
	"runtime"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
)

func checkFunc(pass *analysis.Pass, body *ast.BlockStmt, cfgOpts Config, noLint *noLintIndex, fileIndex map[string]bool, inCgoFile bool) []pendingDiagnostic {
	return checkFuncWithCache(pass, body, cfgOpts, noLint, fileIndex, inCgoFile, nil, nil).diags
}

func (s *flowState) addFalseOkLink(okObj types.Object, pid pathID) {
	if s.falseOkLinks == nil {
		s.falseOkLinks = make(map[types.Object]bitSet)
	}
	bs := s.falseOkLinks[okObj]
	bs.set(pid)
	s.falseOkLinks[okObj] = bs
}

func (s *flowState) addProvenOkLink(okObj types.Object, pid pathID) {
	if s.provenOkLinks == nil {
		s.provenOkLinks = make(map[types.Object]bitSet)
	}
	bs := s.provenOkLinks[okObj]
	bs.set(pid)
	s.provenOkLinks[okObj] = bs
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
	bridged.promoteOkLink(vOk)
	if !bridged.nonNil.has(3) || !bridged.okLinks[vOk].has(3) {
		t.Fatalf("promoteOkLink failed: %+v", bridged)
	}
	bridged.promoteFalseOkLink(vOk)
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
	plMeet.promoteOkLink(vOk)
	if !plMeet.nonNil.has(0) || plMeet.policyTrusted.has(0) {
		t.Fatalf("promoteOkLink should restore Proven status: %+v", plMeet)
	}
	plMeet.promoteFalseOkLink(vOk)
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
	knA.promoteOkLink(vOk)
	knA.promoteFalseOkLink(vOk)
	if !knA.nonNil.isEmpty() {
		t.Fatalf("knownNil must block policy-trusted err/ok promotion, got nonNil=%+v", knA.nonNil)
	}
	// Proven bool-alias links always promote and clear knownNil.
	knA.addProvenOkLink(vOk, 0)
	knA.addProvenFalseOkLink(vOk, 1)
	knA.promoteOkLink(vOk)
	if !knA.nonNil.has(0) || knA.policyTrusted.has(0) || knA.knownNil.has(0) {
		t.Fatalf("provenOkLinks must promote through knownNil and clear it: %+v", knA)
	}
	knA.promoteFalseOkLink(vOk)
	if !knA.nonNil.has(1) || knA.policyTrusted.has(1) || knA.knownNil.has(1) {
		t.Fatalf("provenFalseOkLinks must promote through knownNil and clear it: %+v", knA)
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
	nlMeet.applyNilLinks(nlMeet.trueNilLinks, vOk)
	if nlMeet.nonNil.has(0) || !nlMeet.knownNil.has(0) {
		t.Fatalf("applyNilLinks failed to revoke policy-trusted and set knownNil: %+v", nlMeet)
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

	// Verify PolicyTrusted vacuously satisfies errLinks/okLinks/falseOkLinks on
	// meet while NEVER promoting provenOkLinks/provenFalseOkLinks, and verify
	// idempotence, commutativity, and associativity across all single-bit link states.
	ptOnly := flowState{reachable: true}
	ptOnly.setPolicyTrustedNonNil(0)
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
	if !ptLinkMeet.errLinks[vErr].has(0) || !ptLinkMeet.okLinks[vOk].has(0) || !ptLinkMeet.falseOkLinks[vOk].has(0) {
		t.Fatalf("meet(PolicyTrusted, linkOnly) dropped policy links: %+v", ptLinkMeet)
	}
	if ptLinkMeet.provenOkLinks[vOk].has(0) || ptLinkMeet.provenFalseOkLinks[vOk].has(0) {
		t.Fatalf("meet(PolicyTrusted, linkOnly) must not promote proven ok links: %+v", ptLinkMeet)
	}
	if !ptLinkMeet.equal(meetFlowState(linkOnly, ptOnly)) {
		t.Fatalf("meet(PolicyTrusted, linkOnly) not commutative")
	}

	// Exhaustive semilattice laws (idempotence, commutativity, associativity)
	// and promote monotonicity across all valid 1-bit (nonNil, policyTrusted, knownNil, errLink) states.
	var states []flowState
	for kind := range 3 { // 0=Unknown, 1=PolicyTrusted, 2=Proven
		for kn := range 2 {
			for hasErr := range 2 {
				s := flowState{reachable: true}
				switch kind {
				case 1:
					s.setPolicyTrustedNonNil(0)
				case 2:
					s.setProvenNonNil(0)
				}
				if kn == 1 {
					if kind == 1 {
						continue // PolicyTrusted + knownNil is not a reachable invariant pair
					}
					s.knownNil.set(0)
				}
				if hasErr == 1 {
					s.addErrLink(vErr, 0)
					s.addOkLink(vOk, 0)
					if kind != 1 {
						s.addProvenOkLink(vOk, 0)
					}
				}
				states = append(states, s)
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
			// Check non-nil / policy-trust monotonicity of promoteErrLink and
			// promoteOkLink when a <= b (meet(a,b)==b) with identical knownNil.
			if ab.equal(b) && a.knownNil.equal(b.knownNil) {
				nonNilRank := func(s flowState) int {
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
				qa.promoteOkLink(vOk)
				qb.promoteOkLink(vOk)
				if nonNilRank(qa) > nonNilRank(qb) {
					t.Fatalf("promoteOkLink nonNil rank not monotone on (%d<=%d): qa=%+v qb=%+v", i, j, qa, qb)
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
	deepLeaf := writeTaint{mut: mutC, returns: &holderTaint{mut: mutB, writes: closureWriteMap{kErr: {mut: mutA}}}}
	deepNested := holderTaint{
		writes: closureWriteMap{
			kOk: {
				writes: closureWriteMap{
					kOkStore: {
						writes: closureWriteMap{kOkLog: deepLeaf},
					},
				},
			},
		},
		returns: &holderTaint{
			returns: &holderTaint{
				returns: &holderTaint{
					mut:    mutC,
					writes: closureWriteMap{kErr: {mut: mutA}},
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
	zeroCapped := capHolderTaint(holderTaint{returns: &holderTaint{writes: closureWriteMap{kErr: {mut: mutA}}}}, 0, 0)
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
}

func TestErrorsAsTypeSimulated(t *testing.T) {
	// Exercise errors.AsType[E](err) in a Go-version-independent way using an
	// in-memory "errors" package so Go 1.25 CI covers the exact errors.AsType
	// link resolution code paths in both default and -strict modes.
	fset := token.NewFileSet()
	errSrc := `package errors
func AsType[E error](err error) (E, bool) { var zero E; return zero, false }
`
	errFile, err := parser.ParseFile(fset, "errors.go", errSrc, 0)
	if err != nil {
		t.Fatalf("parse synthetic errors: %v", err)
	}
	errPkg, err := (&types.Config{}).Check("errors", fset, []*ast.File{errFile}, nil)
	if err != nil {
		t.Fatalf("typecheck synthetic errors: %v", err)
	}

	userSrc := `package useastype

import "errors"

type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func okDirect(err error) {
	if e, ok := errors.AsType[*MyErr](err); ok {
		_ = e.Msg
	}
}

func okEdgeReassign(err error) {
	e, ok := errors.AsType[*MyErr](err)
	if !ok {
		e = &MyErr{Msg: "fallback"}
	}
	_ = e.Msg
}

func badBlankOk(err error) {
	e, _ := errors.AsType[*MyErr](err)
	_ = e.Msg
}

func badUseBeforeOk(err error) {
	e, ok := errors.AsType[*MyErr](err)
	_ = e.Msg
	if ok {
		_ = e.Msg
	}
}

func badFalseBranch(err error) {
	if e, ok := errors.AsType[*MyErr](err); !ok {
		_ = e.Msg
	}
}

func okShortCircuit(err error) bool {
	if e, ok := errors.AsType[*MyErr](err); ok && e.Msg != "" {
		return true
	}
	return false
}

func badShortCircuitNotOk(err error) bool {
	if e, ok := errors.AsType[*MyErr](err); !ok && e.Msg != "" {
		return true
	}
	return false
}
`
	userFile, err := parser.ParseFile(fset, "use.go", userSrc, parser.ParseComments)
	if err != nil {
		t.Fatalf("parse userSrc: %v", err)
	}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	imp := mapImporter{pkgs: map[string]*types.Package{"errors": errPkg}, fallback: importer.Default()}
	pkg, err := (&types.Config{Importer: imp}).Check("useastype", fset, []*ast.File{userFile}, info)
	if err != nil {
		t.Fatalf("typecheck userSrc: %v", err)
	}

	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			a := NewAnalyzer(Config{Strict: strict})
			var diags []analysis.Diagnostic
			pass := &analysis.Pass{
				Analyzer:  a,
				Fset:      fset,
				Files:     []*ast.File{userFile},
				Pkg:       pkg,
				TypesInfo: info,
				ResultOf: map[*analysis.Analyzer]any{
					inspect.Analyzer: inspector.New([]*ast.File{userFile}),
				},
				Report: func(d analysis.Diagnostic) {
					diags = append(diags, d)
				},
			}
			if _, err := a.Run(pass); err != nil {
				t.Fatalf("Run: %v", err)
			}
			if len(diags) != 4 {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want 4", strict, len(diags), diags)
			}
			for _, d := range diags {
				if d.Category != CategoryUnguardedPointer {
					t.Errorf("strict=%v: diag %q category = %q, want %q", strict, d.Message, d.Category, CategoryUnguardedPointer)
				}
			}
		})
	}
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

func TestFlowEdgeCasesAndExpressions(t *testing.T) {
	// Exercise additional Go constructs (defer, go, inc/dec, send, slice,
	// index, type-expr conversions, vendor path stripping, nil-safety guards,
	// method expressions on testify Assertions, deeply nested branches, etc.).
	src := `package edge

type S struct {
	X    int
	Flag bool
	Next *S
}

func (s *S) Close() {}

func noTrackedUses(x int) int {
	return x + 1
}

func deferAndGoAndIncDec(p, q *S, ch chan int) {
	defer p.Close() // want "pointer \"p\" has a nil check that may not cover this use"
	go q.Close()    // want "pointer \"q\" is used in this function but never nil-checked"
	if p != nil {
		p.X++
		ch <- p.X
		var m = map[string]*S{"a": p}
		_ = m
		var m2 = make(map[string]*S)
		_ = m2
		sl := []int{1, 2, 3}
		_ = sl[p.X:p.X:p.X]
		_ = (*p).X
		_ = p.Next
	}
}

func parallelSwapErrKill() {
	p, err := makePair()
	p, err = p, makeErr()
	if err != nil {
		return
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func valueSpecZeroAndMulti() {
	var p *S
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	var q, err = makePair()
	if err != nil {
		return
	}
	_ = q.X
}

func compoundAssignDeref(p *S) {
	p.X += 1 // want "pointer \"p\" is used in this function but never nil-checked"
}

func condExprForms(p *S, x int, flagCh <-chan bool) {
	if !(x > 0) && (p != nil) {
		_ = p.X
	}
	if true == (p != nil) {
		_ = p.X
	}
	if <-flagCh {
		_ = x
	}
	if p != nil {
		if p.Flag {
			_ = p.X
		}
	}
	_ = genericTwo[int, *S](0, p)
}

func genericTwo[A, B any](a A, b B) B { return b }

func makePair() (*S, error) { return &S{}, nil }
func makeErr() error        { return nil }
`
	dir := writeTestFiles(t, map[string]string{"edge/edge.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "edge")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	if got := len(results[0].Diagnostics); got != 5 {
		t.Fatalf("got %d diagnostics, want 5", got)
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
	if implementsError(nil) || isBoolType(nil) || isIntegerType(nil) || isSignedIntegerType(nil) || isInterfaceType(nil) || typeMayContainInterface(nil) || isSliceToArrayConversion(nil, nil, nil) || selectionDerefsEmbeddedPtr(nil) || typeCanHoldClosure(nil, nil) || typeCanHoldAddr(nil, nil) || typeHasMutableAddrContainer(nil, nil) || isContainerIndexExpr(nil, nil) || isDirectUnsafePointer(nil) || isNilExpr(nil, nil) || isNilInterfaceExpr(nil, nil) || isNilForCompare(nil, nil, nil) || deferCallMayRecover(nil, nil) || deferHasExplicitRecover(nil, nil) || isRecoverablePanicCall(nil, nil) || isUnrecoverableTerminatorCall(nil, nil) || isRefHolderType(nil) || isContextCancelFuncType(nil) || isContextCancelCall(nil, nil) || isFuncVarObj(nil) || unwrapFuncExpr(nil, nil) != nil {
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

func TestParallelAndSwitchEdgeCases(t *testing.T) {
	tests := []struct {
		name      string
		src       string
		wantCats  []string
		wantCount int
	}{
		{
			name: "monotone ok link in loop and pre-initialized errors.As",
			src: `package loopok

import "errors"

type S struct{ X int }
type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}
func getPtr() *S { return nil }

func loopOkMonotone(flag bool) {
	p := &S{}
	for i := 0; i < 3; i++ {
		ok := p != nil
		if flag {
		}
		if ok {
			_ = p.X
		}
		p = getPtr()
	}
}

func preInitErrorsAs(err error) {
	target := &MyErr{}
	ok := errors.As(err, &target)
	if ok {
		_ = target.Msg
	}
}

func preInitErrorsAsOutsideIf(err error) {
	target := &MyErr{}
	ok := errors.As(err, &target)
	_ = ok
	_ = target.Msg
}

func preInitErrorsAsFalseBranch(err error) {
	target := &MyErr{}
	if !errors.As(err, &target) {
		_ = target.Msg
	}
}
`,
			wantCount: 0,
			wantCats:  nil,
		},
		{
			name: "parallel and duplicate assignments cannot resurrect killed facts",
			src: `package parallelassign

type S struct{ X int }
func getPtr() *S          { return nil }
func open() (*S, error)   { return &S{}, nil }
func resetInt(p **S) int {
	if p != nil {
		*p = nil
	}
	return 0
}
func clearErr(e *error) int {
	if e != nil {
		*e = nil
	}
	return 0
}

func parallelOverwriteInvalidatesOk(p *S) {
	p, ok := getPtr(), p != nil
	if ok {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func parallelOverwriteInvalidatesExistingOk(p *S) {
	ok := p != nil
	p, ok = getPtr(), ok
	if ok {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func parallelAddrTakenInvalidatesCopy() {
	p := &S{}
	_, q := resetInt(&p), p
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

func parallelAddrTakenInvalidatesErrLink() {
	res, err := open()
	_, q := clearErr(&err), res
	if err != nil {
		return
	}
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

func duplicateLhsClearsEarlierNonNil() {
	var p *S
	p, p = &S{}, nil
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func duplicateLhsLastSlotNonNilIsSafe() {
	var p *S
	p, p = nil, &S{}
	_ = p.X
}

func parallelAddrTakenOtherSlotInvalidatesOk() {
	p := &S{}
	_, ok := resetInt(&p), p != nil
	if ok {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}
`,
			wantCount: 6,
			wantCats: []string{
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
			},
		},
		{
			name: "addr-taken kills in cond, switch case, compound assign, incdec, and LHS",
			src: `package addrtakenkills

type S struct{ X int }
func resetErr(p **S) error {
	if p != nil {
		*p = nil
	}
	return nil
}
func resetInt(p **S) int {
	if p != nil {
		*p = nil
	}
	return 0
}

func condEqlErr(p *S) {
	if p == nil {
		return
	}
	if resetErr(&p) == nil {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func condEqlInt(p *S) {
	if p == nil {
		return
	}
	if resetInt(&p) == 0 {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func condRelOp(p *S) {
	if p == nil {
		return
	}
	if resetInt(&p) > 0 {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func switchCaseAddrTaken(p *S, x int) {
	if p == nil {
		return
	}
	switch x {
	case resetInt(&p):
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	default:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func compoundAssignAddrTaken(p *S) {
	if p == nil {
		return
	}
	x := 1
	x += resetInt(&p)
	_ = x
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func incDecAndLhsAddrTaken(p *S) {
	if p == nil {
		return
	}
	arr := []int{0, 1}
	arr[resetInt(&p)]++
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func rangeAndSelectLhsAddrTaken(p *S, ch <-chan int) {
	if p == nil {
		return
	}
	arr := []int{0, 1}
	for arr[resetInt(&p)] = range arr {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
	if p == nil {
		return
	}
	select {
	case arr[resetInt(&p)] = <-ch:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}
`,
			wantCount: 9,
			wantCats: []string{
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
			},
		},
		{
			name: "self-linked error pointer is not treated as non-nil when nil",
			src: `package selflinkederr

type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}
func openErrPtr() (*MyErr, *MyErr) { return nil, nil }

func selfLinkedErrorPtr() {
	var e *MyErr
	e, e = openErrPtr()
	if e == nil {
		_ = e.Msg // want "pointer \"e\" has a nil check that may not cover this use"
	}
}
`,
			wantCount: 1,
			wantCats:  []string{CategoryIncompleteGuard},
		},
		{
			name: "converted pointer deref and dot-imported unsafe",
			src: `package convertedptr

import . "unsafe"

type S struct{ X int }
type NamedSPtr *S
type NamedIntPtr *int

func convertedPtrUnguarded(p NamedSPtr, ip NamedIntPtr) {
	_ = (*S)(p).X   // want "pointer \"p\" is used in this function but never nil-checked"
	_ = *(*int)(ip) // want "pointer \"ip\" is used in this function but never nil-checked"
}

func convertedPtrGuarded(p NamedSPtr, ip NamedIntPtr) {
	if p != nil {
		_ = (*S)(p).X
	}
	if ip != nil {
		_ = *(*int)(ip)
	}
}

func dotImportUnsafeSafe(p *S) {
	_ = Sizeof(*p)
	_ = Alignof(*p)
	_ = Offsetof(p.X)
}
`,
			wantCount: 2,
			wantCats:  []string{CategoryUnguardedPointer, CategoryUnguardedPointer},
		},
		{
			name: "condIn pre-kill in parallel bool assignment",
			src: `package parallelbool

type S struct{ X int }
func open() (*S, error) { return &S{}, nil }
func clearErr(e *error) int {
	if e != nil {
		*e = nil
	}
	return 0
}
func resetInt(p **S) int {
	if p != nil {
		*p = nil
	}
	return 0
}
func setTrue(b *bool) int {
	if b != nil {
		*b = true
	}
	return 0
}

func parallelClearErrBreaksErrEqNil() {
	res, err := open()
	_, ok := clearErr(&err), err == nil
	if ok {
		_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
	}
}

func parallelResetQBreaksPtrEq(p *S) {
	q := &S{}
	_, ok := resetInt(&q), p == q
	if ok {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func parallelSetTrueBreaksOkIdent(p *S) {
	ok := p != nil
	_, ok2 := setTrue(&ok), ok
	if ok2 {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}
`,
			wantCount: 3,
			wantCats: []string{
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
			},
		},
		{
			name: "tagged switch skips tag refinement after case mutates tag",
			src: `package switchtagmut

type S struct{ X int }
func resetPtr(p **S) *S {
	if p != nil {
		*p = nil
	}
	return nil
}

func switchTagMutatedBeforeNilCase(p *S) {
	switch p {
	case resetPtr(&p):
		return
	case nil:
		return
	default:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func switchTagMutatedAfterNilCase(p *S) {
	switch p {
	case nil:
		return
	case resetPtr(&p):
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	default:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func switchTagUnmutatedSafe(p *S) {
	switch p {
	case nil:
		return
	default:
		_ = p.X
	}
}
`,
			wantCount: 3,
			wantCats: []string{
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
			},
		},
		{
			name: "pointer-only conversion unwrapping in nil checks rejects interfaces",
			src: `package ptrconvunwrap

import "unsafe"

type S struct{ X int }
type NamedSPtr *S
type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func convertedPtrNilCheckGuarded(p NamedSPtr, q *S) {
	if (*S)(p) != nil {
		_ = (*S)(p).X
	}
	if unsafe.Pointer(q) != nil {
		_ = q.X
	}
	if (*S)(p) == nil {
		return
	}
	_ = (*S)(p).X
}

func convertedPtrNilCheckNoExit(p NamedSPtr) {
	if (*S)(p) == nil {
		_ = "no exit"
	}
	_ = (*S)(p).X // want "pointer \"p\" has a nil check that may not cover this use"
}

func interfaceConversionNotUnwrapped(e *MyErr, p *S) {
	if error(e) != nil {
		_ = e.Msg // want "pointer \"e\" is used in this function but never nil-checked"
	}
	if any(p) != nil {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func switchInterfaceConversionNotUnwrapped(e *MyErr) {
	switch error(e) {
	case nil:
		return
	default:
		_ = e.Msg // want "pointer \"e\" is used in this function but never nil-checked"
	}
}
`,
			wantCount: 4,
			wantCats: []string{
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
			},
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTestFiles(t, map[string]string{"edge/edge.go": tc.src})
			a := NewAnalyzer(DefaultConfig())
			results := analysistest.Run(t, dir, a, "edge")
			if len(results) != 1 {
				t.Fatalf("got %d results, want 1", len(results))
			}
			diags := results[0].Diagnostics
			if len(diags) != tc.wantCount {
				t.Fatalf("got %d diagnostics (%+v), want %d", len(diags), diags, tc.wantCount)
			}
			for i, d := range diags {
				if d.Category != tc.wantCats[i] {
					t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, tc.wantCats[i])
				}
			}
		})
	}
}

func TestErrOkLinksSurviveMerge(t *testing.T) {
	src := `package mergeok

type S struct{ X int }

func open() (*S, error) { return &S{}, nil }
func logErr(_ error)    {}
func logNil()           {}

func doubleErrSafe() {
	res, err := open()
	if err != nil {
		logErr(err)
	}
	if err != nil {
		return
	}
	_ = res.X
}

func doubleErrCompoundSafe(verbose bool) {
	res, err := open()
	if err != nil && verbose {
		logErr(err)
	}
	if err != nil {
		return
	}
	_ = res.X
}

func retryConstSafe() {
	var p *S
	var err error
	for i := 0; i < 3; i++ {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X
}

func retryConstReversedBoundSafe() {
	var p *S
	var err error
	for i := 0; 3 > i; i++ {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X
}

func retryRangeConstIntSafe() {
	var p *S
	var err error
	for range 3 {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X
}

func retryRangeConstIntWithKeySafe() {
	var p *S
	var err error
	for i := range 3 {
		_ = i
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X
}

func retryWhileErrSafe() {
	p, err := open()
	for i := 0; i < 3 && err != nil; i++ {
		p, err = open()
	}
	if err != nil {
		return
	}
	_ = p.X
}

func doubleOkSafe(x any) {
	v, ok := x.(*S)
	if !ok {
		logNil()
	}
	if ok {
		_ = v.X
	}
}

func retryDynamicBoundUnsafe(n int) {
	var p *S
	var err error
	for i := 0; i < n; i++ {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func retryZeroBoundUnsafe() {
	var p *S
	var err error
	for i := 0; i < 0; i++ {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func retryRangeZeroUnsafe() {
	var p *S
	var err error
	for range 0 {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func retryRangeDynamicUnsafe(n int) {
	var p *S
	var err error
	for range n {
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func retrySkipContinueUnsafe(skip bool) {
	var p *S
	var err error
	for i := 0; i < 3; i++ {
		if skip {
			continue
		}
		p, err = open()
		if err == nil {
			break
		}
	}
	if err != nil {
		return
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func doubleErrClearedUnsafe() {
	res, err := open()
	if err != nil {
		err = nil
	}
	if err != nil {
		return
	}
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
}

func doubleOkMutatedUnsafe(x any) {
	v, ok := x.(*S)
	if !ok {
		ok = true
	}
	if ok {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}
`
	dir := writeTestFiles(t, map[string]string{"mergeok/mergeok.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "mergeok")
	if len(results) != 1 || len(results[0].Diagnostics) != 7 {
		t.Fatalf("got diagnostics %+v, want 7", results[0].Diagnostics)
	}
	for _, d := range results[0].Diagnostics {
		if d.Category != CategoryUnguardedPointer {
			t.Errorf("diag %q category = %q, want %q", d.Message, d.Category, CategoryUnguardedPointer)
		}
	}
}

func TestAddrOfNonNilOrigins(t *testing.T) {
	files := map[string]string{
		"config/config.go": `package config

type TLS struct {
	Enabled bool
}

type Server struct {
	TLS TLS
}

var Default = Server{TLS: TLS{Enabled: true}}
`,
		"usecfg/usecfg.go": `package usecfg

import "config"

func addrPkgVarSafe() {
	c := &config.Default
	_ = c.TLS.Enabled
}

func guardedFieldAddrSafe(cfg *config.Server) {
	if cfg == nil {
		return
	}
	t := &cfg.TLS
	_ = t.Enabled
}

func unguardedFieldAddrFlagsBaseNotResult(cfg *config.Server) {
	t := &cfg.TLS // want "pointer \"cfg\" is used in this function but never nil-checked"
	_ = t.Enabled
}
`,
	}
	dir := writeTestFiles(t, files)
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "usecfg")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 1 {
		t.Fatalf("got %d diagnostics (%+v), want 1", len(diags), diags)
	}
	if diags[0].Category != CategoryUnguardedPointer {
		t.Errorf("category = %q, want %q", diags[0].Category, CategoryUnguardedPointer)
	}
}

func TestDeferAddrAndSideEffects(t *testing.T) {
	src := `package defereffects

type Conn struct{ ID int }

func (c *Conn) Do() error {
	if c == nil {
		return nil
	}
	return nil
}

func closeConn(_ **Conn) {}
func resetConn(c **Conn) **Conn {
	if c != nil {
		*c = nil
	}
	return c
}

func deferDirectAddrSafe(conn *Conn) error {
	if conn == nil {
		return nil
	}
	defer closeConn(&conn)
	return conn.Do()
}

func deferDirectConvertedAddrSafe(conn *Conn) error {
	if conn == nil {
		return nil
	}
	defer closeConn((**Conn)(&conn))
	return conn.Do()
}

func deferNestedCallAddrKillsImmediately(conn *Conn) error {
	if conn == nil {
		return nil
	}
	defer closeConn(resetConn(&conn))
	return conn.Do() // want "pointer \"conn\" has a nil check that may not cover this use"
}
`
	dir := writeTestFiles(t, map[string]string{"defereffects/defer.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "defereffects")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 1 {
		t.Fatalf("got %d diagnostics (%+v), want 1", len(diags), diags)
	}
	if diags[0].Category != CategoryIncompleteGuard {
		t.Errorf("category = %q, want %q", diags[0].Category, CategoryIncompleteGuard)
	}
}

func TestClosureWriteInvalidation(t *testing.T) {
	src := `package closurekills

type S struct{ X int }
type Req struct {
	A int
	B int
	C int
}
type Server struct{ h func() }

func (srv *Server) Serve() {
	if srv != nil && srv.h != nil {
		srv.h()
	}
}

func newServer(h func()) (*Server, error) { return &Server{h: h}, nil }
func open() (*S, error)                   { return &S{}, nil }
func otherErr() error                     { return nil }
func run(fn func())                       { fn() }
func serveReq(h func(*Req))               { h(&Req{A: 1, B: 2, C: 3}) }
func checkInt(_ int)                      {}
func resetPtr(_ **S)                      {}

func storedClosureReset(p *S) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func immediateClosureReset(p *S) {
	if p == nil {
		return
	}
	func() { p = nil }()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func goroutineClosureReset(p *S) {
	if p == nil {
		return
	}
	go func() { p = nil }()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func callbackClosureReset(p *S) {
	if p == nil {
		return
	}
	run(func() { p = nil })
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func passedClosureVarKillsTarget() {
	got := &Req{A: 1}
	h := func(r *Req) { got = r }
	serveReq(h)
	_ = got.A // want "pointer \"got\" is used in this function but never nil-checked"
}

func serverHoldingClosureKillsOnServe(p *S) {
	if p == nil {
		return
	}
	h := func() { p = nil }
	srv, err := newServer(h)
	if err != nil {
		return
	}
	srv.Serve()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func structFieldHoldingClosureKillsOnServe(p *S) {
	if p == nil {
		return
	}
	var srv Server
	srv.h = func() { p = nil }
	srv.Serve()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func nestedClosureReset(p *S) {
	if p == nil {
		return
	}
	makeReset := func() func() {
		return func() { p = nil }
	}
	fn := makeReset()
	fn()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func closureAddrTakenReset(p *S) {
	if p == nil {
		return
	}
	fn := func() { resetPtr(&p) }
	fn()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func closureMutatesErrLink() {
	res, err := open()
	clear := func() { err = otherErr() }
	clear()
	if err != nil {
		return
	}
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
}

func closureMutatesSwitchTag(p *S) {
	clobber := func() *S {
		p = nil
		return nil
	}
	switch p {
	case clobber():
		return
	case nil:
		return
	default:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func directCallsAfterClosureCaptureSafe() {
	var got *Req
	h := func(r *Req) { got = r }
	serveReq(h)
	if got == nil {
		return
	}
	checkInt(got.A)
	checkInt(got.B)
	checkInt(got.C)
}

func readOnlyClosureSafe(p *S) {
	if p == nil {
		return
	}
	fn := func() { _ = 1 }
	fn()
	_ = p.X
}

func shadowedLocalClosureSafe(p *S, x any) {
	if p == nil {
		return
	}
	fn := func() {
		p := &S{}
		p = nil
		_ = p
		switch v := x.(type) {
		case *S:
			v = nil
			_ = v
		}
	}
	fn()
	_ = p.X
}

func deferredClosureDoesNotKillBeforeReturn(p *S) {
	if p == nil {
		return
	}
	defer func() { p = nil }()
	defer run(func() { p = nil })
	_ = p.X
}

func deferEvaluatesArgsAndCalleeNow(p *S) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	getFn := func() func() {
		reset()
		return func() {}
	}
	defer getFn()()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func closureRangeAssignsOuter(p *S, items []*S) {
	if p == nil {
		return
	}
	clobber := func() {
		for _, p = range items {
		}
	}
	clobber()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func builtinCallDoesNotInvokeClosure(p *S, items []int) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	_ = len(items)
	_ = p.X
	reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}
`
	dir := writeTestFiles(t, map[string]string{"closurekills/closure.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "closurekills")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	wantCats := []string{
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryUnguardedPointer,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryUnguardedPointer,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
	}
	diags := results[0].Diagnostics
	if len(diags) != len(wantCats) {
		t.Fatalf("got %d diagnostics (%+v), want %d", len(diags), diags, len(wantCats))
	}
	for i, d := range diags {
		if d.Category != wantCats[i] {
			t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, wantCats[i])
		}
	}
}

func TestBoolConstAndPtrNeqConditions(t *testing.T) {
	src := `package condforms

import "errors"

type S struct{ X int }
type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func errorsAsEqFalseSafe(err error) {
	var target *MyErr
	if errors.As(err, &target) == false {
		return
	}
	_ = target.Msg
}

func errorsAsNeqTrueSafe(err error) {
	var target *MyErr
	if errors.As(err, &target) != true {
		return
	}
	_ = target.Msg
}

func parenNilEqTrueSafe(p *S) {
	if (p != nil) == true {
		_ = p.X
	}
	if (p == nil) != true {
		_ = p.X
	}
}

func switchTrueAndFalseSafe(p *S, err error) {
	switch true {
	case p != nil:
		_ = p.X
	}
	switch false {
	case p == nil:
		_ = p.X
	}
	switch p != nil {
	case true:
		_ = p.X
	}
	var target *MyErr
	switch true {
	case errors.As(err, &target):
		_ = target.Msg
	}
}

func ptrNeqKnownSafe(p, q *S) {
	known := &S{}
	if p != known {
		return
	}
	_ = p.X

	if known != q {
		return
	}
	_ = q.X
}

func errorsAsEqFalseTrueBranchUnsafe(err error) {
	var target *MyErr
	if errors.As(err, &target) == false {
		_ = target.Msg // want "pointer \"target\" is used in this function but never nil-checked"
	}
}

func switchTrueOutsideErrorsAsUnsafe(err error) {
	var target *MyErr
	switch true {
	case errors.As(err, &target):
		_ = target.Msg
	}
	_ = target.Msg // want "pointer \"target\" is used in this function but never nil-checked"
}

func ptrNeqKnownTrueBranchUnsafe(p *S) {
	known := &S{}
	if p != known {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}
`
	dir := writeTestFiles(t, map[string]string{"condforms/condforms.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "condforms")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	wantCats := []string{
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
	}
	diags := results[0].Diagnostics
	if len(diags) != len(wantCats) {
		t.Fatalf("got %d diagnostics (%+v), want %d", len(diags), diags, len(wantCats))
	}
	for i, d := range diags {
		if d.Category != wantCats[i] {
			t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, wantCats[i])
		}
	}
}

func TestNegativeBoolAlias(t *testing.T) {
	src := `package negalias

type S struct{ X int }

func open() (*S, error) { return &S{}, nil }
func getPtr() *S        { return nil }
func logNil()           {}

func missingEarlyReturnSafe(p *S) {
	missing := p == nil
	if missing {
		return
	}
	_ = p.X
}

func missingNegatedSafe(p *S) {
	missing := p == nil
	if !missing {
		_ = p.X
	}
}

func missingCopyAliasSafe(p *S) {
	missing := p == nil
	q := p
	if missing {
		return
	}
	_ = q.X
}

func missingDoubleCheckSafe(p *S) {
	missing := p == nil
	if missing {
		logNil()
	}
	if missing {
		return
	}
	_ = p.X
}

func missingErrAliasSafe() {
	res, err := open()
	hasErr := err != nil
	if hasErr {
		return
	}
	_ = res.X
}

func missingTrueBranchUnsafe(p *S) {
	missing := p == nil
	if missing {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func missingReassignedUnsafe(p *S) {
	missing := p == nil
	p = getPtr()
	if missing {
		return
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}
`
	dir := writeTestFiles(t, map[string]string{"negalias/negalias.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "negalias")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 2 {
		t.Fatalf("got %d diagnostics (%+v), want 2", len(diags), diags)
	}
	for _, d := range diags {
		if d.Category != CategoryIncompleteGuard {
			t.Errorf("diag %q category = %q, want %q", d.Message, d.Category, CategoryIncompleteGuard)
		}
	}
}

func TestPostReportDedup(t *testing.T) {
	src := `package dedup

type S struct {
	X    int
	Y    int
	Z    int
	Next *S
}

func getPtr() *S { return nil }

func twoUnguardedUsesEmitOnce(p *S) {
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p.Y
	_ = p.X + p.Y
}

func crossBlockDominatingDerefEmitsOnce(p *S) int {
	if p.X > 0 { // want "pointer \"p\" is used in this function but never nil-checked"
		return p.X
	}
	return -p.X
}

func nonDominatingBranchStillReportsMerge(p *S, cond bool) {
	if cond {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
	_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
}

func bothBranchesReportDominatesMerge(p *S, cond bool) {
	if cond {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	} else {
		_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
	}
	_ = p.Z
}

func branchKillInvalidatesCrossBlockDedup(p *S, cond bool) {
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	if cond {
		p = getPtr()
	}
	_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
}

func nolintInlineDoesNotSuppressNextUse(p *S) {
	_ = p.X //nolint:nilguard
	_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
}

func nolintStandaloneDoesNotSuppressLaterUse(p *S) {
	//nolint:nilguard
	_ = p.X
	_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
}

func nolintDoesNotSuppressDownstreamBlocks(p *S, cond bool) {
	_ = p.X //nolint:nilguard
	if cond {
		_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
	}
	_ = p.Z // want "pointer \"p\" is used in this function but never nil-checked"
}

func nolintInOneBranchDoesNotDominateMerge(p *S, cond bool) {
	if cond {
		_ = p.X //nolint:nilguard
	} else {
		_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
	}
	_ = p.Z // want "pointer \"p\" is used in this function but never nil-checked"
}

func reassignAfterReportFlagsAgain(p *S) {
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	p = p.Next
	_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
}

func shortCircuitPropagatesUnconditionalLHSOnly(p, q *S) {
	_ = p.X > 0 && q.X > 0 // want "pointer \"p\" is used in this function but never nil-checked" "pointer \"q\" is used in this function but never nil-checked"
	_ = p.Y
	_ = q.Y // want "pointer \"q\" is used in this function but never nil-checked"
}
`
	dir := writeTestFiles(t, map[string]string{"dedup/dedup.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "dedup")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 19 {
		t.Fatalf("got %d diagnostics (%+v), want 19", len(diags), diags)
	}
	for _, d := range diags {
		if d.Category != CategoryUnguardedPointer {
			t.Errorf("diag %q category = %q, want %q", d.Message, d.Category, CategoryUnguardedPointer)
		}
	}

	t.Run("DisableNoLint emits nolint line without suppressing subsequent use", func(t *testing.T) {
		pluginSrc := `package dedupplugin

type S struct {
	X int
	Y int
	Z int
}

func inlineNoLintStillReportsNextUse(p *S) {
	_ = p.X //nolint:nilguard // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p.Z
}

func standaloneNoLintStillReportsDownstream(p *S, cond bool) {
	//nolint:nilguard
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	if cond {
		_ = p.Y // want "pointer \"p\" is used in this function but never nil-checked"
	}
	_ = p.Z // want "pointer \"p\" is used in this function but never nil-checked"
}
`
		pluginDir := writeTestFiles(t, map[string]string{"dedupplugin/dedupplugin.go": pluginSrc})
		pluginRes := analysistest.Run(t, pluginDir, NewAnalyzer(Config{DisableNoLint: true}), "dedupplugin")
		if len(pluginRes) != 1 {
			t.Fatalf("got %d results, want 1", len(pluginRes))
		}
		pluginDiags := pluginRes[0].Diagnostics
		if len(pluginDiags) != 5 {
			t.Fatalf("got %d diagnostics (%+v), want 5", len(pluginDiags), pluginDiags)
		}
		for _, d := range pluginDiags {
			if d.Category != CategoryUnguardedPointer {
				t.Errorf("diag %q category = %q, want %q", d.Message, d.Category, CategoryUnguardedPointer)
			}
		}
	})
}

func TestTypeCanHoldClosure(t *testing.T) {
	foreignSrc := `package foreign

type OpaqueWithFn struct {
	fn func()
}

type ExportedWithFn struct {
	Fn func()
}
`
	src := `package typecheck

import (
	"foreign"
	"log"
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
	vTestingT   *testing.T
	vTestingTB  testing.TB
	vOSFile     *os.File
	vLogger     *log.Logger
	vForeignOpq *foreign.OpaqueWithFn
	vForeignExp *foreign.ExportedWithFn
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
		{name: "*os.File", typ: varType("vOSFile"), want: false},
		{name: "*log.Logger", typ: varType("vLogger"), want: false},
		{name: "foreign unexported func field", typ: varType("vForeignOpq"), want: false},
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
			if got := typeCanHoldClosure(tc.typ, pkg); got != tc.want {
				t.Errorf("typeCanHoldClosure(%v) = %v, want %v", tc.typ, got, tc.want)
			}
		})
	}
}

func TestTypeAwareClosureHoldersRangeAndConstConds(t *testing.T) {
	src := `package flowfixes

import (
	"context"
	"net/http"
	"testing"
)

type S struct{ X int }

type Holder struct {
	Code int
	Fn   func()
}

type Resetter struct {
	onReset func()
}

func (r *Resetter) OnReset(fn func()) {
	if r != nil {
		r.onReset = fn
	}
}

func (r *Resetter) OnResetChain(fn func()) *Resetter {
	if r != nil {
		r.onReset = fn
	}
	return r
}

func (r *Resetter) Reset() {
	if r != nil && r.onReset != nil {
		r.onReset()
	}
}

func (r *Resetter) Iter(yield func() bool) {
	if r != nil && r.onReset != nil {
		r.onReset()
	}
	yield()
}

func doWithServer(_ *Resetter) *http.Response { return &http.Response{StatusCode: 200} }
func serveCode(fn func()) int                 { fn(); return 200 }
func checkInt(_ int)                          {}
func checkErr(_ error)                        {}
func open() (*S, error)                       { return &S{}, nil }
func runErr(fn func() error) error            { return fn() }

func respStatusCodeFromTaintedRespSafe() {
	var got *S
	srv := &Resetter{}
	srv.OnReset(func() { got = &S{X: 1} })
	resp := doWithServer(srv)
	if got == nil || resp == nil {
		return
	}
	checkInt(resp.StatusCode)
	reader := func() int {
		if resp == nil {
			return 0
		}
		return resp.StatusCode
	}
	checkInt(reader())
	_ = got.X
}

func basicFieldAssignDoesNotTaintHolder() {
	var got *S
	var h Holder
	h.Code = serveCode(func() { got = &S{X: 1} })
	if got == nil {
		return
	}
	checkInt(h.Code)
	_ = got.X
}

func singleErrAssignDoesNotTaintErr() {
	var got *S
	err := runErr(func() error {
		got = &S{X: 1}
		return nil
	})
	if err != nil || got == nil {
		return
	}
	checkErr(err)
	_ = got.X
}

func cancelDoesNotKillClosureTarget(ctx context.Context) {
	var got *S
	_ = serveCode(func() { got = &S{X: 1} })
	_, cancel := context.WithCancel(ctx)
	if got == nil {
		return
	}
	cancel()
	_ = got.X
}

func testingCleanupDoesNotTaintT(t *testing.T) {
	var got *S
	t.Cleanup(func() { got = nil })
	got = &S{X: 1}
	t.Log("checked")
	_ = got.X
}

func structFieldClosureKills(p *S) {
	if p == nil {
		return
	}
	var h Holder
	h.Fn = func() { p = nil }
	h.Fn()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func mapClosureKills(p *S) {
	if p == nil {
		return
	}
	m := map[string]func(){}
	m["k"] = func() { p = nil }
	m["k"]()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func conditionalClosureAssignKills(p *S, cond bool) {
	if p == nil {
		return
	}
	var fn func()
	if cond {
		fn = func() { p = nil }
	}
	if fn != nil {
		fn()
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func methodExprReceiverTaintKills(p *S) {
	if p == nil {
		return
	}
	srv := &Resetter{}
	(*Resetter).OnReset(srv, func() { p = nil })
	p = &S{}
	srv.Reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func chainedMethodReceiverTaintKills(p *S) {
	if p == nil {
		return
	}
	srv := &Resetter{}
	srv.OnResetChain(func() { p = nil }).Reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func wrapperCallingIntClosureKills(p *S) {
	if p == nil {
		return
	}
	resetInt := func() int {
		p = nil
		return 0
	}
	wrapper := func() {
		checkInt(resetInt())
	}
	wrapper()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func wrapperReturningClosureKills(p *S) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	makeGetter := func() func() { return reset }
	fn := makeGetter()
	fn()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func wrapperRangingOverFuncKills(p *S) {
	if p == nil {
		return
	}
	seq := func(yield func() bool) {
		p = nil
		yield()
	}
	ranger := func() {
		for range seq {
		}
	}
	ranger()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func rangeOverFuncBreakAfterAssignKills() {
	var p *S
	seq := func(yield func() bool) {
		yield()
		p = nil
	}
	for range seq {
		p = &S{}
		break
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func rangeOverMethodIterKills(p *S) {
	if p == nil {
		return
	}
	srv := &Resetter{}
	srv.OnReset(func() { p = nil })
	p = &S{}
	for range srv.Iter {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func constCondDeadBranchesSafe(p *S) {
	if false {
		_ = p.X
	}
	for false {
		_ = p.X
	}
	if true {
		p = &S{}
	}
	_ = p.X
}

func forTrueWithAbortBreakUnsafe(abort bool) {
	var p *S
	var err error
	for true {
		p, err = open()
		if err == nil {
			break
		}
		if abort {
			break
		}
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}
`
	dir := writeTestFiles(t, map[string]string{"flowfixes/flowfixes.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "flowfixes")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	wantCats := []string{
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryUnguardedPointer,
		CategoryIncompleteGuard,
		CategoryUnguardedPointer,
	}
	diags := results[0].Diagnostics
	if len(diags) != len(wantCats) {
		t.Fatalf("got %d diagnostics (%+v), want %d", len(diags), diags, len(wantCats))
	}
	for i, d := range diags {
		if d.Category != wantCats[i] {
			t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, wantCats[i])
		}
	}
}

func TestTestifyTrueFalseEdgeCases(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func True(_ TestingT, _ bool, _ ...any)             {}
func Truef(_ TestingT, _ bool, _ string, _ ...any)  {}
func False(_ TestingT, _ bool, _ ...any)            {}
func Falsef(_ TestingT, _ bool, _ string, _ ...any) {}
func (*Assertions) True(_ bool, _ ...any)           {}
func (*Assertions) False(_ bool, _ ...any)          {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func True(_ TestingT, _ bool, _ ...any) bool             { return true }
func False(_ TestingT, _ bool, _ ...any) bool            { return true }
func (*Assertions) True(_ bool, _ ...any) bool           { return true }
func (*Assertions) False(_ bool, _ ...any) bool          { return true }
`,
		"tfedge/tfedge.go": `package tfedge

import (
	"errors"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X int }
type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func resetInt(p **S) int {
	if p != nil {
		*p = nil
	}
	return 0
}

func requireTrueFormatArgUnguarded(t *testing.T, p *S) {
	require.True(t, p != nil, p.X) // want "pointer \"p\" has a nil check that may not cover this use"
	_ = p.X
}

func requireTruePostArgKills(t *testing.T, p *S) {
	require.True(t, p != nil, resetInt(&p))
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func assertTruePostArgKills(t *testing.T, p *S) {
	if assert.True(t, p != nil, resetInt(&p)) {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func requireTrueErrorsAsGuarded(t *testing.T, err error) {
	var target *MyErr
	require.True(t, errors.As(err, &target))
	_ = target.Msg
}

func requireTrueCompoundShortCircuitSafe(t *testing.T, p *S) {
	require.True(t, p != nil && p.X > 0)
	_ = p.X
}

func assertFalseEarlyReturnSafe(t *testing.T, p *S) {
	if !assert.False(t, p == nil) {
		return
	}
	_ = p.X
}
`,
	}
	dir := writeTestFiles(t, files)
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "tfedge")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 3 {
		t.Fatalf("got %d diagnostics (%+v), want 3", len(diags), diags)
	}
	for i, d := range diags {
		if d.Category != CategoryIncompleteGuard {
			t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, CategoryIncompleteGuard)
		}
	}
}

func TestGo126NewExpr(t *testing.T) {
	if version.Compare(runtime.Version(), "go1.26") < 0 {
		t.Skipf("requires go1.26+, running %s", runtime.Version())
	}
	src := `package newexpr

type S struct{ X int }

func newExprNonNil() {
	p := new(42)
	_ = *p
	s := new(S{X: 1})
	_ = s.X
}

func newExprArgDerefStillChecked(q *S) {
	p := new(q.X) // want "pointer \"q\" is used in this function but never nil-checked"
	_ = *p
}
`
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, map[string]string{"newexpr/newexpr.go": src})
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "newexpr")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			diags := results[0].Diagnostics
			if len(diags) != 1 {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want 1", strict, len(diags), diags)
			}
			if diags[0].Category != CategoryUnguardedPointer {
				t.Errorf("strict=%v: category = %q, want %q", strict, diags[0].Category, CategoryUnguardedPointer)
			}
		})
	}
}

func TestPreciseNG004AndMethodValueEdgeCases(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func New(_ TestingT) *Assertions               { return &Assertions{} }
func NotNil(_ TestingT, _ any, _ ...any)       {}
func Nil(_ TestingT, _ any, _ ...any)          {}
func Nilf(_ TestingT, _ any, _ string, _ ...any) {}
func True(_ TestingT, _ bool, _ ...any)        {}
func (*Assertions) Nil(_ any, _ ...any)        {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func New(_ TestingT) *Assertions                    { return &Assertions{} }
func NotNil(_ TestingT, _ any, _ ...any) bool       { return true }
func Nil(_ TestingT, _ any, _ ...any) bool          { return true }
func Nilf(_ TestingT, _ any, _ string, _ ...any) bool { return true }
func (*Assertions) Nil(_ any, _ ...any) bool        { return true }
`,
		"prec/prec.go": `package prec

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X    int
	Next *S
}

func (s *S) Method()   {}
func (s S) ValMethod() {}

func getPtr() *S          { return &S{} }
func useInt(_ int)        {}
func resetBool(_ **S) bool { return false }
func resetInt(_ **S) int  { return 0 }
func resetPtr(_ **S)      {}

func explicitDerefPtrMethodPropagates(p *S) {
	(*p).Method() // want "pointer \"p\" is used in this function but never nil-checked"
	_ = p.X
}

func nestedSelectorPtrMethodValueChecksOuter(p *S) {
	f := p.Next.Method // want "pointer \"p\" is used in this function but never nil-checked"
	_ = f
	_ = p.X
}

func selfReassignBeforeNilCheckIsNG001(p *S) {
	p = p.Next // want "pointer \"p\" is used in this function but never nil-checked"
	if p == nil {
		return
	}
	_ = p.X
}

func siblingBranchReassignBeforeNilCheckIsNG001(n *S, cond bool) {
	if cond {
		useInt(n.X) // want "pointer \"n\" is used in this function but never nil-checked"
	} else {
		n = getPtr()
		if n == nil {
			return
		}
	}
}

func siblingBranchSameValueNilCheckIsNG004(p *S, cond bool) {
	if cond {
		useInt(p.X) // want "pointer \"p\" has a nil check that may not cover this use"
	} else {
		if p == nil {
			return
		}
	}
}

func sameNodePostUseCheckVsInterveningWrite(p, q *S) bool {
	a := p.X > 0 && p != nil // want "pointer \"p\" has a nil check that may not cover this use"
	b := q.X > 0 && resetBool(&q) && q != nil // want "pointer \"q\" is used in this function but never nil-checked"
	return a || b
}

func requireAndAssertNilChecks(t *testing.T, p, q, r *S) {
	require.Nil(t, p)
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	if !assert.Nil(t, q) {
		_ = q.X
	}

	if assert.Nil(t, r) {
		_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"
	}
}

func branchBothReassignBeforeNilCheckIsNG001(n *S, cond bool) {
	useInt(n.X) // want "pointer \"n\" is used in this function but never nil-checked"
	if cond {
		n = getPtr()
	} else {
		n = getPtr()
	}
	if n == nil {
		return
	}
}

func postUseInterveningRangeSelectValueSpecDeferSendGoIncDec(p, q, r, s, u, v, w *S, items []*S, ch chan int, pch <-chan *S) {
	useInt(p.X) // want "pointer \"p\" is used in this function but never nil-checked"
	for _, p = range items {
		if p == nil {
			return
		}
	}

	useInt(q.X) // want "pointer \"q\" is used in this function but never nil-checked"
	select {
	case q = <-pch:
		if q == nil {
			return
		}
	case ch <- resetInt(&r):
		_ = r
	}

	useInt(s.X) // want "pointer \"s\" is used in this function but never nil-checked"
	var _ = resetInt(&s)
	if s == nil {
		return
	}

	useInt(u.X) // want "pointer \"u\" is used in this function but never nil-checked"
	defer useInt(resetInt(&u))
	if u == nil {
		return
	}

	useInt(v.X) // want "pointer \"v\" is used in this function but never nil-checked"
	ch <- resetInt(&v)
	if v == nil {
		return
	}

	useInt(w.X) // want "pointer \"w\" is used in this function but never nil-checked"
	go resetPtr(&w)
	if w == nil {
		return
	}
}

func postUseInterveningIncDecAndRangeOverFunc(p, q *S) {
	useInt(p.X) // want "pointer \"p\" is used in this function but never nil-checked"
	arr := []int{0, 1}
	arr[resetInt(&p)]++
	if p == nil {
		return
	}

	useInt(q.X) // want "pointer \"q\" is used in this function but never nil-checked"
	seq := func(yield func() bool) {
		q = nil
		yield()
	}
	for range seq {
		if q == nil {
			return
		}
	}
}

func postUseTestifyAndSwitchChecksAreNG004(t *testing.T, p, q, r, s *S) {
	useInt(p.X) // want "pointer \"p\" has a nil check that may not cover this use"
	require.NotNil(t, p)

	useInt(q.X) // want "pointer \"q\" has a nil check that may not cover this use"
	require.True(t, q != nil)

	useInt(r.X) // want "pointer \"r\" has a nil check that may not cover this use"
	if assert.NotNil(t, r) {
		_ = r.X
	}

	useInt(s.X) // want "pointer \"s\" has a nil check that may not cover this use"
	switch {
	case s == nil:
		return
	}
}

func wrapperRangingOverClosureSliceKills() {
	var p *S
	var cbs []func()
	cbs = append(cbs, func() { p = nil })
	runAll := func() {
		for _, cb := range cbs {
			cb()
		}
	}
	p = &S{}
	runAll()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func switchBoolTagClosureMutationAndSafeOrder(p, q *S) {
	clobber := func() bool {
		p = nil
		return false
	}
	switch p != nil {
	case clobber():
		return
	case true:
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}

	switch q != nil {
	case true:
		_ = q.X
	case resetBool(&q):
		return
	}
}
`,
	}
	dir := writeTestFiles(t, files)
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "prec")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	wantCats := []string{
		CategoryUnguardedPointer, // explicitDerefPtrMethodPropagates
		CategoryUnguardedPointer, // nestedSelectorPtrMethodValueChecksOuter
		CategoryUnguardedPointer, // selfReassignBeforeNilCheckIsNG001
		CategoryUnguardedPointer, // siblingBranchReassignBeforeNilCheckIsNG001
		CategoryIncompleteGuard,  // siblingBranchSameValueNilCheckIsNG004
		CategoryIncompleteGuard,  // sameNodePostUseCheckVsInterveningWrite (p)
		CategoryUnguardedPointer, // sameNodePostUseCheckVsInterveningWrite (q)
		CategoryIncompleteGuard,  // requireAndAssertNilChecks (p)
		CategoryIncompleteGuard,  // requireAndAssertNilChecks (r)
		CategoryUnguardedPointer, // branchBothReassignBeforeNilCheckIsNG001
		CategoryUnguardedPointer, // p range
		CategoryUnguardedPointer, // q select
		CategoryUnguardedPointer, // s ValueSpec
		CategoryUnguardedPointer, // u defer
		CategoryUnguardedPointer, // v send
		CategoryUnguardedPointer, // w go
		CategoryUnguardedPointer, // p incdec
		CategoryUnguardedPointer, // q range-over-func
		CategoryIncompleteGuard,  // p require.NotNil
		CategoryIncompleteGuard,  // q require.True
		CategoryIncompleteGuard,  // r assert.NotNil
		CategoryIncompleteGuard,  // s switch
		CategoryUnguardedPointer, // wrapperRangingOverClosureSliceKills
		CategoryIncompleteGuard,  // switchBoolTagClosureMutationAndSafeOrder
	}
	diags := results[0].Diagnostics
	if len(diags) != len(wantCats) {
		t.Fatalf("got %d diagnostics (%+v), want %d", len(diags), diags, len(wantCats))
	}
	for i, d := range diags {
		if d.Category != wantCats[i] {
			t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, wantCats[i])
		}
	}
}

func TestIndirectAliasDeferredClosuresAndMethodReturnTaint(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func Nil(_ TestingT, _ any, _ ...any) bool { return true }
`,
		"taint/taint.go": `package taint

import (
	"testing"

	"github.com/stretchr/testify/assert"
)

type S struct{ X int }

type Builder struct {
	fn func()
}

func (b *Builder) OnReset(fn func()) *Builder {
	if b != nil {
		b.fn = fn
	}
	return b
}

func (b *Builder) WithTimeout(_ int) *Builder { return b }
func (b *Builder) Handler() func() {
	if b == nil {
		return nil
	}
	return b.fn
}
func (b *Builder) Reset() {
	if b != nil && b.fn != nil {
		b.fn()
	}
}

func open() (*S, error) { return &S{}, nil }

func builderChainAndFuncReturnStillKill(p, q *S) {
	if p == nil || q == nil {
		return
	}
	b := (&Builder{}).OnReset(func() { p = nil }).WithTimeout(5)
	if b == nil {
		return
	}
	p = &S{}
	b.Reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	b2 := (&Builder{}).OnReset(func() { q = nil })
	if b2 == nil {
		return
	}
	h := b2.Handler()
	q = &S{}
	h()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
}

func multiHopDeferredAndCycleSafe(p *S) {
	if p == nil {
		return
	}
	var a, b func()
	run := func() { a() }
	a = func() { b() }
	b = func() { p = nil }
	p = &S{}
	run()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	// Cyclic closure refs must converge cleanly without infinite recursion.
	var c1, c2 func()
	c1 = func() { c2() }
	c2 = func() { c1() }
	q := &S{}
	c1()
	_ = q.X
}

func closureWritingClosureVarPropagates(p *S) {
	if p == nil {
		return
	}
	var reset func()
	install := func() { reset = func() { p = nil } }
	install()
	p = &S{}
	reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func snapshotReturnedClosureSurvivesLaterClear(p *S) {
	if p == nil {
		return
	}
	reset := func() { p = nil }
	makeGetter := func() func() { return reset }
	fn := makeGetter()
	reset = func() {}
	p = &S{}
	fn()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func bareAndNegatedAssertNilErrDoNotGuard(t *testing.T) {
	res, err := open()
	assert.Nil(t, err)
	_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"

	res2, err2 := open()
	if !assert.Nil(t, err2) {
		_ = res2.X // want "pointer \"res2\" is used in this function but never nil-checked"
	}
}

func useBeforeIndirectNilWriteThenCheckIsNG001(p *S) {
	pp := &p
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	*pp = nil
	if p == nil {
		return
	}
}

func methodExprBuilderAndRangeIndirectTarget(p, q *S, items []*S) {
	if p == nil || q == nil {
		return
	}
	b := (*Builder).OnReset(&Builder{}, func() { p = nil })
	b = (*Builder).WithTimeout(b, 5)
	if b == nil {
		return
	}
	p = &S{}
	b.Reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	qq := &q
	for _, *qq = range items {
		_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
	}
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "taint")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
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

func TestPerWriteTaintAddrPrecisionAndPolicyRevocation(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func Nil(_ TestingT, _ any, _ ...any)    {}
func NotNil(_ TestingT, _ any, _ ...any) {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func Nil(_ TestingT, _ any, _ ...any) bool    { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool { return true }
`,
		"rev/rev.go": `package rev

import (
	"errors"
	"net/http"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X int }
func (s *S) Method() {}

type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

type HolderPP struct{ PP **S }
func (h *HolderPP) Clear() {}

type Server struct{ fn func() }
func (s *Server) OnReset(fn func()) {
	if s != nil {
		s.fn = fn
	}
}
func (s *Server) Reset() {
	if s != nil && s.fn != nil {
		s.fn()
	}
}

func open() (*S, error)       { return &S{}, nil }
func newClient() *http.Client { return &http.Client{} }
func mutatePP(_ **S)          {}
func resetBoolPP(_ **S) bool  { return false }
func mutateHolder(_ HolderPP) {}
func mutateAny(_ any)         {}
func useInt(_ int)            {}
func getFnPair(fn func()) (func(), error) {
	return fn, nil
}

func perWriteIsolatesClientFromReset(p *S) {
	if p == nil {
		return
	}
	var once sync.Once
	var client *http.Client
	var reset func()
	once.Do(func() {
		client = newClient()
		reset = func() { p = nil }
	})
	if client == nil {
		return
	}
	_, _ = client.Get("a")
	_, _ = client.Get("b")

	p = &S{}
	reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func perWriteLocalVarAndOuterRefPropagation(p, q *S) {
	if p == nil || q == nil {
		return
	}
	var reset func()
	installLocal := func() {
		fn := func() { p = nil }
		reset = fn
	}
	installLocal()
	p = &S{}
	reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	var otherFn func()
	wrapperLocal := func() {
		fn := otherFn
		fn()
	}
	otherFn = func() { q = nil }
	q = &S{}
	wrapperLocal()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
}

func perWriteNestedFuncLitRefAndMethodExprReceiver(p, q *S) {
	if p == nil || q == nil {
		return
	}
	var helper, reset func()
	install := func() {
		reset = func() { helper() }
	}
	install()
	helper = func() { p = nil }
	p = &S{}
	reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	srv := &Server{}
	installSrv := func() {
		fn := func() { q = nil }
		(*Server).OnReset(srv, fn)
	}
	installSrv()
	q = &S{}
	srv.Reset()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
}

func addrTakenCompositeAndOrderIndependentClosureKills(p, q, r, s *S) {
	if p == nil || q == nil || r == nil || s == nil {
		return
	}
	// Taking &p without passing it keeps guard even across p.Method().
	pp := &p
	p.Method()
	_ = p.X
	// Passing struct holding &p kills p.
	mutateHolder(HolderPP{PP: pp})
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	// Receiver holding &q kills q.
	h := &HolderPP{PP: &q}
	h.Clear()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"

	// Direct &r wrapped in any(...) passed to call kills r.
	mutateAny(any(&r))
	_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"

	// Closure *ss = nil declared BEFORE ss = &s still kills s.
	var ss **S
	clearLater := func() {
		if ss != nil {
			*ss = nil
		}
	}
	ss = &s
	s = &S{}
	clearLater()
	_ = s.X // want "pointer \"s\" has a nil check that may not cover this use"
}

func closureSafeNonNilStarWriteAndMutatePPCall(p, q *S) {
	if p == nil || q == nil {
		return
	}
	pp := &p
	safeUpdate := func() {
		if pp != nil {
			*pp = &S{}
		}
	}
	safeUpdate()
	_ = p.X

	qq := &q
	clearCall := func() { mutatePP(qq) }
	clearCall()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
}

func addrClassificationTakeOnlyVsAliasCall(p, q *S) {
	useInt(p.X) // want "pointer \"p\" has a nil check that may not cover this use"
	pp := &p
	_ = pp
	if p == nil {
		return
	}

	qq := &q
	useInt(q.X) // want "pointer \"q\" is used in this function but never nil-checked"
	mutatePP(qq)
	if q == nil {
		return
	}
}

func policyTrustedRevocationVariants(t *testing.T, err error, cond bool) {
	res1, err1 := open()
	if err1 != nil {
		return
	}
	if res1 != nil {
		_ = res1.X
	} else {
		_ = res1.X // want "pointer \"res1\" has a nil check that may not cover this use"
	}

	res2, err2 := open()
	if err2 != nil {
		return
	}
	switch res2 {
	case nil:
		_ = res2.X // want "pointer \"res2\" has a nil check that may not cover this use"
	}

	res3, err3 := open()
	if err3 != nil {
		return
	}
	require.Nil(t, res3)
	_ = res3.X // want "pointer \"res3\" has a nil check that may not cover this use"

	res4, err4 := open()
	if err4 != nil {
		return
	}
	if assert.Nil(t, res4) {
		_ = res4.X // want "pointer \"res4\" has a nil check that may not cover this use"
	}

	res5, err5 := open()
	if err5 != nil {
		return
	}
	if !assert.NotNil(t, res5) {
		_ = res5.X // want "pointer \"res5\" has a nil check that may not cover this use"
	}

	var target *MyErr
	if errors.As(err, &target) {
		if target == nil {
			_ = target.Msg // want "pointer \"target\" has a nil check that may not cover this use"
		}
	}

	res6, err6 := open()
	if err6 != nil {
		return
	}
	alias := res6
	if alias == nil {
		_ = alias.X // want "pointer \"alias\" has a nil check that may not cover this use"
	}

	var mixed *S
	if cond {
		mixed = &S{}
	} else {
		var merr error
		mixed, merr = open()
		if merr != nil {
			return
		}
	}
	if mixed == nil {
		_ = mixed.X // want "pointer \"mixed\" has a nil check that may not cover this use"
	}
}

func deferAliasPreservesGuard(p *S) {
	if p == nil {
		return
	}
	pp := &p
	defer mutatePP(pp)
	_ = p.X
}

func multiReturnAndNestedRefsInClosure(p, q, r *S, ch chan func()) {
	if p == nil || q == nil || r == nil {
		return
	}
	var reset, other func()
	var err error
	installPair := func() {
		var unused func()
		_ = unused
		reset, err = getFnPair(func() { p = nil })
		_ = err
	}
	installPair()
	p = &S{}
	reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	var cbs []func()
	cbs = append(cbs, func() { q = nil })
	var runner func()
	installRange := func() {
		runner = func() {
			for _, cb := range cbs {
				cb()
			}
		}
	}
	installRange()
	q = &S{}
	runner()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"

	other = func() { r = nil }
	var sender func() func()
	installSendRet := func() {
		sender = func() func() {
			var local = other
			ch <- local
			return local
		}
	}
	installSendRet()
	r = &S{}
	fn := sender()
	fn()
	_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"
}

func sameNodeAliasCallAndPolicyTrustedPtrEq(p, q *S) bool {
	qq := &q
	res := q.X > 0 && resetBoolPP(qq) && q != nil // want "pointer \"q\" is used in this function but never nil-checked"

	v, err := open()
	if err != nil {
		return res
	}
	if p == v {
		if p == nil {
			_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
		}
	}
	if v == p {
		if p == nil {
			_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
		}
	}
	return res
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "rev")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				CategoryIncompleteGuard,  // perWriteIsolatesClientFromReset
				CategoryIncompleteGuard,  // perWriteLocalVarAndOuterRefPropagation p
				CategoryIncompleteGuard,  // perWriteLocalVarAndOuterRefPropagation q
				CategoryIncompleteGuard,  // perWriteNestedFuncLitRefAndMethodExprReceiver p
				CategoryIncompleteGuard,  // perWriteNestedFuncLitRefAndMethodExprReceiver q
				CategoryIncompleteGuard,  // addrTakenCompositeAndOrderIndependentClosureKills p
				CategoryIncompleteGuard,  // addrTakenCompositeAndOrderIndependentClosureKills q
				CategoryIncompleteGuard,  // addrTakenCompositeAndOrderIndependentClosureKills r
				CategoryIncompleteGuard,  // addrTakenCompositeAndOrderIndependentClosureKills s
				CategoryIncompleteGuard,  // closureSafeNonNilStarWriteAndMutatePPCall q
				CategoryIncompleteGuard,  // addrClassificationTakeOnlyVsAliasCall p
				CategoryUnguardedPointer, // addrClassificationTakeOnlyVsAliasCall q
				CategoryIncompleteGuard,  // policyTrustedRevocationVariants res1
				CategoryIncompleteGuard,  // policyTrustedRevocationVariants res2
				CategoryIncompleteGuard,  // policyTrustedRevocationVariants res3
				CategoryIncompleteGuard,  // policyTrustedRevocationVariants res4
				CategoryIncompleteGuard,  // policyTrustedRevocationVariants res5
				CategoryIncompleteGuard,  // policyTrustedRevocationVariants target
				CategoryIncompleteGuard,  // policyTrustedRevocationVariants alias
				CategoryIncompleteGuard,  // policyTrustedRevocationVariants mixed
				CategoryIncompleteGuard,  // multiReturnAndNestedRefsInClosure p
				CategoryIncompleteGuard,  // multiReturnAndNestedRefsInClosure q
				CategoryIncompleteGuard,  // multiReturnAndNestedRefsInClosure r
				CategoryUnguardedPointer, // sameNodeAliasCallAndPolicyTrustedPtrEq q
				CategoryIncompleteGuard,  // sameNodeAliasCallAndPolicyTrustedPtrEq p == v
				CategoryIncompleteGuard,  // sameNodeAliasCallAndPolicyTrustedPtrEq v == p
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestDefaultModePolicyTrustedRevocation(t *testing.T) {
	src := `package defrev

type S struct{ X int }

func mapOkRevokedOnNilBranch(m map[string]*S, k string) {
	if v, ok := m[k]; ok {
		if v == nil {
			_ = v.X // want "pointer \"v\" has a nil check that may not cover this use"
		}
	}
}

func typeSwitchRevokedOnNilBranch(x any) {
	switch v := x.(type) {
	case *S:
		if v == nil {
			_ = v.X // want "pointer \"v\" has a nil check that may not cover this use"
		}
	}
}

func typeAssertOkRevokedOnNilBranch(x any) {
	if v, ok := x.(*S); ok {
		if v == nil {
			_ = v.X // want "pointer \"v\" has a nil check that may not cover this use"
		}
	}
}
`
	dir := writeTestFiles(t, map[string]string{"defrev/defrev.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "defrev")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 3 {
		t.Fatalf("got %d diagnostics (%+v), want 3", len(diags), diags)
	}
	for i, d := range diags {
		if d.Category != CategoryIncompleteGuard {
			t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, CategoryIncompleteGuard)
		}
	}
}

func TestAddrHoldersBoolDiffProvenLinksAndNestedClosures(t *testing.T) {
	src := `package addrflow

import (
	"fmt"
	"log"
	"os"
	"unsafe"
)

type S struct{ X int }

type Box struct{ PP **S }
func (b *Box) SetPP(pp **S) {
	if b != nil {
		b.PP = pp
	}
}
func (b *Box) Clear() {}

func open() (*S, error)       { return &S{}, nil }
func mutatePP(_ **S)          {}
func mutateAny(_ any)         {}
func mutateUnsafe(_ unsafe.Pointer) {}
func getUnknownPP() **S       { return nil }
func getUnsafe() unsafe.Pointer { return nil }
func wrapPP(pp **S) (**S, error) { return pp, nil }

func addrHoldersThroughAnySliceSetterAndClosures(p, q, r, s, u, v *S) {
	if p == nil || q == nil || r == nil || s == nil || u == nil || v == nil {
		return
	}
	// Stored in any kills p, while unrelated any does not.
	var a any = &p
	var unrelated any = 123
	mutateAny(unrelated)
	_ = p.X
	mutateAny(a)
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	// Slice append + range propagates addrHolders.
	var pps []**S
	pps = append(pps, &q)
	for _, pp := range pps {
		mutatePP(pp)
	}
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"

	// Method setter propagates addrHolders to receiver.
	b := &Box{}
	b.SetPP(&r)
	r = &S{}
	b.Clear()
	_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"

	// Closure writing &s to outer holder propagates addrHolders.
	var outerPP **S
	install := func() { outerPP = &s }
	install()
	s = &S{}
	mutatePP(outerPP)
	_ = s.X // want "pointer \"s\" has a nil check that may not cover this use"

	// Closure returning &u propagates returnAddrs to caller.
	makePP := func() **S { return &u }
	up, err := wrapPP(makePP())
	if err != nil {
		return
	}
	u = &S{}
	mutatePP(up)
	_ = u.X // want "pointer \"u\" has a nil check that may not cover this use"

	// Direct unsafe.Pointer kills addrTakenObjs even without local holder.
	_ = &v
	mutateUnsafe(getUnsafe())
	_ = v.X // want "pointer \"v\" has a nil check that may not cover this use"
}

func indirectWriteTargetedVsFallbackAndStdlibClean(a, b, c *S) {
	if a == nil || b == nil || c == nil {
		return
	}
	pp := &a
	_ = &b
	*pp = nil
	// b was NOT held by pp, so b stays safe while a is killed.
	_, _ = fmt.Fprintln(os.Stderr, "ok")
	log.Println("ok")
	_ = b.X
	_ = a.X // want "pointer \"a\" has a nil check that may not cover this use"

	// Fallback when LHS base is not a tracked local holder.
	_ = &c
	if u := getUnknownPP(); u != nil {
		*u = nil
	}
	_ = c.X // want "pointer \"c\" has a nil check that may not cover this use"
}

func boolConstAndErrAliasRevocationVsProven(p *S) {
	res, err := open()
	if err != nil {
		return
	}
	alwaysTrue := true
	alwaysFalse := false
	if res == nil {
		if alwaysTrue {
			_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
		}
		if !alwaysFalse {
			_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
		}
	}

	res2, err2 := open()
	hasErr := err2 != nil
	if hasErr {
		return
	}
	if res2 == nil {
		_ = res2.X // want "pointer \"res2\" has a nil check that may not cover this use"
	}

	// Positive proven bool alias stays Proven across later redundant nil check.
	ok := p != nil
	if ok {
		if p == nil {
			_ = 1
		}
		_ = p.X
	}
}

func deeplyNestedClosuresLinearTime(p *S) {
	if p == nil {
		return
	}
	var reset func()
	f := func() {
		f1 := func() {
			f2 := func() {
				f3 := func() {
					f4 := func() {
						f5 := func() {
							f6 := func() {
								f7 := func() {
									f8 := func() {
										f9 := func() {
											f10 := func() {
												f11 := func() {
													f12 := func() {
														f13 := func() {
															f14 := func() {
																f15 := func() {
																	f16 := func() {
																		f17 := func() {
																			f18 := func() {
																				f19 := func() {
																					f20 := func() {
																						reset = func() { p = nil }
																					}
																					f20()
																				}
																				f19()
																			}
																			f18()
																		}
																		f17()
																	}
																	f16()
																}
																f15()
															}
															f14()
														}
														f13()
													}
													f12()
												}
												f11()
											}
											f10()
										}
										f9()
									}
									f8()
								}
								f7()
							}
							f6()
						}
						f5()
					}
					f4()
				}
				f3()
			}
			f2()
		}
		f1()
	}
	f()
	p = &S{}
	reset()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}
`
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, map[string]string{"addrflow/addrflow.go": src})
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "addrflow")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			diags := results[0].Diagnostics
			if len(diags) != 12 {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want 12", strict, len(diags), diags)
			}
			for i, d := range diags {
				if d.Category != CategoryIncompleteGuard {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, CategoryIncompleteGuard)
				}
			}
		})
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

func TestReceiverPathTaintClosureNonNilKnownNilAndDerefUpgrade(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func Nil(_ TestingT, _ any, _ ...any)     {}
func NoError(_ TestingT, _ error, _ ...any) {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func Nil(_ TestingT, _ any, _ ...any) bool    { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool { return true }
`,
		"fix5/fix5.go": `package fix5

import (
	"errors"
	"log"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X int }
func (s *S) Method() {}
func (s *S) Close()  {}

type MyErr struct{ Msg string }
func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

type Store interface {
	Tx(func() error) error
	OnReset(func())
	Reset()
}

type Logger interface {
	Info(string)
}

type Nested struct {
	b Store
	c Store
}

func (n *Nested) Reset() {}

type Box struct {
	pp **S
}

func (b *Box) SetPP(pp **S) {
	if b != nil {
		b.pp = pp
	}
}

func (b *Box) Clear() {}

type Service struct {
	store Store
	log   Logger
	a     *Nested
	box   *Box
	cbs   []Store
}

func (s *Service) OnReset(_ func()) {}
func (s *Service) Reset()           {}

type EmbeddedSvc struct {
	Store
	log Logger
}

func (e *EmbeddedSvc) Reset() {}

func open() (*S, error)          { return &S{}, nil }
func openMyErr() (*MyErr, error) { return &MyErr{}, nil }
func load() *S                   { return &S{} }
func runAll(_ *Service)          {}

func receiverPathScopeMatrix(s, fresh *Service, freshStore Store) {
	if s == nil || fresh == nil {
		return
	}
	// Sibling call s.log.Info does not kill u tainted on s.store.
	var u *S
	err := s.store.Tx(func() error {
		u = load()
		return nil
	})
	if err != nil || u == nil {
		return
	}
	s.log.Info("ok")
	_ = u.X

	// Same path s.store.Reset kills u.
	s.store.Reset()
	_ = u.X // want "pointer \"u\" has a nil check that may not cover this use"

	// Root method s.Reset matches descendant {s, "store"}.
	u = &S{}
	s.Reset()
	_ = u.X // want "pointer \"u\" has a nil check that may not cover this use"

	// Passing root s to runAll(s) matches descendant {s, "store"}.
	u = &S{}
	runAll(s)
	_ = u.X // want "pointer \"u\" has a nil check that may not cover this use"

	// Copying s2 := s preserves path scoping: s2.log is safe, s2.store kills.
	u = &S{}
	s2 := s
	s2.log.Info("still ok")
	_ = u.X
	s2.store.Reset()
	_ = u.X // want "pointer \"u\" has a nil check that may not cover this use"

	// Overwriting s.store clears {s, "store"} and {s, "store.*"}.
	u = &S{}
	s.store = freshStore
	s.store.Reset()
	_ = u.X

	// Reassigning root s = fresh clears all {s, *}.
	var v *S
	_ = s.store.Tx(func() error {
		v = load()
		return nil
	})
	if v == nil {
		return
	}
	s = fresh
	s.store.Reset()
	_ = v.X
}

func nestedPathsAndRootTaintAndPromotedMethods(s *Service, es *EmbeddedSvc) {
	if s == nil || s.a == nil || es == nil {
		return
	}
	// Nested s.a.b vs sibling s.a.c vs ancestor s.a.
	var p *S
	s.a.b.OnReset(func() { p = nil })
	p = &S{}
	s.a.c.Reset()
	s.log.Info("ok")
	_ = p.X
	s.a.Reset()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"

	// Root taint s.OnReset affects s.log.Info.
	var q *S
	s.OnReset(func() { q = nil })
	q = &S{}
	s.log.Info("root tainted")
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"

	// Promoted interface method es.Tx taints {es, "Store"}, not es.log.
	var r *S
	_ = es.Tx(func() error {
		r = load()
		return nil
	})
	if r == nil {
		return
	}
	es.log.Info("ok")
	_ = r.X
	es.Reset()
	_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"
}

func closureInstallAndDeferredRefAndAddrHoldersScoped(s *Service) {
	if s == nil || s.box == nil {
		return
	}
	var p *S
	logClosure := func() {
		if s != nil {
			s.log.Info("x")
		}
	}
	storeClosure := func() {
		if s != nil {
			s.store.Reset()
		}
	}
	install := func() {
		if s != nil {
			s.store.OnReset(func() { p = nil })
		}
	}
	install()
	p = &S{}
	logClosure()
	_ = p.X
	storeClosure()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"

	// Receiver-path-scoped addrHolders: s.box.SetPP(&q) does not taint s.log.
	var q *S
	s.box.SetPP(&q)
	q = &S{}
	s.log.Info("ok")
	_ = q.X
	// Copying s2 := s preserves holderRefs, holderWrites, and addrHolders scoping.
	var r *S
	var deferred func()
	s.store.OnReset(func() { deferred() })
	var writer func()
	s.store.OnReset(func() { writer = func() { r = nil } })
	s2 := s
	s2.log.Info("still ok")
	_ = q.X
	deferred = func() { r = nil }
	r = &S{}
	s2.store.Reset()
	_ = r.X // want "pointer \"r\" is used in this function but never nil-checked"
	_ = writer
	s2.box.Clear()
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"

	// Indexed field path s.cbs[0] does not taint sibling s.log.
	var idxPtr *S
	if len(s.cbs) > 0 {
		s.cbs[0].OnReset(func() { idxPtr = nil })
		idxPtr = &S{}
		s.log.Info("ok")
		_ = idxPtr.X
		s.cbs[0].Reset()
		_ = idxPtr.X // want "pointer \"idxPtr\" is used in this function but never nil-checked"
	}

	// Range overwriting s.store clears {s, "store"} taint.
	var cleared *S
	s.store.OnReset(func() { cleared = nil })
	cleared = &S{}
	for _, s.store = range s.cbs {
		s.store.Reset()
	}
	_ = cleared
}

func closureNonNilWriteEdgeCases(p, q *S) {
	// Unguarded var initialized inside closure is still NG001.
	var unguarded *S
	init := func() { unguarded = &S{} }
	init()
	_ = unguarded.X // want "pointer \"unguarded\" is used in this function but never nil-checked"

	// Guarded pointer written with new(S) stays safe.
	if p == nil || q == nil {
		return
	}
	resetNew := func() { p = new(S) }
	resetNew()
	_ = p.X

	// Guarded pointer written with unknown call is still killed.
	resetLoad := func() { q = load() }
	resetLoad()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
}

func knownNilVariantsBlockPromotion(t *testing.T) {
	res1, err1 := open()
	if res1 == nil && err1 == nil {
		_ = res1.X // want "pointer \"res1\" has a nil check that may not cover this use"
	}

	res2, err2 := open()
	if res2 != nil {
		res2.Close()
	} else {
		if err2 == nil {
			_ = res2.X // want "pointer \"res2\" has a nil check that may not cover this use"
		}
	}

	res3, err3 := open()
	switch res3 {
	case nil:
		if err3 == nil {
			_ = res3.X // want "pointer \"res3\" has a nil check that may not cover this use"
		}
	}

	res4, err4 := open()
	if assert.Nil(t, res4) {
		if err4 == nil {
			_ = res4.X // want "pointer \"res4\" has a nil check that may not cover this use"
		}
	}

	res5, err5 := open()
	if !assert.NotNil(t, res5) {
		if err5 == nil {
			_ = res5.X // want "pointer \"res5\" has a nil check that may not cover this use"
		}
	}

	res6, err6 := open()
	if res6 == nil {
		alias := res6
		if err6 == nil {
			_ = alias.X // want "pointer \"alias\" is used in this function but never nil-checked"
		}
	}

	// Equality with known-nil var propagates knownNil and blocks promotion.
	var zero *S
	res7, err7 := open()
	if res7 == zero {
		if err7 == nil {
			_ = res7.X // want "pointer \"res7\" is used in this function but never nil-checked"
		}
	}

	// Typed-nil reassignment kills errLink and sets knownNil.
	res8, err8 := open()
	res8 = (*S)(nil)
	if err8 == nil {
		_ = res8.X // want "pointer \"res8\" is used in this function but never nil-checked"
	}

	// Non-exiting nil check before err check clears knownNil at merge.
	res9, err9 := open()
	if res9 == nil {
		log.Print("nil before err")
	}
	if err9 != nil {
		return
	}
	_ = res9.X

	// require.Nil followed by require.NoError blocks err promotion.
	res10, err10 := open()
	require.Nil(t, res10)
	require.NoError(t, err10)
	_ = res10.X // want "pointer \"res10\" has a nil check that may not cover this use"
}

func knownNilWithErrorsAsEdgeCases(err, otherErr error) {
	// Explicit nil before ok := errors.As still promotes on ok.
	var target *MyErr
	target = nil
	ok := errors.As(err, &target)
	if ok {
		_ = target.Msg
	}

	// Prior contradicted errLink is not revived by an ignored errors.As call.
	res, rerr := openMyErr()
	if res == nil {
		_ = errors.As(otherErr, &res)
		if rerr == nil {
			_ = res.Msg // want "pointer \"res\" has a nil check that may not cover this use"
		}
	}
}

func policyTrustedUpgradeVsNonPropagatingAndNoLint() {
	// Pointer-receiver method call does NOT upgrade PolicyTrusted -> Proven.
	res1, err1 := open()
	if err1 != nil {
		return
	}
	res1.Method()
	if res1 == nil {
		_ = res1.X // want "pointer \"res1\" has a nil check that may not cover this use"
	}

	// Nolint-suppressed deref does NOT upgrade PolicyTrusted -> Proven.
	res2, err2 := open()
	if err2 != nil {
		return
	}
	_ = res2.X //nolint:nilguard
	if res2 == nil {
		_ = res2.X // want "pointer \"res2\" has a nil check that may not cover this use"
	}
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "fix5")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				CategoryIncompleteGuard,  // receiverPathScopeMatrix u s.store.Reset
				CategoryIncompleteGuard,  // receiverPathScopeMatrix u s.Reset
				CategoryIncompleteGuard,  // receiverPathScopeMatrix u runAll(s)
				CategoryIncompleteGuard,  // receiverPathScopeMatrix u s2.store.Reset
				CategoryUnguardedPointer, // nestedPathsAndRootTaintAndPromotedMethods p
				CategoryUnguardedPointer, // nestedPathsAndRootTaintAndPromotedMethods q
				CategoryIncompleteGuard,  // nestedPathsAndRootTaintAndPromotedMethods r
				CategoryUnguardedPointer, // closureInstallAndDeferredRefAndAddrHoldersScoped p
				CategoryUnguardedPointer, // closureInstallAndDeferredRefAndAddrHoldersScoped r
				CategoryUnguardedPointer, // closureInstallAndDeferredRefAndAddrHoldersScoped q
				CategoryUnguardedPointer, // closureInstallAndDeferredRefAndAddrHoldersScoped idxPtr
				CategoryUnguardedPointer, // closureNonNilWriteEdgeCases unguarded
				CategoryIncompleteGuard,  // closureNonNilWriteEdgeCases q
				CategoryIncompleteGuard,  // knownNilVariantsBlockPromotion res1
				CategoryIncompleteGuard,  // knownNilVariantsBlockPromotion res2
				CategoryIncompleteGuard,  // knownNilVariantsBlockPromotion res3
				CategoryIncompleteGuard,  // knownNilVariantsBlockPromotion res4
				CategoryIncompleteGuard,  // knownNilVariantsBlockPromotion res5
				CategoryUnguardedPointer, // knownNilVariantsBlockPromotion alias
				CategoryUnguardedPointer, // knownNilVariantsBlockPromotion res7
				CategoryUnguardedPointer, // knownNilVariantsBlockPromotion res8
				CategoryIncompleteGuard,  // knownNilVariantsBlockPromotion res10
				CategoryIncompleteGuard,  // knownNilWithErrorsAsEdgeCases res
				CategoryIncompleteGuard,  // policyTrustedUpgradeVsNonPropagatingAndNoLint res1
				CategoryIncompleteGuard,  // policyTrustedUpgradeVsNonPropagatingAndNoLint res2
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestDefaultModeKnownNilBlocksMapOkPromotion(t *testing.T) {
	src := `package defkn

type S struct{ X int }

func mapOkBlockedByPriorNilCheck(m map[string]*S, k string) {
	v, ok := m[k]
	if v == nil {
		if ok {
			_ = v.X // want "pointer \"v\" has a nil check that may not cover this use"
		}
	}
}
`
	dir := writeTestFiles(t, map[string]string{"defkn/defkn.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "defkn")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 1 || diags[0].Category != CategoryIncompleteGuard {
		t.Fatalf("got diagnostics %+v, want 1 NG004", diags)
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
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"

	// *pp = &S{} inside if res == nil must NOT revive contradicted errLink.
	res1, err1 := open()
	rp := &res1
	if res1 == nil {
		*rp = &S{}
		if err1 == nil {
			_ = res1.X // want "pointer \"res1\" has a nil check that may not cover this use"
		}
	}

	// Closure res = &S{} inside if res == nil must NOT revive contradicted errLink.
	res2, err2 := open()
	fix := func() { res2 = &S{} }
	if res2 == nil {
		fix()
		if err2 == nil {
			_ = res2.X // want "pointer \"res2\" has a nil check that may not cover this use"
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
		_ = res1.X // want "pointer \"res1\" has a nil check that may not cover this use"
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
	_ = res2.X // want "pointer \"res2\" has a nil check that may not cover this use"

	// Bool-alias nil check before err check blocks err promotion.
	res3, err3 := open()
	missing3 := res3 == nil
	if missing3 {
		if err3 == nil {
			_ = res3.X // want "pointer \"res3\" has a nil check that may not cover this use"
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
			_ = res4.X // want "pointer \"res4\" has a nil check that may not cover this use"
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
		_ = alias5.X // want "pointer \"alias5\" has a nil check that may not cover this use"
	}

	// require.False on bool alias revokes policy trust.
	res6, err6 := open()
	if err6 != nil {
		return
	}
	ok6 := res6 != nil
	require.False(t, ok6)
	_ = res6.X // want "pointer \"res6\" has a nil check that may not cover this use"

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
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "nilalias")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				CategoryUnguardedPointer, // p after *pp = &S{}
				CategoryIncompleteGuard,  // res1
				CategoryIncompleteGuard,  // res2
				CategoryIncompleteGuard,  // boolAliasNilRevocationVariants res1
				CategoryIncompleteGuard,  // boolAliasNilRevocationVariants res2
				CategoryIncompleteGuard,  // boolAliasNilRevocationVariants res3
				CategoryIncompleteGuard,  // boolAliasNilRevocationVariants res4
				CategoryIncompleteGuard,  // boolAliasNilRevocationVariants alias5
				CategoryIncompleteGuard,  // boolAliasNilRevocationVariants res6
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestDisableNoLintPolicyTrustedDerefDoesNotUpgrade(t *testing.T) {
	src := `package plugup

type S struct{ X int }

func open() (*S, error) { return &S{}, nil }

func suppressedDerefDoesNotUpgradeInPluginMode() {
	res, err := open()
	if err != nil {
		return
	}
	_ = res.X //nolint:nilguard
	if res == nil {
		_ = res.X // want "pointer \"res\" has a nil check that may not cover this use"
	}
}
`
	dir := writeTestFiles(t, map[string]string{"plugup/plugup.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(Config{DisableNoLint: true}), "plugup")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 1 || diags[0].Category != CategoryIncompleteGuard {
		t.Fatalf("got diagnostics %+v, want 1 NG004", diags)
	}
}

func TestNestedClosurePrecisionEnclosingKillsChannelsAndBoolConsts(t *testing.T) {
	files := map[string]string{
		"flow1rev6/flow1rev6.go": `package flow1rev6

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

// --- Finding 1: nested FuncLit direct vs assigned/returned/sent precision ---

func nestedFuncLitDirectInvocationsStillKill(p1, p2, p3, p4, p5 *S) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil {
		return
	}
	f1 := func() { func() { p1 = nil }() }
	f1()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	f2 := func() { run(func() { p2 = nil }) }
	f2()
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	f3 := func() { go func() { p3 = nil }() }
	f3()
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	f4 := func() { defer func() { p4 = nil }() }
	f4()
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	f5 := func() {
		for range func(yield func() bool) {
			p5 = nil
			yield()
		} {
		}
	}
	f5()
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	var cleanup2 func()
	makeAndReturn := func() func() {
		cleanup2 = func() { q = nil }
		return cleanup2
	}
	fn := makeAndReturn()
	_ = q.X
	fn()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"

	var mk func() func()
	runFactoryInside := func() {
		mk = func() func() { return func() { r = nil } }
		f := mk()
		f()
	}
	runFactoryInside()
	_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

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
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"

	// Wrapper calling makeReset() and invoking returned closure kills immediately.
	makeResetR := func() func() { return func() { r = nil } }
	callWrap := func() {
		fn := makeResetR()
		fn()
	}
	callWrap()
	_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"

	// Passing factory as call argument flattens returnTaint (direct & in closure).
	makeResetU := func() func() { return func() { u = nil } }
	runFactory(makeResetU)
	_ = u.X // want "pointer \"u\" has a nil check that may not cover this use"

	// Passing factory to method receiver flattens when receiver method runs.
	makeResetV := func() func() { return func() { v = nil } }
	srv := &ResetServer{}
	srv.OnFactory(makeResetV)
	v = &S{}
	srv.Reset()
	_ = v.X // want "pointer \"v\" has a nil check that may not cover this use"

	// Direct call-of-call makeReset()() kills immediately; struct field factory stays precise.
	var fh FactoryHolder
	fh.Make = func() func() { return func() { w = nil } }
	wFn := fh.Make()
	_ = w.X
	wFn()
	_ = w.X // want "pointer \"w\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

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
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"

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
	_ = r.X // want "pointer \"r\" is used in this function but never nil-checked"
}

// --- Finding 2: enclosing kills into nested and doubly-nested FuncLits ---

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
			_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

			fn := makeResetQ()
			_ = q.X
			fn()
			_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"

			mutatePP(rp)
			_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"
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
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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

	// No non-nil inheritance: outer guard does NOT carry into nested FuncLit.
	if p == nil {
		return
	}
	func() {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}()
}

func enclosingKillsExactUnguardedPPAndValueSpecRangeSelect(p, q, r *S) {
	// Exact unguarded-pp form reports NG001 on pp AND NG004 on p.
	pp := &p
	func() {
		if p == nil {
			return
		}
		*pp = nil // want "pointer \"pp\" is used in this function but never nil-checked"
		_ = p.X   // want "pointer \"p\" has a nil check that may not cover this use"
	}()

	// ValueSpec + range + select in enclosing function propagate kills to nested closure.
	var cbs = []func(){func() { q = nil }}
	for _, cb := range cbs {
		func() {
			if q == nil {
				return
			}
			cb()
			_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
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
			_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"
		}()
	}
}

// --- Finding 3: channel send/select-receive edge cases & sends inside closures ---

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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	// Select comma-ok receive address-holder.
	ch2 := make(chan **S, 1)
	ch2 <- &q
	select {
	case qp, ok := <-ch2:
		if ok {
			mutatePP(qp)
		}
	}
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"

	// Select send propagates to channel for subsequent receive.
	ch3 := make(chan func(), 1)
	select {
	case ch3 <- func() { r = nil }:
	}
	r = &S{}
	(<-ch3)()
	_ = r.X // want "pointer \"r\" has a nil check that may not cover this use"

	// Send inside closure does NOT kill until received and invoked; same for &u.
	ch4 := make(chan func(), 1)
	sendFn := func() { ch4 <- func() { u = nil } }
	sendFn()
	_ = u.X
	(<-ch4)()
	_ = u.X // want "pointer \"u\" has a nil check that may not cover this use"

	var v *S
	v = &S{}
	ch5 := make(chan **S, 1)
	sendAddr := func() { ch5 <- &v }
	sendAddr()
	_ = v.X
	mutatePP(<-ch5)
	_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
}

// --- Finding 4: literal bool expressions vs shadowed/named/platform constants ---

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
	if runtime.GOOS == "nonexistent" && q.X > 0 { // want "pointer \"q\" is used in this function but never nil-checked"
		return
	}

	// Shadowed const named "true" is NOT universe true and must NOT prune.
	const true = false
	if true {
		_ = r.X // want "pointer \"r\" is used in this function but never nil-checked"
	}
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev6")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				CategoryIncompleteGuard,  // p1 IIFE
				CategoryIncompleteGuard,  // p2 call arg
				CategoryIncompleteGuard,  // p3 go
				CategoryIncompleteGuard,  // p4 defer
				CategoryIncompleteGuard,  // p5 range-over-func
				CategoryIncompleteGuard,  // runBoth p
				CategoryIncompleteGuard,  // makeAndReturn q
				CategoryIncompleteGuard,  // runFactoryInside r
				CategoryIncompleteGuard,  // makeFactory p
				CategoryIncompleteGuard,  // passThrough q
				CategoryIncompleteGuard,  // callWrap r
				CategoryIncompleteGuard,  // runFactory u
				CategoryIncompleteGuard,  // srv.OnFactory v
				CategoryIncompleteGuard,  // fh.Make w
				CategoryIncompleteGuard,  // callLocal p
				CategoryIncompleteGuard,  // doubly-nested c2 q
				CategoryUnguardedPointer, // installHolder r
				CategoryIncompleteGuard,  // doubly-nested reset p
				CategoryIncompleteGuard,  // doubly-nested makeResetQ q
				CategoryIncompleteGuard,  // doubly-nested mutatePP r
				CategoryIncompleteGuard,  // runLate p
				CategoryUnguardedPointer, // no non-nil inheritance p
				CategoryUnguardedPointer, // unguarded pp
				CategoryIncompleteGuard,  // *pp = nil p
				CategoryIncompleteGuard,  // range cb q
				CategoryIncompleteGuard,  // select fn r
				CategoryIncompleteGuard,  // select comma-ok p
				CategoryIncompleteGuard,  // select comma-ok addr q
				CategoryIncompleteGuard,  // select send r
				CategoryIncompleteGuard,  // sendFn u
				CategoryUnguardedPointer, // sendAddr v
				CategoryUnguardedPointer, // runtime.GOOS && q.X
				CategoryUnguardedPointer, // shadowed const true r
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestLoopPriorNilCheckIIFETypeSwitchDeferAndStructAliases(t *testing.T) {
	files := map[string]string{
		"flow1rev7/flow1rev7.go": `package flow1rev7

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

// --- Finding 1: All 5+ loop priorNilCheck variants ---

func loopVariants(p1 *S) {
	// 1) Reassign before nil check in infinite loop -> NG001.
	for {
		useInt(p1.X) // want "pointer \"p1\" is used in this function but never nil-checked"
		p1 = p1.Next
		if p1 == nil {
			return
		}
	}
}

func loopNoReassignStillNG004(p *S) {
	// 2) No reassignment -> NG004.
	for {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
		p = next()
	}
}

func loopCheckBeforeUseSameIterStillNG004(p *S) {
	// 4) Check before use in same iteration -> NG004.
	for {
		if p == nil {
			log.Print("nil")
		}
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
		_ = n.X // want "pointer \"n\" has a nil check that may not cover this use"
	}
}

func loopCountedAndContinueReassignNG001(a, b *S, flag bool) {
	for i := 0; i < 3; i++ {
		useInt(a.X) // want "pointer \"a\" is used in this function but never nil-checked"
		a = a.Next
		if a == nil {
			return
		}
	}
	for {
		useInt(b.X) // want "pointer \"b\" is used in this function but never nil-checked"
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

// --- Finding 2: Direct IIFE edge cases ---

func iifeEdgeCases(p1, p2, p3, p4, p5, p6, p7 *S) {
	// Defer inside IIFE runs before IIFE returns -> kills p1.
	if p1 == nil {
		return
	}
	func() {
		defer func() { p1 = nil }()
		p1 = &S{}
	}()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Shadowed param inside IIFE does NOT initialize outer p2.
	if p2 == nil {
		func(p2 *S) {
			p2 = &S{}
			_ = p2
		}(p2)
	}
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Param passing &p3 and closure into IIFE kills p3 and p4.
	if p3 == nil || p4 == nil {
		return
	}
	func(pp **S) {
		if pp != nil {
			*pp = nil
		}
	}(&p3)
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	reset4 := func() { p4 = nil }
	func(fn func()) {
		fn()
	}(reset4)
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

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
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	// go / defer IIFE must NOT adopt non-nil exit state.
	if p6 == nil {
		go func() { p6 = &S{} }()
	}
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"

	if p7 == nil {
		defer func() { p7 = &S{} }()
	}
	_ = p7.X // want "pointer \"p7\" has a nil check that may not cover this use"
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
		_ = c4.X // want "pointer \"c4\" has a nil check that may not cover this use"
	}

	// Parallel assignment with killing IIFE records kill and does not copy stale nonNil.
	live := &S{}
	_, alias := func() int { live = nil; return 0 }(), live
	_ = alias.X // want "pointer \"alias\" is used in this function but never nil-checked"
}

// --- Finding 3: Type-switch case nil variants ---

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
		_ = res2.X // want "pointer \"res2\" is used in this function but never nil-checked"
	}
}

// --- Finding 4: Uninvoked stored closure & call-specific mutation checks ---

func uninvokedAndDeferClosurePrecision(p, q, r *S) {
	// Uninvoked stored closure does NOT mask post-use nil check or break switch tag.
	unused := func() { p = nil }
	_ = unused
	log.Print(p.X) // want "pointer \"p\" has a nil check that may not cover this use"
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
	log.Print(r.X) // want "pointer \"r\" is used in this function but never nil-checked"
	reset()
	if r == nil {
		return
	}
}

// --- Finding 5: Type-switch in closures & pointer-to-struct holder aliases ---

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
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Method registration via pointer alias & field isolation on sibling log.
	var app AppService
	appPtr := &app
	appPtr.store.OnReset(func() { p2 = nil })
	p2 = &S{}
	app.log.Info("ok")
	_ = p2.X
	app.store.Reset()
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Type-switch binding inside a closure propagates taint.
	var x any = func() { p3 = nil }
	runTS := func() {
		switch fn := x.(type) {
		case func():
			fn()
		}
	}
	runTS()
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// Type-switch in outer function propagates into nested FuncLit.
	var x4 any = func() { p4 = nil }
	switch fn := x4.(type) {
	case func():
		nested := func() {
			if p4 == nil {
				return
			}
			fn()
			_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"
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
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"
}

func adversarialIIFEOrderShortCircuitDeferAndAliases(p1, p2, p3, p4, p5 *S, cond bool) {
	// 1. Left-to-right IIFE evaluation order: first sets non-nil, second sets nil -> must flag NG004.
	if p1 == nil {
		return
	}
	_ = func() int { p1 = &S{}; return 1 }() + func() int { p1 = nil; return 2 }()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// 2. Short-circuiting RHS IIFE does NOT prove non-nil unconditionally.
	_ = cond && func() bool { p2 = &S{}; return true }()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	// 3. Short-circuiting panicking IIFE does NOT make continuation unreachable.
	_ = cond && func() bool { panic("boom") }()
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

	// 4. Deferred closure var overwritten after defer inside IIFE still kills on exit.
	if p4 == nil {
		func() {
			p4 = &S{}
			reset := func() { p4 = nil }
			defer reset()
			reset = func() {}
		}()
	}
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	// 5. Non-nil closure write between deref and nil check in loop still separates them (NG001).
	initP5 := func() { p5 = &S{} }
	for {
		useInt(p5.X) // want "pointer \"p5\" is used in this function but never nil-checked"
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
		_ = local.X // want "pointer \"local\" has a nil check that may not cover this use"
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
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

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
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev7")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				CategoryUnguardedPointer, // loopVariants p1
				CategoryIncompleteGuard,  // loopNoReassignStillNG004 p
				CategoryIncompleteGuard,  // loopCheckBeforeLoopStillNG004 p
				CategoryIncompleteGuard,  // loopCheckBeforeUseSameIterStillNG004 p
				CategoryIncompleteGuard,  // loopCheckBeforeWriteSameIterStillNG004 n
				CategoryUnguardedPointer, // loopCountedAndContinueReassignNG001 a
				CategoryUnguardedPointer, // loopCountedAndContinueReassignNG001 b
				CategoryIncompleteGuard,  // iifeEdgeCases p1 defer
				CategoryIncompleteGuard,  // iifeEdgeCases p2 shadow
				CategoryIncompleteGuard,  // iifeEdgeCases p3 &p3 param
				CategoryIncompleteGuard,  // iifeEdgeCases p4 closure param
				CategoryIncompleteGuard,  // iifeEdgeCases p5 variadic param
				CategoryIncompleteGuard,  // iifeEdgeCases p6 go
				CategoryIncompleteGuard,  // iifeEdgeCases p7 defer
				CategoryIncompleteGuard,  // iifeSafeCases c4 deferred recover
				CategoryUnguardedPointer, // iifeSafeCases parallel assign alias
				CategoryUnguardedPointer, // typeSwitchErrLinkVariants res2
				CategoryIncompleteGuard,  // uninvokedAndDeferClosurePrecision p
				CategoryUnguardedPointer, // uninvokedAndDeferClosurePrecision r
				CategoryIncompleteGuard,  // structAliasAndTypeSwitchClosureVariants p1
				CategoryIncompleteGuard,  // structAliasAndTypeSwitchClosureVariants p2
				CategoryIncompleteGuard,  // structAliasAndTypeSwitchClosureVariants p3
				CategoryIncompleteGuard,  // structAliasAndTypeSwitchClosureVariants p4
				CategoryIncompleteGuard,  // structAliasAndTypeSwitchClosureVariants p5
				CategoryIncompleteGuard,  // adversarial p1 left-to-right IIFE eval order
				CategoryUnguardedPointer, // adversarial p2 short-circuit RHS IIFE
				CategoryUnguardedPointer, // adversarial p3 short-circuit panicking IIFE
				CategoryIncompleteGuard,  // adversarial p4 deferred closure var overwritten
				CategoryUnguardedPointer, // adversarial p5 non-nil closure write in loop
				CategoryIncompleteGuard,  // enclosingStructAliasWithoutOuterClosures local
				CategoryUnguardedPointer, // directIIFEDeferRecoverVariants p1
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestRev8RecoverLoopExitInterleaveAliasAndPerf(t *testing.T) {
	files := map[string]string{
		"flow1rev8/flow1rev8.go": `package flow1rev8

import (
	"log"
	"os"
	"runtime"
	"sync"
	"testing"
)

type S struct {
	X    int
	Next *S
}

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

type AppValue struct {
	srv ResetServer
}

type AppPtr struct {
	srv *ResetServer
}

func next() *S               { return nil }
func risky()                 {}
func riskyMsg() string       { return "err" }
func resetInt(_ **S) int     { return 0 }
func useTwo(_, _ int)        {}
func usePtrVal(_ **S, _ int) {}
func catchPanic()            { _ = recover() }

// 1. Recoverable vs unrecoverable terminators inside IIFEs.
func iifeTerminatorPrecision(t *testing.T, p1, p2, p3, p4 *S, bad bool) {
	var mu sync.Mutex
	// Unrecoverable terminators with explicit recover defer stay unreachable.
	if p1 == nil {
		func() {
			defer func() { _ = recover() }()
			os.Exit(1)
		}()
	}
	_ = p1.X

	if p2 == nil {
		func() {
			defer func() { _ = recover() }()
			log.Fatal("nil")
		}()
	}
	_ = p2.X

	if p3 == nil {
		func() {
			defer func() { _ = recover() }()
			runtime.Goexit()
		}()
	}
	_ = p3.X

	// Method defer (mu.Unlock) cannot recover explicit panic.
	var ok1 *S
	func() {
		defer mu.Unlock()
		if bad {
			panic("x")
		}
		ok1 = &S{}
	}()
	_ = ok1.X

	// log.Panic and (*log.Logger).Panic ARE recoverable when a recover defer is active.
	var r1, r2, r3 *S
	logger := log.Default()
	func() {
		defer func() { _ = recover() }()
		if bad {
			log.Panic("boom")
		}
		r1 = &S{}
	}()
	_ = r1.X // want "pointer \"r1\" is used in this function but never nil-checked"

	func() {
		defer catchPanic()
		if bad && logger != nil {
			logger.Panic("boom")
		}
		r2 = &S{}
	}()
	_ = r2.X // want "pointer \"r2\" is used in this function but never nil-checked"

	// Argument to t.Fatal that calls a panicking helper CAN panic before t.Fatal runs.
	func() {
		defer func() { _ = recover() }()
		if bad {
			t.Fatal(riskyMsg())
		}
		r3 = &S{}
	}()
	_ = r3.X // want "pointer \"r3\" is used in this function but never nil-checked"

	// Recover defer registered AFTER a risky call does not catch earlier panics.
	var ok2 *S
	func() {
		risky()
		defer func() { _ = recover() }()
		ok2 = &S{}
	}()
	_ = ok2.X

	// Short-circuit guarded deref and non-panicking builtins after recover defer stay clean.
	var ok3 *S
	func() {
		defer func() { _ = recover() }()
		_ = len("abc")
		if p4 != nil && p4.X > 0 {
			ok3 = &S{}
			return
		}
		ok3 = &S{}
	}()
	_ = ok3.X

	// Panicking call mutating a non-nil pointer before panicking invalidates non-nil.
	live := &S{}
	func() {
		defer func() { _ = recover() }()
		_ = resetInt(&live)
		live = &S{}
	}()
	_ = live.X // want "pointer \"live\" is used in this function but never nil-checked"

	// Panicking inner IIFE mutating a non-nil pointer before panicking invalidates non-nil.
	live2 := &S{}
	func() {
		defer func() { _ = recover() }()
		func() {
			live2 = nil
			panic("inner")
		}()
		live2 = &S{}
	}()
	_ = live2.X // want "pointer \"live2\" is used in this function but never nil-checked"
}

// 2. Loop-exit restores masked priorNilCheck (NG004) even for parameter roots & for/nested loops.
func loopExitPriorNilCheckVariants(p1, p2, p3 *S, items []*S, n int) {
	for _, it := range items {
		p1 = it
		if p1 == nil {
			log.Print("nil")
		}
	}
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	for i := 0; i < n; i++ {
		p2 = next()
		if p2 == nil {
			log.Print("nil")
		}
	}
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Nested loop: inner loop exit gets NG004, while outer back-edge still masks top-of-loop deref (NG001).
	for range items {
		_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"
		for _, it := range items {
			p3 = it
			if p3 == nil {
				log.Print("nil")
			}
		}
		_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"
	}
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"
}

// 3. Interleaved side effects across ValueSpec, binary ops, LHS/RHS, defer args, and no double-execution.
func interleavedSideEffectVariants(p1, p2, p3, p4, p5, p6, p7 *S, arr []int) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil || p7 == nil {
		return
	}
	var _, v1 = resetInt(&p1), p1.X // want "pointer \"p1\" has a nil check that may not cover this use"
	_ = v1

	_ = resetInt(&p2) + p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	if resetInt(&p3) == p3.X { // want "pointer \"p3\" has a nil check that may not cover this use"
		_ = 1
	}

	if len(arr) > 0 {
		arr[resetInt(&p4)] = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"
	}

	p5.X = resetInt(&p5) // want "pointer \"p5\" has a nil check that may not cover this use"

	defer useTwo(resetInt(&p6), p6.X) // want "pointer \"p6\" has a nil check that may not cover this use"

	// Direct &p7 in defer does not run until return, so p7.X is clean.
	defer usePtrVal(&p7, p7.X)

	// Swapping IIFE inside call arg must NOT double-execute (running once makes
	// swapB non-nil; running twice would swap it back to nil).
	swapA := &S{}
	var swapB *S
	useTwo(func() int {
		swapA, swapB = swapB, swapA
		return 0
	}(), p7.X)
	_ = swapB.X
}

// 4. Reference-container holder aliases (pointer, map, slice, chan, IIFE param, enclosing closure).
func refContainerAliasVariants(p1, p2, p3, p4, p5, p6, p7 *S, outerSrv *ResetServer) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil || p7 == nil {
		return
	}
	// Map alias.
	m := make(map[string]func())
	mAlias := m
	mAlias["k"] = func() { p1 = nil }
	p1 = &S{}
	m["k"]()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Slice alias.
	sl := make([]func(), 1)
	slAlias := sl
	slAlias[0] = func() { p2 = nil }
	p2 = &S{}
	sl[0]()
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Channel alias.
	ch := make(chan func(), 1)
	chAlias := ch
	chAlias <- func() { p3 = nil }
	p3 = &S{}
	(<-ch)()
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// Direct IIFE parameter alias.
	srv4 := &ResetServer{}
	func(a *ResetServer) {
		if a != nil {
			a.OnReset(func() { p4 = nil })
		}
	}(srv4)
	p4 = &S{}
	srv4.Reset()
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	// Pointer field alias.
	app := AppPtr{srv: &ResetServer{}}
	fAlias := app.srv
	if fAlias != nil {
		fAlias.OnReset(func() { p5 = nil })
	}
	p5 = &S{}
	app.srv.Reset()
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	// Reverse direction: register on srv, invoke via alias.
	srv7 := &ResetServer{}
	alias7 := srv7
	srv7.OnReset(func() { p7 = nil })
	p7 = &S{}
	alias7.Reset()
	_ = p7.X // want "pointer \"p7\" has a nil check that may not cover this use"

	// Plain struct value copy does NOT alias.
	var v1 AppValue
	v2 := v1
	v2.srv.OnReset(func() { p6 = nil })
	p6 = &S{}
	v1.srv.Reset()
	_ = p6.X

	// Enclosing ref-holder copy without outer closures propagates into nested FuncLit.
	outerAlias := outerSrv
	runNested := func(local *S) {
		if local == nil || outerAlias == nil || outerSrv == nil {
			return
		}
		outerAlias.OnReset(func() { local = nil })
		outerSrv.Reset()
		_ = local.X // want "pointer \"local\" has a nil check that may not cover this use"
	}
	_ = runNested
}

// 5. Large switch-in-loop function exercises precomputed blockWrittenVars fast path.
func largeSwitchInLoop(items []int, p1, p2, p3, p4 *S) {
	for _, x := range items {
		switch x {
		case 0:
			p1 = next()
			if p1 == nil {
				continue
			}
		case 1:
			p2 = next()
			continue
		case 2:
			p3 = next()
			continue
		case 3:
			p4 = next()
			continue
		case 4:
			continue
		case 5:
			continue
		case 6:
			continue
		case 7:
			continue
		case 8:
			continue
		case 9:
			continue
		}
		if p1 != nil {
			_ = p1.X
		}
	}
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev8")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				CategoryUnguardedPointer, // iifeTerminatorPrecision r1
				CategoryUnguardedPointer, // iifeTerminatorPrecision r2
				CategoryUnguardedPointer, // iifeTerminatorPrecision r3
				CategoryUnguardedPointer, // iifeTerminatorPrecision live
				CategoryUnguardedPointer, // iifeTerminatorPrecision live2
				CategoryIncompleteGuard,  // loopExitPriorNilCheckVariants p1
				CategoryIncompleteGuard,  // loopExitPriorNilCheckVariants p2
				CategoryUnguardedPointer, // loopExitPriorNilCheckVariants p3 top of outer loop
				CategoryIncompleteGuard,  // loopExitPriorNilCheckVariants p3 after inner loop
				CategoryIncompleteGuard,  // loopExitPriorNilCheckVariants p3 after outer loop
				CategoryIncompleteGuard,  // interleavedSideEffectVariants p1
				CategoryIncompleteGuard,  // interleavedSideEffectVariants p2
				CategoryIncompleteGuard,  // interleavedSideEffectVariants p3
				CategoryIncompleteGuard,  // interleavedSideEffectVariants p4
				CategoryIncompleteGuard,  // interleavedSideEffectVariants p5
				CategoryIncompleteGuard,  // interleavedSideEffectVariants p6
				CategoryIncompleteGuard,  // refContainerAliasVariants p1 map
				CategoryIncompleteGuard,  // refContainerAliasVariants p2 slice
				CategoryIncompleteGuard,  // refContainerAliasVariants p3 chan
				CategoryIncompleteGuard,  // refContainerAliasVariants p4 IIFE param
				CategoryIncompleteGuard,  // refContainerAliasVariants p5 pointer field
				CategoryIncompleteGuard,  // refContainerAliasVariants p7 reverse direction
				CategoryIncompleteGuard,  // refContainerAliasVariants local enclosing alias
				CategoryIncompleteGuard,  // largeSwitchInLoop p1
				CategoryUnguardedPointer, // largeSwitchInLoop p2
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestRev9SingleCommitAliasRebindAndTypedNil(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func True(_ TestingT, _ bool, _ ...any) {}
`,
		"flow1rev9/flow1rev9.go": `package flow1rev9

import (
	"testing"
	"unsafe"

	"github.com/stretchr/testify/require"
)

type S struct {
	A int
	B int
	C int
	X int
	Y int
}

func (s S) ValInt() int  { return s.X }
func (s *S) PtrInt() int { return 0 }

type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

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
	store *ResetServer
	log   *InfoLogger
}

func nextInt() int          { return 1 }
func open() (*S, error)     { return &S{}, nil }
func parse() (*S, *MyErr)   { return &S{}, nil }
func useTwo(_, _ int)       {}
func mutatePP(_ **S)        {}
func resetErr(_ *error) int { return 0 }
func resetInt(_ **S) int    { return 0 }

// 1. M1: Single-commit expression evaluation preserves setProvenNonNil and PolicyTrusted -> Proven.
func singleCommitDedupAndUpgrade(p1, p2, p3, p4, p5 *S) {
	// Multiple field assignments with RHS calls emit exactly 1 NG001.
	p1.A = nextInt() // want "pointer \"p1\" is used in this function but never nil-checked"
	p1.B = nextInt()
	p1.C = nextInt()

	// Deref after call arg deduplicates subsequent deref.
	useTwo(nextInt(), p2.X) // want "pointer \"p2\" is used in this function but never nil-checked"
	_ = p2.Y

	// F1-19: value-receiver method in call args proves non-nil across args and after call.
	useTwo(p3.ValInt(), p3.X) // want "pointer \"p3\" is used in this function but never nil-checked"
	_ = p3.Y

	// Direct pointer-receiver method still does not propagate to p4.X, while p4.X DOES
	// propagate to p4.Y (2 NG001s, not 3).
	useTwo(p4.PtrInt(), p4.X) // want "pointer \"p4\" is used in this function but never nil-checked" "pointer \"p4\" is used in this function but never nil-checked"
	_ = p4.Y

	// PolicyTrusted -> Proven upgrade preserved after call in same statement.
	res1, err1 := open()
	if err1 != nil {
		return
	}
	res1.A = nextInt()
	if res1 == nil {
		_ = 1
	}
	_ = res1.B

	res2, err2 := open()
	if err2 != nil {
		return
	}
	useTwo(nextInt(), res2.X)
	if res2 == nil {
		_ = 1
	}
	_ = res2.Y

	// Parallel bool assign with sibling err mutation still invalidates ok link.
	res3, err3 := open()
	ok3, _ := err3 == nil, resetErr(&err3)
	if ok3 {
		_ = res3.X // want "pointer \"res3\" is used in this function but never nil-checked"
	}

	// Guarded pointer still caught if call kills it before LHS store, then deduped after store.
	if p5 == nil {
		return
	}
	p5.A = resetInt(&p5) // want "pointer \"p5\" has a nil check that may not cover this use"
	p5.B = nextInt()
}

// 2. M2: No double-execution of IIFEs under && / ||, require.True, switch tag, or bare exprs.
func singleCommitIIFENoDoubleExec(t *testing.T, flag bool) {
	var cur1, prev1 *S
	ok1 := func() bool { prev1 = cur1; cur1 = &S{}; return true }() && flag
	_ = ok1
	_ = prev1.X // want "pointer \"prev1\" is used in this function but never nil-checked"
	_ = cur1.X

	var cur2, prev2 *S
	ok2 := func() bool { prev2 = cur2; cur2 = &S{}; return false }() || flag
	_ = ok2
	_ = prev2.X // want "pointer \"prev2\" is used in this function but never nil-checked"
	_ = cur2.X

	var cur3, prev3 *S
	_ = func() bool { prev3 = cur3; cur3 = &S{}; return true }() && flag
	_ = prev3.X // want "pointer \"prev3\" is used in this function but never nil-checked"
	_ = cur3.X

	var cur4, prev4 *S
	require.True(t, func() bool { prev4 = cur4; cur4 = &S{}; return true }())
	_ = prev4.X // want "pointer \"prev4\" is used in this function but never nil-checked"
	_ = cur4.X

	var cur5, prev5 *S
	switch func() bool { prev5 = cur5; cur5 = &S{}; return true }() {
	case true:
		_ = prev5.X // want "pointer \"prev5\" is used in this function but never nil-checked"
		_ = cur5.X
	}

	// PolicyTrusted killed by IIFE inside && must NOT be restored.
	res6, err6 := open()
	if err6 != nil {
		return
	}
	_ = func() bool { res6 = nil; return true }() && flag
	_ = res6.X // want "pointer \"res6\" is used in this function but never nil-checked"
}

// 3. L1: Materialize holder taint, addrHolders, sub-paths, and sibling aliases before strong rebind.
func holderAliasRebindVariants(p1, p2, p3, p4, p5, p6, p7, p8 *S, fresh *ResetServer, freshApp *AppService, srvs []*ResetServer) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil || p7 == nil || p8 == nil || fresh == nil || freshApp == nil {
		return
	}

	// FN case: taint registered before rebind survives on alias.
	srv1 := &ResetServer{}
	alias1 := srv1
	srv1.OnReset(func() { p1 = nil })
	srv1 = fresh
	p1 = &S{}
	alias1.Reset()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// FP case: taint registered AFTER rebind does NOT leak onto detached alias.
	srv2 := &ResetServer{}
	alias2 := srv2
	srv2 = fresh
	srv2.OnReset(func() { p2 = nil })
	p2 = &S{}
	alias2.Reset()
	_ = p2.X

	// Sub-path precision: appAlias.store gets store taint while appAlias.log stays clean.
	app3 := &AppService{store: &ResetServer{}, log: &InfoLogger{}}
	appAlias3 := app3
	app3.store.OnReset(func() { p3 = nil })
	app3 = freshApp
	p3 = &S{}
	appAlias3.log.Info("ok")
	_ = p3.X
	appAlias3.store.Reset()
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// Sibling aliases stay linked to each other when srv is rebound, and stay isolated from fresh srv.
	srv4 := &ResetServer{}
	a4 := srv4
	b4 := srv4
	srv4 = fresh
	srv4.OnReset(func() { p4 = nil })
	a4.OnReset(func() { p5 = nil })
	p4 = &S{}
	p5 = &S{}
	b4.Reset()
	_ = p4.X
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	// Parallel rebind: alias, srv = srv, fresh (old taint moves to alias; post-rebind taint stays on srv).
	srv6 := &ResetServer{}
	var alias6 *ResetServer
	srv6.OnReset(func() { p6 = nil })
	alias6, srv6 = srv6, fresh
	srv6.OnReset(func() { p7 = nil })
	p6 = &S{}
	p7 = &S{}
	alias6.Reset()
	_ = p7.X
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"

	// Addr-holder alias materialized before rebind.
	m := make(map[string]**S)
	mAlias := m
	m["k"] = &p8
	m = make(map[string]**S)
	mutatePP(mAlias["k"])
	_ = p8.X // want "pointer \"p8\" has a nil check that may not cover this use"

	// Range-loop rebind detaches & materializes alias.
	p9 := &S{}
	srv9 := &ResetServer{}
	alias9 := srv9
	srv9.OnReset(func() { p9 = nil })
	for _, srv9 = range srvs {
		_ = srv9
	}
	p9 = &S{}
	alias9.Reset()
	_ = p9.X // want "pointer \"p9\" is used in this function but never nil-checked"
}

// 4. L2: Typed-nil comparisons (*S)(nil), unsafe.Pointer(nil), switch case, and interface negative controls.
func typedNilComparisonVariants(p1, p2, p3, p4, p5, p6, p7 *S) {
	if p1 == (*S)(nil) {
		return
	}
	_ = p1.X

	if p2 != (*S)(nil) {
		_ = p2.X
	}

	if ((*S)(nil)) == p3 {
		_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"
	}

	if unsafe.Pointer(p4) == unsafe.Pointer(nil) {
		return
	}
	_ = p4.X

	switch p5 {
	case (*S)(nil):
		return
	default:
		_ = p5.X
	}

	// Post-use typed-nil check classifies earlier use as NG004.
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"
	if p6 == (*S)(nil) {
		return
	}

	// Negative control: p == any(nil) is ALWAYS false in Go (not a nil check on p).
	if p7 == any(nil) {
		return
	}
	_ = p7.X // want "pointer \"p7\" is used in this function but never nil-checked"

	// Interface error: error(nil) unlocks, (*MyErr)(nil) and error((*MyErr)(nil)) do NOT unlock.
	res1, err1 := open()
	if err1 == error(nil) {
		_ = res1.X
	}

	res2, err2 := open()
	if err2 == (*MyErr)(nil) {
		_ = res2.X // want "pointer \"res2\" is used in this function but never nil-checked"
	}

	res3, err3 := open()
	if err3 == error((*MyErr)(nil)) {
		_ = res3.X // want "pointer \"res3\" is used in this function but never nil-checked"
	}

	// Concrete pointer error *MyErr compared with (*MyErr)(nil) DOES unlock.
	res4, perr4 := parse()
	if perr4 == (*MyErr)(nil) {
		_ = res4.X
	}

	// Typed-nil check revokes PolicyTrusted on the nil branch.
	res5, err5 := open()
	if err5 != nil {
		return
	}
	if res5 == (*S)(nil) {
		_ = res5.X // want "pointer \"res5\" has a nil check that may not cover this use"
	}
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev9")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				CategoryUnguardedPointer, // singleCommitDedupAndUpgrade p1.A (1, not 3)
				CategoryUnguardedPointer, // singleCommitDedupAndUpgrade p2.X (1, not 2)
				CategoryUnguardedPointer, // singleCommitDedupAndUpgrade p3.ValInt (1, not 2)
				CategoryUnguardedPointer, // singleCommitDedupAndUpgrade p4.PtrInt
				CategoryUnguardedPointer, // singleCommitDedupAndUpgrade p4.X (2 total, not 3)
				CategoryUnguardedPointer, // singleCommitDedupAndUpgrade res3
				CategoryIncompleteGuard,  // singleCommitDedupAndUpgrade p5.A
				CategoryUnguardedPointer, // singleCommitIIFENoDoubleExec prev1
				CategoryUnguardedPointer, // singleCommitIIFENoDoubleExec prev2
				CategoryUnguardedPointer, // singleCommitIIFENoDoubleExec prev3
				CategoryUnguardedPointer, // singleCommitIIFENoDoubleExec prev4
				CategoryUnguardedPointer, // singleCommitIIFENoDoubleExec prev5
				CategoryUnguardedPointer, // singleCommitIIFENoDoubleExec res6
				CategoryIncompleteGuard,  // holderAliasRebindVariants p1
				CategoryIncompleteGuard,  // holderAliasRebindVariants p3
				CategoryIncompleteGuard,  // holderAliasRebindVariants p5
				CategoryIncompleteGuard,  // holderAliasRebindVariants p6
				CategoryIncompleteGuard,  // holderAliasRebindVariants p8
				CategoryUnguardedPointer, // holderAliasRebindVariants p9
				CategoryIncompleteGuard,  // typedNilComparisonVariants p3
				CategoryIncompleteGuard,  // typedNilComparisonVariants p6
				CategoryUnguardedPointer, // typedNilComparisonVariants p7 (any(nil))
				CategoryUnguardedPointer, // typedNilComparisonVariants res2 ((*MyErr)(nil))
				CategoryUnguardedPointer, // typedNilComparisonVariants res3 (error((*MyErr)(nil)))
				CategoryIncompleteGuard,  // typedNilComparisonVariants res5
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestResolveSelfWrittenTaintDeterminism(t *testing.T) {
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func expandTaintSiblingSetupCleanupDeterministic(p *S) {
	if p == nil {
		return
	}
	var cleanup func()
	setup := func() { cleanup = func() { p = nil } }
	run := func() { setup(); cleanup() }
	run()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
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
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}
`
	dir := writeTestFiles(t, map[string]string{"selfwrite/selfwrite.go": src})
	for iter := range 10 {
		results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "selfwrite")
		if len(results) != 1 {
			t.Fatalf("iter %d: got %d results, want 1", iter, len(results))
		}
		diags := results[0].Diagnostics
		if len(diags) != 6 {
			t.Fatalf("iter %d: got %d diagnostics (%+v), want 6", iter, len(diags), diags)
		}
		for i, d := range diags {
			if d.Category != CategoryIncompleteGuard {
				t.Errorf("iter %d diag[%d] %q category = %q, want %q", iter, i, d.Message, d.Category, CategoryIncompleteGuard)
			}
		}
	}
}

func TestRev10SurgicalReviewFixes(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func New(_ TestingT) *Assertions            { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any)     {}
func False(_ TestingT, _ bool, _ ...any)    {}
func NotNil(_ TestingT, _ any, _ ...any)    {}
func Nil(_ TestingT, _ any, _ ...any)       {}
func (*Assertions) True(_ bool, _ ...any)   {}
func (*Assertions) False(_ bool, _ ...any)  {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func New(_ TestingT) *Assertions                   { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any) bool       { return true }
func False(_ TestingT, _ bool, _ ...any) bool      { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool      { return true }
func Nil(_ TestingT, _ any, _ ...any) bool         { return true }
func Equal(_ TestingT, _, _ any, _ ...any) bool    { return true }
func (*Assertions) True(_ bool, _ ...any) bool     { return true }
func (*Assertions) False(_ bool, _ ...any) bool    { return true }
func (*Assertions) NotNil(_ any, _ ...any) bool    { return true }
func (*Assertions) Nil(_ any, _ ...any) bool       { return true }
`,
		"flow1rev10/flow1rev10.go": `package flow1rev10

import (
	"compress/gzip"
	"io"
	"log"
	"os"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X int }

type PanicHandler struct{}

func (h *PanicHandler) handlePanic() { _ = recover() }

type DB struct{ Host string }

type Cfg struct {
	DB  *DB
	Ptr *int
}

type EmbeddedPtr struct {
	*DB
}

type Srv struct {
	fn func()
}

func (s *Srv) OnReset(fn func()) {
	if s != nil {
		s.fn = fn
	}
}

func (s *Srv) Reset() {
	if s != nil && s.fn != nil {
		s.fn()
	}
}

type Other struct{}

func (o *Other) Ping() {}

type Holder struct {
	srv   *Srv
	other *Other
}

func (h *Holder) Reset() {
	if h != nil && h.srv != nil {
		h.srv.Reset()
	}
}

type SingleHolder struct {
	srv *Srv
}

func keep(_ **S)                 {}
func get() **S                   { return nil }
func runAll(_ *SingleHolder)     {}
func runSlice(_ []*Srv)          {}
func runMap(_ map[string]*Srv)   {}
func runArr(_ [1]*Srv)           {}
func resetInt(_ **S) int         { return 0 }
func passthrough(pp **S) **S     { return pp }
func useTwo(_, _ int)            {}
func usePtrInt(_ **S, _ int)     {}
func openFile() (*os.File, error) { return nil, nil }

// --- Finding 2: deferCallMayRecover allows user methods, keeps stdlib methods non-recovering ---

func deferUserMethodMayRecover(t *testing.T, s *PanicHandler, bad bool, gz *gzip.Writer, body io.ReadCloser) {
	// User method defer recovers conditional panic -> p may remain nil.
	var p1 *S
	func() {
		if s != nil {
			defer s.handlePanic()
		}
		if bad {
			panic("x")
		}
		p1 = &S{}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	// User method defer recovers unconditional panic -> continuation stays reachable.
	var p2 *S
	func() {
		if s != nil {
			defer s.handlePanic()
		}
		panic("x")
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	// Known non-recovering stdlib defers stay clean (os.File.Close, sync.Mutex.Unlock, gzip.Writer.Close, io.Closer.Close).
	var mu sync.Mutex
	var ok1 *S
	func() {
		f, err := openFile()
		if err != nil {
			t.Fatal(err)
		}
		defer f.Close()
		ok1 = &S{}
	}()
	_ = ok1.X

	var ok2 *S
	func() {
		defer mu.Unlock()
		if bad {
			log.Fatal("fatal")
		}
		ok2 = &S{}
	}()
	_ = ok2.X

	var ok3 *S
	func() {
		if gz != nil {
			defer gz.Close()
		}
		if body != nil {
			defer body.Close()
		}
		if bad {
			panic("unrecovered")
		}
		ok3 = &S{}
	}()
	_ = ok3.X
}

// --- Finding 3: explicit recover defer meets pre-node state for all runtime panic ops ---

type IfaceKey struct {
	K any
}

type SignedInt interface {
	~int | ~int64
}

type UnsignedInt interface {
	~uint | ~uint64
}

type FloatNum interface {
	~float32 | ~float64
}

type ConcreteCmp interface {
	~int | ~string
}

type AnyMap interface {
	~map[any]int
}

func explicitRecoverGenericDivAndShift[T SignedInt, U UnsignedInt, F FloatNum, C comparable, CC ConcreteCmp, M AnyMap](
	a, b T,
	u U,
	f1, f2 F,
	c1, c2 C,
	cc1, cc2 CC,
	gm M,
	gk any,
) {
	// Generic integer division / remainder.
	var p1 *S
	func() {
		defer func() { _ = recover() }()
		_ = a / b
		p1 = &S{}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	var p2 *S
	func() {
		defer func() { _ = recover() }()
		v := a
		v %= b
		p2 = &S{}
		_ = v
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	// Generic signed shift count.
	var p3 *S
	func() {
		defer func() { _ = recover() }()
		_ = a << b
		p3 = &S{}
	}()
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

	// Generic comparable equality (may be instantiated with interface type).
	var p4 *S
	func() {
		defer func() { _ = recover() }()
		_ = c1 == c2
		p4 = &S{}
	}()
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

	// Generic map delete with interface key type.
	var p5 *S
	func() {
		defer func() { _ = recover() }()
		delete(gm, gk)
		p5 = &S{}
	}()
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"

	// Clean controls: generic float div, constant divisor, unsigned shift, concrete comparable union.
	var ok *S
	func() {
		defer func() { _ = recover() }()
		_ = f1 / f2
		_ = a / 2
		_ = a << u
		_ = a << 4
		_ = cc1 == cc2
		ok = &S{}
	}()
	_ = ok.X
}

func explicitRecoverRuntimePanicsAndControls(
	xs []int,
	arr [3]int,
	arrPtr *[3]int,
	str string,
	i, a, b int,
	u uint,
	u64 uint64,
	f1, f2 float64,
	x, y any,
	ik1, ik2 IfaceKey,
	m map[string]int,
	ma map[any]int,
	mik map[IfaceKey]int,
	k string,
	ch chan int,
	cfg *Cfg,
	ep *EmbeddedPtr,
	r io.Reader,
) {
	// 1. Slice indexing.
	var p1 *S
	func() {
		defer func() { _ = recover() }()
		n := xs[i]
		p1 = &S{X: n}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	// 2. Single-value type assertion.
	var p2 *S
	func() {
		defer func() { _ = recover() }()
		n := x.(int)
		p2 = &S{X: n}
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	// 3. Integer division / remainder by non-constant divisor.
	var p3 *S
	func() {
		defer func() { _ = recover() }()
		n := a / b
		p3 = &S{X: n}
	}()
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

	var p3b *S
	func() {
		defer func() { _ = recover() }()
		n := a
		n /= b
		p3b = &S{X: n}
	}()
	_ = p3b.X // want "pointer \"p3b\" is used in this function but never nil-checked"

	// 4. Map write (assign and inc/dec).
	var p4 *S
	func() {
		defer func() { _ = recover() }()
		m[k] = 1
		p4 = &S{}
	}()
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

	var p4b *S
	func() {
		defer func() { _ = recover() }()
		m[k]++
		p4b = &S{}
	}()
	_ = p4b.X // want "pointer \"p4b\" is used in this function but never nil-checked"

	// 5. Channel send.
	var p5 *S
	func() {
		defer func() { _ = recover() }()
		ch <- 1
		p5 = &S{}
	}()
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"

	// 6. Compound pointer deref (cfg.DB.Host, *cfg.Ptr, embedded ptr).
	var p6 *S
	func() {
		defer func() { _ = recover() }()
		if cfg != nil {
			_ = cfg.DB.Host
		}
		p6 = &S{}
	}()
	_ = p6.X // want "pointer \"p6\" is used in this function but never nil-checked"

	var p6b *S
	func() {
		defer func() { _ = recover() }()
		if cfg != nil {
			_ = *cfg.Ptr
		}
		p6b = &S{}
	}()
	_ = p6b.X // want "pointer \"p6b\" is used in this function but never nil-checked"

	var p6c *S
	func() {
		defer func() { _ = recover() }()
		if ep != nil {
			_ = ep.Host
		}
		p6c = &S{}
	}()
	_ = p6c.X // want "pointer \"p6c\" is used in this function but never nil-checked"

	// 7. Slice expression, string/array/array-ptr index, close, non-const make, slice-to-array conv, interface method val.
	var p7 *S
	func() {
		defer func() { _ = recover() }()
		_ = xs[a:b]
		p7 = &S{}
	}()
	_ = p7.X // want "pointer \"p7\" is used in this function but never nil-checked"

	var p8 *S
	func() {
		defer func() { _ = recover() }()
		_ = str[i]
		p8 = &S{}
	}()
	_ = p8.X // want "pointer \"p8\" is used in this function but never nil-checked"

	var p9 *S
	func() {
		defer func() { _ = recover() }()
		_ = arr[i]
		p9 = &S{}
	}()
	_ = p9.X // want "pointer \"p9\" is used in this function but never nil-checked"

	var p10 *S
	func() {
		defer func() { _ = recover() }()
		_ = arrPtr[0]
		p10 = &S{}
	}()
	_ = p10.X // want "pointer \"p10\" is used in this function but never nil-checked"

	var p11 *S
	func() {
		defer func() { _ = recover() }()
		close(ch)
		p11 = &S{}
	}()
	_ = p11.X // want "pointer \"p11\" is used in this function but never nil-checked"

	var p12 *S
	func() {
		defer func() { _ = recover() }()
		_ = make([]int, i)
		p12 = &S{}
	}()
	_ = p12.X // want "pointer \"p12\" is used in this function but never nil-checked"

	var p13 *S
	func() {
		defer func() { _ = recover() }()
		_ = [2]int(xs)
		p13 = &S{}
	}()
	_ = p13.X // want "pointer \"p13\" is used in this function but never nil-checked"

	var p14 *S
	func() {
		defer func() { _ = recover() }()
		_ = r.Read
		p14 = &S{}
	}()
	_ = p14.X // want "pointer \"p14\" is used in this function but never nil-checked"

	var p15 *S
	func() {
		defer func() { _ = recover() }()
		select {
		case ch <- 1:
		}
		p15 = &S{}
	}()
	_ = p15.X // want "pointer \"p15\" is used in this function but never nil-checked"

	var p16 *S
	func() {
		defer func() { _ = recover() }()
		for _, m[k] = range xs {
		}
		p16 = &S{}
	}()
	_ = p16.X // want "pointer \"p16\" is used in this function but never nil-checked"

	// 8. Signed shift count (<<, >>, <<=, >>=).
	var p17 *S
	func() {
		defer func() { _ = recover() }()
		_ = a << b
		p17 = &S{}
	}()
	_ = p17.X // want "pointer \"p17\" is used in this function but never nil-checked"

	var p18 *S
	func() {
		defer func() { _ = recover() }()
		v := a
		v >>= b
		p18 = &S{}
		_ = v
	}()
	_ = p18.X // want "pointer \"p18\" is used in this function but never nil-checked"

	// 9. Interface equality / inequality, struct-with-interface equality, and switch tag/case comparison.
	var p19 *S
	func() {
		defer func() { _ = recover() }()
		_ = x == y
		p19 = &S{}
	}()
	_ = p19.X // want "pointer \"p19\" is used in this function but never nil-checked"

	var p20 *S
	func() {
		defer func() { _ = recover() }()
		_ = ik1 != ik2
		p20 = &S{}
	}()
	_ = p20.X // want "pointer \"p20\" is used in this function but never nil-checked"

	var p21 *S
	func() {
		defer func() { _ = recover() }()
		switch x {
		case y:
		}
		p21 = &S{}
	}()
	_ = p21.X // want "pointer \"p21\" is used in this function but never nil-checked"

	// 10. Map index read & delete with interface-containing key type (hash of unhashable type).
	var p22 *S
	func() {
		defer func() { _ = recover() }()
		_ = ma[x]
		p22 = &S{}
	}()
	_ = p22.X // want "pointer \"p22\" is used in this function but never nil-checked"

	var p23 *S
	func() {
		defer func() { _ = recover() }()
		_ = mik[ik1]
		p23 = &S{}
	}()
	_ = p23.X // want "pointer \"p23\" is used in this function but never nil-checked"

	var p24 *S
	func() {
		defer func() { _ = recover() }()
		_ = ma[[]int{1}]
		p24 = &S{}
	}()
	_ = p24.X // want "pointer \"p24\" is used in this function but never nil-checked"

	var p25 *S
	func() {
		defer func() { _ = recover() }()
		delete(ma, x)
		p25 = &S{}
	}()
	_ = p25.X // want "pointer \"p25\" is used in this function but never nil-checked"

	// Clean controls: comma-ok type assert, type switch, concrete-key map read/delete,
	// nil/concrete-expr interface-key map read, constant div/rem, float div, unsigned &
	// constant shifts, concrete & nil equality/switch, copy, constant non-neg make,
	// constant array index, pure assign.
	var ok1 *S
	func() {
		defer func() { _ = recover() }()
		v, ok := x.(int)
		_ = v
		_ = ok
		switch x.(type) {
		case int:
		}
		mv := m[k]
		_ = mv
		delete(m, k)
		_ = ma[nil]
		_ = ma["literal"]
		d1 := a / 2
		d2 := a % 2
		d3 := f1 / f2
		_ = d1 + d2
		_ = d3
		s1 := a << u
		s2 := a >> u64
		s3 := 1 << 4
		s4 := a
		s4 <<= u
		s4 >>= 2
		_ = s1 + s2 + s3 + s4
		_ = a == b
		_ = k != "other"
		_ = cfg == nil
		_ = x == nil
		_ = x != nil
		_ = x == any(nil)
		_ = x == 42
		switch x {
		case nil:
		case "ok":
		}
		dst := make([]int, 0, 4)
		_ = copy(dst, xs)
		_ = make(map[string]int)
		_ = make(chan int, 1)
		_ = arr[0]
		ok1 = &S{}
	}()
	_ = ok1.X
}

// --- Finding 4: monotone killIndirectWrite with explicit unknownAddrHolder ---

func monotoneKillIndirectWriteVariants(a, b, a2, b2, a3, b3 *S, paramPP **S, c bool) {
	// Repro: merge {&a} with get() -> {&a, unknown} -> *pp = nil kills b too.
	keep(&b)
	if a == nil || b == nil {
		return
	}
	pp := &a
	if c {
		pp = get()
	}
	if pp != nil {
		*pp = nil
	}
	_ = b.X // want "pointer \"b\" has a nil check that may not cover this use"

	// Parameter pp merged with {&a2} also triggers fallback and kills b2.
	keep(&b2)
	if a2 == nil || b2 == nil {
		return
	}
	if c {
		paramPP = &a2
	}
	if paramPP != nil {
		*paramPP = nil
	}
	_ = b2.X // want "pointer \"b2\" has a nil check that may not cover this use"

	// Negative control: pp only holds &a3, so *pp = nil does NOT kill b3.
	keep(&b3)
	if a3 == nil || b3 == nil {
		return
	}
	pp3 := &a3
	*pp3 = nil
	_ = b3.X
}

// --- Finding 5: descendant alias reads + composite-literal per-field & container aliases ---

func descendantAliasReadsAndCompositeLiterals(p1, p2, p3, p4, p5, p6, p7 *S, srv1, srv2, srv3, srv4, srv5, srv6, srv7 *Srv, other *Other) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil || p7 == nil ||
		srv1 == nil || srv2 == nil || srv3 == nil || srv4 == nil || srv5 == nil || srv6 == nil || srv7 == nil || other == nil {
		return
	}

	// 1. Field assign then root method call h.Reset().
	h1 := &Holder{}
	h1.srv = srv1
	srv1.OnReset(func() { p1 = nil })
	p1 = &S{}
	h1.Reset()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// 2. Keyed pointer-to-struct composite literal.
	h2 := &Holder{srv: srv2}
	srv2.OnReset(func() { p2 = nil })
	p2 = &S{}
	h2.Reset()
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// 3. Positional struct composite literal passed to runAll(&h).
	h3 := SingleHolder{srv3}
	srv3.OnReset(func() { p3 = nil })
	p3 = &S{}
	runAll(&h3)
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// 4. Slice composite literal passed to runSlice(hs).
	hs4 := []*Srv{srv4}
	srv4.OnReset(func() { p4 = nil })
	p4 = &S{}
	runSlice(hs4)
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	// 5. Map and array composite literals.
	hm5 := map[string]*Srv{"a": srv5}
	srv5.OnReset(func() { p5 = nil })
	p5 = &S{}
	runMap(hm5)
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	ha6 := [1]*Srv{srv6}
	srv6.OnReset(func() { p6 = nil })
	p6 = &S{}
	runArr(ha6)
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"

	// 6. Negative control: sibling field h.other.Ping() stays clean.
	h7 := &Holder{srv: srv7, other: other}
	srv7.OnReset(func() { p7 = nil })
	p7 = &S{}
	h7.other.Ping()
	_ = p7.X
}

// --- Finding 6: walkExprDirectAddrs stops at nested calls whose result cannot hold addresses ---

func nestedCallDirectAddrNoDuplicate(p, q *S) {
	if p == nil || q == nil {
		return
	}
	// resetInt returns int (cannot hold addr) -> reports ONCE (F1-19), NOT twice!
	useTwo(resetInt(&p), p.X) // want "pointer \"p\" has a nil check that may not cover this use"
	_ = p.X

	// Positive control: passthrough returns **S -> outer call still kills q!
	usePtrInt(passthrough(&q), q.X) // want "pointer \"q\" has a nil check that may not cover this use"
	_ = q.X                         // want "pointer \"q\" has a nil check that may not cover this use"
}

// --- Finding 7: bare statement-level assert.* excluded from qualifying nil checks (NG001) ---

func bareAssertExcludedFromNilChecks(t *testing.T, p1, p2, p3, p4, p5, p6, p7, p8, p9 *S) {
	// Bare package assert.True / assert.False / assert.Equal -> NG001.
	assert.True(t, p1 != nil)
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	assert.False(t, p2 == nil)
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	assert.Equal(t, true, p3 != nil)
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

	// Bare (*assert.Assertions) methods -> NG001.
	a := assert.New(t)
	a.True(p4 != nil)
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

	// Post-use bare assert.True / assert.False -> NG001 (not NG004).
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"
	assert.True(t, p5 != nil)

	// Bare assert.True with short-circuit: inner p6.X is safe, subsequent use is NG001.
	assert.True(t, p6 != nil && p6.X > 0)
	_ = p6.X // want "pointer \"p6\" is used in this function but never nil-checked"

	// Bare assert.True with unguarded deref before nil compare in same stmt -> NG001.
	assert.True(t, p7.X > 0 && p7 != nil) // want "pointer \"p7\" is used in this function but never nil-checked"

	// Conditional if assert.True(...) and require.True(...) STILL qualify as nil checks!
	_ = p8.X // want "pointer \"p8\" has a nil check that may not cover this use"
	if assert.True(t, p8 != nil) {
		_ = p8.X
	}

	_ = p9.X // want "pointer \"p9\" has a nil check that may not cover this use"
	require.True(t, p9 != nil)
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev10")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				CategoryUnguardedPointer, // deferUserMethodMayRecover p1
				CategoryUnguardedPointer, // deferUserMethodMayRecover p2
				CategoryUnguardedPointer, // explicitRecoverGenericDivAndShift p1
				CategoryUnguardedPointer, // explicitRecoverGenericDivAndShift p2
				CategoryUnguardedPointer, // explicitRecoverGenericDivAndShift p3
				CategoryUnguardedPointer, // explicitRecoverGenericDivAndShift p4
				CategoryUnguardedPointer, // explicitRecoverGenericDivAndShift p5 delete(gm, gk)
				CategoryUnguardedPointer, // explicitRecover p1 slice index
				CategoryUnguardedPointer, // explicitRecover p2 type assert
				CategoryUnguardedPointer, // explicitRecover p3 int div
				CategoryUnguardedPointer, // explicitRecover p3b int div assign
				CategoryUnguardedPointer, // explicitRecover p4 map write
				CategoryUnguardedPointer, // explicitRecover p4b map inc
				CategoryUnguardedPointer, // explicitRecover p5 chan send
				CategoryUnguardedPointer, // explicitRecover p6 cfg.DB.Host
				CategoryUnguardedPointer, // explicitRecover p6b *cfg.Ptr
				CategoryUnguardedPointer, // explicitRecover p6c embedded ptr
				CategoryUnguardedPointer, // explicitRecover p7 slice expr
				CategoryUnguardedPointer, // explicitRecover p8 string index
				CategoryUnguardedPointer, // explicitRecover p9 array index
				CategoryUnguardedPointer, // explicitRecover p10 array ptr index
				CategoryUnguardedPointer, // explicitRecover p11 close
				CategoryUnguardedPointer, // explicitRecover p12 make
				CategoryUnguardedPointer, // explicitRecover p13 slice-to-array conv
				CategoryUnguardedPointer, // explicitRecover p14 iface method val
				CategoryUnguardedPointer, // explicitRecover p15 select send
				CategoryUnguardedPointer, // explicitRecover p16 range map write
				CategoryUnguardedPointer, // explicitRecover p17 signed shift <<
				CategoryUnguardedPointer, // explicitRecover p18 signed shift >>=
				CategoryUnguardedPointer, // explicitRecover p19 iface ==
				CategoryUnguardedPointer, // explicitRecover p20 struct-with-iface !=
				CategoryUnguardedPointer, // explicitRecover p21 switch iface tag/case
				CategoryUnguardedPointer, // explicitRecover p22 map[any] read
				CategoryUnguardedPointer, // explicitRecover p23 map[IfaceKey] read
				CategoryUnguardedPointer, // explicitRecover p24 map[any] unhashable slice literal key
				CategoryUnguardedPointer, // explicitRecover p25 delete(map[any], x)
				CategoryIncompleteGuard,  // monotoneKillIndirectWriteVariants b
				CategoryIncompleteGuard,  // monotoneKillIndirectWriteVariants b2
				CategoryIncompleteGuard,  // descendantAliasReadsAndCompositeLiterals p1
				CategoryIncompleteGuard,  // descendantAliasReadsAndCompositeLiterals p2
				CategoryIncompleteGuard,  // descendantAliasReadsAndCompositeLiterals p3
				CategoryIncompleteGuard,  // descendantAliasReadsAndCompositeLiterals p4
				CategoryIncompleteGuard,  // descendantAliasReadsAndCompositeLiterals p5
				CategoryIncompleteGuard,  // descendantAliasReadsAndCompositeLiterals p6
				CategoryIncompleteGuard,  // nestedCallDirectAddrNoDuplicate p (once!)
				CategoryIncompleteGuard,  // nestedCallDirectAddrNoDuplicate q #1
				CategoryIncompleteGuard,  // nestedCallDirectAddrNoDuplicate q #2
				CategoryUnguardedPointer, // bareAssert p1
				CategoryUnguardedPointer, // bareAssert p2
				CategoryUnguardedPointer, // bareAssert p3
				CategoryUnguardedPointer, // bareAssert p4
				CategoryUnguardedPointer, // bareAssert p5
				CategoryUnguardedPointer, // bareAssert p6
				CategoryUnguardedPointer, // bareAssert p7
				CategoryIncompleteGuard,  // conditional assert.True p8
				CategoryIncompleteGuard,  // require.True p9
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestRev11SurgicalReviewFixes(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func New(_ TestingT) *Assertions                     { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any)              {}
func False(_ TestingT, _ bool, _ ...any)             {}
func NotNil(_ TestingT, _ any, _ ...any)             {}
func NotNilf(_ TestingT, _ any, _ string, _ ...any)  {}
func Nil(_ TestingT, _ any, _ ...any)                {}
func NoError(_ TestingT, _ error, _ ...any)          {}
func (*Assertions) NotNil(_ any, _ ...any)           {}
func (*Assertions) Nil(_ any, _ ...any)              {}
func (*Assertions) NoError(_ error, _ ...any)        {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func New(_ TestingT) *Assertions                         { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any) bool             { return true }
func False(_ TestingT, _ bool, _ ...any) bool            { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool            { return true }
func Nil(_ TestingT, _ any, _ ...any) bool               { return true }
func NoError(_ TestingT, _ error, _ ...any) bool         { return true }
func (*Assertions) NotNil(_ any, _ ...any) bool          { return true }
func (*Assertions) Nil(_ any, _ ...any) bool             { return true }
func (*Assertions) NoError(_ error, _ ...any) bool       { return true }
`,
		"flow1rev11/flow1rev11.go": `package flow1rev11

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct {
	X   int
	Y   int
	Arr [2]int
	Sl  []int
	Ch  chan int
	Fn  func(int)
}

type Pair struct {
	A int
	B int
}

type Box struct {
	pp **S
}

func (b *Box) SetPP(pp **S) {
	if b != nil {
		b.pp = pp
	}
}

func (b *Box) Clear() {
	if b != nil && b.pp != nil {
		*b.pp = nil
	}
}

func (b *Box) Rebind() {}

type Logger struct{}

func (l *Logger) Info(_ string) {}

type App struct {
	box *Box
	log *Logger
}

type Dual struct {
	pp **S
	fn func()
}

func (d *Dual) SetPP(pp **S) {
	if d != nil {
		d.pp = pp
	}
}

type FnBox struct {
	fn func()
}

type ChWrap struct {
	ch chan **S
}

func keep(_ **S)                 {}
func usePP(_ **S)                {}
func rebind(_ ***S, _ **S)       {}
func fill(_ chan **S)            {}
func fillWrap(_ ChWrap)          {}
func fillSlice(_ []**S)          {}
func fillMap(_ map[string]**S)   {}
func resetInt(_ **S) int         { return 0 }
func resetErr(_ *error) int      { return 0 }
func checkBool() bool            { return true }
func idInt(v int) int            { return v }
func useTwo(_, _ int)            {}
func runFn(fn func())            { fn() }
func open() (*S, error)          { return &S{}, nil }

func sequencedCondAssignVariants(p1, p2, p3, p4, p5 *S, boolCh <-chan bool) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil {
		return
	}
	ok1, _ := !(p1 == nil || !checkBool()), resetInt(&p1)
	if ok1 {
		_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"
	}
	ok2, _ := (p2 != nil && checkBool()) == true, resetInt(&p2)
	if ok2 {
		_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"
	}
	ok3, _ := true == (p3 != nil && checkBool()), resetInt(&p3)
	if ok3 {
		_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"
	}
	ok4, _ := (p4.X+idInt(1) == 0), resetInt(&p4) // want "pointer \"p4\" has a nil check that may not cover this use"
	_ = ok4
	ok5, _ := <-boolCh, resetInt(&p5)
	_ = ok5
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"
}

// --- Finding 1: Go operand eval order (unsequenced derefs vs sibling calls) ---

func unsequencedOperandOrderVariants(p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11 *S) (int, int) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil ||
		p7 == nil || p8 == nil || p9 == nil || p10 == nil || p11 == nil {
		return 0, 0
	}

	// Call arg before sibling call: both p1.X and post-call p1.Y must report NG004.
	useTwo(p1.X, resetInt(&p1)) // want "pointer \"p1\" has a nil check that may not cover this use"
	_ = p1.Y                    // want "pointer \"p1\" has a nil check that may not cover this use"

	// Multi-RHS assign: p2.X before sibling resetInt(&p2).
	v2, _ := p2.X, resetInt(&p2) // want "pointer \"p2\" has a nil check that may not cover this use"
	_ = v2
	_ = p2.Y // want "pointer \"p2\" has a nil check that may not cover this use"

	// Non-short-circuit binary +, ==, compound +=.
	_ = p3.X + resetInt(&p3) // want "pointer \"p3\" has a nil check that may not cover this use"
	if p4.X == resetInt(&p4) { // want "pointer \"p4\" has a nil check that may not cover this use"
		_ = 1
	}
	p5.X += resetInt(&p5) // want "pointer \"p5\" has a nil check that may not cover this use"

	// Index, slice, composite literal, send, field-closure callee, and nested binary-with-call.
	_ = p6.Arr[resetInt(&p6)] // want "pointer \"p6\" has a nil check that may not cover this use"
	_ = p7.Sl[0:resetInt(&p7)] // want "pointer \"p7\" has a nil check that may not cover this use"
	_ = Pair{p8.X, resetInt(&p8)} // want "pointer \"p8\" has a nil check that may not cover this use"
	p9.Ch <- resetInt(&p9) // want "pointer \"p9\" has a nil check that may not cover this use"
	p10.Fn(resetInt(&p10)) // want "pointer \"p10\" has a nil check that may not cover this use"
	useTwo(p11.X+idInt(1), resetInt(&p11)) // want "pointer \"p11\" has a nil check that may not cover this use"

	// Unguarded deref before sibling initializing IIFE must still report NG001, then stay non-nil after.
	var lateInit *S
	useTwo(lateInit.X, func() int { lateInit = &S{}; return 0 }()) // want "pointer \"lateInit\" is used in this function but never nil-checked"
	_ = lateInit.Y

	// Return results are also unsequenced.
	retPtr := &S{}
	if retPtr == nil {
		return 0, 0
	}
	return retPtr.X, resetInt(&retPtr) // want "pointer \"retPtr\" has a nil check that may not cover this use"
}

func sequencedOperandOrderSafeControls(p *S) {
	if p == nil {
		return
	}
	_ = p.X > 0 && resetInt(&p) > 0

	p = &S{}
	_ = p.X == 0 || resetInt(&p) > 0

	p = &S{}
	useTwo(idInt(p.X), resetInt(&p))

	p = &S{Ch: make(chan int, 1)}
	useTwo(<-p.Ch, resetInt(&p))
}

// --- Finding 2: Complete unknownAddrVar sentinel ---

func unknownAddrWideningAndContainerReads(a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8 *S, ext []**S, c bool) {
	// Exact repro 1: rebind(&pp, &b) widens pp with unknownAddrVar.
	pp1 := &a1
	rebind(&pp1, &b1)
	if a1 == nil || b1 == nil || pp1 == nil {
		return
	}
	*pp1 = nil
	_ = b1.X // want "pointer \"b1\" has a nil check that may not cover this use"

	// Exact repro 2: fill(ch) + <-ch merges {&a2} with {unknownAddrVar}.
	keep(&b2)
	if a2 == nil || b2 == nil {
		return
	}
	ch2 := make(chan **S, 1)
	fill(ch2)
	pp2 := &a2
	if c {
		pp2 = <-ch2
	}
	if pp2 != nil {
		*pp2 = nil
	}
	_ = b2.X // want "pointer \"b2\" has a nil check that may not cover this use"

	// Slice / map widened by call + empty local container read via copy.
	keep(&b3)
	if a3 == nil || b3 == nil {
		return
	}
	xs3 := make([]**S, 1)
	fillSlice(xs3)
	pp3 := &a3
	if c {
		pp3 = xs3[0]
	}
	if pp3 != nil {
		*pp3 = nil
	}
	_ = b3.X // want "pointer \"b3\" has a nil check that may not cover this use"

	keep(&b4)
	if a4 == nil || b4 == nil {
		return
	}
	m4 := make(map[string]**S)
	fillMap(m4)
	pp4 := &a4
	if c {
		pp4 = m4["k"]
	}
	if pp4 != nil {
		*pp4 = nil
	}
	_ = b4.X // want "pointer \"b4\" has a nil check that may not cover this use"

	// Copy into empty local slice (no real call) -> container read falls back to unknownAddrVar.
	keep(&b5)
	if a5 == nil || b5 == nil {
		return
	}
	xs5 := make([]**S, 1)
	copy(xs5, ext)
	pp5 := &a5
	if c {
		pp5 = xs5[0]
	}
	if pp5 != nil {
		*pp5 = nil
	}
	_ = b5.X // want "pointer \"b5\" has a nil check that may not cover this use"

	// Negative control 1: exact local pp := &a6; *pp = nil does NOT kill b6.
	keep(&b6)
	if a6 == nil || b6 == nil {
		return
	}
	pp6 := &a6
	*pp6 = nil
	_ = b6.X

	// Negative control 2: passing pp7 (**S) by value to usePP(pp7) cannot rebind pp7.
	keep(&b7)
	if a7 == nil || b7 == nil {
		return
	}
	pp7 := &a7
	usePP(pp7)
	if a7 == nil {
		return
	}
	*pp7 = nil
	_ = b7.X

	// Negative control 3: locally populated channel ch <- &a8 stays exact (no unknownAddrVar).
	keep(&b8)
	if a8 == nil || b8 == nil {
		return
	}
	ch8 := make(chan **S, 1)
	ch8 <- &a8
	pp8 := &a8
	if c {
		pp8 = <-ch8
	}
	if pp8 != nil {
		*pp8 = nil
	}
	_ = b8.X
}

func unknownAddrExtraContainers[SL ~[]**S](a1, b1, a2, b2, a3, b3 *S, arrPtr *[1]**S, genSL SL, c bool) {
	// Struct value containing chan **S passed by value still widens the chan.
	keep(&b1)
	if a1 == nil || b1 == nil {
		return
	}
	w := ChWrap{ch: make(chan **S, 1)}
	fillWrap(w)
	pp1 := &a1
	if c {
		pp1 = <-w.ch
	}
	if pp1 != nil {
		*pp1 = nil
	}
	_ = b1.X // want "pointer \"b1\" has a nil check that may not cover this use"

	// Value struct with pointer-receiver method widens box.
	keep(&b2)
	if a2 == nil || b2 == nil {
		return
	}
	var box Box
	box.pp = &a2
	box.Rebind()
	if box.pp != nil {
		*box.pp = nil
	}
	_ = b2.X // want "pointer \"b2\" has a nil check that may not cover this use"

	// Array-pointer and generic slice container reads fall back to unknownAddrVar.
	keep(&b3)
	if a3 == nil || b3 == nil || arrPtr == nil {
		return
	}
	pp3 := &a3
	if c {
		pp3 = arrPtr[0]
	} else {
		pp3 = genSL[0]
	}
	if pp3 != nil {
		*pp3 = nil
	}
	_ = b3.X // want "pointer \"b3\" has a nil check that may not cover this use"
}

// --- Finding 3: Bound method values carry receiver addrHolders ---

func boundMethodValueAddrHolders(p1, p2, p3, p4, p5, p6, p7, p8, p9, p10 *S, fresh *Box) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil ||
		p6 == nil || p7 == nil || p8 == nil || p9 == nil || p10 == nil || fresh == nil {
		return
	}

	// Exact repro: b.SetPP(&p1); clear := b.Clear; p1 = &S{}; clear(); _ = p1.X.
	b1 := &Box{}
	b1.SetPP(&p1)
	clear1 := b1.Clear
	p1 = &S{}
	clear1()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Late SetPP after binding method value on pointer receiver.
	b2 := &Box{}
	clear2 := b2.Clear
	b2.SetPP(&p2)
	p2 = &S{}
	clear2()
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Rebind b3 = fresh after SetPP: bound method value keeps old receiver's addrHolders.
	b3 := &Box{}
	b3.SetPP(&p3)
	clear3 := b3.Clear
	b3 = fresh
	p3 = &S{}
	clear3()
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// Passing bound method value directly to helper, slice, struct, and closure.
	b4 := &Box{}
	b4.SetPP(&p4)
	p4 = &S{}
	runFn(b4.Clear)
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	b5 := &Box{}
	fb5 := &FnBox{fn: b5.Clear}
	b5.SetPP(&p5)
	p5 = &S{}
	fb5.fn()
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	b6 := &Box{}
	fn6 := func() {
		clear6 := b6.Clear
		clear6()
	}
	b6.SetPP(&p6)
	p6 = &S{}
	fn6()
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"

	// Value struct with pointer-receiver method value.
	var b7 Box
	clear7 := b7.Clear
	b7.SetPP(&p7)
	p7 = &S{}
	clear7()
	_ = p7.X // want "pointer \"p7\" has a nil check that may not cover this use"

	// Negative control 1: rebind b8 = fresh BEFORE SetPP -> old clear8 stays clean.
	b8 := &Box{}
	clear8 := b8.Clear
	b8 = fresh
	b8.SetPP(&p8)
	p8 = &S{}
	clear8()
	_ = p8.X

	// Negative control 2: unrelated sibling field method app.log.Info stays clean.
	app := &App{box: &Box{}, log: &Logger{}}
	app.box.SetPP(&p9)
	info := app.log.Info
	p9 = &S{}
	info("ok")
	_ = p9.X

	// Negative control 3: struct field func() d.fn = func(){} is not a bound method on d.
	d := &Dual{}
	d.SetPP(&p10)
	d.fn = func() {}
	p10 = &S{}
	d.fn()
	_ = p10.X
}

// --- Finding 4: testify NotNil / Nil / NoError post-target message args ---

func testifyPostTargetArgsKill(t *testing.T, p1, p2, p3, p4, p5 *S) {
	require.NotNil(t, p1, resetInt(&p1))
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	if assert.NotNil(t, p2, resetInt(&p2)) {
		_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"
	}

	res1, err1 := open()
	require.Nil(t, err1, resetInt(&res1))
	_ = res1.X // want "pointer \"res1\" is used in this function but never nil-checked"

	res2, err2 := open()
	require.NoError(t, err2, resetInt(&res2))
	_ = res2.X // want "pointer \"res2\" is used in this function but never nil-checked"

	res3, err3 := open()
	require.NoError(t, err3, resetErr(&err3))
	_ = res3.X // want "pointer \"res3\" is used in this function but never nil-checked"

	res4, err4 := open()
	require.True(t, err4 == nil, resetErr(&err4))
	_ = res4.X // want "pointer \"res4\" is used in this function but never nil-checked"

	// Format arg dereferencing unguarded p3 before require.NotNil runs.
	require.NotNil(t, p3, p3.X) // want "pointer \"p3\" has a nil check that may not cover this use"
	_ = p3.X

	// Negated assert.Nil with post-arg kill.
	if !assert.Nil(t, p4, resetInt(&p4)) {
		_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"
	}

	// Assigned assert.NotNil with post-arg kill must not carry stale okLink.
	ok := assert.NotNil(t, p5, resetInt(&p5))
	if ok {
		_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"
	}

	// Clean control: already-proven pointer in require.NotNil message arg stays clean.
	proven := &S{X: 1}
	require.NotNil(t, proven, proven.X)
	_ = proven.X
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev11")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				// Finding 1 (sequencedCondAssignVariants)
				CategoryIncompleteGuard, // p1
				CategoryIncompleteGuard, // p2
				CategoryIncompleteGuard, // p3
				CategoryIncompleteGuard, // p4
				CategoryIncompleteGuard, // p5
				// Finding 1 (unsequencedOperandOrderVariants)
				CategoryIncompleteGuard,  // p1.X in useTwo(p1.X, resetInt(&p1))
				CategoryIncompleteGuard,  // p1.Y after useTwo
				CategoryIncompleteGuard,  // p2.X in v2, _ := p2.X, resetInt(&p2)
				CategoryIncompleteGuard,  // p2.Y after assign
				CategoryIncompleteGuard,  // p3.X + resetInt(&p3)
				CategoryIncompleteGuard,  // p4.X == resetInt(&p4)
				CategoryIncompleteGuard,  // p5.X += resetInt(&p5)
				CategoryIncompleteGuard,  // p6.Arr[resetInt(&p6)]
				CategoryIncompleteGuard,  // p7.Sl[0:resetInt(&p7)]
				CategoryIncompleteGuard,  // Pair{p8.X, resetInt(&p8)}
				CategoryIncompleteGuard,  // p9.Ch <- resetInt(&p9)
				CategoryIncompleteGuard,  // p10.Fn(resetInt(&p10))
				CategoryIncompleteGuard,  // p11.X+idInt(1) vs resetInt(&p11)
				CategoryUnguardedPointer, // lateInit.X before sibling init IIFE
				CategoryIncompleteGuard,  // return retPtr.X, resetInt(&retPtr)
				// Finding 2
				CategoryIncompleteGuard, // rebind(&pp1, &b1) -> b1.X
				CategoryIncompleteGuard, // fill(ch2); <-ch2 -> b2.X
				CategoryIncompleteGuard, // fillSlice(xs3); xs3[0] -> b3.X
				CategoryIncompleteGuard, // fillMap(m4); m4["k"] -> b4.X
				CategoryIncompleteGuard, // copy(xs5, ext); xs5[0] -> b5.X
				CategoryIncompleteGuard, // fillWrap(w); <-w.ch -> b1.X
				CategoryIncompleteGuard, // box.Rebind() -> b2.X
				CategoryIncompleteGuard, // arrPtr[0] / genSL[0] -> b3.X
				// Finding 3
				CategoryIncompleteGuard, // clear1() -> p1.X
				CategoryIncompleteGuard, // clear2() late SetPP -> p2.X
				CategoryIncompleteGuard, // clear3() after rebind -> p3.X
				CategoryIncompleteGuard, // runFn(b4.Clear) -> p4.X
				CategoryIncompleteGuard, // fb5.fn() -> p5.X
				CategoryIncompleteGuard, // fn6() closure -> p6.X
				CategoryIncompleteGuard, // clear7() value struct ptr recv -> p7.X
				// Finding 4
				CategoryIncompleteGuard,  // require.NotNil(t, p1, resetInt(&p1))
				CategoryIncompleteGuard,  // if assert.NotNil(t, p2, resetInt(&p2))
				CategoryUnguardedPointer, // require.Nil(t, err1, resetInt(&res1))
				CategoryUnguardedPointer, // require.NoError(t, err2, resetInt(&res2))
				CategoryUnguardedPointer, // require.NoError(t, err3, resetErr(&err3))
				CategoryUnguardedPointer, // require.True(t, err4 == nil, resetErr(&err4))
				CategoryIncompleteGuard,  // require.NotNil(t, p3, p3.X)
				CategoryIncompleteGuard,  // if !assert.Nil(t, p4, resetInt(&p4))
				CategoryIncompleteGuard,  // ok := assert.NotNil(t, p5, resetInt(&p5))
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestRev12SurgicalReviewFixes(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func New(_ TestingT) *Assertions                     { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any)              {}
func False(_ TestingT, _ bool, _ ...any)             {}
func NotNil(_ TestingT, _ any, _ ...any)             {}
func NotNilf(_ TestingT, _ any, _ string, _ ...any)  {}
func Nil(_ TestingT, _ any, _ ...any)                {}
func NoError(_ TestingT, _ error, _ ...any)          {}
func (*Assertions) NotNil(_ any, _ ...any)           {}
func (*Assertions) Nil(_ any, _ ...any)              {}
func (*Assertions) NoError(_ error, _ ...any)        {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func New(_ TestingT) *Assertions                         { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any) bool             { return true }
func False(_ TestingT, _ bool, _ ...any) bool            { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool            { return true }
func Nil(_ TestingT, _ any, _ ...any) bool               { return true }
func NoError(_ TestingT, _ error, _ ...any) bool         { return true }
func (*Assertions) NotNil(_ any, _ ...any) bool          { return true }
func (*Assertions) Nil(_ any, _ ...any) bool             { return true }
func (*Assertions) NoError(_ error, _ ...any) bool       { return true }
`,
		"flow1rev12/flow1rev12.go": `package flow1rev12

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X, Y int }

type Srv struct {
	fn func()
}

func (s *Srv) OnReset(fn func()) {
	if s != nil {
		s.fn = fn
	}
}

func (s *Srv) Reset() {
	if s != nil && s.fn != nil {
		s.fn()
	}
}

type Other struct{}

func (o *Other) Ping() {}

type Holder struct {
	srv   *Srv
	other *Other
}

func (h *Holder) Reset() {
	if h != nil && h.srv != nil {
		h.srv.Reset()
	}
}

type Box struct {
	pp **S
}

func (b *Box) SetPP(pp **S) {
	if b != nil {
		b.pp = pp
	}
}

func (b *Box) Clear() {
	if b != nil && b.pp != nil {
		*b.pp = nil
	}
}

type Node struct {
	next *Node
	fn   func()
}

func (n *Node) OnReset(fn func()) {
	if n != nil {
		n.fn = fn
	}
}

func (n *Node) Reset() {
	if n != nil && n.fn != nil {
		n.fn()
	}
}

type IfaceKey struct {
	K any
}

type ArrPtrConstraint interface {
	~*[3]int
}

func open() (*S, error)  { return &S{}, nil }
func resetInt(_ **S) int { return 0 }
func mutateAny(_ any)    {}
func runAny(v any) {
	if fn, ok := v.(func()); ok {
		fn()
	}
}

// --- Finding 1: adoptIIFEExitState materializes localDefs refs/retRefs/aliases ---

func iifeLocalDefsMaterialization(
	p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15 *S,
	other *Other,
) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil ||
		p7 == nil || p8 == nil || p9 == nil || p10 == nil || p11 == nil || p12 == nil || p13 == nil ||
		p14 == nil || p15 == nil || other == nil {
		return
	}
	var h3, h5, h6, h10a, h10b, h12, h15 Holder
	var outerN Node

	// Repro (a): local closure referenced by outer closure.
	var reset1 func()
	func() {
		inner := func() { p1 = nil }
		reset1 = func() { inner() }
	}()
	p1 = &S{}
	reset1()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Repro (b): IIFE parameter referenced by outer closure.
	var reset2 func()
	func(fn func()) {
		reset2 = func() { fn() }
	}(func() { p2 = nil })
	p2 = &S{}
	reset2()
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Repro (c): outer struct field aliased to local holder.
	func() {
		srv := &Srv{}
		h3.srv = srv
		srv.OnReset(func() { p3 = nil })
	}()
	p3 = &S{}
	h3.Reset()
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// Multi-hop closure chain inside IIFE.
	var reset4 func()
	func() {
		inner1 := func() { p4 = nil }
		inner2 := func() { inner1() }
		reset4 = func() { inner2() }
	}()
	p4 = &S{}
	reset4()
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	// Multi-hop alias chain inside IIFE.
	func() {
		srv1 := &Srv{}
		srv2 := srv1
		h5.srv = srv2
		srv1.OnReset(func() { p5 = nil })
	}()
	p5 = &S{}
	h5.Reset()
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	// Combo: local closure ref inside local struct alias.
	func() {
		inner := func() { p6 = nil }
		srv := &Srv{}
		h6.srv = srv
		srv.OnReset(func() { inner() })
	}()
	p6 = &S{}
	h6.Reset()
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"

	// Returned closure factory referencing local closure.
	var makeReset7 func() func()
	func() {
		inner := func() { p7 = nil }
		makeReset7 = func() func() { return inner }
	}()
	fn7 := makeReset7()
	p7 = &S{}
	fn7()
	_ = p7.X // want "pointer \"p7\" has a nil check that may not cover this use"

	// Bound method value on local Box carrying addrHolders.
	var clear8 func()
	func() {
		b := &Box{}
		clear8 = b.Clear
		b.SetPP(&p8)
	}()
	p8 = &S{}
	clear8()
	_ = p8.X // want "pointer \"p8\" has a nil check that may not cover this use"

	// Surviving outer ref preserved through dropped IIFE parameter.
	var g9 func()
	var reset9 func()
	func(fn func()) {
		reset9 = func() { fn() }
	}(func() { g9() })
	g9 = func() { p9 = nil }
	p9 = &S{}
	reset9()
	_ = p9.X // want "pointer \"p9\" has a nil check that may not cover this use"

	// Sibling outer aliases linked through dropped local alias chain.
	func() {
		srv1 := &Srv{}
		srv2 := srv1
		h10a.srv = srv2
		h10b.srv = srv1
	}()
	h10a.srv.OnReset(func() { p10 = nil })
	p10 = &S{}
	h10b.Reset()
	_ = p10.X // want "pointer \"p10\" has a nil check that may not cover this use"

	// Cyclic local alias graph inside IIFE terminates cleanly and catches kill.
	func() {
		n1 := &Node{}
		n2 := &Node{}
		n1.next = n2
		n2.next = n1
		outerN.next = n1
		n2.OnReset(func() { p11 = nil })
	}()
	p11 = &S{}
	outerN.Reset()
	_ = p11.X // want "pointer \"p11\" has a nil check that may not cover this use"

	// Negative control 1: sub-path precision preserved (h12.other stays clean).
	h12.other = other
	func() {
		srv := &Srv{}
		h12.srv = srv
		srv.OnReset(func() { p12 = nil })
	}()
	p12 = &S{}
	h12.other.Ping()
	_ = p12.X

	// Negative control 2: unreferenced local closure dropped cleanly.
	var reset13 func()
	func() {
		inner := func() { p13 = nil }
		_ = inner
		reset13 = func() {}
	}()
	p13 = &S{}
	reset13()
	_ = p13.X

	// Local factory invoked via retRef inside outer closure.
	var run14 func()
	func() {
		makeInner := func() func() { return func() { p14 = nil } }
		run14 = func() { makeInner()() }
	}()
	p14 = &S{}
	run14()
	_ = p14.X // want "pointer \"p14\" has a nil check that may not cover this use"

	// Outer closure writing to dropped local struct aliased by h15.srv.
	var setup15 func()
	func() {
		srv := &Srv{}
		h15.srv = srv
		setup15 = func() {
			if srv != nil {
				srv.fn = func() { p15 = nil }
			}
		}
	}()
	setup15()
	p15 = &S{}
	h15.Reset()
	_ = p15.X // want "pointer \"p15\" has a nil check that may not cover this use"
}

// --- Finding 2: testify post-target args evaluated once on pre-refinement state ---

func testifyPostArgsPolicyTrustedAndKills(t *testing.T, p1, p2, p3, p4, p5, p6, p7, p8, p9 *S) {
	// Repro 1: PolicyTrusted res with require.NotNil message arg dereferencing res.X stays clean.
	res1, err1 := open()
	require.NoError(t, err1)
	require.NotNil(t, res1, "x=%d", res1.X)
	_ = res1.Y

	// Repro 2: PolicyTrusted res with if assert.NotNil message arg dereferencing res.X stays clean.
	res2, err2 := open()
	require.NoError(t, err2)
	if assert.NotNil(t, res2, "x=%d", res2.X) {
		_ = res2.Y
	}

	// PolicyTrusted res with require.True / require.False / if assert.True stays clean.
	res3, err3 := open()
	require.NoError(t, err3)
	require.True(t, res3 != nil, "x=%d", res3.X)
	require.False(t, res3 == nil, "x=%d", res3.X)
	if assert.True(t, res3 != nil, "x=%d", res3.X) {
		_ = res3.Y
	}

	// Unguarded require.NotNil(t, p1, p1.X) still reports on p1.X (and deduplicates after).
	require.NotNil(t, p1, p1.X) // want "pointer \"p1\" has a nil check that may not cover this use"
	_ = p1.Y

	// Unguarded require.True(t, p2 != nil, "x=%d", p2.X) still reports on p2.X.
	require.True(t, p2 != nil, "x=%d", p2.X) // want "pointer \"p2\" has a nil check that may not cover this use"
	_ = p2.Y

	// Guarded p3 killed by postArg resetInt(&p3) must NOT stay non-nil.
	if p3 == nil {
		return
	}
	require.NotNil(t, p3, resetInt(&p3))
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// Unguarded p4 mutated by postArg resetInt(&p4) must NOT be refined non-nil.
	require.NotNil(t, p4, resetInt(&p4))
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	// require.True / require.False with postArg mutation must NOT refine target.
	require.True(t, p5 != nil, resetInt(&p5))
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	require.False(t, p6 == nil, resetInt(&p6))
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"

	// IIFE calling closure in postArgs on unguarded p7 must skip refining p7.
	fn7 := func() { p7 = nil }
	require.NotNil(t, p7, func() int { fn7(); return 0 }())
	_ = p7.X // want "pointer \"p7\" has a nil check that may not cover this use"

	// Unguarded res4 dereferenced in require.NoError message args before NoError runs still reports.
	res4, err4 := open()
	require.NoError(t, err4, "x=%d", res4.X) // want "pointer \"res4\" is used in this function but never nil-checked"
	_ = res4.Y

	// Guarded p8 dereferenced in require.True condition with unsequenced sibling kill in postArgs.
	if p8 == nil {
		return
	}
	require.True(t, p8.X > 0, resetInt(&p8)) // want "pointer \"p8\" has a nil check that may not cover this use"

	// Pointer equality in require.True invalidated when rhs q is mutated in postArgs.
	q := &S{}
	require.True(t, p9 == q, resetInt(&q))
	_ = p9.X // want "pointer \"p9\" is used in this function but never nil-checked"
}

// --- Finding 3: type-switch default clause implicit variable seeded ---

func typeSwitchDefaultClauseSeeding(p1, p2, p3, p4, p5, p6 *S) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil {
		return
	}

	// Repro 1: case + default clause.
	var x1 any = &p1
	switch v := x1.(type) {
	case int:
		_ = v
	default:
		mutateAny(v)
	}
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Repro 2: sole-clause default.
	var x2 any = &p2
	switch v := x2.(type) {
	default:
		mutateAny(v)
	}
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Closure taint in default clause.
	var x3 any = func() { p3 = nil }
	switch v := x3.(type) {
	case int:
		_ = v
	default:
		runAny(v)
	}
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// Ref-holder alias in default clause.
	srv4 := &Srv{}
	var x4 any = srv4
	switch v := x4.(type) {
	case int:
		_ = v
	default:
		srv4.OnReset(func() { p4 = nil })
		p4 = &S{}
		runAny(v)
	}
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	// Negative control: default clause reads v without mutating.
	var x5 any = &p5
	switch v := x5.(type) {
	case int:
		_ = v
	default:
		_ = v
	}
	_ = p5.X

	// Type-switch default inside an IIFE.
	func() {
		var x6 any = &p6
		switch v := x6.(type) {
		case int:
			_ = v
		default:
			mutateAny(v)
		}
	}()
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"
}

// --- Finding 4: map composite literal & 2-var range over *[N]T under explicit recover() ---

func explicitRecoverMapLitAndArrayPtrRange[AP ArrPtrConstraint](
	x any,
	ik IfaceKey,
	arrPtr *[3]int,
	emptyArrPtr *[0]int,
	valArr [3]int,
	gArrPtr AP,
) {
	// 4(a): Map composite literals with interface-containing keys.
	var p1 *S
	func() {
		defer func() { _ = recover() }()
		_ = map[any]int{x: 1}
		p1 = &S{}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	var p2 *S
	func() {
		defer func() { _ = recover() }()
		_ = map[IfaceKey]int{ik: 1}
		p2 = &S{}
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	var p3 *S
	func() {
		defer func() { _ = recover() }()
		_ = map[any]int{[]int{1}: 1}
		p3 = &S{}
	}()
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

	var p4 *S
	func() {
		defer func() { _ = recover() }()
		_ = map[string]map[any]int{"a": {x: 1}}
		p4 = &S{}
	}()
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

	// 4(b): 2-var range over possibly-nil *[N]T (N > 0).
	var p5 *S
	func() {
		defer func() { _ = recover() }()
		for _, v := range arrPtr {
			_ = v
		}
		p5 = &S{}
	}()
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"

	var p6 *S
	func() {
		defer func() { _ = recover() }()
		for i, v := range arrPtr {
			_, _ = i, v
		}
		p6 = &S{}
	}()
	_ = p6.X // want "pointer \"p6\" is used in this function but never nil-checked"

	var p7 *S
	func() {
		defer func() { _ = recover() }()
		for _, v := range gArrPtr {
			_ = v
		}
		p7 = &S{}
	}()
	_ = p7.X // want "pointer \"p7\" is used in this function but never nil-checked"

	// Clean controls for both 4(a) and 4(b).
	var ok *S
	func() {
		defer func() { _ = recover() }()
		_ = map[string]int{"a": 1}
		_ = map[any]int{}
		_ = map[any]int{nil: 1, "lit": 2, 42: 3}
		for i := range arrPtr {
			_ = i
		}
		for i, _ := range arrPtr {
			_ = i
		}
		for range arrPtr {
		}
		for _, v := range emptyArrPtr {
			_ = v
		}
		if arrPtr != nil {
			for _, v := range arrPtr {
				_ = v
			}
		}
		nonNilArr := &[3]int{1, 2, 3}
		for _, v := range nonNilArr {
			_ = v
		}
		for _, v := range &[3]int{1, 2, 3} {
			_ = v
		}
		for _, v := range valArr {
			_ = v
		}
		ok = &S{}
	}()
	_ = ok.X
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev12")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				// Finding 1
				CategoryIncompleteGuard, // p1 repro (a)
				CategoryIncompleteGuard, // p2 repro (b)
				CategoryIncompleteGuard, // p3 repro (c)
				CategoryIncompleteGuard, // p4 multi-hop closure chain
				CategoryIncompleteGuard, // p5 multi-hop alias chain
				CategoryIncompleteGuard, // p6 local closure ref inside local alias
				CategoryIncompleteGuard, // p7 returned closure factory
				CategoryIncompleteGuard, // p8 bound method value on local Box
				CategoryIncompleteGuard, // p9 surviving outer ref via dropped param
				CategoryIncompleteGuard, // p10 sibling outer aliases via dropped local
				CategoryIncompleteGuard, // p11 cyclic local alias graph
				CategoryIncompleteGuard, // p14 local factory retRef
				CategoryIncompleteGuard, // p15 outer closure write to aliased local
				// Finding 2
				CategoryIncompleteGuard,  // p1 require.NotNil(t, p1, p1.X)
				CategoryIncompleteGuard,  // p2 require.True(t, p2 != nil, "x=%d", p2.X)
				CategoryIncompleteGuard,  // p3 guarded require.NotNil + resetInt(&p3)
				CategoryIncompleteGuard,  // p4 unguarded require.NotNil + resetInt(&p4)
				CategoryIncompleteGuard,  // p5 require.True + resetInt(&p5)
				CategoryIncompleteGuard,  // p6 require.False + resetInt(&p6)
				CategoryIncompleteGuard,  // p7 IIFE calling closure in postArgs
				CategoryUnguardedPointer, // res4 require.NoError(t, err4, "x=%d", res4.X)
				CategoryIncompleteGuard,  // p8 require.True(t, p8.X > 0, resetInt(&p8))
				CategoryUnguardedPointer, // p9 require.True(t, p9 == q, resetInt(&q))
				// Finding 3
				CategoryIncompleteGuard, // p1 case + default
				CategoryIncompleteGuard, // p2 sole-clause default
				CategoryIncompleteGuard, // p3 closure taint in default
				CategoryIncompleteGuard, // p4 ref-holder alias in default
				CategoryIncompleteGuard, // p6 default inside IIFE
				// Finding 4
				CategoryUnguardedPointer, // p1 map[any]int{x: 1}
				CategoryUnguardedPointer, // p2 map[IfaceKey]int{ik: 1}
				CategoryUnguardedPointer, // p3 map[any]int{[]int{1}: 1}
				CategoryUnguardedPointer, // p4 nested map[string]map[any]int
				CategoryUnguardedPointer, // p5 for _, v := range arrPtr
				CategoryUnguardedPointer, // p6 for i, v := range arrPtr
				CategoryUnguardedPointer, // p7 generic for _, v := range gArrPtr
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestAdoptIIFEExitStateDropsAllLocalDefs(t *testing.T) {
	pkg := types.NewPackage("example.com/iifetest", "iifetest")
	intTyp := types.Typ[types.Int]
	newVar := func(name string) *types.Var {
		return types.NewVar(token.NoPos, pkg, name, intTyp)
	}

	outerP := newVar("p")
	outerQ := newVar("q")
	outerReset := newVar("reset")
	outerRun := newVar("run")
	outerH := newVar("h")
	outerH2 := newVar("h2")
	outerBox := newVar("outerBox")
	outerExt := newVar("ext")

	localInner := newVar("inner")
	localFactory := newVar("factory")
	localSrv1 := newVar("srv1")
	localSrv2 := newVar("srv2")
	localBox := newVar("localBox")
	localSelf := newVar("self")
	localPP := newVar("localPP")

	localDefs := map[types.Object]bool{
		localInner:   true,
		localFactory: true,
		localSrv1:    true,
		localSrv2:    true,
		localBox:     true,
		localSelf:    true,
		localPP:      true,
	}

	parent := &funcFlow{
		paths:               newPathTable(),
		mutVars:             newPathTable(),
		refKeys:             newHolderKeyTable(),
		closureMutates:      make(map[*ast.FuncLit]bitSet),
		closureNonNilWrites: make(map[*ast.FuncLit]bitSet),
	}
	sub := &funcFlow{
		paths:               newPathTable(),
		mutVars:             newPathTable(),
		refKeys:             newHolderKeyTable(),
		closureMutates:      make(map[*ast.FuncLit]bitSet),
		closureNonNilWrites: make(map[*ast.FuncLit]bitSet),
	}

	pID := sub.mutVars.internVar(outerP)
	qID := sub.mutVars.internVar(outerQ)
	var pSet, qSet bitSet
	pSet.set(pID)
	qSet.set(qID)

	exit := flowState{reachable: true}
	var extRef bitSet
	extRef.set(sub.refKeys.internKey(holderKey{root: outerExt}))
	exit.addHolderTaint(holderKey{root: localInner}, holderTaint{mut: pSet, refs: extRef})

	var innerRef bitSet
	innerRef.set(sub.refKeys.internKey(holderKey{root: localInner}))
	exit.addHolderTaint(holderKey{root: localFactory}, holderTaint{
		returns: &holderTaint{refs: innerRef},
	})

	var factoryRef, localPPRef bitSet
	factoryRef.set(sub.refKeys.internKey(holderKey{root: localFactory}))
	localPPRef.set(sub.refKeys.internKey(holderKey{root: localPP}))
	exit.addAddrHolders(holderKey{root: localPP}, qSet)

	var outerBoxAlias bitSet
	outerBoxAlias.set(sub.refKeys.internKey(holderKey{root: outerBox}))
	exit.addHolderAliases(holderKey{root: localBox}, outerBoxAlias)

	var selfRef bitSet
	selfRef.set(sub.refKeys.internKey(holderKey{root: localSelf}))
	writes := closureWriteMap{
		{root: localBox, fields: "cb"}: {
			refs:     innerRef,
			addrRefs: localPPRef,
		},
		{root: localSelf}: {
			mut: qSet,
		},
	}
	var resetRefs bitSet
	resetRefs.union(innerRef)
	resetRefs.union(selfRef)
	exit.addHolderTaint(holderKey{root: outerReset}, holderTaint{
		refs:   resetRefs,
		writes: writes,
	})
	exit.addHolderTaint(holderKey{root: outerRun}, holderTaint{
		retRefs: factoryRef,
	})

	var srv1Ref, srv2Ref bitSet
	srv1Ref.set(sub.refKeys.internKey(holderKey{root: localSrv1}))
	srv2Ref.set(sub.refKeys.internKey(holderKey{root: localSrv2}))
	exit.addHolderAliases(holderKey{root: localSrv2}, srv1Ref)
	exit.addHolderAliases(holderKey{root: outerH, fields: "srv"}, srv2Ref)
	exit.addHolderAliases(holderKey{root: outerH2, fields: "srv"}, srv1Ref)
	exit.addHolderTaint(holderKey{root: localSrv1}, holderTaint{mut: pSet})
	exit.addAddrHolders(holderKey{root: localSrv1}, qSet)

	state := flowState{reachable: true}
	parent.adoptIIFEExitState(exit, sub, localDefs, nil, &state, nil)

	for i := range parent.refKeys.keys {
		if k, ok := parent.refKeys.keyOf(pathID(i)); ok && localDefs[k.root] {
			t.Fatalf("localDefs key %v leaked into parent.refKeys", k)
		}
	}
	checkNoLocalKeys := func(name string, m map[holderKey]bitSet) {
		for k := range m {
			if localDefs[k.root] {
				t.Fatalf("localDefs key %v leaked into %s", k, name)
			}
		}
	}
	checkNoLocalKeys("holderMutates", state.holderMutates)
	checkNoLocalKeys("holderNonNilWrites", state.holderNonNilWrites)
	checkNoLocalKeys("holderRefs", state.holderRefs)
	checkNoLocalKeys("holderRetRefs", state.holderRetRefs)
	checkNoLocalKeys("addrHolders", state.addrHolders)
	checkNoLocalKeys("holderAliases", state.holderAliases)
	for k, wm := range state.holderWrites {
		if localDefs[k.root] {
			t.Fatalf("localDefs key %v leaked into holderWrites", k)
		}
		for wk := range wm {
			if localDefs[wk.root] {
				t.Fatalf("localDefs write target %v leaked into holderWrites[%v]", wk, k)
			}
		}
	}
	for k := range state.holderReturns {
		if localDefs[k.root] {
			t.Fatalf("localDefs key %v leaked into holderReturns", k)
		}
	}

	parentPID, ok := parent.mutVars.lookupVar(outerP)
	if !ok {
		t.Fatalf("outerP missing from parent.mutVars")
	}
	parentQID, ok := parent.mutVars.lookupVar(outerQ)
	if !ok {
		t.Fatalf("outerQ missing from parent.mutVars")
	}
	if !state.holderMutates[holderKey{root: outerReset}].has(parentPID) ||
		!state.holderMutates[holderKey{root: outerReset}].has(parentQID) {
		t.Fatalf("outerReset missing materialized p/q mutations: %v", state.holderMutates[holderKey{root: outerReset}])
	}
	extID, ok := parent.refKeys.byKey[holderKey{root: outerExt}]
	if !ok || !state.holderRefs[holderKey{root: outerReset}].has(extID) {
		t.Fatalf("outerReset missing surviving outerExt ref")
	}
	if !state.holderMutates[holderKey{root: outerRun}].has(parentPID) {
		t.Fatalf("outerRun missing materialized retRef mutation on p")
	}
	cbWrite := state.holderWrites[holderKey{root: outerReset}][holderKey{root: outerBox, fields: "cb"}]
	if !cbWrite.mut.has(parentPID) || !cbWrite.addrs.has(parentQID) {
		t.Fatalf("outerReset write to outerBox.cb missing materialized mut/addrs: %+v", cbWrite)
	}
	if !state.holderMutates[holderKey{root: outerH, fields: "srv"}].has(parentPID) ||
		!state.addrHolders[holderKey{root: outerH, fields: "srv"}].has(parentQID) {
		t.Fatalf("h.srv missing materialized taint/addrs from srv2->srv1")
	}
	h2SrvID, ok := parent.refKeys.byKey[holderKey{root: outerH2, fields: "srv"}]
	if !ok || !state.holderAliases[holderKey{root: outerH, fields: "srv"}].has(h2SrvID) {
		t.Fatalf("h.srv missing sibling alias to h2.srv")
	}

	stateNoLocals := flowState{reachable: true}
	parent.adoptIIFEExitState(exit, sub, nil, nil, &stateNoLocals, nil)
	if !stateNoLocals.holderMutates[holderKey{root: localSrv1}].has(parentPID) {
		t.Fatalf("empty localDefs fast path failed to remap holderMutates")
	}
}

func TestRev13SurgicalReviewFixes(t *testing.T) {
	files := map[string]string{
		"flow1rev13/flow1rev13.go": `package flow1rev13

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

// --- Finding 1: Precise address-source resolution in summarizeFuncLit & callCanMutateAnyTargetViaAddr ---

func finding1ClosureLocalAddrClean(b1, b2 []byte) {
	// Repro 1(a): closure-local &c passed to json.Unmarshal must not kill outer a.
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

func finding1ClosurePositiveControls(b1, b2 []byte) {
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
	_ = a1.Name // want "pointer \"a1\" has a nil check that may not cover this use"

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
	_ = a2.Name // want "pointer \"a2\" has a nil check that may not cover this use"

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
	_ = a3.Name // want "pointer \"a3\" has a nil check that may not cover this use"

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
	_ = a4.Name // want "pointer \"a4\" has a nil check that may not cover this use"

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
	_ = a5.Name // want "pointer \"a5\" has a nil check that may not cover this use"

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
	_ = a6.Name // want "pointer \"a6\" has a nil check that may not cover this use"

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
	_ = a7.Name // want "pointer \"a7\" has a nil check that may not cover this use"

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
	_ = a8.Name // want "pointer \"a8\" has a nil check that may not cover this use"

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
	_ = a9.Name // want "pointer \"a9\" has a nil check that may not cover this use"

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
	_ = a10.Name // want "pointer \"a10\" has a nil check that may not cover this use"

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
	_ = a11.Name // want "pointer \"a11\" has a nil check that may not cover this use"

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
	_ = a12.Name // want "pointer \"a12\" has a nil check that may not cover this use"
}

func finding1PostUseAndSwitchTag(p1, p2, p3, p4, p5, p6 *S, extPP **S) {
	// Repro 1(b): mutatePP(&q) does not write p1 -> post-use NG004 (not NG001).
	var q1 *S
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"
	mutatePP(&q1)
	if p1 == nil {
		return
	}
	keep(&p1)

	// Local alias qq := &q2 also does not write p2 -> post-use NG004.
	var q2 *S
	qq2 := &q2
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"
	mutatePP(qq2)
	if p2 == nil {
		return
	}
	keep(&p2)

	// Positive control: unknown extPP can mutate addr-taken p3 -> NG001.
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"
	mutatePP(extPP)
	if p3 == nil {
		return
	}
	keep(&p3)

	// Positive control: unknown getPP() can mutate addr-taken p4 -> NG001.
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"
	mutatePP(getPP())
	if p4 == nil {
		return
	}
	keep(&p4)

	// Repro 1(c): switch case lookup(&q5) cannot mutate addr-taken p5 -> default stays clean.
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
		_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"
	}
}

// --- Finding 2: Ordered *ast.StarExpr kills in parallel assignment ---

func finding2ParallelStarAssign(p2 *S) {
	// Repro 2(a): p, *pp = &S{}, nil leaves p == nil at runtime -> MUST report.
	var p1 *S
	pp1 := &p1
	p1, *pp1 = &S{}, nil
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	// Checked variant -> NG004.
	if p2 == nil {
		return
	}
	pp2 := &p2
	p2, *pp2 = &S{}, nil
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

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
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"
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
	_ = p7.X // want "pointer \"p7\" is used in this function but never nil-checked"
}

// --- Finding 3: Restore masked priorNilCheck on ALL natural-loop exit edges ---

func finding3MultiBlockLoopExits(verbose bool, n int, p4 *S) {
	// Repro 3(a): multi-block loop with break before write -> NG004.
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
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Repro 3(b): post-write break kills maskedPriorCheck so unrelated check does not over-restore -> NG001.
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
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	// Repro 3(b2): multi-block loop with write before break kills maskedPriorCheck -> NG001.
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
	_ = p2b.X // want "pointer \"p2b\" is used in this function but never nil-checked"

	// Repro 3(d): inner loop not checking p4 must not prematurely restore outer mask.
	for {
		for i := 0; i < n; i++ {
			log.Print(i)
		}
		_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"
		p4 = next()
		if p4 == nil {
			log.Print("nil")
		}
		if done() {
			break
		}
	}

	// Repro 3(e): labeled break exiting outer loop restores masked priorNilCheck -> NG004.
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
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	// Repro 3(f): direct IIFE writing p6 before break kills maskedPriorCheck -> NG001.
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
	_ = p6.X // want "pointer \"p6\" is used in this function but never nil-checked"
}

func finding3InLoopMultiBlockF115(verbose bool, p3 *S) {
	// Repro 3(c): multi-block in-loop use before write (F1-15) stays NG001.
	for {
		if verbose {
			log.Print("iter")
		}
		_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"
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
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev13")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				// Finding 1 positive controls (a1..a12)
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				// Finding 1 post-use & switch tag (p1, p2, p3, p4, p6)
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
				// Finding 2 parallel *pp assign (p1, p2, p4, p7)
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				// Finding 3 multi-block loop exits (p1, p2, p2b, p4, p5, p6, p3)
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestRev14ClosureSummaryParity(t *testing.T) {
	files := map[string]string{
		"flow1rev14/flow1rev14.go": `package flow1rev14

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

// --- Finding 1: expandTaint & resolveLocalHolderTaint fixpoint ---

func finding1ExpandTaintRepro1() {
	var p *S
	var cleanup func()
	setup := func() { cleanup = func() { p = nil } }
	run := func() { setup(); cleanup() }
	p = &S{}
	run()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func finding1ExpandTaint3LevelAndRetRef() {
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
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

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
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
}

func finding1IIFE3LevelLocalChainRepro2() {
	// Repro 2: IIFE 3-level local chain a -> b -> c.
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
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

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
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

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
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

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
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"
}

// --- Finding 2: Exact *qq star-base resolution ---

func finding2StarBaseClean(b []byte, n int) {
	// Repro 2(a): captured outer qq := &q written via *qq = nil must not kill a.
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

func finding2StarBasePostUse(a1, a2, a3 *S) {
	// Repro 2(b): *qq = nil writes q, not a1 -> post-use NG004 (not NG001).
	var q1 *S
	qq1 := &q1
	_ = a1.X // want "pointer \"a1\" has a nil check that may not cover this use"
	*qq1 = nil
	if a1 == nil {
		return
	}
	keep(&a1)

	// Positive control: *aa2 = nil DOES write a2 -> NG001.
	aa2 := &a2
	_ = a2.X // want "pointer \"a2\" is used in this function but never nil-checked"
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
	_ = a3.X // want "pointer \"a3\" is used in this function but never nil-checked"
	*unk = nil
	if a3 == nil {
		return
	}
	keep(&a3)
}

func finding2StarBasePositiveControls(b []byte) {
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
	_ = a1.Name // want "pointer \"a1\" has a nil check that may not cover this use"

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
	_ = a2.Name // want "pointer \"a2\" has a nil check that may not cover this use"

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
	_ = a3.Name // want "pointer \"a3\" has a nil check that may not cover this use"
}

// --- Finding 3: summarizeFuncLit ref-copy aliases & captured outer roots ---

func finding3ClosureRefCopyAliases() {
	// Exact repro: alias := h; alias.Fn = func() { p = nil }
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
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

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
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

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
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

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
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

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
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"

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
	_ = p7.X // want "pointer \"p7\" is used in this function but never nil-checked"
}

// --- Finding 4: Inline vs Closure parity for unknown-address call arguments ---

func finding4InlineClosureAddrParity(b []byte, nonAddrA1, nonAddrA2 *Config) {
	// Inline: addr-taken guarded a1 + pp := getConfigPP(); mutateConfigPP(pp) -> NG004.
	var a1 *Config
	_ = json.Unmarshal(b, &a1)
	if a1 == nil {
		return
	}
	pp1 := getConfigPP()
	mutateConfigPP(pp1)
	_ = a1.Name // want "pointer \"a1\" has a nil check that may not cover this use"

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
	_ = a2.Name // want "pointer \"a2\" has a nil check that may not cover this use"

	// Inline method receiver widened via Fill() then Clear() -> NG004.
	var a3 *Config
	_ = json.Unmarshal(b, &a3)
	if a3 == nil {
		return
	}
	var box3 ConfigBox
	box3.Fill()
	box3.Clear()
	_ = a3.Name // want "pointer \"a3\" has a nil check that may not cover this use"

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
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev14")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				// Finding 1 (repro1, 3-level, retRef, iife repro2, iife 3-level, iife cross-write, non-iife grandparent)
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				// Finding 2 post-use (a1=NG004, a2=NG001, a3=NG001) + positive controls (a1, a2, a3 = NG004)
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				// Finding 3 (p1, p2, p3, p4, p5, p7)
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				// Finding 4 (a1, a2, a3 = NG004)
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestRev14ClosureParityEdgeCases(t *testing.T) {
	files := map[string]string{
		"flow1rev14edge/edge.go": `package flow1rev14edge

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
	_ = a2.Name // want "pointer \"a2\" has a nil check that may not cover this use"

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
	_ = a3.Name // want "pointer \"a3\" has a nil check that may not cover this use"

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
	_ = a4.Name // want "pointer \"a4\" has a nil check that may not cover this use"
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
	_ = a2.Name // want "pointer \"a2\" has a nil check that may not cover this use"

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
	_ = a3.Name // want "pointer \"a3\" has a nil check that may not cover this use"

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
	_ = a4.Name // want "pointer \"a4\" has a nil check that may not cover this use"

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
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"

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
	_ = a6.Name // want "pointer \"a6\" has a nil check that may not cover this use"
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
	_ = a1.Name // want "pointer \"a1\" has a nil check that may not cover this use"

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
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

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
	_ = a3.Name // want "pointer \"a3\" has a nil check that may not cover this use"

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
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"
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
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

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
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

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
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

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
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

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
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"

	// Direct unsafe.Pointer conversion in closure star write -> fallback kills a6 -> NG004.
	var a6 *Config
	_ = json.Unmarshal(b, &a6)
	if a6 == nil {
		return
	}
	var addr uintptr
	clearUnsafe := func() {
		*(*(*Config))(unsafe.Pointer(addr)) = nil
	}
	clearUnsafe()
	_ = a6.Name // want "pointer \"a6\" has a nil check that may not cover this use"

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
	_ = a7.Name // want "pointer \"a7\" has a nil check that may not cover this use"
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "flow1rev14edge")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				// nestedClosureLocalStarWrites (a2, a3, a4)
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				// iifeStarWritesAndRetRefs (a2, a3, a4, p5, a6)
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
				// expandTaintAliasesAndStarWrites (a1, p2, a3, p4)
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				// recordLitAliasesAndUnsafeFallback (p1, p2, p3, p4, p5, a6, a7)
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestOpus56FinalFiveFindings(t *testing.T) {
	files := map[string]string{
		"opus56/opus56.go": `package opus56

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

// Finding 1: unequal-edge knownNil transfer + knownNil intersection.
func finding1PtrNeqKnownNilAndMeet(p, q *S, c bool) {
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

func finding1KnownNilIntersectionNegativeControls(p1, p2, q2, p3 *S, c bool) {
	if c {
		if p1 != nil {
			return
		}
	}
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	if c {
		if q2 != nil {
			return
		}
	}
	if p2 != q2 {
		_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
	}

	var zero *S
	if c {
		zero = &S{}
	}
	if p3 != zero {
		_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"
	}
}

// Finding 2: slice-to-array-pointer conversion (*[N]T)(s).
func finding2SliceToArrayPtr(s []byte) {
	ok1 := (*[4]byte)(s)
	_ = *ok1
	ok2 := Byte4Ptr(s)
	_ = *ok2

	badZero := (*[0]byte)(s)
	_ = *badZero // want "pointer \"badZero\" is used in this function but never nil-checked"

	badNil := (*[4]byte)(nil)
	_ = *badNil // want "pointer \"badNil\" is used in this function but never nil-checked"
}

// Finding 3: peeled conversions & type assertions across inline, multi-assign, closures, and IIFEs.
func finding3PeeledRefAliases(p1, p2, p3, p4, p5, p6 *S) {
	// Conversion alias: Resetter(srv).
	if p1 != nil {
		srv := &ResetServer{}
		r := Resetter(srv)
		srv.OnReset(func() { p1 = nil })
		p1 = &S{}
		r.Reset()
		_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"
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
			_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"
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
			_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"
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
			_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"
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
		_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"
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
		_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"
	}
}

// Finding 4: same-package functions/methods & local closure variables calling recover().
func finding4RecoverResolution(bad bool) {
	// Same-package func calling recover().
	var p1 *S
	func() {
		defer catchPanic()
		risky()
		p1 = &S{}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	// Same-package generic func calling recover().
	var p2 *S
	func() {
		defer catchGeneric[int]()
		risky()
		p2 = &S{}
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	// Same-package method calling recover().
	var p3 *S
	func() {
		s := &S{}
		defer s.handlePanic()
		risky()
		p3 = &S{}
	}()
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

	// Local closure var declared inside IIFE.
	var p4 *S
	func() {
		recoverFn := func() { _ = recover() }
		defer recoverFn()
		risky()
		p4 = &S{}
	}()
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

	// Local closure var declared in enclosing func and copied.
	var p5 *S
	outerRecover := func() { _ = recover() }
	copiedRecover := outerRecover
	func() {
		defer copiedRecover()
		risky()
		p5 = &S{}
	}()
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"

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
		_ = p6.X // want "pointer \"p6\" is used in this function but never nil-checked"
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

// Finding 5: paired monotonicity of revokeAndMarkKnownNil with and without earlier err guard.
func finding5Monotonicity(cond bool) {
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
	_ = r5.X // want "pointer \"r5\" has a nil check that may not cover this use"

	r6, e6 := open()
	if e6 != nil {
		return
	}
	if r6 == nil {
		if e6 == nil {
			_ = r6.X // want "pointer \"r6\" has a nil check that may not cover this use"
		}
	}
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "opus56")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				// finding1KnownNilIntersectionNegativeControls (p1, p2, p3)
				CategoryIncompleteGuard,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				// finding2SliceToArrayPtr (badZero, badNil)
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				// finding3PeeledRefAliases (p1..p6)
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				// finding4RecoverResolution (p1..p6)
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				// finding5Monotonicity (r5, r6)
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func TestOpus56Rev15FinalFixes(t *testing.T) {
	files := map[string]string{
		"rev15/rev15.go": `package rev15

import (
	"log"
	"unsafe"
)

type S struct {
	X int
}

type SPtr *S
type SPtr2 *S
type OtherS struct {
	X int
}

func openA() (*S, error)         { return &S{}, nil }
func openB() (*S, error)         { return &S{}, nil }
func fetch(_ string) (*S, error) { return &S{}, nil }
func keep(_ **S)                 {}
func keepSPtr(_ *SPtr)           {}
func getPP() **S                 { return nil }
func mutateGlobal()              {}
func risky()                     {}
func resetPP(_ **S)              {}

var globalPP **S

// Finding 1 Repro 2: PolicyTrusted from one err-checked branch merged with err-linked branch -> 0 diags in BOTH modes.
func finding1Repro2BothModes(c bool) error {
	var res *S
	var err error
	if c {
		r, e := openA()
		if e != nil {
			return e
		}
		res = r
	} else {
		res, err = openB()
	}
	if err != nil {
		return err
	}
	_ = res.X
	return nil
}

// Finding 1 rev14 monotonicity preserved alongside PolicyTrusted join.
func finding1PairedMonotonicity(cond bool) {
	res1, err1 := openA()
	if res1 == nil {
		log.Print("nil")
	}
	if err1 != nil {
		return
	}
	_ = res1.X

	res2, err2 := openA()
	if err2 != nil {
		return
	}
	if cond {
		log.Print("merge")
	}
	if res2 == nil {
		log.Print("nil")
	}
	if err2 != nil {
		return
	}
	_ = res2.X
}

// Finding 2: Monotone empty addrHolders (no spurious fallback on bottom) + complete unknownAddrVar positive controls.
func finding2MonotoneLoopAndControls(a, b *S, xs []int, ext []**S, paramPP **S, seq func(func(**S) bool), addr uintptr, c bool) {
	// Exact repro: pp is only ever nil or &a -> 0 diags on b.X!
	keep(&b)
	if a == nil || b == nil {
		return
	}
	var pp **S
	for range xs {
		if pp != nil {
			*pp = nil
		}
		pp = &a
	}
	_ = b.X

	// Local slice starting empty in loop only ever gets &a -> 0 diags on b.X!
	var localXS []**S
	for range xs {
		if len(localXS) > 0 && localXS[0] != nil {
			*localXS[0] = nil
		}
		localXS = append(localXS, &a)
	}
	_ = b.X

	// Closure over loop-initialized pp starting at nil -> 0 diags on b.X!
	var ppC **S
	clearC := func() {
		if ppC != nil {
			*ppC = nil
		}
	}
	for range xs {
		clearC()
		ppC = &a
	}
	_ = b.X

	// Positive control 1: copy into empty local slice []**S -> NG004.
	b1 := b
	keep(&b1)
	if b1 == nil {
		return
	}
	xs1 := make([]**S, 1)
	copy(xs1, ext)
	if xs1[0] != nil {
		*xs1[0] = nil
	}
	_ = b1.X // want "pointer \"b1\" has a nil check that may not cover this use"

	// Positive control 2: copy into pre-populated local slice []**S{&a} -> NG004.
	b2 := b
	keep(&b2)
	if b2 == nil {
		return
	}
	xs2 := []**S{&a}
	copy(xs2, ext)
	if xs2[0] != nil {
		*xs2[0] = nil
	}
	_ = b2.X // want "pointer \"b2\" has a nil check that may not cover this use"

	// Positive control 3: parameter pp **S -> NG004.
	b3 := b
	keep(&b3)
	if b3 == nil {
		return
	}
	if paramPP != nil {
		*paramPP = nil
	}
	_ = b3.X // want "pointer \"b3\" has a nil check that may not cover this use"

	// Positive control 4: pp = getPP() -> NG004.
	b4 := b
	keep(&b4)
	if b4 == nil {
		return
	}
	pp4 := getPP()
	if pp4 != nil {
		*pp4 = nil
	}
	_ = b4.X // want "pointer \"b4\" has a nil check that may not cover this use"

	// Positive control 5: pp = &a; if c { pp = getPP() } -> NG004.
	b5 := b
	keep(&b5)
	if b5 == nil {
		return
	}
	pp5 := &a
	if c {
		pp5 = getPP()
	}
	if pp5 != nil {
		*pp5 = nil
	}
	_ = b5.X // want "pointer \"b5\" has a nil check that may not cover this use"

	// Positive control 6: globalPP cleared to nil then mutated by call -> NG004.
	b6 := b
	keep(&b6)
	if b6 == nil {
		return
	}
	globalPP = nil
	mutateGlobal()
	if globalPP != nil {
		*globalPP = nil
	}
	_ = b6.X // want "pointer \"b6\" has a nil check that may not cover this use"

	// Positive control 7: IIFE returning captured paramPP -> NG004.
	b7 := b
	keep(&b7)
	if b7 == nil {
		return
	}
	pp7 := func() **S { return paramPP }()
	if pp7 != nil {
		*pp7 = nil
	}
	_ = b7.X // want "pointer \"b7\" has a nil check that may not cover this use"

	// Positive control 8: &(*paramPP) -> NG004.
	b8 := b
	keep(&b8)
	if b8 == nil {
		return
	}
	if paramPP != nil {
		pp8 := &(*paramPP)
		*pp8 = nil
	}
	_ = b8.X // want "pointer \"b8\" has a nil check that may not cover this use"

	// Positive control 9: range-over-func yielding **S -> NG004.
	b9 := b
	keep(&b9)
	if b9 == nil {
		return
	}
	for pp9 := range seq {
		if pp9 != nil {
			*pp9 = nil
		}
	}
	_ = b9.X // want "pointer \"b9\" has a nil check that may not cover this use"

	// Positive control 10: unsafe.Pointer(addr) converted to **S -> NG004.
	b10 := b
	keep(&b10)
	if b10 == nil {
		return
	}
	up10 := unsafe.Pointer(addr)
	pp10 := (**S)(up10)
	if pp10 != nil {
		*pp10 = nil
	}
	_ = b10.X // want "pointer \"b10\" has a nil check that may not cover this use"

	// Positive control 11: indirect ***S write through interface assertion -> NG004.
	b11 := b
	if b11 == nil {
		return
	}
	pp11 := &a
	ppp11 := &pp11
	var anyPPP any = ppp11
	*(anyPPP.(***S)) = &b11
	*pp11 = nil
	_ = b11.X // want "pointer \"b11\" has a nil check that may not cover this use"
}

// Finding 3: Underlying type comparison on *pp = nil (inline, direct conversion, closure, unknown fallback).
func finding3UnderlyingTypeStarWrites(p1, p2, p3, p4, p5 SPtr, other *OtherS, extPP **S) {
	// Inline named pointer converted via (**S)(&p1) -> NG004.
	if p1 == nil {
		return
	}
	pp1 := (**S)(&p1)
	*pp1 = nil
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Direct conversion *(*(*S))(&p2) = nil -> NG004.
	if p2 == nil {
		return
	}
	*(**S)(&p2) = nil
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Closure with local pp := (**S)(&p3); *pp = nil -> NG004.
	if p3 == nil {
		return
	}
	reset3 := func() {
		pp3 := (**S)(&p3)
		*pp3 = nil
	}
	reset3()
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// Closure capturing outer pp := (**S)(&p4) -> NG004.
	if p4 == nil {
		return
	}
	pp4 := (**S)(&p4)
	reset4 := func() {
		if pp4 != nil {
			*pp4 = nil
		}
	}
	reset4()
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	// Named-to-named underlying match (SPtr vs SPtr2) + unknown **S fallback killing SPtr -> NG004.
	keepSPtr(&p5)
	if p5 == nil {
		return
	}
	if extPP != nil {
		*extPP = nil
	}
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	// Distinct underlying type *OtherS must NOT kill unrelated *S.
	sOk := &S{}
	keep(&sOk)
	if sOk == nil {
		return
	}
	if other != nil {
		po := &other
		*po = nil
	}
	_ = sOk.X
}

// Finding 4: Direct IIFE unconditional inline defer LIFO exit-state transfer.
func finding4IIFELIFODefers(cond, bad bool) {
	// Positive: unconditional inline defer initializes p -> 0 diags.
	var ok1 *S
	func() {
		defer func() { ok1 = &S{} }()
	}()
	_ = ok1.X

	// Positive LIFO: p = nil runs first, p = &S{} runs second -> 0 diags.
	var ok2 *S
	func() {
		defer func() { ok2 = &S{} }()
		defer func() { ok2 = nil }()
	}()
	_ = ok2.X

	// Positive: unconditional init defer registered before conditional killer runs LAST -> 0 diags.
	var ok3 *S
	func() {
		defer func() { ok3 = &S{} }()
		if cond {
			defer func() { ok3 = nil }()
		}
	}()
	_ = ok3.X

	// Positive: nested defer inside defer -> 0 diags.
	var ok4 *S
	func() {
		defer func() {
			defer func() { ok4 = &S{} }()
		}()
	}()
	_ = ok4.X

	// Positive: defer argument evaluated at registration time (non-nil q captured before q = nil) -> 0 diags.
	var ok5 *S
	func() {
		q := &S{}
		defer func(x *S) { ok5 = x }(q)
		q = nil
	}()
	_ = ok5.X

	// Negative LIFO: p = &S{} runs first, p = nil runs second -> NG001.
	var bad1 *S
	func() {
		defer func() { bad1 = nil }()
		defer func() { bad1 = &S{} }()
	}()
	_ = bad1.X // want "pointer \"bad1\" is used in this function but never nil-checked"

	// Negative: conditional defer -> NG001.
	var bad2 *S
	func() {
		if cond {
			defer func() { bad2 = &S{} }()
		}
	}()
	_ = bad2.X // want "pointer \"bad2\" is used in this function but never nil-checked"

	// Negative: early return before defer -> NG001.
	var bad3 *S
	func() {
		if cond {
			return
		}
		defer func() { bad3 = &S{} }()
	}()
	_ = bad3.X // want "pointer \"bad3\" is used in this function but never nil-checked"

	// Negative: conditional killer registered before unconditional init runs LAST -> NG001.
	var bad4 *S
	func() {
		if cond {
			defer func() { bad4 = nil }()
		}
		defer func() { bad4 = &S{} }()
	}()
	_ = bad4.X // want "pointer \"bad4\" is used in this function but never nil-checked"

	// Negative: defer argument evaluated at registration time (nil q captured before q = &S{}) -> NG001.
	var bad5 *S
	func() {
		var q *S
		defer func(x *S) { bad5 = x }(q)
		q = &S{}
	}()
	_ = bad5.X // want "pointer \"bad5\" is used in this function but never nil-checked"

	// Negative: recover defer active before risky() + later init defer -> NG001.
	var bad6 *S
	func() {
		defer func() { _ = recover() }()
		risky()
		defer func() { bad6 = &S{} }()
	}()
	_ = bad6.X // want "pointer \"bad6\" is used in this function but never nil-checked"

	// Negative: recover defer runs after panicking init defer -> NG001.
	var bad7 *S
	func() {
		defer func() { _ = recover() }()
		defer func() {
			if bad {
				panic("x")
			}
			bad7 = &S{}
		}()
	}()
	_ = bad7.X // want "pointer \"bad7\" is used in this function but never nil-checked"

	// Negative: goto reverses AST defer registration order so bad8 = nil runs LAST -> NG001.
	var bad8 *S
	func() {
		goto first
	second:
		defer func() { bad8 = &S{} }()
		return
	first:
		defer func() { bad8 = nil }()
		goto second
	}()
	_ = bad8.X // want "pointer \"bad8\" is used in this function but never nil-checked"

	// Depth cap termination: 6 nested defers must terminate cleanly and stay sound.
	var deep *S
	func() {
		defer func() {
			defer func() {
				defer func() {
					defer func() {
						defer func() {
							deep = &S{}
						}()
					}()
				}()
			}()
		}()
	}()
	_ = deep
}
`,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "rev15")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			wantCats := []string{
				// finding2MonotoneLoopAndControls (b1..b11)
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				// finding3UnderlyingTypeStarWrites (p1..p5)
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				CategoryIncompleteGuard,
				// finding4IIFELIFODefers (bad1..bad8)
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
				CategoryUnguardedPointer,
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}

	// Finding 1 Repro 1: default mode -> 0 diagnostics, strict mode -> NG001 on v.X.
	repro1Default := map[string]string{
		"repro1def/repro1def.go": `package repro1def

type S struct{ X int }

func fetch(_ string) (*S, error) { return &S{}, nil }

func cacheOrFetch(cache map[string]*S, k string) error {
	var err error
	v, ok := cache[k]
	if !ok {
		v, err = fetch(k)
	}
	if err != nil {
		return err
	}
	_ = v.X
	return nil
}
`,
	}
	repro1Strict := map[string]string{
		"repro1strict/repro1strict.go": `package repro1strict

type S struct{ X int }

func fetch(_ string) (*S, error) { return &S{}, nil }

func cacheOrFetch(cache map[string]*S, k string) error {
	var err error
	v, ok := cache[k]
	if !ok {
		v, err = fetch(k)
	}
	if err != nil {
		return err
	}
	_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	return nil
}
`,
	}
	t.Run("repro1_default", func(t *testing.T) {
		dir := writeTestFiles(t, repro1Default)
		results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: false}), "repro1def")
		if len(results) != 1 || len(results[0].Diagnostics) != 0 {
			t.Fatalf("default mode got diagnostics: %+v", results)
		}
	})
	t.Run("repro1_strict", func(t *testing.T) {
		dir := writeTestFiles(t, repro1Strict)
		results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), "repro1strict")
		if len(results) != 1 || len(results[0].Diagnostics) != 1 || results[0].Diagnostics[0].Category != CategoryUnguardedPointer {
			t.Fatalf("strict mode unexpected diagnostics: %+v", results)
		}
	})
}

func TestOpus56Rev16FinalFixes(t *testing.T) {
	files := map[string]string{
		"rev16/rev16.go": `package rev16

import (
	"context"
	"errors"
	"log"
	"sync"
	"time"
)

type S struct{ X int }
type Config struct{ X int }

type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func getPtr() *S          { return &S{} }
func resetInt(_ **S) int  { return 0 }
func useBoolInt(_ bool, _ int) {}
func useIntBool(_ int, _ bool) {}
func useTwoInt(_ int, _ int)   {}
func keepFnAddr(_ *func())     {}
func pkgSafeCleanup()          {}

var globalCleanup = func() {}

// --- Finding 1: Go spec left-to-right sequencing of &&/|| ---

func finding1SequencedLogicalSafe(p *S, flag, b bool) (bool, int) {
	if p == nil {
		return false, 0
	}
	useBoolInt(p.X > 0 && flag, resetInt(&p))

	p = &S{X: 1}
	useBoolInt(p.X > 0 || flag, resetInt(&p))

	p = &S{X: 1}
	ok1, _ := p.X > 0 && flag, resetInt(&p)
	_ = ok1

	p = &S{X: 1}
	ok2, _ := !(p.X > 0 && flag), resetInt(&p)
	_ = ok2

	p = &S{X: 1}
	ok3, _ := (p.X > 0 && flag) == b, resetInt(&p)
	_ = ok3

	p = &S{X: 1}
	if flag {
		return p.X > 0 || flag, resetInt(&p)
	}
	return p.X > 0 && flag, resetInt(&p)
}

func finding1NegativeControls(p *S, flag bool) (int, bool) {
	if p == nil {
		return 0, false
	}
	// Unsequenced plain deref still observes sibling kill -> NG004.
	useTwoInt(p.X, resetInt(&p)) // want "pointer \"p\" has a nil check that may not cover this use"

	// Call sequenced BEFORE && kills p before p.X -> NG004.
	p = &S{X: 1}
	useIntBool(resetInt(&p), p.X > 0 && flag) // want "pointer \"p\" has a nil check that may not cover this use"

	// Assignment call BEFORE && -> NG004.
	p = &S{X: 1}
	_, ok1 := resetInt(&p), p.X > 0 && flag // want "pointer \"p\" has a nil check that may not cover this use"
	_ = ok1

	// Bool link from && must still be cleared if sibling RHS mutates p -> NG004.
	p = getPtr()
	ok2, _ := p != nil && flag, resetInt(&p)
	if ok2 {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}

	// Return call BEFORE && -> NG004.
	p = &S{X: 1}
	return resetInt(&p), p.X > 0 && flag // want "pointer \"p\" has a nil check that may not cover this use"
}

// --- Finding 2: IIFE exit adopts priorNilCheck ---

func finding2IIFEPriorNilCheckLog(p *S) {
	func() {
		if p == nil {
			log.Print("nil")
		}
	}()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func finding2IIFEPriorNilCheckReturnAndReassign(p *S) {
	func() {
		if p == nil {
			return
		}
	}()
	p = getPtr()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func finding2IIFEPriorNilCheckPanicAndReassign(p *S) {
	func() {
		if p == nil {
			panic("x")
		}
	}()
	p = getPtr()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func finding2IIFEPriorNilCheckNestedAndDefer(p, q *S) {
	func() {
		func() {
			if p == nil {
				log.Print("nil")
			}
		}()
	}()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	func() {
		defer func() {
			if q == nil {
				log.Print("nil")
			}
		}()
	}()
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
}

func finding2IIFEPriorNilCheckOuterLoop(xs []int) {
	var p *S
	for range xs {
		p = getPtr()
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
		p = getPtr()
		func() {
			if p == nil {
				log.Print("nil")
			}
		}()
	}

	var q *S
	for range xs {
		q = getPtr()
		func() {
			if q == nil {
				log.Print("nil")
			}
		}()
	}
	_ = q.X // want "pointer \"q\" has a nil check that may not cover this use"
}

func finding2IIFEPanicGuardSafe(p *S) {
	func() {
		if p == nil {
			panic("x")
		}
	}()
	_ = p.X
}

// --- Finding 3: Closure errors.As non-nil writes ---

func finding3ClosureErrorsAsStoredAndGo(err error, q1, q2, q3 *MyErr) {
	var t1 *MyErr
	match1 := func() bool { return errors.As(err, &t1) }
	match1()
	if q1 != t1 {
		_ = q1.Msg // want "pointer \"q1\" is used in this function but never nil-checked"
	}

	var t2 *MyErr
	go func() { _ = errors.As(err, &t2) }()
	if q2 != t2 {
		_ = q2.Msg // want "pointer \"q2\" is used in this function but never nil-checked"
	}

	var t3 *MyErr
	outer3 := func() bool {
		inner3 := func() bool { return errors.As(err, &t3) }
		return inner3()
	}
	outer3()
	if q3 != t3 {
		_ = q3.Msg // want "pointer \"q3\" is used in this function but never nil-checked"
	}

	// Positive controls: nonNil proof on t must NOT be killed by closure errors.As.
	tOk1 := &MyErr{Msg: "ok"}
	matchOk1 := func() bool { return errors.As(err, &tOk1) }
	matchOk1()
	_ = tOk1.Msg

	tOk2 := &MyErr{Msg: "ok"}
	go func() { _ = errors.As(err, &tOk2) }()
	_ = tOk2.Msg
}

// --- Finding 4: deferCallMayRecover on context.CancelFunc & visible non-recovering func vars ---

func finding4DeferNonRecoveringSafe(parent context.Context, paramCancel context.CancelFunc, err error) {
	var cfg1 *Config
	func() {
		ctx, cancel := context.WithCancel(parent)
		_ = ctx
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg1 = &Config{}
	}()
	_ = cfg1.X

	var cfg2 *Config
	func() {
		ctx, cancel := context.WithTimeout(parent, time.Second)
		_ = ctx
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg2 = &Config{}
	}()
	_ = cfg2.X

	var cfg3 *Config
	func() {
		ctx, cancel := context.WithDeadline(parent, time.Now())
		_ = ctx
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg3 = &Config{}
	}()
	_ = cfg3.X

	var cfg4 *Config
	func() {
		ctx, cancel := context.WithCancelCause(parent)
		_ = ctx
		defer cancel(nil)
		if err != nil {
			panic(err)
		}
		cfg4 = &Config{}
	}()
	_ = cfg4.X

	var cfg5 *Config
	func() {
		var cancel func()
		_, cancel = context.WithCancel(parent)
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg5 = &Config{}
	}()
	_ = cfg5.X

	var cfg6 *Config
	func() {
		defer paramCancel()
		if err != nil {
			panic(err)
		}
		cfg6 = &Config{}
	}()
	_ = cfg6.X

	var cfg7 *Config
	func() {
		cleanup := func() { log.Print("done") }
		defer cleanup()
		if err != nil {
			panic(err)
		}
		cfg7 = &Config{}
	}()
	_ = cfg7.X

	var cfg8 *Config
	outerCleanup := func() { log.Print("done") }
	aliasCleanup := outerCleanup
	func() {
		defer aliasCleanup()
		if err != nil {
			panic(err)
		}
		cfg8 = &Config{}
	}()
	_ = cfg8.X

	var cfg9 *Config
	var mu sync.Mutex
	func() {
		mu.Lock()
		unlock := mu.Unlock
		safePkg := pkgSafeCleanup
		defer unlock()
		defer safePkg()
		if err != nil {
			panic(err)
		}
		cfg9 = &Config{}
	}()
	_ = cfg9.X
}

func finding4DeferRecoveringAndUnknownControls(fn func(), cond bool, err error) {
	var cfg1 *Config
	func() {
		recoverFn := func() { _ = recover() }
		defer recoverFn()
		if err != nil {
			panic(err)
		}
		cfg1 = &Config{}
	}()
	_ = cfg1.X // want "pointer \"cfg1\" is used in this function but never nil-checked"

	var cfg2 *Config
	func() {
		defer fn()
		if err != nil {
			panic(err)
		}
		cfg2 = &Config{}
	}()
	_ = cfg2.X // want "pointer \"cfg2\" is used in this function but never nil-checked"

	var cfg3 *Config
	func() {
		defer globalCleanup()
		if err != nil {
			panic(err)
		}
		cfg3 = &Config{}
	}()
	_ = cfg3.X // want "pointer \"cfg3\" is used in this function but never nil-checked"

	var cfg4 *Config
	func() {
		cleanup := func() { log.Print("done") }
		keepFnAddr(&cleanup)
		defer cleanup()
		if err != nil {
			panic(err)
		}
		cfg4 = &Config{}
	}()
	_ = cfg4.X // want "pointer \"cfg4\" is used in this function but never nil-checked"

	var cfg5 *Config
	func() {
		cleanup := func() { log.Print("done") }
		if cond {
			cleanup = fn
		}
		defer cleanup()
		if err != nil {
			panic(err)
		}
		cfg5 = &Config{}
	}()
	_ = cfg5.X // want "pointer \"cfg5\" is used in this function but never nil-checked"

	var cfg6 *Config
	outerFn := func() { log.Print("done") }
	swap := func() { outerFn = func() { _ = recover() } }
	swap()
	func() {
		defer outerFn()
		if err != nil {
			panic(err)
		}
		cfg6 = &Config{}
	}()
	_ = cfg6.X // want "pointer \"cfg6\" is used in this function but never nil-checked"

	var cfg7 *Config
	func() {
		var c context.CancelFunc = func() { _ = recover() }
		defer c()
		if err != nil {
			panic(err)
		}
		cfg7 = &Config{}
	}()
	_ = cfg7.X // want "pointer \"cfg7\" is used in this function but never nil-checked"

	var cfg8 *Config
	func() {
		var c context.CancelFunc = fn
		defer c()
		if err != nil {
			panic(err)
		}
		cfg8 = &Config{}
	}()
	_ = cfg8.X // want "pointer \"cfg8\" is used in this function but never nil-checked"

	var cfg9 *Config
	func() {
		defer context.CancelFunc(fn)()
		if err != nil {
			panic(err)
		}
		cfg9 = &Config{}
	}()
	_ = cfg9.X // want "pointer \"cfg9\" is used in this function but never nil-checked"
}
`,
	}
	wantCats := []string{
		// Finding 1 negative controls (5x NG004)
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		// Finding 2 (NG004 x5, outer loop NG001, outer loop exit NG004)
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryIncompleteGuard,
		CategoryUnguardedPointer,
		CategoryIncompleteGuard,
		// Finding 3 (q1, q2, q3 -> NG001)
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		// Finding 4 negative controls (cfg1..cfg9 -> NG001)
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
		CategoryUnguardedPointer,
	}
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, files)
			results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "rev16")
			if len(results) != 1 {
				t.Fatalf("strict=%v: got %d results, want 1", strict, len(results))
			}
			diags := results[0].Diagnostics
			if len(diags) != len(wantCats) {
				t.Fatalf("strict=%v: got %d diagnostics (%+v), want %d", strict, len(diags), diags, len(wantCats))
			}
			for i, d := range diags {
				if d.Category != wantCats[i] {
					t.Errorf("strict=%v diag[%d] %q category = %q, want %q", strict, i, d.Message, d.Category, wantCats[i])
				}
			}
		})
	}
}

func BenchmarkFlowNestedIIFEAndClosures(b *testing.B) {
	const src = `package benchpkg

import (
	"context"
	"errors"
	"sync"
)

type Node struct {
	Val  int
	Next *Node
}

type Handler struct {
	mu    sync.Mutex
	hooks []func()
	onEnd func()
}

func (h *Handler) Add(fn func()) {
	if h != nil {
		h.hooks = append(h.hooks, fn)
	}
}

func (h *Handler) Run() {
	if h == nil {
		return
	}
	for _, fn := range h.hooks {
		if fn != nil {
			fn()
		}
	}
	if h.onEnd != nil {
		h.onEnd()
	}
}

type BenchErr struct{ Msg string }

func (e *BenchErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func fetchNode(_ int) (*Node, error) { return &Node{Val: 1}, nil }
func maybeMutate(_ **Node)           {}

func nestedIIFEDepth4(parent context.Context, err error, cond bool) int {
	var a, b, c, d *Node
	cleanup := func() {}
	func() {
		ctx, cancel := context.WithCancel(parent)
		_ = ctx
		defer cancel()
		defer cleanup()
		if err != nil {
			panic(err)
		}
		a = &Node{Val: 1}
		func(x *Node) {
			defer func() {
				if b == nil {
					b = &Node{Val: 2}
				}
			}()
			c = x
			func() {
				if !cond {
					c = &Node{Val: 3}
				}
				func() {
					d = &Node{Val: 4}
					if d.Val > 0 {
						b = d
					}
				}()
			}()
		}(a)
	}()
	return a.Val + b.Val + c.Val + d.Val
}

func closureHeavyWorkflow(items []int, err error, cond bool) int {
	var p, q, r *Node
	h := &Handler{}
	alias := h
	var target *BenchErr
	match := func() bool { return errors.As(err, &target) }
	resetQ := func() { q = nil }
	setR := func() { r = &Node{Val: 7} }
	h.Add(resetQ)
	h.onEnd = setR

	total := 0
	for _, x := range items {
		n, ferr := fetchNode(x)
		if ferr != nil {
			continue
		}
		p = n
		q = &Node{Val: x}
		if cond {
			alias.Run()
		}
		if match() && target != nil {
			total += len(target.Msg)
		}
		if p != nil && q != nil && r != nil {
			total += p.Val + q.Val + r.Val
		}
	}
	if p != nil {
		pp := &p
		maybeMutate(pp)
		if p != nil {
			total += p.Val
		}
	}
	return total
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "bench.go", src, parser.ParseComments)
	if err != nil {
		b.Fatalf("parse bench src: %v", err)
	}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	pkg, err := (&types.Config{Importer: importer.Default()}).Check("benchpkg", fset, []*ast.File{file}, info)
	if err != nil {
		b.Fatalf("typecheck bench src: %v", err)
	}
	insp := inspector.New([]*ast.File{file})
	var firstDiags []analysis.Diagnostic
	a := NewAnalyzer(DefaultConfig())
	runOnce := func(collect bool) int {
		count := 0
		pass := &analysis.Pass{
			Analyzer:  a,
			Fset:      fset,
			Files:     []*ast.File{file},
			Pkg:       pkg,
			TypesInfo: info,
			ResultOf: map[*analysis.Analyzer]any{
				inspect.Analyzer: insp,
			},
			Report: func(d analysis.Diagnostic) {
				count++
				if collect {
					firstDiags = append(firstDiags, d)
				}
			},
		}
		if _, err := a.Run(pass); err != nil {
			b.Fatalf("Run: %v", err)
		}
		return count
	}
	if got := runOnce(true); got != 0 {
		b.Fatalf("expected 0 diagnostics on benchmark fixture, got %d: %+v", got, firstDiags)
	}
	b.ReportAllocs()
	b.ResetTimer()
	for range b.N {
		_ = runOnce(false)
	}
}
