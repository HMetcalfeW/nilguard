package analyzer

import (
	"go/token"
	"testing"
)

func TestSlotStateAndDowngradeLocalNil(t *testing.T) {
	t.Run("empty, default elem, clone, equal, and join laws", func(t *testing.T) {
		var empty SlotState
		if !empty.IsEmpty() {
			t.Fatal("zero SlotState should be empty")
		}
		def := DefaultElemSlotState()
		if def.IsEmpty() || def.LocalNilEv || !def.Unguarded.Has(OriginDefaultElement) || !def.Retained.Has(OriginDefaultElement) {
			t.Fatalf("unexpected DefaultElemSlotState: %+v", def)
		}

		a := SlotState{
			LocalNilEv: true,
			Unguarded:  OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, 10),
			Retained:   OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, 10),
		}
		b := SlotState{
			LocalNilEv: false,
			Unguarded:  OriginSetOf(OriginExportedParam, ExportedDepth0, 5),
			Retained:   NewOriginSet(OriginToken{Kind: OriginExportedParam, Depth: ExportedDepth0, AssignPos: 5}, OriginToken{Kind: OriginCallResult, Depth: ExportedDepthInf, AssignPos: 25}),
		}

		ab := a.Join(b)
		ba := b.Join(a)
		if !ab.Equal(ba) || ab != ba {
			t.Fatalf("SlotState.Join not commutative: %+v vs %+v", ab, ba)
		}
		if !ab.Join(ab).Equal(ab) {
			t.Fatal("SlotState.Join not idempotent")
		}
		if !empty.Join(a).Equal(a) || !a.Join(empty).Equal(a) {
			t.Fatal("empty SlotState not identity for Join")
		}
		lhs := a.Join(b).Join(def)
		rhs := a.Join(b.Join(def))
		if !lhs.Equal(rhs) {
			t.Fatalf("SlotState.Join not associative: %+v vs %+v", lhs, rhs)
		}

		cloned := ab.Clone()
		if !cloned.Equal(ab) {
			t.Fatal("SlotState.Clone not equal to original")
		}
		cloned.LocalNilEv = false
		if cloned.Equal(ab) || !ab.LocalNilEv {
			t.Fatal("mutating SlotState clone affected original")
		}
	})

	t.Run("DowngradeLocalNil strips literal/zero local origins while preserving boundary and Retained", func(t *testing.T) {
		origRetained := NewOriginSet(
			OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, AssignPos: 12},
			OriginToken{Kind: OriginZeroValueLocal, Depth: ExportedDepthInf, AssignPos: 8},
			OriginToken{Kind: OriginExportedSliceElem, Depth: ExportedDepth1, AssignPos: 4},
			OriginToken{Kind: OriginCallResult, Depth: ExportedDepthInf, AssignPos: 20},
		)
		s := SlotState{
			LocalNilEv: true,
			Unguarded:  origRetained,
			Retained:   origRetained,
		}
		got := DowngradeLocalNil(s)
		if got.LocalNilEv {
			t.Error("DowngradeLocalNil did not clear LocalNilEv")
		}
		if got.Unguarded.Has(OriginExplicitNilAssign) || got.Unguarded.Has(OriginZeroValueLocal) {
			t.Errorf("DowngradeLocalNil left literal/zero local origins in Unguarded: %+v", got.Unguarded.Tokens())
		}
		if !got.Unguarded.Has(OriginExportedSliceElem) || !got.Unguarded.Has(OriginCallResult) {
			t.Errorf("DowngradeLocalNil dropped exported or call-result origin: %+v", got.Unguarded.Tokens())
		}
		if !got.Retained.Equal(origRetained) {
			t.Errorf("DowngradeLocalNil modified Retained: got %+v, want %+v", got.Retained.Tokens(), origRetained.Tokens())
		}
		// Exported-boundary origin still reports in default mode even after local-nil downgrade.
		if !ShouldReportInMode(false, false, false, got.LocalNilEv, got.Unguarded) {
			t.Error("expected exported-boundary origin to remain reportable in default mode after DowngradeLocalNil")
		}
	})
}

func TestClosureWriteScopeAndContainerImprecision(t *testing.T) {
	t.Run("scope join, canonicalization, widening, and index resolution", func(t *testing.T) {
		var empty ClosureWriteScope
		if !empty.IsEmpty() {
			t.Fatal("zero ClosureWriteScope should be empty")
		}
		if empty.AppliesToIndex(0, true) || empty.AppliesToIndex(-1, false) || empty.CoversConstSlot(0) {
			t.Fatal("empty ClosureWriteScope should never apply")
		}
		if !empty.WidenToAll().IsEmpty() {
			t.Fatal("widening empty scope must remain empty")
		}

		s0 := ClosureWriteScope{SlotMask: 1 << 0}
		s2Nil := ClosureWriteScope{SlotMask: 1 << 2, WritesNil: true}
		merged := s0.Join(s2Nil)
		if merged.All || !merged.WritesNil || merged.SlotMask != ((1<<0)|(1<<2)) {
			t.Fatalf("unexpected finite scope join: %+v", merged)
		}
		if !merged.CoversConstSlot(0) || merged.CoversConstSlot(1) || !merged.CoversConstSlot(2) {
			t.Error("CoversConstSlot mismatch on finite scope")
		}
		if merged.CoversConstSlot(-1) || merged.CoversConstSlot(16) {
			t.Error("out-of-range CoversConstSlot on finite scope should be false")
		}
		// Non-constant index read MUST see container closure imprecision, while untouched constant slot 1 MUST NOT.
		if !merged.AppliesToIndex(0, true) || merged.AppliesToIndex(1, true) || !merged.AppliesToIndex(99, false) {
			t.Error("AppliesToIndex failed slot-isolation / wildcard semantics")
		}

		widened := merged.WidenToAll()
		if !widened.All || widened.SlotMask != 0 || !widened.WritesNil {
			t.Fatalf("unexpected WidenToAll: %+v", widened)
		}
		if !widened.CoversConstSlot(1) || !widened.CoversConstSlot(20) || !widened.AppliesToIndex(1, true) {
			t.Error("All == true scope must cover every slot")
		}

		// All absorbs finite SlotMask and Canonical zeroes dirty SlotMask.
		dirtyAll := ClosureWriteScope{All: true, SlotMask: 0x00FF}
		if dirtyAll.Canonical().SlotMask != 0 {
			t.Error("Canonical failed to clear SlotMask when All == true")
		}
		absorbed := s0.Join(dirtyAll)
		if !absorbed.All || absorbed.SlotMask != 0 {
			t.Fatalf("All did not absorb finite SlotMask cleanly: %+v", absorbed)
		}
	})

	t.Run("independent (ClosureWrite, Tier4) pair never shadows Tier 4 on untouched sibling slots", func(t *testing.T) {
		branchA := ContainerImprecision{
			ClosureWrite: ClosureImprecision{
				Present:       true,
				Line:          10,
				Pos:           100,
				ContainerDisp: "xs",
				Scope:         ClosureWriteScope{SlotMask: 1 << 0},
			},
		}
		branchB := ContainerImprecision{
			Tier4: Tier4Imprecision{
				Present:       true,
				Kind:          ContainerImprecisionMutatingCall,
				Line:          14,
				Pos:           140,
				ContainerDisp: "xs",
			},
		}

		joined := branchA.Join(branchB)
		if joined != branchB.Join(branchA) {
			t.Fatal("ContainerImprecision.Join is not commutative")
		}

		// Slot 0: covered by ClosureWrite -> Tier 3 wins over Tier 4.
		kind0, line0, disp0, ok0 := joined.ResolveForIndex(0, true)
		if !ok0 || kind0 != ContainerImprecisionClosureWrite || line0 != 10 || disp0 != "xs" {
			t.Errorf("slot 0 resolution = (%v, %d, %q, %v), want Tier 3 ClosureWrite@10", kind0, line0, disp0, ok0)
		}
		// Untouched constant sibling slot 1: NOT covered by ClosureWrite -> falls through to Branch B's Tier 4!
		kind1, line1, disp1, ok1 := joined.ResolveForIndex(1, true)
		if !ok1 || kind1 != ContainerImprecisionMutatingCall || line1 != 14 || disp1 != "xs" {
			t.Errorf("untouched slot 1 resolution = (%v, %d, %q, %v), want Tier 4 MutatingCall@14", kind1, line1, disp1, ok1)
		}
		// Non-constant index xs[i] / range: ClosureWrite applies -> Tier 3.
		kindVar, lineVar, _, okVar := joined.ResolveForIndex(-1, false)
		if !okVar || kindVar != ContainerImprecisionClosureWrite || lineVar != 10 {
			t.Errorf("non-const resolution = (%v, %d, %v), want Tier 3 ClosureWrite@10", kindVar, lineVar, okVar)
		}

		// Empty imprecision resolves to false.
		if k, l, d, ok := (ContainerImprecision{}).ResolveForIndex(0, true); ok || k != ContainerImprecisionNone || l != 0 || d != "" {
			t.Errorf("empty ContainerImprecision resolved unexpectedly: (%v, %d, %q, %v)", k, l, d, ok)
		}
	})

	t.Run("citation tie-breaking determinism across Pos, Line, Kind, and ContainerDisp", func(t *testing.T) {
		// Pos present beats missing Pos; smaller Pos wins; when Pos absent, positive smaller Line wins; then Kind, then ContainerDisp.
		cWithPos := ClosureImprecision{Present: true, Line: 20, Pos: 50, ContainerDisp: "b", Scope: ClosureWriteScope{SlotMask: 1}}
		cNoPos := ClosureImprecision{Present: true, Line: 5, Pos: token.NoPos, ContainerDisp: "a", Scope: ClosureWriteScope{SlotMask: 2}}
		if got := cNoPos.Join(cWithPos); got.Pos != 50 || got.SlotMaskCheck() != 3 {
			t.Errorf("expected valid Pos to win tie-break while unioning Scope: %+v", got)
		}
		cEarlierPos := ClosureImprecision{Present: true, Line: 25, Pos: 30, ContainerDisp: "z", Scope: ClosureWriteScope{SlotMask: 4}}
		if got := cWithPos.Join(cEarlierPos); got.Pos != 30 || got.Scope.SlotMask != 5 {
			t.Errorf("expected smaller Pos to win: %+v", got)
		}

		tZeroLine := Tier4Imprecision{Present: true, Kind: ContainerImprecisionMutatingCall, Line: 0, ContainerDisp: "xs"}
		tPosLine := Tier4Imprecision{Present: true, Kind: ContainerImprecisionMutatingCall, Line: 12, ContainerDisp: "xs"}
		if tZeroLine.Join(tPosLine).Line != 12 || tPosLine.Join(tZeroLine).Line != 12 {
			t.Error("positive line must win over non-positive line")
		}
		tLine9 := Tier4Imprecision{Present: true, Kind: ContainerImprecisionMutatingCall, Line: 9, ContainerDisp: "xs"}
		if tPosLine.Join(tLine9).Line != 9 {
			t.Error("earlier line must win")
		}
		tSameLineElem := Tier4Imprecision{Present: true, Kind: ContainerImprecisionElementWrite, Line: 9, ContainerDisp: "ys"}
		if tLine9.Join(tSameLineElem).Kind != ContainerImprecisionElementWrite {
			t.Error("smaller Kind enum must win on same Pos and Line")
		}
		tSameKindDispA := Tier4Imprecision{Present: true, Kind: ContainerImprecisionElementWrite, Line: 9, ContainerDisp: "as"}
		if tSameLineElem.Join(tSameKindDispA).ContainerDisp != "as" {
			t.Error("lexicographically earlier ContainerDisp must win final tie-break")
		}
		cDispA := ClosureImprecision{Present: true, Line: 8, ContainerDisp: "as", Scope: ClosureWriteScope{SlotMask: 1}}
		cDispB := ClosureImprecision{Present: true, Line: 8, ContainerDisp: "bs", Scope: ClosureWriteScope{SlotMask: 1}}
		if cDispB.Join(cDispA).ContainerDisp != "as" {
			t.Error("ClosureImprecision lexicographic ContainerDisp tie-break failed")
		}
	})
}

func (c ClosureImprecision) SlotMaskCheck() uint16 {
	return c.Scope.SlotMask
}

func TestContainerPolicyStateAndTriggers(t *testing.T) {
	zeroInitSet := OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, 10)
	explicitNilSet := OriginSetOf(OriginExplicitNilAssign, ExportedDepthInf, 12)
	callSet := OriginSetOf(OriginCallResult, ExportedDepthInf, 20)
	expSliceSet := OriginSetOf(OriginExportedSliceElem, ExportedDepth1, 4)
	expParamSet := OriginSetOf(OriginExportedParam, ExportedDepth0, 2)

	callSlot := SlotState{LocalNilEv: false, Unguarded: callSet, Retained: callSet}
	nilSlot := SlotState{LocalNilEv: true, Unguarded: explicitNilSet, Retained: explicitNilSet}
	expParamSlot := SlotState{LocalNilEv: false, Unguarded: expParamSet, Retained: expParamSet}

	t.Run("SlotAt per-slot isolation, SetConstSlot, UniversalFold, Clone, Equal, and Join", func(t *testing.T) {
		c := NewContainerPolicyState(OriginSet{})
		c.ElemInitNilEv = true
		c.ElemInitOrigins = zeroInitSet

		// Overwriting slot 0 with callSlot hides ElemInit* on slot 0 while keeping it on slot 1!
		c.SetConstSlot(0, callSlot)
		s0 := c.SlotAt(0)
		s1 := c.SlotAt(1)
		if s0.LocalNilEv || s0.Unguarded.Has(OriginZeroValueLocal) || !s0.Unguarded.Has(OriginCallResult) {
			t.Fatalf("slot 0 should be strongly replaced by callSlot: %+v", s0)
		}
		if !s1.LocalNilEv || !s1.Unguarded.Has(OriginZeroValueLocal) || s1.Unguarded.Has(OriginCallResult) {
			t.Fatalf("untouched slot 1 should keep zero-init without seeing slot 0: %+v", s1)
		}

		// Out-of-range SetConstSlot (>= 16) unions into ElemOverflow; out-of-range SlotAt reads EffectiveSlotState.
		c.SetConstSlot(17, expParamSlot)
		if !c.ElemOverflow.Unguarded.Has(OriginExportedParam) {
			t.Fatal("SetConstSlot(17) did not union into ElemOverflow")
		}
		eff := c.SlotAt(-1)
		if !eff.LocalNilEv || !eff.Unguarded.Has(OriginZeroValueLocal) || !eff.Unguarded.Has(OriginCallResult) || !eff.Unguarded.Has(OriginExportedParam) {
			t.Fatalf("SlotAt(-1) missing whole-container union: %+v", eff)
		}

		// Nil receiver safety on mutating methods.
		var nilContainer *ContainerPolicyState
		nilContainer.SetConstSlot(0, callSlot)
		nilContainer.UniversalFold()
		ApplyLoopExitTriggerA(nil, callSlot, true)
		ApplyFullCopyTriggerB(nil, c, true)
		ApplyOpaqueTargetTriggerC(nil, ContainerImprecisionMutatingCall, 1, "xs")
		ApplyCompleteOverwriteTriggerD(nil, false, OriginSet{})
		ApplyAllConstSlotsOverwritten(nil)
		ApplyClosureElemWriteTriggerE(nil, callSlot, 1, "xs", ClosureWriteScope{All: true})

		// Clone independence and canonical Equal.
		c.ClosureImprecision = ClosureImprecision{Present: true, Line: 11, ContainerDisp: "xs", Scope: ClosureWriteScope{SlotMask: 1 << 0}}
		cloned := c.Clone()
		if !cloned.Equal(c) || cloned.Imprecision() != c.Imprecision() {
			t.Fatal("ContainerPolicyState.Clone not equal to original")
		}
		cloned.SetConstSlot(1, callSlot)
		if cloned.Equal(c) || (c.ElemSlotSet&(1<<1)) != 0 {
			t.Fatal("mutating cloned ContainerPolicyState leaked to original")
		}

		// Join across branches where Branch A has no ElemInit* (getSlice()) and Branch B overwrote slot 0 on make([]*T, 2).
		cleanBranch := NewContainerPolicyState(OriginSet{})
		makeBranch := NewContainerPolicyState(OriginSet{})
		makeBranch.ElemInitNilEv = true
		makeBranch.ElemInitOrigins = zeroInitSet
		makeBranch.SetConstSlot(0, callSlot)

		merged1 := cleanBranch.Join(makeBranch)
		merged2 := makeBranch.Join(cleanBranch)
		if !merged1.Equal(merged2) {
			t.Fatal("ContainerPolicyState.Join not commutative")
		}
		if merged1.SlotAt(0).LocalNilEv || merged1.SlotAt(0).Unguarded.Has(OriginZeroValueLocal) {
			t.Errorf("slot 0 had no zero-init on either branch, got: %+v", merged1.SlotAt(0))
		}
		if !merged1.SlotAt(1).LocalNilEv || !merged1.SlotAt(1).Unguarded.Has(OriginZeroValueLocal) {
			t.Errorf("slot 1 must retain zero-init from makeBranch, got: %+v", merged1.SlotAt(1))
		}

		// Join across two branches BOTH carrying ElemInit*, only one overwriting slot 0 -> slot 0 still zero-init!
		untouchedMake := NewContainerPolicyState(OriginSet{})
		untouchedMake.ElemInitNilEv = true
		untouchedMake.ElemInitOrigins = zeroInitSet
		bothInitJoin := makeBranch.Join(untouchedMake)
		if !bothInitJoin.SlotAt(0).LocalNilEv || !bothInitJoin.SlotAt(0).Unguarded.Has(OriginZeroValueLocal) {
			t.Fatal("partial overwrite across two make([]*T, 2) branches must retain zero-init on slot 0")
		}
		// Clean-with-clean join.
		if !cleanBranch.Join(cleanBranch).Equal(cleanBranch) {
			t.Fatal("clean Join not idempotent")
		}

		// UniversalFold folds ElemSlots into ElemOverflow, zeroes ElemSlots/ElemSlotSet, and widens finite ClosureWriteScope to All.
		c.UniversalFold()
		if c.ElemSlotSet != 0 || !c.ElemSlots[0].IsEmpty() {
			t.Fatal("UniversalFold did not clear ElemSlots and ElemSlotSet")
		}
		if !c.ElemOverflow.Unguarded.Has(OriginCallResult) {
			t.Fatal("UniversalFold did not fold slot 0 into ElemOverflow")
		}
		if !c.ClosureImprecision.Scope.All || c.ClosureImprecision.Scope.SlotMask != 0 {
			t.Fatalf("UniversalFold did not widen ClosureImprecision.Scope to All: %+v", c.ClosureImprecision.Scope)
		}
	})

	t.Run("Trigger (a): populated loop exit downgrades pre-trigger zero/nil and unions loopBodyWritten", func(t *testing.T) {
		// Zero-value ContainerPolicyState normalizes ElemOverflow to DefaultElemSlotState.
		var zeroState ContainerPolicyState
		ApplyLoopExitTriggerA(&zeroState, SlotState{}, false)
		if !zeroState.ElemOverflow.Unguarded.Has(OriginDefaultElement) || !zeroState.ElemOverflow.Retained.Has(OriginDefaultElement) {
			t.Fatalf("zero ContainerPolicyState did not seed OriginDefaultElement: %+v", zeroState.ElemOverflow)
		}
		c := NewContainerPolicyState(OriginSet{})
		c.SetConstSlot(0, nilSlot)
		c.SetConstSlot(1, nilSlot)
		ApplyLoopExitTriggerA(&c, SlotState{}, false)
		if c.SlotAt(0).LocalNilEv || c.EffectiveSlotState().LocalNilEv || c.EffectiveSlotState().Unguarded.Has(OriginExplicitNilAssign) {
			t.Fatalf("Trigger (a) did not downgrade pre-existing literal nil: %+v", c.EffectiveSlotState())
		}

		// In-loop unproven zero-init write preserved via loopBodyWritten (F2-16).
		c2 := NewContainerPolicyState(OriginSet{})
		c2.ElemInitNilEv = true
		c2.ElemInitOrigins = zeroInitSet
		unprovenBody := SlotState{LocalNilEv: true, Unguarded: zeroInitSet, Retained: zeroInitSet}
		ApplyLoopExitTriggerA(&c2, unprovenBody, true)
		if !c2.EffectiveSlotState().LocalNilEv || !c2.EffectiveSlotState().Unguarded.Has(OriginZeroValueLocal) {
			t.Fatalf("Trigger (a) failed to preserve loopBodyWritten local nil-evidence: %+v", c2.EffectiveSlotState())
		}

		// Exported slice parameter preserves exported-boundary origin across Trigger (a).
		cExp := NewContainerPolicyState(expSliceSet)
		ApplyLoopExitTriggerA(&cExp, callSlot, true)
		if !cExp.EffectiveSlotState().Unguarded.HasExportedBoundary() {
			t.Fatal("Trigger (a) waived exported-boundary origin")
		}
	})

	t.Run("Trigger (b): exact-header copy downgrades pre-trigger local nil while partial copy preserves it", func(t *testing.T) {
		cleanSrc := NewContainerPolicyState(OriginSet{})
		cleanSrc.SetConstSlot(0, callSlot)

		// Exact header: copy(dst, cleanSrc) downgrades make([]*T, 2) zero-init -> default: 0!
		exactDst := NewContainerPolicyState(OriginSet{})
		exactDst.ElemInitNilEv = true
		exactDst.ElemInitOrigins = zeroInitSet
		ApplyFullCopyTriggerB(&exactDst, cleanSrc, true)
		if exactDst.SlotAt(1).LocalNilEv || exactDst.EffectiveSlotState().Unguarded.Has(OriginZeroValueLocal) {
			t.Fatalf("exact copy(dst, src) failed to downgrade pre-trigger zero-init: %+v", exactDst.EffectiveSlotState())
		}
		if !exactDst.EffectiveSlotState().Unguarded.Has(OriginCallResult) {
			t.Fatal("exact copy(dst, src) did not union src origins")
		}

		// Exact header with nil-carrying src: copy(dst, nilSrc) propagates nil-evidence from src!
		nilSrc := NewContainerPolicyState(OriginSet{})
		nilSrc.SetConstSlot(0, nilSlot)
		exactNilDst := NewContainerPolicyState(OriginSet{})
		exactNilDst.ElemInitNilEv = true
		exactNilDst.ElemInitOrigins = zeroInitSet
		ApplyFullCopyTriggerB(&exactNilDst, nilSrc, true)
		if !exactNilDst.EffectiveSlotState().LocalNilEv || !exactNilDst.EffectiveSlotState().Unguarded.Has(OriginExplicitNilAssign) {
			t.Fatalf("exact copy from nilSrc failed to union nil-evidence: %+v", exactNilDst.EffectiveSlotState())
		}

		// Partial / derivedBacking copy(xs[:1], cleanSrc): MUST preserve untouched xs[1] zero-init (POL-07 / F2-16)!
		partialDst := NewContainerPolicyState(OriginSet{})
		partialDst.ElemInitNilEv = true
		partialDst.ElemInitOrigins = zeroInitSet
		ApplyFullCopyTriggerB(&partialDst, cleanSrc, false)
		if !partialDst.SlotAt(1).LocalNilEv || !partialDst.SlotAt(1).Unguarded.Has(OriginZeroValueLocal) {
			t.Fatalf("partial copy(xs[:1], src) wrongly downgraded untouched ElemInit*: %+v", partialDst.SlotAt(1))
		}
	})

	t.Run("Trigger (c): Row 4a/4b/Row-3 &xs UniversalFold + downgrade + Tier 4 imprecision", func(t *testing.T) {
		c := NewContainerPolicyState(expSliceSet)
		c.ElemInitNilEv = true
		c.ElemInitOrigins = zeroInitSet
		c.SetConstSlot(0, nilSlot)
		c.SetConstSlot(1, callSlot)

		// Pass ContainerImprecisionNone to also verify default fallback to MutatingCall.
		ApplyOpaqueTargetTriggerC(&c, ContainerImprecisionNone, 27, "items")
		eff := c.EffectiveSlotState()
		if eff.LocalNilEv || eff.Unguarded.Has(OriginExplicitNilAssign) || eff.Unguarded.Has(OriginZeroValueLocal) {
			t.Fatalf("Trigger (c) did not downgrade pre-trigger local nil-evidence: %+v", eff)
		}
		if !eff.Unguarded.Has(OriginExportedSliceElem) || !eff.Unguarded.Has(OriginCallResult) {
			t.Fatalf("Trigger (c) lost exported-boundary or folded slot origins: %+v", eff.Unguarded.Tokens())
		}
		kind, line, disp, ok := c.Imprecision().ResolveForIndex(0, true)
		if !ok || kind != ContainerImprecisionMutatingCall || line != 27 || disp != "items" {
			t.Fatalf("Trigger (c) imprecision = (%v, %d, %q, %v), want MutatingCall@27", kind, line, disp, ok)
		}
	})

	t.Run("Trigger (d): complete overwrite and all-const-slots overwrite NEVER re-seed exported origin", func(t *testing.T) {
		// Exported slice parameter overwritten by empty reslice / literal / make.
		c := NewContainerPolicyState(expSliceSet)
		c.SetConstSlot(0, expParamSlot)
		c.Tier4Imprecision = Tier4Imprecision{Present: true, Kind: ContainerImprecisionMutatingCall, Line: 9, ContainerDisp: "items"}
		c.ClosureImprecision = ClosureImprecision{Present: true, Line: 10, ContainerDisp: "items", Scope: ClosureWriteScope{All: true}}

		ApplyCompleteOverwriteTriggerD(&c, false, OriginSet{})
		if c.EffectiveSlotState().Unguarded.HasExportedBoundary() || c.EffectiveSlotState().LocalNilEv {
			t.Fatalf("Trigger (d) re-seeded or leaked exported origin: %+v", c.EffectiveSlotState())
		}
		if _, _, _, ok := c.Imprecision().ResolveForIndex(0, true); ok {
			t.Fatal("Trigger (d) did not clear container imprecision")
		}

		// Overwrite with make([]*T, n) zero-init origins.
		ApplyCompleteOverwriteTriggerD(&c, true, zeroInitSet)
		if !c.SlotAt(0).LocalNilEv || !c.SlotAt(0).Unguarded.Has(OriginZeroValueLocal) || c.SlotAt(0).Unguarded.HasExportedBoundary() {
			t.Fatalf("Trigger (d) make([]*T, n) state mismatch: %+v", c.SlotAt(0))
		}

		// Slot-by-slot complete overwrite on exported [2]*T (`xs[0] = getVal(); xs[1] = getVal()`, F2-16):
		// resets ElemOverflow to {OriginDefaultElement} WITHOUT re-seeding exported-boundary origin while keeping ElemSlots!
		arr := NewContainerPolicyState(OriginSetOf(OriginExportedArrayElem, ExportedDepth1, 3))
		arr.SetConstSlot(0, callSlot)
		arr.SetConstSlot(1, callSlot)
		ApplyAllConstSlotsOverwritten(&arr)
		if arr.EffectiveSlotState().Unguarded.HasExportedBoundary() {
			t.Fatalf("ApplyAllConstSlotsOverwritten failed to clear exported overflow origin: %+v", arr.EffectiveSlotState())
		}
		top, ok := arr.EffectiveSlotState().Unguarded.HighestPrecedence()
		if !ok || top.Kind != OriginCallResult {
			t.Fatalf("expected OriginCallResult after complete slot overwrite, got (%+v, %v)", top, ok)
		}
	})

	t.Run("Trigger (e): constant-slot vs whole-container closure element writes (F2-20)", func(t *testing.T) {
		// 1. Exact constant-index non-nil closure write: `xs := make([]*T, 2); go func() { xs[0] = &T{} }()`
		// Slot 0 downgraded (default: 0, -strict: Tier 3); untouched sibling slot 1 keeps zero-init & plain Tier 12!
		c := NewContainerPolicyState(OriginSet{})
		c.ElemInitNilEv = true
		c.ElemInitOrigins = zeroInitSet
		ApplyClosureElemWriteTriggerE(&c, SlotState{}, 18, "xs", ClosureWriteScope{SlotMask: 1 << 0})

		s0 := c.SlotAt(0)
		s1 := c.SlotAt(1)
		if s0.LocalNilEv || s0.Unguarded.Has(OriginZeroValueLocal) {
			t.Fatalf("slot 0 should be downgraded by go func() { xs[0] = &T{} }(), got %+v", s0)
		}
		if !s1.LocalNilEv || !s1.Unguarded.Has(OriginZeroValueLocal) {
			t.Fatalf("untouched sibling slot 1 must keep zero-initialized local nil-evidence, got %+v", s1)
		}
		if k, l, _, ok := c.Imprecision().ResolveForIndex(0, true); !ok || k != ContainerImprecisionClosureWrite || l != 18 {
			t.Errorf("slot 0 should carry Tier 3 ClosureWrite@18, got (%v, %d, %v)", k, l, ok)
		}
		if k, _, _, ok := c.Imprecision().ResolveForIndex(1, true); ok {
			t.Errorf("untouched sibling slot 1 MUST NOT carry false Tier 3 closure claim, got %v", k)
		}

		// 2. Exact constant-index literal-nil closure write: `go func() { xs[0] = nil }()`
		cConstNil := NewContainerPolicyState(OriginSet{})
		ApplyClosureElemWriteTriggerE(&cConstNil, SlotState{}, 21, "xs", ClosureWriteScope{SlotMask: 1 << 0, WritesNil: true})
		if !cConstNil.SlotAt(0).LocalNilEv || !cConstNil.SlotAt(0).Unguarded.Has(OriginExplicitNilAssign) {
			t.Fatalf("const-slot literal-nil closure write missing explicit nil on slot 0: %+v", cConstNil.SlotAt(0))
		}
		if cConstNil.SlotAt(1).LocalNilEv {
			t.Fatalf("const-slot literal-nil closure write leaked to sibling slot 1: %+v", cConstNil.SlotAt(1))
		}

		// 3. Non-constant errgroup fan-out: `xs := make([]*T, n); g.Go(func() error { xs[i] = load(i); return nil })`
		cFanOut := NewContainerPolicyState(OriginSet{})
		cFanOut.ElemInitNilEv = true
		cFanOut.ElemInitOrigins = zeroInitSet
		ApplyClosureElemWriteTriggerE(&cFanOut, callSlot, 30, "xs", ClosureWriteScope{})
		if cFanOut.EffectiveSlotState().LocalNilEv || !cFanOut.EffectiveSlotState().Unguarded.Has(OriginCallResult) {
			t.Fatalf("errgroup fan-out failed to downgrade zero-init and union call result: %+v", cFanOut.EffectiveSlotState())
		}
		if !cFanOut.ClosureImprecision.Scope.All {
			t.Fatal("non-constant closure write must set ClosureWriteScope.All = true")
		}
		if k, l, _, ok := cFanOut.Imprecision().ResolveForIndex(1, true); !ok || k != ContainerImprecisionClosureWrite || l != 30 {
			t.Errorf("whole-container closure write must apply to slot 1: (%v, %d, %v)", k, l, ok)
		}

		// 4. Non-constant literal-nil closure write: `g.Go(func() error { xs[i] = nil; return nil })`
		cFanNil := NewContainerPolicyState(OriginSet{})
		ApplyClosureElemWriteTriggerE(&cFanNil, nilSlot, 35, "xs", ClosureWriteScope{All: true, WritesNil: true})
		if !cFanNil.EffectiveSlotState().LocalNilEv || !cFanNil.EffectiveSlotState().Unguarded.Has(OriginExplicitNilAssign) {
			t.Fatalf("non-const literal-nil closure write failed to union explicit nil: %+v", cFanNil.EffectiveSlotState())
		}
	})
}

func TestApplyIndirectDowngrade(t *testing.T) {
	zeroLocal := SlotState{
		LocalNilEv: true,
		Unguarded:  OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, 15),
		Retained:   OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, 15),
	}
	mapLookup := SlotState{
		LocalNilEv: true,
		Unguarded:  OriginSetOf(OriginMapLookup, ExportedDepthInf, 20),
		Retained:   OriginSetOf(OriginMapLookup, ExportedDepthInf, 20),
	}
	explicitPkgNil := SlotState{
		LocalNilEv: true,
		Unguarded:  NewOriginSet(OriginToken{Kind: OriginPackageVar, Depth: ExportedDepthInf, AssignPos: 5}, OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, AssignPos: 9}),
		Retained:   NewOriginSet(OriginToken{Kind: OriginPackageVar, Depth: ExportedDepthInf, AssignPos: 5}, OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, AssignPos: 9}),
	}
	exportedWithNil := SlotState{
		LocalNilEv: true,
		Unguarded:  NewOriginSet(OriginToken{Kind: OriginExportedParam, Depth: ExportedDepth0, AssignPos: 2}, OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, AssignPos: 14}),
		Retained:   NewOriginSet(OriginToken{Kind: OriginExportedParam, Depth: ExportedDepth0, AssignPos: 2}, OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, AssignPos: 14}),
	}
	structField := SlotState{
		LocalNilEv: true,
		Unguarded:  OriginSetOf(OriginStructField, ExportedDepthInf, 18),
		Retained:   OriginSetOf(OriginStructField, ExportedDepthInf, 18),
	}

	t.Run("preserves inherent map-lookup nil-evidence", func(t *testing.T) {
		got := ApplyIndirectDowngrade(mapLookup, true, false)
		if !got.Equal(mapLookup) || !got.LocalNilEv {
			t.Fatalf("inherent m[k] lookup nil-evidence must NEVER downgrade: %+v", got)
		}
	})

	t.Run("preserves explicit = nil package-var nil-evidence", func(t *testing.T) {
		got := ApplyIndirectDowngrade(explicitPkgNil, false, true)
		if !got.Equal(explicitPkgNil) || !got.LocalNilEv {
			t.Fatalf("explicit = nil package-var evidence must NEVER downgrade: %+v", got)
		}
	})

	t.Run("downgrades zero-init local to default-trusted local variable (POL-07)", func(t *testing.T) {
		got := ApplyIndirectDowngrade(zeroLocal, false, false)
		if got.LocalNilEv {
			t.Fatal("expected LocalNilEv == false after ApplyIndirectDowngrade")
		}
		if ShouldReportInMode(false, false, false, got.LocalNilEv, got.Unguarded) {
			t.Error("downgraded local variable must NOT report in default mode")
		}
		if !ShouldReportInMode(true, false, false, got.LocalNilEv, got.Unguarded) {
			t.Error("downgraded local variable MUST report in -strict mode")
		}
		top, ok := got.Unguarded.HighestPrecedence()
		if !ok || top.Kind != OriginLocalVar || top.AssignPos != 15 {
			t.Fatalf("expected non-empty OriginLocalVar@15 in -strict, got (%+v, %v)", top, ok)
		}
		// Idempotence.
		if !ApplyIndirectDowngrade(got, false, false).Equal(got) {
			t.Fatal("ApplyIndirectDowngrade is not idempotent")
		}
	})

	t.Run("preserves exported-boundary origin and selects exported parameter over downgraded literal nil", func(t *testing.T) {
		got := ApplyIndirectDowngrade(exportedWithNil, false, false)
		if got.LocalNilEv {
			t.Fatal("expected LocalNilEv cleared")
		}
		if !got.Unguarded.HasExportedBoundary() {
			t.Fatal("ApplyIndirectDowngrade waived exported-boundary origin")
		}
		if !ShouldReportInMode(false, false, false, got.LocalNilEv, got.Unguarded) {
			t.Error("exported-boundary target must still report in default mode after mutate(&p)")
		}
		top, ok := got.Unguarded.HighestPrecedence()
		if !ok || top.Kind != OriginExportedParam {
			t.Fatalf("expected OriginExportedParam to win after downgrading literal nil, got (%+v, %v)", top, ok)
		}
	})

	t.Run("preserves non-literal struct field origin and distributes over Join (monotone homomorphism)", func(t *testing.T) {
		gotField := ApplyIndirectDowngrade(structField, false, false)
		if gotField.LocalNilEv || !gotField.Unguarded.Equal(structField.Unguarded) {
			t.Fatalf("unexpected structField downgrade: %+v", gotField)
		}
		// Distributivity: f(A Join B) == f(A) Join f(B).
		lhs := ApplyIndirectDowngrade(zeroLocal.Join(exportedWithNil), false, false)
		rhs := ApplyIndirectDowngrade(zeroLocal, false, false).Join(ApplyIndirectDowngrade(exportedWithNil, false, false))
		if !lhs.Equal(rhs) {
			t.Fatalf("ApplyIndirectDowngrade is not distributive/monotone: %+v vs %+v", lhs, rhs)
		}
	})
}
