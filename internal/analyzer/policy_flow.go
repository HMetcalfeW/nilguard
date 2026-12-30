package analyzer

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/cfg"
)

// 6-bit check-history record per [R-JOIN]:
//   - Valid bits represent active non-invalidated prior checks (injecting
//     check-based local nil-evidence in both modes for NG004).
//   - Inval bits represent prior checks invalidated by a subsequent write or
//     opaque mutation (reporting NG004 in -strict without injecting default-mode
//     local nil-evidence unless concrete LocalNilEv or an exported-boundary
//     origin is also active).
//   - Masked bits preserve loop-internal back-edge checks across loop headers
//     and restore them on loop exit.
const (
	chkDirectValid uint8 = 1 << iota
	chkDirectInval
	chkTransValid
	chkTransInval
	chkMaskedValid
	chkMaskedInval

	chkActiveMask = chkDirectValid | chkDirectInval | chkTransValid | chkTransInval
	chkValidMask  = chkDirectValid | chkTransValid
)

// loopPopSite describes a qualifying element-populating operation inside a
// natural loop body for [R-COPY] Trigger (a) (populatedSliceElements(H)).
type loopPopSite struct {
	container canonPath
	pos       token.Pos
	line      int
	kind      ContainerImprecisionKind
	rhsExprs  []ast.Expr
	isClosure bool
}

// pathPolicyState holds Phase-2 provenance, local nil-evidence, 6-bit check
// history, reaching-definition diversity, and active [R-MSG] tier metadata for
// a single interned pathID. Every field is a pure value type so cloning is a
// struct copy and equality is deterministic.
type pathPolicyState struct {
	slot             SlotState
	hasSlot          bool
	exportedDepth    ExportedDepth
	hasExportedDepth bool
	exportedRoot     string
	isRangeRead      bool
	isPtrIndirection bool

	checkBits  uint8
	checkLine  int
	defPos     token.Pos
	hasMultiRD bool

	tier                     DiagTier
	writePos                 token.Pos
	writeLine                int
	tier4Sel                 Tier4Selector
	tier3Sub                 Tier3SubKind
	tier5Sub                 Tier5SubKind
	tier5Paired              bool
	tier6Sub                 Tier6SubKind
	prefixBase               string
	containerDisp            string
	companionName            string
	sourceExpr               string
	sourceLine               int
	tier1Sub                 Tier1SubKind
	tier1Reason              Tier1CopyReasonKind
	fieldAssignedBeforeAlias bool
	carriedCheckLine         int
	isCarriedEnclosingCheck  bool
	carriedFallThroughCond   Tier5SubKind
	preCaptureRetained       OriginSet
	okCompanion              types.Object
}

func (p pathPolicyState) isEmpty() bool {
	return p == (pathPolicyState{})
}

func (p pathPolicyState) equal(other pathPolicyState) bool {
	return p == other
}

func (p pathPolicyState) hasPriorCheck() bool {
	return p.checkBits&chkActiveMask != 0
}

func (p pathPolicyState) isCheckInvalidated() bool {
	return p.hasPriorCheck() && (p.checkBits&chkValidMask) == 0
}

func (p *pathPolicyState) clearActiveTier() {
	p.tier = TierAuto
	p.writePos = token.NoPos
	p.writeLine = 0
	p.tier4Sel = 0
	p.tier3Sub = Tier3SubAuto
	p.tier5Sub = Tier5SubAuto
	p.tier5Paired = false
	p.tier6Sub = Tier6SubAuto
	p.prefixBase = ""
	p.containerDisp = ""
	p.companionName = ""
	p.sourceExpr = ""
	p.sourceLine = 0
	p.tier1Sub = Tier1SubDefault
	p.tier1Reason = Tier1ReasonPriorCheck
	p.carriedCheckLine = 0
	p.isCarriedEnclosingCheck = false
	p.carriedFallThroughCond = Tier5SubAuto
}

// pathPolicyMap stores immutable *pathPolicyState entries keyed by pathID so
// cloning flowState copies only 8-byte pointers and unchanged entries share
// storage across CFG edges and fixpoint iterations.
type pathPolicyMap map[pathID]*pathPolicyState

func clonePathPolicyMap(m pathPolicyMap) pathPolicyMap {
	if len(m) == 0 {
		return nil
	}
	out := make(pathPolicyMap, len(m))
	for k, v := range m {
		if v != nil && !v.isEmpty() {
			out[k] = v
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func pathPolicyMapsEqual(a, b pathPolicyMap) bool {
	if len(a) != len(b) {
		return false
	}
	for k, vA := range a {
		vB, ok := b[k]
		if !ok {
			return false
		}
		if vA == vB {
			continue
		}
		if vA == nil || vB == nil || !vA.equal(*vB) {
			return false
		}
	}
	return true
}

func minPos(a, b token.Pos) token.Pos {
	if a > token.NoPos && b > token.NoPos {
		if a < b {
			return a
		}
		return b
	}
	if a > token.NoPos {
		return a
	}
	return b
}

func minPosLine(a, b int) int {
	if a > 0 && b > 0 {
		if a < b {
			return a
		}
		return b
	}
	if a > 0 {
		return a
	}
	return b
}

func minNonEmptyStr(a, b string) string {
	if a != "" && b != "" {
		if a < b {
			return a
		}
		return b
	}
	if a != "" {
		return a
	}
	return b
}

func normalizeEdgeTierForMerge(e pathPolicyState, otherNonNil, outKnownNil bool) pathPolicyState {
	switch e.tier {
	case Tier5BranchOrFallThrough:
		switch e.tier5Sub {
		case Tier5SubProvenNil, Tier5SubCallKilledNil:
			if !outKnownNil {
				if otherNonNil {
					e.tier5Sub = Tier5SubNilFallThrough
					e.tier5Paired = true
				} else if e.tier5Sub == Tier5SubProvenNil {
					// Partial-path knownNil merged with unproven path: drops unhedged proven-nil.
					if e.hasMultiRD {
						e.clearActiveTier()
						e.tier = Tier8BranchMerge
					} else {
						e.clearActiveTier()
					}
				}
			}
		case Tier5SubDirectErrNotNil:
			if otherNonNil {
				e.tier5Sub = Tier5SubErrNotNilFallThrough
				e.tier5Paired = true
			}
		case Tier5SubNilFallThrough, Tier5SubErrNotNilFallThrough, Tier5SubNotOkFallThrough, Tier5SubNotErrorsAsFallThrough:
			if otherNonNil && e.tier5Paired {
				e.clearActiveTier()
				e.tier = Tier8BranchMerge
			} else if otherNonNil {
				e.tier5Paired = true
			}
		}
	case Tier7DirectInvalidation:
		if otherNonNil {
			e.clearActiveTier()
			e.tier = Tier8BranchMerge
		}
	}
	return e
}

func diagTierBeats(a, b pathPolicyState) bool {
	if a.tier == TierAuto {
		return false
	}
	if b.tier == TierAuto {
		return true
	}
	if a.tier != b.tier {
		return a.tier < b.tier
	}
	switch a.tier {
	case Tier3ClosureImprecision:
		if a.tier3Sub != b.tier3Sub && a.tier3Sub != Tier3SubAuto && b.tier3Sub != Tier3SubAuto {
			return a.tier3Sub < b.tier3Sub
		}
	case Tier5BranchOrFallThrough:
		if a.tier5Sub != b.tier5Sub && a.tier5Sub != Tier5SubAuto && b.tier5Sub != Tier5SubAuto {
			return a.tier5Sub < b.tier5Sub
		}
	case Tier6PrefixOrErrorsAs:
		if a.tier6Sub != b.tier6Sub && a.tier6Sub != Tier6SubAuto && b.tier6Sub != Tier6SubAuto {
			return a.tier6Sub < b.tier6Sub
		}
	}
	if a.writePos > token.NoPos && b.writePos > token.NoPos && a.writePos != b.writePos {
		return a.writePos < b.writePos
	}
	if a.writeLine > 0 && b.writeLine > 0 && a.writeLine != b.writeLine {
		return a.writeLine < b.writeLine
	}
	if (a.writeLine > 0) != (b.writeLine > 0) {
		return a.writeLine > 0
	}
	return a.prefixBase < b.prefixBase || a.containerDisp < b.containerDisp || a.sourceExpr < b.sourceExpr
}

func mergeDiagTierMeta(dst *pathPolicyState, win pathPolicyState) {
	dst.tier = win.tier
	dst.writePos = win.writePos
	dst.writeLine = win.writeLine
	dst.tier4Sel = win.tier4Sel
	dst.tier3Sub = win.tier3Sub
	dst.tier5Sub = win.tier5Sub
	dst.tier5Paired = win.tier5Paired
	dst.tier6Sub = win.tier6Sub
	dst.prefixBase = win.prefixBase
	dst.containerDisp = win.containerDisp
	dst.companionName = win.companionName
	dst.sourceExpr = win.sourceExpr
	dst.sourceLine = win.sourceLine
	dst.tier1Sub = win.tier1Sub
	dst.tier1Reason = win.tier1Reason
	dst.carriedCheckLine = win.carriedCheckLine
	dst.isCarriedEnclosingCheck = win.isCarriedEnclosingCheck
	dst.carriedFallThroughCond = win.carriedFallThroughCond
}

// meetPathPolicyStates implements [R-JOIN]'s monotone semilattice join for
// Phase-2 origin, local-nil-evidence, 6-bit check history, reaching-definition
// diversity, and [R-MSG] diagnostic tier state.
func meetPathPolicyStates(a, b pathPolicyState, aNonNil, bNonNil, aKnownNil, bKnownNil bool) pathPolicyState {
	var out pathPolicyState
	outKnownNil := aKnownNil && bKnownNil

	// 1. Retained origins join across ALL reachable incoming edges; LocalNilEv and
	// Unguarded join strictly across unproven (!nonNil) incoming edges ([R-JOIN]).
	ret := JoinOriginSets(a.slot.Retained, b.slot.Retained)
	var nilEv bool
	var ung OriginSet
	switch {
	case aNonNil && bNonNil:
		nilEv = false
		ung = OriginSet{}
	case aNonNil && !bNonNil:
		nilEv = b.slot.LocalNilEv
		ung = b.slot.Unguarded
	case !aNonNil && bNonNil:
		nilEv = a.slot.LocalNilEv
		ung = a.slot.Unguarded
	default:
		nilEv = a.slot.LocalNilEv || b.slot.LocalNilEv
		ung = JoinOriginSets(a.slot.Unguarded, b.slot.Unguarded)
	}
	out.slot = SlotState{
		LocalNilEv: nilEv,
		Unguarded:  ung,
		Retained:   ret,
	}
	out.hasSlot = a.hasSlot || b.hasSlot || !out.slot.IsEmpty()
	out.isRangeRead = a.isRangeRead || b.isRangeRead
	out.isPtrIndirection = a.isPtrIndirection || b.isPtrIndirection
	out.fieldAssignedBeforeAlias = a.fieldAssignedBeforeAlias || b.fieldAssignedBeforeAlias
	out.preCaptureRetained = JoinOriginSets(a.preCaptureRetained, b.preCaptureRetained)
	if a.okCompanion == b.okCompanion {
		out.okCompanion = a.okCompanion
	}

	// 2. Structural exportedDepth joins by min ([R-JOIN]).
	switch {
	case a.hasExportedDepth && b.hasExportedDepth:
		out.hasExportedDepth = true
		out.exportedDepth = MinExportedDepth(a.exportedDepth, b.exportedDepth)
		switch {
		case a.exportedDepth < b.exportedDepth:
			out.exportedRoot = a.exportedRoot
		case b.exportedDepth < a.exportedDepth:
			out.exportedRoot = b.exportedRoot
		default:
			out.exportedRoot = minNonEmptyStr(a.exportedRoot, b.exportedRoot)
		}
	case a.hasExportedDepth:
		out.hasExportedDepth = true
		out.exportedDepth = a.exportedDepth
		out.exportedRoot = a.exportedRoot
	case b.hasExportedDepth:
		out.hasExportedDepth = true
		out.exportedDepth = b.exportedDepth
		out.exportedRoot = b.exportedRoot
	}

	// 3. 6-bit check history joins by bitwise union.
	out.checkBits = a.checkBits | b.checkBits
	out.checkLine = minPosLine(a.checkLine, b.checkLine)

	// 4. Reaching-definition diversity over unproven edges (Tier 8 Trigger (2)).
	switch {
	case aNonNil && bNonNil:
		out.defPos = minPos(a.defPos, b.defPos)
		out.hasMultiRD = false
	case aNonNil && !bNonNil:
		out.defPos = b.defPos
		out.hasMultiRD = b.hasMultiRD
	case !aNonNil && bNonNil:
		out.defPos = a.defPos
		out.hasMultiRD = a.hasMultiRD
	default:
		out.defPos = minPos(a.defPos, b.defPos)
		diffPos := a.defPos != b.defPos && (a.defPos > token.NoPos || b.defPos > token.NoPos)
		out.hasMultiRD = a.hasMultiRD || b.hasMultiRD || diffPos
	}

	// 5. Active [R-MSG] diagnostic tier join.
	if aNonNil && bNonNil {
		return out
	}
	if aNonNil && !bNonNil {
		nb := normalizeEdgeTierForMerge(b, true, outKnownNil)
		if nb.tier == TierAuto {
			nb.tier = Tier8BranchMerge
		}
		mergeDiagTierMeta(&out, nb)
		return out
	}
	if !aNonNil && bNonNil {
		na := normalizeEdgeTierForMerge(a, true, outKnownNil)
		if na.tier == TierAuto {
			na.tier = Tier8BranchMerge
		}
		mergeDiagTierMeta(&out, na)
		return out
	}

	// Both edges are !nonNil.
	na := normalizeEdgeTierForMerge(a, false, outKnownNil)
	nb := normalizeEdgeTierForMerge(b, false, outKnownNil)
	if out.slot.LocalNilEv && out.hasMultiRD {
		if na.tier == TierAuto {
			na.tier = Tier8BranchMerge
		}
		if nb.tier == TierAuto {
			nb.tier = Tier8BranchMerge
		}
	}
	if diagTierBeats(nb, na) {
		mergeDiagTierMeta(&out, nb)
	} else {
		mergeDiagTierMeta(&out, na)
	}
	return out
}

func meetPathPolicyEntry(aPtr, bPtr *pathPolicyState, aNonNil, bNonNil, aKnownNil, bKnownNil bool) *pathPolicyState {
	if aPtr != nil && aPtr == bPtr && aNonNil == bNonNil && aKnownNil == bKnownNil {
		if aNonNil {
			if (aPtr.hasSlot || aPtr.slot.Retained.IsEmpty()) &&
				!aPtr.slot.LocalNilEv && aPtr.slot.Unguarded.IsEmpty() && !aPtr.hasMultiRD &&
				aPtr.tier == TierAuto && aPtr.writePos == token.NoPos && aPtr.writeLine == 0 &&
				aPtr.tier4Sel == 0 && aPtr.tier3Sub == Tier3SubAuto && aPtr.tier5Sub == Tier5SubAuto &&
				!aPtr.tier5Paired && aPtr.tier6Sub == Tier6SubAuto && aPtr.prefixBase == "" &&
				aPtr.containerDisp == "" && aPtr.companionName == "" && aPtr.sourceExpr == "" &&
				aPtr.sourceLine == 0 && aPtr.tier1Sub == Tier1SubDefault &&
				aPtr.tier1Reason == Tier1ReasonPriorCheck && aPtr.carriedCheckLine == 0 &&
				!aPtr.isCarriedEnclosingCheck && aPtr.carriedFallThroughCond == Tier5SubAuto {
				return aPtr
			}
		} else if (aPtr.hasSlot || aPtr.slot.IsEmpty()) &&
			(aPtr.tier != Tier5BranchOrFallThrough || aPtr.tier5Sub != Tier5SubProvenNil || aKnownNil) &&
			(!aPtr.slot.LocalNilEv || !aPtr.hasMultiRD || aPtr.tier != TierAuto) {
			return aPtr
		}
	}
	var a, b pathPolicyState
	if aPtr != nil {
		a = *aPtr
	}
	if bPtr != nil {
		b = *bPtr
	}
	m := meetPathPolicyStates(a, b, aNonNil, bNonNil, aKnownNil, bKnownNil)
	if m.isEmpty() {
		return nil
	}
	if aPtr != nil && m.equal(*aPtr) {
		return aPtr
	}
	if bPtr != nil && m.equal(*bPtr) {
		return bPtr
	}
	cp := m
	return &cp
}

func meetPathPolicyMaps(a, b pathPolicyMap, aNonNil, bNonNil, aKnownNil, bKnownNil bitSet) pathPolicyMap {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	var out pathPolicyMap
	for pid, vA := range a {
		vB := b[pid]
		m := meetPathPolicyEntry(vA, vB, aNonNil.has(pid), bNonNil.has(pid), aKnownNil.has(pid), bKnownNil.has(pid))
		if m != nil {
			if out == nil {
				out = make(pathPolicyMap, max(len(a), len(b)))
			}
			out[pid] = m
		}
	}
	for pid, vB := range b {
		if _, ok := a[pid]; ok {
			continue
		}
		m := meetPathPolicyEntry(nil, vB, aNonNil.has(pid), bNonNil.has(pid), aKnownNil.has(pid), bKnownNil.has(pid))
		if m != nil {
			if out == nil {
				out = make(pathPolicyMap, max(len(a), len(b)))
			}
			out[pid] = m
		}
	}
	return out
}

func remapPathPolicyMap(src pathPolicyMap, srcTable, dstTable *pathTable, skipObjs map[types.Object]bool, internMissing bool) pathPolicyMap {
	if len(src) == 0 || srcTable == nil || dstTable == nil {
		return nil
	}
	var out pathPolicyMap
	for srcID, ps := range src {
		if ps == nil || ps.isEmpty() {
			continue
		}
		if len(skipObjs) > 0 {
			if p := srcTable.pathOf(srcID); p.root != nil && p.usesAnyObj(skipObjs) {
				continue
			} else if obj := srcTable.objOf(srcID); obj != nil && skipObjs[obj] {
				continue
			}
		}
		dstID, ok := dstTable.remapPath(srcTable, srcID, internMissing)
		if !ok {
			continue
		}
		if out == nil {
			out = make(pathPolicyMap, len(src))
		}
		if cur, exists := out[dstID]; exists {
			out[dstID] = meetPathPolicyEntry(cur, ps, false, false, false, false)
		} else {
			out[dstID] = ps
		}
	}
	return out
}

func (s *flowState) getPathPolicy(pid pathID) (pathPolicyState, bool) {
	if len(s.pathPolicy) == 0 {
		return pathPolicyState{}, false
	}
	ps, ok := s.pathPolicy[pid]
	if !ok || ps == nil {
		return pathPolicyState{}, false
	}
	return *ps, true
}

func (s *flowState) setPathPolicy(pid pathID, ps pathPolicyState) {
	if ps.isEmpty() {
		if len(s.pathPolicy) > 0 {
			delete(s.pathPolicy, pid)
			if len(s.pathPolicy) == 0 {
				s.pathPolicy = nil
			}
		}
		return
	}
	if s.pathPolicy == nil {
		s.pathPolicy = make(pathPolicyMap)
	} else if cur := s.pathPolicy[pid]; cur != nil && cur.equal(ps) {
		return
	}
	cp := ps
	s.pathPolicy[pid] = &cp
}

func (s *flowState) onSetNonNilPolicy(pid pathID) {
	if len(s.pathPolicy) == 0 {
		return
	}
	cur, ok := s.pathPolicy[pid]
	if !ok || cur == nil {
		return
	}
	ps := *cur
	ps.slot.LocalNilEv = false
	ps.slot.Unguarded = OriginSet{}
	ps.hasMultiRD = false
	ps.clearActiveTier()
	s.setPathPolicy(pid, ps)
}

func reseedSlotIfNeeded(slot *SlotState) {
	if slot.Unguarded.IsEmpty() && !slot.Retained.IsEmpty() {
		slot.Unguarded = ReseedUnguardedOrigins(slot.Retained)
	}
	if slot.Unguarded.HasLocalNilEvidenceOrigin() {
		slot.LocalNilEv = true
	}
}

func (s *flowState) onRevokeNonNilReseed(pid pathID) {
	if len(s.pathPolicy) == 0 {
		return
	}
	cur, ok := s.pathPolicy[pid]
	if !ok || cur == nil {
		return
	}
	ps := *cur
	reseedSlotIfNeeded(&ps.slot)
	s.setPathPolicy(pid, ps)
}

func (s *flowState) clampPathPolicyToPhase1a(frozen1a flowState) {
	if len(s.pathPolicy) == 0 {
		return
	}
	for pid, cur := range s.pathPolicy {
		if cur == nil {
			continue
		}
		if s.nonNil.has(pid) {
			ps := *cur
			ps.slot.LocalNilEv = false
			ps.slot.Unguarded = OriginSet{}
			ps.hasMultiRD = false
			ps.clearActiveTier()
			if !ps.equal(*cur) {
				cp := ps
				s.pathPolicy[pid] = &cp
			}
		} else if frozen1a.knownNil.has(pid) && (cur.slot.Unguarded.IsEmpty() && !cur.slot.Retained.IsEmpty() || !cur.slot.LocalNilEv) {
			ps := *cur
			reseedSlotIfNeeded(&ps.slot)
			if !ps.equal(*cur) {
				cp := ps
				s.pathPolicy[pid] = &cp
			}
		}
	}
}

func (s *flowState) recordDirectCheckPolicy(pid pathID, line int) {
	ps, _ := s.getPathPolicy(pid)
	ps.checkBits |= chkDirectValid
	ps.checkLine = minPosLine(ps.checkLine, line)
	s.setPathPolicy(pid, ps)
}

func (s *flowState) maskBackEdgeChecksPolicy(cleared, masked bitSet) {
	if len(s.pathPolicy) == 0 {
		return
	}
	cleared.forEach(func(pid pathID) {
		if cur, ok := s.pathPolicy[pid]; ok && cur != nil {
			ps := *cur
			ps.checkBits &^= chkTransValid | chkTransInval
			if masked.has(pid) {
				if ps.checkBits&chkDirectValid != 0 {
					ps.checkBits = (ps.checkBits &^ chkDirectValid) | chkMaskedValid
				}
				if ps.checkBits&chkDirectInval != 0 {
					ps.checkBits = (ps.checkBits &^ chkDirectInval) | chkMaskedInval
				}
				if ps.tier == Tier8BranchMerge || ps.tier == Tier6PrefixOrErrorsAs || ps.tier == Tier7DirectInvalidation ||
					(ps.tier == Tier5BranchOrFallThrough && ps.tier5Sub == Tier5SubNilFallThrough) {
					ps.clearActiveTier()
				}
			}
			s.setPathPolicy(pid, ps)
		}
	})
}

func (s *flowState) restoreLoopExitChecksPolicy(restored bitSet) {
	if len(s.pathPolicy) == 0 || restored.isEmpty() {
		return
	}
	restored.forEach(func(pid pathID) {
		if cur, ok := s.pathPolicy[pid]; ok && cur != nil {
			ps := *cur
			if ps.checkBits&chkMaskedValid != 0 {
				ps.checkBits = (ps.checkBits &^ chkMaskedValid) | chkDirectValid
			}
			if ps.checkBits&chkMaskedInval != 0 {
				ps.checkBits = (ps.checkBits &^ chkMaskedInval) | chkDirectInval
			}
			s.setPathPolicy(pid, ps)
		}
	})
}

func (f *funcFlow) lineOf(pos token.Pos) int {
	if f == nil || f.pass == nil || f.pass.Fset == nil || !pos.IsValid() {
		return 0
	}
	return f.pass.Fset.Position(pos).Line
}

func (f *funcFlow) funcDeclPos() token.Pos {
	if f != nil && f.funcDecl != nil {
		return f.funcDecl.Pos()
	}
	if f != nil && f.funcType != nil {
		return f.funcType.Pos()
	}
	return token.NoPos
}

func makeSlotFromToken(tok OriginToken, nonNil bool) SlotState {
	set := (OriginSet{}).WithToken(tok)
	if nonNil {
		return SlotState{
			LocalNilEv: false,
			Unguarded:  OriginSet{},
			Retained:   set,
		}
	}
	nilEv := (tok.LocalNilEv || tok.Kind.IsLocalNilEvidence()) && tok.Kind != OriginDefaultElement
	return SlotState{
		LocalNilEv: nilEv,
		Unguarded:  set,
		Retained:   set,
	}
}

// stepPathExportedDepth computes the structural ExportedDepth along p's
// segments starting from rootDepth using [R-PATH]'s unified segment rule:
//   - value-typed .Field (struct, slice, array) adds 0;
//   - pointer/map .Field adds +1;
//   - slice/array [i] adds +1;
//   - map [k] resets to ExportedDepthInf if the map element type is pointer or
//     map, or adds +1 for value-struct map elements (e.g. map[string]Box).
func stepPathExportedDepth(p canonPath, startSeg int, baseDepth ExportedDepth) ExportedDepth {
	d := baseDepth
	for i := startSeg; i < len(p.segs); i++ {
		seg := p.segs[i]
		segT := p.segTypes[i]
		if seg.kind == pathSegField {
			if isPtrOrMapType(segT) {
				d = StepExportedDepth(d)
			}
			continue
		}
		if seg.isMapIndex && isPtrOrMapType(segT) {
			d = ExportedDepthInf
			continue
		}
		d = StepExportedDepth(d)
	}
	return d
}

// seedEntryPolicy initializes Phase-2 provenance, ExportedDepth, and
// ContainerPolicyState for receivers, parameters, named return values, and
// package variables at function entry ([R-EXPORT], [R-ORIGIN], [R-COPY]).
func (f *funcFlow) seedEntryPolicy(state *flowState) {
	if f == nil || state == nil || !state.reachable || f.info == nil {
		return
	}

	type rootInfo struct {
		isRecv     bool
		isParam    bool
		isExported bool
		isResult   bool
		pos        token.Pos
		name       string
	}
	roots := make(map[types.Object]rootInfo)

	if f.funcDecl != nil && f.funcDecl.Recv != nil {
		for _, field := range f.funcDecl.Recv.List {
			for _, name := range field.Names {
				if name == nil || name.Name == "_" {
					continue
				}
				if obj := f.info.Defs[name]; obj != nil {
					roots[obj] = rootInfo{
						isRecv: true,
						pos:    name.Pos(),
						name:   name.Name,
					}
				}
			}
		}
	}

	if f.funcType != nil && f.funcType.Params != nil {
		for _, field := range f.funcType.Params.List {
			for _, name := range field.Names {
				if name == nil || name.Name == "_" {
					continue
				}
				if obj := f.info.Defs[name]; obj != nil {
					roots[obj] = rootInfo{
						isParam:    true,
						isExported: f.isExportedFunc,
						pos:        name.Pos(),
						name:       name.Name,
					}
				}
			}
		}
	}

	if f.funcType != nil && f.funcType.Results != nil {
		for _, field := range f.funcType.Results.List {
			for _, name := range field.Names {
				if name == nil || name.Name == "_" {
					continue
				}
				if obj := f.info.Defs[name]; obj != nil {
					roots[obj] = rootInfo{
						isResult: true,
						pos:      name.Pos(),
						name:     name.Name,
					}
				}
			}
		}
	}

	var pv *pkgVarIndex
	if f.typeCaches != nil {
		pv = f.typeCaches.pkgVars
	}
	fnPos := f.funcDeclPos()

	// 1. Seed interned containers rooted at parameters, receivers, results, or package vars.
	for cidIdx, cp := range f.containers.paths {
		if cp.root == nil {
			continue
		}
		cid := pathID(cidIdx)
		ri, hasRoot := roots[cp.root]
		if !hasRoot {
			if isPackageGlobalVar(cp.root) {
				fact := f.getContainerFact(*state, cid)
				fact.exportedDepth = ExportedDepthInf
				fact.hasExportedDepth = true
				fact.setPolicy(NewContainerPolicyState(OriginSet{}))
				state.setContainerFact(cid, fact)
			}
			continue
		}
		fact := f.getContainerFact(*state, cid)
		if ri.isResult {
			if n, isArr := isArrayType(cp.typ); isArr && n > 0 && isPtrOrMapType(containerElemType(cp.typ)) {
				fact.knownLen = int(n)
				fact.knownZeroInit = true
				fact.allElemsKnownNil = true
				pol := NewContainerPolicyState(OriginSet{})
				ApplyCompleteOverwriteTriggerD(&pol, true, OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, ri.pos))
				fact.setPolicy(pol)
			} else {
				pol := NewContainerPolicyState(OriginSet{})
				ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
				fact.setPolicy(pol)
			}
			fact.exportedDepth = ExportedDepthInf
			fact.hasExportedDepth = true
			state.setContainerFact(cid, fact)
			continue
		}

		baseDepth := ExportedDepthInf
		if ri.isParam && ri.isExported {
			baseDepth = ExportedDepth0
		}
		cd := stepPathExportedDepth(cp, 0, baseDepth)
		fact.exportedDepth = cd
		fact.hasExportedDepth = true
		var entryOrigins OriginSet
		if cd == ExportedDepth0 && !cp.isMap && isPtrOrMapType(containerElemType(cp.typ)) {
			elemKind := OriginExportedFieldElem
			if cp.isBare() {
				_, isArr := isArrayType(cp.typ)
				_, isArrPtr := isArrayPtrType(cp.typ)
				if isArr || isArrPtr {
					elemKind = OriginExportedArrayElem
				} else {
					elemKind = OriginExportedSliceElem
				}
			}
			entryOrigins = (OriginSet{}).WithToken(OriginToken{
				Kind:      elemKind,
				Depth:     ExportedDepth1,
				Root:      ri.name,
				AssignPos: ri.pos,
			})
		}
		fact.setPolicy(NewContainerPolicyState(entryOrigins))
		state.setContainerFact(cid, fact)
	}

	// Ensure all parameter/receiver/result roots are interned even when only
	// dereferenced inside a nested non-IIFE closure.
	for obj := range roots {
		if v, ok := obj.(*types.Var); ok && (isPtrOrMapType(v.Type()) || isUnderlyingStructType(v.Type())) {
			f.paths.internVar(v)
		}
	}

	// 2. Seed interned bare and compound tracked paths.
	for i := range f.paths.len() {
		pid := pathID(i)
		p := f.paths.pathOf(pid)
		if p.root == nil {
			continue
		}
		isNonNil := state.nonNil.has(pid)

		if isPackageGlobalVar(p.root) {
			if p.isBare() {
				defPos := fnPos
				if !defPos.IsValid() {
					defPos = p.root.Pos()
				}
				var slot SlotState
				if pv != nil && pv.nilWritten[p.root] {
					toks := NewOriginSet(
						OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: defPos},
						OriginToken{Kind: OriginPackageVar, Depth: ExportedDepthInf, AssignPos: defPos},
					)
					if isNonNil {
						slot = SlotState{Retained: toks}
					} else {
						slot = SlotState{LocalNilEv: true, Unguarded: toks, Retained: toks}
					}
				} else {
					slot = makeSlotFromToken(OriginToken{
						Kind:      OriginPackageVar,
						Depth:     ExportedDepthInf,
						AssignPos: defPos,
					}, isNonNil)
				}
				state.setPathPolicy(pid, pathPolicyState{
					slot:             slot,
					hasSlot:          true,
					exportedDepth:    ExportedDepthInf,
					hasExportedDepth: true,
					defPos:           defPos,
				})
			}
			continue
		}

		ri, hasRoot := roots[p.root]
		if !hasRoot {
			continue
		}

		if ri.isResult {
			var kind OriginKind
			if p.isBare() {
				kind = OriginNamedResult
			} else if p.isSliceOrArrayIndex() {
				kind = OriginZeroValueLocal
			} else {
				kind = OriginStructField
			}
			slot := makeSlotFromToken(OriginToken{
				Kind:       kind,
				Depth:      ExportedDepthInf,
				LocalNilEv: true,
				AssignPos:  ri.pos,
			}, isNonNil)
			state.setPathPolicy(pid, pathPolicyState{
				slot:             slot,
				hasSlot:          true,
				exportedDepth:    ExportedDepthInf,
				hasExportedDepth: true,
				defPos:           ri.pos,
			})
			continue
		}

		baseDepth := ExportedDepthInf
		var rootName string
		if ri.isParam && ri.isExported {
			baseDepth = ExportedDepth0
			rootName = ri.name
		}
		d := stepPathExportedDepth(p, 0, baseDepth)

		if p.isBare() {
			var kind OriginKind
			switch {
			case ri.isRecv:
				kind = OriginReceiver
			case ri.isExported:
				kind = OriginExportedParam
			case f.isFuncLit:
				kind = OriginClosureParam
			default:
				kind = OriginUnexportedParam
			}
			slot := makeSlotFromToken(OriginToken{
				Kind:      kind,
				Depth:     d,
				Root:      rootName,
				AssignPos: ri.pos,
			}, isNonNil)
			state.setPathPolicy(pid, pathPolicyState{
				slot:             slot,
				hasSlot:          true,
				exportedDepth:    d,
				hasExportedDepth: true,
				exportedRoot:     rootName,
				defPos:           ri.pos,
			})
			continue
		}

		// Leave slice/array/map index paths unmaterialized at entry so they
		// dynamically observe container transfers until directly assigned/checked.
		if p.isSliceOrArrayIndex() || p.isMapLookup() {
			state.setPathPolicy(pid, pathPolicyState{
				exportedDepth:    d,
				hasExportedDepth: true,
				exportedRoot:     rootName,
				defPos:           ri.pos,
			})
			continue
		}

		// Compound field path rooted at parameter or receiver.
		kind := OriginStructField
		if d == ExportedDepth1 {
			kind = OriginExportedParamField
		}
		slot := makeSlotFromToken(OriginToken{
			Kind:      kind,
			Depth:     d,
			Root:      rootName,
			AssignPos: ri.pos,
		}, isNonNil)
		state.setPathPolicy(pid, pathPolicyState{
			slot:             slot,
			hasSlot:          true,
			exportedDepth:    d,
			hasExportedDepth: true,
			exportedRoot:     rootName,
			defPos:           ri.pos,
		})
	}
}

func (f *funcFlow) effectiveContainerPolicy(cid pathID, state flowState) ContainerPolicyState {
	fact := f.getContainerFact(state, cid)
	if fact.policy != nil {
		return *fact.policy
	}
	return NewContainerPolicyState(OriginSet{})
}

// effectivePathPolicy resolves the Phase-2 pathPolicyState for pid in state,
// lazily deriving unmaterialized slice/array element, map-lookup, and field
// extension states from their enclosing container or base prefix ([R-COPY], [R-PATH]).
func (f *funcFlow) effectivePathPolicy(pid pathID, state flowState) pathPolicyState {
	ps, _ := state.getPathPolicy(pid)
	p := f.paths.pathOf(pid)
	if p.root == nil {
		return ps
	}
	isNonNil := state.nonNil.has(pid)

	if !ps.hasExportedDepth {
		baseD := ExportedDepthInf
		var baseRoot string
		if !p.isBare() {
			if rootPID, okR := f.paths.lookupVar(p.root); okR {
				if rps, okRPS := state.getPathPolicy(rootPID); okRPS && rps.hasExportedDepth {
					baseD = rps.exportedDepth
					baseRoot = rps.exportedRoot
				}
			}
		}
		ps.exportedDepth = stepPathExportedDepth(p, 0, baseD)
		ps.hasExportedDepth = true
		if ps.exportedDepth <= ExportedDepthMax {
			ps.exportedRoot = baseRoot
		}
	}

	if ps.hasSlot {
		if isNonNil {
			ps.slot.LocalNilEv = false
			ps.slot.Unguarded = OriginSet{}
		}
		return ps
	}

	// 1. Unmaterialized map lookup m[k].
	if p.isMapLookup() {
		pos := ps.defPos
		if !pos.IsValid() {
			pos = p.root.Pos()
		}
		ps.slot = makeSlotFromToken(OriginToken{
			Kind:       OriginMapLookup,
			Depth:      ExportedDepthInf,
			LocalNilEv: true,
			AssignPos:  pos,
		}, isNonNil)
		ps.hasSlot = true
		ps.exportedDepth = ExportedDepthInf
		ps.hasExportedDepth = true
		return ps
	}

	// 2. Unmaterialized slice/array index xs[i].
	if p.isSliceOrArrayIndex() {
		if parent, okP := p.parentPath(); okP {
			if cid, okC := f.containers.lookup(parent); okC {
				fact := f.getContainerFact(state, cid)
				pol := f.effectiveContainerPolicy(cid, state)
				cIdx, isConst := p.lastConstIndex()
				var slot SlotState
				if isConst && fact.knownLen > 0 && fact.knownLen <= MaxTrackedContainerSlots && cIdx < fact.knownLen {
					slot = pol.SlotAt(cIdx)
				} else if isConst && fact.overwrittenConst != 0 && cIdx < MaxTrackedContainerSlots && (fact.overwrittenConst&(uint16(1)<<uint(cIdx))) != 0 {
					slot = pol.SlotAt(cIdx)
				} else {
					slot = pol.EffectiveSlotState()
				}
				if !fact.hasPolicy() && fact.knownZeroInit {
					zTok := OriginToken{
						Kind:       OriginZeroValueLocal,
						Depth:      ExportedDepthInf,
						LocalNilEv: true,
						AssignPos:  p.root.Pos(),
					}
					slot = slot.Join(makeSlotFromToken(zTok, false))
				}
				if isNonNil {
					slot.LocalNilEv = false
					slot.Unguarded = OriginSet{}
				}
				ps.slot = slot
				ps.hasSlot = true
				if ps.tier == TierAuto && !state.knownNil.has(pid) && !fact.allElemsKnownNil {
					f.applyContainerImprecisionToPath(&ps, fact, parent.display, cIdx, isConst)
				}
				return ps
			}
		}
		ps.slot = makeSlotFromToken(OriginToken{
			Kind:      OriginElementOfSliceArray,
			Depth:     ps.exportedDepth,
			Root:      ps.exportedRoot,
			AssignPos: p.root.Pos(),
		}, isNonNil)
		ps.hasSlot = true
		return ps
	}

	// 3. Unmaterialized compound field extension base.Field.
	if !p.isBare() {
		baseD := ExportedDepthInf
		var baseRoot string
		defPos := p.root.Pos()
		bestStep := 0
		for k := len(p.segs) - 1; k >= 0; k-- {
			pref := p.prefixAt(k)
			if prefPID, okP := f.paths.lookupPath(pref); okP {
				if prefPS, okPS := state.getPathPolicy(prefPID); okPS && prefPS.hasExportedDepth {
					baseD = prefPS.exportedDepth
					baseRoot = prefPS.exportedRoot
					if prefPS.defPos.IsValid() {
						defPos = prefPS.defPos
					}
					bestStep = k
					break
				}
			}
		}
		d := stepPathExportedDepth(p, bestStep, baseD)
		ps.exportedDepth = d
		ps.hasExportedDepth = true
		ps.exportedRoot = baseRoot
		ps.defPos = defPos

		kind := OriginStructField
		if d == ExportedDepth1 {
			kind = OriginExportedParamField
		}
		ps.slot = makeSlotFromToken(OriginToken{
			Kind:      kind,
			Depth:     d,
			Root:      baseRoot,
			AssignPos: defPos,
		}, isNonNil)
		ps.hasSlot = true
		return ps
	}

	// 4. Fallback bare variable (e.g. local var without prior entry).
	kind := OriginLocalVar
	if isPackageGlobalVar(p.root) {
		kind = OriginPackageVar
	}
	ps.slot = makeSlotFromToken(OriginToken{
		Kind:      kind,
		Depth:     ExportedDepthInf,
		AssignPos: p.root.Pos(),
	}, isNonNil)
	ps.hasSlot = true
	if !ps.defPos.IsValid() {
		ps.defPos = p.root.Pos()
	}
	return ps
}

func (f *funcFlow) applyContainerImprecisionToPath(ps *pathPolicyState, fact containerFact, defaultDisp string, idx int, isConst bool) {
	if !fact.hasPolicy() && fact.branchMergeLine == 0 {
		return
	}
	if fact.hasPolicy() {
		if kind, line, disp, ok := fact.policy.Imprecision().ResolveForIndex(idx, isConst); ok {
			if disp == "" {
				disp = defaultDisp
			}
			switch kind {
			case ContainerImprecisionClosureWrite:
				ps.tier = Tier3ClosureImprecision
				ps.tier3Sub = Tier3SubClosureWriteContainer
				ps.writeLine = line
				ps.containerDisp = disp
				return
			case ContainerImprecisionElementWrite:
				ps.tier = Tier4MayAlias
				ps.tier4Sel = Tier4SelectContainerElementWrite
				ps.writeLine = line
				ps.containerDisp = disp
				return
			case ContainerImprecisionAliasingWrite:
				ps.tier = Tier4MayAlias
				ps.tier4Sel = Tier4SelectAliasingWrite
				ps.writeLine = line
				ps.containerDisp = disp
				return
			case ContainerImprecisionMutatingCall:
				ps.tier = Tier4MayAlias
				ps.tier4Sel = Tier4SelectMutatingCall
				ps.writeLine = line
				ps.containerDisp = disp
				return
			}
		}
	}
	if fact.branchMergeLine > 0 {
		ps.tier = Tier8BranchMerge
		ps.writePos = fact.branchMergePos
		ps.writeLine = fact.branchMergeLine
	}
}

// isUnsafePtrConversion reports whether expr is a pointer/map conversion whose
// direct operand is unsafe.Pointer(x) (Limitation #3).
func (f *funcFlow) isUnsafePtrConversion(expr ast.Expr) (ast.Expr, bool) {
	call, ok := unwrapParen(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil, false
	}
	tv, ok := f.info.Types[call.Fun]
	if !ok || !tv.IsType() || !isPtrOrMapType(tv.Type) {
		return nil, false
	}
	arg := unwrapParen(call.Args[0])
	argT := f.info.TypeOf(arg)
	if argT == nil {
		return nil, false
	}
	if basic, isB := argT.Underlying().(*types.Basic); isB && basic.Kind() == types.UnsafePointer {
		if innerCall, isC := arg.(*ast.CallExpr); isC && len(innerCall.Args) == 1 {
			if itv, okI := f.info.Types[innerCall.Fun]; okI && itv.IsType() {
				return innerCall.Args[0], true
			}
		}
		return arg, true
	}
	return nil, false
}

// evalExprPolicy computes the RHS pathPolicyState for assigning rhs at assignPos.
func (f *funcFlow) evalExprPolicy(rhs ast.Expr, assignPos token.Pos, preAssign flowState, allEffects map[types.Object]bool, isNonNilOut bool) pathPolicyState {
	var out pathPolicyState
	out.defPos = assignPos
	out.exportedDepth = ExportedDepthInf
	out.hasExportedDepth = true
	if rhs == nil || f.info == nil {
		out.slot = makeSlotFromToken(OriginToken{Kind: OriginLocalVar, Depth: ExportedDepthInf, AssignPos: assignPos}, isNonNilOut)
		out.hasSlot = true
		return out
	}
	r := unwrapParen(rhs)

	// 1. Literal or typed nil.
	if isNilExpr(f.info, r) {
		out.slot = makeSlotFromToken(OriginToken{
			Kind:       OriginExplicitNilAssign,
			Depth:      ExportedDepthInf,
			LocalNilEv: true,
			AssignPos:  assignPos,
		}, isNonNilOut)
		out.hasSlot = true
		return out
	}

	// 2. unsafe.Pointer conversion: (*T)(unsafe.Pointer(p)).
	if innerOp, isUnsafe := f.isUnsafePtrConversion(r); isUnsafe {
		out.slot = makeSlotFromToken(OriginToken{
			Kind:      OriginLocalVar,
			Depth:     ExportedDepthInf,
			AssignPos: assignPos,
		}, isNonNilOut)
		out.hasSlot = true
		hadPriorProofOrCheck := f.isGuaranteedNonNilExpr(innerOp)
		if !hadPriorProofOrCheck {
			if opPath, st := resolveTrackedPath(f.info, innerOp); st == pathOK {
				if opPID, okP := f.paths.lookupPath(opPath); okP {
					opPS := f.effectivePathPolicy(opPID, preAssign)
					if preAssign.nonNil.has(opPID) || preAssign.priorNilCheck.has(opPID) || preAssign.transferredPriorCheck.has(opPID) || opPS.hasPriorCheck() || opPS.tier != TierAuto {
						hadPriorProofOrCheck = true
					}
				}
			}
		}
		if hadPriorProofOrCheck && !isNonNilOut {
			out.tier = Tier4MayAlias
			out.tier4Sel = Tier4SelectUnsafePointer
			out.writePos = r.Pos()
			out.writeLine = f.lineOf(r.Pos())
		}
		return out
	}

	// 3. Guaranteed non-nil expressions (&T{}, &v, new(T), make(map...), built-in/stdlib/summary constructors).
	if f.isGuaranteedNonNilExpr(r) {
		kind := OriginLocalVar
		if call, isC := r.(*ast.CallExpr); isC && isRealCall(f.info, call) {
			kind = OriginCallResult
		}
		out.slot = makeSlotFromToken(OriginToken{
			Kind:      kind,
			Depth:     ExportedDepthInf,
			AssignPos: assignPos,
		}, true)
		out.hasSlot = true
		return out
	}

	// 4. Tracked path copy (q := p, u := req.User, v := m[k], q := (*U)(p)).
	if srcPath, st := resolveTrackedPath(f.info, r); st == pathOK && !srcPath.usesAnyObj(allEffects) {
		var srcPS pathPolicyState
		if srcPID, okP := f.paths.lookupPath(srcPath); okP {
			srcPS = f.effectivePathPolicy(srcPID, preAssign)
		} else {
			// Uninterned tracked path (e.g. map lookup or compound path never directly derefed).
			tmpID := f.paths.internPath(srcPath)
			srcPS = f.effectivePathPolicy(tmpID, preAssign)
		}
		out = srcPS
		out.isRangeRead = false
		out.fieldAssignedBeforeAlias = false
		// Map-Copied Check History ([R-JOIN] 6-bit transfer): direct/trans Valid -> chkTransValid, Inval -> chkTransInval.
		var transBits uint8
		if srcPS.checkBits&(chkDirectValid|chkTransValid) != 0 {
			transBits |= chkTransValid
		}
		if srcPS.checkBits&(chkDirectInval|chkTransInval) != 0 {
			transBits |= chkTransInval
		}
		out.checkBits = transBits
		if !out.defPos.IsValid() {
			out.defPos = assignPos
		}
		if isNonNilOut {
			out.slot.LocalNilEv = false
			out.slot.Unguarded = OriginSet{}
			out.clearActiveTier()
		}
		return out
	}

	// 5. Type assertion (v := x.(*T)).
	if _, isTA := r.(*ast.TypeAssertExpr); isTA {
		out.slot = makeSlotFromToken(OriginToken{
			Kind:      OriginTypeAssertion,
			Depth:     ExportedDepthInf,
			AssignPos: assignPos,
		}, isNonNilOut)
		out.hasSlot = true
		return out
	}

	// 6. Channel receive (p := <-ch).
	if u, isU := r.(*ast.UnaryExpr); isU && u.Op == token.ARROW {
		out.slot = makeSlotFromToken(OriginToken{
			Kind:      OriginChannelReceive,
			Depth:     ExportedDepthInf,
			AssignPos: assignPos,
		}, isNonNilOut)
		out.hasSlot = true
		return out
	}

	// 7. Pointer indirection (v := *pp).
	if _, isStar := r.(*ast.StarExpr); isStar {
		out.isPtrIndirection = true
		if nsID, entry, okNS := f.nonStable.lookup(f.info, f.fset(), r); okNS && !entry.usesAnyVar(allEffects) {
			if preAssign.nonStableLitNil.has(nsID) {
				out.slot = makeSlotFromToken(OriginToken{
					Kind:       OriginExplicitNilAssign,
					Depth:      ExportedDepthInf,
					LocalNilEv: true,
					AssignPos:  assignPos,
				}, isNonNilOut)
				out.hasSlot = true
				return out
			}
			if preAssign.nonStableChecked.has(nsID) || preAssign.nonStableCovered.has(nsID) {
				f.applyNonStableCopyTier(&out, nsID, Tier1CopyNonStableExpr, entry.display, r.Pos(), preAssign)
			}
		}
		out.slot = makeSlotFromToken(OriginToken{
			Kind:      OriginPointerIndirection,
			Depth:     ExportedDepthInf,
			AssignPos: assignPos,
		}, isNonNilOut)
		out.hasSlot = true
		return out
	}

	// 8. Index expressions (non-stable map lookup m[fn()], depth->3 map lookup a.B.C.M[k], or non-stable slice index xs[i+1]).
	if idx, isIdx := r.(*ast.IndexExpr); isIdx {
		if isMapType(f.info.TypeOf(idx.X)) {
			isTooDeepStable := exprSegmentDepth(f.info, r) > maxTrackedPathDepth
			if _, _, _, okK := resolveStableIndex(f.info, idx.Index, true); !okK {
				isTooDeepStable = false
			}
			nsID, entry, hasNS := f.nonStable.lookup(f.info, f.fset(), r)
			isCovered := hasNS && !entry.usesAnyVar(allEffects) && preAssign.nonStableCovered.has(nsID)
			hasPrior := hasNS && !entry.usesAnyVar(allEffects) && (preAssign.nonStableChecked.has(nsID) || preAssign.nonStableCovered.has(nsID))
			kind := OriginNonStableMapLookup
			if isTooDeepStable {
				kind = OriginMapLookup
			}
			nilEv := !isCovered && !isNonNilOut
			out.slot = SlotState{
				LocalNilEv: nilEv,
				Unguarded: (OriginSet{}).WithToken(OriginToken{
					Kind:       kind,
					Depth:      ExportedDepthInf,
					LocalNilEv: nilEv,
					AssignPos:  assignPos,
				}),
				Retained: (OriginSet{}).WithToken(OriginToken{
					Kind:       kind,
					Depth:      ExportedDepthInf,
					LocalNilEv: nilEv,
					AssignPos:  assignPos,
				}),
			}
			if isNonNilOut {
				out.slot.LocalNilEv = false
				out.slot.Unguarded = OriginSet{}
			}
			out.hasSlot = true
			if hasPrior && !isNonNilOut {
				sub := Tier1CopyNonStableMap
				if isTooDeepStable {
					sub = Tier1CopyDepthGt3
				}
				f.applyNonStableCopyTier(&out, nsID, sub, formatExprDisplay(f.fset(), r), r.Pos(), preAssign)
			}
			return out
		}

		// Non-stable slice/array index xs[i+1].
		fact := f.evalContainerExprFact(idx.X, preAssign, false)
		if !fact.hasPolicy() {
			if pol, d, okP := f.evalContainerExprPolicyWithEffects(idx.X, preAssign, fact, nil); okP {
				fact.setPolicy(pol)
				if !fact.hasExportedDepth {
					fact.exportedDepth = d
					fact.hasExportedDepth = true
				}
			}
		}
		if fact.hasPolicy() {
			slot := fact.policy.EffectiveSlotState()
			if isNonNilOut {
				slot.LocalNilEv = false
				slot.Unguarded = OriginSet{}
			}
			out.slot = slot
			out.hasSlot = true
			f.applyContainerImprecisionToPath(&out, fact, formatExprDisplay(f.fset(), idx.X), -1, false)
		} else if fact.knownZeroInit {
			out.slot = makeSlotFromToken(OriginToken{
				Kind:       OriginZeroValueLocal,
				Depth:      ExportedDepthInf,
				LocalNilEv: true,
				AssignPos:  assignPos,
			}, isNonNilOut)
			out.hasSlot = true
		} else {
			out.slot = makeSlotFromToken(OriginToken{
				Kind:      OriginElementOfSliceArray,
				Depth:     ExportedDepthInf,
				AssignPos: assignPos,
			}, isNonNilOut)
			out.hasSlot = true
		}
		if nsID, entry, okNS := f.nonStable.lookup(f.info, f.fset(), r); okNS && !entry.usesAnyVar(allEffects) {
			if preAssign.nonStableChecked.has(nsID) || preAssign.nonStableCovered.has(nsID) {
				if preAssign.nonStableCovered.has(nsID) {
					out.slot.LocalNilEv = false
					out.slot.Unguarded = out.slot.Unguarded.clearLocalNilEv()
				}
				f.applyNonStableCopyTier(&out, nsID, Tier1CopyNonStableExpr, entry.display, r.Pos(), preAssign)
			}
		}
		return out
	}

	// 9. Call expression (single-result call p := getUser(), or N==0 (*[0]T)(s)).
	if call, isCall := r.(*ast.CallExpr); isCall {
		kind := OriginLocalVar
		if isRealCall(f.info, call) {
			kind = OriginCallResult
		}
		out.slot = makeSlotFromToken(OriginToken{
			Kind:      kind,
			Depth:     ExportedDepthInf,
			AssignPos: assignPos,
		}, isNonNilOut)
		out.hasSlot = true
		if nsID, entry, okNS := f.nonStable.lookup(f.info, f.fset(), r); okNS && !entry.usesAnyVar(allEffects) {
			if preAssign.nonStableChecked.has(nsID) || preAssign.nonStableCovered.has(nsID) {
				f.applyNonStableCopyTier(&out, nsID, Tier1CopyNonStableCall, entry.display, r.Pos(), preAssign)
			}
		}
		return out
	}

	// 10. Selector expression (depth->3 path copy v := a.B.C.D.E, or non-stable root extension v := getBox().Ptr).
	if _, isSel := r.(*ast.SelectorExpr); isSel {
		if nsID, entry, okNS := f.nonStable.lookup(f.info, f.fset(), r); okNS && !entry.usesAnyVar(allEffects) && preAssign.nonStableLitNil.has(nsID) {
			out.slot = makeSlotFromToken(OriginToken{
				Kind:       OriginExplicitNilAssign,
				Depth:      ExportedDepthInf,
				LocalNilEv: true,
				AssignPos:  assignPos,
			}, isNonNilOut)
			out.hasSlot = true
			return out
		}
		// Compute saturated exportedDepth <= 4 for depth->3 copies rooted at an exported param.
		d := ExportedDepthInf
		if rootObj := f.rootVarOfExpr(r); rootObj != nil {
			if rPID, okR := f.paths.lookupVar(rootObj); okR {
				if rPS, okPS := preAssign.getPathPolicy(rPID); okPS && rPS.hasExportedDepth && rPS.exportedDepth == ExportedDepth0 {
					segD := exprSegmentDepth(f.info, r)
					if segD >= int(ExportedDepthMax) {
						d = ExportedDepthMax
					} else if segD >= 0 {
						d = ExportedDepth(segD)
					}
				}
			}
		}
		out.exportedDepth = d
		out.hasExportedDepth = true
		out.slot = makeSlotFromToken(OriginToken{
			Kind:      OriginStructField,
			Depth:     d,
			AssignPos: assignPos,
		}, isNonNilOut)
		out.hasSlot = true
		if nsID, entry, okNS := f.nonStable.lookup(f.info, f.fset(), r); okNS && !entry.usesAnyVar(allEffects) {
			if preAssign.nonStableChecked.has(nsID) || preAssign.nonStableCovered.has(nsID) {
				sub := Tier1CopyNonStableExpr
				if entry.isTooDeep {
					sub = Tier1CopyDepthGt3
				}
				f.applyNonStableCopyTier(&out, nsID, sub, entry.display, r.Pos(), preAssign)
			}
		}
		return out
	}

	out.slot = makeSlotFromToken(OriginToken{
		Kind:      OriginLocalVar,
		Depth:     ExportedDepthInf,
		AssignPos: assignPos,
	}, isNonNilOut)
	out.hasSlot = true
	return out
}

func (f *funcFlow) applyNonStableCopyTier(
	out *pathPolicyState,
	nsID pathID,
	sub Tier1SubKind,
	srcDisp string,
	fallbackPos token.Pos,
	preAssign flowState,
) {
	out.tier = Tier1Untracked
	out.tier1Sub = sub
	out.sourceExpr = srcDisp
	hasCheck := preAssign.nonStableChecked.has(nsID)
	isCovered := preAssign.nonStableCovered.has(nsID)
	var evPos token.Pos
	if isCovered && !hasCheck {
		out.tier1Reason = Tier1ReasonProvenWrite
		evPos = preAssign.nonStableWritePos(nsID)
	} else {
		out.tier1Reason = Tier1ReasonPriorCheck
		evPos = preAssign.nonStableCheckPos(nsID)
	}
	if !evPos.IsValid() {
		evPos = fallbackPos
	}
	out.sourceLine = f.lineOf(evPos)
}

func (f *funcFlow) rootVarOfExpr(expr ast.Expr) *types.Var {
	cur := unwrapParen(expr)
	for cur != nil {
		switch e := cur.(type) {
		case *ast.Ident:
			v, _ := f.info.ObjectOf(e).(*types.Var)
			return v
		case *ast.SelectorExpr:
			if f.info.Selections[e] == nil {
				return nil
			}
			cur = unwrapParen(e.X)
		case *ast.IndexExpr:
			if isMapType(f.info.TypeOf(e.X)) && isPtrOrMapType(f.info.TypeOf(e)) {
				return nil
			}
			cur = unwrapParen(e.X)
		default:
			return nil
		}
	}
	return nil
}

// applyDirectAssignPolicy updates Phase-2 pathPolicyState for lhsPID = rhs
// (both initial `:=` / `var` definitions and `=` reassignments).
func (f *funcFlow) applyDirectAssignPolicy(
	lhsPID pathID,
	lhsExpr, rhs ast.Expr,
	isReassign bool,
	preAssign flowState,
	allEffects map[types.Object]bool,
	out *flowState,
	ec *evalCtx,
) {
	if ec != nil && ec.hardOnly {
		return
	}
	assignPos := lhsExpr.Pos()
	if rhs != nil && !assignPos.IsValid() {
		assignPos = rhs.Pos()
	}
	isNonNilOut := out.nonNil.has(lhsPID)
	rhsPS := f.evalExprPolicy(rhs, assignPos, preAssign, allEffects, isNonNilOut)

	prevPS, hadPrev := preAssign.getPathPolicy(lhsPID)
	lhsPath := f.paths.pathOf(lhsPID)
	// Preserve structural entry exportedDepth=0 on exported parameters even when
	// reassigned (e.g. `if c == nil { c = defaultConfig() }` keeps exportedDepth(c)==0
	// so unmaterialized `c.DB` still derives OriginExportedParamField per [R-PATH] F2-06).
	if hadPrev && lhsPath.isBare() && prevPS.hasExportedDepth && prevPS.exportedDepth == ExportedDepth0 && prevPS.exportedRoot != "" {
		rhsPS.exportedDepth = ExportedDepth0
		rhsPS.hasExportedDepth = true
		rhsPS.exportedRoot = prevPS.exportedRoot
	}

	if lhsPath.lastField() != nil && isNonNilOut {
		rhsPS.fieldAssignedBeforeAlias = true
	}
	if isNonNilOut && rhs != nil && f.isGuaranteedNonNilExpr(rhs) {
		var structKind OriginKind
		switch {
		case lhsPath.lastField() != nil:
			structKind = OriginStructField
		case lhsPath.isSliceOrArrayIndex():
			structKind = OriginElementOfSliceArray
		case lhsPath.isMapLookup():
			structKind = OriginMapLookup
		case lhsPath.isBare() && isPackageGlobalVar(lhsPath.root):
			structKind = OriginPackageVar
		}
		if structKind != OriginNone {
			rhsPS.slot = makeSlotFromToken(OriginToken{
				Kind:      structKind,
				Depth:     rhsPS.exportedDepth,
				Root:      rhsPS.exportedRoot,
				AssignPos: assignPos,
			}, true)
		}
	}

	// Preserve direct check history across direct reassignment as invalidated
	// (Tier 7), dropping any transferred check history ([R-JOIN] 6-bit table).
	if isReassign && hadPrev {
		directBits := prevPS.checkBits & (chkDirectValid | chkDirectInval | chkMaskedValid | chkMaskedInval)
		if directBits&chkDirectValid != 0 {
			directBits = (directBits &^ chkDirectValid) | chkDirectInval
		}
		rhsPS.checkBits |= directBits
		if directBits != 0 {
			rhsPS.checkLine = minPosLine(prevPS.checkLine, rhsPS.checkLine)
		}
		if !isNonNilOut && (directBits&(chkDirectInval) != 0) && rhsPS.tier == TierAuto {
			rhsPS.tier = Tier7DirectInvalidation
			rhsPS.writePos = assignPos
			rhsPS.writeLine = f.lineOf(assignPos)
		}
	}

	out.setPathPolicy(lhsPID, rhsPS)
}

// recordPrefixKillPolicy updates check history and Tier 6 / Tier 7 metadata on
// strict sub-paths and index-dependent paths before killPathPrefix / killVar
// clears their non-nil facts.
func (f *funcFlow) recordPrefixKillPolicy(state *flowState, targetPrefix canonPath, writePos token.Pos, isWholeStructOrDeref bool, ec *evalCtx) {
	if ec != nil && ec.hardOnly || targetPrefix.root == nil {
		return
	}
	wLine := f.lineOf(writePos)
	// 1. Strict sub-paths (e.g. n.next when n = other, or cfg.DB when cfg = other, or xs[0] when xs = make(...)).
	// Drop any stale materialized slot/depth from the old prefix so unmaterialized
	// sub-paths dynamically observe the new container/struct state while preserving
	// invalidated direct check history for Tier 6 / Tier 7 diagnostics.
	subs := f.paths.strictSubPaths(targetPrefix)
	subs.forEach(func(pid pathID) {
		prevPS, hadPrev := state.getPathPolicy(pid)
		var ps pathPolicyState
		if hadPrev {
			ps.checkBits = prevPS.checkBits
			ps.checkLine = prevPS.checkLine
			ps.invalidateByDirectOrPrefixWrite()
		}
		ps.defPos = writePos
		if ps.hasPriorCheck() {
			if isWholeStructOrDeref {
				ps.tier = Tier7DirectInvalidation
				ps.writePos = writePos
				ps.writeLine = wLine
			} else if isPtrOrMapType(targetPrefix.typ) || isSliceType(targetPrefix.typ) {
				ps.tier = Tier6PrefixOrErrorsAs
				ps.tier6Sub = Tier6SubPrefixReassignment
				ps.prefixBase = targetPrefix.display
				ps.writePos = writePos
				ps.writeLine = wLine
			}
		}
		state.setPathPolicy(pid, ps)
	})

	// 2. Index/key-dependent paths (e.g. items[i] on i++, m[req.ID] on req.ID = x) -> Tier 7 direct invalidation.
	deps := f.paths.pathsDependingOnPrefix(targetPrefix)
	deps.andNot(subs)
	if selfPID, okS := f.paths.lookupPath(targetPrefix); okS {
		deps.clear(selfPID)
	}
	deps.forEach(func(pid pathID) {
		p := f.paths.pathOf(pid)
		ps := f.effectivePathPolicy(pid, *state)
		ps.invalidateByDirectOrPrefixWrite()
		ps.defPos = writePos
		reseedSlotIfNeeded(&ps.slot)
		if p.isMapLookup() {
			tok := OriginToken{Kind: OriginMapLookup, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: writePos}
			ps.slot.LocalNilEv = true
			ps.slot.Unguarded = ps.slot.Unguarded.WithToken(tok)
			ps.slot.Retained = ps.slot.Retained.WithToken(tok)
		}
		if ps.hasPriorCheck() && (ps.tier == TierAuto || ps.tier >= Tier7DirectInvalidation) {
			ps.clearActiveTier()
			ps.tier = Tier7DirectInvalidation
			ps.writePos = writePos
			ps.writeLine = wLine
		}
		state.setPathPolicy(pid, ps)
	})
}

func (ps *pathPolicyState) invalidateByDirectOrPrefixWrite() {
	if ps.checkBits&chkDirectValid != 0 {
		ps.checkBits = (ps.checkBits &^ chkDirectValid) | chkDirectInval
	}
	ps.checkBits &^= chkTransValid | chkTransInval
}

func (ps *pathPolicyState) invalidateNonAssign() {
	if ps.checkBits&chkDirectValid != 0 {
		ps.checkBits = (ps.checkBits &^ chkDirectValid) | chkDirectInval
	}
	if ps.checkBits&chkTransValid != 0 {
		ps.checkBits = (ps.checkBits &^ chkTransValid) | chkTransInval
	}
}

// applyMultiAssignPolicy seeds Phase-2 SlotState for multi-LHS assignments:
//   - v, ok := x.(*T) / v, _ := x.(*T)
//   - v, ok := m[k]   / v, _ := m[k]
//   - p, ok := <-ch
//   - res, err := open() / res, _ := open()
//   - v, ok := errors.AsType[E](err) / v, _ := errors.AsType[E](err)
//   - p, ok := lookup() (multi-result without error)
func (f *funcFlow) applyMultiAssignPolicy(lhs []ast.Expr, rhs ast.Expr, preAssign flowState, out *flowState, ec *evalCtx) {
	if ec != nil && ec.hardOnly || len(lhs) < 2 || rhs == nil {
		return
	}
	r := unwrapParen(rhs)

	setLHS := func(slot int, expr ast.Expr, kind OriginKind, nilEv bool) {
		if isBlankIdent(expr) || f.lhsSlotClobbered(lhs, slot, preAssign) {
			return
		}
		p, st := resolveTrackedPath(f.info, expr)
		if st != pathOK {
			return
		}
		pid, ok := f.paths.lookupPath(p)
		if !ok {
			return
		}
		prevPS, hadPrev := preAssign.getPathPolicy(pid)
		isNonNil := out.nonNil.has(pid)
		ps := pathPolicyState{
			slot: makeSlotFromToken(OriginToken{
				Kind:       kind,
				Depth:      ExportedDepthInf,
				LocalNilEv: nilEv,
				AssignPos:  expr.Pos(),
			}, isNonNil),
			hasSlot:          true,
			exportedDepth:    ExportedDepthInf,
			hasExportedDepth: true,
			defPos:           expr.Pos(),
		}
		if hadPrev && p.isBare() && prevPS.hasExportedDepth && prevPS.exportedDepth == ExportedDepth0 && prevPS.exportedRoot != "" {
			ps.exportedDepth = ExportedDepth0
			ps.exportedRoot = prevPS.exportedRoot
		}
		if hadPrev {
			directBits := prevPS.checkBits & (chkDirectValid | chkDirectInval | chkMaskedValid | chkMaskedInval)
			if directBits&chkDirectValid != 0 {
				directBits = (directBits &^ chkDirectValid) | chkDirectInval
			}
			ps.checkBits = directBits
			if directBits != 0 {
				ps.checkLine = prevPS.checkLine
				if !isNonNil && (directBits&chkDirectInval) != 0 {
					ps.tier = Tier7DirectInvalidation
					ps.writePos = expr.Pos()
					ps.writeLine = f.lineOf(expr.Pos())
				}
			}
		}
		out.setPathPolicy(pid, ps)
	}

	switch x := r.(type) {
	case *ast.TypeAssertExpr:
		// Unchecked/blank-ok comma-ok type assertion has LocalNilEv = true in BOTH modes!
		setLHS(0, lhs[0], OriginTypeAssertion, true)
		if !f.lhsSlotClobbered(lhs, 0, preAssign) {
			if okID := baseIdentOf(lhs[1]); okID != nil && okID.Name != "_" {
				if okObj := f.info.ObjectOf(okID); okObj != nil {
					f.linkStrictOkPolicy(lhs[0], okObj, out)
				}
			}
		}

	case *ast.IndexExpr:
		if isMapType(f.info.TypeOf(x.X)) {
			setLHS(0, lhs[0], OriginMapLookup, true)
			if okID := baseIdentOf(lhs[1]); okID != nil && okID.Name != "_" {
				if okObj := f.info.ObjectOf(okID); okObj != nil {
					if !f.lhsSlotClobbered(lhs, 0, preAssign) {
						f.linkStrictOkPolicy(lhs[0], okObj, out)
					}
					if mkp, mkSt := resolveTrackedPath(f.info, x); mkSt == pathOK {
						var lhsObjs map[types.Object]bool
						for _, le := range lhs {
							if lid := baseIdentOf(le); lid != nil && lid.Name != "_" {
								if lobj := f.info.ObjectOf(lid); lobj != nil {
									if lhsObjs == nil {
										lhsObjs = make(map[types.Object]bool, len(lhs))
									}
									lhsObjs[lobj] = true
								}
							}
						}
						if !mkp.usesAnyObj(lhsObjs) {
							if mkPID, okMK := f.paths.lookupPath(mkp); okMK {
								if _, hasMK := out.getPathPolicy(mkPID); !hasMK {
									out.setPathPolicy(mkPID, f.effectivePathPolicy(mkPID, *out))
								}
								out.addStrictOkTarget(okObj, mkPID)
							}
						}
					}
				}
			}
		}

	case *ast.UnaryExpr:
		if x.Op == token.ARROW {
			setLHS(0, lhs[0], OriginChannelReceive, false)
		}

	case *ast.CallExpr:
		if len(lhs) == 2 && isErrorsAsTypeCall(f.info, x) {
			setLHS(0, lhs[0], OriginCallResult, true)
			return
		}
		tuple, okT := f.info.TypeOf(x).(*types.Tuple)
		isErrRet := okT && tuple.Len() == len(lhs) && implementsError(tuple.At(tuple.Len()-1).Type())
		for i := range len(lhs) {
			if isErrRet && i == len(lhs)-1 {
				// Concrete pointer error slot itself is NOT self-linked as an error-return payload.
				setLHS(i, lhs[i], OriginCallResult, false)
				continue
			}
			if isErrRet {
				setLHS(i, lhs[i], OriginErrorReturnCall, true)
			} else {
				setLHS(i, lhs[i], OriginCallResult, false)
			}
		}
	}
}

func (f *funcFlow) linkStrictOkPolicy(valExpr ast.Expr, okObj types.Object, out *flowState) {
	if isBlankIdent(valExpr) || okObj == nil {
		return
	}
	if p, st := resolveTrackedPath(f.info, valExpr); st == pathOK {
		if p.isBare() && p.root == okObj {
			return
		}
		if pid, found := f.paths.lookupPath(p); found {
			out.addStrictOkTarget(okObj, pid)
		}
	}
}

func (s *flowState) addStrictOkTarget(okObj types.Object, pid pathID) {
	if okObj == nil {
		return
	}
	ps, ok := s.getPathPolicy(pid)
	if !ok {
		return
	}
	ps.okCompanion = okObj
	s.setPathPolicy(pid, ps)
}

func (s *flowState) clearOkCompanionPolicy(okObj types.Object) {
	if okObj == nil || len(s.pathPolicy) == 0 {
		return
	}
	for pid, cur := range s.pathPolicy {
		if cur != nil && cur.okCompanion == okObj {
			ps := *cur
			ps.okCompanion = nil
			cp := ps
			s.pathPolicy[pid] = &cp
		}
	}
}

func (f *funcFlow) onOkIdentBranchPolicy(okObj types.Object, pos token.Pos, whenTrue, whenFalse *flowState, hardOnly bool) {
	if hardOnly || okObj == nil {
		return
	}
	line := f.lineOf(pos)
	if whenTrue != nil && whenTrue.reachable {
		for pid, cur := range whenTrue.pathPolicy {
			if cur == nil || cur.okCompanion != okObj {
				continue
			}
			// On ok == true: in default mode nonNil is promoted via okLinks; in -strict
			// mode comma-ok map lookups and type assertions clear LocalNilEv while keeping
			// their concrete origin in Unguarded so -strict still reports NG001/NG002.
			if !whenTrue.nonNil.has(pid) && !cur.slot.Unguarded.Has(OriginCallResult) {
				ps := *cur
				ps.slot.LocalNilEv = false
				ps.slot.Unguarded = ps.slot.Unguarded.clearLocalNilEv()
				if !ps.equal(*cur) {
					cp := ps
					whenTrue.pathPolicy[pid] = &cp
				}
			}
		}
	}
	if whenFalse != nil && whenFalse.reachable {
		for pid, cur := range whenFalse.pathPolicy {
			if cur == nil || cur.okCompanion != okObj || whenFalse.nonNil.has(pid) {
				continue
			}
			if cur.tier == TierAuto || cur.tier >= Tier5BranchOrFallThrough {
				ps := *cur
				ps.clearActiveTier()
				ps.tier = Tier5BranchOrFallThrough
				ps.tier5Sub = Tier5SubNotOkFallThrough
				ps.writePos = pos
				ps.writeLine = line
				if !ps.equal(*cur) {
					cp := ps
					whenFalse.pathPolicy[pid] = &cp
				}
			}
		}
	}
}

// applyZeroValuePolicy seeds OriginZeroValueLocal / OriginStructField with
// LocalNilEv: true for zero-initialized `var` declarations and omitted struct
// composite literal / `new(Struct)` fields.
func (f *funcFlow) applyZeroValuePolicy(fieldPath canonPath, fldType types.Type, pos token.Pos, isStructField bool, out *flowState, visited map[*types.Struct]bool) {
	if f == nil || out == nil || !out.reachable || fieldPath.root == nil || fldType == nil || fieldPath.depth > maxTrackedPathDepth {
		return
	}
	if isSliceType(fldType) {
		if cid, okC := f.containers.lookup(fieldPath); okC {
			fact := f.getContainerFact(*out, cid)
			pol := NewContainerPolicyState(OriginSet{})
			ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
			fact.setPolicy(pol)
			out.setContainerFact(cid, fact)
		}
		return
	}
	if isMapType(fldType) {
		if pid, okP := f.paths.lookupPath(fieldPath); okP {
			kind := OriginZeroValueLocal
			if isStructField {
				kind = OriginStructField
			}
			out.setPathPolicy(pid, pathPolicyState{
				slot: makeSlotFromToken(OriginToken{
					Kind:       kind,
					Depth:      ExportedDepthInf,
					LocalNilEv: true,
					AssignPos:  pos,
				}, out.nonNil.has(pid)),
				hasSlot:          true,
				exportedDepth:    ExportedDepthInf,
				hasExportedDepth: true,
				defPos:           pos,
			})
		}
		if cid, okC := f.containers.lookup(fieldPath); okC {
			fact := f.getContainerFact(*out, cid)
			pol := NewContainerPolicyState(OriginSet{})
			ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
			fact.setPolicy(pol)
			out.setContainerFact(cid, fact)
		}
		return
	}
	if n, isArr := isArrayType(fldType); isArr {
		if cid, okC := f.containers.lookup(fieldPath); okC {
			fact := f.getContainerFact(*out, cid)
			pol := NewContainerPolicyState(OriginSet{})
			if n > 0 && isPtrOrMapType(containerElemType(fldType)) {
				ApplyCompleteOverwriteTriggerD(&pol, true, OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, pos))
			} else {
				ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
			}
			fact.setPolicy(pol)
			out.setContainerFact(cid, fact)
		}
		return
	}
	if isPointerType(fldType) {
		if pid, okP := f.paths.lookupPath(fieldPath); okP {
			kind := OriginZeroValueLocal
			if isStructField {
				kind = OriginStructField
			}
			out.setPathPolicy(pid, pathPolicyState{
				slot: makeSlotFromToken(OriginToken{
					Kind:       kind,
					Depth:      ExportedDepthInf,
					LocalNilEv: true,
					AssignPos:  pos,
				}, out.nonNil.has(pid)),
				hasSlot:          true,
				exportedDepth:    ExportedDepthInf,
				hasExportedDepth: true,
				defPos:           pos,
			})
		}
		return
	}
	if st, isSt := fldType.Underlying().(*types.Struct); isSt {
		if visited[st] {
			return
		}
		if visited == nil {
			visited = make(map[*types.Struct]bool)
		}
		visited[st] = true
		defer delete(visited, st)
		for i := range st.NumFields() {
			fld := st.Field(i)
			fp := fieldPath.appendField(fld)
			if fp.depth > maxTrackedPathDepth {
				continue
			}
			f.applyZeroValuePolicy(fp, fld.Type(), pos, true, out, visited)
		}
	}
}

// applyRangeBodyPolicy seeds Phase-2 SlotState and container imprecision on
// `for k, v := range X` at KindRangeBody entry.
func (f *funcFlow) applyRangeBodyPolicy(rs *ast.RangeStmt, preState flowState, state *flowState, ec *evalCtx) {
	if ec != nil && ec.hardOnly || rs == nil || rs.X == nil || !state.reachable {
		return
	}
	xType := f.info.TypeOf(rs.X)
	if xType == nil {
		return
	}

	// Channel range (`for p := range ch`) binds Key!
	if f.isRangeOverChan(rs) {
		if rs.Key != nil && !isBlankIdent(rs.Key) {
			if kID := baseIdentOf(rs.Key); kID != nil {
				if kPID, okK := f.paths.lookupVar(f.info.ObjectOf(kID)); okK {
					state.setPathPolicy(kPID, pathPolicyState{
						slot: makeSlotFromToken(OriginToken{
							Kind:      OriginChannelReceive,
							Depth:     ExportedDepthInf,
							AssignPos: rs.Key.Pos(),
						}, state.nonNil.has(kPID)),
						hasSlot:          true,
						exportedDepth:    ExportedDepthInf,
						hasExportedDepth: true,
						defPos:           rs.Key.Pos(),
					})
				}
			}
		}
		return
	}

	// Go 1.23+ iterator function range (`for k, v := range seq`).
	if f.isRangeOverFunc(rs) {
		for _, expr := range []ast.Expr{rs.Key, rs.Value} {
			if expr == nil || isBlankIdent(expr) {
				continue
			}
			if id := baseIdentOf(expr); id != nil {
				if pid, okP := f.paths.lookupVar(f.info.ObjectOf(id)); okP {
					state.setPathPolicy(pid, pathPolicyState{
						slot: makeSlotFromToken(OriginToken{
							Kind:      OriginRangeElement,
							Depth:     ExportedDepthInf,
							AssignPos: expr.Pos(),
						}, state.nonNil.has(pid)),
						hasSlot:          true,
						isRangeRead:      true,
						exportedDepth:    ExportedDepthInf,
						hasExportedDepth: true,
						defPos:           expr.Pos(),
					})
				}
			}
		}
		return
	}

	// Map key range (`for k := range m` when map key itself is a pointer).
	if isMapType(xType) && rs.Key != nil && !isBlankIdent(rs.Key) {
		if kID := baseIdentOf(rs.Key); kID != nil {
			if kPID, okK := f.paths.lookupVar(f.info.ObjectOf(kID)); okK {
				state.setPathPolicy(kPID, pathPolicyState{
					slot: makeSlotFromToken(OriginToken{
						Kind:      OriginRangeElement,
						Depth:     ExportedDepthInf,
						AssignPos: rs.Key.Pos(),
					}, state.nonNil.has(kPID)),
					hasSlot:          true,
					isRangeRead:      true,
					exportedDepth:    ExportedDepthInf,
					hasExportedDepth: true,
					defPos:           rs.Key.Pos(),
				})
			}
		}
	}

	// Slice / array / array-ptr / map value range (`for _, v := range xs`).
	if rs.Value == nil || isBlankIdent(rs.Value) {
		return
	}
	vID := baseIdentOf(rs.Value)
	if vID == nil {
		return
	}
	vObj := f.info.ObjectOf(vID)
	if vObj == nil {
		return
	}
	fact := f.evalContainerExprFact(rs.X, preState, false)
	isNonNil := false
	if vPID, okV := f.paths.lookupVar(vObj); okV {
		isNonNil = state.nonNil.has(vPID)
		var slot SlotState
		if fact.hasPolicy() {
			slot = fact.policy.EffectiveSlotState()
		} else if fact.knownZeroInit {
			slot = makeSlotFromToken(OriginToken{
				Kind:       OriginZeroValueLocal,
				Depth:      ExportedDepthInf,
				LocalNilEv: true,
				AssignPos:  rs.Value.Pos(),
			}, false)
		} else {
			slot = makeSlotFromToken(OriginToken{
				Kind:      OriginRangeElement,
				Depth:     ExportedDepthInf,
				AssignPos: rs.Value.Pos(),
			}, false)
		}
		if isNonNil {
			slot.LocalNilEv = false
			slot.Unguarded = OriginSet{}
		}
		elemD := ExportedDepthInf
		var elemRoot string
		if fact.hasExportedDepth && !isMapType(xType) {
			elemD = StepExportedDepth(fact.exportedDepth)
			if srcP, st := decomposePath(f.info, rs.X); st == pathOK && srcP.root != nil {
				elemRoot = srcP.root.Name()
			}
		}
		ps := pathPolicyState{
			slot:             slot,
			hasSlot:          true,
			isRangeRead:      true,
			exportedDepth:    elemD,
			hasExportedDepth: true,
			exportedRoot:     elemRoot,
			defPos:           rs.Value.Pos(),
		}
		if !isNonNil && !state.knownNil.has(vPID) && !fact.allElemsKnownNil {
			f.applyContainerImprecisionToPath(&ps, fact, formatExprDisplay(f.fset(), rs.X), -1, false)
		}
		state.setPathPolicy(vPID, ps)
	} else if vVar, okVar := vObj.(*types.Var); okVar {
		// Value-struct range element (`for _, b := range boxes` where Box has Ptr *T):
		// step exportedDepth onto b so b.Ptr derives depth accurately (POL-02: []Box -> struct field).
		elemD := ExportedDepthInf
		var elemRoot string
		if fact.hasExportedDepth && !isMapType(xType) {
			elemD = StepExportedDepth(fact.exportedDepth)
			if srcP, st := decomposePath(f.info, rs.X); st == pathOK && srcP.root != nil {
				elemRoot = srcP.root.Name()
			}
		}
		bp := bareVarPath(vVar)
		f.paths.strictSubPaths(bp).forEach(func(subPID pathID) {
			sp := f.paths.pathOf(subPID)
			sd := stepPathExportedDepth(sp, 0, elemD)
			kind := OriginStructField
			if sd == ExportedDepth1 {
				kind = OriginExportedParamField
			}
			state.setPathPolicy(subPID, pathPolicyState{
				slot: makeSlotFromToken(OriginToken{
					Kind:      kind,
					Depth:     sd,
					Root:      elemRoot,
					AssignPos: rs.Value.Pos(),
				}, state.nonNil.has(subPID)),
				hasSlot:          true,
				exportedDepth:    sd,
				hasExportedDepth: true,
				exportedRoot:     elemRoot,
				defPos:           rs.Value.Pos(),
			})
		})
	}
}

// applyTypeSwitchPolicy seeds OriginTypeAssertion (LocalNilEv: false) on
// implicit `switch v := x.(type)` case variables.
func (f *funcFlow) applyTypeSwitchPolicy(sw *ast.TypeSwitchStmt, state *flowState, ec *evalCtx) {
	if ec != nil && ec.hardOnly || sw == nil || sw.Body == nil || !state.reachable {
		return
	}
	for _, stmt := range sw.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		implObj := f.info.Implicits[cc]
		if implObj == nil {
			continue
		}
		if pid, okP := f.paths.lookupVar(implObj); okP {
			state.setPathPolicy(pid, pathPolicyState{
				slot: makeSlotFromToken(OriginToken{
					Kind:      OriginTypeAssertion,
					Depth:     ExportedDepthInf,
					AssignPos: cc.Pos(),
				}, state.nonNil.has(pid)),
				hasSlot:          true,
				exportedDepth:    ExportedDepthInf,
				hasExportedDepth: true,
				defPos:           cc.Pos(),
			})
		}
	}
}

// applySelectRecvPolicy seeds OriginChannelReceive (LocalNilEv: false) on
// select receive bindings (`case p := <-ch:` / `case p, ok := <-ch:`).
func (f *funcFlow) applySelectRecvPolicy(comm *ast.AssignStmt, state *flowState, ec *evalCtx) {
	if ec != nil && ec.hardOnly || comm == nil || len(comm.Lhs) == 0 || !state.reachable {
		return
	}
	p, st := resolveTrackedPath(f.info, comm.Lhs[0])
	if st != pathOK {
		return
	}
	if pid, okP := f.paths.lookupPath(p); okP {
		state.setPathPolicy(pid, pathPolicyState{
			slot: makeSlotFromToken(OriginToken{
				Kind:      OriginChannelReceive,
				Depth:     ExportedDepthInf,
				AssignPos: comm.Lhs[0].Pos(),
			}, state.nonNil.has(pid)),
			hasSlot:          true,
			exportedDepth:    ExportedDepthInf,
			hasExportedDepth: true,
			defPos:           comm.Lhs[0].Pos(),
		})
	}
}

// onMayAliasInvalidatePolicy updates Phase-2 SlotState, 6-bit check history,
// and Tier 4 metadata on paths invalidated by a may-alias / derived-backing /
// demoted-link write ([R-INVALIDATE] items 1 & 4a, [R-DOWNGRADE], [R-MSG] Tier 4).
func (f *funcFlow) onMayAliasInvalidatePolicy(state *flowState, affected bitSet, rhs ast.Expr, site ast.Node, pos token.Pos, ec *evalCtx) {
	if ec != nil && ec.hardOnly || affected.isEmpty() || !state.reachable {
		return
	}
	isLitNil := rhs != nil && isNilExpr(f.info, rhs)
	if !isLitNil && rhs != nil {
		if rp, stR := resolveTrackedPath(f.info, rhs); stR == pathOK {
			if rpid, okR := f.paths.lookupPath(rp); okR && state.knownNil.has(rpid) {
				isLitNil = true
			}
		}
	}
	rhsPS := pathPolicyState{}
	hasRHS := rhs != nil
	if hasRHS {
		rhsPS = f.evalExprPolicy(rhs, pos, *state, nil, false)
	}
	line := f.lineOf(pos)
	sel := ClassifyTier4Site(site, false)

	affected.forEach(func(pid pathID) {
		p := f.paths.pathOf(pid)
		ps := f.effectivePathPolicy(pid, *state)
		ps.invalidateNonAssign()
		reseedSlotIfNeeded(&ps.slot)
		isMapLookup := p.isMapLookup()
		hasExplicitPkgNil := p.isBare() && isPackageGlobalVar(p.root) && f.typeCaches != nil && f.typeCaches.pkgVars != nil && f.typeCaches.pkgVars.nilWritten[p.root]
		fallback := OriginLocalVar
		if p.lastField() != nil {
			fallback = OriginStructField
		} else if p.isSliceOrArrayIndex() {
			fallback = OriginElementOfSliceArray
		}

		if isLitNil {
			nilTok := OriginToken{
				Kind:       OriginExplicitNilAssign,
				Depth:      ExportedDepthInf,
				LocalNilEv: true,
				AssignPos:  pos,
			}
			ps.slot.LocalNilEv = true
			ps.slot.Unguarded = ps.slot.Unguarded.WithToken(nilTok)
			ps.slot.Retained = ps.slot.Retained.WithToken(nilTok)
		} else if hasRHS {
			ps.slot = ApplyIndirectDowngrade(ps.slot, isMapLookup, hasExplicitPkgNil, fallback)
			ps.slot = ps.slot.Join(rhsPS.slot)
		} else {
			ps.slot = ApplyIndirectDowngrade(ps.slot, isMapLookup, hasExplicitPkgNil, fallback)
		}
		ps.hasSlot = true

		if ps.tier == TierAuto || ps.tier >= Tier4MayAlias {
			ps.clearActiveTier()
			ps.tier = Tier4MayAlias
			ps.tier4Sel = sel
			ps.writePos = pos
			ps.writeLine = line
		}
		state.setPathPolicy(pid, ps)
	})
}

// onIndirectDowngradeObj applies [R-DOWNGRADE] and Tier 4 metadata to an
// address-taken variable obj (and its sub-paths) mutated by an opaque call,
// `go call`, or indirect pointer write `*q = rhs`.
func (f *funcFlow) onIndirectDowngradeObj(state *flowState, obj types.Object, rhs ast.Expr, site ast.Node, pos token.Pos, ec *evalCtx) {
	if ec != nil && ec.hardOnly || obj == nil || !state.reachable {
		return
	}
	pids := f.paths.pathsDependingOnVar(obj)
	f.onMayAliasInvalidatePolicy(state, pids, rhs, site, pos, ec)
}

// onIndirectDowngradePrefix applies [R-DOWNGRADE] and Tier 4 metadata to tp
// (when includeSelf is true) and all strict sub-paths of tp (e.g. s.connect(),
// load(&s.conn), json.Unmarshal(b, &cfg), json.Unmarshal(b, cfg)).
func (f *funcFlow) onIndirectDowngradePrefix(state *flowState, tp canonPath, includeSelf bool, site ast.Node, pos token.Pos, ec *evalCtx) {
	if ec != nil && ec.hardOnly || tp.root == nil || !state.reachable {
		return
	}
	targets := f.paths.strictSubPaths(tp)
	if includeSelf {
		if selfPID, okS := f.paths.lookupPath(tp); okS {
			targets.set(selfPID)
		}
	}
	f.onMayAliasInvalidatePolicy(state, targets, nil, site, pos, ec)
}

// onErrorsAsCallPolicy applies [R-COND]'s errors.As(err, &target) call-site
// transfer: retains bare target's origin/check/local-nil-evidence while
// invalidating target.* sub-paths with Tier 6 (Tier6SubErrorsAsModification)
// and re-seeding target.* unguardedOrigins without [R-DOWNGRADE].
func (f *funcFlow) onErrorsAsCallPolicy(state *flowState, targetPID pathID, callPos token.Pos, ec *evalCtx) {
	if ec != nil && ec.hardOnly || !state.reachable {
		return
	}
	p := f.paths.pathOf(targetPID)
	if p.root == nil {
		return
	}
	line := f.lineOf(callPos)
	subs := f.paths.strictSubPaths(p)
	subs.forEach(func(spid pathID) {
		ps := f.effectivePathPolicy(spid, *state)
		ps.invalidateNonAssign()
		if !ps.slot.Retained.IsEmpty() {
			ps.slot.Unguarded = ReseedUnguardedOrigins(ps.slot.Retained)
		}
		if ps.slot.Unguarded.HasLocalNilEvidenceOrigin() {
			ps.slot.LocalNilEv = true
		}
		ps.hasSlot = true
		if ps.hasPriorCheck() && (ps.tier == TierAuto || ps.tier >= Tier6PrefixOrErrorsAs) {
			ps.clearActiveTier()
			ps.tier = Tier6PrefixOrErrorsAs
			ps.tier6Sub = Tier6SubErrorsAsModification
			ps.writePos = callPos
			ps.writeLine = line
		}
		state.setPathPolicy(spid, ps)
	})
}

// onNonTargetingOpPolicy transitions in-branch Tier5SubProvenNil on escaped
// paths whose knownNil was just cleared by a NonTargetingOp to
// Tier5SubCallKilledNil citing opPos ([R-COND], [R-MSG] Tier 5).
func (f *funcFlow) onNonTargetingOpPolicy(state *flowState, preKnownNil bitSet, targets bitSet, opPos token.Pos, ec *evalCtx) {
	if ec != nil && ec.hardOnly || !state.reachable || preKnownNil.isEmpty() {
		return
	}
	killedKN := preKnownNil.clone()
	killedKN.intersect(targets)
	killedKN.andNot(state.knownNil)
	if killedKN.isEmpty() {
		return
	}
	line := f.lineOf(opPos)
	killedKN.forEach(func(pid pathID) {
		ps := f.effectivePathPolicy(pid, *state)
		reseedSlotIfNeeded(&ps.slot)
		if ps.tier == Tier5BranchOrFallThrough && ps.tier5Sub == Tier5SubProvenNil {
			ps.tier5Sub = Tier5SubCallKilledNil
			ps.writePos = opPos
			ps.writeLine = line
		}
		state.setPathPolicy(pid, ps)
	})
}

// onNilCompareBranchPolicy updates Phase-2 check history and Tier 5 proven-nil
// state on eqBranch (`target == nil`) and neqBranch (`target != nil`),
// enforcing Tier 4's unified superseding rule ([R-MSG] Tiers 4 & 5).
func (f *funcFlow) onNilCompareBranchPolicy(pid pathID, checkPos token.Pos, eqBranch, neqBranch *flowState, hardOnly, suppressPrior, isDemotedLink, hasTargetingDemote bool) {
	if hardOnly {
		return
	}
	line := f.lineOf(checkPos)
	if eqBranch != nil && eqBranch.reachable {
		ps := f.effectivePathPolicy(pid, *eqBranch)
		if !suppressPrior {
			if isDemotedLink && hasTargetingDemote {
				ps.checkBits |= chkDirectInval
			} else {
				ps.checkBits |= chkDirectValid
			}
			ps.checkLine = minPosLine(ps.checkLine, line)
		}
		reseedSlotIfNeeded(&ps.slot)
		ps.hasSlot = true
		if !isDemotedLink && eqBranch.knownNil.has(pid) && !suppressPrior {
			// Direct == nil supersedes any pre-check Tier 4 reason ([R-MSG] Tier 4 carve-out).
			if ps.tier == TierAuto || ps.tier >= Tier4MayAlias {
				ps.clearActiveTier()
				ps.tier = Tier5BranchOrFallThrough
				ps.tier5Sub = Tier5SubProvenNil
			}
		} else if isDemotedLink && !hasTargetingDemote && !suppressPrior {
			if ps.tier == TierAuto || ps.tier >= Tier5BranchOrFallThrough {
				ps.clearActiveTier()
				ps.tier = Tier5BranchOrFallThrough
				ps.tier5Sub = Tier5SubCallKilledNil
			}
		}
		eqBranch.setPathPolicy(pid, ps)
	}
	if neqBranch != nil && neqBranch.reachable {
		ps := f.effectivePathPolicy(pid, *neqBranch)
		if !suppressPrior {
			ps.checkBits |= chkDirectValid
			ps.checkLine = minPosLine(ps.checkLine, line)
		}
		if neqBranch.nonNil.has(pid) {
			ps.slot.LocalNilEv = false
			ps.slot.Unguarded = OriginSet{}
			ps.clearActiveTier()
		}
		neqBranch.setPathPolicy(pid, ps)
	}
}

// onErrCompareBranchPolicy marks error-linked targets on the `err != nil`
// branch with Tier5SubDirectErrNotNil ([R-MSG] Tier 5).
func (f *funcFlow) onErrCompareBranchPolicy(errObj types.Object, checkPos token.Pos, neqBranch *flowState, hardOnly bool) {
	if hardOnly || errObj == nil || neqBranch == nil || !neqBranch.reachable {
		return
	}
	bs, ok := neqBranch.errLinks[errObj]
	if !ok || bs.isEmpty() {
		return
	}
	line := f.lineOf(checkPos)
	bs.forEach(func(pid pathID) {
		if neqBranch.nonNil.has(pid) {
			return
		}
		ps := f.effectivePathPolicy(pid, *neqBranch)
		if ps.tier == TierAuto || ps.tier >= Tier5BranchOrFallThrough {
			ps.clearActiveTier()
			ps.tier = Tier5BranchOrFallThrough
			ps.tier5Sub = Tier5SubDirectErrNotNil
			ps.companionName = errObj.Name()
			ps.writePos = checkPos
			ps.writeLine = line
		}
		neqBranch.setPathPolicy(pid, ps)
	})
}

// onDispatchImplicitEdges handles two CFG edge-specific policy refinements:
//  1. Implicit false edge of a positive guard (`if p != nil { log() }` with no
//     `else`, where blk.Succs[1].Kind == cfg.KindIfDone): routes Tier 5
//     proven-nil / direct-err-not-nil on the implicit edge to Tier 8
//     branch-merge ([R-MSG] Tiers 4, 5, 8).
//  2. Loop normal-exit edges (`populatedSliceElements(H)` Trigger (a)).
func (f *funcFlow) onDispatchImplicitEdges(blk *cfg.Block, preState flowState, edges *[2]flowState, ec *evalCtx) {
	if blk == nil || (ec != nil && ec.hardOnly) {
		return
	}
	if len(blk.Succs) == 2 && blk.Succs[1] != nil && blk.Succs[1].Kind == cfg.KindIfDone &&
		edges[0].reachable && edges[1].reachable {
		for pid, cur1 := range edges[1].pathPolicy {
			if cur1 == nil {
				continue
			}
			var prePS pathPolicyState
			if prePtr := preState.pathPolicy[pid]; prePtr != nil {
				prePS = *prePtr
			}
			if edges[0].nonNil.has(pid) && !edges[1].nonNil.has(pid) {
				if cur1.tier == Tier5BranchOrFallThrough &&
					(cur1.tier5Sub == Tier5SubProvenNil ||
						cur1.tier5Sub == Tier5SubDirectErrNotNil ||
						cur1.tier5Sub == Tier5SubNotOkFallThrough ||
						cur1.tier5Sub == Tier5SubNotErrorsAsFallThrough) {
					ps1 := *cur1
					ps1.clearActiveTier()
					ps1.tier = Tier8BranchMerge
					cp := ps1
					edges[1].pathPolicy[pid] = &cp
				} else if cur1.tier == Tier4MayAlias && !preState.nonNil.has(pid) {
					// Unified superseding rule (3): positive-guard branch merge on Tier 4 target -> Tier 8.
					if cur1.checkBits > prePS.checkBits {
						ps1 := *cur1
						ps1.clearActiveTier()
						ps1.tier = Tier8BranchMerge
						cp := ps1
						edges[1].pathPolicy[pid] = &cp
					}
				}
			} else if !edges[0].nonNil.has(pid) && !edges[1].nonNil.has(pid) &&
				cur1.tier == Tier5BranchOrFallThrough && cur1.tier5Sub == Tier5SubNotOkFallThrough &&
				(prePS.tier != Tier5BranchOrFallThrough || prePS.tier5Sub != Tier5SubNotOkFallThrough) {
				// Positive `if ok { ... }` with no `else` in -strict mode: neither edge proves
				// non-nil, and there is no explicit `!ok` fall-through body.
				ps1 := *cur1
				ps1.clearActiveTier()
				mergeDiagTierMeta(&ps1, prePS)
				cp := ps1
				edges[1].pathPolicy[pid] = &cp
			}
		}
	}

	// Trigger (a): normal exit edge of a populated loop H.
	if len(f.loopPopSites) > 0 {
		for i, succ := range blk.Succs {
			if !edges[i].reachable || succ == nil {
				continue
			}
			target := f.resolveEdgeTarget(blk, succ)
			f.applyPopulationLoopExitOnEdge(blk, target, &edges[i])
		}
	}
}

// prescanPopulationLoops identifies natural `for` and `range` loops whose body
// populates slice/array elements via the loop's integer index/induction
// variable or whole-container populate operations without writing nil/clear,
// implementing [R-COPY] Trigger (a) (`populatedSliceElements(H)`).
func (f *funcFlow) prescanPopulationLoops(body *ast.BlockStmt) {
	if f == nil || body == nil || f.info == nil {
		return
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if fl, isLit := n.(*ast.FuncLit); isLit {
			return f.inCgoFile && isCgoSynthesizedFuncLit(fl)
		}
		switch loop := n.(type) {
		case *ast.RangeStmt:
			if loop.Body == nil || f.isRangeOverChan(loop) || f.isRangeOverFunc(loop) {
				return true
			}
			var idxObj types.Object
			if loop.Key != nil && !isBlankIdent(loop.Key) {
				if id := baseIdentOf(loop.Key); id != nil {
					if obj := f.info.ObjectOf(id); obj != nil && isIntegerType(obj.Type()) {
						idxObj = obj
					}
				}
			}
			f.collectLoopPopSites(loop, loop.Body, idxObj)
		case *ast.ForStmt:
			if loop.Body == nil {
				return true
			}
			idxObj := f.forLoopInductionVar(loop)
			f.collectLoopPopSites(loop, loop.Body, idxObj)
		}
		return true
	})
}

func (f *funcFlow) forLoopInductionVar(loop *ast.ForStmt) types.Object {
	var postObj types.Object
	switch p := loop.Post.(type) {
	case *ast.IncDecStmt:
		if id := baseIdentOf(p.X); id != nil {
			postObj = f.info.ObjectOf(id)
		}
	case *ast.AssignStmt:
		if len(p.Lhs) == 1 && (p.Tok == token.ADD_ASSIGN || p.Tok == token.SUB_ASSIGN || p.Tok == token.ASSIGN) {
			if id := baseIdentOf(p.Lhs[0]); id != nil {
				postObj = f.info.ObjectOf(id)
			}
		}
	}
	if postObj != nil && isIntegerType(postObj.Type()) {
		return postObj
	}
	if initAssign, ok := loop.Init.(*ast.AssignStmt); ok && len(initAssign.Lhs) == 1 {
		if id := baseIdentOf(initAssign.Lhs[0]); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil && isIntegerType(obj.Type()) && f.bodyMutatesIntVar(loop.Body, obj) {
				return obj
			}
		}
	}
	return nil
}

func (f *funcFlow) bodyMutatesIntVar(body *ast.BlockStmt, target types.Object) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch s := n.(type) {
		case *ast.IncDecStmt:
			if id := baseIdentOf(s.X); id != nil && f.info.ObjectOf(id) == target {
				found = true
			}
		case *ast.AssignStmt:
			for _, l := range s.Lhs {
				if id := baseIdentOf(l); id != nil && f.info.ObjectOf(id) == target {
					found = true
				}
			}
		}
		return !found
	})
	return found
}

func (f *funcFlow) collectLoopPopSites(loopStmt ast.Stmt, loopBody *ast.BlockStmt, idxObj types.Object) {
	var sites []loopPopSite
	disqualified := make(map[string]bool)

	recordSite := func(cp canonPath, pos token.Pos, kind ContainerImprecisionKind, rhs ast.Expr, isClosure bool) {
		if cp.root == nil || containerFamily(cp.typ) != 1 || !isPtrOrMapType(containerElemType(cp.typ)) {
			return
		}
		for i := range sites {
			if sites[i].container.equal(cp) {
				if pos < sites[i].pos {
					sites[i].pos = pos
					sites[i].line = f.lineOf(pos)
					sites[i].kind = kind
				}
				if rhs != nil {
					sites[i].rhsExprs = append(sites[i].rhsExprs, rhs)
				}
				if isClosure {
					sites[i].isClosure = true
				}
				return
			}
		}
		var exprs []ast.Expr
		if rhs != nil {
			exprs = []ast.Expr{rhs}
		}
		sites = append(sites, loopPopSite{
			container: cp,
			pos:       pos,
			line:      f.lineOf(pos),
			kind:      kind,
			rhsExprs:  exprs,
			isClosure: isClosure,
		})
	}

	exprUsesIdx := func(e ast.Expr) bool {
		if idxObj == nil || e == nil {
			return false
		}
		used := false
		ast.Inspect(e, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && f.info.ObjectOf(id) == idxObj {
				used = true
				return false
			}
			return true
		})
		return used
	}

	var scan func(node ast.Node, inClosure bool)
	scan = func(node ast.Node, inClosure bool) {
		ast.Inspect(node, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if fl, isLit := n.(*ast.FuncLit); isLit {
				if fl.Body != nil {
					scan(fl.Body, !f.syncIIFELits[fl])
				}
				return false
			}
			switch s := n.(type) {
			case *ast.AssignStmt:
				if len(s.Lhs) == len(s.Rhs) {
					for i, l := range s.Lhs {
						r := s.Rhs[i]
						idx, isIdx := unwrapParen(l).(*ast.IndexExpr)
						if !isIdx || isMapType(f.info.TypeOf(idx.X)) {
							continue
						}
						baseP, partial, okS := unwrapSharedSliceTarget(f.info, idx.X)
						isDirect := true
						if !okS {
							if ap, st := decomposePath(f.info, idx.X); st == pathOK && containerFamily(ap.typ) == 1 {
								baseP, okS = ap, true
							}
						} else if partial {
							isDirect = false
						}
						if !okS {
							continue
						}
						if isNilExpr(f.info, r) {
							disqualified[baseP.canonDisplay] = true
							continue
						}
						if exprUsesIdx(idx.Index) {
							kind := ContainerImprecisionElementWrite
							if !isDirect {
								kind = ContainerImprecisionAliasingWrite
							}
							recordSite(baseP, s.Pos(), kind, r, inClosure)
						}
					}
				}
			case *ast.CallExpr:
				if isBuiltinCall(f.info, s, "clear") && len(s.Args) == 1 {
					if bp, _, okS := unwrapSharedSliceTarget(f.info, s.Args[0]); okS {
						disqualified[bp.canonDisplay] = true
					}
					return true
				}
				if isBuiltinCall(f.info, s, "append") {
					return true
				}
				if isBuiltinCall(f.info, s, "copy") && len(s.Args) == 2 {
					if bp, partial, okS := unwrapSharedSliceTarget(f.info, s.Args[0]); okS && !partial {
						recordSite(bp, s.Pos(), ContainerImprecisionMutatingCall, nil, inClosure)
					}
					return true
				}
				if !isRealCall(f.info, s) {
					return true
				}
				for _, arg := range s.Args {
					a := unwrapParen(arg)
					if u, isAddr := a.(*ast.UnaryExpr); isAddr && u.Op == token.AND {
						if idx, isIdx := unwrapParen(u.X).(*ast.IndexExpr); isIdx && exprUsesIdx(idx.Index) {
							if bp, st := decomposePath(f.info, idx.X); st == pathOK && containerFamily(bp.typ) == 1 {
								recordSite(bp, s.Pos(), ContainerImprecisionMutatingCall, nil, inClosure)
							}
						}
					}
				}
			}
			return true
		})
	}
	scan(loopBody, false)

	var kept []loopPopSite
	for _, site := range sites {
		if !disqualified[site.container.canonDisplay] {
			kept = append(kept, site)
		}
	}
	if len(kept) > 0 {
		if f.loopPopSites == nil {
			f.loopPopSites = make(map[ast.Stmt][]loopPopSite)
		}
		f.loopPopSites[loopStmt] = kept
	}
}

func (f *funcFlow) applyPopulationLoopExitOnEdge(src, dst *cfg.Block, state *flowState) {
	if len(f.loopPopSites) == 0 || src == nil || dst == nil || !state.reachable {
		return
	}
	var loopStmt ast.Stmt
	switch dst.Kind {
	case cfg.KindRangeDone, cfg.KindForDone:
		loopStmt = dst.Stmt
	}
	if loopStmt == nil {
		return
	}
	sites := f.loopPopSites[loopStmt]
	if len(sites) == 0 {
		return
	}
	for _, site := range sites {
		cid, okC := f.containers.lookup(site.container)
		if !okC {
			continue
		}
		fact := f.getContainerFact(*state, cid).clone()
		fact.knownZeroInit = false
		fact.allElemsKnownNil = false
		pol := f.effectiveContainerPolicy(cid, *state).Clone()

		var loopWritten SlotState
		hasWritten := false
		for _, rhs := range site.rhsExprs {
			rhsPS := f.evalExprPolicy(rhs, site.pos, *state, nil, f.isGuaranteedNonNilRHS(rhs, *state, false))
			loopWritten = loopWritten.Join(rhsPS.slot)
			hasWritten = true
		}
		ApplyLoopExitTriggerA(&pol, loopWritten, hasWritten)
		if site.isClosure {
			pol.ClosureImprecision = pol.ClosureImprecision.Join(ClosureImprecision{
				Present:       true,
				Line:          site.line,
				Pos:           site.pos,
				ContainerDisp: site.container.display,
				Scope:         ClosureWriteScope{All: true},
			})
		} else if !fact.allElemsHard {
			pol.Tier4Imprecision = pol.Tier4Imprecision.Join(Tier4Imprecision{
				Present:       true,
				Kind:          site.kind,
				Line:          site.line,
				Pos:           site.pos,
				ContainerDisp: site.container.display,
			})
		}
		fact.setPolicy(pol)
		fact.branchMergeLine = 0
		fact.branchMergePos = token.NoPos
		state.setContainerFact(cid, fact)

		// Clear knownNil on materialized element paths of site.container.
		elems := f.paths.pathsInContainer(site.container)
		elems.forEach(func(epid pathID) {
			ep := f.paths.pathOf(epid)
			if len(ep.segs) == len(site.container.segs)+1 {
				state.knownNil.clear(epid)
				if eps, okP := state.getPathPolicy(epid); okP {
					eps.slot = DowngradeLocalNil(eps.slot)
					if hasWritten {
						eps.slot = eps.slot.Join(loopWritten)
					}
					f.applyContainerImprecisionToPath(&eps, fact, site.container.display, -1, false)
					state.setPathPolicy(epid, eps)
				}
			}
		})
	}
}

// evalContainerExprPolicy computes the Phase-2 ContainerPolicyState and
// ExportedDepth for an arbitrary container expression.
func (f *funcFlow) evalContainerExprPolicy(expr ast.Expr, preState flowState, outFact containerFact) (ContainerPolicyState, ExportedDepth, bool) {
	return f.evalContainerExprPolicyWithEffects(expr, preState, outFact, nil)
}

func (f *funcFlow) evalContainerExprPolicyWithEffects(expr ast.Expr, preState flowState, outFact containerFact, allEffects map[types.Object]bool) (ContainerPolicyState, ExportedDepth, bool) {
	if expr == nil || f.info == nil {
		return NewContainerPolicyState(OriginSet{}), ExportedDepthInf, false
	}
	r := unwrapParen(expr)
	t := f.info.TypeOf(r)
	if outFact.allElemsHard || outFact.knownLen == 0 || isNilExpr(f.info, r) {
		pol := NewContainerPolicyState(OriginSet{})
		ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
		return pol, ExportedDepthInf, true
	}

	switch x := r.(type) {
	case *ast.CompositeLit:
		blockAll := allEffects == nil && exprHasSideEffectCallOrRecv(f.info, x)
		pol := NewContainerPolicyState(OriginSet{})
		if isMapType(t) {
			for _, elt := range x.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					g := f.isGuaranteedNonNilLitElem(kv.Value, preState, false, allEffects, blockAll)
					rps := f.evalExprPolicy(kv.Value, kv.Value.Pos(), preState, allEffects, g)
					pol.ElemOverflow = pol.ElemOverflow.Join(rps.slot)
				}
			}
			return pol, ExportedDepthInf, true
		}
		explicitLen := -1
		if n, isArr := isArrayType(t); isArr {
			explicitLen = int(n)
		}
		seen := make(map[int]bool, len(x.Elts))
		curIdx, maxIdx := 0, -1
		for _, elt := range x.Elts {
			valExpr := elt
			idx := curIdx
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if cVal, ok := intConstVal(f.info, kv.Key); ok {
					if v, exact := constant.Int64Val(cVal); exact && v >= 0 {
						idx = int(v)
					}
				}
				valExpr = kv.Value
			}
			seen[idx] = true
			if idx > maxIdx {
				maxIdx = idx
			}
			curIdx = idx + 1
			g := f.isGuaranteedNonNilLitElem(valExpr, preState, false, allEffects, blockAll)
			rps := f.evalExprPolicy(valExpr, valExpr.Pos(), preState, allEffects, g)
			if outFact.knownLen > 0 && outFact.knownLen <= MaxTrackedContainerSlots && idx < MaxTrackedContainerSlots {
				pol.SetConstSlot(idx, rps.slot)
			} else {
				pol.ElemOverflow = pol.ElemOverflow.Join(rps.slot)
			}
		}
		totalLen := maxIdx + 1
		if explicitLen >= 0 {
			totalLen = explicitLen
		}
		if len(seen) < totalLen {
			pol.ElemInitNilEv = true
			pol.ElemInitOrigins = OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, x.Pos())
		}
		return pol, ExportedDepthInf, true

	case *ast.UnaryExpr:
		if x.Op == token.AND {
			return f.evalContainerExprPolicyWithEffects(x.X, preState, outFact, allEffects)
		}

	case *ast.SliceExpr:
		srcFact := f.evalContainerExprFactScoped(x.X, preState, false, allEffects, multiAssignScope{}, false)
		srcPol, srcD, _ := f.evalContainerExprPolicyWithEffects(x.X, preState, srcFact, allEffects)
		pol := srcPol.Clone()
		pol.UniversalFold()
		if outFact.allElemsSoft {
			imprec := pol.Imprecision()
			ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
			pol.ClosureImprecision = imprec.ClosureWrite
			pol.Tier4Imprecision = imprec.Tier4
		}
		return pol, srcD, true

	case *ast.CallExpr:
		if isBuiltinCall(f.info, x, "make") {
			pol := NewContainerPolicyState(OriginSet{})
			if isSliceType(t) && outFact.knownLen != 0 && isPtrOrMapType(containerElemType(t)) {
				ApplyCompleteOverwriteTriggerD(&pol, true, OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, x.Pos()))
			} else {
				ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
			}
			return pol, ExportedDepthInf, true
		}
		if isBuiltinCall(f.info, x, "new") && len(x.Args) == 1 {
			argTV, okArg := f.info.Types[x.Args[0]]
			if okArg && argTV.IsType() {
				pol := NewContainerPolicyState(OriginSet{})
				if arrLen, isArr := isArrayPtrType(t); isArr && arrLen > 0 && isPtrOrMapType(containerElemType(t)) {
					ApplyCompleteOverwriteTriggerD(&pol, true, OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, x.Pos()))
				} else {
					ApplyCompleteOverwriteTriggerD(&pol, false, OriginSet{})
				}
				return pol, ExportedDepthInf, true
			}
			// Go 1.26+ new(expr) value form: derive from expr rather than assuming zero values.
			if _, isArr := isArrayPtrType(t); isArr && okArg && argTV.Type != nil && !isPointerType(argTV.Type) {
				return f.evalContainerExprPolicyWithEffects(x.Args[0], preState, outFact, allEffects)
			}
			return NewContainerPolicyState(OriginSet{}), ExportedDepthInf, true
		}
		if isBuiltinCall(f.info, x, "append") && len(x.Args) >= 1 {
			blockAll := allEffects == nil && exprHasSideEffectCallOrRecv(f.info, x)
			baseFact := f.evalContainerExprFactScoped(x.Args[0], preState, false, allEffects, multiAssignScope{}, false)
			basePol, baseD, _ := f.evalContainerExprPolicyWithEffects(x.Args[0], preState, baseFact, allEffects)
			if len(x.Args) == 1 {
				return basePol, baseD, true
			}
			pol := basePol.Clone()
			if x.Ellipsis.IsValid() && len(x.Args) == 2 {
				otherFact := f.evalContainerExprFactScoped(x.Args[1], preState, false, allEffects, multiAssignScope{}, false)
				otherPol, otherD, _ := f.evalContainerExprPolicyWithEffects(x.Args[1], preState, otherFact, allEffects)
				pol.UniversalFold()
				otherCopy := otherPol.Clone()
				otherCopy.UniversalFold()
				pol = pol.Join(otherCopy)
				return pol, MinExportedDepth(baseD, otherD), true
			}
			if baseFact.knownLen >= 0 && outFact.knownLen > 0 && outFact.knownLen <= MaxTrackedContainerSlots {
				for j, arg := range x.Args[1:] {
					g := f.isGuaranteedNonNilLitElem(arg, preState, false, allEffects, blockAll)
					rps := f.evalExprPolicy(arg, arg.Pos(), preState, allEffects, g)
					pol.SetConstSlot(baseFact.knownLen+j, rps.slot)
				}
			} else {
				pol.UniversalFold()
				for _, arg := range x.Args[1:] {
					g := f.isGuaranteedNonNilLitElem(arg, preState, false, allEffects, blockAll)
					rps := f.evalExprPolicy(arg, arg.Pos(), preState, allEffects, g)
					pol.ElemOverflow = pol.ElemOverflow.Join(rps.slot)
				}
			}
			return pol, baseD, true
		}
		if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
			srcFact := f.evalContainerExprFactScoped(x.Args[0], preState, false, allEffects, multiAssignScope{}, false)
			srcPol, srcD, _ := f.evalContainerExprPolicyWithEffects(x.Args[0], preState, srcFact, allEffects)
			pol := srcPol.Clone()
			if outFact.knownLen < 0 || outFact.knownLen > MaxTrackedContainerSlots || srcFact.knownLen < 0 || srcFact.knownLen > MaxTrackedContainerSlots {
				pol.UniversalFold()
			}
			return pol, srcD, true
		}
	}

	if p, st := decomposePath(f.info, r); st == pathOK {
		if cid, okC := f.containers.lookup(p); okC && !p.usesAnyObj(allEffects) {
			cf := f.getContainerFact(preState, cid)
			d := ExportedDepthInf
			if cf.hasExportedDepth {
				d = cf.exportedDepth
			}
			if cf.hasPolicy() {
				return cf.policy.Clone(), d, true
			}
		}
	}
	return NewContainerPolicyState(OriginSet{}), ExportedDepthInf, true
}

func convertOuterLocalToCaptured(s OriginSet) OriginSet {
	if !s.Has(OriginLocalVar) {
		return s
	}
	tok, _ := s.TokenFor(OriginLocalVar)
	var out OriginSet
	for _, t := range s.Tokens() {
		if t.Kind == OriginLocalVar {
			continue
		}
		out = out.WithToken(t)
	}
	return out.WithToken(OriginToken{
		Kind:       OriginCapturedLocal,
		Depth:      tok.Depth,
		LocalNilEv: tok.LocalNilEv,
		AssignPos:  tok.AssignPos,
	})
}

func convertOuterTierToCarriedClosure(ps *pathPolicyState) {
	switch ps.tier {
	case Tier1Untracked:
		if ps.tier1Sub.isCopy() {
			ps.tier = Tier3ClosureImprecision
			ps.tier3Sub = Tier3SubCarriedLimitation5Copy
		}
	case Tier4MayAlias:
		ps.tier = Tier3ClosureImprecision
		ps.tier3Sub = Tier3SubCarriedLimitation3
	case Tier5BranchOrFallThrough:
		if ps.tier5Sub >= Tier5SubNilFallThrough && ps.tier5Sub <= Tier5SubNotErrorsAsFallThrough {
			ps.carriedFallThroughCond = ps.tier5Sub
			ps.carriedCheckLine = ps.checkLine
			if ps.carriedCheckLine <= 0 {
				ps.carriedCheckLine = ps.writeLine
			}
			ps.isCarriedEnclosingCheck = true
			ps.tier = Tier3ClosureImprecision
			ps.tier3Sub = Tier3SubCarriedLimitation1
		}
	case Tier8BranchMerge:
		ps.tier = Tier3ClosureImprecision
		ps.tier3Sub = Tier3SubCarriedBranchMerge
	}
}

// applyClosureEntryPolicy projects enclosing Phase-2 provenance, local
// nil-evidence, check history, and [R-CLOSURE]/[R-DEFER] Tiers 2–3 metadata
// into a non-IIFE FuncLit's entry flowState.
func (f *funcFlow) applyClosureEntryPolicy(seed *closureEntrySeed, entryState *flowState) {
	if f == nil || seed == nil || entryState == nil || !entryState.reachable || seed.parentPaths == nil {
		return
	}

	// 1. Bare & compound paths captured from parentPaths.
	for i := range f.paths.len() {
		dstPID := pathID(i)
		p := f.paths.pathOf(dstPID)
		if p.root == nil || isPackageGlobalVar(p.root) || f.localDefs[p.root] || f.funcSigDefs[p.root] {
			continue
		}

		if p.isBare() && seed.inheritableObjs[p.root] {
			if srcPID, okS := seed.parentPaths.lookupVar(p.root); okS {
				if srcPS, okPS := seed.state1b.getPathPolicy(srcPID); okPS {
					cp := srcPS
					cp.okCompanion = nil
					convertOuterTierToCarriedClosure(&cp)
					if entryState.nonNil.has(dstPID) {
						cp.slot.LocalNilEv = false
						cp.slot.Unguarded = OriginSet{}
						cp.clearActiveTier()
					}
					entryState.setPathPolicy(dstPID, cp)
				}
			}
			continue
		}

		// Non-inherited bare or compound captured path.
		srcPID, hasSrc := seed.parentPaths.lookupPath(p)
		var srcPS pathPolicyState
		if hasSrc {
			srcPS, _ = seed.state1b.getPathPolicy(srcPID)
		} else if !p.isBare() {
			if rootSrcPID, okR := seed.parentPaths.lookupVar(p.root); okR {
				if rPS, okRPS := seed.state1b.getPathPolicy(rootSrcPID); okRPS && rPS.hasExportedDepth {
					srcPS.exportedDepth = stepPathExportedDepth(p, 0, rPS.exportedDepth)
					srcPS.hasExportedDepth = true
					srcPS.exportedRoot = rPS.exportedRoot
					srcPS.defPos = rPS.defPos
				}
			}
		}

		var dstPS pathPolicyState
		dstPS.exportedDepth = srcPS.exportedDepth
		dstPS.hasExportedDepth = srcPS.hasExportedDepth
		dstPS.exportedRoot = srcPS.exportedRoot
		dstPS.defPos = srcPS.defPos
		if !dstPS.defPos.IsValid() {
			dstPS.defPos = p.root.Pos()
		}

		// Lost enclosing ok/range presence link on m[k] ([R-CLOSURE], Tier 3).
		if p.isMapLookup() && hasSrc && seed.state1b.nonNil.has(srcPID) && !entryState.nonNil.has(dstPID) {
			dstPS.slot = makeSlotFromToken(OriginToken{
				Kind:      OriginCapturedMapLookup,
				Depth:     ExportedDepthInf,
				AssignPos: dstPS.defPos,
			}, false)
			dstPS.hasSlot = true
			dstPS.tier = Tier3ClosureImprecision
			dstPS.tier3Sub = Tier3SubNonInheritedPresenceLink
			entryState.setPathPolicy(dstPID, dstPS)
			continue
		}

		baseRet := convertOuterLocalToCaptured(srcPS.slot.Retained)
		if baseRet.IsEmpty() {
			fallbackKind := OriginCapturedLocal
			if !p.isBare() {
				if dstPS.hasExportedDepth && dstPS.exportedDepth == ExportedDepth1 {
					fallbackKind = OriginExportedParamField
				} else if p.isSliceOrArrayIndex() {
					fallbackKind = OriginElementOfSliceArray
				} else {
					fallbackKind = OriginStructField
				}
			}
			baseRet = (OriginSet{}).WithToken(OriginToken{
				Kind:      fallbackKind,
				Depth:     dstPS.exportedDepth,
				Root:      dstPS.exportedRoot,
				AssignPos: dstPS.defPos,
			})
		}
		dstPS.preCaptureRetained = baseRet

		if p.isBare() {
			pw, hasPW := seed.postWrites[p.root]
			switch {
			case hasPW && pw.isLitNil:
				nilTok := OriginToken{
					Kind:       OriginExplicitNilAssign,
					Depth:      ExportedDepthInf,
					LocalNilEv: true,
					AssignPos:  pw.pos,
				}
				dstPS.slot = SlotState{
					LocalNilEv: true,
					Unguarded:  baseRet.WithToken(nilTok),
					Retained:   baseRet.WithToken(nilTok),
				}
				dstPS.hasSlot = true
				dstPS.tier = Tier3ClosureImprecision
				dstPS.tier3Sub = Tier3SubPostCreationLiteralNil
				dstPS.writePos = pw.pos
				dstPS.writeLine = pw.line

			case hasPW && pw.isClosureWrite:
				baseSlot := SlotState{LocalNilEv: srcPS.slot.LocalNilEv, Unguarded: baseRet, Retained: baseRet}
				dstPS.slot = ApplyIndirectDowngrade(baseSlot, false, false, OriginCapturedLocal)
				dstPS.hasSlot = true
				dstPS.tier = Tier3ClosureImprecision
				dstPS.tier3Sub = Tier3SubClosureWriteScalar
				dstPS.writePos = pw.pos
				dstPS.writeLine = pw.line

			case hasPW && pw.line > 0:
				baseSlot := SlotState{LocalNilEv: srcPS.slot.LocalNilEv, Unguarded: baseRet, Retained: baseRet}
				dstPS.slot = ApplyIndirectDowngrade(baseSlot, false, false, OriginCapturedLocal)
				dstPS.hasSlot = true
				dstPS.tier = Tier3ClosureImprecision
				dstPS.tier3Sub = Tier3SubPostCreationNonLiteral
				dstPS.writePos = pw.pos
				dstPS.writeLine = pw.line

			default:
				ung := ReseedUnguardedOrigins(baseRet)
				dstPS.slot = SlotState{
					LocalNilEv: srcPS.slot.LocalNilEv || ung.HasLocalNilEvidenceOrigin(),
					Unguarded:  ung,
					Retained:   baseRet,
				}
				dstPS.hasSlot = true
				if hasSrc && seed.carriedCheckPaths.has(srcPID) {
					dstPS.checkBits = chkTransInval
					dstPS.checkLine = srcPS.checkLine
					dstPS.tier = Tier2OuterClosureGuard
				} else if hasSrc && seed.state1b.nonNil.has(srcPID) {
					dstPS.tier = Tier3ClosureImprecision
					dstPS.tier3Sub = Tier3SubNonInheritedNonNilState
				}
			}
			entryState.setPathPolicy(dstPID, dstPS)
			continue
		}

		// Compound captured path.
		ung := ReseedUnguardedOrigins(baseRet)
		dstPS.slot = SlotState{
			LocalNilEv: srcPS.slot.LocalNilEv || ung.HasLocalNilEvidenceOrigin(),
			Unguarded:  ung,
			Retained:   baseRet,
		}
		if p.isSliceOrArrayIndex() || p.isMapLookup() {
			dstPS.hasSlot = false
			dstPS.slot = SlotState{}
		} else {
			dstPS.hasSlot = true
		}
		if hasSrc && seed.carriedCheckPaths.has(srcPID) {
			dstPS.checkBits = chkTransInval
			dstPS.checkLine = srcPS.checkLine
			dstPS.tier = Tier2OuterClosureGuard
		}
		entryState.setPathPolicy(dstPID, dstPS)
	}

	// 2. Direct go/defer call argument provenance inheritance.
	if seed.directCall != nil && seed.lit != nil && seed.lit.Type != nil && seed.lit.Type.Params != nil && !seed.directCall.Ellipsis.IsValid() {
		var params []*ast.Ident
		valid := true
		for _, field := range seed.lit.Type.Params.List {
			if _, isEll := field.Type.(*ast.Ellipsis); isEll {
				valid = false
				break
			}
			if len(field.Names) == 0 {
				params = append(params, nil)
				continue
			}
			params = append(params, field.Names...)
		}
		if valid && len(params) == len(seed.directCall.Args) {
			for idx, pID := range params {
				if pID == nil || pID.Name == "_" {
					continue
				}
				pObj := f.info.Defs[pID]
				paramPID, okP := f.paths.lookupVar(pObj)
				if !okP {
					continue
				}
				arg := seed.directCall.Args[idx]
				isNN := entryState.nonNil.has(paramPID)
				var argPS pathPolicyState
				if f.isGuaranteedNonNilExpr(arg) {
					argPS = pathPolicyState{
						slot:             makeSlotFromToken(OriginToken{Kind: OriginClosureParam, Depth: ExportedDepthInf, AssignPos: pID.Pos()}, true),
						hasSlot:          true,
						exportedDepth:    ExportedDepthInf,
						hasExportedDepth: true,
						defPos:           pID.Pos(),
					}
				} else if isNilExpr(f.info, arg) {
					argPS = pathPolicyState{
						slot:             makeSlotFromToken(OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: pID.Pos()}, isNN),
						hasSlot:          true,
						exportedDepth:    ExportedDepthInf,
						hasExportedDepth: true,
						defPos:           pID.Pos(),
					}
				} else if srcPath, st := resolveTrackedPath(f.info, arg); st == pathOK {
					if srcPID, okS := seed.parentPaths.lookupPath(srcPath); okS {
						if sPS, okSPS := seed.argState1b.getPathPolicy(srcPID); okSPS {
							argPS = sPS
							argPS.okCompanion = nil
							convertOuterTierToCarriedClosure(&argPS)
							if isNN {
								argPS.slot.LocalNilEv = false
								argPS.slot.Unguarded = OriginSet{}
								argPS.clearActiveTier()
							}
						}
					}
				}
				if argPS.hasSlot {
					entryState.setPathPolicy(paramPID, argPS)
				}
			}
		}
	}

	// 3. Named-result defer exit-joined SlotState inheritance ([R-DEFER] F2-21).
	if seed.namedDefer != nil {
		for obj, plan := range seed.namedDefer.plans {
			pid, okP := f.paths.lookupVar(obj)
			if !okP {
				continue
			}
			isNN := entryState.nonNil.has(pid)
			slot := plan.exitSlot
			if slot.IsEmpty() {
				slot = makeSlotFromToken(OriginToken{
					Kind:       OriginNamedResult,
					Depth:      ExportedDepthInf,
					LocalNilEv: true,
					AssignPos:  obj.Pos(),
				}, isNN)
			} else if isNN {
				slot.LocalNilEv = false
				slot.Unguarded = OriginSet{}
			}
			ps := pathPolicyState{
				slot:             slot,
				hasSlot:          true,
				exportedDepth:    ExportedDepthInf,
				hasExportedDepth: true,
				defPos:           obj.Pos(),
			}
			if plan.unstableErrLine > 0 && !isNN {
				ps.tier = Tier3ClosureImprecision
				ps.tier3Sub = Tier3SubUnstableErrDefer
				ps.companionName = plan.unstableErrName
				ps.writeLine = plan.unstableErrLine
			}
			entryState.setPathPolicy(pid, ps)
		}
	}
}

// applyClosureContainerTriggerE updates ContainerPolicyState on targetCID for
// a non-IIFE closure element write ([R-COPY] Trigger (e)).
func (f *funcFlow) applyClosureContainerTriggerE(
	state *flowState,
	targetCID pathID,
	disp string,
	cIdx int,
	isConst, isDerived, guaranteedNonNil, isLitNil bool,
	sitePos token.Pos,
	ec *evalCtx,
) {
	if ec != nil && ec.hardOnly || !state.reachable {
		return
	}
	fact := f.getContainerFact(*state, targetCID).clone()
	pol := f.effectiveContainerPolicy(targetCID, *state).Clone()

	var rhsSlot SlotState
	if isLitNil {
		rhsSlot = makeSlotFromToken(OriginToken{
			Kind:       OriginExplicitNilAssign,
			Depth:      ExportedDepthInf,
			LocalNilEv: true,
			AssignPos:  sitePos,
		}, false)
	} else if guaranteedNonNil {
		rhsSlot = DefaultElemSlotState()
	} else {
		rhsSlot = makeSlotFromToken(OriginToken{
			Kind:      OriginCallResult,
			Depth:     ExportedDepthInf,
			AssignPos: sitePos,
		}, false)
	}

	var scope ClosureWriteScope
	if isConst && !isDerived && cIdx >= 0 && cIdx < MaxTrackedContainerSlots && fact.knownLen > 0 && fact.knownLen <= MaxTrackedContainerSlots {
		scope = ClosureWriteScope{
			SlotMask:  uint16(1) << uint(cIdx),
			WritesNil: isLitNil,
		}
	} else {
		scope = ClosureWriteScope{
			All:               true,
			WritesNil:         isLitNil,
			DerivedConstWrite: isDerived && isConst,
		}
	}
	line := f.lineOf(sitePos)
	ApplyClosureElemWriteTriggerE(&pol, rhsSlot, sitePos, line, disp, scope)
	fact.setPolicy(pol)
	state.setContainerFact(targetCID, fact)
}

func (f *funcFlow) recordClosureMutPos(id pathID, pos token.Pos) {
	if !pos.IsValid() {
		return
	}
	if f.closureMutWritePos == nil {
		f.closureMutWritePos = make(map[pathID]token.Pos)
	}
	f.closureMutWritePos[id] = minPos(f.closureMutWritePos[id], pos)
}

func (f *funcFlow) closureWritePos(id pathID, fallback token.Pos) token.Pos {
	if pos, ok := f.closureMutWritePos[id]; ok && pos.IsValid() {
		return pos
	}
	return fallback
}

// onClosureWritePathsPolicy updates Phase-2 SlotState, check history, and
// Tier 3 closure-write metadata on tracked paths weakly mutated at a non-IIFE
// closure trigger site ([R-CLOSURE], [R-DOWNGRADE], [R-MSG] Tier 3).
func (f *funcFlow) onClosureWritePathsPolicy(
	state *flowState,
	affected bitSet,
	isLitNil, isMapDelete, guaranteedNonNil, isContainerScope bool,
	containerDisp string,
	pos token.Pos,
	ec *evalCtx,
) {
	if ec != nil && ec.hardOnly || affected.isEmpty() || !state.reachable {
		return
	}
	line := f.lineOf(pos)
	affected.forEach(func(pid pathID) {
		if guaranteedNonNil && state.nonNil.has(pid) {
			return
		}
		p := f.paths.pathOf(pid)
		ps := f.effectivePathPolicy(pid, *state)
		ps.invalidateNonAssign()
		reseedSlotIfNeeded(&ps.slot)
		isMapLookup := p.isMapLookup()
		hasExplicitPkgNil := p.isBare() && isPackageGlobalVar(p.root) && f.typeCaches != nil && f.typeCaches.pkgVars != nil && f.typeCaches.pkgVars.nilWritten[p.root]
		fallback := OriginLocalVar
		if p.lastField() != nil {
			fallback = OriginStructField
		} else if p.isSliceOrArrayIndex() {
			fallback = OriginElementOfSliceArray
		}

		if isMapDelete && isMapLookup {
			tok := OriginToken{
				Kind:       OriginMapLookup,
				Depth:      ExportedDepthInf,
				LocalNilEv: true,
				AssignPos:  pos,
			}
			ps.slot.LocalNilEv = true
			ps.slot.Unguarded = ps.slot.Unguarded.WithToken(tok)
			ps.slot.Retained = ps.slot.Retained.WithToken(tok)
		} else if isLitNil {
			tok := OriginToken{
				Kind:       OriginExplicitNilAssign,
				Depth:      ExportedDepthInf,
				LocalNilEv: true,
				AssignPos:  pos,
			}
			ps.slot.LocalNilEv = true
			ps.slot.Unguarded = ps.slot.Unguarded.WithToken(tok)
			ps.slot.Retained = ps.slot.Retained.WithToken(tok)
		} else {
			ps.slot = ApplyIndirectDowngrade(ps.slot, isMapLookup, hasExplicitPkgNil, fallback)
		}
		ps.hasSlot = true
		if ps.defPos > token.NoPos && pos > token.NoPos && ps.defPos != pos {
			ps.hasMultiRD = true
		}
		ps.defPos = minPos(ps.defPos, pos)

		if ps.tier == TierAuto || ps.tier >= Tier3ClosureImprecision {
			ps.clearActiveTier()
			ps.tier = Tier3ClosureImprecision
			if isContainerScope {
				ps.tier3Sub = Tier3SubClosureWriteContainer
				ps.containerDisp = containerDisp
			} else {
				ps.tier3Sub = Tier3SubClosureWriteScalar
			}
			ps.writePos = pos
			ps.writeLine = line
		}
		state.setPathPolicy(pid, ps)
	})
}
