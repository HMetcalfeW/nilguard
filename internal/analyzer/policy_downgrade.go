package analyzer

import (
	"go/token"
	"math/bits"
)

// MaxTrackedContainerSlots bounds per-slot Phase-2 container tracking for
// slices and arrays with compile-time constant length 0 < N <= 16 ([R-COPY]).
const MaxTrackedContainerSlots = 16

// SlotState tracks Phase-2 nil-evidence and origin provenance for a scalar
// target or bounded container slot ([R-COPY], [R-DOWNGRADE]).
type SlotState struct {
	LocalNilEv bool
	Unguarded  OriginSet
	Retained   OriginSet
}

// DefaultElemSlotState returns the clean baseline container overflow state
// (false, {OriginDefaultElement}, {OriginDefaultElement}), never re-seeding an
// exported-boundary origin.
func DefaultElemSlotState() SlotState {
	def := OriginSetOf(OriginDefaultElement, ExportedDepthInf, token.NoPos)
	return SlotState{
		LocalNilEv: false,
		Unguarded:  def,
		Retained:   def,
	}
}

// IsEmpty reports whether s is the zero EmptySlot state (false, empty, empty).
func (s SlotState) IsEmpty() bool {
	return !s.LocalNilEv && s.Unguarded.IsEmpty() && s.Retained.IsEmpty()
}

// Clone returns a deep copy of s.
func (s SlotState) Clone() SlotState {
	return SlotState{
		LocalNilEv: s.LocalNilEv,
		Unguarded:  s.Unguarded.Clone(),
		Retained:   s.Retained.Clone(),
	}
}

// Equal reports whether s and other are identical across all components.
func (s SlotState) Equal(other SlotState) bool {
	return s == other
}

// Join computes the monotone semilattice join (||, Union, Union) of s and other.
func (s SlotState) Join(other SlotState) SlotState {
	if s.IsEmpty() {
		return other
	}
	if other.IsEmpty() {
		return s
	}
	return SlotState{
		LocalNilEv: s.LocalNilEv || other.LocalNilEv,
		Unguarded:  JoinOriginSets(s.Unguarded, other.Unguarded),
		Retained:   JoinOriginSets(s.Retained, other.Retained),
	}
}

// DowngradeLocalNil clears pre-trigger zero/literal local nil-evidence on s,
// stripping local-only literal/zero origins ({explicit nil, zero-initialized local})
// and clearing per-token LocalNilEv from BOTH Unguarded and Retained while
// preserving ExportedBoundary origins, OriginDefaultElement, and other concrete
// origins ([R-COPY]).
func DowngradeLocalNil(s SlotState) SlotState {
	if s.IsEmpty() {
		return SlotState{}
	}
	return SlotState{
		LocalNilEv: false,
		Unguarded:  s.Unguarded.withoutMask(literalOrZeroLocalNilMask).clearLocalNilEv(),
		Retained:   s.Retained.withoutMask(literalOrZeroLocalNilMask).clearLocalNilEv(),
	}
}

// ContainerImprecisionKind classifies Tier 3 and Tier 4 container-level
// imprecision reasons per [R-COPY] and [R-MSG].
type ContainerImprecisionKind uint8

const (
	ContainerImprecisionNone ContainerImprecisionKind = iota
	ContainerImprecisionClosureWrite
	ContainerImprecisionElementWrite
	ContainerImprecisionAliasingWrite
	ContainerImprecisionMutatingCall
)

// ClosureWriteScope models closureWriteScope in P_fin({0..15}) U {ALL} ordered
// by subset inclusion with All absorbing finite SlotMask sets ([R-COPY]).
type ClosureWriteScope struct {
	All               bool
	SlotMask          uint16
	WritesNil         bool
	DerivedConstWrite bool
}

// IsEmpty reports whether no slots are covered by this scope.
func (s ClosureWriteScope) IsEmpty() bool {
	return !s.All && !s.DerivedConstWrite && s.SlotMask == 0
}

// Canonical returns s with DerivedConstWrite widened to All and SlotMask
// normalized to 0 whenever All is true so Go value equality is canonical.
func (s ClosureWriteScope) Canonical() ClosureWriteScope {
	if s.DerivedConstWrite {
		s.All = true
	}
	if s.All {
		s.SlotMask = 0
	}
	return s
}

// Join computes the semilattice join of s and other, with All absorbing finite
// SlotMask sets.
func (s ClosureWriteScope) Join(other ClosureWriteScope) ClosureWriteScope {
	if s.All || other.All || s.DerivedConstWrite || other.DerivedConstWrite {
		return ClosureWriteScope{
			All:               true,
			SlotMask:          0,
			WritesNil:         s.WritesNil || other.WritesNil,
			DerivedConstWrite: s.DerivedConstWrite || other.DerivedConstWrite,
		}
	}
	return ClosureWriteScope{
		All:       false,
		SlotMask:  s.SlotMask | other.SlotMask,
		WritesNil: s.WritesNil || other.WritesNil,
	}
}

// WidenToAll widens any non-empty finite scope to All = true (used by
// UniversalFold and unsafe reslices). Empty scopes remain empty.
func (s ClosureWriteScope) WidenToAll() ClosureWriteScope {
	if s.IsEmpty() {
		return ClosureWriteScope{}
	}
	return ClosureWriteScope{
		All:               true,
		SlotMask:          0,
		WritesNil:         s.WritesNil,
		DerivedConstWrite: s.DerivedConstWrite,
	}
}

// CoversConstSlot reports whether compile-time constant slot idx is covered.
func (s ClosureWriteScope) CoversConstSlot(idx int) bool {
	if s.All || s.DerivedConstWrite {
		return true
	}
	if idx < 0 || idx >= MaxTrackedContainerSlots {
		return false
	}
	return s.SlotMask&(uint16(1)<<uint(idx)) != 0
}

// AppliesToIndex implements [R-COPY] containerClosureWrite resolution:
// non-constant reads (!isConst) and All == true apply to any read whenever
// non-empty, whereas distinct constant slots only apply when covered by
// SlotMask (so untouched sibling constant slots never get false Tier 3 claims).
func (s ClosureWriteScope) AppliesToIndex(idx int, isConst bool) bool {
	if s.IsEmpty() {
		return false
	}
	if s.All || s.DerivedConstWrite || !isConst {
		return true
	}
	return s.CoversConstSlot(idx)
}

// ClosureImprecision records Tier 3 container-level closure-write imprecision
// independently of Tier 4 container imprecision.
type ClosureImprecision struct {
	Present       bool
	Line          int
	Pos           token.Pos
	ContainerDisp string
	Scope         ClosureWriteScope
}

// Join merges two ClosureImprecision entries monotonically, unioning their
// scopes and breaking site-citation ties deterministically by earliest valid
// Pos, then earliest positive Line, then lexicographic ContainerDisp.
func (c ClosureImprecision) Join(other ClosureImprecision) ClosureImprecision {
	c.Scope = c.Scope.Canonical()
	other.Scope = other.Scope.Canonical()
	if !other.Present {
		return c
	}
	if !c.Present {
		return other
	}
	win := c
	if closureCitationBefore(other, c) {
		win = other
	}
	win.Scope = c.Scope.Join(other.Scope)
	return win
}

func closureCitationBefore(a, b ClosureImprecision) bool {
	if before, decided := imprecisionSiteBefore(a.Pos, b.Pos, a.Line, b.Line); decided {
		return before
	}
	return a.ContainerDisp < b.ContainerDisp
}

// Tier4Imprecision records Tier 4 whole-container imprecision (Triggers (a),
// (b), (c), derived-backing writes, or non-constant &xs[i]).
type Tier4Imprecision struct {
	Present       bool
	Kind          ContainerImprecisionKind
	Line          int
	Pos           token.Pos
	ContainerDisp string
}

// Join merges two Tier4Imprecision entries monotonically, breaking ties
// deterministically by earliest valid Pos, earliest positive Line, Kind, and
// lexicographic ContainerDisp.
func (t Tier4Imprecision) Join(other Tier4Imprecision) Tier4Imprecision {
	if !other.Present {
		return t
	}
	if !t.Present {
		return other
	}
	if tier4CitationBefore(other, t) {
		return other
	}
	return t
}

func tier4CitationBefore(a, b Tier4Imprecision) bool {
	if before, decided := imprecisionSiteBefore(a.Pos, b.Pos, a.Line, b.Line); decided {
		return before
	}
	if a.Kind != b.Kind {
		return a.Kind < b.Kind
	}
	return a.ContainerDisp < b.ContainerDisp
}

func imprecisionSiteBefore(aPos, bPos token.Pos, aLine, bLine int) (before, decided bool) {
	aHasPos := aPos > token.NoPos
	bHasPos := bPos > token.NoPos
	if aHasPos && bHasPos && aPos != bPos {
		return aPos < bPos, true
	}
	if aLine != bLine {
		if aLine <= 0 || bLine <= 0 {
			return aLine > 0, true
		}
		return aLine < bLine, true
	}
	if aHasPos != bHasPos {
		return aHasPos, true
	}
	return false, false
}

// ContainerImprecision pairs independent (ClosureWrite, Tier4) container
// imprecision records per [R-COPY] and [R-MSG].
type ContainerImprecision struct {
	ClosureWrite ClosureImprecision
	Tier4        Tier4Imprecision
}

// Join merges two ContainerImprecision pairs componentwise so a slot-scoped
// ClosureWrite never shadows a whole-container Tier4 reason on untouched slots.
func (ci ContainerImprecision) Join(other ContainerImprecision) ContainerImprecision {
	return ContainerImprecision{
		ClosureWrite: ci.ClosureWrite.Join(other.ClosureWrite),
		Tier4:        ci.Tier4.Join(other.Tier4),
	}
}

// ResolveForIndex selects the winning container imprecision reason for reading
// xs[idx] (isConst == true for compile-time constant idx >= 0; false for
// non-constant index expressions or range reads).
func (ci ContainerImprecision) ResolveForIndex(idx int, isConst bool) (ContainerImprecisionKind, int, string, bool) {
	if ci.ClosureWrite.Present && ci.ClosureWrite.Scope.AppliesToIndex(idx, isConst) {
		return ContainerImprecisionClosureWrite, ci.ClosureWrite.Line, ci.ClosureWrite.ContainerDisp, true
	}
	if ci.Tier4.Present {
		return ci.Tier4.Kind, ci.Tier4.Line, ci.Tier4.ContainerDisp, true
	}
	return ContainerImprecisionNone, 0, "", false
}

// ContainerPolicyState tracks Phase-2 container-init, bounded per-slot
// ElemSlots[0..15], ElemSlotSet overwrite mask, ElemOverflow, and independent
// (ClosureImprecision, Tier4Imprecision) reasons ([R-COPY]).
type ContainerPolicyState struct {
	ElemInitNilEv      bool
	ElemInitOrigins    OriginSet
	elemSlots          *[MaxTrackedContainerSlots]SlotState
	ElemSlotSet        uint16
	ElemOverflow       SlotState
	ClosureImprecision ClosureImprecision
	Tier4Imprecision   Tier4Imprecision
}

// ElemSlot returns the tracked slot state at constant index idx (0..15).
func (c ContainerPolicyState) ElemSlot(idx int) SlotState {
	if c.elemSlots == nil || idx < 0 || idx >= MaxTrackedContainerSlots {
		return SlotState{}
	}
	return c.elemSlots[idx]
}

// SetElemSlot sets the tracked slot state at constant index idx (0..15).
func (c *ContainerPolicyState) SetElemSlot(idx int, s SlotState) {
	if c == nil || idx < 0 || idx >= MaxTrackedContainerSlots {
		return
	}
	if s.IsEmpty() {
		if c.elemSlots != nil {
			c.elemSlots[idx] = SlotState{}
		}
		return
	}
	if c.elemSlots == nil {
		c.elemSlots = new([MaxTrackedContainerSlots]SlotState)
	}
	c.elemSlots[idx] = s
}

// ClearElemSlots clears all tracked constant-index slots.
func (c *ContainerPolicyState) ClearElemSlots() {
	if c == nil {
		return
	}
	c.elemSlots = nil
}

// NewContainerPolicyState returns the clean initial entry baseline for a slice,
// array, or map container, seeding OriginDefaultElement into ElemOverflow plus
// any initial entryOrigins (such as exported-boundary element origin when
// structural exportedDepth == 0).
func NewContainerPolicyState(entryOrigins OriginSet) ContainerPolicyState {
	base := DefaultElemSlotState()
	base.Unguarded = JoinOriginSets(base.Unguarded, entryOrigins)
	base.Retained = JoinOriginSets(base.Retained, entryOrigins)
	return ContainerPolicyState{
		ElemOverflow: base,
	}
}

// Clone returns an independent copy of c.
func (c ContainerPolicyState) Clone() ContainerPolicyState {
	c.ClosureImprecision.Scope = c.ClosureImprecision.Scope.Canonical()
	if c.elemSlots != nil {
		cp := *c.elemSlots
		c.elemSlots = &cp
	}
	return c
}

// Equal reports whether c and other represent identical Phase-2 container states.
func (c ContainerPolicyState) Equal(other ContainerPolicyState) bool {
	if c.ElemInitNilEv != other.ElemInitNilEv ||
		c.ElemSlotSet != other.ElemSlotSet ||
		c.ElemInitOrigins != other.ElemInitOrigins ||
		c.ElemOverflow != other.ElemOverflow ||
		c.Tier4Imprecision != other.Tier4Imprecision {
		return false
	}
	c.ClosureImprecision.Scope = c.ClosureImprecision.Scope.Canonical()
	other.ClosureImprecision.Scope = other.ClosureImprecision.Scope.Canonical()
	if c.ClosureImprecision != other.ClosureImprecision {
		return false
	}
	if c.elemSlots == other.elemSlots {
		return true
	}
	if c.elemSlots == nil {
		if other.elemSlots == nil {
			return true
		}
		for i := range other.elemSlots {
			if !other.elemSlots[i].IsEmpty() {
				return false
			}
		}
		return true
	}
	if other.elemSlots == nil {
		for i := range c.elemSlots {
			if !c.elemSlots[i].IsEmpty() {
				return false
			}
		}
		return true
	}
	for i := range c.elemSlots {
		if c.elemSlots[i].IsEmpty() && other.elemSlots[i].IsEmpty() {
			continue
		}
		if c.elemSlots[i] != other.elemSlots[i] {
			return false
		}
	}
	return true
}

// Imprecision returns the paired (ClosureWrite, Tier4) ContainerImprecision.
func (c ContainerPolicyState) Imprecision() ContainerImprecision {
	return ContainerImprecision{
		ClosureWrite: c.ClosureImprecision,
		Tier4:        c.Tier4Imprecision,
	}
}

// Join computes the Phase-2 CFG merge of c and other ([R-COPY] CFG Merge row):
// pointwise join on ElemInit*, ElemSlots[0..15], and ElemOverflow, intersection
// of ElemSlotSet across edges carrying ElemInit*, and independent join of
// (ClosureImprecision, Tier4Imprecision).
func (c ContainerPolicyState) Join(other ContainerPolicyState) ContainerPolicyState {
	var out ContainerPolicyState
	out.ElemInitNilEv = c.ElemInitNilEv || other.ElemInitNilEv
	out.ElemInitOrigins = JoinOriginSets(c.ElemInitOrigins, other.ElemInitOrigins)
	out.ElemSlotSet = joinElemSlotSets(c, other)
	if c.elemSlots != nil || other.elemSlots != nil {
		for i := range MaxTrackedContainerSlots {
			a := c.ElemSlot(i)
			b := other.ElemSlot(i)
			if !a.IsEmpty() || !b.IsEmpty() {
				out.SetElemSlot(i, a.Join(b))
			}
		}
	}
	out.ElemOverflow = c.ElemOverflow.Join(other.ElemOverflow)
	ensureDefaultElemOrigin(&out.ElemOverflow)
	out.ClosureImprecision = c.ClosureImprecision.Join(other.ClosureImprecision)
	out.Tier4Imprecision = c.Tier4Imprecision.Join(other.Tier4Imprecision)
	return out
}

func joinElemSlotSets(a, b ContainerPolicyState) uint16 {
	aHasInit := a.ElemInitNilEv || !a.ElemInitOrigins.IsEmpty()
	bHasInit := b.ElemInitNilEv || !b.ElemInitOrigins.IsEmpty()
	switch {
	case aHasInit && bHasInit:
		return a.ElemSlotSet & b.ElemSlotSet
	case aHasInit:
		return a.ElemSlotSet
	case bHasInit:
		return b.ElemSlotSet
	default:
		return a.ElemSlotSet & b.ElemSlotSet
	}
}

// ElemInitSlot projects ElemInitNilEv and ElemInitOrigins as a SlotState.
func (c ContainerPolicyState) ElemInitSlot() SlotState {
	return SlotState{
		LocalNilEv: c.ElemInitNilEv,
		Unguarded:  c.ElemInitOrigins,
		Retained:   c.ElemInitOrigins,
	}
}

// EffectiveSlotState returns elemInit*(c) U elemOverflow(c) U U_{0<=i<16} elemSlot[i](c)
// for non-constant indexing xs[i] and range reads ([R-COPY]).
func (c ContainerPolicyState) EffectiveSlotState() SlotState {
	res := c.ElemInitSlot().Join(c.ElemOverflow)
	if c.elemSlots != nil {
		for i := range c.elemSlots {
			if !c.elemSlots[i].IsEmpty() {
				res = res.Join(c.elemSlots[i])
			}
		}
	}
	ensureDefaultElemOrigin(&res)
	return res
}

// SlotAt implements [R-COPY] slotRead(c, idx):
//   - For 0 <= idx < 16: ElemSlots[idx] U ElemOverflow U (ElemInit* iff bit idx
//     is NOT set in ElemSlotSet) — NEVER reading unrelated ElemSlots[c'] (c' != idx).
//   - For idx < 0 or idx >= 16: returns whole-container EffectiveSlotState().
func (c ContainerPolicyState) SlotAt(idx int) SlotState {
	if idx < 0 || idx >= MaxTrackedContainerSlots {
		return c.EffectiveSlotState()
	}
	res := c.ElemSlot(idx).Join(c.ElemOverflow)
	if c.ElemSlotSet&(uint16(1)<<uint(idx)) == 0 {
		res = res.Join(c.ElemInitSlot())
	}
	ensureDefaultElemOrigin(&res)
	return res
}

// SetConstSlot strongly replaces ElemSlots[idx] for a direct constant-index
// write xs[idx] = rhs (0 <= idx < 16) and marks bit idx in ElemSlotSet so
// ElemInit* no longer bleeds into slot idx; indices >= 16 union into ElemOverflow.
func (c *ContainerPolicyState) SetConstSlot(idx int, rhs SlotState) {
	if c == nil {
		return
	}
	ensureDefaultElemOrigin(&c.ElemOverflow)
	if idx < 0 || idx >= MaxTrackedContainerSlots {
		c.ElemOverflow = c.ElemOverflow.Join(rhs)
		return
	}
	c.SetElemSlot(idx, rhs.Clone())
	c.ElemSlotSet |= uint16(1) << uint(idx)
}

// UniversalFold folds all ElemSlots[0..15] into ElemOverflow, clears ElemSlots
// and ElemSlotSet, and widens any active finite ClosureImprecision.Scope to All
// per [R-COPY]'s Universal elemSlot -> elemOverflow Fold Invariant.
func (c *ContainerPolicyState) UniversalFold() {
	if c == nil {
		return
	}
	if c.elemSlots != nil {
		for i := range c.elemSlots {
			if !c.elemSlots[i].IsEmpty() {
				c.ElemOverflow = c.ElemOverflow.Join(c.elemSlots[i])
			}
		}
		c.elemSlots = nil
	}
	c.ElemSlotSet = 0
	ensureDefaultElemOrigin(&c.ElemOverflow)
	if c.ClosureImprecision.Present {
		c.ClosureImprecision.Scope = c.ClosureImprecision.Scope.WidenToAll()
	}
}

// ApplyLoopExitTriggerA implements [R-COPY] Trigger (a) on normal exit of a
// populated loop H: clears pre-trigger ElemInit*, downgrades pre-trigger
// ElemSlots and ElemOverflow via DowngradeLocalNil, and re-unions
// loopBodyWritten into ElemOverflow when hasLoopBodyWrite is true.
func ApplyLoopExitTriggerA(c *ContainerPolicyState, loopBodyWritten SlotState, hasLoopBodyWrite bool) {
	if c == nil {
		return
	}
	c.ElemInitNilEv = false
	c.ElemInitOrigins = OriginSet{}
	if c.elemSlots != nil {
		for i := range c.elemSlots {
			if !c.elemSlots[i].IsEmpty() {
				c.elemSlots[i] = DowngradeLocalNil(c.elemSlots[i])
			}
		}
	}
	c.ElemOverflow = DowngradeLocalNil(c.ElemOverflow)
	ensureDefaultElemOrigin(&c.ElemOverflow)
	if hasLoopBodyWrite {
		c.ElemOverflow = c.ElemOverflow.Join(loopBodyWritten)
	}
}

// ApplyFullCopyTriggerB implements [R-COPY] copy(dst, src) container transfer:
//   - exactHeader == true (Trigger (b): dst == xs or live undemoted alias):
//     clears dst ElemInit*, downgrades pre-trigger ElemSlots/ElemOverflow via
//     DowngradeLocalNil, and unions src's effective element state.
//   - exactHeader == false (derivedBacking / partial sub-slice copy(xs[:1], src)):
//     preserves pre-existing dst ElemInit* and ElemSlots intact while unioning
//     src's effective element state into dst.ElemOverflow.
func ApplyFullCopyTriggerB(dst *ContainerPolicyState, src ContainerPolicyState, exactHeader bool) {
	if dst == nil {
		return
	}
	srcState := src.EffectiveSlotState()
	if exactHeader {
		dst.ElemInitNilEv = false
		dst.ElemInitOrigins = OriginSet{}
		if dst.elemSlots != nil {
			for i := range dst.elemSlots {
				if !dst.elemSlots[i].IsEmpty() {
					dst.elemSlots[i] = DowngradeLocalNil(dst.elemSlots[i])
				}
			}
		}
		dst.ElemOverflow = DowngradeLocalNil(dst.ElemOverflow)
	}
	ensureDefaultElemOrigin(&dst.ElemOverflow)
	dst.ElemOverflow = dst.ElemOverflow.Join(srcState)
}

// ApplyOpaqueTargetTriggerC implements [R-COPY] Trigger (c) for opaque
// whole-container Row 4a, Row 4b, and Row-3 &xs mutations: first runs
// UniversalFold, clears ElemInit*, downgrades ElemOverflow via
// DowngradeLocalNil, and records Tier 4 imprecision.
func ApplyOpaqueTargetTriggerC(c *ContainerPolicyState, kind ContainerImprecisionKind, pos token.Pos, line int, containerDisp string) {
	if c == nil {
		return
	}
	c.UniversalFold()
	c.ElemInitNilEv = false
	c.ElemInitOrigins = OriginSet{}
	c.ElemOverflow = DowngradeLocalNil(c.ElemOverflow)
	ensureDefaultElemOrigin(&c.ElemOverflow)

	if kind == ContainerImprecisionNone {
		kind = ContainerImprecisionMutatingCall
	}
	c.Tier4Imprecision = c.Tier4Imprecision.Join(Tier4Imprecision{
		Present:       true,
		Kind:          kind,
		Line:          line,
		Pos:           normalizePos(pos),
		ContainerDisp: containerDisp,
	})
}

// ApplyCompleteOverwriteTriggerD implements [R-COPY] Trigger (d) / full
// container overwrite (make, composite literal, xs = nil, clear, empty reslice):
// resets ElemInit* to (initNilEv, initOrigins), clears ElemSlots/ElemSlotSet
// and container imprecision, and resets ElemOverflow cleanly to
// {OriginDefaultElement} WITHOUT re-seeding any exported-parameter origin.
func ApplyCompleteOverwriteTriggerD(c *ContainerPolicyState, initNilEv bool, initOrigins OriginSet) {
	if c == nil {
		return
	}
	c.ElemInitNilEv = initNilEv
	c.ElemInitOrigins = initOrigins.Clone()
	c.elemSlots = nil
	c.ElemSlotSet = 0
	c.ElemOverflow = DefaultElemSlotState()
	c.ClosureImprecision = ClosureImprecision{}
	c.Tier4Imprecision = Tier4Imprecision{}
}

// ApplyAllConstSlotsOverwritten implements [R-COPY] Trigger (d) when
// overwrittenConstIndices == {0..N-1} via per-slot constant writes (0 < N <= 16):
// clears ElemInit* and resets ElemOverflow cleanly to {OriginDefaultElement}
// WITHOUT re-seeding any exported-parameter origin while preserving ElemSlots.
func ApplyAllConstSlotsOverwritten(c *ContainerPolicyState) {
	if c == nil {
		return
	}
	c.ElemInitNilEv = false
	c.ElemInitOrigins = OriginSet{}
	c.ElemOverflow = DefaultElemSlotState()
}

// ApplyClosureElemWriteTriggerE implements [R-COPY] Trigger (e) for stored, go,
// and non-IIFE defer closure element writes:
//   - Constant-slot scope (!scope.All && !scope.DerivedConstWrite && scope.SlotMask != 0):
//     scopes strictly to the covered slot(s) in ElemSlots, leaving ElemInit* and
//     untouched sibling slots completely unaffected.
//   - Non-literal derivedBacking constant-slot write (scope.DerivedConstWrite && !scope.WritesNil):
//     sets ClosureImprecision.Scope.All = true and unions rhs into ElemOverflow
//     WITHOUT clearing ElemInit* or downgrading pre-existing ElemSlots/ElemOverflow.
//   - Non-constant / map / literal-nil scope: sets ClosureImprecision.Scope.All = true,
//     downgrades whole-container ElemInit*, ElemSlots, and ElemOverflow when
//     !scope.WritesNil, and unions rhs into ElemOverflow.
func ApplyClosureElemWriteTriggerE(c *ContainerPolicyState, rhs SlotState, pos token.Pos, line int, containerDisp string, scope ClosureWriteScope) {
	if c == nil {
		return
	}
	normPos := normalizePos(pos)
	ensureDefaultElemOrigin(&c.ElemOverflow)
	isDerivedConst := scope.DerivedConstWrite
	scope = scope.Canonical()

	if !scope.All && scope.SlotMask != 0 {
		applyScopedClosureWrite(c, rhs, scope)
		c.ClosureImprecision = c.ClosureImprecision.Join(ClosureImprecision{
			Present:       true,
			Line:          line,
			Pos:           normPos,
			ContainerDisp: containerDisp,
			Scope:         scope,
		})
		return
	}

	allScope := ClosureWriteScope{
		All:       true,
		SlotMask:  0,
		WritesNil: scope.WritesNil,
	}
	switch {
	case scope.WritesNil:
		nilSlot := ensureExplicitNilSlot(rhs)
		c.ElemOverflow = c.ElemOverflow.Join(nilSlot)
	case isDerivedConst:
		c.ElemOverflow = c.ElemOverflow.Join(rhs)
	default:
		c.ElemInitNilEv = false
		c.ElemInitOrigins = OriginSet{}
		if c.elemSlots != nil {
			for i := range c.elemSlots {
				if !c.elemSlots[i].IsEmpty() {
					c.elemSlots[i] = DowngradeLocalNil(c.elemSlots[i])
				}
			}
		}
		c.ElemOverflow = DowngradeLocalNil(c.ElemOverflow)
		ensureDefaultElemOrigin(&c.ElemOverflow)
		c.ElemOverflow = c.ElemOverflow.Join(rhs)
	}
	c.ClosureImprecision = c.ClosureImprecision.Join(ClosureImprecision{
		Present:       true,
		Line:          line,
		Pos:           normPos,
		ContainerDisp: containerDisp,
		Scope:         allScope,
	})
}

func applyScopedClosureWrite(c *ContainerPolicyState, rhs SlotState, scope ClosureWriteScope) {
	nilSlot := rhs
	if scope.WritesNil {
		nilSlot = ensureExplicitNilSlot(rhs)
	}
	for mask := scope.SlotMask; mask != 0; mask &= mask - 1 {
		idx := bits.TrailingZeros16(mask)
		if scope.WritesNil {
			c.SetElemSlot(idx, c.ElemSlot(idx).Join(nilSlot))
			continue
		}
		c.SetElemSlot(idx, DowngradeLocalNil(c.ElemSlot(idx)).Join(rhs))
		c.ElemSlotSet |= uint16(1) << uint(idx)
	}
}

func ensureExplicitNilSlot(rhs SlotState) SlotState {
	if rhs.LocalNilEv && rhs.Unguarded.Has(OriginExplicitNilAssign) {
		return rhs
	}
	nilSet := OriginSetOf(OriginExplicitNilAssign, ExportedDepthInf, token.NoPos)
	return rhs.Join(SlotState{
		LocalNilEv: true,
		Unguarded:  nilSet,
		Retained:   nilSet,
	})
}

// ApplyIndirectDowngrade implements [R-DOWNGRADE] items 1-5 for scalar, struct
// field, element, and map paths:
//   - Inherent map-lookup nil-evidence (isMapLookupPath) and explicit = nil
//     package-variable nil-evidence (hasExplicitPkgNil) are NEVER downgraded.
//   - Otherwise, clears LocalNilEv while preserving all ExportedBoundary and
//     non-literal concrete origins, applying the literal/zero -> fallbackKind
//     homomorphism independently to BOTH Unguarded and Retained (defaulting
//     zero/invalid fallbackKind to OriginLocalVar, or using OriginStructField
//     for field paths) and clearing nilEvMask so re-seeding never resurrects
//     local nil-evidence.
func ApplyIndirectDowngrade(cur SlotState, isMapLookupPath, hasExplicitPkgNil bool, fallbackKind OriginKind) SlotState {
	if isMapLookupPath || hasExplicitPkgNil {
		return cur.Clone()
	}
	if !fallbackKind.Valid() || fallbackKind.IsLiteralOrZeroLocalNil() {
		fallbackKind = OriginLocalVar
	}
	return SlotState{
		LocalNilEv: false,
		Unguarded:  downgradeOriginSetWithFallback(cur.Unguarded, fallbackKind),
		Retained:   downgradeOriginSetWithFallback(cur.Retained, fallbackKind),
	}
}

func downgradeOriginSetWithFallback(s OriginSet, fallbackKind OriginKind) OriginSet {
	stripped := s.mask & literalOrZeroLocalNilMask
	if stripped == 0 {
		return s.clearLocalNilEv()
	}
	minDepth := ExportedDepthInf
	minPos := token.NoPos
	for w := stripped; w != 0; w &= w - 1 {
		k := OriginKind(bits.TrailingZeros32(w))
		minDepth = MinExportedDepth(minDepth, s.depths[k])
		minPos = minValidPos(minPos, s.pos[k])
	}
	fallback := OriginToken{
		Kind:      fallbackKind,
		Depth:     minDepth,
		AssignPos: minPos,
	}
	return s.withoutMask(literalOrZeroLocalNilMask).WithToken(fallback).clearLocalNilEv()
}

func ensureDefaultElemOrigin(s *SlotState) {
	if !s.Unguarded.Has(OriginDefaultElement) {
		s.Unguarded = s.Unguarded.WithToken(OriginToken{
			Kind:      OriginDefaultElement,
			Depth:     ExportedDepthInf,
			AssignPos: token.NoPos,
		})
	}
	if !s.Retained.Has(OriginDefaultElement) {
		s.Retained = s.Retained.WithToken(OriginToken{
			Kind:      OriginDefaultElement,
			Depth:     ExportedDepthInf,
			AssignPos: token.NoPos,
		})
	}
}
