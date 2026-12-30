package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// maxHolderKeyDepth caps the number of dot-separated field segments in a
// holderKey so recursive/linked-list assignments (e.g. n.next = head; head = n)
// stay in a strictly finite key space and fixpoint iteration always terminates.
const (
	maxHolderKeyDepth   = 3
	maxReturnTaintDepth = 2
	maxWriteTaintDepth  = 2
)

// unknownAddrVar is a sentinel object stored in addrHolders bitSets to
// represent an untracked/unknown address source (e.g. a call return,
// parameter, global, or dereferenced pointer-to-pointer). Representing
// unknown explicitly keeps addrHolders monotone across CFG joins:
// {&a} ∪ {unknown} = {&a, unknown}, which triggers type-based fallback in
// killIndirectWrite rather than silently narrowing to {&a}.
var unknownAddrVar = types.NewVar(token.NoPos, nil, "<unknown-addr>", nil)

// holderKey identifies a closure- or address-holding variable or field selector
// path (e.g. bare `srv` -> {srv, ""}, `s.store` -> {s, "store"}, `s.a.b` -> {s, "a.b"}).
type holderKey struct {
	root   types.Object
	fields string
}

// capHolderKey truncates k.fields to at most maxHolderKeyDepth dot-separated
// segments, conservatively collapsing deeper paths onto their depth-3 ancestor.
func capHolderKey(k holderKey) holderKey {
	if k.fields == "" {
		return k
	}
	dots := 0
	for i := 0; i < len(k.fields); i++ {
		if k.fields[i] == '.' {
			dots++
			if dots == maxHolderKeyDepth {
				return holderKey{root: k.root, fields: k.fields[:i]}
			}
		}
	}
	return k
}

func (k holderKey) isZero() bool {
	return k.root == nil
}

func (k holderKey) join(suffix string) holderKey {
	if suffix == "" {
		return capHolderKey(k)
	}
	if k.fields == "" {
		return capHolderKey(holderKey{root: k.root, fields: suffix})
	}
	return capHolderKey(holderKey{root: k.root, fields: k.fields + "." + suffix})
}

// isPrefixOf reports whether k equals or is an ancestor path of other.
func (k holderKey) isPrefixOf(other holderKey) bool {
	if k.root != other.root || k.root == nil {
		return false
	}
	if k.fields == "" || k.fields == other.fields {
		return true
	}
	return len(other.fields) > len(k.fields) &&
		strings.HasPrefix(other.fields, k.fields) &&
		other.fields[len(k.fields)] == '.'
}

// overlaps reports whether k and other refer to the same path or one is an
// ancestor of the other.
func (k holderKey) overlaps(other holderKey) bool {
	return k.isPrefixOf(other) || other.isPrefixOf(k)
}

// relativeSuffix returns other's field suffix relative to ancestor k.
// Precondition: k.isPrefixOf(other).
func (k holderKey) relativeSuffix(other holderKey) string {
	if k.fields == "" {
		return other.fields
	}
	if k.fields == other.fields {
		return ""
	}
	return other.fields[len(k.fields)+1:]
}

// holderKeyTable interns holderKeys within a function to dense pathIDs.
type holderKeyTable struct {
	byKey map[holderKey]pathID
	keys  []holderKey
}

func newHolderKeyTable() *holderKeyTable {
	return &holderKeyTable{
		byKey: make(map[holderKey]pathID),
	}
}

func (t *holderKeyTable) internKey(key holderKey) pathID {
	key = capHolderKey(key)
	if id, ok := t.byKey[key]; ok {
		return id
	}
	id := pathID(len(t.keys))
	t.keys = append(t.keys, key)
	t.byKey[key] = id
	return id
}

func (t *holderKeyTable) keyOf(id pathID) (holderKey, bool) {
	if int(id) >= len(t.keys) {
		return holderKey{}, false
	}
	return t.keys[id], true
}

// starWriteKey identifies a deferred indirect write (*pp = rhs) inside a
// closure whose pointer base references an outer address-holder key.
type starWriteKey struct {
	ref              holderKey
	elemType         types.Type
	guaranteedNonNil bool
}

// starWriteTable interns starWriteKeys within a function to dense pathIDs.
type starWriteTable struct {
	keys []starWriteKey
}

func newStarWriteTable() *starWriteTable {
	return &starWriteTable{}
}

func (t *starWriteTable) internKey(key starWriteKey) pathID {
	key.ref = capHolderKey(key.ref)
	for i, existing := range t.keys {
		if existing.ref == key.ref &&
			existing.guaranteedNonNil == key.guaranteedNonNil &&
			types.Identical(existing.elemType, key.elemType) {
			return pathID(i)
		}
	}
	id := pathID(len(t.keys))
	t.keys = append(t.keys, key)
	return id
}

func (t *starWriteTable) keyOf(id pathID) (starWriteKey, bool) {
	if int(id) >= len(t.keys) {
		return starWriteKey{}, false
	}
	return t.keys[id], true
}

type flowTypeCaches struct {
	closure         map[types.Type]bool
	addr            map[types.Type]bool
	mutableAddr     map[types.Type]bool
	pkgFuncRecovers map[*types.Func]bool
	pkgFuncBuilt    bool
	pkgVars         *pkgVarIndex
	pkgSummary      *pkgSummary
	trusted         *TrustedTypeMatcher
}

func newFlowTypeCaches() *flowTypeCaches {
	return &flowTypeCaches{
		closure:     make(map[types.Type]bool),
		addr:        make(map[types.Type]bool),
		mutableAddr: make(map[types.Type]bool),
	}
}

// holderTables bundles the per-function interning tables referenced by
// holderState bitSets so remapping between functions passes one value.
type holderTables struct {
	mutVars  *pathTable
	refKeys  *holderKeyTable
	starKeys *starWriteTable
}

// holderState bundles the 10 parallel holder-tracking maps shared by flowState
// and enclosingKillSummary so emptiness checks, cloning, equality, joining,
// and table remapping are maintained in one authoritative place. Key depth
// (maxHolderKeyDepth) and nested return/write taint depth
// (maxReturnTaintDepth, maxWriteTaintDepth) are bounded at every add* and
// interning site (capHolderKey, capHolderTaint, capWriteTaint,
// holderKeyTable.internKey, starWriteTable.internKey, addHolderTaint,
// addHolderReturns, addWriteTaint, addAddrHolders, addHolderAliases), keeping
// the holder lattice strictly finite for fixpoint termination.
type holderState struct {
	holderMutates        map[holderKey]bitSet
	holderErrorsAsWrites map[holderKey]bitSet
	holderNonNilWrites   map[holderKey]bitSet
	holderRefs           map[holderKey]bitSet
	holderRetRefs        map[holderKey]bitSet
	holderStarWrites     map[holderKey]bitSet
	holderWrites         map[holderKey]closureWriteMap
	holderReturns        map[holderKey]holderTaint
	addrHolders          map[holderKey]bitSet
	holderAliases        map[holderKey]bitSet
}

func (h holderState) hasClosureTaint() bool {
	return len(h.holderMutates) > 0 ||
		len(h.holderErrorsAsWrites) > 0 ||
		len(h.holderNonNilWrites) > 0 ||
		len(h.holderRefs) > 0 ||
		len(h.holderRetRefs) > 0 ||
		len(h.holderStarWrites) > 0 ||
		len(h.holderWrites) > 0 ||
		len(h.holderReturns) > 0
}

func (h holderState) isEmpty() bool {
	return !h.hasClosureTaint() &&
		len(h.addrHolders) == 0 &&
		len(h.holderAliases) == 0
}

func (h holderState) clone() holderState {
	if h.isEmpty() {
		return holderState{}
	}
	return holderState{
		holderMutates:        cloneLinkMap(h.holderMutates),
		holderErrorsAsWrites: cloneLinkMap(h.holderErrorsAsWrites),
		holderNonNilWrites:   cloneLinkMap(h.holderNonNilWrites),
		holderRefs:           cloneLinkMap(h.holderRefs),
		holderRetRefs:        cloneLinkMap(h.holderRetRefs),
		holderStarWrites:     cloneLinkMap(h.holderStarWrites),
		holderWrites:         cloneHolderWrites(h.holderWrites),
		holderReturns:        cloneHolderReturns(h.holderReturns),
		addrHolders:          cloneLinkMap(h.addrHolders),
		holderAliases:        cloneLinkMap(h.holderAliases),
	}
}

func (h holderState) equal(other holderState) bool {
	return linkMapsEqual(h.holderMutates, other.holderMutates) &&
		linkMapsEqual(h.holderErrorsAsWrites, other.holderErrorsAsWrites) &&
		linkMapsEqual(h.holderNonNilWrites, other.holderNonNilWrites) &&
		linkMapsEqual(h.holderRefs, other.holderRefs) &&
		linkMapsEqual(h.holderRetRefs, other.holderRetRefs) &&
		linkMapsEqual(h.holderStarWrites, other.holderStarWrites) &&
		holderWritesEqual(h.holderWrites, other.holderWrites) &&
		holderReturnsEqual(h.holderReturns, other.holderReturns) &&
		linkMapsEqual(h.addrHolders, other.addrHolders) &&
		linkMapsEqual(h.holderAliases, other.holderAliases)
}

func (h holderState) union(other holderState) holderState {
	if h.isEmpty() {
		return other.clone()
	}
	if other.isEmpty() {
		return h.clone()
	}
	return holderState{
		holderMutates:        unionLinkMaps(h.holderMutates, other.holderMutates),
		holderErrorsAsWrites: unionLinkMaps(h.holderErrorsAsWrites, other.holderErrorsAsWrites),
		holderNonNilWrites:   unionLinkMaps(h.holderNonNilWrites, other.holderNonNilWrites),
		holderRefs:           unionLinkMaps(h.holderRefs, other.holderRefs),
		holderRetRefs:        unionLinkMaps(h.holderRetRefs, other.holderRetRefs),
		holderStarWrites:     unionLinkMaps(h.holderStarWrites, other.holderStarWrites),
		holderWrites:         unionHolderWrites(h.holderWrites, other.holderWrites),
		holderReturns:        unionHolderReturns(h.holderReturns, other.holderReturns),
		addrHolders:          unionLinkMaps(h.addrHolders, other.addrHolders),
		holderAliases:        unionLinkMaps(h.holderAliases, other.holderAliases),
	}
}

func (h holderState) remap(src, dst holderTables, keep func(holderKey) bool) holderState {
	if h.isEmpty() {
		return holderState{}
	}
	var out holderState
	for k, bs := range h.holderMutates {
		if keep != nil && !keep(k) {
			continue
		}
		addBitSetToMap(&out.holderMutates, k, remapMutSet(bs, src.mutVars, dst.mutVars))
	}
	for k, bs := range h.holderErrorsAsWrites {
		if keep != nil && !keep(k) {
			continue
		}
		addBitSetToMap(&out.holderErrorsAsWrites, k, remapMutSet(bs, src.mutVars, dst.mutVars))
	}
	for k, bs := range h.holderNonNilWrites {
		if keep != nil && !keep(k) {
			continue
		}
		addBitSetToMap(&out.holderNonNilWrites, k, remapMutSet(bs, src.mutVars, dst.mutVars))
	}
	for k, bs := range h.holderRefs {
		if keep != nil && !keep(k) {
			continue
		}
		addBitSetToMap(&out.holderRefs, k, remapRefSet(bs, src.refKeys, dst.refKeys))
	}
	for k, bs := range h.holderRetRefs {
		if keep != nil && !keep(k) {
			continue
		}
		addBitSetToMap(&out.holderRetRefs, k, remapRefSet(bs, src.refKeys, dst.refKeys))
	}
	for k, bs := range h.holderStarWrites {
		if keep != nil && !keep(k) {
			continue
		}
		addBitSetToMap(&out.holderStarWrites, k, remapStarSet(bs, src.starKeys, dst.starKeys))
	}
	for k, wm := range h.holderWrites {
		if keep != nil && !keep(k) {
			continue
		}
		addHolderWrites(&out.holderWrites, k, remapWriteMap(wm, src.mutVars, src.refKeys, src.starKeys, dst.mutVars, dst.refKeys, dst.starKeys))
	}
	for k, ret := range h.holderReturns {
		if keep != nil && !keep(k) {
			continue
		}
		addHolderReturns(&out.holderReturns, k, remapHolderTaint(ret, src.mutVars, src.refKeys, src.starKeys, dst.mutVars, dst.refKeys, dst.starKeys))
	}
	for k, bs := range h.addrHolders {
		if keep != nil && !keep(k) {
			continue
		}
		addBitSetToMap(&out.addrHolders, k, remapMutSet(bs, src.mutVars, dst.mutVars))
	}
	for k, bs := range h.holderAliases {
		if keep != nil && !keep(k) {
			continue
		}
		addBitSetToMap(&out.holderAliases, k, remapRefSet(bs, src.refKeys, dst.refKeys))
	}
	return out
}

func (h holderState) forEachTaintKey(fn func(holderKey)) {
	for k := range h.holderMutates {
		fn(k)
	}
	for k := range h.holderErrorsAsWrites {
		fn(k)
	}
	for k := range h.holderNonNilWrites {
		fn(k)
	}
	for k := range h.holderRefs {
		fn(k)
	}
	for k := range h.holderRetRefs {
		fn(k)
	}
	for k := range h.holderStarWrites {
		fn(k)
	}
	for k := range h.holderWrites {
		fn(k)
	}
	for k := range h.holderReturns {
		fn(k)
	}
}

func (h holderState) taintAt(k holderKey) holderTaint {
	var out holderTaint
	if bs, ok := h.holderMutates[k]; ok {
		out.mut.union(bs)
	}
	if bs, ok := h.holderErrorsAsWrites[k]; ok {
		out.errorsAsWrites.union(bs)
	}
	if bs, ok := h.holderNonNilWrites[k]; ok {
		out.nonNilWrites.union(bs)
	}
	if bs, ok := h.holderRefs[k]; ok {
		out.refs.union(bs)
	}
	if bs, ok := h.holderRetRefs[k]; ok {
		out.retRefs.union(bs)
	}
	if bs, ok := h.holderStarWrites[k]; ok {
		out.starWrites.union(bs)
	}
	if wm, ok := h.holderWrites[k]; ok {
		unionWriteMap(&out.writes, wm)
	}
	if ret, ok := h.holderReturns[k]; ok {
		r := ret
		unionHolderTaintPtr(&out.returns, &r)
	}
	return out
}

// errorsAsSubRestore saves pre-call facts for a single target.* strict sub-path
// at an errors.As(err, &target) call for restoration on the !ok branch.
type errorsAsSubRestore struct {
	hardProvenNonNil      bool
	policyTrusted         bool
	defaultOnlyTrusted    bool
	knownNil              bool
	postReportNonNil      bool
	priorNilCheck         bool
	transferredPriorCheck bool
	savedPolicy           pathPolicyState
	hasSavedPolicy        bool
}

func (sr errorsAsSubRestore) isEmpty() bool {
	return !sr.hardProvenNonNil && !sr.policyTrusted && !sr.knownNil &&
		!sr.postReportNonNil && !sr.priorNilCheck && !sr.transferredPriorCheck &&
		!sr.hasSavedPolicy
}

func (sr errorsAsSubRestore) hardProjection() errorsAsSubRestore {
	return errorsAsSubRestore{
		hardProvenNonNil: sr.hardProvenNonNil,
		knownNil:         sr.knownNil,
	}
}

// errorsAsRestore captures a target pointer's pre-call facts (plus its target.*
// sub-paths and live aliases) at an errors.As(err, &target) call so a
// subsequent branch on the stored bool result restores those facts on the false
// (!ok) edge (or true edge when stored through negation).
type errorsAsRestore struct {
	target             pathID
	onTrue             bool
	hardProvenNonNil   bool
	policyTrusted      bool
	defaultOnlyTrusted bool
	knownNil           bool
	postReportNonNil   bool
	priorNilCheck      bool
	subPaths           map[pathID]errorsAsSubRestore
	savedAliases       aliasMap
}

func (r errorsAsRestore) isEmpty() bool {
	return !r.hardProvenNonNil && !r.policyTrusted && !r.knownNil &&
		!r.postReportNonNil && !r.priorNilCheck &&
		len(r.subPaths) == 0 && len(r.savedAliases) == 0
}

func (r errorsAsRestore) clone() errorsAsRestore {
	out := r
	if len(r.subPaths) > 0 {
		out.subPaths = make(map[pathID]errorsAsSubRestore, len(r.subPaths))
		for k, v := range r.subPaths {
			if !v.isEmpty() {
				out.subPaths[k] = v
			}
		}
		if len(out.subPaths) == 0 {
			out.subPaths = nil
		}
	} else {
		out.subPaths = nil
	}
	out.savedAliases = cloneAliasMap(r.savedAliases)
	return out
}

func (r errorsAsRestore) equal(other errorsAsRestore) bool {
	if r.target != other.target || r.onTrue != other.onTrue ||
		r.hardProvenNonNil != other.hardProvenNonNil ||
		r.policyTrusted != other.policyTrusted ||
		r.defaultOnlyTrusted != other.defaultOnlyTrusted ||
		r.knownNil != other.knownNil ||
		r.postReportNonNil != other.postReportNonNil ||
		r.priorNilCheck != other.priorNilCheck ||
		len(r.subPaths) != len(other.subPaths) ||
		!aliasMapsEqual(r.savedAliases, other.savedAliases) {
		return false
	}
	for k, vA := range r.subPaths {
		if vB, ok := other.subPaths[k]; !ok || vA != vB {
			return false
		}
	}
	return true
}

func (r errorsAsRestore) hardProjection() errorsAsRestore {
	out := errorsAsRestore{
		target:           r.target,
		onTrue:           r.onTrue,
		hardProvenNonNil: r.hardProvenNonNil,
		knownNil:         r.knownNil,
		savedAliases:     cloneAliasMap(r.savedAliases),
	}
	for pid, sr := range r.subPaths {
		hp := sr.hardProjection()
		if !hp.isEmpty() {
			if out.subPaths == nil {
				out.subPaths = make(map[pathID]errorsAsSubRestore)
			}
			out.subPaths[pid] = hp
		}
	}
	return out
}

// flowState is the forward must-non-nil abstract state at a CFG program point.
// Unreachable states (reachable == false) represent lattice bottom.
type flowState struct {
	reachable             bool
	nonNil                bitSet
	policyTrusted         bitSet
	defaultOnlyTrusted    bitSet
	postReportNonNil      bitSet
	knownNil              bitSet
	inBounds              bitSet
	priorNilCheck         bitSet
	transferredPriorCheck bitSet
	maskedPriorCheck      bitSet
	nonStableLitNil       bitSet
	nonStableCovered      bitSet
	nonStableChecked      bitSet
	nonStablePos          map[pathID]nonStablePos
	aliases               aliasMap
	sliceAliases          aliasMap
	containers            containerStateMap
	pathPolicy            pathPolicyMap
	errLinks              map[types.Object]bitSet
	errNotNilLinks        map[types.Object]bitSet
	defaultErrLinks       map[types.Object]bitSet
	defaultErrNotNilLinks map[types.Object]bitSet
	okLinks               map[types.Object]bitSet
	falseOkLinks          map[types.Object]bitSet
	defaultOkLinks        map[types.Object]bitSet
	defaultFalseOkLinks   map[types.Object]bitSet
	provenOkLinks         map[types.Object]bitSet
	provenFalseOkLinks    map[types.Object]bitSet
	trueNilLinks          map[types.Object]bitSet
	falseNilLinks         map[types.Object]bitSet
	trueNilCheckLinks     map[types.Object]bitSet
	falseNilCheckLinks    map[types.Object]bitSet
	demotedTrueNilLinks   map[types.Object]bitSet
	demotedFalseNilLinks  map[types.Object]bitSet
	infeasibleTrueBools   map[types.Object]struct{}
	infeasibleFalseBools  map[types.Object]struct{}
	errorsAsRestores      map[types.Object]errorsAsRestore
	holderState
}

type writeTaint struct {
	holderTaint
	addrs    bitSet
	addrRefs bitSet
}

func (w writeTaint) isEmpty() bool {
	return w.holderTaint.isEmpty() && w.addrs.isEmpty() && w.addrRefs.isEmpty()
}

func (w writeTaint) hasClosureTaint() bool {
	return !w.holderTaint.isEmpty()
}

func (w writeTaint) clone() writeTaint {
	return writeTaint{
		holderTaint: w.holderTaint.clone(),
		addrs:       w.addrs.clone(),
		addrRefs:    w.addrRefs.clone(),
	}
}

func (w writeTaint) equal(other writeTaint) bool {
	return w.holderTaint.equal(other.holderTaint) &&
		w.addrs.equal(other.addrs) &&
		w.addrRefs.equal(other.addrRefs)
}

func (w *writeTaint) union(other writeTaint) {
	w.holderTaint.union(other.holderTaint)
	w.addrs.union(other.addrs)
	w.addrRefs.union(other.addrRefs)
}

type closureWriteMap map[holderKey]writeTaint

type holderTaint struct {
	mut            bitSet
	errorsAsWrites bitSet
	nonNilWrites   bitSet
	refs           bitSet
	retRefs        bitSet
	starWrites     bitSet
	writes         closureWriteMap
	returns        *holderTaint
}

func (t holderTaint) isEmpty() bool {
	return t.mut.isEmpty() &&
		t.errorsAsWrites.isEmpty() &&
		t.nonNilWrites.isEmpty() &&
		t.refs.isEmpty() &&
		t.retRefs.isEmpty() &&
		t.starWrites.isEmpty() &&
		len(t.writes) == 0 &&
		(t.returns == nil || t.returns.isEmpty())
}

func (t holderTaint) clone() holderTaint {
	return holderTaint{
		mut:            t.mut.clone(),
		errorsAsWrites: t.errorsAsWrites.clone(),
		nonNilWrites:   t.nonNilWrites.clone(),
		refs:           t.refs.clone(),
		retRefs:        t.retRefs.clone(),
		starWrites:     t.starWrites.clone(),
		writes:         cloneWriteMap(t.writes),
		returns:        cloneHolderTaintPtr(t.returns),
	}
}

func (t holderTaint) equal(other holderTaint) bool {
	return t.mut.equal(other.mut) &&
		t.errorsAsWrites.equal(other.errorsAsWrites) &&
		t.nonNilWrites.equal(other.nonNilWrites) &&
		t.refs.equal(other.refs) &&
		t.retRefs.equal(other.retRefs) &&
		t.starWrites.equal(other.starWrites) &&
		writeMapsEqual(t.writes, other.writes) &&
		holderTaintPtrsEqual(t.returns, other.returns)
}

func (t *holderTaint) union(other holderTaint) {
	t.mut.union(other.mut)
	t.errorsAsWrites.union(other.errorsAsWrites)
	t.nonNilWrites.union(other.nonNilWrites)
	t.refs.union(other.refs)
	t.retRefs.union(other.retRefs)
	t.starWrites.union(other.starWrites)
	unionWriteMap(&t.writes, other.writes)
	unionHolderTaintPtr(&t.returns, other.returns)
}

func cloneHolderTaintPtr(p *holderTaint) *holderTaint {
	if p == nil || p.isEmpty() {
		return nil
	}
	c := p.clone()
	return &c
}

func unionHolderTaintPtr(dst **holderTaint, src *holderTaint) {
	if src == nil || src.isEmpty() {
		return
	}
	if *dst == nil {
		c := src.clone()
		*dst = &c
		return
	}
	(*dst).union(*src)
}

func holderTaintPtrsEqual(a, b *holderTaint) bool {
	aEmpty := a == nil || a.isEmpty()
	bEmpty := b == nil || b.isEmpty()
	if aEmpty || bEmpty {
		return aEmpty == bEmpty
	}
	return a.equal(*b)
}

func flattenReturnsIntoDirect(t holderTaint) holderTaint {
	if t.returns == nil || t.returns.isEmpty() {
		return t
	}
	out := t.clone()
	cur := out.returns
	out.returns = nil
	for cur != nil && !cur.isEmpty() {
		out.mut.union(cur.mut)
		out.errorsAsWrites.union(cur.errorsAsWrites)
		out.nonNilWrites.union(cur.nonNilWrites)
		out.refs.union(cur.refs)
		out.retRefs.union(cur.retRefs)
		out.starWrites.union(cur.starWrites)
		unionWriteMap(&out.writes, cur.writes)
		cur = cur.returns
	}
	return capHolderTaint(out, maxReturnTaintDepth, maxWriteTaintDepth)
}

func collapseWritesInto(mut, errorsAsWrites, nonNilWrites, refs, retRefs, starWrites *bitSet, writes closureWriteMap) {
	for _, wt := range writes {
		mut.union(wt.mut)
		errorsAsWrites.union(wt.errorsAsWrites)
		nonNilWrites.union(wt.nonNilWrites)
		refs.union(wt.refs)
		retRefs.union(wt.retRefs)
		starWrites.union(wt.starWrites)
		if len(wt.writes) > 0 {
			collapseWritesInto(mut, errorsAsWrites, nonNilWrites, refs, retRefs, starWrites, wt.writes)
		}
		for cur := wt.returns; cur != nil && !cur.isEmpty(); cur = cur.returns {
			mut.union(cur.mut)
			errorsAsWrites.union(cur.errorsAsWrites)
			nonNilWrites.union(cur.nonNilWrites)
			refs.union(cur.refs)
			retRefs.union(cur.retRefs)
			starWrites.union(cur.starWrites)
			if len(cur.writes) > 0 {
				collapseWritesInto(mut, errorsAsWrites, nonNilWrites, refs, retRefs, starWrites, cur.writes)
			}
		}
	}
}

func capHolderTaint(t holderTaint, maxRetDepth, maxWriteDepth int) holderTaint {
	out := holderTaint{
		mut:            t.mut.clone(),
		errorsAsWrites: t.errorsAsWrites.clone(),
		nonNilWrites:   t.nonNilWrites.clone(),
		refs:           t.refs.clone(),
		retRefs:        t.retRefs.clone(),
		starWrites:     t.starWrites.clone(),
	}
	if len(t.writes) > 0 {
		if maxWriteDepth <= 0 {
			collapseWritesInto(&out.mut, &out.errorsAsWrites, &out.nonNilWrites, &out.refs, &out.retRefs, &out.starWrites, t.writes)
		} else {
			for k, wt := range t.writes {
				addWriteTaint(&out.writes, k, capWriteTaint(wt, maxRetDepth, maxWriteDepth-1))
			}
		}
	}
	if t.returns != nil && !t.returns.isEmpty() {
		if maxRetDepth <= 0 {
			flat := flattenReturnsIntoDirect(holderTaint{returns: t.returns})
			out.mut.union(flat.mut)
			out.errorsAsWrites.union(flat.errorsAsWrites)
			out.nonNilWrites.union(flat.nonNilWrites)
			out.refs.union(flat.refs)
			out.retRefs.union(flat.retRefs)
			out.starWrites.union(flat.starWrites)
			if maxWriteDepth <= 0 {
				collapseWritesInto(&out.mut, &out.errorsAsWrites, &out.nonNilWrites, &out.refs, &out.retRefs, &out.starWrites, flat.writes)
			} else {
				for k, wt := range flat.writes {
					addWriteTaint(&out.writes, k, capWriteTaint(wt, 0, maxWriteDepth-1))
				}
			}
		} else {
			cappedRet := capHolderTaint(*t.returns, maxRetDepth-1, maxWriteDepth)
			if !cappedRet.isEmpty() {
				out.returns = &cappedRet
			}
		}
	}
	return out
}

func capWriteTaint(w writeTaint, maxRetDepth, maxWriteDepth int) writeTaint {
	return writeTaint{
		holderTaint: capHolderTaint(w.holderTaint, maxRetDepth, maxWriteDepth),
		addrs:       w.addrs.clone(),
		addrRefs:    w.addrRefs.clone(),
	}
}

type holderSubtree struct {
	taints  map[string]holderTaint
	addrs   map[string]bitSet
	aliases map[string]bitSet
}

func (h *holderSubtree) addTaint(suffix string, taint holderTaint) {
	if taint.isEmpty() {
		return
	}
	if h.taints == nil {
		h.taints = make(map[string]holderTaint)
	}
	cur := h.taints[suffix]
	cur.union(taint)
	h.taints[suffix] = cur
}

func (h *holderSubtree) addAddrs(suffix string, addrs bitSet) {
	if addrs.isEmpty() {
		return
	}
	if h.addrs == nil {
		h.addrs = make(map[string]bitSet)
	}
	cur := h.addrs[suffix]
	cur.union(addrs)
	h.addrs[suffix] = cur
}

func (h *holderSubtree) addAliases(suffix string, aliases bitSet) {
	if aliases.isEmpty() {
		return
	}
	if h.aliases == nil {
		h.aliases = make(map[string]bitSet)
	}
	cur := h.aliases[suffix]
	cur.union(aliases)
	h.aliases[suffix] = cur
}

func (h holderSubtree) flatTaint() holderTaint {
	var out holderTaint
	for _, t := range h.taints {
		out.union(t)
	}
	return out
}

func (h holderSubtree) flatAddrs() bitSet {
	var out bitSet
	for _, bs := range h.addrs {
		out.union(bs)
	}
	return out
}

func (s flowState) clone() flowState {
	if !s.reachable {
		return flowState{}
	}
	return flowState{
		reachable:             true,
		nonNil:                s.nonNil.clone(),
		policyTrusted:         s.policyTrusted.clone(),
		defaultOnlyTrusted:    s.defaultOnlyTrusted.clone(),
		postReportNonNil:      s.postReportNonNil.clone(),
		knownNil:              s.knownNil.clone(),
		inBounds:              s.inBounds.clone(),
		priorNilCheck:         s.priorNilCheck.clone(),
		transferredPriorCheck: s.transferredPriorCheck.clone(),
		maskedPriorCheck:      s.maskedPriorCheck.clone(),
		nonStableLitNil:       s.nonStableLitNil.clone(),
		nonStableCovered:      s.nonStableCovered.clone(),
		nonStableChecked:      s.nonStableChecked.clone(),
		nonStablePos:          cloneNonStablePosMap(s.nonStablePos),
		aliases:               cloneAliasMap(s.aliases),
		sliceAliases:          cloneAliasMap(s.sliceAliases),
		containers:            cloneContainerMap(s.containers),
		pathPolicy:            clonePathPolicyMap(s.pathPolicy),
		errLinks:              cloneLinkMap(s.errLinks),
		errNotNilLinks:        cloneLinkMap(s.errNotNilLinks),
		defaultErrLinks:       cloneLinkMap(s.defaultErrLinks),
		defaultErrNotNilLinks: cloneLinkMap(s.defaultErrNotNilLinks),
		okLinks:               cloneLinkMap(s.okLinks),
		falseOkLinks:          cloneLinkMap(s.falseOkLinks),
		defaultOkLinks:        cloneLinkMap(s.defaultOkLinks),
		defaultFalseOkLinks:   cloneLinkMap(s.defaultFalseOkLinks),
		provenOkLinks:         cloneLinkMap(s.provenOkLinks),
		provenFalseOkLinks:    cloneLinkMap(s.provenFalseOkLinks),
		trueNilLinks:          cloneLinkMap(s.trueNilLinks),
		falseNilLinks:         cloneLinkMap(s.falseNilLinks),
		trueNilCheckLinks:     cloneLinkMap(s.trueNilCheckLinks),
		falseNilCheckLinks:    cloneLinkMap(s.falseNilCheckLinks),
		demotedTrueNilLinks:   cloneLinkMap(s.demotedTrueNilLinks),
		demotedFalseNilLinks:  cloneLinkMap(s.demotedFalseNilLinks),
		infeasibleTrueBools:   cloneObjSet(s.infeasibleTrueBools),
		infeasibleFalseBools:  cloneObjSet(s.infeasibleFalseBools),
		errorsAsRestores:      cloneErrorsAsRestores(s.errorsAsRestores),
		holderState:           s.holderState.clone(),
	}
}

func (s flowState) equal(other flowState) bool {
	if s.reachable != other.reachable {
		return false
	}
	if !s.reachable {
		return true
	}
	return s.nonNil.equal(other.nonNil) &&
		s.policyTrusted.equal(other.policyTrusted) &&
		s.defaultOnlyTrusted.equal(other.defaultOnlyTrusted) &&
		s.postReportNonNil.equal(other.postReportNonNil) &&
		s.knownNil.equal(other.knownNil) &&
		s.inBounds.equal(other.inBounds) &&
		s.priorNilCheck.equal(other.priorNilCheck) &&
		s.transferredPriorCheck.equal(other.transferredPriorCheck) &&
		s.maskedPriorCheck.equal(other.maskedPriorCheck) &&
		s.nonStableLitNil.equal(other.nonStableLitNil) &&
		s.nonStableCovered.equal(other.nonStableCovered) &&
		s.nonStableChecked.equal(other.nonStableChecked) &&
		nonStablePosMapsEqual(s.nonStablePos, other.nonStablePos) &&
		aliasMapsEqual(s.aliases, other.aliases) &&
		aliasMapsEqual(s.sliceAliases, other.sliceAliases) &&
		containerMapsEqual(s.containers, other.containers) &&
		pathPolicyMapsEqual(s.pathPolicy, other.pathPolicy) &&
		linkMapsEqual(s.errLinks, other.errLinks) &&
		linkMapsEqual(s.errNotNilLinks, other.errNotNilLinks) &&
		linkMapsEqual(s.defaultErrLinks, other.defaultErrLinks) &&
		linkMapsEqual(s.defaultErrNotNilLinks, other.defaultErrNotNilLinks) &&
		linkMapsEqual(s.okLinks, other.okLinks) &&
		linkMapsEqual(s.falseOkLinks, other.falseOkLinks) &&
		linkMapsEqual(s.defaultOkLinks, other.defaultOkLinks) &&
		linkMapsEqual(s.defaultFalseOkLinks, other.defaultFalseOkLinks) &&
		linkMapsEqual(s.provenOkLinks, other.provenOkLinks) &&
		linkMapsEqual(s.provenFalseOkLinks, other.provenFalseOkLinks) &&
		linkMapsEqual(s.trueNilLinks, other.trueNilLinks) &&
		linkMapsEqual(s.falseNilLinks, other.falseNilLinks) &&
		linkMapsEqual(s.trueNilCheckLinks, other.trueNilCheckLinks) &&
		linkMapsEqual(s.falseNilCheckLinks, other.falseNilCheckLinks) &&
		linkMapsEqual(s.demotedTrueNilLinks, other.demotedTrueNilLinks) &&
		linkMapsEqual(s.demotedFalseNilLinks, other.demotedFalseNilLinks) &&
		objSetsEqual(s.infeasibleTrueBools, other.infeasibleTrueBools) &&
		objSetsEqual(s.infeasibleFalseBools, other.infeasibleFalseBools) &&
		errorsAsRestoresEqual(s.errorsAsRestores, other.errorsAsRestores) &&
		s.holderState.equal(other.holderState)
}

func (s flowState) provenNonNil() bitSet {
	p := s.nonNil.clone()
	p.andNot(s.policyTrusted)
	return p
}

func (s flowState) isHardProvenNonNil(pid pathID) bool {
	return s.nonNil.has(pid) && !s.policyTrusted.has(pid)
}

// withoutPolicyTrusted returns a copy of s with policyTrusted non-nil bits
// stripped while preserving hardProvenNonNil, knownNil, all companion/bool
// links, and holderState so soft bool-link differentials stay monotone in
// Phase 1b even when a linked pointer is already policy-trusted on entry.
func (s flowState) withoutPolicyTrusted() flowState {
	if !s.reachable {
		return flowState{}
	}
	out := s.clone()
	stripped := out.policyTrusted.clone()
	out.nonNil.andNot(out.policyTrusted)
	out.policyTrusted = bitSet{}
	out.defaultOnlyTrusted = bitSet{}
	stripped.forEach(func(pid pathID) {
		out.onRevokeNonNilReseed(pid)
	})
	return out
}

// hardProjection returns the Phase 1a hard-fact projection of s: reachability,
// hardProvenNonNil, knownNil, hard bool-stored guard links, and holderState,
// stripping all Phase 1b policy-trusted facts, soft companion links, check
// history, and post-report deduplication bits.
func (s flowState) hardProjection() flowState {
	if !s.reachable {
		return flowState{}
	}
	return flowState{
		reachable:            true,
		nonNil:               s.provenNonNil(),
		knownNil:             s.knownNil.clone(),
		inBounds:             s.inBounds.clone(),
		nonStableLitNil:      s.nonStableLitNil.clone(),
		aliases:              cloneAliasMap(s.aliases),
		sliceAliases:         cloneAliasMap(s.sliceAliases),
		containers:           hardProjectContainers(s.containers),
		provenOkLinks:        cloneLinkMap(s.provenOkLinks),
		provenFalseOkLinks:   cloneLinkMap(s.provenFalseOkLinks),
		trueNilLinks:         cloneLinkMap(s.trueNilLinks),
		falseNilLinks:        cloneLinkMap(s.falseNilLinks),
		infeasibleTrueBools:  cloneObjSet(s.infeasibleTrueBools),
		infeasibleFalseBools: cloneObjSet(s.infeasibleFalseBools),
		errorsAsRestores:     hardProjectErrorsAsRestores(s.errorsAsRestores),
		holderState:          s.holderState.clone(),
	}
}

// clampToPhase1a pins s's hard facts to the converged frozen Phase 1a state
// for a CFG block. Any nonNil bit absent from frozen1a.nonNil cannot remain
// hard-proven and is demoted to policyTrusted, while frozen1a.knownNil
// overrides soft nonNil.
func (s *flowState) clampToPhase1a(frozen1a flowState) {
	if !frozen1a.reachable {
		*s = flowState{}
		return
	}
	s.reachable = true
	softOnly := s.nonNil.clone()
	softOnly.andNot(frozen1a.nonNil)
	s.policyTrusted.union(softOnly)
	s.nonNil.union(frozen1a.nonNil)
	s.policyTrusted.andNot(frozen1a.nonNil)
	s.defaultOnlyTrusted.andNot(frozen1a.nonNil)

	s.knownNil = frozen1a.knownNil.clone()
	s.inBounds = frozen1a.inBounds.clone()
	s.nonNil.andNot(s.knownNil)
	s.policyTrusted.andNot(s.knownNil)
	s.defaultOnlyTrusted.andNot(s.knownNil)
	s.defaultOnlyTrusted.intersect(s.policyTrusted)
	s.nonStableLitNil = frozen1a.nonStableLitNil.clone()
	s.clearNonStableCoveredSet(s.nonStableLitNil)
	s.aliases = cloneAliasMap(frozen1a.aliases)
	s.sliceAliases = cloneAliasMap(frozen1a.sliceAliases)
	clampContainers(&s.containers, frozen1a.containers)
	s.clampPathPolicyToPhase1a(frozen1a)

	s.provenOkLinks = cloneLinkMap(frozen1a.provenOkLinks)
	s.provenFalseOkLinks = cloneLinkMap(frozen1a.provenFalseOkLinks)
	s.trueNilLinks = cloneLinkMap(frozen1a.trueNilLinks)
	s.falseNilLinks = cloneLinkMap(frozen1a.falseNilLinks)
	restrictLinkMap(&s.trueNilCheckLinks, frozen1a.trueNilLinks)
	restrictLinkMap(&s.falseNilCheckLinks, frozen1a.falseNilLinks)
	s.infeasibleTrueBools = cloneObjSet(frozen1a.infeasibleTrueBools)
	s.infeasibleFalseBools = cloneObjSet(frozen1a.infeasibleFalseBools)
	for obj := range s.infeasibleTrueBools {
		delete(s.okLinks, obj)
		delete(s.defaultOkLinks, obj)
		delete(s.demotedTrueNilLinks, obj)
	}
	for obj := range s.infeasibleFalseBools {
		delete(s.falseOkLinks, obj)
		delete(s.defaultFalseOkLinks, obj)
		delete(s.demotedFalseNilLinks, obj)
	}
	clampErrorsAsRestores(&s.errorsAsRestores, frozen1a.errorsAsRestores)
	s.holderState = frozen1a.holderState.clone()
}

func (s *flowState) setProvenNonNil(pid pathID) {
	s.nonNil.set(pid)
	s.policyTrusted.clear(pid)
	s.defaultOnlyTrusted.clear(pid)
	s.knownNil.clear(pid)
	s.onSetNonNilPolicy(pid)
}

func (s *flowState) setPolicyTrustedNonNil(pid pathID) {
	s.knownNil.clear(pid)
	s.defaultOnlyTrusted.clear(pid)
	if !s.nonNil.has(pid) {
		s.nonNil.set(pid)
		s.policyTrusted.set(pid)
	}
	s.onSetNonNilPolicy(pid)
}

func (s *flowState) setDefaultOnlyTrustedNonNil(pid pathID) {
	s.knownNil.clear(pid)
	if !s.nonNil.has(pid) {
		s.nonNil.set(pid)
		s.policyTrusted.set(pid)
		s.defaultOnlyTrusted.set(pid)
	}
	s.onSetNonNilPolicy(pid)
}

func (s *flowState) revokePolicyTrusted(pid pathID) {
	if !s.policyTrusted.has(pid) {
		return
	}
	s.nonNil.clear(pid)
	s.policyTrusted.clear(pid)
	s.defaultOnlyTrusted.clear(pid)
	s.clearLinksMatching(linkMapNonNil, linkMapNonNil, pid)
	clearTargetInErrorsAsRestores(s.errorsAsRestores, pid)
	s.onRevokeNonNilReseed(pid)
}

// revokeAndMarkKnownNil demotes a policy-trusted non-nil bit, clears
// postReportNonNil per [R-EMIT] Kill (b), and marks pid as knownNil on a
// nil-comparison edge while preserving err/ok links consistently whether pid
// was already PolicyTrusted or still pending its link. This keeps transfer and
// CFG merges monotone while knownNil blocks err/ok promotion on the nil branch
// and fall-through merges drop nonNil unless a later err/ok guard
// re-establishes it.
func (s *flowState) revokeAndMarkKnownNil(pid pathID) {
	if !s.reachable {
		return
	}
	if s.isHardProvenNonNil(pid) {
		*s = flowState{}
		return
	}
	if s.policyTrusted.has(pid) {
		s.nonNil.clear(pid)
		s.policyTrusted.clear(pid)
		s.defaultOnlyTrusted.clear(pid)
	}
	s.postReportNonNil.clear(pid)
	s.knownNil.set(pid)
	s.onRevokeNonNilReseed(pid)
}

func (f *funcFlow) applyNilLinks(s *flowState, links, checkLinks map[types.Object]bitSet, obj types.Object, hardOnly, suppressPriorNilCheck bool) {
	applyNilLinksWithFlow(f, s, links, checkLinks, obj, hardOnly, suppressPriorNilCheck)
}

func applyNilLinksWithFlow(f *funcFlow, s *flowState, links, checkLinks map[types.Object]bitSet, obj types.Object, hardOnly, suppressPriorNilCheck bool) {
	if s == nil || !s.reachable {
		return
	}
	if bs, ok := links[obj]; ok {
		if bs.intersects(s.provenNonNil()) {
			*s = flowState{}
			return
		}
		var checkBS bitSet
		if !hardOnly && !suppressPriorNilCheck {
			checkBS = checkLinks[obj]
		}
		bs.forEach(func(pid pathID) {
			if !s.reachable {
				return
			}
			hasCheck := !suppressPriorNilCheck && checkBS.has(pid)
			propagateKnownNilWithFlow(f, s, pid, hardOnly, !hasCheck)
			if !hardOnly && hasCheck {
				line := 0
				if f != nil && obj != nil {
					line = f.lineOf(obj.Pos())
				}
				s.recordDirectCheckPolicy(pid, line)
			}
		})
	}
}

func (s *flowState) applyNilLinks(links, checkLinks map[types.Object]bitSet, obj types.Object, hardOnly, suppressPriorNilCheck bool) {
	applyNilLinksWithFlow(nil, s, links, checkLinks, obj, hardOnly, suppressPriorNilCheck)
}

// demoteEscapedProven demotes proven non-nil bits (and proven ok/falseOk
// links and live must-equal aliases) on escaped targets to policy-trusted (or
// clears them during Phase 1a hard-only solving) so ordinary optimistic uses
// without a re-check stay silent while a subsequent explicit nil check revokes
// the stale proof. Per [R-EMIT], postReportNonNil is preserved unchanged in
// its own bitset across NonTargetingOps and is never promoted into
// nonNil/policyTrusted.
func (s *flowState) demoteEscapedProven(targets bitSet, hardOnly bool) {
	s.demoteAliases(targets, linkNT)
	if hardOnly {
		s.nonNil.andNot(targets)
		s.policyTrusted.andNot(targets)
		s.defaultOnlyTrusted.andNot(targets)
		if len(s.provenOkLinks) > 0 {
			clearTargetsInLinkMap(s.provenOkLinks, targets)
		}
		if len(s.provenFalseOkLinks) > 0 {
			clearTargetsInLinkMap(s.provenFalseOkLinks, targets)
		}
		if len(s.errorsAsRestores) > 0 {
			demoteErrorsAsRestoreTargets(&s.errorsAsRestores, targets, true)
		}
		return
	}
	if !s.nonNil.isEmpty() {
		demote := s.nonNil.clone()
		demote.intersect(targets)
		s.policyTrusted.union(demote)
	}
	if len(s.provenOkLinks) > 0 {
		demoteProvenLinks(&s.provenOkLinks, &s.okLinks, targets)
	}
	if len(s.provenFalseOkLinks) > 0 {
		demoteProvenLinks(&s.provenFalseOkLinks, &s.falseOkLinks, targets)
	}
	if len(s.errorsAsRestores) > 0 {
		demoteErrorsAsRestoreTargets(&s.errorsAsRestores, targets, false)
	}
}

func clearTargetsInLinkMap(m map[types.Object]bitSet, targets bitSet) {
	for k, bs := range m {
		bs.andNot(targets)
		if bs.isEmpty() {
			delete(m, k)
		} else {
			m[k] = bs
		}
	}
}

func demoteProvenLinks(proven, trusted *map[types.Object]bitSet, targets bitSet) {
	for k, bs := range *proven {
		demoted := bs.clone()
		demoted.intersect(targets)
		if demoted.isEmpty() {
			continue
		}
		addBitSetToMap(trusted, k, demoted)
		bs.andNot(targets)
		if bs.isEmpty() {
			delete(*proven, k)
		} else {
			(*proven)[k] = bs
		}
	}
}

// demoteEscapedBoolLinkKeys demotes proven ok/falseOk link entries keyed by
// escaped companion bools to policy-trusted (or deletes them in Phase 1a) and
// clears their nil-alias link entries after an opaque call, goroutine launch,
// or channel synchronization.
func (s *flowState) demoteEscapedBoolLinkKeys(escapedBools map[types.Object]bool, hardOnly bool) {
	hasAny := len(s.infeasibleTrueBools) > 0 || len(s.infeasibleFalseBools) > 0 || len(s.errorsAsRestores) > 0
	if !hasAny {
		for _, entry := range s.linkMaps() {
			if (entry.flags&linkMapHard != 0 || entry.flags&linkMapNil != 0) && len(*entry.m) > 0 {
				hasAny = true
				break
			}
		}
	}
	if !hasAny {
		return
	}
	for obj := range escapedBools {
		if bs, ok := s.provenOkLinks[obj]; ok {
			if !hardOnly {
				addBitSetToMap(&s.okLinks, obj, bs)
			}
			delete(s.provenOkLinks, obj)
		}
		if bs, ok := s.provenFalseOkLinks[obj]; ok {
			if !hardOnly {
				addBitSetToMap(&s.falseOkLinks, obj, bs)
			}
			delete(s.provenFalseOkLinks, obj)
		}
		s.deleteKeyFromLinksMatching(linkMapNil, linkMapNil, obj)
		delete(s.infeasibleTrueBools, obj)
		delete(s.infeasibleFalseBools, obj)
		if r, ok := s.errorsAsRestores[obj]; ok {
			if hardOnly {
				delete(s.errorsAsRestores, obj)
			} else {
				if r.hardProvenNonNil {
					r.hardProvenNonNil = false
					r.policyTrusted = true
				}
				r.knownNil = false
				for pid, sub := range r.subPaths {
					if sub.hardProvenNonNil {
						sub.hardProvenNonNil = false
						sub.policyTrusted = true
					}
					sub.knownNil = false
					if sub.isEmpty() {
						delete(r.subPaths, pid)
					} else {
						r.subPaths[pid] = sub
					}
				}
				if len(r.subPaths) == 0 {
					r.subPaths = nil
				}
				for pair, mask := range r.savedAliases {
					if mask&linkU != 0 {
						r.savedAliases[pair] = (mask &^ linkU) | linkNT
					}
				}
				if r.isEmpty() {
					delete(s.errorsAsRestores, obj)
				} else {
					s.errorsAsRestores[obj] = r
				}
			}
		}
	}
}

// demoteOnErrorsAs applies the [R-COND] call-site transfer for
// errors.As(err, &target) (and closure-summarized errors.As writes): clears
// knownNil and stale nil-alias links, clears postReportNonNil, and demotes any
// existing hardProvenNonNil (plus proven bool links) to policyTrusted because
// errors.As can assign a typed-nil error from the error chain into target.
func (s *flowState) demoteOnErrorsAs(pid pathID, hardOnly bool) {
	s.clearKnownNilOnPossibleNonNilWrite(pid)
	s.postReportNonNil.clear(pid)
	var target bitSet
	target.set(pid)
	s.demoteEscapedProven(target, hardOnly)
}

// clearKnownNilForNonTargetingCall clears knownNil, nil-alias links, and
// knownNil bits in errorsAsRestores on pid after an opaque call, goroutine
// launch, or channel synchronization that does not explicitly target pid.
// Non-nil-concluding companion links (errLinks, okLinks, falseOkLinks,
// provenOkLinks, provenFalseOkLinks) and non-knownNil errorsAsRestores are
// preserved so escaped pointers keep the same err/ok-link behavior as
// unescaped locals across opaque calls (e.g. logging inside `if shared == nil`).
func (s *flowState) clearKnownNilForNonTargetingCall(pid pathID, hardOnly bool) {
	s.knownNil.clear(pid)
	if !hardOnly {
		moveBitToLinkMap(s.trueNilCheckLinks, &s.demotedTrueNilLinks, pid)
		moveBitToLinkMap(s.falseNilCheckLinks, &s.demotedFalseNilLinks, pid)
	}
	clearBitInLinkMap(s.trueNilLinks, pid)
	clearBitInLinkMap(s.falseNilLinks, pid)
	clearBitInLinkMap(s.trueNilCheckLinks, pid)
	clearBitInLinkMap(s.falseNilCheckLinks, pid)
	clearKnownNilInErrorsAsRestores(&s.errorsAsRestores, pid)
}

func moveBitToLinkMap(src map[types.Object]bitSet, dst *map[types.Object]bitSet, pid pathID) {
	for k, bs := range src {
		if !bs.has(pid) {
			continue
		}
		if *dst == nil {
			*dst = make(map[types.Object]bitSet)
		}
		cur := (*dst)[k]
		cur.set(pid)
		(*dst)[k] = cur
	}
}

// clearKnownNilOnPossibleNonNilWrite clears stale nil-alias links, knownNil,
// and knownNil restore bits on pid when a may-write can assign a guaranteed
// non-nil pointer without guaranteeing non-nil. Hard provenOkLinks,
// provenFalseOkLinks, and hard errorsAsRestores are preserved unconditionally
// because a guaranteed non-nil write can never falsify "non-nil if ok", keeping
// Phase 1a strictly monotone across joins, while Phase 1b clears soft
// err/ok/falseOk links and policyTrusted restores contradicted by frozen
// knownNil.
func (s *flowState) clearKnownNilOnPossibleNonNilWrite(pid pathID) {
	s.clearLinksMatching(linkMapNil, linkMapNil, pid)
	clearKnownNilInErrorsAsRestores(&s.errorsAsRestores, pid)
	if !s.knownNil.has(pid) {
		return
	}
	s.knownNil.clear(pid)
	s.clearLinksMatching(linkMapHard|linkMapNonNil, linkMapNonNil, pid)
	clearPolicyTrustedInErrorsAsRestores(&s.errorsAsRestores, pid)
}

// promoteErrLink, promoteOkLink, and promoteFalseOkLink resolve companion
// links in Phase 1b over frozen Phase 1a knownNil/hardProvenNonNil facts.
// Because knownNil and hardProvenNonNil are frozen from Phase 1a before Phase
// 1b runs and non-nil links join via positive [R-JOIN] vacuous satisfaction
// over hardProvenNonNil with zero subtraction, subtracting knownNil is
// strictly monotone in Phase 1b while preserving idiomatic diamond joins such
// as `if res != nil { defer res.Close() }; if err != nil`.
func (f *funcFlow) promoteErrLink(s *flowState, obj types.Object) {
	promoteErrLinkWithFlow(f, s, obj)
}

func promoteErrLinkWithFlow(f *funcFlow, s *flowState, obj types.Object) {
	if s == nil || !s.reachable {
		return
	}
	if bs, ok := s.errLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		targets.forEach(func(pid pathID) {
			propagatePolicyTrustedWithFlow(f, s, pid)
		})
	}
	if bs, ok := s.defaultErrLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		targets.forEach(func(pid pathID) {
			propagateDefaultOnlyTrustedWithFlow(f, s, pid)
		})
	}
}

func (s *flowState) promoteErrLink(obj types.Object) {
	promoteErrLinkWithFlow(nil, s, obj)
}

func (f *funcFlow) promoteErrNotNilLink(s *flowState, obj types.Object) {
	if s == nil || !s.reachable {
		return
	}
	if bs, ok := s.errNotNilLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		targets.forEach(func(pid pathID) {
			propagatePolicyTrustedWithFlow(f, s, pid)
		})
	}
	if bs, ok := s.defaultErrNotNilLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		targets.forEach(func(pid pathID) {
			propagateDefaultOnlyTrustedWithFlow(f, s, pid)
		})
	}
}

func (f *funcFlow) promoteOkLink(s *flowState, obj types.Object, hardOnly bool) {
	promoteOkLinkWithFlow(f, s, obj, hardOnly)
}

func promoteOkLinkWithFlow(f *funcFlow, s *flowState, obj types.Object, hardOnly bool) {
	if s == nil || !s.reachable {
		return
	}
	if bs, ok := s.provenOkLinks[obj]; ok {
		if bs.intersects(s.knownNil) {
			*s = flowState{}
			return
		}
		bs.forEach(func(pid pathID) {
			if s.reachable {
				propagateProvenNonNilWithFlow(f, s, pid, hardOnly)
			}
		})
		if !s.reachable {
			return
		}
	}
	if hardOnly {
		return
	}
	if bs, ok := s.okLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		targets.forEach(func(pid pathID) {
			propagatePolicyTrustedWithFlow(f, s, pid)
		})
	}
	if bs, ok := s.defaultOkLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		targets.forEach(func(pid pathID) {
			propagateDefaultOnlyTrustedWithFlow(f, s, pid)
		})
	}
}

func (s *flowState) promoteOkLink(obj types.Object, hardOnly bool) {
	promoteOkLinkWithFlow(nil, s, obj, hardOnly)
}

func (f *funcFlow) promoteFalseOkLink(s *flowState, obj types.Object, hardOnly bool) {
	promoteFalseOkLinkWithFlow(f, s, obj, hardOnly)
}

func promoteFalseOkLinkWithFlow(f *funcFlow, s *flowState, obj types.Object, hardOnly bool) {
	if s == nil || !s.reachable {
		return
	}
	if bs, ok := s.provenFalseOkLinks[obj]; ok {
		if bs.intersects(s.knownNil) {
			*s = flowState{}
			return
		}
		bs.forEach(func(pid pathID) {
			if s.reachable {
				propagateProvenNonNilWithFlow(f, s, pid, hardOnly)
			}
		})
		if !s.reachable {
			return
		}
	}
	if hardOnly {
		return
	}
	if bs, ok := s.falseOkLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		targets.forEach(func(pid pathID) {
			propagatePolicyTrustedWithFlow(f, s, pid)
		})
	}
	if bs, ok := s.defaultFalseOkLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		targets.forEach(func(pid pathID) {
			propagateDefaultOnlyTrustedWithFlow(f, s, pid)
		})
	}
}

func (s *flowState) promoteFalseOkLink(obj types.Object, hardOnly bool) {
	promoteFalseOkLinkWithFlow(nil, s, obj, hardOnly)
}

func (s *flowState) addErrLink(errObj types.Object, pid pathID) {
	if s.errLinks == nil {
		s.errLinks = make(map[types.Object]bitSet)
	}
	bs := s.errLinks[errObj]
	bs.set(pid)
	s.errLinks[errObj] = bs
}

func (s *flowState) addErrNotNilLink(errObj types.Object, pid pathID) {
	if s.errNotNilLinks == nil {
		s.errNotNilLinks = make(map[types.Object]bitSet)
	}
	bs := s.errNotNilLinks[errObj]
	bs.set(pid)
	s.errNotNilLinks[errObj] = bs
}

func (s *flowState) addDefaultErrLink(errObj types.Object, pid pathID) {
	if s.defaultErrLinks == nil {
		s.defaultErrLinks = make(map[types.Object]bitSet)
	}
	bs := s.defaultErrLinks[errObj]
	bs.set(pid)
	s.defaultErrLinks[errObj] = bs
}

func (s *flowState) addDefaultErrNotNilLink(errObj types.Object, pid pathID) {
	if s.defaultErrNotNilLinks == nil {
		s.defaultErrNotNilLinks = make(map[types.Object]bitSet)
	}
	bs := s.defaultErrNotNilLinks[errObj]
	bs.set(pid)
	s.defaultErrNotNilLinks[errObj] = bs
}

func (s *flowState) addOkLink(okObj types.Object, pid pathID) {
	if s.okLinks == nil {
		s.okLinks = make(map[types.Object]bitSet)
	}
	bs := s.okLinks[okObj]
	bs.set(pid)
	s.okLinks[okObj] = bs
}

func (s *flowState) addDefaultOkLink(okObj types.Object, pid pathID) {
	if s.defaultOkLinks == nil {
		s.defaultOkLinks = make(map[types.Object]bitSet)
	}
	bs := s.defaultOkLinks[okObj]
	bs.set(pid)
	s.defaultOkLinks[okObj] = bs
}

func (s *flowState) addProvenOkLink(okObj types.Object, pid pathID) {
	if s.provenOkLinks == nil {
		s.provenOkLinks = make(map[types.Object]bitSet)
	}
	bs := s.provenOkLinks[okObj]
	bs.set(pid)
	s.provenOkLinks[okObj] = bs
}

func (s *flowState) setOkLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.okLinks, okObj, bs)
}

func (s *flowState) setFalseOkLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.falseOkLinks, okObj, bs)
}

func (s *flowState) setDefaultOkLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.defaultOkLinks, okObj, bs)
}

func (s *flowState) setDefaultFalseOkLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.defaultFalseOkLinks, okObj, bs)
}

func (s *flowState) setProvenOkLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.provenOkLinks, okObj, bs)
}

func (s *flowState) setProvenFalseOkLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.provenFalseOkLinks, okObj, bs)
}

func (s *flowState) setTrueNilLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.trueNilLinks, okObj, bs)
}

func (s *flowState) setFalseNilLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.falseNilLinks, okObj, bs)
}

func (s *flowState) setTrueNilCheckLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.trueNilCheckLinks, okObj, bs)
}

func (s *flowState) setFalseNilCheckLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.falseNilCheckLinks, okObj, bs)
}

func (s *flowState) setInfeasibleTrueBool(okObj types.Object) {
	if okObj == nil {
		return
	}
	if s.infeasibleTrueBools == nil {
		s.infeasibleTrueBools = make(map[types.Object]struct{})
	}
	s.infeasibleTrueBools[okObj] = struct{}{}
	s.deleteKeyFromLinksMatching(linkMapPosBool, linkMapPosBool, okObj)
}

func (s *flowState) setInfeasibleFalseBool(okObj types.Object) {
	if okObj == nil {
		return
	}
	if s.infeasibleFalseBools == nil {
		s.infeasibleFalseBools = make(map[types.Object]struct{})
	}
	s.infeasibleFalseBools[okObj] = struct{}{}
	s.deleteKeyFromLinksMatching(linkMapNegBool, linkMapNegBool, okObj)
}

func (s *flowState) setErrorsAsRestore(okObj types.Object, r errorsAsRestore) {
	if r.isEmpty() {
		delete(s.errorsAsRestores, okObj)
		return
	}
	if s.errorsAsRestores == nil {
		s.errorsAsRestores = make(map[types.Object]errorsAsRestore)
	}
	s.errorsAsRestores[okObj] = r.clone()
}

func (s *flowState) applyErrorsAsRestore(r errorsAsRestore, hardOnly bool) {
	if !s.reachable || r.isEmpty() {
		return
	}
	if r.hardProvenNonNil {
		if s.knownNil.has(r.target) {
			*s = flowState{}
			return
		}
		s.setProvenNonNil(r.target)
	} else if r.knownNil {
		if s.isHardProvenNonNil(r.target) {
			*s = flowState{}
			return
		}
		s.nonNil.clear(r.target)
		s.policyTrusted.clear(r.target)
		s.defaultOnlyTrusted.clear(r.target)
		s.postReportNonNil.clear(r.target)
		s.knownNil.set(r.target)
	} else if !hardOnly && r.policyTrusted {
		if r.defaultOnlyTrusted {
			s.setDefaultOnlyTrustedNonNil(r.target)
		} else {
			s.setPolicyTrustedNonNil(r.target)
		}
	}
	if !hardOnly {
		if r.postReportNonNil {
			s.postReportNonNil.set(r.target)
		}
		if r.priorNilCheck {
			s.priorNilCheck.set(r.target)
		}
	}
	for pid, sr := range r.subPaths {
		if sr.hardProvenNonNil {
			if s.knownNil.has(pid) {
				*s = flowState{}
				return
			}
			s.setProvenNonNil(pid)
		} else if sr.knownNil {
			if s.isHardProvenNonNil(pid) {
				*s = flowState{}
				return
			}
			s.nonNil.clear(pid)
			s.policyTrusted.clear(pid)
			s.defaultOnlyTrusted.clear(pid)
			s.postReportNonNil.clear(pid)
			s.knownNil.set(pid)
		} else if !hardOnly && sr.policyTrusted {
			if sr.defaultOnlyTrusted {
				s.setDefaultOnlyTrustedNonNil(pid)
			} else {
				s.setPolicyTrustedNonNil(pid)
			}
		}
		if !hardOnly {
			if sr.postReportNonNil {
				s.postReportNonNil.set(pid)
			}
			if sr.priorNilCheck {
				s.priorNilCheck.set(pid)
			}
			if sr.transferredPriorCheck {
				s.transferredPriorCheck.set(pid)
			}
			if sr.hasSavedPolicy {
				s.setPathPolicy(pid, sr.savedPolicy)
			}
		}
	}
	for pair, mask := range r.savedAliases {
		if mask == 0 {
			continue
		}
		s.addAlias(pair.a, pair.b, mask)
	}
}

func addBitSetToMap[K comparable](m *map[K]bitSet, key K, bs bitSet) {
	if bs.isEmpty() {
		return
	}
	if *m == nil {
		*m = make(map[K]bitSet)
	}
	cur := (*m)[key]
	cur.union(bs)
	(*m)[key] = cur
}

func setBitSetInMap[K comparable](m *map[K]bitSet, key K, bs bitSet) {
	if bs.isEmpty() {
		delete(*m, key)
		return
	}
	if *m == nil {
		*m = make(map[K]bitSet)
	}
	(*m)[key] = bs.clone()
}

func (h *holderState) addHolderTaint(key holderKey, taint holderTaint) {
	if key.isZero() || taint.isEmpty() {
		return
	}
	key = capHolderKey(key)
	taint = capHolderTaint(taint, maxReturnTaintDepth, maxWriteTaintDepth)
	addBitSetToMap(&h.holderMutates, key, taint.mut)
	addBitSetToMap(&h.holderErrorsAsWrites, key, taint.errorsAsWrites)
	addBitSetToMap(&h.holderNonNilWrites, key, taint.nonNilWrites)
	addBitSetToMap(&h.holderRefs, key, taint.refs)
	addBitSetToMap(&h.holderRetRefs, key, taint.retRefs)
	addBitSetToMap(&h.holderStarWrites, key, taint.starWrites)
	addHolderWrites(&h.holderWrites, key, taint.writes)
	if taint.returns != nil && !taint.returns.isEmpty() {
		addHolderReturns(&h.holderReturns, key, *taint.returns)
	}
}

func (h *holderState) deleteHolderSubtree(prefix holderKey) {
	if prefix.isZero() {
		return
	}
	deleteHolderBitSetSubtree(h.holderMutates, prefix)
	deleteHolderBitSetSubtree(h.holderErrorsAsWrites, prefix)
	deleteHolderBitSetSubtree(h.holderNonNilWrites, prefix)
	deleteHolderBitSetSubtree(h.holderRefs, prefix)
	deleteHolderBitSetSubtree(h.holderRetRefs, prefix)
	deleteHolderBitSetSubtree(h.holderStarWrites, prefix)
	for k := range h.holderWrites {
		if prefix.isPrefixOf(k) {
			delete(h.holderWrites, k)
		}
	}
	for k := range h.holderReturns {
		if prefix.isPrefixOf(k) {
			delete(h.holderReturns, k)
		}
	}
}

func (h *holderState) addAddrHolders(key holderKey, held bitSet) {
	if key.isZero() {
		return
	}
	addBitSetToMap(&h.addrHolders, capHolderKey(key), held)
}

func (h *holderState) deleteAddrSubtree(prefix holderKey) {
	if prefix.isZero() {
		return
	}
	deleteHolderBitSetSubtree(h.addrHolders, prefix)
}

func (h *holderState) addHolderAliases(key holderKey, aliases bitSet) {
	if key.isZero() {
		return
	}
	addBitSetToMap(&h.holderAliases, capHolderKey(key), aliases)
}

func (h *holderState) deleteHolderAliasSubtree(prefix holderKey) {
	if prefix.isZero() {
		return
	}
	deleteHolderBitSetSubtree(h.holderAliases, prefix)
}

func (h holderState) collectOverlappingHolderAliases(query holderKey, out *bitSet) {
	if query.isZero() {
		return
	}
	for k, bs := range h.holderAliases {
		if k.overlaps(query) {
			out.union(bs)
		}
	}
}

func deleteHolderBitSetSubtree(m map[holderKey]bitSet, prefix holderKey) {
	for k := range m {
		if prefix.isPrefixOf(k) {
			delete(m, k)
		}
	}
}

func (h holderState) collectOverlappingHolderTaint(query holderKey, out *holderTaint) {
	if query.isZero() {
		return
	}
	for k, bs := range h.holderMutates {
		if k.overlaps(query) {
			out.mut.union(bs)
		}
	}
	for k, bs := range h.holderErrorsAsWrites {
		if k.overlaps(query) {
			out.errorsAsWrites.union(bs)
		}
	}
	for k, bs := range h.holderNonNilWrites {
		if k.overlaps(query) {
			out.nonNilWrites.union(bs)
		}
	}
	for k, rs := range h.holderRefs {
		if k.overlaps(query) {
			out.refs.union(rs)
		}
	}
	for k, rs := range h.holderRetRefs {
		if k.overlaps(query) {
			out.retRefs.union(rs)
		}
	}
	for k, sw := range h.holderStarWrites {
		if k.overlaps(query) {
			out.starWrites.union(sw)
		}
	}
	for k, ws := range h.holderWrites {
		if k.overlaps(query) {
			unionWriteMap(&out.writes, ws)
		}
	}
	for k, ret := range h.holderReturns {
		if k.overlaps(query) {
			r := ret
			unionHolderTaintPtr(&out.returns, &r)
		}
	}
}

func (h holderState) collectOverlappingAddrHolders(query holderKey, out *bitSet) {
	if query.isZero() {
		return
	}
	for k, bs := range h.addrHolders {
		if k.overlaps(query) {
			out.union(bs)
		}
	}
}

func meetFlowState(a, b flowState) flowState {
	if !a.reachable {
		return b.clone()
	}
	if !b.reachable {
		return a.clone()
	}
	nn := a.nonNil.clone()
	nn.intersect(b.nonNil)
	pt := a.policyTrusted.clone()
	pt.union(b.policyTrusted)
	pt.intersect(nn)
	dot := a.defaultOnlyTrusted.clone()
	dot.union(b.defaultOnlyTrusted)
	dot.intersect(pt)
	// Per [R-EMIT], postReportNonNil joins by strict must-intersection across
	// reachable incoming edges without vacuous satisfaction from nonNil.
	pr := a.postReportNonNil.clone()
	pr.intersect(b.postReportNonNil)
	kn := a.knownNil.clone()
	kn.intersect(b.knownNil)
	ib := a.inBounds.clone()
	ib.intersect(b.inBounds)
	aProven := a.provenNonNil()
	bProven := b.provenNonNil()
	prior := a.priorNilCheck.clone()
	prior.union(b.priorNilCheck)
	transPrior := a.transferredPriorCheck.clone()
	transPrior.union(b.transferredPriorCheck)
	maskedPrior := a.maskedPriorCheck.clone()
	maskedPrior.union(b.maskedPriorCheck)
	nsLitNil := a.nonStableLitNil.clone()
	nsLitNil.union(b.nonStableLitNil)
	nsCov := a.nonStableCovered.clone()
	nsCov.intersect(b.nonStableCovered)
	nsCov.andNot(nsLitNil)
	nsChk := a.nonStableChecked.clone()
	nsChk.union(b.nonStableChecked)
	return flowState{
		reachable:             true,
		nonNil:                nn,
		policyTrusted:         pt,
		defaultOnlyTrusted:    dot,
		postReportNonNil:      pr,
		knownNil:              kn,
		inBounds:              ib,
		priorNilCheck:         prior,
		transferredPriorCheck: transPrior,
		maskedPriorCheck:      maskedPrior,
		nonStableLitNil:       nsLitNil,
		nonStableCovered:      nsCov,
		nonStableChecked:      nsChk,
		nonStablePos:          meetNonStablePosMaps(a.nonStablePos, b.nonStablePos, nsChk, nsCov),
		aliases:               meetAliasMaps(a.aliases, b.aliases),
		sliceAliases:          meetAliasMaps(a.sliceAliases, b.sliceAliases),
		containers:            meetContainerMaps(a.containers, b.containers),
		pathPolicy:            meetPathPolicyMaps(a.pathPolicy, b.pathPolicy, a.nonNil, b.nonNil, a.knownNil, b.knownNil),
		errLinks:              meetLinkMaps(a.errLinks, b.errLinks, aProven, bProven, nil, nil),
		errNotNilLinks:        meetLinkMaps(a.errNotNilLinks, b.errNotNilLinks, aProven, bProven, nil, nil),
		defaultErrLinks:       meetLinkMaps(a.defaultErrLinks, b.defaultErrLinks, aProven, bProven, nil, nil),
		defaultErrNotNilLinks: meetLinkMaps(a.defaultErrNotNilLinks, b.defaultErrNotNilLinks, aProven, bProven, nil, nil),
		okLinks:               meetLinkMaps(a.okLinks, b.okLinks, aProven, bProven, a.infeasibleTrueBools, b.infeasibleTrueBools),
		falseOkLinks:          meetLinkMaps(a.falseOkLinks, b.falseOkLinks, aProven, bProven, a.infeasibleFalseBools, b.infeasibleFalseBools),
		defaultOkLinks:        meetLinkMaps(a.defaultOkLinks, b.defaultOkLinks, aProven, bProven, a.infeasibleTrueBools, b.infeasibleTrueBools),
		defaultFalseOkLinks:   meetLinkMaps(a.defaultFalseOkLinks, b.defaultFalseOkLinks, aProven, bProven, a.infeasibleFalseBools, b.infeasibleFalseBools),
		provenOkLinks:         meetLinkMaps(a.provenOkLinks, b.provenOkLinks, aProven, bProven, a.infeasibleTrueBools, b.infeasibleTrueBools),
		provenFalseOkLinks:    meetLinkMaps(a.provenFalseOkLinks, b.provenFalseOkLinks, aProven, bProven, a.infeasibleFalseBools, b.infeasibleFalseBools),
		trueNilLinks:          meetLinkMaps(a.trueNilLinks, b.trueNilLinks, a.knownNil, b.knownNil, a.infeasibleTrueBools, b.infeasibleTrueBools),
		falseNilLinks:         meetLinkMaps(a.falseNilLinks, b.falseNilLinks, a.knownNil, b.knownNil, a.infeasibleFalseBools, b.infeasibleFalseBools),
		trueNilCheckLinks:     unionLinkMaps(a.trueNilCheckLinks, b.trueNilCheckLinks),
		falseNilCheckLinks:    unionLinkMaps(a.falseNilCheckLinks, b.falseNilCheckLinks),
		demotedTrueNilLinks:   unionLinkMaps(a.demotedTrueNilLinks, b.demotedTrueNilLinks),
		demotedFalseNilLinks:  unionLinkMaps(a.demotedFalseNilLinks, b.demotedFalseNilLinks),
		infeasibleTrueBools:   intersectObjSets(a.infeasibleTrueBools, b.infeasibleTrueBools),
		infeasibleFalseBools:  intersectObjSets(a.infeasibleFalseBools, b.infeasibleFalseBools),
		errorsAsRestores:      meetErrorsAsRestores(a.errorsAsRestores, b.errorsAsRestores),
		holderState:           a.union(b.holderState),
	}
}

func addWriteTaint(m *closureWriteMap, target holderKey, wt writeTaint) {
	if target.isZero() || wt.isEmpty() {
		return
	}
	target = capHolderKey(target)
	if *m == nil {
		*m = make(closureWriteMap)
	}
	cur := (*m)[target]
	cur.union(wt)
	(*m)[target] = cur
}

func cloneWriteMap(m closureWriteMap) closureWriteMap {
	if len(m) == 0 {
		return nil
	}
	out := make(closureWriteMap, len(m))
	for k, v := range m {
		if !v.isEmpty() {
			out[k] = v.clone()
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func writeMapsEqual(a, b closureWriteMap) bool {
	if len(a) != len(b) {
		return false
	}
	for k, vA := range a {
		vB, ok := b[k]
		if !ok || !vA.equal(vB) {
			return false
		}
	}
	return true
}

func unionWriteMap(dst *closureWriteMap, src closureWriteMap) {
	for k, v := range src {
		addWriteTaint(dst, k, v)
	}
}

func addHolderWrites(m *map[holderKey]closureWriteMap, key holderKey, writes closureWriteMap) {
	if key.isZero() || len(writes) == 0 {
		return
	}
	if *m == nil {
		*m = make(map[holderKey]closureWriteMap)
	}
	cur := (*m)[key]
	unionWriteMap(&cur, writes)
	if len(cur) > 0 {
		(*m)[key] = cur
	}
}

func cloneHolderWrites(m map[holderKey]closureWriteMap) map[holderKey]closureWriteMap {
	if len(m) == 0 {
		return nil
	}
	out := make(map[holderKey]closureWriteMap, len(m))
	for k, v := range m {
		if cloned := cloneWriteMap(v); len(cloned) > 0 {
			out[k] = cloned
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func holderWritesEqual(a, b map[holderKey]closureWriteMap) bool {
	if len(a) != len(b) {
		return false
	}
	for k, vA := range a {
		vB, ok := b[k]
		if !ok || !writeMapsEqual(vA, vB) {
			return false
		}
	}
	return true
}

func unionHolderWrites(a, b map[holderKey]closureWriteMap) map[holderKey]closureWriteMap {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make(map[holderKey]closureWriteMap, max(len(a), len(b)))
	for k, v := range a {
		if cloned := cloneWriteMap(v); len(cloned) > 0 {
			out[k] = cloned
		}
	}
	for k, v := range b {
		if len(v) == 0 {
			continue
		}
		cur := out[k]
		unionWriteMap(&cur, v)
		if len(cur) > 0 {
			out[k] = cur
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func addHolderReturns(m *map[holderKey]holderTaint, key holderKey, ret holderTaint) {
	if key.isZero() || ret.isEmpty() {
		return
	}
	key = capHolderKey(key)
	ret = capHolderTaint(ret, maxReturnTaintDepth-1, maxWriteTaintDepth)
	if ret.isEmpty() {
		return
	}
	if *m == nil {
		*m = make(map[holderKey]holderTaint)
	}
	cur := (*m)[key]
	cur.union(ret)
	(*m)[key] = capHolderTaint(cur, maxReturnTaintDepth-1, maxWriteTaintDepth)
}

func cloneHolderReturns(m map[holderKey]holderTaint) map[holderKey]holderTaint {
	if len(m) == 0 {
		return nil
	}
	out := make(map[holderKey]holderTaint, len(m))
	for k, v := range m {
		if !v.isEmpty() {
			out[k] = v.clone()
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func holderReturnsEqual(a, b map[holderKey]holderTaint) bool {
	if len(a) != len(b) {
		return false
	}
	for k, vA := range a {
		vB, ok := b[k]
		if !ok || !vA.equal(vB) {
			return false
		}
	}
	return true
}

func unionHolderReturns(a, b map[holderKey]holderTaint) map[holderKey]holderTaint {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make(map[holderKey]holderTaint, max(len(a), len(b)))
	for k, v := range a {
		if !v.isEmpty() {
			out[k] = v.clone()
		}
	}
	for k, v := range b {
		if v.isEmpty() {
			continue
		}
		cur := out[k]
		cur.union(v)
		out[k] = cur
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func cloneLinkMap[K comparable](m map[K]bitSet) map[K]bitSet {
	if len(m) == 0 {
		return nil
	}
	out := make(map[K]bitSet, len(m))
	for k, v := range m {
		if !v.isEmpty() {
			out[k] = v.clone()
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func linkMapsEqual[K comparable](a, b map[K]bitSet) bool {
	if len(a) != len(b) {
		return false
	}
	for k, vA := range a {
		vB, ok := b[k]
		if !ok || !vA.equal(vB) {
			return false
		}
	}
	return true
}

func cloneObjSet(m map[types.Object]struct{}) map[types.Object]struct{} {
	if len(m) == 0 {
		return nil
	}
	out := make(map[types.Object]struct{}, len(m))
	for k := range m {
		out[k] = struct{}{}
	}
	return out
}

func objSetsEqual(a, b map[types.Object]struct{}) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if _, ok := b[k]; !ok {
			return false
		}
	}
	return true
}

func intersectObjSets(a, b map[types.Object]struct{}) map[types.Object]struct{} {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	if len(a) > len(b) {
		a, b = b, a
	}
	var out map[types.Object]struct{}
	for k := range a {
		if _, ok := b[k]; ok {
			if out == nil {
				out = make(map[types.Object]struct{})
			}
			out[k] = struct{}{}
		}
	}
	return out
}

func remapObjSet(src map[types.Object]struct{}, skipKeys map[types.Object]bool) map[types.Object]struct{} {
	if len(src) == 0 {
		return nil
	}
	var out map[types.Object]struct{}
	for k := range src {
		if skipKeys[k] {
			continue
		}
		if out == nil {
			out = make(map[types.Object]struct{})
		}
		out[k] = struct{}{}
	}
	return out
}

// meetLinkMaps joins two companion-link maps per [R-JOIN]:
//   - if k is infeasible on both sides (aTop[k] && bTop[k]), the joined
//     infeasible-bool set already carries TOP so no redundant link bits are stored;
//   - if k is infeasible on side a only (aTop[k]), side a acts as TOP so the
//     joined link set is b[k] ∪ (bSat \ aSat), keeping meet associative and
//     monotone when side b satisfies links unconditionally via bSat;
//   - symmetrically if k is infeasible on side b only (bTop[k]), the joined
//     link set is a[k] ∪ (aSat \ bSat);
//   - otherwise ((a[k] ∪ aSat) ∩ (b[k] ∪ bSat)) ∩ (a[k] ∪ b[k]) with zero subtraction.
func meetLinkMaps(
	a, b map[types.Object]bitSet,
	aSat, bSat bitSet,
	aTop, bTop map[types.Object]struct{},
) map[types.Object]bitSet {
	if len(a) == 0 && len(b) == 0 && len(aTop) == 0 && len(bTop) == 0 {
		return nil
	}
	var out map[types.Object]bitSet
	setOut := func(k types.Object, bs bitSet) {
		if bs.isEmpty() {
			return
		}
		if out == nil {
			out = make(map[types.Object]bitSet)
		}
		out[k] = bs
	}
	mergeKey := func(k types.Object, vA, vB bitSet) {
		_, aIsTop := aTop[k]
		_, bIsTop := bTop[k]
		switch {
		case aIsTop && bIsTop:
			return
		case aIsTop:
			eff := bSat.clone()
			eff.andNot(aSat)
			eff.union(vB)
			setOut(k, eff)
		case bIsTop:
			eff := aSat.clone()
			eff.andNot(bSat)
			eff.union(vA)
			setOut(k, eff)
		default:
			effA := vA.clone()
			effA.union(aSat)
			effB := vB.clone()
			effB.union(bSat)
			effA.intersect(effB)
			anyLink := vA.clone()
			anyLink.union(vB)
			effA.intersect(anyLink)
			setOut(k, effA)
		}
	}
	for k, vA := range a {
		mergeKey(k, vA, b[k])
	}
	for k, vB := range b {
		if _, seen := a[k]; !seen {
			mergeKey(k, bitSet{}, vB)
		}
	}
	for k := range aTop {
		if _, seenA := a[k]; !seenA {
			if _, seenB := b[k]; !seenB {
				mergeKey(k, bitSet{}, bitSet{})
			}
		}
	}
	for k := range bTop {
		if _, seenA := a[k]; !seenA {
			if _, seenB := b[k]; !seenB {
				if _, seenTopA := aTop[k]; !seenTopA {
					mergeKey(k, bitSet{}, bitSet{})
				}
			}
		}
	}
	return out
}

func unionLinkMaps[K comparable](a, b map[K]bitSet) map[K]bitSet {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make(map[K]bitSet, max(len(a), len(b)))
	for k, v := range a {
		if !v.isEmpty() {
			out[k] = v.clone()
		}
	}
	for k, v := range b {
		if v.isEmpty() {
			continue
		}
		if cur, ok := out[k]; ok {
			cur.union(v)
			out[k] = cur
		} else {
			out[k] = v.clone()
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func clearBitInLinkMap(m map[types.Object]bitSet, pid pathID) {
	for k, bs := range m {
		if !bs.has(pid) {
			continue
		}
		bs.clear(pid)
		if bs.isEmpty() {
			delete(m, k)
		} else {
			m[k] = bs
		}
	}
}

func restrictLinkMap(m *map[types.Object]bitSet, bound map[types.Object]bitSet) {
	if len(*m) == 0 {
		return
	}
	if len(bound) == 0 {
		*m = nil
		return
	}
	for k, bs := range *m {
		allowed, ok := bound[k]
		if !ok {
			delete(*m, k)
			continue
		}
		bs.intersect(allowed)
		if bs.isEmpty() {
			delete(*m, k)
		} else {
			(*m)[k] = bs
		}
	}
	if len(*m) == 0 {
		*m = nil
	}
}

func cloneErrorsAsRestores(m map[types.Object]errorsAsRestore) map[types.Object]errorsAsRestore {
	if len(m) == 0 {
		return nil
	}
	out := make(map[types.Object]errorsAsRestore, len(m))
	for k, r := range m {
		if !r.isEmpty() {
			out[k] = r.clone()
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func errorsAsRestoresEqual(a, b map[types.Object]errorsAsRestore) bool {
	if len(a) != len(b) {
		return false
	}
	for k, rA := range a {
		rB, ok := b[k]
		if !ok || !rA.equal(rB) {
			return false
		}
	}
	return true
}

func hardProjectErrorsAsRestores(m map[types.Object]errorsAsRestore) map[types.Object]errorsAsRestore {
	if len(m) == 0 {
		return nil
	}
	var out map[types.Object]errorsAsRestore
	for k, r := range m {
		hp := r.hardProjection()
		if hp.isEmpty() {
			continue
		}
		if out == nil {
			out = make(map[types.Object]errorsAsRestore)
		}
		out[k] = hp
	}
	return out
}

func clampErrorsAsRestores(dst *map[types.Object]errorsAsRestore, frozen map[types.Object]errorsAsRestore) {
	if len(*dst) == 0 && len(frozen) == 0 {
		return
	}
	var out map[types.Object]errorsAsRestore
	for k, fr := range frozen {
		merged := fr.clone()
		if sr, ok := (*dst)[k]; ok && sr.target == fr.target && sr.onTrue == fr.onTrue {
			merged.postReportNonNil = sr.postReportNonNil
			merged.priorNilCheck = sr.priorNilCheck
			if !merged.hardProvenNonNil && !merged.knownNil {
				merged.policyTrusted = sr.policyTrusted
				merged.defaultOnlyTrusted = sr.policyTrusted && sr.defaultOnlyTrusted
			}
			for pid, subSR := range sr.subPaths {
				fSub := merged.subPaths[pid]
				fSub.postReportNonNil = subSR.postReportNonNil
				fSub.priorNilCheck = subSR.priorNilCheck
				fSub.transferredPriorCheck = subSR.transferredPriorCheck
				fSub.savedPolicy = subSR.savedPolicy
				fSub.hasSavedPolicy = subSR.hasSavedPolicy
				if !fSub.hardProvenNonNil && !fSub.knownNil {
					fSub.policyTrusted = subSR.policyTrusted || subSR.hardProvenNonNil
					fSub.defaultOnlyTrusted = subSR.policyTrusted && subSR.defaultOnlyTrusted && !subSR.hardProvenNonNil
				}
				if !fSub.isEmpty() {
					if merged.subPaths == nil {
						merged.subPaths = make(map[pathID]errorsAsSubRestore)
					}
					merged.subPaths[pid] = fSub
				}
			}
		}
		if !merged.isEmpty() {
			if out == nil {
				out = make(map[types.Object]errorsAsRestore)
			}
			out[k] = merged
		}
	}
	for k, sr := range *dst {
		if _, inFrozen := frozen[k]; inFrozen {
			continue
		}
		c := sr.clone()
		if c.hardProvenNonNil {
			c.hardProvenNonNil = false
			c.policyTrusted = true
		}
		c.knownNil = false
		c.savedAliases = nil
		for pid, sub := range c.subPaths {
			if sub.hardProvenNonNil {
				sub.hardProvenNonNil = false
				sub.policyTrusted = true
			}
			sub.knownNil = false
			if sub.isEmpty() {
				delete(c.subPaths, pid)
			} else {
				c.subPaths[pid] = sub
			}
		}
		if len(c.subPaths) == 0 {
			c.subPaths = nil
		}
		if !c.isEmpty() {
			if out == nil {
				out = make(map[types.Object]errorsAsRestore)
			}
			out[k] = c
		}
	}
	*dst = out
}

func meetErrorsAsRestores(a, b map[types.Object]errorsAsRestore) map[types.Object]errorsAsRestore {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	var out map[types.Object]errorsAsRestore
	for k, rA := range a {
		rB, ok := b[k]
		if !ok || rA.target != rB.target || rA.onTrue != rB.onTrue {
			continue
		}
		hard := rA.hardProvenNonNil && rB.hardProvenNonNil
		aNN := rA.hardProvenNonNil || rA.policyTrusted
		bNN := rB.hardProvenNonNil || rB.policyTrusted
		pt := aNN && bNN && !hard
		dot := pt && (rA.defaultOnlyTrusted || rB.defaultOnlyTrusted)
		kn := rA.knownNil && rB.knownNil
		pr := rA.postReportNonNil && rB.postReportNonNil
		prior := rA.priorNilCheck || rB.priorNilCheck
		var subOut map[pathID]errorsAsSubRestore
		for pid, sA := range rA.subPaths {
			sB, okS := rB.subPaths[pid]
			if !okS {
				continue
			}
			sHard := sA.hardProvenNonNil && sB.hardProvenNonNil
			sANN := sA.hardProvenNonNil || sA.policyTrusted
			sBNN := sB.hardProvenNonNil || sB.policyTrusted
			sPT := sANN && sBNN && !sHard
			sDOT := sPT && (sA.defaultOnlyTrusted || sB.defaultOnlyTrusted)
			sm := errorsAsSubRestore{
				hardProvenNonNil:      sHard,
				policyTrusted:         sPT,
				defaultOnlyTrusted:    sDOT,
				knownNil:              sA.knownNil && sB.knownNil,
				postReportNonNil:      sA.postReportNonNil && sB.postReportNonNil,
				priorNilCheck:         sA.priorNilCheck || sB.priorNilCheck,
				transferredPriorCheck: sA.transferredPriorCheck || sB.transferredPriorCheck,
			}
			if sA.hasSavedPolicy || sB.hasSavedPolicy {
				sm.hasSavedPolicy = true
				sm.savedPolicy = meetPathPolicyStates(
					sA.savedPolicy, sB.savedPolicy,
					sANN, sBNN,
					sA.knownNil, sB.knownNil,
				)
			}
			if !sm.isEmpty() {
				if subOut == nil {
					subOut = make(map[pathID]errorsAsSubRestore)
				}
				subOut[pid] = sm
			}
		}
		m := errorsAsRestore{
			target:             rA.target,
			onTrue:             rA.onTrue,
			hardProvenNonNil:   hard,
			policyTrusted:      pt,
			defaultOnlyTrusted: dot,
			knownNil:           kn,
			postReportNonNil:   pr,
			priorNilCheck:      prior,
			subPaths:           subOut,
			savedAliases:       meetAliasMaps(rA.savedAliases, rB.savedAliases),
		}
		if m.isEmpty() {
			continue
		}
		if out == nil {
			out = make(map[types.Object]errorsAsRestore)
		}
		out[k] = m
	}
	return out
}

func clearTargetInErrorsAsRestores(m map[types.Object]errorsAsRestore, pid pathID) {
	if len(m) == 0 {
		return
	}
	clearTargetsInErrorsAsRestores(m, singleBit(pid))
}

func demoteErrorsAsRestoreTargets(m *map[types.Object]errorsAsRestore, targets bitSet, hardOnly bool) {
	for k, r := range *m {
		changed := false
		if targets.has(r.target) {
			changed = true
			if hardOnly {
				r.hardProvenNonNil = false
				r.knownNil = false
			} else {
				if r.hardProvenNonNil {
					r.hardProvenNonNil = false
					r.policyTrusted = true
				}
				r.knownNil = false
			}
		}
		for pid, sr := range r.subPaths {
			if !targets.has(pid) {
				continue
			}
			changed = true
			if hardOnly {
				sr.hardProvenNonNil = false
				sr.knownNil = false
			} else {
				if sr.hardProvenNonNil {
					sr.hardProvenNonNil = false
					sr.policyTrusted = true
				}
				sr.knownNil = false
			}
			if sr.isEmpty() {
				delete(r.subPaths, pid)
			} else {
				r.subPaths[pid] = sr
			}
		}
		if len(r.subPaths) == 0 {
			r.subPaths = nil
		}
		for pair, mask := range r.savedAliases {
			if targets.has(pair.a) || targets.has(pair.b) {
				changed = true
				r.savedAliases[pair] = (mask &^ linkU) | linkNT
			}
		}
		if !changed {
			continue
		}
		if r.isEmpty() {
			delete(*m, k)
		} else {
			(*m)[k] = r
		}
	}
	if len(*m) == 0 {
		*m = nil
	}
}

func clearKnownNilInErrorsAsRestores(m *map[types.Object]errorsAsRestore, pid pathID) {
	for k, r := range *m {
		changed := false
		if r.target == pid && r.knownNil {
			r.knownNil = false
			changed = true
		}
		if sr, ok := r.subPaths[pid]; ok && sr.knownNil {
			sr.knownNil = false
			changed = true
			if sr.isEmpty() {
				delete(r.subPaths, pid)
				if len(r.subPaths) == 0 {
					r.subPaths = nil
				}
			} else {
				r.subPaths[pid] = sr
			}
		}
		if !changed {
			continue
		}
		if r.isEmpty() {
			delete(*m, k)
		} else {
			(*m)[k] = r
		}
	}
	if len(*m) == 0 {
		*m = nil
	}
}

func clearPolicyTrustedInErrorsAsRestores(m *map[types.Object]errorsAsRestore, pid pathID) {
	for k, r := range *m {
		changed := false
		if r.target == pid && r.policyTrusted {
			r.policyTrusted = false
			r.defaultOnlyTrusted = false
			changed = true
		}
		if sr, ok := r.subPaths[pid]; ok && sr.policyTrusted {
			sr.policyTrusted = false
			sr.defaultOnlyTrusted = false
			changed = true
			if sr.isEmpty() {
				delete(r.subPaths, pid)
				if len(r.subPaths) == 0 {
					r.subPaths = nil
				}
			} else {
				r.subPaths[pid] = sr
			}
		}
		if !changed {
			continue
		}
		if r.isEmpty() {
			delete(*m, k)
		} else {
			(*m)[k] = r
		}
	}
	if len(*m) == 0 {
		*m = nil
	}
}

func remapErrorsAsRestores(src map[types.Object]errorsAsRestore, srcTable, dstTable *pathTable, skipKeys map[types.Object]bool, internMissing bool) map[types.Object]errorsAsRestore {
	if len(src) == 0 || srcTable == nil || dstTable == nil {
		return nil
	}
	var out map[types.Object]errorsAsRestore
	for k, r := range src {
		if skipKeys[k] || r.isEmpty() {
			continue
		}
		if len(skipKeys) > 0 && srcTable.pathOf(r.target).usesAnyObj(skipKeys) {
			continue
		}
		dstID, ok := dstTable.remapPath(srcTable, r.target, internMissing)
		if !ok {
			continue
		}
		remapped := r
		remapped.target = dstID
		remapped.subPaths = nil
		for spid, sr := range r.subPaths {
			if len(skipKeys) > 0 && srcTable.pathOf(spid).usesAnyObj(skipKeys) {
				continue
			}
			if dSpid, okS := dstTable.remapPath(srcTable, spid, internMissing); okS && !sr.isEmpty() {
				if remapped.subPaths == nil {
					remapped.subPaths = make(map[pathID]errorsAsSubRestore)
				}
				remapped.subPaths[dSpid] = sr
			}
		}
		remapped.savedAliases = remapAliasMap(r.savedAliases, srcTable, dstTable, skipKeys, internMissing)
		if remapped.isEmpty() {
			continue
		}
		if out == nil {
			out = make(map[types.Object]errorsAsRestore)
		}
		out[k] = remapped
	}
	return out
}

func isFlowTrackedMutObj(obj types.Object) bool {
	v, ok := obj.(*types.Var)
	return ok && !v.IsField() && isFlowTrackedMutType(v.Type())
}

func isFlowTrackedMutType(t types.Type) bool {
	return isPointerType(t) || isMapType(t) || implementsError(t) || isBoolType(t) || isContainerType(t)
}

func remapPathSet(src bitSet, srcTable, dstTable *pathTable, internMissing bool) bitSet {
	return remapPathSetSkip(src, srcTable, dstTable, nil, internMissing)
}

func remapPathSetSkip(src bitSet, srcTable, dstTable *pathTable, skipObjs map[types.Object]bool, internMissing bool) bitSet {
	var out bitSet
	if src.isEmpty() || srcTable == nil || dstTable == nil {
		return out
	}
	src.forEach(func(id pathID) {
		if len(skipObjs) > 0 && srcTable.pathOf(id).usesAnyObj(skipObjs) {
			return
		}
		if dstID, ok := dstTable.remapPath(srcTable, id, internMissing); ok {
			out.set(dstID)
		}
	})
	return out
}

func remapLinkMap(src map[types.Object]bitSet, srcTable, dstTable *pathTable, skipKeys map[types.Object]bool, internMissing bool) map[types.Object]bitSet {
	if len(src) == 0 {
		return nil
	}
	var out map[types.Object]bitSet
	for k, bs := range src {
		if skipKeys[k] {
			continue
		}
		remapped := remapPathSetSkip(bs, srcTable, dstTable, skipKeys, internMissing)
		if remapped.isEmpty() {
			continue
		}
		if out == nil {
			out = make(map[types.Object]bitSet)
		}
		out[k] = remapped
	}
	return out
}

func remapMutSet(src bitSet, srcTable, dstTable *pathTable) bitSet {
	var out bitSet
	if src.isEmpty() || srcTable == nil || dstTable == nil {
		return out
	}
	src.forEach(func(id pathID) {
		if obj := srcTable.objOf(id); obj != nil {
			out.set(dstTable.internVar(obj))
		} else if p := srcTable.pathOf(id); p.root != nil {
			out.set(dstTable.internExactPath(p))
		}
	})
	return out
}

func remapRefSet(src bitSet, srcTable, dstTable *holderKeyTable) bitSet {
	var out bitSet
	if src.isEmpty() || srcTable == nil || dstTable == nil {
		return out
	}
	src.forEach(func(id pathID) {
		if k, ok := srcTable.keyOf(id); ok {
			out.set(dstTable.internKey(k))
		}
	})
	return out
}

func remapStarSet(src bitSet, srcTable, dstTable *starWriteTable) bitSet {
	var out bitSet
	if src.isEmpty() || srcTable == nil || dstTable == nil {
		return out
	}
	src.forEach(func(id pathID) {
		if sk, ok := srcTable.keyOf(id); ok {
			out.set(dstTable.internKey(sk))
		}
	})
	return out
}

func remapWriteMap(
	src closureWriteMap,
	srcMut *pathTable, srcRef *holderKeyTable, srcStar *starWriteTable,
	dstMut *pathTable, dstRef *holderKeyTable, dstStar *starWriteTable,
) closureWriteMap {
	if len(src) == 0 {
		return nil
	}
	var out closureWriteMap
	for k, wt := range src {
		remapped := writeTaint{
			holderTaint: remapHolderTaint(wt.holderTaint, srcMut, srcRef, srcStar, dstMut, dstRef, dstStar),
			addrs:       remapMutSet(wt.addrs, srcMut, dstMut),
			addrRefs:    remapRefSet(wt.addrRefs, srcRef, dstRef),
		}
		addWriteTaint(&out, k, remapped)
	}
	return out
}

func remapHolderTaint(
	src holderTaint,
	srcMut *pathTable, srcRef *holderKeyTable, srcStar *starWriteTable,
	dstMut *pathTable, dstRef *holderKeyTable, dstStar *starWriteTable,
) holderTaint {
	out := holderTaint{
		mut:            remapMutSet(src.mut, srcMut, dstMut),
		errorsAsWrites: remapMutSet(src.errorsAsWrites, srcMut, dstMut),
		nonNilWrites:   remapMutSet(src.nonNilWrites, srcMut, dstMut),
		refs:           remapRefSet(src.refs, srcRef, dstRef),
		retRefs:        remapRefSet(src.retRefs, srcRef, dstRef),
		starWrites:     remapStarSet(src.starWrites, srcStar, dstStar),
		writes:         remapWriteMap(src.writes, srcMut, srcRef, srcStar, dstMut, dstRef, dstStar),
	}
	if src.returns != nil {
		r := remapHolderTaint(*src.returns, srcMut, srcRef, srcStar, dstMut, dstRef, dstStar)
		if !r.isEmpty() {
			out.returns = &r
		}
	}
	return out
}

func derefType(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); !isTP {
		if ptr, ok := t.Underlying().(*types.Pointer); ok {
			return types.Unalias(ptr.Elem())
		}
	}
	return t
}

// isGuaranteedNonNilExpr reports whether expr is a local allocation, address
// expression, or slice-to-non-empty-array-pointer conversion guaranteed to
// evaluate to a non-nil pointer. In Go, any successfully evaluated &x yields a
// non-nil pointer (dereferencing a nil base in &p.Field or &(*p) panics and is
// checked independently by evalDeref), and converting a slice to *[N]T with
// N > 0 either panics (if len(s) < N) or yields a non-nil pointer to the
// backing array.
func isGuaranteedNonNilExpr(info *types.Info, expr ast.Expr) bool {
	expr = unwrapParen(expr)
	if isGuaranteedNonNilMapExpr(info, expr) {
		return true
	}
	switch e := expr.(type) {
	case *ast.CompositeLit:
		// Elided pointer composite literal inside slice/map literal (`[]*T{{}}`, `map[string]*T{"a": {}}`).
		return info != nil && isPointerType(info.TypeOf(e))
	case *ast.UnaryExpr:
		return e.Op == token.AND
	case *ast.CallExpr:
		if isBuiltinCall(info, e, "new") || isTestifyNewCall(info, e) || isBuiltinNonNilConstructor(info, e) || isStdlibNonNilCall(info, e) {
			return true
		}
		// Concrete pointer type conversion of a guaranteed non-nil expression
		// (e.g. NamedPtr(&S{})), or a slice-to-non-empty-array-pointer
		// conversion (e.g. (*[4]byte)(s)). Stop at unsafe.Pointer and interface
		// conversions to stay consistent with unwrapPtrIdentForCopy.
		if info != nil {
			if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
				if !isPointerType(tv.Type) {
					return false
				}
				if isSliceToArrayConversion(info, tv.Type, e.Args) {
					return true
				}
				return isGuaranteedNonNilExpr(info, e.Args[0])
			}
		}
		return false
	default:
		return false
	}
}

// isNilExpr reports whether expr is a bare nil literal or a pointer/map/
// unsafe.Pointer typed nil conversion such as (*S)(nil), (map[K]V)(nil), or
// unsafe.Pointer(nil). Interface conversions such as any(nil) or
// error((*MyErr)(nil)) return false.
func isNilExpr(info *types.Info, expr ast.Expr) bool {
	if info == nil {
		return false
	}
	for {
		expr = unwrapParen(expr)
		if isNil(info, expr) {
			return true
		}
		call, ok := expr.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return false
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() || (!isPointerOrUnsafePointer(tv.Type) && !isMapType(tv.Type)) {
			return false
		}
		expr = call.Args[0]
	}
}

// isNilInterfaceExpr reports whether expr evaluates to a nil interface value:
// bare nil or one or more interface type conversions wrapping bare nil (e.g.
// error(nil), any(nil)), excluding typed-nil pointers such as (*MyErr)(nil)
// or error((*MyErr)(nil)) which produce non-nil interface values in Go.
func isNilInterfaceExpr(info *types.Info, expr ast.Expr) bool {
	if info == nil {
		return false
	}
	for {
		expr = unwrapParen(expr)
		if isNil(info, expr) {
			return true
		}
		call, ok := expr.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return false
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() || tv.Type == nil {
			return false
		}
		tvType := types.Unalias(tv.Type)
		if _, isTP := tvType.(*types.TypeParam); isTP {
			return false
		}
		if _, isIface := tvType.Underlying().(*types.Interface); !isIface {
			return false
		}
		expr = call.Args[0]
	}
}

// isNilForCompare reports whether nilCand denotes a Go nil value equivalent to
// bare `nil` when compared against target: pointer/unsafe.Pointer typed nils
// such as (*S)(nil) are accepted for concrete pointer targets, while non-pointer
// interface targets (e.g. error) only accept bare nil or interface-typed nil
// such as error(nil) so typed-nil interface comparisons like err == (*MyErr)(nil)
// are never misclassified as err == nil.
func isNilForCompare(info *types.Info, target *ast.Ident, nilCand ast.Expr) bool {
	if isPtrOrMapIdent(info, target) {
		return isNilExpr(info, nilCand)
	}
	return isNilInterfaceExpr(info, nilCand)
}

func isNilForCompareType(info *types.Info, targetType types.Type, nilCand ast.Expr) bool {
	if isPtrOrMapType(targetType) {
		return isNilExpr(info, nilCand)
	}
	return isNilInterfaceExpr(info, nilCand)
}

// isPointerOrUnsafePointer reports whether t is a concrete pointer type or
// unsafe.Pointer (preserving nilness across conversions, unlike interface types).
func isPointerOrUnsafePointer(t types.Type) bool {
	if isPointerType(t) {
		return true
	}
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.UnsafePointer
}

// unwrapPtrIdent strips parentheses and single-argument pointer-preserving
// type conversions (e.g. (*S)(p), NamedSPtr(p), unsafe.Pointer(p), never
// interface conversions like error(e) or any(p)) and returns the underlying
// pointer variable identifier if expr resolves to one.
func unwrapPtrIdent(info *types.Info, expr ast.Expr) *ast.Ident {
	if info == nil {
		return nil
	}
	for {
		expr = unwrapParen(expr)
		call, ok := expr.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			break
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() || !isPointerOrUnsafePointer(tv.Type) {
			break
		}
		expr = call.Args[0]
	}
	id := baseIdentOf(expr)
	if id == nil || !isPointerIdent(info, id) {
		return nil
	}
	return id
}

// unwrapPtrIdentForCopy strips parentheses and single-argument concrete
// pointer type conversions (e.g. (*S)(p), NamedSPtr(p)) without crossing
// unsafe.Pointer or interface conversions, returning the underlying pointer
// variable identifier if expr resolves to one.
func unwrapPtrIdentForCopy(info *types.Info, expr ast.Expr) *ast.Ident {
	if info == nil {
		return nil
	}
	for {
		expr = unwrapParen(expr)
		call, ok := expr.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			break
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() || !isPointerType(tv.Type) {
			break
		}
		expr = call.Args[0]
	}
	id := baseIdentOf(expr)
	if id == nil || !isPointerIdent(info, id) {
		return nil
	}
	return id
}

func canRefineBoolExpr(expr ast.Expr) bool {
	switch unwrapParen(expr).(type) {
	case *ast.BinaryExpr, *ast.UnaryExpr, *ast.CallExpr, *ast.Ident:
		return true
	default:
		return false
	}
}

var (
	errorType      = types.Universe.Lookup("error").Type()
	errorInterface = errorType.Underlying().(*types.Interface)
)

func (f *funcFlow) curPkg() *types.Package {
	if f.pass == nil {
		return nil
	}
	return f.pass.Pkg
}

func (f *funcFlow) canHoldClosure(t types.Type) bool {
	if t == nil {
		return false
	}
	if cached, ok := f.closureTypeCache[t]; ok {
		return cached
	}
	res := typeCanHoldClosure(t)
	f.closureTypeCache[t] = res
	return res
}

// isTestingHarnessType reports whether t is a testing package harness receiver
// or helper type (*testing.T, *testing.B, *testing.F, *testing.M, *testing.PB,
// testing.TB, or testing.common) exempt from closure and address-holder taint.
func isTestingHarnessType(t types.Type) bool {
	if isTestingReceiverType(t) {
		return true
	}
	pkg, name := namedTypePkgAndName(t)
	return pkg == "testing" && (name == "M" || name == "PB")
}

// isOSFileType reports whether t is os.File or *os.File. On Windows, os.File
// embeds internal poll/dirInfo fields that hold closures/interfaces, unlike
// Unix, even though *os.File never stores user callbacks.
func isOSFileType(t types.Type) bool {
	pkg, name := namedTypePkgAndName(t)
	return pkg == "os" && name == "File"
}

// typeCanHoldClosure reports whether a value of type t can store or be a
// function closure (directly, via a non-error interface, a type parameter, or
// recursively through composite types including unexported struct fields from
// other packages such as *http.ServeMux). Basic types, plain error, structs
// without any reachable closure-capable field (such as *os.File), and testing
// harness types return false.
func typeCanHoldClosure(t types.Type) bool {
	return typeCanHoldClosureVisited(t, nil)
}

func typeCanHoldClosureVisited(t types.Type, visited map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if types.Identical(t, errorType) || isTestingHarnessType(t) || isOSFileType(t) {
		return false
	}
	switch u := t.(type) {
	case *types.Basic:
		return false
	case *types.Signature, *types.Interface, *types.TypeParam:
		return true
	case *types.Pointer:
		return typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Slice:
		return typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Array:
		return typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Chan:
		return typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Map:
		return typeCanHoldClosureVisited(u.Key(), visited) || typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Struct:
		for i := range u.NumFields() {
			if typeCanHoldClosureVisited(u.Field(i).Type(), visited) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for i := range u.Len() {
			if typeCanHoldClosureVisited(u.At(i).Type(), visited) {
				return true
			}
		}
		return false
	case *types.Named:
		if visited[u] {
			return false
		}
		if visited == nil {
			visited = make(map[*types.Named]bool)
		}
		visited[u] = true
		return typeCanHoldClosureVisited(u.Underlying(), visited)
	default:
		return false
	}
}

// isDirectUnsafePointer reports whether t's own underlying type is unsafe.Pointer.
func isDirectUnsafePointer(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.UnsafePointer
}

func (f *funcFlow) canHoldAddr(t types.Type) bool {
	if t == nil {
		return false
	}
	if cached, ok := f.addrTypeCache[t]; ok {
		return cached
	}
	res := typeCanHoldAddr(t, f.curPkg())
	f.addrTypeCache[t] = res
	return res
}

func (f *funcFlow) hasMutableAddrContainer(t types.Type) bool {
	if t == nil {
		return false
	}
	if cached, ok := f.mutableAddrTypeCache[t]; ok {
		return cached
	}
	res := typeHasMutableAddrContainer(t, f.curPkg())
	f.mutableAddrTypeCache[t] = res
	return res
}

// typeHasMutableAddrContainer reports whether passing a value of type t to a
// call allows the callee to mutate a tracked address-holder slot inside t
// (e.g. ***S, chan **S, []**S, map[K]**S, *Box holding **S, any, or a struct
// containing such a container), while excluding plain **S passed by value.
func typeHasMutableAddrContainer(t types.Type, curPkg *types.Package) bool {
	return typeHasMutableAddrContainerVisited(t, curPkg, nil)
}

func typeHasMutableAddrContainerVisited(t types.Type, curPkg *types.Package, visited map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if types.Identical(t, errorType) || isTestingHarnessType(t) {
		return false
	}
	switch u := t.(type) {
	case *types.Interface, *types.TypeParam:
		return true
	case *types.Pointer:
		return typeCanHoldAddr(u.Elem(), curPkg)
	case *types.Slice:
		return typeCanHoldAddr(u.Elem(), curPkg)
	case *types.Chan:
		return typeCanHoldAddr(u.Elem(), curPkg)
	case *types.Map:
		return typeCanHoldAddr(u.Key(), curPkg) || typeCanHoldAddr(u.Elem(), curPkg)
	case *types.Array:
		return typeHasMutableAddrContainerVisited(u.Elem(), curPkg, visited)
	case *types.Struct:
		for i := range u.NumFields() {
			field := u.Field(i)
			if !field.Exported() && curPkg != nil && field.Pkg() != curPkg {
				continue
			}
			if typeHasMutableAddrContainerVisited(field.Type(), curPkg, visited) {
				return true
			}
		}
		return false
	case *types.Named:
		if visited[u] {
			return false
		}
		if visited == nil {
			visited = make(map[*types.Named]bool)
		}
		visited[u] = true
		return typeHasMutableAddrContainerVisited(u.Underlying(), curPkg, visited)
	default:
		return false
	}
}

// typeCanHoldAddr reports whether a value of type t can store an address (&v)
// of a tracked local variable (directly as *tracked, via unsafe.Pointer,
// non-error interface, type parameter, closure return, or recursively through
// accessible composite types). Foreign unexported struct fields are skipped so
// opaque stdlib handles (e.g. *json.Decoder, *sql.Row, *os.File) return false.
func typeCanHoldAddr(t types.Type, curPkg *types.Package) bool {
	return typeCanHoldAddrVisited(t, curPkg, nil)
}

func typeCanHoldAddrVisited(t types.Type, curPkg *types.Package, visited map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if types.Identical(t, errorType) || isTestingHarnessType(t) {
		return false
	}
	switch u := t.(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Interface, *types.TypeParam:
		return true
	case *types.Signature:
		return typeCanHoldAddrVisited(u.Results(), curPkg, visited)
	case *types.Pointer:
		if isFlowTrackedMutType(u.Elem()) {
			return true
		}
		return typeCanHoldAddrVisited(u.Elem(), curPkg, visited)
	case *types.Slice:
		return typeCanHoldAddrVisited(u.Elem(), curPkg, visited)
	case *types.Array:
		return typeCanHoldAddrVisited(u.Elem(), curPkg, visited)
	case *types.Chan:
		return typeCanHoldAddrVisited(u.Elem(), curPkg, visited)
	case *types.Map:
		return typeCanHoldAddrVisited(u.Key(), curPkg, visited) || typeCanHoldAddrVisited(u.Elem(), curPkg, visited)
	case *types.Struct:
		for i := range u.NumFields() {
			field := u.Field(i)
			if !field.Exported() && curPkg != nil && field.Pkg() != curPkg {
				continue
			}
			if typeCanHoldAddrVisited(field.Type(), curPkg, visited) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for i := range u.Len() {
			if typeCanHoldAddrVisited(u.At(i).Type(), curPkg, visited) {
				return true
			}
		}
		return false
	case *types.Named:
		if visited[u] {
			return false
		}
		if visited == nil {
			visited = make(map[*types.Named]bool)
		}
		visited[u] = true
		return typeCanHoldAddrVisited(u.Underlying(), curPkg, visited)
	default:
		return false
	}
}

// typeMayContainPtrTo reports whether a value of type t can directly hold
// `*target` (or is itself a direct unsafe.Pointer) through accessible
// composite types, skipping foreign unexported struct fields and nested
// unsafe.Pointer fields (such as atomic.Pointer inside *os.File / *log.Logger).
func typeMayContainPtrTo(t, target types.Type, curPkg *types.Package) bool {
	if t == nil || target == nil {
		return false
	}
	if isDirectUnsafePointer(t) {
		return true
	}
	return typeMayContainPtrToVisited(t, target, curPkg, nil)
}

func typeMayContainPtrToVisited(t, target types.Type, curPkg *types.Package, visited map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if isTestingHarnessType(t) {
		return false
	}
	switch u := t.(type) {
	case *types.Basic:
		return false
	case *types.Pointer:
		if sameUnderlyingType(u.Elem(), target) {
			return true
		}
		return typeMayContainPtrToVisited(u.Elem(), target, curPkg, visited)
	case *types.Slice:
		return typeMayContainPtrToVisited(u.Elem(), target, curPkg, visited)
	case *types.Array:
		return typeMayContainPtrToVisited(u.Elem(), target, curPkg, visited)
	case *types.Chan:
		return typeMayContainPtrToVisited(u.Elem(), target, curPkg, visited)
	case *types.Map:
		return typeMayContainPtrToVisited(u.Key(), target, curPkg, visited) || typeMayContainPtrToVisited(u.Elem(), target, curPkg, visited)
	case *types.Struct:
		for i := range u.NumFields() {
			field := u.Field(i)
			if !field.Exported() && curPkg != nil && field.Pkg() != curPkg {
				continue
			}
			if typeMayContainPtrToVisited(field.Type(), target, curPkg, visited) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for i := range u.Len() {
			if typeMayContainPtrToVisited(u.At(i).Type(), target, curPkg, visited) {
				return true
			}
		}
		return false
	case *types.Named:
		if visited[u] {
			return false
		}
		if visited == nil {
			visited = make(map[*types.Named]bool)
		}
		visited[u] = true
		return typeMayContainPtrToVisited(u.Underlying(), target, curPkg, visited)
	default:
		return false
	}
}

func implementsError(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	return types.Implements(t, errorInterface)
}

func isBoolType(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

func sameUnderlyingType(a, b types.Type) bool {
	if a == nil || b == nil {
		return false
	}
	a = types.Unalias(a)
	b = types.Unalias(b)
	if _, isTP := a.(*types.TypeParam); isTP {
		return types.Identical(a, b)
	}
	if _, isTP := b.(*types.TypeParam); isTP {
		return types.Identical(a, b)
	}
	return types.Identical(a.Underlying(), b.Underlying())
}

func isPackageGlobalVar(obj types.Object) bool {
	v, ok := obj.(*types.Var)
	return ok && v.Pkg() != nil && v.Parent() == v.Pkg().Scope()
}

func isUnsafeAddrBuiltin(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	var ident *ast.Ident
	switch fn := unwrapParen(call.Fun).(type) {
	case *ast.SelectorExpr:
		ident = fn.Sel
	case *ast.Ident:
		ident = fn
	default:
		return false
	}
	b, ok := info.Uses[ident].(*types.Builtin)
	if !ok {
		return false
	}
	switch b.Name() {
	case "Add", "Slice", "SliceData":
		return true
	default:
		return false
	}
}

func (s *flowState) recordNonStableCheck(nsID pathID, pos token.Pos) {
	if s == nil || !s.reachable {
		return
	}
	s.nonStableChecked.set(nsID)
	pos = normalizePos(pos)
	if !pos.IsValid() {
		return
	}
	if s.nonStablePos == nil {
		s.nonStablePos = make(map[pathID]nonStablePos)
	}
	cur := s.nonStablePos[nsID]
	cur.checkPos = pos
	s.nonStablePos[nsID] = cur
}

func (s *flowState) recordNonStableWrite(nsID pathID, pos token.Pos) {
	if s == nil || !s.reachable {
		return
	}
	s.nonStableCovered.set(nsID)
	s.nonStableChecked.clear(nsID)
	pos = normalizePos(pos)
	if !pos.IsValid() {
		if s.nonStablePos != nil {
			delete(s.nonStablePos, nsID)
			if len(s.nonStablePos) == 0 {
				s.nonStablePos = nil
			}
		}
		return
	}
	if s.nonStablePos == nil {
		s.nonStablePos = make(map[pathID]nonStablePos)
	}
	s.nonStablePos[nsID] = nonStablePos{writePos: pos}
}

func (s *flowState) clearNonStableCovered(nsID pathID) {
	if s == nil {
		return
	}
	s.nonStableCovered.clear(nsID)
	if s.nonStablePos == nil {
		return
	}
	cur, ok := s.nonStablePos[nsID]
	if !ok {
		return
	}
	cur.writePos = token.NoPos
	if !cur.checkPos.IsValid() {
		delete(s.nonStablePos, nsID)
		if len(s.nonStablePos) == 0 {
			s.nonStablePos = nil
		}
		return
	}
	s.nonStablePos[nsID] = cur
}

func (s *flowState) clearNonStableCoveredSet(nsIDs bitSet) {
	if s == nil || nsIDs.isEmpty() {
		return
	}
	s.nonStableCovered.andNot(nsIDs)
	if len(s.nonStablePos) == 0 {
		return
	}
	nsIDs.forEach(func(nsID pathID) {
		cur, ok := s.nonStablePos[nsID]
		if !ok {
			return
		}
		cur.writePos = token.NoPos
		if !cur.checkPos.IsValid() {
			delete(s.nonStablePos, nsID)
		} else {
			s.nonStablePos[nsID] = cur
		}
	})
	if len(s.nonStablePos) == 0 {
		s.nonStablePos = nil
	}
}

func (s flowState) nonStableCheckPos(nsID pathID) token.Pos {
	if s.nonStablePos == nil {
		return token.NoPos
	}
	return s.nonStablePos[nsID].checkPos
}

func (s flowState) nonStableWritePos(nsID pathID) token.Pos {
	if s.nonStablePos == nil {
		return token.NoPos
	}
	return s.nonStablePos[nsID].writePos
}

func cloneNonStablePosMap(m map[pathID]nonStablePos) map[pathID]nonStablePos {
	if len(m) == 0 {
		return nil
	}
	out := make(map[pathID]nonStablePos, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

func nonStablePosMapsEqual(a, b map[pathID]nonStablePos) bool {
	if len(a) != len(b) {
		return false
	}
	for k, va := range a {
		if vb, ok := b[k]; !ok || va != vb {
			return false
		}
	}
	return true
}

func meetNonStablePosMaps(a, b map[pathID]nonStablePos, nsChk, nsCov bitSet) map[pathID]nonStablePos {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	var out map[pathID]nonStablePos
	merge := func(id pathID, pa, pb nonStablePos) {
		var res nonStablePos
		if nsChk.has(id) {
			res.checkPos = minValidPos(pa.checkPos, pb.checkPos)
		}
		if nsCov.has(id) {
			res.writePos = minValidPos(pa.writePos, pb.writePos)
		}
		if !res.checkPos.IsValid() && !res.writePos.IsValid() {
			return
		}
		if out == nil {
			out = make(map[pathID]nonStablePos)
		}
		out[id] = res
	}
	for id, pa := range a {
		merge(id, pa, b[id])
	}
	for id, pb := range b {
		if _, seen := a[id]; !seen {
			merge(id, nonStablePos{}, pb)
		}
	}
	return out
}
