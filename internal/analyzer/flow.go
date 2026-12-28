package analyzer

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/cfg"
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
}

func newFlowTypeCaches() *flowTypeCaches {
	return &flowTypeCaches{
		closure:     make(map[types.Type]bool),
		addr:        make(map[types.Type]bool),
		mutableAddr: make(map[types.Type]bool),
	}
}

// flowState is the forward must-non-nil abstract state at a CFG program point.
// Unreachable states (reachable == false) represent lattice bottom.
type flowState struct {
	reachable          bool
	nonNil             bitSet
	policyTrusted      bitSet
	knownNil           bitSet
	priorNilCheck      bitSet
	maskedPriorCheck   bitSet
	errLinks           map[types.Object]bitSet
	okLinks            map[types.Object]bitSet
	falseOkLinks       map[types.Object]bitSet
	provenOkLinks      map[types.Object]bitSet
	provenFalseOkLinks map[types.Object]bitSet
	trueNilLinks       map[types.Object]bitSet
	falseNilLinks      map[types.Object]bitSet
	holderMutates      map[holderKey]bitSet
	holderNonNilWrites map[holderKey]bitSet
	holderRefs         map[holderKey]bitSet
	holderRetRefs      map[holderKey]bitSet
	holderStarWrites   map[holderKey]bitSet
	holderWrites       map[holderKey]closureWriteMap
	holderReturns      map[holderKey]holderTaint
	addrHolders        map[holderKey]bitSet
	holderAliases      map[holderKey]bitSet
}

type writeTaint struct {
	mut          bitSet
	nonNilWrites bitSet
	refs         bitSet
	retRefs      bitSet
	starWrites   bitSet
	writes       closureWriteMap
	returns      *holderTaint
	addrs        bitSet
	addrRefs     bitSet
}

func (w writeTaint) isEmpty() bool {
	return w.mut.isEmpty() &&
		w.nonNilWrites.isEmpty() &&
		w.refs.isEmpty() &&
		w.retRefs.isEmpty() &&
		w.starWrites.isEmpty() &&
		len(w.writes) == 0 &&
		(w.returns == nil || w.returns.isEmpty()) &&
		w.addrs.isEmpty() &&
		w.addrRefs.isEmpty()
}

func (w writeTaint) hasClosureTaint() bool {
	return !w.mut.isEmpty() ||
		!w.nonNilWrites.isEmpty() ||
		!w.refs.isEmpty() ||
		!w.retRefs.isEmpty() ||
		!w.starWrites.isEmpty() ||
		len(w.writes) > 0 ||
		(w.returns != nil && !w.returns.isEmpty())
}

func (w writeTaint) clone() writeTaint {
	return writeTaint{
		mut:          w.mut.clone(),
		nonNilWrites: w.nonNilWrites.clone(),
		refs:         w.refs.clone(),
		retRefs:      w.retRefs.clone(),
		starWrites:   w.starWrites.clone(),
		writes:       cloneWriteMap(w.writes),
		returns:      cloneHolderTaintPtr(w.returns),
		addrs:        w.addrs.clone(),
		addrRefs:     w.addrRefs.clone(),
	}
}

func (w writeTaint) equal(other writeTaint) bool {
	return w.mut.equal(other.mut) &&
		w.nonNilWrites.equal(other.nonNilWrites) &&
		w.refs.equal(other.refs) &&
		w.retRefs.equal(other.retRefs) &&
		w.starWrites.equal(other.starWrites) &&
		writeMapsEqual(w.writes, other.writes) &&
		holderTaintPtrsEqual(w.returns, other.returns) &&
		w.addrs.equal(other.addrs) &&
		w.addrRefs.equal(other.addrRefs)
}

func (w *writeTaint) union(other writeTaint) {
	w.mut.union(other.mut)
	w.nonNilWrites.union(other.nonNilWrites)
	w.refs.union(other.refs)
	w.retRefs.union(other.retRefs)
	w.starWrites.union(other.starWrites)
	unionWriteMap(&w.writes, other.writes)
	unionHolderTaintPtr(&w.returns, other.returns)
	w.addrs.union(other.addrs)
	w.addrRefs.union(other.addrRefs)
}

type closureWriteMap map[holderKey]writeTaint

type holderTaint struct {
	mut          bitSet
	nonNilWrites bitSet
	refs         bitSet
	retRefs      bitSet
	starWrites   bitSet
	writes       closureWriteMap
	returns      *holderTaint
}

func (t holderTaint) isEmpty() bool {
	return t.mut.isEmpty() &&
		t.nonNilWrites.isEmpty() &&
		t.refs.isEmpty() &&
		t.retRefs.isEmpty() &&
		t.starWrites.isEmpty() &&
		len(t.writes) == 0 &&
		(t.returns == nil || t.returns.isEmpty())
}

func (t holderTaint) clone() holderTaint {
	return holderTaint{
		mut:          t.mut.clone(),
		nonNilWrites: t.nonNilWrites.clone(),
		refs:         t.refs.clone(),
		retRefs:      t.retRefs.clone(),
		starWrites:   t.starWrites.clone(),
		writes:       cloneWriteMap(t.writes),
		returns:      cloneHolderTaintPtr(t.returns),
	}
}

func (t holderTaint) equal(other holderTaint) bool {
	return t.mut.equal(other.mut) &&
		t.nonNilWrites.equal(other.nonNilWrites) &&
		t.refs.equal(other.refs) &&
		t.retRefs.equal(other.retRefs) &&
		t.starWrites.equal(other.starWrites) &&
		writeMapsEqual(t.writes, other.writes) &&
		holderTaintPtrsEqual(t.returns, other.returns)
}

func (t *holderTaint) union(other holderTaint) {
	t.mut.union(other.mut)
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
		out.nonNilWrites.union(cur.nonNilWrites)
		out.refs.union(cur.refs)
		out.retRefs.union(cur.retRefs)
		out.starWrites.union(cur.starWrites)
		unionWriteMap(&out.writes, cur.writes)
		cur = cur.returns
	}
	return capHolderTaint(out, maxReturnTaintDepth, maxWriteTaintDepth)
}

func collapseWritesInto(mut, nonNilWrites, refs, retRefs, starWrites *bitSet, writes closureWriteMap) {
	for _, wt := range writes {
		mut.union(wt.mut)
		nonNilWrites.union(wt.nonNilWrites)
		refs.union(wt.refs)
		retRefs.union(wt.retRefs)
		starWrites.union(wt.starWrites)
		if len(wt.writes) > 0 {
			collapseWritesInto(mut, nonNilWrites, refs, retRefs, starWrites, wt.writes)
		}
		for cur := wt.returns; cur != nil && !cur.isEmpty(); cur = cur.returns {
			mut.union(cur.mut)
			nonNilWrites.union(cur.nonNilWrites)
			refs.union(cur.refs)
			retRefs.union(cur.retRefs)
			starWrites.union(cur.starWrites)
			if len(cur.writes) > 0 {
				collapseWritesInto(mut, nonNilWrites, refs, retRefs, starWrites, cur.writes)
			}
		}
	}
}

func capHolderTaint(t holderTaint, maxRetDepth, maxWriteDepth int) holderTaint {
	out := holderTaint{
		mut:          t.mut.clone(),
		nonNilWrites: t.nonNilWrites.clone(),
		refs:         t.refs.clone(),
		retRefs:      t.retRefs.clone(),
		starWrites:   t.starWrites.clone(),
	}
	if len(t.writes) > 0 {
		if maxWriteDepth <= 0 {
			collapseWritesInto(&out.mut, &out.nonNilWrites, &out.refs, &out.retRefs, &out.starWrites, t.writes)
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
			out.nonNilWrites.union(flat.nonNilWrites)
			out.refs.union(flat.refs)
			out.retRefs.union(flat.retRefs)
			out.starWrites.union(flat.starWrites)
			if maxWriteDepth <= 0 {
				collapseWritesInto(&out.mut, &out.nonNilWrites, &out.refs, &out.retRefs, &out.starWrites, flat.writes)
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
	capped := capHolderTaint(holderTaint{
		mut:          w.mut,
		nonNilWrites: w.nonNilWrites,
		refs:         w.refs,
		retRefs:      w.retRefs,
		starWrites:   w.starWrites,
		writes:       w.writes,
		returns:      w.returns,
	}, maxRetDepth, maxWriteDepth)
	return writeTaint{
		mut:          capped.mut,
		nonNilWrites: capped.nonNilWrites,
		refs:         capped.refs,
		retRefs:      capped.retRefs,
		starWrites:   capped.starWrites,
		writes:       capped.writes,
		returns:      capped.returns,
		addrs:        w.addrs.clone(),
		addrRefs:     w.addrRefs.clone(),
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
		reachable:          true,
		nonNil:             s.nonNil.clone(),
		policyTrusted:      s.policyTrusted.clone(),
		knownNil:           s.knownNil.clone(),
		priorNilCheck:      s.priorNilCheck.clone(),
		maskedPriorCheck:   s.maskedPriorCheck.clone(),
		errLinks:           cloneLinkMap(s.errLinks),
		okLinks:            cloneLinkMap(s.okLinks),
		falseOkLinks:       cloneLinkMap(s.falseOkLinks),
		provenOkLinks:      cloneLinkMap(s.provenOkLinks),
		provenFalseOkLinks: cloneLinkMap(s.provenFalseOkLinks),
		trueNilLinks:       cloneLinkMap(s.trueNilLinks),
		falseNilLinks:      cloneLinkMap(s.falseNilLinks),
		holderMutates:      cloneLinkMap(s.holderMutates),
		holderNonNilWrites: cloneLinkMap(s.holderNonNilWrites),
		holderRefs:         cloneLinkMap(s.holderRefs),
		holderRetRefs:      cloneLinkMap(s.holderRetRefs),
		holderStarWrites:   cloneLinkMap(s.holderStarWrites),
		holderWrites:       cloneHolderWrites(s.holderWrites),
		holderReturns:      cloneHolderReturns(s.holderReturns),
		addrHolders:        cloneLinkMap(s.addrHolders),
		holderAliases:      cloneLinkMap(s.holderAliases),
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
		s.knownNil.equal(other.knownNil) &&
		s.priorNilCheck.equal(other.priorNilCheck) &&
		s.maskedPriorCheck.equal(other.maskedPriorCheck) &&
		linkMapsEqual(s.errLinks, other.errLinks) &&
		linkMapsEqual(s.okLinks, other.okLinks) &&
		linkMapsEqual(s.falseOkLinks, other.falseOkLinks) &&
		linkMapsEqual(s.provenOkLinks, other.provenOkLinks) &&
		linkMapsEqual(s.provenFalseOkLinks, other.provenFalseOkLinks) &&
		linkMapsEqual(s.trueNilLinks, other.trueNilLinks) &&
		linkMapsEqual(s.falseNilLinks, other.falseNilLinks) &&
		linkMapsEqual(s.holderMutates, other.holderMutates) &&
		linkMapsEqual(s.holderNonNilWrites, other.holderNonNilWrites) &&
		linkMapsEqual(s.holderRefs, other.holderRefs) &&
		linkMapsEqual(s.holderRetRefs, other.holderRetRefs) &&
		linkMapsEqual(s.holderStarWrites, other.holderStarWrites) &&
		holderWritesEqual(s.holderWrites, other.holderWrites) &&
		holderReturnsEqual(s.holderReturns, other.holderReturns) &&
		linkMapsEqual(s.addrHolders, other.addrHolders) &&
		linkMapsEqual(s.holderAliases, other.holderAliases)
}

func (s flowState) provenNonNil() bitSet {
	p := s.nonNil.clone()
	p.andNot(s.policyTrusted)
	return p
}

func (s *flowState) setProvenNonNil(pid pathID) {
	s.nonNil.set(pid)
	s.policyTrusted.clear(pid)
	s.knownNil.clear(pid)
}

func (s *flowState) setProvenBitSet(bs bitSet) {
	s.nonNil.union(bs)
	s.policyTrusted.andNot(bs)
	s.knownNil.andNot(bs)
}

func (s *flowState) setPolicyTrustedNonNil(pid pathID) {
	s.knownNil.clear(pid)
	if !s.nonNil.has(pid) {
		s.nonNil.set(pid)
		s.policyTrusted.set(pid)
	}
}

func (s *flowState) setPolicyTrustedBitSet(bs bitSet) {
	s.knownNil.andNot(bs)
	added := bs.clone()
	added.andNot(s.nonNil)
	s.nonNil.union(added)
	s.policyTrusted.union(added)
}

func (s *flowState) revokePolicyTrusted(pid pathID) {
	if !s.policyTrusted.has(pid) {
		return
	}
	s.nonNil.clear(pid)
	s.policyTrusted.clear(pid)
	clearBitInLinkMap(s.errLinks, pid)
	clearBitInLinkMap(s.okLinks, pid)
	clearBitInLinkMap(s.falseOkLinks, pid)
	clearBitInLinkMap(s.provenOkLinks, pid)
	clearBitInLinkMap(s.provenFalseOkLinks, pid)
}

// revokeAndMarkKnownNil demotes a policy-trusted non-nil bit and marks pid as
// knownNil on a nil-comparison edge while preserving err/ok links consistently
// whether pid was already PolicyTrusted or still pending its link. This keeps
// transfer and CFG merges monotone while knownNil blocks err/ok promotion on
// the nil branch and fall-through merges drop nonNil unless a later err/ok
// guard re-establishes it.
func (s *flowState) revokeAndMarkKnownNil(pid pathID) {
	if s.policyTrusted.has(pid) {
		s.nonNil.clear(pid)
		s.policyTrusted.clear(pid)
	}
	s.knownNil.set(pid)
}

func (s *flowState) applyNilLinks(links map[types.Object]bitSet, obj types.Object) {
	if bs, ok := links[obj]; ok {
		bs.forEach(func(pid pathID) {
			s.priorNilCheck.set(pid)
			s.revokeAndMarkKnownNil(pid)
		})
	}
}

// clearKnownNilOnPossibleNonNilWrite clears stale nil-alias links and any
// knownNil bit (plus prior contradicted links) on pid when a may-write can
// assign a guaranteed non-nil pointer without guaranteeing non-nil.
func (s *flowState) clearKnownNilOnPossibleNonNilWrite(pid pathID) {
	clearBitInLinkMap(s.trueNilLinks, pid)
	clearBitInLinkMap(s.falseNilLinks, pid)
	if !s.knownNil.has(pid) {
		return
	}
	s.knownNil.clear(pid)
	clearBitInLinkMap(s.errLinks, pid)
	clearBitInLinkMap(s.okLinks, pid)
	clearBitInLinkMap(s.falseOkLinks, pid)
	clearBitInLinkMap(s.provenOkLinks, pid)
	clearBitInLinkMap(s.provenFalseOkLinks, pid)
}

func (s *flowState) promoteErrLink(obj types.Object) {
	if s.errLinks == nil {
		return
	}
	if bs, ok := s.errLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		s.setPolicyTrustedBitSet(targets)
	}
}

func (s *flowState) promoteOkLink(obj types.Object) {
	if bs, ok := s.okLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		s.setPolicyTrustedBitSet(targets)
	}
	if bs, ok := s.provenOkLinks[obj]; ok {
		s.setProvenBitSet(bs)
	}
}

func (s *flowState) promoteFalseOkLink(obj types.Object) {
	if bs, ok := s.falseOkLinks[obj]; ok {
		targets := bs.clone()
		targets.andNot(s.knownNil)
		s.setPolicyTrustedBitSet(targets)
	}
	if bs, ok := s.provenFalseOkLinks[obj]; ok {
		s.setProvenBitSet(bs)
	}
}

func (s *flowState) addErrLink(errObj types.Object, pid pathID) {
	if s.errLinks == nil {
		s.errLinks = make(map[types.Object]bitSet)
	}
	bs := s.errLinks[errObj]
	bs.set(pid)
	s.errLinks[errObj] = bs
}

func (s *flowState) addOkLink(okObj types.Object, pid pathID) {
	if s.okLinks == nil {
		s.okLinks = make(map[types.Object]bitSet)
	}
	bs := s.okLinks[okObj]
	bs.set(pid)
	s.okLinks[okObj] = bs
}

func (s *flowState) setOkLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.okLinks, okObj, bs)
}

func (s *flowState) setFalseOkLinkSet(okObj types.Object, bs bitSet) {
	setBitSetInMap(&s.falseOkLinks, okObj, bs)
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

func (s *flowState) addHolderTaint(key holderKey, taint holderTaint) {
	if key.isZero() || taint.isEmpty() {
		return
	}
	key = capHolderKey(key)
	taint = capHolderTaint(taint, maxReturnTaintDepth, maxWriteTaintDepth)
	addBitSetToMap(&s.holderMutates, key, taint.mut)
	addBitSetToMap(&s.holderNonNilWrites, key, taint.nonNilWrites)
	addBitSetToMap(&s.holderRefs, key, taint.refs)
	addBitSetToMap(&s.holderRetRefs, key, taint.retRefs)
	addBitSetToMap(&s.holderStarWrites, key, taint.starWrites)
	addHolderWrites(&s.holderWrites, key, taint.writes)
	if taint.returns != nil && !taint.returns.isEmpty() {
		addHolderReturns(&s.holderReturns, key, *taint.returns)
	}
}

func (s *flowState) deleteHolderSubtree(prefix holderKey) {
	if prefix.isZero() {
		return
	}
	deleteHolderBitSetSubtree(s.holderMutates, prefix)
	deleteHolderBitSetSubtree(s.holderNonNilWrites, prefix)
	deleteHolderBitSetSubtree(s.holderRefs, prefix)
	deleteHolderBitSetSubtree(s.holderRetRefs, prefix)
	deleteHolderBitSetSubtree(s.holderStarWrites, prefix)
	for k := range s.holderWrites {
		if prefix.isPrefixOf(k) {
			delete(s.holderWrites, k)
		}
	}
	for k := range s.holderReturns {
		if prefix.isPrefixOf(k) {
			delete(s.holderReturns, k)
		}
	}
}

func (s *flowState) addAddrHolders(key holderKey, held bitSet) {
	if key.isZero() {
		return
	}
	addBitSetToMap(&s.addrHolders, capHolderKey(key), held)
}

func (s *flowState) deleteAddrSubtree(prefix holderKey) {
	if prefix.isZero() {
		return
	}
	deleteHolderBitSetSubtree(s.addrHolders, prefix)
}

func (s *flowState) addHolderAliases(key holderKey, aliases bitSet) {
	if key.isZero() {
		return
	}
	addBitSetToMap(&s.holderAliases, capHolderKey(key), aliases)
}

func (s *flowState) deleteHolderAliasSubtree(prefix holderKey) {
	if prefix.isZero() {
		return
	}
	deleteHolderBitSetSubtree(s.holderAliases, prefix)
}

func (s flowState) collectOverlappingHolderAliases(query holderKey, out *bitSet) {
	if query.isZero() {
		return
	}
	for k, bs := range s.holderAliases {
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

func (s flowState) collectOverlappingHolderTaint(query holderKey, out *holderTaint) {
	if query.isZero() {
		return
	}
	for k, bs := range s.holderMutates {
		if k.overlaps(query) {
			out.mut.union(bs)
		}
	}
	for k, bs := range s.holderNonNilWrites {
		if k.overlaps(query) {
			out.nonNilWrites.union(bs)
		}
	}
	for k, rs := range s.holderRefs {
		if k.overlaps(query) {
			out.refs.union(rs)
		}
	}
	for k, rs := range s.holderRetRefs {
		if k.overlaps(query) {
			out.retRefs.union(rs)
		}
	}
	for k, sw := range s.holderStarWrites {
		if k.overlaps(query) {
			out.starWrites.union(sw)
		}
	}
	for k, ws := range s.holderWrites {
		if k.overlaps(query) {
			unionWriteMap(&out.writes, ws)
		}
	}
	for k, ret := range s.holderReturns {
		if k.overlaps(query) {
			r := ret
			unionHolderTaintPtr(&out.returns, &r)
		}
	}
}

func (s flowState) collectOverlappingAddrHolders(query holderKey, out *bitSet) {
	if query.isZero() {
		return
	}
	for k, bs := range s.addrHolders {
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
	kn := a.knownNil.clone()
	kn.intersect(b.knownNil)
	aProven := a.provenNonNil()
	bProven := b.provenNonNil()
	outProven := nn.clone()
	outProven.andNot(pt)
	prior := a.priorNilCheck.clone()
	prior.union(b.priorNilCheck)
	maskedPrior := a.maskedPriorCheck.clone()
	maskedPrior.union(b.maskedPriorCheck)
	return flowState{
		reachable:          true,
		nonNil:             nn,
		policyTrusted:      pt,
		knownNil:           kn,
		priorNilCheck:      prior,
		maskedPriorCheck:   maskedPrior,
		errLinks:           meetLinkMaps(a.errLinks, b.errLinks, a.nonNil, b.nonNil, nn),
		okLinks:            meetLinkMaps(a.okLinks, b.okLinks, a.nonNil, b.nonNil, nn),
		falseOkLinks:       meetLinkMaps(a.falseOkLinks, b.falseOkLinks, a.nonNil, b.nonNil, nn),
		provenOkLinks:      meetLinkMaps(a.provenOkLinks, b.provenOkLinks, aProven, bProven, outProven),
		provenFalseOkLinks: meetLinkMaps(a.provenFalseOkLinks, b.provenFalseOkLinks, aProven, bProven, outProven),
		trueNilLinks:       meetLinkMaps(a.trueNilLinks, b.trueNilLinks, a.knownNil, b.knownNil, kn),
		falseNilLinks:      meetLinkMaps(a.falseNilLinks, b.falseNilLinks, a.knownNil, b.knownNil, kn),
		holderMutates:      unionLinkMaps(a.holderMutates, b.holderMutates),
		holderNonNilWrites: unionLinkMaps(a.holderNonNilWrites, b.holderNonNilWrites),
		holderRefs:         unionLinkMaps(a.holderRefs, b.holderRefs),
		holderRetRefs:      unionLinkMaps(a.holderRetRefs, b.holderRetRefs),
		holderStarWrites:   unionLinkMaps(a.holderStarWrites, b.holderStarWrites),
		holderWrites:       unionHolderWrites(a.holderWrites, b.holderWrites),
		holderReturns:      unionHolderReturns(a.holderReturns, b.holderReturns),
		addrHolders:        unionLinkMaps(a.addrHolders, b.addrHolders),
		holderAliases:      unionLinkMaps(a.holderAliases, b.holderAliases),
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

func meetLinkMaps(a, b map[types.Object]bitSet, aNonNil, bNonNil, outNonNil bitSet) map[types.Object]bitSet {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	var out map[types.Object]bitSet
	mergeKey := func(k types.Object, vA, vB bitSet) {
		both := vA.clone()
		both.intersect(vB)
		effA := vA.clone()
		effA.union(aNonNil)
		effB := vB.clone()
		effB.union(bNonNil)
		effA.intersect(effB)
		effA.andNot(outNonNil)
		effA.union(both)
		if effA.isEmpty() {
			return
		}
		if out == nil {
			out = make(map[types.Object]bitSet)
		}
		out[k] = effA
	}
	for k, vA := range a {
		mergeKey(k, vA, b[k])
	}
	for k, vB := range b {
		if _, seen := a[k]; !seen {
			mergeKey(k, bitSet{}, vB)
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

type emittedKey struct {
	pos token.Pos
	id  pathID
}

type emittedLineKey struct {
	line lineKey
	id   pathID
}

// funcFlow holds per-function analysis context and pre-indexed AST metadata
// needed to interpret go/cfg blocks accurately.
type funcFlow struct {
	pass                  *analysis.Pass
	info                  *types.Info
	cfg                   Config
	noLint                *noLintIndex
	fileIndex             map[string]bool
	inCgoFile             bool
	paths                 *pathTable
	mutVars               *pathTable
	refKeys               *holderKeyTable
	starKeys              *starWriteTable
	hasTrackedUse         bool
	hasNilCheck           map[types.Object]bool
	errorsAsAddrExprs     map[*ast.UnaryExpr]bool
	addrTakenObjs         []types.Object
	addrTakenSet          map[types.Object]bool
	caseToSwitch          map[*ast.CaseClause]*ast.SwitchStmt
	caseToTypeSwitch      map[*ast.CaseClause]*ast.TypeSwitchStmt
	assignToTypeSwitch    map[ast.Stmt]*ast.TypeSwitchStmt
	taggedSwitches        []*ast.SwitchStmt
	switchTagMutatedExpr  map[ast.Expr]bool
	selectComms           map[ast.Stmt]bool
	rangeKeyVal           map[ast.Expr]bool
	guaranteedForStmts    map[*ast.ForStmt]bool
	guaranteedRangeStmts  map[*ast.RangeStmt]bool
	directFuncLits        []*ast.FuncLit
	localDefs             map[types.Object]bool
	usedVars              map[types.Object]bool
	closureMutates        map[*ast.FuncLit]bitSet
	closureNonNilWrites   map[*ast.FuncLit]bitSet
	closureRefs           map[*ast.FuncLit]bitSet
	closureRetRefs        map[*ast.FuncLit]bitSet
	closureStarWrites     map[*ast.FuncLit]bitSet
	closureWrites         map[*ast.FuncLit]closureWriteMap
	closureReturns        map[*ast.FuncLit]holderTaint
	closureReturnAddrs    map[*ast.FuncLit]bitSet
	closureReturnAddrRefs map[*ast.FuncLit]bitSet
	closureTypeCache      map[types.Type]bool
	addrTypeCache         map[types.Type]bool
	mutableAddrTypeCache  map[types.Type]bool
	typeCaches            *flowTypeCaches
	recoverVars           map[types.Object]bool
	hasHolderAddr         bool
	mayFlowTaint          flowState
	iifeDepth             int
	iifeCache             map[*ast.FuncLit]*iifeCacheEntry
	preds                 [][]*cfg.Block
	rpoPos                []int
	loopHeaders           []int32
	loopReassigned        []bitSet
	loopBodyBlocks        []bitSet
	trackPanicDerefs      bool
	sawUnguardedDeref     bool
	suppressPriorNilCheck bool
	recordedMut           map[types.Object]bool
	curBlock              *cfg.Block
	curNodeIdx            int
	emitted               map[emittedKey]bool
	emittedPluginLine     map[emittedLineKey]bool
	diags                 []pendingDiagnostic
}

type iifeCacheEntry struct {
	sub                   *funcFlow
	g                     *cfg.CFG
	rpo                   []*cfg.Block
	localDefs             map[types.Object]bool
	deferStmts            []*ast.DeferStmt
	mayRecoverDefers      map[*ast.DeferStmt]bool
	explicitRecoverDefers map[*ast.DeferStmt]bool
}

// enclosingKillSummary carries flow-insensitive kill summaries (address-taken
// variables, address-holder aliases, and closure-holder taints) from an
// enclosing function into nested FuncLits so captured sibling closures and
// address aliases invalidate guards established inside the literal. It never
// carries non-nil facts.
type enclosingKillSummary struct {
	mutVars            *pathTable
	refKeys            *holderKeyTable
	starKeys           *starWriteTable
	addrTakenObjs      []types.Object
	exactAddrLocals    map[types.Object]bool
	holderMutates      map[holderKey]bitSet
	holderNonNilWrites map[holderKey]bitSet
	holderRefs         map[holderKey]bitSet
	holderRetRefs      map[holderKey]bitSet
	holderStarWrites   map[holderKey]bitSet
	holderWrites       map[holderKey]closureWriteMap
	holderReturns      map[holderKey]holderTaint
	addrHolders        map[holderKey]bitSet
	holderAliases      map[holderKey]bitSet
	recoverVars        map[types.Object]bool
}

func (e *enclosingKillSummary) hasEffect() bool {
	if e == nil {
		return false
	}
	return len(e.addrTakenObjs) > 0 ||
		len(e.holderMutates) > 0 ||
		len(e.holderNonNilWrites) > 0 ||
		len(e.holderStarWrites) > 0 ||
		len(e.holderWrites) > 0 ||
		len(e.holderReturns) > 0 ||
		len(e.addrHolders) > 0 ||
		len(e.holderAliases) > 0 ||
		len(e.recoverVars) > 0
}

type funcFlowResult struct {
	diags      []pendingDiagnostic
	childLits  []*ast.FuncLit
	childKills *enclosingKillSummary
}

// checkFuncWithCache runs the flow-sensitive forward must-non-nil Kildall
// fixpoint analysis on a single function body, propagating enclosing kill
// summaries into nested FuncLits while skipping CFG construction when no
// tracked pointer dereferences exist.
func checkFuncWithCache(
	pass *analysis.Pass,
	body *ast.BlockStmt,
	cfgOpts Config,
	noLint *noLintIndex,
	fileIndex map[string]bool,
	inCgoFile bool,
	typeCaches *flowTypeCaches,
	enclosing *enclosingKillSummary,
) funcFlowResult {
	if body == nil || pass == nil || pass.TypesInfo == nil {
		return funcFlowResult{}
	}
	if typeCaches == nil {
		typeCaches = newFlowTypeCaches()
	}

	f := &funcFlow{
		pass:                  pass,
		info:                  pass.TypesInfo,
		cfg:                   cfgOpts,
		noLint:                noLint,
		fileIndex:             fileIndex,
		inCgoFile:             inCgoFile,
		paths:                 newPathTable(),
		mutVars:               newPathTable(),
		refKeys:               newHolderKeyTable(),
		starKeys:              newStarWriteTable(),
		hasNilCheck:           make(map[types.Object]bool),
		errorsAsAddrExprs:     make(map[*ast.UnaryExpr]bool),
		addrTakenSet:          make(map[types.Object]bool),
		caseToSwitch:          make(map[*ast.CaseClause]*ast.SwitchStmt),
		caseToTypeSwitch:      make(map[*ast.CaseClause]*ast.TypeSwitchStmt),
		assignToTypeSwitch:    make(map[ast.Stmt]*ast.TypeSwitchStmt),
		switchTagMutatedExpr:  make(map[ast.Expr]bool),
		selectComms:           make(map[ast.Stmt]bool),
		rangeKeyVal:           make(map[ast.Expr]bool),
		guaranteedForStmts:    make(map[*ast.ForStmt]bool),
		guaranteedRangeStmts:  make(map[*ast.RangeStmt]bool),
		localDefs:             make(map[types.Object]bool),
		usedVars:              make(map[types.Object]bool),
		closureMutates:        make(map[*ast.FuncLit]bitSet),
		closureNonNilWrites:   make(map[*ast.FuncLit]bitSet),
		closureRefs:           make(map[*ast.FuncLit]bitSet),
		closureRetRefs:        make(map[*ast.FuncLit]bitSet),
		closureStarWrites:     make(map[*ast.FuncLit]bitSet),
		closureWrites:         make(map[*ast.FuncLit]closureWriteMap),
		closureReturns:        make(map[*ast.FuncLit]holderTaint),
		closureReturnAddrs:    make(map[*ast.FuncLit]bitSet),
		closureReturnAddrRefs: make(map[*ast.FuncLit]bitSet),
		closureTypeCache:      typeCaches.closure,
		addrTypeCache:         typeCaches.addr,
		mutableAddrTypeCache:  typeCaches.mutableAddr,
		typeCaches:            typeCaches,
		emitted:               make(map[emittedKey]bool),
		emittedPluginLine:     make(map[emittedLineKey]bool),
	}

	if enclosing != nil {
		for _, obj := range enclosing.addrTakenObjs {
			f.recordAddrTakenObj(obj)
		}
		for obj := range enclosing.recoverVars {
			f.markRecoverVar(obj)
		}
	}

	f.prescan(body)

	entryState := flowState{reachable: true}
	if enclosing != nil {
		f.seedEnclosingKills(enclosing, &entryState, true)
	}
	f.seedExternalAddrHolders(enclosing, &entryState)

	var childKills *enclosingKillSummary
	needSummary := len(f.directFuncLits) > 0 || (f.hasTrackedUse && (len(f.taggedSwitches) > 0 || len(f.hasNilCheck) > 0))
	if needSummary {
		f.mayFlowTaint, childKills = f.computeFlowInsensitiveHolders(body, enclosing)
		if len(f.directFuncLits) == 0 {
			childKills = nil
		}
	}
	for _, sw := range f.taggedSwitches {
		f.prescanSwitchTagMutations(sw)
	}
	if !f.hasTrackedUse {
		return funcFlowResult{
			childLits:  f.directFuncLits,
			childKills: childKills,
		}
	}

	g := cfg.New(body, func(call *ast.CallExpr) bool {
		return mayReturn(f.info, call)
	})
	if g == nil || len(g.Blocks) == 0 {
		return funcFlowResult{
			childLits:  f.directFuncLits,
			childKills: childKills,
		}
	}

	rpo := computeRPO(g)
	if len(f.hasNilCheck) > 0 {
		f.preds = f.buildPredecessors(g, rpo)
		f.buildLoopReassigned(g, rpo)
	}
	inStates := f.solveFixpoint(g, rpo, entryState)

	// Phase B: emit diagnostics at exact dereference sites on converged states.
	for _, blk := range rpo {
		in := inStates[blk.Index]
		if !in.reachable {
			continue
		}
		_ = f.transferBlock(blk, in, true)
	}
	return funcFlowResult{
		diags:      f.diags,
		childLits:  f.directFuncLits,
		childKills: childKills,
	}
}

// prescan walks body once (analyzing nested FuncLits only for outer variable
// mutations) to detect tracked pointer uses, intern pointer variables, record
// whether any nil check exists for each pointer (for NG001 vs NG004
// classification), and index control-flow parent context dropped by go/cfg.
func (f *funcFlow) prescan(body *ast.BlockStmt) {
	var funcLits []*ast.FuncLit
	skipNilCompare := make(map[*ast.BinaryExpr]bool)
	type recoverCopyEdge struct {
		dst, src types.Object
	}
	var recoverCopies []recoverCopyEdge
	recordRecoverAssign := func(lhs, rhs ast.Expr) {
		id := baseIdentOf(lhs)
		if id == nil || id.Name == "_" {
			return
		}
		lhsObj := f.info.ObjectOf(id)
		if lhsObj == nil || lhsObj.Type() == nil {
			return
		}
		if _, isSig := types.Unalias(lhsObj.Type()).Underlying().(*types.Signature); !isSig {
			return
		}
		switch e := unwrapCallTarget(rhs).(type) {
		case *ast.FuncLit:
			if funcLitCallsRecover(f.info, e) {
				f.markRecoverVar(lhsObj)
			}
		case *ast.Ident:
			if fn, ok := f.info.Uses[e].(*types.Func); ok {
				if callsRecover, known := f.samePkgFuncCallsRecover(fn); known && callsRecover {
					f.markRecoverVar(lhsObj)
				}
				return
			}
			if srcObj := f.info.ObjectOf(e); srcObj != nil && srcObj != lhsObj {
				recoverCopies = append(recoverCopies, recoverCopyEdge{dst: lhsObj, src: srcObj})
			}
		case *ast.SelectorExpr:
			var fn *types.Func
			if sel := f.info.Selections[e]; sel != nil {
				fn, _ = sel.Obj().(*types.Func)
			} else {
				fn, _ = f.info.Uses[e.Sel].(*types.Func)
			}
			if fn != nil {
				if callsRecover, known := f.samePkgFuncCallsRecover(fn); known && callsRecover {
					f.markRecoverVar(lhsObj)
				}
			}
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if implObj := f.info.Implicits[n]; implObj != nil {
			f.localDefs[implObj] = true
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				// Walk cmd/cgo-synthesized IIFEs as part of the enclosing function.
				return true
			}
			funcLits = append(funcLits, x)
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if addr, _ := errorsAsAddrAndTarget(f.info, x); addr != nil {
				f.errorsAsAddrExprs[addr] = true
			}
			if selExpr, ok := unwrapParen(x.Fun).(*ast.SelectorExpr); ok && isDirectPtrMethodVal(f.info, selExpr) {
				f.prescanDerefBase(selExpr.X)
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
					if v, ok := f.info.ObjectOf(id).(*types.Var); ok && isFlowTrackedMutObj(v) {
						f.recordAddrTakenObj(v)
					}
				}
				if t := f.info.TypeOf(x.X); t != nil && (f.canHoldClosure(t) || f.canHoldAddr(t)) {
					f.hasHolderAddr = true
				}
			}
		case *ast.CompositeLit:
			if !f.hasHolderAddr && len(x.Elts) > 0 {
				if t := f.info.TypeOf(x); t != nil && (f.canHoldClosure(t) || f.canHoldAddr(t)) {
					f.hasHolderAddr = true
				}
			}
		case *ast.StarExpr:
			f.prescanDerefBase(x.X)
		case *ast.SelectorExpr:
			if !isDirectPtrMethodVal(f.info, x) {
				f.prescanDerefBase(x.X)
			}
		case *ast.Ident:
			if defObj := f.info.Defs[x]; defObj != nil {
				f.localDefs[defObj] = true
			}
			if v, ok := f.info.Uses[x].(*types.Var); ok {
				f.usedVars[v] = true
			}
			if isPointerIdent(f.info, x) && !f.isCgoSynthetic(x) {
				if obj := f.info.ObjectOf(x); obj != nil {
					f.paths.internVar(obj)
				}
			}
		case *ast.BinaryExpr:
			if !skipNilCompare[x] {
				f.prescanNilCompare(x)
			}
		case *ast.ExprStmt:
			if bareTestifyAssertCall(f.info, x) != nil {
				ast.Inspect(x.X, func(inner ast.Node) bool {
					if inner == nil {
						return false
					}
					if _, isLit := inner.(*ast.FuncLit); isLit {
						return false
					}
					if bin, ok := inner.(*ast.BinaryExpr); ok {
						skipNilCompare[bin] = true
					}
					return true
				})
			}
			f.prescanExprStmt(x)
		case *ast.IfStmt:
			f.prescanCondChecks(x.Cond)
		case *ast.ForStmt:
			f.prescanCondChecks(x.Cond)
			if forLoopEntersFirstIter(f.info, x) {
				f.guaranteedForStmts[x] = true
			}
		case *ast.SwitchStmt:
			f.prescanSwitchStmt(x)
		case *ast.TypeSwitchStmt:
			f.prescanTypeSwitchStmt(x)
		case *ast.SelectStmt:
			f.prescanSelectStmt(x)
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN || x.Tok == token.DEFINE {
				if len(x.Lhs) == len(x.Rhs) {
					if !f.hasHolderAddr {
						f.prescanRefHolderCopy(x.Lhs, x.Rhs)
					}
					for i := range x.Lhs {
						recordRecoverAssign(x.Lhs[i], x.Rhs[i])
					}
				} else if !f.hasHolderAddr && len(x.Lhs) == 2 && len(x.Rhs) == 1 {
					if _, isTA := unwrapParen(x.Rhs[0]).(*ast.TypeAssertExpr); isTA {
						f.prescanRefHolderCopy(x.Lhs[:1], x.Rhs)
					}
				}
			}
		case *ast.ValueSpec:
			if len(x.Names) == len(x.Values) {
				if !f.hasHolderAddr {
					lhs := make([]ast.Expr, len(x.Names))
					for i, name := range x.Names {
						lhs[i] = name
					}
					f.prescanRefHolderCopy(lhs, x.Values)
				}
				for i := range x.Names {
					recordRecoverAssign(x.Names[i], x.Values[i])
				}
			} else if !f.hasHolderAddr && len(x.Names) == 2 && len(x.Values) == 1 {
				if _, isTA := unwrapParen(x.Values[0]).(*ast.TypeAssertExpr); isTA {
					f.prescanRefHolderCopy([]ast.Expr{x.Names[0]}, x.Values)
				}
			}
		case *ast.RangeStmt:
			f.prescanRangeStmt(x)
		}
		return true
	})

	if len(recoverCopies) > 0 && len(f.recoverVars) > 0 {
		for {
			changed := false
			for _, edge := range recoverCopies {
				if f.recoverVars[edge.src] && !f.recoverVars[edge.dst] {
					f.recoverVars[edge.dst] = true
					changed = true
				}
			}
			if !changed {
				break
			}
		}
	}

	f.directFuncLits = funcLits

	// Collect each FuncLit tree (post-order), closure-local definitions, and any
	// outer address-taken variables before summarizing FuncLit bodies so indirect
	// *pp = ... writes inside closures see the complete addrTakenObjs set
	// regardless of AST order and each nested FuncLit is analyzed once (O(N)).
	trees := make([]funcLitTree, len(funcLits))
	for i, lit := range funcLits {
		trees[i] = f.collectFuncLitTree(lit)
	}
	for i := range trees {
		f.prescanFuncLitTree(&trees[i])
	}
}

type funcLitTree struct {
	root         *ast.FuncLit
	postOrder    []*ast.FuncLit
	rootLocalDef map[types.Object]bool
	rootParamDef map[types.Object]bool
	subLocalDef  map[*ast.FuncLit]map[types.Object]bool
}

type localStarWrite struct {
	obj              types.Object
	elemType         types.Type
	guaranteedNonNil bool
}

type litAliasEdge struct {
	target   holderKey
	isAddrOf bool
}

type litIndirectStar struct {
	star *ast.StarExpr
	rhs  ast.Expr
}

type litSummary struct {
	mut             bitSet
	nonNilWrites    bitSet
	refs            bitSet
	retRefs         bitSet
	starWrites      bitSet
	localRefs       map[types.Object]bool
	localRetRefs    map[types.Object]bool
	localReturnRefs map[types.Object]bool
	localStarWrites []localStarWrite
	returnAddrs     bitSet
	returnAddrRefs  bitSet
	writes          closureWriteMap
	returns         *holderTaint
	localWrites     map[holderKey]writeTaint
}

func (f *funcFlow) collectFuncLitTree(root *ast.FuncLit) funcLitTree {
	tree := funcLitTree{
		root:         root,
		rootLocalDef: make(map[types.Object]bool),
		rootParamDef: make(map[types.Object]bool),
		subLocalDef:  make(map[*ast.FuncLit]map[types.Object]bool),
	}
	var addrVars []*types.Var
	var walk func(lit *ast.FuncLit)
	walk = func(lit *ast.FuncLit) {
		subDefs := make(map[types.Object]bool)
		tree.subLocalDef[lit] = subDefs
		if lit.Type != nil && lit.Type.Params != nil {
			for _, field := range lit.Type.Params.List {
				for _, name := range field.Names {
					if defObj := f.info.Defs[name]; defObj != nil {
						tree.rootParamDef[defObj] = true
					}
				}
			}
		}
		ast.Inspect(lit, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if nested, ok := n.(*ast.FuncLit); ok && nested != lit {
				walk(nested)
				return false
			}
			if implObj := f.info.Implicits[n]; implObj != nil {
				tree.rootLocalDef[implObj] = true
				subDefs[implObj] = true
			}
			switch x := n.(type) {
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				if addr, _ := errorsAsAddrAndTarget(f.info, x); addr != nil {
					f.errorsAsAddrExprs[addr] = true
				}
			case *ast.Ident:
				if defObj := f.info.Defs[x]; defObj != nil {
					tree.rootLocalDef[defObj] = true
					subDefs[defObj] = true
				}
				if useVar, ok := f.info.Uses[x].(*types.Var); ok {
					f.usedVars[useVar] = true
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
					if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
						if v, ok := f.info.ObjectOf(id).(*types.Var); ok && isFlowTrackedMutObj(v) {
							addrVars = append(addrVars, v)
						}
					}
				}
			}
			return true
		})
		tree.postOrder = append(tree.postOrder, lit)
	}
	walk(root)
	for _, v := range addrVars {
		if !tree.rootLocalDef[v] {
			f.recordAddrTakenObj(v)
		}
	}
	return tree
}

// prescanFuncLitTree summarizes all FuncLits in tree bottom-up so each nested
// FuncLit body is walked once and outer FuncLits reuse child summaries in O(1).
func (f *funcFlow) prescanFuncLitTree(tree *funcLitTree) {
	summaries := make(map[*ast.FuncLit]*litSummary, len(tree.postOrder))
	for _, lit := range tree.postOrder {
		summaries[lit] = f.summarizeFuncLit(lit, tree.rootLocalDef, tree.rootParamDef, tree.subLocalDef[lit], summaries)
	}
	rootSum := summaries[tree.root]
	if rootSum == nil {
		return
	}
	if !rootSum.mut.isEmpty() {
		f.closureMutates[tree.root] = rootSum.mut
	}
	if !rootSum.nonNilWrites.isEmpty() {
		f.closureNonNilWrites[tree.root] = rootSum.nonNilWrites
	}
	if !rootSum.refs.isEmpty() {
		f.closureRefs[tree.root] = rootSum.refs
	}
	if !rootSum.retRefs.isEmpty() {
		f.closureRetRefs[tree.root] = rootSum.retRefs
	}
	if !rootSum.starWrites.isEmpty() {
		f.closureStarWrites[tree.root] = rootSum.starWrites
	}
	if len(rootSum.writes) > 0 {
		f.closureWrites[tree.root] = rootSum.writes
	}
	if rootSum.returns != nil && !rootSum.returns.isEmpty() {
		f.closureReturns[tree.root] = capHolderTaint(*rootSum.returns, maxReturnTaintDepth-1, maxWriteTaintDepth)
	}
	if !rootSum.returnAddrs.isEmpty() {
		f.closureReturnAddrs[tree.root] = rootSum.returnAddrs
	}
	if !rootSum.returnAddrRefs.isEmpty() {
		f.closureReturnAddrRefs[tree.root] = rootSum.returnAddrRefs
	}
}

type litWriteEdge struct {
	target     holderKey
	isLocal    bool
	canClosure bool
	canAddr    bool
	exprs      []ast.Expr
}

func (f *funcFlow) summarizeFuncLit(
	lit *ast.FuncLit,
	rootLocalDefs map[types.Object]bool,
	rootParamDefs map[types.Object]bool,
	subLocalDefs map[types.Object]bool,
	summaries map[*ast.FuncLit]*litSummary,
) *litSummary {
	sum := &litSummary{}
	if lit == nil || lit.Body == nil {
		return sum
	}
	curPkg := f.curPkg()
	mutated := make(map[types.Object]bool)
	nonNilWritten := make(map[types.Object]bool)
	var callFunExprs []ast.Expr
	var callArgExprs []ast.Expr
	var callAddrArgs []ast.Expr
	var indirectStars []litIndirectStar
	var returnExprs []ast.Expr
	var edges []litWriteEdge
	var childLocalWrites []map[holderKey]writeTaint
	var litAliases map[holderKey][]litAliasEdge
	var widenedLocalAddrs map[types.Object]bool
	var widenedOuterAddrs []holderKey
	hasNakedReturn := false

	addLitAlias := func(dst, target holderKey, isAddrOf bool) {
		dst = capHolderKey(dst)
		target = capHolderKey(target)
		if dst.isZero() || target.isZero() || dst == target {
			return
		}
		if litAliases == nil {
			litAliases = make(map[holderKey][]litAliasEdge)
		}
		for i, existing := range litAliases[dst] {
			if existing.target == target {
				// Ref-copy (isAddrOf=false) is strictly more general than addr-of.
				if !isAddrOf && existing.isAddrOf {
					litAliases[dst][i].isAddrOf = false
				}
				return
			}
		}
		litAliases[dst] = append(litAliases[dst], litAliasEdge{target: target, isAddrOf: isAddrOf})
	}

	var recordLitAliases func(dstKey holderKey, dstType types.Type, rhs ast.Expr, flatten bool)
	recordLitAliases = func(dstKey holderKey, dstType types.Type, rhs ast.Expr, flatten bool) {
		if dstKey.isZero() || rhs == nil {
			return
		}
		if dstType != nil && !f.canHoldClosure(dstType) && !f.canHoldAddr(dstType) {
			return
		}
		cur := f.peelRefAliasExpr(rhs)
		if u, ok := cur.(*ast.UnaryExpr); ok && u.Op == token.AND && !f.errorsAsAddrExprs[u] {
			if innerLit, isLit := unwrapParen(u.X).(*ast.CompositeLit); isLit {
				cur = innerLit
			} else {
				if targetKey, _, _, hasTarget := f.holderPathOf(u.X); hasTarget {
					t := f.info.TypeOf(u.X)
					if t == nil || f.canHoldClosure(t) || f.canHoldAddr(t) {
						addLitAlias(dstKey, targetKey, true)
					}
				}
				return
			}
		}
		if compLit, ok := cur.(*ast.CompositeLit); ok {
			litType := f.info.TypeOf(compLit)
			if litType == nil {
				return
			}
			if _, isTP := litType.(*types.TypeParam); isTP {
				return
			}
			switch u := types.Unalias(litType).Underlying().(type) {
			case *types.Struct:
				for i, elt := range compLit.Elts {
					if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
						if fid, ok := kv.Key.(*ast.Ident); ok {
							fieldKey := dstKey
							if !flatten {
								fieldKey = dstKey.join(fid.Name)
							}
							recordLitAliases(fieldKey, f.info.TypeOf(kv.Value), kv.Value, flatten)
						}
						continue
					}
					if i < u.NumFields() {
						fieldKey := dstKey
						if !flatten {
							fieldKey = dstKey.join(u.Field(i).Name())
						}
						recordLitAliases(fieldKey, u.Field(i).Type(), elt, flatten)
					}
				}
			case *types.Slice, *types.Array:
				for _, elt := range compLit.Elts {
					val := elt
					if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
						val = kv.Value
					}
					recordLitAliases(dstKey, f.info.TypeOf(val), val, true)
				}
			case *types.Map:
				for _, elt := range compLit.Elts {
					if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
						recordLitAliases(dstKey, f.info.TypeOf(kv.Key), kv.Key, true)
						recordLitAliases(dstKey, f.info.TypeOf(kv.Value), kv.Value, true)
					}
				}
			}
			return
		}
		if recvKey, ok := f.methodValAliasTarget(cur); ok {
			addLitAlias(dstKey, recvKey, false)
			return
		}
		if srcKey, srcExact, idxExprs, srcOK := f.holderPathOf(cur); srcOK && srcExact && len(idxExprs) == 0 {
			srcType := f.info.TypeOf(cur)
			if isRefHolderType(srcType) && (f.canHoldClosure(srcType) || f.canHoldAddr(srcType)) {
				addLitAlias(dstKey, srcKey, false)
			}
		}
	}

	recordLocalAlias := func(lhs, rhs ast.Expr) {
		if lhs == nil || rhs == nil {
			return
		}
		if _, isStar := unwrapParen(lhs).(*ast.StarExpr); isStar {
			return
		}
		dstKey, _, _, dstOK := f.holderPathOf(lhs)
		if !dstOK {
			return
		}
		recordLitAliases(dstKey, f.lhsTargetType(lhs), rhs, false)
	}

	recordDirectMut := func(expr, rhs ast.Expr) {
		id := baseIdentOf(expr)
		if id == nil || id.Name == "_" {
			return
		}
		obj := f.info.ObjectOf(id)
		if obj == nil {
			return
		}
		if isPointerType(obj.Type()) && rhs != nil && isGuaranteedNonNilExpr(f.info, rhs) {
			nonNilWritten[obj] = true
			return
		}
		mutated[obj] = true
	}

	recordMutTarget := func(lhs, rhs ast.Expr) {
		if lhs == nil {
			return
		}
		if id := baseIdentOf(lhs); id != nil {
			recordDirectMut(lhs, rhs)
			return
		}
		if star, isStar := unwrapParen(lhs).(*ast.StarExpr); isStar {
			indirectStars = append(indirectStars, litIndirectStar{star: star, rhs: rhs})
		}
	}

	recordWriteEdge := func(targetExpr ast.Expr, exprs []ast.Expr) {
		if targetExpr == nil {
			return
		}
		lhsType := f.lhsTargetType(targetExpr)
		canClosure := f.canHoldClosure(lhsType)
		canAddr := f.canHoldAddr(lhsType)
		if !canClosure && !canAddr {
			return
		}
		key, _, _, ok := f.holderPathOf(targetExpr)
		if !ok {
			return
		}
		edges = append(edges, litWriteEdge{
			target:     key,
			isLocal:    rootLocalDefs[key.root],
			canClosure: canClosure,
			canAddr:    canAddr,
			exprs:      exprs,
		})
	}

	ast.Inspect(lit.Body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			// Do not fold a nested literal's direct mutations/writes into the
			// outer closure merely because it appears in the AST; nested
			// literals contribute direct effects only when invoked (call,
			// go, defer, range-over-func) or passed as a call argument.
			// Assigned, sent, composite-stored, or returned literals flow
			// strictly through edges (writes/localWrites) and returnTaint.
			if cs := summaries[x]; cs != nil && len(cs.localWrites) > 0 {
				childLocalWrites = append(childLocalWrites, cs.localWrites)
			}
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) {
				if len(f.addrTakenObjs) > 0 {
					f.forEachCallAddrArg(x, func(arg ast.Expr) {
						callAddrArgs = append(callAddrArgs, arg)
						f.collectLitWidenedLocalAddrs(arg, rootLocalDefs, curPkg, &widenedLocalAddrs)
					})
					if selExpr, ok := unwrapCallTarget(x.Fun).(*ast.SelectorExpr); ok {
						if sel := f.info.Selections[selExpr]; sel != nil && sel.Kind() == types.MethodVal {
							if fn, ok := sel.Obj().(*types.Func); ok {
								if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && isPointerType(sig.Recv().Type()) {
									if key, _, _, hasKey := f.holderPathOf(selExpr.X); hasKey && rootLocalDefs[key.root] {
										if f.typeMayContainAnyOuterAddrTaken(f.info.TypeOf(selExpr.X), rootLocalDefs, curPkg) {
											if widenedLocalAddrs == nil {
												widenedLocalAddrs = make(map[types.Object]bool)
											}
											widenedLocalAddrs[key.root] = true
										}
									}
								}
							}
						}
					}
				}
				if f.isMethodCallFun(x.Fun) {
					callArgExprs = append(callArgExprs, x.Fun)
				} else {
					callFunExprs = append(callFunExprs, x.Fun)
				}
				callArgExprs = append(callArgExprs, x.Args...)
				if key, recvType, args, ok := f.methodCallReceiverPath(x); ok && len(args) > 0 {
					canClosure := f.canHoldClosure(recvType)
					canAddr := f.canHoldAddr(recvType)
					if canClosure || canAddr {
						edges = append(edges, litWriteEdge{
							target:     key,
							isLocal:    rootLocalDefs[key.root],
							canClosure: canClosure,
							canAddr:    canAddr,
							exprs:      args,
						})
					}
				}
			} else if isBuiltinCall(f.info, x, "copy") && len(x.Args) == 2 {
				recordWriteEdge(x.Args[0], []ast.Expr{x.Args[1]})
			}
		case *ast.AssignStmt:
			for i, l := range x.Lhs {
				var rhs ast.Expr
				if x.Tok == token.ASSIGN || x.Tok == token.DEFINE {
					if len(x.Lhs) == len(x.Rhs) {
						rhs = x.Rhs[i]
						recordLocalAlias(l, rhs)
					} else if i == 0 && len(x.Lhs) == 2 && len(x.Rhs) == 1 {
						if _, isTA := unwrapParen(x.Rhs[0]).(*ast.TypeAssertExpr); isTA {
							recordLocalAlias(l, x.Rhs[0])
						}
					}
				}
				recordMutTarget(l, rhs)
				if slotRHS := assignSlotRHS(x.Rhs, i); slotRHS != nil {
					recordWriteEdge(l, []ast.Expr{slotRHS})
				}
			}
		case *ast.ValueSpec:
			for i, name := range x.Names {
				if slotRHS := assignSlotRHS(x.Values, i); slotRHS != nil {
					if len(x.Names) == len(x.Values) {
						recordLocalAlias(name, slotRHS)
					} else if i == 0 && len(x.Names) == 2 && len(x.Values) == 1 {
						if _, isTA := unwrapParen(x.Values[0]).(*ast.TypeAssertExpr); isTA {
							recordLocalAlias(name, x.Values[0])
						}
					}
					recordWriteEdge(name, []ast.Expr{slotRHS})
				}
			}
		case *ast.TypeSwitchStmt:
			if swExpr := typeSwitchExpr(x); swExpr != nil && x.Body != nil {
				for _, stmt := range x.Body.List {
					cc, ok := stmt.(*ast.CaseClause)
					if !ok {
						continue
					}
					implObj := f.info.Implicits[cc]
					if implObj == nil {
						continue
					}
					canClosure := f.canHoldClosure(implObj.Type())
					canAddr := f.canHoldAddr(implObj.Type())
					if !canClosure && !canAddr {
						continue
					}
					recordLitAliases(holderKey{root: implObj}, implObj.Type(), swExpr, false)
					edges = append(edges, litWriteEdge{
						target:     holderKey{root: implObj},
						isLocal:    rootLocalDefs[implObj],
						canClosure: canClosure,
						canAddr:    canAddr,
						exprs:      []ast.Expr{swExpr},
					})
				}
			}
		case *ast.RangeStmt:
			recordMutTarget(x.Key, nil)
			recordMutTarget(x.Value, nil)
			if f.isRangeOverFunc(x) {
				callFunExprs = append(callFunExprs, x.X)
				if len(f.addrTakenObjs) > 0 {
					for _, target := range []ast.Expr{x.Key, x.Value} {
						if target == nil || !f.canHoldAddr(f.lhsTargetType(target)) {
							continue
						}
						if key, _, _, ok := f.holderPathOf(target); ok {
							if rootLocalDefs[key.root] {
								if widenedLocalAddrs == nil {
									widenedLocalAddrs = make(map[types.Object]bool)
								}
								widenedLocalAddrs[key.root] = true
							} else {
								widenedOuterAddrs = append(widenedOuterAddrs, key)
							}
						}
					}
				}
			}
			recordWriteEdge(x.Key, []ast.Expr{x.X})
			recordWriteEdge(x.Value, []ast.Expr{x.X})
		case *ast.IncDecStmt:
			recordMutTarget(x.X, nil)
		case *ast.ReturnStmt:
			if len(x.Results) == 0 {
				hasNakedReturn = true
			} else {
				returnExprs = append(returnExprs, x.Results...)
			}
		case *ast.SendStmt:
			recordWriteEdge(x.Chan, []ast.Expr{x.Value})
		}
		return true
	})

	if hasNakedReturn && lit.Type != nil && lit.Type.Results != nil {
		for _, field := range lit.Type.Results.List {
			for _, name := range field.Names {
				if name.Name != "_" {
					returnExprs = append(returnExprs, name)
				}
			}
		}
	}

	for obj := range mutated {
		if rootLocalDefs[obj] || !isFlowTrackedMutObj(obj) {
			continue
		}
		sum.mut.set(f.mutVars.internVar(obj))
	}
	for obj := range nonNilWritten {
		if rootLocalDefs[obj] || mutated[obj] || !isPointerType(obj.Type()) {
			continue
		}
		sum.nonNilWrites.set(f.mutVars.internVar(obj))
	}

	if len(litAliases) > 0 {
		origEdges := edges
		for _, e := range origEdges {
			for _, expanded := range expandLitWriteTargets(e.target, litAliases) {
				if expanded == e.target {
					continue
				}
				edges = append(edges, litWriteEdge{
					target:     expanded,
					isLocal:    rootLocalDefs[expanded.root],
					canClosure: e.canClosure,
					canAddr:    e.canAddr,
					exprs:      e.exprs,
				})
			}
		}
	}

	localTaint, localStars := f.resolveLocalLitTaint(edges, childLocalWrites, widenedLocalAddrs, rootLocalDefs, rootParamDefs, subLocalDefs, litAliases, summaries)

	var outLocalStarWrites []localStarWrite
	appendLocalStarWrite := func(lsw localStarWrite) {
		outLocalStarWrites = appendUniqueLocalStarWrite(outLocalStarWrites, lsw)
	}

	for _, is := range indirectStars {
		if len(f.addrTakenObjs) == 0 {
			continue
		}
		elemType := f.info.TypeOf(is.star)
		if elemType == nil {
			continue
		}
		guaranteedNonNil := is.rhs != nil && isGuaranteedNonNilExpr(f.info, is.rhs)
		var starWT writeTaint
		starLocalRefs := make(map[types.Object]bool)
		f.walkLitExpr(is.star.X, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, &starWT, starLocalRefs, nil, nil)
		f.withoutUnknownAddr(starWT.addrs).forEach(func(id pathID) {
			f.recordStarWriteObj(f.mutVars.objOf(id), elemType, guaranteedNonNil, rootLocalDefs, &sum.mut, &sum.nonNilWrites)
		})
		if f.hasUnknownAddr(starWT.addrs) || exprHasDirectUnsafePointer(f.info, is.star.X) {
			for _, obj := range f.addrTakenObjs {
				f.recordStarWriteObj(obj, elemType, guaranteedNonNil, rootLocalDefs, &sum.mut, &sum.nonNilWrites)
			}
		} else {
			starWT.addrRefs.forEach(func(id pathID) {
				if key, ok := f.refKeys.keyOf(id); ok && !key.isZero() {
					sum.starWrites.set(f.starKeys.internKey(starWriteKey{
						ref:              key,
						elemType:         elemType,
						guaranteedNonNil: guaranteedNonNil,
					}))
				}
			})
			for lv := range starLocalRefs {
				if !subLocalDefs[lv] {
					appendLocalStarWrite(localStarWrite{
						obj:              lv,
						elemType:         elemType,
						guaranteedNonNil: guaranteedNonNil,
					})
				}
			}
		}
	}

	for _, arg := range callAddrArgs {
		var argWT writeTaint
		f.walkLitExpr(arg, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, &argWT, nil, nil, nil)
		sum.mut.union(f.withoutUnknownAddr(argWT.addrs))
		argType := f.info.TypeOf(arg)
		if f.hasUnknownAddr(argWT.addrs) || !argWT.addrRefs.isEmpty() || isDirectUnsafePointer(argType) {
			f.killMatchingOuterAddrTaken(argType, rootLocalDefs, curPkg, &sum.mut)
		}
	}

	var invokedTaint writeTaint
	outLocalRefs := make(map[types.Object]bool)
	outLocalRetRefs := make(map[types.Object]bool)
	for _, expr := range callFunExprs {
		f.walkLitExpr(expr, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, &invokedTaint, outLocalRefs, outLocalRetRefs, appendLocalStarWrite)
	}
	for _, expr := range callArgExprs {
		var argWT writeTaint
		argLocalRefs := make(map[types.Object]bool)
		f.walkLitExpr(expr, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, &argWT, argLocalRefs, outLocalRetRefs, appendLocalStarWrite)
		invokedTaint.mut.union(argWT.mut)
		invokedTaint.mut.union(f.withoutUnknownAddr(argWT.addrs))
		invokedTaint.nonNilWrites.union(argWT.nonNilWrites)
		invokedTaint.refs.union(argWT.refs)
		invokedTaint.retRefs.union(argWT.retRefs)
		invokedTaint.retRefs.union(argWT.refs)
		invokedTaint.starWrites.union(argWT.starWrites)
		invokedTaint.addrRefs.union(argWT.addrRefs)
		unionWriteMap(&invokedTaint.writes, argWT.writes)
		if argWT.returns != nil && !argWT.returns.isEmpty() {
			flat := flattenReturnsIntoDirect(holderTaint{returns: argWT.returns})
			invokedTaint.mut.union(flat.mut)
			invokedTaint.nonNilWrites.union(flat.nonNilWrites)
			invokedTaint.refs.union(flat.refs)
			invokedTaint.retRefs.union(flat.retRefs)
			invokedTaint.starWrites.union(flat.starWrites)
			unionWriteMap(&invokedTaint.writes, flat.writes)
		}
		for lv := range argLocalRefs {
			outLocalRefs[lv] = true
			outLocalRetRefs[lv] = true
		}
	}
	sum.mut.union(invokedTaint.mut)
	sum.nonNilWrites.union(invokedTaint.nonNilWrites)
	sum.refs.union(invokedTaint.refs)
	sum.retRefs.union(invokedTaint.retRefs)
	sum.starWrites.union(invokedTaint.starWrites)
	unionWriteMap(&sum.writes, invokedTaint.writes)
	if len(outLocalRefs) > 0 {
		sum.localRefs = outLocalRefs
	}
	if len(outLocalRetRefs) > 0 {
		sum.localRetRefs = outLocalRetRefs
	}
	if len(outLocalStarWrites) > 0 {
		sum.localStarWrites = outLocalStarWrites
	}

	var retTaint writeTaint
	outLocalReturnRefs := make(map[types.Object]bool)
	for _, expr := range returnExprs {
		f.walkLitExpr(expr, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, &retTaint, outLocalReturnRefs, outLocalReturnRefs, nil)
	}
	sum.returnAddrs = retTaint.addrs
	sum.returnAddrRefs = retTaint.addrRefs
	if retTaint.hasClosureTaint() {
		rt := capHolderTaint(holderTaint{
			mut:          retTaint.mut,
			nonNilWrites: retTaint.nonNilWrites,
			refs:         retTaint.refs,
			retRefs:      retTaint.retRefs,
			starWrites:   retTaint.starWrites,
			writes:       retTaint.writes,
			returns:      retTaint.returns,
		}, maxReturnTaintDepth-1, maxWriteTaintDepth)
		if !rt.isEmpty() {
			sum.returns = &rt
		}
	}
	if len(outLocalReturnRefs) > 0 {
		sum.localReturnRefs = outLocalReturnRefs
	}

	for lv := range widenedLocalAddrs {
		if !subLocalDefs[lv] {
			if sum.localWrites == nil {
				sum.localWrites = make(map[holderKey]writeTaint)
			}
			k := holderKey{root: lv}
			cur := sum.localWrites[k]
			cur.addrs.set(f.unknownAddrID())
			sum.localWrites[k] = cur
		}
	}

	for _, cw := range childLocalWrites {
		for target, wt := range cw {
			if !subLocalDefs[target.root] && !wt.isEmpty() {
				if sum.localWrites == nil {
					sum.localWrites = make(map[holderKey]writeTaint)
				}
				cur := sum.localWrites[target]
				cur.union(wt)
				sum.localWrites[target] = cur
			}
		}
	}

	for _, e := range edges {
		if e.isLocal {
			if !subLocalDefs[e.target.root] {
				wt, _ := f.evalLitWriteEdge(e, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries)
				if !wt.isEmpty() {
					if sum.localWrites == nil {
						sum.localWrites = make(map[holderKey]writeTaint)
					}
					k := capHolderKey(e.target)
					cur := sum.localWrites[k]
					cur.union(wt)
					sum.localWrites[k] = cur
				}
			}
			continue
		}
		wt, _ := f.evalLitWriteEdge(e, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries)
		if !wt.isEmpty() {
			addWriteTaint(&sum.writes, e.target, capWriteTaint(wt, maxReturnTaintDepth, maxWriteTaintDepth-1))
		}
	}

	for _, wk := range widenedOuterAddrs {
		var unkWT writeTaint
		unkWT.addrs.set(f.unknownAddrID())
		addWriteTaint(&sum.writes, wk, unkWT)
	}

	if len(sum.writes) > 0 {
		// If this closure both writes and invokes (or returns) the same outer
		// holder key, propagate the written taint into its direct/return summary.
		f.resolveSelfWrittenTaint(&sum.mut, &sum.nonNilWrites, &sum.refs, &sum.retRefs, &sum.starWrites, &sum.writes, nil, sum.writes)
		invokedTaint.addrRefs.forEach(func(id pathID) {
			if key, ok := f.refKeys.keyOf(id); ok {
				for target, wt := range sum.writes {
					if key.overlaps(target) {
						sum.mut.union(wt.addrs)
					}
				}
			}
		})
		sum.returnAddrRefs.forEach(func(id pathID) {
			if key, ok := f.refKeys.keyOf(id); ok {
				for target, wt := range sum.writes {
					if key.overlaps(target) {
						sum.returnAddrs.union(wt.addrs)
					}
				}
			}
		})
		if sum.returns != nil {
			f.resolveSelfWrittenTaint(
				&sum.returns.mut,
				&sum.returns.nonNilWrites,
				&sum.returns.refs,
				&sum.returns.retRefs,
				&sum.returns.starWrites,
				&sum.returns.writes,
				&sum.returns.returns,
				sum.writes,
			)
			cappedRet := capHolderTaint(*sum.returns, maxReturnTaintDepth-1, maxWriteTaintDepth)
			if cappedRet.isEmpty() {
				sum.returns = nil
			} else {
				sum.returns = &cappedRet
			}
		}
	}
	sum.nonNilWrites.andNot(sum.mut)
	return sum
}

func (f *funcFlow) resolveSelfWrittenTaint(
	mut, nonNilWrites, refs, retRefs, starWrites *bitSet,
	writes *closureWriteMap,
	returns **holderTaint,
	written closureWriteMap,
) {
	if refs.isEmpty() && retRefs.isEmpty() {
		return
	}
	// Work against a non-aliased pool (initial written entries plus anything
	// added to *writes), iterating to a monotone least fixpoint over snapshotted
	// entries. This never mutates a map during range iteration, guarantees
	// already-seen refs re-observe newly written targets (e.g. a = func() {
	// b = func() { p = nil } }; a(); b()), and is order-independent.
	pool := cloneWriteMap(written)
	if writes != nil && len(*writes) > 0 {
		unionWriteMap(&pool, *writes)
	}
	if len(pool) == 0 {
		return
	}
	activeRetRefs := retRefs.clone()
	type poolEntry struct {
		target holderKey
		wt     writeTaint
	}
	for {
		entries := make([]poolEntry, 0, len(pool))
		for target, wt := range pool {
			entries = append(entries, poolEntry{target: target, wt: wt})
		}

		prevMut := mut.clone()
		prevNonNil := nonNilWrites.clone()
		prevRefs := refs.clone()
		prevRetRefs := retRefs.clone()
		prevActiveRetRefs := activeRetRefs.clone()
		var prevStarWrites bitSet
		if starWrites != nil {
			prevStarWrites = starWrites.clone()
		}
		prevPool := cloneWriteMap(pool)
		var prevReturns *holderTaint
		if returns != nil {
			prevReturns = cloneHolderTaintPtr(*returns)
		}

		curRefs := refs.clone()
		curRetRefs := activeRetRefs.clone()

		curRefs.forEach(func(id pathID) {
			key, ok := f.refKeys.keyOf(id)
			if !ok {
				return
			}
			for _, e := range entries {
				if !key.overlaps(e.target) {
					continue
				}
				wt := e.wt
				mut.union(wt.mut)
				nonNilWrites.union(wt.nonNilWrites)
				if starWrites != nil {
					starWrites.union(wt.starWrites)
				}
				if writes != nil && len(wt.writes) > 0 {
					unionWriteMap(writes, wt.writes)
					unionWriteMap(&pool, wt.writes)
				}
				if returns != nil && wt.returns != nil {
					unionHolderTaintPtr(returns, wt.returns)
				}
				refs.union(wt.refs)
				if !wt.retRefs.isEmpty() {
					retRefs.union(wt.retRefs)
					activeRetRefs.union(wt.retRefs)
				}
			}
		})

		curRetRefs.forEach(func(id pathID) {
			key, ok := f.refKeys.keyOf(id)
			if !ok {
				return
			}
			for _, e := range entries {
				if !key.overlaps(e.target) {
					continue
				}
				wt := e.wt
				if wt.returns != nil {
					mut.union(wt.returns.mut)
					nonNilWrites.union(wt.returns.nonNilWrites)
					if starWrites != nil {
						starWrites.union(wt.returns.starWrites)
					}
					if writes != nil && len(wt.returns.writes) > 0 {
						unionWriteMap(writes, wt.returns.writes)
						unionWriteMap(&pool, wt.returns.writes)
					}
					if returns != nil && wt.returns.returns != nil {
						unionHolderTaintPtr(returns, wt.returns.returns)
					}
					refs.union(wt.returns.refs)
					if !wt.returns.retRefs.isEmpty() {
						retRefs.union(wt.returns.retRefs)
						activeRetRefs.union(wt.returns.retRefs)
					}
				}
				activeRetRefs.union(wt.refs)
			}
		})

		changed := !mut.equal(prevMut) ||
			!nonNilWrites.equal(prevNonNil) ||
			!refs.equal(prevRefs) ||
			!retRefs.equal(prevRetRefs) ||
			!activeRetRefs.equal(prevActiveRetRefs) ||
			!writeMapsEqual(pool, prevPool)
		if !changed && starWrites != nil {
			changed = !starWrites.equal(prevStarWrites)
		}
		if !changed && returns != nil {
			changed = !holderTaintPtrsEqual(*returns, prevReturns)
		}
		if !changed {
			break
		}
	}
}

func expandLitWriteTargets(key holderKey, litAliases map[holderKey][]litAliasEdge) []holderKey {
	if key.isZero() {
		return nil
	}
	key = capHolderKey(key)
	if len(litAliases) == 0 {
		return []holderKey{key}
	}
	out := []holderKey{key}
	seen := map[holderKey]bool{key: true}
	for i := 0; i < len(out); i++ {
		cur := out[i]
		for aliasKey, alEdges := range litAliases {
			if !aliasKey.isPrefixOf(cur) {
				continue
			}
			rel := aliasKey.relativeSuffix(cur)
			for _, ae := range alEdges {
				if ae.isAddrOf && rel == "" && ae.target.fields == "" && isFlowTrackedMutType(ae.target.root.Type()) {
					continue
				}
				expanded := ae.target.join(rel)
				if !seen[expanded] {
					seen[expanded] = true
					out = append(out, expanded)
				}
			}
		}
	}
	return out
}

func expandLitReadTargets(key holderKey, litAliases map[holderKey][]litAliasEdge, forAddr bool) []holderKey {
	if key.isZero() {
		return nil
	}
	key = capHolderKey(key)
	if len(litAliases) == 0 {
		return []holderKey{key}
	}
	out := []holderKey{key}
	seen := map[holderKey]bool{key: true}
	for i := 0; i < len(out); i++ {
		cur := out[i]
		for aliasKey, alEdges := range litAliases {
			var rel string
			switch {
			case aliasKey.isPrefixOf(cur):
				rel = aliasKey.relativeSuffix(cur)
			case cur.isPrefixOf(aliasKey):
				rel = ""
			default:
				continue
			}
			for _, ae := range alEdges {
				if ae.isAddrOf {
					if forAddr && cur.fields == "" {
						continue
					}
					if !forAddr && rel == "" && ae.target.fields == "" && isFlowTrackedMutType(ae.target.root.Type()) {
						continue
					}
				}
				expanded := ae.target.join(rel)
				if !seen[expanded] {
					seen[expanded] = true
					out = append(out, expanded)
				}
			}
		}
	}
	return out
}

func exprHasDirectUnsafePointer(info *types.Info, expr ast.Expr) bool {
	if info == nil || expr == nil {
		return false
	}
	cur := unwrapParen(expr)
	for {
		if isDirectUnsafePointer(info.TypeOf(cur)) {
			return true
		}
		call, isCall := cur.(*ast.CallExpr)
		if !isCall || len(call.Args) != 1 {
			return false
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() {
			return false
		}
		cur = unwrapParen(call.Args[0])
	}
}

func (f *funcFlow) typeMayContainAnyOuterAddrTaken(t types.Type, rootLocalDefs map[types.Object]bool, curPkg *types.Package) bool {
	for _, obj := range f.addrTakenObjs {
		if !rootLocalDefs[obj] && typeMayContainPtrTo(t, obj.Type(), curPkg) {
			return true
		}
	}
	return false
}

func (f *funcFlow) killMatchingOuterAddrTaken(t types.Type, rootLocalDefs map[types.Object]bool, curPkg *types.Package, dst *bitSet) {
	for _, obj := range f.addrTakenObjs {
		if !rootLocalDefs[obj] && typeMayContainPtrTo(t, obj.Type(), curPkg) {
			dst.set(f.mutVars.internVar(obj))
		}
	}
}

func (f *funcFlow) collectLitWidenedLocalAddrs(expr ast.Expr, rootLocalDefs map[types.Object]bool, curPkg *types.Package, out *map[types.Object]bool) {
	if expr == nil {
		return
	}
	mark := func(obj types.Object) {
		if *out == nil {
			*out = make(map[types.Object]bool)
		}
		(*out)[obj] = true
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) {
				if resType := f.info.TypeOf(x); resType != nil && !f.hasMutableAddrContainer(resType) {
					return false
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if key, _, _, ok := f.holderPathOf(x.X); ok && rootLocalDefs[key.root] {
					if f.typeMayContainAnyOuterAddrTaken(f.info.TypeOf(x.X), rootLocalDefs, curPkg) {
						mark(key.root)
					}
				}
			}
		case *ast.SelectorExpr:
			if key, _, _, ok := f.holderPathOf(x); ok && rootLocalDefs[key.root] {
				if t := f.info.TypeOf(x); f.hasMutableAddrContainer(t) && f.typeMayContainAnyOuterAddrTaken(t, rootLocalDefs, curPkg) {
					mark(key.root)
				}
			}
		case *ast.Ident:
			if key, _, _, ok := f.holderPathOf(x); ok && rootLocalDefs[key.root] {
				if t := f.info.TypeOf(x); f.hasMutableAddrContainer(t) && f.typeMayContainAnyOuterAddrTaken(t, rootLocalDefs, curPkg) {
					mark(key.root)
				}
			}
		}
		return true
	})
}

func appendUniqueLocalStarWrite(dst []localStarWrite, lsw localStarWrite) []localStarWrite {
	for _, existing := range dst {
		if existing.obj == lsw.obj &&
			existing.guaranteedNonNil == lsw.guaranteedNonNil &&
			types.Identical(existing.elemType, lsw.elemType) {
			return dst
		}
	}
	return append(dst, lsw)
}

func (f *funcFlow) applyLocalStarWrite(
	lsw localStarWrite,
	rootLocalDefs map[types.Object]bool,
	rootParamDefs map[types.Object]bool,
	subLocalDefs map[types.Object]bool,
	localTaint map[types.Object]writeTaint,
	out *writeTaint,
	outLocalStarWrites func(localStarWrite),
) {
	if !subLocalDefs[lsw.obj] {
		if outLocalStarWrites != nil {
			outLocalStarWrites(lsw)
		}
		return
	}
	lt, hasLT := localTaint[lsw.obj]
	if hasLT {
		f.withoutUnknownAddr(lt.addrs).forEach(func(id pathID) {
			f.recordStarWriteObj(f.mutVars.objOf(id), lsw.elemType, lsw.guaranteedNonNil, rootLocalDefs, &out.mut, &out.nonNilWrites)
		})
	}
	if rootParamDefs[lsw.obj] || (hasLT && f.hasUnknownAddr(lt.addrs)) {
		for _, obj := range f.addrTakenObjs {
			f.recordStarWriteObj(obj, lsw.elemType, lsw.guaranteedNonNil, rootLocalDefs, &out.mut, &out.nonNilWrites)
		}
	} else if hasLT && !lt.addrRefs.isEmpty() {
		lt.addrRefs.forEach(func(id pathID) {
			if key, ok := f.refKeys.keyOf(id); ok && !key.isZero() {
				out.starWrites.set(f.starKeys.internKey(starWriteKey{
					ref:              key,
					elemType:         lsw.elemType,
					guaranteedNonNil: lsw.guaranteedNonNil,
				}))
			}
		})
	}
}

func (f *funcFlow) evalLitWriteEdge(
	e litWriteEdge,
	rootLocalDefs map[types.Object]bool,
	rootParamDefs map[types.Object]bool,
	subLocalDefs map[types.Object]bool,
	localTaint map[types.Object]writeTaint,
	localStars map[types.Object][]localStarWrite,
	litAliases map[holderKey][]litAliasEdge,
	summaries map[*ast.FuncLit]*litSummary,
) (writeTaint, []localStarWrite) {
	var wt writeTaint
	var forwardedStars []localStarWrite
	collectStar := func(lsw localStarWrite) {
		forwardedStars = appendUniqueLocalStarWrite(forwardedStars, lsw)
	}
	for _, expr := range e.exprs {
		f.walkLitExpr(expr, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, &wt, nil, nil, collectStar)
	}
	if !e.canClosure {
		wt.mut = bitSet{}
		wt.nonNilWrites = bitSet{}
		wt.refs = bitSet{}
		wt.retRefs = bitSet{}
		wt.starWrites = bitSet{}
		wt.writes = nil
		wt.returns = nil
		forwardedStars = nil
	}
	if !e.canAddr {
		wt.addrs = bitSet{}
		wt.addrRefs = bitSet{}
	}
	return capWriteTaint(wt, maxReturnTaintDepth, maxWriteTaintDepth), forwardedStars
}

func assignSlotRHS(rhs []ast.Expr, idx int) ast.Expr {
	if idx < len(rhs) {
		return rhs[idx]
	}
	if len(rhs) == 1 {
		return rhs[0]
	}
	return nil
}

// resolveLocalLitTaint propagates closure and address-holder taint through
// closure-local variables (e.g. `fn := func() { p = nil }; reset = fn`) to a
// monotone fixpoint using precomputed child FuncLit summaries in O(1).
func (f *funcFlow) resolveLocalLitTaint(
	edges []litWriteEdge,
	childLocalWrites []map[holderKey]writeTaint,
	widenedLocalAddrs map[types.Object]bool,
	rootLocalDefs map[types.Object]bool,
	rootParamDefs map[types.Object]bool,
	subLocalDefs map[types.Object]bool,
	litAliases map[holderKey][]litAliasEdge,
	summaries map[*ast.FuncLit]*litSummary,
) (map[types.Object]writeTaint, map[types.Object][]localStarWrite) {
	var localTaint map[types.Object]writeTaint
	var localStars map[types.Object][]localStarWrite
	mergeLocal := func(target types.Object, wt writeTaint) bool {
		if wt.isEmpty() {
			return false
		}
		if localTaint == nil {
			localTaint = make(map[types.Object]writeTaint)
		}
		cur := localTaint[target]
		next := cur.clone()
		next.union(wt)
		if next.equal(cur) {
			return false
		}
		localTaint[target] = next
		return true
	}
	mergeStars := func(target types.Object, stars []localStarWrite) bool {
		if len(stars) == 0 {
			return false
		}
		if localStars == nil {
			localStars = make(map[types.Object][]localStarWrite)
		}
		before := len(localStars[target])
		for _, lsw := range stars {
			localStars[target] = appendUniqueLocalStarWrite(localStars[target], lsw)
		}
		return len(localStars[target]) > before
	}
	for _, cw := range childLocalWrites {
		for target, wt := range cw {
			if subLocalDefs[target.root] {
				mergeLocal(target.root, wt)
			}
		}
	}
	if len(widenedLocalAddrs) > 0 {
		var unkWT writeTaint
		unkWT.addrs.set(f.unknownAddrID())
		for target := range widenedLocalAddrs {
			if subLocalDefs[target] {
				mergeLocal(target, unkWT)
			}
		}
	}
	for {
		changed := false
		for _, e := range edges {
			if !e.isLocal || !subLocalDefs[e.target.root] {
				continue
			}
			wt, stars := f.evalLitWriteEdge(e, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries)
			if mergeLocal(e.target.root, wt) {
				changed = true
			}
			if mergeStars(e.target.root, stars) {
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	return localTaint, localStars
}

func (f *funcFlow) recordLitHolderRef(
	key holderKey,
	valType types.Type,
	rootLocalDefs map[types.Object]bool,
	rootParamDefs map[types.Object]bool,
	subLocalDefs map[types.Object]bool,
	localTaint map[types.Object]writeTaint,
	localStars map[types.Object][]localStarWrite,
	litAliases map[holderKey][]litAliasEdge,
	out *writeTaint,
	outLocalRefs map[types.Object]bool,
	outLocalStarWrites func(localStarWrite),
) {
	if key.isZero() {
		return
	}
	wantClosure := f.canHoldClosure(valType)
	wantAddr := f.canHoldAddr(valType)
	recordLocal := func(localRoot types.Object) {
		if lt, ok := localTaint[localRoot]; ok {
			out.union(lt)
		}
		for _, lsw := range localStars[localRoot] {
			f.applyLocalStarWrite(lsw, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, out, outLocalStarWrites)
		}
		if rootParamDefs[localRoot] && len(f.addrTakenObjs) > 0 && wantAddr {
			out.addrs.set(f.unknownAddrID())
		}
		if outLocalRefs != nil && !subLocalDefs[localRoot] {
			outLocalRefs[localRoot] = true
		}
	}
	if len(litAliases) == 0 {
		if rootLocalDefs[key.root] {
			recordLocal(key.root)
			return
		}
		if wantClosure {
			out.refs.set(f.refKeys.internKey(key))
		}
		if wantAddr {
			out.addrRefs.set(f.refKeys.internKey(key))
			if isPackageGlobalVar(key.root) && len(f.addrTakenObjs) > 0 {
				out.addrs.set(f.unknownAddrID())
			}
		}
		return
	}
	seenLocals := make(map[types.Object]bool)
	if wantClosure {
		for _, target := range expandLitReadTargets(key, litAliases, false) {
			if rootLocalDefs[target.root] {
				if !seenLocals[target.root] {
					seenLocals[target.root] = true
					recordLocal(target.root)
				}
				continue
			}
			out.refs.set(f.refKeys.internKey(target))
		}
	}
	if wantAddr {
		for _, target := range expandLitReadTargets(key, litAliases, true) {
			if rootLocalDefs[target.root] {
				if !seenLocals[target.root] {
					seenLocals[target.root] = true
					recordLocal(target.root)
				}
				continue
			}
			out.addrRefs.set(f.refKeys.internKey(target))
			if isPackageGlobalVar(target.root) && len(f.addrTakenObjs) > 0 {
				out.addrs.set(f.unknownAddrID())
			}
		}
	}
	if !wantClosure && !wantAddr && rootLocalDefs[key.root] && !seenLocals[key.root] {
		recordLocal(key.root)
	}
}

func unionWriteTaintReturn(dst *writeTaint, funWT writeTaint) {
	if funWT.returns != nil {
		dst.mut.union(funWT.returns.mut)
		dst.nonNilWrites.union(funWT.returns.nonNilWrites)
		dst.refs.union(funWT.returns.refs)
		dst.retRefs.union(funWT.returns.retRefs)
		dst.starWrites.union(funWT.returns.starWrites)
		unionWriteMap(&dst.writes, funWT.returns.writes)
		unionHolderTaintPtr(&dst.returns, funWT.returns.returns)
	}
	dst.retRefs.union(funWT.refs)
	dst.retRefs.union(funWT.retRefs)
	dst.addrs.union(funWT.addrs)
	dst.addrRefs.union(funWT.addrRefs)
}

func (f *funcFlow) walkLitExpr(
	expr ast.Expr,
	rootLocalDefs map[types.Object]bool,
	rootParamDefs map[types.Object]bool,
	subLocalDefs map[types.Object]bool,
	localTaint map[types.Object]writeTaint,
	localStars map[types.Object][]localStarWrite,
	litAliases map[holderKey][]litAliasEdge,
	summaries map[*ast.FuncLit]*litSummary,
	out *writeTaint,
	outLocalRefs map[types.Object]bool,
	outLocalRetRefs map[types.Object]bool,
	outLocalStarWrites func(localStarWrite),
) {
	if expr == nil {
		return
	}
	curPkg := f.curPkg()
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if sub, ok := n.(ast.Expr); ok {
			if tv, hasType := f.info.Types[sub]; hasType && tv.IsValue() && tv.Type != nil && !f.canHoldClosure(tv.Type) && !f.canHoldAddr(tv.Type) {
				return false
			}
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if cs := summaries[x]; cs != nil {
				out.mut.union(cs.mut)
				out.nonNilWrites.union(cs.nonNilWrites)
				out.refs.union(cs.refs)
				out.retRefs.union(cs.retRefs)
				out.starWrites.union(cs.starWrites)
				unionWriteMap(&out.writes, cs.writes)
				unionHolderTaintPtr(&out.returns, cs.returns)
				out.addrs.union(cs.returnAddrs)
				out.addrRefs.union(cs.returnAddrRefs)
				if len(cs.localWrites) > 0 && len(litAliases) > 0 {
					for lk, lwt := range cs.localWrites {
						if lwt.isEmpty() {
							continue
						}
						for _, expanded := range expandLitWriteTargets(lk, litAliases) {
							if !rootLocalDefs[expanded.root] {
								addWriteTaint(&out.writes, expanded, capWriteTaint(lwt, maxReturnTaintDepth, maxWriteTaintDepth-1))
							}
						}
					}
				}
				for _, lsw := range cs.localStarWrites {
					f.applyLocalStarWrite(lsw, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, out, outLocalStarWrites)
				}
				for lv := range cs.localRefs {
					if lt, ok := localTaint[lv]; ok {
						out.union(lt)
						out.mut.union(f.withoutUnknownAddr(lt.addrs))
						if f.hasUnknownAddr(lt.addrs) || !lt.addrRefs.isEmpty() {
							f.killMatchingOuterAddrTaken(lv.Type(), rootLocalDefs, curPkg, &out.mut)
						}
					}
					if rootParamDefs[lv] && len(f.addrTakenObjs) > 0 && f.canHoldAddr(lv.Type()) {
						f.killMatchingOuterAddrTaken(lv.Type(), rootLocalDefs, curPkg, &out.mut)
					}
					if outLocalRefs != nil && !subLocalDefs[lv] {
						outLocalRefs[lv] = true
					}
				}
				for lv := range cs.localRetRefs {
					if lt, ok := localTaint[lv]; ok {
						unionWriteTaintReturn(out, lt)
					}
					if outLocalRetRefs != nil && !subLocalDefs[lv] {
						outLocalRetRefs[lv] = true
					}
				}
				for lv := range cs.localReturnRefs {
					if lt, ok := localTaint[lv]; ok && lt.hasClosureTaint() {
						rt := holderTaint{
							mut:          lt.mut,
							nonNilWrites: lt.nonNilWrites,
							refs:         lt.refs,
							retRefs:      lt.retRefs,
							starWrites:   lt.starWrites,
							writes:       lt.writes,
							returns:      lt.returns,
						}
						unionHolderTaintPtr(&out.returns, &rt)
					}
					if outLocalRetRefs != nil && !subLocalDefs[lv] {
						outLocalRetRefs[lv] = true
					}
				}
			}
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
				if len(x.Args) == 1 && isDirectUnsafePointer(tv.Type) && len(f.addrTakenObjs) > 0 && !isNilExpr(f.info, x.Args[0]) && !f.canHoldAddr(f.info.TypeOf(x.Args[0])) {
					out.addrs.set(f.unknownAddrID())
				}
				for _, arg := range x.Args {
					f.walkLitExpr(arg, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
				}
				return false
			}
			if isRealCall(f.info, x) {
				if _, isLit := unwrapParen(x.Fun).(*ast.FuncLit); !isLit && len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
					out.addrs.set(f.unknownAddrID())
				}
			} else if (isBuiltinCall(f.info, x, "recover") || isUnsafeAddrBuiltin(f.info, x)) && len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
				out.addrs.set(f.unknownAddrID())
			}
			f.walkCallReturnParts(x,
				func(funExpr ast.Expr) {
					var funWT writeTaint
					var funLocalRefs map[types.Object]bool
					if outLocalRetRefs != nil {
						funLocalRefs = make(map[types.Object]bool)
					}
					f.walkLitExpr(funExpr, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, &funWT, funLocalRefs, outLocalRetRefs, nil)
					unionWriteTaintReturn(out, funWT)
					for lv := range funLocalRefs {
						outLocalRetRefs[lv] = true
					}
				},
				func(valExpr ast.Expr) {
					f.walkLitExpr(valExpr, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
				},
			)
			return false
		case *ast.StarExpr:
			if len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
				out.addrs.set(f.unknownAddrID())
			}
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				f.walkLitExpr(x.X, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
				return false
			}
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
					if v, ok := f.info.ObjectOf(id).(*types.Var); ok && !rootLocalDefs[v] && isFlowTrackedMutObj(v) {
						out.addrs.set(f.mutVars.internVar(v))
					}
				} else if star, isStar := unwrapParen(x.X).(*ast.StarExpr); isStar {
					f.walkLitExpr(star.X, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
					return false
				}
			}
		case *ast.IndexExpr:
			if isContainerIndexExpr(f.info, x) {
				if tv, ok := f.info.Types[x]; ok && tv.IsValue() && tv.Type != nil && f.canHoldAddr(tv.Type) {
					f.walkLitExpr(x.X, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
					f.walkLitExpr(x.Index, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
					return false
				}
			}
		case *ast.SelectorExpr:
			if key, recvType, idxExprs, ok := f.methodValReceiverPath(x); ok {
				f.recordLitHolderRef(key, recvType, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, out, outLocalRefs, outLocalStarWrites)
				if rootLocalDefs[key.root] {
					if lt, ok := localTaint[key.root]; ok {
						out.mut.union(f.withoutUnknownAddr(lt.addrs))
					}
				} else if f.canHoldAddr(recvType) {
					out.refs.set(f.refKeys.internKey(key))
				}
				for _, idx := range idxExprs {
					f.walkLitExpr(idx, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
				}
				return false
			}
			if key, _, idxExprs, ok := f.holderPathOf(x); ok {
				f.recordLitHolderRef(key, f.info.TypeOf(x), rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, out, outLocalRefs, outLocalStarWrites)
				for _, idx := range idxExprs {
					f.walkLitExpr(idx, rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, summaries, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
				}
				return false
			}
		case *ast.Ident:
			obj := f.info.ObjectOf(x)
			if obj == nil {
				return true
			}
			if v, ok := obj.(*types.Var); ok {
				f.recordLitHolderRef(holderKey{root: v}, v.Type(), rootLocalDefs, rootParamDefs, subLocalDefs, localTaint, localStars, litAliases, out, outLocalRefs, outLocalStarWrites)
			}
		}
		return true
	})
}

func (f *funcFlow) recordAddrTakenObj(obj types.Object) {
	if obj == nil || f.addrTakenSet[obj] {
		return
	}
	f.addrTakenSet[obj] = true
	f.addrTakenObjs = append(f.addrTakenObjs, obj)
}

func isFlowTrackedMutObj(obj types.Object) bool {
	return obj != nil && isFlowTrackedMutType(obj.Type())
}

func isFlowTrackedMutType(t types.Type) bool {
	return isPointerType(t) || implementsError(t) || isBoolType(t)
}

// forLoopEntersFirstIter reports whether s is a classic constant-initialized
// loop (e.g. `for i := 0; i < 3; i++`) whose condition is statically true on
// the initial entry, so the 0-iteration exit edge is unreachable.
func forLoopEntersFirstIter(info *types.Info, s *ast.ForStmt) bool {
	if info == nil || s == nil || s.Init == nil || s.Cond == nil {
		return false
	}
	initAssign, ok := s.Init.(*ast.AssignStmt)
	if !ok || initAssign.Tok != token.DEFINE || len(initAssign.Lhs) != 1 || len(initAssign.Rhs) != 1 {
		return false
	}
	initID := baseIdentOf(initAssign.Lhs[0])
	if initID == nil || initID.Name == "_" {
		return false
	}
	initObj := info.ObjectOf(initID)
	if initObj == nil {
		return false
	}
	initVal, ok := intConstVal(info, initAssign.Rhs[0])
	if !ok {
		return false
	}
	condBin, ok := unwrapParen(s.Cond).(*ast.BinaryExpr)
	if !ok || !isOrderOrEqOp(condBin.Op) {
		return false
	}
	if lhsID := baseIdentOf(condBin.X); lhsID != nil && info.ObjectOf(lhsID) == initObj {
		if rhsVal, ok := intConstVal(info, condBin.Y); ok {
			return constant.Compare(initVal, condBin.Op, rhsVal)
		}
	}
	if rhsID := baseIdentOf(condBin.Y); rhsID != nil && info.ObjectOf(rhsID) == initObj {
		if lhsVal, ok := intConstVal(info, condBin.X); ok {
			return constant.Compare(lhsVal, condBin.Op, initVal)
		}
	}
	return false
}

// rangeLoopEntersFirstIter reports whether rs is a Go 1.22+ integer range loop
// over a strictly positive compile-time constant (e.g. `for range 3`), so the
// 0-iteration exit edge is unreachable.
func rangeLoopEntersFirstIter(info *types.Info, rs *ast.RangeStmt) bool {
	if info == nil || rs == nil || rs.X == nil {
		return false
	}
	val, ok := intConstVal(info, rs.X)
	return ok && constant.Sign(val) > 0
}

func intConstVal(info *types.Info, expr ast.Expr) (constant.Value, bool) {
	tv, ok := info.Types[unwrapParen(expr)]
	if !ok || tv.Value == nil || tv.Value.Kind() != constant.Int {
		return nil, false
	}
	return tv.Value, true
}

func isOrderOrEqOp(op token.Token) bool {
	switch op {
	case token.LSS, token.LEQ, token.GTR, token.GEQ, token.EQL, token.NEQ:
		return true
	default:
		return false
	}
}

func (f *funcFlow) isCgoSynthetic(id *ast.Ident) bool {
	return f.inCgoFile && id != nil && isCgoSyntheticIdent(id.Name)
}

func (f *funcFlow) prescanDerefBase(base ast.Expr) {
	id := unwrapPtrIdent(f.info, base)
	if id == nil || f.isCgoSynthetic(id) {
		return
	}
	obj := f.info.ObjectOf(id)
	if obj == nil || isTestingPointerType(obj.Type()) {
		return
	}
	f.paths.internVar(obj)
	f.hasTrackedUse = true
}

func (f *funcFlow) prescanNilCompare(b *ast.BinaryExpr) {
	if b.Op != token.EQL && b.Op != token.NEQ {
		return
	}
	if isNilExpr(f.info, b.Y) {
		f.recordNilCheckIdent(unwrapPtrIdent(f.info, b.X))
	} else if isNilExpr(f.info, b.X) {
		f.recordNilCheckIdent(unwrapPtrIdent(f.info, b.Y))
	}
}

func (f *funcFlow) prescanExprStmt(s *ast.ExprStmt) {
	call, ok := unwrapParen(s.X).(*ast.CallExpr)
	if !ok {
		return
	}
	kind, targetArg := classifyTestifyCall(f.info, call)
	switch kind {
	case testifyRequireNotNil, testifyRequireNil:
		f.recordNilCheckIdent(baseIdentOf(targetArg))
	case testifyRequireTrue, testifyRequireFalse:
		f.prescanCondChecks(targetArg)
	}
}

// prescanCondChecks records conditional nil checks from assert.NotNil* and
// assert.Nil* that appear inside a condition expression (not bare ExprStmts).
func (f *funcFlow) prescanCondChecks(expr ast.Expr) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		kind, targetArg := classifyTestifyCall(f.info, call)
		if kind == testifyAssertNotNil || kind == testifyAssertNil {
			f.recordNilCheckIdent(baseIdentOf(targetArg))
		}
		return true
	})
}

func (f *funcFlow) prescanSwitchStmt(s *ast.SwitchStmt) {
	if s.Body == nil {
		return
	}
	_, tagIsBoolConst := boolConstVal(f.info, s.Tag)
	if s.Tag != nil && !tagIsBoolConst {
		f.taggedSwitches = append(f.taggedSwitches, s)
		f.prescanCondChecks(s.Tag)
	}
	tagID := nilCompareIdent(f.info, s.Tag)
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		f.caseToSwitch[cc] = s
		for _, expr := range cc.List {
			if s.Tag == nil || tagIsBoolConst {
				f.prescanCondChecks(expr)
				continue
			}
			if tagID != nil && isNilForCompare(f.info, tagID, expr) {
				f.recordNilCheckIdent(tagID)
			}
		}
	}
}

func (f *funcFlow) prescanSwitchTagMutations(s *ast.SwitchStmt) {
	tagObjs := f.collectReferencedVars(s.Tag)
	if len(tagObjs) == 0 {
		return
	}
	tagMutated := false
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		for _, expr := range cc.List {
			if f.exprCanMutateAnyObj(expr, tagObjs) {
				tagMutated = true
			}
			if tagMutated {
				f.switchTagMutatedExpr[expr] = true
			}
		}
	}
}

func (f *funcFlow) collectReferencedVars(expr ast.Expr) map[types.Object]bool {
	if expr == nil {
		return nil
	}
	var vars map[types.Object]bool
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
		case *ast.Ident:
			if v, ok := f.info.ObjectOf(x).(*types.Var); ok {
				if vars == nil {
					vars = make(map[types.Object]bool)
				}
				vars[v] = true
			}
		}
		return true
	})
	return vars
}

func (f *funcFlow) exprCanMutateAnyObj(expr ast.Expr, targets map[types.Object]bool) bool {
	if expr == nil || len(targets) == 0 {
		return false
	}
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) && f.callCanMutateAnyTarget(x, targets) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func (f *funcFlow) exprCanMutateObj(expr ast.Expr, target types.Object) bool {
	if expr == nil || target == nil {
		return false
	}
	return f.exprCanMutateAnyObj(expr, map[types.Object]bool{target: true})
}

func (f *funcFlow) callCanMutateAnyTarget(call *ast.CallExpr, targets map[types.Object]bool) bool {
	if f.callCanMutateAnyTargetViaAddr(call, targets) {
		return true
	}
	if len(f.closureMutates) == 0 && len(f.closureNonNilWrites) == 0 && len(f.closureRefs) == 0 &&
		len(f.closureRetRefs) == 0 && len(f.closureStarWrites) == 0 && len(f.closureReturns) == 0 &&
		len(f.mayFlowTaint.holderMutates) == 0 && len(f.mayFlowTaint.holderNonNilWrites) == 0 &&
		len(f.mayFlowTaint.holderStarWrites) == 0 && len(f.mayFlowTaint.holderReturns) == 0 {
		return false
	}
	taint := f.expandInvokedTaint(f.callTaint(call, f.mayFlowTaint), f.mayFlowTaint)
	if taint.mut.isEmpty() && taint.nonNilWrites.isEmpty() {
		return false
	}
	for obj := range targets {
		if id, ok := f.mutVars.lookupVar(obj); ok && (taint.mut.has(id) || taint.nonNilWrites.has(id)) {
			return true
		}
	}
	return false
}

func (f *funcFlow) callCanMutateObj(call *ast.CallExpr, target types.Object) bool {
	if target == nil {
		return false
	}
	return f.callCanMutateAnyTarget(call, map[types.Object]bool{target: true})
}

func (f *funcFlow) exprTaintMutatesObj(expr ast.Expr, target types.Object) bool {
	if expr == nil || target == nil {
		return false
	}
	id, ok := f.mutVars.lookupVar(target)
	if !ok {
		return false
	}
	taint := f.expandInvokedTaint(f.exprTaint(expr, f.mayFlowTaint), f.mayFlowTaint)
	return taint.mut.has(id) || taint.nonNilWrites.has(id)
}

func (f *funcFlow) prescanTypeSwitchStmt(s *ast.TypeSwitchStmt) {
	if s.Assign != nil {
		f.assignToTypeSwitch[s.Assign] = s
	}
	if s.Body == nil {
		return
	}
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		f.caseToTypeSwitch[cc] = s
		if implObj := f.info.Implicits[cc]; implObj != nil && isPointerType(implObj.Type()) {
			f.paths.internVar(implObj)
		}
	}
}

func (f *funcFlow) prescanSelectStmt(s *ast.SelectStmt) {
	if s.Body == nil {
		return
	}
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CommClause)
		if !ok || cc.Comm == nil {
			continue
		}
		f.selectComms[cc.Comm] = true
	}
}

func (f *funcFlow) prescanRangeStmt(s *ast.RangeStmt) {
	if s.Key != nil {
		f.rangeKeyVal[s.Key] = true
	}
	if s.Value != nil {
		f.rangeKeyVal[s.Value] = true
	}
	if rangeLoopEntersFirstIter(f.info, s) {
		f.guaranteedRangeStmts[s] = true
	}
}

func (f *funcFlow) recordNilCheckIdent(id *ast.Ident) {
	if id == nil || !isPointerIdent(f.info, id) {
		return
	}
	if obj := f.info.ObjectOf(id); obj != nil {
		f.paths.internVar(obj)
		f.hasNilCheck[obj] = true
	}
}

// computeRPO computes the reverse post-order traversal of blocks reachable
// from g.Blocks[0] using an explicit stack (safe for deeply nested CFGs).
func computeRPO(g *cfg.CFG) []*cfg.Block {
	type frame struct {
		blk *cfg.Block
		idx int
	}
	visited := make([]bool, len(g.Blocks))
	post := make([]*cfg.Block, 0, len(g.Blocks))

	entry := g.Blocks[0]
	visited[entry.Index] = true
	stack := []frame{{blk: entry}}

	for len(stack) > 0 {
		top := &stack[len(stack)-1]
		if top.idx < len(top.blk.Succs) {
			succ := top.blk.Succs[top.idx]
			top.idx++
			if !visited[succ.Index] {
				visited[succ.Index] = true
				stack = append(stack, frame{blk: succ})
			}
			continue
		}
		post = append(post, top.blk)
		stack = stack[:len(stack)-1]
	}

	slices.Reverse(post)
	return post
}

// buildLoopReassigned computes RPO positions and, for every loop header (target
// of a CFG back-edge where rpoPos[target] <= rpoPos[blk]), the set of natural
// loop body blocks and tracked pointer variables written inside that loop.
func (f *funcFlow) buildLoopReassigned(g *cfg.CFG, rpo []*cfg.Block) {
	f.rpoPos = make([]int, len(g.Blocks))
	for i := range f.rpoPos {
		f.rpoPos[i] = -1
	}
	for pos, blk := range rpo {
		f.rpoPos[blk.Index] = pos
	}
	f.loopHeaders = nil
	f.loopReassigned = make([]bitSet, len(g.Blocks))
	f.loopBodyBlocks = make([]bitSet, len(g.Blocks))

	// Group back-edge sources by header so each natural loop is walked once.
	var headers []*cfg.Block
	backSources := make(map[int32][]*cfg.Block)
	for _, blk := range rpo {
		for _, succ := range blk.Succs {
			target := f.resolveEdgeTarget(blk, succ)
			if f.rpoPos[target.Index] < 0 || f.rpoPos[target.Index] > f.rpoPos[blk.Index] {
				continue
			}
			if _, seen := backSources[target.Index]; !seen {
				headers = append(headers, target)
				f.loopHeaders = append(f.loopHeaders, target.Index)
			}
			backSources[target.Index] = append(backSources[target.Index], blk)
		}
	}
	if len(headers) == 0 {
		return
	}

	// Precompute per-block written tracked variables in one linear pass over rpo.
	blockWritten := make([]bitSet, len(g.Blocks))
	for _, blk := range rpo {
		blockWritten[blk.Index] = f.collectBlockWrittenVars(blk)
	}

	inLoop := make([]bool, len(g.Blocks))
	var queue []*cfg.Block
	var loopBlocks []*cfg.Block
	for _, header := range headers {
		hIdx := header.Index
		hRPO := f.rpoPos[hIdx]
		queue = queue[:0]
		loopBlocks = loopBlocks[:0]

		inLoop[hIdx] = true
		loopBlocks = append(loopBlocks, header)
		for _, src := range backSources[hIdx] {
			if !inLoop[src.Index] {
				inLoop[src.Index] = true
				queue = append(queue, src)
				loopBlocks = append(loopBlocks, src)
			}
		}
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			for _, pred := range f.preds[cur.Index] {
				if f.rpoPos[pred.Index] >= hRPO && !inLoop[pred.Index] {
					inLoop[pred.Index] = true
					queue = append(queue, pred)
					loopBlocks = append(loopBlocks, pred)
				}
			}
		}
		for _, b := range loopBlocks {
			inLoop[b.Index] = false
			f.loopBodyBlocks[hIdx].set(pathID(b.Index))
			f.loopReassigned[hIdx].union(blockWritten[b.Index])
		}
	}
}

func (f *funcFlow) collectBlockWrittenVars(blk *cfg.Block) bitSet {
	var out bitSet
	if blk == nil || len(f.paths.objs) == 0 {
		return out
	}
	curPkg := f.curPkg()
	hasClosureTaint := len(f.closureMutates) > 0 || len(f.closureNonNilWrites) > 0 ||
		len(f.closureRefs) > 0 || len(f.closureRetRefs) > 0 || len(f.closureStarWrites) > 0 || len(f.closureReturns) > 0 ||
		len(f.mayFlowTaint.holderMutates) > 0 || len(f.mayFlowTaint.holderNonNilWrites) > 0 ||
		len(f.mayFlowTaint.holderStarWrites) > 0 || len(f.mayFlowTaint.holderReturns) > 0

	addObj := func(obj types.Object) {
		if obj == nil {
			return
		}
		if pid, ok := f.paths.lookupVar(obj); ok {
			out.set(pid)
		}
	}
	addMutSet := func(bs bitSet) {
		if bs.isEmpty() {
			return
		}
		bs.forEach(func(id pathID) {
			addObj(f.mutVars.objOf(id))
		})
	}
	addExprMutations := func(expr ast.Expr) {
		if expr == nil {
			return
		}
		ast.Inspect(expr, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				if !isRealCall(f.info, x) {
					return true
				}
				f.forEachCallAddrArg(x, func(arg ast.Expr) {
					f.walkExprDirectAddrs(arg, addObj)
					var held bitSet
					if f.mayFlowTaint.reachable {
						held = f.exprAddrHolders(arg, f.mayFlowTaint)
						if !held.isEmpty() {
							addMutSet(held)
						}
					}
					if len(f.addrTakenObjs) > 0 {
						argType := f.info.TypeOf(arg)
						if !f.mayFlowTaint.reachable || f.hasUnknownAddr(held) || isDirectUnsafePointer(argType) {
							for _, obj := range f.addrTakenObjs {
								if typeMayContainPtrTo(argType, obj.Type(), curPkg) {
									addObj(obj)
								}
							}
						}
					}
				})
				if hasClosureTaint {
					taint := f.expandInvokedTaint(f.callTaint(x, f.mayFlowTaint), f.mayFlowTaint)
					addMutSet(taint.mut)
					addMutSet(taint.nonNilWrites)
				}
			}
			return true
		})
	}
	addTarget := func(target ast.Expr) {
		if target == nil {
			return
		}
		if id := baseIdentOf(target); id != nil && id.Name != "_" {
			addObj(f.info.ObjectOf(id))
		} else if star, isStar := unwrapParen(target).(*ast.StarExpr); isStar {
			f.forEachStarWriteTarget(star, addObj)
		}
		addExprMutations(target)
	}

	switch blk.Kind {
	case cfg.KindRangeLoop, cfg.KindRangeDone:
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok && f.isRangeOverFunc(rs) && hasClosureTaint {
			taint := f.expandInvokedTaint(f.exprTaint(rs.X, f.mayFlowTaint), f.mayFlowTaint)
			addMutSet(taint.mut)
			addMutSet(taint.nonNilWrites)
		}
	case cfg.KindRangeBody:
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok {
			addTarget(rs.Key)
			addTarget(rs.Value)
		}
	case cfg.KindSelectCaseBody:
		if cc, ok := blk.Stmt.(*ast.CommClause); ok {
			if assign, ok := cc.Comm.(*ast.AssignStmt); ok {
				for _, lhs := range assign.Lhs {
					addTarget(lhs)
				}
			}
		}
	}

	for _, n := range blk.Nodes {
		if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
			continue
		}
		if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
			switch s := stmt.(type) {
			case *ast.AssignStmt:
				for _, r := range s.Rhs {
					addExprMutations(r)
				}
			case *ast.SendStmt:
				addExprMutations(s.Chan)
				addExprMutations(s.Value)
			case *ast.ExprStmt:
				addExprMutations(s.X)
			}
			continue
		}
		switch s := n.(type) {
		case *ast.AssignStmt:
			if s.Tok == token.ASSIGN || s.Tok == token.DEFINE {
				for _, l := range s.Lhs {
					if id := baseIdentOf(l); id != nil && id.Name != "_" {
						addObj(f.info.ObjectOf(id))
					}
					if star, isStar := unwrapParen(l).(*ast.StarExpr); isStar && len(f.addrTakenObjs) > 0 {
						f.forEachStarWriteTarget(star, addObj)
					}
				}
			}
			for _, l := range s.Lhs {
				addExprMutations(l)
			}
			for _, r := range s.Rhs {
				addExprMutations(r)
			}
		case *ast.ValueSpec:
			for _, name := range s.Names {
				if name.Name != "_" {
					addObj(f.info.ObjectOf(name))
				}
			}
			for _, v := range s.Values {
				addExprMutations(v)
			}
		case *ast.DeferStmt:
			if s.Call != nil {
				if _, isLit := unwrapParen(s.Call.Fun).(*ast.FuncLit); !isLit {
					addExprMutations(s.Call.Fun)
				}
				for _, arg := range s.Call.Args {
					if _, isLit := unwrapParen(arg).(*ast.FuncLit); !isLit {
						addExprMutations(arg)
					}
				}
			}
		case *ast.ExprStmt:
			addExprMutations(s.X)
		case *ast.SendStmt:
			addExprMutations(s.Chan)
			addExprMutations(s.Value)
		case *ast.IncDecStmt:
			addExprMutations(s.X)
		case *ast.GoStmt:
			addExprMutations(s.Call)
		case *ast.ReturnStmt:
			for _, r := range s.Results {
				addExprMutations(r)
			}
		case ast.Expr:
			addExprMutations(s)
		}
	}
	return out
}

// solveFixpoint runs Phase A (no diagnostics emitted) over rpo until every
// reachable block's entry state converges.
func (f *funcFlow) solveFixpoint(g *cfg.CFG, rpo []*cfg.Block, entry flowState) []flowState {
	inStates := make([]flowState, len(g.Blocks))
	inStates[g.Blocks[0].Index] = entry.clone()

	var preHeaderPriorCheck []bitSet
	var headerMaskedPrior []bitSet
	if len(f.loopReassigned) == len(g.Blocks) && len(f.loopHeaders) > 0 {
		preHeaderPriorCheck = make([]bitSet, len(g.Blocks))
		headerMaskedPrior = make([]bitSet, len(g.Blocks))
	}

	dirty := make([]bool, len(g.Blocks))
	dirty[g.Blocks[0].Index] = true

	for {
		changed := false
		for _, blk := range rpo {
			if !dirty[blk.Index] {
				continue
			}
			dirty[blk.Index] = false
			in := inStates[blk.Index]
			if !in.reachable {
				continue
			}

			outEdges := f.transferBlock(blk, in, false)
			for i, succ := range blk.Succs {
				edgeState := outEdges[i]
				if !edgeState.reachable {
					continue
				}
				target := f.resolveEdgeTarget(blk, succ)
				if headerMaskedPrior != nil {
					if !edgeState.maskedPriorCheck.isEmpty() {
						var restored bitSet
						for _, hdr := range f.loopHeaders {
							if headerMaskedPrior[hdr].isEmpty() {
								continue
							}
							if f.loopBodyBlocks[hdr].has(pathID(blk.Index)) && !f.loopBodyBlocks[hdr].has(pathID(target.Index)) {
								r := edgeState.maskedPriorCheck.clone()
								r.intersect(headerMaskedPrior[hdr])
								restored.union(r)
							}
						}
						if !restored.isEmpty() {
							edgeState.priorNilCheck.union(restored)
							edgeState.maskedPriorCheck.andNot(restored)
						}
					}
					isBackEdge := f.rpoPos[target.Index] >= 0 && f.rpoPos[target.Index] <= f.rpoPos[blk.Index]
					if isBackEdge {
						if !f.loopReassigned[target.Index].isEmpty() {
							cleared := f.loopReassigned[target.Index].clone()
							cleared.andNot(preHeaderPriorCheck[target.Index])
							masked := edgeState.priorNilCheck.clone()
							masked.intersect(cleared)
							if !masked.isEmpty() {
								prevMasked := headerMaskedPrior[target.Index].clone()
								headerMaskedPrior[target.Index].union(masked)
								edgeState.priorNilCheck.andNot(masked)
								edgeState.maskedPriorCheck.union(masked)
								if !headerMaskedPrior[target.Index].equal(prevMasked) {
									f.loopBodyBlocks[target.Index].forEach(func(id pathID) {
										if int(id) < len(dirty) && inStates[id].reachable {
											dirty[id] = true
										}
									})
									changed = true
								}
							}
						}
					} else {
						preHeaderPriorCheck[target.Index].union(edgeState.priorNilCheck)
						if target != succ {
							preHeaderPriorCheck[succ.Index].union(edgeState.priorNilCheck)
						}
					}
				}
				merged := meetFlowState(inStates[target.Index], edgeState)
				if !merged.equal(inStates[target.Index]) {
					inStates[target.Index] = merged
					dirty[target.Index] = true
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	return inStates
}

// resolveEdgeTarget routes the initial entry edge of a guaranteed-first-iter
// for-loop or positive constant integer range-loop directly into its body so
// the impossible 0-iteration edge does not pollute the loop-done block;
// back-edges continue to enter the loop header normally.
func (f *funcFlow) resolveEdgeTarget(blk, succ *cfg.Block) *cfg.Block {
	if len(succ.Succs) != 2 || len(blk.Nodes) == 0 {
		return succ
	}
	last := blk.Nodes[len(blk.Nodes)-1]
	switch succ.Kind {
	case cfg.KindForLoop:
		if succ.Succs[0].Kind != cfg.KindForBody {
			return succ
		}
		if fs, ok := succ.Stmt.(*ast.ForStmt); ok && f.guaranteedForStmts[fs] && last == fs.Init {
			return succ.Succs[0]
		}
	case cfg.KindRangeLoop:
		if succ.Succs[0].Kind != cfg.KindRangeBody {
			return succ
		}
		if rs, ok := succ.Stmt.(*ast.RangeStmt); ok && f.guaranteedRangeStmts[rs] && last == rangeInitNode(rs) {
			return succ.Succs[0]
		}
	}
	return succ
}

func rangeInitNode(rs *ast.RangeStmt) ast.Node {
	if rs.Value != nil {
		return rs.Value
	}
	if rs.Key != nil {
		return rs.Key
	}
	return rs.X
}

// transferBlock executes block-entry kills, sequential statements, and
// branch-edge refinements, returning one outgoing flowState per successor.
func (f *funcFlow) transferBlock(blk *cfg.Block, in flowState, emit bool) [2]flowState {
	f.curBlock = blk
	f.curNodeIdx = -1
	state := in.clone()
	startIdx := f.applyBlockEntry(blk, &state, emit)

	endIdx := len(blk.Nodes)
	branchKind := f.classifyBranch(blk)
	if branchKind == branchCond || branchKind == branchSwitch {
		endIdx--
	}

	for i := startIdx; i < endIdx; i++ {
		f.curNodeIdx = i
		state = f.transferNode(blk.Nodes[i], state, emit)
	}

	if branchKind == branchCond || branchKind == branchSwitch {
		f.curNodeIdx = len(blk.Nodes) - 1
	} else {
		f.curNodeIdx = len(blk.Nodes)
	}
	return f.dispatchEdges(blk, branchKind, state, emit)
}

// transferBlockEnd executes block-entry semantics and every node in a normal
// exit block (len(blk.Succs) == 0), returning the resulting exit flowState.
func (f *funcFlow) transferBlockEnd(blk *cfg.Block, in flowState) flowState {
	return f.transferBlockPrefix(blk, in, len(blk.Nodes))
}

func (f *funcFlow) transferBlockPrefix(blk *cfg.Block, in flowState, limit int) flowState {
	f.curBlock = blk
	f.curNodeIdx = -1
	state := in.clone()
	startIdx := f.applyBlockEntry(blk, &state, false)
	if limit > len(blk.Nodes) {
		limit = len(blk.Nodes)
	}
	for i := startIdx; i < limit; i++ {
		if !state.reachable {
			break
		}
		f.curNodeIdx = i
		state = f.transferNode(blk.Nodes[i], state, false)
	}
	return state
}

func (f *funcFlow) buildPredecessors(g *cfg.CFG, rpo []*cfg.Block) [][]*cfg.Block {
	preds := make([][]*cfg.Block, len(g.Blocks))
	for _, blk := range rpo {
		for _, succ := range blk.Succs {
			target := f.resolveEdgeTarget(blk, succ)
			preds[target.Index] = append(preds[target.Index], blk)
		}
	}
	return preds
}

type blockBranchKind uint8

const (
	branchNone blockBranchKind = iota
	branchCond
	branchSwitch
	branchTypeSwitch
)

func (f *funcFlow) classifyBranch(blk *cfg.Block) blockBranchKind {
	if len(blk.Succs) != 2 {
		return branchNone
	}
	succ0 := blk.Succs[0]
	switch succ0.Kind {
	case cfg.KindIfThen, cfg.KindForBody:
		if len(blk.Nodes) > 0 {
			if _, ok := blk.Nodes[len(blk.Nodes)-1].(ast.Expr); ok {
				return branchCond
			}
		}
	case cfg.KindSwitchCaseBody:
		cc, ok := succ0.Stmt.(*ast.CaseClause)
		if !ok {
			return branchNone
		}
		if _, isSwitch := f.caseToSwitch[cc]; isSwitch && len(blk.Nodes) > 0 {
			if _, ok := blk.Nodes[len(blk.Nodes)-1].(ast.Expr); ok {
				return branchSwitch
			}
		}
		if _, isTypeSwitch := f.caseToTypeSwitch[cc]; isTypeSwitch {
			return branchTypeSwitch
		}
	}
	return branchNone
}

// applyBlockEntry handles CFG entry semantics that go/cfg does not represent
// as normal statements: killing range loop variables on KindRangeBody entry
// (preventing back-edge leakage) and binding select receive LHS on
// KindSelectCaseBody entry.
func (f *funcFlow) applyBlockEntry(blk *cfg.Block, state *flowState, emit bool) int {
	switch blk.Kind {
	case cfg.KindRangeLoop, cfg.KindRangeDone:
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok && f.isRangeOverFunc(rs) {
			f.applyInvokedTaint(f.exprTaint(rs.X, *state), state, nil)
		}
		return 0

	case cfg.KindRangeBody:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		if !ok {
			return 0
		}
		srcTaint := f.exprTaint(rs.X, *state)
		var srcAddrs bitSet
		if f.isRangeOverFunc(rs) {
			if len(f.addrTakenObjs) > 0 {
				srcAddrs.set(f.unknownAddrID())
			}
		} else {
			srcAddrs = f.exprAddrHolders(rs.X, *state)
		}
		f.evalAndKillTarget(rs.Key, state, emit)
		f.evalAndKillTarget(rs.Value, state, emit)
		if !srcTaint.isEmpty() {
			f.propagateHolderTaint(rs.Key, srcTaint, state)
			f.propagateHolderTaint(rs.Value, srcTaint, state)
		}
		if !srcAddrs.isEmpty() {
			f.propagateAddrHolders(rs.Key, srcAddrs, state)
			f.propagateAddrHolders(rs.Value, srcAddrs, state)
		}
		return 0

	case cfg.KindSelectCaseBody:
		cc, ok := blk.Stmt.(*ast.CommClause)
		if !ok {
			return 0
		}
		switch comm := cc.Comm.(type) {
		case *ast.SendStmt:
			f.propagateSendTaint(comm, state)
		case *ast.AssignStmt:
			var rhsTaint holderTaint
			var rhsAddrs bitSet
			for _, rhs := range comm.Rhs {
				rhsTaint.union(f.exprTaint(rhs, *state))
				rhsAddrs.union(f.exprAddrHolders(rhs, *state))
			}
			for _, lhs := range comm.Lhs {
				f.evalAndKillTarget(lhs, state, emit)
			}
			if len(comm.Lhs) > 0 {
				if !rhsTaint.isEmpty() {
					f.propagateHolderTaint(comm.Lhs[0], rhsTaint, state)
				}
				if !rhsAddrs.isEmpty() {
					f.propagateAddrHolders(comm.Lhs[0], rhsAddrs, state)
				}
			}
			// go/cfg emits comm.Lhs[0] as Nodes[0] inside KindSelectCaseBody;
			// skip it because we already evaluated and killed all LHS targets.
			if len(blk.Nodes) > 0 && len(comm.Lhs) > 0 && blk.Nodes[0] == comm.Lhs[0] {
				return 1
			}
		}
	}
	return 0
}

func (f *funcFlow) evalAndKillTarget(target ast.Expr, state *flowState, emit bool) {
	if target == nil {
		return
	}
	f.evalExpr(target, state, emit, nil)
	if !state.reachable {
		return
	}
	if id := baseIdentOf(target); id != nil && id.Name != "_" {
		if obj := f.info.ObjectOf(id); obj != nil {
			f.killVar(state, obj)
			f.clearHolderSubtree(state, holderKey{root: obj})
		}
		return
	}
	if key, exact, _, ok := f.holderPathOf(target); ok && exact {
		f.clearHolderSubtree(state, key)
	}
	if _, isStar := unwrapParen(target).(*ast.StarExpr); isStar {
		f.killIndirectWrite(target, nil, state, nil)
	}
}

func (f *funcFlow) dispatchEdges(blk *cfg.Block, kind blockBranchKind, state flowState, emit bool) [2]flowState {
	var out [2]flowState
	if !state.reachable {
		return out
	}
	switch kind {
	case branchCond:
		condExpr := blk.Nodes[len(blk.Nodes)-1].(ast.Expr)
		out[0], out[1] = f.cond(condExpr, state, emit, nil)

	case branchSwitch:
		caseExpr := blk.Nodes[len(blk.Nodes)-1].(ast.Expr)
		cc := blk.Succs[0].Stmt.(*ast.CaseClause)
		sw := f.caseToSwitch[cc]
		if sw.Tag == nil {
			out[0], out[1] = f.cond(caseExpr, state, emit, nil)
		} else if tagBool, isBool := boolConstVal(f.info, sw.Tag); isBool {
			out[0], out[1] = f.condBoolConst(caseExpr, token.EQL, tagBool, state, emit, nil)
		} else {
			base := state.clone()
			f.evalExpr(caseExpr, &base, emit, nil)
			if !base.reachable {
				return out
			}
			f.recordPriorNilCompare(sw.Tag, caseExpr, &base)
			if f.switchTagMutatedExpr[caseExpr] {
				out[0], out[1] = base, base.clone()
			} else {
				out[0], out[1] = f.condEq(sw.Tag, caseExpr, token.EQL, base)
			}
		}

	case branchTypeSwitch:
		out[0] = state.clone()
		out[1] = state.clone()
		cc := blk.Succs[0].Stmt.(*ast.CaseClause)
		sw := f.caseToTypeSwitch[cc]
		// In default mode, single-type pointer cases (case *T:) mark the
		// implicit case variable non-nil; -strict requires an explicit check
		// for typed-nil interface safety.
		if !f.cfg.Strict && len(cc.List) == 1 {
			if implObj := f.info.Implicits[cc]; implObj != nil {
				if pid, ok := f.paths.lookupVar(implObj); ok {
					out[0].setPolicyTrustedNonNil(pid)
				}
			}
		}
		// Single `case nil:` on a type switch over a tracked error variable
		// proves err == nil and unlocks companion error-linked pointers.
		if len(cc.List) == 1 && isNil(f.info, cc.List[0]) {
			if swExpr := typeSwitchExpr(sw); swExpr != nil {
				if id := baseIdentOf(swExpr); id != nil {
					if obj := f.info.ObjectOf(id); obj != nil {
						out[0].promoteErrLink(obj)
					}
				}
			}
		}

	default:
		for i := range blk.Succs {
			out[i] = state.clone()
		}
	}
	return out
}

func (f *funcFlow) transferNode(n ast.Node, in flowState, emit bool) flowState {
	if n == nil || !in.reachable {
		return in
	}
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		// RangeStmt Key/Value targets emitted before KindRangeLoop are applied
		// on entry to KindRangeBody instead.
		return in
	}
	if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
		return f.transferPreSelectComm(stmt, in, emit)
	}

	switch s := n.(type) {
	case *ast.AssignStmt:
		out := f.transferAssign(s, in, emit)
		if sw := f.assignToTypeSwitch[s]; sw != nil && out.reachable {
			f.seedTypeSwitchBindings(sw, &out)
		}
		return out
	case *ast.ValueSpec:
		return f.transferValueSpec(s, in, emit)
	case *ast.ExprStmt:
		return f.transferExprStmt(s, in, emit)
	case *ast.ReturnStmt:
		out := in.clone()
		f.evalUnsequencedExprs(s.Results, &out, emit, nil)
		return out
	case *ast.SendStmt:
		out := in.clone()
		f.evalUnsequencedExprs([]ast.Expr{s.Chan, s.Value}, &out, emit, nil)
		if out.reachable {
			f.propagateSendTaint(s, &out)
		}
		return out
	case *ast.IncDecStmt:
		out := in.clone()
		f.evalExpr(s.X, &out, emit, nil)
		return out
	case *ast.GoStmt:
		out := in.clone()
		// Evaluate callee and argument subexpressions synchronously once, then
		// apply conservative concurrent kills for the launched goroutine call
		// without adopting IIFE exit state.
		f.evalCallExpr(s.Call, &out, emit, nil, false)
		if out.reachable {
			if isRealCall(f.info, s.Call) {
				f.taintMethodReceiver(s.Call, &out)
				f.killCallAddrEffects(s.Call, &out, nil)
				f.applyInvokedTaint(f.callTaint(s.Call, out), &out, nil)
			} else {
				f.propagateCopyTaint(s.Call, &out)
			}
		}
		return out
	case *ast.DeferStmt:
		out := in.clone()
		// Deferred calls execute at function return, not here; evaluate callee
		// and argument subexpressions synchronously once without running the
		// deferred call itself.
		f.evalCallExpr(s.Call, &out, emit, nil, false)
		return out
	case ast.Expr:
		out := in.clone()
		f.evalExpr(s, &out, emit, nil)
		return out
	default:
		return in
	}
}

// transferPreSelectComm evaluates channel and send-value expressions before a
// select statement blocks, without prematurely killing receive LHS variables
// whose case may not be chosen.
func (f *funcFlow) transferPreSelectComm(stmt ast.Stmt, in flowState, emit bool) flowState {
	out := in.clone()
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		f.evalUnsequencedExprs(s.Rhs, &out, emit, nil)
	case *ast.SendStmt:
		f.evalUnsequencedExprs([]ast.Expr{s.Chan, s.Value}, &out, emit, nil)
	case *ast.ExprStmt:
		f.evalExpr(s.X, &out, emit, nil)
	}
	return out
}

func (f *funcFlow) transferExprStmt(s *ast.ExprStmt, in flowState, emit bool) flowState {
	if bareTestifyAssertCall(f.info, s) != nil {
		out := in.clone()
		prevSuppress := f.suppressPriorNilCheck
		f.suppressPriorNilCheck = true
		f.evalExpr(s.X, &out, emit, nil)
		f.suppressPriorNilCheck = prevSuppress
		return out
	}
	call, ok := unwrapParen(s.X).(*ast.CallExpr)
	if !ok {
		out := in.clone()
		f.evalExpr(s.X, &out, emit, nil)
		return out
	}
	kind, targetArg := classifyTestifyCall(f.info, call)
	switch kind {
	case testifyRequireTrue:
		whenTrue, _ := f.evalTestifyBoolCall(call, targetArg, in, emit, nil)
		return whenTrue
	case testifyRequireFalse:
		_, whenFalse := f.evalTestifyBoolCall(call, targetArg, in, emit, nil)
		return whenFalse
	case testifyRequireNotNil, testifyRequireNil, testifyRequireNoError:
		whenTrue, _ := f.evalTestifyValueCall(call, kind, targetArg, in, emit, nil)
		return whenTrue
	}

	out := in.clone()
	f.evalExpr(s.X, &out, emit, nil)
	return out
}

func (f *funcFlow) splitTestifyTargetArg(call *ast.CallExpr, targetArg ast.Expr) (headArgs, postArgs []ast.Expr, found bool) {
	for i, arg := range call.Args {
		if arg == targetArg {
			return call.Args[:i], call.Args[i+1:], true
		}
	}
	return nil, nil, false
}

func (f *funcFlow) seedTypeSwitchBindings(sw *ast.TypeSwitchStmt, state *flowState) {
	if sw == nil || sw.Body == nil || !state.reachable {
		return
	}
	swExpr := typeSwitchExpr(sw)
	if swExpr == nil {
		return
	}
	srcTaint := f.exprTaint(swExpr, *state)
	srcAddrs := f.exprAddrHolders(swExpr, *state)
	srcAliases := f.exprHolderAliases(swExpr, *state)
	swSrc := f.peelRefAliasExpr(swExpr)
	if f.hasHolderAddr || len(f.addrTakenObjs) > 0 || len(f.closureMutates) > 0 || len(f.closureRefs) > 0 || len(f.closureStarWrites) > 0 || len(f.closureWrites) > 0 {
		if srcKey, srcExact, idxExprs, ok := f.holderPathOf(swSrc); ok && srcExact && len(idxExprs) == 0 {
			srcType := f.info.TypeOf(swSrc)
			if isRefHolderType(srcType) && (f.canHoldClosure(srcType) || f.canHoldAddr(srcType)) {
				srcAliases.set(f.refKeys.internKey(capHolderKey(srcKey)))
			}
		}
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
		f.killVar(state, implObj)
		f.clearHolderSubtree(state, holderKey{root: implObj})
		if !srcTaint.isEmpty() && f.canHoldClosure(implObj.Type()) {
			state.addHolderTaint(holderKey{root: implObj}, srcTaint)
		}
		if !srcAddrs.isEmpty() && f.canHoldAddr(implObj.Type()) {
			state.addAddrHolders(holderKey{root: implObj}, srcAddrs)
		}
		if !srcAliases.isEmpty() && (f.canHoldClosure(implObj.Type()) || f.canHoldAddr(implObj.Type())) {
			state.addHolderAliases(holderKey{root: implObj}, srcAliases)
		}
	}
}

func (f *funcFlow) evalTestifyBoolCall(call *ast.CallExpr, targetArg ast.Expr, in flowState, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
	preArgs, postArgs, found := f.splitTestifyTargetArg(call, targetArg)
	if !found {
		cur := in.clone()
		f.evalExpr(call, &cur, emit, recorded)
		return cur, cur.clone()
	}
	cur := in.clone()
	f.evalCallCalleeAndArgs(call, preArgs, &cur, emit, recorded)
	if !cur.reachable {
		return flowState{}, flowState{}
	}
	if len(postArgs) == 0 {
		return f.cond(targetArg, cur, emit, recorded)
	}
	preCond := cur.clone()
	condMut := make(map[types.Object]bool)
	whenTrue, whenFalse := f.cond(targetArg, cur, emit, condMut)
	if recorded != nil {
		for obj := range condMut {
			recorded[obj] = true
		}
	}
	// Go evaluates all call arguments before require/assert executes: evaluate
	// trailing message args ONCE on the pre-refinement post-target state so
	// PolicyTrusted pointers are not falsely flagged on whenFalse while
	// unguarded derefs in message args still report accurately.
	postTarget := meetFlowState(whenTrue, whenFalse)
	if !postTarget.reachable {
		return flowState{}, flowState{}
	}
	if !preCond.policyTrusted.isEmpty() {
		f.restoreUnmutatedPolicyTrusted(preCond, &postTarget, condMut)
	}
	postMut := make(map[types.Object]bool)
	f.evalUnsequencedExprs(postArgs, &postTarget, emit, postMut)
	if recorded != nil {
		for obj := range postMut {
			recorded[obj] = true
		}
	}
	if !postTarget.reachable {
		return flowState{}, flowState{}
	}
	// If targetArg has no sequenced ops (calls/receives) and postArgs killed
	// a pointer that was non-nil before targetArg, re-check unsequenced derefs
	// in targetArg against those kills (Go does not sequence plain derefs in
	// targetArg before sibling calls in postArgs).
	if (emit || f.trackPanicDerefs) && !f.exprHasSequencedOp(targetArg) && len(postMut) > 0 {
		var killedPre flowState
		hasKilled := false
		for obj := range postMut {
			if pid, ok := f.paths.lookupVar(obj); ok && preCond.nonNil.has(pid) && !postTarget.nonNil.has(pid) {
				if !hasKilled {
					killedPre = preCond.clone()
					hasKilled = true
				}
				f.killVar(&killedPre, obj)
			}
		}
		if hasKilled {
			f.cond(targetArg, killedPre, emit, nil)
		}
	}
	applyPostToBranch := func(branch *flowState) {
		if !branch.reachable {
			return
		}
		branchMut := make(map[types.Object]bool)
		f.evalUnsequencedExprs(postArgs, branch, false, branchMut)
		if !branch.reachable {
			return
		}
		f.revokeTestifyPostArgRefinements(branch, preCond, targetArg, branchMut)
	}
	applyPostToBranch(&whenTrue)
	applyPostToBranch(&whenFalse)
	return whenTrue, whenFalse
}

func (f *funcFlow) evalTestifyValueCall(call *ast.CallExpr, kind testifyGuardKind, targetArg ast.Expr, in flowState, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
	if _, _, found := f.splitTestifyTargetArg(call, targetArg); !found {
		cur := in.clone()
		f.evalExpr(call, &cur, emit, recorded)
		return cur, cur.clone()
	}
	// Evaluate callee and ALL arguments (pre-target, target, and trailing
	// message args) ONCE on the pre-refinement state following Go's real
	// argument evaluation order, skipping target/link refinement if any
	// argument may mutate the target variable.
	cur := in.clone()
	argMut := make(map[types.Object]bool)
	f.evalCallCalleeAndArgs(call, call.Args, &cur, emit, argMut)
	if recorded != nil {
		for obj := range argMut {
			recorded[obj] = true
		}
	}
	if !cur.reachable {
		return flowState{}, flowState{}
	}
	whenTrue, whenFalse := cur.clone(), cur.clone()
	switch kind {
	case testifyRequireNotNil, testifyAssertNotNil:
		if id := baseIdentOf(targetArg); id != nil && isPointerIdent(f.info, id) {
			if obj := f.info.ObjectOf(id); obj != nil {
				if pid, ok := f.paths.lookupVar(obj); ok {
					if !f.suppressPriorNilCheck {
						whenTrue.priorNilCheck.set(pid)
						whenFalse.priorNilCheck.set(pid)
					}
					if !argMut[obj] {
						whenTrue.setProvenNonNil(pid)
						whenFalse.revokeAndMarkKnownNil(pid)
					}
				}
			}
		}
	case testifyRequireNil, testifyAssertNil:
		if id := baseIdentOf(targetArg); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil {
				if isPointerIdent(f.info, id) {
					if pid, ok := f.paths.lookupVar(obj); ok {
						if !f.suppressPriorNilCheck {
							whenTrue.priorNilCheck.set(pid)
							whenFalse.priorNilCheck.set(pid)
						}
						if !argMut[obj] {
							whenFalse.setProvenNonNil(pid)
							whenTrue.revokeAndMarkKnownNil(pid)
						}
					}
				}
				if !argMut[obj] {
					whenTrue.promoteErrLink(obj)
				}
			}
		}
	case testifyRequireNoError, testifyAssertNoError:
		if id := baseIdentOf(targetArg); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil && !argMut[obj] {
				whenTrue.promoteErrLink(obj)
			}
		}
	}
	return whenTrue, whenFalse
}

func (f *funcFlow) revokeTestifyPostArgRefinements(branch *flowState, preCond flowState, targetArg ast.Expr, mut map[types.Object]bool) {
	if !branch.reachable || len(mut) == 0 {
		return
	}
	revokeMap := func(m map[types.Object]bitSet, obj types.Object, proven bool) {
		if bs, ok := m[obj]; ok {
			bs.forEach(func(pid pathID) {
				if !preCond.nonNil.has(pid) {
					if proven {
						branch.nonNil.clear(pid)
						branch.policyTrusted.clear(pid)
					} else {
						branch.revokePolicyTrusted(pid)
					}
				}
			})
		}
	}
	for obj := range mut {
		revokeMap(preCond.errLinks, obj, false)
		revokeMap(preCond.okLinks, obj, false)
		revokeMap(preCond.falseOkLinks, obj, false)
		revokeMap(preCond.provenOkLinks, obj, true)
		revokeMap(preCond.provenFalseOkLinks, obj, true)
	}
	// If targetArg is unsequenced with postArgs and refines a pointer via
	// pointer equality `p == q` / `p != q` where one side was mutated by
	// postArgs, revoke any newly gained nonNil on the other side.
	if targetArg != nil && !f.exprHasSequencedOp(targetArg) {
		ast.Inspect(targetArg, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			bin, ok := n.(*ast.BinaryExpr)
			if !ok || (bin.Op != token.EQL && bin.Op != token.NEQ) {
				return true
			}
			lhsID, rhsID := unwrapPtrIdent(f.info, bin.X), unwrapPtrIdent(f.info, bin.Y)
			if lhsID == nil || rhsID == nil {
				return true
			}
			lhsObj, rhsObj := f.info.ObjectOf(lhsID), f.info.ObjectOf(rhsID)
			if lhsObj == nil || rhsObj == nil {
				return true
			}
			revokeIfNew := func(obj types.Object) {
				if pid, ok := f.paths.lookupVar(obj); ok && !preCond.nonNil.has(pid) {
					branch.nonNil.clear(pid)
					branch.policyTrusted.clear(pid)
				}
			}
			if mut[rhsObj] {
				revokeIfNew(lhsObj)
			}
			if mut[lhsObj] {
				revokeIfNew(rhsObj)
			}
			return true
		})
	}
}

func (f *funcFlow) transferAssign(s *ast.AssignStmt, in flowState, emit bool) flowState {
	out := in.clone()
	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		exprs := make([]ast.Expr, 0, len(s.Lhs)+len(s.Rhs))
		exprs = append(exprs, s.Lhs...)
		exprs = append(exprs, s.Rhs...)
		f.evalUnsequencedExprs(exprs, &out, emit, nil)
		return out
	}

	f.transferAssignValues(s.Lhs, s.Rhs, &out, emit)
	return out
}

func (f *funcFlow) transferValueSpec(spec *ast.ValueSpec, in flowState, emit bool) flowState {
	out := in.clone()
	lhs := make([]ast.Expr, len(spec.Names))
	for i, name := range spec.Names {
		lhs[i] = name
	}
	f.transferAssignValues(lhs, spec.Values, &out, emit)
	return out
}

func (f *funcFlow) isRefinableBoolAssignSlot(lhs, rhs ast.Expr) bool {
	if !canRefineBoolExpr(rhs) {
		return false
	}
	id := baseIdentOf(lhs)
	if id == nil || id.Name == "_" {
		return false
	}
	lhsObj := f.info.ObjectOf(id)
	if lhsObj == nil {
		return false
	}
	return isBoolType(lhsObj.Type())
}

func (f *funcFlow) transferAssignValues(lhs, rhs []ast.Expr, out *flowState, emit bool) {
	lhsEffects := make(map[types.Object]bool)
	rhsEffects := make([]map[types.Object]bool, len(rhs))

	var boolOutcomes []boolOutcomeFacts
	var boolPreSlots []flowState
	var hasBoolOutcome []bool
	if len(lhs) == len(rhs) {
		boolOutcomes = make([]boolOutcomeFacts, len(rhs))
		boolPreSlots = make([]flowState, len(rhs))
		hasBoolOutcome = make([]bool, len(rhs))
	}

	evalLHS := func() {
		for _, l := range lhs {
			if !out.reachable {
				return
			}
			f.evalExpr(l, out, emit, lhsEffects)
		}
	}
	evalRHS := func() {
		for i, r := range rhs {
			if !out.reachable {
				return
			}
			slot := make(map[types.Object]bool)
			rhsEffects[i] = slot
			if len(lhs) == len(rhs) && f.isRefinableBoolAssignSlot(lhs[i], r) {
				preSlot := out.clone()
				tState, fState := f.cond(r, *out, emit, slot)
				boolOutcomes[i] = diffBoolOutcomeFacts(preSlot, tState, fState)
				boolPreSlots[i] = preSlot
				hasBoolOutcome[i] = true
				*out = meetFlowState(tState, fState)
				f.restoreUnmutatedPolicyTrusted(preSlot, out, slot)
			} else {
				f.evalExpr(r, out, emit, slot)
			}
		}
	}

	if !f.anyExprHasRealCall(lhs) && !f.anyExprHasRealCall(rhs) {
		evalRHS()
		evalLHS()
	} else {
		f.evalAssignOperandsPhased(lhs, rhs, out, emit, lhsEffects, rhsEffects, boolOutcomes, boolPreSlots, hasBoolOutcome)
	}
	if !out.reachable {
		return
	}

	allEffects := make(map[types.Object]bool, len(lhsEffects))
	for obj := range lhsEffects {
		allEffects[obj] = true
	}
	for _, slot := range rhsEffects {
		for obj := range slot {
			allEffects[obj] = true
		}
	}

	// Collect strongly overwritten holder prefixes and materialize/detach any
	// incoming alias edges before snapshotting RHS holders so snapshots do not
	// carry stale edges into rebound keys.
	var clearedPrefixes []holderKey
	for _, l := range lhs {
		if id := baseIdentOf(l); id != nil && id.Name != "_" {
			if obj := f.info.ObjectOf(id); obj != nil {
				clearedPrefixes = append(clearedPrefixes, holderKey{root: obj})
			}
			continue
		}
		if key, exact, _, ok := f.holderPathOf(l); ok && exact {
			clearedPrefixes = append(clearedPrefixes, key)
		}
	}
	f.materializeAndDetachIncomingAliases(out, clearedPrefixes)

	preAssign := out.clone()
	rhsSnaps := make([]holderSubtree, len(rhs))
	for i, r := range rhs {
		rhsSnaps[i] = f.snapshotExprHolders(r, *out, clearedPrefixes)
	}

	lhsKilled := make(map[types.Object]bool, len(lhs))
	for i, l := range lhs {
		if id := baseIdentOf(l); id != nil && id.Name != "_" {
			if obj := f.info.ObjectOf(id); obj != nil {
				f.killVar(out, obj)
				out.deleteHolderSubtree(holderKey{root: obj})
				out.deleteAddrSubtree(holderKey{root: obj})
				out.deleteHolderAliasSubtree(holderKey{root: obj})
				lhsKilled[obj] = true
			}
			continue
		}
		if key, exact, _, ok := f.holderPathOf(l); ok && exact {
			out.deleteHolderSubtree(key)
			out.deleteAddrSubtree(key)
			out.deleteHolderAliasSubtree(key)
		}
		if _, isStar := unwrapParen(l).(*ast.StarExpr); isStar {
			var rhsExpr ast.Expr
			if len(lhs) == len(rhs) {
				rhsExpr = rhs[i]
			}
			f.killIndirectWriteWithAddrState(l, rhsExpr, preAssign, out, lhsKilled)
		}
	}

	if len(rhs) == 0 {
		for _, l := range lhs {
			if id := baseIdentOf(l); id != nil && id.Name != "_" {
				if pid, ok := f.paths.lookupVar(f.info.ObjectOf(id)); ok {
					out.knownNil.set(pid)
				}
			}
		}
		return
	}
	if len(lhs) == len(rhs) {
		for i := range lhs {
			f.applySingleAssign(
				lhs[i],
				rhs[i],
				preAssign,
				lhsKilled,
				lhsEffects,
				rhsEffects,
				allEffects,
				clearedPrefixes,
				i,
				rhsSnaps[i],
				hasBoolOutcome[i],
				boolOutcomes[i],
				boolPreSlots[i],
				out,
			)
		}
		return
	}
	if len(lhs) >= 2 && len(rhs) == 1 {
		f.applyMultiAssign(lhs, rhs[0], rhsSnaps[0], clearedPrefixes, out)
	}
}

func (f *funcFlow) evalAssignOperandsPhased(
	lhs, rhs []ast.Expr,
	out *flowState,
	emit bool,
	lhsEffects map[types.Object]bool,
	rhsEffects []map[types.Object]bool,
	boolOutcomes []boolOutcomeFacts,
	boolPreSlots []flowState,
	hasBoolOutcome []bool,
) {
	boolInPhase1 := make([]bool, len(rhs))
	if len(lhs) == len(rhs) {
		for i, r := range rhs {
			if f.isRefinableBoolAssignSlot(lhs[i], r) && f.isSequencedCondExpr(r) {
				boolInPhase1[i] = true
			}
		}
	}

	prePhase1NonNil := out.nonNil.clone()
	var lastKillIdx map[pathID]int
	var firstInitIdx map[pathID]int
	recordPhase1 := func(beforeNonNil bitSet, slotMut map[types.Object]bool, idx int) {
		for obj := range slotMut {
			pid, ok := f.paths.lookupVar(obj)
			if !ok {
				continue
			}
			if !out.nonNil.has(pid) {
				if lastKillIdx == nil {
					lastKillIdx = make(map[pathID]int)
				}
				lastKillIdx[pid] = idx
			} else if !prePhase1NonNil.has(pid) && !beforeNonNil.has(pid) {
				if firstInitIdx == nil {
					firstInitIdx = make(map[pathID]int)
				}
				if _, seen := firstInitIdx[pid]; !seen {
					firstInitIdx[pid] = idx
				}
			}
		}
	}

	// Phase 1: run sequenced ops across LHS then RHS in left-to-right order.
	for i, l := range lhs {
		if !out.reachable {
			return
		}
		beforeP1 := out.nonNil.clone()
		slotMut := make(map[types.Object]bool)
		f.evalSequencedOps(l, out, emit, slotMut)
		for obj := range slotMut {
			lhsEffects[obj] = true
		}
		recordPhase1(beforeP1, slotMut, i)
	}
	for i, r := range rhs {
		if !out.reachable {
			return
		}
		beforeP1 := out.nonNil.clone()
		slot := make(map[types.Object]bool)
		rhsEffects[i] = slot
		if boolInPhase1[i] {
			preSlot := out.clone()
			tState, fState := f.cond(r, *out, emit, slot)
			boolOutcomes[i] = diffBoolOutcomeFacts(preSlot, tState, fState)
			boolPreSlots[i] = preSlot
			hasBoolOutcome[i] = true
			*out = meetFlowState(tState, fState)
			f.restoreUnmutatedPolicyTrusted(preSlot, out, slot)
		} else {
			f.evalSequencedOps(r, out, emit, slot)
		}
		recordPhase1(beforeP1, slot, len(lhs)+i)
	}
	if !out.reachable {
		return
	}

	// Phase 2: check remaining unsequenced dereferences across RHS then LHS.
	postPhase1NonNil := out.nonNil.clone()
	var provedAtIdx map[pathID]int
	runPhase2Slot := func(idx int, run func()) {
		hiddenNN, hiddenPT := hideLaterPhase1Inits(out, firstInitIdx, idx)
		beforeNonNil := out.nonNil.clone()
		run()
		if len(lastKillIdx) > 0 && out.reachable {
			added := out.nonNil.clone()
			added.andNot(beforeNonNil)
			added.andNot(hiddenNN)
			if !added.isEmpty() {
				if provedAtIdx == nil {
					provedAtIdx = make(map[pathID]int)
				}
				added.forEach(func(pid pathID) {
					provedAtIdx[pid] = idx
				})
			}
		}
		restoreHiddenPhase1Inits(out, hiddenNN, hiddenPT)
	}

	for i, r := range rhs {
		if !out.reachable {
			return
		}
		if boolInPhase1[i] {
			continue
		}
		slot := rhsEffects[i]
		runPhase2Slot(len(lhs)+i, func() {
			if len(lhs) == len(rhs) && f.isRefinableBoolAssignSlot(lhs[i], r) {
				if !f.exprHasSequencedOp(r) {
					preSlot := out.clone()
					tState, fState := f.cond(r, *out, emit, slot)
					boolOutcomes[i] = diffBoolOutcomeFacts(preSlot, tState, fState)
					boolPreSlots[i] = preSlot
					hasBoolOutcome[i] = true
					*out = meetFlowState(tState, fState)
					f.restoreUnmutatedPolicyTrusted(preSlot, out, slot)
				} else {
					f.evalRemainingOps(r, out, emit, slot)
					if out.reachable {
						if bin, ok := unwrapParen(r).(*ast.BinaryExpr); ok && (bin.Op == token.EQL || bin.Op == token.NEQ) {
							preSlot := out.clone()
							tState, fState := f.condEq(bin.X, bin.Y, bin.Op, *out)
							boolOutcomes[i] = diffBoolOutcomeFacts(preSlot, tState, fState)
							boolPreSlots[i] = preSlot
							hasBoolOutcome[i] = true
						}
					}
				}
			} else {
				f.evalRemainingOps(r, out, emit, slot)
			}
		})
	}
	for i, l := range lhs {
		if !out.reachable {
			return
		}
		runPhase2Slot(len(lhs)+len(rhs)+i, func() {
			f.evalRemainingOps(l, out, emit, lhsEffects)
		})
	}
	revertKilledPhase2NonNil(out, postPhase1NonNil, lastKillIdx, provedAtIdx)
}

func (f *funcFlow) killIndirectWrite(lhs, rhs ast.Expr, state *flowState, killed map[types.Object]bool) {
	f.killIndirectWriteWithAddrState(lhs, rhs, *state, state, killed)
}

func (f *funcFlow) killIndirectWriteWithAddrState(lhs, rhs ast.Expr, addrState flowState, state *flowState, killed map[types.Object]bool) {
	if len(f.addrTakenObjs) == 0 {
		return
	}
	star, ok := unwrapParen(lhs).(*ast.StarExpr)
	if !ok {
		return
	}
	elemType := f.info.TypeOf(star)
	if elemType == nil {
		return
	}
	guaranteedNonNil := rhs != nil && isGuaranteedNonNilExpr(f.info, rhs)
	var rhsTaint holderTaint
	var rhsAddrs bitSet
	if f.canHoldClosure(elemType) && rhs != nil {
		rhsTaint = f.exprTaint(rhs, addrState)
	}
	if f.canHoldAddr(elemType) {
		if rhs != nil {
			rhsAddrs = f.exprAddrHolders(rhs, addrState)
		} else {
			rhsAddrs.set(f.unknownAddrID())
		}
	}
	killOne := func(obj types.Object) {
		if obj == nil || obj == unknownAddrVar || !sameUnderlyingType(obj.Type(), elemType) {
			return
		}
		if !rhsTaint.isEmpty() && f.canHoldClosure(obj.Type()) {
			state.addHolderTaint(holderKey{root: obj}, rhsTaint)
		}
		if !rhsAddrs.isEmpty() && f.canHoldAddr(obj.Type()) {
			state.addAddrHolders(holderKey{root: obj}, rhsAddrs)
		}
		if isPointerType(obj.Type()) && guaranteedNonNil {
			// Assigning a guaranteed non-nil pointer (e.g. *pp = &S{}) cannot
			// turn a non-nil pointer into nil, but it can turn a previously nil
			// pointer into non-nil: clear knownNil and stale links without
			// setting nonNil, plus any companion errLinks keyed by obj.
			if f.recordedMut != nil {
				f.recordedMut[obj] = true
			}
			if killed != nil {
				killed[obj] = true
			}
			if pid, ok := f.paths.lookupVar(obj); ok {
				state.clearKnownNilOnPossibleNonNilWrite(pid)
			}
			delete(state.errLinks, obj)
			return
		}
		f.killVar(state, obj)
		if killed != nil {
			killed[obj] = true
		}
	}
	if !addrState.reachable || exprHasDirectUnsafePointer(f.info, star.X) {
		for _, obj := range f.addrTakenObjs {
			killOne(obj)
		}
		return
	}
	held := f.exprAddrHolders(star.X, addrState)
	if f.hasUnknownAddr(held) {
		for _, obj := range f.addrTakenObjs {
			killOne(obj)
		}
		return
	}
	held.forEach(func(id pathID) {
		killOne(f.mutVars.objOf(id))
	})
}

func (f *funcFlow) applySingleAssign(
	lhs, rhs ast.Expr,
	in flowState,
	lhsKilled, lhsEffects map[types.Object]bool,
	rhsEffects []map[types.Object]bool,
	allEffects map[types.Object]bool,
	clearedPrefixes []holderKey,
	slot int,
	rhsSnap holderSubtree,
	hasBoolOutcome bool,
	facts boolOutcomeFacts,
	boolPreSlot flowState,
	out *flowState,
) {
	id := baseIdentOf(lhs)
	if id == nil {
		if _, isStar := unwrapParen(lhs).(*ast.StarExpr); isStar {
			f.killIndirectWriteWithAddrState(lhs, rhs, in, out, nil)
		}
		f.applyHolderSubtree(lhs, rhsSnap, out)
		f.linkRefHolderAlias(lhs, rhs, clearedPrefixes, out)
		return
	}
	if id.Name == "_" {
		return
	}
	lhsObj := f.info.ObjectOf(id)
	if lhsObj == nil {
		return
	}

	// Clear any facts written by an earlier duplicate LHS slot (e.g. p, p = &S{}, nil).
	f.killVar(out, lhsObj)
	f.applyHolderSubtree(lhs, rhsSnap, out)
	f.linkRefHolderAlias(lhs, rhs, clearedPrefixes, out)

	if lhsPID, ok := f.paths.lookupVar(lhsObj); ok {
		f.applyPointerAssign(lhsPID, rhs, in, lhsKilled, allEffects, out)
		return
	}

	// Differential ok-link, falseOk-link, and nil-link transfer: only link facts
	// that actually distinguish the true/false outcomes (not already-invariant
	// facts that hold on both branches), tracking proven vs policy-trusted links
	// and nil-edge revocations separately.
	if hasBoolOutcome {
		clearDirect := func(objs map[types.Object]bool) {
			f.clearObjectsFromBitSet(&facts.okNonNil, objs)
			f.clearObjectsFromBitSet(&facts.okProven, objs)
			f.clearObjectsFromBitSet(&facts.falseNonNil, objs)
			f.clearObjectsFromBitSet(&facts.falseProven, objs)
			f.clearObjectsFromBitSet(&facts.trueNil, objs)
			f.clearObjectsFromBitSet(&facts.falseNil, objs)
		}
		clearWithLinks := func(objs map[types.Object]bool) {
			clearDirect(objs)
			clearMap := func(m map[types.Object]bitSet, obj types.Object) {
				if bs, ok := m[obj]; ok {
					facts.okNonNil.andNot(bs)
					facts.okProven.andNot(bs)
					facts.falseNonNil.andNot(bs)
					facts.falseProven.andNot(bs)
					facts.trueNil.andNot(bs)
					facts.falseNil.andNot(bs)
				}
			}
			for obj := range objs {
				clearMap(boolPreSlot.errLinks, obj)
				clearMap(boolPreSlot.okLinks, obj)
				clearMap(boolPreSlot.falseOkLinks, obj)
				clearMap(boolPreSlot.provenOkLinks, obj)
				clearMap(boolPreSlot.provenFalseOkLinks, obj)
				clearMap(boolPreSlot.trueNilLinks, obj)
				clearMap(boolPreSlot.falseNilLinks, obj)
			}
		}
		clearDirect(lhsKilled)
		clearWithLinks(lhsEffects)
		for j, taken := range rhsEffects {
			if j != slot {
				clearWithLinks(taken)
			}
		}
		out.setOkLinkSet(lhsObj, facts.okNonNil)
		out.setProvenOkLinkSet(lhsObj, facts.okProven)
		out.setFalseOkLinkSet(lhsObj, facts.falseNonNil)
		out.setProvenFalseOkLinkSet(lhsObj, facts.falseProven)
		out.setTrueNilLinkSet(lhsObj, facts.trueNil)
		out.setFalseNilLinkSet(lhsObj, facts.falseNil)
	}
}

type boolOutcomeFacts struct {
	okNonNil    bitSet
	okProven    bitSet
	falseNonNil bitSet
	falseProven bitSet
	trueNil     bitSet
	falseNil    bitSet
}

func diffBoolOutcomeFacts(in, t, fState flowState) boolOutcomeFacts {
	var out boolOutcomeFacts
	tProven := t.provenNonNil()
	fProven := fState.provenNonNil()
	switch {
	case t.reachable && fState.reachable:
		out.okNonNil = t.nonNil.clone()
		out.okNonNil.andNot(fState.nonNil)
		out.okProven = tProven.clone()
		out.okProven.andNot(fProven)

		out.falseNonNil = fState.nonNil.clone()
		out.falseNonNil.andNot(t.nonNil)
		out.falseProven = fProven.clone()
		out.falseProven.andNot(tProven)

		out.trueNil = t.knownNil.clone()
		out.trueNil.andNot(fState.knownNil)
		out.falseNil = fState.knownNil.clone()
		out.falseNil.andNot(t.knownNil)
	case t.reachable:
		out.okNonNil = t.nonNil.clone()
		out.okNonNil.andNot(in.nonNil)
		out.okProven = tProven.clone()
		out.okProven.andNot(in.provenNonNil())
		out.trueNil = t.knownNil.clone()
		out.trueNil.andNot(in.knownNil)
	case fState.reachable:
		out.falseNonNil = fState.nonNil.clone()
		out.falseNonNil.andNot(in.nonNil)
		out.falseProven = fProven.clone()
		out.falseProven.andNot(in.provenNonNil())
		out.falseNil = fState.knownNil.clone()
		out.falseNil.andNot(in.knownNil)
	}
	return out
}

func (f *funcFlow) restoreUnmutatedPolicyTrusted(pre flowState, out *flowState, mutated map[types.Object]bool) {
	if !out.reachable || pre.policyTrusted.isEmpty() {
		return
	}
	pre.policyTrusted.forEach(func(pid pathID) {
		if out.nonNil.has(pid) || out.knownNil.has(pid) {
			return
		}
		if obj := f.paths.objOf(pid); obj != nil && mutated[obj] {
			return
		}
		out.setPolicyTrustedNonNil(pid)
	})
}

func (f *funcFlow) clearObjectsFromBitSet(bs *bitSet, objs map[types.Object]bool) {
	for obj := range objs {
		if pid, ok := f.paths.lookupVar(obj); ok {
			bs.clear(pid)
		}
	}
}

func (f *funcFlow) applyPointerAssign(lhsPID pathID, rhs ast.Expr, in flowState, lhsKilled, allEffects map[types.Object]bool, out *flowState) {
	if isGuaranteedNonNilExpr(f.info, rhs) {
		out.setProvenNonNil(lhsPID)
		return
	}
	if isNilExpr(f.info, rhs) {
		out.knownNil.set(lhsPID)
		return
	}
	srcID := unwrapPtrIdent(f.info, rhs)
	if srcID == nil {
		return
	}
	srcObj := f.info.ObjectOf(srcID)
	if srcObj == nil || allEffects[srcObj] {
		return
	}
	srcPID, ok := f.paths.lookupVar(srcObj)
	if !ok {
		return
	}
	if in.nonNil.has(srcPID) && !in.policyTrusted.has(srcPID) {
		out.setProvenNonNil(lhsPID)
		return
	}
	if in.nonNil.has(srcPID) {
		out.setPolicyTrustedNonNil(lhsPID)
	} else if in.knownNil.has(srcPID) {
		out.knownNil.set(lhsPID)
	}
	copyLinksForVar(in.errLinks, &out.errLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.okLinks, &out.okLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.falseOkLinks, &out.falseOkLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.provenOkLinks, &out.provenOkLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.provenFalseOkLinks, &out.provenFalseOkLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.trueNilLinks, &out.trueNilLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.falseNilLinks, &out.falseNilLinks, srcPID, lhsPID, lhsKilled, allEffects)
}

func copyLinksForVar(src map[types.Object]bitSet, dst *map[types.Object]bitSet, srcPID, dstPID pathID, lhsKilled, allEffects map[types.Object]bool) {
	for keyObj, bs := range src {
		if !lhsKilled[keyObj] && !allEffects[keyObj] && bs.has(srcPID) {
			if *dst == nil {
				*dst = make(map[types.Object]bitSet)
			}
			cur := (*dst)[keyObj]
			cur.set(dstPID)
			(*dst)[keyObj] = cur
		}
	}
}

func (f *funcFlow) applyMultiAssign(lhs []ast.Expr, rhs ast.Expr, rhsSnap holderSubtree, clearedPrefixes []holderKey, out *flowState) {
	unwrapped := unwrapParen(rhs)
	if _, isTA := unwrapped.(*ast.TypeAssertExpr); isTA && len(lhs) == 2 {
		f.applyHolderSubtree(lhs[0], rhsSnap, out)
		f.linkRefHolderAlias(lhs[0], rhs, clearedPrefixes, out)
		if !f.cfg.Strict {
			f.linkOkTarget(lhs[0], lhs[1], out)
		}
		return
	}

	rhsTaint := rhsSnap.flatTaint()
	rhsAddrs := rhsSnap.flatAddrs()
	if !rhsTaint.isEmpty() {
		for _, l := range lhs {
			f.propagateHolderTaint(l, rhsTaint, out)
		}
	}
	if !rhsAddrs.isEmpty() {
		for _, l := range lhs {
			f.propagateAddrHolders(l, rhsAddrs, out)
		}
	}

	switch r := unwrapped.(type) {
	case *ast.CallExpr:
		if len(lhs) == 2 && isErrorsAsTypeCall(f.info, r) {
			f.linkOkTarget(lhs[0], lhs[1], out)
			return
		}
		f.linkErrorReturn(lhs, r, out)

	case *ast.IndexExpr:
		if len(lhs) == 2 && !f.cfg.Strict {
			f.linkOkTarget(lhs[0], lhs[1], out)
		}
	}
}

func (f *funcFlow) linkErrorReturn(lhs []ast.Expr, call *ast.CallExpr, out *flowState) {
	errID := baseIdentOf(lhs[len(lhs)-1])
	if errID == nil || errID.Name == "_" {
		return
	}
	tuple, ok := f.info.TypeOf(call).(*types.Tuple)
	if !ok || tuple.Len() != len(lhs) {
		return
	}
	if !implementsError(tuple.At(tuple.Len() - 1).Type()) {
		return
	}
	errObj := f.info.ObjectOf(errID)
	if errObj == nil {
		return
	}
	for i := range len(lhs) - 1 {
		id := baseIdentOf(lhs[i])
		if id == nil || id.Name == "_" {
			continue
		}
		obj := f.info.ObjectOf(id)
		if obj == nil || obj == errObj {
			continue
		}
		if pid, found := f.paths.lookupVar(obj); found {
			out.addErrLink(errObj, pid)
		}
	}
}

func (f *funcFlow) linkOkTarget(valExpr, okExpr ast.Expr, out *flowState) {
	okID := baseIdentOf(okExpr)
	if okID == nil || okID.Name == "_" {
		return
	}
	okObj := f.info.ObjectOf(okID)
	if okObj == nil {
		return
	}
	valID := baseIdentOf(valExpr)
	if valID == nil || valID.Name == "_" {
		return
	}
	if pid, found := f.paths.lookupVar(f.info.ObjectOf(valID)); found {
		out.addOkLink(okObj, pid)
	}
}

func (f *funcFlow) killVar(state *flowState, obj types.Object) {
	if f.recordedMut != nil {
		f.recordedMut[obj] = true
	}
	if pid, ok := f.paths.lookupVar(obj); ok {
		state.nonNil.clear(pid)
		state.policyTrusted.clear(pid)
		state.knownNil.clear(pid)
		state.maskedPriorCheck.clear(pid)
		clearBitInLinkMap(state.errLinks, pid)
		clearBitInLinkMap(state.okLinks, pid)
		clearBitInLinkMap(state.falseOkLinks, pid)
		clearBitInLinkMap(state.provenOkLinks, pid)
		clearBitInLinkMap(state.provenFalseOkLinks, pid)
		clearBitInLinkMap(state.trueNilLinks, pid)
		clearBitInLinkMap(state.falseNilLinks, pid)
	}
	delete(state.errLinks, obj)
	delete(state.okLinks, obj)
	delete(state.falseOkLinks, obj)
	delete(state.provenOkLinks, obj)
	delete(state.provenFalseOkLinks, obj)
	delete(state.trueNilLinks, obj)
	delete(state.falseNilLinks, obj)
}

// collectRealCallsInOrder collects real calls within expr in Go's post-order
// left-to-right evaluation order (inner calls before outer calls, left sibling
// before right sibling).
func (f *funcFlow) collectRealCallsInOrder(expr ast.Expr) []*ast.CallExpr {
	var calls []*ast.CallExpr
	var walk func(n ast.Node)
	walk = func(n ast.Node) {
		if n == nil {
			return
		}
		ast.Inspect(n, func(cur ast.Node) bool {
			if cur == nil {
				return false
			}
			switch x := cur.(type) {
			case *ast.FuncLit:
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				walk(x.Fun)
				for _, arg := range x.Args {
					walk(arg)
				}
				if isRealCall(f.info, x) {
					calls = append(calls, x)
				}
				return false
			}
			return true
		})
	}
	walk(expr)
	return calls
}

// applySingleCallSideEffects commits the side effects of a single real call
// (direct IIFE exit-state adoption, receiver tainting, address-holder kills,
// and closure kills/writes) once in place on state.
func (f *funcFlow) applySingleCallSideEffects(call *ast.CallExpr, state *flowState, recorded map[types.Object]bool) {
	if call == nil || !state.reachable {
		return
	}
	if !isRealCall(f.info, call) {
		f.propagateCopyTaint(call, state)
		return
	}
	if lit, ok := unwrapParen(call.Fun).(*ast.FuncLit); ok && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) && f.iifeDepth < 4 {
		if f.applyDirectIIFE(call, lit, state, recorded) {
			return
		}
	}
	f.taintMethodReceiver(call, state)
	f.killCallAddrEffects(call, state, recorded)
	f.applyInvokedTaint(f.callTaint(call, *state), state, recorded)
}

func (f *funcFlow) getIIFEEntry(lit *ast.FuncLit) *iifeCacheEntry {
	if lit == nil || lit.Body == nil {
		return nil
	}
	if f.iifeCache == nil {
		f.iifeCache = make(map[*ast.FuncLit]*iifeCacheEntry)
	}
	if cached, ok := f.iifeCache[lit]; ok {
		return cached
	}

	localDefs := make(map[types.Object]bool)
	var deferStmts []*ast.DeferStmt
	var mayRecoverDefers map[*ast.DeferStmt]bool
	var explicitRecoverDefers map[*ast.DeferStmt]bool
	ast.Inspect(lit, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if nested, ok := n.(*ast.FuncLit); ok && nested != lit {
			if !f.inCgoFile || !isCgoSynthesizedFuncLit(nested) {
				return false
			}
		}
		if implObj := f.info.Implicits[n]; implObj != nil {
			localDefs[implObj] = true
		}
		switch x := n.(type) {
		case *ast.Ident:
			if defObj := f.info.Defs[x]; defObj != nil {
				localDefs[defObj] = true
			}
		case *ast.DeferStmt:
			if x.Call != nil {
				deferStmts = append(deferStmts, x)
			}
		}
		return true
	})

	sub := &funcFlow{
		pass:                  f.pass,
		info:                  f.info,
		cfg:                   f.cfg,
		noLint:                f.noLint,
		fileIndex:             f.fileIndex,
		inCgoFile:             f.inCgoFile,
		paths:                 newPathTable(),
		mutVars:               newPathTable(),
		refKeys:               newHolderKeyTable(),
		starKeys:              newStarWriteTable(),
		hasNilCheck:           make(map[types.Object]bool),
		errorsAsAddrExprs:     make(map[*ast.UnaryExpr]bool),
		addrTakenSet:          make(map[types.Object]bool),
		caseToSwitch:          make(map[*ast.CaseClause]*ast.SwitchStmt),
		caseToTypeSwitch:      make(map[*ast.CaseClause]*ast.TypeSwitchStmt),
		assignToTypeSwitch:    make(map[ast.Stmt]*ast.TypeSwitchStmt),
		switchTagMutatedExpr:  make(map[ast.Expr]bool),
		selectComms:           make(map[ast.Stmt]bool),
		rangeKeyVal:           make(map[ast.Expr]bool),
		guaranteedForStmts:    make(map[*ast.ForStmt]bool),
		guaranteedRangeStmts:  make(map[*ast.RangeStmt]bool),
		localDefs:             make(map[types.Object]bool),
		usedVars:              make(map[types.Object]bool),
		closureMutates:        make(map[*ast.FuncLit]bitSet),
		closureNonNilWrites:   make(map[*ast.FuncLit]bitSet),
		closureRefs:           make(map[*ast.FuncLit]bitSet),
		closureRetRefs:        make(map[*ast.FuncLit]bitSet),
		closureStarWrites:     make(map[*ast.FuncLit]bitSet),
		closureWrites:         make(map[*ast.FuncLit]closureWriteMap),
		closureReturns:        make(map[*ast.FuncLit]holderTaint),
		closureReturnAddrs:    make(map[*ast.FuncLit]bitSet),
		closureReturnAddrRefs: make(map[*ast.FuncLit]bitSet),
		closureTypeCache:      f.closureTypeCache,
		addrTypeCache:         f.addrTypeCache,
		mutableAddrTypeCache:  f.mutableAddrTypeCache,
		typeCaches:            f.typeCaches,
		iifeDepth:             f.iifeDepth + 1,
		emitted:               make(map[emittedKey]bool),
		emittedPluginLine:     make(map[emittedLineKey]bool),
	}
	for _, obj := range f.addrTakenObjs {
		sub.recordAddrTakenObj(obj)
	}
	for obj := range f.recoverVars {
		sub.markRecoverVar(obj)
	}
	sub.prescan(lit.Body)
	for _, ds := range deferStmts {
		if sub.deferCallMayRecover(ds.Call) {
			if mayRecoverDefers == nil {
				mayRecoverDefers = make(map[*ast.DeferStmt]bool)
			}
			mayRecoverDefers[ds] = true
		}
		if sub.deferHasExplicitRecover(ds.Call) {
			if explicitRecoverDefers == nil {
				explicitRecoverDefers = make(map[*ast.DeferStmt]bool)
			}
			explicitRecoverDefers[ds] = true
		}
	}
	for _, obj := range f.paths.objs {
		sub.paths.internVar(obj)
	}
	if len(sub.taggedSwitches) > 0 || len(sub.directFuncLits) > 0 || len(deferStmts) > 0 {
		sub.mayFlowTaint, _ = sub.computeFlowInsensitiveHolders(lit.Body, &enclosingKillSummary{
			mutVars:            f.mutVars,
			refKeys:            f.refKeys,
			starKeys:           f.starKeys,
			addrTakenObjs:      f.addrTakenObjs,
			holderMutates:      f.mayFlowTaint.holderMutates,
			holderNonNilWrites: f.mayFlowTaint.holderNonNilWrites,
			holderRefs:         f.mayFlowTaint.holderRefs,
			holderRetRefs:      f.mayFlowTaint.holderRetRefs,
			holderStarWrites:   f.mayFlowTaint.holderStarWrites,
			holderWrites:       f.mayFlowTaint.holderWrites,
			holderReturns:      f.mayFlowTaint.holderReturns,
			addrHolders:        f.mayFlowTaint.addrHolders,
			holderAliases:      f.mayFlowTaint.holderAliases,
		})
		for _, sw := range sub.taggedSwitches {
			sub.prescanSwitchTagMutations(sw)
		}
	}

	g := cfg.New(lit.Body, func(call *ast.CallExpr) bool {
		return mayReturn(sub.info, call)
	})
	var rpo []*cfg.Block
	if g != nil && len(g.Blocks) > 0 {
		rpo = computeRPO(g)
	}
	entry := &iifeCacheEntry{
		sub:                   sub,
		g:                     g,
		rpo:                   rpo,
		localDefs:             localDefs,
		deferStmts:            deferStmts,
		mayRecoverDefers:      mayRecoverDefers,
		explicitRecoverDefers: explicitRecoverDefers,
	}
	f.iifeCache[lit] = entry
	return entry
}

type iifeDeferPlan struct {
	stmtIdx        map[*ast.DeferStmt]int
	deferBlock     []int
	deferNodeIdx   []int
	multiLoc       []bool
	blockDefers    [][]int
	reachableEdges [][]*cfg.Block
	mustIn         []bitSet
	mustOut        []bitSet
}

func computeIIFEDeferPlan(entry *iifeCacheEntry, inStates []flowState) *iifeDeferPlan {
	k := len(entry.deferStmts)
	if k == 0 {
		return nil
	}
	n := len(entry.g.Blocks)
	plan := &iifeDeferPlan{
		stmtIdx:        make(map[*ast.DeferStmt]int, k),
		deferBlock:     make([]int, k),
		deferNodeIdx:   make([]int, k),
		multiLoc:       make([]bool, k),
		blockDefers:    make([][]int, n),
		reachableEdges: make([][]*cfg.Block, n),
		mustIn:         make([]bitSet, n),
		mustOut:        make([]bitSet, n),
	}
	for i, ds := range entry.deferStmts {
		plan.stmtIdx[ds] = i
		plan.deferBlock[i] = -1
		plan.deferNodeIdx[i] = -1
	}

	var allDefers bitSet
	for i := range k {
		allDefers.set(pathID(i))
	}

	sub := entry.sub
	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		for i, node := range blk.Nodes {
			if ds, ok := node.(*ast.DeferStmt); ok {
				if idx, found := plan.stmtIdx[ds]; found {
					if plan.deferBlock[idx] >= 0 {
						plan.multiLoc[idx] = true
					} else {
						plan.deferBlock[idx] = int(blk.Index)
						plan.deferNodeIdx[idx] = i
					}
					plan.blockDefers[blk.Index] = append(plan.blockDefers[blk.Index], idx)
				}
			}
		}
		if len(blk.Succs) > 0 {
			outEdges := sub.transferBlock(blk, inStates[blk.Index], false)
			for i, succ := range blk.Succs {
				if !outEdges[i].reachable {
					continue
				}
				target := sub.resolveEdgeTarget(blk, succ)
				if inStates[target.Index].reachable {
					plan.reachableEdges[blk.Index] = append(plan.reachableEdges[blk.Index], target)
				}
			}
		}
	}

	entryIdx := entry.g.Blocks[0].Index
	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		if blk.Index != entryIdx {
			plan.mustIn[blk.Index] = allDefers.clone()
		}
	}
	initialized := make([]bool, n)
	initialized[entryIdx] = true

	for {
		changed := false
		for _, blk := range entry.rpo {
			if !inStates[blk.Index].reachable || !initialized[blk.Index] {
				continue
			}
			out := plan.mustIn[blk.Index].clone()
			for _, idx := range plan.blockDefers[blk.Index] {
				out.set(pathID(idx))
			}
			if !out.equal(plan.mustOut[blk.Index]) {
				plan.mustOut[blk.Index] = out
				changed = true
			}
			for _, target := range plan.reachableEdges[blk.Index] {
				tIdx := target.Index
				if !initialized[tIdx] {
					plan.mustIn[tIdx] = out.clone()
					initialized[tIdx] = true
					changed = true
				} else {
					next := plan.mustIn[tIdx].clone()
					next.intersect(out)
					if !next.equal(plan.mustIn[tIdx]) {
						plan.mustIn[tIdx] = next
						changed = true
					}
				}
			}
		}
		if !changed {
			break
		}
	}
	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		out := plan.mustIn[blk.Index].clone()
		for _, idx := range plan.blockDefers[blk.Index] {
			out.set(pathID(idx))
		}
		plan.mustOut[blk.Index] = out
	}
	return plan
}

func (f *funcFlow) applyDirectIIFE(call *ast.CallExpr, lit *ast.FuncLit, state *flowState, recorded map[types.Object]bool) bool {
	return f.applyDirectIIFEWithArgState(call, lit, state, *state, recorded)
}

func (f *funcFlow) applyDirectIIFEWithArgState(call *ast.CallExpr, lit *ast.FuncLit, state *flowState, argState flowState, recorded map[types.Object]bool) bool {
	entry := f.getIIFEEntry(lit)
	if entry == nil || entry.g == nil || len(entry.rpo) == 0 {
		return false
	}
	sub := entry.sub
	if recorded != nil {
		sub.recordedMut = make(map[types.Object]bool)
		defer func() {
			sub.recordedMut = nil
		}()
	}
	subEntry := f.remapStateToSub(*state, sub)
	f.bindIIFEParams(call, lit, argState, sub, &subEntry)

	inStates := sub.solveFixpoint(entry.g, entry.rpo, subEntry)
	hasMayRecover := len(entry.mayRecoverDefers) > 0
	hasExplicitRecover := len(entry.explicitRecoverDefers) > 0
	var mayRecoverIn, explicitRecoverIn []bool
	if hasMayRecover || hasExplicitRecover {
		mayRecoverIn, explicitRecoverIn = computeIIFERecoverActive(entry, inStates)
	}
	if hasExplicitRecover {
		sub.trackPanicDerefs = true
		defer func() {
			sub.trackPanicDerefs = false
			sub.sawUnguardedDeref = false
		}()
	}

	deferPlan := computeIIFEDeferPlan(entry, inStates)
	var uncondDefers bitSet
	hasExitMust := false
	recordExitMust := func(must bitSet) {
		if deferPlan == nil {
			return
		}
		if !hasExitMust {
			uncondDefers = must.clone()
			hasExitMust = true
		} else {
			uncondDefers.intersect(must)
		}
	}

	var exit flowState
	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		if hasExplicitRecover {
			var blockMustIn bitSet
			if deferPlan != nil {
				blockMustIn = deferPlan.mustIn[blk.Index]
			}
			endState, mayActive, curMust := sub.collectIIFEBlockExits(
				blk,
				inStates[blk.Index],
				mayRecoverIn[blk.Index],
				explicitRecoverIn[blk.Index],
				entry,
				deferPlan,
				blockMustIn,
				recordExitMust,
				&exit,
			)
			if len(blk.Succs) == 0 && endState.reachable {
				if blk.Return() != nil || (mayActive && sub.isRecoverablePanicBlock(blk)) {
					exit = meetFlowState(exit, endState)
					recordExitMust(curMust)
				}
			}
			continue
		}
		if len(blk.Succs) != 0 {
			continue
		}
		if blk.Return() != nil {
			endState := sub.transferBlockEnd(blk, inStates[blk.Index])
			if endState.reachable {
				exit = meetFlowState(exit, endState)
				if deferPlan != nil {
					recordExitMust(deferPlan.mustOut[blk.Index])
				}
			}
			continue
		}
		if hasMayRecover && sub.isRecoverablePanicBlock(blk) {
			if mayRecoverIn[blk.Index] || blockHasRecoverDefer(blk, entry.mayRecoverDefers) {
				endState := sub.transferBlockEnd(blk, inStates[blk.Index])
				if endState.reachable {
					exit = meetFlowState(exit, endState)
					if deferPlan != nil {
						recordExitMust(deferPlan.mustOut[blk.Index])
					}
				}
			}
		}
	}
	if !exit.reachable {
		*state = flowState{}
		return true
	}
	if deferPlan != nil {
		sub.applyIIFEDefers(entry, inStates, deferPlan, uncondDefers, &exit, sub.recordedMut)
		if !exit.reachable {
			*state = flowState{}
			return true
		}
	}
	f.adoptIIFEExitState(exit, sub, entry.localDefs, lit, state, recorded)
	return true
}

func (f *funcFlow) applyIIFEDefers(
	entry *iifeCacheEntry,
	inStates []flowState,
	plan *iifeDeferPlan,
	uncondDefers bitSet,
	exit *flowState,
	recorded map[types.Object]bool,
) {
	k := len(entry.deferStmts)
	canReach := make([]bitSet, k)
	reachable := make([]bool, k)
	for a := range k {
		blkIdx := plan.deferBlock[a]
		if blkIdx < 0 {
			continue
		}
		reachable[a] = true
		blk := entry.g.Blocks[blkIdx]
		for i := plan.deferNodeIdx[a] + 1; i < len(blk.Nodes); i++ {
			if ds, ok := blk.Nodes[i].(*ast.DeferStmt); ok {
				if b, found := plan.stmtIdx[ds]; found {
					canReach[a].set(pathID(b))
				}
			}
		}
		visited := make([]bool, len(entry.g.Blocks))
		queue := append([]*cfg.Block(nil), plan.reachableEdges[blkIdx]...)
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			if visited[cur.Index] {
				continue
			}
			visited[cur.Index] = true
			for _, b := range plan.blockDefers[cur.Index] {
				canReach[a].set(pathID(b))
			}
			for _, next := range plan.reachableEdges[cur.Index] {
				if !visited[next.Index] {
					queue = append(queue, next)
				}
			}
		}
	}

	// Build a LIFO topological order: if a is strictly registered before b
	// (canReach[a].has(b) && !canReach[b].has(a)), then b executes before a.
	inDeg := make([]int, k)
	after := make([][]int, k)
	for a := range k {
		if !reachable[a] {
			continue
		}
		for b := range k {
			if !reachable[b] || a == b {
				continue
			}
			if canReach[a].has(pathID(b)) && !canReach[b].has(pathID(a)) {
				after[b] = append(after[b], a)
				inDeg[a]++
			}
		}
	}
	order := make([]int, 0, k)
	emitted := make([]bool, k)
	for {
		pick := -1
		for i := k - 1; i >= 0; i-- {
			if reachable[i] && !emitted[i] && inDeg[i] == 0 {
				pick = i
				break
			}
		}
		if pick < 0 {
			break
		}
		emitted[pick] = true
		order = append(order, pick)
		for _, next := range after[pick] {
			inDeg[next]--
		}
	}
	for i := k - 1; i >= 0; i-- {
		if reachable[i] && !emitted[i] {
			order = append(order, i)
		}
	}

	for _, a := range order {
		if !exit.reachable {
			return
		}
		ds := entry.deferStmts[a]
		dc := ds.Call
		if lit, ok := unwrapParen(dc.Fun).(*ast.FuncLit); ok &&
			(!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) &&
			f.iifeDepth < 4 &&
			uncondDefers.has(pathID(a)) &&
			!plan.multiLoc[a] &&
			!canReach[a].has(pathID(a)) {
			hasLaterRecover := false
			for e := range k {
				if e != a && reachable[e] && canReach[e].has(pathID(a)) && entry.mayRecoverDefers[entry.deferStmts[e]] {
					hasLaterRecover = true
					break
				}
			}
			if !hasLaterRecover {
				argState := *exit
				if len(dc.Args) > 0 {
					blk := entry.g.Blocks[plan.deferBlock[a]]
					regState := f.transferBlockPrefix(blk, inStates[blk.Index], plan.deferNodeIdx[a]+1)
					argState = regState.clone()
					mergedHolders := meetFlowState(regState, *exit)
					argState.holderMutates = mergedHolders.holderMutates
					argState.holderNonNilWrites = mergedHolders.holderNonNilWrites
					argState.holderRefs = mergedHolders.holderRefs
					argState.holderRetRefs = mergedHolders.holderRetRefs
					argState.holderStarWrites = mergedHolders.holderStarWrites
					argState.holderWrites = mergedHolders.holderWrites
					argState.holderReturns = mergedHolders.holderReturns
					argState.addrHolders = mergedHolders.addrHolders
					argState.holderAliases = mergedHolders.holderAliases
				}
				if f.applyDirectIIFEWithArgState(dc, lit, exit, argState, recorded) {
					continue
				}
			}
		}
		f.taintMethodReceiver(dc, exit)
		f.killCallAddrEffects(dc, exit, recorded)
		taint := f.callTaint(dc, *exit)
		if f.mayFlowTaint.reachable {
			taint.union(f.callTaint(dc, f.mayFlowTaint))
		}
		f.applyInvokedTaint(taint, exit, recorded)
	}
}

func computeIIFERecoverActive(entry *iifeCacheEntry, inStates []flowState) ([]bool, []bool) {
	n := len(entry.g.Blocks)
	mayIn := make([]bool, n)
	explIn := make([]bool, n)
	for {
		changed := false
		for _, blk := range entry.rpo {
			if !inStates[blk.Index].reachable {
				continue
			}
			may := mayIn[blk.Index]
			expl := explIn[blk.Index]
			for _, node := range blk.Nodes {
				if ds, ok := node.(*ast.DeferStmt); ok {
					if entry.mayRecoverDefers[ds] {
						may = true
					}
					if entry.explicitRecoverDefers[ds] {
						expl = true
					}
				}
			}
			if !may && !expl {
				continue
			}
			for _, succ := range blk.Succs {
				target := entry.sub.resolveEdgeTarget(blk, succ)
				if !inStates[target.Index].reachable {
					continue
				}
				if may && !mayIn[target.Index] {
					mayIn[target.Index] = true
					changed = true
				}
				if expl && !explIn[target.Index] {
					explIn[target.Index] = true
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	return mayIn, explIn
}

func blockHasRecoverDefer(blk *cfg.Block, defers map[*ast.DeferStmt]bool) bool {
	for _, node := range blk.Nodes {
		if ds, ok := node.(*ast.DeferStmt); ok && defers[ds] {
			return true
		}
	}
	return false
}

func (f *funcFlow) collectIIFEBlockExits(
	blk *cfg.Block,
	in flowState,
	mayActive, explActive bool,
	entry *iifeCacheEntry,
	deferPlan *iifeDeferPlan,
	mustIn bitSet,
	recordExitMust func(bitSet),
	exit *flowState,
) (flowState, bool, bitSet) {
	f.curBlock = blk
	f.curNodeIdx = -1
	cur := in.clone()
	curMust := mustIn.clone()

	var preEntry flowState
	if explActive {
		preEntry = cur.clone()
		f.sawUnguardedDeref = false
	}
	startIdx := f.applyBlockEntry(blk, &cur, false)
	if explActive {
		rangeFuncCanPanic := (blk.Kind == cfg.KindRangeLoop || blk.Kind == cfg.KindRangeDone) &&
			f.blockEntryIsRangeOverFunc(blk)
		if f.sawUnguardedDeref || rangeFuncCanPanic || f.blockEntryMayPanic(blk, preEntry) {
			*exit = meetFlowState(*exit, preEntry)
			recordExitMust(curMust)
			if rangeFuncCanPanic && cur.reachable {
				*exit = meetFlowState(*exit, cur)
				recordExitMust(curMust)
			}
		}
	}

	branchKind := f.classifyBranch(blk)
	endIdx := len(blk.Nodes)
	if branchKind == branchCond || branchKind == branchSwitch {
		endIdx--
	}
	for i := startIdx; i < len(blk.Nodes); i++ {
		if !cur.reachable {
			break
		}
		n := blk.Nodes[i]
		f.curNodeIdx = i
		var pre flowState
		if explActive {
			pre = cur.clone()
			f.sawUnguardedDeref = false
		}
		if i < endIdx {
			cur = f.transferNode(n, cur, false)
		} else {
			_ = f.dispatchEdges(blk, branchKind, cur, false)
		}
		if explActive {
			hasCall := f.nodeHasPanickingCall(n)
			switchComparePanic := branchKind == branchSwitch && i == endIdx && f.switchCaseCompareMayPanic(blk, n)
			if f.sawUnguardedDeref || hasCall || switchComparePanic || f.nodeMayPanic(n) {
				*exit = meetFlowState(*exit, pre)
				recordExitMust(curMust)
				if hasCall {
					panicKill := pre.clone()
					f.applyNodePanicCallKills(n, &panicKill)
					if panicKill.reachable {
						*exit = meetFlowState(*exit, panicKill)
						recordExitMust(curMust)
					}
				}
			}
		}
		if ds, ok := n.(*ast.DeferStmt); ok {
			if deferPlan != nil {
				if idx, found := deferPlan.stmtIdx[ds]; found {
					curMust.set(pathID(idx))
				}
			}
			if entry.mayRecoverDefers[ds] {
				mayActive = true
			}
			if entry.explicitRecoverDefers[ds] {
				explActive = true
			}
		}
	}
	return cur, mayActive, curMust
}

func (f *funcFlow) blockEntryIsRangeOverFunc(blk *cfg.Block) bool {
	rs, ok := blk.Stmt.(*ast.RangeStmt)
	return ok && f.isRangeOverFunc(rs)
}

func (f *funcFlow) blockEntryMayPanic(blk *cfg.Block, state flowState) bool {
	switch blk.Kind {
	case cfg.KindRangeBody:
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok {
			return f.rangeArrayPtrMayPanic(rs, state) ||
				f.isMapIndexExpr(rs.Key) || f.isMapIndexExpr(rs.Value) ||
				f.exprMayPanic(rs.Key) || f.exprMayPanic(rs.Value)
		}
	case cfg.KindSelectCaseBody:
		if cc, ok := blk.Stmt.(*ast.CommClause); ok {
			switch comm := cc.Comm.(type) {
			case *ast.SendStmt:
				return true
			case *ast.AssignStmt:
				for _, l := range comm.Lhs {
					if f.isMapIndexExpr(l) || f.exprMayPanic(l) {
						return true
					}
				}
			}
		}
	}
	return false
}

// nodeMayPanic reports whether evaluating n can trigger a recoverable Go
// runtime panic (panicking call or builtin, compound pointer dereference,
// single-value type assertion, slice/array/string indexing or slicing, map
// write, non-constant integer division/remainder, or channel send). Bare
// tracked-pointer dereferences are handled with short-circuit precision via
// f.sawUnguardedDeref.
func (f *funcFlow) nodeMayPanic(n ast.Node) bool {
	if n == nil {
		return false
	}
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		return false
	}
	if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
		found := false
		f.forEachEvaluatedNodeExpr(stmt, func(expr ast.Expr) {
			if !found && f.exprMayPanic(expr) {
				found = true
			}
		})
		return found
	}
	switch s := n.(type) {
	case *ast.SendStmt:
		return true
	case *ast.AssignStmt:
		if (s.Tok == token.QUO_ASSIGN || s.Tok == token.REM_ASSIGN) && len(s.Lhs) == 1 && len(s.Rhs) == 1 {
			if isIntegerType(f.info.TypeOf(s.Lhs[0])) && !isNonZeroIntConst(f.info, s.Rhs[0]) {
				return true
			}
		}
		if (s.Tok == token.SHL_ASSIGN || s.Tok == token.SHR_ASSIGN) && len(s.Lhs) == 1 && len(s.Rhs) == 1 {
			if f.shiftCountMayBeNegative(s.Rhs[0]) {
				return true
			}
		}
		for _, l := range s.Lhs {
			if f.isMapIndexExpr(l) {
				return true
			}
		}
	case *ast.IncDecStmt:
		if f.isMapIndexExpr(s.X) {
			return true
		}
	}
	found := false
	f.forEachEvaluatedNodeExpr(n, func(expr ast.Expr) {
		if !found && f.exprMayPanic(expr) {
			found = true
		}
	})
	return found
}

func (f *funcFlow) exprMayPanic(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	found := false
	ast.Inspect(expr, func(cur ast.Node) bool {
		if cur == nil || found {
			return false
		}
		if sub, ok := cur.(ast.Expr); ok {
			if tv, hasType := f.info.Types[sub]; hasType && tv.IsType() {
				return false
			}
		}
		switch x := cur.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
				if isSliceToArrayConversion(f.info, tv.Type, x.Args) {
					found = true
					return false
				}
				return true
			}
			if !isRealCall(f.info, x) {
				if f.builtinCallMayPanic(x) {
					found = true
					return false
				}
				return true
			}
			if isUnrecoverableTerminatorCall(f.info, x) {
				if selExpr, ok := unwrapCallTarget(x.Fun).(*ast.SelectorExpr); ok {
					if f.info.Selections[selExpr] != nil && f.exprMayPanic(selExpr.X) {
						found = true
						return false
					}
				}
				for _, arg := range x.Args {
					if f.exprMayPanic(arg) {
						found = true
						return false
					}
				}
				return false
			}
			found = true
			return false
		case *ast.StarExpr:
			if unwrapPtrIdent(f.info, x.X) == nil && !isGuaranteedNonNilExpr(f.info, x.X) {
				found = true
				return false
			}
		case *ast.SelectorExpr:
			sel := f.info.Selections[x]
			if sel != nil {
				if sel.Kind() == types.MethodVal && isDirectPtrMethodVal(f.info, x) {
					return true
				}
				if sel.Kind() == types.MethodVal && isInterfaceType(sel.Recv()) {
					found = true
					return false
				}
				if sel.Indirect() {
					if selectionDerefsEmbeddedPtr(sel) ||
						(unwrapPtrIdent(f.info, x.X) == nil && !isGuaranteedNonNilExpr(f.info, x.X)) {
						found = true
						return false
					}
				}
			}
		case *ast.TypeAssertExpr:
			if x.Type != nil {
				if _, isTuple := f.info.TypeOf(x).(*types.Tuple); !isTuple {
					found = true
					return false
				}
			}
		case *ast.IndexExpr:
			if f.indexExprMayPanic(x) {
				found = true
				return false
			}
		case *ast.SliceExpr:
			if x.Low != nil || x.High != nil || x.Max != nil || isPointerType(f.info.TypeOf(x.X)) {
				found = true
				return false
			}
		case *ast.CompositeLit:
			if f.compositeLitMayPanic(x) {
				found = true
				return false
			}
		case *ast.BinaryExpr:
			switch x.Op {
			case token.QUO, token.REM:
				if isIntegerType(f.info.TypeOf(x)) && !isNonZeroIntConst(f.info, x.Y) {
					found = true
					return false
				}
			case token.SHL, token.SHR:
				if f.shiftCountMayBeNegative(x.Y) {
					found = true
					return false
				}
			case token.EQL, token.NEQ:
				if f.equalityMayPanic(x.X, x.Y) {
					found = true
					return false
				}
			}
		}
		return true
	})
	return found
}

func (f *funcFlow) isMapIndexExpr(expr ast.Expr) bool {
	idx, ok := unwrapParen(expr).(*ast.IndexExpr)
	if !ok {
		return false
	}
	t := f.info.TypeOf(idx.X)
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	_, isMap := t.Underlying().(*types.Map)
	return isMap
}

func (f *funcFlow) indexExprMayPanic(x *ast.IndexExpr) bool {
	if x == nil {
		return false
	}
	baseType := f.info.TypeOf(x.X)
	if baseType == nil {
		return false
	}
	if _, isTP := baseType.(*types.TypeParam); isTP {
		return true
	}
	switch u := baseType.Underlying().(type) {
	case *types.Slice:
		return true
	case *types.Basic:
		return u.Info()&types.IsString != 0
	case *types.Array:
		_, isConst := intConstVal(f.info, x.Index)
		return !isConst
	case *types.Pointer:
		if _, isArr := u.Elem().Underlying().(*types.Array); isArr {
			_, isConst := intConstVal(f.info, x.Index)
			return !isConst || !isGuaranteedNonNilExpr(f.info, x.X)
		}
		return false
	case *types.Map:
		return f.mapKeyMayPanic(u.Key(), x.Index)
	default:
		return false
	}
}

func (f *funcFlow) builtinCallMayPanic(call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	var id *ast.Ident
	switch fn := unwrapCallTarget(call.Fun).(type) {
	case *ast.Ident:
		id = fn
	case *ast.SelectorExpr:
		id = fn.Sel
	default:
		return false
	}
	b, ok := f.info.Uses[id].(*types.Builtin)
	if !ok {
		return false
	}
	switch b.Name() {
	case "panic", "close", "Slice", "String":
		return true
	case "make":
		return f.makeCallMayPanic(call)
	case "delete":
		return f.deleteCallMayPanic(call)
	default:
		return false
	}
}

func (f *funcFlow) deleteCallMayPanic(call *ast.CallExpr) bool {
	if call == nil || len(call.Args) != 2 {
		return false
	}
	t := f.info.TypeOf(call.Args[0])
	if t == nil {
		return false
	}
	if tp, isTP := types.Unalias(t).(*types.TypeParam); isTP {
		return typeParamMatchesAnyTerm(tp, func(elem types.Type) bool {
			m, ok := elem.Underlying().(*types.Map)
			return ok && f.mapKeyMayPanic(m.Key(), call.Args[1])
		})
	}
	m, ok := t.Underlying().(*types.Map)
	return ok && f.mapKeyMayPanic(m.Key(), call.Args[1])
}

func (f *funcFlow) mapKeyMayPanic(keyType types.Type, keyExpr ast.Expr) bool {
	if !typeMayContainInterface(keyType) {
		return false
	}
	if isNilInterfaceExpr(f.info, keyExpr) {
		return false
	}
	exprType := f.info.TypeOf(keyExpr)
	return exprType == nil || !types.Comparable(exprType) || typeMayContainInterface(exprType)
}

func (f *funcFlow) compositeLitMayPanic(lit *ast.CompositeLit) bool {
	if lit == nil || len(lit.Elts) == 0 {
		return false
	}
	t := f.info.TypeOf(lit)
	if t == nil {
		return false
	}
	m, ok := t.Underlying().(*types.Map)
	if !ok || !typeMayContainInterface(m.Key()) {
		return false
	}
	for _, elt := range lit.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			continue
		}
		if f.mapKeyMayPanic(m.Key(), kv.Key) {
			return true
		}
	}
	return false
}

func isBlankIdent(expr ast.Expr) bool {
	id := baseIdentOf(expr)
	return id != nil && id.Name == "_"
}

func (f *funcFlow) rangeArrayPtrMayPanic(rs *ast.RangeStmt, state flowState) bool {
	if rs == nil || rs.X == nil || rs.Value == nil || isBlankIdent(rs.Value) {
		return false
	}
	t := f.info.TypeOf(rs.X)
	if t == nil {
		return false
	}
	nonEmptyArrayPtr := func(typ types.Type) bool {
		ptr, ok := typ.Underlying().(*types.Pointer)
		if !ok {
			return false
		}
		arr, ok := ptr.Elem().Underlying().(*types.Array)
		return ok && arr.Len() > 0
	}
	var isArrPtr bool
	if tp, isTP := types.Unalias(t).(*types.TypeParam); isTP {
		isArrPtr = typeParamMatchesAnyTerm(tp, nonEmptyArrayPtr)
	} else {
		isArrPtr = nonEmptyArrayPtr(t)
	}
	if !isArrPtr {
		return false
	}
	if isGuaranteedNonNilExpr(f.info, rs.X) {
		return false
	}
	if id := unwrapPtrIdent(f.info, rs.X); id != nil {
		if pid, ok := f.paths.lookupVar(f.info.ObjectOf(id)); ok && state.nonNil.has(pid) {
			return false
		}
	}
	return true
}

func (f *funcFlow) shiftCountMayBeNegative(rhs ast.Expr) bool {
	if rhs == nil {
		return false
	}
	if val, ok := intConstVal(f.info, rhs); ok {
		return constant.Sign(val) < 0
	}
	return isSignedIntegerType(f.info.TypeOf(rhs))
}

func (f *funcFlow) equalityMayPanic(lhs, rhs ast.Expr) bool {
	if lhs == nil || rhs == nil {
		return false
	}
	if isNilInterfaceExpr(f.info, lhs) || isNilInterfaceExpr(f.info, rhs) {
		return false
	}
	lt := f.info.TypeOf(lhs)
	rt := f.info.TypeOf(rhs)
	return typeMayContainInterface(lt) && typeMayContainInterface(rt)
}

func (f *funcFlow) switchCaseCompareMayPanic(blk *cfg.Block, n ast.Node) bool {
	caseExpr, ok := n.(ast.Expr)
	if !ok || blk == nil || len(blk.Succs) == 0 {
		return false
	}
	cc, ok := blk.Succs[0].Stmt.(*ast.CaseClause)
	if !ok {
		return false
	}
	sw := f.caseToSwitch[cc]
	if sw == nil || sw.Tag == nil {
		return false
	}
	return f.equalityMayPanic(sw.Tag, caseExpr)
}

func (f *funcFlow) makeCallMayPanic(call *ast.CallExpr) bool {
	if len(call.Args) <= 1 {
		return false
	}
	if len(call.Args) == 2 {
		v, ok := intConstVal(f.info, call.Args[1])
		return !ok || constant.Sign(v) < 0
	}
	if len(call.Args) == 3 {
		l, okL := intConstVal(f.info, call.Args[1])
		c, okC := intConstVal(f.info, call.Args[2])
		if !okL || !okC {
			return true
		}
		return constant.Sign(l) < 0 || constant.Sign(c) < 0 || constant.Compare(l, token.GTR, c)
	}
	return true
}

func typeParamMatchesAnyTerm(tp *types.TypeParam, pred func(types.Type) bool) bool {
	if tp == nil {
		return false
	}
	return constraintMatchesAnyTerm(tp.Constraint(), pred, nil)
}

func constraintMatchesAnyTerm(t types.Type, pred func(types.Type) bool, visited map[*types.Interface]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return pred(t)
	}
	if visited[iface] {
		return false
	}
	if visited == nil {
		visited = make(map[*types.Interface]bool)
	}
	visited[iface] = true
	for i := range iface.NumEmbeddeds() {
		emb := types.Unalias(iface.EmbeddedType(i))
		if u, isUnion := emb.(*types.Union); isUnion {
			for j := range u.Len() {
				if constraintMatchesAnyTerm(u.Term(j).Type(), pred, visited) {
					return true
				}
			}
			continue
		}
		if constraintMatchesAnyTerm(emb, pred, visited) {
			return true
		}
	}
	return false
}

func constraintHasTypeTerms(t types.Type, visited map[*types.Interface]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return true
	}
	if visited[iface] {
		return false
	}
	if visited == nil {
		visited = make(map[*types.Interface]bool)
	}
	visited[iface] = true
	for i := range iface.NumEmbeddeds() {
		emb := types.Unalias(iface.EmbeddedType(i))
		if _, isUnion := emb.(*types.Union); isUnion {
			return true
		}
		if constraintHasTypeTerms(emb, visited) {
			return true
		}
	}
	return false
}

func isIntegerType(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if tp, isTP := t.(*types.TypeParam); isTP {
		return typeParamMatchesAnyTerm(tp, isIntegerType)
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func isSignedIntegerType(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if tp, isTP := t.(*types.TypeParam); isTP {
		return typeParamMatchesAnyTerm(tp, isSignedIntegerType)
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0 && b.Info()&types.IsUnsigned == 0
}

func typeMayContainInterface(t types.Type) bool {
	return typeMayContainInterfaceVisited(t, nil)
}

func typeMayContainInterfaceVisited(t types.Type, visited map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	switch u := t.(type) {
	case *types.Interface:
		return true
	case *types.TypeParam:
		if !constraintHasTypeTerms(u.Constraint(), nil) {
			return true
		}
		return typeParamMatchesAnyTerm(u, func(elem types.Type) bool {
			return typeMayContainInterfaceVisited(elem, visited)
		})
	case *types.Array:
		return typeMayContainInterfaceVisited(u.Elem(), visited)
	case *types.Struct:
		for i := range u.NumFields() {
			if typeMayContainInterfaceVisited(u.Field(i).Type(), visited) {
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
		return typeMayContainInterfaceVisited(u.Underlying(), visited)
	default:
		return false
	}
}

func isNonZeroIntConst(info *types.Info, expr ast.Expr) bool {
	val, ok := intConstVal(info, expr)
	return ok && constant.Sign(val) != 0
}

func isInterfaceType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	_, ok := t.Underlying().(*types.Interface)
	return ok
}

func isSliceToArrayConversion(info *types.Info, target types.Type, args []ast.Expr) bool {
	if info == nil || target == nil || len(args) != 1 {
		return false
	}
	argType := info.TypeOf(args[0])
	if argType == nil {
		return false
	}
	if _, isTP := argType.(*types.TypeParam); isTP {
		return false
	}
	if _, isSlice := argType.Underlying().(*types.Slice); !isSlice {
		return false
	}
	if _, isTP := target.(*types.TypeParam); isTP {
		return false
	}
	u := target.Underlying()
	if ptr, ok := u.(*types.Pointer); ok {
		u = ptr.Elem().Underlying()
	}
	arr, ok := u.(*types.Array)
	return ok && arr.Len() > 0
}

func selectionDerefsEmbeddedPtr(sel *types.Selection) bool {
	if sel == nil || len(sel.Index()) <= 1 {
		return false
	}
	idx := sel.Index()
	t := sel.Recv()
	for _, i := range idx[:len(idx)-1] {
		t = derefType(t)
		if t == nil {
			return false
		}
		if _, isTP := t.(*types.TypeParam); isTP {
			return false
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok || i < 0 || i >= st.NumFields() {
			return false
		}
		ft := st.Field(i).Type()
		if isPointerType(ft) {
			return true
		}
		t = ft
	}
	return false
}

func (f *funcFlow) forEachEvaluatedNodeExpr(n ast.Node, fn func(ast.Expr)) {
	if n == nil {
		return
	}
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		return
	}
	if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			for _, r := range s.Rhs {
				fn(r)
			}
		case *ast.SendStmt:
			fn(s.Chan)
			fn(s.Value)
		case *ast.ExprStmt:
			fn(s.X)
		}
		return
	}
	switch s := n.(type) {
	case *ast.AssignStmt:
		for _, r := range s.Rhs {
			fn(r)
		}
		for _, l := range s.Lhs {
			fn(l)
		}
	case *ast.ValueSpec:
		for _, v := range s.Values {
			fn(v)
		}
	case *ast.ExprStmt:
		fn(s.X)
	case *ast.ReturnStmt:
		for _, r := range s.Results {
			fn(r)
		}
	case *ast.SendStmt:
		fn(s.Chan)
		fn(s.Value)
	case *ast.IncDecStmt:
		fn(s.X)
	case *ast.GoStmt:
		if s.Call != nil {
			if _, isLit := unwrapParen(s.Call.Fun).(*ast.FuncLit); !isLit {
				fn(s.Call.Fun)
			}
			for _, arg := range s.Call.Args {
				fn(arg)
			}
		}
	case *ast.DeferStmt:
		if s.Call != nil {
			if _, isLit := unwrapParen(s.Call.Fun).(*ast.FuncLit); !isLit {
				fn(s.Call.Fun)
			}
			for _, arg := range s.Call.Args {
				if _, isLit := unwrapParen(arg).(*ast.FuncLit); !isLit {
					fn(arg)
				}
			}
		}
	case ast.Expr:
		fn(s)
	}
}

func (f *funcFlow) nodeHasPanickingCall(n ast.Node) bool {
	found := false
	f.forEachEvaluatedNodeExpr(n, func(expr ast.Expr) {
		if expr == nil || found {
			return
		}
		ast.Inspect(expr, func(cur ast.Node) bool {
			if cur == nil || found {
				return false
			}
			switch x := cur.(type) {
			case *ast.FuncLit:
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				if isRealCall(f.info, x) && !isUnrecoverableTerminatorCall(f.info, x) {
					found = true
					return false
				}
			}
			return true
		})
	})
	return found
}

func (f *funcFlow) applyNodePanicCallKills(n ast.Node, state *flowState) {
	f.forEachEvaluatedNodeExpr(n, func(expr ast.Expr) {
		for _, call := range f.collectRealCallsInOrder(expr) {
			if !state.reachable {
				return
			}
			if isUnrecoverableTerminatorCall(f.info, call) {
				continue
			}
			f.taintMethodReceiver(call, state)
			f.killCallAddrEffects(call, state, nil)
			f.applyInvokedTaint(f.callTaint(call, *state), state, nil)
		}
	})
}

func (f *funcFlow) markRecoverVar(obj types.Object) {
	if obj == nil {
		return
	}
	if f.recoverVars == nil {
		f.recoverVars = make(map[types.Object]bool)
	}
	f.recoverVars[obj] = true
}

func (f *funcFlow) samePkgFuncCallsRecover(fn *types.Func) (callsRecover, known bool) {
	if fn == nil || f.pass == nil || f.pass.Pkg == nil || f.info == nil {
		return false, false
	}
	origin := fn.Origin()
	if origin == nil || origin.Pkg() == nil || origin.Pkg() != f.pass.Pkg {
		return false, false
	}
	if f.typeCaches == nil {
		f.typeCaches = newFlowTypeCaches()
	}
	if !f.typeCaches.pkgFuncBuilt {
		f.typeCaches.pkgFuncBuilt = true
		if f.typeCaches.pkgFuncRecovers == nil {
			f.typeCaches.pkgFuncRecovers = make(map[*types.Func]bool)
		}
		for _, file := range f.pass.Files {
			for _, decl := range file.Decls {
				fd, ok := decl.(*ast.FuncDecl)
				if !ok || fd.Name == nil || fd.Body == nil {
					continue
				}
				if obj, ok := f.info.Defs[fd.Name].(*types.Func); ok {
					f.typeCaches.pkgFuncRecovers[obj.Origin()] = blockCallsRecover(f.info, fd.Body)
				}
			}
		}
	}
	recovers, ok := f.typeCaches.pkgFuncRecovers[origin]
	return recovers, ok
}

// deferHasExplicitRecover reports whether call inside an IIFE is statically
// known to invoke builtin recover() directly: an inline FuncLit, a same-package
// function or method whose declaration body calls recover(), or a local closure
// variable assigned such a function/literal. Cross-package callees and
// interface methods whose bodies are unavailable in the current package return
// false (while remaining conservatively treated by deferCallMayRecover for
// explicit panics).
func (f *funcFlow) deferHasExplicitRecover(call *ast.CallExpr) bool {
	if call == nil || !isRealCall(f.info, call) {
		return false
	}
	if deferHasExplicitRecover(f.info, call) {
		return true
	}
	if fn, _ := calleeFunc(f.info, call); fn != nil {
		if callsRecover, known := f.samePkgFuncCallsRecover(fn); known {
			return callsRecover
		}
	}
	if id := baseIdentOf(call.Fun); id != nil {
		if obj := f.info.ObjectOf(id); obj != nil && f.recoverVars[obj] {
			return true
		}
	}
	return false
}

// deferCallMayRecover reports whether call inside an IIFE can recover a panic
// thrown by the IIFE, refining package-level deferCallMayRecover using
// same-package concrete function/method declarations (where a body without a
// direct builtin recover() call cannot recover caller panics per the Go spec).
func (f *funcFlow) deferCallMayRecover(call *ast.CallExpr) bool {
	if call == nil || !isRealCall(f.info, call) {
		return false
	}
	if lit, ok := unwrapParen(call.Fun).(*ast.FuncLit); ok {
		return funcLitCallsRecover(f.info, lit)
	}
	if fn, _ := calleeFunc(f.info, call); fn != nil {
		if callsRecover, known := f.samePkgFuncCallsRecover(fn); known {
			return callsRecover
		}
	}
	return deferCallMayRecover(f.info, call)
}

// deferHasExplicitRecover reports whether call is a deferred FuncLit whose own
// body (excluding nested FuncLits) invokes builtin recover().
func deferHasExplicitRecover(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	lit, ok := unwrapParen(call.Fun).(*ast.FuncLit)
	if !ok {
		return false
	}
	return funcLitCallsRecover(info, lit)
}

func funcLitCallsRecover(info *types.Info, lit *ast.FuncLit) bool {
	if lit == nil {
		return false
	}
	return blockCallsRecover(info, lit.Body)
}

func blockCallsRecover(info *types.Info, body *ast.BlockStmt) bool {
	if info == nil || body == nil {
		return false
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isBuiltinCall(info, x, "recover") {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

// deferCallMayRecover reports whether a deferred call inside an IIFE can
// recover a panic thrown by the IIFE. Per the Go spec, builtins (including
// direct defer recover()) cannot recover, deferred FuncLits can recover only
// when their own body calls builtin recover(), and known stdlib cleanup
// packages/methods do not recover caller panics; unknown/user functions and
// methods (e.g. defer catchPanic(), defer s.handlePanic()) are treated
// conservatively.
func deferCallMayRecover(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil || !isRealCall(info, call) {
		return false
	}
	if lit, ok := unwrapParen(call.Fun).(*ast.FuncLit); ok {
		return funcLitCallsRecover(info, lit)
	}
	if fn, _ := calleeFunc(info, call); fn != nil {
		if fn.Pkg() != nil && isNonRecoveringStdlibPkg(stripVendor(fn.Pkg().Path())) {
			return false
		}
	}
	return true
}

func isNonRecoveringStdlibPkg(pkgPath string) bool {
	switch pkgPath {
	case "bufio", "bytes", "cmp", "context", "database/sql", "errors",
		"fmt", "io", "io/fs", "log", "log/slog", "maps", "math", "net",
		"net/http", "net/http/httptest", "os", "path", "path/filepath",
		"regexp", "runtime", "runtime/pprof", "runtime/trace", "slices",
		"sort", "strconv", "strings", "sync", "sync/atomic", "syscall",
		"testing", "time", "unicode":
		return true
	}
	for _, prefix := range []string{
		"archive/", "compress/", "crypto/", "encoding/", "hash/", "math/", "unicode/",
	} {
		if strings.HasPrefix(pkgPath, prefix) {
			return true
		}
	}
	return false
}

func (f *funcFlow) isRecoverablePanicBlock(blk *cfg.Block) bool {
	if blk == nil || len(blk.Nodes) == 0 {
		return false
	}
	es, ok := blk.Nodes[len(blk.Nodes)-1].(*ast.ExprStmt)
	if !ok {
		return false
	}
	call, ok := unwrapParen(es.X).(*ast.CallExpr)
	return ok && isRecoverablePanicCall(f.info, call)
}

func (f *funcFlow) bindIIFEParams(call *ast.CallExpr, lit *ast.FuncLit, outerState flowState, sub *funcFlow, subEntry *flowState) {
	if lit.Type == nil || lit.Type.Params == nil || len(call.Args) == 0 {
		return
	}
	var params []types.Object
	var isVariadic bool
	for _, field := range lit.Type.Params.List {
		if _, ok := field.Type.(*ast.Ellipsis); ok {
			isVariadic = true
		}
		for _, name := range field.Names {
			if name.Name == "_" {
				params = append(params, nil)
				continue
			}
			params = append(params, f.info.Defs[name])
		}
	}
	if len(params) == 0 {
		return
	}
	bindArgToParam := func(paramObj types.Object, arg ast.Expr, flatten bool) {
		if paramObj == nil || arg == nil {
			return
		}
		paramKey := holderKey{root: paramObj}
		snap := f.snapshotExprHolders(arg, outerState, nil)
		targetFor := func(suffix string) holderKey {
			if flatten {
				return paramKey
			}
			return paramKey.join(suffix)
		}
		if f.canHoldClosure(paramObj.Type()) {
			for suffix, taint := range snap.taints {
				if !taint.isEmpty() {
					subEntry.addHolderTaint(targetFor(suffix), remapHolderTaint(taint, f.mutVars, f.refKeys, f.starKeys, sub.mutVars, sub.refKeys, sub.starKeys))
				}
			}
		}
		if f.canHoldAddr(paramObj.Type()) {
			for suffix, addrs := range snap.addrs {
				if !addrs.isEmpty() {
					subEntry.addAddrHolders(targetFor(suffix), remapMutSet(addrs, f.mutVars, sub.mutVars))
				}
			}
		}
		for suffix, aliases := range snap.aliases {
			if !aliases.isEmpty() {
				subEntry.addHolderAliases(targetFor(suffix), remapRefSet(aliases, f.refKeys, sub.refKeys))
			}
		}
		src := f.peelRefAliasExpr(arg)
		if srcKey, srcExact, idxExprs, ok := f.holderPathOf(src); ok && srcExact && len(idxExprs) == 0 {
			srcType := f.info.TypeOf(src)
			if isRefHolderType(srcType) && (f.canHoldClosure(srcType) || f.canHoldAddr(srcType)) &&
				(f.canHoldClosure(paramObj.Type()) || f.canHoldAddr(paramObj.Type())) {
				var aliasSet bitSet
				aliasSet.set(sub.refKeys.internKey(capHolderKey(srcKey)))
				subEntry.addHolderAliases(paramKey, aliasSet)
			}
		} else if recvKey, ok := f.methodValAliasTarget(src); ok &&
			(f.canHoldClosure(paramObj.Type()) || f.canHoldAddr(paramObj.Type())) {
			var aliasSet bitSet
			aliasSet.set(sub.refKeys.internKey(recvKey))
			subEntry.addHolderAliases(paramKey, aliasSet)
		}
	}
	// Multi-return forwarding `func(a, b T) { ... }(pair())`.
	if len(call.Args) == 1 && len(params) > 1 {
		for _, pObj := range params {
			bindArgToParam(pObj, call.Args[0], true)
		}
		return
	}
	for i, pObj := range params {
		if isVariadic && i == len(params)-1 {
			for j := i; j < len(call.Args); j++ {
				bindArgToParam(pObj, call.Args[j], true)
			}
			break
		}
		if i >= len(call.Args) {
			break
		}
		arg := call.Args[i]
		bindArgToParam(pObj, arg, false)
		if pObj != nil {
			if paramPID, ok := sub.paths.lookupVar(pObj); ok {
				if isGuaranteedNonNilExpr(f.info, arg) {
					subEntry.setProvenNonNil(paramPID)
				} else if isNilExpr(f.info, arg) {
					subEntry.knownNil.set(paramPID)
				} else if srcID := unwrapPtrIdent(f.info, arg); srcID != nil {
					if srcPID, found := f.paths.lookupVar(f.info.ObjectOf(srcID)); found {
						if outerState.nonNil.has(srcPID) {
							if outerState.policyTrusted.has(srcPID) {
								subEntry.setPolicyTrustedNonNil(paramPID)
							} else {
								subEntry.setProvenNonNil(paramPID)
							}
						} else if outerState.knownNil.has(srcPID) {
							subEntry.knownNil.set(paramPID)
						}
					}
				}
			}
		}
	}
}

func (f *funcFlow) remapStateToSub(outer flowState, sub *funcFlow) flowState {
	out := flowState{
		reachable:          outer.reachable,
		nonNil:             remapPathSet(outer.nonNil, f.paths, sub.paths, true),
		policyTrusted:      remapPathSet(outer.policyTrusted, f.paths, sub.paths, true),
		knownNil:           remapPathSet(outer.knownNil, f.paths, sub.paths, true),
		maskedPriorCheck:   remapPathSet(outer.maskedPriorCheck, f.paths, sub.paths, true),
		errLinks:           remapLinkMap(outer.errLinks, f.paths, sub.paths, nil, true),
		okLinks:            remapLinkMap(outer.okLinks, f.paths, sub.paths, nil, true),
		falseOkLinks:       remapLinkMap(outer.falseOkLinks, f.paths, sub.paths, nil, true),
		provenOkLinks:      remapLinkMap(outer.provenOkLinks, f.paths, sub.paths, nil, true),
		provenFalseOkLinks: remapLinkMap(outer.provenFalseOkLinks, f.paths, sub.paths, nil, true),
		trueNilLinks:       remapLinkMap(outer.trueNilLinks, f.paths, sub.paths, nil, true),
		falseNilLinks:      remapLinkMap(outer.falseNilLinks, f.paths, sub.paths, nil, true),
	}
	for k, bs := range outer.holderMutates {
		addBitSetToMap(&out.holderMutates, k, remapMutSet(bs, f.mutVars, sub.mutVars))
	}
	for k, bs := range outer.holderNonNilWrites {
		addBitSetToMap(&out.holderNonNilWrites, k, remapMutSet(bs, f.mutVars, sub.mutVars))
	}
	for k, bs := range outer.holderRefs {
		addBitSetToMap(&out.holderRefs, k, remapRefSet(bs, f.refKeys, sub.refKeys))
	}
	for k, bs := range outer.holderRetRefs {
		addBitSetToMap(&out.holderRetRefs, k, remapRefSet(bs, f.refKeys, sub.refKeys))
	}
	for k, bs := range outer.holderStarWrites {
		addBitSetToMap(&out.holderStarWrites, k, remapStarSet(bs, f.starKeys, sub.starKeys))
	}
	for k, wm := range outer.holderWrites {
		addHolderWrites(&out.holderWrites, k, remapWriteMap(wm, f.mutVars, f.refKeys, f.starKeys, sub.mutVars, sub.refKeys, sub.starKeys))
	}
	for k, ret := range outer.holderReturns {
		addHolderReturns(&out.holderReturns, k, remapHolderTaint(ret, f.mutVars, f.refKeys, f.starKeys, sub.mutVars, sub.refKeys, sub.starKeys))
	}
	for k, bs := range outer.addrHolders {
		addBitSetToMap(&out.addrHolders, k, remapMutSet(bs, f.mutVars, sub.mutVars))
	}
	for k, bs := range outer.holderAliases {
		addBitSetToMap(&out.holderAliases, k, remapRefSet(bs, f.refKeys, sub.refKeys))
	}
	return out
}

func (f *funcFlow) adoptIIFEExitState(exit flowState, sub *funcFlow, localDefs map[types.Object]bool, lit *ast.FuncLit, state *flowState, recorded map[types.Object]bool) {
	newNonNil := remapPathSet(exit.nonNil, sub.paths, f.paths, false)
	newKnownNil := remapPathSet(exit.knownNil, sub.paths, f.paths, false)
	if recorded != nil {
		recordMutSet := func(bs bitSet) {
			bs.forEach(func(id pathID) {
				if obj := f.mutVars.objOf(id); obj != nil {
					recorded[obj] = true
				}
			})
		}
		recordMutSet(f.closureMutates[lit])
		recordMutSet(f.closureNonNilWrites[lit])
		for id, obj := range f.paths.objs {
			pid := pathID(id)
			if state.nonNil.has(pid) != newNonNil.has(pid) || state.knownNil.has(pid) != newKnownNil.has(pid) {
				recorded[obj] = true
			}
		}
		for obj := range sub.recordedMut {
			if !localDefs[obj] {
				recorded[obj] = true
			}
		}
	}

	state.nonNil = newNonNil
	state.policyTrusted = remapPathSet(exit.policyTrusted, sub.paths, f.paths, false)
	state.knownNil = newKnownNil
	state.maskedPriorCheck = remapPathSet(exit.maskedPriorCheck, sub.paths, f.paths, false)
	state.errLinks = remapLinkMap(exit.errLinks, sub.paths, f.paths, localDefs, false)
	state.okLinks = remapLinkMap(exit.okLinks, sub.paths, f.paths, localDefs, false)
	state.falseOkLinks = remapLinkMap(exit.falseOkLinks, sub.paths, f.paths, localDefs, false)
	state.provenOkLinks = remapLinkMap(exit.provenOkLinks, sub.paths, f.paths, localDefs, false)
	state.provenFalseOkLinks = remapLinkMap(exit.provenFalseOkLinks, sub.paths, f.paths, localDefs, false)
	state.trueNilLinks = remapLinkMap(exit.trueNilLinks, sub.paths, f.paths, localDefs, false)
	state.falseNilLinks = remapLinkMap(exit.falseNilLinks, sub.paths, f.paths, localDefs, false)

	state.holderMutates = nil
	state.holderNonNilWrites = nil
	state.holderRefs = nil
	state.holderRetRefs = nil
	state.holderStarWrites = nil
	state.holderWrites = nil
	state.holderReturns = nil
	state.addrHolders = nil
	state.holderAliases = nil

	f.adoptIIFEHolders(exit, sub, localDefs, state)
}

func (f *funcFlow) adoptIIFEHolders(exit flowState, sub *funcFlow, localDefs map[types.Object]bool, state *flowState) {
	if len(localDefs) == 0 {
		for k, bs := range exit.holderMutates {
			addBitSetToMap(&state.holderMutates, k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
		for k, bs := range exit.holderNonNilWrites {
			addBitSetToMap(&state.holderNonNilWrites, k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
		for k, bs := range exit.holderRefs {
			addBitSetToMap(&state.holderRefs, k, remapRefSet(bs, sub.refKeys, f.refKeys))
		}
		for k, bs := range exit.holderRetRefs {
			addBitSetToMap(&state.holderRetRefs, k, remapRefSet(bs, sub.refKeys, f.refKeys))
		}
		for k, bs := range exit.holderStarWrites {
			addBitSetToMap(&state.holderStarWrites, k, remapStarSet(bs, sub.starKeys, f.starKeys))
		}
		for k, wm := range exit.holderWrites {
			addHolderWrites(&state.holderWrites, k, remapWriteMap(wm, sub.mutVars, sub.refKeys, sub.starKeys, f.mutVars, f.refKeys, f.starKeys))
		}
		for k, ret := range exit.holderReturns {
			addHolderReturns(&state.holderReturns, k, remapHolderTaint(ret, sub.mutVars, sub.refKeys, sub.starKeys, f.mutVars, f.refKeys, f.starKeys))
		}
		for k, bs := range exit.addrHolders {
			addBitSetToMap(&state.addrHolders, k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
		for k, bs := range exit.holderAliases {
			addBitSetToMap(&state.holderAliases, k, remapRefSet(bs, sub.refKeys, f.refKeys))
		}
		return
	}

	// Step 1: Materialize every alias from a surviving outer key into dropped
	// localDefs keys (transitively, preserving sub-paths capped at
	// maxHolderKeyDepth, surviving outer aliases, and sibling outer links).
	type localAliasItem struct {
		outerDst holderKey
		localKey holderKey
	}
	var aliasWork []localAliasItem
	visitedAlias := make(map[localAliasItem]bool)
	enqueueAlias := func(outerDst, localKey holderKey) {
		item := localAliasItem{
			outerDst: capHolderKey(outerDst),
			localKey: capHolderKey(localKey),
		}
		if item.outerDst.isZero() || item.localKey.isZero() || visitedAlias[item] {
			return
		}
		visitedAlias[item] = true
		aliasWork = append(aliasWork, item)
	}

	var matTaints map[holderKey]holderTaint
	addMatTaint := func(dst holderKey, taint holderTaint) {
		if dst.isZero() || taint.isEmpty() {
			return
		}
		dst = capHolderKey(dst)
		if matTaints == nil {
			matTaints = make(map[holderKey]holderTaint)
		}
		cur := matTaints[dst]
		cur.union(taint)
		matTaints[dst] = cur
	}
	var matAddrs map[holderKey]bitSet
	var matAliases map[holderKey]bitSet
	addMatAlias := func(dst, target holderKey) {
		dst = capHolderKey(dst)
		target = capHolderKey(target)
		if dst.isZero() || target.isZero() || dst == target || localDefs[dst.root] || localDefs[target.root] {
			return
		}
		var bs bitSet
		bs.set(sub.refKeys.internKey(target))
		addBitSetToMap(&matAliases, dst, bs)
	}

	for aliasKey, targets := range exit.holderAliases {
		if localDefs[aliasKey.root] {
			continue
		}
		targets.forEach(func(refID pathID) {
			tk, ok := sub.refKeys.keyOf(refID)
			if !ok || tk.isZero() {
				return
			}
			if localDefs[tk.root] {
				enqueueAlias(aliasKey, tk)
			} else {
				addMatAlias(aliasKey, tk)
			}
		})
	}

	localToOuter := make(map[holderKey]map[holderKey]bool)
	for len(aliasWork) > 0 {
		item := aliasWork[len(aliasWork)-1]
		aliasWork = aliasWork[:len(aliasWork)-1]

		if localToOuter[item.localKey] == nil {
			localToOuter[item.localKey] = make(map[holderKey]bool)
		}
		localToOuter[item.localKey][item.outerDst] = true

		var snap holderSubtree
		collectHolderSubtree(exit, item.localKey, true, true, &snap)
		for suffix, taint := range snap.taints {
			addMatTaint(item.outerDst.join(suffix), taint)
		}
		for suffix, addrs := range snap.addrs {
			addBitSetToMap(&matAddrs, item.outerDst.join(suffix), addrs)
		}

		for ak, bs := range exit.holderAliases {
			switch {
			case ak.isPrefixOf(item.localKey):
				rel := ak.relativeSuffix(item.localKey)
				bs.forEach(func(refID pathID) {
					tk, ok := sub.refKeys.keyOf(refID)
					if !ok || tk.isZero() {
						return
					}
					next := tk.join(rel)
					if localDefs[next.root] {
						enqueueAlias(item.outerDst, next)
					} else {
						addMatAlias(item.outerDst, next)
					}
				})
			case item.localKey.isPrefixOf(ak):
				rel := item.localKey.relativeSuffix(ak)
				subDst := item.outerDst.join(rel)
				bs.forEach(func(refID pathID) {
					tk, ok := sub.refKeys.keyOf(refID)
					if !ok || tk.isZero() {
						return
					}
					tk = capHolderKey(tk)
					if localDefs[tk.root] {
						enqueueAlias(subDst, tk)
					} else {
						addMatAlias(subDst, tk)
					}
				})
			}
		}
	}

	// Preserve sibling alias links between surviving outer keys that reached
	// the same dropped local object (including prefix/sub-field pairs).
	for lk1, outers1 := range localToOuter {
		for a := range outers1 {
			for b := range outers1 {
				if a != b {
					addMatAlias(a, b)
				}
			}
		}
		for lk2, outers2 := range localToOuter {
			if lk1 == lk2 || !lk1.isPrefixOf(lk2) {
				continue
			}
			rel := lk1.relativeSuffix(lk2)
			for o1 := range outers1 {
				o1Sub := o1.join(rel)
				for o2 := range outers2 {
					if o1Sub != o2 {
						addMatAlias(o1Sub, o2)
						addMatAlias(o2, o1Sub)
					}
				}
			}
		}
	}

	// Step 2: Assemble and resolve every surviving outer holder key's taint so
	// no ref/retRef/write/return/addrRef points to a dropped localDefs root.
	outerTaintKeys := make(map[holderKey]bool)
	recordOuterKey := func(k holderKey) {
		if !k.isZero() && !localDefs[k.root] {
			outerTaintKeys[k] = true
		}
	}
	for k := range exit.holderMutates {
		recordOuterKey(k)
	}
	for k := range exit.holderNonNilWrites {
		recordOuterKey(k)
	}
	for k := range exit.holderRefs {
		recordOuterKey(k)
	}
	for k := range exit.holderRetRefs {
		recordOuterKey(k)
	}
	for k := range exit.holderStarWrites {
		recordOuterKey(k)
	}
	for k := range exit.holderWrites {
		recordOuterKey(k)
	}
	for k := range exit.holderReturns {
		recordOuterKey(k)
	}
	for k := range matTaints {
		recordOuterKey(k)
	}

	for k := range outerTaintKeys {
		var raw holderTaint
		if bs, ok := exit.holderMutates[k]; ok {
			raw.mut.union(bs)
		}
		if bs, ok := exit.holderNonNilWrites[k]; ok {
			raw.nonNilWrites.union(bs)
		}
		if bs, ok := exit.holderRefs[k]; ok {
			raw.refs.union(bs)
		}
		if bs, ok := exit.holderRetRefs[k]; ok {
			raw.retRefs.union(bs)
		}
		if bs, ok := exit.holderStarWrites[k]; ok {
			raw.starWrites.union(bs)
		}
		if wm, ok := exit.holderWrites[k]; ok {
			unionWriteMap(&raw.writes, wm)
		}
		if ret, ok := exit.holderReturns[k]; ok {
			r := ret
			unionHolderTaintPtr(&raw.returns, &r)
		}
		if mt, ok := matTaints[k]; ok {
			raw.union(mt)
		}
		resolved := sub.resolveLocalHolderTaint(raw, exit, localDefs, localToOuter, maxReturnTaintDepth, maxWriteTaintDepth)
		if !resolved.isEmpty() {
			state.addHolderTaint(k, remapHolderTaint(resolved, sub.mutVars, sub.refKeys, sub.starKeys, f.mutVars, f.refKeys, f.starKeys))
		}
	}

	for k, bs := range exit.addrHolders {
		if !localDefs[k.root] {
			state.addAddrHolders(k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
	}
	for k, bs := range matAddrs {
		if !localDefs[k.root] {
			state.addAddrHolders(k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
	}
	for k, bs := range matAliases {
		if !localDefs[k.root] {
			state.addHolderAliases(k, remapRefSet(bs, sub.refKeys, f.refKeys))
		}
	}
}

func forEachReverseOuterKey(localToOuter map[holderKey]map[holderKey]bool, target holderKey, fn func(holderKey)) {
	for lk, outers := range localToOuter {
		switch {
		case lk.isPrefixOf(target):
			rel := lk.relativeSuffix(target)
			for o := range outers {
				fn(o.join(rel))
			}
		case target.isPrefixOf(lk):
			for o := range outers {
				fn(o)
			}
		}
	}
}

func (f *funcFlow) recordStarWriteObj(
	obj types.Object,
	elemType types.Type,
	guaranteedNonNil bool,
	skipObjs map[types.Object]bool,
	mut, nonNilWrites *bitSet,
) bool {
	if obj == nil || obj == unknownAddrVar || skipObjs[obj] || !isFlowTrackedMutObj(obj) || !sameUnderlyingType(obj.Type(), elemType) {
		return false
	}
	id := f.mutVars.internVar(obj)
	if isPointerType(obj.Type()) && guaranteedNonNil {
		if !mut.has(id) {
			nonNilWrites.set(id)
		}
		return true
	}
	mut.set(id)
	return true
}

func holderKeyListsOverlap(a, b []holderKey) bool {
	for _, ka := range a {
		for _, kb := range b {
			if ka.overlaps(kb) {
				return true
			}
		}
	}
	return false
}

func holderKeyListHasPrefix(prefixes, targets []holderKey) bool {
	for _, p := range prefixes {
		for _, t := range targets {
			if p.isPrefixOf(t) {
				return true
			}
		}
	}
	return false
}

func (f *funcFlow) resolveLocalHolderTaint(
	t holderTaint,
	exit flowState,
	localDefs map[types.Object]bool,
	localToOuter map[holderKey]map[holderKey]bool,
	retDepth, writeDepth int,
) holderTaint {
	return f.resolveLocalHolderTaintWithWrites(t, exit, localDefs, localToOuter, nil, retDepth, writeDepth)
}

func (f *funcFlow) resolveLocalHolderTaintWithWrites(
	t holderTaint,
	exit flowState,
	localDefs map[types.Object]bool,
	localToOuter map[holderKey]map[holderKey]bool,
	inheritedWrites closureWriteMap,
	retDepth, writeDepth int,
) holderTaint {
	if t.isEmpty() {
		return holderTaint{}
	}
	var out holderTaint
	var visitedRefs, visitedRetRefs bitSet
	var localStarWrites bitSet
	var refWork, retRefWork []pathID
	var ownWrites closureWriteMap
	matchWrites := cloneWriteMap(inheritedWrites)

	addOrEnqueueRef := func(id pathID) {
		key, ok := f.refKeys.keyOf(id)
		if !ok || key.isZero() {
			return
		}
		if !localDefs[key.root] {
			out.refs.set(id)
			return
		}
		if !visitedRefs.has(id) {
			visitedRefs.set(id)
			refWork = append(refWork, id)
		}
	}
	addOrEnqueueRetRef := func(id pathID) {
		key, ok := f.refKeys.keyOf(id)
		if !ok || key.isZero() {
			return
		}
		if !localDefs[key.root] {
			out.retRefs.set(id)
			return
		}
		if !visitedRetRefs.has(id) {
			visitedRetRefs.set(id)
			retRefWork = append(retRefWork, id)
		}
	}
	addOrRecordStarWrite := func(id pathID) {
		if f.starKeys == nil {
			return
		}
		sk, ok := f.starKeys.keyOf(id)
		if !ok || sk.ref.isZero() {
			return
		}
		if !localDefs[sk.ref.root] {
			out.starWrites.set(id)
			return
		}
		localStarWrites.set(id)
	}
	addReverseOuterRefs := func(dst *bitSet, localTarget holderKey) {
		forEachReverseOuterKey(localToOuter, localTarget, func(k holderKey) {
			dst.set(f.refKeys.internKey(k))
		})
	}

	var absorbDirect func(src holderTaint)
	absorbDirect = func(src holderTaint) {
		out.mut.union(src.mut)
		out.nonNilWrites.union(src.nonNilWrites)
		src.refs.forEach(addOrEnqueueRef)
		src.retRefs.forEach(addOrEnqueueRetRef)
		src.starWrites.forEach(addOrRecordStarWrite)
		if len(src.writes) > 0 {
			if writeDepth <= 0 {
				var cMut, cNNW, cRefs, cRetRefs, cStarWrites bitSet
				collapseWritesInto(&cMut, &cNNW, &cRefs, &cRetRefs, &cStarWrites, src.writes)
				out.mut.union(cMut)
				out.nonNilWrites.union(cNNW)
				cRefs.forEach(addOrEnqueueRef)
				cRetRefs.forEach(addOrEnqueueRetRef)
				cStarWrites.forEach(addOrRecordStarWrite)
			} else {
				unionWriteMap(&ownWrites, src.writes)
				unionWriteMap(&matchWrites, src.writes)
			}
		}
		if src.returns != nil && !src.returns.isEmpty() {
			if retDepth <= 0 {
				flat := flattenReturnsIntoDirect(holderTaint{returns: src.returns})
				absorbDirect(flat)
			} else {
				unionHolderTaintPtr(&out.returns, src.returns)
			}
		}
	}

	absorbDirect(t)

	type writeEntry struct {
		target          holderKey
		expandedTargets []holderKey
		wt              writeTaint
	}
	for {
		for len(refWork) > 0 || len(retRefWork) > 0 {
			for len(refWork) > 0 {
				id := refWork[len(refWork)-1]
				refWork = refWork[:len(refWork)-1]
				key, ok := f.refKeys.keyOf(id)
				if !ok || key.isZero() {
					continue
				}
				var keyAddrs bitSet
				f.collectMethodValAliasedAddrHolders(exit, key, &keyAddrs)
				out.mut.union(f.withoutUnknownAddr(keyAddrs))

				for _, target := range f.expandAliasedReadTargets(key, exit) {
					if !localDefs[target.root] {
						out.refs.set(f.refKeys.internKey(target))
						continue
					}
					var targetTaint holderTaint
					exit.collectOverlappingHolderTaint(target, &targetTaint)
					absorbDirect(targetTaint)
					addReverseOuterRefs(&out.refs, target)
				}
			}
			for len(retRefWork) > 0 {
				id := retRefWork[len(retRefWork)-1]
				retRefWork = retRefWork[:len(retRefWork)-1]
				key, ok := f.refKeys.keyOf(id)
				if !ok || key.isZero() {
					continue
				}
				for _, target := range f.expandAliasedReadTargets(key, exit) {
					if !localDefs[target.root] {
						out.retRefs.set(f.refKeys.internKey(target))
						continue
					}
					var targetTaint holderTaint
					exit.collectOverlappingHolderTaint(target, &targetTaint)
					if targetTaint.returns != nil && !targetTaint.returns.isEmpty() {
						absorbDirect(*targetTaint.returns)
					}
					targetTaint.refs.forEach(addOrEnqueueRetRef)
					addReverseOuterRefs(&out.retRefs, target)
				}
			}
		}

		if len(matchWrites) == 0 {
			break
		}

		// Snapshot accumulated writes and re-resolve ALL refs/retRefs (including
		// already-visited local refs) against them to a monotone fixpoint before
		// localDefs are dropped so multi-level local write chains (a -> b -> c)
		// resolve completely and deterministically.
		entries := make([]writeEntry, 0, len(matchWrites))
		for wTarget, wt := range matchWrites {
			if wTarget.isZero() || wt.isEmpty() {
				continue
			}
			entries = append(entries, writeEntry{
				target:          wTarget,
				expandedTargets: f.expandAliasedTargets(wTarget, exit),
				wt:              wt,
			})
		}
		if len(entries) == 0 {
			break
		}

		prevMut := out.mut.clone()
		prevNonNil := out.nonNilWrites.clone()
		prevRefs := out.refs.clone()
		prevRetRefs := out.retRefs.clone()
		prevStarWrites := out.starWrites.clone()
		prevLocalStarWrites := localStarWrites.clone()
		prevVisitedRefs := visitedRefs.clone()
		prevVisitedRetRefs := visitedRetRefs.clone()
		prevOwnWrites := cloneWriteMap(ownWrites)
		prevMatchWrites := cloneWriteMap(matchWrites)
		prevReturns := cloneHolderTaintPtr(out.returns)

		var allRefs bitSet
		allRefs.union(visitedRefs)
		allRefs.union(out.refs)
		allRefs.forEach(func(vid pathID) {
			vk, ok := f.refKeys.keyOf(vid)
			if !ok || vk.isZero() {
				return
			}
			readTargets := f.expandAliasedReadTargets(vk, exit)
			for _, e := range entries {
				if !holderKeyListsOverlap(readTargets, e.expandedTargets) {
					continue
				}
				wt := e.wt
				absorbDirect(holderTaint{
					mut:          wt.mut,
					nonNilWrites: wt.nonNilWrites,
					refs:         wt.refs,
					retRefs:      wt.retRefs,
					starWrites:   wt.starWrites,
					writes:       wt.writes,
					returns:      wt.returns,
				})
				if !wt.addrs.isEmpty() && holderKeyListHasPrefix(readTargets, e.expandedTargets) {
					out.mut.union(f.withoutUnknownAddr(wt.addrs))
				}
			}
		})

		var allRetRefs bitSet
		allRetRefs.union(visitedRetRefs)
		allRetRefs.union(out.retRefs)
		allRetRefs.forEach(func(vid pathID) {
			vk, ok := f.refKeys.keyOf(vid)
			if !ok || vk.isZero() {
				return
			}
			readTargets := f.expandAliasedReadTargets(vk, exit)
			for _, e := range entries {
				if !holderKeyListsOverlap(readTargets, e.expandedTargets) {
					continue
				}
				wt := e.wt
				if wt.returns != nil && !wt.returns.isEmpty() {
					absorbDirect(*wt.returns)
				}
				wt.refs.forEach(addOrEnqueueRetRef)
			}
		})

		changed := len(refWork) > 0 || len(retRefWork) > 0 ||
			!out.mut.equal(prevMut) ||
			!out.nonNilWrites.equal(prevNonNil) ||
			!out.refs.equal(prevRefs) ||
			!out.retRefs.equal(prevRetRefs) ||
			!out.starWrites.equal(prevStarWrites) ||
			!localStarWrites.equal(prevLocalStarWrites) ||
			!visitedRefs.equal(prevVisitedRefs) ||
			!visitedRetRefs.equal(prevVisitedRetRefs) ||
			!writeMapsEqual(ownWrites, prevOwnWrites) ||
			!writeMapsEqual(matchWrites, prevMatchWrites) ||
			!holderTaintPtrsEqual(out.returns, prevReturns)
		if !changed {
			break
		}
	}

	if !localStarWrites.isEmpty() && f.starKeys != nil {
		localStarWrites.forEach(func(id pathID) {
			sk, ok := f.starKeys.keyOf(id)
			if !ok || sk.ref.isZero() || sk.elemType == nil {
				return
			}
			var addrs bitSet
			emitOuterStar := func(outerKey holderKey) {
				out.starWrites.set(f.starKeys.internKey(starWriteKey{
					ref:              outerKey,
					elemType:         sk.elemType,
					guaranteedNonNil: sk.guaranteedNonNil,
				}))
			}
			readTargets := f.expandAliasedReadTargets(sk.ref, exit)
			for _, target := range readTargets {
				if !localDefs[target.root] {
					emitOuterStar(target)
					continue
				}
				exit.collectOverlappingAddrHolders(target, &addrs)
				forEachReverseOuterKey(localToOuter, target, emitOuterStar)
			}
			for wTarget, wt := range matchWrites {
				if (wt.addrs.isEmpty() && wt.addrRefs.isEmpty()) || !holderKeyListsOverlap(readTargets, f.expandAliasedTargets(wTarget, exit)) {
					continue
				}
				addrs.union(wt.addrs)
				wt.addrRefs.forEach(func(aid pathID) {
					if ak, ok := f.refKeys.keyOf(aid); ok && !ak.isZero() {
						for _, target := range f.expandAliasedReadTargets(ak, exit) {
							if !localDefs[target.root] {
								emitOuterStar(target)
							} else {
								exit.collectOverlappingAddrHolders(target, &addrs)
							}
						}
					}
				})
			}
			if !exit.reachable || f.hasUnknownAddr(addrs) {
				for _, obj := range f.addrTakenObjs {
					f.recordStarWriteObj(obj, sk.elemType, sk.guaranteedNonNil, localDefs, &out.mut, &out.nonNilWrites)
				}
				return
			}
			addrs.forEach(func(mid pathID) {
				f.recordStarWriteObj(f.mutVars.objOf(mid), sk.elemType, sk.guaranteedNonNil, localDefs, &out.mut, &out.nonNilWrites)
			})
		})
	}

	if writeDepth > 0 && len(ownWrites) > 0 {
		var resolvedWrites closureWriteMap
		for wTarget, wt := range ownWrites {
			if wTarget.isZero() || wt.isEmpty() {
				continue
			}
			var outerTargets []holderKey
			if !localDefs[wTarget.root] {
				outerTargets = append(outerTargets, wTarget)
			} else {
				for _, ot := range f.expandAliasedTargets(wTarget, exit) {
					if !localDefs[ot.root] {
						outerTargets = append(outerTargets, ot)
					}
				}
				for lk, outers := range localToOuter {
					if lk.isPrefixOf(wTarget) {
						rel := lk.relativeSuffix(wTarget)
						for o := range outers {
							outerTargets = append(outerTargets, o.join(rel))
						}
					}
				}
			}
			if len(outerTargets) == 0 {
				continue
			}
			resolvedWT := f.resolveLocalWriteTaint(wt, exit, localDefs, localToOuter, retDepth, writeDepth-1)
			if resolvedWT.isEmpty() {
				continue
			}
			for _, ot := range outerTargets {
				addWriteTaint(&resolvedWrites, ot, resolvedWT)
			}
		}
		out.writes = resolvedWrites
	} else {
		out.writes = nil
	}

	if retDepth > 0 && out.returns != nil && !out.returns.isEmpty() {
		r := f.resolveLocalHolderTaintWithWrites(*out.returns, exit, localDefs, localToOuter, matchWrites, retDepth-1, writeDepth)
		if !r.isEmpty() {
			out.returns = &r
		} else {
			out.returns = nil
		}
	} else {
		out.returns = nil
	}

	out.nonNilWrites.andNot(out.mut)
	return capHolderTaint(out, maxReturnTaintDepth, maxWriteTaintDepth)
}

func (f *funcFlow) resolveLocalWriteTaint(
	wt writeTaint,
	exit flowState,
	localDefs map[types.Object]bool,
	localToOuter map[holderKey]map[holderKey]bool,
	retDepth, writeDepth int,
) writeTaint {
	ct := f.resolveLocalHolderTaint(holderTaint{
		mut:          wt.mut,
		nonNilWrites: wt.nonNilWrites,
		refs:         wt.refs,
		retRefs:      wt.retRefs,
		starWrites:   wt.starWrites,
		writes:       wt.writes,
		returns:      wt.returns,
	}, exit, localDefs, localToOuter, retDepth, writeDepth)
	addrs := wt.addrs.clone()
	var addrRefs bitSet
	wt.addrRefs.forEach(func(id pathID) {
		ak, ok := f.refKeys.keyOf(id)
		if !ok || ak.isZero() {
			return
		}
		if !localDefs[ak.root] {
			addrRefs.set(id)
			return
		}
		for _, target := range f.expandAliasedReadTargets(ak, exit) {
			if !localDefs[target.root] {
				addrRefs.set(f.refKeys.internKey(target))
				continue
			}
			exit.collectOverlappingAddrHolders(target, &addrs)
			forEachReverseOuterKey(localToOuter, target, func(k holderKey) {
				addrRefs.set(f.refKeys.internKey(k))
			})
		}
	})
	return writeTaint{
		mut:          ct.mut,
		nonNilWrites: ct.nonNilWrites,
		refs:         ct.refs,
		retRefs:      ct.retRefs,
		starWrites:   ct.starWrites,
		writes:       ct.writes,
		returns:      ct.returns,
		addrs:        addrs,
		addrRefs:     addrRefs,
	}
}

func remapPathSet(src bitSet, srcTable, dstTable *pathTable, internMissing bool) bitSet {
	var out bitSet
	if src.isEmpty() || srcTable == nil || dstTable == nil {
		return out
	}
	src.forEach(func(id pathID) {
		obj := srcTable.objOf(id)
		if obj == nil {
			return
		}
		if internMissing {
			out.set(dstTable.internVar(obj))
		} else if dstID, ok := dstTable.lookupVar(obj); ok {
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
		remapped := remapPathSet(bs, srcTable, dstTable, internMissing)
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

func (f *funcFlow) forEachCallAddrArg(call *ast.CallExpr, fn func(arg ast.Expr)) {
	if call == nil {
		return
	}
	if selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[selExpr]; sel != nil && sel.Kind() == types.MethodVal {
			fn(selExpr.X)
		}
	}
	errorsAsAddr, _ := errorsAsAddrAndTarget(f.info, call)
	for _, arg := range call.Args {
		if errorsAsAddr != nil && unwrapParen(arg) == errorsAsAddr {
			continue
		}
		fn(arg)
	}
}

func (f *funcFlow) walkExprDirectAddrs(expr ast.Expr, fn func(types.Object)) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			// Nested real calls already ran their own killCallAddrEffects when
			// evaluated; stop descending if the nested call's result type cannot
			// forward an address to the outer call (matching exprAddrHolders).
			if isRealCall(f.info, x) {
				if resType := f.info.TypeOf(x); resType != nil && !f.canHoldAddr(resType) {
					return false
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if id := baseIdentOf(x.X); id != nil {
					if obj := f.info.ObjectOf(id); obj != nil {
						fn(obj)
					}
				}
			}
		}
		return true
	})
}

func (f *funcFlow) killCallAddrEffects(call *ast.CallExpr, state *flowState, recorded map[types.Object]bool) {
	curPkg := f.curPkg()
	killMatchingAddrTaken := func(t types.Type) {
		if len(f.addrTakenObjs) == 0 || t == nil {
			return
		}
		for _, obj := range f.addrTakenObjs {
			if typeMayContainPtrTo(t, obj.Type(), curPkg) {
				f.killVar(state, obj)
				if recorded != nil {
					recorded[obj] = true
				}
			}
		}
	}
	handleArg := func(arg ast.Expr) {
		f.walkExprDirectAddrs(arg, func(obj types.Object) {
			f.killVar(state, obj)
			if recorded != nil {
				recorded[obj] = true
			}
		})
		held := f.exprAddrHolders(arg, *state)
		if !held.isEmpty() {
			f.killMutatedSet(held, state, recorded)
		}
		if len(f.addrTakenObjs) > 0 {
			argType := f.info.TypeOf(arg)
			if f.hasUnknownAddr(held) || isDirectUnsafePointer(argType) {
				killMatchingAddrTaken(argType)
			}
		}
	}

	if selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[selExpr]; sel != nil && sel.Kind() == types.MethodVal {
			if key, recvType, idxExprs, hasPath := f.methodValReceiverPath(selExpr); hasPath {
				f.walkExprDirectAddrs(selExpr.X, func(obj types.Object) {
					f.killVar(state, obj)
					if recorded != nil {
						recorded[obj] = true
					}
				})
				if f.canHoldAddr(recvType) {
					var held bitSet
					f.collectAliasedAddrHolders(*state, key, &held)
					if !held.isEmpty() {
						f.killMutatedSet(held, state, recorded)
					}
					if len(f.addrTakenObjs) > 0 && (f.hasUnknownAddr(held) || isDirectUnsafePointer(recvType)) {
						killMatchingAddrTaken(recvType)
					}
				}
				for _, idx := range idxExprs {
					held := f.exprAddrHolders(idx, *state)
					if !held.isEmpty() {
						f.killMutatedSet(held, state, recorded)
					}
					if len(f.addrTakenObjs) > 0 {
						idxType := f.info.TypeOf(idx)
						if f.hasUnknownAddr(held) || isDirectUnsafePointer(idxType) {
							killMatchingAddrTaken(idxType)
						}
					}
				}
			} else {
				handleArg(selExpr.X)
			}
		}
	}

	errorsAsAddr, errorsAsTargetID := errorsAsAddrAndTarget(f.info, call)
	for _, arg := range call.Args {
		if errorsAsAddr != nil && unwrapParen(arg) == errorsAsAddr {
			if errorsAsTargetID != nil {
				if pid, ok := f.paths.lookupVar(f.info.ObjectOf(errorsAsTargetID)); ok {
					state.clearKnownNilOnPossibleNonNilWrite(pid)
				}
			}
			continue
		}
		handleArg(arg)
	}
	f.widenCallMutableAddrHolders(call, state)
}

// widenCallMutableAddrHolders unions unknownAddrVar into any local address
// holder (and its aliases) that call can mutate via address-of (&pp, &box) or
// a mutable address-capable container/receiver (chan **S, []**S, map[K]**S,
// *Box, any), preserving monotone fallback in killIndirectWrite.
func (f *funcFlow) widenCallMutableAddrHolders(call *ast.CallExpr, state *flowState) {
	if call == nil || len(f.addrTakenObjs) == 0 {
		return
	}
	var unk bitSet
	unk.set(f.unknownAddrID())
	widenKey := func(key holderKey) {
		for _, k := range f.expandAliasedReadTargets(key, *state) {
			state.addAddrHolders(k, unk)
		}
	}
	var widenExpr func(expr ast.Expr)
	widenExpr = func(expr ast.Expr) {
		if expr == nil {
			return
		}
		ast.Inspect(expr, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				if isRealCall(f.info, x) {
					if resType := f.info.TypeOf(x); resType != nil && !f.hasMutableAddrContainer(resType) {
						return false
					}
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
					if key, _, idxExprs, ok := f.holderPathOf(x.X); ok {
						if f.canHoldAddr(f.info.TypeOf(x.X)) {
							widenKey(key)
						}
						for _, idx := range idxExprs {
							widenExpr(idx)
						}
						return false
					}
				}
			case *ast.SelectorExpr:
				if key, _, idxExprs, ok := f.holderPathOf(x); ok {
					if f.hasMutableAddrContainer(f.info.TypeOf(x)) {
						widenKey(key)
					}
					for _, idx := range idxExprs {
						widenExpr(idx)
					}
					return false
				}
			case *ast.Ident:
				if key, _, _, ok := f.holderPathOf(x); ok && f.hasMutableAddrContainer(f.info.TypeOf(x)) {
					widenKey(key)
				}
			}
			return true
		})
	}

	if selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[selExpr]; sel != nil && sel.Kind() == types.MethodVal {
			if key, recvType, _, hasPath := f.methodValReceiverPath(selExpr); hasPath {
				widen := f.hasMutableAddrContainer(recvType)
				if !widen && f.canHoldAddr(recvType) {
					if fn, ok := sel.Obj().(*types.Func); ok {
						if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && isPointerType(sig.Recv().Type()) {
							widen = true
						}
					}
				}
				if widen {
					widenKey(key)
				}
			} else {
				widenExpr(selExpr.X)
			}
		}
	}

	errorsAsAddr, _ := errorsAsAddrAndTarget(f.info, call)
	for _, arg := range call.Args {
		if errorsAsAddr != nil && unwrapParen(arg) == errorsAsAddr {
			continue
		}
		widenExpr(arg)
	}
}

func (f *funcFlow) callCanMutateAnyTargetViaAddr(call *ast.CallExpr, targets map[types.Object]bool) bool {
	curPkg := f.curPkg()
	found := false
	f.forEachCallAddrArg(call, func(arg ast.Expr) {
		if found {
			return
		}
		f.walkExprDirectAddrs(arg, func(obj types.Object) {
			if targets[obj] {
				found = true
			}
		})
		if found {
			return
		}
		var held bitSet
		if f.mayFlowTaint.reachable {
			held = f.exprAddrHolders(arg, f.mayFlowTaint)
			if !held.isEmpty() {
				for obj := range targets {
					if id, ok := f.mutVars.lookupVar(obj); ok && held.has(id) {
						found = true
						return
					}
				}
			}
		}
		argType := f.info.TypeOf(arg)
		if f.mayFlowTaint.reachable && !f.hasUnknownAddr(held) && !isDirectUnsafePointer(argType) {
			return
		}
		for obj := range targets {
			if f.addrTakenSet[obj] && typeMayContainPtrTo(argType, obj.Type(), curPkg) {
				found = true
				return
			}
		}
	})
	return found
}

func (f *funcFlow) applyInvokedTaint(taint holderTaint, state *flowState, recorded map[types.Object]bool) {
	if taint.isEmpty() {
		return
	}
	expanded := f.expandInvokedTaint(taint, *state)
	f.killMutatedSet(expanded.mut, state, recorded)
	f.clearKnownNilSet(expanded.nonNilWrites, state)
	f.applyExpandedWrites(expanded.writes, state)
}

func (f *funcFlow) applyInvokedWritesOnly(taint holderTaint, state *flowState) {
	if taint.isEmpty() {
		return
	}
	expanded := f.expandTaint(taint, *state)
	f.applyExpandedWrites(expanded.writes, state)
}

func (f *funcFlow) applyExpandedWrites(writes closureWriteMap, state *flowState) {
	if len(writes) == 0 {
		return
	}
	// Expand each per-write RHS against a fixed snapshot so map iteration order
	// does not introduce nondeterminism across targets.
	type resolvedWrite struct {
		target holderKey
		taint  holderTaint
		addrs  bitSet
	}
	resolved := make([]resolvedWrite, 0, len(writes))
	for target, wt := range writes {
		if target.isZero() || wt.isEmpty() {
			continue
		}
		var ct holderTaint
		if wt.hasClosureTaint() {
			ct = f.expandTaint(holderTaint{
				mut:          wt.mut,
				nonNilWrites: wt.nonNilWrites,
				refs:         wt.refs,
				retRefs:      wt.retRefs,
				starWrites:   wt.starWrites,
				writes:       wt.writes,
				returns:      wt.returns,
			}, *state)
		}
		addrs := wt.addrs.clone()
		wt.addrRefs.forEach(func(id pathID) {
			if key, ok := f.refKeys.keyOf(id); ok {
				f.collectAliasedAddrHolders(*state, key, &addrs)
			}
		})
		resolved = append(resolved, resolvedWrite{
			target: target,
			taint:  ct,
			addrs:  addrs,
		})
	}
	for _, rw := range resolved {
		targets := f.expandAliasedTargets(rw.target, *state)
		for _, t := range targets {
			if !rw.taint.isEmpty() {
				state.addHolderTaint(t, rw.taint)
			}
			if !rw.addrs.isEmpty() {
				state.addAddrHolders(t, rw.addrs)
			}
		}
	}
}

func (f *funcFlow) clearKnownNilSet(bs bitSet, state *flowState) {
	if bs.isEmpty() {
		return
	}
	bs.forEach(func(id pathID) {
		obj := f.mutVars.objOf(id)
		if obj == nil {
			return
		}
		if pid, ok := f.paths.lookupVar(obj); ok {
			state.clearKnownNilOnPossibleNonNilWrite(pid)
		}
	})
}

func (f *funcFlow) killMutatedSet(mut bitSet, state *flowState, recorded map[types.Object]bool) {
	if mut.isEmpty() {
		return
	}
	mut.forEach(func(id pathID) {
		obj := f.mutVars.objOf(id)
		if obj == nil || obj == unknownAddrVar {
			return
		}
		f.killVar(state, obj)
		if recorded != nil {
			recorded[obj] = true
		}
	})
}

func relativeSuffixOrRoot(srcKey, k holderKey) string {
	if srcKey.isPrefixOf(k) {
		return srcKey.relativeSuffix(k)
	}
	return ""
}

func (f *funcFlow) expandAliasedTargets(key holderKey, state flowState) []holderKey {
	if key.isZero() {
		return nil
	}
	key = capHolderKey(key)
	if len(state.holderAliases) == 0 {
		return []holderKey{key}
	}
	out := []holderKey{key}
	seen := map[holderKey]bool{key: true}
	for i := 0; i < len(out); i++ {
		cur := out[i]
		for aliasKey, aliasTargets := range state.holderAliases {
			if !aliasKey.isPrefixOf(cur) {
				continue
			}
			rel := aliasKey.relativeSuffix(cur)
			aliasTargets.forEach(func(refID pathID) {
				baseKey, ok := f.refKeys.keyOf(refID)
				if !ok || baseKey.isZero() {
					return
				}
				expanded := baseKey.join(rel)
				if !seen[expanded] {
					seen[expanded] = true
					out = append(out, expanded)
				}
			})
		}
	}
	return out
}

// expandAliasedReadTargets expands key for holder reads and call-arg/receiver
// queries by following BOTH prefix aliases (aliasKey.isPrefixOf(cur)) and
// descendant aliases (cur.isPrefixOf(aliasKey), e.g. querying `h` reaches `srv`
// via `h.srv -> srv`). Write targets continue to use prefix-only
// expandAliasedTargets so sibling field writes never corrupt unrelated aliases.
func (f *funcFlow) expandAliasedReadTargets(key holderKey, state flowState) []holderKey {
	if key.isZero() {
		return nil
	}
	key = capHolderKey(key)
	if len(state.holderAliases) == 0 {
		return []holderKey{key}
	}
	out := []holderKey{key}
	seen := map[holderKey]bool{key: true}
	for i := 0; i < len(out); i++ {
		cur := out[i]
		for aliasKey, aliasTargets := range state.holderAliases {
			var rel string
			switch {
			case aliasKey.isPrefixOf(cur):
				rel = aliasKey.relativeSuffix(cur)
			case cur.isPrefixOf(aliasKey):
				rel = ""
			default:
				continue
			}
			aliasTargets.forEach(func(refID pathID) {
				baseKey, ok := f.refKeys.keyOf(refID)
				if !ok || baseKey.isZero() {
					return
				}
				expanded := baseKey.join(rel)
				if !seen[expanded] {
					seen[expanded] = true
					out = append(out, expanded)
				}
			})
		}
	}
	return out
}

func (f *funcFlow) collectAliasedHolderTaint(state flowState, query holderKey, out *holderTaint) {
	for _, q := range f.expandAliasedReadTargets(query, state) {
		state.collectOverlappingHolderTaint(q, out)
	}
}

func (f *funcFlow) collectAliasedAddrHolders(state flowState, query holderKey, out *bitSet) {
	for _, q := range f.expandAliasedReadTargets(query, state) {
		state.collectOverlappingAddrHolders(q, out)
	}
}

func isRefHolderType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Chan, *types.Map, *types.Slice, *types.Interface:
		return true
	default:
		return false
	}
}

// peelRefAliasExpr strips parentheses, single-argument type conversions whose
// target type can hold a closure or tracked address, and type assertions whose
// asserted type can hold a closure or tracked address, so reference-holder
// alias tracking sees through wrappers like Resetter(srv), (*ResetServer)(x),
// and x.(*ResetServer).
func (f *funcFlow) peelRefAliasExpr(expr ast.Expr) ast.Expr {
	cur := expr
	for cur != nil {
		cur = unwrapParen(cur)
		switch e := cur.(type) {
		case *ast.CallExpr:
			if len(e.Args) != 1 {
				return cur
			}
			tv, ok := f.info.Types[e.Fun]
			if !ok || !tv.IsType() || (!f.canHoldClosure(tv.Type) && !f.canHoldAddr(tv.Type)) {
				return cur
			}
			argType := f.info.TypeOf(e.Args[0])
			if argType != nil && !f.canHoldClosure(argType) && !f.canHoldAddr(argType) {
				return cur
			}
			cur = e.Args[0]
		case *ast.TypeAssertExpr:
			if e.Type == nil {
				return cur
			}
			tv, ok := f.info.Types[e.Type]
			if !ok || (!f.canHoldClosure(tv.Type) && !f.canHoldAddr(tv.Type)) {
				return cur
			}
			cur = e.X
		case *ast.SliceExpr:
			tv, ok := f.info.Types[e]
			if !ok || (!f.canHoldClosure(tv.Type) && !f.canHoldAddr(tv.Type)) {
				return cur
			}
			cur = e.X
		default:
			return cur
		}
	}
	return cur
}

func (f *funcFlow) prescanRefHolderCopy(lhs, rhs []ast.Expr) {
	for i := range lhs {
		if _, _, _, dstOK := f.holderPathOf(lhs[i]); !dstOK {
			continue
		}
		src := f.peelRefAliasExpr(rhs[i])
		if _, isMethodVal := f.methodValAliasTarget(src); isMethodVal {
			f.hasHolderAddr = true
			return
		}
		if _, srcExact, idxExprs, srcOK := f.holderPathOf(src); !srcOK || !srcExact || len(idxExprs) > 0 {
			continue
		}
		srcType := f.info.TypeOf(src)
		if isRefHolderType(srcType) && (f.canHoldClosure(srcType) || f.canHoldAddr(srcType)) {
			f.hasHolderAddr = true
			return
		}
	}
}

func collectHolderSubtree(state flowState, q holderKey, wantTaint, wantAddrs bool, snap *holderSubtree) {
	collectHolderSubtreeAt(state, q, "", false, wantTaint, wantAddrs, snap)
}

func joinHolderSuffix(base, rel string) string {
	if base == "" {
		return rel
	}
	if rel == "" {
		return base
	}
	return base + "." + rel
}

func collectHolderSubtreeAt(state flowState, q holderKey, baseSuffix string, flatten, wantTaint, wantAddrs bool, snap *holderSubtree) {
	suffixFor := func(k holderKey) string {
		if flatten {
			return baseSuffix
		}
		return joinHolderSuffix(baseSuffix, relativeSuffixOrRoot(q, k))
	}
	if wantTaint {
		for k, bs := range state.holderMutates {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{mut: bs})
			}
		}
		for k, bs := range state.holderNonNilWrites {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{nonNilWrites: bs})
			}
		}
		for k, rs := range state.holderRefs {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{refs: rs})
			}
		}
		for k, rs := range state.holderRetRefs {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{retRefs: rs})
			}
		}
		for k, sw := range state.holderStarWrites {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{starWrites: sw})
			}
		}
		for k, ws := range state.holderWrites {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{writes: ws})
			}
		}
		for k, ret := range state.holderReturns {
			if k.overlaps(q) {
				r := ret
				snap.addTaint(suffixFor(k), holderTaint{returns: &r})
			}
		}
	}
	if wantAddrs {
		for k, bs := range state.addrHolders {
			if k.overlaps(q) {
				snap.addAddrs(suffixFor(k), bs)
			}
		}
	}
}

func (f *funcFlow) clearHolderSubtree(state *flowState, prefix holderKey) {
	if prefix.isZero() {
		return
	}
	f.materializeAndDetachIncomingAliases(state, []holderKey{prefix})
	state.deleteHolderSubtree(prefix)
	state.deleteAddrSubtree(prefix)
	state.deleteHolderAliasSubtree(prefix)
}

// materializeAndDetachIncomingAliases prepares state for strongly overwriting
// every holder subtree in prefixes: for every non-overwritten alias key `a`
// pointing to an overwritten target `t` (prefix.isPrefixOf(t)), it copies `t`'s
// current taint and address holders from overwritten targets onto `a`,
// preserves surviving outgoing aliases and sibling alias links (preserving
// exact sub-paths capped at maxHolderKeyDepth), then drops the stale `a -> t`
// edge.
func (f *funcFlow) materializeAndDetachIncomingAliases(state *flowState, prefixes []holderKey) {
	if len(state.holderAliases) == 0 || len(prefixes) == 0 {
		return
	}
	isCleared := func(k holderKey) bool {
		for _, p := range prefixes {
			if p.isPrefixOf(k) {
				return true
			}
		}
		return false
	}

	type incomingEdge struct {
		aliasKey  holderKey
		targetKey holderKey
		targetID  pathID
	}
	var edges []incomingEdge
	siblingsByTarget := make(map[holderKey][]holderKey)

	for aliasKey, targets := range state.holderAliases {
		if isCleared(aliasKey) {
			continue
		}
		targets.forEach(func(refID pathID) {
			targetKey, ok := f.refKeys.keyOf(refID)
			if !ok || targetKey.isZero() || !isCleared(targetKey) {
				return
			}
			edges = append(edges, incomingEdge{
				aliasKey:  aliasKey,
				targetKey: targetKey,
				targetID:  refID,
			})
			siblingsByTarget[targetKey] = append(siblingsByTarget[targetKey], aliasKey)
		})
	}
	if len(edges) == 0 {
		return
	}

	type materializedAdd struct {
		dst   holderKey
		taint holderTaint
		addrs bitSet
		alias bitSet
	}
	var adds []materializedAdd

	for _, e := range edges {
		var snap holderSubtree
		for _, q := range f.expandAliasedTargets(e.targetKey, *state) {
			if !isCleared(q) {
				if q != e.aliasKey {
					var bs bitSet
					bs.set(f.refKeys.internKey(q))
					snap.addAliases("", bs)
				}
				continue
			}
			collectHolderSubtree(*state, q, true, true, &snap)
		}

		for k, bs := range state.holderAliases {
			if !e.targetKey.isPrefixOf(k) {
				continue
			}
			rel := e.targetKey.relativeSuffix(k)
			dst := e.aliasKey.join(rel)
			var kept bitSet
			bs.forEach(func(refID pathID) {
				refKey, ok := f.refKeys.keyOf(refID)
				if !ok || refKey.isZero() {
					return
				}
				if !isCleared(refKey) {
					if refKey != dst {
						kept.set(refID)
					}
					return
				}
				if e.targetKey.isPrefixOf(refKey) {
					remapped := e.aliasKey.join(e.targetKey.relativeSuffix(refKey))
					if remapped != dst {
						kept.set(f.refKeys.internKey(remapped))
					}
					return
				}
				for _, tr := range f.expandAliasedTargets(refKey, *state) {
					if !isCleared(tr) {
						if tr != dst {
							kept.set(f.refKeys.internKey(tr))
						}
						continue
					}
					var trTaint holderTaint
					state.collectOverlappingHolderTaint(tr, &trTaint)
					snap.addTaint(rel, trTaint)
					var trAddrs bitSet
					state.collectOverlappingAddrHolders(tr, &trAddrs)
					snap.addAddrs(rel, trAddrs)
				}
			})
			snap.addAliases(rel, kept)
		}

		for _, sib := range siblingsByTarget[e.targetKey] {
			if sib == e.aliasKey {
				continue
			}
			var bs bitSet
			bs.set(f.refKeys.internKey(sib))
			snap.addAliases("", bs)
		}

		for suffix, taint := range snap.taints {
			adds = append(adds, materializedAdd{dst: e.aliasKey.join(suffix), taint: taint})
		}
		for suffix, addrs := range snap.addrs {
			adds = append(adds, materializedAdd{dst: e.aliasKey.join(suffix), addrs: addrs})
		}
		for suffix, aliases := range snap.aliases {
			adds = append(adds, materializedAdd{dst: e.aliasKey.join(suffix), alias: aliases})
		}
	}

	for _, e := range edges {
		bs, ok := state.holderAliases[e.aliasKey]
		if !ok {
			continue
		}
		bs.clear(e.targetID)
		if bs.isEmpty() {
			delete(state.holderAliases, e.aliasKey)
		} else {
			state.holderAliases[e.aliasKey] = bs
		}
	}

	for _, add := range adds {
		if !add.taint.isEmpty() {
			state.addHolderTaint(add.dst, add.taint)
		}
		if !add.addrs.isEmpty() {
			state.addAddrHolders(add.dst, add.addrs)
		}
		if !add.alias.isEmpty() {
			state.addHolderAliases(add.dst, add.alias)
		}
	}
}

// linkRefHolderAlias records a may-alias edge (dst -> src) when assigning a
// reference container (pointer, channel, map, or slice) capable of holding a
// closure or tracked address between two exact holder paths. Because both
// holder reads and writes expand aliases via expandAliasedTargets, mutations
// through dst propagate to src and mutations through src are observed via dst
// without preserving stale field taint when src's fields are later overwritten.
func (f *funcFlow) linkRefHolderAlias(lhs, rhs ast.Expr, clearedPrefixes []holderKey, out *flowState) {
	if lhs == nil || rhs == nil {
		return
	}
	dstKey, _, _, dstOK := f.holderPathOf(lhs)
	if !dstOK {
		return
	}
	dstKey = capHolderKey(dstKey)
	if dstType := f.lhsTargetType(lhs); dstType != nil && !f.canHoldClosure(dstType) && !f.canHoldAddr(dstType) {
		return
	}
	src := f.peelRefAliasExpr(rhs)
	if recvKey, ok := f.methodValAliasTarget(src); ok {
		if dstKey == recvKey || isKeyCleared(recvKey, clearedPrefixes) {
			return
		}
		var dstToRecv bitSet
		dstToRecv.set(f.refKeys.internKey(recvKey))
		out.addHolderAliases(dstKey, dstToRecv)
		return
	}
	srcKey, srcExact, idxExprs, srcOK := f.holderPathOf(src)
	if !srcOK || !srcExact || len(idxExprs) > 0 {
		return
	}
	srcKey = capHolderKey(srcKey)
	if dstKey == srcKey {
		return
	}
	if isKeyCleared(srcKey, clearedPrefixes) {
		return
	}
	srcType := f.info.TypeOf(src)
	if !isRefHolderType(srcType) || (!f.canHoldClosure(srcType) && !f.canHoldAddr(srcType)) {
		return
	}
	var dstToSrc bitSet
	dstToSrc.set(f.refKeys.internKey(srcKey))
	out.addHolderAliases(dstKey, dstToSrc)
}

// methodValAliasTarget reports whether expr is a bound method value (e.g.
// b.Clear or srv.Reset) whose receiver is a tracked reference/pointer closure-
// or address-holder at an exact selector path, returning the receiver key so
// the method value observes subsequent receiver mutations until rebind.
func (f *funcFlow) methodValAliasTarget(expr ast.Expr) (holderKey, bool) {
	selExpr, ok := unwrapParen(expr).(*ast.SelectorExpr)
	if !ok {
		return holderKey{}, false
	}
	sel := f.info.Selections[selExpr]
	if sel == nil || sel.Kind() != types.MethodVal {
		return holderKey{}, false
	}
	baseKey, baseExact, idxExprs, hasBase := f.holderPathOf(selExpr.X)
	if !hasBase || !baseExact || len(idxExprs) > 0 {
		return holderKey{}, false
	}
	promotedNames, effRecvType := promotedReceiverSelection(sel)
	if len(promotedNames) > 0 {
		baseKey = baseKey.join(strings.Join(promotedNames, "."))
	}
	if !f.canHoldClosure(effRecvType) && !f.canHoldAddr(effRecvType) {
		return holderKey{}, false
	}
	isPtrRecv := isRefHolderType(effRecvType)
	if !isPtrRecv {
		if fn, ok := sel.Obj().(*types.Func); ok {
			if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil {
				isPtrRecv = isPointerType(sig.Recv().Type())
			}
		}
	}
	if !isPtrRecv {
		return holderKey{}, false
	}
	return capHolderKey(baseKey), true
}

func isKeyCleared(key holderKey, clearedPrefixes []holderKey) bool {
	for _, p := range clearedPrefixes {
		if p.isPrefixOf(key) {
			return true
		}
	}
	return false
}

func (f *funcFlow) filterClearedAliases(aliases bitSet, clearedPrefixes []holderKey) bitSet {
	if aliases.isEmpty() || len(clearedPrefixes) == 0 {
		return aliases
	}
	var out bitSet
	aliases.forEach(func(id pathID) {
		if k, ok := f.refKeys.keyOf(id); ok && !isKeyCleared(k, clearedPrefixes) {
			out.set(id)
		}
	})
	return out
}

// collectCompositeLitSubtree records per-field (for structs) or container-level
// (for slices/arrays/maps) holder taints, address holders, and ref-holder
// aliases for keyed and positional composite literals (including &T{...}).
func (f *funcFlow) collectCompositeLitSubtree(
	expr ast.Expr,
	prefix string,
	flatten bool,
	state flowState,
	clearedPrefixes []holderKey,
	snap *holderSubtree,
) bool {
	cur := f.peelRefAliasExpr(expr)
	if u, ok := cur.(*ast.UnaryExpr); ok && u.Op == token.AND {
		if inner, isLit := unwrapParen(u.X).(*ast.CompositeLit); isLit {
			cur = inner
		}
	}
	lit, ok := cur.(*ast.CompositeLit)
	if !ok {
		return false
	}
	litType := f.info.TypeOf(lit)
	if litType == nil {
		return false
	}
	if _, isTP := litType.(*types.TypeParam); isTP {
		return false
	}
	underlying := types.Unalias(litType).Underlying()

	addElemAt := func(elem ast.Expr, suffix string, elemFlatten bool) {
		if elem == nil {
			return
		}
		unwrapped := f.peelRefAliasExpr(elem)
		if f.collectCompositeLitSubtree(unwrapped, suffix, elemFlatten, state, clearedPrefixes, snap) {
			return
		}
		if srcKey, srcExact, idxExprs, hasPath := f.holderPathOf(unwrapped); hasPath && len(idxExprs) == 0 {
			elemType := f.info.TypeOf(unwrapped)
			wantTaint := elemType == nil || f.canHoldClosure(elemType)
			wantAddrs := elemType == nil || f.canHoldAddr(elemType)
			for _, q := range f.expandAliasedTargets(srcKey, state) {
				collectHolderSubtreeAt(state, q, suffix, elemFlatten, wantTaint, wantAddrs, snap)
				for k, bs := range state.holderAliases {
					if k.overlaps(q) {
						if filtered := f.filterClearedAliases(bs, clearedPrefixes); !filtered.isEmpty() {
							dstSuffix := suffix
							if !elemFlatten {
								dstSuffix = joinHolderSuffix(suffix, relativeSuffixOrRoot(q, k))
							}
							snap.addAliases(dstSuffix, filtered)
						}
					}
				}
			}
			if srcExact && isRefHolderType(elemType) && (wantTaint || wantAddrs) {
				cappedSrc := capHolderKey(srcKey)
				if !isKeyCleared(cappedSrc, clearedPrefixes) {
					var aliasSet bitSet
					aliasSet.set(f.refKeys.internKey(cappedSrc))
					snap.addAliases(suffix, aliasSet)
				}
			}
			return
		}
		snap.addTaint(suffix, f.exprTaint(unwrapped, state))
		snap.addAddrs(suffix, f.exprAddrHolders(unwrapped, state))
		snap.addAliases(suffix, f.filterClearedAliases(f.exprHolderAliases(unwrapped, state), clearedPrefixes))
	}

	switch u := underlying.(type) {
	case *types.Struct:
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if fid, ok := kv.Key.(*ast.Ident); ok {
					dstSuffix := prefix
					if !flatten {
						dstSuffix = joinHolderSuffix(prefix, fid.Name)
					}
					addElemAt(kv.Value, dstSuffix, flatten)
				}
				continue
			}
			if i < u.NumFields() {
				dstSuffix := prefix
				if !flatten {
					dstSuffix = joinHolderSuffix(prefix, u.Field(i).Name())
				}
				addElemAt(elt, dstSuffix, flatten)
			}
		}
		return true
	case *types.Slice, *types.Array:
		for _, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				addElemAt(kv.Value, prefix, true)
			} else {
				addElemAt(elt, prefix, true)
			}
		}
		return true
	case *types.Map:
		for _, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				addElemAt(kv.Key, prefix, true)
				addElemAt(kv.Value, prefix, true)
			}
		}
		return true
	default:
		return false
	}
}

func (f *funcFlow) exprHolderAliases(expr ast.Expr, state flowState) bitSet {
	var out bitSet
	if expr == nil {
		return out
	}
	cur := f.peelRefAliasExpr(expr)
	switch e := cur.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.AND && !f.errorsAsAddrExprs[e] {
			if key, _, _, ok := f.holderPathOf(e.X); ok {
				t := f.info.TypeOf(e.X)
				if f.canHoldClosure(t) || f.canHoldAddr(t) {
					out.set(f.refKeys.internKey(key))
				}
			}
		}
	case *ast.Ident, *ast.SelectorExpr:
		if recvKey, ok := f.methodValAliasTarget(cur); ok {
			out.set(f.refKeys.internKey(recvKey))
			return out
		}
		if key, _, idxExprs, ok := f.holderPathOf(cur); ok && len(idxExprs) == 0 {
			state.collectOverlappingHolderAliases(key, &out)
		}
	}
	return out
}

func (f *funcFlow) snapshotExprHolders(expr ast.Expr, state flowState, clearedPrefixes []holderKey) holderSubtree {
	var snap holderSubtree
	if expr == nil {
		return snap
	}
	peeled := f.peelRefAliasExpr(expr)
	if f.collectCompositeLitSubtree(peeled, "", false, state, clearedPrefixes, &snap) {
		return snap
	}
	if srcKey, _, idxExprs, ok := f.holderPathOf(peeled); ok && len(idxExprs) == 0 {
		valType := f.info.TypeOf(peeled)
		wantTaint := valType == nil || f.canHoldClosure(valType)
		wantAddrs := valType == nil || f.canHoldAddr(valType)
		for _, q := range f.expandAliasedTargets(srcKey, state) {
			collectHolderSubtreeAt(state, q, "", false, wantTaint, wantAddrs, &snap)
			for k, bs := range state.holderAliases {
				if k.overlaps(q) {
					if filtered := f.filterClearedAliases(bs, clearedPrefixes); !filtered.isEmpty() {
						snap.addAliases(relativeSuffixOrRoot(q, k), filtered)
					}
				}
			}
		}
		return snap
	}
	snap.addTaint("", f.exprTaint(expr, state))
	snap.addAddrs("", f.exprAddrHolders(expr, state))
	snap.addAliases("", f.filterClearedAliases(f.exprHolderAliases(expr, state), clearedPrefixes))
	return snap
}

func (f *funcFlow) applyHolderSubtree(lhs ast.Expr, snap holderSubtree, out *flowState) {
	f.writeHolderSubtree(lhs, snap, out, true)
}

func (f *funcFlow) mergeHolderSubtree(lhs ast.Expr, snap holderSubtree, out *flowState) {
	f.writeHolderSubtree(lhs, snap, out, false)
}

func (f *funcFlow) writeHolderSubtree(lhs ast.Expr, snap holderSubtree, out *flowState, clearExact bool) {
	dstKey, exact, _, ok := f.holderPathOf(lhs)
	if !ok {
		return
	}
	if clearExact && exact {
		f.clearHolderSubtree(out, dstKey)
	}
	lhsType := f.lhsTargetType(lhs)
	aliasedBases := f.expandAliasedTargets(dstKey, *out)
	if len(snap.taints) > 0 && f.canHoldClosure(lhsType) {
		for suffix, taint := range snap.taints {
			if taint.isEmpty() {
				continue
			}
			for _, base := range aliasedBases {
				target := base
				if exact {
					target = base.join(suffix)
				}
				out.addHolderTaint(target, taint)
			}
		}
	}
	if len(snap.addrs) > 0 && f.canHoldAddr(lhsType) {
		for suffix, addrs := range snap.addrs {
			if addrs.isEmpty() {
				continue
			}
			for _, base := range aliasedBases {
				target := base
				if exact {
					target = base.join(suffix)
				}
				out.addAddrHolders(target, addrs)
			}
		}
	}
	if len(snap.aliases) > 0 {
		for suffix, aliases := range snap.aliases {
			if aliases.isEmpty() {
				continue
			}
			target := dstKey
			if exact {
				target = dstKey.join(suffix)
			}
			out.addHolderAliases(target, aliases)
		}
	}
}

func (f *funcFlow) propagateSendTaint(s *ast.SendStmt, state *flowState) {
	if s == nil {
		return
	}
	if taint := f.exprTaint(s.Value, *state); !taint.isEmpty() {
		f.propagateHolderTaint(s.Chan, taint, state)
	}
	if addrs := f.exprAddrHolders(s.Value, *state); !addrs.isEmpty() {
		f.propagateAddrHolders(s.Chan, addrs, state)
	}
}

func (f *funcFlow) propagateCopyTaint(call *ast.CallExpr, state *flowState) {
	if call == nil || len(call.Args) != 2 || !isBuiltinCall(f.info, call, "copy") {
		return
	}
	if taint := f.exprTaint(call.Args[1], *state); !taint.isEmpty() {
		f.propagateHolderTaint(call.Args[0], taint, state)
	}
	if addrs := f.exprAddrHolders(call.Args[1], *state); !addrs.isEmpty() {
		f.propagateAddrHolders(call.Args[0], addrs, state)
	}
}

func (f *funcFlow) propagateHolderTaint(target ast.Expr, taint holderTaint, state *flowState) {
	if target == nil || taint.isEmpty() || !f.canHoldClosure(f.lhsTargetType(target)) {
		return
	}
	if key, _, _, ok := f.holderPathOf(target); ok {
		for _, k := range f.expandAliasedTargets(key, *state) {
			state.addHolderTaint(k, taint)
		}
	}
}

func (f *funcFlow) propagateAddrHolders(target ast.Expr, held bitSet, state *flowState) {
	if target == nil || held.isEmpty() || !f.canHoldAddr(f.lhsTargetType(target)) {
		return
	}
	if key, _, _, ok := f.holderPathOf(target); ok {
		for _, k := range f.expandAliasedTargets(key, *state) {
			state.addAddrHolders(k, held)
		}
	}
}

func (f *funcFlow) exprAddrHolders(expr ast.Expr, state flowState) bitSet {
	var out bitSet
	if expr == nil {
		return out
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if sub, ok := n.(ast.Expr); ok {
			if tv, hasType := f.info.Types[sub]; hasType && tv.IsValue() && tv.Type != nil && !f.canHoldAddr(tv.Type) {
				return false
			}
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				return true
			}
			out.union(f.closureReturnAddrs[x])
			f.closureReturnAddrRefs[x].forEach(func(id pathID) {
				if key, ok := f.refKeys.keyOf(id); ok {
					f.collectAliasedAddrHolders(state, key, &out)
				}
			})
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
				if len(x.Args) == 1 && isDirectUnsafePointer(tv.Type) && len(f.addrTakenObjs) > 0 && !isNilExpr(f.info, x.Args[0]) && !f.canHoldAddr(f.info.TypeOf(x.Args[0])) {
					out.set(f.unknownAddrID())
				}
				for _, arg := range x.Args {
					out.union(f.exprAddrHolders(arg, state))
				}
				return false
			}
			if !isRealCall(f.info, x) {
				if isBuiltinCall(f.info, x, "append") {
					for _, arg := range x.Args {
						out.union(f.exprAddrHolders(arg, state))
					}
				} else if (isBuiltinCall(f.info, x, "recover") || isUnsafeAddrBuiltin(f.info, x)) && len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
					out.set(f.unknownAddrID())
				}
				return false
			}
			if lit, ok := unwrapParen(x.Fun).(*ast.FuncLit); ok && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) {
				out.union(f.closureReturnAddrs[lit])
				f.closureReturnAddrRefs[lit].forEach(func(id pathID) {
					if key, ok := f.refKeys.keyOf(id); ok {
						f.collectAliasedAddrHolders(state, key, &out)
					}
				})
				for _, arg := range x.Args {
					out.union(f.exprAddrHolders(arg, state))
				}
				return false
			}
			errorsAsAddr, _ := errorsAsAddrAndTarget(f.info, x)
			out.union(f.exprAddrHolders(x.Fun, state))
			for _, arg := range x.Args {
				if errorsAsAddr != nil && unwrapParen(arg) == errorsAsAddr {
					continue
				}
				out.union(f.exprAddrHolders(arg, state))
			}
			if len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
				out.set(f.unknownAddrID())
			}
			return false
		case *ast.StarExpr:
			if len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
				out.set(f.unknownAddrID())
			}
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				out.union(f.exprAddrHolders(x.X, state))
				return false
			}
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
					if v, ok := f.info.ObjectOf(id).(*types.Var); ok && isFlowTrackedMutObj(v) {
						out.set(f.mutVars.internVar(v))
					}
				} else if star, isStar := unwrapParen(x.X).(*ast.StarExpr); isStar {
					out.union(f.exprAddrHolders(star.X, state))
					return false
				}
			}
		case *ast.IndexExpr:
			if isContainerIndexExpr(f.info, x) {
				if tv, ok := f.info.Types[x]; ok && tv.IsValue() && tv.Type != nil && f.canHoldAddr(tv.Type) {
					out.union(f.exprAddrHolders(x.X, state))
					return false
				}
			}
		case *ast.SelectorExpr:
			if key, recvType, idxExprs, ok := f.methodValReceiverPath(x); ok {
				if f.canHoldAddr(recvType) {
					f.collectAliasedAddrHolders(state, key, &out)
				}
				for _, idx := range idxExprs {
					out.union(f.exprAddrHolders(idx, state))
				}
				return false
			}
			if key, _, idxExprs, ok := f.holderPathOf(x); ok {
				f.collectAliasedAddrHolders(state, key, &out)
				if isPackageGlobalVar(key.root) && len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
					out.set(f.unknownAddrID())
				}
				for _, idx := range idxExprs {
					out.union(f.exprAddrHolders(idx, state))
				}
				return false
			}
		case *ast.Ident:
			if v, ok := f.info.ObjectOf(x).(*types.Var); ok {
				f.collectAliasedAddrHolders(state, holderKey{root: v}, &out)
				if isPackageGlobalVar(v) && len(f.addrTakenObjs) > 0 && f.canHoldAddr(v.Type()) {
					out.set(f.unknownAddrID())
				}
			}
		}
		return true
	})
	return out
}

func (f *funcFlow) methodCallReceiverPath(call *ast.CallExpr) (holderKey, types.Type, []ast.Expr, bool) {
	selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return holderKey{}, nil, nil, false
	}
	sel := f.info.Selections[selExpr]
	if sel == nil {
		return holderKey{}, nil, nil, false
	}
	switch sel.Kind() {
	case types.MethodVal:
		key, recvType, _, hasPath := f.methodValReceiverPath(selExpr)
		if !hasPath {
			return holderKey{}, nil, nil, false
		}
		return key, recvType, call.Args, true
	case types.MethodExpr:
		if len(call.Args) < 1 {
			return holderKey{}, nil, nil, false
		}
		baseKey, _, _, hasBase := f.holderPathOf(call.Args[0])
		if !hasBase {
			return holderKey{}, nil, nil, false
		}
		promotedNames, effRecvType := promotedReceiverSelection(sel)
		if len(promotedNames) > 0 {
			baseKey = baseKey.join(strings.Join(promotedNames, "."))
		} else if argType := f.info.TypeOf(call.Args[0]); argType != nil {
			effRecvType = argType
		}
		return baseKey, effRecvType, call.Args[1:], true
	default:
		return holderKey{}, nil, nil, false
	}
}

// taintMethodReceiver unions the closure and address-holder taint of arguments
// into the receiver's selector path in state, checking the receiver expression's
// own type rather than the root struct type.
func (f *funcFlow) taintMethodReceiver(call *ast.CallExpr, state *flowState) {
	recvKey, recvType, args, ok := f.methodCallReceiverPath(call)
	if !ok || len(args) == 0 {
		return
	}

	var argTaint holderTaint
	var argAddrs bitSet
	for _, arg := range args {
		argTaint.union(f.exprTaint(arg, *state))
		argAddrs.union(f.exprAddrHolders(arg, *state))
	}
	if argTaint.isEmpty() && argAddrs.isEmpty() {
		return
	}
	targets := f.expandAliasedTargets(recvKey, *state)
	if !argTaint.isEmpty() && f.canHoldClosure(recvType) {
		for _, t := range targets {
			state.addHolderTaint(t, argTaint)
		}
	}
	if !argAddrs.isEmpty() && f.canHoldAddr(recvType) {
		for _, t := range targets {
			state.addAddrHolders(t, argAddrs)
		}
	}
}

func (f *funcFlow) isRangeOverFunc(rs *ast.RangeStmt) bool {
	if rs == nil || rs.X == nil {
		return false
	}
	t := f.info.TypeOf(rs.X)
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

func (f *funcFlow) isMethodCallFun(fun ast.Expr) bool {
	selExpr, ok := unwrapCallTarget(fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	sel := f.info.Selections[selExpr]
	return sel != nil && (sel.Kind() == types.MethodVal || sel.Kind() == types.MethodExpr)
}

func (f *funcFlow) callTaint(call *ast.CallExpr, state flowState) holderTaint {
	taint := f.exprTaint(call.Fun, state)
	if f.isMethodCallFun(call.Fun) {
		taint = flattenReturnsIntoDirect(taint)
		taint.retRefs.union(taint.refs)
	}
	for _, arg := range call.Args {
		argTaint := f.exprTaint(arg, state)
		argTaint = flattenReturnsIntoDirect(argTaint)
		argTaint.retRefs.union(argTaint.refs)
		taint.union(argTaint)
	}
	return taint
}

func (f *funcFlow) exprTaint(expr ast.Expr, state flowState) holderTaint {
	var taint holderTaint
	if expr == nil {
		return taint
	}
	f.collectExprTaint(expr, state, &taint)
	return taint
}

func (f *funcFlow) collectExprTaint(expr ast.Expr, state flowState, out *holderTaint) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if sub, ok := n.(ast.Expr); ok {
			if tv, hasType := f.info.Types[sub]; hasType && tv.IsValue() && tv.Type != nil && !f.canHoldClosure(tv.Type) {
				return false
			}
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				return true
			}
			out.mut.union(f.closureMutates[x])
			out.nonNilWrites.union(f.closureNonNilWrites[x])
			out.refs.union(f.closureRefs[x])
			out.retRefs.union(f.closureRetRefs[x])
			out.starWrites.union(f.closureStarWrites[x])
			unionWriteMap(&out.writes, f.closureWrites[x])
			if ret, ok := f.closureReturns[x]; ok {
				r := ret
				unionHolderTaintPtr(&out.returns, &r)
			}
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
				for _, arg := range x.Args {
					f.collectExprTaint(arg, state, out)
				}
				return false
			}
			var callOut holderTaint
			f.walkCallReturnParts(x,
				func(funExpr ast.Expr) {
					var funTaint holderTaint
					f.collectExprTaint(funExpr, state, &funTaint)
					expandedFun := f.expandTaint(funTaint, state)
					if expandedFun.returns != nil {
						callOut.union(*expandedFun.returns)
					}
				},
				func(valExpr ast.Expr) {
					f.collectExprTaint(valExpr, state, &callOut)
				},
			)
			// Snapshot any currently bound mutations returned by a call
			// (e.g. fn := makeGetter() returning a currently bound reset)
			// while retaining refs for deferred bindings.
			expanded := f.expandTaint(callOut, state)
			out.union(expanded)
			return false
		case *ast.SelectorExpr:
			if key, recvType, idxExprs, ok := f.methodValReceiverPath(x); ok {
				if f.canHoldClosure(recvType) {
					f.collectAliasedHolderTaint(state, key, out)
				}
				if f.canHoldAddr(recvType) {
					var held bitSet
					f.collectAliasedAddrHolders(state, key, &held)
					out.mut.union(f.withoutUnknownAddr(held))
				}
				for _, idx := range idxExprs {
					f.collectExprTaint(idx, state, out)
				}
				return false
			}
			if key, _, idxExprs, ok := f.holderPathOf(x); ok {
				f.collectAliasedHolderTaint(state, key, out)
				var held bitSet
				f.collectMethodValAliasedAddrHolders(state, key, &held)
				out.mut.union(f.withoutUnknownAddr(held))
				for _, idx := range idxExprs {
					f.collectExprTaint(idx, state, out)
				}
				return false
			}
		case *ast.Ident:
			if v, ok := f.info.ObjectOf(x).(*types.Var); ok {
				k := holderKey{root: v}
				f.collectAliasedHolderTaint(state, k, out)
				var held bitSet
				f.collectMethodValAliasedAddrHolders(state, k, &held)
				out.mut.union(f.withoutUnknownAddr(held))
			}
		}
		return true
	})
}

func (f *funcFlow) expandInvokedTaint(taint holderTaint, state flowState) holderTaint {
	out := f.expandTaint(taint, state)
	if !out.starWrites.isEmpty() {
		out = out.clone()
		f.resolveStarWrites(out.starWrites, state, out.writes, &out.mut, &out.nonNilWrites)
	}
	return out
}

func (f *funcFlow) resolveStarWrites(
	starWrites bitSet,
	state flowState,
	writes closureWriteMap,
	mut, nonNilWrites *bitSet,
) {
	if starWrites.isEmpty() || len(f.addrTakenObjs) == 0 || f.starKeys == nil {
		return
	}
	starWrites.forEach(func(id pathID) {
		sk, ok := f.starKeys.keyOf(id)
		if !ok || sk.ref.isZero() || sk.elemType == nil {
			return
		}
		var addrs bitSet
		if state.reachable {
			f.collectAliasedAddrHolders(state, sk.ref, &addrs)
		}
		if len(writes) > 0 {
			readTargets := f.expandAliasedReadTargets(sk.ref, state)
			for wTarget, wt := range writes {
				if (wt.addrs.isEmpty() && wt.addrRefs.isEmpty()) || !holderKeyListsOverlap(readTargets, f.expandAliasedTargets(wTarget, state)) {
					continue
				}
				addrs.union(wt.addrs)
				if state.reachable && !wt.addrRefs.isEmpty() {
					wt.addrRefs.forEach(func(aid pathID) {
						if ak, ok := f.refKeys.keyOf(aid); ok {
							f.collectAliasedAddrHolders(state, ak, &addrs)
						}
					})
				}
			}
		}
		if !state.reachable || f.hasUnknownAddr(addrs) {
			for _, obj := range f.addrTakenObjs {
				f.recordStarWriteObj(obj, sk.elemType, sk.guaranteedNonNil, nil, mut, nonNilWrites)
			}
			return
		}
		addrs.forEach(func(mid pathID) {
			f.recordStarWriteObj(f.mutVars.objOf(mid), sk.elemType, sk.guaranteedNonNil, nil, mut, nonNilWrites)
		})
	})
	nonNilWrites.andNot(*mut)
}

func (f *funcFlow) expandTaint(taint holderTaint, state flowState) holderTaint {
	if taint.refs.isEmpty() && taint.retRefs.isEmpty() {
		return taint
	}
	out := taint.clone()
	activeRetRefs := taint.retRefs.clone()
	var stateVisitedRefs, stateVisitedRetRefs bitSet
	var refWork, retRefWork []pathID
	enqueueRef := func(id pathID) {
		if !stateVisitedRefs.has(id) {
			stateVisitedRefs.set(id)
			refWork = append(refWork, id)
		}
	}
	enqueueRetRef := func(id pathID) {
		activeRetRefs.set(id)
		if !stateVisitedRetRefs.has(id) {
			stateVisitedRetRefs.set(id)
			retRefWork = append(retRefWork, id)
		}
	}
	taint.refs.forEach(enqueueRef)
	taint.retRefs.forEach(enqueueRetRef)

	hasAliases := len(state.holderAliases) > 0
	type writeEntry struct {
		target          holderKey
		expandedTargets []holderKey
		wt              writeTaint
	}

	for {
		for len(refWork) > 0 || len(retRefWork) > 0 {
			for len(refWork) > 0 {
				id := refWork[len(refWork)-1]
				refWork = refWork[:len(refWork)-1]
				key, ok := f.refKeys.keyOf(id)
				if !ok {
					continue
				}
				var keyTaint holderTaint
				f.collectAliasedHolderTaint(state, key, &keyTaint)
				out.mut.union(keyTaint.mut)
				out.nonNilWrites.union(keyTaint.nonNilWrites)
				out.starWrites.union(keyTaint.starWrites)
				var keyAddrs bitSet
				f.collectMethodValAliasedAddrHolders(state, key, &keyAddrs)
				out.mut.union(f.withoutUnknownAddr(keyAddrs))
				unionWriteMap(&out.writes, keyTaint.writes)
				unionHolderTaintPtr(&out.returns, keyTaint.returns)
				if !keyTaint.refs.isEmpty() {
					out.refs.union(keyTaint.refs)
					keyTaint.refs.forEach(enqueueRef)
				}
				if !keyTaint.retRefs.isEmpty() {
					out.retRefs.union(keyTaint.retRefs)
					keyTaint.retRefs.forEach(enqueueRetRef)
				}
			}
			for len(retRefWork) > 0 {
				id := retRefWork[len(retRefWork)-1]
				retRefWork = retRefWork[:len(retRefWork)-1]
				key, ok := f.refKeys.keyOf(id)
				if !ok {
					continue
				}
				var keyTaint holderTaint
				f.collectAliasedHolderTaint(state, key, &keyTaint)
				if keyTaint.returns != nil {
					out.mut.union(keyTaint.returns.mut)
					out.nonNilWrites.union(keyTaint.returns.nonNilWrites)
					out.starWrites.union(keyTaint.returns.starWrites)
					unionWriteMap(&out.writes, keyTaint.returns.writes)
					unionHolderTaintPtr(&out.returns, keyTaint.returns.returns)
					if !keyTaint.returns.refs.isEmpty() {
						out.refs.union(keyTaint.returns.refs)
						keyTaint.returns.refs.forEach(enqueueRef)
					}
					if !keyTaint.returns.retRefs.isEmpty() {
						out.retRefs.union(keyTaint.returns.retRefs)
						keyTaint.returns.retRefs.forEach(enqueueRetRef)
					}
				}
				keyTaint.refs.forEach(enqueueRetRef)
			}
		}

		if len(out.writes) == 0 {
			break
		}

		// Snapshot accumulated writes and re-resolve ALL refs/retRefs (including
		// already-visited ones) against them to a monotone least fixpoint so
		// sibling write-then-call sequences (e.g. setup(); cleanup()) propagate
		// order-independently and deterministically.
		entries := make([]writeEntry, 0, len(out.writes))
		for target, wt := range out.writes {
			if target.isZero() || wt.isEmpty() {
				continue
			}
			var expanded []holderKey
			if hasAliases {
				expanded = f.expandAliasedTargets(target, state)
			}
			entries = append(entries, writeEntry{
				target:          target,
				expandedTargets: expanded,
				wt:              wt,
			})
		}
		if len(entries) == 0 {
			break
		}

		prevMut := out.mut.clone()
		prevNonNil := out.nonNilWrites.clone()
		prevRefs := out.refs.clone()
		prevRetRefs := out.retRefs.clone()
		prevActiveRetRefs := activeRetRefs.clone()
		prevStarWrites := out.starWrites.clone()
		prevWrites := cloneWriteMap(out.writes)
		prevReturns := cloneHolderTaintPtr(out.returns)

		curRefs := out.refs.clone()
		curRetRefs := activeRetRefs.clone()

		entryOverlaps := func(key holderKey, readTargets []holderKey, e writeEntry) bool {
			if hasAliases {
				return holderKeyListsOverlap(readTargets, e.expandedTargets)
			}
			return key.overlaps(e.target)
		}

		curRefs.forEach(func(id pathID) {
			key, ok := f.refKeys.keyOf(id)
			if !ok {
				return
			}
			var readTargets []holderKey
			if hasAliases {
				readTargets = f.expandAliasedReadTargets(key, state)
			}
			for _, e := range entries {
				if !entryOverlaps(key, readTargets, e) {
					continue
				}
				wt := e.wt
				out.mut.union(wt.mut)
				out.nonNilWrites.union(wt.nonNilWrites)
				out.starWrites.union(wt.starWrites)
				if !wt.addrs.isEmpty() {
					if (hasAliases && holderKeyListHasPrefix(readTargets, e.expandedTargets)) || (!hasAliases && key.isPrefixOf(e.target)) {
						out.mut.union(f.withoutUnknownAddr(wt.addrs))
					}
				}
				if len(wt.writes) > 0 {
					unionWriteMap(&out.writes, wt.writes)
				}
				if wt.returns != nil {
					unionHolderTaintPtr(&out.returns, wt.returns)
				}
				if !wt.refs.isEmpty() {
					out.refs.union(wt.refs)
					wt.refs.forEach(enqueueRef)
				}
				if !wt.retRefs.isEmpty() {
					out.retRefs.union(wt.retRefs)
					wt.retRefs.forEach(enqueueRetRef)
				}
			}
		})

		curRetRefs.forEach(func(id pathID) {
			key, ok := f.refKeys.keyOf(id)
			if !ok {
				return
			}
			var readTargets []holderKey
			if hasAliases {
				readTargets = f.expandAliasedReadTargets(key, state)
			}
			for _, e := range entries {
				if !entryOverlaps(key, readTargets, e) {
					continue
				}
				wt := e.wt
				if wt.returns != nil {
					out.mut.union(wt.returns.mut)
					out.nonNilWrites.union(wt.returns.nonNilWrites)
					out.starWrites.union(wt.returns.starWrites)
					if len(wt.returns.writes) > 0 {
						unionWriteMap(&out.writes, wt.returns.writes)
					}
					if wt.returns.returns != nil {
						unionHolderTaintPtr(&out.returns, wt.returns.returns)
					}
					if !wt.returns.refs.isEmpty() {
						out.refs.union(wt.returns.refs)
						wt.returns.refs.forEach(enqueueRef)
					}
					if !wt.returns.retRefs.isEmpty() {
						out.retRefs.union(wt.returns.retRefs)
						wt.returns.retRefs.forEach(enqueueRetRef)
					}
				}
				wt.refs.forEach(enqueueRetRef)
			}
		})

		changed := len(refWork) > 0 || len(retRefWork) > 0 ||
			!out.mut.equal(prevMut) ||
			!out.nonNilWrites.equal(prevNonNil) ||
			!out.refs.equal(prevRefs) ||
			!out.retRefs.equal(prevRetRefs) ||
			!activeRetRefs.equal(prevActiveRetRefs) ||
			!out.starWrites.equal(prevStarWrites) ||
			!writeMapsEqual(out.writes, prevWrites) ||
			!holderTaintPtrsEqual(out.returns, prevReturns)
		if !changed {
			break
		}
	}

	if len(out.writes) > 0 && out.returns != nil {
		f.resolveSelfWrittenTaint(
			&out.returns.mut,
			&out.returns.nonNilWrites,
			&out.returns.refs,
			&out.returns.retRefs,
			&out.returns.starWrites,
			&out.returns.writes,
			&out.returns.returns,
			out.writes,
		)
	}
	return capHolderTaint(out, maxReturnTaintDepth, maxWriteTaintDepth)
}

// walkCallReturnParts classifies the subexpressions of call whose closure taint
// can flow into call's return value: visitVal receives direct value-carrying
// sources (method receiver when methodReturnInheritsReceiver holds, plus all
// non-receiver call arguments), while visitFun receives a non-method call's
// function expression so only its returnTaint flows to the call's result.
func (f *funcFlow) walkCallReturnParts(call *ast.CallExpr, visitFun, visitVal func(ast.Expr)) {
	if selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[selExpr]; sel != nil {
			switch sel.Kind() {
			case types.MethodVal:
				if methodReturnInheritsReceiver(f.info.TypeOf(call), sel.Recv()) {
					visitVal(selExpr.X)
				}
				for _, arg := range call.Args {
					visitVal(arg)
				}
				return
			case types.MethodExpr:
				if len(call.Args) > 0 && methodReturnInheritsReceiver(f.info.TypeOf(call), sel.Recv()) {
					visitVal(call.Args[0])
				}
				for i := 1; i < len(call.Args); i++ {
					visitVal(call.Args[i])
				}
				return
			}
		}
	}
	visitFun(call.Fun)
	for _, arg := range call.Args {
		visitVal(arg)
	}
}

func typeSwitchExpr(sw *ast.TypeSwitchStmt) ast.Expr {
	if sw == nil {
		return nil
	}
	switch a := sw.Assign.(type) {
	case *ast.AssignStmt:
		if len(a.Rhs) == 1 {
			if ta, ok := unwrapParen(a.Rhs[0]).(*ast.TypeAssertExpr); ok {
				return ta.X
			}
		}
	case *ast.ExprStmt:
		if ta, ok := unwrapParen(a.X).(*ast.TypeAssertExpr); ok {
			return ta.X
		}
	}
	return nil
}

// computeFlowInsensitiveHolders computes the flow-insensitive union of
// address-taken variables, address-holder aliases, struct-holder pointer
// aliases, and closure-holder kill summaries across body (inheriting
// parentKills) for both call-specific mutation queries and propagation into
// nested FuncLits.
func (f *funcFlow) computeFlowInsensitiveHolders(body *ast.BlockStmt, parentKills *enclosingKillSummary) (flowState, *enclosingKillSummary) {
	hasParent := parentKills.hasEffect()
	hasLocal := f.hasHolderAddr ||
		len(f.addrTakenObjs) > 0 ||
		len(f.closureMutates) > 0 ||
		len(f.closureNonNilWrites) > 0 ||
		len(f.closureRefs) > 0 ||
		len(f.closureRetRefs) > 0 ||
		len(f.closureStarWrites) > 0 ||
		len(f.closureWrites) > 0 ||
		len(f.closureReturns) > 0 ||
		len(f.closureReturnAddrs) > 0 ||
		len(f.closureReturnAddrRefs) > 0
	if !hasParent && !hasLocal {
		if len(f.recoverVars) > 0 {
			rv := make(map[types.Object]bool, len(f.recoverVars))
			for obj := range f.recoverVars {
				rv[obj] = true
			}
			return flowState{}, &enclosingKillSummary{recoverVars: rv}
		}
		return flowState{}, nil
	}

	st := flowState{reachable: true}
	if parentKills != nil {
		f.seedEnclosingKills(parentKills, &st, false)
	}
	f.seedExternalAddrHolders(parentKills, &st)

	var assigns []*ast.AssignStmt
	var specs []*ast.ValueSpec
	var ranges []*ast.RangeStmt
	var sends []*ast.SendStmt
	var typeSwitches []*ast.TypeSwitchStmt
	var calls []*ast.CallExpr
	var copyCalls []*ast.CallExpr
	deferredCalls := make(map[*ast.CallExpr]bool)
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.DeferStmt:
			if x.Call != nil {
				deferredCalls[x.Call] = true
			}
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN || x.Tok == token.DEFINE {
				assigns = append(assigns, x)
			}
		case *ast.ValueSpec:
			if len(x.Values) > 0 {
				specs = append(specs, x)
			}
		case *ast.RangeStmt:
			ranges = append(ranges, x)
		case *ast.SendStmt:
			sends = append(sends, x)
		case *ast.TypeSwitchStmt:
			typeSwitches = append(typeSwitches, x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if !deferredCalls[x] {
				if isRealCall(f.info, x) {
					calls = append(calls, x)
				} else if isBuiltinCall(f.info, x, "copy") && len(x.Args) == 2 {
					copyCalls = append(copyCalls, x)
				}
			}
		}
		return true
	})

	for {
		prev := st.clone()
		for _, a := range assigns {
			f.transferEnclosingAssign(a.Lhs, a.Rhs, &st)
		}
		for _, spec := range specs {
			lhs := make([]ast.Expr, len(spec.Names))
			for i, name := range spec.Names {
				lhs[i] = name
			}
			f.transferEnclosingAssign(lhs, spec.Values, &st)
		}
		for _, rs := range ranges {
			if srcTaint := f.exprTaint(rs.X, st); !srcTaint.isEmpty() {
				f.propagateHolderTaint(rs.Key, srcTaint, &st)
				f.propagateHolderTaint(rs.Value, srcTaint, &st)
			}
			var srcAddrs bitSet
			if f.isRangeOverFunc(rs) {
				if len(f.addrTakenObjs) > 0 {
					srcAddrs.set(f.unknownAddrID())
				}
			} else {
				srcAddrs = f.exprAddrHolders(rs.X, st)
			}
			if !srcAddrs.isEmpty() {
				f.propagateAddrHolders(rs.Key, srcAddrs, &st)
				f.propagateAddrHolders(rs.Value, srcAddrs, &st)
			}
		}
		for _, s := range sends {
			f.propagateSendTaint(s, &st)
		}
		for _, c := range copyCalls {
			f.propagateCopyTaint(c, &st)
		}
		for _, ts := range typeSwitches {
			swExpr := typeSwitchExpr(ts)
			if swExpr == nil || ts.Body == nil {
				continue
			}
			srcTaint := f.exprTaint(swExpr, st)
			srcAddrs := f.exprAddrHolders(swExpr, st)
			srcAliases := f.exprHolderAliases(swExpr, st)
			if srcTaint.isEmpty() && srcAddrs.isEmpty() && srcAliases.isEmpty() {
				continue
			}
			for _, stmt := range ts.Body.List {
				cc, ok := stmt.(*ast.CaseClause)
				if !ok {
					continue
				}
				implObj := f.info.Implicits[cc]
				if implObj == nil {
					continue
				}
				if !srcTaint.isEmpty() && f.canHoldClosure(implObj.Type()) {
					st.addHolderTaint(holderKey{root: implObj}, srcTaint)
				}
				if !srcAddrs.isEmpty() && f.canHoldAddr(implObj.Type()) {
					st.addAddrHolders(holderKey{root: implObj}, srcAddrs)
				}
				if !srcAliases.isEmpty() {
					st.addHolderAliases(holderKey{root: implObj}, srcAliases)
				}
			}
		}
		for i := len(calls) - 1; i >= 0; i-- {
			f.taintMethodReceiver(calls[i], &st)
			f.widenCallMutableAddrHolders(calls[i], &st)
		}
		for _, call := range calls {
			f.applyInvokedWritesOnly(f.callTaint(call, st), &st)
		}
		if st.equal(prev) {
			break
		}
	}

	var exactAddrLocals map[types.Object]bool
	if len(f.addrTakenObjs) > 0 {
		exactAddrLocals = make(map[types.Object]bool)
		for obj := range f.localDefs {
			if f.canHoldAddr(obj.Type()) {
				exactAddrLocals[obj] = true
			}
		}
		if parentKills != nil {
			for obj := range parentKills.exactAddrLocals {
				exactAddrLocals[obj] = true
			}
		}
	}

	var recoverVars map[types.Object]bool
	if len(f.recoverVars) > 0 {
		recoverVars = make(map[types.Object]bool, len(f.recoverVars))
		for obj := range f.recoverVars {
			recoverVars[obj] = true
		}
	}
	summary := &enclosingKillSummary{
		mutVars:            f.mutVars,
		refKeys:            f.refKeys,
		starKeys:           f.starKeys,
		addrTakenObjs:      slices.Clone(f.addrTakenObjs),
		exactAddrLocals:    exactAddrLocals,
		holderMutates:      st.holderMutates,
		holderNonNilWrites: st.holderNonNilWrites,
		holderRefs:         st.holderRefs,
		holderRetRefs:      st.holderRetRefs,
		holderStarWrites:   st.holderStarWrites,
		holderWrites:       st.holderWrites,
		holderReturns:      st.holderReturns,
		addrHolders:        st.addrHolders,
		holderAliases:      st.holderAliases,
		recoverVars:        recoverVars,
	}
	if !summary.hasEffect() {
		return st, nil
	}
	return st, summary
}

func (f *funcFlow) unknownAddrID() pathID {
	return f.mutVars.internVar(unknownAddrVar)
}

func (f *funcFlow) hasUnknownAddr(bs bitSet) bool {
	id, ok := f.mutVars.lookupVar(unknownAddrVar)
	return ok && bs.has(id)
}

func (f *funcFlow) withoutUnknownAddr(bs bitSet) bitSet {
	if bs.isEmpty() {
		return bs
	}
	if id, ok := f.mutVars.lookupVar(unknownAddrVar); ok && bs.has(id) {
		out := bs.clone()
		out.clear(id)
		return out
	}
	return bs
}

// collectMethodValAliasedAddrHolders collects addrHolders stored directly at
// or beneath query (e.g. materialized onto a bound method value when its
// receiver was rebound) plus overlapping addrHolders on any alias target
// reachable from query, without walking upward to an enclosing struct root.
func (f *funcFlow) collectMethodValAliasedAddrHolders(state flowState, query holderKey, out *bitSet) {
	if query.isZero() || len(state.addrHolders) == 0 {
		return
	}
	for k, bs := range state.addrHolders {
		if query.isPrefixOf(k) {
			out.union(bs)
		}
	}
	if len(state.holderAliases) == 0 {
		return
	}
	for _, target := range f.expandAliasedReadTargets(query, state) {
		if target == query {
			continue
		}
		state.collectOverlappingAddrHolders(target, out)
	}
}

func isContainerIndexExpr(info *types.Info, x *ast.IndexExpr) bool {
	if info == nil || x == nil {
		return false
	}
	baseType := info.TypeOf(x.X)
	if baseType == nil {
		return false
	}
	if _, isTP := types.Unalias(baseType).(*types.TypeParam); isTP {
		return true
	}
	switch baseType.Underlying().(type) {
	case *types.Slice, *types.Array, *types.Map:
		return true
	case *types.Pointer:
		ptr := baseType.Underlying().(*types.Pointer)
		_, isArr := ptr.Elem().Underlying().(*types.Array)
		return isArr
	default:
		return false
	}
}

func (f *funcFlow) seedExternalAddrHolders(enclosing *enclosingKillSummary, state *flowState) {
	if len(f.addrTakenObjs) == 0 {
		return
	}
	var unk bitSet
	unk.set(f.unknownAddrID())
	for obj := range f.usedVars {
		if f.localDefs[obj] {
			continue
		}
		if enclosing != nil && enclosing.exactAddrLocals[obj] {
			continue
		}
		if !f.canHoldAddr(obj.Type()) {
			continue
		}
		state.addAddrHolders(holderKey{root: obj}, unk)
	}
}

func (f *funcFlow) transferEnclosingAssign(lhs, rhs []ast.Expr, st *flowState) {
	if len(lhs) == len(rhs) {
		for i := range lhs {
			snap := f.snapshotExprHolders(rhs[i], *st, nil)
			f.mergeHolderSubtree(lhs[i], snap, st)
			f.linkRefHolderAlias(lhs[i], rhs[i], nil, st)
		}
		return
	}
	if len(lhs) >= 2 && len(rhs) == 1 {
		snap := f.snapshotExprHolders(rhs[0], *st, nil)
		if len(lhs) == 2 {
			if _, isTA := unwrapParen(rhs[0]).(*ast.TypeAssertExpr); isTA {
				f.mergeHolderSubtree(lhs[0], snap, st)
				f.linkRefHolderAlias(lhs[0], rhs[0], nil, st)
				return
			}
		}
		taint := snap.flatTaint()
		addrs := snap.flatAddrs()
		for _, l := range lhs {
			f.propagateHolderTaint(l, taint, st)
			f.propagateAddrHolders(l, addrs, st)
		}
	}
}

func (f *funcFlow) seedEnclosingKills(src *enclosingKillSummary, dst *flowState, filterUsed bool) {
	if src == nil {
		return
	}
	var allowedRoots map[types.Object]bool
	if filterUsed {
		var childStarKeys []starWriteKey
		if f.starKeys != nil {
			childStarKeys = f.starKeys.keys
		}
		allowedRoots = collectReachableEnclosingRoots(src, f.usedVars, f.refKeys.keys, childStarKeys)
		if len(allowedRoots) == 0 {
			return
		}
	}
	keep := func(k holderKey) bool {
		return !filterUsed || allowedRoots[k.root]
	}

	for k, bs := range src.holderMutates {
		if !keep(k) {
			continue
		}
		addBitSetToMap(&dst.holderMutates, k, remapMutSet(bs, src.mutVars, f.mutVars))
	}
	for k, bs := range src.holderNonNilWrites {
		if !keep(k) {
			continue
		}
		addBitSetToMap(&dst.holderNonNilWrites, k, remapMutSet(bs, src.mutVars, f.mutVars))
	}
	for k, bs := range src.holderRefs {
		if !keep(k) {
			continue
		}
		addBitSetToMap(&dst.holderRefs, k, remapRefSet(bs, src.refKeys, f.refKeys))
	}
	for k, bs := range src.holderRetRefs {
		if !keep(k) {
			continue
		}
		addBitSetToMap(&dst.holderRetRefs, k, remapRefSet(bs, src.refKeys, f.refKeys))
	}
	for k, bs := range src.holderStarWrites {
		if !keep(k) {
			continue
		}
		addBitSetToMap(&dst.holderStarWrites, k, remapStarSet(bs, src.starKeys, f.starKeys))
	}
	for k, wm := range src.holderWrites {
		if !keep(k) {
			continue
		}
		addHolderWrites(&dst.holderWrites, k, remapWriteMap(wm, src.mutVars, src.refKeys, src.starKeys, f.mutVars, f.refKeys, f.starKeys))
	}
	for k, ret := range src.holderReturns {
		if !keep(k) {
			continue
		}
		addHolderReturns(&dst.holderReturns, k, remapHolderTaint(ret, src.mutVars, src.refKeys, src.starKeys, f.mutVars, f.refKeys, f.starKeys))
	}
	for k, bs := range src.addrHolders {
		if !keep(k) {
			continue
		}
		addBitSetToMap(&dst.addrHolders, k, remapMutSet(bs, src.mutVars, f.mutVars))
	}
	for k, bs := range src.holderAliases {
		if !keep(k) {
			continue
		}
		addBitSetToMap(&dst.holderAliases, k, remapRefSet(bs, src.refKeys, f.refKeys))
	}
}

func collectReachableEnclosingRoots(src *enclosingKillSummary, usedVars map[types.Object]bool, childRefKeys []holderKey, childStarKeys []starWriteKey) map[types.Object]bool {
	roots := make(map[types.Object]bool)
	var work []types.Object
	enqueueRoot := func(obj types.Object) {
		if obj != nil && !roots[obj] {
			roots[obj] = true
			work = append(work, obj)
		}
	}
	for obj := range usedVars {
		enqueueRoot(obj)
	}
	for _, k := range childRefKeys {
		enqueueRoot(k.root)
	}
	for _, sk := range childStarKeys {
		enqueueRoot(sk.ref.root)
	}
	enqueueRefBits := func(bs bitSet) {
		bs.forEach(func(id pathID) {
			if k, ok := src.refKeys.keyOf(id); ok {
				enqueueRoot(k.root)
			}
		})
	}
	enqueueStarBits := func(bs bitSet) {
		if src.starKeys == nil {
			return
		}
		bs.forEach(func(id pathID) {
			if sk, ok := src.starKeys.keyOf(id); ok {
				enqueueRoot(sk.ref.root)
			}
		})
	}
	var enqueueWriteMap func(wm closureWriteMap)
	var enqueueHolderTaint func(ht holderTaint)
	enqueueWriteMap = func(wm closureWriteMap) {
		for target, wt := range wm {
			enqueueRoot(target.root)
			enqueueRefBits(wt.refs)
			enqueueRefBits(wt.retRefs)
			enqueueStarBits(wt.starWrites)
			enqueueRefBits(wt.addrRefs)
			enqueueWriteMap(wt.writes)
			if wt.returns != nil {
				enqueueHolderTaint(*wt.returns)
			}
		}
	}
	enqueueHolderTaint = func(ht holderTaint) {
		enqueueRefBits(ht.refs)
		enqueueRefBits(ht.retRefs)
		enqueueStarBits(ht.starWrites)
		enqueueWriteMap(ht.writes)
		if ht.returns != nil {
			enqueueHolderTaint(*ht.returns)
		}
	}

	for len(work) > 0 {
		root := work[len(work)-1]
		work = work[:len(work)-1]
		for k, bs := range src.holderRefs {
			if k.root == root {
				enqueueRefBits(bs)
			}
		}
		for k, bs := range src.holderRetRefs {
			if k.root == root {
				enqueueRefBits(bs)
			}
		}
		for k, bs := range src.holderStarWrites {
			if k.root == root {
				enqueueStarBits(bs)
			}
		}
		for k, wm := range src.holderWrites {
			if k.root == root {
				enqueueWriteMap(wm)
			}
		}
		for k, ret := range src.holderReturns {
			if k.root == root {
				enqueueHolderTaint(ret)
			}
		}
		for k, bs := range src.holderAliases {
			if k.root == root {
				enqueueRefBits(bs)
			}
		}
	}
	return roots
}

func remapMutSet(src bitSet, srcTable, dstTable *pathTable) bitSet {
	var out bitSet
	if src.isEmpty() || srcTable == nil || dstTable == nil {
		return out
	}
	src.forEach(func(id pathID) {
		if obj := srcTable.objOf(id); obj != nil {
			out.set(dstTable.internVar(obj))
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
			mut:          remapMutSet(wt.mut, srcMut, dstMut),
			nonNilWrites: remapMutSet(wt.nonNilWrites, srcMut, dstMut),
			refs:         remapRefSet(wt.refs, srcRef, dstRef),
			retRefs:      remapRefSet(wt.retRefs, srcRef, dstRef),
			starWrites:   remapStarSet(wt.starWrites, srcStar, dstStar),
			writes:       remapWriteMap(wt.writes, srcMut, srcRef, srcStar, dstMut, dstRef, dstStar),
			addrs:        remapMutSet(wt.addrs, srcMut, dstMut),
			addrRefs:     remapRefSet(wt.addrRefs, srcRef, dstRef),
		}
		if wt.returns != nil {
			r := remapHolderTaint(*wt.returns, srcMut, srcRef, srcStar, dstMut, dstRef, dstStar)
			if !r.isEmpty() {
				remapped.returns = &r
			}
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
		mut:          remapMutSet(src.mut, srcMut, dstMut),
		nonNilWrites: remapMutSet(src.nonNilWrites, srcMut, dstMut),
		refs:         remapRefSet(src.refs, srcRef, dstRef),
		retRefs:      remapRefSet(src.retRefs, srcRef, dstRef),
		starWrites:   remapStarSet(src.starWrites, srcStar, dstStar),
		writes:       remapWriteMap(src.writes, srcMut, srcRef, srcStar, dstMut, dstRef, dstStar),
	}
	if src.returns != nil {
		r := remapHolderTaint(*src.returns, srcMut, srcRef, srcStar, dstMut, dstRef, dstStar)
		if !r.isEmpty() {
			out.returns = &r
		}
	}
	return out
}

func methodReturnInheritsReceiver(retType, recvType types.Type) bool {
	if retType == nil {
		return false
	}
	checkOne := func(t types.Type) bool {
		if t == nil {
			return false
		}
		if _, isTP := t.(*types.TypeParam); !isTP {
			if _, isSig := t.Underlying().(*types.Signature); isSig {
				return true
			}
		}
		if recvType == nil {
			return false
		}
		return types.Identical(derefType(t), derefType(recvType))
	}
	if tuple, ok := retType.(*types.Tuple); ok {
		for i := range tuple.Len() {
			if checkOne(tuple.At(i).Type()) {
				return true
			}
		}
		return false
	}
	return checkOne(retType)
}

func derefType(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	t = types.Unalias(t)
	if ptr, ok := t.(*types.Pointer); ok {
		return types.Unalias(ptr.Elem())
	}
	return t
}

func (f *funcFlow) lhsTargetType(l ast.Expr) types.Type {
	if l == nil {
		return nil
	}
	if id := baseIdentOf(l); id != nil {
		if obj := f.info.ObjectOf(id); obj != nil {
			return obj.Type()
		}
		return nil
	}
	return f.info.TypeOf(l)
}

// holderPathOf extracts a selector-path holderKey from expr by peeling
// parentheses, dereferences, field selections, and index operations.
// exact is true when expr denotes a direct variable or field chain with no
// intervening index or bare dereference (safe for strong-update clearing).
func (f *funcFlow) holderPathOf(expr ast.Expr) (key holderKey, exact bool, indexExprs []ast.Expr, ok bool) {
	if expr == nil {
		return holderKey{}, false, nil, false
	}
	var revSegs []string
	exact = true
	cur := expr
	outer := true
	for {
		cur = unwrapParen(cur)
		switch e := cur.(type) {
		case *ast.Ident:
			if e.Name == "_" {
				return holderKey{}, false, nil, false
			}
			v, isVar := f.info.ObjectOf(e).(*types.Var)
			if !isVar {
				return holderKey{}, false, nil, false
			}
			if len(revSegs) > maxHolderKeyDepth {
				exact = false
			}
			return makeHolderKey(v, revSegs), exact, indexExprs, true

		case *ast.SelectorExpr:
			sel := f.info.Selections[e]
			if sel == nil {
				if v, isVar := f.info.ObjectOf(e.Sel).(*types.Var); isVar {
					if len(revSegs) > maxHolderKeyDepth {
						exact = false
					}
					return makeHolderKey(v, revSegs), exact, indexExprs, true
				}
				return holderKey{}, false, nil, false
			}
			if sel.Kind() != types.FieldVal {
				return holderKey{}, false, nil, false
			}
			names := fieldNamesForSelection(sel, e.Sel.Name)
			for i := len(names) - 1; i >= 0; i-- {
				revSegs = append(revSegs, names[i])
			}
			cur = e.X
			outer = false

		case *ast.StarExpr:
			if outer {
				exact = false
			}
			cur = e.X
			outer = false

		case *ast.IndexExpr:
			revSegs = revSegs[:0]
			exact = false
			indexExprs = append(indexExprs, e.Index)
			cur = e.X
			outer = false

		case *ast.SliceExpr:
			revSegs = revSegs[:0]
			exact = false
			cur = e.X
			outer = false

		default:
			return holderKey{}, false, nil, false
		}
	}
}

func (f *funcFlow) methodValReceiverPath(selExpr *ast.SelectorExpr) (holderKey, types.Type, []ast.Expr, bool) {
	sel := f.info.Selections[selExpr]
	if sel == nil || sel.Kind() != types.MethodVal {
		return holderKey{}, nil, nil, false
	}
	baseKey, _, idxExprs, hasBase := f.holderPathOf(selExpr.X)
	if !hasBase {
		return holderKey{}, nil, nil, false
	}
	promotedNames, effRecvType := promotedReceiverSelection(sel)
	if len(promotedNames) > 0 {
		baseKey = baseKey.join(strings.Join(promotedNames, "."))
	}
	return baseKey, effRecvType, idxExprs, true
}

func makeHolderKey(root types.Object, revSegs []string) holderKey {
	if len(revSegs) == 0 {
		return holderKey{root: root}
	}
	if len(revSegs) == 1 {
		return capHolderKey(holderKey{root: root, fields: revSegs[0]})
	}
	slices.Reverse(revSegs)
	if len(revSegs) > maxHolderKeyDepth {
		revSegs = revSegs[:maxHolderKeyDepth]
	}
	return capHolderKey(holderKey{root: root, fields: strings.Join(revSegs, ".")})
}

func fieldNamesForSelection(sel *types.Selection, fallback string) []string {
	idx := sel.Index()
	if len(idx) == 0 {
		return []string{fallback}
	}
	names, _ := walkStructSelection(sel.Recv(), idx)
	if len(names) == len(idx) {
		return names
	}
	return []string{fallback}
}

func promotedReceiverSelection(sel *types.Selection) ([]string, types.Type) {
	idx := sel.Index()
	if len(idx) <= 1 {
		return nil, sel.Recv()
	}
	names, t := walkStructSelection(sel.Recv(), idx[:len(idx)-1])
	if len(names) == len(idx)-1 && t != nil {
		return names, t
	}
	return nil, sel.Recv()
}

func walkStructSelection(t types.Type, indices []int) ([]string, types.Type) {
	names := make([]string, 0, len(indices))
	for _, i := range indices {
		t = derefType(t)
		if t == nil {
			return nil, nil
		}
		if _, isTP := t.(*types.TypeParam); isTP {
			return nil, nil
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok || i < 0 || i >= st.NumFields() {
			return nil, nil
		}
		field := st.Field(i)
		names = append(names, field.Name())
		t = field.Type()
	}
	return names, t
}

// isRealCall reports whether call invokes a runtime function, method, or
// closure (excluding type conversions and predeclared/unsafe builtins).
func isRealCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
		return false
	}
	switch e := unwrapCallTarget(call.Fun).(type) {
	case *ast.Ident:
		if _, isBuiltin := info.Uses[e].(*types.Builtin); isBuiltin {
			return false
		}
	case *ast.SelectorExpr:
		if _, isBuiltin := info.Uses[e.Sel].(*types.Builtin); isBuiltin {
			return false
		}
	}
	return true
}

// evalCgoFuncLit evaluates statements inside a cmd/cgo-synthesized IIFE under
// the enclosing function's flow state so dereferences in rewritten C call
// arguments observe dominating nil checks and report unguarded uses.
func (f *funcFlow) evalCgoFuncLit(fl *ast.FuncLit, state *flowState, emit bool, recorded map[types.Object]bool) {
	if fl == nil || fl.Body == nil || !state.reachable {
		return
	}
	cur := state.clone()
	for _, stmt := range fl.Body.List {
		cur = f.evalCgoStmt(stmt, cur, emit)
	}
	if recorded != nil {
		for id, obj := range f.paths.objs {
			pid := pathID(id)
			if state.nonNil.has(pid) != cur.nonNil.has(pid) || state.knownNil.has(pid) != cur.knownNil.has(pid) {
				recorded[obj] = true
			}
		}
	}
	*state = cur
}

func (f *funcFlow) evalCgoStmt(stmt ast.Stmt, state flowState, emit bool) flowState {
	switch s := stmt.(type) {
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok {
			return state
		}
		for _, spec := range gd.Specs {
			if vs, ok := spec.(*ast.ValueSpec); ok {
				state = f.transferValueSpec(vs, state, emit)
			}
		}
		return state
	case *ast.BlockStmt:
		for _, inner := range s.List {
			state = f.evalCgoStmt(inner, state, emit)
		}
		return state
	default:
		return f.transferNode(stmt, state, emit)
	}
}

func (f *funcFlow) isSuppressedLine(pos token.Pos) bool {
	if f.cfg.DisableNoLint {
		return f.noLint.hasPluginNoLintLine(f.pass.Fset, pos)
	}
	return f.noLint.hasLine(f.pass.Fset, pos)
}

func (f *funcFlow) checkUse(id *ast.Ident, pos token.Pos, state *flowState, emit, propagate bool) {
	if !state.reachable || f.isCgoSynthetic(id) {
		return
	}
	obj := f.info.ObjectOf(id)
	if obj == nil || isTestingPointerType(obj.Type()) {
		return
	}
	pid, ok := f.paths.lookupVar(obj)
	if !ok {
		return
	}
	if state.nonNil.has(pid) {
		// Any propagating, unsuppressed dereference proves pid non-nil at
		// runtime, upgrading PolicyTrusted -> Proven so transfer stays monotone.
		if propagate && (state.policyTrusted.has(pid) || state.knownNil.has(pid)) &&
			isFileInPackage(f.pass.Fset, f.fileIndex, pos) && !f.isSuppressedLine(pos) {
			state.setProvenNonNil(pid)
		}
		return
	}
	if propagate && f.trackPanicDerefs {
		f.sawUnguardedDeref = true
	}
	if !isFileInPackage(f.pass.Fset, f.fileIndex, pos) {
		return
	}
	var suppressProp bool
	if f.cfg.DisableNoLint {
		suppressProp = f.noLint.hasPluginNoLintLine(f.pass.Fset, pos)
	} else if f.noLint.hasLine(f.pass.Fset, pos) {
		return
	}

	// Execution only reaches subsequent statements/blocks if a panicking
	// dereference did not panic; recording pid in both fixpoint (Phase A) and
	// emit (Phase B) avoids cascading duplicate reports across dominating
	// blocks. Never propagate after pointer-receiver method calls (which do
	// not panic at the call site) or on nolint-covered lines.
	if propagate && !suppressProp {
		state.setProvenNonNil(pid)
	}
	if !emit {
		return
	}

	if suppressProp {
		// In plugin mode (DisableNoLint=true), emit at most one diagnostic per
		// pointer per nolint-covered logical line so expressions like
		// `_ = a.X + a.Y //nolint:nilguard` do not emit duplicate reports.
		lk := emittedLineKey{line: positionKey(f.pass.Fset, pos), id: pid}
		if f.emittedPluginLine[lk] {
			return
		}
		f.emittedPluginLine[lk] = true
	}

	key := emittedKey{pos: pos, id: pid}
	if f.emitted[key] {
		return
	}
	f.emitted[key] = true

	category := CategoryUnguardedPointer
	message := fmt.Sprintf("pointer %q is used in this function but never nil-checked", obj.Name())
	if f.hasIncompleteNilCheck(obj, pid, pos, state) {
		category = CategoryIncompleteGuard
		message = fmt.Sprintf("pointer %q has a nil check that may not cover this use", obj.Name())
	}

	posn := f.pass.Fset.Position(pos)
	f.diags = append(f.diags, pendingDiagnostic{
		file:     posn.Filename,
		line:     posn.Line,
		col:      posn.Column,
		pos:      pos,
		category: category,
		message:  message,
	})
}

func (f *funcFlow) hasIncompleteNilCheck(obj types.Object, pid pathID, usePos token.Pos, state *flowState) bool {
	if state.priorNilCheck.has(pid) {
		return true
	}
	if !f.hasNilCheck[obj] {
		return false
	}
	return f.hasReachableSameValueNilCheck(f.curBlock, f.curNodeIdx, usePos, obj)
}

// hasReachableSameValueNilCheck reports whether a genuine nil check on obj
// exists either forward from (curBlock, curNodeIdx) or on a sibling branch
// sharing the same value of obj with no intervening write to obj.
func (f *funcFlow) hasReachableSameValueNilCheck(curBlock *cfg.Block, curNodeIdx int, usePos token.Pos, obj types.Object) bool {
	if curBlock == nil {
		return false
	}
	if f.nodeHasNilCheckAfter(curBlock, curNodeIdx, usePos, obj) {
		return true
	}
	curWrites := curNodeIdx >= 0 && f.nodeWritesObj(curBlock, curNodeIdx, obj)
	if curNodeIdx < 0 {
		curWrites = f.blockEntryWritesObj(curBlock, obj)
	}
	if !curWrites {
		written := false
		for i := curNodeIdx + 1; i < len(curBlock.Nodes); i++ {
			if f.nodeHasNilCheck(curBlock, i, obj) {
				return true
			}
			if f.nodeWritesObj(curBlock, i, obj) {
				written = true
				break
			}
		}
		if !written {
			seeds := make([]*cfg.Block, 0, len(curBlock.Succs))
			for _, succ := range curBlock.Succs {
				seeds = append(seeds, f.resolveEdgeTarget(curBlock, succ))
			}
			if f.forwardSearchNilCheck(seeds, obj, nil) {
				return true
			}
		}
	}

	// Check sibling branches sharing the same value of obj (e.g.
	// `switch p { case q: _ = p.X; case nil: return }`). If curBlock already
	// wrote obj before curNodeIdx, no outer branch sees this value.
	if f.blockEntryWritesObj(curBlock, obj) {
		return false
	}
	if curNodeIdx > 0 {
		for i := range curNodeIdx {
			if f.nodeWritesObj(curBlock, i, obj) {
				return false
			}
		}
	}

	seeds := f.collectSiblingForwardSeeds(curBlock, obj)
	return f.forwardSearchNilCheck(seeds, obj, curBlock)
}

func (f *funcFlow) collectSiblingForwardSeeds(curBlock *cfg.Block, obj types.Object) []*cfg.Block {
	if len(f.preds) == 0 {
		return nil
	}
	pid, hasPID := f.paths.lookupVar(obj)
	visited := make([]bool, len(f.preds))
	visited[curBlock.Index] = true
	queue := []*cfg.Block{curBlock}
	var seeds []*cfg.Block

	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		for _, pred := range f.preds[blk.Index] {
			if hasPID && len(f.rpoPos) > 0 && f.rpoPos[blk.Index] >= 0 && f.rpoPos[blk.Index] <= f.rpoPos[pred.Index] && f.loopReassigned[blk.Index].has(pid) {
				continue
			}
			if visited[pred.Index] {
				continue
			}
			visited[pred.Index] = true
			for _, succ := range pred.Succs {
				seeds = append(seeds, f.resolveEdgeTarget(pred, succ))
			}
			if !f.blockWritesObj(pred, obj) {
				queue = append(queue, pred)
			}
		}
	}
	return seeds
}

func (f *funcFlow) forwardSearchNilCheck(seeds []*cfg.Block, obj types.Object, skip *cfg.Block) bool {
	if len(seeds) == 0 {
		return false
	}
	visited := make(map[*cfg.Block]bool, len(seeds))
	if skip != nil {
		visited[skip] = true
	}
	queue := make([]*cfg.Block, 0, len(seeds))
	for _, s := range seeds {
		if s != nil && !visited[s] {
			visited[s] = true
			queue = append(queue, s)
		}
	}
	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		if f.blockEntryWritesObj(blk, obj) {
			continue
		}
		written := false
		for i := range blk.Nodes {
			if f.nodeHasNilCheck(blk, i, obj) {
				return true
			}
			if f.nodeWritesObj(blk, i, obj) {
				written = true
				break
			}
		}
		if written {
			continue
		}
		for _, succ := range blk.Succs {
			target := f.resolveEdgeTarget(blk, succ)
			if !visited[target] {
				visited[target] = true
				queue = append(queue, target)
			}
		}
	}
	return false
}

func (f *funcFlow) blockWritesObj(blk *cfg.Block, obj types.Object) bool {
	if f.blockEntryWritesObj(blk, obj) {
		return true
	}
	for i := range blk.Nodes {
		if f.nodeWritesObj(blk, i, obj) {
			return true
		}
	}
	return false
}

func (f *funcFlow) blockEntryWritesObj(blk *cfg.Block, obj types.Object) bool {
	switch blk.Kind {
	case cfg.KindRangeLoop, cfg.KindRangeDone:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		return ok && f.isRangeOverFunc(rs) && f.exprTaintMutatesObj(rs.X, obj)
	case cfg.KindRangeBody:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		if !ok {
			return false
		}
		return f.targetWritesObj(rs.Key, obj) || f.targetWritesObj(rs.Value, obj)
	case cfg.KindSelectCaseBody:
		cc, ok := blk.Stmt.(*ast.CommClause)
		if !ok {
			return false
		}
		assign, ok := cc.Comm.(*ast.AssignStmt)
		if !ok {
			return false
		}
		for _, lhs := range assign.Lhs {
			if f.targetWritesObj(lhs, obj) {
				return true
			}
		}
	}
	return false
}

func (f *funcFlow) forEachStarWriteTarget(star *ast.StarExpr, fn func(types.Object)) {
	if star == nil || len(f.addrTakenObjs) == 0 {
		return
	}
	elemType := f.info.TypeOf(star)
	if elemType == nil {
		return
	}
	if f.mayFlowTaint.reachable && !exprHasDirectUnsafePointer(f.info, star.X) {
		held := f.exprAddrHolders(star.X, f.mayFlowTaint)
		if !f.hasUnknownAddr(held) {
			held.forEach(func(id pathID) {
				if obj := f.mutVars.objOf(id); obj != nil && obj != unknownAddrVar && sameUnderlyingType(obj.Type(), elemType) {
					fn(obj)
				}
			})
			return
		}
	}
	for _, obj := range f.addrTakenObjs {
		if sameUnderlyingType(obj.Type(), elemType) {
			fn(obj)
		}
	}
}

func (f *funcFlow) starWriteMayMutateObj(star *ast.StarExpr, obj types.Object) bool {
	if obj == nil || !f.addrTakenSet[obj] {
		return false
	}
	matched := false
	f.forEachStarWriteTarget(star, func(target types.Object) {
		if target == obj {
			matched = true
		}
	})
	return matched
}

func (f *funcFlow) targetWritesObj(target ast.Expr, obj types.Object) bool {
	if target == nil {
		return false
	}
	if id := baseIdentOf(target); id != nil && id.Name != "_" && f.info.ObjectOf(id) == obj {
		return true
	}
	if star, isStar := unwrapParen(target).(*ast.StarExpr); isStar && f.starWriteMayMutateObj(star, obj) {
		return true
	}
	return f.exprCanMutateObj(target, obj)
}

func (f *funcFlow) nodeWritesObj(blk *cfg.Block, nodeIdx int, obj types.Object) bool {
	if nodeIdx < 0 || nodeIdx >= len(blk.Nodes) {
		return false
	}
	n := blk.Nodes[nodeIdx]
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		return false
	}
	if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
		return f.selectCommWritesObj(stmt, obj)
	}
	switch s := n.(type) {
	case *ast.AssignStmt:
		return f.assignWritesObj(s, obj)
	case *ast.ValueSpec:
		return f.valueSpecWritesObj(s, obj)
	case *ast.DeferStmt:
		return f.deferWritesObj(s, obj)
	case *ast.ExprStmt:
		return f.exprCanMutateObj(s.X, obj)
	case *ast.SendStmt:
		return f.exprCanMutateObj(s.Chan, obj) || f.exprCanMutateObj(s.Value, obj)
	case *ast.IncDecStmt:
		return f.exprCanMutateObj(s.X, obj)
	case *ast.GoStmt:
		return f.exprCanMutateObj(s.Call, obj)
	case *ast.ReturnStmt:
		for _, r := range s.Results {
			if f.exprCanMutateObj(r, obj) {
				return true
			}
		}
		return false
	case ast.Expr:
		return f.exprCanMutateObj(s, obj)
	default:
		return false
	}
}

func (f *funcFlow) selectCommWritesObj(stmt ast.Stmt, obj types.Object) bool {
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		for _, r := range s.Rhs {
			if f.exprCanMutateObj(r, obj) {
				return true
			}
		}
	case *ast.SendStmt:
		return f.exprCanMutateObj(s.Chan, obj) || f.exprCanMutateObj(s.Value, obj)
	case *ast.ExprStmt:
		return f.exprCanMutateObj(s.X, obj)
	}
	return false
}

func (f *funcFlow) assignWritesObj(s *ast.AssignStmt, obj types.Object) bool {
	if s.Tok == token.ASSIGN || s.Tok == token.DEFINE {
		for _, l := range s.Lhs {
			if id := baseIdentOf(l); id != nil && id.Name != "_" && f.info.ObjectOf(id) == obj {
				return true
			}
			if star, isStar := unwrapParen(l).(*ast.StarExpr); isStar && f.addrTakenSet[obj] {
				if f.starWriteMayMutateObj(star, obj) {
					return true
				}
			}
		}
	}
	for _, l := range s.Lhs {
		if f.exprCanMutateObj(l, obj) {
			return true
		}
	}
	for _, r := range s.Rhs {
		if f.exprCanMutateObj(r, obj) {
			return true
		}
	}
	return false
}

func (f *funcFlow) valueSpecWritesObj(s *ast.ValueSpec, obj types.Object) bool {
	for _, name := range s.Names {
		if name.Name != "_" && f.info.ObjectOf(name) == obj {
			return true
		}
	}
	for _, v := range s.Values {
		if f.exprCanMutateObj(v, obj) {
			return true
		}
	}
	return false
}

func (f *funcFlow) deferWritesObj(s *ast.DeferStmt, obj types.Object) bool {
	if s.Call == nil {
		return false
	}
	if _, isLit := unwrapParen(s.Call.Fun).(*ast.FuncLit); !isLit && f.exprCanMutateObj(s.Call.Fun, obj) {
		return true
	}
	for _, arg := range s.Call.Args {
		if _, isLit := unwrapParen(arg).(*ast.FuncLit); isLit {
			continue
		}
		if f.exprCanMutateObj(arg, obj) {
			return true
		}
	}
	return false
}

func (f *funcFlow) nodeHasNilCheck(blk *cfg.Block, nodeIdx int, obj types.Object) bool {
	if nodeIdx < 0 || nodeIdx >= len(blk.Nodes) {
		return false
	}
	n := blk.Nodes[nodeIdx]
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		return false
	}
	if nodeIdx == len(blk.Nodes)-1 {
		switch f.classifyBranch(blk) {
		case branchSwitch:
			cc := blk.Succs[0].Stmt.(*ast.CaseClause)
			sw := f.caseToSwitch[cc]
			caseExpr := n.(ast.Expr)
			_, tagIsBoolConst := boolConstVal(f.info, sw.Tag)
			if sw.Tag == nil || tagIsBoolConst {
				return f.nodeContainsNilCheck(caseExpr, obj, true, token.NoPos)
			}
			if isNilExpr(f.info, caseExpr) {
				if id := unwrapPtrIdent(f.info, sw.Tag); id != nil && f.info.ObjectOf(id) == obj {
					return true
				}
			}
			return f.nodeContainsNilCheck(caseExpr, obj, false, token.NoPos)
		case branchCond:
			return f.nodeContainsNilCheck(n, obj, true, token.NoPos)
		}
	}
	if es, ok := n.(*ast.ExprStmt); ok {
		if bareTestifyAssertCall(f.info, es) != nil {
			return false
		}
		if call, ok := unwrapParen(es.X).(*ast.CallExpr); ok {
			kind, targetArg := classifyTestifyCall(f.info, call)
			switch kind {
			case testifyRequireNotNil, testifyRequireNil:
				if id := baseIdentOf(targetArg); id != nil && isPointerIdent(f.info, id) && f.info.ObjectOf(id) == obj {
					return true
				}
			case testifyRequireTrue, testifyRequireFalse:
				if f.nodeContainsNilCheck(targetArg, obj, true, token.NoPos) {
					return true
				}
			}
		}
	}
	return f.nodeContainsNilCheck(n, obj, false, token.NoPos)
}

func (f *funcFlow) nodeHasNilCheckAfter(blk *cfg.Block, nodeIdx int, usePos token.Pos, obj types.Object) bool {
	if nodeIdx < 0 || nodeIdx >= len(blk.Nodes) || !usePos.IsValid() {
		return false
	}
	if bareTestifyAssertCall(f.info, blk.Nodes[nodeIdx]) != nil {
		return false
	}
	inCond := nodeIdx == len(blk.Nodes)-1 && (f.classifyBranch(blk) == branchCond || f.classifyBranch(blk) == branchSwitch)
	return f.nodeContainsNilCheck(blk.Nodes[nodeIdx], obj, inCond, usePos)
}

func (f *funcFlow) nodeContainsNilCheck(node ast.Node, obj types.Object, inCond bool, afterPos token.Pos) bool {
	if node == nil {
		return false
	}
	found := false
	stopped := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found || stopped {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if !afterPos.IsValid() || x.End() > afterPos {
				kind, targetArg := classifyTestifyCall(f.info, x)
				isQualifying := kind == testifyRequireNotNil || kind == testifyRequireNil ||
					(inCond && (kind == testifyAssertNotNil || kind == testifyAssertNil))
				if isQualifying {
					if id := baseIdentOf(targetArg); id != nil && isPointerIdent(f.info, id) && f.info.ObjectOf(id) == obj {
						found = true
						return false
					}
				}
			}
			if afterPos.IsValid() && x.Pos() > afterPos && isRealCall(f.info, x) && f.callCanMutateObj(x, obj) {
				stopped = true
				return false
			}
		case *ast.BinaryExpr:
			if (x.Op == token.EQL || x.Op == token.NEQ) && (!afterPos.IsValid() || x.Pos() > afterPos) {
				var id *ast.Ident
				if isNilExpr(f.info, x.Y) {
					id = unwrapPtrIdent(f.info, x.X)
				} else if isNilExpr(f.info, x.X) {
					id = unwrapPtrIdent(f.info, x.Y)
				}
				if id != nil && f.info.ObjectOf(id) == obj {
					found = true
					return false
				}
			}
		}
		return true
	})
	return found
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
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return e.Op == token.AND
	case *ast.CallExpr:
		if isBuiltinCall(info, e, "new") || isTestifyNewCall(info, e) {
			return true
		}
		// Type conversion of a guaranteed non-nil expression (e.g. NamedPtr(&S{})),
		// or a slice-to-non-empty-array-pointer conversion (e.g. (*[4]byte)(s)).
		if info != nil {
			if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
				if isPointerType(tv.Type) && isSliceToArrayConversion(info, tv.Type, e.Args) {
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

// isNilExpr reports whether expr is a bare nil literal or a pointer/unsafe.Pointer
// typed nil conversion such as (*S)(nil) or unsafe.Pointer(nil). Interface
// conversions such as any(nil) or error((*MyErr)(nil)) return false.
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
		if !ok || !tv.IsType() || !isPointerOrUnsafePointer(tv.Type) {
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
		if _, isTP := tv.Type.(*types.TypeParam); isTP {
			return false
		}
		if _, isIface := tv.Type.Underlying().(*types.Interface); !isIface {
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
	if isPointerIdent(info, target) {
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
	res := typeCanHoldClosure(t, f.curPkg())
	f.closureTypeCache[t] = res
	return res
}

// typeCanHoldClosure reports whether a value of type t can store or be a
// function closure (directly, via a non-error interface, a type parameter, or
// recursively through accessible composite types). Unexported struct fields of
// foreign packages are skipped so opaque stdlib handles (e.g. *os.File,
// *log.Logger, database handles) are not treated as closure holders. Basic
// types, plain error, and testing harness types return false.
func typeCanHoldClosure(t types.Type, curPkg *types.Package) bool {
	return typeCanHoldClosureVisited(t, curPkg, nil)
}

func typeCanHoldClosureVisited(t types.Type, curPkg *types.Package, visited map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if types.Identical(t, errorType) || isTestingReceiverType(t) {
		return false
	}
	switch u := t.(type) {
	case *types.Basic:
		return false
	case *types.Signature, *types.Interface, *types.TypeParam:
		return true
	case *types.Pointer:
		return typeCanHoldClosureVisited(u.Elem(), curPkg, visited)
	case *types.Slice:
		return typeCanHoldClosureVisited(u.Elem(), curPkg, visited)
	case *types.Array:
		return typeCanHoldClosureVisited(u.Elem(), curPkg, visited)
	case *types.Chan:
		return typeCanHoldClosureVisited(u.Elem(), curPkg, visited)
	case *types.Map:
		return typeCanHoldClosureVisited(u.Key(), curPkg, visited) || typeCanHoldClosureVisited(u.Elem(), curPkg, visited)
	case *types.Struct:
		for i := range u.NumFields() {
			field := u.Field(i)
			if !field.Exported() && curPkg != nil && field.Pkg() != curPkg {
				continue
			}
			if typeCanHoldClosureVisited(field.Type(), curPkg, visited) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for i := range u.Len() {
			if typeCanHoldClosureVisited(u.At(i).Type(), curPkg, visited) {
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
		return typeCanHoldClosureVisited(u.Underlying(), curPkg, visited)
	default:
		return false
	}
}

// isDirectUnsafePointer reports whether t's own underlying type is unsafe.Pointer.
func isDirectUnsafePointer(t types.Type) bool {
	if t == nil {
		return false
	}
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
	if types.Identical(t, errorType) || isTestingReceiverType(t) {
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
	if types.Identical(t, errorType) || isTestingReceiverType(t) {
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
	if isTestingReceiverType(t) {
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
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	return types.Implements(t, errorInterface)
}

func isBoolType(t types.Type) bool {
	if t == nil {
		return false
	}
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
