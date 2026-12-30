package analyzer

import "go/types"

type linkMapFlags uint8

const (
	linkMapHard    linkMapFlags = 1 << iota // survives Phase 1a hardProjection
	linkMapNonNil                           // implies target is non-nil
	linkMapNil                              // implies target is nil
	linkMapBoolKey                          // keyed by bool object (false => error object)
	linkMapPosBool                          // triggered when bool key is true
	linkMapNegBool                          // triggered when bool key is false
)

type linkMapEntry struct {
	m     *map[types.Object]bitSet
	flags linkMapFlags
}

type boolLinkPair struct {
	pos  *map[types.Object]bitSet
	neg  *map[types.Object]bitSet
	hard bool
}

// linkMaps returns the authoritative list of companion/bool link maps on s.
// Every clearing, masking, demoting, copying, and forwarding path routes
// through this registry so adding a new link map cannot silently drift.
func (s *flowState) linkMaps() [16]linkMapEntry {
	return [16]linkMapEntry{
		{m: &s.errLinks, flags: linkMapNonNil},
		{m: &s.errNotNilLinks, flags: linkMapNonNil},
		{m: &s.defaultErrLinks, flags: linkMapNonNil},
		{m: &s.defaultErrNotNilLinks, flags: linkMapNonNil},
		{m: &s.okLinks, flags: linkMapNonNil | linkMapBoolKey | linkMapPosBool},
		{m: &s.falseOkLinks, flags: linkMapNonNil | linkMapBoolKey | linkMapNegBool},
		{m: &s.defaultOkLinks, flags: linkMapNonNil | linkMapBoolKey | linkMapPosBool},
		{m: &s.defaultFalseOkLinks, flags: linkMapNonNil | linkMapBoolKey | linkMapNegBool},
		{m: &s.provenOkLinks, flags: linkMapHard | linkMapNonNil | linkMapBoolKey | linkMapPosBool},
		{m: &s.provenFalseOkLinks, flags: linkMapHard | linkMapNonNil | linkMapBoolKey | linkMapNegBool},
		{m: &s.trueNilLinks, flags: linkMapHard | linkMapNil | linkMapBoolKey | linkMapPosBool},
		{m: &s.falseNilLinks, flags: linkMapHard | linkMapNil | linkMapBoolKey | linkMapNegBool},
		{m: &s.trueNilCheckLinks, flags: linkMapNil | linkMapBoolKey | linkMapPosBool},
		{m: &s.falseNilCheckLinks, flags: linkMapNil | linkMapBoolKey | linkMapNegBool},
		{m: &s.demotedTrueNilLinks, flags: linkMapNil | linkMapBoolKey | linkMapPosBool},
		{m: &s.demotedFalseNilLinks, flags: linkMapNil | linkMapBoolKey | linkMapNegBool},
	}
}

// boolLinkPairs returns the six (positive, negative) bool-keyed link-map pairs
// on s in lockstep order for polarity-aware forwarding and remapping.
func (s *flowState) boolLinkPairs() [6]boolLinkPair {
	return [6]boolLinkPair{
		{pos: &s.provenOkLinks, neg: &s.provenFalseOkLinks, hard: true},
		{pos: &s.trueNilLinks, neg: &s.falseNilLinks, hard: true},
		{pos: &s.okLinks, neg: &s.falseOkLinks, hard: false},
		{pos: &s.defaultOkLinks, neg: &s.defaultFalseOkLinks, hard: false},
		{pos: &s.trueNilCheckLinks, neg: &s.falseNilCheckLinks, hard: false},
		{pos: &s.demotedTrueNilLinks, neg: &s.demotedFalseNilLinks, hard: false},
	}
}

// clearPathsLinks removes all pathIDs in pids from every companion/bool link
// map and clears any errors.As restore targeting a path in pids.
func (s *flowState) clearPathsLinks(pids bitSet) {
	if pids.isEmpty() {
		return
	}
	for _, entry := range s.linkMaps() {
		if len(*entry.m) > 0 {
			clearTargetsInLinkMap(*entry.m, pids)
		}
	}
	clearTargetsInErrorsAsRestores(s.errorsAsRestores, pids)
}

// clearKeyLinks removes obj as a companion/bool key from every link map,
// infeasible-bool set, and errors.As restore map.
func (s *flowState) clearKeyLinks(obj types.Object) {
	if obj == nil {
		return
	}
	for _, entry := range s.linkMaps() {
		delete(*entry.m, obj)
	}
	delete(s.infeasibleTrueBools, obj)
	delete(s.infeasibleFalseBools, obj)
	delete(s.errorsAsRestores, obj)
}

// clearLinksMatching clears pid from every link map whose flags satisfy
// (flags & mask) == want.
func (s *flowState) clearLinksMatching(mask, want linkMapFlags, pid pathID) {
	for _, entry := range s.linkMaps() {
		if entry.flags&mask == want {
			clearBitInLinkMap(*entry.m, pid)
		}
	}
}

// deleteKeyFromLinksMatching deletes obj from every link map whose flags
// satisfy (flags & mask) == want.
func (s *flowState) deleteKeyFromLinksMatching(mask, want linkMapFlags, obj types.Object) {
	for _, entry := range s.linkMaps() {
		if entry.flags&mask == want {
			delete(*entry.m, obj)
		}
	}
}

// copyPathLinks copies companion/bool link memberships from srcPID in `in` to
// dstPID on s, respecting hardOnly and skipping keys affected by lhsKilled or
// allEffects.
func (s *flowState) copyPathLinks(in flowState, srcPID, dstPID pathID, hardOnly bool, lhsKilled, allEffects map[types.Object]bool) {
	srcEntries := in.linkMaps()
	dstEntries := s.linkMaps()
	for i, srcEntry := range srcEntries {
		if hardOnly && srcEntry.flags&linkMapHard == 0 {
			continue
		}
		copyLinksForVar(*srcEntry.m, dstEntries[i].m, srcPID, dstPID, lhsKilled, allEffects)
	}
}

func clearTargetsInErrorsAsRestores(m map[types.Object]errorsAsRestore, targets bitSet) {
	for k, r := range m {
		if targets.has(r.target) {
			delete(m, k)
			continue
		}
		changed := false
		for pid := range r.subPaths {
			if targets.has(pid) {
				delete(r.subPaths, pid)
				changed = true
			}
		}
		if len(r.subPaths) == 0 {
			r.subPaths = nil
		}
		for pair := range r.savedAliases {
			if targets.has(pair.a) || targets.has(pair.b) {
				delete(r.savedAliases, pair)
				changed = true
			}
		}
		if len(r.savedAliases) == 0 {
			r.savedAliases = nil
		}
		if !changed {
			continue
		}
		if r.isEmpty() {
			delete(m, k)
		} else {
			m[k] = r
		}
	}
}
