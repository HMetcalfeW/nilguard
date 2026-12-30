package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
)

// linkDemoteMask encodes the 3-bit {U, T, NT} demotion status of a must-equal
// copy-alias link per [R-COPY] and [R-COND]:
//   - linkU alone: undemoted live must-equal (propagates hard proofs, knownNil,
//     postReportNonNil, and direct writes bi-directionally).
//   - linkT / linkNT set: demoted by a TargetingOp or NonTargetingOp (propagates
//     ONLY optimistic soft non-nil on checks while still applying shared-storage
//     mutations as may-alias invalidations).
//
// Across CFG joins, surviving alias pairs join their demotion masks by bitwise
// union (|), keeping the alias lattice finite, associative, and monotone.
type linkDemoteMask uint8

const (
	linkU  linkDemoteMask = 1 << iota // undemoted
	linkT                             // demoted by TargetingOp
	linkNT                            // demoted by NonTargetingOp
)

func (m linkDemoteMask) isUndemoted() bool {
	return m == linkU
}

func (m linkDemoteMask) isDemoted() bool {
	return m&(linkT|linkNT) != 0
}

// aliasPair identifies an unordered pair of distinct interned pathIDs with
// canonical invariant a < b.
type aliasPair struct {
	a, b pathID
}

func makeAliasPair(x, y pathID) aliasPair {
	if x < y {
		return aliasPair{a: x, b: y}
	}
	return aliasPair{a: y, b: x}
}

type aliasMap map[aliasPair]linkDemoteMask

func cloneAliasMap(m aliasMap) aliasMap {
	if len(m) == 0 {
		return nil
	}
	out := make(aliasMap, len(m))
	for k, v := range m {
		if v != 0 {
			out[k] = v
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func aliasMapsEqual(a, b aliasMap) bool {
	if len(a) != len(b) {
		return false
	}
	for k, vA := range a {
		if vB, ok := b[k]; !ok || vA != vB {
			return false
		}
	}
	return true
}

// meetAliasMaps combines two alias partitions by key intersection with
// pointwise union of {U, T, NT} demotion bits per [R-JOIN].
func meetAliasMaps(a, b aliasMap) aliasMap {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	if len(a) > len(b) {
		a, b = b, a
	}
	var out aliasMap
	for k, vA := range a {
		if vB, ok := b[k]; ok {
			merged := vA | vB
			if merged != 0 {
				if out == nil {
					out = make(aliasMap)
				}
				out[k] = merged
			}
		}
	}
	return out
}

func remapAliasMap(src aliasMap, srcTable, dstTable *pathTable, skipObjs map[types.Object]bool, internMissing bool) aliasMap {
	if len(src) == 0 || srcTable == nil || dstTable == nil {
		return nil
	}
	var out aliasMap
	for k, mask := range src {
		if mask == 0 {
			continue
		}
		if len(skipObjs) > 0 && (srcTable.pathOf(k.a).usesAnyObj(skipObjs) || srcTable.pathOf(k.b).usesAnyObj(skipObjs)) {
			continue
		}
		dstA, okA := dstTable.remapPath(srcTable, k.a, internMissing)
		dstB, okB := dstTable.remapPath(srcTable, k.b, internMissing)
		if !okA || !okB || dstA == dstB {
			continue
		}
		if out == nil {
			out = make(aliasMap)
		}
		pair := makeAliasPair(dstA, dstB)
		out[pair] |= mask
	}
	return out
}

func composeAliasMask(m1, m2 linkDemoteMask) linkDemoteMask {
	return (m1 & m2 & linkU) | ((m1 | m2) & (linkT | linkNT))
}

func addAliasInMap(m *aliasMap, dst, src pathID, mask linkDemoteMask) {
	if dst == src || mask == 0 {
		return
	}
	if *m == nil {
		*m = make(aliasMap)
	}
	type neighbor struct {
		id   pathID
		mask linkDemoteMask
	}
	var srcNeighbors, dstNeighbors []neighbor
	for pair, existing := range *m {
		if existing == 0 {
			continue
		}
		if pair.a == src && pair.b != dst {
			srcNeighbors = append(srcNeighbors, neighbor{id: pair.b, mask: existing})
		} else if pair.b == src && pair.a != dst {
			srcNeighbors = append(srcNeighbors, neighbor{id: pair.a, mask: existing})
		}
		if pair.a == dst && pair.b != src {
			dstNeighbors = append(dstNeighbors, neighbor{id: pair.b, mask: existing})
		} else if pair.b == dst && pair.a != src {
			dstNeighbors = append(dstNeighbors, neighbor{id: pair.a, mask: existing})
		}
	}
	directPair := makeAliasPair(dst, src)
	if cur, exists := (*m)[directPair]; exists {
		(*m)[directPair] = cur | mask
	} else {
		(*m)[directPair] = mask
	}
	mergeEdge := func(x, y pathID, comb linkDemoteMask) {
		if x == y || comb == 0 {
			return
		}
		p := makeAliasPair(x, y)
		if cur, exists := (*m)[p]; exists {
			(*m)[p] = cur | comb
		} else {
			(*m)[p] = comb
		}
	}
	for _, sn := range srcNeighbors {
		mergeEdge(dst, sn.id, composeAliasMask(mask, sn.mask))
	}
	for _, dn := range dstNeighbors {
		mergeEdge(dn.id, src, composeAliasMask(dn.mask, mask))
	}
	for _, dn := range dstNeighbors {
		mid := composeAliasMask(dn.mask, mask)
		for _, sn := range srcNeighbors {
			if dn.id != sn.id {
				mergeEdge(dn.id, sn.id, composeAliasMask(mid, sn.mask))
			}
		}
	}
}

func removeAliasesInMap(m *aliasMap, pids bitSet) {
	if len(*m) == 0 || pids.isEmpty() {
		return
	}
	for pair := range *m {
		if pids.has(pair.a) || pids.has(pair.b) {
			delete(*m, pair)
		}
	}
	if len(*m) == 0 {
		*m = nil
	}
}

func demoteAliasesInMap(m *aliasMap, targets bitSet, demoteBit linkDemoteMask) {
	if len(*m) == 0 || targets.isEmpty() || demoteBit == 0 {
		return
	}
	for pair, mask := range *m {
		if !targets.has(pair.a) && !targets.has(pair.b) {
			continue
		}
		switch demoteBit {
		case linkT:
			(*m)[pair] = linkT
		case linkNT:
			if mask&linkU != 0 {
				(*m)[pair] = (mask &^ linkU) | linkNT
			}
		default:
			(*m)[pair] = (mask &^ linkU) | demoteBit
		}
	}
}

func forEachAliasInMap(m aliasMap, pid pathID, fn func(other pathID, mask linkDemoteMask)) {
	if len(m) == 0 {
		return
	}
	for pair, mask := range m {
		if pair.a == pid {
			fn(pair.b, mask)
		} else if pair.b == pid {
			fn(pair.a, mask)
		}
	}
}

// addAlias records dst == src with status mask and closes transitively and
// monotonically over BOTH dst's and src's existing alias neighborhoods.
func (s *flowState) addAlias(dst, src pathID, mask linkDemoteMask) {
	addAliasInMap(&s.aliases, dst, src, mask)
}

// removeAliases removes every alias pair involving any pathID in pids.
func (s *flowState) removeAliases(pids bitSet) {
	removeAliasesInMap(&s.aliases, pids)
}

// demoteAliases transitions any live alias touching targets per [R-COND]:
//   - linkT: sets mask = linkT;
//   - linkNT: transitions linkU -> linkNT only when linkU is present.
func (s *flowState) demoteAliases(targets bitSet, demoteBit linkDemoteMask) {
	demoteAliasesInMap(&s.aliases, targets, demoteBit)
}

// forEachAlias calls fn for every pathID directly aliased to pid along with its
// {U, T, NT} demotion mask.
func (s *flowState) forEachAlias(pid pathID, fn func(other pathID, mask linkDemoteMask)) {
	forEachAliasInMap(s.aliases, pid, fn)
}

// forEachEffectivePathAlias visits every pathID aliased to pid either directly
// in s.aliases OR through an aliased strict prefix `a.<suffix> <-> b.<suffix>`
// (via pointer/map aliases in s.aliases or slice-header aliases in s.sliceAliases).
func (f *funcFlow) forEachEffectivePathAlias(s flowState, pid pathID, fn func(other pathID, mask linkDemoteMask)) {
	forEachEffectivePathAliasWithFlow(f, s, pid, fn)
}

func forEachEffectivePathAliasWithFlow(f *funcFlow, s flowState, pid pathID, fn func(other pathID, mask linkDemoteMask)) {
	if f == nil {
		s.forEachAlias(pid, fn)
		return
	}
	if len(s.aliases) == 0 && len(s.sliceAliases) == 0 {
		return
	}
	var order []pathID
	var masks map[pathID]linkDemoteMask
	record := func(other pathID, mask linkDemoteMask) {
		if other == pid || mask == 0 {
			return
		}
		if masks == nil {
			masks = make(map[pathID]linkDemoteMask)
		}
		if cur, seen := masks[other]; seen {
			// If both a direct alias and a prefix alias exist, prefer undemoted if
			// either is pure linkU, else combine demotion bits.
			if cur == linkU || mask == linkU {
				masks[other] = linkU
			} else {
				masks[other] = cur & mask
				if masks[other] == 0 {
					masks[other] = cur | mask
				}
			}
			return
		}
		order = append(order, other)
		masks[other] = mask
	}

	s.forEachAlias(pid, record)

	p := f.paths.pathOf(pid)
	if p.root != nil && len(p.segs) > 0 {
		if len(s.aliases) > 0 {
			for _, pref := range p.strictTrackedPrefixes() {
				if !pref.isPtr && !pref.isMap {
					continue
				}
				prefPID, ok := f.paths.lookupPath(pref)
				if !ok {
					continue
				}
				startSeg := len(pref.segs)
				s.forEachAlias(prefPID, func(aliasBasePID pathID, mask linkDemoteMask) {
					aliasBase := f.paths.pathOf(aliasBasePID)
					if aliasBase.root == nil {
						return
					}
					if rebased, okR := aliasBase.appendSuffix(p, startSeg); okR {
						if otherPID, okO := f.paths.lookupPath(rebased); okO {
							record(otherPID, mask)
						}
					}
				})
			}
		}
		if len(s.sliceAliases) > 0 {
			for k := range len(p.segs) {
				if p.segs[k].kind == pathSegField || p.segs[k].isMapIndex {
					continue
				}
				pref := p.prefixAt(k)
				if !isSliceType(pref.typ) {
					continue
				}
				prefCID, okC := f.containers.lookup(pref)
				if !okC {
					continue
				}
				forEachAliasInMap(s.sliceAliases, prefCID, func(otherCID pathID, mask linkDemoteMask) {
					otherSlice := f.containers.pathOf(otherCID)
					if rebased, okR := otherSlice.appendSuffix(p, k); okR {
						if otherPID, okO := f.paths.lookupPath(rebased); okO {
							record(otherPID, mask)
						}
					}
				})
			}
		}
	}

	for _, other := range order {
		fn(other, masks[other])
	}
}

// propagateProvenNonNil sets hardProvenNonNil on pid and all undemoted live
// aliases (including prefix extensions), and (in Phase 1b) sets policyTrusted
// soft non-nil on demoted live aliases while respecting frozen knownNil dominance.
func (f *funcFlow) propagateProvenNonNil(s *flowState, pid pathID, hardOnly bool) {
	propagateProvenNonNilWithFlow(f, s, pid, hardOnly)
}

func propagateProvenNonNilWithFlow(f *funcFlow, s *flowState, pid pathID, hardOnly bool) {
	if s == nil || !s.reachable {
		return
	}
	s.setProvenNonNil(pid)
	snap := *s
	forEachEffectivePathAliasWithFlow(f, snap, pid, func(other pathID, mask linkDemoteMask) {
		if !s.reachable {
			return
		}
		if mask.isUndemoted() {
			if s.knownNil.has(other) {
				*s = flowState{}
				return
			}
			s.setProvenNonNil(other)
		} else if !hardOnly && !s.knownNil.has(other) {
			s.setPolicyTrustedNonNil(other)
		}
	})
}

// propagatePolicyTrusted sets policyTrusted on pid and all live aliases
// (undemoted or demoted) where !knownNil holds.
func (f *funcFlow) propagatePolicyTrusted(s *flowState, pid pathID) {
	propagatePolicyTrustedWithFlow(f, s, pid)
}

func propagatePolicyTrustedWithFlow(f *funcFlow, s *flowState, pid pathID) {
	if s == nil || !s.reachable {
		return
	}
	if !s.knownNil.has(pid) {
		s.setPolicyTrustedNonNil(pid)
	}
	snap := *s
	forEachEffectivePathAliasWithFlow(f, snap, pid, func(other pathID, _ linkDemoteMask) {
		if !s.knownNil.has(other) {
			s.setPolicyTrustedNonNil(other)
		}
	})
}

func (f *funcFlow) propagateDefaultOnlyTrusted(s *flowState, pid pathID) {
	propagateDefaultOnlyTrustedWithFlow(f, s, pid)
}

func propagateDefaultOnlyTrustedWithFlow(f *funcFlow, s *flowState, pid pathID) {
	if s == nil || !s.reachable {
		return
	}
	if !s.knownNil.has(pid) {
		s.setDefaultOnlyTrustedNonNil(pid)
	}
	snap := *s
	forEachEffectivePathAliasWithFlow(f, snap, pid, func(other pathID, _ linkDemoteMask) {
		if !s.knownNil.has(other) {
			s.setDefaultOnlyTrustedNonNil(other)
		}
	})
}

// propagateKnownNil marks pid and all undemoted live aliases as knownNil
// (pruning the branch if any is hardProvenNonNil), revokes policyTrusted
// on demoted live aliases without setting knownNil or pruning, and revokes
// optimistic container allElemsSoft/softInitConst on every visited slice/array
// element path (both undemoted and demoted).
func (f *funcFlow) propagateKnownNil(s *flowState, pid pathID, hardOnly, suppressPrior bool) {
	propagateKnownNilWithFlow(f, s, pid, hardOnly, suppressPrior)
}

func propagateKnownNilWithFlow(f *funcFlow, s *flowState, pid pathID, hardOnly, suppressPrior bool) {
	if s == nil || !s.reachable {
		return
	}
	if f != nil {
		p := f.paths.pathOf(pid)
		if elemHard, _ := f.containerProvesElemNonNil(p, *s, hardOnly); elemHard {
			*s = flowState{}
			return
		}
	}
	if s.isHardProvenNonNil(pid) {
		*s = flowState{}
		return
	}
	snap := *s
	contradicted := false
	forEachEffectivePathAliasWithFlow(f, snap, pid, func(other pathID, mask linkDemoteMask) {
		if !mask.isUndemoted() {
			return
		}
		if s.isHardProvenNonNil(other) {
			contradicted = true
			return
		}
		if f != nil {
			op := f.paths.pathOf(other)
			if elemHard, _ := f.containerProvesElemNonNil(op, *s, hardOnly); elemHard {
				contradicted = true
			}
		}
	})
	if contradicted {
		*s = flowState{}
		return
	}
	if !hardOnly && !suppressPrior {
		s.priorNilCheck.set(pid)
	}
	s.revokeAndMarkKnownNil(pid)
	if f != nil && !hardOnly {
		f.revokeContainerSoftElemOnNilCheck(f.paths.pathOf(pid), s)
	}
	forEachEffectivePathAliasWithFlow(f, snap, pid, func(other pathID, mask linkDemoteMask) {
		if !s.reachable {
			return
		}
		if !hardOnly && !suppressPrior {
			s.transferredPriorCheck.set(other)
		}
		if mask.isUndemoted() {
			s.revokeAndMarkKnownNil(other)
		} else if !hardOnly {
			// Demoted link: revoke optimistic non-nil without setting knownNil.
			s.revokePolicyTrusted(other)
			s.postReportNonNil.clear(other)
		}
		if f != nil && !hardOnly {
			f.revokeContainerSoftElemOnNilCheck(f.paths.pathOf(other), s)
		}
	})
}

// applyDemotedNilLinks applies soft revocation for demoted bool-stored nil-check
// links (e.g. `missing := s.conn == nil; s.mu.Lock(); if missing { ... }`) without
// setting knownNil or pruning.
func (f *funcFlow) applyDemotedNilLinks(s *flowState, links map[types.Object]bitSet, obj types.Object, suppressPrior bool) {
	if s == nil || !s.reachable || len(links) == 0 {
		return
	}
	bs, ok := links[obj]
	if !ok || bs.isEmpty() {
		return
	}
	revokeTarget := func(targetPID pathID) {
		s.revokePolicyTrusted(targetPID)
		s.postReportNonNil.clear(targetPID)
		if !suppressPrior {
			s.transferredPriorCheck.set(targetPID)
		}
		if f != nil {
			f.revokeContainerSoftElemOnNilCheck(f.paths.pathOf(targetPID), s)
		}
	}
	snap := *s
	bs.forEach(func(pid pathID) {
		revokeTarget(pid)
		f.forEachEffectivePathAlias(snap, pid, func(other pathID, _ linkDemoteMask) {
			revokeTarget(other)
		})
	})
}

// propagatePostReport sets postReportNonNil on pid and all undemoted live
// aliases (including prefix extensions) per [R-EMIT].
func (f *funcFlow) propagatePostReport(s *flowState, pid pathID) {
	if s == nil || !s.reachable {
		return
	}
	s.postReportNonNil.set(pid)
	snap := *s
	f.forEachEffectivePathAlias(snap, pid, func(other pathID, mask linkDemoteMask) {
		if mask.isUndemoted() {
			s.postReportNonNil.set(other)
		}
	})
}

// propagatePriorCheck records direct priorNilCheck on pid and
// transferredPriorCheck on all live aliases (including prefix extensions) of pid.
func (f *funcFlow) propagatePriorCheck(s *flowState, pid pathID) {
	if s == nil || !s.reachable {
		return
	}
	s.priorNilCheck.set(pid)
	snap := *s
	f.forEachEffectivePathAlias(snap, pid, func(other pathID, _ linkDemoteMask) {
		s.transferredPriorCheck.set(other)
	})
}

// copySubPathFactsAndAliases transfers tracked sub-path facts and establishes
// shallow-copy must-equal alias links between dstPath.* and srcPath.* (up to
// depth 3) for direct struct, pointer, slice, array, and map assignments such
// as `r := req`, `b := a`, `cfg := *in`, `ys := items`, `u := req.User`.
func (f *funcFlow) copySubPathFactsAndAliases(
	dstPath, srcPath canonPath,
	in flowState,
	lhsKilled, allEffects map[types.Object]bool,
	ms multiAssignScope,
	out *flowState,
	ec *evalCtx,
) {
	if dstPath.root == nil || srcPath.root == nil || dstPath.equal(srcPath) {
		return
	}
	if srcPath.usesAnyObj(allEffects) {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	allowAlias := !srcPath.usesAnyObj(lhsKilled)

	subpathStaleFromOtherLHS := func(sp canonPath) bool {
		if !ms.active() || sp.isValueSubpathFrom(len(srcPath.segs), srcPath.typ) {
			return false
		}
		if f.targetPathClobberedByOtherLHS(ms.allLHS, ms.slot, sp, in, true) {
			return true
		}
		return f.targetPathClobberedByOtherRHSAppend(ms, sp, in)
	}

	copyOne := func(dstPID, srcPID pathID) {
		if dstPID == srcPID {
			return
		}
		if in.isHardProvenNonNil(srcPID) {
			out.setProvenNonNil(dstPID)
		} else if !hardOnly && in.nonNil.has(srcPID) {
			if in.defaultOnlyTrusted.has(srcPID) {
				out.setDefaultOnlyTrustedNonNil(dstPID)
			} else {
				out.setPolicyTrustedNonNil(dstPID)
			}
		} else if in.knownNil.has(srcPID) {
			out.knownNil.set(dstPID)
		}
		if !hardOnly {
			if in.postReportNonNil.has(srcPID) {
				out.postReportNonNil.set(dstPID)
			}
			if in.priorNilCheck.has(srcPID) || in.transferredPriorCheck.has(srcPID) {
				out.transferredPriorCheck.set(dstPID)
			}
		}
		out.copyPathLinks(in, srcPID, dstPID, hardOnly, lhsKilled, allEffects)
		if allowAlias {
			out.addAlias(dstPID, srcPID, linkU)
		}
	}

	// Copy from interned strict subpaths of srcPath onto matching dstPath.<suffix>.
	srcSubs := f.paths.strictSubPaths(srcPath)
	srcSubs.forEach(func(srcPID pathID) {
		sp := f.paths.pathOf(srcPID)
		if sp.usesAnyObj(allEffects) || subpathStaleFromOtherLHS(sp) {
			return
		}
		dp, ok := dstPath.appendSuffix(sp, len(srcPath.segs))
		if !ok {
			return
		}
		if dstPID, found := f.paths.lookupPath(dp); found {
			copyOne(dstPID, srcPID)
		}
	})

	// Also link any interned strict subpaths of dstPath whose corresponding
	// srcPath.<suffix> is interned (covers checks placed on dstPath.<suffix>
	// after assignment that must propagate back to srcPath.<suffix>).
	if allowAlias {
		dstSubs := f.paths.strictSubPaths(dstPath)
		dstSubs.forEach(func(dstPID pathID) {
			dp := f.paths.pathOf(dstPID)
			sp, ok := srcPath.appendSuffix(dp, len(dstPath.segs))
			if !ok || sp.usesAnyObj(allEffects) || sp.usesAnyObj(lhsKilled) || subpathStaleFromOtherLHS(sp) {
				return
			}
			if srcPID, found := f.paths.lookupPath(sp); found {
				if !srcSubs.has(srcPID) {
					copyOne(dstPID, srcPID)
				}
			}
		})
	}

	// Copy strict container sub-paths (e.g. shallow struct copy `b := a` copying `a.Items` -> `b.Items`).
	for srcCIDIdx, sp := range f.containers.paths {
		if !sp.hasStrictPrefix(srcPath) || sp.usesAnyObj(allEffects) || subpathStaleFromOtherLHS(sp) {
			continue
		}
		dp, ok := dstPath.appendSuffix(sp, len(srcPath.segs))
		if !ok {
			continue
		}
		if dstCID, found := f.containers.lookup(dp); found {
			fact := f.getContainerFact(in, pathID(srcCIDIdx)).clone()
			f.adjustCopiedContainerFactForMultiAssign(&fact, ms, sp, in, hardOnly, false, 0)
			out.setContainerFact(dstCID, fact)
			if allowAlias && isSliceType(sp.typ) && isSliceType(dp.typ) && pathID(srcCIDIdx) != dstCID {
				addAliasInMap(&out.sliceAliases, dstCID, pathID(srcCIDIdx), linkU)
			}
		}
	}
}

// propagateSharedStorageWrite propagates a direct write `writtenPath = rhs`
// (or an opaque Row-3 kill when rhs == nil) through any live pointer, map, or
// slice-header alias of a strict prefix of writtenPath:
//   - Undemoted (`linkU`): applies direct write update onto the aliased target
//     and re-establishes `targetPID == writtenPID` (`linkU`).
//   - Demoted (`linkT|linkNT`): applies may-alias invalidation (killing nonNil/
//     knownNil/links while preserving transferredPriorCheck).
func (f *funcFlow) propagateSharedStorageWrite(
	writtenPath canonPath,
	rhs ast.Expr,
	preAssign flowState,
	lhsKilled, allEffects map[types.Object]bool,
	ms multiAssignScope,
	out *flowState,
	ec *evalCtx,
) {
	if writtenPath.root == nil || len(writtenPath.segs) == 0 {
		return
	}
	if len(preAssign.aliases) == 0 && len(preAssign.sliceAliases) == 0 {
		return
	}
	writtenPID, hasWrittenPID := f.paths.lookupPath(writtenPath)

	applyRebased := func(aliasBase canonPath, startSeg int, mask linkDemoteMask, isSliceAlias bool) {
		if aliasBase.root == nil {
			return
		}
		targetPath, ok := aliasBase.appendSuffix(writtenPath, startSeg)
		if !ok || targetPath.equal(writtenPath) {
			return
		}
		if mask.isUndemoted() {
			// Undemoted shared-storage alias: kill strict subpaths & update target.
			f.killPathPrefix(out, targetPath, ec)
			if rhs != nil && !targetPath.usesAnyObj(lhsKilled) &&
				(!ms.active() || !f.targetClobberedByOtherLHS(ms.allLHS, ms.slot, targetPath, preAssign)) {
				if targetPID, found := f.paths.lookupPath(targetPath); found {
					f.applyPointerAssignNoAliasWrite(targetPID, rhs, preAssign, lhsKilled, allEffects, out, ec)
					if hasWrittenPID && targetPID != writtenPID {
						out.addAlias(targetPID, writtenPID, linkU)
					}
				}
				f.applyRHSCompositeAndContainerInit(targetPath, rhs, preAssign, lhsKilled, allEffects, ms, out, ec)
				f.copySubPathsForAssign(targetPath, rhs, preAssign, lhsKilled, allEffects, ms, out, ec)
			}
			return
		}
		// Demoted shared-storage alias: may-alias invalidation (keep transferredPriorCheck!).
		directDepth := len(aliasBase.segs) + (len(writtenPath.segs) - startSeg)
		if isSliceAlias {
			// Demoted slice-header alias NEVER exempts distinct constant indices.
			f.mayAliasInvalidateContainerElems(out, aliasBase, "", false, canonPath{}, directDepth, rhs, preAssign, ec)
		} else if aliasBase.isMap {
			constKey := ""
			if k, isConst := writtenPath.lastConstMapKey(); isConst && startSeg == len(writtenPath.segs)-1 {
				constKey = k
			}
			f.mayAliasInvalidateContainerElems(out, aliasBase, constKey, constKey != "", canonPath{}, directDepth, rhs, preAssign, ec)
		} else {
			affected := f.paths.pathsDependingOnPrefix(targetPath)
			var direct, descendants bitSet
			affected.forEach(func(pid pathID) {
				if f.paths.pathOf(pid).equal(targetPath) {
					direct.set(pid)
				} else {
					descendants.set(pid)
				}
			})
			f.mayAliasInvalidatePathsSplit(out, direct, descendants, rhs, preAssign, ec)
			for cidIdx, cp := range f.containers.paths {
				if cp.hasPrefix(targetPath) || cp.usesIndexKeyPrefix(targetPath) {
					f.clearContainerAllElems(out, pathID(cidIdx))
				}
			}
		}
	}

	if len(preAssign.aliases) > 0 {
		for _, pref := range writtenPath.strictTrackedPrefixes() {
			if !pref.isPtr && !pref.isMap {
				continue
			}
			prefPID, ok := f.paths.lookupPath(pref)
			if !ok {
				continue
			}
			startSeg := len(pref.segs)
			preAssign.forEachAlias(prefPID, func(aliasBasePID pathID, mask linkDemoteMask) {
				applyRebased(f.paths.pathOf(aliasBasePID), startSeg, mask, false)
			})
		}
	}

	if len(preAssign.sliceAliases) > 0 {
		for k := range len(writtenPath.segs) {
			if writtenPath.segs[k].kind == pathSegField || writtenPath.segs[k].isMapIndex {
				continue
			}
			pref := writtenPath.prefixAt(k)
			if !isSliceType(pref.typ) {
				continue
			}
			prefCID, okC := f.containers.lookup(pref)
			if !okC {
				continue
			}
			forEachAliasInMap(preAssign.sliceAliases, prefCID, func(otherCID pathID, mask linkDemoteMask) {
				applyRebased(f.containers.pathOf(otherCID), k, mask, true)
			})
		}
	}
}

// clearMayAliasInvalidatedPaths clears Phase-1 and alias facts on affected
// paths without clearing transferredPriorCheck or altering Phase-2 policy
// metadata (used by both Tier-4 may-alias and Tier-3 closure weak updates).
func (f *funcFlow) clearMayAliasInvalidatedPaths(state *flowState, affected bitSet, ec *evalCtx) {
	if affected.isEmpty() {
		return
	}
	if ec != nil && ec.phase1Killed != nil {
		ec.phase1Killed.union(affected)
	}
	if ec != nil && ec.killedPaths != nil {
		ec.killedPaths.union(affected)
	}
	state.nonNil.andNot(affected)
	state.policyTrusted.andNot(affected)
	state.defaultOnlyTrusted.andNot(affected)
	state.postReportNonNil.andNot(affected)
	state.knownNil.andNot(affected)
	state.clearPathsLinks(affected)
	state.removeAliases(affected)
}

// mayAliasInvalidatePathsFull applies [R-INVALIDATE] items 1 & 4a (including
// Phase-2 Tier-4 policy invalidation) to affected paths without clearing
// transferredPriorCheck (non-assignment invalidation).
func (f *funcFlow) mayAliasInvalidatePathsFull(state *flowState, affected bitSet, ec *evalCtx) {
	if affected.isEmpty() {
		return
	}
	if ec == nil || !ec.hardOnly {
		siteNode, sitePos := activeSiteNode(ec)
		f.onMayAliasInvalidatePolicy(state, affected, nil, siteNode, sitePos, ec)
	}
	f.clearMayAliasInvalidatedPaths(state, affected, ec)
}

// mayAliasInvalidatePathsSplit applies [R-INVALIDATE] items 1 & 4a while
// distinguishing direct overwritten slots (directAffected) from strict
// descendants and key-dependent paths (descendantAffected). When rhs is
// guaranteed non-nil in rhsState for the active phase, ONLY directAffected
// preserves existing non-nil facts (while clearing knownNil, stale nil links,
// and must-equal aliases); descendantAffected is ALWAYS fully invalidated.
func (f *funcFlow) mayAliasInvalidatePathsSplit(
	state *flowState,
	directAffected bitSet,
	descendantAffected bitSet,
	rhs ast.Expr,
	rhsState flowState,
	ec *evalCtx,
) {
	if directAffected.isEmpty() && descendantAffected.isEmpty() {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	if rhs != nil && f.isGuaranteedNonNilRHS(rhs, rhsState, hardOnly) {
		if !directAffected.isEmpty() {
			var unproven bitSet
			directAffected.forEach(func(pid pathID) {
				state.clearKnownNilOnPossibleNonNilWrite(pid)
				if !hardOnly && !state.nonNil.has(pid) {
					unproven.set(pid)
				}
			})
			if !unproven.isEmpty() {
				siteNode, sitePos := activeSiteNode(ec)
				f.onMayAliasInvalidatePolicy(state, unproven, nil, siteNode, sitePos, ec)
			}
			state.removeAliases(directAffected)
		}
		if !descendantAffected.isEmpty() {
			f.mayAliasInvalidatePathsFull(state, descendantAffected, ec)
		}
		return
	}
	if !hardOnly {
		siteNode, sitePos := activeSiteNode(ec)
		if !directAffected.isEmpty() {
			f.onMayAliasInvalidatePolicy(state, directAffected, rhs, siteNode, sitePos, ec)
		}
		if !descendantAffected.isEmpty() {
			f.onMayAliasInvalidatePolicy(state, descendantAffected, nil, siteNode, sitePos, ec)
		}
	}
	all := directAffected.clone()
	all.union(descendantAffected)
	f.clearMayAliasInvalidatedPaths(state, all, ec)
}

// invalidateNestedContainersInScope clears container facts and sliceAliases for
// every container path strictly inside parent's element scope (e.g. rows[0],
// xs[0].Items, rows[0][1]), optionally exempting distinct compile-time constant
// keys/indices (when respectConstKey && constKey != "") and paths prefixed by
// exactExclude.
func (f *funcFlow) invalidateNestedContainersInScope(
	state *flowState,
	parent canonPath,
	constKey string,
	respectConstKey bool,
	exactExclude canonPath,
) {
	if parent.root == nil || (len(state.containers) == 0 && len(state.sliceAliases) == 0) {
		return
	}
	n := len(parent.segs)
	for cidIdx, cp := range f.containers.paths {
		if len(cp.segs) <= n || !cp.hasPrefix(parent) || cp.segs[n].kind == pathSegField {
			continue
		}
		if exactExclude.root != nil && cp.hasPrefix(exactExclude) {
			continue
		}
		if respectConstKey && constKey != "" {
			seg := cp.segs[n]
			if seg.kind == pathSegConstIdx && seg.isMapIndex == parent.isMap && seg.indexKey != constKey {
				continue
			}
		}
		f.clearContainerAllElems(state, pathID(cidIdx))
	}
}

// demoteNestedContainersInScope demotes container facts for nested containers
// inside parent on speculative external alias writes ([R-COND] Row 5).
func (f *funcFlow) demoteNestedContainersInScope(
	state *flowState,
	parent canonPath,
	constKey string,
	respectConstKey bool,
	hardOnly bool,
) {
	if parent.root == nil || len(state.containers) == 0 {
		return
	}
	n := len(parent.segs)
	for cidIdx, cp := range f.containers.paths {
		if len(cp.segs) <= n || !cp.hasPrefix(parent) || cp.segs[n].kind == pathSegField {
			continue
		}
		if respectConstKey && constKey != "" {
			seg := cp.segs[n]
			if seg.kind == pathSegConstIdx && seg.isMapIndex == parent.isMap && seg.indexKey != constKey {
				continue
			}
		}
		f.demoteContainer(state, pathID(cidIdx), hardOnly, false)
	}
}

// mayAliasInvalidateContainerElems invalidates tracked paths and nested
// container facts inside container parent on a possible element write at
// segment depth directDepth (len(parent.segs)+1 for direct element writes, or
// greater for nested writes through a demoted slice/map alias).
func (f *funcFlow) mayAliasInvalidateContainerElems(
	state *flowState,
	parent canonPath,
	constKey string,
	respectConstKey bool,
	exactExclude canonPath,
	directDepth int,
	rhs ast.Expr,
	rhsState flowState,
	ec *evalCtx,
) {
	if parent.root == nil {
		return
	}
	var affected bitSet
	if respectConstKey && constKey != "" {
		affected = f.paths.pathsInContainerExcludingConstKey(parent, constKey, parent.isMap)
	} else {
		affected = f.paths.pathsInContainer(parent)
	}
	if !affected.isEmpty() {
		var direct, descendants bitSet
		affected.forEach(func(pid pathID) {
			ep := f.paths.pathOf(pid)
			if exactExclude.root != nil && ep.hasPrefix(exactExclude) {
				return
			}
			if len(ep.segs) == directDepth {
				direct.set(pid)
			} else if len(ep.segs) > directDepth {
				descendants.set(pid)
			}
		})
		f.mayAliasInvalidatePathsSplit(state, direct, descendants, rhs, rhsState, ec)
	}
	f.invalidateNestedContainersInScope(state, parent, constKey, respectConstKey, exactExclude)
}

func (f *funcFlow) isGuaranteedNonNilRHS(rhs ast.Expr, state flowState, hardOnly bool) bool {
	if rhs == nil {
		return false
	}
	if f.isGuaranteedNonNilExpr(rhs) {
		return true
	}
	if p, st := resolveTrackedPath(f.info, rhs); st == pathOK {
		if pid, ok := f.paths.lookupPath(p); ok {
			if hardOnly {
				return state.isHardProvenNonNil(pid)
			}
			return state.nonNil.has(pid)
		}
	}
	return false
}

// applyRangeCopyAlias establishes [R-COPY] producers (3) map range, (4) slice /
// array-pointer range, and (5) value-array range (`v == m[k]`, `v == s[i]`,
// `v == p[i]`, `v == arr[i]`) at KindRangeBody entry, respecting back-edge
// suppression and demotion rules.
func (f *funcFlow) applyRangeCopyAlias(rs *ast.RangeStmt, state *flowState, ec *evalCtx) {
	if rs == nil || rs.X == nil || rs.Key == nil || rs.Value == nil || !state.reachable {
		return
	}
	if isBlankIdent(rs.Key) || isBlankIdent(rs.Value) {
		return
	}
	kID := baseIdentOf(rs.Key)
	vID := baseIdentOf(rs.Value)
	if kID == nil || vID == nil {
		return
	}
	kv, okK := f.info.ObjectOf(kID).(*types.Var)
	vv, okV := f.info.ObjectOf(vID).(*types.Var)
	if !okK || !okV || isPackageGlobalVar(kv) {
		return
	}
	vPID, okVP := f.paths.lookupVar(vv)
	if !okVP {
		return
	}
	base, st := decomposePath(f.info, rs.X)
	if st != pathOK || base.typ == nil || base.depth+1 > maxTrackedPathDepth {
		return
	}
	if f.targetWritesPath(rs.Key, base) || f.targetWritesPath(rs.Value, base) {
		return
	}
	if f.stmtSuppressesRangeTarget(rs.Body, base) {
		return
	}

	var elemType types.Type
	isMapIdx := false
	if mt := underlyingMapType(base.typ); mt != nil {
		if isFloatOrComplexType(mt.Key()) {
			return
		}
		elemType = mt.Elem()
		isMapIdx = true
	} else if sl, ok := base.typ.Underlying().(*types.Slice); ok {
		elemType = sl.Elem()
	} else if _, ok := isArrayPtrType(base.typ); ok {
		elemType = base.typ.Underlying().(*types.Pointer).Elem().Underlying().(*types.Array).Elem()
	} else if _, ok := isArrayType(base.typ); ok {
		// Producer (5): Go copies value arrays once at loop entry, so any
		// element/alias write in the body diverges from range's copy and
		// suppresses v == arr[i].
		if f.cMeta != nil && (f.cMeta.elementAliased[base.root] || f.cMeta.elemAddrTakenRoot[base.root] || f.cMeta.elemClosureMutated[base.root]) {
			return
		}
		if f.stmtMutatesContainerOrAliases(rs.Body, base) {
			return
		}
		elemType = base.typ.Underlying().(*types.Array).Elem()
	} else {
		return
	}
	if !isPtrOrMapType(elemType) {
		return
	}
	seg := pathSeg{kind: pathSegVarIdx, indexVar: kv, isMapIndex: isMapIdx}
	elemPath := base.appendSeg(seg, "["+kID.Name+"]", "["+kID.Name+"]", elemType)
	if !isMapIdx {
		f.markSliceElemInBounds(elemPath, state)
	}
	elemPID, okEP := f.paths.lookupPath(elemPath)
	if !okEP {
		return
	}
	mask := linkU
	if f.bodyHasTargetingOpOnRangeElem(rs.Body, base, elemPath) {
		mask = linkU | linkT
	} else if f.bodyHasDemotingOp(rs.Body) && (!f.isUnescapedLocalStorageContainer(base) || f.isEscapedObj(kv)) {
		mask = linkU | linkNT
	}
	state.addAlias(vPID, elemPID, mask)
	// Also transfer any pre-existing non-nil proof from elemPID (e.g. map-range
	// presence in default mode) onto vPID.
	if state.isHardProvenNonNil(elemPID) {
		if mask.isUndemoted() {
			state.setProvenNonNil(vPID)
		} else if ec == nil || !ec.hardOnly {
			state.setPolicyTrustedNonNil(vPID)
		}
	} else if (ec == nil || !ec.hardOnly) && state.nonNil.has(elemPID) && !state.knownNil.has(vPID) {
		if state.defaultOnlyTrusted.has(elemPID) {
			state.setDefaultOnlyTrustedNonNil(vPID)
		} else {
			state.setPolicyTrustedNonNil(vPID)
		}
	}
}

// stmtSuppressesRangeTarget reports whether body performs a non-TargetingOp
// reassignment, address-take (`&prefix`), implicit pointer-receiver call
// (`(&prefix).M()`), indirect `*q` write, or triggered closure write on base
// or any prefix of base per [R-COPY] Range back-edge full suppression.
func (f *funcFlow) stmtSuppressesRangeTarget(body *ast.BlockStmt, base canonPath) bool {
	if body == nil || base.root == nil {
		return false
	}
	if f.stmtReassignsPrefix(body, base) {
		return true
	}
	suppressed := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || suppressed {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.syncIIFELits[x] || (f.inCgoFile && isCgoSynthesizedFuncLit(x)) {
				return true
			}
			return false
		case *ast.UnaryExpr:
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if p, st := decomposePath(f.info, x.X); st == pathOK && base.hasPrefix(p) {
					suppressed = true
					return false
				}
			}
		case *ast.SelectorExpr:
			if sel := f.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
				if fn, ok := sel.Obj().(*types.Func); ok {
					if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && isPointerType(sig.Recv().Type()) {
						if finalP, finalT, okR := resolveMethodFinalReceiver(f.info, x); okR && !isPointerType(finalT) {
							if base.hasPrefix(finalP) {
								suppressed = true
								return false
							}
						}
					}
				}
			}
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				if star, isStar := unwrapParen(l).(*ast.StarExpr); isStar {
					if f.addrTakenSet[base.root] && f.starWriteMayMutateObj(star, base.root) {
						suppressed = true
						return false
					}
				}
			}
		case *ast.CallExpr:
			if !isUnsafeNoEvalCall(f.info, x) && !isUnevaluatedLenCapCall(f.info, x) {
				if f.closureWrittenSet[base.root] && isRealCall(f.info, x) && f.callCanMutateObj(x, base.root) {
					suppressed = true
					return false
				}
			}
		}
		return true
	})
	return suppressed
}

func (f *funcFlow) stmtMutatesContainerOrAliases(body *ast.BlockStmt, base canonPath) bool {
	if body == nil || base.root == nil {
		return false
	}
	baseCID, hasBaseCID := f.containers.lookup(base)
	matchesBaseOrDerived := func(p canonPath) bool {
		if p.equal(base) {
			return true
		}
		if hasBaseCID {
			if cid, ok := f.containers.lookup(p); ok && f.derivedBacking(baseCID, cid) {
				return true
			}
		}
		return false
	}
	mutated := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || mutated {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				if idx, ok := unwrapParen(l).(*ast.IndexExpr); ok {
					if lp, _, okS := unwrapSharedSliceTarget(f.info, idx.X); okS && matchesBaseOrDerived(lp) {
						mutated = true
						return false
					}
					if lp, st := decomposePath(f.info, idx.X); st == pathOK && matchesBaseOrDerived(lp) {
						mutated = true
						return false
					}
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if p, st := decomposePath(f.info, x.X); st == pathOK {
					if parent, okP := p.parentPath(); okP && matchesBaseOrDerived(parent) {
						mutated = true
						return false
					}
				}
			}
		case *ast.CallExpr:
			if isBuiltinCall(f.info, x, "clear") && len(x.Args) == 1 {
				if sp, _, okS := unwrapSharedSliceTarget(f.info, x.Args[0]); okS && matchesBaseOrDerived(sp) {
					mutated = true
					return false
				}
				if lp, st := decomposePath(f.info, x.Args[0]); st == pathOK && matchesBaseOrDerived(lp) {
					mutated = true
					return false
				}
			} else if isBuiltinCall(f.info, x, "copy") && len(x.Args) == 2 {
				if sp, _, okS := unwrapSharedSliceTarget(f.info, x.Args[0]); okS && matchesBaseOrDerived(sp) {
					mutated = true
					return false
				}
			} else if isRealCall(f.info, x) {
				for _, arg := range x.Args {
					if sp, _, okS := unwrapSharedSliceTarget(f.info, arg); okS && matchesBaseOrDerived(sp) {
						mutated = true
						return false
					}
				}
			}
		}
		return true
	})
	return mutated
}

func (f *funcFlow) bodyHasTargetingOpOnRangeElem(body *ast.BlockStmt, base, elemPath canonPath) bool {
	if body == nil || base.root == nil {
		return false
	}
	key := rangeTargetCacheKey{body: body, elemCanon: elemPath.canonDisplay}
	if cached, ok := f.rangeBodyTargetCache[key]; ok {
		return cached
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.syncIIFELits[x] || (f.inCgoFile && isCgoSynthesizedFuncLit(x)) {
				return true
			}
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
				return false
			}
			if f.callTargetsCompoundPath(x, elemPath) {
				found = true
				return false
			}
		}
		return true
	})
	if f.rangeBodyTargetCache == nil {
		f.rangeBodyTargetCache = make(map[rangeTargetCacheKey]bool)
	}
	f.rangeBodyTargetCache[key] = found
	return found
}

func (f *funcFlow) bodyHasDemotingOp(body *ast.BlockStmt) bool {
	if body == nil {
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
			if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) {
				found = true
				return false
			}
		case *ast.GoStmt, *ast.SendStmt:
			found = true
			return false
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

// applyBuiltinDeleteOrClear handles builtin delete(m, k), clear(m), and
// clear(slice) invalidations across direct paths and live/demoted aliases.
func (f *funcFlow) applyBuiltinDeleteOrClear(call *ast.CallExpr, state *flowState, ec *evalCtx) {
	if call == nil || !state.reachable || f.info == nil {
		return
	}
	if isBuiltinCall(f.info, call, "delete") && len(call.Args) == 2 {
		var exactKeySeg pathSeg
		hasExactKey := false
		constKey := ""
		if seg, _, _, ok := resolveStableIndex(f.info, call.Args[1], true); ok {
			seg.isMapIndex = true
			exactKeySeg = seg
			hasExactKey = true
			if seg.kind == pathSegConstIdx {
				constKey = seg.indexKey
			}
		}
		applyDeleteOnMap := func(targetMap canonPath, direct bool) {
			f.invalidateNestedContainersInScope(state, targetMap, constKey, constKey != "", canonPath{})
			affected := f.paths.pathsInContainerExcludingConstKey(targetMap, constKey, true)
			if affected.isEmpty() {
				return
			}
			if ec != nil && ec.phase1Killed != nil {
				ec.phase1Killed.union(affected)
			}
			state.nonNil.andNot(affected)
			state.policyTrusted.andNot(affected)
			state.postReportNonNil.andNot(affected)
			state.knownNil.andNot(affected)
			state.clearPathsLinks(affected)
			state.removeAliases(affected)
			// Identical-key direct delete (or undemoted alias delete) drops
			// transferredPriorCheck on the exact deleted key per [R-JOIN],
			// whereas non-identical or demoted-link deletes preserve it (NG004).
			if ec == nil || !ec.hardOnly {
				delLine := f.lineOf(call.Pos())
				affected.forEach(func(pid pathID) {
					p := f.paths.pathOf(pid)
					isExact := direct && hasExactKey && len(p.segs) == len(targetMap.segs)+1 && p.segs[len(targetMap.segs)].equal(exactKeySeg)
					ps := f.effectivePathPolicy(pid, *state)
					if p.isMapLookup() {
						tok := OriginToken{Kind: OriginMapLookup, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: call.Pos()}
						ps.slot = makeSlotFromToken(tok, false)
						ps.hasSlot = true
					} else {
						reseedSlotIfNeeded(&ps.slot)
					}
					if isExact {
						ps.invalidateByDirectOrPrefixWrite()
						if ps.hasPriorCheck() && (ps.tier == TierAuto || ps.tier >= Tier7DirectInvalidation) {
							ps.clearActiveTier()
							ps.tier = Tier7DirectInvalidation
							ps.writePos = call.Pos()
							ps.writeLine = delLine
						}
					} else {
						ps.invalidateNonAssign()
						if ps.tier == TierAuto || ps.tier >= Tier4MayAlias {
							ps.clearActiveTier()
							ps.tier = Tier4MayAlias
							ps.tier4Sel = Tier4SelectMutatingCall
							ps.writePos = call.Pos()
							ps.writeLine = delLine
						}
					}
					state.setPathPolicy(pid, ps)
				})
			}
			if direct && hasExactKey {
				affected.forEach(func(pid pathID) {
					p := f.paths.pathOf(pid)
					if len(p.segs) == len(targetMap.segs)+1 && p.segs[len(targetMap.segs)].equal(exactKeySeg) {
						state.transferredPriorCheck.clear(pid)
					}
				})
			}
		}
		mp, st := resolveTrackedPath(f.info, unwrapSharedMapConvExpr(f.info, call.Args[0]))
		if st != pathOK || !mp.isMap {
			if _, contType, _, okD := extractDerefContainerBase(f.info, call.Args[0]); okD && isMapType(contType) && f.containers != nil {
				for _, cp := range f.containers.paths {
					if !cp.isMap || !f.derefContainerMayAlias(contType, cp) {
						continue
					}
					applyDeleteOnMap(cp, false)
					if nsIDs := f.nonStable.idsUsingVar(cp.root); !nsIDs.isEmpty() {
						state.nonStableLitNil.andNot(nsIDs)
						state.nonStableCovered.andNot(nsIDs)
					}
				}
			}
			return
		}
		applyDeleteOnMap(mp, true)
		if mPID, ok := f.paths.lookupPath(mp); ok {
			state.forEachAlias(mPID, func(otherPID pathID, mask linkDemoteMask) {
				otherMap := f.paths.pathOf(otherPID)
				if otherMap.isMap {
					applyDeleteOnMap(otherMap, mask.isUndemoted())
				}
			})
		}
		// Propagate delete(m, k) across derivedBacking (Row 3) and speculativeExternalAlias (Row 5) maps.
		if cid, okC := f.containers.lookup(mp); okC && f.cMeta != nil {
			hardOnly := ec != nil && ec.hardOnly
			for otherIdx := range len(f.containers.paths) {
				otherCID := pathID(otherIdx)
				if otherCID == cid {
					continue
				}
				otherMap := f.containers.pathOf(otherCID)
				if !otherMap.isMap {
					continue
				}
				if f.derivedBacking(cid, otherCID) {
					applyDeleteOnMap(otherMap, false)
				} else if f.speculativeExternalAlias(cid, otherCID) {
					f.demoteNestedContainersInScope(state, otherMap, constKey, constKey != "", hardOnly)
					affected := f.paths.pathsInContainerExcludingConstKey(otherMap, constKey, true)
					if !affected.isEmpty() {
						state.demoteEscapedProven(affected, hardOnly)
						affected.forEach(func(pid pathID) {
							state.clearKnownNilForNonTargetingCall(pid, hardOnly)
						})
					}
				}
			}
		}
		// Non-stable map entries on mp are invalidated by delete.
		if nsIDs := f.nonStable.idsUsingVar(mp.root); !nsIDs.isEmpty() {
			state.nonStableLitNil.andNot(nsIDs)
			state.clearNonStableCoveredSet(nsIDs)
		}
		return
	}

	if isBuiltinCall(f.info, call, "clear") && len(call.Args) == 1 {
		arg := call.Args[0]
		t := f.info.TypeOf(arg)
		if isMapType(t) {
			clearMap := func(targetMap canonPath, direct bool) {
				f.invalidateNestedContainersInScope(state, targetMap, "", false, canonPath{})
				affected := f.paths.pathsInContainer(targetMap)
				if affected.isEmpty() {
					return
				}
				if ec == nil || !ec.hardOnly {
					clrLine := f.lineOf(call.Pos())
					affected.forEach(func(pid pathID) {
						ps := f.effectivePathPolicy(pid, *state)
						p := f.paths.pathOf(pid)
						if p.isMapLookup() {
							tok := OriginToken{Kind: OriginMapLookup, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: call.Pos()}
							ps.slot = makeSlotFromToken(tok, false)
							ps.hasSlot = true
						} else if ps.slot.Unguarded.IsEmpty() && !ps.slot.Retained.IsEmpty() {
							ps.slot.Unguarded = ReseedUnguardedOrigins(ps.slot.Retained)
						}
						if direct {
							ps.invalidateByDirectOrPrefixWrite()
							if ps.hasPriorCheck() && (ps.tier == TierAuto || ps.tier >= Tier7DirectInvalidation) {
								ps.clearActiveTier()
								ps.tier = Tier7DirectInvalidation
								ps.writePos = call.Pos()
								ps.writeLine = clrLine
							}
						} else {
							ps.invalidateNonAssign()
							if ps.tier == TierAuto || ps.tier >= Tier4MayAlias {
								ps.clearActiveTier()
								ps.tier = Tier4MayAlias
								ps.tier4Sel = Tier4SelectMutatingCall
								ps.writePos = call.Pos()
								ps.writeLine = clrLine
							}
						}
						state.setPathPolicy(pid, ps)
					})
				}
				f.killPaths(state, affected, ec)
				if direct {
					state.transferredPriorCheck.andNot(affected)
				}
			}
			mp, st := resolveTrackedPath(f.info, unwrapSharedMapConvExpr(f.info, arg))
			if st != pathOK || !mp.isMap {
				if _, contType, _, okD := extractDerefContainerBase(f.info, arg); okD && isMapType(contType) && f.containers != nil {
					for _, cp := range f.containers.paths {
						if !cp.isMap || !f.derefContainerMayAlias(contType, cp) {
							continue
						}
						clearMap(cp, false)
						if nsIDs := f.nonStable.idsUsingVar(cp.root); !nsIDs.isEmpty() {
							state.nonStableLitNil.andNot(nsIDs)
							state.nonStableCovered.andNot(nsIDs)
						}
					}
				}
				return
			}
			clearMap(mp, true)
			if mCID, okC := f.containers.lookup(mp); okC {
				// Direct clear(m) resets map container state to Empty-init (allElemsHard = true).
				emptyPol := NewContainerPolicyState(OriginSet{})
				ApplyCompleteOverwriteTriggerD(&emptyPol, false, OriginSet{})
				state.setContainerFact(mCID, containerFact{allElemsHard: true, knownLen: -1, policy: containerPolicyPtr(emptyPol, ec == nil || !ec.hardOnly)})
			}
			if mPID, ok := f.paths.lookupPath(mp); ok {
				state.forEachAlias(mPID, func(otherPID pathID, mask linkDemoteMask) {
					otherMap := f.paths.pathOf(otherPID)
					if otherMap.isMap {
						clearMap(otherMap, mask.isUndemoted())
						if mask.isUndemoted() {
							if oCID, okOC := f.containers.lookup(otherMap); okOC {
								state.setContainerFact(oCID, containerFact{allElemsHard: true, knownLen: -1})
							}
						}
					}
				})
			}
			if mCID, okC := f.containers.lookup(mp); okC && f.cMeta != nil {
				hardOnly := ec != nil && ec.hardOnly
				for otherIdx := range len(f.containers.paths) {
					otherCID := pathID(otherIdx)
					if otherCID == mCID {
						continue
					}
					otherMap := f.containers.pathOf(otherCID)
					if !otherMap.isMap {
						continue
					}
					if f.derivedBacking(mCID, otherCID) {
						clearMap(otherMap, false)
					} else if f.speculativeExternalAlias(mCID, otherCID) {
						affected := f.paths.pathsInContainer(otherMap)
						if !affected.isEmpty() {
							state.demoteEscapedProven(affected, hardOnly)
							affected.forEach(func(pid pathID) {
								state.clearKnownNilForNonTargetingCall(pid, hardOnly)
							})
						}
					}
				}
			}
			if nsIDs := f.nonStable.idsUsingVar(mp.root); !nsIDs.isEmpty() {
				state.nonStableLitNil.andNot(nsIDs)
				state.clearNonStableCoveredSet(nsIDs)
			}
			return
		}
		if isSliceType(t) {
			hardOnly := ec != nil && ec.hardOnly
			applyClearOnSlice := func(targetP canonPath, directFull bool) {
				preLen := -1
				preAllKN := false
				cid, hasCID := f.containers.lookup(targetP)
				if hasCID {
					pf := f.getContainerFact(*state, cid)
					preLen = pf.knownLen
					preAllKN = pf.allElemsKnownNil
				}
				if preLen == 0 {
					return
				}
				affected := f.paths.pathsInContainer(targetP)
				if !affected.isEmpty() {
					if directFull {
						if !hardOnly {
							clrLine := f.lineOf(call.Pos())
							affected.forEach(func(pid pathID) {
								ps := f.effectivePathPolicy(pid, *state)
								nilTok := OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: call.Pos()}
								ps.slot.LocalNilEv = true
								ps.slot.Unguarded = ps.slot.Unguarded.WithToken(nilTok)
								ps.slot.Retained = ps.slot.Retained.WithToken(nilTok)
								ps.hasSlot = true
								ps.invalidateByDirectOrPrefixWrite()
								if ps.hasPriorCheck() && (ps.tier == TierAuto || ps.tier >= Tier7DirectInvalidation) {
									ps.clearActiveTier()
									ps.tier = Tier7DirectInvalidation
									ps.writePos = call.Pos()
									ps.writeLine = clrLine
								}
								state.setPathPolicy(pid, ps)
							})
						}
						savedIB := state.inBounds.clone()
						savedIB.intersect(affected)
						f.killPaths(state, affected, ec)
						state.inBounds.union(savedIB)
						if preLen > 0 {
							affected.forEach(func(pid pathID) {
								p := f.paths.pathOf(pid)
								if len(p.segs) == len(targetP.segs)+1 && (p.isPtr || p.isMap) {
									if cIdx, isConst := p.lastConstIndex(); isConst && cIdx < preLen {
										state.knownNil.set(pid)
									}
								}
							})
						}
					} else {
						f.mayAliasInvalidatePathsFull(state, affected, ec)
					}
				}
				f.invalidateNestedContainersInScope(state, targetP, "", false, canonPath{})
				f.invalidateIndexKeysForArrayContainer(state, targetP, ec)
				if hasCID {
					fact := f.getContainerFact(*state, cid)
					fact.allElemsHard = false
					fact.allElemsSoft = false
					fact.initConst = bitSet{}
					fact.softInitConst = bitSet{}
					fact.overwrittenConst = 0
					fact.knownZeroInit = true
					if directFull {
						fact.allElemsKnownNil = preAllKN || preLen > 0
						fact.branchMergeLine = 0
						fact.branchMergePos = token.NoPos
					}
					if !hardOnly && isPtrOrMapType(containerElemType(targetP.typ)) {
						pol := f.effectiveContainerPolicy(cid, *state).Clone()
						pol.ElemInitNilEv = true
						pol.ElemInitOrigins = pol.ElemInitOrigins.WithToken(OriginToken{
							Kind:       OriginExplicitNilAssign,
							Depth:      ExportedDepthInf,
							LocalNilEv: true,
							AssignPos:  call.Pos(),
						})
						if directFull {
							pol.ClearElemSlots()
							pol.ElemSlotSet = 0
						} else {
							pol.Tier4Imprecision = pol.Tier4Imprecision.Join(Tier4Imprecision{
								Present:       true,
								Kind:          ContainerImprecisionMutatingCall,
								Line:          f.lineOf(call.Pos()),
								Pos:           call.Pos(),
								ContainerDisp: targetP.display,
							})
						}
						fact.setPolicy(pol)
					}
					state.setContainerFact(cid, fact)
				}
			}

			sp, partial, okS := unwrapSharedSliceTarget(f.info, arg)
			if !okS {
				if _, contType, _, okD := extractDerefContainerBase(f.info, arg); okD && isSliceType(contType) && f.containers != nil {
					for _, cp := range f.containers.paths {
						if !f.derefContainerMayAlias(contType, cp) {
							continue
						}
						applyClearOnSlice(cp, false)
						if nsIDs := f.nonStable.idsUsingVar(cp.root); !nsIDs.isEmpty() {
							state.nonStableLitNil.andNot(nsIDs)
							state.nonStableCovered.andNot(nsIDs)
						}
					}
				}
				return
			}

			applyClearOnSlice(sp, !partial)

			if sCID, okC := f.containers.lookup(sp); okC {
				var visited bitSet
				visited.set(sCID)
				if len(state.sliceAliases) > 0 {
					forEachAliasInMap(state.sliceAliases, sCID, func(otherCID pathID, mask linkDemoteMask) {
						visited.set(otherCID)
						applyClearOnSlice(f.containers.pathOf(otherCID), !partial && mask.isUndemoted())
					})
				}
				if f.cMeta != nil {
					for otherIdx := range len(f.containers.paths) {
						otherCID := pathID(otherIdx)
						if visited.has(otherCID) {
							continue
						}
						otherP := f.containers.pathOf(otherCID)
						if f.derivedBacking(sCID, otherCID) {
							applyClearOnSlice(otherP, false)
						} else if f.speculativeExternalAlias(sCID, otherCID) {
							f.demoteContainer(state, otherCID, hardOnly, true)
							otherAffected := f.paths.pathsInContainer(otherP)
							if !otherAffected.isEmpty() {
								state.demoteEscapedProven(otherAffected, hardOnly)
								otherAffected.forEach(func(pid pathID) {
									state.clearKnownNilForNonTargetingCall(pid, hardOnly)
								})
							}
						}
					}
				}
			}
			if nsIDs := f.nonStable.idsUsingVar(sp.root); !nsIDs.isEmpty() {
				state.nonStableLitNil.andNot(nsIDs)
				state.clearNonStableCoveredSet(nsIDs)
			}
		}
	}
}
