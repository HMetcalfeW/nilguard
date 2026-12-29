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

// addAlias records dst == src with status mask and closes transitively over
// src's existing alias neighborhood.
func (s *flowState) addAlias(dst, src pathID, mask linkDemoteMask) {
	if dst == src || mask == 0 {
		return
	}
	if s.aliases == nil {
		s.aliases = make(aliasMap)
	}
	// Collect src's existing neighbors before mutating s.aliases.
	type neighbor struct {
		id   pathID
		mask linkDemoteMask
	}
	var neighbors []neighbor
	for pair, existing := range s.aliases {
		if pair.a == src && pair.b != dst {
			neighbors = append(neighbors, neighbor{id: pair.b, mask: existing})
		} else if pair.b == src && pair.a != dst {
			neighbors = append(neighbors, neighbor{id: pair.a, mask: existing})
		}
	}
	s.aliases[makeAliasPair(dst, src)] = mask
	for _, n := range neighbors {
		combined := mask | n.mask
		if (mask.isDemoted() || n.mask.isDemoted()) && combined == (linkU|linkT) {
			combined = linkT
		} else if (mask.isDemoted() || n.mask.isDemoted()) && combined == (linkU|linkNT) {
			combined = linkNT
		} else if mask.isDemoted() || n.mask.isDemoted() {
			combined &^= linkU
		}
		p := makeAliasPair(dst, n.id)
		if cur, exists := s.aliases[p]; exists {
			s.aliases[p] = cur | combined
		} else {
			s.aliases[p] = combined
		}
	}
}

// removeAliases removes every alias pair involving any pathID in pids.
func (s *flowState) removeAliases(pids bitSet) {
	if len(s.aliases) == 0 || pids.isEmpty() {
		return
	}
	for pair := range s.aliases {
		if pids.has(pair.a) || pids.has(pair.b) {
			delete(s.aliases, pair)
		}
	}
	if len(s.aliases) == 0 {
		s.aliases = nil
	}
}

// demoteAliases transitions any live alias touching targets to include
// demoteBit (linkT or linkNT), stripping pure-linkU status.
func (s *flowState) demoteAliases(targets bitSet, demoteBit linkDemoteMask) {
	if len(s.aliases) == 0 || targets.isEmpty() || demoteBit == 0 {
		return
	}
	for pair, mask := range s.aliases {
		if targets.has(pair.a) || targets.has(pair.b) {
			s.aliases[pair] = (mask &^ linkU) | demoteBit
		}
	}
}

// forEachAlias calls fn for every pathID aliased to pid along with its
// {U, T, NT} demotion mask.
func (s *flowState) forEachAlias(pid pathID, fn func(other pathID, mask linkDemoteMask)) {
	if len(s.aliases) == 0 {
		return
	}
	for pair, mask := range s.aliases {
		if pair.a == pid {
			fn(pair.b, mask)
		} else if pair.b == pid {
			fn(pair.a, mask)
		}
	}
}

// propagateProvenNonNil sets hardProvenNonNil on pid and all undemoted live
// aliases, and (in Phase 1b) sets policyTrusted soft non-nil on demoted live
// aliases while respecting frozen knownNil dominance.
func (s *flowState) propagateProvenNonNil(pid pathID, hardOnly bool) {
	if !s.reachable {
		return
	}
	s.setProvenNonNil(pid)
	if len(s.aliases) == 0 {
		return
	}
	s.forEachAlias(pid, func(other pathID, mask linkDemoteMask) {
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
func (s *flowState) propagatePolicyTrusted(pid pathID) {
	if !s.reachable {
		return
	}
	if !s.knownNil.has(pid) {
		s.setPolicyTrustedNonNil(pid)
	}
	if len(s.aliases) == 0 {
		return
	}
	s.forEachAlias(pid, func(other pathID, _ linkDemoteMask) {
		if !s.knownNil.has(other) {
			s.setPolicyTrustedNonNil(other)
		}
	})
}

// propagateKnownNil marks pid and all undemoted live aliases as knownNil
// (pruning the branch if any is hardProvenNonNil), and revokes policyTrusted
// on demoted live aliases without setting knownNil or pruning.
func (s *flowState) propagateKnownNil(pid pathID, hardOnly, suppressPrior bool) {
	if !s.reachable {
		return
	}
	if s.isHardProvenNonNil(pid) {
		*s = flowState{}
		return
	}
	contradicted := false
	s.forEachAlias(pid, func(other pathID, mask linkDemoteMask) {
		if mask.isUndemoted() && s.isHardProvenNonNil(other) {
			contradicted = true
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
	s.forEachAlias(pid, func(other pathID, mask linkDemoteMask) {
		if !hardOnly && !suppressPrior {
			s.transferredPriorCheck.set(other)
		}
		if mask.isUndemoted() {
			s.revokeAndMarkKnownNil(other)
		} else if !hardOnly {
			// Demoted link: revoke optimistic non-nil without setting knownNil.
			if s.policyTrusted.has(other) {
				s.nonNil.clear(other)
				s.policyTrusted.clear(other)
			}
			s.postReportNonNil.clear(other)
		}
	})
}

// propagatePostReport sets postReportNonNil on pid and all undemoted live
// aliases per [R-EMIT].
func (s *flowState) propagatePostReport(pid pathID) {
	s.postReportNonNil.set(pid)
	if len(s.aliases) == 0 {
		return
	}
	s.forEachAlias(pid, func(other pathID, mask linkDemoteMask) {
		if mask.isUndemoted() {
			s.postReportNonNil.set(other)
		}
	})
}

// propagatePriorCheck records direct priorNilCheck on pid and
// transferredPriorCheck on all live aliases of pid.
func (s *flowState) propagatePriorCheck(pid pathID) {
	s.priorNilCheck.set(pid)
	if len(s.aliases) == 0 {
		return
	}
	s.forEachAlias(pid, func(other pathID, _ linkDemoteMask) {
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

	copyOne := func(dstPID, srcPID pathID) {
		if dstPID == srcPID {
			return
		}
		if in.isHardProvenNonNil(srcPID) {
			out.setProvenNonNil(dstPID)
		} else if !hardOnly && in.nonNil.has(srcPID) {
			out.setPolicyTrustedNonNil(dstPID)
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
		if sp.usesAnyObj(allEffects) {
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
			if !ok || sp.usesAnyObj(allEffects) || sp.usesAnyObj(lhsKilled) {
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
		if !sp.hasStrictPrefix(srcPath) || sp.usesAnyObj(allEffects) {
			continue
		}
		dp, ok := dstPath.appendSuffix(sp, len(srcPath.segs))
		if !ok {
			continue
		}
		if dstCID, found := f.containers.lookup(dp); found {
			out.setContainerFact(dstCID, f.getContainerFact(in, pathID(srcCIDIdx)).clone())
		}
	}
}

// propagateSharedStorageWrite propagates a direct write `writtenPath = rhs`
// through any live pointer/map alias of a strict prefix of writtenPath:
//   - Undemoted (`linkU`): applies direct write update onto the aliased target.
//   - Demoted (`linkT|linkNT`): applies may-alias invalidation (killing nonNil/
//     knownNil/links while preserving transferredPriorCheck).
func (f *funcFlow) propagateSharedStorageWrite(
	writtenPath canonPath,
	rhs ast.Expr,
	preAssign flowState,
	lhsKilled, allEffects map[types.Object]bool,
	out *flowState,
	ec *evalCtx,
) {
	if writtenPath.root == nil || len(writtenPath.segs) == 0 || len(preAssign.aliases) == 0 {
		return
	}
	prefixes := writtenPath.strictTrackedPrefixes()
	for _, pref := range prefixes {
		if !pref.isPtr && !pref.isMap {
			continue
		}
		prefPID, ok := f.paths.lookupPath(pref)
		if !ok {
			continue
		}
		startSeg := len(pref.segs)
		preAssign.forEachAlias(prefPID, func(aliasBasePID pathID, mask linkDemoteMask) {
			aliasBase := f.paths.pathOf(aliasBasePID)
			if aliasBase.root == nil {
				return
			}
			// Rebase written suffix onto aliasBase.
			targetPath, ok := aliasBase.appendSuffix(writtenPath, startSeg)
			if !ok || targetPath.equal(writtenPath) {
				return
			}
			if mask.isUndemoted() {
				// Undemoted shared-storage alias: kill strict subpaths & update target.
				f.killPathPrefix(out, targetPath, ec)
				if targetPID, found := f.paths.lookupPath(targetPath); found {
					if rhs != nil {
						f.applyPointerAssignNoAliasWrite(targetPID, rhs, preAssign, lhsKilled, allEffects, out, ec)
					}
				}
				return
			}
			// Demoted shared-storage alias: may-alias invalidation (keep transferredPriorCheck!).
			if pref.isMap {
				constKey := ""
				if k, isConst := writtenPath.lastConstMapKey(); isConst && startSeg == len(writtenPath.segs)-1 {
					constKey = k
				}
				affected := f.paths.pathsInContainerExcludingConstKey(aliasBase, constKey, true)
				f.mayAliasInvalidatePaths(out, affected, rhs, ec)
			} else {
				affected := f.paths.pathsDependingOnPrefix(targetPath)
				f.mayAliasInvalidatePaths(out, affected, rhs, ec)
			}
		})
	}
}

// mayAliasInvalidatePaths applies [R-INVALIDATE] items 1 & 4a to affected
// paths without clearing transferredPriorCheck (non-assignment invalidation).
// When rhs is guaranteed non-nil in the active phase, existing non-nil facts
// on affected paths are preserved while knownNil is cleared.
func (f *funcFlow) mayAliasInvalidatePaths(state *flowState, affected bitSet, rhs ast.Expr, ec *evalCtx) {
	if affected.isEmpty() {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	if rhs != nil && f.isGuaranteedNonNilRHS(rhs, *state, hardOnly) {
		affected.forEach(func(pid pathID) {
			state.clearKnownNilOnPossibleNonNilWrite(pid)
		})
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
}

func (f *funcFlow) isGuaranteedNonNilRHS(rhs ast.Expr, state flowState, hardOnly bool) bool {
	if rhs == nil {
		return false
	}
	if isGuaranteedNonNilExpr(f.info, rhs) {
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
	if st != pathOK || base.depth+1 > maxTrackedPathDepth {
		return
	}
	if f.targetWritesPath(rs.Key, base) || f.targetWritesPath(rs.Value, base) {
		return
	}
	if f.stmtReassignsPrefix(rs.Body, base) {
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
		// element write in the body diverges from range's copy and suppresses
		// v == arr[i].
		if f.stmtMutatesContainerElements(rs.Body, base) {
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
	elemPID, okEP := f.paths.lookupPath(elemPath)
	if !okEP {
		return
	}
	mask := linkU
	if f.bodyHasDemotingOp(rs.Body) && !f.isUnescapedLocalBase(base) {
		mask = linkNT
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
		state.setPolicyTrustedNonNil(vPID)
	}
}

func (f *funcFlow) stmtMutatesContainerElements(body *ast.BlockStmt, base canonPath) bool {
	if body == nil || base.root == nil {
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
					if lp, st := decomposePath(f.info, idx.X); st == pathOK && lp.equal(base) {
						mutated = true
						return false
					}
				}
			}
		case *ast.CallExpr:
			if isBuiltinCall(f.info, x, "clear") && len(x.Args) == 1 {
				if lp, st := decomposePath(f.info, x.Args[0]); st == pathOK && lp.equal(base) {
					mutated = true
					return false
				}
			}
		}
		return true
	})
	return mutated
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

func (f *funcFlow) isUnescapedLocalBase(p canonPath) bool {
	if p.root == nil {
		return false
	}
	if p.hasPointerOrMapHop() || f.isEscapedObj(p.root) {
		return false
	}
	return true
}

// applyBuiltinDeleteOrClear handles builtin delete(m, k), clear(m), and
// clear(slice) invalidations across direct paths and live/demoted aliases.
func (f *funcFlow) applyBuiltinDeleteOrClear(call *ast.CallExpr, state *flowState, ec *evalCtx) {
	if call == nil || !state.reachable || f.info == nil {
		return
	}
	if isBuiltinCall(f.info, call, "delete") && len(call.Args) == 2 {
		mp, st := resolveTrackedPath(f.info, call.Args[0])
		if st != pathOK || !mp.isMap {
			return
		}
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
			if direct && hasExactKey {
				affected.forEach(func(pid pathID) {
					p := f.paths.pathOf(pid)
					if len(p.segs) == len(targetMap.segs)+1 && p.segs[len(targetMap.segs)].equal(exactKeySeg) {
						state.transferredPriorCheck.clear(pid)
					}
				})
			}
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
					affected := f.paths.pathsInContainerExcludingConstKey(otherMap, constKey, true)
					if !affected.isEmpty() {
						state.demoteEscapedProven(affected, hardOnly)
						affected.forEach(func(pid pathID) {
							state.clearKnownNilForNonTargetingCall(pid)
						})
					}
				}
			}
		}
		// Non-stable map entries on mp are invalidated by delete.
		if nsIDs := f.nonStable.idsUsingVar(mp.root); !nsIDs.isEmpty() {
			state.nonStableLitNil.andNot(nsIDs)
			state.nonStableCovered.andNot(nsIDs)
		}
		return
	}

	if isBuiltinCall(f.info, call, "clear") && len(call.Args) == 1 {
		arg := call.Args[0]
		t := f.info.TypeOf(arg)
		if isMapType(t) {
			mp, st := resolveTrackedPath(f.info, arg)
			if st != pathOK || !mp.isMap {
				return
			}
			clearMap := func(targetMap canonPath, direct bool) {
				affected := f.paths.pathsInContainer(targetMap)
				if affected.isEmpty() {
					return
				}
				f.killPaths(state, affected, ec)
				if direct {
					state.transferredPriorCheck.andNot(affected)
				}
			}
			clearMap(mp, true)
			if mCID, okC := f.containers.lookup(mp); okC {
				// Direct clear(m) resets map container state to Empty-init (allElemsHard = true).
				state.setContainerFact(mCID, containerFact{allElemsHard: true, knownLen: -1})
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
								state.clearKnownNilForNonTargetingCall(pid)
							})
						}
					}
				}
			}
			if nsIDs := f.nonStable.idsUsingVar(mp.root); !nsIDs.isEmpty() {
				state.nonStableLitNil.andNot(nsIDs)
				state.nonStableCovered.andNot(nsIDs)
			}
			return
		}
		if isSliceType(t) {
			sp, st := decomposePath(f.info, arg)
			if st != pathOK {
				return
			}
			clearSliceFact := func(cid pathID) {
				fact := f.getContainerFact(*state, cid)
				fact.allElemsHard = false
				fact.allElemsSoft = false
				fact.initConst = bitSet{}
				fact.softInitConst = bitSet{}
				fact.knownZeroInit = true
				state.setContainerFact(cid, fact)
			}
			affected := f.paths.pathsInContainer(sp)
			if !affected.isEmpty() {
				f.killPaths(state, affected, ec)
				// clear(slice) zeroes elements to nil in place!
				affected.forEach(func(pid pathID) {
					p := f.paths.pathOf(pid)
					if len(p.segs) == len(sp.segs)+1 && (p.isPtr || p.isMap) {
						state.knownNil.set(pid)
					}
				})
			}
			if sCID, okC := f.containers.lookup(sp); okC {
				clearSliceFact(sCID)
				if f.cMeta != nil {
					hardOnly := ec != nil && ec.hardOnly
					for otherIdx := range len(f.containers.paths) {
						otherCID := pathID(otherIdx)
						if otherCID == sCID {
							continue
						}
						otherP := f.containers.pathOf(otherCID)
						if f.derivedBacking(sCID, otherCID) {
							clearSliceFact(otherCID)
							f.mayAliasInvalidatePaths(state, f.paths.pathsInContainer(otherP), nil, ec)
						} else if f.speculativeExternalAlias(sCID, otherCID) {
							f.demoteContainer(state, otherCID, hardOnly, true)
							otherAffected := f.paths.pathsInContainer(otherP)
							if !otherAffected.isEmpty() {
								state.demoteEscapedProven(otherAffected, hardOnly)
								otherAffected.forEach(func(pid pathID) {
									state.clearKnownNilForNonTargetingCall(pid)
								})
							}
						}
					}
				}
			}
			if nsIDs := f.nonStable.idsUsingVar(sp.root); !nsIDs.isEmpty() {
				state.nonStableLitNil.andNot(nsIDs)
				state.nonStableCovered.andNot(nsIDs)
			}
		}
	}
}
