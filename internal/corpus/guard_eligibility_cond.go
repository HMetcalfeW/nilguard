package corpus

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

func knownNonNilFromMap(
	paths *pathTable,
	nonNil map[pathID]bool,
	pkgNonNilVars map[*types.Var]string,
	eqAliases eqPartition,
) func(guardPath) bool {
	return func(gp guardPath) bool {
		if gp.root == nil {
			return false
		}
		if gp.depth == 0 && len(gp.segs) == 0 && pkgNonNilVars[gp.root] != "" {
			return true
		}
		if paths == nil {
			return false
		}
		id := paths.intern(gp)
		if nonNil[id] {
			return true
		}
		for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, id) {
			if nonNil[mid] {
				return true
			}
			mp := paths.get(mid)
			if mp.depth == 0 && len(mp.segs) == 0 && mp.root != nil && pkgNonNilVars[mp.root] != "" {
				return true
			}
		}
		return false
	}
}

func knownNilFromMap(
	paths *pathTable,
	knownNil map[pathID]bool,
	eqAliases eqPartition,
) func(guardPath) bool {
	if len(knownNil) == 0 || paths == nil {
		return nil
	}
	return func(gp guardPath) bool {
		if gp.root == nil {
			return false
		}
		id := paths.intern(gp)
		if knownNil[id] {
			return true
		}
		for _, ep := range expandEqPathsWithPrefixesTrackingDemotion(paths, eqLookupFromPartition(eqAliases), id) {
			if ep.demoted {
				continue
			}
			if knownNil[ep.id] {
				return true
			}
		}
		return false
	}
}

func collectCondDemotedBoolNilPaths(
	info *types.Info,
	expr ast.Expr,
	condTrue bool,
	paths *pathTable,
	boolLinks map[*types.Var]*boolGuardLink,
) []guardPath {
	if len(boolLinks) == 0 || paths == nil || expr == nil {
		return nil
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.Ident:
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok {
			return nil
		}
		link := boolLinks[v]
		if link.isEmpty() || !link.effectiveDemotion().isDemoted() {
			return nil
		}
		ids := link.branch(condTrue).knownNil
		if len(ids) == 0 {
			return nil
		}
		out := make([]guardPath, 0, len(ids))
		for _, id := range ids {
			if gp := paths.get(id); gp.root != nil {
				out = append(out, gp)
			}
		}
		return out
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondDemotedBoolNilPaths(info, e.X, !condTrue, paths, boolLinks)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondDemotedBoolNilPaths(info, e.X, condTrue, paths, boolLinks)
			right := collectCondDemotedBoolNilPaths(info, e.Y, condTrue, paths, boolLinks)
			return appendUniquePaths(left, right)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			left := collectCondDemotedBoolNilPaths(info, e.X, condTrue, paths, boolLinks)
			if len(left) == 0 {
				return nil
			}
			right := collectCondDemotedBoolNilPaths(info, e.Y, condTrue, paths, boolLinks)
			if len(right) == 0 {
				return nil
			}
			var out []guardPath
			for _, lp := range left {
				if containsGuardPath(right, lp) && !containsGuardPath(out, lp) {
					out = append(out, lp)
				}
			}
			return out
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondDemotedBoolNilPaths(info, other, wantTrue, paths, boolLinks)
			}
		}
	}
	return nil
}

func isPostContainerUnescapedInMaps(
	paths *pathTable,
	scope *funcScopeInfo,
	pkgNonNilVars map[*types.Var]string,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	localFresh map[pathID]bool,
	id pathID,
	gp guardPath,
) bool {
	if !isUnescapedLocalStorageInScope(scope, pkgNonNilVars, gp) || isContainerEscapedInScope(scope, gp.root) {
		return false
	}
	if isArrayType(gp.typ) {
		if isVarElemAliased(scope, gp.root) {
			return false
		}
	} else if !localFresh[id] {
		return false
	}
	for _, peer := range eq.peers[id] {
		pgp := paths.get(peer)
		if !isUnescapedLocalStorageInScope(scope, pkgNonNilVars, pgp) || isContainerEscapedInScope(scope, pgp.root) {
			return false
		}
	}
	for _, bid := range sliceBases[id] {
		bgp := paths.get(bid)
		if !isUnescapedLocalStorageInScope(scope, pkgNonNilVars, bgp) || isContainerEscapedInScope(scope, bgp.root) {
			return false
		}
	}
	return true
}

func revokePostContainerElemOnNilBranch(
	paths *pathTable,
	scope *funcScopeInfo,
	pkgNonNilVars map[*types.Var]string,
	curEq eqPartition,
	sliceBases map[pathID][]pathID,
	localFresh map[pathID]bool,
	allElemsNonNil map[pathID]bool,
	knownSliceLen map[pathID]int,
	constInitElems map[pathID]uint64,
	elemGP guardPath,
	viaDemotedLink bool,
) {
	if paths == nil || (len(allElemsNonNil) == 0 && len(constInitElems) == 0) || len(elemGP.segs) == 0 {
		return
	}
	last := elemGP.segs[len(elemGP.segs)-1]
	if last.kind != segIndexConst && last.kind != segIndexVar && last.kind != segIndexPath {
		return
	}
	parent, ok := elemGP.parentPath()
	if !ok {
		return
	}
	isMap := isMapType(parent.typ)
	constIdx, hasConst := segNonNegConstInt(last)
	for _, ec := range expandContainerAliases(paths, curEq, parent) {
		cid := paths.intern(ec)
		if cid == 0 {
			continue
		}
		if !allElemsNonNil[cid] && constInitElems[cid] == 0 {
			continue
		}
		if viaDemotedLink && isPostContainerUnescapedInMaps(paths, scope, pkgNonNilVars, curEq, sliceBases, localFresh, cid, ec) {
			continue
		}
		mask := constInitElems[cid]
		if allElemsNonNil[cid] && !isMap {
			kl := 0
			if knownSliceLen != nil {
				if n, hasLen := knownSliceLen[cid]; hasLen {
					kl = n + 1
				}
			}
			if n, hasN := constContainerLen(ec, kl); hasN {
				if fullMask, mok := fullConstIndexMask(n); mok {
					mask |= fullMask
				}
			}
		}
		delete(allElemsNonNil, cid)
		if !isMap && constInitElems != nil {
			if hasConst {
				if constIdx < maxZeroIndexedElems {
					mask &^= uint64(1) << uint(constIdx)
				}
				if mask == 0 {
					delete(constInitElems, cid)
				} else {
					constInitElems[cid] = mask
				}
			} else {
				delete(constInitElems, cid)
			}
		}
	}
}

func applyCondNonNilPaths(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	cond ast.Expr,
	condTrue bool,
	nonNilPaths map[pathID]bool,
	knownNilPaths map[pathID]bool,
	allElemsNonNil map[pathID]bool,
	knownSliceLen map[pathID]int,
	constInitElems map[pathID]uint64,
	localFresh map[pathID]bool,
	sliceBases map[pathID][]pathID,
	boolLinks map[*types.Var]*boolGuardLink,
	errLinks map[pathID]*types.Var,
	eqAliases *eqPartition,
	pkgNonNilVars map[*types.Var]string,
) {
	if nonNilPaths == nil {
		return
	}
	var curEq eqPartition
	if eqAliases != nil {
		curEq = *eqAliases
	}
	eqL := eqLookupFromPartition(curEq)
	knownNonNil := knownNonNilFromMap(paths, nonNilPaths, pkgNonNilVars, curEq)
	knownNil := knownNilFromMap(paths, knownNilPaths, curEq)
	for _, gp := range collectCondImpliedPathsWithKnown(info, cond, condTrue, true, paths, boolLinks, knownNonNil, knownNil, eqL) {
		for _, mid := range expandEqPathsWithPrefixes(paths, curEq, paths.intern(gp)) {
			nonNilPaths[mid] = true
			delete(knownNilPaths, mid)
		}
	}
	undemotedNil := collectCondImpliedPathsWithKnown(info, cond, condTrue, false, paths, boolLinks, nil, knownNil, eqL)
	for _, gp := range undemotedNil {
		for _, ep := range expandEqPathsWithPrefixesTrackingDemotion(paths, eqL, paths.intern(gp)) {
			epGP := paths.get(ep.id)
			revokePostContainerElemOnNilBranch(paths, scope, pkgNonNilVars, curEq, sliceBases, localFresh, allElemsNonNil, knownSliceLen, constInitElems, epGP, ep.demoted)
			if ep.demoted {
				if !isUnescapedLocalStorageInScope(scope, pkgNonNilVars, epGP) {
					delete(nonNilPaths, ep.id)
				}
				continue
			}
			delete(nonNilPaths, ep.id)
			if knownNilPaths != nil {
				knownNilPaths[ep.id] = true
			}
		}
	}
	for _, gp := range collectCondDemotedBoolNilPaths(info, cond, condTrue, paths, boolLinks) {
		if containsGuardPath(undemotedNil, gp) {
			continue
		}
		for _, ep := range expandEqPathsWithPrefixesTrackingDemotion(paths, eqL, paths.intern(gp)) {
			epGP := paths.get(ep.id)
			revokePostContainerElemOnNilBranch(paths, scope, pkgNonNilVars, curEq, sliceBases, localFresh, allElemsNonNil, knownSliceLen, constInitElems, epGP, true)
			if !isUnescapedLocalStorageInScope(scope, pkgNonNilVars, epGP) {
				delete(nonNilPaths, ep.id)
			}
		}
	}
	for _, ptrVar := range collectCondMayMatchErrorsAsTargets(info, cond, condTrue, boolLinks) {
		unlinkEqPartition(eqAliases, paths.bareVar(ptrVar))
		killEqPartitionForStrictSubPaths(paths, ptrVar, eqAliases)
		bare := bareVarPath(ptrVar)
		delete(knownNilPaths, paths.bareVar(ptrVar))
		for id := range nonNilPaths {
			gp := paths.get(id)
			if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
				delete(nonNilPaths, id)
			}
		}
		for id := range knownNilPaths {
			gp := paths.get(id)
			if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
				delete(knownNilPaths, id)
			}
		}
	}
	if eqAliases != nil {
		curEq = *eqAliases
	}
	for _, ptrVar := range collectCondImpliedErrorsAsTargets(info, cond, condTrue, boolLinks) {
		id := paths.bareVar(ptrVar)
		nonNilPaths[id] = true
		delete(knownNilPaths, id)
	}
	if len(errLinks) > 0 {
		if errVars := collectCondImpliedErrNilVars(info, cond, condTrue, boolLinks); len(errVars) > 0 {
			for id, ev := range errLinks {
				if slices.Contains(errVars, ev) {
					delete(errLinks, id)
					for _, mid := range expandEqPathsWithPrefixes(paths, curEq, id) {
						nonNilPaths[mid] = true
						delete(knownNilPaths, mid)
					}
				}
			}
		}
	}
	// Propagate newly unlocked non-nil paths (e.g. from err == nil or errors.As)
	// across p == q equal-edges in the same condition.
	if pairs := collectCondEqualPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		for _, added := range propagateEqualPairsIntoMap(paths, pairs, nonNilPaths, pkgNonNilVars, curEq) {
			delete(knownNilPaths, added)
		}
	}
}

func propagateEqualPairsIntoMap(
	paths *pathTable,
	pairs [][2]guardPath,
	nonNil map[pathID]bool,
	pkgNonNilVars map[*types.Var]string,
	eqAliases eqPartition,
) []pathID {
	if paths == nil || len(pairs) == 0 {
		return nil
	}
	known := knownNonNilFromMap(paths, nonNil, pkgNonNilVars, eqAliases)
	var added []pathID
	changed := true
	for changed {
		changed = false
		for _, pair := range pairs {
			aNonNil := known(pair[0])
			bNonNil := known(pair[1])
			if aNonNil && !bNonNil {
				for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(pair[1])) {
					if !nonNil[mid] {
						nonNil[mid] = true
						added = append(added, mid)
						changed = true
					}
				}
			} else if bNonNil && !aNonNil {
				for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(pair[0])) {
					if !nonNil[mid] {
						nonNil[mid] = true
						added = append(added, mid)
						changed = true
					}
				}
			}
		}
	}
	return added
}

func boolGuardLinkInvalidatedByAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhs, rhsExpr ast.Expr,
	link *boolGuardLink,
) bool {
	if link.isEmpty() {
		return false
	}
	star, isStar := unwrapParens(lhs).(*ast.StarExpr)
	for _, id := range link.referencedPaths {
		gp := paths.get(id)
		if lhsOrWriteTargetsInvalidateForAssign(info, lhs, rhsExpr, nil, gp) || assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, false, gp) {
			return true
		}
	}
	for _, rv := range link.referencedVars {
		bare := bareVarPath(rv)
		if lhsInvalidatesPath(info, lhs, bare) {
			return true
		}
		if isStar && starWriteMayInvalidatePath(info, scope, star, nil, false, bare) {
			return true
		}
	}
	return false
}

func killBoolNilLinksForAssignLHS(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	lhs, rhsExpr ast.Expr,
	links map[*types.Var]*boolGuardLink,
) {
	killBoolNilLinksForAssignLHSWithEq(info, scope, paths, eqPartition{}, nil, lhs, rhsExpr, links)
}

func killBoolNilLinksForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhs, rhsExpr ast.Expr,
	links map[*types.Var]*boolGuardLink,
) {
	if len(links) == 0 {
		return
	}
	star, isStar := unwrapParens(lhs).(*ast.StarExpr)
	for v, link := range links {
		bare := bareVarPath(v)
		if lhsInvalidatesPath(info, lhs, bare) {
			delete(links, v)
			continue
		}
		if isStar && starWriteMayInvalidatePath(info, scope, star, nil, false, bare) {
			delete(links, v)
			continue
		}
		if boolGuardLinkInvalidatedByAssignLHSWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, link) {
			delete(links, v)
			continue
		}
	}
}

func killBoolNilLinksForAddrPath(paths *pathTable, addrPath guardPath, links map[*types.Var]*boolGuardLink) {
	if len(links) == 0 {
		return
	}
	for v, link := range links {
		if bareVarPath(v).hasPrefix(addrPath) {
			delete(links, v)
			continue
		}
		killed := false
		for _, id := range link.referencedPaths {
			gp := paths.get(id)
			if gp.hasPrefix(addrPath) || gp.usesIndexKeyPrefix(addrPath) {
				killed = true
				break
			}
		}
		if !killed && len(addrPath.segs) == 0 && slices.Contains(link.referencedVars, addrPath.root) {
			killed = true
		}
		if killed {
			delete(links, v)
		}
	}
}

func killBoolNilLinksForStrictSubPaths(paths *pathTable, targetVar *types.Var, links map[*types.Var]*boolGuardLink) {
	if len(links) == 0 || targetVar == nil {
		return
	}
	bare := bareVarPath(targetVar)
	for v, link := range links {
		for _, id := range link.referencedPaths {
			gp := paths.get(id)
			if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
				delete(links, v)
				break
			}
		}
	}
}

func killBoolNilLinksForVar(paths *pathTable, targetVar *types.Var, links map[*types.Var]*boolGuardLink) {
	if len(links) == 0 || targetVar == nil {
		return
	}
	bare := bareVarPath(targetVar)
	for v, link := range links {
		if v == targetVar || slices.Contains(link.referencedVars, targetVar) {
			delete(links, v)
			continue
		}
		for _, id := range link.referencedPaths {
			gp := paths.get(id)
			if gp.hasPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
				delete(links, v)
				break
			}
		}
	}
}

func killBoolNilLinksForContainerMutation(
	info *types.Info,
	paths *pathTable,
	call *ast.CallExpr,
	links map[*types.Var]*boolGuardLink,
) {
	killBoolNilLinksForContainerMutationWithEq(info, paths, eqPartition{}, nil, call, links)
}

func killBoolNilLinksForContainerMutationWithEq(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	call *ast.CallExpr,
	links map[*types.Var]*boolGuardLink,
) {
	if len(links) == 0 {
		return
	}
	for v, link := range links {
		for _, id := range link.referencedPaths {
			if mapMutationCallMayInvalidateTargetWithEq(info, paths, eq, sliceBases, call, paths.get(id)) {
				delete(links, v)
				break
			}
		}
	}
}

func killErrLinksForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhs, rhsExpr ast.Expr,
	errLinks map[pathID]*types.Var,
) {
	if len(errLinks) == 0 {
		return
	}
	star, isStar := unwrapParens(lhs).(*ast.StarExpr)
	for id, ev := range errLinks {
		gp := paths.get(id)
		if lhsOrWriteTargetsInvalidateForAssign(info, lhs, rhsExpr, nil, gp) || assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, false, gp) {
			delete(errLinks, id)
			continue
		}
		if ev != nil {
			bare := bareVarPath(ev)
			if lhsInvalidatesPath(info, lhs, bare) || (isStar && starWriteMayInvalidatePath(info, scope, star, nil, false, bare)) {
				delete(errLinks, id)
			}
		}
	}
}

func killErrLinksForAddrPath(paths *pathTable, addrPath guardPath, errLinks map[pathID]*types.Var) {
	if len(errLinks) == 0 {
		return
	}
	for id, ev := range errLinks {
		gp := paths.get(id)
		if gp.hasPrefix(addrPath) || gp.usesIndexKeyPrefix(addrPath) || (ev != nil && bareVarPath(ev).hasPrefix(addrPath)) {
			delete(errLinks, id)
		}
	}
}

func killErrLinksForStrictSubPaths(paths *pathTable, targetVar *types.Var, errLinks map[pathID]*types.Var) {
	if len(errLinks) == 0 || targetVar == nil {
		return
	}
	bare := bareVarPath(targetVar)
	for id := range errLinks {
		gp := paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(errLinks, id)
		}
	}
}

func killErrLinksForContainerMutationWithEq(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	call *ast.CallExpr,
	errLinks map[pathID]*types.Var,
) {
	if len(errLinks) == 0 {
		return
	}
	for id := range errLinks {
		if mapMutationCallMayInvalidateTargetWithEq(info, paths, eq, sliceBases, call, paths.get(id)) {
			delete(errLinks, id)
		}
	}
}

func recordMultiReturnErrLinks(
	info *types.Info,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhs []ast.Expr,
	errLinks *map[pathID]*types.Var,
) {
	if len(lhs) < 2 || len(rhs) != 1 {
		return
	}
	call, ok := unwrapParens(rhs[0]).(*ast.CallExpr)
	if !ok {
		return
	}
	lastID, ok := unwrapParens(lhs[len(lhs)-1]).(*ast.Ident)
	if !ok || lastID.Name == "_" {
		return
	}
	errVar, ok := info.ObjectOf(lastID).(*types.Var)
	if !ok || !isErrorType(errVar.Type()) || !callReturnsTrailingError(info, call, len(lhs)) {
		return
	}
	for _, l := range lhs[:len(lhs)-1] {
		if gp, st := resolveGuardPath(info, l); st == pathOK {
			for _, wt := range expandStorageWriteTargets(paths, preEq, gp) {
				if !isPtrOrMapType(wt.typ) || wt.depth > maxTrackedPathDepth {
					continue
				}
				if *errLinks == nil {
					*errLinks = make(map[pathID]*types.Var)
				}
				(*errLinks)[paths.intern(wt)] = errVar
			}
		}
	}
}

type pendingBoolNilLink struct {
	boolVar *types.Var
	link    *boolGuardLink
}

func assignInvalidatesPendingBoolLink(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhs []ast.Expr,
	idx int,
	pending pendingBoolNilLink,
) bool {
	if pending.link.isEmpty() {
		return true
	}
	bareBool := bareVarPath(pending.boolVar)
	for j, l := range lhs {
		if j > idx && lhsInvalidatesPath(info, l, bareBool) {
			return true
		}
		var rhsExpr ast.Expr
		if j < len(rhs) {
			rhsExpr = rhs[j]
		}
		if boolGuardLinkInvalidatedByAssignLHSWithEq(info, scope, paths, preEq, nil, l, rhsExpr, pending.link) {
			return true
		}
	}
	return false
}

func recordBoolNilLinksForDirectAssign(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	lhs, rhs []ast.Expr,
	preLinks map[*types.Var]*boolGuardLink,
	dstLinks *map[*types.Var]*boolGuardLink,
) {
	recordBoolNilLinksForDirectAssignWithKnown(info, scope, paths, eqPartition{}, lhs, rhs, preLinks, nil, nil, dstLinks)
}

func recordBoolNilLinksForDirectAssignWithKnown(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhs []ast.Expr,
	preLinks map[*types.Var]*boolGuardLink,
	knownNonNil func(guardPath) bool,
	knownNil func(guardPath) bool,
	dstLinks *map[*types.Var]*boolGuardLink,
) {
	for i, l := range lhs {
		bv, ok := isBoolVar(info, l)
		if !ok {
			continue
		}
		link := extractBoolGuardLinkWithKnown(info, rhs[i], paths, preLinks, nil, knownNonNil, knownNil)
		if link.isEmpty() {
			continue
		}
		pending := pendingBoolNilLink{
			boolVar: bv,
			link:    link,
		}
		if assignInvalidatesPendingBoolLink(info, scope, paths, preEq, lhs, rhs, i, pending) {
			continue
		}
		if *dstLinks == nil {
			*dstLinks = make(map[*types.Var]*boolGuardLink)
		}
		(*dstLinks)[bv] = link
	}
}

func recordMapCommaOkBoolLink(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs, rhs []ast.Expr,
	dstLinks *map[*types.Var]*boolGuardLink,
) {
	if len(lhs) != 2 || len(rhs) != 1 {
		return
	}
	idx, ok := unwrapParens(rhs[0]).(*ast.IndexExpr)
	if !ok {
		return
	}
	mp, st := resolveGuardPath(info, idx.X)
	if st != pathOK || !mp.isMap {
		return
	}
	okVar, isBool := isBoolVar(info, lhs[1])
	if !isBool {
		return
	}
	link := newBoolGuardLink(paths, boolBranchFacts{nonNil: []pathID{paths.intern(mp)}}, boolBranchFacts{})
	pending := pendingBoolNilLink{
		boolVar: okVar,
		link:    link,
	}
	if assignInvalidatesPendingBoolLink(info, scope, paths, preEq, lhs, nil, 1, pending) {
		return
	}
	if *dstLinks == nil {
		*dstLinks = make(map[*types.Var]*boolGuardLink)
	}
	(*dstLinks)[okVar] = link
}

func updateNonNilPathsForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhs, rhsExpr ast.Expr,
	rhsNonNil bool,
	writeTargets []guardPath,
	starBases []guardPath,
	nonNilPaths map[pathID]bool,
) {
	if nonNilPaths == nil {
		return
	}
	for id := range nonNilPaths {
		gp := paths.get(id)
		if lhsOrWriteTargetsInvalidateForAssign(info, lhs, rhsExpr, writeTargets, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, rhsNonNil, gp) {
			delete(nonNilPaths, id)
			continue
		}
		for _, sb := range starBases {
			if gp.hasStrictPrefix(sb) {
				delete(nonNilPaths, id)
				break
			}
		}
	}
	if rhsNonNil {
		for _, wt := range writeTargets {
			if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
				nonNilPaths[paths.intern(wt)] = true
			}
		}
	}
	if lit := extractCompositeLit(info, rhsExpr); lit != nil {
		var bases []guardPath
		if len(starBases) > 0 {
			bases = starBases
		} else if len(writeTargets) > 0 {
			bases = writeTargets
		} else if bp, ok := structAssignTargetPath(info, lhs); ok {
			bases = []guardPath{bp}
		}
		for _, bp := range bases {
			markCompositeLitNonNilPaths(info, paths, bp, lit, nil, nonNilPaths, nil)
		}
	}
}

func killAllElemsNonNilForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhs, rhsExpr ast.Expr,
	writeTargets []guardPath,
	starBases []guardPath,
	allElemsNonNil map[pathID]bool,
	knownSliceLen map[pathID]int,
	constInitElems map[pathID]uint64,
) {
	if len(allElemsNonNil) == 0 && len(knownSliceLen) == 0 && len(constInitElems) == 0 {
		return
	}
	if selfPath, isSelfAppend := isDirectSelfAppend(info, lhs, rhsExpr); isSelfAppend {
		targets := writeTargets
		if len(targets) == 0 {
			targets = expandStorageWriteTargets(paths, preEq, selfPath)
		}
		for _, wt := range targets {
			wid := paths.intern(wt)
			delete(allElemsNonNil, wid)
			delete(constInitElems, wid)
			delete(knownSliceLen, wid)
		}
		var mayHeaders []pathID
		for id := range allElemsNonNil {
			gp := paths.get(id)
			if !containsGuardPath(targets, gp) && isSliceType(gp.typ) &&
				assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, false, gp) {
				mayHeaders = append(mayHeaders, id)
			}
		}
		for id := range knownSliceLen {
			gp := paths.get(id)
			if !containsGuardPath(targets, gp) && isSliceType(gp.typ) &&
				assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, false, gp) &&
				!slices.Contains(mayHeaders, id) {
				mayHeaders = append(mayHeaders, id)
			}
		}
		for _, id := range mayHeaders {
			gp := paths.get(id)
			if allElemsNonNil[id] && constInitElems != nil {
				kl := 0
				if knownSliceLen != nil {
					if n, ok := knownSliceLen[id]; ok {
						kl = n + 1
					}
				}
				if n, hasN := constContainerLen(gp, kl); hasN && n > 0 {
					if fullMask, mok := fullConstIndexMask(n); mok {
						constInitElems[id] |= fullMask
					}
				}
			}
			delete(allElemsNonNil, id)
			delete(knownSliceLen, id)
		}
		return
	}
	ul := unwrapParens(lhs)
	var exactConstContainers []guardPath
	var indexedContainers []guardPath
	var indexedFields []*types.Var
	hasExactConstSlot := false
	var exactConstSlot int64
	if idx, ok := ul.(*ast.IndexExpr); ok {
		baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, idx.X)
		if base, st := decomposePath(info, baseExpr); st == pathOK {
			exact, mayAlias := expandSliceStorageAliases(paths, preEq, sliceBases, base, isInlineSlice)
			if !isInlineSlice && !isMapType(base.typ) && (isSliceType(base.typ) || isArrayOrArrayPtrType(base.typ)) {
				if cVal, hasC := nonNegIntConst(info, idx.Index); hasC && cVal >= 0 {
					hasExactConstSlot = true
					exactConstSlot = cVal
					exactConstContainers = exact
					indexedContainers = mayAlias
				}
			}
			if !hasExactConstSlot {
				indexedContainers = append(exact, mayAlias...)
			}
			for _, c := range append(exact, mayAlias...) {
				if len(c.segs) > 0 && c.segs[len(c.segs)-1].kind == segField &&
					!isNonAliasingValueStructPath(scope, c, len(c.segs)) {
					if fld := c.segs[len(c.segs)-1].field; fld != nil && !slices.Contains(indexedFields, fld) {
						indexedFields = append(indexedFields, fld)
					}
				}
			}
		}
	} else if lp, st := decomposePath(info, ul); st == pathOK && isArrayType(lp.typ) && len(sliceBases) > 0 {
		_, mayAlias := expandSliceStorageAliases(paths, preEq, sliceBases, lp, false)
		indexedContainers = append(indexedContainers, mayAlias...)
	}
	if hasExactConstSlot {
		for _, ec := range exactConstContainers {
			cid := paths.intern(ec)
			if cid == 0 {
				continue
			}
			mask := constInitElems[cid]
			if allElemsNonNil[cid] && constInitElems != nil {
				kl := 0
				if knownSliceLen != nil {
					if n, ok := knownSliceLen[cid]; ok {
						kl = n + 1
					}
				}
				if n, hasN := constContainerLen(ec, kl); hasN {
					if fullMask, mok := fullConstIndexMask(n); mok {
						mask |= fullMask
					}
				}
			}
			delete(allElemsNonNil, cid)
			if constInitElems != nil {
				if exactConstSlot < maxZeroIndexedElems {
					mask &^= uint64(1) << uint(exactConstSlot)
				}
				if mask == 0 {
					delete(constInitElems, cid)
				} else {
					constInitElems[cid] = mask
				}
			}
		}
	}
	var starExpr *ast.StarExpr
	if s, ok := ul.(*ast.StarExpr); ok {
		starExpr = s
	}
	matchesContainerKill := func(gp guardPath) bool {
		if hasExactConstSlot && containsGuardPath(exactConstContainers, gp) {
			return false
		}
		if lhsInvalidatesPath(info, lhs, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, nil, false, gp) ||
			pathInvalidatedByWriteTargets(gp, writeTargets) {
			return true
		}
		for _, sb := range starBases {
			if gp.hasStrictPrefix(sb) {
				return true
			}
		}
		for _, c := range indexedContainers {
			if gp.equal(c) {
				return true
			}
		}
		if len(indexedFields) > 0 && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			slices.Contains(indexedFields, gp.segs[len(gp.segs)-1].field) &&
			!isNonAliasingValueStructPath(scope, gp, len(gp.segs)) {
			return true
		}
		return starExpr != nil && starWriteMayInvalidateContainerAllElems(info, scope, starExpr, gp)
	}
	for id := range allElemsNonNil {
		if matchesContainerKill(paths.get(id)) {
			delete(allElemsNonNil, id)
		}
	}
	for id := range constInitElems {
		if matchesContainerKill(paths.get(id)) {
			delete(constInitElems, id)
		}
	}
	for id := range knownSliceLen {
		gp := paths.get(id)
		if lhsInvalidatesPath(info, lhs, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, nil, false, gp) ||
			pathInvalidatedByWriteTargets(gp, writeTargets) {
			delete(knownSliceLen, id)
			continue
		}
		for _, sb := range starBases {
			if gp.hasStrictPrefix(sb) {
				delete(knownSliceLen, id)
				break
			}
		}
	}
}

func postContainerAllElemsNonNilForIndexPath(
	paths *pathTable,
	eq eqPartition,
	allElemsNonNil map[pathID]bool,
	constInitElems map[pathID]uint64,
	target guardPath,
) bool {
	if paths == nil || target.root == nil || len(target.segs) == 0 || (len(allElemsNonNil) == 0 && len(constInitElems) == 0) {
		return false
	}
	last := target.segs[len(target.segs)-1]
	if last.kind != segIndexConst && last.kind != segIndexVar && last.kind != segIndexPath {
		return false
	}
	parent, ok := target.parentPath()
	if !ok || parent.isMap || isMapType(parent.typ) || (!isSliceType(parent.typ) && !isArrayOrArrayPtrType(parent.typ)) {
		return false
	}
	constIdx, hasConstIdx := segNonNegConstInt(last)
	hasConstBit := hasConstIdx && constIdx < maxZeroIndexedElems
	var constBit uint64
	if hasConstBit {
		constBit = uint64(1) << uint(constIdx)
	}
	pid := paths.intern(parent)
	for _, ep := range expandEqPathsWithPrefixesTrackingDemotion(paths, eqLookupFromPartition(eq), pid) {
		if allElemsNonNil[ep.id] || (hasConstBit && constInitElems[ep.id]&constBit != 0) {
			return true
		}
	}
	return false
}

func postContainerElemsEnv(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	preNonNil map[pathID]bool,
	allElemsNonNil map[pathID]bool,
	knownSliceLen map[pathID]int,
	constInitElems map[pathID]uint64,
	knownNilPaths map[pathID]bool,
	pkgNonNilVars map[*types.Var]string,
) containerElemsEnv {
	elemNonNil := func(elemType types.Type, valExpr ast.Expr) bool {
		if isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != "" {
			return true
		}
		if paths != nil {
			if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, valExpr)); st == pathOK {
				id := paths.intern(gp)
				if preNonNil != nil && preNonNil[id] {
					return true
				}
				if gp.depth == 0 && pkgNonNilVars[gp.root] != "" {
					return true
				}
				if !knownNilPaths[id] && postContainerAllElemsNonNilForIndexPath(paths, eq, allElemsNonNil, constInitElems, gp) {
					return true
				}
			}
		}
		return false
	}
	return containerElemsEnv{
		info:             info,
		paths:            paths,
		eq:               eq,
		isElemHardNonNil: elemNonNil,
		isElemSoftNonNil: elemNonNil,
		lookupAllElemsHard: func(id pathID) bool {
			return allElemsNonNil[id]
		},
		lookupAllElemsSoft: func(id pathID) bool {
			return allElemsNonNil[id]
		},
		lookupKnownLen: func(id pathID) int {
			if knownSliceLen == nil {
				return 0
			}
			if n, ok := knownSliceLen[id]; ok {
				return n + 1
			}
			return 0
		},
		lookupConstMasks: func(id pathID) (uint64, uint64, uint64) {
			m := constInitElems[id]
			return m, m, m
		},
	}
}

func postAppendArgsAllNonNil(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	preNonNil map[pathID]bool,
	allElemsNonNil map[pathID]bool,
	knownSliceLen map[pathID]int,
	constInitElems map[pathID]uint64,
	knownNilPaths map[pathID]bool,
	pkgNonNilVars map[*types.Var]string,
	call *ast.CallExpr,
) bool {
	if call == nil || len(call.Args) < 1 {
		return false
	}
	ct := info.TypeOf(call)
	if ct == nil {
		return false
	}
	sl, isSlice := ct.Underlying().(*types.Slice)
	if !isSlice || !isPtrOrMapType(sl.Elem()) {
		return false
	}
	env := postContainerElemsEnv(info, paths, eq, preNonNil, allElemsNonNil, knownSliceLen, constInitElems, knownNilPaths, pkgNonNilVars)
	if call.Ellipsis.IsValid() {
		if len(call.Args) != 2 {
			return false
		}
		return evalContainerElemsExpr(env, call.Args[1], ct).hasAllElemsNonNil()
	}
	for _, arg := range call.Args[1:] {
		if !env.isElemHardNonNil(sl.Elem(), arg) {
			return false
		}
	}
	return true
}

func updateAllElemsNonNilForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhs, rhsExpr ast.Expr,
	rhsNonNil bool,
	writeTargets []guardPath,
	starBases []guardPath,
	preNonNil map[pathID]bool,
	rhsContainer containerElemsInfo,
	allElemsNonNil map[pathID]bool,
	knownSliceLen map[pathID]int,
	constInitElems map[pathID]uint64,
) {
	if allElemsNonNil == nil && knownSliceLen == nil && constInitElems == nil {
		return
	}
	// Preserve constant-index non-nil slot tracking and non-nil element writes
	// (`xs[c] = v`, `xs[j] = v`) before general invalidation.
	if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
		baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, idx.X)
		if base, st := decomposePath(info, baseExpr); st == pathOK {
			exact, mayAlias := expandSliceStorageAliases(paths, preEq, sliceBases, base, isInlineSlice)
			if !isInlineSlice && !isMapType(base.typ) && (isSliceType(base.typ) || isArrayOrArrayPtrType(base.typ)) {
				if cVal, hasC := nonNegIntConst(info, idx.Index); hasC && cVal < maxZeroIndexedElems {
					savedAll := make(map[pathID]bool, len(exact)+len(mayAlias))
					savedMasks := make(map[pathID]uint64, len(exact))
					for _, c := range exact {
						cid := paths.intern(c)
						m := constInitElems[cid]
						if allElemsNonNil[cid] {
							savedAll[cid] = true
							kl := 0
							if knownSliceLen != nil {
								if n, ok := knownSliceLen[cid]; ok {
									kl = n + 1
								}
							}
							if n, hasN := constContainerLen(c, kl); hasN {
								if fullMask, ok := fullConstIndexMask(n); ok {
									m |= fullMask
								}
							}
						}
						if m != 0 {
							savedMasks[cid] = m
						}
					}
					if rhsNonNil {
						for _, mc := range mayAlias {
							mcID := paths.intern(mc)
							if allElemsNonNil[mcID] {
								savedAll[mcID] = true
							}
						}
					}
					killAllElemsNonNilForAssignLHSWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, writeTargets, starBases, allElemsNonNil, knownSliceLen, constInitElems)
					bit := uint64(1) << uint(cVal)
					for _, c := range exact {
						cid := paths.intern(c)
						if cid == 0 || c.depth > maxTrackedPathDepth {
							continue
						}
						if rhsNonNil {
							if savedAll[cid] && allElemsNonNil != nil {
								allElemsNonNil[cid] = true
							}
							if constInitElems != nil {
								nextMask := savedMasks[cid] | bit
								constInitElems[cid] = nextMask
								kl := 0
								if knownSliceLen != nil {
									if n, ok := knownSliceLen[cid]; ok {
										kl = n + 1
									}
								}
								if n, hasN := constContainerLen(c, kl); hasN {
									if fullMask, ok := fullConstIndexMask(n); ok && nextMask&fullMask == fullMask && allElemsNonNil != nil {
										allElemsNonNil[cid] = true
									}
								}
							}
						} else if constInitElems != nil {
							nextMask := savedMasks[cid] &^ bit
							if nextMask != 0 {
								constInitElems[cid] = nextMask
							} else {
								delete(constInitElems, cid)
							}
						}
					}
					if rhsNonNil && allElemsNonNil != nil {
						for _, mc := range mayAlias {
							if mcID := paths.intern(mc); mcID != 0 && savedAll[mcID] {
								allElemsNonNil[mcID] = true
							}
						}
					}
					goto applyRHSContainer
				}
			}
			if rhsNonNil && (isSliceOrMapType(base.typ) || isArrayOrArrayPtrType(base.typ)) {
				savedAll := make(map[pathID]bool, len(exact)+len(mayAlias))
				savedMasks := make(map[pathID]uint64, len(exact))
				for _, c := range append(exact, mayAlias...) {
					cid := paths.intern(c)
					if allElemsNonNil[cid] {
						savedAll[cid] = true
					}
				}
				if !isInlineSlice && !isMapType(base.typ) {
					for _, c := range exact {
						cid := paths.intern(c)
						if m := constInitElems[cid]; m != 0 {
							savedMasks[cid] = m
						}
					}
				}
				killAllElemsNonNilForAssignLHSWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, writeTargets, starBases, allElemsNonNil, knownSliceLen, constInitElems)
				if allElemsNonNil != nil {
					for cid := range savedAll {
						allElemsNonNil[cid] = true
					}
				}
				if constInitElems != nil {
					for cid, m := range savedMasks {
						constInitElems[cid] = m
					}
				}
				goto applyRHSContainer
			}
		}
	}
	killAllElemsNonNilForAssignLHSWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, writeTargets, starBases, allElemsNonNil, knownSliceLen, constInitElems)
applyRHSContainer:
	if lit := extractCompositeLit(info, rhsExpr); lit != nil {
		var bases []guardPath
		if len(starBases) > 0 {
			bases = starBases
		} else if len(writeTargets) > 0 {
			bases = writeTargets
		} else if bp, ok := structAssignTargetPath(info, lhs); ok {
			bases = []guardPath{bp}
		}
		for _, bp := range bases {
			markCompositeLitAllElemsNonNil(info, paths, bp, lit, nil, preNonNil, allElemsNonNil, knownSliceLen, constInitElems)
		}
	}
	if len(writeTargets) > 0 {
		for _, wt := range writeTargets {
			if wt.depth > maxTrackedPathDepth {
				continue
			}
			id := paths.intern(wt)
			if allElemsNonNil != nil && rhsContainer.hasAllElemsNonNil() {
				allElemsNonNil[id] = true
			}
			if knownSliceLen != nil && rhsContainer.knownLenPlusOne > 0 {
				knownSliceLen[id] = rhsContainer.knownLenPlusOne - 1
			}
			if constInitElems != nil {
				if mask := rhsContainer.initConstIndices | rhsContainer.softInitConstIndices; mask != 0 {
					constInitElems[id] = mask
				}
			}
		}
	}
}

func evalShortCircuitCond[T any](
	info *types.Info,
	in T,
	cond ast.Expr,
	localUncond, dominates bool,
	clone func(T) T,
	join func(T, T) T,
	evalLeaf func(T, ast.Expr, bool, bool) (T, T),
) (T, T) {
	if cond == nil {
		return clone(in), clone(in)
	}
	expr := unwrapParens(cond)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			t, f := evalShortCircuitCond(info, in, e.X, localUncond, dominates, clone, join, evalLeaf)
			return f, t
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND:
			aTrue, aFalse := evalShortCircuitCond(info, in, e.X, localUncond, dominates, clone, join, evalLeaf)
			if val, isConst := boolConstValue(info, e.X); isConst {
				if !val {
					return aTrue, aFalse
				}
				return evalShortCircuitCond(info, aTrue, e.Y, localUncond, dominates, clone, join, evalLeaf)
			}
			bTrue, bFalse := evalShortCircuitCond(info, aTrue, e.Y, true, false, clone, join, evalLeaf)
			return bTrue, join(aFalse, bFalse)
		case token.LOR:
			aTrue, aFalse := evalShortCircuitCond(info, in, e.X, localUncond, dominates, clone, join, evalLeaf)
			if val, isConst := boolConstValue(info, e.X); isConst {
				if val {
					return aTrue, aFalse
				}
				return evalShortCircuitCond(info, aFalse, e.Y, localUncond, dominates, clone, join, evalLeaf)
			}
			bTrue, bFalse := evalShortCircuitCond(info, aFalse, e.Y, true, false, clone, join, evalLeaf)
			return join(aTrue, bTrue), bFalse
		case token.EQL, token.NEQ:
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				oTrue, oFalse := evalShortCircuitCond(info, in, other, localUncond, dominates, clone, join, evalLeaf)
				if (e.Op == token.EQL) == val {
					return oTrue, oFalse
				}
				return oFalse, oTrue
			}
		}
	}
	return evalLeaf(in, expr, localUncond, dominates)
}

func propagateMapCondPairs(
	paths *pathTable,
	pkgNonNilVars map[*types.Var]string,
	eqAliases eqPartition,
	eqPairs, uneqPairs [][2]guardPath,
	indepNonNil, nonNilPaths, knownNilPaths, impliedNonNil map[pathID]bool,
	markBaselineImplied bool,
) {
	if len(eqPairs) == 0 && len(uneqPairs) == 0 {
		return
	}
	markIndep := func(gp guardPath) bool {
		changed := false
		for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(gp)) {
			if !indepNonNil[mid] || !nonNilPaths[mid] || !impliedNonNil[mid] {
				indepNonNil[mid] = true
				nonNilPaths[mid] = true
				delete(knownNilPaths, mid)
				impliedNonNil[mid] = true
				changed = true
			}
		}
		return changed
	}
	markBaseline := func(gp guardPath) bool {
		changed := false
		for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(gp)) {
			if !nonNilPaths[mid] || (markBaselineImplied && !impliedNonNil[mid]) {
				nonNilPaths[mid] = true
				delete(knownNilPaths, mid)
				if markBaselineImplied {
					impliedNonNil[mid] = true
				}
				changed = true
			}
		}
		return changed
	}
	markKnownNil := func(gp guardPath) bool {
		changed := false
		for _, mid := range expandEqPathsWithPrefixes(paths, eqAliases, paths.intern(gp)) {
			if !knownNilPaths[mid] && !nonNilPaths[mid] {
				knownNilPaths[mid] = true
				changed = true
			}
		}
		return changed
	}
	changed := true
	for changed {
		changed = false
		indepKnown := knownNonNilFromMap(paths, indepNonNil, pkgNonNilVars, eqAliases)
		baselineKnown := knownNonNilFromMap(paths, nonNilPaths, pkgNonNilVars, eqAliases)
		knownNil := knownNilFromMap(paths, knownNilPaths, eqAliases)
		for _, pair := range uneqPairs {
			if knownNil != nil && knownNil(pair[0]) && !indepKnown(pair[1]) && markIndep(pair[1]) {
				changed = true
			}
			if knownNil != nil && knownNil(pair[1]) && !indepKnown(pair[0]) && markIndep(pair[0]) {
				changed = true
			}
		}
		for _, pair := range eqPairs {
			aIndep, bIndep := indepKnown(pair[0]), indepKnown(pair[1])
			if aIndep && !bIndep && markIndep(pair[1]) {
				changed = true
				continue
			}
			if bIndep && !aIndep && markIndep(pair[0]) {
				changed = true
				continue
			}
			aBase, bBase := baselineKnown(pair[0]), baselineKnown(pair[1])
			if aBase && !bBase && markBaseline(pair[1]) {
				changed = true
				continue
			}
			if bBase && !aBase && markBaseline(pair[0]) {
				changed = true
				continue
			}
			if knownNil != nil {
				aNil, bNil := knownNil(pair[0]), knownNil(pair[1])
				if aNil && !bNil && markKnownNil(pair[1]) {
					changed = true
				} else if bNil && !aNil && markKnownNil(pair[0]) {
					changed = true
				}
			}
		}
	}
}

type mapFlowStateRef struct {
	scope               *funcScopeInfo
	indepNonNil         map[pathID]bool
	nonNilPaths         map[pathID]bool
	knownNilPaths       map[pathID]bool
	allElemsNonNil      map[pathID]bool
	localFreshContainer map[pathID]bool
	knownSliceLen       map[pathID]int
	constInitElems      map[pathID]uint64
	sliceBases          map[pathID][]pathID
	boolNilLinks        map[*types.Var]*boolGuardLink
	errLinks            map[pathID]*types.Var
	eqAliases           *eqPartition
}

func applyAtomicCondToMapState(
	ctx *fileGuardCtx,
	ref mapFlowStateRef,
	eqPairs *[][2]guardPath,
	uneqPairs *[][2]guardPath,
	cond ast.Expr,
	condTrue bool,
	useBaselineForKnown bool,
	onMayMatchErrorsAs func(vars []*types.Var),
) map[pathID]bool {
	info := ctx.pkg.TypesInfo
	eqL := eqLookupFromPartition(*ref.eqAliases)
	knownMap := ref.indepNonNil
	if useBaselineForKnown {
		knownMap = ref.nonNilPaths
	}
	knownNonNil := knownNonNilFromMap(ctx.paths, knownMap, ctx.pkgNonNilVars, *ref.eqAliases)
	knownNil := knownNilFromMap(ctx.paths, ref.knownNilPaths, *ref.eqAliases)
	impliedNonNil := make(map[pathID]bool)
	for _, gp := range collectCondImpliedPathsWithKnown(info, cond, condTrue, true, ctx.paths, ref.boolNilLinks, knownNonNil, knownNil, eqL) {
		for _, mid := range expandEqPathsWithPrefixes(ctx.paths, *ref.eqAliases, ctx.paths.intern(gp)) {
			impliedNonNil[mid] = true
		}
	}
	if len(ref.errLinks) > 0 {
		if errVars := collectCondImpliedErrNilVars(info, cond, condTrue, ref.boolNilLinks); len(errVars) > 0 {
			for id, ev := range ref.errLinks {
				if slices.Contains(errVars, ev) {
					for _, mid := range expandEqPathsWithPrefixes(ctx.paths, *ref.eqAliases, id) {
						impliedNonNil[mid] = true
					}
				}
			}
		}
	}
	mayMatchDirectErrorsAs := collectCondMayMatchErrorsAsTargets(info, cond, condTrue, nil)
	mayMatchAllErrorsAs := collectCondMayMatchErrorsAsTargets(info, cond, condTrue, ref.boolNilLinks)
	impliedErrorsAs := collectCondImpliedErrorsAsTargets(info, cond, condTrue, ref.boolNilLinks)

	// Update independent non-nil map FIRST (on a clone of errLinks/eqAliases/knownNilPaths so
	// baseline update sees the identical pre-condition links), then update baseline.
	indepErrLinks := maps.Clone(ref.errLinks)
	indepEq := ref.eqAliases.clone()
	indepKnownNil := maps.Clone(ref.knownNilPaths)
	applyCondNonNilPaths(info, ref.scope, ctx.paths, cond, condTrue, ref.indepNonNil, indepKnownNil, nil, nil, nil, ref.localFreshContainer, ref.sliceBases, ref.boolNilLinks, indepErrLinks, &indepEq, ctx.pkgNonNilVars)
	applyCondNonNilPaths(info, ref.scope, ctx.paths, cond, condTrue, ref.nonNilPaths, ref.knownNilPaths, ref.allElemsNonNil, ref.knownSliceLen, ref.constInitElems, ref.localFreshContainer, ref.sliceBases, ref.boolNilLinks, ref.errLinks, ref.eqAliases, ctx.pkgNonNilVars)

	if len(mayMatchAllErrorsAs) > 0 {
		onMayMatchErrorsAs(mayMatchAllErrorsAs)
		for _, ptrVar := range mayMatchAllErrorsAs {
			*eqPairs = filterCondPairsForVar(*eqPairs, ptrVar)
			*uneqPairs = filterCondPairsForVar(*uneqPairs, ptrVar)
		}
	}
	for _, ptrVar := range mayMatchDirectErrorsAs {
		killBoolNilLinksForVar(ctx.paths, ptrVar, ref.boolNilLinks)
	}
	for _, ptrVar := range impliedErrorsAs {
		impliedNonNil[ctx.paths.bareVar(ptrVar)] = true
	}
	if pairs := collectCondEqualPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		*eqPairs = appendUniqueCondPairs(*eqPairs, pairs)
	}
	if pairs := collectCondUnequalPointerPairs(info, cond, condTrue); len(pairs) > 0 {
		*uneqPairs = appendUniqueCondPairs(*uneqPairs, pairs)
	}
	propagateMapCondPairs(
		ctx.paths, ctx.pkgNonNilVars, *ref.eqAliases,
		*eqPairs, *uneqPairs,
		ref.indepNonNil, ref.nonNilPaths, ref.knownNilPaths, impliedNonNil,
		useBaselineForKnown,
	)
	return impliedNonNil
}

func applyCondTrueFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, cond ast.Expr) {
	whenTrue, _ := evalCondFacts(ctx, facts, cond)
	replaceFacts(facts, whenTrue)
}

func applyCondFalseFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, cond ast.Expr) {
	_, whenFalse := evalCondFacts(ctx, facts, cond)
	replaceFacts(facts, whenFalse)
}

func replaceFacts(dst, src map[pathID]ptrFacts) {
	clear(dst)
	maps.Copy(dst, src)
}

type condBranchState struct {
	facts       map[pathID]ptrFacts
	eqPairs     [][2]guardPath
	uneqPairs   [][2]guardPath
	unreachable bool
}

func (s condBranchState) clone() condBranchState {
	return condBranchState{
		facts:       maps.Clone(s.facts),
		eqPairs:     slices.Clone(s.eqPairs),
		uneqPairs:   slices.Clone(s.uneqPairs),
		unreachable: s.unreachable,
	}
}

func condPairEqual(a, b [2]guardPath) bool {
	return (a[0].equal(b[0]) && a[1].equal(b[1])) || (a[0].equal(b[1]) && a[1].equal(b[0]))
}

func appendUniqueCondPairs(base, extra [][2]guardPath) [][2]guardPath {
	for _, p := range extra {
		found := false
		for _, existing := range base {
			if condPairEqual(existing, p) {
				found = true
				break
			}
		}
		if !found {
			base = append(base, p)
		}
	}
	return base
}

func intersectCondPairs(a, b [][2]guardPath) [][2]guardPath {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	var out [][2]guardPath
	for _, pa := range a {
		for _, pb := range b {
			if condPairEqual(pa, pb) {
				out = appendUniqueCondPairs(out, [][2]guardPath{pa})
				break
			}
		}
	}
	return out
}

func joinCondBranchStates(paths *pathTable, a, b condBranchState) condBranchState {
	if a.unreachable && b.unreachable {
		return condBranchState{facts: make(map[pathID]ptrFacts), unreachable: true}
	}
	if a.unreachable {
		return b.clone()
	}
	if b.unreachable {
		return a.clone()
	}
	return condBranchState{
		facts:     joinFacts(paths, a.facts, b.facts),
		eqPairs:   intersectCondPairs(a.eqPairs, b.eqPairs),
		uneqPairs: intersectCondPairs(a.uneqPairs, b.uneqPairs),
	}
}

func filterCondPairsForVar(pairs [][2]guardPath, targetVar *types.Var) [][2]guardPath {
	if len(pairs) == 0 || targetVar == nil {
		return pairs
	}
	var out [][2]guardPath
	for _, p := range pairs {
		if p[0].root == targetVar || p[0].usesIndexVar(targetVar) ||
			p[1].root == targetVar || p[1].usesIndexVar(targetVar) {
			continue
		}
		out = append(out, p)
	}
	return out
}

func condLeafHasPotentialCall(info *types.Info, expr ast.Expr, branchErrorsAs map[*ast.CallExpr]bool) bool {
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if u, ok := n.(*ast.UnaryExpr); ok && u.Op == token.ARROW {
			found = true
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if branchErrorsAs[call] {
			return true
		}
		if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
			return true
		}
		if id, ok := unwrapParens(call.Fun).(*ast.Ident); ok {
			if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin {
				switch b.Name() {
				case "len", "cap", "complex", "real", "imag", "min", "max":
					return true
				}
			}
		}
		found = true
		return false
	})
	return found
}

// evalCondFacts evaluates cond in Go's left-to-right short-circuit order,
// applying leaf side effects (dereferences, sync IIFEs/closures, escaping
// address-taken arguments, container mutations) before each leaf's branch
// refinements, and returns the resulting (whenTrue, whenFalse) fact maps.
func evalCondFacts(ctx *fileGuardCtx, in map[pathID]ptrFacts, cond ast.Expr) (whenTrue, whenFalse map[pathID]ptrFacts) {
	tFacts, _, fFacts, _ := evalCondFactsReachable(ctx, in, cond)
	return tFacts, fFacts
}

// evalCondFactsReachable evaluates cond like evalCondFacts and also reports
// whether the true and false edges are feasible (not contradicting active
// hardProvenNonNil or knownNil facts per Policy [R-COND]).
func evalCondFactsReachable(
	ctx *fileGuardCtx,
	in map[pathID]ptrFacts,
	cond ast.Expr,
) (whenTrue map[pathID]ptrFacts, trueReach bool, whenFalse map[pathID]ptrFacts, falseReach bool) {
	if cond == nil {
		return maps.Clone(in), true, maps.Clone(in), true
	}
	tState, fState := evalCondBranch(ctx, condBranchState{facts: maps.Clone(in)}, cond)
	return tState.facts, !tState.unreachable, fState.facts, !fState.unreachable
}

func evalCondBranch(ctx *fileGuardCtx, in condBranchState, cond ast.Expr) (whenTrue, whenFalse condBranchState) {
	info := ctx.pkg.TypesInfo
	return evalShortCircuitCond(
		info,
		in,
		cond,
		true,
		false,
		func(s condBranchState) condBranchState { return s.clone() },
		func(a, b condBranchState) condBranchState {
			return joinCondBranchStates(ctx.paths, a, b)
		},
		func(cur condBranchState, expr ast.Expr, _, _ bool) (condBranchState, condBranchState) {
			if cur.unreachable {
				return cur.clone(), cur.clone()
			}
			// Atomic sub-expression: apply side effects FIRST, then branch refinements.
			base := cur.clone()
			recordUnconditionalDerefs(ctx, base.facts, expr)
			applyClosureCallsInExpr(ctx, base.facts, expr, callSiteNormal)
			branchErrorsAs := collectBranchControlledErrorsAsCalls(info, expr)
			invalidateAddrTakenVarsWithSkip(ctx, base.facts, expr, addrEscapeNone, branchErrorsAs)
			invalidateMapMutationCall(ctx, base.facts, expr)
			invalidateAppendAndCopyCallsInExpr(ctx, base.facts, expr)
			if (len(base.eqPairs) > 0 || len(base.uneqPairs) > 0) && condLeafHasPotentialCall(info, expr, branchErrorsAs) {
				base.eqPairs = nil
				base.uneqPairs = nil
			}

			tState := base.clone()
			fState := base.clone()
			if val, isConst := boolConstValue(info, expr); isConst {
				if val {
					fState.unreachable = true
				} else {
					tState.unreachable = true
				}
				return tState, fState
			}
			applyAtomicCondFacts(ctx, &tState, expr, true)
			applyAtomicCondFacts(ctx, &fState, expr, false)
			return tState, fState
		},
	)
}

func knownHardNonNilFromFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts) func(guardPath) bool {
	return func(gp guardPath) bool {
		if gp.root == nil {
			return false
		}
		id := ctx.paths.intern(gp)
		pf := facts[id]
		if isHardProvenNonNil(pf) {
			return true
		}
		if gp.depth == 0 && len(gp.segs) == 0 && ctx.pkgNonNilVars[gp.root] != "" && !pf.softNonNil && !pf.knownNil {
			return true
		}
		if !pf.knownNil {
			if cHard, _ := containerAllElemsStateForIndexPath(ctx, gp, facts); cHard {
				return true
			}
		}
		for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, id) {
			if ep.demoted {
				continue
			}
			mpf := facts[ep.id]
			if isHardProvenNonNil(mpf) {
				return true
			}
			mp := ctx.paths.get(ep.id)
			if mp.depth == 0 && len(mp.segs) == 0 && mp.root != nil && ctx.pkgNonNilVars[mp.root] != "" && !mpf.softNonNil && !mpf.knownNil {
				return true
			}
			if !mpf.knownNil {
				if cHard, _ := containerAllElemsStateForIndexPath(ctx, mp, facts); cHard {
					return true
				}
			}
		}
		return false
	}
}

func knownNonNilFromFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts) func(guardPath) bool {
	return func(gp guardPath) bool {
		if gp.root == nil {
			return false
		}
		id := ctx.paths.intern(gp)
		pf := facts[id]
		if gp.depth == 0 && len(gp.segs) == 0 && ctx.pkgNonNilVars[gp.root] != "" && !pf.knownNil {
			return true
		}
		if isProvenNonNil(pf) {
			return true
		}
		if !pf.knownNil {
			if cHard, cSoft := containerAllElemsStateForIndexPath(ctx, gp, facts); cHard || cSoft {
				return true
			}
		}
		for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
			mpf := facts[mid]
			if isProvenNonNil(mpf) {
				return true
			}
			mp := ctx.paths.get(mid)
			if mp.depth == 0 && len(mp.segs) == 0 && mp.root != nil && ctx.pkgNonNilVars[mp.root] != "" && !mpf.knownNil {
				return true
			}
			if !mpf.knownNil {
				if cHard, cSoft := containerAllElemsStateForIndexPath(ctx, mp, facts); cHard || cSoft {
					return true
				}
			}
		}
		return false
	}
}

func knownNilFromFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts) func(guardPath) bool {
	if len(facts) == 0 {
		return nil
	}
	return func(gp guardPath) bool {
		if gp.root == nil {
			return false
		}
		id := ctx.paths.intern(gp)
		if facts[id].knownNil {
			return true
		}
		for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, id) {
			if ep.demoted {
				continue
			}
			if facts[ep.id].knownNil {
				return true
			}
		}
		return false
	}
}

func filterUndemotedBoolLinks(boolLinks map[*types.Var]*boolGuardLink) map[*types.Var]*boolGuardLink {
	if len(boolLinks) == 0 {
		return nil
	}
	var out map[*types.Var]*boolGuardLink
	for v, link := range boolLinks {
		if link.isEmpty() || link.effectiveDemotion().isDemoted() {
			continue
		}
		if out == nil {
			out = make(map[*types.Var]*boolGuardLink, len(boolLinks))
		}
		out[v] = link
	}
	return out
}

// rebuildKnownNilFact rebuilds pf on an implied-nil edge while preserving
// companion links (fromErrVar, fromAsTypeOk, fromCommaOk) and alias/closure
// metadata; !pf.knownNil guards prevent same-edge companion unlocks.
func rebuildKnownNilFact(pf ptrFacts) ptrFacts {
	return ptrFacts{
		fromErrVar:       pf.fromErrVar,
		fromAsTypeOk:     pf.fromAsTypeOk,
		fromCommaOk:      pf.fromCommaOk,
		boolLink:         pf.boolLink,
		knownNil:         true,
		localNilEvidence: true,
		closureLits:      pf.closureLits,
		addrTargets:      pf.addrTargets,
		methodRecvPaths:  pf.methodRecvPaths,
		sliceBases:       pf.sliceBases,
		eqAliases:        pf.eqAliases,
		eqDiverged:       pf.eqDiverged,
		eqDemotion:       pf.eqDemotion,
	}
}

func revokeSoftNonNilFact(pf ptrFacts) (ptrFacts, bool) {
	if !isProvenNonNil(pf) || isHardProvenNonNil(pf) {
		return pf, false
	}
	pf.nonNilOrigin = ""
	pf.errGuarded = false
	pf.errorsAsGuarded = false
	pf.nilGuarded = false
	pf.inheritedNonNil = false
	pf.softNonNil = false
	pf.dereferenced = false
	return pf, true
}

func revokeSoftContainerElemOnNilBranch(ctx *fileGuardCtx, facts map[pathID]ptrFacts, elemGP guardPath) {
	if ctx == nil || len(facts) == 0 || len(elemGP.segs) == 0 {
		return
	}
	last := elemGP.segs[len(elemGP.segs)-1]
	if last.kind != segIndexConst && last.kind != segIndexVar && last.kind != segIndexPath {
		return
	}
	parent, ok := elemGP.parentPath()
	if !ok {
		return
	}
	isMap := isMapType(parent.typ)
	constIdx, hasConst := segNonNegConstInt(last)
	for _, ec := range expandContainerAliases(ctx.paths, eqPartitionFromFacts(facts), parent) {
		cid := ctx.paths.intern(ec)
		if cid == 0 {
			continue
		}
		cpf, ok := facts[cid]
		if !ok || (!cpf.allElemsSoftNonNil && cpf.softInitConstIndices == 0) {
			continue
		}
		if cpf.allElemsSoftNonNil && !isMap {
			if n, hasN := constContainerLen(ec, cpf.knownLenPlusOne); hasN {
				if fullMask, mok := fullConstIndexMask(n); mok {
					cpf.softInitConstIndices |= fullMask
				}
			}
		}
		cpf.allElemsSoftNonNil = false
		if !isMap {
			if hasConst {
				if constIdx < maxZeroIndexedElems {
					bit := uint64(1) << uint(constIdx)
					if cpf.initConstIndices&bit == 0 {
						cpf.softInitConstIndices &^= bit
					}
				}
			} else {
				cpf.softInitConstIndices = cpf.initConstIndices
			}
		}
		if cpf.isEmpty() {
			delete(facts, cid)
		} else {
			facts[cid] = cpf
		}
	}
}

// applyPureCondFactsReachable applies branch refinements for cond without
// re-evaluating expression side effects and reports whether the edge is feasible.
func applyPureCondFactsReachable(ctx *fileGuardCtx, facts map[pathID]ptrFacts, cond ast.Expr, condTrue bool) bool {
	st := condBranchState{facts: facts}
	applyAtomicCondFacts(ctx, &st, cond, condTrue)
	return !st.unreachable
}

func applyAtomicCondFacts(ctx *fileGuardCtx, st *condBranchState, cond ast.Expr, condTrue bool) {
	if st.unreachable {
		return
	}
	facts := st.facts
	info := ctx.pkg.TypesInfo
	boolLinks := factsBoolNilLinks(ctx.paths, facts)
	undemotedBoolLinks := filterUndemotedBoolLinks(boolLinks)
	knownNonNil := knownNonNilFromFacts(ctx, facts)
	hardNonNil := knownHardNonNilFromFacts(ctx, facts)
	knownNil := knownNilFromFacts(ctx, facts)
	eqL := eqLookupFromFacts(facts)
	impliedNonNil := collectCondImpliedPathsWithKnown(info, cond, condTrue, true, ctx.paths, boolLinks, knownNonNil, knownNil, eqL)
	impliedHardNonNil := collectCondImpliedPathsWithKnown(info, cond, condTrue, true, ctx.paths, undemotedBoolLinks, hardNonNil, knownNil, eqL)
	impliedNil := collectCondImpliedPathsWithKnown(info, cond, condTrue, false, ctx.paths, undemotedBoolLinks, nil, knownNil, eqL)
	newEqPairs := collectCondEqualPointerPairs(info, cond, condTrue)
	newUneqPairs := collectCondUnequalPointerPairs(info, cond, condTrue)

	// Policy [R-COND]: any edge directly contradicting active hardProvenNonNil
	// or knownNil is infeasible/unreachable and contributes nothing to merges.
	for _, gp := range impliedNil {
		if hardNonNil(gp) {
			st.unreachable = true
			return
		}
	}
	if knownNil != nil {
		for _, gp := range impliedHardNonNil {
			if knownNil(gp) {
				st.unreachable = true
				return
			}
		}
		for _, pair := range newEqPairs {
			if (hardNonNil(pair[0]) && knownNil(pair[1])) || (hardNonNil(pair[1]) && knownNil(pair[0])) {
				st.unreachable = true
				return
			}
		}
		for _, pair := range newUneqPairs {
			if knownNil(pair[0]) && knownNil(pair[1]) {
				st.unreachable = true
				return
			}
		}
	}

	for _, gp := range impliedNonNil {
		gpHard := containsGuardPath(impliedHardNonNil, gp)
		for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, ctx.paths.intern(gp)) {
			pf := facts[ep.id]
			if pf.knownNil && (!gpHard || ep.demoted) {
				// Universal known-nil dominance: soft/demoted non-nil never overrides knownNil.
				continue
			}
			wasHard := isHardProvenNonNil(pf)
			pf.nilGuarded = true
			if gpHard && !ep.demoted {
				pf.softNonNil = false
			} else if !wasHard {
				pf.softNonNil = true
			}
			pf.knownNil = false
			pf.localNilEvidence = false
			facts[ep.id] = pf
		}
	}
	for _, gp := range impliedNil {
		for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, ctx.paths.intern(gp)) {
			revokeSoftContainerElemOnNilBranch(ctx, facts, ctx.paths.get(ep.id))
			if ep.demoted {
				// Demoted links NEVER propagate knownNil (Policy [R-COND]),
				// while revoking optimistic softNonNil on the tested == nil edge.
				if next, changed := revokeSoftNonNilFact(facts[ep.id]); changed {
					if next.isEmpty() {
						delete(facts, ep.id)
					} else {
						facts[ep.id] = next
					}
				}
				continue
			}
			facts[ep.id] = rebuildKnownNilFact(facts[ep.id])
		}
	}
	for _, gp := range collectCondDemotedBoolNilPaths(info, cond, condTrue, ctx.paths, boolLinks) {
		if containsGuardPath(impliedNil, gp) {
			continue
		}
		for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, ctx.paths.intern(gp)) {
			revokeSoftContainerElemOnNilBranch(ctx, facts, ctx.paths.get(ep.id))
			if next, changed := revokeSoftNonNilFact(facts[ep.id]); changed {
				if next.isEmpty() {
					delete(facts, ep.id)
				} else {
					facts[ep.id] = next
				}
			}
		}
	}
	for _, ptrVar := range collectCondMayMatchErrorsAsTargets(info, cond, condTrue, boolLinks) {
		unlinkEqAlias(facts, ctx.paths.bareVar(ptrVar))
		invalidateStrictSubPathsForVar(ctx, facts, ptrVar)
		st.eqPairs = filterCondPairsForVar(st.eqPairs, ptrVar)
		st.uneqPairs = filterCondPairsForVar(st.uneqPairs, ptrVar)
	}
	for _, ptrVar := range collectCondMayMatchErrorsAsTargets(info, cond, condTrue, nil) {
		clearPendingVarLinks(facts, ptrVar)
		id := ctx.paths.bareVar(ptrVar)
		if pf, ok := facts[id]; ok {
			pf.knownNil = false
			if isHardProvenNonNil(pf) {
				pf.softNonNil = true
			}
			if pf.isEmpty() {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
	for _, ptrVar := range collectCondImpliedErrorsAsTargets(info, cond, condTrue, boolLinks) {
		id := ctx.paths.bareVar(ptrVar)
		pf := facts[id]
		if pf.knownNil {
			continue
		}
		pf.errorsAsGuarded = true
		pf.knownNil = false
		pf.localNilEvidence = false
		facts[id] = pf
	}
	impliedErrNil := collectCondImpliedErrNilVars(info, cond, condTrue, boolLinks)
	var errGuardedIDs []pathID
	var asTypeGuardedIDs []pathID
	for id, pf := range facts {
		changed := false
		if pf.fromErrVar != nil && slices.Contains(impliedErrNil, pf.fromErrVar) {
			if !pf.knownNil {
				pf.errGuarded = true
				pf.fromErrVar = nil
				pf.localNilEvidence = false
				changed = true
				errGuardedIDs = append(errGuardedIDs, id)
			} else {
				pf.fromErrVar = nil
				changed = true
			}
		}
		if pf.fromAsTypeOk != nil && condImpliesBoolVar(info, cond, pf.fromAsTypeOk, condTrue) {
			if !pf.knownNil {
				pf.errorsAsGuarded = true
				pf.fromAsTypeOk = nil
				pf.localNilEvidence = false
				changed = true
				asTypeGuardedIDs = append(asTypeGuardedIDs, id)
			} else {
				pf.fromAsTypeOk = nil
				changed = true
			}
		}
		if pf.fromCommaOk != nil && condImpliesBoolVar(info, cond, pf.fromCommaOk, condTrue) {
			if !pf.knownNil {
				pf.fromCommaOk = nil
				pf.localNilEvidence = false
				changed = true
			} else {
				pf.fromCommaOk = nil
				changed = true
			}
		}
		if changed {
			if pf.isEmpty() {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
	for _, id := range errGuardedIDs {
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
			if memberID == id {
				continue
			}
			ppf := facts[memberID]
			if ppf.knownNil {
				continue
			}
			ppf.errGuarded = true
			ppf.localNilEvidence = false
			facts[memberID] = ppf
		}
	}
	for _, id := range asTypeGuardedIDs {
		for _, memberID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
			if memberID == id {
				continue
			}
			ppf := facts[memberID]
			if ppf.knownNil {
				continue
			}
			ppf.errorsAsGuarded = true
			ppf.localNilEvidence = false
			facts[memberID] = ppf
		}
	}
	if len(newEqPairs) > 0 {
		st.eqPairs = appendUniqueCondPairs(st.eqPairs, newEqPairs)
	}
	if len(newUneqPairs) > 0 {
		st.uneqPairs = appendUniqueCondPairs(st.uneqPairs, newUneqPairs)
	}
	propagateCondPairs(ctx, st)
}

func propagateCondPairs(ctx *fileGuardCtx, st *condBranchState) {
	if st.unreachable || (len(st.eqPairs) == 0 && len(st.uneqPairs) == 0) {
		return
	}
	facts := st.facts
	knownNonNil := knownNonNilFromFacts(ctx, facts)
	hardNonNil := knownHardNonNilFromFacts(ctx, facts)
	markNonNil := func(gp guardPath, hard bool) bool {
		changed := false
		for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, ctx.paths.intern(gp)) {
			effHard := hard && !ep.demoted
			pf := facts[ep.id]
			if pf.knownNil && !effHard {
				continue
			}
			if !isProvenNonNil(pf) || (effHard && !isHardProvenNonNil(pf)) {
				wasHard := isHardProvenNonNil(pf)
				pf.nilGuarded = true
				if effHard {
					pf.softNonNil = false
				} else if !wasHard {
					pf.softNonNil = true
				}
				pf.knownNil = false
				pf.localNilEvidence = false
				facts[ep.id] = pf
				changed = true
			}
		}
		return changed
	}
	markKnownNil := func(gp guardPath) bool {
		changed := false
		for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, ctx.paths.intern(gp)) {
			if ep.demoted {
				continue
			}
			pf := facts[ep.id]
			if !pf.knownNil && !isHardProvenNonNil(pf) {
				facts[ep.id] = rebuildKnownNilFact(pf)
				changed = true
			}
		}
		return changed
	}
	changed := true
	for changed {
		changed = false
		knownNil := knownNilFromFacts(ctx, facts)
		for _, pair := range st.uneqPairs {
			if knownNil != nil && knownNil(pair[0]) && knownNil(pair[1]) {
				st.unreachable = true
				return
			}
			if knownNil != nil && knownNil(pair[0]) && !hardNonNil(pair[1]) {
				if markNonNil(pair[1], true) {
					changed = true
				}
			}
			if knownNil != nil && knownNil(pair[1]) && !hardNonNil(pair[0]) {
				if markNonNil(pair[0], true) {
					changed = true
				}
			}
		}
		for _, pair := range st.eqPairs {
			aHard := hardNonNil(pair[0])
			bHard := hardNonNil(pair[1])
			aNil := knownNil != nil && knownNil(pair[0])
			bNil := knownNil != nil && knownNil(pair[1])
			if (aHard && bNil) || (bHard && aNil) {
				st.unreachable = true
				return
			}
			if aNil && !bNil {
				if markKnownNil(pair[1]) {
					changed = true
				}
				continue
			}
			if bNil && !aNil {
				if markKnownNil(pair[0]) {
					changed = true
				}
				continue
			}
			aNonNil := knownNonNil(pair[0])
			bNonNil := knownNonNil(pair[1])
			if aNonNil && (!bNonNil || (aHard && !bHard)) {
				if markNonNil(pair[1], aHard) {
					changed = true
				}
			} else if bNonNil && (!aNonNil || (bHard && !aHard)) {
				if markNonNil(pair[0], bHard) {
					changed = true
				}
			}
		}
	}
}

func collectCondImpliedPaths(
	info *types.Info,
	expr ast.Expr,
	condTrue, wantNonNil bool,
	paths *pathTable,
	boolLinks map[*types.Var]*boolGuardLink,
) []guardPath {
	return collectCondImpliedPathsWithKnown(info, expr, condTrue, wantNonNil, paths, boolLinks, nil, nil, eqLookup{})
}

func collectCondImpliedPathsWithKnown(
	info *types.Info,
	expr ast.Expr,
	condTrue, wantNonNil bool,
	paths *pathTable,
	boolLinks map[*types.Var]*boolGuardLink,
	knownNonNil func(guardPath) bool,
	knownNil func(guardPath) bool,
	eqL eqLookup,
) []guardPath {
	expr = unwrapParens(expr)
	isKnownBy := func(gp guardPath, local []guardPath, pred func(guardPath) bool) bool {
		if containsGuardPath(local, gp) {
			return true
		}
		if pred != nil && pred(gp) {
			return true
		}
		if paths != nil && eqL.peers != nil {
			for _, mid := range expandEqPathsWithPrefixesByLookup(paths, eqL, paths.intern(gp)) {
				mp := paths.get(mid)
				if mp.root == nil {
					continue
				}
				if containsGuardPath(local, mp) || (pred != nil && pred(mp)) {
					return true
				}
			}
		}
		return false
	}
	isKnown := func(gp guardPath, local []guardPath) bool {
		return isKnownBy(gp, local, knownNonNil)
	}
	isKnownNil := func(gp guardPath, local []guardPath) bool {
		return isKnownBy(gp, local, knownNil)
	}

	switch e := expr.(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 || paths == nil {
			return nil
		}
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok {
			return nil
		}
		link := boolLinks[v]
		if link == nil || link.isEmpty() {
			return nil
		}
		if !wantNonNil && link.effectiveDemotion().isDemoted() {
			return nil
		}
		bf := link.branch(condTrue)
		ids := bf.knownNil
		if wantNonNil {
			ids = bf.nonNil
		}
		if len(ids) == 0 {
			return nil
		}
		out := make([]guardPath, 0, len(ids))
		for _, id := range ids {
			if gp := paths.get(id); gp.root != nil {
				out = append(out, gp)
			}
		}
		return out
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondImpliedPathsWithKnown(info, e.X, !condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondImpliedPathsWithKnown(info, e.X, condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			right := collectCondImpliedPathsWithKnown(info, e.Y, condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			out := appendUniquePaths(left, right)
			if wantNonNil {
				// Unequal-edge known-nil transfer (Policy §4 / F1-01):
				// e.g., `q == nil && p != q` or `!(q != nil || p == q)`.
				if unequalPairs := collectCondUnequalPointerPairs(info, e, condTrue); len(unequalPairs) > 0 {
					localNil := collectCondImpliedPathsWithKnown(info, e, condTrue, false, paths, boolLinks, nil, knownNil, eqL)
					for _, pair := range unequalPairs {
						if isKnownNil(pair[0], localNil) && !containsGuardPath(out, pair[1]) {
							out = append(out, pair[1])
						}
						if isKnownNil(pair[1], localNil) && !containsGuardPath(out, pair[0]) {
							out = append(out, pair[0])
						}
					}
				}
				if pairs := collectCondEqualPointerPairs(info, e, condTrue); len(pairs) > 0 {
					changed := true
					for changed {
						changed = false
						for _, pair := range pairs {
							aKnown := isKnown(pair[0], out)
							bKnown := isKnown(pair[1], out)
							if aKnown && !containsGuardPath(out, pair[1]) {
								out = append(out, pair[1])
								changed = true
							} else if bKnown && !containsGuardPath(out, pair[0]) {
								out = append(out, pair[0])
								changed = true
							}
						}
					}
				}
			} else if pairs := collectCondEqualPointerPairs(info, e, condTrue); len(pairs) > 0 {
				changed := true
				for changed {
					changed = false
					for _, pair := range pairs {
						aKnown := isKnownNil(pair[0], out)
						bKnown := isKnownNil(pair[1], out)
						if aKnown && !containsGuardPath(out, pair[1]) {
							out = append(out, pair[1])
							changed = true
						} else if bKnown && !containsGuardPath(out, pair[0]) {
							out = append(out, pair[0])
							changed = true
						}
					}
				}
			}
			return out
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			left := collectCondImpliedPathsWithKnown(info, e.X, condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			if len(left) == 0 {
				return nil
			}
			right := collectCondImpliedPathsWithKnown(info, e.Y, condTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			if len(right) == 0 {
				return nil
			}
			var out []guardPath
			for _, lp := range left {
				if containsGuardPath(right, lp) && !containsGuardPath(out, lp) {
					out = append(out, lp)
				}
			}
			return out
		}
		switch e.Op {
		case token.EQL, token.NEQ:
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondImpliedPathsWithKnown(info, other, wantTrue, wantNonNil, paths, boolLinks, knownNonNil, knownNil, eqL)
			}
			var out []guardPath
			wantOp := token.EQL
			if condTrue == wantNonNil {
				wantOp = token.NEQ
			}
			if gp, ok := matchPathNilComparison(info, e, wantOp); ok {
				out = append(out, gp)
			}
			if wantNonNil {
				// Policy [R-JOIN] / F2-23: `m[key] != nil` (or false edge of
				// `m[key] == nil`) proves map base `m != nil` for ANY key expr.
				if (condTrue && e.Op == token.NEQ) || (!condTrue && e.Op == token.EQL) {
					for _, mp := range matchMapElemNotNilBases(info, e) {
						if !containsGuardPath(out, mp) {
							out = append(out, mp)
						}
					}
				}
				// Policy [R-JOIN] / F2-23: non-zero `len(m)` proves `m != nil`.
				if mp, provesOnTrue, ok := matchNonZeroMapLenComparison(info, e); ok && condTrue == provesOnTrue {
					if !containsGuardPath(out, mp) {
						out = append(out, mp)
					}
				}
				// Equal-edge `p == q` (whenTrue of `==`, whenFalse of `!=`):
				// transfer non-nil from either proven side to the other.
				if (condTrue && e.Op == token.EQL) || (!condTrue && e.Op == token.NEQ) {
					if gp, ok := matchPointerEqualGuaranteedNonNil(info, e); ok && !containsGuardPath(out, gp) {
						out = append(out, gp)
					}
					if lp, rp, ok := matchPointerEqualPair(info, e); ok {
						if isKnown(lp, out) && !containsGuardPath(out, rp) {
							out = append(out, rp)
						}
						if isKnown(rp, out) && !containsGuardPath(out, lp) {
							out = append(out, lp)
						}
					}
				}
				// Unequal-edge `p != q` (whenTrue of `!=`, whenFalse of `==`):
				// if either operand is known-nil, the other is proven non-nil (F1-01).
				if (condTrue && e.Op == token.NEQ) || (!condTrue && e.Op == token.EQL) {
					if lp, rp, ok := matchPointerEqualPair(info, e); ok {
						if isKnownNil(lp, nil) && !containsGuardPath(out, rp) {
							out = append(out, rp)
						}
						if isKnownNil(rp, nil) && !containsGuardPath(out, lp) {
							out = append(out, lp)
						}
					}
				}
			} else if (condTrue && e.Op == token.EQL) || (!condTrue && e.Op == token.NEQ) {
				if lp, rp, ok := matchPointerEqualPair(info, e); ok {
					if isKnownNil(lp, out) && !containsGuardPath(out, rp) {
						out = append(out, rp)
					}
					if isKnownNil(rp, out) && !containsGuardPath(out, lp) {
						out = append(out, lp)
					}
				}
			}
			return out
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			if wantNonNil {
				if mp, provesOnTrue, ok := matchNonZeroMapLenComparison(info, e); ok && condTrue == provesOnTrue {
					return []guardPath{mp}
				}
			}
		}
	}
	return nil
}

// matchMapElemNotNilBases extracts every tracked map base path (depth <= 3)
// proven non-nil by `m[key] != nil` (or the false edge of `m[key] == nil`),
// supporting arbitrary/non-stable key expressions and nested map lookups.
func matchMapElemNotNilBases(info *types.Info, bin *ast.BinaryExpr) []guardPath {
	if bin == nil || (bin.Op != token.EQL && bin.Op != token.NEQ) {
		return nil
	}
	other := otherSideOfExplicitNil(info, bin)
	if other == nil {
		return nil
	}
	idx, ok := unwrapParens(other).(*ast.IndexExpr)
	if !ok {
		return nil
	}
	var out []guardPath
	for {
		if mp, st := resolveGuardPath(info, idx.X); st == pathOK && mp.isMap {
			if !containsGuardPath(out, mp) {
				out = append(out, mp)
			}
		}
		inner, isInner := unwrapParens(idx.X).(*ast.IndexExpr)
		if !isInner || !isMapType(info.TypeOf(inner.X)) {
			break
		}
		idx = inner
	}
	return out
}

func matchBuiltinMapLen(info *types.Info, expr ast.Expr) (guardPath, bool) {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return guardPath{}, false
	}
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok {
		return guardPath{}, false
	}
	b, ok := info.ObjectOf(id).(*types.Builtin)
	if !ok || b.Name() != "len" {
		return guardPath{}, false
	}
	mp, st := resolveGuardPath(info, call.Args[0])
	if st != pathOK || !mp.isMap {
		return guardPath{}, false
	}
	return mp, true
}

func intConstValue(info *types.Info, expr ast.Expr) (constant.Value, bool) {
	if info == nil || expr == nil {
		return nil, false
	}
	tv, ok := info.Types[unwrapParens(expr)]
	if !ok || tv.Value == nil || tv.Value.Kind() != constant.Int {
		return nil, false
	}
	return tv.Value, true
}

func flipOrderOp(op token.Token) token.Token {
	switch op {
	case token.LSS:
		return token.GTR
	case token.LEQ:
		return token.GEQ
	case token.GTR:
		return token.LSS
	case token.GEQ:
		return token.LEQ
	default:
		return op
	}
}

// matchNonZeroMapLenComparison detects integer comparisons on unshadowed
// builtin `len(m)` (in either operand order) that prove `len(m) > 0` (and hence
// `m != nil`, strictly one-sided) on either the true edge (`provesOnTrue=true`)
// or the false edge (`provesOnTrue=false`).
func matchNonZeroMapLenComparison(info *types.Info, bin *ast.BinaryExpr) (mp guardPath, provesOnTrue, ok bool) {
	if bin == nil {
		return guardPath{}, false, false
	}
	var c constant.Value
	normOp := bin.Op
	if m, isLen := matchBuiltinMapLen(info, bin.X); isLen {
		cv, isConst := intConstValue(info, bin.Y)
		if !isConst {
			return guardPath{}, false, false
		}
		mp, c = m, cv
	} else if m, isLen := matchBuiltinMapLen(info, bin.Y); isLen {
		cv, isConst := intConstValue(info, bin.X)
		if !isConst {
			return guardPath{}, false, false
		}
		mp, c = m, cv
		normOp = flipOrderOp(bin.Op)
	} else {
		return guardPath{}, false, false
	}

	sign := constant.Sign(c)
	switch normOp {
	case token.EQL:
		if sign > 0 {
			return mp, true, true
		}
		if sign == 0 {
			return mp, false, true
		}
	case token.NEQ:
		if sign == 0 {
			return mp, true, true
		}
		if sign > 0 {
			return mp, false, true
		}
	case token.GTR:
		if sign >= 0 {
			return mp, true, true
		}
	case token.GEQ:
		if sign > 0 {
			return mp, true, true
		}
	case token.LEQ:
		if sign >= 0 {
			return mp, false, true
		}
	case token.LSS:
		if sign > 0 {
			return mp, false, true
		}
	}
	return guardPath{}, false, false
}

func matchPointerEqualPair(info *types.Info, bin *ast.BinaryExpr) (lhs, rhs guardPath, ok bool) {
	if bin == nil || (bin.Op != token.EQL && bin.Op != token.NEQ) {
		return guardPath{}, guardPath{}, false
	}
	if isExplicitNilExpr(info, bin.X) || isExplicitNilExpr(info, bin.Y) {
		return guardPath{}, guardPath{}, false
	}
	lp, lSt := resolveGuardPath(info, bin.X)
	if lSt != pathOK || lp.isMap {
		return guardPath{}, guardPath{}, false
	}
	rp, rSt := resolveGuardPath(info, bin.Y)
	if rSt != pathOK || rp.isMap {
		return guardPath{}, guardPath{}, false
	}
	if lp.equal(rp) {
		return guardPath{}, guardPath{}, false
	}
	return lp, rp, true
}

func matchPointerEqualGuaranteedNonNil(info *types.Info, bin *ast.BinaryExpr) (guardPath, bool) {
	if bin == nil || (bin.Op != token.EQL && bin.Op != token.NEQ) {
		return guardPath{}, false
	}
	if isExplicitNilExpr(info, bin.X) || isExplicitNilExpr(info, bin.Y) {
		return guardPath{}, false
	}
	if lp, lSt := resolveGuardPath(info, bin.X); lSt == pathOK && !lp.isMap && guaranteedNonNilOrigin(info, bin.Y) != "" {
		return lp, true
	}
	if rp, rSt := resolveGuardPath(info, bin.Y); rSt == pathOK && !rp.isMap && guaranteedNonNilOrigin(info, bin.X) != "" {
		return rp, true
	}
	return guardPath{}, false
}

func collectCondEqualPointerPairs(info *types.Info, expr ast.Expr, condTrue bool) [][2]guardPath {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondEqualPointerPairs(info, e.X, !condTrue)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondEqualPointerPairs(info, e.X, condTrue)
			right := collectCondEqualPointerPairs(info, e.Y, condTrue)
			return append(left, right...)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondEqualPointerPairs(info, other, wantTrue)
			}
			if (condTrue && e.Op == token.EQL) || (!condTrue && e.Op == token.NEQ) {
				if lp, rp, ok := matchPointerEqualPair(info, e); ok {
					return [][2]guardPath{{lp, rp}}
				}
			}
		}
	}
	return nil
}

func collectCondUnequalPointerPairs(info *types.Info, expr ast.Expr, condTrue bool) [][2]guardPath {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondUnequalPointerPairs(info, e.X, !condTrue)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondUnequalPointerPairs(info, e.X, condTrue)
			right := collectCondUnequalPointerPairs(info, e.Y, condTrue)
			return append(left, right...)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondUnequalPointerPairs(info, other, wantTrue)
			}
			if (condTrue && e.Op == token.NEQ) || (!condTrue && e.Op == token.EQL) {
				if lp, rp, ok := matchPointerEqualPair(info, e); ok {
					return [][2]guardPath{{lp, rp}}
				}
			}
		}
	}
	return nil
}

func collectCondImpliedErrNilVars(
	info *types.Info,
	expr ast.Expr,
	condTrue bool,
	boolLinks map[*types.Var]*boolGuardLink,
) []*types.Var {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 {
			return nil
		}
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok {
			return nil
		}
		if link := boolLinks[v]; !link.isEmpty() {
			return slices.Clone(link.branch(condTrue).errNil)
		}
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondImpliedErrNilVars(info, e.X, !condTrue, boolLinks)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondImpliedErrNilVars(info, e.X, condTrue, boolLinks)
			right := collectCondImpliedErrNilVars(info, e.Y, condTrue, boolLinks)
			return appendUniqueVars(left, right)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			left := collectCondImpliedErrNilVars(info, e.X, condTrue, boolLinks)
			if len(left) == 0 {
				return nil
			}
			right := collectCondImpliedErrNilVars(info, e.Y, condTrue, boolLinks)
			return intersectVars(left, right)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondImpliedErrNilVars(info, other, wantTrue, boolLinks)
			}
			wantOp := token.NEQ
			if condTrue {
				wantOp = token.EQL
			}
			if e.Op == wantOp {
				if errVar := matchErrVarNilComparison(info, e); errVar != nil {
					return []*types.Var{errVar}
				}
			}
		}
	}
	return nil
}

func matchErrVarNilComparison(info *types.Info, bin *ast.BinaryExpr) *types.Var {
	if bin == nil {
		return nil
	}
	var other ast.Expr
	switch {
	case isNilExpr(info, bin.Y):
		other = unwrapParens(bin.X)
	case isNilExpr(info, bin.X):
		other = unwrapParens(bin.Y)
	default:
		return nil
	}
	id, ok := other.(*ast.Ident)
	if !ok || id.Name == "_" {
		return nil
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || !isErrorType(v.Type()) {
		return nil
	}
	return v
}

func collectCondImpliedErrorsAsTargets(
	info *types.Info,
	expr ast.Expr,
	condTrue bool,
	boolLinks map[*types.Var]*boolGuardLink,
) []*types.Var {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 {
			return nil
		}
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok {
			return nil
		}
		if link := boolLinks[v]; !link.isEmpty() {
			return slices.Clone(link.branch(condTrue).errorsAs)
		}
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondImpliedErrorsAsTargets(info, e.X, !condTrue, boolLinks)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondImpliedErrorsAsTargets(info, e.X, condTrue, boolLinks)
			right := collectCondImpliedErrorsAsTargets(info, e.Y, condTrue, boolLinks)
			return appendUniqueVars(left, right)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			left := collectCondImpliedErrorsAsTargets(info, e.X, condTrue, boolLinks)
			if len(left) == 0 {
				return nil
			}
			right := collectCondImpliedErrorsAsTargets(info, e.Y, condTrue, boolLinks)
			return intersectVars(left, right)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return collectCondImpliedErrorsAsTargets(info, other, wantTrue, boolLinks)
			}
		}
	case *ast.CallExpr:
		if condTrue {
			if target := matchErrorsAsTarget(info, e); target != nil {
				return []*types.Var{target}
			}
		}
	}
	return nil
}

// collectBranchControlledErrorsAsCalls returns errors.As(err, &t) calls inside
// a branch condition whose true/false result controls branch entry, so strict
// sub-path invalidation (`t.*`) is applied per branch rather than unconditionally.
func collectBranchControlledErrorsAsCalls(info *types.Info, expr ast.Expr) map[*ast.CallExpr]bool {
	var out map[*ast.CallExpr]bool
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch x := unwrapParens(e).(type) {
		case *ast.CallExpr:
			if matchErrorsAsTarget(info, x) != nil {
				if out == nil {
					out = make(map[*ast.CallExpr]bool)
				}
				out[x] = true
			}
		case *ast.UnaryExpr:
			if x.Op == token.NOT {
				walk(x.X)
			}
		case *ast.BinaryExpr:
			switch x.Op {
			case token.LAND, token.LOR:
				walk(x.X)
				walk(x.Y)
			case token.EQL, token.NEQ:
				if _, ok := boolConstValue(info, x.Y); ok {
					walk(x.X)
				} else if _, ok := boolConstValue(info, x.X); ok {
					walk(x.Y)
				}
			}
		}
	}
	walk(expr)
	return out
}

// collectCondMayMatchErrorsAsTargets returns every errors.As(err, &t) target
// (direct or via boolLinks) that may have returned true when expr evaluates to
// condTrue, respecting Go's left-to-right short-circuit evaluation for && and ||.
func collectCondMayMatchErrorsAsTargets(
	info *types.Info,
	expr ast.Expr,
	condTrue bool,
	boolLinks map[*types.Var]*boolGuardLink,
) []*types.Var {
	if expr == nil {
		return nil
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 {
			return nil
		}
		v, ok := info.ObjectOf(e).(*types.Var)
		if !ok {
			return nil
		}
		if link := boolLinks[v]; !link.isEmpty() {
			return slices.Clone(link.branch(condTrue).errorsAs)
		}
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondMayMatchErrorsAsTargets(info, e.X, !condTrue, boolLinks)
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND:
			if condTrue {
				return appendUniqueVars(
					collectCondMayMatchErrorsAsTargets(info, e.X, true, boolLinks),
					collectCondMayMatchErrorsAsTargets(info, e.Y, true, boolLinks),
				)
			}
			// On false: X could have been false OR (X true and Y false).
			out := appendUniqueVars(
				collectCondMayMatchErrorsAsTargets(info, e.X, true, boolLinks),
				collectCondMayMatchErrorsAsTargets(info, e.X, false, boolLinks),
			)
			return appendUniqueVars(out, collectCondMayMatchErrorsAsTargets(info, e.Y, false, boolLinks))
		case token.LOR:
			if condTrue {
				// On true: X could have been true OR (X false and Y true).
				out := appendUniqueVars(
					collectCondMayMatchErrorsAsTargets(info, e.X, true, boolLinks),
					collectCondMayMatchErrorsAsTargets(info, e.X, false, boolLinks),
				)
				return appendUniqueVars(out, collectCondMayMatchErrorsAsTargets(info, e.Y, true, boolLinks))
			}
			return appendUniqueVars(
				collectCondMayMatchErrorsAsTargets(info, e.X, false, boolLinks),
				collectCondMayMatchErrorsAsTargets(info, e.Y, false, boolLinks),
			)
		case token.EQL, token.NEQ:
			if val, ok := boolConstValue(info, e.Y); ok {
				want := condTrue == (e.Op == token.EQL)
				return collectCondMayMatchErrorsAsTargets(info, e.X, want == val, boolLinks)
			}
			if val, ok := boolConstValue(info, e.X); ok {
				want := condTrue == (e.Op == token.EQL)
				return collectCondMayMatchErrorsAsTargets(info, e.Y, want == val, boolLinks)
			}
		}
	case *ast.CallExpr:
		if condTrue {
			if target := matchErrorsAsTarget(info, e); target != nil {
				return []*types.Var{target}
			}
		}
	}
	return nil
}

func appendUniqueVars(base, extra []*types.Var) []*types.Var {
	for _, v := range extra {
		if !slices.Contains(base, v) {
			base = append(base, v)
		}
	}
	return base
}

func matchErrorsAsTarget(info *types.Info, call *ast.CallExpr) *types.Var {
	if call == nil || len(call.Args) != 2 {
		return nil
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "errors" || fn.Name() != "As" {
		return nil
	}
	u, ok := unwrapParens(call.Args[1]).(*ast.UnaryExpr)
	if !ok || u.Op != token.AND {
		return nil
	}
	ptrVar, ok := isPointerVar(info, unwrapParens(u.X))
	if !ok {
		return nil
	}
	return ptrVar
}

func isErrorsAsTypeCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	fn := calledFunc(info, call.Fun)
	return fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "errors" && fn.Name() == "AsType"
}

func condImpliesBoolVar(info *types.Info, expr ast.Expr, target *types.Var, condTrue bool) bool {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		return condTrue && info.ObjectOf(e) == target
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return condImpliesBoolVar(info, e.X, target, !condTrue)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			return condImpliesBoolVar(info, e.X, target, condTrue) ||
				condImpliesBoolVar(info, e.Y, target, condTrue)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			return condImpliesBoolVar(info, e.X, target, condTrue) &&
				condImpliesBoolVar(info, e.Y, target, condTrue)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				wantTrue := (condTrue == (e.Op == token.EQL)) == val
				return condImpliesBoolVar(info, other, target, wantTrue)
			}
		}
	}
	return false
}

// boolConstValue evaluates strictly predeclared boolean literal expressions
// (`true`, `false`, parens, `!`, and literal-only `&&`/`||`/`==`/`!=` of those),
// intentionally refusing named boolean constants such as `const debug = false`
// per Policy §4.
func boolConstValue(info *types.Info, expr ast.Expr) (bool, bool) {
	if info == nil || expr == nil {
		return false, false
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.Ident:
		if e.Name != "true" && e.Name != "false" {
			return false, false
		}
		c, ok := info.Uses[e].(*types.Const)
		if !ok || c.Pkg() != nil || c.Val() == nil || c.Val().Kind() != constant.Bool {
			return false, false
		}
		return constant.BoolVal(c.Val()), true
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			v, ok := boolConstValue(info, e.X)
			if !ok {
				return false, false
			}
			return !v, true
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND:
			lv, lok := boolConstValue(info, e.X)
			rv, rok := boolConstValue(info, e.Y)
			if lok && rok {
				return lv && rv, true
			}
		case token.LOR:
			lv, lok := boolConstValue(info, e.X)
			rv, rok := boolConstValue(info, e.Y)
			if lok && rok {
				return lv || rv, true
			}
		case token.EQL:
			lv, lok := boolConstValue(info, e.X)
			rv, rok := boolConstValue(info, e.Y)
			if lok && rok {
				return lv == rv, true
			}
		case token.NEQ:
			lv, lok := boolConstValue(info, e.X)
			rv, rok := boolConstValue(info, e.Y)
			if lok && rok {
				return lv != rv, true
			}
		}
	}
	return false, false
}

// condImpliesPathNilState reports whether expr evaluating to condTrue
// guarantees target path is non-nil (wantNonNil=true) or nil (wantNonNil=false).
func condImpliesPathNilState(info *types.Info, expr ast.Expr, target guardPath, condTrue, wantNonNil bool) bool {
	implied := collectCondImpliedPathsWithKnown(info, expr, condTrue, wantNonNil, nil, nil, nil, nil, eqLookup{})
	return containsGuardPath(implied, target)
}

func matchBoolConstComparison(info *types.Info, bin *ast.BinaryExpr) (other ast.Expr, val bool, ok bool) {
	if v, isConst := boolConstValue(info, bin.Y); isConst {
		return bin.X, v, true
	}
	if v, isConst := boolConstValue(info, bin.X); isConst {
		return bin.Y, v, true
	}
	return nil, false, false
}

func isBoolVar(info *types.Info, expr ast.Expr) (*types.Var, bool) {
	id, ok := unwrapParens(expr).(*ast.Ident)
	if !ok || id.Name == "_" {
		return nil, false
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || v.Type() == nil {
		return nil, false
	}
	basic, ok := v.Type().Underlying().(*types.Basic)
	return v, ok && basic.Info()&types.IsBoolean != 0
}

func propagateEqualPairsInBranchFacts(
	paths *pathTable,
	pairs [][2]guardPath,
	bf *boolBranchFacts,
	depthOK func(guardPath) bool,
	knownNonNil func(guardPath) bool,
) {
	if paths == nil || len(pairs) == 0 {
		return
	}
	hasPath := func(gp guardPath) bool {
		if slices.Contains(bf.nonNil, paths.intern(gp)) {
			return true
		}
		return knownNonNil != nil && knownNonNil(gp)
	}
	changed := true
	for changed {
		changed = false
		for _, pair := range pairs {
			aKnown := hasPath(pair[0])
			bKnown := hasPath(pair[1])
			if aKnown && (depthOK == nil || depthOK(pair[1])) {
				id := paths.intern(pair[1])
				if !slices.Contains(bf.nonNil, id) {
					bf.nonNil = append(bf.nonNil, id)
					changed = true
				}
			}
			if bKnown && (depthOK == nil || depthOK(pair[0])) {
				id := paths.intern(pair[0])
				if !slices.Contains(bf.nonNil, id) {
					bf.nonNil = append(bf.nonNil, id)
					changed = true
				}
			}
		}
	}
}

func propagateUnequalPairsInBranchFacts(
	paths *pathTable,
	equalPairs, unequalPairs [][2]guardPath,
	bf *boolBranchFacts,
	depthOK func(guardPath) bool,
	knownNil func(guardPath) bool,
) {
	if paths == nil || len(unequalPairs) == 0 {
		return
	}
	isNil := func(gp guardPath) bool {
		if slices.Contains(bf.knownNil, paths.intern(gp)) {
			return true
		}
		return knownNil != nil && knownNil(gp)
	}
	if len(equalPairs) > 0 {
		changed := true
		for changed {
			changed = false
			for _, pair := range equalPairs {
				aNil := isNil(pair[0])
				bNil := isNil(pair[1])
				if aNil && (depthOK == nil || depthOK(pair[1])) {
					id := paths.intern(pair[1])
					if !slices.Contains(bf.knownNil, id) {
						bf.knownNil = append(bf.knownNil, id)
						changed = true
					}
				}
				if bNil && (depthOK == nil || depthOK(pair[0])) {
					id := paths.intern(pair[0])
					if !slices.Contains(bf.knownNil, id) {
						bf.knownNil = append(bf.knownNil, id)
						changed = true
					}
				}
			}
		}
	}
	for _, pair := range unequalPairs {
		if isNil(pair[0]) && (depthOK == nil || depthOK(pair[1])) {
			id := paths.intern(pair[1])
			if !slices.Contains(bf.nonNil, id) {
				bf.nonNil = append(bf.nonNil, id)
			}
		}
		if isNil(pair[1]) && (depthOK == nil || depthOK(pair[0])) {
			id := paths.intern(pair[0])
			if !slices.Contains(bf.nonNil, id) {
				bf.nonNil = append(bf.nonNil, id)
			}
		}
	}
}

func extractBoolGuardLinkWithKnown(
	info *types.Info,
	expr ast.Expr,
	paths *pathTable,
	boolLinks map[*types.Var]*boolGuardLink,
	depthOK func(guardPath) bool,
	knownNonNil func(guardPath) bool,
	knownNil func(guardPath) bool,
) *boolGuardLink {
	if expr == nil || paths == nil {
		return nil
	}
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		if len(boolLinks) == 0 {
			return nil
		}
		v, isVar := info.ObjectOf(e).(*types.Var)
		if !isVar {
			return nil
		}
		link := boolLinks[v]
		if link == nil || link.isEmpty() {
			return nil
		}
		out := newBoolGuardLink(paths, link.whenTrue, link.whenFalse)
		if out != nil {
			out.demotion = link.effectiveDemotion()
		}
		return out

	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			sub := extractBoolGuardLinkWithKnown(info, e.X, paths, boolLinks, depthOK, knownNonNil, knownNil)
			return sub.swapped()
		}

	case *ast.CallExpr:
		if targetVar := matchErrorsAsTarget(info, e); targetVar != nil {
			return newBoolGuardLink(paths, boolBranchFacts{errorsAs: []*types.Var{targetVar}}, boolBranchFacts{})
		}

	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND:
			lhs := extractBoolGuardLinkWithKnown(info, e.X, paths, boolLinks, depthOK, knownNonNil, knownNil)
			rhs := extractBoolGuardLinkWithKnown(info, e.Y, paths, boolLinks, depthOK, knownNonNil, knownNil)
			var lT, lF, rT, rF boolBranchFacts
			if lhs != nil {
				lT, lF = lhs.whenTrue, lhs.whenFalse
			}
			if rhs != nil {
				rT, rF = rhs.whenTrue, rhs.whenFalse
			}
			wt := unionBoolBranchFacts(lT, rT)
			eqPairs := collectCondEqualPointerPairs(info, e, true)
			if uneqPairs := collectCondUnequalPointerPairs(info, e, true); len(uneqPairs) > 0 {
				propagateUnequalPairsInBranchFacts(paths, eqPairs, uneqPairs, &wt, depthOK, knownNil)
			}
			if len(eqPairs) > 0 {
				propagateEqualPairsInBranchFacts(paths, eqPairs, &wt, depthOK, knownNonNil)
			}
			return newBoolGuardLink(paths, wt, intersectBoolBranchFacts(lF, rF))

		case token.LOR:
			lhs := extractBoolGuardLinkWithKnown(info, e.X, paths, boolLinks, depthOK, knownNonNil, knownNil)
			rhs := extractBoolGuardLinkWithKnown(info, e.Y, paths, boolLinks, depthOK, knownNonNil, knownNil)
			var lT, lF, rT, rF boolBranchFacts
			if lhs != nil {
				lT, lF = lhs.whenTrue, lhs.whenFalse
			}
			if rhs != nil {
				rT, rF = rhs.whenTrue, rhs.whenFalse
			}
			wf := unionBoolBranchFacts(lF, rF)
			eqPairs := collectCondEqualPointerPairs(info, e, false)
			if uneqPairs := collectCondUnequalPointerPairs(info, e, false); len(uneqPairs) > 0 {
				propagateUnequalPairsInBranchFacts(paths, eqPairs, uneqPairs, &wf, depthOK, knownNil)
			}
			if len(eqPairs) > 0 {
				propagateEqualPairsInBranchFacts(paths, eqPairs, &wf, depthOK, knownNonNil)
			}
			return newBoolGuardLink(paths, intersectBoolBranchFacts(lT, rT), wf)

		case token.EQL, token.NEQ:
			if other, val, isBoolConst := matchBoolConstComparison(info, e); isBoolConst {
				sub := extractBoolGuardLinkWithKnown(info, other, paths, boolLinks, depthOK, knownNonNil, knownNil)
				if (e.Op == token.EQL) != val {
					return sub.swapped()
				}
				return sub
			}
			var wt, wf boolBranchFacts
			if gp, matched := matchPathNilComparison(info, e, token.NEQ); matched {
				if depthOK == nil || depthOK(gp) {
					id := paths.intern(gp)
					wt.nonNil = append(wt.nonNil, id)
					wf.knownNil = append(wf.knownNil, id)
				}
			} else if gp, matched := matchPathNilComparison(info, e, token.EQL); matched {
				if depthOK == nil || depthOK(gp) {
					id := paths.intern(gp)
					wt.knownNil = append(wt.knownNil, id)
					wf.nonNil = append(wf.nonNil, id)
				}
			}
			for _, mp := range matchMapElemNotNilBases(info, e) {
				if depthOK == nil || depthOK(mp) {
					id := paths.intern(mp)
					if e.Op == token.NEQ {
						wt.nonNil = append(wt.nonNil, id)
					} else {
						wf.nonNil = append(wf.nonNil, id)
					}
				}
			}
			if mp, provesOnTrue, matched := matchNonZeroMapLenComparison(info, e); matched {
				if depthOK == nil || depthOK(mp) {
					id := paths.intern(mp)
					if provesOnTrue {
						wt.nonNil = append(wt.nonNil, id)
					} else {
						wf.nonNil = append(wf.nonNil, id)
					}
				}
			}
			if gp, matched := matchPointerEqualGuaranteedNonNil(info, e); matched {
				if depthOK == nil || depthOK(gp) {
					id := paths.intern(gp)
					if e.Op == token.EQL {
						wt.nonNil = append(wt.nonNil, id)
					} else {
						wf.nonNil = append(wf.nonNil, id)
					}
				}
			}
			if lp, rp, matched := matchPointerEqualPair(info, e); matched {
				var eqSide, uneqSide *boolBranchFacts
				if e.Op == token.EQL {
					eqSide, uneqSide = &wt, &wf
				} else {
					eqSide, uneqSide = &wf, &wt
				}
				if knownNonNil != nil {
					if knownNonNil(lp) && (depthOK == nil || depthOK(rp)) {
						eqSide.nonNil = append(eqSide.nonNil, paths.intern(rp))
					}
					if knownNonNil(rp) && (depthOK == nil || depthOK(lp)) {
						eqSide.nonNil = append(eqSide.nonNil, paths.intern(lp))
					}
				}
				if knownNil != nil {
					if knownNil(lp) && (depthOK == nil || depthOK(rp)) {
						eqSide.knownNil = append(eqSide.knownNil, paths.intern(rp))
						uneqSide.nonNil = append(uneqSide.nonNil, paths.intern(rp))
					}
					if knownNil(rp) && (depthOK == nil || depthOK(lp)) {
						eqSide.knownNil = append(eqSide.knownNil, paths.intern(lp))
						uneqSide.nonNil = append(uneqSide.nonNil, paths.intern(lp))
					}
				}
			}
			if errVar := matchErrVarNilComparison(info, e); errVar != nil {
				if e.Op == token.EQL {
					wt.errNil = []*types.Var{errVar}
				} else {
					wf.errNil = []*types.Var{errVar}
				}
			}
			return newBoolGuardLink(paths, wt, wf)

		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			if mp, provesOnTrue, matched := matchNonZeroMapLenComparison(info, e); matched {
				if depthOK == nil || depthOK(mp) {
					id := paths.intern(mp)
					if provesOnTrue {
						return newBoolGuardLink(paths, boolBranchFacts{nonNil: []pathID{id}}, boolBranchFacts{})
					}
					return newBoolGuardLink(paths, boolBranchFacts{}, boolBranchFacts{nonNil: []pathID{id}})
				}
			}
		}
	}
	return nil
}

func otherSideOfExplicitNil(info *types.Info, bin *ast.BinaryExpr) ast.Expr {
	if isExplicitNilExpr(info, bin.Y) {
		return unwrapParens(bin.X)
	}
	if isExplicitNilExpr(info, bin.X) {
		return unwrapParens(bin.Y)
	}
	return nil
}

func matchPathNilComparison(info *types.Info, bin *ast.BinaryExpr, wantOp token.Token) (guardPath, bool) {
	if bin.Op != wantOp {
		return guardPath{}, false
	}
	other := otherSideOfExplicitNil(info, bin)
	if other == nil {
		return guardPath{}, false
	}
	gp, st := resolveGuardPath(info, other)
	return gp, st == pathOK
}

func isExplicitNilExpr(info *types.Info, expr ast.Expr) bool {
	expr = unwrapParens(expr)
	if isNilExpr(info, expr) {
		return true
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return false
	}
	if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
		return isExplicitNilExpr(info, call.Args[0])
	}
	return false
}

func guaranteedNonNilOrigin(info *types.Info, expr ast.Expr) string {
	expr = unwrapTransparentPtrConv(info, expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if _, isStar := unwrapParens(e.X).(*ast.StarExpr); !isStar {
				return "address-of expression (&...)"
			}
		}
	case *ast.CompositeLit:
		if isMapType(info.TypeOf(e)) {
			return "map literal"
		}
	case *ast.CallExpr:
		if isBuiltinNewCall(info, e) {
			return "new(...) allocation"
		}
		if isBuiltinMakeMapCall(info, e) {
			return "make(map...) allocation"
		}
		if isNonEmptySliceToArrayPtrConv(info, e) {
			return "slice-to-array-pointer conversion"
		}
		if ctor := nonNilConstructorName(info, e); ctor != "" {
			return "non-nil constructor " + ctor
		}
	}
	return ""
}

func isBuiltinNewCall(info *types.Info, call *ast.CallExpr) bool {
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || id.Name != "new" {
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	return ok && builtin.Name() == "new"
}

func isBuiltinMakeMapCall(info *types.Info, call *ast.CallExpr) bool {
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || id.Name != "make" {
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	return ok && builtin.Name() == "make" && isMapType(info.TypeOf(call))
}

func nonNilConstructorName(info *types.Info, call *ast.CallExpr) string {
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil {
		return ""
	}
	names := nonNilConstructors[fn.Pkg().Path()]
	if names != nil && names[fn.Name()] {
		return fn.Pkg().Path() + "." + fn.Name()
	}
	return ""
}

func calledFunc(info *types.Info, fun ast.Expr) *types.Func {
	fun = unwrapParens(fun)
	switch f := fun.(type) {
	case *ast.IndexExpr:
		fun = unwrapParens(f.X)
	case *ast.IndexListExpr:
		fun = unwrapParens(f.X)
	}
	var id *ast.Ident
	switch f := fun.(type) {
	case *ast.SelectorExpr:
		id = f.Sel
	case *ast.Ident:
		id = f
	default:
		return nil
	}
	fn, _ := info.ObjectOf(id).(*types.Func)
	return fn
}

type testifyRequireKind uint8

const (
	requireNone testifyRequireKind = iota
	requireNotNil
	requireNil
	requireNoError
	requireTrue
	requireFalse
)

// matchTestifyRequireCall matches a testify/require assertion call (either
// package-level `require.NotNil(t, x)` or receiver `req.NotNil(x)`) that
// refines nilability/error facts after the call returns (Policy §4 / F1-14).
func matchTestifyRequireCall(info *types.Info, expr ast.Expr) (testifyRequireKind, ast.Expr) {
	if info == nil || expr == nil {
		return requireNone, nil
	}
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return requireNone, nil
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil {
		return requireNone, nil
	}
	pkgPath := fn.Pkg().Path()
	if pkgPath != "github.com/stretchr/testify/require" && !strings.HasSuffix(pkgPath, "/stretchr/testify/require") {
		return requireNone, nil
	}
	var kind testifyRequireKind
	switch fn.Name() {
	case "NotNil", "NotNilf":
		kind = requireNotNil
	case "Nil", "Nilf":
		kind = requireNil
	case "NoError", "NoErrorf":
		kind = requireNoError
	case "True", "Truef":
		kind = requireTrue
	case "False", "Falsef":
		kind = requireFalse
	default:
		return requireNone, nil
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok {
		return requireNone, nil
	}
	argIdx := 1
	if sig.Recv() != nil {
		argIdx = 0
	}
	if argIdx >= len(call.Args) {
		return requireNone, nil
	}
	return kind, call.Args[argIdx]
}

func resolveErrorVarExpr(info *types.Info, expr ast.Expr) *types.Var {
	id, ok := unwrapParens(expr).(*ast.Ident)
	if !ok {
		return nil
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	if !ok || !isErrorType(v.Type()) {
		return nil
	}
	return v
}

func promoteErrVarGuardedFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, errVar *types.Var) {
	if errVar == nil {
		return
	}
	var errGuardedIDs []pathID
	for id, pf := range facts {
		if pf.fromErrVar == errVar {
			if pf.knownNil {
				pf.fromErrVar = nil
				if pf.isEmpty() {
					delete(facts, id)
				} else {
					facts[id] = pf
				}
				continue
			}
			pf.errGuarded = true
			pf.fromErrVar = nil
			pf.localNilEvidence = false
			facts[id] = pf
			errGuardedIDs = append(errGuardedIDs, id)
		}
	}
	for _, id := range errGuardedIDs {
		for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, id) {
			if ep.id == id {
				continue
			}
			ppf := facts[ep.id]
			if ppf.knownNil {
				continue
			}
			ppf.errGuarded = true
			ppf.localNilEvidence = false
			facts[ep.id] = ppf
		}
	}
}

type testifyRequireOps struct {
	markNotNil  func(gp guardPath)
	markNil     func(gp guardPath)
	unlockError func(errVar *types.Var)
	applyCond   func(arg ast.Expr, condTrue bool)
}

func dispatchTestifyRequire(info *types.Info, expr ast.Expr, ops testifyRequireOps) {
	kind, arg := matchTestifyRequireCall(info, expr)
	switch kind {
	case requireNotNil:
		if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, arg)); st == pathOK {
			ops.markNotNil(gp)
		}
	case requireNil:
		if errVar := resolveErrorVarExpr(info, arg); errVar != nil {
			ops.unlockError(errVar)
		}
		if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, arg)); st == pathOK {
			ops.markNil(gp)
		}
	case requireNoError:
		if errVar := resolveErrorVarExpr(info, arg); errVar != nil {
			ops.unlockError(errVar)
		}
	case requireTrue:
		ops.applyCond(arg, true)
	case requireFalse:
		ops.applyCond(arg, false)
	}
}

func applyTestifyRequirePostCallFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	dispatchTestifyRequire(ctx.pkg.TypesInfo, expr, testifyRequireOps{
		markNotNil: func(gp guardPath) {
			for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, ctx.paths.intern(gp)) {
				pf := facts[ep.id]
				if pf.knownNil && ep.demoted {
					continue
				}
				wasHard := isHardProvenNonNil(pf)
				pf.nilGuarded = true
				if !ep.demoted {
					pf.softNonNil = false
				} else if !wasHard {
					pf.softNonNil = true
				}
				pf.knownNil = false
				pf.localNilEvidence = false
				facts[ep.id] = pf
			}
		},
		markNil: func(gp guardPath) {
			for _, ep := range expandFactsEqPathsWithPrefixesTrackingDemotion(ctx.paths, facts, ctx.paths.intern(gp)) {
				if ep.demoted {
					continue
				}
				facts[ep.id] = rebuildKnownNilFact(facts[ep.id])
			}
		},
		unlockError: func(errVar *types.Var) {
			promoteErrVarGuardedFacts(ctx, facts, errVar)
		},
		applyCond: func(arg ast.Expr, condTrue bool) {
			if condTrue {
				applyCondTrueFacts(ctx, facts, arg)
			} else {
				applyCondFalseFacts(ctx, facts, arg)
			}
		},
	})
}

func applyTestifyRequireToMapState(
	ctx *fileGuardCtx,
	ref mapFlowStateRef,
	expr ast.Expr,
	markAliases func(implied map[pathID]bool),
	applyCond func(arg ast.Expr, condTrue bool),
) {
	markImplied := func(implied map[pathID]bool) {
		if len(implied) == 0 {
			return
		}
		for id := range implied {
			ref.indepNonNil[id] = true
			ref.nonNilPaths[id] = true
			delete(ref.knownNilPaths, id)
		}
		markAliases(implied)
	}
	dispatchTestifyRequire(ctx.pkg.TypesInfo, expr, testifyRequireOps{
		markNotNil: func(gp guardPath) {
			implied := make(map[pathID]bool)
			for _, ep := range expandEqPathsWithPrefixesTrackingDemotion(ctx.paths, eqLookupFromPartition(*ref.eqAliases), ctx.paths.intern(gp)) {
				if ep.demoted && ref.knownNilPaths[ep.id] {
					continue
				}
				implied[ep.id] = true
			}
			markImplied(implied)
		},
		markNil: func(gp guardPath) {
			for _, ep := range expandEqPathsWithPrefixesTrackingDemotion(ctx.paths, eqLookupFromPartition(*ref.eqAliases), ctx.paths.intern(gp)) {
				if ep.demoted {
					continue
				}
				delete(ref.nonNilPaths, ep.id)
				delete(ref.indepNonNil, ep.id)
				ref.knownNilPaths[ep.id] = true
			}
		},
		unlockError: func(errVar *types.Var) {
			implied := make(map[pathID]bool)
			for id, ev := range ref.errLinks {
				if ev == errVar {
					delete(ref.errLinks, id)
					if ref.knownNilPaths[id] {
						continue
					}
					for _, ep := range expandEqPathsWithPrefixesTrackingDemotion(ctx.paths, eqLookupFromPartition(*ref.eqAliases), id) {
						if ref.knownNilPaths[ep.id] {
							continue
						}
						implied[ep.id] = true
					}
				}
			}
			markImplied(implied)
		},
		applyCond: applyCond,
	})
}
