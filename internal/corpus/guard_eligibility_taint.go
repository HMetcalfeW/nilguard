package corpus

import (
	"cmp"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
)

func invalidateAssignLHS(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	lhs ast.Expr,
	rhsExpr ast.Expr,
	rhsHardNonNil bool,
	rhsNonNil bool,
	rhsExplicitNil bool,
	rhsLocalNilEvidence bool,
) {
	info := ctx.pkg.TypesInfo
	lhs = unwrapParens(lhs)
	if selfPath, ok := isDirectSelfAppend(info, lhs, rhsExpr); ok {
		invalidateDirectSelfAppendFacts(ctx, facts, lhs, rhsExpr, selfPath, false)
		return
	}

	switch l := lhs.(type) {
	case *ast.Ident:
		if l.Name == "_" {
			return
		}
		if v, ok := info.ObjectOf(l).(*types.Var); ok {
			invalidateVarAndDerivedPaths(ctx, facts, v)
		}

	case *ast.SelectorExpr:
		if lp, st := decomposePath(info, l); st == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
			if isTrackedContainerBaseType(lp.typ) {
				removeSliceBaseInFacts(facts, ctx.paths.intern(lp))
			} else if isArrayType(lp.typ) {
				invalidateArrayBackedSlicesInFacts(ctx, facts, lp)
			}
		}
		if sel, ok := info.Selections[l]; ok && sel.Kind() == types.FieldVal {
			invalidateFieldAliases(ctx, facts, l, rhsExpr, rhsNonNil, rhsExplicitNil)
		}
		if lp, st := decomposePath(info, l); st == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
		}

	case *ast.IndexExpr:
		baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, l.X)
		if lp, st := decomposePath(info, l); st == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
		} else if base, bst := decomposePath(info, baseExpr); bst == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, base)
		}
		if base, st := decomposePath(info, baseExpr); st == pathOK {
			writtenKey, hasConstKey := constantIndexKey(info, l.Index)
			constIdx := -1
			hasConstIdx := false
			if !isInlineSlice && !isMapType(base.typ) {
				if idxVal, ok := nonNegIntConst(info, l.Index); ok && int64(int(idxVal)) == idxVal {
					constIdx = int(idxVal)
					hasConstIdx = true
				}
			}
			if isInlineSlice {
				hasConstKey = false
			}
			invalidateIndexedSiblingsOpts(ctx, facts, base, writtenKey, hasConstKey, constIdx, hasConstIdx, rhsHardNonNil, rhsNonNil, rhsExplicitNil, rhsLocalNilEvidence, isInlineSlice, false)
		}
		if lp, st := decomposePath(info, l); st == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
		}

	case *ast.StarExpr:
		invalidateStarWritePaths(ctx, facts, l, rhsExpr, rhsNonNil, rhsExplicitNil)
	}
}

func isDirectSelfAppend(info *types.Info, lhs, rhs ast.Expr) (guardPath, bool) {
	if info == nil || lhs == nil || rhs == nil || isBlankIdent(unwrapParens(lhs)) {
		return guardPath{}, false
	}
	call, ok := unwrapParens(rhs).(*ast.CallExpr)
	if !ok || len(call.Args) == 0 {
		return guardPath{}, false
	}
	bName, isBuiltin := resolveBuiltinCallName(info, call)
	if !isBuiltin || bName != "append" {
		return guardPath{}, false
	}
	lhsPath, st := decomposePath(info, lhs)
	if st != pathOK || !isSliceType(lhsPath.typ) {
		return guardPath{}, false
	}
	argPath, ast := decomposePath(info, call.Args[0])
	if ast != pathOK || !lhsPath.equal(argPath) {
		return guardPath{}, false
	}
	return lhsPath, true
}

func lhsOrWriteTargetsInvalidateForAssign(
	info *types.Info,
	lhs, rhsExpr ast.Expr,
	writeTargets []guardPath,
	gp guardPath,
) bool {
	if selfPath, ok := isDirectSelfAppend(info, lhs, rhsExpr); ok {
		return gp.equal(selfPath) || containsGuardPath(writeTargets, gp)
	}
	return lhsInvalidatesPath(info, lhs, gp) || pathInvalidatedByWriteTargets(gp, writeTargets)
}

func invalidateDirectSelfAppendFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	lhs, rhsExpr ast.Expr,
	selfPath guardPath,
	preserveDirectContainer bool,
) {
	info := ctx.pkg.TypesInfo
	preEq := eqPartitionFromFacts(facts)
	preSliceBases := sliceBasesFromFacts(facts)
	recordValueStructDivergenceInFacts(ctx.paths, facts, selfPath)
	writeTargets := expandStorageWriteTargets(ctx.paths, preEq, selfPath)
	call, _ := unwrapParens(rhsExpr).(*ast.CallExpr)
	allHard, allSoft, hasExplicitNil, hasNilEvidence := classifyAppendArgsInFacts(ctx, facts, call)
	demoteHeader := func(id pathID, gp guardPath) {
		unlinkEqAlias(facts, id)
		pf, exists := facts[id]
		if !exists && !hasExplicitNil && !hasNilEvidence {
			return
		}
		if n, hasN := constContainerLen(gp, pf.knownLenPlusOne); hasN && n > 0 {
			if fullMask, mok := fullConstIndexMask(n); mok {
				if pf.allElemsHardNonNil {
					pf.initConstIndices |= fullMask
					pf.softInitConstIndices |= fullMask
				} else if pf.allElemsSoftNonNil {
					pf.softInitConstIndices |= fullMask
				}
			}
		}
		if !allHard {
			if allSoft && pf.allElemsHardNonNil {
				pf.allElemsSoftNonNil = true
			}
			pf.allElemsHardNonNil = false
			if !allSoft {
				pf.allElemsSoftNonNil = false
			}
		}
		if hasExplicitNil || hasNilEvidence {
			pf.elemsOverflowWrittenNil = true
			ctx.recordContainerNilWrite(id)
		}
		pf.knownLenPlusOne = 0
		pf.overwrittenConstIndices = 0
		pf.localFreshContainer = false
		pf.hasZeroedSpareCap = false
		pf.foldWrittenNilMaskToOverflow()
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}

	var mayHeaders []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		if gp.equal(selfPath) || containsGuardPath(writeTargets, gp) {
			continue
		}
		if isSliceType(gp.typ) && assignLHSMayInvalidateTargetWithEq(info, ctx.funcScope, ctx.paths, preEq, preSliceBases, lhs, rhsExpr, false, gp) {
			mayHeaders = append(mayHeaders, id)
		}
	}
	if preserveDirectContainer {
		for _, wt := range writeTargets {
			if wid := ctx.paths.intern(wt); wid != 0 && wt.depth <= maxTrackedPathDepth {
				demoteHeader(wid, wt)
			}
		}
	} else {
		deleteFact(facts, ctx.paths.intern(selfPath))
	}
	for _, id := range mayHeaders {
		demoteHeader(id, ctx.paths.get(id))
	}
}

func invalidateArrayBackedSlicesInFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, arrPath guardPath) {
	sliceBases := sliceBasesFromFacts(facts)
	if len(sliceBases) == 0 {
		return
	}
	_, mayAlias := expandSliceStorageAliases(ctx.paths, eqPartitionFromFacts(facts), sliceBases, arrPath, false)
	for _, s := range mayAlias {
		invalidateIndexedSiblingsOpts(ctx, facts, s, "", false, -1, false, false, false, false, false, true, false)
	}
}

func invalidateVarAndDerivedPaths(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	bare := bareVarPath(v)
	if isTrackedContainerBaseType(v.Type()) {
		removeSliceBaseInFacts(facts, ctx.paths.bareVar(v))
	} else if isArrayType(v.Type()) {
		invalidateArrayBackedSlicesInFacts(ctx, facts, bare)
	}
	var toDelete []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		if gp.root == v || gp.usesIndexVar(v) {
			toDelete = append(toDelete, id)
		}
	}
	for _, id := range toDelete {
		deleteFact(facts, id)
	}
	clearPendingVarLinks(facts, v)
}

// isVarAddrTaken reports whether v is address-taken in scope or any enclosing
// function scope.
func isVarAddrTaken(scope *funcScopeInfo, v *types.Var) bool {
	for s := scope; s != nil; s = s.parent {
		if s.addrTaken[v] {
			return true
		}
		if s.lit != nil && !isCapturedVarForLit(v, s.lit) {
			break
		}
	}
	return false
}

func hasClosureWriteInScope(scope *funcScopeInfo, v *types.Var) bool {
	for s := scope; s != nil; s = s.parent {
		for _, w := range s.writes[v] {
			if w.inClosure {
				return true
			}
		}
		if s.lit != nil && !isCapturedVarForLit(v, s.lit) {
			break
		}
	}
	return false
}

// isDirectValueStructPrefix reports whether p[0:segCount] traverses only
// non-pointer value-struct fields rooted at a non-pointer struct variable.
func isDirectValueStructPrefix(p guardPath, segCount int) bool {
	if p.root == nil || p.root.Type() == nil {
		return false
	}
	if _, isStruct := p.root.Type().Underlying().(*types.Struct); !isStruct {
		return false
	}
	for i := 0; i < segCount && i < len(p.segs); i++ {
		if p.segs[i].kind != segField {
			return false
		}
		if i < segCount-1 {
			if _, isStruct := p.segTypes[i].Underlying().(*types.Struct); !isStruct {
				return false
			}
		}
	}
	return true
}

func isNonAliasingValueStructPath(scope *funcScopeInfo, p guardPath, segCount int) bool {
	if p.root == nil || isPackageScopeVar(p.root) || isVarAddrTaken(scope, p.root) {
		return false
	}
	return isDirectValueStructPrefix(p, segCount)
}

// isDirectValueArrayOrStructElemPath reports whether gp traverses only
// non-pointer value-struct fields and non-map value-array index segments
// (including at least one value-array index segment), with zero pointer, map,
// or slice hops before the final segment.
func isDirectValueArrayOrStructElemPath(gp guardPath) bool {
	if gp.root == nil || gp.root.Type() == nil || len(gp.segs) == 0 {
		return false
	}
	curType := gp.root.Type()
	sawArray := false
	for i, seg := range gp.segs {
		switch seg.kind {
		case segField:
			if _, isStruct := curType.Underlying().(*types.Struct); !isStruct {
				return false
			}
		case segIndexConst, segIndexVar, segIndexPath:
			if seg.isMapIndex {
				return false
			}
			if _, isArr := curType.Underlying().(*types.Array); !isArr {
				return false
			}
			sawArray = true
		default:
			return false
		}
		if i < len(gp.segs)-1 {
			curType = gp.segTypes[i]
			if curType == nil {
				return false
			}
		}
	}
	return sawArray
}

// fieldWriteMayInvalidatePath is the shared Policy §4 aliasing and
// guaranteed-non-nil RHS predicate used by both forward fact invalidation and
// post-guard invalidation checks.
func fieldWriteMayInvalidatePath(
	info *types.Info,
	scope *funcScopeInfo,
	lhsSel *ast.SelectorExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if lhsSel == nil || target.root == nil {
		return false
	}
	sel, ok := info.Selections[lhsSel]
	if !ok || sel.Kind() != types.FieldVal {
		return false
	}
	fld, ok := sel.Obj().(*types.Var)
	if !ok {
		return false
	}
	lhsPath, lhsSt := decomposePath(info, lhsSel)
	lhsOK := lhsSt == pathOK

	if target.usesIndexField(fld) {
		if !lhsOK || !isNonAliasingValueStructPath(scope, lhsPath, len(lhsPath.segs)) {
			if !indexKeyFieldPathIsNonAliasing(scope, target, fld, lhsPath, lhsOK) {
				return true
			}
		} else {
			// lhs is a non-aliasing value-struct local; only invalidates if target's
			// index key shares the exact same root variable.
			if target.usesIndexVar(lhsPath.root) {
				return true
			}
		}
	}

	hasPrefixMatch := false
	hasFinalMatch := false
	firstMatchIdx := -1
	for i, seg := range target.segs {
		if seg.kind == segField && seg.field == fld {
			if firstMatchIdx < 0 {
				firstMatchIdx = i
			}
			if i == len(target.segs)-1 {
				hasFinalMatch = true
			} else {
				hasPrefixMatch = true
			}
		}
	}
	if !hasPrefixMatch && !hasFinalMatch {
		return false
	}

	// Policy §4 guaranteed-non-nil RHS exemption: writing a guaranteed non-nil
	// value to field F cannot nullify a path whose final segment is F (though it
	// still invalidates deeper sub-paths under F).
	if !hasPrefixMatch && (rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")) {
		return false
	}

	// Direct write to target or a prefix of target always invalidates (unless
	// exempted above by a guaranteed non-nil RHS on the exact target).
	if lhsOK && target.hasPrefix(lhsPath) {
		return true
	}

	// Policy §4 struct-value non-aliasing exemption: distinct non-address-taken
	// value-struct locals cannot alias each other or heap pointers.
	if lhsOK && isNonAliasingValueStructPath(scope, lhsPath, len(lhsPath.segs)) {
		return false
	}
	if firstMatchIdx >= 0 && isNonAliasingValueStructPath(scope, target, firstMatchIdx+1) {
		return false
	}
	return true
}

func indexKeyFieldPathIsNonAliasing(
	scope *funcScopeInfo,
	target guardPath,
	fld *types.Var,
	lhsPath guardPath,
	lhsOK bool,
) bool {
	for _, seg := range target.segs {
		if seg.kind != segIndexPath || seg.indexVar == nil {
			continue
		}
		if !slices.Contains(seg.indexFields, fld) {
			continue
		}
		if lhsOK && lhsPath.root == seg.indexVar {
			return false
		}
		if isPackageScopeVar(seg.indexVar) || isVarAddrTaken(scope, seg.indexVar) {
			return false
		}
		if _, isStruct := seg.indexVar.Type().Underlying().(*types.Struct); !isStruct {
			return false
		}
		for i, f := range seg.indexFields {
			if f == fld {
				break
			}
			if _, isStruct := f.Type().Underlying().(*types.Struct); !isStruct {
				return false
			}
			_ = i
		}
	}
	return true
}

func invalidateFieldAliases(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	lhsSel *ast.SelectorExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	rhsExplicitNil bool,
) {
	info := ctx.pkg.TypesInfo
	var toClearLinks []pathID
	var toInvalidate []pathID
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if !fieldWriteMayInvalidatePath(info, ctx.funcScope, lhsSel, rhsExpr, rhsNonNil, gp) {
			hasContainerState := pf.hasAllElemsNonNil() || pf.initConstIndices != 0 || pf.softInitConstIndices != 0 ||
				pf.overwrittenConstIndices != 0 || pf.knownLenPlusOne != 0 || pf.localFreshContainer || pf.hasZeroedSpareCap
			if rhsNonNil && (hasPendingLinks(pf) || len(pf.eqAliases) > 0 || hasContainerState) &&
				fieldWriteMayInvalidatePath(info, ctx.funcScope, lhsSel, nil, false, gp) {
				toClearLinks = append(toClearLinks, id)
			}
			continue
		}
		toInvalidate = append(toInvalidate, id)
	}
	for _, id := range toClearLinks {
		unlinkEqAlias(facts, id)
		if pf, ok := facts[id]; ok {
			pf.allElemsHardNonNil = false
			pf.allElemsSoftNonNil = false
			pf.initConstIndices = 0
			pf.softInitConstIndices = 0
			pf.overwrittenConstIndices = 0
			pf.knownLenPlusOne = 0
			pf.localFreshContainer = false
			pf.hasZeroedSpareCap = false
			pf.foldWrittenNilMaskToOverflow()
			clearAllPendingLinksOnFact(facts, id, pf)
		}
	}
	for _, id := range toInvalidate {
		pf := facts[id]
		if rhsExplicitNil || pf.localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			rp := ctx.paths.get(rid)
			if lhsInvalidatesPath(info, lhsSel, rp) || fieldWriteMayInvalidatePath(info, ctx.funcScope, lhsSel, nil, false, rp) {
				return true
			}
		}
		return false
	})
}

func constantIndexKey(info *types.Info, idxExpr ast.Expr) (string, bool) {
	idxExpr = unwrapParens(idxExpr)
	if tv, ok := info.Types[idxExpr]; ok && tv.Value != nil {
		return formatConstantKey(tv.Value), true
	}
	return "", false
}

// indexWriteMayInvalidatePath is the shared Policy §4 predicate for indexed
// writes `container[idx] = rhs` used by both forward fact invalidation and
// post-guard invalidation checks:
//   - disjoint constant keys never alias;
//   - guaranteed non-nil RHS preserves same-level element facts (`items[i]`)
//     while still invalidating deeper sub-paths (`items[i].Profile`).
func indexWriteMayInvalidatePath(
	info *types.Info,
	lhsIdx *ast.IndexExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if lhsIdx == nil || target.root == nil {
		return false
	}
	baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, lhsIdx.X)
	container, st := decomposePath(info, baseExpr)
	if st != pathOK || !target.hasStrictPrefix(container) {
		return false
	}
	nextSeg := target.segs[len(container.segs)]
	if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
		return false
	}
	if !isInlineSlice {
		writtenKey, hasConstKey := constantIndexKey(info, lhsIdx.Index)
		if hasConstKey && nextSeg.kind == segIndexConst && nextSeg.indexKey != writtenKey {
			return false
		}
	}
	isElementLevel := len(target.segs) == len(container.segs)+1
	if isElementLevel && (rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")) {
		return false
	}
	return true
}

func constContainerLen(gp guardPath, knownLenPlusOne int) (int, bool) {
	if gp.typ != nil {
		t := gp.typ
		if ptr, isPtr := t.Underlying().(*types.Pointer); isPtr {
			t = ptr.Elem()
		}
		if arr, isArr := t.Underlying().(*types.Array); isArr && arr.Len() >= 0 {
			return int(arr.Len()), true
		}
	}
	if knownLenPlusOne > 0 {
		return knownLenPlusOne - 1, true
	}
	return 0, false
}

func fullConstIndexMask(n int) (uint64, bool) {
	if n <= 0 || n > maxZeroIndexedElems {
		return 0, false
	}
	if n == maxZeroIndexedElems {
		return ^uint64(0), true
	}
	return (uint64(1) << uint(n)) - 1, true
}

func demoteContainerAllElemsNonNil(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
) {
	applyContainerTargetingOp(ctx, facts, container, false)
}

func isContainerTargetingRow4b(gp guardPath, clearSoft, isStrictSub bool) bool {
	return clearSoft || isStrictSub || isMapType(gp.typ)
}

// containerRetainsConstLen implements Policy [R-COPY] Row 4a / Row 4b /
// NonTargetingOps constant-length retention, shared by forward ptrFacts and
// post-guard postFlowState:
//   - Value arrays [N]*T and array pointers *[N]*T invariantly keep N.
//   - Slices retain knownConstLen on Row 4a / NonTargetingOps iff
//     isUnescapedLocalHeader.
//   - Row 4b (clearSoft=true) clears knownConstLen on slices and maps.
func containerRetainsConstLen(scope *funcScopeInfo, gp guardPath, clearSoft bool) bool {
	if isArrayOrArrayPtrType(gp.typ) {
		return true
	}
	if clearSoft {
		return false
	}
	return isSliceType(gp.typ) && isUnescapedLocalHeaderInScope(scope, gp)
}

// applyContainerTargetingTransfer applies Policy [R-COPY] Row 4a vs Row 4b +
// Trigger (c) to a single container's ptrFacts (shared across
// applyContainerTargetingOp, downgradeSliceContainersOpts,
// clearValueStructSharedSubPathsAllElemsNonNil, and downgradeSubPathNilEvidence).
func applyContainerTargetingTransfer(
	scope *funcScopeInfo,
	gp guardPath,
	pf *ptrFacts,
	clearSoft bool,
	isStrictSub bool,
	clearNilEvidence bool,
) bool {
	row4b := isContainerTargetingRow4b(gp, clearSoft, isStrictSub)
	retainLen := containerRetainsConstLen(scope, gp, row4b)
	changed := false
	if row4b {
		if pf.allElemsHardNonNil || pf.allElemsSoftNonNil {
			pf.allElemsHardNonNil = false
			pf.allElemsSoftNonNil = false
			changed = true
		}
		if pf.initConstIndices != 0 || pf.softInitConstIndices != 0 {
			pf.initConstIndices = 0
			pf.softInitConstIndices = 0
			changed = true
		}
	} else {
		if pf.allElemsHardNonNil {
			pf.allElemsHardNonNil = false
			pf.allElemsSoftNonNil = true
			changed = true
		}
		if pf.initConstIndices != 0 {
			pf.softInitConstIndices |= pf.initConstIndices
			pf.initConstIndices = 0
			changed = true
		}
	}
	if pf.overwrittenConstIndices != 0 {
		pf.overwrittenConstIndices = 0
		changed = true
	}
	if pf.hasZeroedSpareCap {
		pf.hasZeroedSpareCap = false
		changed = true
	}
	if !retainLen && pf.knownLenPlusOne != 0 {
		pf.knownLenPlusOne = 0
		changed = true
	}
	if clearNilEvidence {
		if pf.downgradeContainerLocalNil() {
			changed = true
		}
	} else if pf.elemsWrittenNilMask != 0 {
		pf.foldWrittenNilMaskToOverflow()
		changed = true
	}
	return changed
}

// applyNonTargetingContainerDemotion applies Policy [R-COPY] / [R-COND]
// NonTargetingOps container demotion to a single container's ptrFacts:
//   - Demotes allElemsHard -> allElemsSoft and initConstIndices ->
//     softInitConstIndices (even when knownConstLen becomes top) when
//     !containerUnescaped.
//   - Clears overwrittenConstIndices, hasZeroedSpareCap, and folds
//     elemsWrittenNilMask -> elemsOverflowWrittenNil whenever !retainHeader.
func applyNonTargetingContainerDemotion(
	scope *funcScopeInfo,
	gp guardPath,
	containerUnescaped bool,
	pf *ptrFacts,
) bool {
	retainHeader := isUnescapedLocalHeaderInScope(scope, gp) || containerUnescaped
	changed := false
	if !containerUnescaped {
		if pf.allElemsHardNonNil {
			pf.allElemsHardNonNil = false
			pf.allElemsSoftNonNil = true
			changed = true
		}
		if pf.initConstIndices != 0 {
			pf.softInitConstIndices |= pf.initConstIndices
			pf.initConstIndices = 0
			changed = true
		}
		if !retainHeader && (pf.overwrittenConstIndices != 0 || pf.elemsWrittenNilMask != 0) {
			pf.overwrittenConstIndices = 0
			pf.foldWrittenNilMaskToOverflow()
			changed = true
		}
	}
	if !retainHeader {
		if !isArrayOrArrayPtrType(gp.typ) && pf.knownLenPlusOne != 0 {
			pf.knownLenPlusOne = 0
			changed = true
		}
		if pf.hasZeroedSpareCap {
			pf.hasZeroedSpareCap = false
			changed = true
		}
		if pf.elemsWrittenNilMask != 0 {
			pf.foldWrittenNilMaskToOverflow()
			changed = true
		}
	}
	return changed
}

func applyContainerTargetingOp(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
	clearSoft bool,
) {
	exact, mayAlias := expandSliceStorageAliases(ctx.paths, eqPartitionFromFacts(facts), sliceBasesFromFacts(facts), container, false)
	containers := append(exact, mayAlias...)
	var fields []*types.Var
	for _, c := range containers {
		if len(c.segs) > 0 && c.segs[len(c.segs)-1].kind == segField &&
			!isNonAliasingValueStructPath(ctx.funcScope, c, len(c.segs)) {
			if fld := c.segs[len(c.segs)-1].field; fld != nil && !slices.Contains(fields, fld) {
				fields = append(fields, fld)
			}
		}
	}
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		shouldApply := false
		isStrictSub := false
		for _, c := range containers {
			if gp.hasPrefix(c) {
				shouldApply = true
				if gp.hasStrictPrefix(c) {
					isStrictSub = true
				}
				break
			}
		}
		if !shouldApply && len(fields) > 0 && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			slices.Contains(fields, gp.segs[len(gp.segs)-1].field) &&
			!isNonAliasingValueStructPath(ctx.funcScope, gp, len(gp.segs)) {
			shouldApply = true
		}
		if !shouldApply {
			continue
		}
		if !applyContainerTargetingTransfer(ctx.funcScope, gp, &pf, clearSoft, isStrictSub, true) {
			continue
		}
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
}

func clearContainerAllElemsNonNil(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
) {
	exact, mayAlias := expandSliceStorageAliases(ctx.paths, eqPartitionFromFacts(facts), sliceBasesFromFacts(facts), container, false)
	containers := append(exact, mayAlias...)
	var fields []*types.Var
	for _, c := range containers {
		if len(c.segs) > 0 && c.segs[len(c.segs)-1].kind == segField &&
			!isNonAliasingValueStructPath(ctx.funcScope, c, len(c.segs)) {
			if fld := c.segs[len(c.segs)-1].field; fld != nil && !slices.Contains(fields, fld) {
				fields = append(fields, fld)
			}
		}
	}
	for id, pf := range facts {
		if !pf.hasAllElemsNonNil() && pf.initConstIndices == 0 && pf.softInitConstIndices == 0 && pf.overwrittenConstIndices == 0 && pf.elemsWrittenNilMask == 0 {
			continue
		}
		gp := ctx.paths.get(id)
		shouldClear := false
		for _, c := range containers {
			if gp.hasPrefix(c) {
				shouldClear = true
				break
			}
		}
		if !shouldClear && len(fields) > 0 && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			slices.Contains(fields, gp.segs[len(gp.segs)-1].field) &&
			!isNonAliasingValueStructPath(ctx.funcScope, gp, len(gp.segs)) {
			shouldClear = true
		}
		if shouldClear {
			pf.allElemsHardNonNil = false
			pf.allElemsSoftNonNil = false
			pf.initConstIndices = 0
			pf.softInitConstIndices = 0
			pf.overwrittenConstIndices = 0
			pf.foldWrittenNilMaskToOverflow()
			if pf.isEmpty() {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
}

func clearContainerLocalFresh(ctx *fileGuardCtx, facts map[pathID]ptrFacts, container guardPath) {
	exact, mayAlias := expandSliceStorageAliases(ctx.paths, eqPartitionFromFacts(facts), sliceBasesFromFacts(facts), container, false)
	for _, c := range append(exact, mayAlias...) {
		id := ctx.paths.intern(c)
		if pf, ok := facts[id]; ok && pf.localFreshContainer {
			pf.localFreshContainer = false
			if pf.isEmpty() {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
}

func clearContainerConstSlotOnExact(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	parent guardPath,
	constIdx int,
	clearContainerProves bool,
) {
	exact, mayAlias := expandSliceStorageAliases(ctx.paths, eqPartitionFromFacts(facts), sliceBasesFromFacts(facts), parent, false)
	for _, ec := range exact {
		cid := ctx.paths.intern(ec)
		if cid == 0 {
			continue
		}
		pf, ok := facts[cid]
		if !ok {
			continue
		}
		if clearContainerProves {
			if n, hasN := constContainerLen(ec, pf.knownLenPlusOne); hasN {
				if fullMask, mok := fullConstIndexMask(n); mok {
					if pf.allElemsHardNonNil {
						pf.initConstIndices |= fullMask
						pf.softInitConstIndices |= fullMask
						pf.overwrittenConstIndices |= fullMask
					} else if pf.allElemsSoftNonNil {
						pf.softInitConstIndices |= fullMask
						pf.overwrittenConstIndices |= fullMask
					}
				}
			}
			pf.allElemsHardNonNil = false
			pf.allElemsSoftNonNil = false
			if constIdx >= 0 && constIdx < maxZeroIndexedElems {
				bit := uint64(1) << uint(constIdx)
				pf.initConstIndices &^= bit
				pf.softInitConstIndices &^= bit
				pf.overwrittenConstIndices &^= bit
			}
		}
		if constIdx >= 0 && constIdx < maxWrittenNilMaskElems {
			pf.elemsWrittenNilMask &^= uint16(1) << uint(constIdx)
		}
		if pf.isEmpty() {
			delete(facts, cid)
		} else {
			facts[cid] = pf
		}
	}
	if !clearContainerProves {
		return
	}
	var fields []*types.Var
	for _, c := range append(exact, mayAlias...) {
		if len(c.segs) > 0 && c.segs[len(c.segs)-1].kind == segField &&
			!isNonAliasingValueStructPath(ctx.funcScope, c, len(c.segs)) {
			if fld := c.segs[len(c.segs)-1].field; fld != nil && !slices.Contains(fields, fld) {
				fields = append(fields, fld)
			}
		}
	}
	for id, pf := range facts {
		if !pf.hasAllElemsNonNil() && pf.initConstIndices == 0 && pf.softInitConstIndices == 0 && pf.overwrittenConstIndices == 0 && pf.elemsWrittenNilMask == 0 {
			continue
		}
		gp := ctx.paths.get(id)
		if containsGuardPath(exact, gp) {
			continue
		}
		shouldClear := false
		for _, c := range mayAlias {
			if gp.hasPrefix(c) {
				shouldClear = true
				break
			}
		}
		if !shouldClear && len(fields) > 0 && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			slices.Contains(fields, gp.segs[len(gp.segs)-1].field) &&
			!isNonAliasingValueStructPath(ctx.funcScope, gp, len(gp.segs)) {
			shouldClear = true
		}
		if shouldClear {
			pf.allElemsHardNonNil = false
			pf.allElemsSoftNonNil = false
			pf.initConstIndices = 0
			pf.softInitConstIndices = 0
			pf.overwrittenConstIndices = 0
			pf.foldWrittenNilMaskToOverflow()
			if pf.isEmpty() {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
}

func clearAllElemsNonNilOnPrefixes(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	targets []guardPath,
) {
	for _, tp := range targets {
		if len(tp.segs) == 0 {
			continue
		}
		last := tp.segs[len(tp.segs)-1]
		if last.kind != segIndexConst && last.kind != segIndexVar && last.kind != segIndexPath {
			continue
		}
		parent, ok := tp.parentPath()
		if !ok {
			continue
		}
		if constIdx, hasConst := segNonNegConstInt(last); hasConst && !isMapType(parent.typ) {
			clearContainerConstSlotOnExact(ctx, facts, parent, constIdx, true)
		} else {
			clearContainerAllElemsNonNil(ctx, facts, parent)
		}
	}
}

// setFactPairDemotion updates the {U, T, NT} demotion bits for a live
// must-equal pair (a, b) symmetrically in facts.
func setFactPairDemotion(facts map[pathID]ptrFacts, a, b pathID, d linkDemotion) {
	if a == 0 || b == 0 || a == b {
		return
	}
	if pa, ok := facts[a]; ok && slices.Contains(pa.eqAliases, b) {
		pa.eqDemotion = setPeerDemotion(pa.eqDemotion, b, d)
		facts[a] = pa
	}
	if pb, ok := facts[b]; ok && slices.Contains(pb.eqAliases, a) {
		pb.eqDemotion = setPeerDemotion(pb.eqDemotion, a, d)
		facts[b] = pb
	}
}

// demoteLinksTargetingPred marks every surviving must-equal link and
// boolGuardLink touching a path satisfying pred as Targeting-demoted ({T}).
func demoteLinksTargetingPred(ctx *fileGuardCtx, facts map[pathID]ptrFacts, pred func(guardPath) bool) {
	if ctx == nil || len(facts) == 0 || pred == nil {
		return
	}
	type pairUpdate struct {
		a, b pathID
	}
	var pairs []pairUpdate
	for id, pf := range facts {
		if pf.boolLink != nil {
			matched := false
			for _, rid := range pf.boolLink.referencedPaths {
				if pred(ctx.paths.get(rid)) {
					matched = true
					break
				}
			}
			if matched {
				pf.boolLink = pf.boolLink.withDemotion(linkTargeting)
				facts[id] = pf
			}
		}
		if len(pf.eqAliases) == 0 {
			continue
		}
		idMatches := pred(ctx.paths.get(id))
		for _, peer := range pf.eqAliases {
			if id < peer && (idMatches || pred(ctx.paths.get(peer))) {
				pairs = append(pairs, pairUpdate{a: id, b: peer})
			}
		}
	}
	for _, p := range pairs {
		setFactPairDemotion(facts, p.a, p.b, linkTargeting)
	}
}

func invalidateIndexedSiblings(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
	writtenConstKey string,
	hasConstKey bool,
	rhsNonNil bool,
	rhsExplicitNil bool,
	isInlineSlice bool,
) {
	invalidateIndexedSiblingsOpts(ctx, facts, container, writtenConstKey, hasConstKey, -1, false, rhsNonNil, rhsNonNil, rhsExplicitNil, false, isInlineSlice, false)
}

func invalidateIndexedSiblingsOpts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
	writtenConstKey string,
	hasConstKey bool,
	writtenConstIdx int,
	hasConstIdx bool,
	rhsHardNonNil bool,
	rhsNonNil bool,
	rhsExplicitNil bool,
	rhsLocalNilEvidence bool,
	isInlineSlice bool,
	hardKillMayAlias bool,
) {
	invalidateIndexedSiblingsOptsMode(ctx, facts, container, writtenConstKey, hasConstKey, writtenConstIdx, hasConstIdx, rhsHardNonNil, rhsNonNil, rhsExplicitNil, rhsLocalNilEvidence, isInlineSlice, hardKillMayAlias, false, false)
}

func invalidateIndexedSiblingsOptsMode(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
	writtenConstKey string,
	hasConstKey bool,
	writtenConstIdx int,
	hasConstIdx bool,
	rhsHardNonNil bool,
	rhsNonNil bool,
	rhsExplicitNil bool,
	rhsLocalNilEvidence bool,
	isInlineSlice bool,
	hardKillMayAlias bool,
	skipContainerFacts bool,
	isMapClear bool,
) {
	exact, mayAlias := expandSliceStorageAliases(ctx.paths, eqPartitionFromFacts(facts), sliceBasesFromFacts(facts), container, isInlineSlice)

	// Update container-level allElemsHardNonNil / allElemsSoftNonNil /
	// initConstIndices / softInitConstIndices / overwrittenConstIndices /
	// elemsWrittenNilMask / elemsOverflowWrittenNil.
	if !skipContainerFacts && hardKillMayAlias {
		if !isMapOrMapParamType(container.typ) {
			clearContainerAllElemsNonNil(ctx, facts, container)
			for _, c := range append(exact, mayAlias...) {
				if cid := ctx.paths.intern(c); cid != 0 && c.depth <= maxTrackedPathDepth {
					cpf := facts[cid]
					cpf.elemsZeroNilEvidence = true
					facts[cid] = cpf
					ctx.recordContainerNilWrite(cid)
				}
			}
		} else if isMapClear {
			// Policy [R-COPY] clear(map): reset exact & undemoted map aliases to
			// Empty-init (allElemsHard = true, knownLen = 0, element nil-evidence
			// cleared, map base non-nil unchanged), leaving may-alias and demoted
			// maps unchanged.
			demotedPeers := expandDemotedContainerPeers(ctx.paths, eqPartitionFromFacts(facts), container)
			severDemotedContainerPeersInFacts(ctx.paths, facts, container, demotedPeers)
			for _, c := range exact {
				if cid := ctx.paths.intern(c); cid != 0 && c.depth <= maxTrackedPathDepth {
					cpf := facts[cid]
					cpf.allElemsHardNonNil = mapHasPtrOrMapElemType(c.typ)
					cpf.allElemsSoftNonNil = false
					cpf.knownLenPlusOne = 1
					cpf.elemsZeroNilEvidence = false
					cpf.elemsWrittenNilMask = 0
					cpf.elemsOverflowWrittenNil = false
					cpf.hasZeroedSpareCap = false
					cpf.initConstIndices = 0
					cpf.softInitConstIndices = 0
					cpf.overwrittenConstIndices = 0
					if cpf.isEmpty() {
						delete(facts, cid)
					} else {
						facts[cid] = cpf
					}
				}
			}
		} else {
			// delete(m, k) removes an entry without inserting nil values, so
			// existing map range elements retain allElems* while knownLen is cleared.
			for _, c := range append(exact, mayAlias...) {
				if cid := ctx.paths.intern(c); cid != 0 && c.depth <= maxTrackedPathDepth {
					if cpf, ok := facts[cid]; ok && cpf.knownLenPlusOne != 0 {
						cpf.knownLenPlusOne = 0
						cpf.foldWrittenNilMaskToOverflow()
						if cpf.isEmpty() {
							delete(facts, cid)
						} else {
							facts[cid] = cpf
						}
					}
				}
			}
		}
	} else if !skipContainerFacts {
		// Exact containers: preserve/demote allElems* and track constant-index masks
		// per Policy [R-COPY] (direct non-constant writes ALWAYS reset ov = 0
		// regardless of rhs).
		for _, c := range exact {
			cid := ctx.paths.intern(c)
			if cid == 0 || c.depth > maxTrackedPathDepth {
				continue
			}
			cpf := facts[cid]
			isMap := isMapType(c.typ)
			n, hasN := constContainerLen(c, cpf.knownLenPlusOne)
			if !isMap && hasN {
				if fullMask, ok := fullConstIndexMask(n); ok {
					if cpf.allElemsHardNonNil {
						cpf.initConstIndices |= fullMask
						cpf.softInitConstIndices |= fullMask
						cpf.overwrittenConstIndices |= fullMask
					} else if cpf.allElemsSoftNonNil {
						cpf.softInitConstIndices |= fullMask
						cpf.overwrittenConstIndices |= fullMask
					}
				}
			}
			isConstIdx := !isMap && hasConstIdx && writtenConstIdx >= 0
			validConstSlot := isConstIdx && writtenConstIdx < maxZeroIndexedElems
			inRangeConst := isConstIdx && hasN && writtenConstIdx < n
			switch {
			case rhsHardNonNil:
				if validConstSlot {
					bit := uint64(1) << uint(writtenConstIdx)
					cpf.initConstIndices |= bit
					cpf.softInitConstIndices |= bit
				}
				if inRangeConst {
					if validConstSlot {
						cpf.overwrittenConstIndices |= uint64(1) << uint(writtenConstIdx)
					}
					if writtenConstIdx < maxWrittenNilMaskElems {
						cpf.elemsWrittenNilMask &^= uint16(1) << uint(writtenConstIdx)
					}
					if mask, ok := fullConstIndexMask(n); ok {
						if cpf.initConstIndices&mask == mask {
							cpf.allElemsHardNonNil = true
							cpf.allElemsSoftNonNil = false
							cpf.elemsZeroNilEvidence = false
							cpf.elemsWrittenNilMask = 0
							cpf.elemsOverflowWrittenNil = false
						} else if cpf.softInitConstIndices&mask == mask {
							cpf.allElemsSoftNonNil = true
							cpf.elemsZeroNilEvidence = false
							cpf.elemsWrittenNilMask = 0
							cpf.elemsOverflowWrittenNil = false
						} else if cpf.overwrittenConstIndices&mask == mask {
							cpf.elemsZeroNilEvidence = false
							if n <= maxWrittenNilMaskElems {
								cpf.elemsOverflowWrittenNil = false
							}
						}
					}
				} else if !isMap {
					cpf.overwrittenConstIndices = 0
				}
			case rhsNonNil:
				if cpf.allElemsHardNonNil {
					cpf.allElemsHardNonNil = false
					cpf.allElemsSoftNonNil = true
				}
				if validConstSlot {
					bit := uint64(1) << uint(writtenConstIdx)
					cpf.initConstIndices &^= bit
					cpf.softInitConstIndices |= bit
				} else if !isMap && !isConstIdx {
					cpf.softInitConstIndices |= cpf.initConstIndices
					cpf.initConstIndices = 0
				}
				if inRangeConst {
					if validConstSlot {
						cpf.overwrittenConstIndices |= uint64(1) << uint(writtenConstIdx)
					}
					if writtenConstIdx < maxWrittenNilMaskElems {
						cpf.elemsWrittenNilMask &^= uint16(1) << uint(writtenConstIdx)
					}
					if mask, ok := fullConstIndexMask(n); ok {
						if cpf.softInitConstIndices&mask == mask {
							cpf.allElemsSoftNonNil = true
							cpf.elemsZeroNilEvidence = false
							cpf.elemsWrittenNilMask = 0
							cpf.elemsOverflowWrittenNil = false
						} else if cpf.overwrittenConstIndices&mask == mask {
							cpf.elemsZeroNilEvidence = false
							if n <= maxWrittenNilMaskElems {
								cpf.elemsOverflowWrittenNil = false
							}
						}
					}
				} else if !isMap {
					cpf.overwrittenConstIndices = 0
				}
			case !rhsExplicitNil && !rhsLocalNilEvidence:
				cpf.allElemsHardNonNil = false
				cpf.allElemsSoftNonNil = false
				if validConstSlot {
					bit := uint64(1) << uint(writtenConstIdx)
					cpf.initConstIndices &^= bit
					cpf.softInitConstIndices &^= bit
				} else if !isMap && !isConstIdx {
					cpf.initConstIndices = 0
					cpf.softInitConstIndices = 0
				}
				if inRangeConst {
					if validConstSlot {
						cpf.overwrittenConstIndices |= uint64(1) << uint(writtenConstIdx)
					}
					if writtenConstIdx < maxWrittenNilMaskElems {
						cpf.elemsWrittenNilMask &^= uint16(1) << uint(writtenConstIdx)
					}
					if mask, ok := fullConstIndexMask(n); ok && cpf.overwrittenConstIndices&mask == mask {
						// Trigger (d): complete constant-length non-nil-evidence overwrite.
						cpf.elemsZeroNilEvidence = false
						if n <= maxWrittenNilMaskElems {
							cpf.elemsOverflowWrittenNil = false
						}
					}
				} else if !isMap {
					cpf.overwrittenConstIndices = 0
				}
			default:
				// Explicit literal nil or non-literal RHS carrying localNilEvidence.
				cpf.allElemsHardNonNil = false
				cpf.allElemsSoftNonNil = false
				if !isMap {
					ctx.recordContainerNilWrite(cid)
					if validConstSlot {
						bit := uint64(1) << uint(writtenConstIdx)
						cpf.initConstIndices &^= bit
						cpf.softInitConstIndices &^= bit
					} else if !isConstIdx {
						cpf.initConstIndices = 0
						cpf.softInitConstIndices = 0
					}
					if inRangeConst {
						if validConstSlot {
							cpf.overwrittenConstIndices &^= uint64(1) << uint(writtenConstIdx)
						}
						if n <= maxWrittenNilMaskElems && writtenConstIdx < maxWrittenNilMaskElems {
							cpf.elemsWrittenNilMask |= uint16(1) << uint(writtenConstIdx)
						} else {
							cpf.elemsOverflowWrittenNil = true
						}
					} else {
						cpf.overwrittenConstIndices = 0
						cpf.foldWrittenNilMaskToOverflow()
						cpf.elemsOverflowWrittenNil = true
					}
				}
			}
			if cpf.isEmpty() {
				delete(facts, cid)
			} else {
				facts[cid] = cpf
			}
		}
		// May-alias containers (sub-slices, array-slices, converted slices, (*[N]T)(s),
		// demoted container links) follow [R-INVALIDATE] by RHS:
		//   - hard non-nil RHS preserves allElems*;
		//   - soft non-nil RHS demotes allElemsHard -> allElemsSoft;
		//   - unproven / explicit-nil RHS clears allElems* (and propagates
		//     elemsOverflowWrittenNil on explicit nil or localNilEvidence writes).
		for _, c := range mayAlias {
			cid := ctx.paths.intern(c)
			if cid == 0 || c.depth > maxTrackedPathDepth {
				continue
			}
			pf, ok := facts[cid]
			if !ok && ((!rhsExplicitNil && !rhsLocalNilEvidence) || isMapType(c.typ)) {
				continue
			}
			pf.initConstIndices = 0
			pf.softInitConstIndices = 0
			pf.overwrittenConstIndices = 0
			pf.foldWrittenNilMaskToOverflow()
			// A write through a derived/may-alias reslice (e.g. xs[:2][0] = r or
			// ys := xs[:2]; ys[0] = r) may populate spare capacity beyond len(c),
			// so clear hasZeroedSpareCap, while leaving container-init
			// elemsZeroNilEvidence untouched (single-element write does not
			// populate all remaining indices).
			if !rhsExplicitNil && !isMapType(c.typ) {
				pf.hasZeroedSpareCap = false
			}
			switch {
			case rhsHardNonNil:
			case rhsNonNil:
				if pf.allElemsHardNonNil {
					pf.allElemsHardNonNil = false
					pf.allElemsSoftNonNil = true
				}
			case rhsExplicitNil || rhsLocalNilEvidence:
				pf.allElemsHardNonNil = false
				pf.allElemsSoftNonNil = false
				if !isMapType(c.typ) {
					pf.elemsOverflowWrittenNil = true
					ctx.recordContainerNilWrite(cid)
				}
			default:
				pf.allElemsHardNonNil = false
				pf.allElemsSoftNonNil = false
			}
			if pf.isEmpty() {
				delete(facts, cid)
			} else {
				facts[cid] = pf
			}
		}
		// Field-aliased containers sharing a heap-reachable field name with container.
		var aliasedFields []*types.Var
		for _, c := range append(exact, mayAlias...) {
			if len(c.segs) > 0 && c.segs[len(c.segs)-1].kind == segField &&
				!isNonAliasingValueStructPath(ctx.funcScope, c, len(c.segs)) {
				if fld := c.segs[len(c.segs)-1].field; fld != nil && !slices.Contains(aliasedFields, fld) {
					aliasedFields = append(aliasedFields, fld)
				}
			}
		}
		if len(aliasedFields) > 0 {
			for id, pf := range facts {
				if !pf.hasAllElemsNonNil() && pf.initConstIndices == 0 && pf.softInitConstIndices == 0 && pf.overwrittenConstIndices == 0 && pf.elemsWrittenNilMask == 0 {
					continue
				}
				gp := ctx.paths.get(id)
				if containsGuardPath(exact, gp) {
					continue
				}
				if len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
					slices.Contains(aliasedFields, gp.segs[len(gp.segs)-1].field) &&
					!isNonAliasingValueStructPath(ctx.funcScope, gp, len(gp.segs)) {
					pf.allElemsHardNonNil = false
					pf.allElemsSoftNonNil = false
					pf.initConstIndices = 0
					pf.softInitConstIndices = 0
					pf.overwrittenConstIndices = 0
					pf.foldWrittenNilMaskToOverflow()
					if pf.isEmpty() {
						delete(facts, id)
					} else {
						facts[id] = pf
					}
				}
			}
		}
	}

	matchList := func(gp guardPath, list []guardPath, useConstKey bool) (int, bool) {
		for _, c := range list {
			if !gp.hasStrictPrefix(c) {
				continue
			}
			nextSeg := gp.segs[len(c.segs)]
			if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
				continue
			}
			if useConstKey && hasConstKey && nextSeg.kind == segIndexConst && nextSeg.indexKey != writtenConstKey {
				continue
			}
			return len(c.segs), true
		}
		return 0, false
	}

	useConstKeyExact := !isInlineSlice
	useConstKeyMayAlias := !isInlineSlice && isMapType(container.typ)
	var toPreserveElem []pathID
	var toInvalidate []pathID
	handled := make(map[pathID]bool)
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		cSegLen, matched := matchList(gp, exact, useConstKeyExact)
		if !matched {
			cSegLen, matched = matchList(gp, mayAlias, useConstKeyMayAlias)
		}
		if !matched {
			continue
		}
		handled[id] = true
		isElementLevel := len(gp.segs) == cSegLen+1
		if !hardKillMayAlias && isElementLevel && rhsNonNil {
			toPreserveElem = append(toPreserveElem, id)
			continue
		}
		toInvalidate = append(toInvalidate, id)
		_ = pf
	}
	for _, id := range toPreserveElem {
		unlinkEqAlias(facts, id)
		pf, ok := facts[id]
		if !ok {
			continue
		}
		pf.knownNil = false
		pf.zeroElemOverwritten = false
		if !rhsHardNonNil && isHardProvenNonNil(pf) {
			pf.softNonNil = true
		}
		if hasPendingLinks(pf) {
			clearAllPendingLinksOnFact(facts, id, pf)
		} else if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
	for _, id := range toInvalidate {
		pf := facts[id]
		if rhsExplicitNil || pf.localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}

	// Speculative external alias demotion-only (Policy [R-COND]):
	// When container is external/escaped (not phase0FreshLocal), writing
	// container[idx] = rhs or delete/clear demotes hard -> soft (and
	// allElemsHard -> allElemsSoft) on other external/escaped containers of
	// compatible slice-element or map type WITHOUT adding nil-evidence,
	// killing soft non-nil, or invalidating prior checks.
	containerID := ctx.paths.intern(container)
	if container.typ != nil && !isContainerUnescapedLocalStorageInFacts(ctx, facts, containerID, container) {
		isMapContainer := isMapType(container.typ)
		speculativeElemMatch := func(gp guardPath) (matched, isElemLevel bool) {
			prefixes := gp.prefixPaths()
			for segLen := 0; segLen < len(gp.segs); segLen++ {
				seg := gp.segs[segLen]
				if seg.kind != segIndexConst && seg.kind != segIndexVar && seg.kind != segIndexPath {
					continue
				}
				cand := prefixes[segLen]
				if containsGuardPath(exact, cand) || containsGuardPath(mayAlias, cand) {
					continue
				}
				if !containersMaySpeculativelyAlias(container.typ, cand.typ) {
					continue
				}
				if isMapContainer && hasConstKey && seg.kind == segIndexConst && seg.indexKey != writtenConstKey {
					continue
				}
				if isContainerUnescapedLocalStorageInFacts(ctx, facts, ctx.paths.intern(cand), cand) {
					continue
				}
				return true, len(gp.segs) == segLen+1
			}
			return false, false
		}
		for id, pf := range facts {
			if handled[id] {
				continue
			}
			gp := ctx.paths.get(id)
			changed := false
			if (pf.allElemsHardNonNil || pf.initConstIndices != 0) &&
				(hardKillMayAlias || !rhsHardNonNil) &&
				!containsGuardPath(exact, gp) && !containsGuardPath(mayAlias, gp) &&
				containersMaySpeculativelyAlias(container.typ, gp.typ) &&
				!isContainerUnescapedLocalStorageInFacts(ctx, facts, id, gp) {
				if pf.allElemsHardNonNil {
					pf.allElemsHardNonNil = false
					pf.allElemsSoftNonNil = true
					changed = true
				}
				if pf.initConstIndices != 0 {
					pf.softInitConstIndices |= pf.initConstIndices
					pf.initConstIndices = 0
					changed = true
				}
			}
			if matched, isElemLevel := speculativeElemMatch(gp); matched && (hardKillMayAlias || !isElemLevel || !rhsHardNonNil) {
				if pf.knownNil {
					pf.knownNil = false
					changed = true
				}
				if isHardProvenNonNil(pf) {
					pf.softNonNil = true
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
		demoteLinksTargetingPred(ctx, facts, func(gp guardPath) bool {
			matched, _ := speculativeElemMatch(gp)
			return matched
		})
	}

	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			gp := ctx.paths.get(rid)
			if _, ok := matchList(gp, exact, useConstKeyExact); ok {
				return true
			}
			if _, ok := matchList(gp, mayAlias, useConstKeyMayAlias); ok {
				return true
			}
		}
		return false
	})
}

func seqContainerElemType(t types.Type) (types.Type, bool) {
	if t == nil {
		return nil, false
	}
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return u.Elem(), true
	case *types.Array:
		return u.Elem(), true
	case *types.Pointer:
		if arr, ok := u.Elem().Underlying().(*types.Array); ok {
			return arr.Elem(), true
		}
	}
	return nil, false
}

// containersMaySpeculativelyAlias reports whether two external/escaped
// containers of types a and b can share underlying slice backing storage
// (identical element type) or map storage (identical underlying key and
// element types).
func containersMaySpeculativelyAlias(a, b types.Type) bool {
	if a == nil || b == nil {
		return false
	}
	if am, aMap := a.Underlying().(*types.Map); aMap {
		bm, bMap := b.Underlying().(*types.Map)
		if !bMap {
			return false
		}
		return types.Identical(types.Unalias(am.Key()), types.Unalias(bm.Key())) &&
			types.Identical(types.Unalias(am.Elem()), types.Unalias(bm.Elem()))
	}
	if _, bMap := b.Underlying().(*types.Map); bMap {
		return false
	}
	ae, aOK := seqContainerElemType(a)
	be, bOK := seqContainerElemType(b)
	return aOK && bOK && types.Identical(types.Unalias(ae), types.Unalias(be))
}

func invalidateSubPaths(ctx *fileGuardCtx, facts map[pathID]ptrFacts, prefix guardPath, includeSelf bool) {
	var toDelete []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		if (includeSelf && gp.equal(prefix)) || gp.hasStrictPrefix(prefix) {
			toDelete = append(toDelete, id)
		}
	}
	for _, id := range toDelete {
		deleteFact(facts, id)
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			rp := ctx.paths.get(rid)
			if (includeSelf && rp.equal(prefix)) || rp.hasStrictPrefix(prefix) {
				return true
			}
		}
		return false
	})
}

func invalidateStarWritePaths(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	star *ast.StarExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	rhsExplicitNil bool,
) {
	info := ctx.pkg.TypesInfo
	var toClearLinks []pathID
	var toInvalidate []pathID
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if !starWriteMayInvalidatePath(info, ctx.funcScope, star, rhsExpr, rhsNonNil, gp) {
			if pf.hasAllElemsNonNil() && starWriteMayInvalidateContainerAllElems(info, ctx.funcScope, star, gp) {
				toClearLinks = append(toClearLinks, id)
				continue
			}
			if rhsNonNil && (hasPendingLinks(pf) || len(pf.eqAliases) > 0 || pf.hasAllElemsNonNil()) &&
				starWriteMayInvalidatePath(info, ctx.funcScope, star, nil, false, gp) {
				toClearLinks = append(toClearLinks, id)
			}
			continue
		}
		toInvalidate = append(toInvalidate, id)
	}
	for _, id := range toClearLinks {
		unlinkEqAlias(facts, id)
		if pf, ok := facts[id]; ok && (hasPendingLinks(pf) || pf.hasAllElemsNonNil() || pf.elemsWrittenNilMask != 0) {
			pf.allElemsHardNonNil = false
			pf.allElemsSoftNonNil = false
			pf.initConstIndices = 0
			pf.softInitConstIndices = 0
			pf.overwrittenConstIndices = 0
			pf.foldWrittenNilMaskToOverflow()
			clearAllPendingLinksOnFact(facts, id, pf)
		}
	}
	for _, id := range toInvalidate {
		pf := facts[id]
		if rhsExplicitNil || pf.localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			if starWriteMayInvalidatePath(info, ctx.funcScope, star, nil, false, ctx.paths.get(rid)) {
				return true
			}
		}
		for _, rv := range link.referencedVars {
			if starWriteMayInvalidatePath(info, ctx.funcScope, star, nil, false, bareVarPath(rv)) {
				return true
			}
		}
		return false
	})
}

func starWriteMayInvalidatePath(
	info *types.Info,
	scope *funcScopeInfo,
	star *ast.StarExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if star == nil || target.root == nil {
		return false
	}
	writtenType := info.TypeOf(star)
	if writtenType == nil {
		if xt := info.TypeOf(star.X); xt != nil {
			if ptr, ok := xt.Underlying().(*types.Pointer); ok {
				writtenType = ptr.Elem()
			}
		}
	}
	if writtenType == nil {
		return true
	}
	writtenType = types.Unalias(writtenType)
	rhsIsNonNil := rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")

	// Bare variable target: only address-taken or package-scoped vars of
	// identical type can be overwritten through *q = v. Writing a guaranteed
	// non-nil RHS (`*q = &User{}`) preserves same-level non-nil facts.
	if len(target.segs) == 0 {
		if !isPackageScopeVar(target.root) && !isVarAddrTaken(scope, target.root) {
			return false
		}
		if !types.Identical(types.Unalias(target.root.Type()), writtenType) {
			return false
		}
		return !rhsIsNonNil
	}

	// Any write matching an index variable/key path always invalidates target.
	for _, seg := range target.segs {
		switch seg.kind {
		case segIndexVar:
			if seg.indexVar != nil &&
				(isPackageScopeVar(seg.indexVar) || isVarAddrTaken(scope, seg.indexVar)) &&
				typeContainsType(writtenType, seg.indexVar.Type(), nil) {
				return true
			}
		case segIndexPath:
			if seg.indexVar != nil && starWriteMayInvalidatePath(info, scope, star, nil, false, buildFieldGuardPath(seg.indexVar, seg.indexFields)) {
				return true
			}
		}
	}

	// Any write matching a strict prefix (root or intermediate struct/pointer)
	// invalidates deeper sub-paths even when RHS is guaranteed non-nil.
	rootType := types.Unalias(target.root.Type())
	rootAliased := isPackageScopeVar(target.root) || isVarAddrTaken(scope, target.root)
	if ptr, isPtr := rootType.Underlying().(*types.Pointer); isPtr {
		if rootAliased && typeContainsType(writtenType, rootType, nil) {
			return true
		}
		if typeContainsType(writtenType, ptr.Elem(), nil) {
			return true
		}
	} else if rootAliased && typeContainsType(writtenType, rootType, nil) {
		return true
	}

	crossedIndirection := isPointerType(rootType) || isSliceOrMapType(rootType)
	lastIdx := len(target.segTypes) - 1
	for i, segType := range target.segTypes {
		segT := types.Unalias(segType)
		isFinal := i == lastIdx
		if crossedIndirection || rootAliased {
			if typeContainsType(writtenType, segT, nil) {
				if isFinal && rhsIsNonNil && types.Identical(writtenType, segT) {
					return false
				}
				return true
			}
		}
		if ptr, isPtr := segT.Underlying().(*types.Pointer); isPtr {
			if !isFinal && typeContainsType(writtenType, ptr.Elem(), nil) {
				return true
			}
			crossedIndirection = true
		} else if isSliceOrMapType(segT) {
			crossedIndirection = true
		}
	}
	return false
}

func starWriteMayInvalidateContainerAllElems(
	info *types.Info,
	scope *funcScopeInfo,
	star *ast.StarExpr,
	target guardPath,
) bool {
	if star == nil || target.root == nil || target.typ == nil {
		return false
	}
	writtenType := info.TypeOf(star)
	if writtenType == nil {
		if xt := info.TypeOf(star.X); xt != nil {
			if ptr, ok := xt.Underlying().(*types.Pointer); ok {
				writtenType = ptr.Elem()
			}
		}
	}
	if writtenType == nil {
		return true
	}
	writtenType = types.Unalias(writtenType)
	if typeContainsType(writtenType, target.typ, nil) {
		return true
	}
	switch u := target.typ.Underlying().(type) {
	case *types.Slice:
		return typeContainsType(writtenType, u.Elem(), nil) || typeContainsType(u.Elem(), writtenType, nil)
	case *types.Array:
		return typeContainsType(writtenType, u.Elem(), nil) || typeContainsType(u.Elem(), writtenType, nil)
	case *types.Map:
		return typeContainsType(writtenType, u.Elem(), nil)
	}
	_ = scope
	return false
}
func buildFieldGuardPath(root *types.Var, fields []*types.Var) guardPath {
	p := bareVarPath(root)
	for _, fld := range fields {
		p = p.appendField(fld)
	}
	return p
}

func isSliceType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Slice)
	return ok
}

func isSliceOrMapType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Slice, *types.Map:
		return true
	default:
		return false
	}
}

func typeContainsType(container, needle types.Type, seen map[types.Type]bool) bool {
	if container == nil || needle == nil {
		return false
	}
	c := types.Unalias(container)
	n := types.Unalias(needle)
	if types.Identical(c, n) {
		return true
	}
	if seen == nil {
		seen = make(map[types.Type]bool)
	}
	if seen[c] {
		return false
	}
	seen[c] = true
	switch u := c.Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			if typeContainsType(u.Field(i).Type(), n, seen) {
				return true
			}
		}
	case *types.Array:
		return typeContainsType(u.Elem(), n, seen)
	}
	return false
}

func constraintMatchesType(t types.Type, match func(types.Type) bool) bool {
	if t == nil {
		return false
	}
	if match(t) {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Union:
		if u.Len() == 0 {
			return false
		}
		for i := range u.Len() {
			if !constraintMatchesType(u.Term(i).Type(), match) {
				return false
			}
		}
		return true
	case *types.Interface:
		hasTerm := false
		for i := range u.NumEmbeddeds() {
			if constraintMatchesType(u.EmbeddedType(i), match) {
				hasTerm = true
			}
		}
		return hasTerm
	default:
		return false
	}
}

func isMapWithPtrOrMapElem(t types.Type) bool {
	mp, ok := t.Underlying().(*types.Map)
	return ok && isPtrOrMapType(mp.Elem())
}

func mapHasPtrOrMapElemType(t types.Type) bool {
	if t == nil {
		return false
	}
	if isMapWithPtrOrMapElem(t) {
		return true
	}
	tp, ok := types.Unalias(t).(*types.TypeParam)
	return ok && constraintMatchesType(tp.Constraint(), isMapWithPtrOrMapElem)
}

func isMapOrMapParamType(t types.Type) bool {
	if isMapType(t) {
		return true
	}
	tp, ok := types.Unalias(t).(*types.TypeParam)
	return ok && constraintMatchesType(tp.Constraint(), isMapType)
}

func isClearableContainerType(t types.Type) bool {
	if isSliceOrMapType(t) {
		return true
	}
	tp, ok := types.Unalias(t).(*types.TypeParam)
	return ok && constraintMatchesType(tp.Constraint(), isSliceOrMapType)
}

// resolveContainerMutationCall resolves a builtin `delete(m, k)` or `clear(c)`
// call (rejecting shadowed identifiers) to its operation name and container
// path, supporting maps (and map-constrained type parameters) for `delete`, and
// both slices and maps (including slice/map-constrained type parameters) for
// Go 1.21+ `clear`.
func resolveContainerMutationCall(info *types.Info, call *ast.CallExpr) (op string, container guardPath, ok bool) {
	if call == nil || len(call.Args) == 0 {
		return "", guardPath{}, false
	}
	id, isID := unwrapParens(call.Fun).(*ast.Ident)
	if !isID {
		return "", guardPath{}, false
	}
	b, isBuiltin := info.ObjectOf(id).(*types.Builtin)
	if !isBuiltin || (b.Name() != "delete" && b.Name() != "clear") {
		return "", guardPath{}, false
	}
	argType := info.TypeOf(call.Args[0])
	switch b.Name() {
	case "delete":
		if !isMapOrMapParamType(argType) {
			return "", guardPath{}, false
		}
		container, st := decomposePath(info, call.Args[0])
		if st != pathOK {
			return "", guardPath{}, false
		}
		return b.Name(), container, true
	case "clear":
		if !isClearableContainerType(argType) {
			return "", guardPath{}, false
		}
		baseExpr, _ := unwrapSliceBaseExpr(info, call.Args[0])
		container, st := decomposePath(info, baseExpr)
		if st != pathOK {
			return "", guardPath{}, false
		}
		return b.Name(), container, true
	}
	return "", guardPath{}, false
}

// resolveSliceAppendOrCopyCall resolves a builtin `append(s, ...)` or
// `copy(dst, src)` call (rejecting shadowed identifiers) to its operation name
// and first-argument container path.
func resolveSliceAppendOrCopyCall(info *types.Info, call *ast.CallExpr) (op string, container guardPath, ok bool) {
	if call == nil || len(call.Args) == 0 {
		return "", guardPath{}, false
	}
	id, isID := unwrapParens(call.Fun).(*ast.Ident)
	if !isID {
		return "", guardPath{}, false
	}
	b, isBuiltin := info.ObjectOf(id).(*types.Builtin)
	if !isBuiltin || (b.Name() != "append" && b.Name() != "copy") {
		return "", guardPath{}, false
	}
	arg, _ := unwrapSliceBaseExpr(info, call.Args[0])
	container, st := decomposePath(info, arg)
	if st != pathOK {
		return "", guardPath{}, false
	}
	return b.Name(), container, true
}

func resolveBuiltinCallName(info *types.Info, call *ast.CallExpr) (string, bool) {
	if call == nil {
		return "", false
	}
	id, isID := unwrapParens(call.Fun).(*ast.Ident)
	if !isID {
		return "", false
	}
	b, isBuiltin := info.ObjectOf(id).(*types.Builtin)
	if !isBuiltin {
		return "", false
	}
	return b.Name(), true
}

func unwrapSliceExpr(expr ast.Expr) ast.Expr {
	arg := unwrapParens(expr)
	if sl, isSlice := arg.(*ast.SliceExpr); isSlice {
		return unwrapParens(sl.X)
	}
	return arg
}

func downgradeSliceContainersOpts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	containers []guardPath,
	clearAllElemsHard bool,
	clearAllElemsSoft bool,
	clearElemsZeroNil bool,
	clearElemNilEvidence bool,
) {
	if len(containers) == 0 {
		return
	}
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		matchedContainer := false
		for _, c := range containers {
			if gp.hasPrefix(c) {
				matchedContainer = true
				break
			}
		}
		if matchedContainer {
			changed := false
			if clearAllElemsHard || clearAllElemsSoft {
				changed = applyContainerTargetingTransfer(ctx.funcScope, gp, &pf, clearAllElemsSoft, false, clearElemsZeroNil)
			} else if clearElemsZeroNil {
				changed = pf.downgradeContainerLocalNil()
			}
			if changed {
				if pf.isEmpty() {
					delete(facts, id)
				} else {
					facts[id] = pf
				}
			}
		}
		if !pf.knownNil && !pf.localNilEvidence && !pf.zeroElemOverwritten && !isHardProvenNonNil(pf) {
			continue
		}
		matchedElem := false
		for _, c := range containers {
			if gp.hasStrictPrefix(c) {
				nextSeg := gp.segs[len(c.segs)]
				if nextSeg.kind == segIndexConst || nextSeg.kind == segIndexVar || nextSeg.kind == segIndexPath {
					matchedElem = true
					break
				}
			}
		}
		if !matchedElem {
			continue
		}
		pf.knownNil = false
		if clearElemNilEvidence {
			pf.localNilEvidence = false
			pf.zeroElemOverwritten = false
		}
		if isHardProvenNonNil(pf) {
			pf.softNonNil = true
		}
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
	demoteLinksTargetingPred(ctx, facts, func(gp guardPath) bool {
		for _, c := range containers {
			if gp.hasStrictPrefix(c) {
				nextSeg := gp.segs[len(c.segs)]
				if nextSeg.kind == segIndexConst || nextSeg.kind == segIndexVar || nextSeg.kind == segIndexPath {
					return true
				}
			}
		}
		return false
	})
}

func downgradeSliceCopyOrAppend(ctx *fileGuardCtx, facts map[pathID]ptrFacts, container guardPath) {
	demoteContainerAllElemsNonNil(ctx, facts, container)
	exact, mayAlias := expandSliceStorageAliases(ctx.paths, eqPartitionFromFacts(facts), sliceBasesFromFacts(facts), container, false)
	downgradeSliceContainersOpts(ctx, facts, append(exact, mayAlias...), true, false, true, true)
}

func isFullCapSliceExpr(info *types.Info, sl *ast.SliceExpr) bool {
	if sl == nil || !sl.Slice3 || sl.Max == nil || sl.High == nil {
		return false
	}
	if hiC, hiOK := nonNegIntConst(info, sl.High); hiOK {
		if maxC, maxOK := nonNegIntConst(info, sl.Max); maxOK && maxC <= hiC {
			return true
		}
	}
	if hp, hst := decomposePath(info, sl.High); hst == pathOK {
		if mp, mst := decomposePath(info, sl.Max); mst == pathOK && hp.equal(mp) {
			return true
		}
	}
	return false
}

func isFreshOrFullCapAppendArg0(info *types.Info, arg0 ast.Expr) bool {
	if arg0 == nil {
		return true
	}
	e := unwrapParens(arg0)
	if isExplicitNilExpr(info, e) {
		return true
	}
	if extractCompositeLit(info, e) != nil {
		return true
	}
	if sl, isSl := e.(*ast.SliceExpr); isSl && isFullCapSliceExpr(info, sl) {
		return true
	}
	return false
}

// invalidateSliceWriteElementFacts applies [R-INVALIDATE] items 1 & 4a by RHS
// to element and deeper sub-paths of affected slice/array containers for
// visible `copy(dst, src)` and non-fresh `append(alias, elems...)` writes:
//   - guaranteed non-nil RHS preserves element-level nonNil (hard if rhsHardNonNil,
//     soft otherwise), unlinks eqAliases/pending links, and kills deeper sub-paths;
//   - unproven or nil-evidence RHS kills both hard and soft nonNil on elements
//     and deeper sub-paths.
func invalidateSliceWriteElementFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	containers []guardPath,
	rhsHardNonNil bool,
	rhsNonNil bool,
	setNilEvidence bool,
	clearExistingNilEvidence bool,
) {
	if len(containers) == 0 {
		return
	}
	var toPreserveElem []pathID
	var toInvalidate []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		matched, isElementLevel := pathAffectedBySliceContainerWrite(gp, containers)
		if !matched {
			continue
		}
		if isElementLevel && rhsNonNil {
			toPreserveElem = append(toPreserveElem, id)
		} else {
			toInvalidate = append(toInvalidate, id)
		}
	}
	for _, id := range toPreserveElem {
		unlinkEqAlias(facts, id)
		pf, ok := facts[id]
		if !ok {
			continue
		}
		pf.knownNil = false
		pf.zeroElemOverwritten = false
		if clearExistingNilEvidence {
			pf.localNilEvidence = false
		}
		if !rhsHardNonNil && isHardProvenNonNil(pf) {
			pf.softNonNil = true
		}
		if hasPendingLinks(pf) {
			clearAllPendingLinksOnFact(facts, id, pf)
		} else if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
	for _, id := range toInvalidate {
		pf := facts[id]
		if setNilEvidence || (!clearExistingNilEvidence && pf.localNilEvidence) {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			if matched, _ := pathAffectedBySliceContainerWrite(ctx.paths.get(rid), containers); matched {
				return true
			}
		}
		return false
	})
}

func updateSliceWriteContainerFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	containers []guardPath,
	rhsHardNonNil bool,
	rhsNonNil bool,
	clearElemsZeroNil bool,
	setWrittenNilEvidence bool,
) {
	for _, c := range containers {
		cid := ctx.paths.intern(c)
		if cid == 0 || c.depth > maxTrackedPathDepth {
			continue
		}
		pf, ok := facts[cid]
		if !ok && (!setWrittenNilEvidence || isMapType(c.typ)) {
			continue
		}
		prevAllNonNil := pf.hasAllElemsNonNil()
		pf.overwrittenConstIndices = 0
		if !rhsHardNonNil {
			if pf.allElemsHardNonNil {
				pf.allElemsHardNonNil = false
				if rhsNonNil {
					pf.allElemsSoftNonNil = true
				}
			}
			pf.initConstIndices = 0
		} else if !pf.allElemsHardNonNil {
			pf.initConstIndices = 0
		}
		if !rhsNonNil || !prevAllNonNil {
			if !rhsNonNil {
				pf.allElemsSoftNonNil = false
			}
			pf.softInitConstIndices = 0
		}
		if clearElemsZeroNil {
			// Policy [R-COPY] trigger (b): full-container exact-header copy clears
			// elemInit* AND applies downgradeLocalNil to pre-existing written-nil
			// slots/overflow BEFORE unioning src's nil-evidence.
			pf.downgradeContainerLocalNil()
		} else if !rhsNonNil {
			pf.foldWrittenNilMaskToOverflow()
		}
		if setWrittenNilEvidence && !isMapType(c.typ) {
			pf.elemsOverflowWrittenNil = true
			ctx.recordContainerNilWrite(cid)
		}
		if pf.isEmpty() {
			delete(facts, cid)
		} else {
			facts[cid] = pf
		}
	}
}

func applySliceAppendOrCopyCall(ctx *fileGuardCtx, facts map[pathID]ptrFacts, call *ast.CallExpr) {
	op, container, matched := resolveSliceAppendOrCopyCall(ctx.pkg.TypesInfo, call)
	if !matched {
		return
	}
	info := ctx.pkg.TypesInfo
	if op == "append" {
		if len(call.Args) < 2 || isFreshOrFullCapAppendArg0(info, call.Args[0]) {
			return
		}
		_, isInlineSlice := unwrapSliceBaseExpr(info, call.Args[0])
		exact, mayAlias := expandSliceStorageAliases(ctx.paths, eqPartitionFromFacts(facts), sliceBasesFromFacts(facts), container, isInlineSlice)
		// Policy [R-COPY]: append(xs, ...) / append(alias, ...) writes into
		// spare capacity at indices >= len(arg0), so clear hasZeroedSpareCap on
		// exact and mayAlias containers, while NEVER clearing container-init
		// elemsZeroNilEvidence.
		for _, c := range append(exact, mayAlias...) {
			if cid := ctx.paths.intern(c); cid != 0 {
				if pf, ok := facts[cid]; ok && pf.hasZeroedSpareCap {
					pf.hasZeroedSpareCap = false
					if pf.isEmpty() {
						delete(facts, cid)
					} else {
						facts[cid] = pf
					}
				}
			}
		}
		if len(mayAlias) == 0 {
			// Policy [R-COPY]/[R-COND]: append(xs, ...) writes strictly at indices >= len(xs)
			// and NEVER clears elemsZeroNilEvidence or downgrades [0, len(xs)) on xs itself
			// or its exact must-equal aliases.
			return
		}
		allHard, allSoft, hasExplicitNil, hasNilEvidence := classifyAppendArgsInFacts(ctx, facts, call)
		updateSliceWriteContainerFacts(ctx, facts, mayAlias, allHard, allSoft, false, hasExplicitNil || hasNilEvidence)
		invalidateSliceWriteElementFacts(ctx, facts, mayAlias, allHard, allSoft, hasExplicitNil || hasNilEvidence, false)
		return
	}
	// op == "copy": follows [R-INVALIDATE] items 1 & 4a by src's element non-nil
	// status, clears dst's container-init elemsZeroNilEvidence, propagates src's
	// element nil-evidence onto exact and may-alias containers, and transfers
	// closure/addr aliases.
	preEq := eqPartitionFromFacts(facts)
	preSliceBases := sliceBasesFromFacts(facts)
	var srcInfo containerElemsInfo
	if len(call.Args) >= 2 {
		srcInfo = evalContainerElemsExpr(factsContainerElemsEnv(ctx, facts, preEq), call.Args[1], nil)
	}
	srcHard := srcInfo.allElemsHardNonNil
	srcSoft := srcInfo.hasAllElemsNonNil()
	srcHasNilEv := srcInfo.elemsZeroNilEvidence || srcInfo.hasElemsWrittenNilEvidence()
	_, isInlineDst := unwrapSliceBaseExpr(info, call.Args[0])
	exactDst, mayAliasDst := expandSliceStorageAliases(ctx.paths, preEq, preSliceBases, container, isInlineDst)
	if !srcSoft {
		clearContainerAllElemsNonNil(ctx, facts, container)
	}
	// Policy [R-COPY] trigger (b): clear elemsZeroNilEvidence ONLY on exactDst
	// (container itself or live undemoted must-equal aliases), NEVER on mayAliasDst
	// parents such as partial `copy(reqs[:1], src)`.
	updateSliceWriteContainerFacts(ctx, facts, exactDst, srcHard, srcSoft, true, srcHasNilEv)
	updateSliceWriteContainerFacts(ctx, facts, mayAliasDst, srcHard, srcSoft, false, srcHasNilEv)
	for _, c := range mayAliasDst {
		if cid := ctx.paths.intern(c); cid != 0 {
			if pf, ok := facts[cid]; ok && pf.hasZeroedSpareCap {
				pf.hasZeroedSpareCap = false
				if pf.isEmpty() {
					delete(facts, cid)
				} else {
					facts[cid] = pf
				}
			}
		}
	}
	invalidateSliceWriteElementFacts(ctx, facts, exactDst, srcHard, srcSoft, srcHasNilEv, !srcHasNilEv)
	invalidateSliceWriteElementFacts(ctx, facts, mayAliasDst, srcHard, srcSoft, srcHasNilEv, false)
	if len(call.Args) >= 2 {
		cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, facts, unwrapSliceExpr(call.Args[1]))
		if len(cls) > 0 || len(ad) > 0 || len(recvs) > 0 {
			for _, ct := range expandContainerAliases(ctx.paths, eqPartitionFromFacts(facts), container) {
				id := ctx.paths.intern(ct)
				pf := facts[id]
				pf.closureLits = unionFuncLits(pf.closureLits, cls)
				pf.addrTargets = unionPathIDs(pf.addrTargets, ad)
				pf.methodRecvPaths = unionPathIDs(pf.methodRecvPaths, recvs)
				facts[id] = pf
			}
		}
	}
}

func invalidateAppendAndCopyCallsInExpr(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	if expr == nil || facts == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		if call, ok := n.(*ast.CallExpr); ok {
			applySliceAppendOrCopyCall(ctx, facts, call)
		}
		return true
	})
}

// invalidateMapMutationCall invalidates tracked element paths after builtin
// `delete(m, k)`, `clear(m)`, Go 1.21+ `clear(slice)`, `copy(dst, src)`, or
// `append(s, ...)` calls. The container header itself is preserved; for
// `copy`/`append`, proven non-nil facts on indexed elements are retained
// optimistically while allElemsNonNil, elemsZeroNilEvidence, knownNil, and
// localNilEvidence are cleared.
func invalidateMapMutationCall(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return
	}
	if op, container, matched := resolveContainerMutationCall(ctx.pkg.TypesInfo, call); matched {
		var writtenKey string
		var hasConstKey bool
		_, isInlineSlice := unwrapSliceBaseExpr(ctx.pkg.TypesInfo, call.Args[0])
		if op == "delete" && len(call.Args) >= 2 {
			writtenKey, hasConstKey = constantIndexKey(ctx.pkg.TypesInfo, call.Args[1])
		}
		isMapClear := op == "clear" && isMapOrMapParamType(container.typ)
		invalidateIndexedSiblingsOptsMode(ctx, facts, container, writtenKey, hasConstKey, -1, false, false, false, true, false, isInlineSlice, true, false, isMapClear)
		return
	}
	applySliceAppendOrCopyCall(ctx, facts, call)
}

func applyErrorsAsTypeFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs []ast.Expr) {
	info := ctx.pkg.TypesInfo
	ptrVar, ok := isPointerVar(info, unwrapParens(lhs[0]))
	if !ok {
		return
	}
	pf := ptrFacts{localNilEvidence: true}
	if okID, ok := unwrapParens(lhs[1]).(*ast.Ident); ok && okID.Name != "_" {
		if okVar, ok := info.ObjectOf(okID).(*types.Var); ok {
			pf.fromAsTypeOk = okVar
		}
	}
	facts[ctx.paths.bareVar(ptrVar)] = pf
}

func applyMultiReturnCallFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preEq eqPartition,
	lhs []ast.Expr,
	call *ast.CallExpr,
) {
	info := ctx.pkg.TypesInfo
	lastID, ok := unwrapParens(lhs[len(lhs)-1]).(*ast.Ident)
	if !ok {
		return
	}
	if lastID.Name == "_" {
		if !callReturnsTrailingError(info, call, len(lhs)) {
			return
		}
		for _, l := range lhs[:len(lhs)-1] {
			if gp, st := resolveGuardPath(info, l); st == pathOK {
				for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, gp) {
					if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
						resetFact(facts, ctx.paths.intern(wt), ptrFacts{localNilEvidence: true})
					}
				}
			}
		}
		return
	}
	errVar, ok := info.ObjectOf(lastID).(*types.Var)
	if !ok || !isErrorType(errVar.Type()) {
		return
	}
	for _, l := range lhs[:len(lhs)-1] {
		if gp, st := resolveGuardPath(info, l); st == pathOK {
			for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, gp) {
				if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
					resetFact(facts, ctx.paths.intern(wt), ptrFacts{fromErrVar: errVar, localNilEvidence: true})
				}
			}
		}
	}
}

func callReturnsTrailingError(info *types.Info, call *ast.CallExpr, arity int) bool {
	tuple, ok := info.TypeOf(call).(*types.Tuple)
	if !ok || tuple.Len() != arity || tuple.Len() < 2 {
		return false
	}
	return isErrorType(tuple.At(tuple.Len() - 1).Type())
}

// invalidateMayMutatedVar handles a conditional or loop-body mutation of v:
// must-facts (safety guarantees) are cleared on v and paths derived from v,
// while localNilEvidence is preserved.
func invalidateMayMutatedVar(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	var toReset []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		if gp.root == v || gp.usesIndexVar(v) {
			toReset = append(toReset, id)
		}
	}
	for _, id := range toReset {
		if facts[id].localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearPendingVarLinks(facts, v)
}

func invalidateMayMutatedVarPreservingBareNonNil(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	bareID := ctx.paths.bareVar(v)
	oldPF, hasBare := facts[bareID]
	if !hasBare || !isProvenNonNil(oldPF) {
		invalidateMayMutatedVar(ctx, facts, v)
		return
	}
	var toReset []pathID
	for id := range facts {
		if id == bareID {
			continue
		}
		gp := ctx.paths.get(id)
		if gp.root == v || gp.usesIndexVar(v) {
			toReset = append(toReset, id)
		}
	}
	for _, id := range toReset {
		if facts[id].localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	preserved := copyDirectPtrFact(oldPF)
	preserved.localNilEvidence = false
	resetFact(facts, bareID, preserved)
	clearPendingVarLinks(facts, v)
}

func clearPendingVarLinks(facts map[pathID]ptrFacts, v *types.Var) {
	for id, pf := range facts {
		changed := false
		if pf.fromErrVar == v {
			pf.fromErrVar = nil
			changed = true
		}
		if pf.fromAsTypeOk == v {
			pf.fromAsTypeOk = nil
			changed = true
		}
		if pf.fromCommaOk == v {
			pf.fromCommaOk = nil
			changed = true
		}
		if pf.boolLink != nil && slices.Contains(pf.boolLink.referencedVars, v) {
			pf.boolLink = nil
			changed = true
		}
		if changed {
			if pf.isEmpty() {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
}

func invalidateMutatedVars(ctx *fileGuardCtx, facts map[pathID]ptrFacts, node ast.Node) {
	if node == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	baseClosures := make(map[pathID][]*ast.FuncLit)
	baseAddrs := make(map[pathID][]pathID)
	for id, pf := range facts {
		if len(pf.closureLits) > 0 {
			baseClosures[id] = slices.Clone(pf.closureLits)
		}
		if len(pf.addrTargets) > 0 {
			baseAddrs[id] = slices.Clone(pf.addrTargets)
		}
	}
	localClosures, localAddrs := collectScopedClosuresAndAddrs(ctx, node, baseClosures, baseAddrs)

	invalidateEscapingExprWithMode := func(expr ast.Expr, callLevel bool) {
		if expr == nil {
			return
		}
		invalidateTarget := func(gp guardPath) {
			if callLevel {
				invalidateMayMutatedPath(ctx, facts, gp)
			} else {
				downgradePathNilEvidenceOnly(ctx, facts, gp)
			}
		}
		invalidateUnder := func(sp guardPath) {
			cls, ad := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, sp, localClosures, localAddrs)
			for _, tid := range ad {
				invalidateTarget(ctx.paths.get(tid))
			}
			applyClosureGroupWritesToEnclosingFactsVisited(ctx, cls, facts, localClosures, nil)
		}
		ast.Inspect(expr, func(en ast.Node) bool {
			if en == nil {
				return false
			}
			switch xe := en.(type) {
			case *ast.FuncLit:
				applyClosureGroupWritesToEnclosingFactsVisited(ctx, []*ast.FuncLit{xe}, facts, localClosures, nil)
				return false
			case *ast.UnaryExpr:
				if xe.Op == token.AND {
					if gp, st := decomposePath(info, xe.X); st == pathOK {
						cls, held := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, gp, localClosures, localAddrs)
						invalidateTarget(gp)
						for _, tid := range held {
							invalidateTarget(ctx.paths.get(tid))
						}
						applyClosureGroupWritesToEnclosingFactsVisited(ctx, cls, facts, localClosures, nil)
						return false
					}
				}
			case *ast.SelectorExpr:
				if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, xe); ok {
					addrTargets, _ := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
						return localAddrs[id]
					})
					for _, tp := range addrTargets {
						invalidateTarget(tp)
					}
				}
				if sp, st := decomposePath(info, xe); st == pathOK {
					invalidateUnder(sp)
					return false
				}
			case *ast.IndexExpr:
				if sp, st := decomposePath(info, xe); st == pathOK {
					invalidateUnder(sp)
					return false
				}
			case *ast.Ident:
				if v, ok := info.ObjectOf(xe).(*types.Var); ok {
					invalidateUnder(bareVarPath(v))
				}
			}
			return true
		})
	}

	var walk func(ast.Node)
	walk = func(root ast.Node) {
		if root == nil {
			return
		}
		ast.Inspect(root, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.DeferStmt:
				if x.Call != nil {
					for _, arg := range x.Call.Args {
						walk(arg)
					}
				}
				return false
			case *ast.AssignStmt:
				isDirect := len(x.Lhs) == len(x.Rhs) && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE)
				for i, l := range x.Lhs {
					var rhsExpr ast.Expr
					if isDirect {
						rhsExpr = x.Rhs[i]
						if isEscapingAssignLHS(l) {
							invalidateEscapingExprWithMode(rhsExpr, false)
						}
						if selfPath, ok := isDirectSelfAppend(info, l, rhsExpr); ok {
							invalidateDirectSelfAppendFacts(ctx, facts, l, rhsExpr, selfPath, true)
							continue
						}
					}
					rhsNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
					rhsNil := rhsExpr != nil && isExplicitNilExpr(info, rhsExpr)
					switch ul := unwrapParens(l).(type) {
					case *ast.Ident:
						if ul.Name != "_" {
							if v, ok := info.ObjectOf(ul).(*types.Var); ok {
								if isDirect && (rhsNonNil || identIsVar(info, rhsExpr, v)) &&
									!isVarAddrTaken(ctx.funcScope, v) && !hasClosureWriteInScope(ctx.funcScope, v) {
									invalidateMayMutatedVarPreservingBareNonNil(ctx, facts, v)
								} else {
									invalidateMayMutatedVar(ctx, facts, v)
								}
							}
						}
					case *ast.SelectorExpr:
						if lp, st := decomposePath(info, ul); st == pathOK {
							recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
						}
						if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
							invalidateFieldAliases(ctx, facts, ul, rhsExpr, rhsNonNil, rhsNil)
						}
						if lp, st := decomposePath(info, ul); st == pathOK {
							invalidateSubPaths(ctx, facts, lp, false)
						}
					case *ast.IndexExpr:
						baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, ul.X)
						if lp, st := decomposePath(info, ul); st == pathOK {
							recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
						} else if base, bst := decomposePath(info, baseExpr); bst == pathOK {
							recordValueStructDivergenceInFacts(ctx.paths, facts, base)
						}
						if base, st := decomposePath(info, baseExpr); st == pathOK {
							writtenKey, hasConstKey := constantIndexKey(info, ul.Index)
							if isInlineSlice {
								hasConstKey = false
							}
							invalidateIndexedSiblings(ctx, facts, base, writtenKey, hasConstKey, rhsNonNil, rhsNil, isInlineSlice)
						}
					case *ast.StarExpr:
						invalidateStarWritePaths(ctx, facts, ul, rhsExpr, rhsNonNil, rhsNil)
					}
				}
				recordBranchNilEvidence(ctx, facts, x)
			case *ast.RangeStmt:
				preRangeEq := eqPartitionFromFacts(facts)
				preRangeSB := sliceBasesFromFacts(facts)
				for _, l := range []ast.Expr{x.Key, x.Value} {
					if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
						if v, ok := info.ObjectOf(id).(*types.Var); ok {
							invalidateMayMutatedVar(ctx, facts, v)
						}
					}
				}
				applyRangeValueSliceBasesToFacts(ctx, x, preRangeEq, preRangeSB, facts)
			case *ast.IncDecStmt:
				switch ux := unwrapParens(x.X).(type) {
				case *ast.Ident:
					if ux.Name != "_" {
						if v, ok := info.ObjectOf(ux).(*types.Var); ok {
							invalidateMayMutatedVar(ctx, facts, v)
						}
					}
				case *ast.SelectorExpr:
					if lp, st := decomposePath(info, ux); st == pathOK {
						recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
					}
					if sel, ok := info.Selections[ux]; ok && sel.Kind() == types.FieldVal {
						invalidateFieldAliases(ctx, facts, ux, nil, false, false)
					}
				case *ast.IndexExpr:
					baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, ux.X)
					if lp, st := decomposePath(info, ux); st == pathOK {
						recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
					} else if base, bst := decomposePath(info, baseExpr); bst == pathOK {
						recordValueStructDivergenceInFacts(ctx.paths, facts, base)
					}
					if base, st := decomposePath(info, baseExpr); st == pathOK {
						writtenKey, hasConstKey := constantIndexKey(info, ux.Index)
						if isInlineSlice {
							hasConstKey = false
						}
						invalidateIndexedSiblings(ctx, facts, base, writtenKey, hasConstKey, false, false, isInlineSlice)
					}
				case *ast.StarExpr:
					invalidateStarWritePaths(ctx, facts, ux, nil, false, false)
				}
			case *ast.CallExpr:
				if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
					return true
				}
				invalidateMapMutationCall(ctx, facts, x)
				if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, x.Fun); ok {
					addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
						return localAddrs[id]
					})
					for _, tp := range addrTargets {
						invalidateMayMutatedPath(ctx, facts, tp)
					}
					for _, sp := range subPathTargets {
						downgradeSubPathNilEvidence(ctx, facts, sp)
					}
					cls, held := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, recvPath, localClosures, localAddrs)
					for _, tid := range held {
						invalidateMayMutatedPath(ctx, facts, ctx.paths.get(tid))
					}
					applyClosureGroupWritesToEnclosingFactsVisited(ctx, cls, facts, localClosures, nil)
				} else if sel, isSel := unwrapParens(x.Fun).(*ast.SelectorExpr); isSel {
					if selection, hasSel := info.Selections[sel]; hasSel && selection.Kind() == types.MethodVal {
						if isPointerReceiverMethod(selection) {
							invalidateEscapingExprWithMode(sel.X, true)
							clearCallArgContainerAllElems(ctx, facts, sel.X)
						} else {
							if recvBase, st := decomposePath(info, sel.X); st == pathOK {
								cls, held := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, recvBase, localClosures, localAddrs)
								for _, tid := range held {
									invalidateMayMutatedPath(ctx, facts, ctx.paths.get(tid))
								}
								applyClosureGroupWritesToEnclosingFactsVisited(ctx, cls, facts, localClosures, nil)
							}
							if isSliceOrMapType(selection.Recv()) {
								clearCallArgContainerAllElems(ctx, facts, sel.X)
							}
						}
					}
				}
				fun := unwrapParens(x.Fun)
				if lit, ok := fun.(*ast.FuncLit); ok {
					applyClosureGroupWritesToEnclosingFactsVisited(ctx, []*ast.FuncLit{lit}, facts, localClosures, nil)
				} else if fp, st := decomposePath(info, fun); st == pathOK {
					cls, held := collectMapClosuresAndAddrsUnderPrefix(ctx.paths, eqPartition{}, fp, localClosures, localAddrs)
					applyClosureGroupWritesToEnclosingFactsVisited(ctx, cls, facts, localClosures, nil)
					for _, tid := range held {
						invalidateMayMutatedPath(ctx, facts, ctx.paths.get(tid))
					}
				}
				if bName, isBuiltin := resolveBuiltinCallName(info, x); isBuiltin {
					if bName == "append" {
						for _, arg := range x.Args[1:] {
							invalidateEscapingExprWithMode(arg, false)
						}
					}
					return true
				}
				if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
					walk(x.Fun)
					walk(x.Args[0])
					if targetVar := matchErrorsAsTarget(info, x); targetVar != nil {
						invalidateMayMutatedVar(ctx, facts, targetVar)
					}
					demoteFactsForNonTargetingOp(ctx, facts)
					return false
				}
				for _, arg := range x.Args {
					invalidateEscapingExprWithMode(arg, true)
					clearCallArgContainerAllElems(ctx, facts, arg)
				}
				demoteFactsForNonTargetingOp(ctx, facts)
			case *ast.CompositeLit:
				for _, elt := range x.Elts {
					if kv, ok := elt.(*ast.KeyValueExpr); ok {
						invalidateEscapingExprWithMode(kv.Value, false)
					} else {
						invalidateEscapingExprWithMode(elt, false)
					}
				}
			case *ast.UnaryExpr:
				if x.Op == token.ARROW {
					demoteFactsForNonTargetingOp(ctx, facts)
				}
			case *ast.SendStmt:
				invalidateEscapingExprWithMode(x.Value, false)
				demoteFactsForNonTargetingOp(ctx, facts)
			}
			return true
		})
	}
	walk(node)
}

func invalidateMayMutatedPath(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	preEq := eqPartitionFromFacts(facts)
	recordValueStructDivergenceInFacts(ctx.paths, facts, target)
	targets := expandStorageWriteTargets(ctx.paths, preEq, target)
	var toReset []pathID
	for id := range facts {
		if pathInvalidatedByWriteTargets(ctx.paths.get(id), targets) {
			toReset = append(toReset, id)
		}
	}
	for _, id := range toReset {
		if facts[id].localNilEvidence {
			resetFact(facts, id, ptrFacts{localNilEvidence: true})
		} else {
			deleteFact(facts, id)
		}
	}
	clearAllElemsNonNilOnPrefixes(ctx, facts, targets)
	for _, tp := range targets {
		if len(tp.segs) == 0 {
			clearPendingVarLinks(facts, tp.root)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			if pathInvalidatedByWriteTargets(ctx.paths.get(rid), targets) {
				return true
			}
		}
		return false
	})
}

func recordBranchNilEvidence(ctx *fileGuardCtx, facts map[pathID]ptrFacts, assign *ast.AssignStmt) {
	info := ctx.pkg.TypesInfo
	if len(assign.Lhs) == len(assign.Rhs) {
		for i, l := range assign.Lhs {
			r := assign.Rhs[i]
			if gp, st := resolveGuardPath(info, l); st == pathOK {
				if isExplicitNilExpr(info, r) || isMapLookupExpr(info, r) {
					id := ctx.paths.intern(gp)
					pf := facts[id]
					pf.localNilEvidence = true
					facts[id] = pf
				}
			}
		}
		return
	}
	if len(assign.Lhs) >= 2 && len(assign.Rhs) == 1 {
		rhs0 := unwrapParens(assign.Rhs[0])
		if len(assign.Lhs) == 2 && (isMapLookupExpr(info, rhs0) || isTypeAssertExpr(rhs0)) {
			if gp, st := resolveGuardPath(info, assign.Lhs[0]); st == pathOK {
				id := ctx.paths.intern(gp)
				pf := facts[id]
				pf.localNilEvidence = true
				facts[id] = pf
			}
			return
		}
		call, ok := rhs0.(*ast.CallExpr)
		if !ok || !callReturnsTrailingError(info, call, len(assign.Lhs)) {
			return
		}
		if lastID, ok := unwrapParens(assign.Lhs[len(assign.Lhs)-1]).(*ast.Ident); ok && lastID.Name == "_" {
			for _, l := range assign.Lhs[:len(assign.Lhs)-1] {
				if gp, st := resolveGuardPath(info, l); st == pathOK {
					id := ctx.paths.intern(gp)
					pf := facts[id]
					pf.localNilEvidence = true
					facts[id] = pf
				}
			}
		}
	}
}

type closureWriteSummary struct {
	hasExplicitNil bool
	hasUnknown     bool
	hasNonNil      bool
}

func isCapturedVarForLit(v *types.Var, lit *ast.FuncLit) bool {
	if v == nil || lit == nil {
		return false
	}
	return v.Pos() < lit.Pos() || v.Pos() >= lit.End()
}

// applyClosureWritesToEnclosingFacts updates enclosingFacts to reflect writes
// inside lit to variables and paths captured from enclosing scopes (Policy §3 & §4):
//   - literal-nil write (`u = nil`): clears non-nil facts & sets localNilEvidence=true;
//   - non-guaranteed, non-literal-nil write (`req = loadReq()`): clears non-nil
//     facts & downgrades prior zero-value localNilEvidence to unknown;
//   - guaranteed non-nil writes only (`u = &User{}`): preserves non-nil facts
//     and downgrades prior zero-value localNilEvidence to unknown.
func applyClosureWritesToEnclosingFacts(ctx *fileGuardCtx, lit *ast.FuncLit, enclosingFacts map[pathID]ptrFacts) {
	if lit == nil {
		return
	}
	applyClosureGroupWritesToEnclosingFacts(ctx, []*ast.FuncLit{lit}, enclosingFacts)
}

func applyClosureGroupWritesToEnclosingFacts(ctx *fileGuardCtx, lits []*ast.FuncLit, enclosingFacts map[pathID]ptrFacts) {
	if len(lits) == 0 || enclosingFacts == nil {
		return
	}
	var closures map[pathID][]*ast.FuncLit
	for id, pf := range enclosingFacts {
		if len(pf.closureLits) > 0 {
			if closures == nil {
				closures = make(map[pathID][]*ast.FuncLit)
			}
			closures[id] = slices.Clone(pf.closureLits)
		}
	}
	applyClosureGroupWritesToEnclosingFactsVisited(ctx, lits, enclosingFacts, closures, nil)
}

func applyClosureGroupWritesToEnclosingFactsVisited(
	ctx *fileGuardCtx,
	lits []*ast.FuncLit,
	enclosingFacts map[pathID]ptrFacts,
	closures map[pathID][]*ast.FuncLit,
	visited map[*ast.FuncLit]bool,
) {
	if len(lits) == 0 || enclosingFacts == nil {
		return
	}
	if visited == nil {
		visited = make(map[*ast.FuncLit]bool)
	}
	sortedLits := slices.Clone(lits)
	slices.SortFunc(sortedLits, func(a, b *ast.FuncLit) int {
		if a == nil && b == nil {
			return 0
		}
		if a == nil {
			return -1
		}
		if b == nil {
			return 1
		}
		return cmp.Compare(a.Pos(), b.Pos())
	})

	info := ctx.pkg.TypesInfo
	preClosureFacts := maps.Clone(enclosingFacts)
	preEq := eqPartitionFromFacts(preClosureFacts)
	preSliceBases := sliceBasesFromFacts(preClosureFacts)
	writes := make(map[pathID]closureWriteSummary)
	type closureElemWriteSummary struct {
		isMap                 bool
		hasAnyWrite           bool
		hasNonGuaranteedWrite bool
		hasUnknownIndexWrite  bool
		hasWholeNonNilWrite   bool
		hasWholeNilWrite      bool
		constNonNilSlots      []int64
		constUnprovenSlots    []int64
		constNilSlots         []int64
		constNonNilPaths      []guardPath
	}
	closureContainerWrites := make(map[pathID]closureElemWriteSummary)
	addUniqueInt64 := func(s []int64, v int64) []int64 {
		if !slices.Contains(s, v) {
			return append(s, v)
		}
		return s
	}
	addUniquePath := func(s []guardPath, gp guardPath) []guardPath {
		if !containsGuardPath(s, gp) {
			return append(s, gp)
		}
		return s
	}

	var collect func(lit *ast.FuncLit)
	collect = func(lit *ast.FuncLit) {
		if lit == nil || lit.Body == nil || visited[lit] {
			return
		}
		visited[lit] = true

		recordWrite := func(gp guardPath, explicitNil, guaranteedNonNil bool) {
			if !isCapturedVarForLit(gp.root, lit) {
				return
			}
			id := ctx.paths.intern(gp)
			cur := writes[id]
			switch {
			case explicitNil:
				cur.hasExplicitNil = true
			case guaranteedNonNil:
				cur.hasNonNil = true
			default:
				cur.hasUnknown = true
			}
			writes[id] = cur
		}

		collectSubLits := func(subs []*ast.FuncLit) {
			if len(subs) == 0 {
				return
			}
			ordered := slices.Clone(subs)
			slices.SortFunc(ordered, func(a, b *ast.FuncLit) int {
				return cmp.Compare(a.Pos(), b.Pos())
			})
			for _, subLit := range ordered {
				collect(subLit)
			}
		}

		ast.Inspect(lit.Body, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.CallExpr:
				if op, container, matched := resolveContainerMutationCall(info, x); matched && op == "clear" && !isMapType(container.typ) && isCapturedVarForLit(container.root, lit) {
					_, isInline := unwrapSliceBaseExpr(info, x.Args[0])
					exact, mayAlias := expandSliceStorageAliases(ctx.paths, preEq, preSliceBases, container, isInline)
					for _, c := range slices.Concat(exact, mayAlias) {
						if cid := ctx.paths.intern(c); cid != 0 {
							w := closureContainerWrites[cid]
							w.hasAnyWrite = true
							w.hasNonGuaranteedWrite = true
							w.hasUnknownIndexWrite = true
							w.hasWholeNilWrite = true
							closureContainerWrites[cid] = w
						}
					}
				}
				invalidateMapMutationCall(ctx, enclosingFacts, x)
				if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, x.Fun); ok {
					addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
						return enclosingFacts[id].addrTargets
					})
					for _, tp := range addrTargets {
						if isCapturedVarForLit(tp.root, lit) {
							downgradePathToUnknown(ctx, enclosingFacts, tp)
						}
					}
					for _, sp := range subPathTargets {
						if isCapturedVarForLit(sp.root, lit) {
							downgradeSubPathNilEvidence(ctx, enclosingFacts, sp)
						}
					}
				} else if sel, isSel := unwrapParens(x.Fun).(*ast.SelectorExpr); isSel {
					if selection, hasSel := info.Selections[sel]; hasSel && selection.Kind() == types.MethodVal &&
						!isPointerReceiverMethod(selection) && isSliceOrMapType(selection.Recv()) {
						clearCallArgContainerAllElems(ctx, enclosingFacts, sel.X)
					}
				}
				if fp, st := decomposePath(info, unwrapParens(x.Fun)); st == pathOK {
					collectSubLits(closures[ctx.paths.intern(fp)])
				}
				if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
					if targetVar := matchErrorsAsTarget(info, x); isCapturedVarForLit(targetVar, lit) {
						recordWrite(bareVarPath(targetVar), false, false)
					}
					return false
				}
				_, isBuiltin := resolveBuiltinCallName(info, x)
				isTypeConv := false
				if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
					isTypeConv = true
				}
				for _, arg := range x.Args {
					if !isBuiltin && !isTypeConv {
						clearCallArgContainerAllElems(ctx, enclosingFacts, arg)
					}
					if ap, st := decomposePath(info, unwrapParens(arg)); st == pathOK {
						collectSubLits(closures[ctx.paths.intern(ap)])
					}
				}
				if !isBuiltin && !isTypeConv {
					demoteFactsForNonTargetingOp(ctx, enclosingFacts)
				}
			case *ast.AssignStmt:
				for i, l := range x.Lhs {
					var rhsExpr ast.Expr
					if len(x.Lhs) == len(x.Rhs) && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) {
						rhsExpr = x.Rhs[i]
					}
					rhsNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
					rhsNil := rhsExpr != nil && isExplicitNilExpr(info, rhsExpr)
					if gp, st := resolveGuardPath(info, l); st == pathOK && isCapturedVarForLit(gp.root, lit) {
						recordWrite(gp, rhsNil, rhsNonNil)
					}
					if selfPath, ok := isDirectSelfAppend(info, l, rhsExpr); ok {
						if isCapturedVarForLit(selfPath.root, lit) {
							invalidateDirectSelfAppendFacts(ctx, enclosingFacts, l, rhsExpr, selfPath, true)
						}
						continue
					}
					switch ul := unwrapParens(l).(type) {
					case *ast.Ident:
						if ul.Name != "_" {
							if v, ok := info.Uses[ul].(*types.Var); ok && isCapturedVarForLit(v, lit) {
								if !isPtrOrMapType(v.Type()) {
									invalidateVarAndDerivedPaths(ctx, enclosingFacts, v)
								}
							}
						}
					case *ast.SelectorExpr:
						if lp, st := decomposePath(info, ul); st == pathOK && isCapturedVarForLit(lp.root, lit) {
							recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, lp)
						}
						if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
							invalidateFieldAliases(ctx, enclosingFacts, ul, rhsExpr, rhsNonNil, rhsNil)
						}
					case *ast.IndexExpr:
						baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, ul.X)
						if lp, st := decomposePath(info, ul); st == pathOK && isCapturedVarForLit(lp.root, lit) {
							recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, lp)
						} else if base, bst := decomposePath(info, baseExpr); bst == pathOK && isCapturedVarForLit(base.root, lit) {
							recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, base)
						}
						if base, st := decomposePath(info, baseExpr); st == pathOK && isCapturedVarForLit(base.root, lit) {
							writtenKey, hasConstKey := constantIndexKey(info, ul.Index)
							constIdx, hasConstIdx := nonNegIntConst(info, ul.Index)
							if isInlineSlice {
								hasConstKey = false
							}
							rhsLocalNilEv := false
							if rhsExpr != nil && !rhsNil && !rhsNonNil {
								snap := evalAssignRHSFact(ctx, preClosureFacts, rhsExpr)
								rhsLocalNilEv = !isProvenNonNil(snap) && snap.localNilEvidence
							}
							isAssignOp := x.Tok == token.ASSIGN || x.Tok == token.DEFINE
							invalidateIndexedSiblingsOptsMode(ctx, enclosingFacts, base, writtenKey, hasConstKey, -1, false, rhsNonNil, rhsNonNil, rhsNil, rhsLocalNilEv, isInlineSlice, false, isAssignOp, false)
							// Policy [R-COPY] trigger (e): record constant-index vs non-constant
							// element writes inside stored/go closures for deterministic
							// weak-update-only container updates:
							//   - constant-index xs[c] = rhs scopes downgrade strictly to slot c
							//     (leaving container-wide elemsZeroNilEvidence and sibling slots
							//     intact);
							//   - non-constant xs[j] = rhs (and derived alias[j] = rhs) performs
							//     whole-container downgradeLocalNil before re-unioning nil writes.
							if isAssignOp {
								exact, mayAlias := expandSliceStorageAliases(ctx.paths, preEq, preSliceBases, base, isInlineSlice)
								isMap := isMapType(base.typ)
								isNilOrNilEv := rhsNil || rhsLocalNilEv
								for _, c := range exact {
									cid := ctx.paths.intern(c)
									if cid == 0 {
										continue
									}
									w := closureContainerWrites[cid]
									w.isMap = isMap
									w.hasAnyWrite = true
									if !rhsNonNil {
										w.hasNonGuaranteedWrite = true
									}
									if !isMap {
										if hasConstIdx && !isInlineSlice {
											if isNilOrNilEv {
												w.constNilSlots = addUniqueInt64(w.constNilSlots, constIdx)
											} else {
												w.constNonNilSlots = addUniqueInt64(w.constNonNilSlots, constIdx)
												if !rhsNonNil {
													w.constUnprovenSlots = addUniqueInt64(w.constUnprovenSlots, constIdx)
												}
												if elemPath, ok := resolveGuardPath(info, ul); ok == pathOK && elemPath.root != nil {
													// Also cover live undemoted exact alias element paths.
													if rebased, ok := c.appendSuffix(elemPath, len(base.segs)); ok && rebased.depth <= maxTrackedPathDepth {
														w.constNonNilPaths = addUniquePath(w.constNonNilPaths, rebased)
													}
												}
											}
										} else {
											w.hasUnknownIndexWrite = true
											if isNilOrNilEv {
												w.hasWholeNilWrite = true
											} else {
												w.hasWholeNonNilWrite = true
											}
										}
									} else {
										w.hasUnknownIndexWrite = true
									}
									closureContainerWrites[cid] = w
								}
								for _, c := range mayAlias {
									cid := ctx.paths.intern(c)
									if cid == 0 {
										continue
									}
									w := closureContainerWrites[cid]
									w.isMap = isMap
									w.hasAnyWrite = true
									w.hasUnknownIndexWrite = true
									if !rhsNonNil {
										w.hasNonGuaranteedWrite = true
									}
									if !isMap {
										if hasConstIdx {
											// Policy [R-COPY] trigger (e): derivedBacking constant-index
											// alias[c] = rhs leaves parent elemInit* and elemSlot intact,
											// unioning only nil-evidence into overflow.
											if isNilOrNilEv {
												w.hasWholeNilWrite = true
											}
										} else if isNilOrNilEv {
											w.hasWholeNilWrite = true
										} else {
											w.hasWholeNonNilWrite = true
										}
									}
									closureContainerWrites[cid] = w
								}
							}
						}
					case *ast.StarExpr:
						invalidateStarWritePaths(ctx, enclosingFacts, ul, rhsExpr, rhsNonNil, rhsNil)
					}
				}
			case *ast.IncDecStmt:
				switch ux := unwrapParens(x.X).(type) {
				case *ast.Ident:
					if ux.Name != "_" {
						if v, ok := info.Uses[ux].(*types.Var); ok && isCapturedVarForLit(v, lit) {
							invalidateVarAndDerivedPaths(ctx, enclosingFacts, v)
						}
					}
				case *ast.SelectorExpr:
					if lp, st := decomposePath(info, ux); st == pathOK && isCapturedVarForLit(lp.root, lit) {
						recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, lp)
					}
					if selection, ok := info.Selections[ux]; ok && selection.Kind() == types.FieldVal {
						invalidateFieldAliases(ctx, enclosingFacts, ux, nil, false, false)
					}
				case *ast.IndexExpr:
					baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, ux.X)
					if lp, st := decomposePath(info, ux); st == pathOK && isCapturedVarForLit(lp.root, lit) {
						recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, lp)
					} else if base, bst := decomposePath(info, baseExpr); bst == pathOK && isCapturedVarForLit(base.root, lit) {
						recordValueStructDivergenceInFacts(ctx.paths, enclosingFacts, base)
					}
					if base, st := decomposePath(info, baseExpr); st == pathOK && isCapturedVarForLit(base.root, lit) {
						writtenKey, hasConstKey := constantIndexKey(info, ux.Index)
						if isInlineSlice {
							hasConstKey = false
						}
						invalidateIndexedSiblings(ctx, enclosingFacts, base, writtenKey, hasConstKey, false, false, isInlineSlice)
					}
				case *ast.StarExpr:
					invalidateStarWritePaths(ctx, enclosingFacts, ux, nil, false, false)
				}
			case *ast.RangeStmt:
				for _, l := range []ast.Expr{x.Key, x.Value} {
					if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
						if v, ok := info.Uses[id].(*types.Var); ok && isCapturedVarForLit(v, lit) {
							if isPtrOrMapType(v.Type()) {
								recordWrite(bareVarPath(v), false, false)
							} else {
								invalidateVarAndDerivedPaths(ctx, enclosingFacts, v)
							}
						}
					}
				}
			case *ast.UnaryExpr:
				switch x.Op {
				case token.AND:
					if gp, st := decomposePath(info, x.X); st == pathOK && isCapturedVarForLit(gp.root, lit) {
						downgradePathToUnknown(ctx, enclosingFacts, gp)
					}
				case token.ARROW:
					demoteFactsForNonTargetingOp(ctx, enclosingFacts)
				}
			case *ast.SendStmt:
				demoteFactsForNonTargetingOp(ctx, enclosingFacts)
			case *ast.SelectorExpr:
				if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, x); ok {
					addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
						return enclosingFacts[id].addrTargets
					})
					for _, tp := range addrTargets {
						if isCapturedVarForLit(tp.root, lit) {
							downgradePathToUnknown(ctx, enclosingFacts, tp)
						}
					}
					for _, sp := range subPathTargets {
						if isCapturedVarForLit(sp.root, lit) {
							downgradeSubPathNilEvidence(ctx, enclosingFacts, sp)
						}
					}
				}
			}
			return true
		})
	}

	for _, lit := range sortedLits {
		collect(lit)
	}

	// Apply joined write summaries deterministically: non-nil/unknown writes first,
	// then explicit-nil writes sorted shallowest-first so an explicit nil write in
	// any collected closure always wins regardless of closure order or map order.
	var nonNilIDs []pathID
	var explicitNilIDs []pathID
	for id, w := range writes {
		if w.hasExplicitNil {
			explicitNilIDs = append(explicitNilIDs, id)
		} else {
			nonNilIDs = append(nonNilIDs, id)
		}
	}
	slices.Sort(nonNilIDs)
	slices.SortFunc(explicitNilIDs, func(a, b pathID) int {
		ga := ctx.paths.get(a)
		gb := ctx.paths.get(b)
		if c := cmp.Compare(len(ga.segs), len(gb.segs)); c != 0 {
			return c
		}
		return cmp.Compare(a, b)
	})

	for _, id := range nonNilIDs {
		w := writes[id]
		gp := ctx.paths.get(id)
		switch {
		case w.hasUnknown:
			if len(gp.segs) == 0 {
				invalidateVarAndDerivedPaths(ctx, enclosingFacts, gp.root)
			} else {
				invalidateSubPaths(ctx, enclosingFacts, gp, true)
			}
		case w.hasNonNil:
			invalidateSubPaths(ctx, enclosingFacts, gp, false)
			unlinkEqAlias(enclosingFacts, id)
			clearBoolLinksMatching(enclosingFacts, func(link *boolGuardLink) bool {
				for _, rid := range link.referencedPaths {
					rp := ctx.paths.get(rid)
					if rp.hasPrefix(gp) || rp.usesIndexKeyPrefix(gp) {
						return true
					}
				}
				return len(gp.segs) == 0 && slices.Contains(link.referencedVars, gp.root)
			})
			pf := enclosingFacts[id]
			changed := false
			if hasPendingLinks(pf) {
				pf.fromErrVar = nil
				pf.fromAsTypeOk = nil
				pf.fromCommaOk = nil
				pf.boolLink = nil
				changed = true
			}
			if pf.hasAllElemsNonNil() || pf.initConstIndices != 0 || pf.softInitConstIndices != 0 || pf.overwrittenConstIndices != 0 || pf.elemsWrittenNilMask != 0 {
				pf.allElemsHardNonNil = false
				pf.allElemsSoftNonNil = false
				pf.initConstIndices = 0
				pf.softInitConstIndices = 0
				pf.overwrittenConstIndices = 0
				pf.foldWrittenNilMaskToOverflow()
				changed = true
			}
			if !isProvenNonNil(pf) && (pf.localNilEvidence || pf.knownNil) {
				pf.localNilEvidence = false
				pf.knownNil = false
				changed = true
			}
			if changed {
				if pf.isEmpty() {
					delete(enclosingFacts, id)
				} else {
					enclosingFacts[id] = pf
				}
			}
		}
	}
	// Apply Policy [R-COPY] trigger (e) deterministically across the closure group:
	//   - Weak-update ONLY (never adds to init/softInit/overwrittenConstIndices).
	//   - Constant-index xs[c] = rhs scopes downgrade strictly to slot c (preserving
	//     container-wide elemsZeroNilEvidence and sibling written-nil slots).
	//   - Non-constant xs[j] = rhs performs whole-container downgradeContainerLocalNil
	//     before re-unioning any nil / nil-evidence writes from the closure group.
	if len(closureContainerWrites) > 0 {
		explicitNilSet := make(map[pathID]bool, len(explicitNilIDs))
		for _, id := range explicitNilIDs {
			explicitNilSet[id] = true
		}
		containerIDs := make([]pathID, 0, len(closureContainerWrites))
		for cid := range closureContainerWrites {
			containerIDs = append(containerIDs, cid)
		}
		slices.Sort(containerIDs)
		for _, cid := range containerIDs {
			w := closureContainerWrites[cid]
			if !w.hasAnyWrite {
				continue
			}
			gp := ctx.paths.get(cid)
			pf, exists := enclosingFacts[cid]
			if !exists && !w.hasWholeNilWrite && len(w.constNilSlots) == 0 && len(w.constNonNilPaths) == 0 {
				continue
			}
			// Phase 1a/1b/2a weak-update container transfers.
			pf.hasZeroedSpareCap = false
			n, hasN := constContainerLen(gp, pf.knownLenPlusOne)
			if !w.isMap && !w.hasUnknownIndexWrite && !w.hasWholeNilWrite {
				if hasN {
					if fullMask, mok := fullConstIndexMask(n); mok {
						if pf.allElemsHardNonNil {
							pf.initConstIndices |= fullMask
							pf.softInitConstIndices |= fullMask
							pf.overwrittenConstIndices |= fullMask
						} else if pf.allElemsSoftNonNil {
							pf.softInitConstIndices |= fullMask
							pf.overwrittenConstIndices |= fullMask
						}
					}
				}
				pf.softInitConstIndices |= pf.initConstIndices
				var allWrittenBits, badSoftBits, nilBits uint64
				for _, c := range w.constNonNilSlots {
					if c >= 0 && c < maxZeroIndexedElems {
						allWrittenBits |= uint64(1) << uint(c)
					}
				}
				for _, c := range w.constUnprovenSlots {
					if c >= 0 && c < maxZeroIndexedElems {
						badSoftBits |= uint64(1) << uint(c)
					}
				}
				for _, c := range w.constNilSlots {
					if c >= 0 && c < maxZeroIndexedElems {
						bit := uint64(1) << uint(c)
						allWrittenBits |= bit
						badSoftBits |= bit
						nilBits |= bit
					}
				}
				if !w.hasNonGuaranteedWrite && len(w.constNilSlots) == 0 {
					if pf.allElemsHardNonNil {
						pf.allElemsSoftNonNil = true
					}
				} else {
					pf.allElemsSoftNonNil = false
				}
				pf.allElemsHardNonNil = false
				pf.initConstIndices &^= allWrittenBits
				pf.softInitConstIndices &^= badSoftBits
				if hasN {
					pf.overwrittenConstIndices &^= nilBits
				} else {
					pf.overwrittenConstIndices = 0
				}
			} else {
				pf.overwrittenConstIndices = 0
				if w.hasNonGuaranteedWrite || w.hasWholeNilWrite || len(w.constNilSlots) > 0 {
					pf.allElemsHardNonNil = false
					pf.allElemsSoftNonNil = false
					pf.initConstIndices = 0
					pf.softInitConstIndices = 0
				} else {
					if pf.allElemsHardNonNil {
						pf.allElemsHardNonNil = false
						pf.allElemsSoftNonNil = true
					}
					if !w.isMap {
						pf.softInitConstIndices |= pf.initConstIndices
						pf.initConstIndices = 0
					}
				}
			}
			// Phase 2 container & per-slot nil-evidence updates (non-map containers).
			if !w.isMap {
				if w.hasWholeNonNilWrite {
					pf.downgradeContainerLocalNil()
					// Downgrade tracked pre-existing nil elements strictly indexing gp.
					for eid, epf := range enclosingFacts {
						if explicitNilSet[eid] || (!epf.localNilEvidence && !epf.knownNil) {
							continue
						}
						egp := ctx.paths.get(eid)
						if egp.hasStrictPrefix(gp) && len(egp.segs) == len(gp.segs)+1 {
							nextSeg := egp.segs[len(gp.segs)]
							if nextSeg.kind == segIndexConst || nextSeg.kind == segIndexVar || nextSeg.kind == segIndexPath {
								epf.localNilEvidence = false
								epf.knownNil = false
								if epf.isEmpty() {
									delete(enclosingFacts, eid)
								} else {
									enclosingFacts[eid] = epf
								}
							}
						}
					}
				} else {
					// Constant-index writes only: preserve container-wide elemsZeroNilEvidence
					// and untouched sibling slots in elemsWrittenNilMask; scope downgrade
					// strictly to each written constant slot c not also written nil.
					for _, c := range w.constNonNilSlots {
						if slices.Contains(w.constNilSlots, c) {
							continue
						}
						if c >= 0 && c < maxWrittenNilMaskElems {
							pf.elemsWrittenNilMask &^= uint16(1) << uint(c)
						}
					}
					for _, ep := range w.constNonNilPaths {
						epID := ctx.paths.intern(ep)
						if epID == 0 || explicitNilSet[epID] {
							continue
						}
						if len(ep.segs) > 0 {
							if c, ok := segNonNegConstInt(ep.segs[len(ep.segs)-1]); ok && slices.Contains(w.constNilSlots, int64(c)) {
								continue
							}
						}
						epf := enclosingFacts[epID]
						if !isProvenNonNil(epf) {
							epf.zeroElemOverwritten = true
							epf.localNilEvidence = false
							epf.knownNil = false
							enclosingFacts[epID] = epf
						}
					}
				}
				// Re-union any nil / nil-evidence writes from the closure group.
				if w.hasWholeNilWrite {
					pf.elemsOverflowWrittenNil = true
					ctx.recordContainerNilWrite(cid)
				}
				for _, c := range w.constNilSlots {
					if hasN && n <= maxWrittenNilMaskElems && c >= 0 && c < maxWrittenNilMaskElems {
						pf.elemsWrittenNilMask |= uint16(1) << uint(c)
					} else {
						pf.elemsOverflowWrittenNil = true
					}
					ctx.recordContainerNilWrite(cid)
				}
			}
			if pf.isEmpty() {
				delete(enclosingFacts, cid)
			} else {
				enclosingFacts[cid] = pf
			}
		}
	}

	for _, id := range explicitNilIDs {
		gp := ctx.paths.get(id)
		if len(gp.segs) == 0 {
			invalidateVarAndDerivedPaths(ctx, enclosingFacts, gp.root)
		} else {
			invalidateSubPaths(ctx, enclosingFacts, gp, false)
		}
		resetFact(enclosingFacts, id, ptrFacts{localNilEvidence: true})
	}
}

func invalidateStrictSubPathsForVar(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	if v == nil {
		return
	}
	bare := bareVarPath(v)
	var toDelete []pathID
	for id := range facts {
		gp := ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			toDelete = append(toDelete, id)
		}
	}
	for _, id := range toDelete {
		deleteFact(facts, id)
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			rp := ctx.paths.get(rid)
			if rp.hasStrictPrefix(bare) || rp.usesIndexKeyPrefix(bare) {
				return true
			}
		}
		return false
	})
}

type callSiteKind uint8

const (
	callSiteNormal callSiteKind = iota
	callSiteDefer
	callSiteGo
)

// applySyncIIFEFacts evaluates a direct synchronous IIFE (`func(params){...}(args)`)
// against a clone of the current facts using CFG statement flow (keeping the
// active must-equal partition intact upon entry and seeding call-site parameters
// under [R-COPY]) and adopts the joined exit state back into facts for
// enclosing/captured paths (Policy [R-CLOSURE]).
func applySyncIIFEFacts(ctx *fileGuardCtx, lit *ast.FuncLit, args []ast.Expr, facts map[pathID]ptrFacts) {
	if lit == nil || lit.Body == nil || facts == nil || ctx.activeSyncIIFEs[lit] {
		return
	}
	ctx.activeSyncIIFEs[lit] = true
	defer delete(ctx.activeSyncIIFEs, lit)

	iifeFacts := maps.Clone(facts)
	seedDirectFuncLitParamFacts(ctx, lit, args, facts, iifeFacts, true)
	seedNamedResultNilEvidence(ctx, lit.Type, iifeFacts)

	savedScope := ctx.funcScope
	savedLoops := ctx.activeLoops
	savedBreaks := ctx.breakStack
	savedConts := ctx.continueStack
	savedFrames := ctx.enclosingFrames
	savedPrune := ctx.pruneGuard
	savedFactsOnly := ctx.factsOnly
	savedReturns := ctx.returnExitFacts
	savedDefers := ctx.iifeDeferCalls
	savedRecoverDefer := ctx.iifeHasRecoverDefer
	savedExplicitRecover := ctx.iifeHasExplicitRecover

	var returnExits []map[pathID]ptrFacts
	var deferCalls []*ast.CallExpr

	iifeScope := collectFuncScopeInfo(ctx.pkg.TypesInfo, ctx.file, lit, lit.Type, lit.Body, savedScope)
	ctx.funcScope = iifeScope
	ctx.activeLoops = make(map[ast.Node]bool)
	ctx.breakStack = nil
	ctx.continueStack = nil
	ctx.enclosingFrames = nil
	ctx.pruneGuard = nil
	ctx.factsOnly = true
	ctx.returnExitFacts = &returnExits
	ctx.iifeDeferCalls = &deferCalls
	ctx.iifeHasRecoverDefer = false
	ctx.iifeHasExplicitRecover = false

	fallthroughFacts, exited := scanStmtListGuards(ctx, lit.Body.List, iifeFacts)

	ctx.funcScope = savedScope
	ctx.activeLoops = savedLoops
	ctx.breakStack = savedBreaks
	ctx.continueStack = savedConts
	ctx.enclosingFrames = savedFrames
	ctx.pruneGuard = savedPrune
	ctx.factsOnly = savedFactsOnly
	ctx.returnExitFacts = savedReturns
	ctx.iifeDeferCalls = savedDefers
	ctx.iifeHasRecoverDefer = savedRecoverDefer
	ctx.iifeHasExplicitRecover = savedExplicitRecover

	exits := returnExits
	if !exited {
		exits = append(exits, fallthroughFacts)
	}
	if len(exits) == 0 {
		return
	}
	joined := exits[0]
	for _, next := range exits[1:] {
		joined = joinFacts(ctx.paths, joined, next)
	}
	for i := len(deferCalls) - 1; i >= 0; i-- {
		call := deferCalls[i]
		applyClosureCallsInExpr(ctx, joined, call, callSiteGo)
		invalidateAddrTakenVars(ctx, joined, call, addrEscapeNone)
		invalidateMapMutationCall(ctx, joined, call)
	}

	keepCapturedVar := func(v *types.Var) bool {
		return v != nil && isCapturedVarForLit(v, lit)
	}
	keepCapturedPath := func(id pathID) bool {
		gp := ctx.paths.get(id)
		return gp.root != nil && isCapturedVarForLit(gp.root, lit)
	}

	clear(facts)
	for id, pf := range joined {
		gp := ctx.paths.get(id)
		if gp.root != nil && isCapturedVarForLit(gp.root, lit) {
			if pf.boolLink != nil {
				pf.boolLink = filterBoolGuardLink(ctx.paths, pf.boolLink, keepCapturedPath, keepCapturedVar)
			}
			if len(pf.eqAliases) > 0 {
				var kept []pathID
				for _, peer := range pf.eqAliases {
					if peerGP := ctx.paths.get(peer); peerGP.root != nil && isCapturedVarForLit(peerGP.root, lit) {
						kept = append(kept, peer)
					}
				}
				pf.eqAliases = kept
				pf.eqDiverged = filterPeerDiverged(pf.eqDiverged, kept)
				pf.eqDemotion = filterPeerDemotion(pf.eqDemotion, kept)
			} else {
				pf.eqDiverged = nil
				pf.eqDemotion = nil
			}
			if len(pf.sliceBases) > 0 {
				var kept []pathID
				for _, bid := range pf.sliceBases {
					if keepCapturedPath(bid) {
						kept = append(kept, bid)
					}
				}
				pf.sliceBases = kept
			}
			if !pf.isEmpty() {
				facts[id] = pf
			}
		}
	}
}

// applyClosureCallsInExpr applies direct synchronous IIFE joined exit states
// (callSiteNormal) and coarse closure write summaries for stored closures,
// `go` closures (callSiteGo), and closures passed as call arguments.
func applyClosureCallsInExpr(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr, kind callSiteKind) {
	if expr == nil || facts == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	var topCall *ast.CallExpr
	if kind != callSiteNormal {
		topCall, _ = unwrapParens(expr).(*ast.CallExpr)
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if kind == callSiteDefer && x == topCall {
				if _, isLit := unwrapParens(x.Fun).(*ast.FuncLit); !isLit {
					applyClosureCallsInExpr(ctx, facts, x.Fun, callSiteNormal)
				}
				for _, arg := range x.Args {
					applyClosureCallsInExpr(ctx, facts, arg, callSiteNormal)
				}
				return false
			}
			applyClosureCallsInExpr(ctx, facts, x.Fun, callSiteNormal)
			for _, arg := range x.Args {
				applyClosureCallsInExpr(ctx, facts, arg, callSiteNormal)
			}
			fun := unwrapParens(x.Fun)
			if lit, ok := fun.(*ast.FuncLit); ok {
				if kind == callSiteGo && x == topCall {
					applyClosureWritesToEnclosingFacts(ctx, lit, facts)
				} else {
					applySyncIIFEFacts(ctx, lit, x.Args, facts)
				}
			} else if fp, st := decomposePath(info, fun); st == pathOK {
				cls, _, _ := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, fp)
				applyClosureGroupWritesToEnclosingFacts(ctx, cls, facts)
			}
			var argLits []*ast.FuncLit
			for _, arg := range x.Args {
				argLits = unionFuncLits(argLits, collectEscapingClosureLits(ctx, facts, arg))
			}
			applyClosureGroupWritesToEnclosingFacts(ctx, argLits, facts)
			return false
		}
		return true
	})
}

func collectEscapingClosureLits(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) []*ast.FuncLit {
	if expr == nil || facts == nil {
		return nil
	}
	info := ctx.pkg.TypesInfo
	var out []*ast.FuncLit
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			out = unionFuncLits(out, []*ast.FuncLit{x})
			return false
		case *ast.SelectorExpr:
			if sp, st := decomposePath(info, x); st == pathOK {
				cls, _, _ := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, sp)
				if len(cls) > 0 {
					out = unionFuncLits(out, cls)
					return false
				}
			}
		case *ast.IndexExpr:
			if sp, st := decomposePath(info, x); st == pathOK {
				cls, _, _ := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, sp)
				if len(cls) > 0 {
					out = unionFuncLits(out, cls)
					return false
				}
			}
		case *ast.Ident:
			if v, ok := info.ObjectOf(x).(*types.Var); ok {
				cls, _, _ := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, bareVarPath(v))
				out = unionFuncLits(out, cls)
			}
		}
		return true
	})
	return out
}

func applyEscapingClosureExpr(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	applyClosureGroupWritesToEnclosingFacts(ctx, collectEscapingClosureLits(ctx, facts, expr), facts)
}

// invalidateDeferSubExprs evaluates only nested calls and escaping sub-expressions
// inside a defer statement's Fun and Args (which execute immediately at the defer
// statement), without firing the deferred call itself.
func invalidateDeferSubExprs(ctx *fileGuardCtx, facts map[pathID]ptrFacts, call *ast.CallExpr) {
	if call == nil {
		return
	}
	applyClosureCallsInExpr(ctx, facts, call, callSiteDefer)
	if _, isLit := unwrapParens(call.Fun).(*ast.FuncLit); !isLit {
		invalidateAddrTakenVars(ctx, facts, call.Fun, addrEscapeNone)
	}
	for _, arg := range call.Args {
		invalidateAddrTakenVars(ctx, facts, arg, addrEscapeNone)
	}
}

func isPointerReceiverMethod(selection *types.Selection) bool {
	if selection == nil || selection.Kind() != types.MethodVal {
		return false
	}
	fn, ok := selection.Obj().(*types.Func)
	if !ok {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	return ok && sig.Recv() != nil && isPointerType(sig.Recv().Type())
}

// pointerReceiverMethodPath resolves a pointer-receiver MethodVal selector
// (`x.M` where M's receiver is `*R`), walking promoted fields via
// Selection.Index(). It returns:
//   - recvPath: the canonical path of the receiver (e.g., `q`, `cfg`, `s.Inner`)
//   - implicitAddr: true iff the resolved receiver value is non-pointer and
//     addressable (Go implicitly takes `&recvPath`, as in `cfg.Reset()`).
//   - ok: true iff expr is a pointer-receiver MethodVal on a stable path.
func pointerReceiverMethodPath(info *types.Info, expr ast.Expr) (guardPath, bool, bool) {
	sel, ok := unwrapParens(expr).(*ast.SelectorExpr)
	if !ok {
		return guardPath{}, false, false
	}
	selection, ok := info.Selections[sel]
	if !ok || selection.Kind() != types.MethodVal {
		return guardPath{}, false, false
	}
	fn, ok := selection.Obj().(*types.Func)
	if !ok {
		return guardPath{}, false, false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil || !isPointerType(sig.Recv().Type()) {
		return guardPath{}, false, false
	}
	base, status := decomposePath(info, sel.X)
	if status != pathOK {
		return guardPath{}, false, false
	}
	curPath := base
	curType := selection.Recv()
	indices := selection.Index()
	for _, idx := range indices[:len(indices)-1] {
		if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
			curType = ptr.Elem()
		}
		st, isStruct := curType.Underlying().(*types.Struct)
		if !isStruct || idx < 0 || idx >= st.NumFields() {
			return guardPath{}, false, false
		}
		fld := st.Field(idx)
		curPath = curPath.appendField(fld)
		curType = fld.Type()
	}
	if isPointerType(curType) {
		return curPath, false, true
	}
	if !isPointerType(selection.Recv()) {
		if tv, hasTV := info.Types[sel.X]; hasTV && !tv.Addressable() {
			return guardPath{}, false, false
		}
	}
	return curPath, true, true
}

// exprImplicitlyTakesAddr reports whether expr is a pointer-receiver method
// selector (`x.M` or `x.M()`) that implicitly takes the address of an
// addressable non-pointer value path (for example `(&cfg).Load()` or
// `reset := m.Reset`), returning that path.
func exprImplicitlyTakesAddr(info *types.Info, expr ast.Expr) (guardPath, bool) {
	gp, implicitAddr, ok := pointerReceiverMethodPath(info, expr)
	if !ok || !implicitAddr {
		return guardPath{}, false
	}
	return gp, true
}

// resolveMethodRecvTargets expands a pointer-receiver method's canonical
// receiver path through any recorded address aliases (e.g., `q := &cfg; q.Reset()`
// or promoted `q.InnerReset()`). It returns:
//   - addrTargets: storage paths whose address is passed to the method (must-facts
//     and nil-evidence on these paths and their sub-paths are downgraded to unknown).
//   - subPathTargets: pointer receiver paths whose strict sub-paths (`s.*`) have
//     local nil-evidence downgraded per Policy [R-DOWNGRADE] item 3.
func resolveMethodRecvTargets(
	paths *pathTable,
	recvPath guardPath,
	implicitAddr bool,
	lookupAddrs func(pathID) []pathID,
) (addrTargets []guardPath, subPathTargets []guardPath) {
	addAddr := func(gp guardPath) {
		if gp.root != nil && !containsGuardPath(addrTargets, gp) {
			addrTargets = append(addrTargets, gp)
		}
	}
	addSub := func(gp guardPath) {
		if gp.root != nil && !containsGuardPath(subPathTargets, gp) {
			subPathTargets = append(subPathTargets, gp)
		}
	}
	var resolvedRecvs []guardPath
	addResolved := func(gp guardPath) {
		if gp.root != nil && !containsGuardPath(resolvedRecvs, gp) {
			resolvedRecvs = append(resolvedRecvs, gp)
		}
	}
	addResolved(recvPath)

	if lookupAddrs != nil {
		prefixes := recvPath.prefixPaths()
		for _, pref := range prefixes {
			tids := lookupAddrs(paths.intern(pref))
			if len(tids) == 0 {
				continue
			}
			tailStart := len(pref.segs)
			if tailStart == len(recvPath.segs) {
				for _, tid := range tids {
					addAddr(paths.get(tid))
				}
				continue
			}
			for _, tid := range tids {
				baseTarget := paths.get(tid)
				rebased, ok := baseTarget.appendSuffix(recvPath, tailStart)
				if !ok {
					if implicitAddr {
						addAddr(baseTarget)
					} else {
						addSub(baseTarget)
					}
					continue
				}
				addResolved(rebased)
			}
		}
		if !implicitAddr {
			for _, rr := range slices.Clone(resolvedRecvs) {
				for _, tid := range lookupAddrs(paths.intern(rr)) {
					addAddr(paths.get(tid))
				}
			}
		}
	}

	for _, rr := range resolvedRecvs {
		if implicitAddr {
			addAddr(rr)
		} else {
			addSub(rr)
		}
	}
	return addrTargets, subPathTargets
}

func internGuardPaths(paths *pathTable, gps []guardPath) []pathID {
	if len(gps) == 0 {
		return nil
	}
	out := make([]pathID, 0, len(gps))
	for _, gp := range gps {
		if id := paths.intern(gp); id != 0 && !slices.Contains(out, id) {
			out = append(out, id)
		}
	}
	return out
}

// isErrorsAsTargetAddr reports whether arg is the exempted `&target` second
// argument of a stdlib `errors.As(err, &target)` call (Policy §3).
func isErrorsAsTargetAddr(info *types.Info, call *ast.CallExpr, arg ast.Expr) bool {
	if call == nil || len(call.Args) != 2 || arg == nil {
		return false
	}
	if unwrapParens(arg) != unwrapParens(call.Args[1]) {
		return false
	}
	return matchErrorsAsTarget(info, call) != nil
}

type addrEscapeKind uint8

const (
	addrEscapeNone    addrEscapeKind = iota // expression evaluation without escape (`q := &u`)
	addrEscapeStorage                       // storing `&u` into struct/composite/channel/slice/map (`h.Ptr = &u`, `Holder{Ptr: &u}`, `ch <- &u`)
	addrEscapeCall                          // passing `&u` or an address-holder into an opaque call (`mutate(&u)`, `use(h)`, `sink(Holder{Ptr: &u})`)
)

// invalidateAddrTakenVars applies address-taken invalidation and nil-evidence
// downgrade according to mode (docs/policy.md §3 & §4):
//   - Direct opaque calls (`addrEscapeCall`) downgrade `&x` and address-holders
//     to unknown (killing proven non-nil facts);
//   - Escape-by-storage (`addrEscapeStorage`) clears only knownNil and
//     localNilEvidence ([R-DOWNGRADE] item 5) while retaining proven non-nil
//     facts optimistically;
//   - Non-escaping evaluations (`addrEscapeNone`, e.g., `q := &u`) preserve
//     facts on `u` while descending into nested calls and composite literals.
//
// Exempts `&target` in `errors.As(err, &target)`.
func invalidateAddrTakenVars(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr, mode addrEscapeKind) {
	invalidateAddrTakenVarsWithSkip(ctx, facts, expr, mode, nil)
}

func invalidateAddrTakenVarsWithSkip(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	expr ast.Expr,
	mode addrEscapeKind,
	skipErrorsAs map[*ast.CallExpr]bool,
) {
	if expr == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	applyEscape := func(tp guardPath) {
		switch mode {
		case addrEscapeCall:
			downgradePathToUnknown(ctx, facts, tp)
		case addrEscapeStorage:
			downgradePathNilEvidenceOnly(ctx, facts, tp)
		}
	}
	applyEscapeUnderPath := func(sp guardPath) {
		if mode == addrEscapeNone {
			return
		}
		_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, sp)
		for _, tid := range heldAddrs {
			applyEscape(ctx.paths.get(tid))
		}
		for _, rid := range heldRecvs {
			downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
		}
	}
	switch e := unwrapParens(expr).(type) {
	case *ast.FuncLit:
		return
	case *ast.CallExpr:
		if isUnsafeCompileTimeCall(info, e) {
			return
		}
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() {
			for _, arg := range e.Args {
				invalidateAddrTakenVarsWithSkip(ctx, facts, arg, mode, skipErrorsAs)
			}
			return
		}
		if bName, isBuiltin := resolveBuiltinCallName(info, e); isBuiltin {
			switch bName {
			case "append":
				for i, arg := range e.Args {
					if i == 0 {
						invalidateAddrTakenVarsWithSkip(ctx, facts, arg, addrEscapeNone, skipErrorsAs)
					} else {
						invalidateAddrTakenVarsWithSkip(ctx, facts, arg, addrEscapeStorage, skipErrorsAs)
					}
				}
			default:
				for _, arg := range e.Args {
					invalidateAddrTakenVarsWithSkip(ctx, facts, arg, addrEscapeNone, skipErrorsAs)
				}
			}
			return
		}
		handledRecvExpr := false
		if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, e.Fun); ok {
			addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
				return facts[id].addrTargets
			})
			_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, recvPath)
			for _, tp := range addrTargets {
				downgradePathToUnknown(ctx, facts, tp)
			}
			for _, tid := range heldAddrs {
				downgradePathToUnknown(ctx, facts, ctx.paths.get(tid))
			}
			for _, sp := range subPathTargets {
				downgradeSubPathNilEvidence(ctx, facts, sp)
			}
			for _, rid := range heldRecvs {
				downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
			}
		} else if sel, isSel := unwrapParens(e.Fun).(*ast.SelectorExpr); isSel {
			if selection, hasSel := info.Selections[sel]; hasSel && selection.Kind() == types.MethodVal {
				if isPointerReceiverMethod(selection) {
					// Explicit address/converted pointer receiver such as `(&xs).M()` or `(*MySlice)(&xs).M()`.
					invalidateAddrTakenVarsWithSkip(ctx, facts, sel.X, addrEscapeCall, skipErrorsAs)
					clearCallArgContainerAllElems(ctx, facts, sel.X)
					handledRecvExpr = true
				} else {
					if recvBase, st := decomposePath(info, sel.X); st == pathOK {
						_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, recvBase)
						for _, tid := range heldAddrs {
							downgradePathToUnknown(ctx, facts, ctx.paths.get(tid))
						}
						for _, rid := range heldRecvs {
							downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
						}
					}
					if isSliceOrMapType(selection.Recv()) {
						// Opaque value-receiver container method (e.g. `reqs.Fill()`, `reqs.Sort()`, `m.Fill()`).
						clearCallArgContainerAllElems(ctx, facts, sel.X)
					}
				}
			}
		} else if fp, st := decomposePath(info, unwrapParens(e.Fun)); st == pathOK {
			_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, fp)
			for _, tid := range heldAddrs {
				downgradePathToUnknown(ctx, facts, ctx.paths.get(tid))
			}
			for _, rid := range heldRecvs {
				downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
			}
		}
		if !handledRecvExpr {
			invalidateAddrTakenVarsWithSkip(ctx, facts, e.Fun, addrEscapeNone, skipErrorsAs)
		}
		var directLit *ast.FuncLit
		isDirectSyncIIFE := false
		if lit, isLit := unwrapParens(e.Fun).(*ast.FuncLit); isLit && !e.Ellipsis.IsValid() {
			directLit = lit
			if ctx.funcScope != nil && hasSyncIIFE(ctx.funcScope, lit) {
				isDirectSyncIIFE = true
			}
		}
		for idx, arg := range e.Args {
			if isErrorsAsTargetAddr(info, e, arg) {
				if !skipErrorsAs[e] {
					if targetVar := matchErrorsAsTarget(info, e); targetVar != nil {
						unlinkEqAlias(facts, ctx.paths.bareVar(targetVar))
						clearPendingVarLinks(facts, targetVar)
						invalidateStrictSubPathsForVar(ctx, facts, targetVar)
						tid := ctx.paths.bareVar(targetVar)
						if pf, ok := facts[tid]; ok {
							pf.knownNil = false
							if isHardProvenNonNil(pf) {
								pf.softNonNil = true
							}
							if pf.isEmpty() {
								delete(facts, tid)
							} else {
								facts[tid] = pf
							}
						}
					}
				}
				continue
			}
			invalidateAddrTakenVarsWithSkip(ctx, facts, arg, addrEscapeCall, skipErrorsAs)
			if directLit == nil || !directLitArgSkipsCallerContainerClear(info, ctx.funcScope, directLit, e.Args, idx, arg, isDirectSyncIIFE) {
				clearCallArgContainerAllElems(ctx, facts, arg)
			}
		}
		if !isDirectSyncIIFE {
			demoteFactsForNonTargetingOp(ctx, facts)
		}
	case *ast.CompositeLit:
		eltMode := addrEscapeStorage
		if mode == addrEscapeCall {
			eltMode = addrEscapeCall
		}
		for _, elt := range e.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				invalidateAddrTakenVarsWithSkip(ctx, facts, kv.Key, addrEscapeNone, skipErrorsAs)
				invalidateAddrTakenVarsWithSkip(ctx, facts, kv.Value, eltMode, skipErrorsAs)
				if eltMode == addrEscapeCall {
					clearCallArgContainerAllElems(ctx, facts, kv.Value)
				} else if gp, st := resolveGuardPath(info, kv.Value); st == pathOK && !gp.isMap {
					downgradeSubPathNilEvidence(ctx, facts, gp)
				}
			} else {
				invalidateAddrTakenVarsWithSkip(ctx, facts, elt, eltMode, skipErrorsAs)
				if eltMode == addrEscapeCall {
					clearCallArgContainerAllElems(ctx, facts, elt)
				} else if gp, st := resolveGuardPath(info, elt); st == pathOK && !gp.isMap {
					downgradeSubPathNilEvidence(ctx, facts, gp)
				}
			}
		}
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if gp, st := decomposePath(info, e.X); st == pathOK {
				if mode != addrEscapeNone {
					_, heldAddrs, heldRecvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, gp)
					applyEscape(gp)
					for _, tid := range heldAddrs {
						applyEscape(ctx.paths.get(tid))
					}
					for _, rid := range heldRecvs {
						downgradeSubPathNilEvidence(ctx, facts, ctx.paths.get(rid))
					}
				}
				if idx, isIdx := unwrapParens(e.X).(*ast.IndexExpr); isIdx {
					invalidateAddrTakenVarsWithSkip(ctx, facts, idx.Index, addrEscapeNone, skipErrorsAs)
				}
				return
			}
			// Recurse into non-path operands such as &reqHolder{ptr: &req}.
			subMode := addrEscapeNone
			if mode == addrEscapeCall {
				subMode = addrEscapeCall
			}
			invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, subMode, skipErrorsAs)
			return
		}
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
		if e.Op == token.ARROW {
			demoteFactsForNonTargetingOp(ctx, facts)
		}
	case *ast.Ident:
		if mode != addrEscapeNone {
			if v, ok := info.ObjectOf(e).(*types.Var); ok {
				applyEscapeUnderPath(bareVarPath(v))
			}
		}
	case *ast.BinaryExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Y, addrEscapeNone, skipErrorsAs)
	case *ast.SelectorExpr:
		if mode != addrEscapeNone {
			if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, e); ok {
				addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
					return facts[id].addrTargets
				})
				for _, tp := range addrTargets {
					applyEscape(tp)
				}
				for _, sp := range subPathTargets {
					downgradeSubPathNilEvidence(ctx, facts, sp)
				}
			}
			if sp, st := decomposePath(info, e); st == pathOK {
				applyEscapeUnderPath(sp)
			}
		}
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
	case *ast.IndexExpr:
		if mode != addrEscapeNone {
			if sp, st := decomposePath(info, e); st == pathOK {
				applyEscapeUnderPath(sp)
			}
		}
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Index, addrEscapeNone, skipErrorsAs)
	case *ast.IndexListExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
		for _, idx := range e.Indices {
			invalidateAddrTakenVarsWithSkip(ctx, facts, idx, addrEscapeNone, skipErrorsAs)
		}
	case *ast.SliceExpr:
		if mode != addrEscapeNone {
			if sp, st := decomposePath(info, e.X); st == pathOK {
				applyEscapeUnderPath(sp)
			}
		}
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Low, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.High, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Max, addrEscapeNone, skipErrorsAs)
	case *ast.StarExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
	case *ast.TypeAssertExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.X, addrEscapeNone, skipErrorsAs)
	case *ast.KeyValueExpr:
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Key, addrEscapeNone, skipErrorsAs)
		invalidateAddrTakenVarsWithSkip(ctx, facts, e.Value, mode, skipErrorsAs)
	}
}

func clearCallArgContainerAllElems(ctx *fileGuardCtx, facts map[pathID]ptrFacts, arg ast.Expr) {
	if arg == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	if call, isConv := unwrapParens(arg).(*ast.CallExpr); isConv && len(call.Args) == 1 {
		if tv, isType := info.Types[call.Fun]; isType && tv.IsType() {
			clearCallArgContainerAllElems(ctx, facts, call.Args[0])
			return
		}
	}
	if lit, isLit := unwrapParens(arg).(*ast.CompositeLit); isLit {
		for _, elt := range lit.Elts {
			val := elt
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				val = kv.Value
			}
			clearCallArgContainerAllElems(ctx, facts, val)
		}
		return
	}
	if gp, st := resolveGuardPath(info, arg); st == pathOK {
		if gp.isMap {
			// Row 4b: opaque map args/methods (populate(m), m.Load()) can insert
			// nil entries and mutate map length -> clear both hard and soft allElems.
			applyContainerTargetingOp(ctx, facts, gp, true)
			clearContainerLocalFresh(ctx, facts, gp)
		} else if isArrayPointer(gp.typ) {
			// Row 4a: array-pointer args (`fill(p)` for `*[N]*T`) cannot change
			// compile-time length N -> demote hard -> soft and preserve soft.
			clearContainerLocalFresh(ctx, facts, gp)
			downgradeSliceCopyOrAppend(ctx, facts, gp)
		}
		downgradeSubPathNilEvidence(ctx, facts, gp)
		return
	}
	if baseExpr, isSliceExpr := unwrapSliceBaseExpr(info, arg); isSliceExpr {
		if sp, st := decomposePath(info, baseExpr); st == pathOK && (isSliceType(sp.typ) || isArrayOrArrayPtrType(sp.typ)) {
			// Row 4a: by-value slice/array-slice expr (`fill(xs[:])`, `fill(arr[:])`).
			clearContainerLocalFresh(ctx, facts, sp)
			downgradeSliceCopyOrAppend(ctx, facts, sp)
		}
		return
	}
	if sp, st := decomposePath(info, arg); st == pathOK {
		if isSliceType(sp.typ) {
			// Row 4a: by-value slice arg or value-receiver slice method (`fill(xs)`, `xs.Fill()`, `xs.Sort()`).
			clearContainerLocalFresh(ctx, facts, sp)
			downgradeSliceCopyOrAppend(ctx, facts, sp)
		} else if isStructType(sp.typ) {
			clearValueStructSharedSubPathsAllElemsNonNil(ctx, facts, sp)
		}
	}
}

func clearValueStructSharedSubPathsAllElemsNonNil(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	targets := []guardPath{target}
	for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(target)) {
		if mp := ctx.paths.get(mid); mp.root != nil && !containsGuardPath(targets, mp) {
			targets = append(targets, mp)
		}
	}
	matchesShared := func(gp guardPath) bool {
		for _, t := range targets {
			if gp.hasStrictPrefix(t) && (suffixCrossesPtrOrMap(gp, len(t.segs)) || isSliceOrMapType(gp.typ)) {
				return true
			}
		}
		return false
	}
	matchesRow4b := func(gp guardPath) bool {
		if isMapType(gp.typ) {
			return true
		}
		for _, t := range targets {
			if gp.hasStrictPrefix(t) && suffixCrossesPtrOrMap(gp, len(t.segs)) {
				return true
			}
		}
		return false
	}
	type containerOp struct {
		path      guardPath
		clearSoft bool
	}
	var toApplyContainers []containerOp
	for id, pf := range facts {
		if !pf.hasAllElemsNonNil() && !pf.elemsZeroNilEvidence && !pf.hasElemsWrittenNilEvidence() && !pf.hasZeroedSpareCap && !pf.zeroElemOverwritten && !pf.knownNil && !pf.localNilEvidence && !pf.localFreshContainer && pf.knownLenPlusOne == 0 && pf.initConstIndices == 0 && pf.softInitConstIndices == 0 && pf.overwrittenConstIndices == 0 && !isHardProvenNonNil(pf) {
			continue
		}
		gp := ctx.paths.get(id)
		if !matchesShared(gp) {
			continue
		}
		isRow4b := matchesRow4b(gp)
		if (isSliceOrMapType(gp.typ) || isArrayType(gp.typ)) && (pf.hasAllElemsNonNil() || pf.elemsZeroNilEvidence || pf.hasElemsWrittenNilEvidence() || pf.hasZeroedSpareCap || pf.localFreshContainer || pf.knownLenPlusOne != 0 || pf.initConstIndices != 0 || pf.softInitConstIndices != 0 || pf.overwrittenConstIndices != 0) {
			toApplyContainers = append(toApplyContainers, containerOp{path: gp, clearSoft: isRow4b})
		}
		applyContainerTargetingTransfer(ctx.funcScope, gp, &pf, isRow4b, false, true)
		pf.zeroElemOverwritten = false
		pf.localFreshContainer = false
		if gp.depth > 0 {
			pf.knownNil = false
			pf.localNilEvidence = false
			if isHardProvenNonNil(pf) {
				pf.softNonNil = true
			}
		}
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
	for _, c := range toApplyContainers {
		applyContainerTargetingOp(ctx, facts, c.path, c.clearSoft)
		clearContainerLocalFresh(ctx, facts, c.path)
	}
	demoteLinksTargetingPred(ctx, facts, matchesShared)
}

func isConcreteChanOrFuncType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Chan, *types.Signature:
		return true
	}
	return false
}

func isChanOrFuncType(t types.Type) bool {
	if isConcreteChanOrFuncType(t) {
		return true
	}
	if tp, ok := types.Unalias(t).(*types.TypeParam); ok {
		return constraintMatchesType(tp.Constraint(), isConcreteChanOrFuncType)
	}
	return false
}

func isConcreteFuncIterType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

func isFuncIterType(t types.Type) bool {
	if isConcreteFuncIterType(t) {
		return true
	}
	if tp, ok := types.Unalias(t).(*types.TypeParam); ok {
		return constraintMatchesType(tp.Constraint(), isConcreteFuncIterType)
	}
	return false
}

func isChanOrFuncRange(info *types.Info, s *ast.RangeStmt) bool {
	if info == nil || s == nil || s.X == nil {
		return false
	}
	return isChanOrFuncType(info.TypeOf(s.X))
}

func isFuncIterRange(info *types.Info, s *ast.RangeStmt) bool {
	if info == nil || s == nil || s.X == nil {
		return false
	}
	return isFuncIterType(info.TypeOf(s.X))
}

func hasAddrTakenPrefix(scope *funcScopeInfo, gp guardPath) bool {
	if gp.root == nil {
		return false
	}
	for sc := scope; sc != nil; sc = sc.parent {
		if sc.addrTakenExact[gp.root] {
			return true
		}
		if len(gp.segs) == 0 {
			if sc.addrTaken[gp.root] {
				return true
			}
		} else {
			for _, ap := range sc.addrTakenFieldPaths[gp.root] {
				if gp.hasPrefix(ap) || ap.hasPrefix(gp) {
					return true
				}
			}
		}
		if sc.lit != nil && !isCapturedVarForLit(gp.root, sc.lit) {
			break
		}
	}
	return false
}

func isVarElemAliased(scope *funcScopeInfo, v *types.Var) bool {
	if v == nil {
		return false
	}
	for sc := scope; sc != nil; sc = sc.parent {
		if sc.elemAliased[v] {
			return true
		}
		if sc.lit != nil && !isCapturedVarForLit(v, sc.lit) {
			break
		}
	}
	return false
}

func isContainerEscapedInScope(scope *funcScopeInfo, v *types.Var) bool {
	if v == nil {
		return false
	}
	for sc := scope; sc != nil; sc = sc.parent {
		if sc.escapedContainers[v] {
			return true
		}
		if sc.lit != nil && !isCapturedVarForLit(v, sc.lit) {
			break
		}
	}
	return false
}

func isPhase0FreshLocalContainer(scope *funcScopeInfo, v *types.Var) bool {
	if v == nil || isPackageScopeVar(v) || (!isSliceType(v.Type()) && !isMapType(v.Type())) {
		return false
	}
	if isContainerEscapedInScope(scope, v) || isVarElemAliased(scope, v) || hasClosureWriteInScope(scope, v) {
		return false
	}
	for sc := scope; sc != nil; sc = sc.parent {
		if sc.phase0FreshContainers[v] {
			return true
		}
		if sc.lit != nil && !isCapturedVarForLit(v, sc.lit) {
			break
		}
	}
	return false
}

func isIndexSegUnescapedInScope(scope *funcScopeInfo, pkgNonNilVars map[*types.Var]string, seg pathSeg) bool {
	switch seg.kind {
	case segIndexConst:
		return true
	case segIndexVar:
		return seg.indexVar != nil && isUnescapedLocalStorageInScope(scope, pkgNonNilVars, bareVarPath(seg.indexVar))
	case segIndexPath:
		return seg.indexVar != nil && isUnescapedLocalStorageInScope(scope, pkgNonNilVars, buildFieldGuardPath(seg.indexVar, seg.indexFields))
	default:
		return false
	}
}

func isPhase0FreshContainerElemPath(scope *funcScopeInfo, pkgNonNilVars map[*types.Var]string, gp guardPath) bool {
	if gp.root == nil || gp.root.Type() == nil || len(gp.segs) == 0 {
		return false
	}
	if !isPhase0FreshLocalContainer(scope, gp.root) || hasAddrTakenPrefix(scope, gp) {
		return false
	}
	seg0 := gp.segs[0]
	if seg0.kind != segIndexConst && seg0.kind != segIndexVar && seg0.kind != segIndexPath {
		return false
	}
	if !isIndexSegUnescapedInScope(scope, pkgNonNilVars, seg0) {
		return false
	}
	if len(gp.segs) == 1 {
		return true
	}
	curType := gp.segTypes[0]
	for i := 1; i < len(gp.segs); i++ {
		if curType == nil {
			return false
		}
		seg := gp.segs[i]
		switch seg.kind {
		case segField:
			if _, isStruct := curType.Underlying().(*types.Struct); !isStruct {
				return false
			}
		case segIndexConst, segIndexVar, segIndexPath:
			if seg.isMapIndex {
				return false
			}
			if _, isArr := curType.Underlying().(*types.Array); !isArr {
				return false
			}
			if !isIndexSegUnescapedInScope(scope, pkgNonNilVars, seg) {
				return false
			}
		default:
			return false
		}
		if i < len(gp.segs)-1 {
			curType = gp.segTypes[i]
		}
	}
	return true
}

// isUnescapedLocalStorageInScope implements Policy [R-COND]'s
// isUnescapedLocalStorage(P) predicate:
//   - (e) unexported package var with guaranteed non-nil initializer (no nilable write or &v);
//   - (a) unescaped, non-closure-mutated bare local variable;
//   - (b) direct value-struct field chain (`cfg.DB`, `cfg.Inner.DB`) on unescaped local struct
//     with no address-taken prefix along the chain;
//   - (c) element (`arr[i]`, `xs[i]`, `m[k]`, or direct value-struct/array chain thereof) of an
//     unescaped, non-element-aliased, non-closure-mutated local value array or phase0FreshLocal
//     slice/map, with unescaped index/key expression.
func isUnescapedLocalStorageInScope(scope *funcScopeInfo, pkgNonNilVars map[*types.Var]string, gp guardPath) bool {
	if gp.root == nil {
		return false
	}
	if len(gp.segs) == 0 && pkgNonNilVars[gp.root] != "" {
		return true
	}
	if isPackageScopeVar(gp.root) {
		return false
	}
	if hasClosureWriteInScope(scope, gp.root) {
		return false
	}
	if len(gp.segs) == 0 {
		if isSliceType(gp.typ) || isArrayType(gp.typ) {
			return !hasAddrTakenPrefix(scope, gp) && !isContainerEscapedInScope(scope, gp.root)
		}
		return !hasAddrTakenPrefix(scope, gp)
	}
	if isDirectValueStructPrefix(gp, len(gp.segs)) {
		if isSliceType(gp.typ) || isArrayType(gp.typ) {
			return !hasAddrTakenPrefix(scope, gp) && !isContainerEscapedInScope(scope, gp.root)
		}
		return !hasAddrTakenPrefix(scope, gp)
	}
	if isDirectValueArrayOrStructElemPath(gp) {
		if isVarElemAliased(scope, gp.root) || hasAddrTakenPrefix(scope, gp) || isContainerEscapedInScope(scope, gp.root) {
			return false
		}
		for _, seg := range gp.segs {
			if (seg.kind == segIndexVar || seg.kind == segIndexPath) && !isIndexSegUnescapedInScope(scope, pkgNonNilVars, seg) {
				return false
			}
		}
		return true
	}
	if isPhase0FreshContainerElemPath(scope, pkgNonNilVars, gp) {
		return true
	}
	return false
}

func isUnescapedLocalStorage(ctx *fileGuardCtx, gp guardPath) bool {
	if ctx == nil {
		return false
	}
	return isUnescapedLocalStorageInScope(ctx.funcScope, ctx.pkgNonNilVars, gp)
}

// isUnescapedLocalHeaderInScope reports whether gp's container header itself
// (the slice descriptor `(ptr, len, cap)` or value-array storage) lives on
// unescaped local stack memory — NOT address-taken (`&xs`) and NOT mutated by
// a closure — independent of whether the backing array escaped via reslicing
// (`ys := xs[:1]`) or passing `xs` by value to `sink(xs)`.
//
// Map lengths live on the heap (`hmap`) and can be mutated by `sink(m)`, so
// map headers return false here and rely on isContainerUnescapedLocalStorage.
func isUnescapedLocalHeaderInScope(scope *funcScopeInfo, gp guardPath) bool {
	if gp.root == nil || isPackageScopeVar(gp.root) || isMapType(gp.typ) {
		return false
	}
	if hasClosureWriteInScope(scope, gp.root) {
		return false
	}
	if len(gp.segs) == 0 || isDirectValueStructPrefix(gp, len(gp.segs)) {
		return !hasAddrTakenPrefix(scope, gp)
	}
	return false
}

func isContainerUnescapedLocalStorageInFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, id pathID, gp guardPath) bool {
	if !isUnescapedLocalStorage(ctx, gp) || isContainerEscapedInScope(ctx.funcScope, gp.root) {
		return false
	}
	if isArrayType(gp.typ) {
		return !isVarElemAliased(ctx.funcScope, gp.root)
	}
	pf := facts[id]
	if !pf.localFreshContainer {
		return false
	}
	for _, aliasID := range pf.eqAliases {
		agp := ctx.paths.get(aliasID)
		if !isUnescapedLocalStorage(ctx, agp) || isContainerEscapedInScope(ctx.funcScope, agp.root) {
			return false
		}
		if isSliceOrMapType(agp.typ) && !facts[aliasID].localFreshContainer {
			return false
		}
	}
	for _, baseID := range pf.sliceBases {
		bgp := ctx.paths.get(baseID)
		if !isUnescapedLocalStorage(ctx, bgp) || isContainerEscapedInScope(ctx.funcScope, bgp.root) {
			return false
		}
		if isArrayType(bgp.typ) && isVarElemAliased(ctx.funcScope, bgp.root) {
			return false
		}
		if isSliceOrMapType(bgp.typ) && !facts[baseID].localFreshContainer {
			return false
		}
	}
	return true
}

// demoteFactsForNonTargetingOp applies Policy [R-COND]/[R-COPY]'s
// NonTargetingOps demotion:
//   - On paths where !isUnescapedLocalStorage(P), kill knownNil, demote
//     hardProvenNonNil -> optimistic softNonNil, demote allElemsHardNonNil ->
//     allElemsSoftNonNil (preserving optimistic non-nil), and clear knownLen /
//     constant-index masks.
//   - On containers where !isContainerUnescapedLocalStorage(P), demote
//     allElemsHardNonNil -> allElemsSoftNonNil and clear knownLen / masks.
//   - On every surviving must-equal link (a, b) or boolGuardLink referencing a
//     path where !isUnescapedLocalStorage, map {U} -> {NT}.
func demoteFactsForNonTargetingOp(ctx *fileGuardCtx, facts map[pathID]ptrFacts) {
	type pairDemote struct {
		a, b pathID
		d    linkDemotion
	}
	var linkUpdates []pairDemote
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		unescaped := isUnescapedLocalStorage(ctx, gp)
		containerUnescaped := unescaped && isContainerUnescapedLocalStorageInFacts(ctx, facts, id, gp)
		changed := false
		if !unescaped {
			if pf.knownNil {
				pf.knownNil = false
				changed = true
			}
			if isHardProvenNonNil(pf) {
				pf.softNonNil = true
				changed = true
			}
		}
		if applyNonTargetingContainerDemotion(ctx.funcScope, gp, containerUnescaped, &pf) {
			changed = true
		}
		if pf.boolLink != nil {
			touchesNonLocal := false
			for _, rid := range pf.boolLink.referencedPaths {
				if !isUnescapedLocalStorage(ctx, ctx.paths.get(rid)) {
					touchesNonLocal = true
					break
				}
			}
			if touchesNonLocal {
				nextLink := pf.boolLink.withDemotion(pf.boolLink.effectiveDemotion().mapNonTargeting())
				if nextLink != pf.boolLink {
					pf.boolLink = nextLink
					changed = true
				}
			}
		}
		if len(pf.eqAliases) > 0 {
			for _, peer := range pf.eqAliases {
				if id < peer && (!unescaped || !isUnescapedLocalStorage(ctx, ctx.paths.get(peer))) {
					nextD := lookupPeerDemotion(pf.eqDemotion, peer).mapNonTargeting()
					if nextD != lookupPeerDemotion(pf.eqDemotion, peer) {
						linkUpdates = append(linkUpdates, pairDemote{a: id, b: peer, d: nextD})
					}
				}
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
	for _, lu := range linkUpdates {
		setFactPairDemotion(facts, lu.a, lu.b, lu.d)
	}
}

// downgradePathNilEvidenceOnly clears only knownNil and localNilEvidence (and
// slice elemsZeroNilEvidence) on target and its strict sub-paths, demoting any
// hardProvenNonNil fact to optimistic softNonNil and surviving links to {T}
// ([R-DOWNGRADE] item 5, [R-COND]).
func materializeZeroElemOverwrittenOnTargets(ctx *fileGuardCtx, facts map[pathID]ptrFacts, targets []guardPath) {
	for _, tp := range targets {
		if tp.depth > maxTrackedPathDepth || !isPtrOrMapType(tp.typ) || tp.isMapLookup() {
			continue
		}
		if !hasElemsZeroNilPrefix(ctx, tp, facts) {
			continue
		}
		tid := ctx.paths.intern(tp)
		if tid == 0 {
			continue
		}
		pf := facts[tid]
		if !isProvenNonNil(pf) && !pf.localNilEvidence && !pf.knownNil {
			pf.zeroElemOverwritten = true
			facts[tid] = pf
		}
	}
}

func downgradePathNilEvidenceOnly(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	preEq := eqPartitionFromFacts(facts)
	targets := expandStorageWriteTargets(ctx.paths, preEq, target)
	for id, pf := range facts {
		if !pf.localNilEvidence && !pf.knownNil && !pf.elemsZeroNilEvidence && !pf.hasElemsWrittenNilEvidence() && !pf.zeroElemOverwritten && !pf.localFreshContainer && !isHardProvenNonNil(pf) {
			continue
		}
		if !pathInvalidatedByWriteTargets(ctx.paths.get(id), targets) {
			continue
		}
		pf.localNilEvidence = false
		pf.knownNil = false
		pf.downgradeContainerLocalNil()
		pf.zeroElemOverwritten = false
		pf.localFreshContainer = false
		if isHardProvenNonNil(pf) {
			pf.softNonNil = true
		}
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
	for _, tp := range targets {
		if len(tp.segs) > 0 {
			last := tp.segs[len(tp.segs)-1]
			if constIdx, hasConst := segNonNegConstInt(last); hasConst {
				if parent, ok := tp.parentPath(); ok && !isMapType(parent.typ) {
					clearContainerConstSlotOnExact(ctx, facts, parent, constIdx, false)
				}
			}
		}
	}
	materializeZeroElemOverwrittenOnTargets(ctx, facts, targets)
	demoteLinksTargetingPred(ctx, facts, func(gp guardPath) bool {
		return pathInvalidatedByWriteTargets(gp, targets)
	})
}

func downgradePathToUnknown(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	preEq := eqPartitionFromFacts(facts)
	recordValueStructDivergenceInFacts(ctx.paths, facts, target)
	targets := expandStorageWriteTargets(ctx.paths, preEq, target)
	var toDelete []pathID
	for id := range facts {
		if pathInvalidatedByWriteTargets(ctx.paths.get(id), targets) {
			toDelete = append(toDelete, id)
		}
	}
	for _, id := range toDelete {
		deleteFact(facts, id)
	}
	clearAllElemsNonNilOnPrefixes(ctx, facts, targets)
	materializeZeroElemOverwrittenOnTargets(ctx, facts, targets)
	for _, tp := range targets {
		if len(tp.segs) == 0 {
			clearPendingVarLinks(facts, tp.root)
		}
	}
	clearBoolLinksMatching(facts, func(link *boolGuardLink) bool {
		for _, rid := range link.referencedPaths {
			if pathInvalidatedByWriteTargets(ctx.paths.get(rid), targets) {
				return true
			}
		}
		return false
	})
}

func downgradeSubPathNilEvidence(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	targets := []guardPath{target}
	for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(target)) {
		if mp := ctx.paths.get(mid); mp.root != nil && !containsGuardPath(targets, mp) {
			targets = append(targets, mp)
		}
	}
	hasTargetPrefix := func(gp guardPath) bool {
		for _, t := range targets {
			if gp.hasStrictPrefix(t) {
				return true
			}
		}
		return false
	}
	var containerSubPaths []guardPath
	for id, pf := range facts {
		if !pf.localNilEvidence && !pf.knownNil && !pf.hasAllElemsNonNil() && !pf.elemsZeroNilEvidence && !pf.hasElemsWrittenNilEvidence() && !pf.hasZeroedSpareCap && !pf.zeroElemOverwritten && !pf.localFreshContainer && pf.knownLenPlusOne == 0 && pf.initConstIndices == 0 && pf.softInitConstIndices == 0 && pf.overwrittenConstIndices == 0 && !isHardProvenNonNil(pf) {
			continue
		}
		gp := ctx.paths.get(id)
		if !hasTargetPrefix(gp) {
			continue
		}
		if (pf.hasAllElemsNonNil() || pf.elemsZeroNilEvidence || pf.hasElemsWrittenNilEvidence() || pf.hasZeroedSpareCap || pf.localFreshContainer || pf.knownLenPlusOne != 0 || pf.initConstIndices != 0 || pf.softInitConstIndices != 0 || pf.overwrittenConstIndices != 0) && (isSliceOrMapType(gp.typ) || isArrayType(gp.typ)) {
			containerSubPaths = append(containerSubPaths, gp)
		}
		pf.localNilEvidence = false
		pf.knownNil = false
		// Row 4b: header-reaching pointer/field ops (`s.load()`, `json.Unmarshal(b, s)`)
		// can replace slice headers, mutate maps, or overwrite array elements -> clear
		// BOTH allElemsHardNonNil and allElemsSoftNonNil (keeping compile-time N for [N]*T)
		// and apply Trigger (c) downgradeContainerLocalNil.
		applyContainerTargetingTransfer(ctx.funcScope, gp, &pf, true, false, true)
		pf.zeroElemOverwritten = false
		pf.localFreshContainer = false
		if isHardProvenNonNil(pf) {
			pf.softNonNil = true
		}
		if pf.isEmpty() {
			delete(facts, id)
		} else {
			facts[id] = pf
		}
	}
	for _, cp := range containerSubPaths {
		applyContainerTargetingOp(ctx, facts, cp, true)
		clearContainerLocalFresh(ctx, facts, cp)
	}
	demoteLinksTargetingPred(ctx, facts, hasTargetPrefix)
}

func markPathDereferenced(ctx *fileGuardCtx, facts map[pathID]ptrFacts, gp guardPath, pos token.Pos) {
	if gp.root == nil || gp.depth > maxTrackedPathDepth {
		return
	}
	if ctx.isPosNoLintSuppressed(pos) {
		return
	}
	id := ctx.paths.intern(gp)
	for _, aliasID := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, id) {
		pf := facts[aliasID]
		pf.dereferenced = true
		pf.knownNil = false
		facts[aliasID] = pf
	}
}

type chainDerefStep struct {
	path      guardPath
	pos       token.Pos
	panicking bool
}

// collectDerefChain decomposes a postfix/deref chain (SelectorExpr, StarExpr,
// IndexExpr, SliceExpr, ParenExpr) into:
//   - baseExpr: the innermost non-chain expression (e.g., a CallExpr or Ident);
//   - sideExprs: side expressions along the chain (Index, Low/High/Max) left-to-right;
//   - steps: dereference and method-call steps strictly ordered innermost-first.
func collectDerefChain(
	info *types.Info,
	expr ast.Expr,
	isCalled bool,
) (baseExpr ast.Expr, sideExprs []ast.Expr, steps []chainDerefStep) {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.SelectorExpr:
		baseExpr, sideExprs, steps = collectDerefChain(info, e.X, false)
		for _, ev := range selectorDerefs(info, e, isCalled) {
			steps = append(steps, chainDerefStep{
				path:      ev.path,
				pos:       e.Pos(),
				panicking: ev.panicking,
			})
		}
		return baseExpr, sideExprs, steps
	case *ast.StarExpr:
		baseExpr, sideExprs, steps = collectDerefChain(info, e.X, false)
		if gp, st := resolveGuardPath(info, e.X); st == pathOK && !gp.isMap {
			steps = append(steps, chainDerefStep{
				path:      gp,
				pos:       e.Pos(),
				panicking: true,
			})
		}
		return baseExpr, sideExprs, steps
	case *ast.IndexExpr:
		baseExpr, sideExprs, steps = collectDerefChain(info, e.X, false)
		if e.Index != nil {
			sideExprs = append(sideExprs, e.Index)
		}
		if gp, st := resolveGuardPath(info, e.X); st == pathOK && isArrayPointer(gp.typ) {
			steps = append(steps, chainDerefStep{
				path:      gp,
				pos:       e.Pos(),
				panicking: true,
			})
		}
		return baseExpr, sideExprs, steps
	case *ast.SliceExpr:
		baseExpr, sideExprs, steps = collectDerefChain(info, e.X, false)
		for _, bound := range []ast.Expr{e.Low, e.High, e.Max} {
			if bound != nil {
				sideExprs = append(sideExprs, bound)
			}
		}
		if gp, st := resolveGuardPath(info, e.X); st == pathOK && isArrayPointer(gp.typ) {
			steps = append(steps, chainDerefStep{
				path:      gp,
				pos:       e.Pos(),
				panicking: true,
			})
		}
		return baseExpr, sideExprs, steps
	default:
		return expr, nil, nil
	}
}

// recordUnconditionalDerefs marks pointer paths unconditionally dereferenced by
// a panicking operation in expr, processing each selector/deref chain strictly
// innermost-first per Policy §5 chain deduplication:
//   - Already-safe outer prefixes advance to the next segment;
//   - On the FIRST unproven pointer in a chain, mark ONLY that pointer as
//     dereferenced (if panicking and not nolint-suppressed) and stop — deeper
//     segments in the same chain are masked by §5 chain deduplication.
//   - Direct pointer-receiver method calls and method values do NOT set
//     dereferenced=true (Gate 4: no non-nil propagation), while value-receiver
//     methods and promoted outer pointer hops DO.
func recordUnconditionalDerefs(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	recordUnconditionalDerefsInner(ctx, facts, expr, false)
}

func recordUnconditionalDerefsInner(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr, isCalled bool) {
	if expr == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	switch e := unwrapParens(expr).(type) {
	case *ast.FuncLit:
		return
	case *ast.SelectorExpr, *ast.StarExpr, *ast.IndexExpr, *ast.SliceExpr:
		baseExpr, sideExprs, steps := collectDerefChain(info, e, isCalled)
		if baseExpr != nil {
			switch baseExpr.(type) {
			case *ast.Ident, *ast.BasicLit:
				// Leaf base expression cannot contain nested derefs.
			default:
				recordUnconditionalDerefsInner(ctx, facts, baseExpr, false)
			}
		}
		for _, side := range sideExprs {
			recordUnconditionalDerefsInner(ctx, facts, side, false)
		}
		for _, step := range steps {
			if isPathGuaranteedSafe(ctx, step.path, facts) {
				continue
			}
			if step.panicking {
				markPathDereferenced(ctx, facts, step.path, step.pos)
			}
			break
		}
	case *ast.CallExpr:
		if isUnsafeCompileTimeCall(info, e) || isNonPanickingLenCapCall(info, e) {
			return
		}
		recordUnconditionalDerefsInner(ctx, facts, e.Fun, true)
		for _, arg := range e.Args {
			recordUnconditionalDerefsInner(ctx, facts, arg, false)
		}
	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			recordUnconditionalDerefsInner(ctx, facts, e.X, false)
			return
		}
		recordUnconditionalDerefsInner(ctx, facts, e.X, false)
		recordUnconditionalDerefsInner(ctx, facts, e.Y, false)
	case *ast.UnaryExpr:
		recordUnconditionalDerefsInner(ctx, facts, e.X, false)
	case *ast.CompositeLit:
		for _, elt := range e.Elts {
			recordUnconditionalDerefsInner(ctx, facts, elt, false)
		}
	case *ast.KeyValueExpr:
		recordUnconditionalDerefsInner(ctx, facts, e.Key, false)
		recordUnconditionalDerefsInner(ctx, facts, e.Value, false)
	case *ast.TypeAssertExpr:
		recordUnconditionalDerefsInner(ctx, facts, e.X, false)
	case *ast.IndexListExpr:
		recordUnconditionalDerefsInner(ctx, facts, e.X, false)
	case *ast.Ellipsis:
		recordUnconditionalDerefsInner(ctx, facts, e.Elt, false)
	}
}
