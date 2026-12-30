package corpus

import (
	"cmp"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
)

func markCompositeLitAllElemsNonNil(
	info *types.Info,
	paths *pathTable,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	preNonNil map[pathID]bool,
	allElemsNonNil map[pathID]bool,
	knownSliceLen map[pathID]int,
	constInitElems map[pathID]uint64,
) {
	if lit == nil || (allElemsNonNil == nil && knownSliceLen == nil && constInitElems == nil) {
		return
	}
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return
	}
	elemNonNil := func(elemType types.Type, valExpr ast.Expr) bool {
		if isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != "" {
			return true
		}
		if preNonNil != nil {
			if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, valExpr)); st == pathOK && preNonNil[paths.intern(gp)] {
				return true
			}
		}
		return false
	}
	markNonLitNestedContainer := func(elemPath guardPath, elemType types.Type, valExpr ast.Expr) {
		if !isSliceOrMapType(elemType) && !isArrayOrArrayPtrType(elemType) {
			return
		}
		env := postContainerElemsEnv(info, paths, eqPartition{}, preNonNil, allElemsNonNil, knownSliceLen, constInitElems, nil, nil)
		ci := evalContainerElemsExpr(env, valExpr, elemType)
		if !ci.hasAllElemsNonNil() && ci.knownLenPlusOne == 0 && (ci.initConstIndices|ci.softInitConstIndices) == 0 {
			return
		}
		eid := paths.intern(elemPath)
		if allElemsNonNil != nil && ci.hasAllElemsNonNil() {
			allElemsNonNil[eid] = true
		}
		if knownSliceLen != nil && ci.knownLenPlusOne > 0 {
			knownSliceLen[eid] = ci.knownLenPlusOne - 1
		}
		if constInitElems != nil {
			if mask := ci.initConstIndices | ci.softInitConstIndices; mask != 0 {
				constInitElems[eid] = mask
			}
		}
	}
	switch u := contentType.Underlying().(type) {
	case *types.Struct:
		provided := make(map[*types.Var]ast.Expr, len(lit.Elts))
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					if fld, isVar := info.ObjectOf(keyID).(*types.Var); isVar {
						provided[fld] = kv.Value
					}
				}
			} else if i < u.NumFields() {
				provided[u.Field(i)] = elt
			}
		}
		for i := range u.NumFields() {
			fld := u.Field(i)
			fieldPath := basePath.appendField(fld)
			if fieldPath.depth > maxTrackedPathDepth {
				continue
			}
			valExpr, ok := provided[fld]
			if !ok {
				continue
			}
			if innerLit := extractCompositeLitForElem(info, fld.Type(), valExpr); innerLit != nil {
				markCompositeLitAllElemsNonNil(info, paths, fieldPath, innerLit, fld.Type(), preNonNil, allElemsNonNil, knownSliceLen, constInitElems)
			} else {
				markNonLitNestedContainer(fieldPath, fld.Type(), valExpr)
			}
		}

	case *types.Map:
		elemType := u.Elem()
		allNonNil := isPtrOrMapType(elemType)
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				allNonNil = false
				continue
			}
			if allNonNil && !elemNonNil(elemType, kv.Value) {
				allNonNil = false
			}
			if constKey, hasKey := constantIndexKey(info, kv.Key); hasKey {
				elemPath := basePath.appendConstIndex(constKey, elemType, true)
				if elemPath.depth <= maxTrackedPathDepth {
					if innerLit := extractCompositeLitForElem(info, elemType, kv.Value); innerLit != nil {
						markCompositeLitAllElemsNonNil(info, paths, elemPath, innerLit, elemType, preNonNil, allElemsNonNil, knownSliceLen, constInitElems)
					} else {
						markNonLitNestedContainer(elemPath, elemType, kv.Value)
					}
				}
			}
		}
		if basePath.depth <= maxTrackedPathDepth {
			id := paths.intern(basePath)
			if allElemsNonNil != nil && allNonNil {
				allElemsNonNil[id] = true
			}
			if knownSliceLen != nil && len(lit.Elts) == 0 {
				knownSliceLen[id] = 0
			}
		}

	case *types.Slice, *types.Array:
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		provided, keys, totalLen, hasOmitted, badKey := parseSeqCompositeLitElts(info, lit, fixedLen)
		allNonNil := !hasOmitted && isPtrOrMapType(elemType)
		var initMask uint64
		for _, idx := range keys {
			valExpr := provided[idx]
			okNonNil := isPtrOrMapType(elemType) && elemNonNil(elemType, valExpr)
			if !okNonNil {
				allNonNil = false
			} else if !badKey && idx >= 0 && idx < maxZeroIndexedElems {
				initMask |= uint64(1) << uint(idx)
			}
			key := formatConstantKey(constant.MakeInt64(idx))
			elemPath := basePath.appendConstIndex(key, elemType, false)
			if elemPath.depth <= maxTrackedPathDepth {
				if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
					markCompositeLitAllElemsNonNil(info, paths, elemPath, innerLit, elemType, preNonNil, allElemsNonNil, knownSliceLen, constInitElems)
				} else {
					markNonLitNestedContainer(elemPath, elemType, valExpr)
				}
			}
		}
		if basePath.depth <= maxTrackedPathDepth {
			id := paths.intern(basePath)
			if allElemsNonNil != nil && allNonNil {
				allElemsNonNil[id] = true
			}
			if knownSliceLen != nil && !badKey && totalLen >= 0 {
				knownSliceLen[id] = int(totalLen)
			}
			if constInitElems != nil && initMask != 0 {
				constInitElems[id] = initMask
			}
		}
	}
}

func markCompositeLitNonNilPaths(
	info *types.Info,
	paths *pathTable,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	nonNilPaths map[pathID]bool,
	allElemsNonNil map[pathID]bool,
) {
	if lit == nil {
		return
	}
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return
	}
	switch u := contentType.Underlying().(type) {
	case *types.Struct:
		provided := make(map[*types.Var]ast.Expr, len(lit.Elts))
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					if fld, isVar := info.ObjectOf(keyID).(*types.Var); isVar {
						provided[fld] = kv.Value
					}
				}
			} else if i < u.NumFields() {
				provided[u.Field(i)] = elt
			}
		}
		for i := range u.NumFields() {
			fld := u.Field(i)
			fieldPath := basePath.appendField(fld)
			if fieldPath.depth > maxTrackedPathDepth {
				continue
			}
			valExpr, isProvided := provided[fld]
			if !isProvided {
				continue
			}
			if isPtrOrMapType(fld.Type()) && guaranteedNonNilOrigin(info, valExpr) != "" {
				nonNilPaths[paths.intern(fieldPath)] = true
			}
			if innerLit := extractCompositeLitForElem(info, fld.Type(), valExpr); innerLit != nil {
				markCompositeLitNonNilPaths(info, paths, fieldPath, innerLit, fld.Type(), nonNilPaths, allElemsNonNil)
			}
		}

	case *types.Map:
		elemType := u.Elem()
		allNonNil := len(lit.Elts) > 0 && isPtrOrMapType(elemType)
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				allNonNil = false
				continue
			}
			eltNonNil := isElidedPtrCompositeLit(elemType, kv.Value) || guaranteedNonNilOrigin(info, kv.Value) != ""
			if !eltNonNil {
				allNonNil = false
			}
			if constKey, hasKey := constantIndexKey(info, kv.Key); hasKey {
				elemPath := basePath.appendConstIndex(constKey, elemType, true)
				if elemPath.depth <= maxTrackedPathDepth {
					if isPtrOrMapType(elemType) && eltNonNil {
						nonNilPaths[paths.intern(elemPath)] = true
					}
					if innerLit := extractCompositeLitForElem(info, elemType, kv.Value); innerLit != nil {
						markCompositeLitNonNilPaths(info, paths, elemPath, innerLit, elemType, nonNilPaths, allElemsNonNil)
					}
				}
			}
		}
		if allElemsNonNil != nil && allNonNil && basePath.depth <= maxTrackedPathDepth {
			allElemsNonNil[paths.intern(basePath)] = true
		}

	case *types.Slice, *types.Array:
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		provided, keys, _, hasOmitted, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
		allNonNil := !hasOmitted && len(provided) > 0 && isPtrOrMapType(elemType)
		for _, idx := range keys {
			valExpr := provided[idx]
			eltNonNil := isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != ""
			if !eltNonNil {
				allNonNil = false
			}
			key := formatConstantKey(constant.MakeInt64(idx))
			elemPath := basePath.appendConstIndex(key, elemType, false)
			if elemPath.depth <= maxTrackedPathDepth {
				if isPtrOrMapType(elemType) && eltNonNil {
					nonNilPaths[paths.intern(elemPath)] = true
				}
				if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
					markCompositeLitNonNilPaths(info, paths, elemPath, innerLit, elemType, nonNilPaths, allElemsNonNil)
				}
			}
		}
		if allElemsNonNil != nil && allNonNil && basePath.depth <= maxTrackedPathDepth {
			allElemsNonNil[paths.intern(basePath)] = true
		}
	}
}

func compositeLitPathGuaranteedNonNil(
	info *types.Info,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	target guardPath,
) bool {
	if lit == nil || !target.hasStrictPrefix(basePath) {
		return false
	}
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return false
	}
	nextSeg := target.segs[len(basePath.segs)]
	switch u := contentType.Underlying().(type) {
	case *types.Struct:
		if nextSeg.kind != segField || nextSeg.field == nil {
			return false
		}
		var valExpr ast.Expr
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					if fld, isVar := info.ObjectOf(keyID).(*types.Var); isVar && fld == nextSeg.field {
						valExpr = kv.Value
						break
					}
				}
			} else if i < u.NumFields() && u.Field(i) == nextSeg.field {
				valExpr = elt
				break
			}
		}
		if valExpr == nil {
			return false
		}
		fieldPath := basePath.appendField(nextSeg.field)
		if len(fieldPath.segs) == len(target.segs) {
			return guaranteedNonNilOrigin(info, valExpr) != ""
		}
		if innerLit := extractCompositeLitForElem(info, nextSeg.field.Type(), valExpr); innerLit != nil {
			return compositeLitPathGuaranteedNonNil(info, fieldPath, innerLit, nextSeg.field.Type(), target)
		}
		return false

	case *types.Map:
		if nextSeg.kind != segIndexConst {
			return false
		}
		elemType := u.Elem()
		var valExpr ast.Expr
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				continue
			}
			if key, ok := constantIndexKey(info, kv.Key); ok && key == nextSeg.indexKey {
				valExpr = kv.Value
				break
			}
		}
		if valExpr == nil {
			return false
		}
		elemPath := basePath.appendConstIndex(nextSeg.indexKey, elemType, true)
		if len(elemPath.segs) == len(target.segs) {
			return isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != ""
		}
		if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
			return compositeLitPathGuaranteedNonNil(info, elemPath, innerLit, elemType, target)
		}
		return false

	case *types.Slice, *types.Array:
		if nextSeg.kind != segIndexConst {
			return false
		}
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		provided, _, _, _, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
		var valExpr ast.Expr
		for idx, ve := range provided {
			if formatConstantKey(constant.MakeInt64(idx)) == nextSeg.indexKey {
				valExpr = ve
				break
			}
		}
		if valExpr == nil {
			return false
		}
		elemPath := basePath.appendConstIndex(nextSeg.indexKey, elemType, false)
		if len(elemPath.segs) == len(target.segs) {
			return isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != ""
		}
		if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
			return compositeLitPathGuaranteedNonNil(info, elemPath, innerLit, elemType, target)
		}
		return false
	}
	return false
}

func stmtListHasGotoTargetLabel(stmts []ast.Stmt, scope *funcScopeInfo) bool {
	if scope == nil || !scope.hasGoto {
		return false
	}
	for _, stmt := range stmts {
		found := false
		ast.Inspect(stmt, func(n ast.Node) bool {
			if n == nil || found {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			if lbl, isLbl := n.(*ast.LabeledStmt); isLbl && lbl.Label != nil && scope.isGotoTargetLabel(lbl.Label.Name) {
				found = true
				return false
			}
			return true
		})
		if found {
			return true
		}
	}
	return false
}

func firstUnsafePrefixIdx(safe []bool) int {
	for i, ok := range safe {
		if !ok {
			return i
		}
	}
	return -1
}

func (c *postUseCollector) tryAdvanceAliasPrefix(alias *trackedAlias, path guardPath) bool {
	unsafeIdx := firstUnsafePrefixIdx(alias.prefixSafe)
	if unsafeIdx < 0 {
		return false
	}
	if alias.prefixes[unsafeIdx].equal(path) {
		alias.prefixSafe[unsafeIdx] = true
		return true
	}
	return false
}

func (c *postUseCollector) tryAdvanceAllPrefixes(state *postFlowState, path guardPath) {
	for i := range state.aliases {
		if !state.aliases[i].stopped {
			c.tryAdvanceAliasPrefix(&state.aliases[i], path)
		}
	}
}

func updateKnownNilPathsForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhs, rhsExpr ast.Expr,
	rhsKnownNil bool,
	writeTargets []guardPath,
	starBases []guardPath,
	knownNilPaths map[pathID]bool,
) {
	if knownNilPaths == nil {
		return
	}
	for id := range knownNilPaths {
		gp := paths.get(id)
		if lhsOrWriteTargetsInvalidateForAssign(info, lhs, rhsExpr, writeTargets, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, false, gp) {
			delete(knownNilPaths, id)
			continue
		}
		for _, sb := range starBases {
			if gp.hasStrictPrefix(sb) {
				delete(knownNilPaths, id)
				break
			}
		}
	}
	if rhsKnownNil {
		for _, wt := range writeTargets {
			if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
				knownNilPaths[paths.intern(wt)] = true
			}
		}
	}
}

// --- Fact updates & invalidation ---

func updateFactsForSimpleStmt(ctx *fileGuardCtx, facts map[pathID]ptrFacts, stmt ast.Stmt) {
	if stmt == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		for _, rhs := range s.Rhs {
			scanExprFuncLits(ctx, rhs, facts)
			recordUnconditionalDerefs(ctx, facts, rhs)
		}
		for i, rhs := range s.Rhs {
			mode := addrEscapeNone
			if len(s.Lhs) == len(s.Rhs) && isEscapingAssignLHS(s.Lhs[i]) {
				mode = addrEscapeStorage
			}
			applyClosureCallsInExpr(ctx, facts, rhs, callSiteNormal)
			if mode == addrEscapeStorage {
				applyEscapingClosureExpr(ctx, facts, rhs)
			}
			invalidateAddrTakenVars(ctx, facts, rhs, mode)
			invalidateAppendAndCopyCallsInExpr(ctx, facts, rhs)
		}
		for _, lhs := range s.Lhs {
			evalAssignLHSExpr(ctx, facts, lhs)
		}
		applyAssignFacts(ctx, facts, s.Lhs, s.Rhs, s.Tok)

	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			if len(vs.Values) == 0 {
				for _, name := range vs.Names {
					if v, ok := isPtrOrMapVar(info, name); ok {
						pf := ptrFacts{localNilEvidence: true, knownNil: true}
						if mp, isMap := v.Type().Underlying().(*types.Map); isMap && isPtrOrMapType(mp.Elem()) {
							pf.allElemsHardNonNil = true
							pf.knownLenPlusOne = 1
							pf.localFreshContainer = true
						}
						facts[ctx.paths.bareVar(v)] = pf
					} else if v, ok := info.ObjectOf(name).(*types.Var); ok && v.Type() != nil {
						switch u := v.Type().Underlying().(type) {
						case *types.Struct:
							markZeroStructFieldsNilEvidence(ctx, facts, bareVarPath(v), u)
						case *types.Slice:
							if isPtrOrMapType(u.Elem()) {
								facts[ctx.paths.bareVar(v)] = ptrFacts{
									allElemsHardNonNil:  true,
									knownLenPlusOne:     1,
									localFreshContainer: true,
								}
							}
						case *types.Array:
							if u.Len() == 0 && isPtrOrMapType(u.Elem()) {
								facts[ctx.paths.bareVar(v)] = ptrFacts{allElemsHardNonNil: true, knownLenPlusOne: 1}
							} else {
								if isPtrOrMapType(u.Elem()) && u.Len() > 0 {
									facts[ctx.paths.bareVar(v)] = ptrFacts{
										elemsZeroNilEvidence: true,
										knownLenPlusOne:      int(u.Len()) + 1,
									}
								}
								markZeroArrayElemsNilEvidence(ctx, facts, bareVarPath(v), u)
							}
						}
					}
				}
				continue
			}
			for _, val := range vs.Values {
				scanExprFuncLits(ctx, val, facts)
				recordUnconditionalDerefs(ctx, facts, val)
				applyClosureCallsInExpr(ctx, facts, val, callSiteNormal)
				invalidateAddrTakenVars(ctx, facts, val, addrEscapeNone)
				invalidateAppendAndCopyCallsInExpr(ctx, facts, val)
			}
			lhs := make([]ast.Expr, len(vs.Names))
			for i, name := range vs.Names {
				lhs[i] = name
			}
			applyAssignFacts(ctx, facts, lhs, vs.Values, token.DEFINE)
		}

	case *ast.ExprStmt:
		scanExprFuncLits(ctx, s.X, facts)
		recordUnconditionalDerefs(ctx, facts, s.X)
		applyClosureCallsInExpr(ctx, facts, s.X, callSiteNormal)
		invalidateAddrTakenVars(ctx, facts, s.X, addrEscapeNone)
		invalidateMapMutationCall(ctx, facts, s.X)
		invalidateAppendAndCopyCallsInExpr(ctx, facts, s.X)
		applyTestifyRequirePostCallFacts(ctx, facts, s.X)

	case *ast.ReturnStmt:
		for _, r := range s.Results {
			scanExprFuncLits(ctx, r, facts)
			recordUnconditionalDerefs(ctx, facts, r)
			applyClosureCallsInExpr(ctx, facts, r, callSiteNormal)
			invalidateAddrTakenVars(ctx, facts, r, addrEscapeCall)
			invalidateAppendAndCopyCallsInExpr(ctx, facts, r)
		}

	case *ast.SendStmt:
		scanExprFuncLits(ctx, s.Chan, facts)
		scanExprFuncLits(ctx, s.Value, facts)
		recordUnconditionalDerefs(ctx, facts, s.Chan)
		recordUnconditionalDerefs(ctx, facts, s.Value)
		applyClosureCallsInExpr(ctx, facts, s.Chan, callSiteNormal)
		applyClosureCallsInExpr(ctx, facts, s.Value, callSiteNormal)
		applyEscapingClosureExpr(ctx, facts, s.Value)
		recordFactsSendClosuresAndAddrs(ctx, facts, s.Chan, s.Value)
		invalidateAddrTakenVars(ctx, facts, s.Chan, addrEscapeNone)
		invalidateAddrTakenVars(ctx, facts, s.Value, addrEscapeStorage)
		invalidateAppendAndCopyCallsInExpr(ctx, facts, s.Value)
		demoteFactsForNonTargetingOp(ctx, facts)

	case *ast.IncDecStmt:
		evalAssignLHSExpr(ctx, facts, s.X)
		invalidateAssignLHS(ctx, facts, s.X, nil, false, false, false, false)

	case *ast.DeferStmt:
		scanDeferCallFuncLits(ctx, s.Call, facts)
		recordUnconditionalDerefs(ctx, facts, s.Call)
		if s.Call != nil {
			// Deferred call executes at function exit; evaluate only nested calls
			// inside its Fun/Args immediately.
			invalidateDeferSubExprs(ctx, facts, s.Call)
		}

	case *ast.GoStmt:
		scanExprFuncLits(ctx, s.Call, facts)
		recordUnconditionalDerefs(ctx, facts, s.Call)
		applyClosureCallsInExpr(ctx, facts, s.Call, callSiteGo)
		invalidateAddrTakenVars(ctx, facts, s.Call, addrEscapeNone)
		invalidateMapMutationCall(ctx, facts, s.Call)
	}
}

func evalAssignLHSExpr(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs ast.Expr) {
	info := ctx.pkg.TypesInfo
	if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
		if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
			hadUnsafePrefix := hasUnsafeStrictPointerPrefix(ctx, mapPath, facts)
			scanExprFuncLits(ctx, idx.X, facts)
			recordUnconditionalDerefs(ctx, facts, idx.X)
			applyClosureCallsInExpr(ctx, facts, idx.X, callSiteNormal)
			invalidateAddrTakenVars(ctx, facts, idx.X, addrEscapeNone)
			invalidateAppendAndCopyCallsInExpr(ctx, facts, idx.X)
			scanExprFuncLits(ctx, idx.Index, facts)
			recordUnconditionalDerefs(ctx, facts, idx.Index)
			applyClosureCallsInExpr(ctx, facts, idx.Index, callSiteNormal)
			invalidateAddrTakenVars(ctx, facts, idx.Index, addrEscapeNone)
			invalidateAppendAndCopyCallsInExpr(ctx, facts, idx.Index)
			if !hadUnsafePrefix {
				markPathDereferenced(ctx, facts, mapPath, idx.Pos())
			}
			return
		}
	}
	if _, isID := unwrapParens(lhs).(*ast.Ident); !isID {
		scanExprFuncLits(ctx, lhs, facts)
		recordUnconditionalDerefs(ctx, facts, lhs)
		applyClosureCallsInExpr(ctx, facts, lhs, callSiteNormal)
		invalidateAddrTakenVars(ctx, facts, lhs, addrEscapeNone)
		invalidateAppendAndCopyCallsInExpr(ctx, facts, lhs)
	}
}

func recordFactsSendClosuresAndAddrs(ctx *fileGuardCtx, facts map[pathID]ptrFacts, chExpr, valExpr ast.Expr) {
	chPath, st := decomposePath(ctx.pkg.TypesInfo, chExpr)
	if st != pathOK {
		return
	}
	cls, addrs, methodRecvs := evalAssignRHSClosuresAndAddrs(ctx, facts, valExpr)
	if len(cls) == 0 && len(addrs) == 0 && len(methodRecvs) == 0 {
		return
	}
	for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, ctx.paths.intern(chPath)) {
		pf := facts[mid]
		pf.closureLits = unionFuncLits(pf.closureLits, cls)
		pf.addrTargets = unionPathIDs(pf.addrTargets, addrs)
		pf.methodRecvPaths = unionPathIDs(pf.methodRecvPaths, methodRecvs)
		facts[mid] = pf
	}
}

func isEscapingAssignLHS(lhs ast.Expr) bool {
	switch unwrapParens(lhs).(type) {
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
		return true
	default:
		return false
	}
}

func applyAssignFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs, rhs []ast.Expr, tok token.Token) {
	info := ctx.pkg.TypesInfo
	preEq := eqPartitionFromFacts(facts)
	preSliceBases := sliceBasesFromFacts(facts)

	if len(lhs) >= 2 && len(rhs) == 1 {
		rhs0 := unwrapParens(rhs[0])
		var preCommaOkFact ptrFacts
		var commaOkMapPath guardPath
		hasCommaOkMap := false
		if len(lhs) == 2 && isMapLookupExpr(info, rhs0) {
			preCommaOkFact = evalAssignRHSFact(ctx, facts, rhs0)
			if idx, ok := rhs0.(*ast.IndexExpr); ok {
				if mp, st := resolveGuardPath(info, idx.X); st == pathOK && mp.isMap {
					commaOkMapPath = mp
					hasCommaOkMap = true
				}
			}
		}
		for _, l := range lhs {
			invalidateAssignLHS(ctx, facts, l, nil, false, false, false, false)
			if lp, st := decomposePath(info, l); st == pathOK {
				for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, lp)[1:] {
					invalidateSubPaths(ctx, facts, wt, true)
				}
			}
		}
		if call, isCall := rhs0.(*ast.CallExpr); isCall {
			if len(lhs) == 2 && isErrorsAsTypeCall(info, call) {
				applyErrorsAsTypeFacts(ctx, facts, lhs)
				return
			}
			applyMultiReturnCallFacts(ctx, facts, preEq, lhs, call)
			return
		}
		if len(lhs) == 2 && (isMapLookupExpr(info, rhs0) || isTypeAssertExpr(rhs0)) {
			applyCommaOkFacts(ctx, facts, preEq, lhs, rhs0, preCommaOkFact, commaOkMapPath, hasCommaOkMap)
		}
		return
	}

	if len(lhs) != len(rhs) {
		for _, l := range lhs {
			invalidateAssignLHS(ctx, facts, l, nil, false, false, false, false)
			if lp, st := decomposePath(info, l); st == pathOK {
				for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, lp)[1:] {
					invalidateSubPaths(ctx, facts, wt, true)
				}
			}
		}
		return
	}

	// Snapshot RHS facts before invalidating LHS so copies and parallel swaps
	// (e.g., `v := u`, `u = u`, `a, b = b, a`) observe pre-assignment facts.
	isDirectAssign := tok == token.ASSIGN || tok == token.DEFINE
	rhsSnapshots := make([]ptrFacts, len(rhs))
	rhsClosures := make([][]*ast.FuncLit, len(rhs))
	rhsAddrs := make([][]pathID, len(rhs))
	rhsMethodRecvs := make([][]pathID, len(rhs))
	rhsSliceBases := make([][]pathID, len(rhs))
	rhsContainers := make([]containerElemsInfo, len(rhs))
	var preAssignFacts map[pathID]ptrFacts
	var preBoolLinks map[*types.Var]*boolGuardLink
	var pendingBoolLinks []pendingBoolNilLink
	var pendingBoolIdxs []int
	var eqBindings []directCopyEqBinding
	if isDirectAssign {
		preBoolLinks = factsBoolNilLinks(ctx.paths, facts)
		preKnownNonNil := knownNonNilFromFacts(ctx, facts)
		preKnownNil := knownNilFromFacts(ctx, facts)
		depthOK := func(gp guardPath) bool {
			return gp.depth <= maxTrackedPathDepth
		}
		eqBindings = collectDirectCopyEqBindings(
			info, ctx.funcScope, ctx.paths, preEq, preSliceBases, lhs, rhs,
			func(id pathID) []pathID { return eqClassSorted(facts, id) },
			depthOK,
		)
		containerEnv := factsContainerElemsEnv(ctx, facts, preEq)
		for i, r := range rhs {
			rhsSnapshots[i] = evalAssignRHSFact(ctx, facts, r)
			rhsClosures[i], rhsAddrs[i], rhsMethodRecvs[i] = evalAssignRHSClosuresAndAddrs(ctx, facts, r)
			rhsSliceBases[i] = evalSliceBasesForRHS(info, ctx.paths, preEq, preSliceBases, r)
			rhsContainers[i] = evalContainerElemsExpr(containerEnv, r, info.TypeOf(lhs[i]))
			if bv, isBool := isBoolVar(info, lhs[i]); isBool {
				if link := extractBoolGuardLinkWithKnown(info, r, ctx.paths, preBoolLinks, depthOK, preKnownNonNil, preKnownNil); link != nil {
					pendingBoolLinks = append(pendingBoolLinks, pendingBoolNilLink{
						boolVar: bv,
						link:    link,
					})
					pendingBoolIdxs = append(pendingBoolIdxs, i)
				}
			}
			if preAssignFacts == nil {
				if extractCompositeLit(info, r) != nil {
					preAssignFacts = maps.Clone(facts)
				} else if _, hasCopySrc := copySourceBasePath(info, r); hasCopySrc {
					preAssignFacts = maps.Clone(facts)
				}
			}
		}
	}

	for i, l := range lhs {
		if !isDirectAssign {
			// Compound assignments (+=, -=, etc.) mutate index variables or
			// selector-chain key fields and invalidate paths that depend on them.
			invalidateAssignLHS(ctx, facts, l, nil, false, false, false, false)
			continue
		}
		rhsHardNonNil := isHardProvenNonNil(rhsSnapshots[i]) || guaranteedNonNilOrigin(info, rhs[i]) != ""
		rhsNonNil := isProvenNonNil(rhsSnapshots[i])
		rhsExplicitNil := isExplicitNilExpr(info, rhs[i])
		rhsLocalNilEv := !rhsNonNil && !rhsExplicitNil && rhsSnapshots[i].localNilEvidence
		invalidateAssignLHS(ctx, facts, l, rhs[i], rhsHardNonNil, rhsNonNil, rhsExplicitNil, rhsLocalNilEv)

		// Assigning a local fresh slice/map into a non-unescaped destination
		// (e.g., `s.items = local`) escapes its backing storage.
		if lp, st := decomposePath(info, l); st != pathOK || !isUnescapedLocalStorage(ctx, lp) {
			rhsBase, _ := unwrapSliceBaseExpr(info, rhs[i])
			if rbp, rst := decomposePath(info, rhsBase); rst == pathOK && isSliceOrMapType(rbp.typ) {
				clearContainerLocalFresh(ctx, facts, rbp)
			}
		}

		_, isSelfAppend := isDirectSelfAppend(info, l, rhs[i])
		var writeTargets []guardPath
		if _, isStar := unwrapParens(l).(*ast.StarExpr); !isStar && !isBlankIdent(unwrapParens(l)) {
			if lp, st := decomposePath(info, l); st == pathOK {
				writeTargets = expandStorageWriteTargets(ctx.paths, preEq, lp)
			}
		}
		for idxWT, wt := range writeTargets {
			if idxWT > 0 {
				if isSelfAppend {
					deleteFact(facts, ctx.paths.intern(wt))
				} else {
					invalidateSubPaths(ctx, facts, wt, false)
				}
			}
			if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
				snap := rhsSnapshots[i]
				if !snap.localNilEvidence && !isProvenNonNil(snap) && hasElemsZeroNilPrefix(ctx, wt, facts) {
					snap.zeroElemOverwritten = true
				}
				resetFact(facts, ctx.paths.intern(wt), snap)
			}
		}
		if !isBlankIdent(unwrapParens(l)) {
			if len(writeTargets) > 0 {
				for _, wt := range writeTargets {
					id := ctx.paths.intern(wt)
					pf := facts[id]
					pf.closureLits = rhsClosures[i]
					pf.addrTargets = rhsAddrs[i]
					pf.methodRecvPaths = rhsMethodRecvs[i]
					pf.sliceBases = removePathID(rhsSliceBases[i], id)
					if pf.isEmpty() {
						delete(facts, id)
					} else {
						facts[id] = pf
					}
				}
			} else if dstPath, st := decomposePath(info, l); st == pathOK {
				id := ctx.paths.intern(dstPath)
				pf := facts[id]
				pf.closureLits = rhsClosures[i]
				pf.addrTargets = rhsAddrs[i]
				pf.methodRecvPaths = rhsMethodRecvs[i]
				pf.sliceBases = removePathID(rhsSliceBases[i], id)
				if pf.isEmpty() {
					delete(facts, id)
				} else {
					facts[id] = pf
				}
			} else if len(rhsClosures[i]) > 0 || len(rhsAddrs[i]) > 0 || len(rhsMethodRecvs[i]) > 0 {
				if base, ok := fallbackAddrHolderPath(info, l); ok {
					id := ctx.paths.intern(base)
					pf := facts[id]
					pf.closureLits = unionFuncLits(pf.closureLits, rhsClosures[i])
					pf.addrTargets = unionPathIDs(pf.addrTargets, rhsAddrs[i])
					pf.methodRecvPaths = unionPathIDs(pf.methodRecvPaths, rhsMethodRecvs[i])
					facts[id] = pf
				}
			}
		}

		// Compute all storage-aliased base paths for struct composite literals,
		// new(Struct), make([]T, n), and copy-source sub-path rebasing.
		var structBaseTargets []guardPath
		if star, isStar := unwrapParens(l).(*ast.StarExpr); isStar {
			if bp, st := resolveGuardPath(info, star.X); st == pathOK && !bp.isMap {
				for _, id := range expandEqPathsWithPrefixes(ctx.paths, preEq, ctx.paths.intern(bp)) {
					if gp := ctx.paths.get(id); gp.root != nil && !containsGuardPath(structBaseTargets, gp) {
						structBaseTargets = append(structBaseTargets, gp)
					}
				}
			}
		} else if len(writeTargets) > 0 {
			structBaseTargets = writeTargets
		} else if bp, ok := structAssignTargetPath(info, l); ok {
			structBaseTargets = []guardPath{bp}
		}

		if lit := extractCompositeLit(info, rhs[i]); lit != nil {
			for _, basePath := range structBaseTargets {
				propagateCompositeLitElements(ctx, facts, preAssignFacts, basePath, lit, nil)
			}
		} else if st := newStructElemType(info, rhs[i]); st != nil {
			for _, basePath := range structBaseTargets {
				markZeroStructFieldsNilEvidence(ctx, facts, basePath, st)
			}
		} else if arr := newArrayElemType(info, rhs[i]); arr != nil {
			for _, basePath := range structBaseTargets {
				markZeroArrayElemsNilEvidence(ctx, facts, basePath, arr)
			}
		} else if elemType, ok := makeSliceZeroElemType(info, rhs[i]); ok && typeContainsPtrOrMap(elemType) {
			for _, basePath := range structBaseTargets {
				if basePath.depth <= maxTrackedPathDepth {
					id := ctx.paths.intern(basePath)
					pf := facts[id]
					pf.elemsZeroNilEvidence = true
					pf.hasZeroedSpareCap = rhsContainers[i].hasZeroedSpareCap
					if isUnescapedLocalStorage(ctx, basePath) && !isContainerEscapedInScope(ctx.funcScope, basePath.root) {
						pf.localFreshContainer = true
					}
					if rhsContainers[i].knownLenPlusOne > 0 {
						pf.knownLenPlusOne = rhsContainers[i].knownLenPlusOne
					}
					facts[id] = pf
				}
			}
		} else if srcBase, hasSrc := copySourceBasePath(info, rhs[i]); hasSrc {
			if srcBase.depth <= maxTrackedPathDepth {
				srcPF := preAssignFacts[ctx.paths.intern(srcBase)]
				for _, dstBase := range structBaseTargets {
					if srcPF.elemsZeroNilEvidence || srcPF.hasElemsWrittenNilEvidence() || srcPF.hasZeroedSpareCap {
						id := ctx.paths.intern(dstBase)
						pf := facts[id]
						if srcPF.elemsZeroNilEvidence {
							pf.elemsZeroNilEvidence = true
						}
						if srcPF.elemsWrittenNilMask != 0 {
							pf.elemsWrittenNilMask |= srcPF.elemsWrittenNilMask
						}
						if srcPF.elemsOverflowWrittenNil {
							pf.elemsOverflowWrittenNil = true
						}
						if srcPF.hasZeroedSpareCap {
							pf.hasZeroedSpareCap = true
						}
						facts[id] = pf
					}
					rebaseSubPathFacts(ctx, facts, preAssignFacts, dstBase, srcBase)
				}
			}
		}

		// Apply container allElemsHardNonNil / allElemsSoftNonNil /
		// elemsZeroNilEvidence / elemsWrittenNilMask / elemsOverflowWrittenNil /
		// hasZeroedSpareCap / localFreshContainer / knownLenPlusOne /
		// *ConstIndices from [R-COPY] transfers on non-star direct writeTargets.
		if ci := rhsContainers[i]; (ci.allElemsHardNonNil || ci.allElemsSoftNonNil || ci.elemsZeroNilEvidence || ci.hasElemsWrittenNilEvidence() || ci.hasZeroedSpareCap || ci.localFreshContainer || ci.knownLenPlusOne > 0 || ci.initConstIndices != 0 || ci.softInitConstIndices != 0 || ci.overwrittenConstIndices != 0) && len(writeTargets) > 0 {
			for _, wt := range writeTargets {
				if wt.depth > maxTrackedPathDepth {
					continue
				}
				id := ctx.paths.intern(wt)
				pf := facts[id]
				if ci.allElemsHardNonNil {
					pf.allElemsHardNonNil = true
					pf.allElemsSoftNonNil = false
				} else if ci.allElemsSoftNonNil {
					pf.allElemsSoftNonNil = true
				}
				if ci.elemsZeroNilEvidence {
					pf.elemsZeroNilEvidence = true
					pf.allElemsHardNonNil = false
					pf.allElemsSoftNonNil = false
				}
				if ci.elemsWrittenNilMask != 0 {
					pf.elemsWrittenNilMask = ci.elemsWrittenNilMask
				}
				if ci.elemsOverflowWrittenNil {
					pf.elemsOverflowWrittenNil = true
				}
				if ci.hasZeroedSpareCap {
					pf.hasZeroedSpareCap = true
				}
				if ci.localFreshContainer && isUnescapedLocalStorage(ctx, wt) && !isContainerEscapedInScope(ctx.funcScope, wt.root) {
					pf.localFreshContainer = true
				}
				if ci.knownLenPlusOne > 0 {
					pf.knownLenPlusOne = ci.knownLenPlusOne
				}
				if ci.initConstIndices != 0 {
					pf.initConstIndices = ci.initConstIndices
				}
				if ci.softInitConstIndices != 0 {
					pf.softInitConstIndices = ci.softInitConstIndices
				}
				if ci.overwrittenConstIndices != 0 {
					pf.overwrittenConstIndices = ci.overwrittenConstIndices
				}
				if n, hasN := constContainerLen(wt, pf.knownLenPlusOne); !hasN || n > maxWrittenNilMaskElems {
					pf.foldWrittenNilMaskToOverflow()
				}
				facts[id] = pf
			}
		}
	}

	if isDirectAssign {
		applyDirectCopyEqBindings(info, ctx.funcScope, ctx.paths, preEq, preSliceBases, lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
			linkEqGroupWithOrigins(facts, group, origins, preEq)
		})
	}

	for k, pending := range pendingBoolLinks {
		if assignInvalidatesPendingBoolLink(info, ctx.funcScope, ctx.paths, preEq, lhs, rhs, pendingBoolIdxs[k], pending) {
			continue
		}
		bid := ctx.paths.bareVar(pending.boolVar)
		pf := facts[bid]
		pf.boolLink = pending.link
		facts[bid] = pf
	}
}

func collectFactsClosuresAndAddrsUnderPrefix(
	paths *pathTable,
	facts map[pathID]ptrFacts,
	base guardPath,
) ([]*ast.FuncLit, []pathID, []pathID) {
	if base.root == nil || len(facts) == 0 {
		return nil, nil, nil
	}
	prefixes := []guardPath{base}
	for _, mid := range expandFactsEqPathsWithPrefixes(paths, facts, paths.intern(base)) {
		if mp := paths.get(mid); mp.root != nil && !containsGuardPath(prefixes, mp) {
			prefixes = append(prefixes, mp)
		}
	}
	var outClosures []*ast.FuncLit
	var outAddrs []pathID
	var outRecvs []pathID
	for id, pf := range facts {
		if len(pf.closureLits) == 0 && len(pf.addrTargets) == 0 && len(pf.methodRecvPaths) == 0 {
			continue
		}
		gp := paths.get(id)
		for _, pref := range prefixes {
			if gp.hasPrefix(pref) {
				outClosures = unionFuncLits(outClosures, pf.closureLits)
				outAddrs = unionPathIDs(outAddrs, pf.addrTargets)
				outRecvs = unionPathIDs(outRecvs, pf.methodRecvPaths)
				break
			}
		}
	}
	slices.SortFunc(outClosures, func(a, b *ast.FuncLit) int {
		return cmp.Compare(a.Pos(), b.Pos())
	})
	slices.Sort(outAddrs)
	slices.Sort(outRecvs)
	return outClosures, outAddrs, outRecvs
}

func evalAssignRHSClosuresAndAddrs(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	rhs ast.Expr,
) ([]*ast.FuncLit, []pathID, []pathID) {
	if rhs == nil {
		return nil, nil, nil
	}
	info := ctx.pkg.TypesInfo
	ur := unwrapTransparentPtrConv(info, rhs)
	switch e := ur.(type) {
	case *ast.FuncLit:
		return []*ast.FuncLit{e}, nil, nil
	case *ast.CallExpr:
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			return evalAssignRHSClosuresAndAddrs(ctx, facts, e.Args[0])
		}
		if id, isID := unwrapParens(e.Fun).(*ast.Ident); isID {
			if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin && b.Name() == "append" {
				var outCls []*ast.FuncLit
				var outAddrs []pathID
				var outRecvs []pathID
				for _, arg := range e.Args {
					cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, facts, arg)
					outCls = unionFuncLits(outCls, cls)
					outAddrs = unionPathIDs(outAddrs, ad)
					outRecvs = unionPathIDs(outRecvs, recvs)
				}
				return outCls, outAddrs, outRecvs
			}
		}
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if gp, st := decomposePath(info, e.X); st == pathOK {
				cls, held, recvs := collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, gp)
				return cls, unionPathIDs(held, []pathID{ctx.paths.intern(gp)}), recvs
			}
			return evalAssignRHSClosuresAndAddrs(ctx, facts, e.X)
		}
	case *ast.CompositeLit:
		var outCls []*ast.FuncLit
		var outAddrs []pathID
		var outRecvs []pathID
		for _, elt := range e.Elts {
			val := elt
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				val = kv.Value
			}
			cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, facts, val)
			outCls = unionFuncLits(outCls, cls)
			outAddrs = unionPathIDs(outAddrs, ad)
			outRecvs = unionPathIDs(outRecvs, recvs)
		}
		return outCls, outAddrs, outRecvs
	default:
		if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, ur); ok {
			addrTargets, subPathTargets := resolveMethodRecvTargets(ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
				return facts[id].addrTargets
			})
			return nil, internGuardPaths(ctx.paths, addrTargets), internGuardPaths(ctx.paths, subPathTargets)
		}
		if sp, st := decomposePath(info, ur); st == pathOK {
			return collectFactsClosuresAndAddrsUnderPrefix(ctx.paths, facts, sp)
		}
	}
	return nil, nil, nil
}

func evalAssignRHSFact(ctx *fileGuardCtx, facts map[pathID]ptrFacts, rhs ast.Expr) ptrFacts {
	info := ctx.pkg.TypesInfo
	if reason := guaranteedNonNilOrigin(info, rhs); reason != "" {
		return ptrFacts{nonNilOrigin: reason}
	}
	if isExplicitNilExpr(info, rhs) {
		return ptrFacts{localNilEvidence: true, knownNil: true}
	}
	rhs = unwrapTransparentPtrConv(info, rhs)
	srcPath, st := resolveGuardPath(info, rhs)
	if st != pathOK {
		if isMapLookupExpr(info, rhs) {
			return ptrFacts{localNilEvidence: true}
		}
		// Policy [R-ORIGIN]/[R-PATH]: paths deeper than maxTrackedPathDepth
		// are untracked and do not transfer non-nil facts.
		return ptrFacts{}
	}
	if srcPath.depth == 0 {
		if origin, ok := ctx.pkgNonNilVars[srcPath.root]; ok {
			return ptrFacts{nonNilOrigin: origin}
		}
	}
	srcPF := facts[ctx.paths.intern(srcPath)]
	dst := copyDirectPtrFact(srcPF)
	if !isProvenNonNil(dst) && !srcPF.knownNil {
		if cHard, cSoft := containerAllElemsStateForIndexPath(ctx, srcPath, facts); cHard || cSoft {
			dst.nonNilOrigin = "all-non-nil container element"
			dst.softNonNil = !cHard
			dst.localNilEvidence = false
		}
	}
	if (srcPath.isMapLookup() || pathHasLocalNilEvidence(ctx, srcPath, facts)) && !isProvenNonNil(dst) {
		dst.localNilEvidence = true
	}
	return dst
}

func copyDirectPtrFact(srcPF ptrFacts) ptrFacts {
	var dst ptrFacts
	switch {
	case srcPF.nonNilOrigin != "":
		dst.nonNilOrigin = srcPF.nonNilOrigin
	case srcPF.errGuarded:
		dst.errGuarded = true
	case srcPF.errorsAsGuarded:
		dst.errorsAsGuarded = true
	case srcPF.inheritedNonNil:
		dst.inheritedNonNil = true
	case srcPF.nilGuarded:
		dst.nilGuarded = true
	case srcPF.dereferenced:
		dst.dereferenced = true
	}
	if isProvenNonNil(dst) && !isHardProvenNonNil(srcPF) {
		dst.softNonNil = true
	}
	dst.knownNil = srcPF.knownNil && !isProvenNonNil(dst)
	dst.localNilEvidence = srcPF.localNilEvidence
	return dst
}

func copySourceBasePath(info *types.Info, rhs ast.Expr) (guardPath, bool) {
	rhs = unwrapTransparentPtrConv(info, rhs)
	switch e := rhs.(type) {
	case *ast.StarExpr:
		bp, st := decomposePath(info, unwrapTransparentPtrConv(info, e.X))
		return bp, st == pathOK && isPointerType(bp.typ)
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			bp, st := decomposePath(info, e.X)
			return bp, st == pathOK
		}
		return guardPath{}, false
	case *ast.CallExpr:
		if isBuiltinNewExprCall(info, e) {
			return copySourceBasePath(info, e.Args[0])
		}
		return guardPath{}, false
	default:
		bp, st := decomposePath(info, rhs)
		return bp, st == pathOK
	}
}

func rebaseSubPathFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preAssignFacts map[pathID]ptrFacts,
	dstBase guardPath,
	srcBase guardPath,
) {
	for id, srcPF := range preAssignFacts {
		gp := ctx.paths.get(id)
		if !gp.hasStrictPrefix(srcBase) {
			continue
		}
		rebased, ok := dstBase.appendSuffix(gp, len(srcBase.segs))
		if !ok {
			continue
		}
		copied := copyDirectPtrFact(srcPF)
		copied.allElemsHardNonNil = srcPF.allElemsHardNonNil
		copied.allElemsSoftNonNil = srcPF.allElemsSoftNonNil
		copied.elemsZeroNilEvidence = srcPF.elemsZeroNilEvidence
		copied.elemsWrittenNilMask = srcPF.elemsWrittenNilMask
		copied.elemsOverflowWrittenNil = srcPF.elemsOverflowWrittenNil
		copied.hasZeroedSpareCap = srcPF.hasZeroedSpareCap
		copied.zeroElemOverwritten = srcPF.zeroElemOverwritten
		copied.knownLenPlusOne = srcPF.knownLenPlusOne
		copied.initConstIndices = srcPF.initConstIndices
		copied.softInitConstIndices = srcPF.softInitConstIndices
		copied.overwrittenConstIndices = srcPF.overwrittenConstIndices
		copied.sliceBases = slices.Clone(srcPF.sliceBases)
		if !copied.isEmpty() {
			resetFact(facts, ctx.paths.intern(rebased), copied)
		}
	}
}

func isMapLookupExpr(info *types.Info, expr ast.Expr) bool {
	idx, ok := unwrapParens(expr).(*ast.IndexExpr)
	return ok && isMapType(info.TypeOf(idx.X))
}

func isTypeAssertExpr(expr ast.Expr) bool {
	_, ok := unwrapParens(expr).(*ast.TypeAssertExpr)
	return ok
}

func applyCommaOkFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preEq eqPartition,
	lhs []ast.Expr,
	rhs0 ast.Expr,
	preFact ptrFacts,
	mapBasePath guardPath,
	hasMapBase bool,
) {
	info := ctx.pkg.TypesInfo
	var okVar *types.Var
	if okID, ok := unwrapParens(lhs[1]).(*ast.Ident); ok && okID.Name != "_" {
		if v, ok := info.ObjectOf(okID).(*types.Var); ok {
			okVar = v
		}
	}
	// Policy [R-JOIN] / F2-23: on `v, ok := m[k]` / `_, ok := m[k]`, `ok == true`
	// proves the map base `m` itself non-nil in both modes (`!ok` proves nothing).
	if hasMapBase && okVar != nil {
		link := newBoolGuardLink(ctx.paths, boolBranchFacts{nonNil: []pathID{ctx.paths.intern(mapBasePath)}}, boolBranchFacts{})
		pending := pendingBoolNilLink{
			boolVar: okVar,
			link:    link,
		}
		if !assignInvalidatesPendingBoolLink(info, ctx.funcScope, ctx.paths, preEq, lhs, nil, 1, pending) {
			bid := ctx.paths.bareVar(okVar)
			bpf := facts[bid]
			bpf.boolLink = link
			facts[bid] = bpf
		}
	}
	targetPath, st := resolveGuardPath(info, lhs[0])
	if st != pathOK {
		return
	}
	writeTargets := expandStorageWriteTargets(ctx.paths, preEq, targetPath)
	if isProvenNonNil(preFact) {
		for _, wt := range writeTargets {
			if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
				resetFact(facts, ctx.paths.intern(wt), preFact)
			}
		}
	} else {
		pf := ptrFacts{localNilEvidence: true, fromCommaOk: okVar}
		for _, wt := range writeTargets {
			if isPtrOrMapType(wt.typ) && wt.depth <= maxTrackedPathDepth {
				resetFact(facts, ctx.paths.intern(wt), pf)
			}
		}
	}
	// Policy [R-COPY] Producer 2: link v == m[k] for stable map lookups
	// (respecting self-keyed / self-base suppression).
	linkCommaOkMapEqInFacts(ctx, facts, preEq, lhs, rhs0)
}

func isDirectFloatOrComplexMapKeyType(t types.Type) bool {
	if t == nil {
		return false
	}
	mt, ok := t.Underlying().(*types.Map)
	if !ok {
		return false
	}
	basic, isBasic := mt.Key().Underlying().(*types.Basic)
	return isBasic && (basic.Info()&(types.IsFloat|types.IsComplex)) != 0
}

func resolveCommaOkMapElemPath(info *types.Info, rhs0 ast.Expr) (guardPath, bool) {
	idxExpr, ok := unwrapParens(rhs0).(*ast.IndexExpr)
	if !ok || isDirectFloatOrComplexMapKeyType(info.TypeOf(idxExpr.X)) {
		return guardPath{}, false
	}
	elemPath, eSt := decomposePath(info, rhs0)
	if eSt != pathOK || !isPtrOrMapType(elemPath.typ) || !elemPath.isMapLookup() || elemPath.depth > maxTrackedPathDepth {
		return guardPath{}, false
	}
	return elemPath, true
}

func resolveCommaOkMapEqBinding(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs []ast.Expr,
	rhs0 ast.Expr,
) (vPath, elemPath guardPath, ok bool) {
	if len(lhs) != 2 || !isMapLookupExpr(info, rhs0) || isBlankIdent(unwrapParens(lhs[0])) {
		return guardPath{}, guardPath{}, false
	}
	vPath, vSt := resolveGuardPath(info, lhs[0])
	if vSt != pathOK {
		return guardPath{}, guardPath{}, false
	}
	elemPath, ok = resolveCommaOkMapElemPath(info, rhs0)
	if !ok {
		return guardPath{}, guardPath{}, false
	}
	if vPath.isMap != elemPath.isMap {
		return guardPath{}, guardPath{}, false
	}
	if pathInvalidatedByAnyAssignLHS(info, scope, paths, preEq, nil, lhs, elemPath) ||
		dstInvalidatedByOtherAssignLHS(info, scope, paths, preEq, nil, lhs, 0, vPath) {
		return guardPath{}, guardPath{}, false
	}
	return vPath, elemPath, true
}

func collectCommaOkEqGroup(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs []ast.Expr,
	rhs0 ast.Expr,
) (group []pathID, origins map[pathID]pathID, ok bool) {
	vPath, elemPath, matched := resolveCommaOkMapEqBinding(info, scope, paths, preEq, lhs, rhs0)
	if !matched {
		return nil, nil, false
	}
	vID := paths.intern(vPath)
	elemID := paths.intern(elemPath)
	origins = map[pathID]pathID{
		vID:    elemID,
		elemID: elemID,
	}
	group = []pathID{vID, elemID}
	for _, peer := range eqPartitionSorted(preEq, elemID) {
		if peer == elemID || peer == vID {
			continue
		}
		peerPath := paths.get(peer)
		if peerPath.root == nil || pathInvalidatedByAnyAssignLHS(info, scope, paths, preEq, nil, lhs, peerPath) {
			continue
		}
		group = append(group, peer)
		origins[peer] = peer
	}
	return group, origins, true
}

func linkCommaOkMapEqInFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preEq eqPartition,
	lhs []ast.Expr,
	rhs0 ast.Expr,
) {
	if group, origins, ok := collectCommaOkEqGroup(ctx.pkg.TypesInfo, ctx.funcScope, ctx.paths, preEq, lhs, rhs0); ok {
		linkEqGroupWithOrigins(facts, group, origins, preEq)
	}
}

func linkCommaOkMapEqInPartition(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	lhs []ast.Expr,
	rhs0 ast.Expr,
	dst *eqPartition,
) {
	if group, origins, ok := collectCommaOkEqGroup(info, scope, paths, preEq, lhs, rhs0); ok {
		linkEqPartitionGroupWithOrigins(dst, group, origins, preEq)
	}
}

// resolveRangeElemEqPaths resolves Policy [R-COPY] Producers 3, 4, and 5:
//   - Producer 3: `for k, v := range m` (map, excluding direct float/complex keys) -> v == m[k]
//   - Producer 4: `for i, v := range s` (slice or *[N]*T) -> v == s[i]
//   - Producer 5: `for i, v := range arr` (value array [N]*T) -> v == arr[i]
func resolveRangeElemEqPaths(
	info *types.Info,
	s *ast.RangeStmt,
) (valPath, elemPath, containerPath guardPath, isValueArray, ok bool) {
	if s == nil || s.Key == nil || s.Value == nil || s.X == nil {
		return guardPath{}, guardPath{}, guardPath{}, false, false
	}
	if isBlankIdent(unwrapParens(s.Key)) || isBlankIdent(unwrapParens(s.Value)) {
		return guardPath{}, guardPath{}, guardPath{}, false, false
	}
	seg, srcIdx, canonIdx, idxOK := resolveStableIndex(info, s.Key)
	if !idxOK || (seg.kind != segIndexVar && seg.kind != segIndexPath) {
		return guardPath{}, guardPath{}, guardPath{}, false, false
	}
	valPath, vSt := resolveGuardPath(info, s.Value)
	if vSt != pathOK {
		return guardPath{}, guardPath{}, guardPath{}, false, false
	}
	containerPath, cSt := decomposePath(info, s.X)
	if cSt != pathOK || containerPath.typ == nil {
		return guardPath{}, guardPath{}, guardPath{}, false, false
	}
	var elemType types.Type
	isMap := false
	switch u := containerPath.typ.Underlying().(type) {
	case *types.Map:
		if isDirectFloatOrComplexMapKeyType(u) {
			return guardPath{}, guardPath{}, guardPath{}, false, false
		}
		elemType = u.Elem()
		isMap = true
	case *types.Slice:
		elemType = u.Elem()
	case *types.Pointer:
		arr, isArr := u.Elem().Underlying().(*types.Array)
		if !isArr {
			return guardPath{}, guardPath{}, guardPath{}, false, false
		}
		elemType = arr.Elem()
	case *types.Array:
		elemType = u.Elem()
		isValueArray = true
	default:
		return guardPath{}, guardPath{}, guardPath{}, false, false
	}
	if !isPtrOrMapType(elemType) || valPath.isMap != isMapType(elemType) {
		return guardPath{}, guardPath{}, guardPath{}, false, false
	}
	depth := containerPath.depth + segmentDepthDelta(seg.kind, elemType)
	if depth > maxTrackedPathDepth {
		return guardPath{}, guardPath{}, guardPath{}, false, false
	}
	seg.isMapIndex = isMap
	elemPath = guardPath{
		root:         containerPath.root,
		segs:         append(slices.Clone(containerPath.segs), seg),
		segNames:     append(slices.Clone(containerPath.segNames), "["+canonIdx+"]"),
		segTypes:     append(slices.Clone(containerPath.segTypes), elemType),
		typ:          elemType,
		isMap:        isMapType(elemType),
		depth:        depth,
		display:      containerPath.display + "[" + srcIdx + "]",
		canonDisplay: containerPath.canonDisplay + "[" + canonIdx + "]",
	}
	if lhsInvalidatesPath(info, s.Key, containerPath) || lhsInvalidatesPath(info, s.Value, containerPath) || valPath.equal(elemPath) {
		return guardPath{}, guardPath{}, guardPath{}, false, false
	}
	if keyPath, kSt := decomposePath(info, s.Key); kSt == pathOK {
		if keyPath.hasPrefix(valPath) || valPath.hasPrefix(keyPath) {
			return guardPath{}, guardPath{}, guardPath{}, false, false
		}
	}
	return valPath, elemPath, containerPath, isValueArray, true
}

// rangeLoopSuppressesBodyEntryLink reports whether any back-edge mutation
// inside s.Body can diverge from Go's range-copied target per Policy [R-COPY]:
//   - Maps/slices/array-pointers: header or prefix reassignment/aliasing/address-taking.
//   - Value arrays ([N]*T): header, prefix, OR any element mutation/aliasing.
func rangeLoopSuppressesBodyEntryLink(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	s *ast.RangeStmt,
	containerPath guardPath,
	isValueArray bool,
) bool {
	if s == nil || s.Body == nil || containerPath.root == nil {
		return false
	}
	containerAddrTaken := scope != nil && scope.addrTaken[containerPath.root]
	lhsSuppresses := func(lhs ast.Expr) bool {
		if lhs == nil || isBlankIdent(unwrapParens(lhs)) {
			return false
		}
		if lhsInvalidatesPath(info, lhs, containerPath) || lhsMutatesValueStructPrefix(info, lhs, containerPath) {
			return true
		}
		if assignLHSMayInvalidateTargetWithEq(info, scope, paths, eqPartition{}, nil, lhs, nil, false, containerPath) {
			return true
		}
		if isValueArray {
			ul := unwrapParens(lhs)
			if lp, st := decomposePath(info, ul); st == pathOK && lp.hasStrictPrefix(containerPath) {
				return true
			}
			if idx, ok := ul.(*ast.IndexExpr); ok {
				if base, st := decomposePath(info, idx.X); st == pathOK && base.equal(containerPath) {
					return true
				}
			}
			if _, isStar := ul.(*ast.StarExpr); isStar && (len(containerPath.segs) > 0 || containerAddrTaken || isPackageScopeVar(containerPath.root)) {
				return true
			}
		}
		return false
	}

	suppressed := false
	ast.Inspect(s.Body, func(n ast.Node) bool {
		if n == nil || suppressed {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if lhsSuppresses(lhs) {
					suppressed = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if lhsSuppresses(x.X) {
				suppressed = true
				return false
			}
		case *ast.RangeStmt:
			if lhsSuppresses(x.Key) || lhsSuppresses(x.Value) {
				suppressed = true
				return false
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if ap, st := decomposePath(info, x.X); st == pathOK {
					if containerPath.hasPrefix(ap) || (isValueArray && ap.hasStrictPrefix(containerPath)) {
						suppressed = true
						return false
					}
				}
			}
		case *ast.SliceExpr:
			if isValueArray {
				if sp, st := decomposePath(info, x.X); st == pathOK && sp.equal(containerPath) {
					suppressed = true
					return false
				}
			}
		case *ast.SelectorExpr:
			if gp, ok := exprImplicitlyTakesAddr(info, x); ok {
				if containerPath.hasPrefix(gp) || (isValueArray && gp.hasStrictPrefix(containerPath)) {
					suppressed = true
					return false
				}
			}
		}
		return true
	})
	return suppressed
}

func applyRangeBodyEntryEqLink(ctx *fileGuardCtx, s *ast.RangeStmt, out map[pathID]ptrFacts) {
	applyRangeBodyEntryEqLinkWithDemotion(ctx, s, out, 0)
}

func applyRangeBodyEntryEqLinkWithDemotion(ctx *fileGuardCtx, s *ast.RangeStmt, out map[pathID]ptrFacts, backEdgeDem linkDemotion) {
	valPath, elemPath, containerPath, isValueArray, ok := resolveRangeElemEqPaths(ctx.pkg.TypesInfo, s)
	if !ok || rangeLoopSuppressesBodyEntryLink(ctx.pkg.TypesInfo, ctx.funcScope, ctx.paths, s, containerPath, isValueArray) {
		return
	}
	valID := ctx.paths.intern(valPath)
	elemID := ctx.paths.intern(elemPath)
	linkEqGroup(out, []pathID{valID, elemID})
	if dem := backEdgeDem & (linkTargeting | linkNonTargeting); dem != 0 {
		setFactPairDemotion(out, valID, elemID, linkUndemoted|dem)
	}
}

func applyRangeBodyEntryEqLinkToPartition(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	s *ast.RangeStmt,
	eq *eqPartition,
) {
	applyRangeBodyEntryEqLinkToPartitionWithDemotion(info, scope, paths, s, eq, 0)
}

func applyRangeBodyEntryEqLinkToPartitionWithDemotion(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	s *ast.RangeStmt,
	eq *eqPartition,
	backEdgeDem linkDemotion,
) {
	valPath, elemPath, containerPath, isValueArray, ok := resolveRangeElemEqPaths(info, s)
	if !ok || rangeLoopSuppressesBodyEntryLink(info, scope, paths, s, containerPath, isValueArray) {
		return
	}
	valID := paths.intern(valPath)
	elemID := paths.intern(elemPath)
	linkEqPartitionGroup(eq, []pathID{valID, elemID})
	if dem := backEdgeDem & (linkTargeting | linkNonTargeting); dem != 0 {
		eq.setDemotion(valID, elemID, linkUndemoted|dem)
	}
}

func isBuiltinNewExprCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil || len(call.Args) != 1 || !isBuiltinNewCall(info, call) {
		return false
	}
	tv, ok := info.Types[call.Args[0]]
	return ok && !tv.IsType()
}

const maxZeroIndexedElems = 64

func isElidedPtrCompositeLit(elemType types.Type, expr ast.Expr) bool {
	if !isPointerType(elemType) {
		return false
	}
	cl, ok := unwrapParens(expr).(*ast.CompositeLit)
	return ok && cl.Type == nil
}

func compositeLitContentType(info *types.Info, lit *ast.CompositeLit, expectedElemType types.Type) types.Type {
	if lit == nil {
		return nil
	}
	t := info.TypeOf(lit)
	if t == nil {
		t = expectedElemType
	}
	if t == nil {
		return nil
	}
	if ptr, isPtr := t.Underlying().(*types.Pointer); isPtr {
		t = ptr.Elem()
	}
	return t
}

func extractCompositeLit(info *types.Info, expr ast.Expr) *ast.CompositeLit {
	expr = unwrapParens(expr)
	if u, ok := expr.(*ast.UnaryExpr); ok && u.Op == token.AND {
		expr = unwrapParens(u.X)
	} else if call, ok := expr.(*ast.CallExpr); ok && isBuiltinNewExprCall(info, call) {
		expr = unwrapParens(call.Args[0])
	}
	lit, ok := expr.(*ast.CompositeLit)
	if !ok {
		return nil
	}
	t := compositeLitContentType(info, lit, nil)
	if t == nil {
		return nil
	}
	switch t.Underlying().(type) {
	case *types.Struct, *types.Map, *types.Slice, *types.Array:
		return lit
	default:
		return nil
	}
}

func extractCompositeLitForElem(info *types.Info, elemType types.Type, expr ast.Expr) *ast.CompositeLit {
	if lit := extractCompositeLit(info, expr); lit != nil {
		return lit
	}
	if cl, ok := unwrapParens(expr).(*ast.CompositeLit); ok && cl.Type == nil && elemType != nil {
		t := elemType
		if ptr, isPtr := t.Underlying().(*types.Pointer); isPtr {
			t = ptr.Elem()
		}
		switch t.Underlying().(type) {
		case *types.Struct, *types.Map, *types.Slice, *types.Array:
			return cl
		}
	}
	return nil
}

func parseSeqCompositeLitElts(
	info *types.Info,
	lit *ast.CompositeLit,
	fixedLen int64,
) (provided map[int64]ast.Expr, keys []int64, totalLen int64, hasOmitted bool, badKey bool) {
	provided = make(map[int64]ast.Expr, len(lit.Elts))
	nextIdx := int64(0)
	maxIdx := int64(-1)
	for _, elt := range lit.Elts {
		if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
			tv, ok := info.Types[unwrapParens(kv.Key)]
			if !ok || tv.Value == nil {
				badKey = true
				continue
			}
			idx, exact := constant.Int64Val(constant.ToInt(tv.Value))
			if !exact || idx < 0 {
				badKey = true
				continue
			}
			if _, seen := provided[idx]; !seen {
				keys = append(keys, idx)
			}
			provided[idx] = kv.Value
			if idx > maxIdx {
				maxIdx = idx
			}
			nextIdx = idx + 1
			continue
		}
		if _, seen := provided[nextIdx]; !seen {
			keys = append(keys, nextIdx)
		}
		provided[nextIdx] = elt
		if nextIdx > maxIdx {
			maxIdx = nextIdx
		}
		nextIdx++
	}
	slices.Sort(keys)
	if fixedLen >= 0 {
		totalLen = fixedLen
	} else if maxIdx >= 0 {
		totalLen = maxIdx + 1
	}
	hasOmitted = badKey || int64(len(provided)) < totalLen
	return provided, keys, totalLen, hasOmitted, badKey
}

func evalCompositeElemFact(
	ctx *fileGuardCtx,
	preFacts map[pathID]ptrFacts,
	elemType types.Type,
	valExpr ast.Expr,
) ptrFacts {
	if isElidedPtrCompositeLit(elemType, valExpr) {
		return ptrFacts{nonNilOrigin: "composite literal element (&...)"}
	}
	return evalAssignRHSFact(ctx, preFacts, valExpr)
}

func newArrayElemType(info *types.Info, expr ast.Expr) *types.Array {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || !isBuiltinNewCall(info, call) {
		return nil
	}
	tv, ok := info.Types[call.Args[0]]
	if !ok || !tv.IsType() {
		return nil
	}
	t := info.TypeOf(call)
	if t == nil {
		return nil
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return nil
	}
	arr, _ := ptr.Elem().Underlying().(*types.Array)
	return arr
}

func newStructElemType(info *types.Info, expr ast.Expr) *types.Struct {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || !isBuiltinNewCall(info, call) {
		return nil
	}
	tv, ok := info.Types[call.Args[0]]
	if !ok || !tv.IsType() {
		return nil
	}
	t := info.TypeOf(call)
	if t == nil {
		return nil
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return nil
	}
	st, _ := ptr.Elem().Underlying().(*types.Struct)
	return st
}

// makeSliceZeroElemType returns the element type of a builtin `make([]T, n)` or
// `make([]T, n, cap)` call whose length n is not a compile-time constant <= 0.
func makeSliceZeroElemType(info *types.Info, expr ast.Expr) (types.Type, bool) {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) < 2 {
		return nil, false
	}
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || id.Name != "make" {
		return nil, false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	if !ok || builtin.Name() != "make" {
		return nil, false
	}
	t := info.TypeOf(call)
	if t == nil {
		return nil, false
	}
	sl, ok := t.Underlying().(*types.Slice)
	if !ok {
		return nil, false
	}
	if tv, ok := info.Types[call.Args[1]]; ok && tv.Value != nil {
		if constant.Sign(tv.Value) <= 0 {
			return nil, false
		}
	}
	return sl.Elem(), true
}

func typeContainsPtrOrMap(t types.Type) bool {
	return typeContainsPtrOrMapVisited(t, nil)
}

func typeContainsPtrOrMapVisited(t types.Type, visited map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	if isPtrOrMapType(t) {
		return true
	}
	t = types.Unalias(t)
	if visited[t] {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		for i := range u.NumFields() {
			if typeContainsPtrOrMapVisited(u.Field(i).Type(), visited) {
				return true
			}
		}
		return false
	case *types.Array:
		if u.Len() == 0 {
			return false
		}
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		return typeContainsPtrOrMapVisited(u.Elem(), visited)
	default:
		return false
	}
}

func structAssignTargetPath(info *types.Info, lhs ast.Expr) (guardPath, bool) {
	lhs = unwrapParens(lhs)
	if star, ok := lhs.(*ast.StarExpr); ok {
		bp, st := decomposePath(info, star.X)
		return bp, st == pathOK && isPointerType(bp.typ)
	}
	bp, st := decomposePath(info, lhs)
	return bp, st == pathOK
}

func applyNestedCompositeElemContainerFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preAssignFacts map[pathID]ptrFacts,
	elemPath guardPath,
	valExpr ast.Expr,
	elemType types.Type,
) {
	info := ctx.pkg.TypesInfo
	preEq := eqPartitionFromFacts(preAssignFacts)
	ci := evalContainerElemsExpr(factsContainerElemsEnv(ctx, preAssignFacts, preEq), valExpr, elemType)
	sb := evalSliceBasesForRHS(info, ctx.paths, preEq, sliceBasesFromFacts(preAssignFacts), valExpr)
	if !ci.allElemsHardNonNil && !ci.allElemsSoftNonNil && !ci.elemsZeroNilEvidence && !ci.hasElemsWrittenNilEvidence() &&
		!ci.hasZeroedSpareCap && ci.knownLenPlusOne <= 0 && ci.initConstIndices == 0 && ci.softInitConstIndices == 0 &&
		ci.overwrittenConstIndices == 0 && len(sb) == 0 {
		return
	}
	eid := ctx.paths.intern(elemPath)
	epf := facts[eid]
	if ci.allElemsHardNonNil {
		epf.allElemsHardNonNil = true
		epf.allElemsSoftNonNil = false
	} else if ci.allElemsSoftNonNil {
		epf.allElemsSoftNonNil = true
	}
	if ci.elemsZeroNilEvidence {
		epf.elemsZeroNilEvidence = true
		epf.allElemsHardNonNil = false
		epf.allElemsSoftNonNil = false
	}
	if ci.elemsWrittenNilMask != 0 {
		epf.elemsWrittenNilMask = ci.elemsWrittenNilMask
	}
	if ci.elemsOverflowWrittenNil {
		epf.elemsOverflowWrittenNil = true
	}
	if ci.hasZeroedSpareCap {
		epf.hasZeroedSpareCap = true
	}
	if ci.knownLenPlusOne > 0 {
		epf.knownLenPlusOne = ci.knownLenPlusOne
	}
	epf.initConstIndices = ci.initConstIndices
	epf.softInitConstIndices = ci.softInitConstIndices
	epf.overwrittenConstIndices = ci.overwrittenConstIndices
	if len(sb) > 0 {
		epf.sliceBases = removePathID(sb, eid)
	}
	if n, hasN := constContainerLen(elemPath, epf.knownLenPlusOne); !hasN || n > maxWrittenNilMaskElems {
		epf.foldWrittenNilMaskToOverflow()
	}
	facts[eid] = epf
}

func propagateCompositeLitElements(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preAssignFacts map[pathID]ptrFacts,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
) {
	info := ctx.pkg.TypesInfo
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return
	}
	switch u := contentType.Underlying().(type) {
	case *types.Struct:
		provided := make(map[*types.Var]ast.Expr, len(lit.Elts))
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					if fld, isVar := info.ObjectOf(keyID).(*types.Var); isVar {
						provided[fld] = kv.Value
					}
				}
			} else if i < u.NumFields() {
				provided[u.Field(i)] = elt
			}
		}
		for i := range u.NumFields() {
			fld := u.Field(i)
			fieldPath := basePath.appendField(fld)
			if fieldPath.depth > maxTrackedPathDepth {
				continue
			}
			valExpr, isProvided := provided[fld]
			if !isProvided {
				if isPtrOrMapType(fld.Type()) {
					resetFact(facts, ctx.paths.intern(fieldPath), ptrFacts{localNilEvidence: true, knownNil: true})
				} else if subSt, isStruct := fld.Type().Underlying().(*types.Struct); isStruct {
					markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
				} else if subArr, isArr := fld.Type().Underlying().(*types.Array); isArr {
					markZeroArrayElemsNilEvidence(ctx, facts, fieldPath, subArr)
				}
				continue
			}
			if isPtrOrMapType(fld.Type()) {
				rhsFact := evalAssignRHSFact(ctx, preAssignFacts, valExpr)
				resetFact(facts, ctx.paths.intern(fieldPath), rhsFact)
			}
			cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, preAssignFacts, valExpr)
			if len(cls) > 0 || len(ad) > 0 || len(recvs) > 0 {
				fid := ctx.paths.intern(fieldPath)
				fpf := facts[fid]
				fpf.closureLits = cls
				fpf.addrTargets = ad
				fpf.methodRecvPaths = recvs
				facts[fid] = fpf
			}
			if innerLit := extractCompositeLitForElem(info, fld.Type(), valExpr); innerLit != nil {
				propagateCompositeLitElements(ctx, facts, preAssignFacts, fieldPath, innerLit, fld.Type())
			} else if subSt := newStructElemType(info, valExpr); subSt != nil {
				markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
			} else if elemType, ok := makeSliceZeroElemType(info, valExpr); ok && typeContainsPtrOrMap(elemType) {
				fid := ctx.paths.intern(fieldPath)
				fpf := facts[fid]
				fpf.elemsZeroNilEvidence = true
				facts[fid] = fpf
			} else {
				applyNestedCompositeElemContainerFacts(ctx, facts, preAssignFacts, fieldPath, valExpr, fld.Type())
			}
		}

	case *types.Map:
		elemType := u.Elem()
		allHard := isPtrOrMapType(elemType)
		allSoft := isPtrOrMapType(elemType)
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				allHard = false
				allSoft = false
				continue
			}
			elemFact := evalCompositeElemFact(ctx, preAssignFacts, elemType, kv.Value)
			if !isHardProvenNonNil(elemFact) {
				allHard = false
			}
			if !isProvenNonNil(elemFact) {
				allSoft = false
			}
			constKey, hasKey := constantIndexKey(info, kv.Key)
			if !hasKey {
				continue
			}
			elemPath := basePath.appendConstIndex(constKey, elemType, true)
			if elemPath.depth > maxTrackedPathDepth {
				continue
			}
			if isPtrOrMapType(elemType) {
				resetFact(facts, ctx.paths.intern(elemPath), elemFact)
			}
			cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, preAssignFacts, kv.Value)
			if len(cls) > 0 || len(ad) > 0 || len(recvs) > 0 {
				eid := ctx.paths.intern(elemPath)
				epf := facts[eid]
				epf.closureLits = cls
				epf.addrTargets = ad
				epf.methodRecvPaths = recvs
				facts[eid] = epf
			}
			if innerLit := extractCompositeLitForElem(info, elemType, kv.Value); innerLit != nil {
				propagateCompositeLitElements(ctx, facts, preAssignFacts, elemPath, innerLit, elemType)
			} else if subSt := newStructElemType(info, kv.Value); subSt != nil {
				markZeroStructFieldsNilEvidence(ctx, facts, elemPath, subSt)
			} else if subElem, ok := makeSliceZeroElemType(info, kv.Value); ok && typeContainsPtrOrMap(subElem) {
				eid := ctx.paths.intern(elemPath)
				epf := facts[eid]
				epf.elemsZeroNilEvidence = true
				facts[eid] = epf
			} else {
				applyNestedCompositeElemContainerFacts(ctx, facts, preAssignFacts, elemPath, kv.Value, elemType)
			}
		}
		if basePath.depth <= maxTrackedPathDepth && (allHard || allSoft || len(lit.Elts) == 0 || isUnescapedLocalStorage(ctx, basePath)) {
			id := ctx.paths.intern(basePath)
			pf := facts[id]
			if allHard {
				pf.allElemsHardNonNil = true
				pf.allElemsSoftNonNil = false
			} else if allSoft {
				pf.allElemsSoftNonNil = true
			}
			if len(lit.Elts) == 0 {
				pf.knownLenPlusOne = 1
			}
			if isUnescapedLocalStorage(ctx, basePath) && !isContainerEscapedInScope(ctx.funcScope, basePath.root) {
				pf.localFreshContainer = true
			}
			if !pf.isEmpty() {
				facts[id] = pf
			}
		}

	case *types.Slice, *types.Array:
		var elemType types.Type
		fixedLen := int64(-1)
		_, isSliceLit := u.(*types.Slice)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		provided, keys, totalLen, hasOmitted, badKey := parseSeqCompositeLitElts(info, lit, fixedLen)
		allHard := !hasOmitted && isPtrOrMapType(elemType)
		allSoft := !hasOmitted && isPtrOrMapType(elemType)
		hasZeroOrNil := hasOmitted && isPtrOrMapType(elemType)
		var writtenNilMask uint16
		overflowWrittenNil := false
		var initMask, softMask, overMask uint64
		for _, idx := range keys {
			valExpr := provided[idx]
			elemFact := evalCompositeElemFact(ctx, preAssignFacts, elemType, valExpr)
			isHard := isHardProvenNonNil(elemFact)
			isSoft := isProvenNonNil(elemFact)
			isNil := isExplicitNilExpr(info, valExpr)
			hasNilEv := !isSoft && elemFact.localNilEvidence
			if !isHard {
				allHard = false
			}
			if !isSoft {
				allSoft = false
			}
			if isPtrOrMapType(elemType) {
				if isNil {
					hasZeroOrNil = true
				} else if hasNilEv {
					if !badKey && totalLen >= 0 && totalLen <= maxWrittenNilMaskElems && idx >= 0 && idx < maxWrittenNilMaskElems {
						writtenNilMask |= uint16(1) << uint(idx)
					} else {
						overflowWrittenNil = true
					}
				}
			}
			if !badKey && idx >= 0 && idx < maxZeroIndexedElems && isPtrOrMapType(elemType) {
				bit := uint64(1) << uint(idx)
				if isHard {
					initMask |= bit
				}
				if isSoft {
					softMask |= bit
				}
				if !isNil && !hasNilEv {
					overMask |= bit
				}
			}
			key := formatConstantKey(constant.MakeInt64(idx))
			elemPath := basePath.appendConstIndex(key, elemType, false)
			if elemPath.depth > maxTrackedPathDepth {
				continue
			}
			if isPtrOrMapType(elemType) {
				resetFact(facts, ctx.paths.intern(elemPath), elemFact)
			}
			cls, ad, recvs := evalAssignRHSClosuresAndAddrs(ctx, preAssignFacts, valExpr)
			if len(cls) > 0 || len(ad) > 0 || len(recvs) > 0 {
				eid := ctx.paths.intern(elemPath)
				epf := facts[eid]
				epf.closureLits = cls
				epf.addrTargets = ad
				epf.methodRecvPaths = recvs
				facts[eid] = epf
			}
			if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
				propagateCompositeLitElements(ctx, facts, preAssignFacts, elemPath, innerLit, elemType)
			} else if subSt := newStructElemType(info, valExpr); subSt != nil {
				markZeroStructFieldsNilEvidence(ctx, facts, elemPath, subSt)
			} else if subElem, ok := makeSliceZeroElemType(info, valExpr); ok && typeContainsPtrOrMap(subElem) {
				eid := ctx.paths.intern(elemPath)
				epf := facts[eid]
				epf.elemsZeroNilEvidence = true
				facts[eid] = epf
			} else {
				applyNestedCompositeElemContainerFacts(ctx, facts, preAssignFacts, elemPath, valExpr, elemType)
			}
		}
		if hasOmitted && !badKey && totalLen <= maxZeroIndexedElems {
			for idx := range totalLen {
				if _, ok := provided[idx]; ok {
					continue
				}
				key := formatConstantKey(constant.MakeInt64(idx))
				elemPath := basePath.appendConstIndex(key, elemType, false)
				if elemPath.depth > maxTrackedPathDepth {
					continue
				}
				if isPtrOrMapType(elemType) {
					resetFact(facts, ctx.paths.intern(elemPath), ptrFacts{localNilEvidence: true, knownNil: true})
				} else if subSt, isStruct := elemType.Underlying().(*types.Struct); isStruct {
					markZeroStructFieldsNilEvidence(ctx, facts, elemPath, subSt)
				} else if subArr, isArr := elemType.Underlying().(*types.Array); isArr {
					markZeroArrayElemsNilEvidence(ctx, facts, elemPath, subArr)
				}
			}
		}
		if basePath.depth <= maxTrackedPathDepth {
			id := ctx.paths.intern(basePath)
			pf := facts[id]
			if allHard {
				pf.allElemsHardNonNil = true
				pf.allElemsSoftNonNil = false
			} else if allSoft {
				pf.allElemsSoftNonNil = true
			}
			if hasZeroOrNil && !allHard && !allSoft {
				pf.elemsZeroNilEvidence = true
			}
			if !allHard && !allSoft {
				if writtenNilMask != 0 {
					pf.elemsWrittenNilMask = writtenNilMask
				}
				if overflowWrittenNil {
					pf.elemsOverflowWrittenNil = true
				}
			}
			if !badKey && totalLen >= 0 {
				pf.knownLenPlusOne = int(totalLen) + 1
				pf.initConstIndices = initMask
				pf.softInitConstIndices = softMask
				pf.overwrittenConstIndices = overMask
			}
			if n, hasN := constContainerLen(basePath, pf.knownLenPlusOne); !hasN || n > maxWrittenNilMaskElems {
				pf.foldWrittenNilMaskToOverflow()
			}
			if isSliceLit && isUnescapedLocalStorage(ctx, basePath) && !isContainerEscapedInScope(ctx.funcScope, basePath.root) {
				pf.localFreshContainer = true
			}
			if !pf.isEmpty() {
				facts[id] = pf
			}
		}
	}
}

func markZeroArrayElemsNilEvidence(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	basePath guardPath,
	arr *types.Array,
) {
	if arr == nil || arr.Len() <= 0 || arr.Len() > maxZeroIndexedElems {
		return
	}
	elemType := arr.Elem()
	for idx := range arr.Len() {
		key := formatConstantKey(constant.MakeInt64(idx))
		elemPath := basePath.appendConstIndex(key, elemType, false)
		if elemPath.depth > maxTrackedPathDepth {
			continue
		}
		if isPtrOrMapType(elemType) {
			resetFact(facts, ctx.paths.intern(elemPath), ptrFacts{localNilEvidence: true, knownNil: true})
		} else if subSt, isStruct := elemType.Underlying().(*types.Struct); isStruct {
			markZeroStructFieldsNilEvidence(ctx, facts, elemPath, subSt)
		} else if subArr, isArr := elemType.Underlying().(*types.Array); isArr {
			markZeroArrayElemsNilEvidence(ctx, facts, elemPath, subArr)
		}
	}
}

// applyRangeValueCompositeLitFacts sets the loop-entry fact for the range value
// variable `v` in `for _, v := range X` when X is an inline slice/array/map
// composite literal or a tracked path with allElemsNonNil == true (Policy
// [R-COPY] / F2-09).
func applyRangeValueCompositeLitFacts(
	ctx *fileGuardCtx,
	s *ast.RangeStmt,
	preLoopFacts map[pathID]ptrFacts,
	loopFacts map[pathID]ptrFacts,
) {
	if ctx == nil || s == nil || s.Value == nil || isBlankIdent(unwrapParens(s.Value)) {
		return
	}
	info := ctx.pkg.TypesInfo
	valPath, st := resolveGuardPath(info, s.Value)
	if st != pathOK {
		return
	}
	allHard, allSoft, hasNilEv := classifyRangeSourceFacts(ctx, s.X, preLoopFacts, loopFacts)
	valID := ctx.paths.intern(valPath)
	switch {
	case allHard:
		resetFact(loopFacts, valID, ptrFacts{nonNilOrigin: "all-non-nil composite literal range", softNonNil: false})
	case allSoft:
		resetFact(loopFacts, valID, ptrFacts{nonNilOrigin: "all-non-nil composite literal range", softNonNil: true})
	case hasNilEv:
		resetFact(loopFacts, valID, ptrFacts{
			localNilEvidence: true,
		})
	}
}

type containerElemsInfo struct {
	allElemsHardNonNil      bool
	allElemsSoftNonNil      bool
	elemsZeroNilEvidence    bool
	elemsWrittenNilMask     uint16
	elemsOverflowWrittenNil bool
	hasZeroedSpareCap       bool
	localFreshContainer     bool
	knownLenPlusOne         int // 0 = unknown; n+1 = exact compile-time len n >= 0
	initConstIndices        uint64
	softInitConstIndices    uint64
	overwrittenConstIndices uint64
}

func (ci containerElemsInfo) hasAllElemsNonNil() bool {
	return ci.allElemsHardNonNil || ci.allElemsSoftNonNil
}

func (ci containerElemsInfo) hasElemsWrittenNilEvidence() bool {
	return ci.elemsWrittenNilMask != 0 || ci.elemsOverflowWrittenNil
}

func (ci *containerElemsInfo) normalizeWrittenNil() {
	if ci.knownLenPlusOne == 0 || ci.knownLenPlusOne-1 > maxWrittenNilMaskElems {
		if ci.elemsWrittenNilMask != 0 {
			ci.elemsOverflowWrittenNil = true
			ci.elemsWrittenNilMask = 0
		}
	}
}

func shiftAndPromoteContainerSlice(
	baseInfo containerElemsInfo,
	baseKnownLen int,
	loConst int64,
	hasLoConst bool,
	outLen int,
	outSpareCap bool,
	outFresh bool,
) containerElemsInfo {
	if outLen == 1 {
		return containerElemsInfo{
			allElemsHardNonNil:  true,
			hasZeroedSpareCap:   outSpareCap,
			localFreshContainer: outFresh,
			knownLenPlusOne:     1,
		}
	}
	outAllHard := baseInfo.allElemsHardNonNil
	outAllSoft := !outAllHard && baseInfo.allElemsSoftNonNil
	outZeroEv := baseInfo.elemsZeroNilEvidence
	outOverflowWritten := baseInfo.elemsOverflowWrittenNil
	var outWrittenMask uint16
	var initMask, softMask, overMask uint64

	baseInit := baseInfo.initConstIndices
	baseSoft := baseInfo.softInitConstIndices | baseInfo.initConstIndices
	baseOver := baseInfo.overwrittenConstIndices
	if baseKnownLen > 1 {
		if bMask, bok := fullConstIndexMask(baseKnownLen - 1); bok {
			if baseInfo.allElemsHardNonNil {
				baseInit |= bMask
				baseSoft |= bMask
				baseOver |= bMask
			} else if baseInfo.allElemsSoftNonNil {
				baseSoft |= bMask
				baseOver |= bMask
			}
		}
	}

	lPrime := -1
	var mask uint64
	hasMask := false
	if outLen > 1 {
		lPrime = outLen - 1
		mask, hasMask = fullConstIndexMask(lPrime)
	}
	inKnownBounds := lPrime >= 1 && baseKnownLen > 0 && hasLoConst && loConst >= 0 && int64(baseKnownLen-1) >= loConst+int64(lPrime)

	if hasLoConst && loConst >= 0 {
		if loConst < maxZeroIndexedElems {
			shiftedInit := baseInit >> uint(loConst)
			shiftedSoft := baseSoft >> uint(loConst)
			if hasMask {
				initMask = shiftedInit & mask
				softMask = shiftedSoft & mask
			} else {
				initMask = shiftedInit
				softMask = shiftedSoft
			}
			if inKnownBounds && hasMask {
				overMask = (baseOver >> uint(loConst)) & mask
			}
		}
		if inKnownBounds {
			if loConst < maxWrittenNilMaskElems {
				shiftedWritten := baseInfo.elemsWrittenNilMask >> uint(loConst)
				if lPrime <= maxWrittenNilMaskElems {
					wMask := uint16((uint32(1) << uint(lPrime)) - 1)
					outWrittenMask = shiftedWritten & wMask
				} else if shiftedWritten != 0 {
					outOverflowWritten = true
				}
			}
		} else if baseInfo.elemsWrittenNilMask != 0 {
			outOverflowWritten = true
		}
	} else if baseInfo.elemsWrittenNilMask != 0 {
		outOverflowWritten = true
	}

	if hasMask {
		if outAllHard {
			initMask = mask
			softMask = mask
			overMask = mask
		} else if outAllSoft {
			softMask = mask
			if inKnownBounds {
				overMask = mask
			}
		}
		if !outAllHard && initMask&mask == mask {
			outAllHard = true
			outAllSoft = false
			outZeroEv = false
			outWrittenMask = 0
			outOverflowWritten = false
		} else if !outAllHard && !outAllSoft && softMask&mask == mask {
			outAllSoft = true
			outZeroEv = false
			outWrittenMask = 0
			outOverflowWritten = false
		} else if overMask&mask == mask {
			outZeroEv = false
			if lPrime <= maxWrittenNilMaskElems {
				outOverflowWritten = false
			}
		}
	}

	if outAllHard || outAllSoft {
		outZeroEv = false
		outWrittenMask = 0
		outOverflowWritten = false
	}
	res := containerElemsInfo{
		allElemsHardNonNil:      outAllHard,
		allElemsSoftNonNil:      outAllSoft,
		elemsZeroNilEvidence:    outZeroEv,
		elemsWrittenNilMask:     outWrittenMask,
		elemsOverflowWrittenNil: outOverflowWritten,
		hasZeroedSpareCap:       outSpareCap,
		localFreshContainer:     outFresh,
		knownLenPlusOne:         outLen,
		initConstIndices:        initMask,
		softInitConstIndices:    softMask,
		overwrittenConstIndices: overMask,
	}
	res.normalizeWrittenNil()
	return res
}

type containerElemsEnv struct {
	info                    *types.Info
	paths                   *pathTable
	eq                      eqPartition
	isElemHardNonNil        func(elemType types.Type, expr ast.Expr) bool
	isElemSoftNonNil        func(elemType types.Type, expr ast.Expr) bool
	isElemNilEvidence       func(elemType types.Type, expr ast.Expr) bool
	lookupAllElemsHard      func(pathID) bool
	lookupAllElemsSoft      func(pathID) bool
	lookupElemsZeroNil      func(pathID) bool
	lookupElemsWrittenNil   func(pathID) (uint16, bool)
	lookupHasZeroedSpareCap func(pathID) bool
	lookupLocalFresh        func(pathID) bool
	lookupKnownLen          func(pathID) int // returns knownLenPlusOne (0 = unknown)
	lookupConstMasks        func(pathID) (init, soft, overwritten uint64)
}

func containerPtrOrMapElemType(t types.Type) (types.Type, bool) {
	if t == nil {
		return nil, false
	}
	if ptr, isPtr := t.Underlying().(*types.Pointer); isPtr {
		t = ptr.Elem()
	}
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return u.Elem(), isPtrOrMapType(u.Elem())
	case *types.Array:
		return u.Elem(), isPtrOrMapType(u.Elem())
	case *types.Map:
		return u.Elem(), isPtrOrMapType(u.Elem())
	default:
		return nil, false
	}
}

func nonNegIntConst(info *types.Info, expr ast.Expr) (int64, bool) {
	if info == nil || expr == nil {
		return 0, false
	}
	tv, ok := info.Types[unwrapParens(expr)]
	if !ok || tv.Value == nil {
		return 0, false
	}
	v, exact := constant.Int64Val(constant.ToInt(tv.Value))
	if !exact || v < 0 {
		return 0, false
	}
	return v, true
}

func exprSameContainerOrEq(env containerElemsEnv, a, b ast.Expr) bool {
	if a == nil || b == nil {
		return false
	}
	pa, sa := decomposePath(env.info, a)
	pb, sb := decomposePath(env.info, b)
	if sa != pathOK || sb != pathOK {
		return false
	}
	if pa.equal(pb) {
		return true
	}
	if env.paths == nil || env.eq.isEmpty() {
		return false
	}
	return containsGuardPath(expandContainerAliases(env.paths, env.eq, pa), pb)
}

func isLenOfBaseExpr(env containerElemsEnv, baseExpr, expr ast.Expr) bool {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return false
	}
	bName, isBuiltin := resolveBuiltinCallName(env.info, call)
	if !isBuiltin || bName != "len" {
		return false
	}
	return exprSameContainerOrEq(env, baseExpr, call.Args[0])
}

func isHighBoundWithinSliceLen(env containerElemsEnv, baseExpr ast.Expr, baseKnownLenPlusOne int, hi ast.Expr) bool {
	if hi == nil {
		return true
	}
	if hiConst, ok := nonNegIntConst(env.info, hi); ok {
		if hiConst == 0 {
			return true
		}
		if baseKnownLenPlusOne > 0 && hiConst <= int64(baseKnownLenPlusOne-1) {
			return true
		}
		return false
	}
	if isLenOfBaseExpr(env, baseExpr, hi) {
		return true
	}
	if bin, ok := unwrapParens(hi).(*ast.BinaryExpr); ok && bin.Op == token.SUB {
		if _, isNonNeg := nonNegIntConst(env.info, bin.Y); isNonNeg && isLenOfBaseExpr(env, baseExpr, bin.X) {
			return true
		}
	}
	return false
}

func isCapProvablyLeqLen(env containerElemsEnv, lenExpr, capExpr ast.Expr) bool {
	if lenExpr == nil || capExpr == nil {
		return true
	}
	if lenC, lenOK := nonNegIntConst(env.info, lenExpr); lenOK {
		if capC, capOK := nonNegIntConst(env.info, capExpr); capOK {
			return capC <= lenC
		}
	}
	return exprSameContainerOrEq(env, lenExpr, capExpr)
}

func isSameLocalOrParamIdent(info *types.Info, a, b ast.Expr) bool {
	if info == nil || a == nil || b == nil {
		return false
	}
	ia, okA := unwrapParens(a).(*ast.Ident)
	ib, okB := unwrapParens(b).(*ast.Ident)
	if !okA || !okB {
		return false
	}
	va, okVA := info.ObjectOf(ia).(*types.Var)
	vb, okVB := info.ObjectOf(ib).(*types.Var)
	return okVA && okVB && va != nil && va == vb && !isPackageScopeVar(va)
}

func isEmptyResliceExpr(info *types.Info, sl *ast.SliceExpr) bool {
	if sl == nil || sl.High == nil {
		return false
	}
	if hiC, hiOK := nonNegIntConst(info, sl.High); hiOK {
		if hiC == 0 {
			return true
		}
		if sl.Low != nil {
			if loC, loOK := nonNegIntConst(info, sl.Low); loOK && loC == hiC {
				return true
			}
		}
	}
	if sl.Low != nil && isSameLocalOrParamIdent(info, sl.Low, sl.High) {
		return true
	}
	return false
}

func evalContainerElemsExpr(env containerElemsEnv, expr ast.Expr, expectedType types.Type) containerElemsInfo {
	if expr == nil || env.info == nil {
		return containerElemsInfo{}
	}
	e := unwrapParens(expr)
	t := env.info.TypeOf(e)
	if t == nil {
		t = expectedType
	}
	isSoft := func(elemType types.Type, ve ast.Expr) bool {
		if env.isElemHardNonNil != nil && env.isElemHardNonNil(elemType, ve) {
			return true
		}
		return env.isElemSoftNonNil != nil && env.isElemSoftNonNil(elemType, ve)
	}
	// Type conversion (e.g., `[]*T(nil)`, `map[K]*V(nil)`, `MySlice(xs)`,
	// Go 1.20+ slice-to-array value conversion `[N]*T(s)`, Go 1.17+ `(*[N]*T)(s)`).
	if call, ok := e.(*ast.CallExpr); ok && len(call.Args) == 1 {
		if tv, isType := env.info.Types[call.Fun]; isType && tv.IsType() {
			if isExplicitNilExpr(env.info, call.Args[0]) {
				if _, isPtrElem := containerPtrOrMapElemType(t); isPtrElem {
					return containerElemsInfo{allElemsHardNonNil: true, knownLenPlusOne: 1, localFreshContainer: true}
				}
				return containerElemsInfo{}
			}
			// Go 1.20+ slice-to-array value conversion `[N]*T(s)`: independent-storage
			// value array of compile-time length N with no spare capacity.
			if t != nil {
				if dstArr, isArr := t.Underlying().(*types.Array); isArr {
					srcType := env.info.TypeOf(call.Args[0])
					if srcType != nil {
						if _, isSrcSlice := srcType.Underlying().(*types.Slice); isSrcSlice {
							n := dstArr.Len()
							if n < 0 {
								return containerElemsInfo{}
							}
							if !isPtrOrMapType(dstArr.Elem()) {
								return containerElemsInfo{knownLenPlusOne: int(n) + 1}
							}
							if n == 0 {
								return containerElemsInfo{
									allElemsHardNonNil: true,
									knownLenPlusOne:    1,
								}
							}
							srcInfo := evalContainerElemsExpr(env, call.Args[0], nil)
							return shiftAndPromoteContainerSlice(srcInfo, srcInfo.knownLenPlusOne, 0, true, int(n)+1, false, false)
						}
					}
				}
			}
			ci := evalContainerElemsExpr(env, call.Args[0], t)
			ci.localFreshContainer = false
			if isNonEmptySliceToArrayPtrConv(env.info, call) && t != nil {
				if ptr, ok := t.Underlying().(*types.Pointer); ok {
					if arr, ok := ptr.Elem().Underlying().(*types.Array); ok && arr.Len() >= 0 {
						return shiftAndPromoteContainerSlice(ci, ci.knownLenPlusOne, 0, true, int(arr.Len())+1, false, false)
					}
				}
			}
			return ci
		}
	}
	// Direct `nil` assigned to slice/map container.
	if isExplicitNilExpr(env.info, e) {
		ct := expectedType
		if ct == nil {
			ct = t
		}
		if _, isPtrElem := containerPtrOrMapElemType(ct); isPtrElem {
			return containerElemsInfo{allElemsHardNonNil: true, knownLenPlusOne: 1, localFreshContainer: true}
		}
		return containerElemsInfo{}
	}
	// Composite literal (`[]*T{}`, `[]*T{{}, &T{}}`, `[2]*T{{}, {}}`, `map[K]*V{}`).
	if lit := extractCompositeLit(env.info, e); lit != nil {
		contentType := compositeLitContentType(env.info, lit, expectedType)
		if contentType == nil {
			return containerElemsInfo{}
		}
		switch u := contentType.Underlying().(type) {
		case *types.Map:
			elemType := u.Elem()
			if !isPtrOrMapType(elemType) {
				return containerElemsInfo{}
			}
			if len(lit.Elts) == 0 {
				return containerElemsInfo{allElemsHardNonNil: true, knownLenPlusOne: 1, localFreshContainer: true}
			}
			allHard := true
			allSoft := true
			hasNilEv := false
			hasWrittenEv := false
			for _, elt := range lit.Elts {
				kv, isKV := elt.(*ast.KeyValueExpr)
				if !isKV {
					allHard = false
					allSoft = false
					continue
				}
				hardOK := env.isElemHardNonNil != nil && env.isElemHardNonNil(elemType, kv.Value)
				softOK := hardOK || isSoft(elemType, kv.Value)
				if !hardOK {
					allHard = false
				}
				if !softOK {
					allSoft = false
				}
				if isExplicitNilExpr(env.info, kv.Value) {
					hasNilEv = true
				} else if !softOK && env.isElemNilEvidence != nil && env.isElemNilEvidence(elemType, kv.Value) {
					hasWrittenEv = true
				}
			}
			return containerElemsInfo{
				allElemsHardNonNil:      allHard,
				allElemsSoftNonNil:      !allHard && allSoft,
				elemsZeroNilEvidence:    hasNilEv && !allHard && !allSoft,
				elemsOverflowWrittenNil: hasWrittenEv && !allHard && !allSoft,
				localFreshContainer:     true,
			}

		case *types.Slice, *types.Array:
			var elemType types.Type
			fixedLen := int64(-1)
			_, isSliceLit := u.(*types.Slice)
			if arr, isArr := u.(*types.Array); isArr {
				elemType = arr.Elem()
				fixedLen = arr.Len()
			} else {
				elemType = u.(*types.Slice).Elem()
			}
			provided, keys, totalLen, hasOmitted, badKey := parseSeqCompositeLitElts(env.info, lit, fixedLen)
			knownLen := 0
			if !badKey && totalLen >= 0 {
				knownLen = int(totalLen) + 1
			}
			if !isPtrOrMapType(elemType) {
				return containerElemsInfo{knownLenPlusOne: knownLen}
			}
			if !hasOmitted && totalLen == 0 {
				return containerElemsInfo{allElemsHardNonNil: true, knownLenPlusOne: 1, localFreshContainer: isSliceLit}
			}
			allHard := !hasOmitted
			allSoft := !hasOmitted
			hasNilEv := hasOmitted
			var writtenMask uint16
			overflowWritten := false
			var initMask, softMask, overMask uint64
			for _, idx := range keys {
				valExpr := provided[idx]
				hardOK := env.isElemHardNonNil != nil && env.isElemHardNonNil(elemType, valExpr)
				softOK := hardOK || isSoft(elemType, valExpr)
				isNil := isExplicitNilExpr(env.info, valExpr)
				elemNilEv := !softOK && env.isElemNilEvidence != nil && env.isElemNilEvidence(elemType, valExpr)
				if !hardOK {
					allHard = false
				}
				if !softOK {
					allSoft = false
				}
				if isNil {
					hasNilEv = true
				} else if elemNilEv {
					if !badKey && totalLen >= 0 && totalLen <= maxWrittenNilMaskElems && idx >= 0 && idx < maxWrittenNilMaskElems {
						writtenMask |= uint16(1) << uint(idx)
					} else {
						overflowWritten = true
					}
				}
				if !badKey && idx >= 0 && idx < maxZeroIndexedElems {
					bit := uint64(1) << uint(idx)
					if hardOK {
						initMask |= bit
					}
					if softOK {
						softMask |= bit
					}
					if !isNil && !elemNilEv {
						overMask |= bit
					}
				}
			}
			res := containerElemsInfo{
				allElemsHardNonNil:      allHard,
				allElemsSoftNonNil:      !allHard && allSoft,
				elemsZeroNilEvidence:    hasNilEv && !allHard && !allSoft,
				elemsWrittenNilMask:     writtenMask,
				elemsOverflowWrittenNil: overflowWritten,
				localFreshContainer:     isSliceLit,
				knownLenPlusOne:         knownLen,
				initConstIndices:        initMask,
				softInitConstIndices:    softMask,
				overwrittenConstIndices: overMask,
			}
			if res.hasAllElemsNonNil() {
				res.elemsWrittenNilMask = 0
				res.elemsOverflowWrittenNil = false
			}
			res.normalizeWrittenNil()
			return res
		}
		return containerElemsInfo{}
	}
	// Builtin `make` / `append`.
	if call, ok := e.(*ast.CallExpr); ok {
		if bName, isBuiltin := resolveBuiltinCallName(env.info, call); isBuiltin {
			switch bName {
			case "new":
				if arr := newArrayElemType(env.info, call); arr != nil && arr.Len() >= 0 {
					isPtrElem := isPtrOrMapType(arr.Elem())
					if arr.Len() == 0 {
						return containerElemsInfo{
							allElemsHardNonNil: isPtrElem,
							knownLenPlusOne:    1,
						}
					}
					return containerElemsInfo{
						elemsZeroNilEvidence: isPtrElem,
						knownLenPlusOne:      int(arr.Len()) + 1,
					}
				}
			case "make":
				ct := env.info.TypeOf(call)
				if ct == nil {
					return containerElemsInfo{}
				}
				switch u := ct.Underlying().(type) {
				case *types.Slice:
					if len(call.Args) >= 2 {
						isPtrElem := isPtrOrMapType(u.Elem())
						hasSpareCap := len(call.Args) >= 3 && !isCapProvablyLeqLen(env, call.Args[1], call.Args[2])
						if n, isConst := nonNegIntConst(env.info, call.Args[1]); isConst {
							if n == 0 {
								return containerElemsInfo{
									allElemsHardNonNil:  isPtrElem,
									hasZeroedSpareCap:   hasSpareCap && isPtrElem,
									localFreshContainer: true,
									knownLenPlusOne:     1,
								}
							}
							return containerElemsInfo{
								elemsZeroNilEvidence: isPtrElem,
								hasZeroedSpareCap:    hasSpareCap && isPtrElem,
								localFreshContainer:  true,
								knownLenPlusOne:      int(n) + 1,
							}
						}
						return containerElemsInfo{
							elemsZeroNilEvidence: isPtrElem,
							hasZeroedSpareCap:    hasSpareCap && isPtrElem,
							localFreshContainer:  true,
						}
					}
				case *types.Map:
					if isPtrOrMapType(u.Elem()) {
						return containerElemsInfo{allElemsHardNonNil: true, knownLenPlusOne: 1, localFreshContainer: true}
					}
				}
			case "append":
				if len(call.Args) >= 1 {
					ct := env.info.TypeOf(call)
					if ct == nil {
						return containerElemsInfo{}
					}
					sl, isSlice := ct.Underlying().(*types.Slice)
					if !isSlice || !isPtrOrMapType(sl.Elem()) {
						return containerElemsInfo{}
					}
					baseInfo := evalContainerElemsExpr(env, call.Args[0], ct)
					if len(call.Args) == 1 {
						return baseInfo
					}
					if call.Ellipsis.IsValid() {
						if len(call.Args) != 2 {
							return containerElemsInfo{}
						}
						otherInfo := evalContainerElemsExpr(env, call.Args[1], ct)
						knownLen := 0
						initMask := baseInfo.initConstIndices
						softMask := baseInfo.softInitConstIndices | baseInfo.initConstIndices
						var overMask uint64
						if baseInfo.knownLenPlusOne > 0 {
							if bMask, ok := fullConstIndexMask(baseInfo.knownLenPlusOne - 1); ok {
								if baseInfo.allElemsHardNonNil {
									initMask |= bMask
									softMask |= bMask
								} else if baseInfo.allElemsSoftNonNil {
									softMask |= bMask
								}
							}
						}
						var writtenMask uint16
						overflowWritten := baseInfo.elemsOverflowWrittenNil || otherInfo.elemsOverflowWrittenNil
						if baseInfo.knownLenPlusOne > 0 && otherInfo.knownLenPlusOne > 0 {
							baseLen := baseInfo.knownLenPlusOne - 1
							otherLen := otherInfo.knownLenPlusOne - 1
							totalLen := baseLen + otherLen
							knownLen = totalLen + 1
							overMask = baseInfo.overwrittenConstIndices
							if bMask, ok := fullConstIndexMask(baseLen); ok {
								if baseInfo.allElemsHardNonNil {
									initMask |= bMask
									softMask |= bMask
									overMask |= bMask
								} else if baseInfo.allElemsSoftNonNil {
									softMask |= bMask
									overMask |= bMask
								} else if !baseInfo.elemsZeroNilEvidence && !baseInfo.elemsOverflowWrittenNil {
									overMask |= bMask &^ uint64(baseInfo.elemsWrittenNilMask)
								}
							}
							otherInit := otherInfo.initConstIndices
							otherSoft := otherInfo.softInitConstIndices | otherInfo.initConstIndices
							otherOver := otherInfo.overwrittenConstIndices
							if oMask, ok := fullConstIndexMask(otherLen); ok {
								if otherInfo.allElemsHardNonNil {
									otherInit |= oMask
									otherSoft |= oMask
									otherOver |= oMask
								} else if otherInfo.allElemsSoftNonNil {
									otherSoft |= oMask
									otherOver |= oMask
								} else if !otherInfo.elemsZeroNilEvidence && !otherInfo.elemsOverflowWrittenNil {
									otherOver |= oMask &^ uint64(otherInfo.elemsWrittenNilMask)
								}
							}
							if baseLen < maxZeroIndexedElems {
								initMask |= otherInit << uint(baseLen)
								softMask |= otherSoft << uint(baseLen)
								overMask |= otherOver << uint(baseLen)
							}
							if totalLen <= maxWrittenNilMaskElems {
								writtenMask = baseInfo.elemsWrittenNilMask | (otherInfo.elemsWrittenNilMask << uint(baseLen))
							} else if baseInfo.elemsWrittenNilMask != 0 || otherInfo.elemsWrittenNilMask != 0 {
								overflowWritten = true
							}
						} else if baseInfo.elemsWrittenNilMask != 0 || otherInfo.elemsWrittenNilMask != 0 {
							overflowWritten = true
						}
						allHard := baseInfo.allElemsHardNonNil && otherInfo.allElemsHardNonNil
						allSoft := !allHard && baseInfo.hasAllElemsNonNil() && otherInfo.hasAllElemsNonNil()
						res := containerElemsInfo{
							allElemsHardNonNil:      allHard,
							allElemsSoftNonNil:      allSoft,
							elemsZeroNilEvidence:    !allHard && !allSoft && (baseInfo.elemsZeroNilEvidence || otherInfo.elemsZeroNilEvidence),
							elemsWrittenNilMask:     writtenMask,
							elemsOverflowWrittenNil: overflowWritten,
							hasZeroedSpareCap:       false,
							localFreshContainer:     baseInfo.localFreshContainer,
							knownLenPlusOne:         knownLen,
							initConstIndices:        initMask,
							softInitConstIndices:    softMask,
							overwrittenConstIndices: overMask,
						}
						if res.hasAllElemsNonNil() {
							res.elemsWrittenNilMask = 0
							res.elemsOverflowWrittenNil = false
						}
						res.normalizeWrittenNil()
						return res
					}
					allHard := baseInfo.allElemsHardNonNil
					allSoftBase := baseInfo.hasAllElemsNonNil()
					zeroEv := baseInfo.elemsZeroNilEvidence
					writtenMask := baseInfo.elemsWrittenNilMask
					overflowWritten := baseInfo.elemsOverflowWrittenNil
					initMask := baseInfo.initConstIndices
					softMask := baseInfo.softInitConstIndices | baseInfo.initConstIndices
					var overMask uint64
					baseLen := -1
					totalLen := -1
					if baseInfo.knownLenPlusOne > 0 {
						overMask = baseInfo.overwrittenConstIndices
						baseLen = baseInfo.knownLenPlusOne - 1
						totalLen = baseLen + (len(call.Args) - 1)
						if mask, ok := fullConstIndexMask(baseLen); ok {
							if baseInfo.allElemsHardNonNil {
								initMask |= mask
								softMask |= mask
								overMask |= mask
							} else if baseInfo.allElemsSoftNonNil {
								softMask |= mask
								overMask |= mask
							}
						}
					}
					for j, arg := range call.Args[1:] {
						hardOK := env.isElemHardNonNil != nil && env.isElemHardNonNil(sl.Elem(), arg)
						softOK := hardOK || isSoft(sl.Elem(), arg)
						isNil := isExplicitNilExpr(env.info, arg)
						elemNilEv := !softOK && env.isElemNilEvidence != nil && env.isElemNilEvidence(sl.Elem(), arg)
						if !hardOK {
							allHard = false
						}
						if !softOK {
							allSoftBase = false
						}
						if isNil || elemNilEv {
							if baseLen >= 0 && totalLen <= maxWrittenNilMaskElems && baseLen+j < maxWrittenNilMaskElems {
								writtenMask |= uint16(1) << uint(baseLen+j)
							} else {
								overflowWritten = true
							}
						}
						if baseLen >= 0 && baseLen+j < maxZeroIndexedElems {
							bit := uint64(1) << uint(baseLen+j)
							if hardOK {
								initMask |= bit
							}
							if softOK {
								softMask |= bit
							}
							if !isNil && !elemNilEv {
								overMask |= bit
							}
						}
					}
					knownLen := 0
					if baseLen >= 0 {
						knownLen = totalLen + 1
					}
					allSoft := !allHard && allSoftBase
					res := containerElemsInfo{
						allElemsHardNonNil:      allHard,
						allElemsSoftNonNil:      allSoft,
						elemsZeroNilEvidence:    !allHard && !allSoft && zeroEv,
						elemsWrittenNilMask:     writtenMask,
						elemsOverflowWrittenNil: overflowWritten,
						hasZeroedSpareCap:       false,
						localFreshContainer:     baseInfo.localFreshContainer,
						knownLenPlusOne:         knownLen,
						initConstIndices:        initMask,
						softInitConstIndices:    softMask,
						overwrittenConstIndices: overMask,
					}
					if res.hasAllElemsNonNil() {
						res.elemsWrittenNilMask = 0
						res.elemsOverflowWrittenNil = false
					}
					res.normalizeWrittenNil()
					return res
				}
			}
			return containerElemsInfo{}
		}
	}
	// Slice expression `s[lo:hi]` / `s[lo:hi:max]`.
	if sl, ok := e.(*ast.SliceExpr); ok {
		if _, isPtrElem := containerPtrOrMapElemType(t); !isPtrElem {
			return containerElemsInfo{}
		}
		baseExpr := unwrapParens(sl.X)
		baseType := env.info.TypeOf(baseExpr)
		baseInfo := evalContainerElemsExpr(env, baseExpr, nil)
		isArrBase := isArrayOrArrayPtrType(baseType)
		outSpareCap := baseInfo.hasZeroedSpareCap && !isArrBase && !isFullCapSliceExpr(env.info, sl)
		outFresh := baseInfo.localFreshContainer && !isArrBase
		// Empty reslice (`s[:0]`, `s[0:0]`, `s[k:k]`): knownConstLen == 0 sets
		// allElemsHardNonNil = true and clears elemsZeroNilEvidence (Policy [R-COPY]).
		if isEmptyResliceExpr(env.info, sl) {
			return containerElemsInfo{
				allElemsHardNonNil:  true,
				hasZeroedSpareCap:   outSpareCap,
				localFreshContainer: outFresh,
				knownLenPlusOne:     1,
			}
		}
		baseKnownLen := baseInfo.knownLenPlusOne
		if baseKnownLen == 0 && baseType != nil {
			bt := baseType
			if ptr, isPtr := bt.Underlying().(*types.Pointer); isPtr {
				bt = ptr.Elem()
			}
			if arr, isArr := bt.Underlying().(*types.Array); isArr && arr.Len() >= 0 {
				baseKnownLen = int(arr.Len()) + 1
			}
		}
		safe := isArrBase || isHighBoundWithinSliceLen(env, baseExpr, baseKnownLen, sl.High)
		outLen := 0
		loConst, hasLoConst := int64(0), sl.Low == nil
		if !hasLoConst {
			loConst, hasLoConst = nonNegIntConst(env.info, sl.Low)
		}
		if sl.High == nil || isLenOfBaseExpr(env, baseExpr, sl.High) {
			if hasLoConst && baseKnownLen > 0 && int64(baseKnownLen-1) >= loConst {
				outLen = int(int64(baseKnownLen-1)-loConst) + 1
			}
		} else if hiConst, hasHiConst := nonNegIntConst(env.info, sl.High); hasHiConst && hasLoConst && hiConst >= loConst {
			outLen = int(hiConst-loConst) + 1
		}
		if !safe {
			// Reslicing past provable len(s) clears allElems* and injects
			// elemsZeroNilEvidence ONLY when hasZeroedSpareCap(s) holds AND the
			// reslice provably exposes zeroed spare capacity:
			//   (i) knownConstLen == 0 with hi not provably compile-time constant 0, OR
			//   (ii) knownConstLen >= 0 and hi is a compile-time constant > knownConstLen.
			// Constant-bound reslices (`items[:2]`, `items[1:3]`) STILL record
			// knownConstLen = hi - lo so subsequent constant-index writes can
			// prove allElemsHardNonNil or clear elemsZeroNilEvidence.
			provablyExposesZeroedCap := false
			if baseInfo.hasZeroedSpareCap && baseKnownLen > 0 {
				knownConstLen := int64(baseKnownLen - 1)
				hiConst, hasHiConst := nonNegIntConst(env.info, sl.High)
				if (knownConstLen == 0 && (!hasHiConst || hiConst != 0)) ||
					(hasHiConst && hiConst > knownConstLen) {
					provablyExposesZeroedCap = true
				}
			}
			return containerElemsInfo{
				elemsZeroNilEvidence:    baseInfo.elemsZeroNilEvidence || provablyExposesZeroedCap,
				elemsOverflowWrittenNil: baseInfo.hasElemsWrittenNilEvidence(),
				hasZeroedSpareCap:       outSpareCap,
				localFreshContainer:     outFresh,
				knownLenPlusOne:         outLen,
			}
		}
		return shiftAndPromoteContainerSlice(baseInfo, baseKnownLen, loConst, hasLoConst, outLen, outSpareCap, outFresh)
	}
	// Tracked container path (direct copy `ys := xs`, `&arr`, `m2 := m`, etc.).
	targetExpr := e
	if u, ok := targetExpr.(*ast.UnaryExpr); ok && u.Op == token.AND {
		targetExpr = unwrapParens(u.X)
	}
	if gp, st := decomposePath(env.info, targetExpr); st == pathOK && env.paths != nil {
		id := env.paths.intern(gp)
		allHard := env.lookupAllElemsHard != nil && env.lookupAllElemsHard(id)
		allSoft := !allHard && env.lookupAllElemsSoft != nil && env.lookupAllElemsSoft(id)
		zeroEv := env.lookupElemsZeroNil != nil && env.lookupElemsZeroNil(id)
		var writtenMask uint16
		overflowWritten := false
		if env.lookupElemsWrittenNil != nil {
			writtenMask, overflowWritten = env.lookupElemsWrittenNil(id)
		}
		spareCap := env.lookupHasZeroedSpareCap != nil && env.lookupHasZeroedSpareCap(id)
		localFresh := env.lookupLocalFresh != nil && env.lookupLocalFresh(id)
		knownLen := 0
		if env.lookupKnownLen != nil {
			knownLen = env.lookupKnownLen(id)
		}
		var initMask, softMask, overMask uint64
		if env.lookupConstMasks != nil {
			initMask, softMask, overMask = env.lookupConstMasks(id)
		}
		if !env.eq.isEmpty() {
			for _, ep := range expandEqPathsWithPrefixesTrackingDemotion(env.paths, eqLookupFromPartition(env.eq), id) {
				aid := ep.id
				if aid == id {
					continue
				}
				if !allHard && env.lookupAllElemsHard != nil && env.lookupAllElemsHard(aid) {
					if !ep.demoted {
						allHard = true
						allSoft = false
					} else {
						allSoft = true
					}
				}
				if !allHard && !allSoft && env.lookupAllElemsSoft != nil && env.lookupAllElemsSoft(aid) {
					allSoft = true
				}
				if !ep.demoted {
					if !zeroEv && env.lookupElemsZeroNil != nil && env.lookupElemsZeroNil(aid) {
						zeroEv = true
					}
					if env.lookupElemsWrittenNil != nil {
						am, ao := env.lookupElemsWrittenNil(aid)
						writtenMask |= am
						if ao {
							overflowWritten = true
						}
					}
					if !spareCap && env.lookupHasZeroedSpareCap != nil && env.lookupHasZeroedSpareCap(aid) {
						spareCap = true
					}
					if knownLen == 0 && env.lookupKnownLen != nil {
						if kl := env.lookupKnownLen(aid); kl > 0 {
							knownLen = kl
						}
					}
					if env.lookupConstMasks != nil {
						ai, as, ao := env.lookupConstMasks(aid)
						initMask |= ai
						softMask |= as
						overMask |= ao
					}
				}
			}
		}
		if knownLen == 0 && gp.typ != nil {
			gt := gp.typ
			if ptr, isPtr := gt.Underlying().(*types.Pointer); isPtr {
				gt = ptr.Elem()
			}
			if arr, isArr := gt.Underlying().(*types.Array); isArr && arr.Len() >= 0 {
				knownLen = int(arr.Len()) + 1
			}
		}
		res := containerElemsInfo{
			allElemsHardNonNil:      allHard,
			allElemsSoftNonNil:      allSoft,
			elemsZeroNilEvidence:    !allHard && !allSoft && zeroEv,
			elemsWrittenNilMask:     writtenMask,
			elemsOverflowWrittenNil: overflowWritten,
			hasZeroedSpareCap:       spareCap,
			localFreshContainer:     localFresh,
			knownLenPlusOne:         knownLen,
			initConstIndices:        initMask,
			softInitConstIndices:    softMask,
			overwrittenConstIndices: overMask,
		}
		if res.hasAllElemsNonNil() {
			res.elemsWrittenNilMask = 0
			res.elemsOverflowWrittenNil = false
		}
		res.normalizeWrittenNil()
		return res
	}
	return containerElemsInfo{}
}

func factsContainerElemsEnv(ctx *fileGuardCtx, facts map[pathID]ptrFacts, eq eqPartition) containerElemsEnv {
	info := ctx.pkg.TypesInfo
	return containerElemsEnv{
		info:  info,
		paths: ctx.paths,
		eq:    eq,
		isElemHardNonNil: func(elemType types.Type, expr ast.Expr) bool {
			if isElidedPtrCompositeLit(elemType, expr) || guaranteedNonNilOrigin(info, expr) != "" {
				return true
			}
			ef := evalAssignRHSFact(ctx, facts, expr)
			return isHardProvenNonNil(ef)
		},
		isElemSoftNonNil: func(elemType types.Type, expr ast.Expr) bool {
			ef := evalCompositeElemFact(ctx, facts, elemType, expr)
			return isProvenNonNil(ef)
		},
		isElemNilEvidence: func(elemType types.Type, expr ast.Expr) bool {
			ef := evalCompositeElemFact(ctx, facts, elemType, expr)
			return ef.localNilEvidence
		},
		lookupAllElemsHard: func(id pathID) bool {
			return facts[id].allElemsHardNonNil
		},
		lookupAllElemsSoft: func(id pathID) bool {
			return facts[id].allElemsSoftNonNil
		},
		lookupElemsZeroNil: func(id pathID) bool {
			return facts[id].elemsZeroNilEvidence
		},
		lookupElemsWrittenNil: func(id pathID) (uint16, bool) {
			pf := facts[id]
			return pf.elemsWrittenNilMask, pf.elemsOverflowWrittenNil
		},
		lookupHasZeroedSpareCap: func(id pathID) bool {
			return facts[id].hasZeroedSpareCap
		},
		lookupLocalFresh: func(id pathID) bool {
			return facts[id].localFreshContainer
		},
		lookupKnownLen: func(id pathID) int {
			return facts[id].knownLenPlusOne
		},
		lookupConstMasks: func(id pathID) (uint64, uint64, uint64) {
			pf := facts[id]
			return pf.initConstIndices, pf.softInitConstIndices, pf.overwrittenConstIndices
		},
	}
}

func classifyAppendArgsInFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, call *ast.CallExpr) (allHard, allSoft, hasExplicitNil, hasNilEvidence bool) {
	if call == nil || len(call.Args) < 2 {
		return true, true, false, false
	}
	info := ctx.pkg.TypesInfo
	ct := info.TypeOf(call)
	if ct == nil {
		return false, false, false, false
	}
	sl, isSlice := ct.Underlying().(*types.Slice)
	if !isSlice || !isPtrOrMapType(sl.Elem()) {
		return false, false, false, false
	}
	env := factsContainerElemsEnv(ctx, facts, eqPartitionFromFacts(facts))
	if call.Ellipsis.IsValid() {
		if len(call.Args) != 2 {
			return false, false, false, false
		}
		oi := evalContainerElemsExpr(env, call.Args[1], ct)
		return oi.allElemsHardNonNil, oi.hasAllElemsNonNil(), false, oi.elemsZeroNilEvidence || oi.hasElemsWrittenNilEvidence()
	}
	allHard = true
	allSoft = true
	for _, arg := range call.Args[1:] {
		if isExplicitNilExpr(info, arg) {
			hasExplicitNil = true
			hasNilEvidence = true
			allHard = false
			allSoft = false
			continue
		}
		hardOK := env.isElemHardNonNil(sl.Elem(), arg)
		softOK := hardOK || env.isElemSoftNonNil(sl.Elem(), arg)
		if !hardOK {
			allHard = false
		}
		if !softOK {
			allSoft = false
			if env.isElemNilEvidence != nil && env.isElemNilEvidence(sl.Elem(), arg) {
				hasNilEvidence = true
			}
		}
	}
	return allHard, allSoft, hasExplicitNil, hasNilEvidence
}

func classifyRangeSourceFacts(
	ctx *fileGuardCtx,
	rangeX ast.Expr,
	preLoopFacts map[pathID]ptrFacts,
	loopFacts map[pathID]ptrFacts,
) (allHard, allSoft, hasNilEv bool) {
	if rangeX == nil {
		return false, false, false
	}
	info := ctx.pkg.TypesInfo
	env := containerElemsEnv{
		info:  info,
		paths: ctx.paths,
		eq:    eqPartitionFromFacts(loopFacts),
		isElemHardNonNil: func(elemType types.Type, expr ast.Expr) bool {
			if isElidedPtrCompositeLit(elemType, expr) || guaranteedNonNilOrigin(info, expr) != "" {
				return true
			}
			ef := evalAssignRHSFact(ctx, preLoopFacts, expr)
			return isHardProvenNonNil(ef)
		},
		isElemSoftNonNil: func(elemType types.Type, expr ast.Expr) bool {
			ef := evalCompositeElemFact(ctx, preLoopFacts, elemType, expr)
			return isProvenNonNil(ef)
		},
		isElemNilEvidence: func(elemType types.Type, expr ast.Expr) bool {
			ef := evalCompositeElemFact(ctx, preLoopFacts, elemType, expr)
			return ef.localNilEvidence
		},
		lookupAllElemsHard: func(id pathID) bool {
			return loopFacts[id].allElemsHardNonNil
		},
		lookupAllElemsSoft: func(id pathID) bool {
			return loopFacts[id].allElemsSoftNonNil
		},
		lookupElemsZeroNil: func(id pathID) bool {
			return loopFacts[id].elemsZeroNilEvidence
		},
		lookupElemsWrittenNil: func(id pathID) (uint16, bool) {
			pf := loopFacts[id]
			return pf.elemsWrittenNilMask, pf.elemsOverflowWrittenNil
		},
		lookupHasZeroedSpareCap: func(id pathID) bool {
			return loopFacts[id].hasZeroedSpareCap
		},
		lookupLocalFresh: func(id pathID) bool {
			return loopFacts[id].localFreshContainer
		},
		lookupKnownLen: func(id pathID) int {
			return loopFacts[id].knownLenPlusOne
		},
		lookupConstMasks: func(id pathID) (uint64, uint64, uint64) {
			pf := loopFacts[id]
			return pf.initConstIndices, pf.softInitConstIndices, pf.overwrittenConstIndices
		},
	}
	res := evalContainerElemsExpr(env, rangeX, nil)
	return res.allElemsHardNonNil, res.allElemsSoftNonNil, res.elemsZeroNilEvidence || res.hasElemsWrittenNilEvidence()
}

func markZeroStructFieldsNilEvidence(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	basePath guardPath,
	st *types.Struct,
) {
	for i := range st.NumFields() {
		fld := st.Field(i)
		fieldPath := basePath.appendField(fld)
		if fieldPath.depth > maxTrackedPathDepth {
			continue
		}
		if isPtrOrMapType(fld.Type()) {
			resetFact(facts, ctx.paths.intern(fieldPath), ptrFacts{localNilEvidence: true, knownNil: true})
		} else if subSt, isStruct := fld.Type().Underlying().(*types.Struct); isStruct {
			markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
		} else if subArr, isArr := fld.Type().Underlying().(*types.Array); isArr {
			markZeroArrayElemsNilEvidence(ctx, facts, fieldPath, subArr)
		}
	}
}
