package corpus

import (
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
) {
	if lit == nil || allElemsNonNil == nil {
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
				markCompositeLitAllElemsNonNil(info, paths, fieldPath, innerLit, fld.Type(), preNonNil, allElemsNonNil)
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
			if allNonNil && !elemNonNil(elemType, kv.Value) {
				allNonNil = false
			}
			if constKey, hasKey := constantIndexKey(info, kv.Key); hasKey {
				elemPath := basePath.appendConstIndex(constKey, elemType, true)
				if elemPath.depth <= maxTrackedPathDepth {
					if innerLit := extractCompositeLitForElem(info, elemType, kv.Value); innerLit != nil {
						markCompositeLitAllElemsNonNil(info, paths, elemPath, innerLit, elemType, preNonNil, allElemsNonNil)
					}
				}
			}
		}
		if allNonNil && basePath.depth <= maxTrackedPathDepth {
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
			if allNonNil && !elemNonNil(elemType, valExpr) {
				allNonNil = false
			}
			key := formatConstantKey(constant.MakeInt64(idx))
			elemPath := basePath.appendConstIndex(key, elemType, false)
			if elemPath.depth <= maxTrackedPathDepth {
				if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
					markCompositeLitAllElemsNonNil(info, paths, elemPath, innerLit, elemType, preNonNil, allElemsNonNil)
				}
			}
		}
		if allNonNil && basePath.depth <= maxTrackedPathDepth {
			allElemsNonNil[paths.intern(basePath)] = true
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
		if lhsInvalidatesPath(info, lhs, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, lhs, rhsExpr, false, gp) ||
			pathInvalidatedByWriteTargets(gp, writeTargets) {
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
			if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
				if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
					hadUnsafePrefix := hasUnsafeStrictPointerPrefix(ctx, mapPath, facts)
					recordUnconditionalDerefs(ctx, facts, idx.X)
					applyClosureCallsInExpr(ctx, facts, idx.X, callSiteNormal)
					invalidateAddrTakenVars(ctx, facts, idx.X, addrEscapeNone)
					recordUnconditionalDerefs(ctx, facts, idx.Index)
					applyClosureCallsInExpr(ctx, facts, idx.Index, callSiteNormal)
					invalidateAddrTakenVars(ctx, facts, idx.Index, addrEscapeNone)
					if !hadUnsafePrefix {
						markPathDereferenced(ctx, facts, mapPath, idx.Pos())
					}
					continue
				}
			}
			if _, isID := unwrapParens(lhs).(*ast.Ident); !isID {
				recordUnconditionalDerefs(ctx, facts, lhs)
				applyClosureCallsInExpr(ctx, facts, lhs, callSiteNormal)
				invalidateAddrTakenVars(ctx, facts, lhs, addrEscapeNone)
			}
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
						facts[ctx.paths.bareVar(v)] = ptrFacts{localNilEvidence: true, knownNil: true}
					} else if v, ok := info.ObjectOf(name).(*types.Var); ok && v.Type() != nil {
						switch u := v.Type().Underlying().(type) {
						case *types.Struct:
							markZeroStructFieldsNilEvidence(ctx, facts, bareVarPath(v), u)
						case *types.Array:
							markZeroArrayElemsNilEvidence(ctx, facts, bareVarPath(v), u)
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

	case *ast.IncDecStmt:
		if idx, ok := unwrapParens(s.X).(*ast.IndexExpr); ok {
			if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
				hadUnsafePrefix := hasUnsafeStrictPointerPrefix(ctx, mapPath, facts)
				recordUnconditionalDerefs(ctx, facts, idx.X)
				applyClosureCallsInExpr(ctx, facts, idx.X, callSiteNormal)
				invalidateAddrTakenVars(ctx, facts, idx.X, addrEscapeNone)
				recordUnconditionalDerefs(ctx, facts, idx.Index)
				applyClosureCallsInExpr(ctx, facts, idx.Index, callSiteNormal)
				invalidateAddrTakenVars(ctx, facts, idx.Index, addrEscapeNone)
				if !hadUnsafePrefix {
					markPathDereferenced(ctx, facts, mapPath, idx.Pos())
				}
				return
			}
		}
		recordUnconditionalDerefs(ctx, facts, s.X)
		switch ux := unwrapParens(s.X).(type) {
		case *ast.Ident:
			if ux.Name != "_" {
				if v, ok := info.ObjectOf(ux).(*types.Var); ok {
					invalidateVarAndDerivedPaths(ctx, facts, v)
				}
			}
		case *ast.SelectorExpr:
			if lp, st := decomposePath(info, ux); st == pathOK {
				recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
			}
			if sel, ok := info.Selections[ux]; ok && sel.Kind() == types.FieldVal {
				invalidateFieldAliases(ctx, facts, ux, nil, false, false)
			}
		}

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
			invalidateAssignLHS(ctx, facts, l, nil, false, false)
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
			invalidateAssignLHS(ctx, facts, l, nil, false, false)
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
			info, ctx.funcScope, ctx.paths, preEq, lhs, rhs,
			func(id pathID) []pathID { return eqClassSorted(facts, id) },
			depthOK,
		)
		for i, r := range rhs {
			rhsSnapshots[i] = evalAssignRHSFact(ctx, facts, r)
			rhsClosures[i], rhsAddrs[i], rhsMethodRecvs[i] = evalAssignRHSClosuresAndAddrs(ctx, facts, r)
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
			invalidateAssignLHS(ctx, facts, l, nil, false, false)
			continue
		}
		rhsNonNil := isProvenNonNil(rhsSnapshots[i])
		rhsExplicitNil := isExplicitNilExpr(info, rhs[i])
		invalidateAssignLHS(ctx, facts, l, rhs[i], rhsNonNil, rhsExplicitNil)

		var writeTargets []guardPath
		if _, isStar := unwrapParens(l).(*ast.StarExpr); !isStar && !isBlankIdent(unwrapParens(l)) {
			if lp, st := decomposePath(info, l); st == pathOK {
				writeTargets = expandStorageWriteTargets(ctx.paths, preEq, lp)
			}
		}
		for idxWT, wt := range writeTargets {
			if idxWT > 0 {
				invalidateSubPaths(ctx, facts, wt, false)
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
		} else if elemType, ok := makeSliceZeroElemType(info, rhs[i]); ok && typeContainsPtrOrMap(elemType) {
			for _, basePath := range structBaseTargets {
				if basePath.depth <= maxTrackedPathDepth {
					id := ctx.paths.intern(basePath)
					pf := facts[id]
					pf.elemsZeroNilEvidence = true
					facts[id] = pf
				}
			}
		} else if srcBase, hasSrc := copySourceBasePath(info, rhs[i]); hasSrc {
			if srcBase.depth <= maxTrackedPathDepth {
				srcZeroElems := preAssignFacts[ctx.paths.intern(srcBase)].elemsZeroNilEvidence
				for _, dstBase := range structBaseTargets {
					if srcZeroElems {
						id := ctx.paths.intern(dstBase)
						pf := facts[id]
						pf.elemsZeroNilEvidence = true
						facts[id] = pf
					}
					rebaseSubPathFacts(ctx, facts, preAssignFacts, dstBase, srcBase)
				}
			}
		}
	}

	if isDirectAssign {
		applyDirectCopyEqBindings(info, ctx.funcScope, ctx.paths, preEq, lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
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
		copied.elemsZeroNilEvidence = srcPF.elemsZeroNilEvidence
		copied.zeroElemOverwritten = srcPF.zeroElemOverwritten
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
	if pathInvalidatedByAnyAssignLHS(info, scope, paths, preEq, lhs, elemPath) ||
		dstInvalidatedByOtherAssignLHS(info, scope, paths, preEq, lhs, 0, vPath) {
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
		if peerPath.root == nil || pathInvalidatedByAnyAssignLHS(info, scope, paths, preEq, lhs, peerPath) {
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
	depth := containerPath.depth + 1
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
		if assignLHSMayInvalidateTargetWithEq(info, scope, paths, eqPartition{}, lhs, nil, false, containerPath) {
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
	valPath, elemPath, containerPath, isValueArray, ok := resolveRangeElemEqPaths(ctx.pkg.TypesInfo, s)
	if !ok || rangeLoopSuppressesBodyEntryLink(ctx.pkg.TypesInfo, ctx.funcScope, ctx.paths, s, containerPath, isValueArray) {
		return
	}
	linkEqGroup(out, []pathID{ctx.paths.intern(valPath), ctx.paths.intern(elemPath)})
}

func applyRangeBodyEntryEqLinkToPartition(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	s *ast.RangeStmt,
	eq *eqPartition,
) {
	valPath, elemPath, containerPath, isValueArray, ok := resolveRangeElemEqPaths(info, s)
	if !ok || rangeLoopSuppressesBodyEntryLink(info, scope, paths, s, containerPath, isValueArray) {
		return
	}
	linkEqPartitionGroup(eq, []pathID{paths.intern(valPath), paths.intern(elemPath)})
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

func compositeLitAllElemsNonNil(
	info *types.Info,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	elemNonNil func(elemType types.Type, valExpr ast.Expr) bool,
) bool {
	contentType := compositeLitContentType(info, lit, expectedElemType)
	if contentType == nil {
		return false
	}
	switch u := contentType.Underlying().(type) {
	case *types.Map:
		elemType := u.Elem()
		if len(lit.Elts) == 0 || !isPtrOrMapType(elemType) {
			return false
		}
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV || !elemNonNil(elemType, kv.Value) {
				return false
			}
		}
		return true
	case *types.Slice, *types.Array:
		var elemType types.Type
		fixedLen := int64(-1)
		if arr, isArr := u.(*types.Array); isArr {
			elemType = arr.Elem()
			fixedLen = arr.Len()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		if !isPtrOrMapType(elemType) {
			return false
		}
		provided, keys, _, hasOmitted, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
		if hasOmitted || len(provided) == 0 {
			return false
		}
		for _, idx := range keys {
			if !elemNonNil(elemType, provided[idx]) {
				return false
			}
		}
		return true
	default:
		return false
	}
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
					resetFact(facts, ctx.paths.intern(fieldPath), ptrFacts{localNilEvidence: true})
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
			elemFact := evalCompositeElemFact(ctx, preAssignFacts, elemType, kv.Value)
			if allNonNil && !isProvenNonNil(elemFact) {
				allNonNil = false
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
			}
		}
		if allNonNil && basePath.depth <= maxTrackedPathDepth {
			id := ctx.paths.intern(basePath)
			pf := facts[id]
			pf.allElemsNonNil = true
			facts[id] = pf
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
		allNonNil := !hasOmitted && len(provided) > 0 && isPtrOrMapType(elemType)
		for _, idx := range keys {
			valExpr := provided[idx]
			elemFact := evalCompositeElemFact(ctx, preAssignFacts, elemType, valExpr)
			if allNonNil && !isProvenNonNil(elemFact) {
				allNonNil = false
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
		if allNonNil && basePath.depth <= maxTrackedPathDepth {
			id := ctx.paths.intern(basePath)
			pf := facts[id]
			pf.allElemsNonNil = true
			facts[id] = pf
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
	allNonNil, hasNilEv := classifyRangeSourceFacts(ctx, s.X, preLoopFacts, loopFacts)
	valID := ctx.paths.intern(valPath)
	switch {
	case allNonNil:
		resetFact(loopFacts, valID, ptrFacts{nonNilOrigin: "all-non-nil composite literal range"})
	case hasNilEv:
		resetFact(loopFacts, valID, ptrFacts{
			localNilEvidence: true,
		})
	}
}

func classifyRangeSourceFacts(
	ctx *fileGuardCtx,
	rangeX ast.Expr,
	preLoopFacts map[pathID]ptrFacts,
	loopFacts map[pathID]ptrFacts,
) (allNonNil, hasNilEv bool) {
	if rangeX == nil {
		return false, false
	}
	info := ctx.pkg.TypesInfo
	if lit := extractCompositeLit(info, rangeX); lit != nil {
		contentType := compositeLitContentType(info, lit, nil)
		if contentType == nil {
			return false, false
		}
		inspectElem := func(elemType types.Type, valExpr ast.Expr) bool {
			ef := evalCompositeElemFact(ctx, preLoopFacts, elemType, valExpr)
			if ef.localNilEvidence {
				hasNilEv = true
			}
			return isProvenNonNil(ef)
		}
		switch u := contentType.Underlying().(type) {
		case *types.Map:
			elemType := u.Elem()
			if !isPtrOrMapType(elemType) || len(lit.Elts) == 0 {
				return false, false
			}
			allOK := true
			for _, elt := range lit.Elts {
				kv, isKV := elt.(*ast.KeyValueExpr)
				if !isKV || !inspectElem(elemType, kv.Value) {
					allOK = false
				}
			}
			return allOK, hasNilEv

		case *types.Slice, *types.Array:
			var elemType types.Type
			fixedLen := int64(-1)
			if arr, isArr := u.(*types.Array); isArr {
				elemType = arr.Elem()
				fixedLen = arr.Len()
			} else {
				elemType = u.(*types.Slice).Elem()
			}
			if !isPtrOrMapType(elemType) {
				return false, false
			}
			provided, keys, _, hasOmitted, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
			if hasOmitted {
				hasNilEv = true
			}
			allOK := !hasOmitted && len(provided) > 0
			for _, idx := range keys {
				if !inspectElem(elemType, provided[idx]) {
					allOK = false
				}
			}
			return allOK, hasNilEv
		}
		return false, false
	}

	if elemType, ok := makeSliceZeroElemType(info, rangeX); ok && isPtrOrMapType(elemType) {
		return false, true
	}

	targetExpr := unwrapParens(rangeX)
	if u, ok := targetExpr.(*ast.UnaryExpr); ok && u.Op == token.AND {
		targetExpr = unwrapParens(u.X)
	}
	if gp, st := decomposePath(info, targetExpr); st == pathOK {
		pf := loopFacts[ctx.paths.intern(gp)]
		if pf.allElemsNonNil {
			return true, false
		}
		if pf.elemsZeroNilEvidence {
			return false, true
		}
	}
	return false, false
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
			resetFact(facts, ctx.paths.intern(fieldPath), ptrFacts{localNilEvidence: true})
		} else if subSt, isStruct := fld.Type().Underlying().(*types.Struct); isStruct {
			markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
		} else if subArr, isArr := fld.Type().Underlying().(*types.Array); isArr {
			markZeroArrayElemsNilEvidence(ctx, facts, fieldPath, subArr)
		}
	}
}
