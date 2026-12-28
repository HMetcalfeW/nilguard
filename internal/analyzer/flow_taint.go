package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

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
				if _, targetID := errorsAsAddrAndTarget(f.info, x); targetID != nil {
					if obj := f.info.ObjectOf(targetID); obj != nil && isPointerType(obj.Type()) {
						nonNilWritten[obj] = true
					}
				}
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
				if f.methodReturnInheritsReceiver(f.info.TypeOf(call)) {
					visitVal(selExpr.X)
				}
				for _, arg := range call.Args {
					visitVal(arg)
				}
				return
			case types.MethodExpr:
				if len(call.Args) > 0 && f.methodReturnInheritsReceiver(f.info.TypeOf(call)) {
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
	hasParent := parentKills.hasHolderEffect()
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
		if len(f.recoverVars) > 0 || len(f.nonRecoverVars) > 0 || len(f.unsafeFuncVars) > 0 {
			return flowState{}, &enclosingKillSummary{
				recoverVars:    cloneObjBoolMap(f.recoverVars),
				nonRecoverVars: cloneObjBoolMap(f.nonRecoverVars),
				unsafeFuncVars: cloneObjBoolMap(f.unsafeFuncVars),
			}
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
		recoverVars:        cloneObjBoolMap(f.recoverVars),
		nonRecoverVars:     cloneObjBoolMap(f.nonRecoverVars),
		unsafeFuncVars:     cloneObjBoolMap(f.unsafeFuncVars),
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

// methodReturnInheritsReceiver reports whether a method call's return type can
// carry closure taint inherited from its receiver (including builder-to-product
// returns such as (*Builder).Build() *Server across same or different packages,
// while excluding primitive scalars, plain error, non-closure-holding structs,
// and *http.Response values returned from HTTP client requests).
func (f *funcFlow) methodReturnInheritsReceiver(retType types.Type) bool {
	if retType == nil {
		return false
	}
	checkOne := func(t types.Type) bool {
		if t == nil {
			return false
		}
		if pkg, name := namedTypePkgAndName(t); pkg == "net/http" && name == "Response" {
			return false
		}
		return f.canHoldClosure(t)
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
