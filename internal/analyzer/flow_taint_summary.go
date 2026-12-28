package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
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
	var addrVars []types.Object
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
		nonSyncCalls := make(map[*ast.CallExpr]bool)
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
			case *ast.GoStmt:
				if x.Call != nil {
					nonSyncCalls[x.Call] = true
				}
			case *ast.DeferStmt:
				if x.Call != nil {
					nonSyncCalls[x.Call] = true
				}
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				if !nonSyncCalls[x] {
					if nestedLit, ok := unwrapParen(x.Fun).(*ast.FuncLit); ok {
						f.markSyncIIFELit(nestedLit)
					}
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
			case *ast.SelectorExpr:
				if obj := f.implicitPtrRecvAddrObj(x); obj != nil {
					addrVars = append(addrVars, obj)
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
	for _, lit := range tree.postOrder {
		if f.syncIIFELits[lit] {
			continue
		}
		sum := summaries[lit]
		if sum == nil {
			continue
		}
		recordWritten := func(bs bitSet) {
			bs.forEach(func(id pathID) {
				if obj := f.mutVars.objOf(id); obj != nil && !tree.rootLocalDef[obj] && isPointerType(obj.Type()) {
					f.recordClosureWrittenObj(obj)
				}
			})
		}
		recordWritten(sum.mut)
		recordWritten(sum.nonNilWrites)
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

// litSummarizer holds the shared scope and fixpoint state while summarizing a
// single FuncLit body bottom-up into a litSummary.
type litSummarizer struct {
	f             *funcFlow
	curPkg        *types.Package
	rootLocalDefs map[types.Object]bool
	rootParamDefs map[types.Object]bool
	subLocalDefs  map[types.Object]bool
	summaries     map[*ast.FuncLit]*litSummary
	litAliases    map[holderKey][]litAliasEdge
	localTaint    map[types.Object]writeTaint
	localStars    map[types.Object][]localStarWrite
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
	s := &litSummarizer{
		f:             f,
		curPkg:        f.curPkg(),
		rootLocalDefs: rootLocalDefs,
		rootParamDefs: rootParamDefs,
		subLocalDefs:  subLocalDefs,
		summaries:     summaries,
	}
	mutated := make(map[types.Object]bool)
	nonNilWritten := make(map[types.Object]bool)
	var callFunExprs []ast.Expr
	var callArgExprs []ast.Expr
	var callAddrArgs []ast.Expr
	var indirectStars []litIndirectStar
	var returnExprs []ast.Expr
	var edges []litWriteEdge
	var childLocalWrites []map[holderKey]writeTaint
	var widenedLocalAddrs map[types.Object]bool
	var widenedOuterAddrs []holderKey
	hasNakedReturn := false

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
			isLocal:    s.rootLocalDefs[key.root],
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
				f.visitCallAddrInputs(x, callAddrInputVisitor{
					onImplicitPtrRecv: func(obj types.Object) bool {
						mutated[obj] = true
						return true
					},
					onErrorsAsTarget: func(targetID *ast.Ident) bool {
						if obj := f.info.ObjectOf(targetID); obj != nil && isPointerType(obj.Type()) {
							nonNilWritten[obj] = true
						}
						return true
					},
					onMethodRecv: func(recvExpr ast.Expr, key holderKey, _ types.Type, _ []ast.Expr, hasPath, isPtrRecv bool) bool {
						if len(f.addrTakenObjs) == 0 {
							return true
						}
						callAddrArgs = append(callAddrArgs, recvExpr)
						s.collectWidenedLocalAddrs(recvExpr, &widenedLocalAddrs)
						if isPtrRecv && hasPath && s.rootLocalDefs[key.root] && s.typeMayContainAnyOuterAddrTaken(f.info.TypeOf(recvExpr)) {
							if widenedLocalAddrs == nil {
								widenedLocalAddrs = make(map[types.Object]bool)
							}
							widenedLocalAddrs[key.root] = true
						}
						return true
					},
					onArg: func(arg ast.Expr) bool {
						if len(f.addrTakenObjs) == 0 {
							return true
						}
						callAddrArgs = append(callAddrArgs, arg)
						s.collectWidenedLocalAddrs(arg, &widenedLocalAddrs)
						return true
					},
				})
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
							isLocal:    s.rootLocalDefs[key.root],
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
						s.recordLocalAlias(l, rhs)
					} else if i == 0 && len(x.Lhs) == 2 && len(x.Rhs) == 1 {
						if _, isTA := unwrapParen(x.Rhs[0]).(*ast.TypeAssertExpr); isTA {
							s.recordLocalAlias(l, x.Rhs[0])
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
						s.recordLocalAlias(name, slotRHS)
					} else if i == 0 && len(x.Names) == 2 && len(x.Values) == 1 {
						if _, isTA := unwrapParen(x.Values[0]).(*ast.TypeAssertExpr); isTA {
							s.recordLocalAlias(name, x.Values[0])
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
					s.recordAliases(holderKey{root: implObj}, implObj.Type(), swExpr, false)
					edges = append(edges, litWriteEdge{
						target:     holderKey{root: implObj},
						isLocal:    s.rootLocalDefs[implObj],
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
							if s.rootLocalDefs[key.root] {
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
		if s.rootLocalDefs[obj] || !isFlowTrackedMutObj(obj) {
			continue
		}
		sum.mut.set(f.mutVars.internVar(obj))
	}
	for obj := range nonNilWritten {
		if s.rootLocalDefs[obj] || mutated[obj] || !isPointerType(obj.Type()) {
			continue
		}
		sum.nonNilWrites.set(f.mutVars.internVar(obj))
	}

	if len(s.litAliases) > 0 {
		origEdges := edges
		for _, e := range origEdges {
			for _, expanded := range expandLitWriteTargets(e.target, s.litAliases) {
				if expanded == e.target {
					continue
				}
				edges = append(edges, litWriteEdge{
					target:     expanded,
					isLocal:    s.rootLocalDefs[expanded.root],
					canClosure: e.canClosure,
					canAddr:    e.canAddr,
					exprs:      e.exprs,
				})
			}
		}
	}

	s.resolveLocalTaint(edges, childLocalWrites, widenedLocalAddrs)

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
		s.walkExpr(is.star.X, &starWT, starLocalRefs, nil, nil)
		f.withoutUnknownAddr(starWT.addrs).forEach(func(id pathID) {
			f.recordStarWriteObj(f.mutVars.objOf(id), elemType, guaranteedNonNil, s.rootLocalDefs, &sum.mut, &sum.nonNilWrites)
		})
		if f.hasUnknownAddr(starWT.addrs) || exprHasDirectUnsafePointer(f.info, is.star.X) {
			for _, obj := range f.addrTakenObjs {
				f.recordStarWriteObj(obj, elemType, guaranteedNonNil, s.rootLocalDefs, &sum.mut, &sum.nonNilWrites)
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
				if !s.subLocalDefs[lv] {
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
		s.walkExpr(arg, &argWT, nil, nil, nil)
		sum.mut.union(f.withoutUnknownAddr(argWT.addrs))
		argType := f.info.TypeOf(arg)
		if f.hasUnknownAddr(argWT.addrs) || !argWT.addrRefs.isEmpty() || isDirectUnsafePointer(argType) {
			s.killMatchingOuterAddrTaken(argType, &sum.mut)
		}
	}

	var invokedTaint writeTaint
	outLocalRefs := make(map[types.Object]bool)
	outLocalRetRefs := make(map[types.Object]bool)
	for _, expr := range callFunExprs {
		s.walkExpr(expr, &invokedTaint, outLocalRefs, outLocalRetRefs, appendLocalStarWrite)
	}
	for _, expr := range callArgExprs {
		var argWT writeTaint
		argLocalRefs := make(map[types.Object]bool)
		s.walkExpr(expr, &argWT, argLocalRefs, outLocalRetRefs, appendLocalStarWrite)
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
		s.walkExpr(expr, &retTaint, outLocalReturnRefs, outLocalReturnRefs, nil)
	}
	sum.returnAddrs = retTaint.addrs
	sum.returnAddrRefs = retTaint.addrRefs
	if retTaint.hasClosureTaint() {
		rt := capHolderTaint(retTaint.holderTaint, maxReturnTaintDepth-1, maxWriteTaintDepth)
		if !rt.isEmpty() {
			sum.returns = &rt
		}
	}
	if len(outLocalReturnRefs) > 0 {
		sum.localReturnRefs = outLocalReturnRefs
	}

	for lv := range widenedLocalAddrs {
		if !s.subLocalDefs[lv] {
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
			if !s.subLocalDefs[target.root] && !wt.isEmpty() {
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
			if !s.subLocalDefs[e.target.root] {
				wt, _ := s.evalWriteEdge(e)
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
		wt, _ := s.evalWriteEdge(e)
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
		resolved := f.resolveSelfWrittenTaint(holderTaint{
			mut:          sum.mut,
			nonNilWrites: sum.nonNilWrites,
			refs:         sum.refs,
			retRefs:      sum.retRefs,
			starWrites:   sum.starWrites,
			writes:       sum.writes,
		}, nil, true)
		sum.mut = resolved.mut
		sum.nonNilWrites = resolved.nonNilWrites
		sum.refs = resolved.refs
		sum.retRefs = resolved.retRefs
		sum.starWrites = resolved.starWrites
		sum.writes = resolved.writes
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
			resolvedRet := f.resolveSelfWrittenTaint(*sum.returns, sum.writes, false)
			cappedRet := capHolderTaint(resolvedRet, maxReturnTaintDepth-1, maxWriteTaintDepth)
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

func (s *litSummarizer) addAlias(dst, target holderKey, isAddrOf bool) {
	dst = capHolderKey(dst)
	target = capHolderKey(target)
	if dst.isZero() || target.isZero() || dst == target {
		return
	}
	if s.litAliases == nil {
		s.litAliases = make(map[holderKey][]litAliasEdge)
	}
	for i, existing := range s.litAliases[dst] {
		if existing.target == target {
			// Ref-copy (isAddrOf=false) is strictly more general than addr-of.
			if !isAddrOf && existing.isAddrOf {
				s.litAliases[dst][i].isAddrOf = false
			}
			return
		}
	}
	s.litAliases[dst] = append(s.litAliases[dst], litAliasEdge{target: target, isAddrOf: isAddrOf})
}

func (s *litSummarizer) recordAliases(dstKey holderKey, dstType types.Type, rhs ast.Expr, flatten bool) {
	if dstKey.isZero() || rhs == nil {
		return
	}
	if dstType != nil && !s.f.canHoldClosure(dstType) && !s.f.canHoldAddr(dstType) {
		return
	}
	cur := s.f.peelRefAliasExpr(rhs)
	if u, ok := cur.(*ast.UnaryExpr); ok && u.Op == token.AND && !s.f.errorsAsAddrExprs[u] {
		if innerLit, isLit := unwrapParen(u.X).(*ast.CompositeLit); isLit {
			cur = innerLit
		} else {
			if targetKey, _, _, hasTarget := s.f.holderPathOf(u.X); hasTarget {
				t := s.f.info.TypeOf(u.X)
				if t == nil || s.f.canHoldClosure(t) || s.f.canHoldAddr(t) {
					s.addAlias(dstKey, targetKey, true)
				}
			}
			return
		}
	}
	if compLit, ok := cur.(*ast.CompositeLit); ok {
		litType := s.f.info.TypeOf(compLit)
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
						s.recordAliases(fieldKey, s.f.info.TypeOf(kv.Value), kv.Value, flatten)
					}
					continue
				}
				if i < u.NumFields() {
					fieldKey := dstKey
					if !flatten {
						fieldKey = dstKey.join(u.Field(i).Name())
					}
					s.recordAliases(fieldKey, u.Field(i).Type(), elt, flatten)
				}
			}
		case *types.Slice, *types.Array:
			for _, elt := range compLit.Elts {
				val := elt
				if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
					val = kv.Value
				}
				s.recordAliases(dstKey, s.f.info.TypeOf(val), val, true)
			}
		case *types.Map:
			for _, elt := range compLit.Elts {
				if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
					s.recordAliases(dstKey, s.f.info.TypeOf(kv.Key), kv.Key, true)
					s.recordAliases(dstKey, s.f.info.TypeOf(kv.Value), kv.Value, true)
				}
			}
		}
		return
	}
	if recvKey, ok := s.f.methodValAliasTarget(cur); ok {
		s.addAlias(dstKey, recvKey, false)
		return
	}
	if srcKey, srcExact, idxExprs, srcOK := s.f.holderPathOf(cur); srcOK && srcExact && len(idxExprs) == 0 {
		srcType := s.f.info.TypeOf(cur)
		if isRefHolderType(srcType) && (s.f.canHoldClosure(srcType) || s.f.canHoldAddr(srcType)) {
			s.addAlias(dstKey, srcKey, false)
		}
	}
}

func (s *litSummarizer) recordLocalAlias(lhs, rhs ast.Expr) {
	if lhs == nil || rhs == nil {
		return
	}
	if _, isStar := unwrapParen(lhs).(*ast.StarExpr); isStar {
		return
	}
	dstKey, _, _, dstOK := s.f.holderPathOf(lhs)
	if !dstOK {
		return
	}
	s.recordAliases(dstKey, s.f.lhsTargetType(lhs), rhs, false)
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

func (s *litSummarizer) typeMayContainAnyOuterAddrTaken(t types.Type) bool {
	for _, obj := range s.f.addrTakenObjs {
		if !s.rootLocalDefs[obj] && typeMayContainPtrTo(t, obj.Type(), s.curPkg) {
			return true
		}
	}
	return false
}

func (s *litSummarizer) killMatchingOuterAddrTaken(t types.Type, dst *bitSet) {
	for _, obj := range s.f.addrTakenObjs {
		if !s.rootLocalDefs[obj] && typeMayContainPtrTo(t, obj.Type(), s.curPkg) {
			dst.set(s.f.mutVars.internVar(obj))
		}
	}
}

func (s *litSummarizer) collectWidenedLocalAddrs(expr ast.Expr, out *map[types.Object]bool) {
	if expr == nil {
		return
	}
	f := s.f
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
				if key, _, _, ok := f.holderPathOf(x.X); ok && s.rootLocalDefs[key.root] {
					if s.typeMayContainAnyOuterAddrTaken(f.info.TypeOf(x.X)) {
						mark(key.root)
					}
				}
			}
		case *ast.SelectorExpr:
			if key, _, _, ok := f.holderPathOf(x); ok && s.rootLocalDefs[key.root] {
				if t := f.info.TypeOf(x); f.hasMutableAddrContainer(t) && s.typeMayContainAnyOuterAddrTaken(t) {
					mark(key.root)
				}
			}
		case *ast.Ident:
			if key, _, _, ok := f.holderPathOf(x); ok && s.rootLocalDefs[key.root] {
				if t := f.info.TypeOf(x); f.hasMutableAddrContainer(t) && s.typeMayContainAnyOuterAddrTaken(t) {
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

func (s *litSummarizer) applyLocalStarWrite(
	lsw localStarWrite,
	out *writeTaint,
	outLocalStarWrites func(localStarWrite),
) {
	if !s.subLocalDefs[lsw.obj] {
		if outLocalStarWrites != nil {
			outLocalStarWrites(lsw)
		}
		return
	}
	f := s.f
	lt, hasLT := s.localTaint[lsw.obj]
	if hasLT {
		f.withoutUnknownAddr(lt.addrs).forEach(func(id pathID) {
			f.recordStarWriteObj(f.mutVars.objOf(id), lsw.elemType, lsw.guaranteedNonNil, s.rootLocalDefs, &out.mut, &out.nonNilWrites)
		})
	}
	if s.rootParamDefs[lsw.obj] || (hasLT && f.hasUnknownAddr(lt.addrs)) {
		for _, obj := range f.addrTakenObjs {
			f.recordStarWriteObj(obj, lsw.elemType, lsw.guaranteedNonNil, s.rootLocalDefs, &out.mut, &out.nonNilWrites)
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

func (s *litSummarizer) evalWriteEdge(e litWriteEdge) (writeTaint, []localStarWrite) {
	var wt writeTaint
	var forwardedStars []localStarWrite
	collectStar := func(lsw localStarWrite) {
		forwardedStars = appendUniqueLocalStarWrite(forwardedStars, lsw)
	}
	for _, expr := range e.exprs {
		s.walkExpr(expr, &wt, nil, nil, collectStar)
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

// resolveLocalTaint propagates closure and address-holder taint through
// closure-local variables (e.g. `fn := func() { p = nil }; reset = fn`) to a
// monotone fixpoint using precomputed child FuncLit summaries in O(1).
func (s *litSummarizer) resolveLocalTaint(
	edges []litWriteEdge,
	childLocalWrites []map[holderKey]writeTaint,
	widenedLocalAddrs map[types.Object]bool,
) {
	mergeLocal := func(target types.Object, wt writeTaint) bool {
		if wt.isEmpty() {
			return false
		}
		if s.localTaint == nil {
			s.localTaint = make(map[types.Object]writeTaint)
		}
		cur := s.localTaint[target]
		next := cur.clone()
		next.union(wt)
		if next.equal(cur) {
			return false
		}
		s.localTaint[target] = next
		return true
	}
	mergeStars := func(target types.Object, stars []localStarWrite) bool {
		if len(stars) == 0 {
			return false
		}
		if s.localStars == nil {
			s.localStars = make(map[types.Object][]localStarWrite)
		}
		before := len(s.localStars[target])
		for _, lsw := range stars {
			s.localStars[target] = appendUniqueLocalStarWrite(s.localStars[target], lsw)
		}
		return len(s.localStars[target]) > before
	}
	for _, cw := range childLocalWrites {
		for target, wt := range cw {
			if s.subLocalDefs[target.root] {
				mergeLocal(target.root, wt)
			}
		}
	}
	if len(widenedLocalAddrs) > 0 {
		var unkWT writeTaint
		unkWT.addrs.set(s.f.unknownAddrID())
		for target := range widenedLocalAddrs {
			if s.subLocalDefs[target] {
				mergeLocal(target, unkWT)
			}
		}
	}
	for {
		changed := false
		for _, e := range edges {
			if !e.isLocal || !s.subLocalDefs[e.target.root] {
				continue
			}
			wt, stars := s.evalWriteEdge(e)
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
}

func (s *litSummarizer) recordHolderRef(
	key holderKey,
	valType types.Type,
	out *writeTaint,
	outLocalRefs map[types.Object]bool,
	outLocalStarWrites func(localStarWrite),
) {
	if key.isZero() {
		return
	}
	f := s.f
	wantClosure := f.canHoldClosure(valType)
	wantAddr := f.canHoldAddr(valType)
	recordLocal := func(localRoot types.Object) {
		if lt, ok := s.localTaint[localRoot]; ok {
			out.union(lt)
		}
		for _, lsw := range s.localStars[localRoot] {
			s.applyLocalStarWrite(lsw, out, outLocalStarWrites)
		}
		if s.rootParamDefs[localRoot] && len(f.addrTakenObjs) > 0 && wantAddr {
			out.addrs.set(f.unknownAddrID())
		}
		if outLocalRefs != nil && !s.subLocalDefs[localRoot] {
			outLocalRefs[localRoot] = true
		}
	}
	if len(s.litAliases) == 0 {
		if s.rootLocalDefs[key.root] {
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
		for _, target := range expandLitReadTargets(key, s.litAliases, false) {
			if s.rootLocalDefs[target.root] {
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
		for _, target := range expandLitReadTargets(key, s.litAliases, true) {
			if s.rootLocalDefs[target.root] {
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
	if !wantClosure && !wantAddr && s.rootLocalDefs[key.root] && !seenLocals[key.root] {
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

func (s *litSummarizer) walkExpr(
	expr ast.Expr,
	out *writeTaint,
	outLocalRefs map[types.Object]bool,
	outLocalRetRefs map[types.Object]bool,
	outLocalStarWrites func(localStarWrite),
) {
	if expr == nil {
		return
	}
	f := s.f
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
			if cs := s.summaries[x]; cs != nil {
				out.mut.union(cs.mut)
				out.nonNilWrites.union(cs.nonNilWrites)
				out.refs.union(cs.refs)
				out.retRefs.union(cs.retRefs)
				out.starWrites.union(cs.starWrites)
				unionWriteMap(&out.writes, cs.writes)
				unionHolderTaintPtr(&out.returns, cs.returns)
				out.addrs.union(cs.returnAddrs)
				out.addrRefs.union(cs.returnAddrRefs)
				if len(cs.localWrites) > 0 && len(s.litAliases) > 0 {
					for lk, lwt := range cs.localWrites {
						if lwt.isEmpty() {
							continue
						}
						for _, expanded := range expandLitWriteTargets(lk, s.litAliases) {
							if !s.rootLocalDefs[expanded.root] {
								addWriteTaint(&out.writes, expanded, capWriteTaint(lwt, maxReturnTaintDepth, maxWriteTaintDepth-1))
							}
						}
					}
				}
				for _, lsw := range cs.localStarWrites {
					s.applyLocalStarWrite(lsw, out, outLocalStarWrites)
				}
				for lv := range cs.localRefs {
					if lt, ok := s.localTaint[lv]; ok {
						out.union(lt)
						out.mut.union(f.withoutUnknownAddr(lt.addrs))
						if f.hasUnknownAddr(lt.addrs) || !lt.addrRefs.isEmpty() {
							s.killMatchingOuterAddrTaken(lv.Type(), &out.mut)
						}
					}
					if s.rootParamDefs[lv] && len(f.addrTakenObjs) > 0 && f.canHoldAddr(lv.Type()) {
						s.killMatchingOuterAddrTaken(lv.Type(), &out.mut)
					}
					if outLocalRefs != nil && !s.subLocalDefs[lv] {
						outLocalRefs[lv] = true
					}
				}
				for lv := range cs.localRetRefs {
					if lt, ok := s.localTaint[lv]; ok {
						unionWriteTaintReturn(out, lt)
					}
					if outLocalRetRefs != nil && !s.subLocalDefs[lv] {
						outLocalRetRefs[lv] = true
					}
				}
				for lv := range cs.localReturnRefs {
					if lt, ok := s.localTaint[lv]; ok && lt.hasClosureTaint() {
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
					if outLocalRetRefs != nil && !s.subLocalDefs[lv] {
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
					s.walkExpr(arg, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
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
					s.walkExpr(funExpr, &funWT, funLocalRefs, outLocalRetRefs, nil)
					unionWriteTaintReturn(out, funWT)
					for lv := range funLocalRefs {
						outLocalRetRefs[lv] = true
					}
				},
				func(valExpr ast.Expr) {
					s.walkExpr(valExpr, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
				},
			)
			return false
		case *ast.StarExpr:
			if len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
				out.addrs.set(f.unknownAddrID())
			}
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				s.walkExpr(x.X, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
				return false
			}
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
					if v, ok := f.info.ObjectOf(id).(*types.Var); ok && !s.rootLocalDefs[v] && isFlowTrackedMutObj(v) {
						out.addrs.set(f.mutVars.internVar(v))
					}
				} else if star, isStar := unwrapParen(x.X).(*ast.StarExpr); isStar {
					s.walkExpr(star.X, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
					return false
				}
			}
		case *ast.IndexExpr:
			if isContainerIndexExpr(f.info, x) {
				if tv, ok := f.info.Types[x]; ok && tv.IsValue() && tv.Type != nil && f.canHoldAddr(tv.Type) {
					s.walkExpr(x.X, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
					s.walkExpr(x.Index, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
					return false
				}
			}
		case *ast.SelectorExpr:
			if key, recvType, idxExprs, ok := f.methodValReceiverPath(x); ok {
				if obj := f.implicitPtrRecvAddrObj(x); obj != nil && !s.rootLocalDefs[obj] {
					out.mut.set(f.mutVars.internVar(obj))
				}
				s.recordHolderRef(key, recvType, out, outLocalRefs, outLocalStarWrites)
				if s.rootLocalDefs[key.root] {
					if lt, ok := s.localTaint[key.root]; ok {
						out.mut.union(f.withoutUnknownAddr(lt.addrs))
					}
				} else if f.canHoldAddr(recvType) {
					out.refs.set(f.refKeys.internKey(key))
				}
				for _, idx := range idxExprs {
					s.walkExpr(idx, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
				}
				return false
			}
			if key, _, idxExprs, ok := f.holderPathOf(x); ok {
				s.recordHolderRef(key, f.info.TypeOf(x), out, outLocalRefs, outLocalStarWrites)
				for _, idx := range idxExprs {
					s.walkExpr(idx, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
				}
				return false
			}
		case *ast.Ident:
			obj := f.info.ObjectOf(x)
			if obj == nil {
				return true
			}
			if v, ok := obj.(*types.Var); ok {
				s.recordHolderRef(holderKey{root: v}, v.Type(), out, outLocalRefs, outLocalStarWrites)
			}
		}
		return true
	})
}
