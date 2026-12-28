package analyzer

import (
	"cmp"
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

func compareHolderKey(a, b holderKey) int {
	var posA, posB token.Pos
	var nameA, nameB string
	if a.root != nil {
		posA, nameA = a.root.Pos(), a.root.Name()
	}
	if b.root != nil {
		posB, nameB = b.root.Pos(), b.root.Name()
	}
	if c := cmp.Compare(posA, posB); c != 0 {
		return c
	}
	if c := cmp.Compare(nameA, nameB); c != 0 {
		return c
	}
	return cmp.Compare(a.fields, b.fields)
}

type taintFixpointConfig struct {
	state             flowState
	hasState          bool
	inheritedWrites   closureWriteMap
	ignoreReturns     bool
	includeWriteAddrs bool
	localDefs         map[types.Object]bool
	localToOuter      map[holderKey]map[holderKey]bool
	retDepth          int
	writeDepth        int
}

type taintFixpointResult struct {
	out             holderTaint
	matchWrites     closureWriteMap
	localStarWrites bitSet
}

type taintWriteEntry struct {
	target          holderKey
	expandedTargets []holderKey
	wt              writeTaint
}

type taintFixpoint struct {
	f               *funcFlow
	cfg             taintFixpointConfig
	isLocalMode     bool
	hasAliases      bool
	separatePool    bool
	out             holderTaint
	pool            closureWriteMap
	activeRetRefs   bitSet
	visitedRefs     bitSet
	visitedRetRefs  bitSet
	localStarWrites bitSet
	refWork         []pathID
	retRefWork      []pathID
}

// resolveTaintFixpoint computes the monotone least fixpoint of closure taint
// across refs, retRefs, optional live holder state/aliases, and accumulated
// write pools. All three closure-taint resolvers (resolveSelfWrittenTaint,
// expandTaint, and resolveLocalHolderTaintWithWrites) share this engine.
func (f *funcFlow) resolveTaintFixpoint(initial holderTaint, cfg taintFixpointConfig) taintFixpointResult {
	fp := taintFixpoint{
		f:            f,
		cfg:          cfg,
		isLocalMode:  cfg.localDefs != nil,
		hasAliases:   cfg.hasState && len(cfg.state.holderAliases) > 0,
		separatePool: len(cfg.inheritedWrites) > 0,
	}
	if fp.separatePool {
		fp.pool = cloneWriteMap(cfg.inheritedWrites)
	}
	fp.absorb(initial)
	fp.run()

	matchWrites := fp.out.writes
	if fp.separatePool {
		matchWrites = fp.pool
	}
	return taintFixpointResult{
		out:             fp.out,
		matchWrites:     matchWrites,
		localStarWrites: fp.localStarWrites,
	}
}

func (fp *taintFixpoint) addRef(id pathID) {
	key, ok := fp.f.refKeys.keyOf(id)
	if !ok || key.isZero() {
		return
	}
	if fp.isLocalMode && !fp.cfg.localDefs[key.root] {
		fp.out.refs.set(id)
		return
	}
	if !fp.isLocalMode {
		fp.out.refs.set(id)
	}
	if fp.cfg.hasState && !fp.visitedRefs.has(id) {
		fp.visitedRefs.set(id)
		fp.refWork = append(fp.refWork, id)
	}
}

func (fp *taintFixpoint) addRetRef(id pathID, recordInOut bool) {
	key, ok := fp.f.refKeys.keyOf(id)
	if !ok || key.isZero() {
		return
	}
	if fp.isLocalMode && !fp.cfg.localDefs[key.root] {
		fp.out.retRefs.set(id)
		fp.activeRetRefs.set(id)
		return
	}
	if !fp.isLocalMode && recordInOut {
		fp.out.retRefs.set(id)
	}
	fp.activeRetRefs.set(id)
	if fp.cfg.hasState && !fp.visitedRetRefs.has(id) {
		fp.visitedRetRefs.set(id)
		fp.retRefWork = append(fp.retRefWork, id)
	}
}

func (fp *taintFixpoint) addStarWrite(id pathID) {
	if !fp.isLocalMode {
		fp.out.starWrites.set(id)
		return
	}
	if fp.f.starKeys == nil {
		return
	}
	sk, ok := fp.f.starKeys.keyOf(id)
	if !ok || sk.ref.isZero() {
		return
	}
	if !fp.cfg.localDefs[sk.ref.root] {
		fp.out.starWrites.set(id)
		return
	}
	fp.localStarWrites.set(id)
}

func (fp *taintFixpoint) absorb(src holderTaint) {
	fp.out.mut.union(src.mut)
	fp.out.nonNilWrites.union(src.nonNilWrites)
	src.refs.forEach(fp.addRef)
	src.retRefs.forEach(func(id pathID) {
		fp.addRetRef(id, true)
	})
	src.starWrites.forEach(fp.addStarWrite)
	if len(src.writes) > 0 {
		if fp.isLocalMode && fp.cfg.writeDepth <= 0 {
			var cMut, cNNW, cRefs, cRetRefs, cStarWrites bitSet
			collapseWritesInto(&cMut, &cNNW, &cRefs, &cRetRefs, &cStarWrites, src.writes)
			fp.out.mut.union(cMut)
			fp.out.nonNilWrites.union(cNNW)
			cRefs.forEach(fp.addRef)
			cRetRefs.forEach(func(id pathID) {
				fp.addRetRef(id, true)
			})
			cStarWrites.forEach(fp.addStarWrite)
		} else {
			unionWriteMap(&fp.out.writes, src.writes)
			if fp.separatePool {
				unionWriteMap(&fp.pool, src.writes)
			}
		}
	}
	if !fp.cfg.ignoreReturns && src.returns != nil && !src.returns.isEmpty() {
		if fp.isLocalMode && fp.cfg.retDepth <= 0 {
			flat := flattenReturnsIntoDirect(holderTaint{returns: src.returns})
			fp.absorb(flat)
		} else {
			unionHolderTaintPtr(&fp.out.returns, src.returns)
		}
	}
}

func (fp *taintFixpoint) drainStateWork() {
	for len(fp.refWork) > 0 || len(fp.retRefWork) > 0 {
		for len(fp.refWork) > 0 {
			id := fp.refWork[len(fp.refWork)-1]
			fp.refWork = fp.refWork[:len(fp.refWork)-1]
			fp.resolveStateRef(id, false)
		}
		for len(fp.retRefWork) > 0 {
			id := fp.retRefWork[len(fp.retRefWork)-1]
			fp.retRefWork = fp.retRefWork[:len(fp.retRefWork)-1]
			fp.resolveStateRef(id, true)
		}
	}
}

func (fp *taintFixpoint) resolveStateRef(id pathID, isRet bool) {
	key, ok := fp.f.refKeys.keyOf(id)
	if !ok || key.isZero() {
		return
	}
	if !isRet {
		var keyAddrs bitSet
		fp.f.collectMethodValAliasedAddrHolders(fp.cfg.state, key, &keyAddrs)
		fp.out.mut.union(fp.f.withoutUnknownAddr(keyAddrs))
	}
	recordOuter := func(k holderKey) {
		oid := fp.f.refKeys.internKey(k)
		if isRet {
			fp.out.retRefs.set(oid)
			fp.activeRetRefs.set(oid)
		} else {
			fp.out.refs.set(oid)
		}
	}
	var keyTaint holderTaint
	for _, target := range fp.f.expandAliasedReadTargets(key, fp.cfg.state) {
		if fp.isLocalMode && !fp.cfg.localDefs[target.root] {
			recordOuter(target)
			continue
		}
		fp.cfg.state.collectOverlappingHolderTaint(target, &keyTaint)
		if fp.isLocalMode {
			forEachReverseOuterKey(fp.cfg.localToOuter, target, recordOuter)
		}
	}
	if isRet {
		if keyTaint.returns != nil && !keyTaint.returns.isEmpty() {
			fp.absorb(*keyTaint.returns)
		}
		keyTaint.refs.forEach(func(rid pathID) {
			fp.addRetRef(rid, false)
		})
	} else {
		fp.absorb(keyTaint)
	}
}

func (fp *taintFixpoint) snapshotWriteEntries(activePool closureWriteMap) []taintWriteEntry {
	entries := make([]taintWriteEntry, 0, len(activePool))
	for target, wt := range activePool {
		if target.isZero() || wt.isEmpty() {
			continue
		}
		var expanded []holderKey
		if fp.hasAliases {
			expanded = fp.f.expandAliasedTargets(target, fp.cfg.state)
		}
		entries = append(entries, taintWriteEntry{
			target:          target,
			expandedTargets: expanded,
			wt:              wt,
		})
	}
	slices.SortFunc(entries, func(a, b taintWriteEntry) int {
		return compareHolderKey(a.target, b.target)
	})
	return entries
}

func (fp *taintFixpoint) run() {
	entryOverlaps := func(key holderKey, readTargets []holderKey, e taintWriteEntry) bool {
		if fp.hasAliases {
			return holderKeyListsOverlap(readTargets, e.expandedTargets)
		}
		return key.overlaps(e.target)
	}
	entryPrefix := func(key holderKey, readTargets []holderKey, e taintWriteEntry) bool {
		if fp.hasAliases {
			return holderKeyListHasPrefix(readTargets, e.expandedTargets)
		}
		return key.isPrefixOf(e.target)
	}

	for {
		if fp.cfg.hasState {
			fp.drainStateWork()
		}
		activePool := fp.out.writes
		if fp.separatePool {
			activePool = fp.pool
		}
		if len(activePool) == 0 {
			break
		}
		entries := fp.snapshotWriteEntries(activePool)
		if len(entries) == 0 {
			break
		}

		prevOut := fp.out.clone()
		prevActiveRetRefs := fp.activeRetRefs.clone()
		var prevLocalStarWrites bitSet
		if fp.isLocalMode {
			prevLocalStarWrites = fp.localStarWrites.clone()
		}

		curRefs := fp.out.refs.clone()
		if fp.isLocalMode {
			curRefs.union(fp.visitedRefs)
		}
		curRetRefs := fp.activeRetRefs.clone()

		curRefs.forEach(func(id pathID) {
			key, ok := fp.f.refKeys.keyOf(id)
			if !ok || key.isZero() {
				return
			}
			var readTargets []holderKey
			if fp.hasAliases {
				readTargets = fp.f.expandAliasedReadTargets(key, fp.cfg.state)
			}
			for _, e := range entries {
				if !entryOverlaps(key, readTargets, e) {
					continue
				}
				fp.absorb(e.wt.holderTaint())
				if fp.cfg.includeWriteAddrs && !e.wt.addrs.isEmpty() && entryPrefix(key, readTargets, e) {
					fp.out.mut.union(fp.f.withoutUnknownAddr(e.wt.addrs))
				}
			}
		})

		curRetRefs.forEach(func(id pathID) {
			key, ok := fp.f.refKeys.keyOf(id)
			if !ok || key.isZero() {
				return
			}
			var readTargets []holderKey
			if fp.hasAliases {
				readTargets = fp.f.expandAliasedReadTargets(key, fp.cfg.state)
			}
			for _, e := range entries {
				if !entryOverlaps(key, readTargets, e) {
					continue
				}
				if e.wt.returns != nil && !e.wt.returns.isEmpty() {
					fp.absorb(*e.wt.returns)
				}
				e.wt.refs.forEach(func(rid pathID) {
					fp.addRetRef(rid, false)
				})
			}
		})

		changed := len(fp.refWork) > 0 || len(fp.retRefWork) > 0 ||
			!fp.out.equal(prevOut) ||
			!fp.activeRetRefs.equal(prevActiveRetRefs) ||
			(fp.isLocalMode && !fp.localStarWrites.equal(prevLocalStarWrites))
		if !changed {
			break
		}
	}
}

func (f *funcFlow) resolveSelfWrittenTaint(t holderTaint, written closureWriteMap, ignoreReturns bool) holderTaint {
	if (t.refs.isEmpty() && t.retRefs.isEmpty()) || (len(written) == 0 && len(t.writes) == 0) {
		return t
	}
	return f.resolveTaintFixpoint(t, taintFixpointConfig{
		inheritedWrites: written,
		ignoreReturns:   ignoreReturns,
	}).out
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

func selectionHasPtrRecv(sel *types.Selection) bool {
	if sel == nil {
		return false
	}
	fn, ok := sel.Obj().(*types.Func)
	if !ok {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	return ok && sig.Recv() != nil && isPointerType(sig.Recv().Type())
}

// implicitPtrRecvAddrObj reports the addressable non-pointer tracked variable
// whose address Go implicitly takes when evaluating a pointer-receiver method
// value or call (e.g. `ok.Set()`, `fn := ok.Set`, `errs.Reset()`).
func (f *funcFlow) implicitPtrRecvAddrObj(expr ast.Expr) types.Object {
	if f == nil || f.info == nil || expr == nil {
		return nil
	}
	selExpr, ok := unwrapParen(expr).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	sel := f.info.Selections[selExpr]
	if sel == nil || sel.Kind() != types.MethodVal || !selectionHasPtrRecv(sel) {
		return nil
	}
	id := baseIdentOf(selExpr.X)
	if id == nil || id.Name == "_" {
		return nil
	}
	v, ok := f.info.ObjectOf(id).(*types.Var)
	if !ok || isPointerType(v.Type()) || !isFlowTrackedMutObj(v) {
		return nil
	}
	if selectionDerefsEmbeddedPtr(sel) {
		return nil
	}
	return v
}

// callAddrInputVisitor decomposes the receiver and argument inputs of a real
// call that can mutate variables via explicit or implicit addresses. Returning
// false from any callback stops visiting early.
type callAddrInputVisitor struct {
	onImplicitPtrRecv func(obj types.Object) bool
	onErrorsAsTarget  func(targetID *ast.Ident) bool
	onMethodRecv      func(recvExpr ast.Expr, key holderKey, recvType types.Type, idxExprs []ast.Expr, hasPath, isPtrRecv bool) bool
	onArg             func(arg ast.Expr) bool
}

// visitCallAddrInputs visits the method-value receiver (including implicit
// pointer-receiver address-taking), errors.As target argument, and remaining
// call arguments of call in one authoritative place.
func (f *funcFlow) visitCallAddrInputs(call *ast.CallExpr, v callAddrInputVisitor) bool {
	if call == nil {
		return true
	}
	if selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[selExpr]; sel != nil && sel.Kind() == types.MethodVal {
			if obj := f.implicitPtrRecvAddrObj(selExpr); obj != nil && v.onImplicitPtrRecv != nil {
				if !v.onImplicitPtrRecv(obj) {
					return false
				}
			}
			if v.onMethodRecv != nil {
				key, recvType, idxExprs, hasPath := f.methodValReceiverPath(selExpr)
				if !v.onMethodRecv(selExpr.X, key, recvType, idxExprs, hasPath, selectionHasPtrRecv(sel)) {
					return false
				}
			} else if v.onArg != nil {
				if !v.onArg(selExpr.X) {
					return false
				}
			}
		}
	}
	errorsAsAddr, errorsAsTargetID := errorsAsAddrAndTarget(f.info, call)
	for _, arg := range call.Args {
		if errorsAsAddr != nil && unwrapParen(arg) == errorsAsAddr {
			if errorsAsTargetID != nil && v.onErrorsAsTarget != nil {
				if !v.onErrorsAsTarget(errorsAsTargetID) {
					return false
				}
			}
			continue
		}
		if v.onArg != nil && !v.onArg(arg) {
			return false
		}
	}
	return true
}

// callMutationVisitor receives every variable, held-address set, and
// type-fallback target that a real call may mutate via its receiver or
// arguments. Returning false from any callback stops visiting early.
type callMutationVisitor struct {
	state            *flowState
	onDirectObj      func(obj types.Object) bool
	onErrorsAsTarget func(targetID *ast.Ident) bool
	onHeldSet        func(held bitSet) bool
	onFallbackType   func(t types.Type) bool
}

// visitCallMutationTargets visits all address-mediated mutation targets of a
// real call (direct &x args, implicit pointer-receiver &x, receiver/arg
// addr-holders, and addrTakenObjs type-fallback) through one shared path.
func (f *funcFlow) visitCallMutationTargets(call *ast.CallExpr, v callMutationVisitor) bool {
	hasState := v.state != nil && v.state.reachable
	emitDirect := func(expr ast.Expr) bool {
		if v.onDirectObj == nil {
			return true
		}
		stopped := false
		f.walkExprDirectAddrs(expr, func(obj types.Object) {
			if !stopped && !v.onDirectObj(obj) {
				stopped = true
			}
		})
		return !stopped
	}
	emitHeldAndFallback := func(held bitSet, t types.Type) bool {
		if !held.isEmpty() && v.onHeldSet != nil {
			if !v.onHeldSet(held) {
				return false
			}
		}
		if len(f.addrTakenObjs) > 0 && v.onFallbackType != nil {
			if !hasState || f.hasUnknownAddr(held) || isDirectUnsafePointer(t) {
				if !v.onFallbackType(t) {
					return false
				}
			}
		}
		return true
	}
	handleExpr := func(expr ast.Expr) bool {
		if !emitDirect(expr) {
			return false
		}
		var held bitSet
		if hasState {
			held = f.exprAddrHolders(expr, *v.state)
		}
		return emitHeldAndFallback(held, f.info.TypeOf(expr))
	}

	return f.visitCallAddrInputs(call, callAddrInputVisitor{
		onImplicitPtrRecv: v.onDirectObj,
		onErrorsAsTarget:  v.onErrorsAsTarget,
		onMethodRecv: func(recvExpr ast.Expr, key holderKey, recvType types.Type, idxExprs []ast.Expr, hasPath, _ bool) bool {
			if !hasPath {
				return handleExpr(recvExpr)
			}
			if !emitDirect(recvExpr) {
				return false
			}
			if f.canHoldAddr(recvType) {
				var held bitSet
				if hasState {
					f.collectAliasedAddrHolders(*v.state, key, &held)
				}
				if !emitHeldAndFallback(held, recvType) {
					return false
				}
			}
			for _, idx := range idxExprs {
				var held bitSet
				if hasState {
					held = f.exprAddrHolders(idx, *v.state)
				}
				if !emitHeldAndFallback(held, f.info.TypeOf(idx)) {
					return false
				}
			}
			return true
		},
		onArg: handleExpr,
	})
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
		case *ast.SelectorExpr:
			if obj := f.implicitPtrRecvAddrObj(x); obj != nil {
				fn(obj)
			}
		}
		return true
	})
}

func (f *funcFlow) killCallAddrEffects(call *ast.CallExpr, state *flowState, recorded map[types.Object]bool) {
	curPkg := f.curPkg()
	killObj := func(obj types.Object) bool {
		f.killVar(state, obj)
		if recorded != nil {
			recorded[obj] = true
		}
		return true
	}
	f.visitCallMutationTargets(call, callMutationVisitor{
		state:       state,
		onDirectObj: killObj,
		onErrorsAsTarget: func(targetID *ast.Ident) bool {
			if pid, ok := f.paths.lookupVar(f.info.ObjectOf(targetID)); ok {
				state.clearKnownNilOnPossibleNonNilWrite(pid)
			}
			return true
		},
		onHeldSet: func(held bitSet) bool {
			f.killMutatedSet(held, state, recorded)
			return true
		},
		onFallbackType: func(t types.Type) bool {
			if t == nil {
				return true
			}
			for _, obj := range f.addrTakenObjs {
				if typeMayContainPtrTo(t, obj.Type(), curPkg) {
					killObj(obj)
				}
			}
			return true
		},
	})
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

	f.visitCallAddrInputs(call, callAddrInputVisitor{
		onMethodRecv: func(recvExpr ast.Expr, key holderKey, recvType types.Type, _ []ast.Expr, hasPath, isPtrRecv bool) bool {
			if !hasPath {
				widenExpr(recvExpr)
				return true
			}
			if f.hasMutableAddrContainer(recvType) || (isPtrRecv && f.canHoldAddr(recvType)) {
				widenKey(key)
			}
			return true
		},
		onArg: func(arg ast.Expr) bool {
			widenExpr(arg)
			return true
		},
	})
}

func (f *funcFlow) callCanMutateAnyTargetViaAddr(call *ast.CallExpr, targets map[types.Object]bool) bool {
	curPkg := f.curPkg()
	found := false
	f.visitCallMutationTargets(call, callMutationVisitor{
		state: &f.mayFlowTaint,
		onDirectObj: func(obj types.Object) bool {
			if targets[obj] {
				found = true
				return false
			}
			return true
		},
		onHeldSet: func(held bitSet) bool {
			for obj := range targets {
				if id, ok := f.mutVars.lookupVar(obj); ok && held.has(id) {
					found = true
					return false
				}
			}
			return true
		},
		onFallbackType: func(t types.Type) bool {
			for obj := range targets {
				if f.addrTakenSet[obj] && typeMayContainPtrTo(t, obj.Type(), curPkg) {
					found = true
					return false
				}
			}
			return true
		},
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
				if obj := f.implicitPtrRecvAddrObj(x); obj != nil {
					out.mut.set(f.mutVars.internVar(obj))
				}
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
	out := f.resolveTaintFixpoint(taint, taintFixpointConfig{
		state:             state,
		hasState:          true,
		includeWriteAddrs: true,
	}).out
	if len(out.writes) > 0 && out.returns != nil {
		resolvedRet := f.resolveSelfWrittenTaint(*out.returns, out.writes, false)
		out.returns = &resolvedRet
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
