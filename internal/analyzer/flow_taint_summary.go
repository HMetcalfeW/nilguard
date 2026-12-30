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

type litLocalFieldWrite struct {
	root             types.Object
	field            *types.Var
	directRoot       bool
	guaranteedNonNil bool
}

type litLocalElemWrite struct {
	root             types.Object
	contType         types.Type
	directRoot       bool
	isMap            bool
	delOnly          bool
	guaranteedNonNil bool
}

type litLocalIndirectStar struct {
	root             types.Object
	elemType         types.Type
	guaranteedNonNil bool
}

type litSummary struct {
	mut                        bitSet
	errorsAsWrites             bitSet
	nonNilWrites               bitSet
	refs                       bitSet
	retRefs                    bitSet
	starWrites                 bitSet
	localRefs                  map[types.Object]bool
	localRetRefs               map[types.Object]bool
	localReturnRefs            map[types.Object]bool
	localStarWrites            []localStarWrite
	returnAddrs                bitSet
	returnAddrRefs             bitSet
	writes                     closureWriteMap
	returns                    *holderTaint
	localWrites                map[holderKey]writeTaint
	capturedLocalFieldWrites   []litLocalFieldWrite
	capturedLocalElemWrites    []litLocalElemWrite
	capturedLocalIndirectStars []litLocalIndirectStar
	mutatedCapturedLocals      map[types.Object]bool
}

func (f *funcFlow) collectFuncLitTree(root *ast.FuncLit) funcLitTree {
	tree := funcLitTree{
		root:         root,
		rootLocalDef: make(map[types.Object]bool),
		rootParamDef: make(map[types.Object]bool),
		subLocalDef:  make(map[*ast.FuncLit]map[types.Object]bool),
	}
	var addrVars []types.Object
	var addrAnyVars []types.Object
	var syncIIFEPtrUses []types.Object
	var nestedUsedVars []*types.Var
	var walk func(lit *ast.FuncLit, inSyncIIFE bool)
	walk = func(lit *ast.FuncLit, inSyncIIFE bool) {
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
		var deferDirectLits map[*ast.FuncLit]bool
		ast.Inspect(lit, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if nested, ok := n.(*ast.FuncLit); ok && nested != lit {
				if f.inCgoFile && isCgoSynthesizedFuncLit(nested) {
					return true
				}
				walk(nested, inSyncIIFE && (f.syncIIFELits[nested] || deferDirectLits[nested]))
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
					if inSyncIIFE {
						if nestedLit, ok := unwrapParen(x.Call.Fun).(*ast.FuncLit); ok {
							if deferDirectLits == nil {
								deferDirectLits = make(map[*ast.FuncLit]bool)
							}
							deferDirectLits[nestedLit] = true
						}
					}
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
				if useVar, ok := f.info.Uses[x].(*types.Var); ok && !useVar.IsField() {
					nestedUsedVars = append(nestedUsedVars, useVar)
				}
				if inSyncIIFE && isPointerIdent(f.info, x) && !f.isCgoSynthetic(x) {
					if obj := f.info.ObjectOf(x); obj != nil {
						syncIIFEPtrUses = append(syncIIFEPtrUses, obj)
					}
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
					if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
						if v, ok := f.info.ObjectOf(id).(*types.Var); ok && !v.IsField() {
							addrAnyVars = append(addrAnyVars, v)
							if isFlowTrackedMutObj(v) || isUnderlyingStructType(v.Type()) {
								addrVars = append(addrVars, v)
							}
						}
					} else if v := valueAddrTakenRoot(f.info, x.X); v != nil {
						addrAnyVars = append(addrAnyVars, v)
					}
				}
			case *ast.SelectorExpr:
				if obj := f.implicitPtrRecvAddrObj(x); obj != nil {
					addrVars = append(addrVars, obj)
				} else if sel := f.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal && selectionHasPtrRecv(sel) && !selectionDerefsEmbeddedPtr(sel) && !isPointerType(f.info.TypeOf(x.X)) {
					if v := valueAddrTakenRoot(f.info, x.X); v != nil {
						addrAnyVars = append(addrAnyVars, v)
					}
				}
			}
			return true
		})
		tree.postOrder = append(tree.postOrder, lit)
	}
	walk(root, f.syncIIFELits[root])
	for _, v := range addrAnyVars {
		if !tree.rootLocalDef[v] {
			f.recordAddrTakenAnyObj(v)
		}
	}
	for _, v := range addrVars {
		if !tree.rootLocalDef[v] {
			f.recordAddrTakenObj(v)
		}
	}
	for _, obj := range syncIIFEPtrUses {
		if !tree.rootLocalDef[obj] {
			f.paths.internVar(obj)
		}
	}
	for _, useVar := range nestedUsedVars {
		if !tree.rootLocalDef[useVar] {
			f.usedVars[useVar] = true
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
		sum := summaries[lit]
		if sum == nil {
			continue
		}
		isSyncIIFE := f.syncIIFELits[lit]
		recordWritten := func(bs bitSet, mayNil bool) {
			bs.forEach(func(id pathID) {
				if obj := f.mutVars.objOf(id); obj != nil {
					if !tree.rootLocalDef[obj] && isFlowTrackedMutObj(obj) {
						f.recordMutatedOrAddrTakenObj(obj)
						if !isSyncIIFE {
							f.recordClosureWrittenObj(obj)
							if mayNil {
								f.recordClosureMayNilObj(obj)
							}
						}
					}
					return
				}
				if p := f.mutVars.pathOf(id); p.root != nil && p.root != unknownAddrVar && !tree.rootLocalDef[p.root] && !p.hasPointerOrMapHop() {
					f.recordMutatedOrAddrTakenObj(p.root)
				}
			})
		}
		recordWritten(sum.mut, true)
		recordWritten(sum.errorsAsWrites, true)
		recordWritten(sum.nonNilWrites, false)
	}
	rootSum := summaries[tree.root]
	if rootSum == nil {
		return
	}
	if !rootSum.mut.isEmpty() {
		f.closureMutates[tree.root] = rootSum.mut
	}
	if !rootSum.errorsAsWrites.isEmpty() {
		f.closureErrorsAsWrites[tree.root] = rootSum.errorsAsWrites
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

// litSummarizer holds the shared scope, scanned AST inputs, and fixpoint state
// while summarizing a single FuncLit body bottom-up into a litSummary.
type litSummarizer struct {
	f                             *funcFlow
	curPkg                        *types.Package
	rootLocalDefs                 map[types.Object]bool
	rootParamDefs                 map[types.Object]bool
	subLocalDefs                  map[types.Object]bool
	summaries                     map[*ast.FuncLit]*litSummary
	mutated                       map[types.Object]bool
	errorsAsWritten               map[types.Object]bool
	nonNilWritten                 map[types.Object]bool
	compoundMut                   bitSet
	compoundErrorsAs              bitSet
	compoundNonNilWrite           bitSet
	callFunExprs                  []ast.Expr
	callArgExprs                  []ast.Expr
	callAddrArgs                  []ast.Expr
	indirectStars                 []litIndirectStar
	returnExprs                   []ast.Expr
	edges                         []litWriteEdge
	childLocalWrites              []map[holderKey]writeTaint
	widenedLocalAddrs             map[types.Object]bool
	widenedOuterAddrs             []holderKey
	hasNakedReturn                bool
	litAliases                    map[holderKey][]litAliasEdge
	localTaint                    map[types.Object]writeTaint
	localStars                    map[types.Object][]localStarWrite
	nonFreshLocals                map[types.Object]bool
	localFreshDeps                map[types.Object][]types.Object
	localFieldWrites              []litLocalFieldWrite
	localElemWrites               []litLocalElemWrite
	localIndirectStars            []litLocalIndirectStar
	mutatedCapturedLocals         map[types.Object]bool
	forwardedCapturedFieldWrites  []litLocalFieldWrite
	forwardedCapturedElemWrites   []litLocalElemWrite
	forwardedCapturedIndirectStar []litLocalIndirectStar
}

func newLitSummarizer(
	f *funcFlow,
	rootLocalDefs map[types.Object]bool,
	rootParamDefs map[types.Object]bool,
	subLocalDefs map[types.Object]bool,
	summaries map[*ast.FuncLit]*litSummary,
) *litSummarizer {
	nonFresh := make(map[types.Object]bool, len(rootParamDefs))
	for obj := range rootParamDefs {
		nonFresh[obj] = true
	}
	return &litSummarizer{
		f:               f,
		curPkg:          f.curPkg(),
		rootLocalDefs:   rootLocalDefs,
		rootParamDefs:   rootParamDefs,
		subLocalDefs:    subLocalDefs,
		summaries:       summaries,
		mutated:         make(map[types.Object]bool),
		errorsAsWritten: make(map[types.Object]bool),
		nonNilWritten:   make(map[types.Object]bool),
		nonFreshLocals:  nonFresh,
	}
}

func isFreshLocalAllocExpr(info *types.Info, expr ast.Expr) bool {
	if info == nil || expr == nil {
		return false
	}
	e := unwrapParen(expr)
	if isNilExpr(info, e) {
		return true
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		return true
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			_, isCL := unwrapParen(x.X).(*ast.CompositeLit)
			return isCL
		}
	case *ast.CallExpr:
		if isBuiltinCall(info, x, "make") {
			return true
		}
		if isBuiltinCall(info, x, "new") && len(x.Args) == 1 {
			if tv, ok := info.Types[x.Args[0]]; ok && tv.IsType() {
				return true
			}
			return isFreshLocalAllocExpr(info, x.Args[0])
		}
	}
	return false
}

func (s *litSummarizer) markNonFreshLocal(obj types.Object) {
	if obj == nil || !s.rootLocalDefs[obj] {
		return
	}
	s.nonFreshLocals[obj] = true
}

func (s *litSummarizer) recordMutatedCapturedLocal(obj types.Object) {
	if obj == nil || !s.rootLocalDefs[obj] || s.subLocalDefs[obj] {
		return
	}
	if s.mutatedCapturedLocals == nil {
		s.mutatedCapturedLocals = make(map[types.Object]bool)
	}
	s.mutatedCapturedLocals[obj] = true
}

func (s *litSummarizer) addLocalFreshDep(src, dst types.Object) {
	if src == nil || dst == nil || src == dst || !s.subLocalDefs[src] || !s.subLocalDefs[dst] {
		return
	}
	if s.localFreshDeps == nil {
		s.localFreshDeps = make(map[types.Object][]types.Object)
	}
	s.localFreshDeps[src] = append(s.localFreshDeps[src], dst)
}

func (s *litSummarizer) recordLocalFreshnessAssign(lhs, rhs ast.Expr) {
	id := baseIdentOf(lhs)
	if id == nil || id.Name == "_" {
		return
	}
	dstObj := s.f.info.ObjectOf(id)
	if dstObj == nil || !s.subLocalDefs[dstObj] {
		return
	}
	if rhs == nil || isFreshLocalAllocExpr(s.f.info, rhs) {
		return
	}
	r := unwrapParen(rhs)
	for {
		call, isCall := r.(*ast.CallExpr)
		if !isCall || len(call.Args) != 1 {
			break
		}
		tv, ok := s.f.info.Types[call.Fun]
		if !ok || !tv.IsType() || isDirectUnsafePointer(tv.Type) {
			break
		}
		r = unwrapParen(call.Args[0])
		if isFreshLocalAllocExpr(s.f.info, r) {
			return
		}
	}
	if srcID := baseIdentOf(r); srcID != nil && srcID.Name != "_" {
		srcObj := s.f.info.ObjectOf(srcID)
		if s.subLocalDefs[srcObj] {
			s.addLocalFreshDep(srcObj, dstObj)
			return
		}
		s.markNonFreshLocal(dstObj)
		return
	}
	if u, isAddr := r.(*ast.UnaryExpr); isAddr && u.Op == token.AND {
		inner := unwrapParen(u.X)
		if srcID := baseIdentOf(inner); srcID != nil && srcID.Name != "_" {
			srcObj := s.f.info.ObjectOf(srcID)
			if s.subLocalDefs[srcObj] {
				// &localVar always points to that local variable's distinct slot.
				return
			}
			s.markNonFreshLocal(dstObj)
			return
		}
		if sel, isSel := inner.(*ast.SelectorExpr); isSel {
			if selInfo := s.f.info.Selections[sel]; selInfo != nil && selInfo.Kind() == types.FieldVal && !selectionDerefsEmbeddedPtr(selInfo) {
				if baseID := baseIdentOf(sel.X); baseID != nil && baseID.Name != "_" {
					baseObj := s.f.info.ObjectOf(baseID)
					if s.subLocalDefs[baseObj] {
						if isPointerType(baseObj.Type()) {
							s.addLocalFreshDep(baseObj, dstObj)
						}
						return
					}
				}
			}
		}
		s.markNonFreshLocal(dstObj)
		return
	}
	s.markNonFreshLocal(dstObj)
}

func (s *litSummarizer) resolveLocalFreshness() {
	if len(s.localFreshDeps) == 0 || len(s.nonFreshLocals) == 0 {
		return
	}
	queue := make([]types.Object, 0, len(s.nonFreshLocals))
	for obj := range s.nonFreshLocals {
		queue = append(queue, obj)
	}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, dst := range s.localFreshDeps[cur] {
			if !s.nonFreshLocals[dst] {
				s.nonFreshLocals[dst] = true
				queue = append(queue, dst)
			}
		}
	}
}

func (s *litSummarizer) addIndirectFieldMutTo(fld *types.Var, guaranteedNonNil bool, dstMut, dstNonNil *bitSet) {
	if fld == nil {
		return
	}
	fp := bareVarPath(unknownAddrVar).appendField(fld)
	id := s.f.mutVars.internExactPath(fp)
	if guaranteedNonNil {
		dstNonNil.set(id)
	} else {
		dstMut.set(id)
	}
}

func (s *litSummarizer) addIndirectFieldMut(fld *types.Var, guaranteedNonNil bool) {
	s.addIndirectFieldMutTo(fld, guaranteedNonNil, &s.compoundMut, &s.compoundNonNilWrite)
}

func (s *litSummarizer) addIndirectElemMutTo(contType types.Type, isMap, delOnly, guaranteedNonNil bool, dstMut, dstNonNil *bitSet) {
	if contType == nil {
		return
	}
	prefix := "*elem:"
	if delOnly {
		prefix = "*elem-del:"
	}
	tag := prefix + types.TypeString(types.Unalias(contType), nil)
	ep := bareVarPath(unknownAddrVar).appendSeg(pathSeg{kind: pathSegConstIdx, indexKey: tag, isMapIndex: isMap}, "["+tag+"]", "["+tag+"]", contType)
	id := s.f.mutVars.internExactPath(ep)
	if guaranteedNonNil && !delOnly {
		dstNonNil.set(id)
	} else {
		dstMut.set(id)
	}
}

func (s *litSummarizer) addIndirectElemMut(contType types.Type, isMap, delOnly, guaranteedNonNil bool) {
	s.addIndirectElemMutTo(contType, isMap, delOnly, guaranteedNonNil, &s.compoundMut, &s.compoundNonNilWrite)
}

func (s *litSummarizer) addIndirectStarMutTo(elemType types.Type, guaranteedNonNil bool, dstMut, dstNonNil *bitSet) {
	if elemType == nil {
		return
	}
	tag := "*indirect:" + types.TypeString(types.Unalias(elemType), nil)
	indP := bareVarPath(unknownAddrVar).appendSeg(pathSeg{kind: pathSegConstIdx, indexKey: tag}, "["+tag+"]", "["+tag+"]", elemType)
	id := s.f.mutVars.internExactPath(indP)
	if guaranteedNonNil {
		dstNonNil.set(id)
	} else {
		dstMut.set(id)
	}
}

func (s *litSummarizer) addIndirectStarMut(elemType types.Type, guaranteedNonNil bool) {
	s.addIndirectStarMutTo(elemType, guaranteedNonNil, &s.compoundMut, &s.compoundNonNilWrite)
}

func (s *litSummarizer) recordLocalCompoundMut(p canonPath, guaranteedNonNil bool) {
	if p.root == nil || !s.rootLocalDefs[p.root] || p.isBare() {
		return
	}
	if fld := p.lastField(); fld != nil {
		if p.hasPointerHopBeforeLastSeg() {
			s.localFieldWrites = append(s.localFieldWrites, litLocalFieldWrite{
				root:             p.root,
				field:            fld,
				directRoot:       len(p.segs) == 1,
				guaranteedNonNil: guaranteedNonNil,
			})
		}
		return
	}
	if p.isSliceOrArrayIndex() || p.isMapLookup() {
		if parent, okP := p.parentPath(); okP && isContainerType(parent.typ) {
			if _, isArr := isArrayType(parent.typ); !isArr || parent.hasPointerOrMapHop() {
				s.localElemWrites = append(s.localElemWrites, litLocalElemWrite{
					root:             parent.root,
					contType:         parent.typ,
					directRoot:       parent.isBare(),
					isMap:            parent.isMap,
					guaranteedNonNil: guaranteedNonNil,
				})
			}
		}
	}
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
	s := newLitSummarizer(f, rootLocalDefs, rootParamDefs, subLocalDefs, summaries)
	s.scanBody(lit)
	s.resolveLocalFreshness()
	s.recordDirectMutations(sum)
	s.expandWriteEdges()
	s.resolveLocalTaint()
	outLocalStarWrites := s.resolveIndirectStarWrites(sum)
	s.resolveCallAddrArgs(sum)
	invokedTaint := s.collectInvokedTaint(sum, outLocalStarWrites)
	s.collectReturnTaint(sum)
	s.collectWrites(sum)
	s.resolveSelfWrites(sum, invokedTaint.addrRefs)
	if len(s.forwardedCapturedFieldWrites) > 0 {
		sum.capturedLocalFieldWrites = append(sum.capturedLocalFieldWrites, s.forwardedCapturedFieldWrites...)
	}
	if len(s.forwardedCapturedElemWrites) > 0 {
		sum.capturedLocalElemWrites = append(sum.capturedLocalElemWrites, s.forwardedCapturedElemWrites...)
	}
	if len(s.forwardedCapturedIndirectStar) > 0 {
		sum.capturedLocalIndirectStars = append(sum.capturedLocalIndirectStars, s.forwardedCapturedIndirectStar...)
	}
	sum.errorsAsWrites.andNot(sum.mut)
	sum.nonNilWrites.andNot(sum.mut)
	sum.nonNilWrites.andNot(sum.errorsAsWrites)
	return sum
}

func (s *litSummarizer) markWidenedLocalAddr(obj types.Object) {
	if s.widenedLocalAddrs == nil {
		s.widenedLocalAddrs = make(map[types.Object]bool)
	}
	s.widenedLocalAddrs[obj] = true
}

func (s *litSummarizer) recordDirectMut(expr, rhs ast.Expr) {
	id := baseIdentOf(expr)
	if id == nil || id.Name == "_" {
		return
	}
	obj := s.f.info.ObjectOf(id)
	if obj == nil {
		return
	}
	if !s.rootLocalDefs[obj] && isFlowTrackedMutObj(obj) {
		s.f.recordClosureMutPos(s.f.mutVars.internVar(obj), expr.Pos())
	}
	if isPointerType(obj.Type()) && rhs != nil && s.f.isGuaranteedNonNilExpr(rhs) {
		s.nonNilWritten[obj] = true
		return
	}
	s.mutated[obj] = true
	if rhs != nil && isNilExpr(s.f.info, rhs) {
		if v, okV := obj.(*types.Var); okV && !s.rootLocalDefs[v] {
			sentinel := bareVarPath(v).appendSeg(pathSeg{kind: pathSegConstIdx, indexKey: "*litnil"}, "[*litnil]", "[*litnil]", types.Typ[types.Invalid])
			s.compoundMut.set(s.f.mutVars.internExactPath(sentinel))
		}
	}
}

func (s *litSummarizer) sanitizeOuterCompoundPath(p canonPath) (canonPath, bool) {
	if p.root == nil || s.rootLocalDefs[p.root] || p.isBare() {
		return canonPath{}, false
	}
	out := p
	copied := false
	for i, seg := range out.segs {
		if seg.indexVar != nil && s.rootLocalDefs[seg.indexVar] {
			if !copied {
				segsCopy := make([]pathSeg, len(out.segs))
				copy(segsCopy, out.segs)
				out.segs = segsCopy
				copied = true
			}
			out.segs[i] = pathSeg{kind: pathSegVarIdx, isMapIndex: seg.isMapIndex}
		}
	}
	if copied {
		out.canonDisplay = rebuildMutPathCanon(out)
		out.display = out.canonDisplay
	}
	return out, true
}

func rebuildMutPathCanon(p canonPath) string {
	b := p.root.Name()
	for _, seg := range p.segs {
		switch seg.kind {
		case pathSegField:
			if seg.field != nil {
				b += "." + seg.field.Name()
			}
		case pathSegConstIdx:
			b += "[" + seg.indexKey + "]"
		case pathSegVarIdx:
			if seg.indexVar != nil {
				b += "[" + seg.indexVar.Name() + "]"
			} else {
				b += "[*]"
			}
		case pathSegSelKey:
			b += "[" + seg.indexKey + "]"
		}
	}
	return b
}

func (s *litSummarizer) addCompoundMutPath(p canonPath, pos token.Pos, guaranteedNonNil, isLitNil, isErrorsAs bool) {
	if p.root != nil && s.rootLocalDefs[p.root] {
		if !isErrorsAs {
			s.recordLocalCompoundMut(p, guaranteedNonNil)
		}
		return
	}
	cp, ok := s.sanitizeOuterCompoundPath(p)
	if !ok {
		return
	}
	id := s.f.mutVars.internExactPath(cp)
	s.f.recordClosureMutPos(id, pos)
	switch {
	case isErrorsAs:
		s.compoundErrorsAs.set(id)
	case guaranteedNonNil:
		s.compoundNonNilWrite.set(id)
	default:
		s.compoundMut.set(id)
		if isLitNil {
			pathSentinel := cp.appendSeg(pathSeg{kind: pathSegConstIdx, indexKey: "*litnil"}, "[*litnil]", "[*litnil]", types.Typ[types.Invalid])
			s.compoundMut.set(s.f.mutVars.internExactPath(pathSentinel))
			if cp.isSliceOrArrayIndex() {
				if parent, okP := cp.parentPath(); okP {
					sentinel := parent.appendSeg(pathSeg{kind: pathSegConstIdx, indexKey: "*litnil"}, "[*litnil]", "[*litnil]", types.Typ[types.Invalid])
					s.compoundMut.set(s.f.mutVars.internExactPath(sentinel))
				}
			}
		}
	}
}

func (s *litSummarizer) addContainerWildcardMut(contP canonPath, pos token.Pos, isMap, guaranteedNonNil, isLitNil bool) {
	if contP.root == nil || s.rootLocalDefs[contP.root] {
		return
	}
	base := contP
	if !base.isBare() {
		var ok bool
		base, ok = s.sanitizeOuterCompoundPath(base)
		if !ok {
			return
		}
	}
	elemT := containerElemType(base.typ)
	if elemT == nil {
		elemT = types.Typ[types.Invalid]
	}
	wild := base.appendSeg(pathSeg{kind: pathSegVarIdx, isMapIndex: isMap}, "[*]", "[*]", elemT)
	id := s.f.mutVars.internExactPath(wild)
	s.f.recordClosureMutPos(id, pos)
	if guaranteedNonNil {
		s.compoundNonNilWrite.set(id)
	} else {
		s.compoundMut.set(id)
		if isLitNil && !isMap {
			sentinel := base.appendSeg(pathSeg{kind: pathSegConstIdx, indexKey: "*litnil"}, "[*litnil]", "[*litnil]", types.Typ[types.Invalid])
			s.compoundMut.set(s.f.mutVars.internExactPath(sentinel))
		}
	}
}

func (s *litSummarizer) addDerefPrefixMut(baseP canonPath, pos token.Pos) {
	if baseP.root == nil || s.rootLocalDefs[baseP.root] {
		return
	}
	bp := baseP
	if !bp.isBare() {
		var ok bool
		bp, ok = s.sanitizeOuterCompoundPath(bp)
		if !ok {
			return
		}
	}
	sentinel := bp.appendSeg(pathSeg{kind: pathSegConstIdx, indexKey: "*deref"}, "[*deref]", "[*deref]", types.Typ[types.Invalid])
	id := s.f.mutVars.internExactPath(sentinel)
	s.f.recordClosureMutPos(id, pos)
	s.compoundMut.set(id)
}

func (s *litSummarizer) recordMutTarget(lhs, rhs ast.Expr) {
	if lhs == nil {
		return
	}
	if id := baseIdentOf(lhs); id != nil {
		s.recordDirectMut(lhs, rhs)
		return
	}
	f := s.f
	unwrapped := unwrapParen(lhs)
	if star, isStar := unwrapped.(*ast.StarExpr); isStar {
		s.indirectStars = append(s.indirectStars, litIndirectStar{star: star, rhs: rhs})
		if elemType := f.info.TypeOf(star); elemType != nil {
			gNonNil := rhs != nil && f.isGuaranteedNonNilExpr(rhs)
			if starID := baseIdentOf(star.X); starID != nil && starID.Name != "_" {
				if starObj := f.info.ObjectOf(starID); starObj != nil && s.rootLocalDefs[starObj] {
					s.localIndirectStars = append(s.localIndirectStars, litLocalIndirectStar{
						root:             starObj,
						elemType:         elemType,
						guaranteedNonNil: gNonNil,
					})
					return
				}
			}
			s.addIndirectStarMut(elemType, gNonNil)
		}
		if baseP, st := decomposePath(f.info, star.X); st == pathOK && !s.rootLocalDefs[baseP.root] {
			if _, isArr := isArrayPtrType(baseP.typ); isArr {
				s.addContainerWildcardMut(baseP, lhs.Pos(), false, false, rhs != nil && isNilExpr(f.info, rhs))
			}
			if stType, isStruct := derefType(baseP.typ).Underlying().(*types.Struct); isStruct {
				for fi := range stType.NumFields() {
					fld := stType.Field(fi)
					fp := baseP.appendField(fld)
					if fp.depth <= maxTrackedPathDepth {
						s.addCompoundMutPath(fp, lhs.Pos(), false, false, false)
					}
				}
			}
			s.addDerefPrefixMut(baseP, lhs.Pos())
		}
		return
	}
	gNonNil := rhs != nil && f.isGuaranteedNonNilExpr(rhs)
	litNil := rhs != nil && isNilExpr(f.info, rhs)

	// Peel trailing field selectors in case an earlier index expression is non-stable
	// (e.g. `boxes[i+1].Ptr = nil` or `MySlice(xs)[0] = nil`).
	var trailingFields []*types.Var
	cur := unwrapped
	for {
		sel, isSel := cur.(*ast.SelectorExpr)
		if !isSel {
			break
		}
		if lp, st := decomposePath(f.info, unwrapped); st == pathOK {
			s.addCompoundMutPath(lp, lhs.Pos(), gNonNil, litNil, false)
			return
		}
		selection := f.info.Selections[sel]
		if selection == nil || selection.Kind() != types.FieldVal {
			break
		}
		fld, okF := selection.Obj().(*types.Var)
		if !okF {
			break
		}
		trailingFields = append(trailingFields, fld)
		cur = unwrapParen(sel.X)
	}

	if idx, isIdx := cur.(*ast.IndexExpr); isIdx {
		if isMapType(f.info.TypeOf(idx.X)) {
			mp, stM := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, idx.X))
			if stM == pathOK && !s.rootLocalDefs[mp.root] {
				elemT := containerElemType(mp.typ)
				if elemT == nil {
					elemT = types.Typ[types.Invalid]
				}
				var ep canonPath
				if seg, srcK, canonK, okK := resolveStableIndex(f.info, idx.Index, true); okK && (seg.indexVar == nil || !s.rootLocalDefs[seg.indexVar]) {
					ep = mp.appendSeg(seg, "["+srcK+"]", "["+canonK+"]", elemT)
				} else {
					ep = mp.appendSeg(pathSeg{kind: pathSegVarIdx, isMapIndex: true}, "[*]", "[*]", elemT)
				}
				for fi := len(trailingFields) - 1; fi >= 0; fi-- {
					ep = ep.appendField(trailingFields[fi])
				}
				if ep.depth <= maxTrackedPathDepth {
					s.addCompoundMutPath(ep, lhs.Pos(), gNonNil, litNil, false)
				}
			} else if stM == pathOK && s.rootLocalDefs[mp.root] {
				if len(trailingFields) > 0 {
					s.localFieldWrites = append(s.localFieldWrites, litLocalFieldWrite{
						root:             mp.root,
						field:            trailingFields[0],
						directRoot:       false,
						guaranteedNonNil: gNonNil,
					})
				} else {
					s.localElemWrites = append(s.localElemWrites, litLocalElemWrite{
						root:             mp.root,
						contType:         mp.typ,
						directRoot:       mp.isBare(),
						isMap:            true,
						guaranteedNonNil: gNonNil,
					})
				}
			} else if _, contType, _, okD := extractDerefContainerBase(f.info, idx.X); okD {
				if len(trailingFields) > 0 {
					s.addIndirectFieldMut(trailingFields[0], gNonNil)
				} else {
					s.addIndirectElemMut(contType, true, false, gNonNil)
				}
			}
			return
		}
		// Slice / array / array-ptr index write.
		var cp canonPath
		var partial bool
		var okC bool
		if sp, part, okS := unwrapSharedSliceTarget(f.info, idx.X); okS {
			cp, partial, okC = sp, part, true
		} else if ap, stA := decomposePath(f.info, idx.X); stA == pathOK && isContainerType(ap.typ) {
			cp, okC = ap, true
		}
		if okC && !s.rootLocalDefs[cp.root] {
			elemT := containerElemType(cp.typ)
			if elemT == nil {
				elemT = types.Typ[types.Invalid]
			}
			var ep canonPath
			if !partial {
				if seg, srcK, canonK, okIdx := resolveStableIndex(f.info, idx.Index, false); okIdx && seg.kind == pathSegConstIdx {
					ep = cp.appendSeg(seg, "["+srcK+"]", "["+canonK+"]", elemT)
				}
			}
			if ep.root == nil {
				ep = cp.appendSeg(pathSeg{kind: pathSegVarIdx}, "[*]", "[*]", elemT)
			}
			for fi := len(trailingFields) - 1; fi >= 0; fi-- {
				ep = ep.appendField(trailingFields[fi])
			}
			if ep.depth <= maxTrackedPathDepth {
				s.addCompoundMutPath(ep, lhs.Pos(), gNonNil, litNil && len(trailingFields) == 0, false)
			}
		} else if okC && s.rootLocalDefs[cp.root] {
			if _, isArr := isArrayType(cp.typ); !isArr || cp.hasPointerOrMapHop() {
				if len(trailingFields) > 0 {
					s.localFieldWrites = append(s.localFieldWrites, litLocalFieldWrite{
						root:             cp.root,
						field:            trailingFields[0],
						directRoot:       false,
						guaranteedNonNil: gNonNil,
					})
				} else {
					s.localElemWrites = append(s.localElemWrites, litLocalElemWrite{
						root:             cp.root,
						contType:         cp.typ,
						directRoot:       cp.isBare(),
						isMap:            false,
						guaranteedNonNil: gNonNil,
					})
				}
			}
		} else if _, contType, _, okD := extractDerefContainerBase(f.info, idx.X); okD {
			if len(trailingFields) > 0 {
				s.addIndirectFieldMut(trailingFields[0], gNonNil)
			} else {
				s.addIndirectElemMut(contType, false, false, gNonNil)
			}
		}
		return
	}

	if len(trailingFields) > 0 {
		if star, isStar := cur.(*ast.StarExpr); isStar {
			if starID := baseIdentOf(star.X); starID != nil && starID.Name != "_" {
				if starObj := f.info.ObjectOf(starID); starObj != nil && s.rootLocalDefs[starObj] {
					s.localFieldWrites = append(s.localFieldWrites, litLocalFieldWrite{
						root:             starObj,
						field:            trailingFields[0],
						directRoot:       len(trailingFields) == 1 && !isPointerType(f.info.TypeOf(star)),
						guaranteedNonNil: gNonNil,
					})
					return
				}
			}
		}
		s.addIndirectFieldMut(trailingFields[0], gNonNil)
		return
	}

	if lp, st := decomposePath(f.info, unwrapped); st == pathOK {
		s.addCompoundMutPath(lp, lhs.Pos(), gNonNil, litNil, false)
	}
}

func (s *litSummarizer) recordWriteEdge(targetExpr ast.Expr, exprs []ast.Expr) {
	if targetExpr == nil {
		return
	}
	lhsType := s.f.lhsTargetType(targetExpr)
	canClosure := s.f.canHoldClosure(lhsType)
	canAddr := s.f.canHoldAddr(lhsType)
	if !canClosure && !canAddr {
		return
	}
	key, _, _, ok := s.f.holderPathOf(targetExpr)
	if !ok {
		return
	}
	s.edges = append(s.edges, litWriteEdge{
		target:     key,
		isLocal:    s.rootLocalDefs[key.root],
		canClosure: canClosure,
		canAddr:    canAddr,
		exprs:      exprs,
	})
}

func (s *litSummarizer) scanBody(lit *ast.FuncLit) {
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
			if cs := s.summaries[x]; cs != nil {
				if len(cs.localWrites) > 0 {
					s.childLocalWrites = append(s.childLocalWrites, cs.localWrites)
				}
				for obj := range cs.mutatedCapturedLocals {
					if s.subLocalDefs[obj] {
						s.markNonFreshLocal(obj)
					} else if s.rootLocalDefs[obj] {
						s.recordMutatedCapturedLocal(obj)
					}
				}
			}
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(s.f.info, x) {
				return false
			}
			s.scanCallExpr(x)
		case *ast.AssignStmt:
			s.scanAssignStmt(x)
		case *ast.ValueSpec:
			s.scanValueSpec(x)
		case *ast.TypeSwitchStmt:
			s.scanTypeSwitchStmt(x)
		case *ast.RangeStmt:
			s.scanRangeStmt(x)
		case *ast.IncDecStmt:
			s.recordMutTarget(x.X, nil)
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
					if obj := s.f.info.ObjectOf(id); obj != nil {
						if s.subLocalDefs[obj] {
							s.markNonFreshLocal(obj)
						} else if s.rootLocalDefs[obj] {
							s.recordMutatedCapturedLocal(obj)
						}
					}
				}
			}
		case *ast.ReturnStmt:
			if len(x.Results) == 0 {
				s.hasNakedReturn = true
			} else {
				s.returnExprs = append(s.returnExprs, x.Results...)
			}
		case *ast.SendStmt:
			s.recordWriteEdge(x.Chan, []ast.Expr{x.Value})
		}
		return true
	})

	if s.hasNakedReturn && lit.Type != nil && lit.Type.Results != nil {
		for _, field := range lit.Type.Results.List {
			for _, name := range field.Names {
				if name.Name != "_" {
					s.returnExprs = append(s.returnExprs, name)
				}
			}
		}
	}
}

func (s *litSummarizer) scanCallExpr(x *ast.CallExpr) {
	f := s.f
	if !isRealCall(f.info, x) {
		if isBuiltinCall(f.info, x, "copy") && len(x.Args) == 2 {
			s.recordWriteEdge(x.Args[0], []ast.Expr{x.Args[1]})
			if cp, _, okS := unwrapSharedSliceTarget(f.info, x.Args[0]); okS {
				if s.rootLocalDefs[cp.root] {
					if _, isArr := isArrayType(cp.typ); !isArr || cp.hasPointerOrMapHop() {
						s.localElemWrites = append(s.localElemWrites, litLocalElemWrite{
							root:       cp.root,
							contType:   cp.typ,
							directRoot: cp.isBare(),
						})
					}
				} else {
					s.addContainerWildcardMut(cp, x.Pos(), false, false, false)
				}
			} else if _, contType, _, okD := extractDerefContainerBase(f.info, x.Args[0]); okD {
				s.addIndirectElemMut(contType, false, false, false)
			}
		} else if isBuiltinCall(f.info, x, "clear") && len(x.Args) == 1 {
			if isMapType(f.info.TypeOf(x.Args[0])) {
				if mp, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, x.Args[0])); st == pathOK {
					if s.rootLocalDefs[mp.root] {
						s.localElemWrites = append(s.localElemWrites, litLocalElemWrite{
							root:       mp.root,
							contType:   mp.typ,
							directRoot: mp.isBare(),
							isMap:      true,
							delOnly:    true,
						})
					} else if mp.isBare() || func() bool { _, ok := s.sanitizeOuterCompoundPath(mp); return ok }() {
						cleanMP := mp
						if !cleanMP.isBare() {
							cleanMP, _ = s.sanitizeOuterCompoundPath(cleanMP)
						}
						delP := cleanMP.appendSeg(pathSeg{kind: pathSegConstIdx, isMapIndex: true, indexKey: "*del:"}, "[*del:]", "[*del:]", types.Typ[types.Invalid])
						delID := f.mutVars.internExactPath(delP)
						f.recordClosureMutPos(delID, x.Pos())
						s.compoundMut.set(delID)
					}
				} else if _, contType, _, okD := extractDerefContainerBase(f.info, x.Args[0]); okD {
					s.addIndirectElemMut(contType, true, true, false)
				}
			} else if cp, _, okS := unwrapSharedSliceTarget(f.info, x.Args[0]); okS {
				if s.rootLocalDefs[cp.root] {
					if _, isArr := isArrayType(cp.typ); !isArr || cp.hasPointerOrMapHop() {
						s.localElemWrites = append(s.localElemWrites, litLocalElemWrite{
							root:       cp.root,
							contType:   cp.typ,
							directRoot: cp.isBare(),
						})
					}
				} else {
					s.addContainerWildcardMut(cp, x.Pos(), false, false, true)
				}
			} else if _, contType, _, okD := extractDerefContainerBase(f.info, x.Args[0]); okD {
				s.addIndirectElemMut(contType, false, false, false)
			}
		} else if isBuiltinCall(f.info, x, "delete") && len(x.Args) == 2 {
			if mp, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, x.Args[0])); st == pathOK {
				if s.rootLocalDefs[mp.root] {
					s.localElemWrites = append(s.localElemWrites, litLocalElemWrite{
						root:       mp.root,
						contType:   mp.typ,
						directRoot: mp.isBare(),
						isMap:      true,
						delOnly:    true,
					})
				} else {
					constKey := ""
					if seg, _, _, okK := resolveStableIndex(f.info, x.Args[1], true); okK && seg.kind == pathSegConstIdx {
						constKey = seg.indexKey
					}
					cleanMP := mp
					okMP := true
					if !cleanMP.isBare() {
						cleanMP, okMP = s.sanitizeOuterCompoundPath(cleanMP)
					}
					if okMP {
						tag := "*del:" + constKey
						delP := cleanMP.appendSeg(pathSeg{kind: pathSegConstIdx, isMapIndex: true, indexKey: tag}, "["+tag+"]", "["+tag+"]", types.Typ[types.Invalid])
						delID := f.mutVars.internExactPath(delP)
						f.recordClosureMutPos(delID, x.Pos())
						s.compoundMut.set(delID)
					}
				}
			} else if _, contType, _, okD := extractDerefContainerBase(f.info, x.Args[0]); okD {
				s.addIndirectElemMut(contType, true, true, false)
			}
		} else if isBuiltinCall(f.info, x, "append") && len(x.Args) >= 2 && !isProvablyFreshAppendBase(f.info, x.Args[0]) {
			allNonNil := true
			anyNil := false
			for _, arg := range x.Args[1:] {
				if !f.isGuaranteedNonNilExpr(arg) {
					allNonNil = false
				}
				if isNilExpr(f.info, arg) {
					anyNil = true
				}
			}
			if cp, _, okS := unwrapSharedSliceTarget(f.info, x.Args[0]); okS {
				if s.rootLocalDefs[cp.root] {
					if _, isArr := isArrayType(cp.typ); !isArr || cp.hasPointerOrMapHop() {
						s.localElemWrites = append(s.localElemWrites, litLocalElemWrite{
							root:             cp.root,
							contType:         cp.typ,
							directRoot:       cp.isBare(),
							guaranteedNonNil: allNonNil,
						})
					}
				} else {
					s.addContainerWildcardMut(cp, x.Pos(), false, allNonNil, anyNil)
				}
			} else if _, contType, _, okD := extractDerefContainerBase(f.info, x.Args[0]); okD {
				s.addIndirectElemMut(contType, false, false, allNonNil)
			}
		}
		return
	}
	// Record outer compound/container TargetingOps & compound address-takes inside the closure.
	if sel, isSel := unwrapParen(x.Fun).(*ast.SelectorExpr); isSel {
		if selection := f.info.Selections[sel]; selection != nil && selection.Kind() == types.MethodVal {
			if finalP, finalT, okR := resolveMethodFinalReceiver(f.info, sel); okR && !s.rootLocalDefs[finalP.root] {
				if !isPointerType(finalT) && selectionHasPtrRecv(selection) {
					if !finalP.isBare() {
						s.addCompoundMutPath(finalP, x.Pos(), false, false, false)
					}
					if isContainerType(finalT) {
						s.addContainerWildcardMut(finalP, x.Pos(), isMapType(finalT), false, false)
					}
				} else if isPointerType(finalT) {
					s.addDerefPrefixMut(finalP, x.Pos())
				} else if isMapType(finalT) {
					s.addContainerWildcardMut(finalP, x.Pos(), true, false, false)
				} else if sliceBase, _, okS := unwrapSharedSliceTarget(f.info, sel.X); okS && finalP.equal(sliceBase) {
					s.addContainerWildcardMut(sliceBase, x.Pos(), false, false, false)
				} else if isSliceType(finalT) {
					s.addContainerWildcardMut(finalP, x.Pos(), false, false, false)
				}
			}
		}
	}
	if isErrorsAsCall(f.info, x) && len(x.Args) >= 2 {
		if u, isU := unwrapParen(x.Args[1]).(*ast.UnaryExpr); isU && u.Op == token.AND {
			if tp, st := decomposePath(f.info, u.X); st == pathOK && !tp.isBare() {
				s.addCompoundMutPath(tp, x.Pos(), false, false, true)
			}
		}
	}
	for _, arg := range x.Args {
		a := unwrapParen(arg)
		if u, isAddr := a.(*ast.UnaryExpr); isAddr && u.Op == token.AND && !f.errorsAsAddrExprs[u] {
			if tp, st := decomposePath(f.info, u.X); st == pathOK {
				if !tp.isBare() {
					s.addCompoundMutPath(tp, x.Pos(), false, false, false)
				}
				if isContainerType(tp.typ) {
					s.addContainerWildcardMut(tp, x.Pos(), tp.isMap, false, false)
				}
			}
			continue
		}
		if sliceBase, _, okS := unwrapSharedSliceTarget(f.info, a); okS {
			s.addContainerWildcardMut(sliceBase, x.Pos(), false, false, false)
			continue
		}
		if argP, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, a)); st == pathOK && !s.rootLocalDefs[argP.root] {
			if argP.isMap {
				s.addContainerWildcardMut(argP, x.Pos(), true, false, false)
			} else if argP.isPtr {
				s.addDerefPrefixMut(argP, x.Pos())
			}
		}
	}
	f.visitCallAddrInputs(x, callAddrInputVisitor{
		onImplicitPtrRecv: func(obj types.Object) bool {
			s.mutated[obj] = true
			if !s.rootLocalDefs[obj] && isFlowTrackedMutObj(obj) {
				f.recordClosureMutPos(f.mutVars.internVar(obj), x.Pos())
			}
			return true
		},
		onErrorsAsTarget: func(targetID *ast.Ident) bool {
			if obj := f.info.ObjectOf(targetID); obj != nil && isPointerType(obj.Type()) {
				s.errorsAsWritten[obj] = true
			}
			return true
		},
		onMethodRecv: func(recvExpr ast.Expr, key holderKey, _ types.Type, _ []ast.Expr, hasPath, isPtrRecv bool) bool {
			if len(f.addrTakenObjs) == 0 {
				return true
			}
			s.callAddrArgs = append(s.callAddrArgs, recvExpr)
			s.collectWidenedLocalAddrs(recvExpr, &s.widenedLocalAddrs)
			if isPtrRecv && hasPath && s.rootLocalDefs[key.root] && s.typeMayContainAnyOuterAddrTaken(f.info.TypeOf(recvExpr)) {
				s.markWidenedLocalAddr(key.root)
			}
			return true
		},
		onArg: func(arg ast.Expr) bool {
			if len(f.addrTakenObjs) == 0 {
				return true
			}
			s.callAddrArgs = append(s.callAddrArgs, arg)
			s.collectWidenedLocalAddrs(arg, &s.widenedLocalAddrs)
			return true
		},
	})
	if f.isMethodCallFun(x.Fun) {
		s.callArgExprs = append(s.callArgExprs, x.Fun)
	} else {
		s.callFunExprs = append(s.callFunExprs, x.Fun)
	}
	s.callArgExprs = append(s.callArgExprs, x.Args...)
	if key, recvType, args, ok := f.methodCallReceiverPath(x); ok && len(args) > 0 {
		canClosure := f.canHoldClosure(recvType)
		canAddr := f.canHoldAddr(recvType)
		if canClosure || canAddr {
			s.edges = append(s.edges, litWriteEdge{
				target:     key,
				isLocal:    s.rootLocalDefs[key.root],
				canClosure: canClosure,
				canAddr:    canAddr,
				exprs:      args,
			})
		}
	}
}

func (s *litSummarizer) scanAssignStmt(x *ast.AssignStmt) {
	for i, l := range x.Lhs {
		var rhs ast.Expr
		if x.Tok == token.ASSIGN || x.Tok == token.DEFINE {
			if len(x.Lhs) == len(x.Rhs) {
				rhs = x.Rhs[i]
				s.recordLocalAlias(l, rhs)
				s.recordLocalFreshnessAssign(l, rhs)
			} else {
				if id := baseIdentOf(l); id != nil && id.Name != "_" {
					s.markNonFreshLocal(s.f.info.ObjectOf(id))
				}
				if i == 0 && len(x.Lhs) == 2 && len(x.Rhs) == 1 {
					if _, isTA := unwrapParen(x.Rhs[0]).(*ast.TypeAssertExpr); isTA {
						s.recordLocalAlias(l, x.Rhs[0])
					}
				}
			}
		} else if id := baseIdentOf(l); id != nil && id.Name != "_" {
			s.markNonFreshLocal(s.f.info.ObjectOf(id))
		}
		s.recordMutTarget(l, rhs)
		if slotRHS := assignSlotRHS(x.Rhs, i); slotRHS != nil {
			s.recordWriteEdge(l, []ast.Expr{slotRHS})
		}
	}
}

func (s *litSummarizer) scanValueSpec(x *ast.ValueSpec) {
	for i, name := range x.Names {
		slotRHS := assignSlotRHS(x.Values, i)
		if slotRHS == nil {
			continue
		}
		if len(x.Names) == len(x.Values) {
			s.recordLocalAlias(name, slotRHS)
			s.recordLocalFreshnessAssign(name, slotRHS)
		} else {
			if name != nil && name.Name != "_" {
				s.markNonFreshLocal(s.f.info.ObjectOf(name))
			}
			if i == 0 && len(x.Names) == 2 && len(x.Values) == 1 {
				if _, isTA := unwrapParen(x.Values[0]).(*ast.TypeAssertExpr); isTA {
					s.recordLocalAlias(name, x.Values[0])
				}
			}
		}
		s.recordWriteEdge(name, []ast.Expr{slotRHS})
	}
}

func (s *litSummarizer) scanTypeSwitchStmt(x *ast.TypeSwitchStmt) {
	swExpr := typeSwitchExpr(x)
	if swExpr == nil || x.Body == nil {
		return
	}
	f := s.f
	for _, stmt := range x.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		implObj := f.info.Implicits[cc]
		if implObj == nil {
			continue
		}
		s.markNonFreshLocal(implObj)
		canClosure := f.canHoldClosure(implObj.Type())
		canAddr := f.canHoldAddr(implObj.Type())
		if !canClosure && !canAddr {
			continue
		}
		s.recordAliases(holderKey{root: implObj}, implObj.Type(), swExpr, false)
		s.edges = append(s.edges, litWriteEdge{
			target:     holderKey{root: implObj},
			isLocal:    s.rootLocalDefs[implObj],
			canClosure: canClosure,
			canAddr:    canAddr,
			exprs:      []ast.Expr{swExpr},
		})
	}
}

func (s *litSummarizer) scanRangeStmt(x *ast.RangeStmt) {
	f := s.f
	for _, target := range []ast.Expr{x.Key, x.Value} {
		if id := baseIdentOf(target); id != nil && id.Name != "_" {
			s.markNonFreshLocal(f.info.ObjectOf(id))
		}
	}
	s.recordMutTarget(x.Key, nil)
	s.recordMutTarget(x.Value, nil)
	if f.isRangeOverFunc(x) {
		s.callFunExprs = append(s.callFunExprs, x.X)
		if len(f.addrTakenObjs) > 0 {
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if target == nil || !f.canHoldAddr(f.lhsTargetType(target)) {
					continue
				}
				if key, _, _, ok := f.holderPathOf(target); ok {
					if s.rootLocalDefs[key.root] {
						s.markWidenedLocalAddr(key.root)
					} else {
						s.widenedOuterAddrs = append(s.widenedOuterAddrs, key)
					}
				}
			}
		}
	}
	s.recordWriteEdge(x.Key, []ast.Expr{x.X})
	s.recordWriteEdge(x.Value, []ast.Expr{x.X})
}

func (s *litSummarizer) recordDirectMutations(sum *litSummary) {
	recordCapturedMut := func(obj types.Object) {
		if s.rootLocalDefs[obj] && !s.subLocalDefs[obj] {
			if sum.mutatedCapturedLocals == nil {
				sum.mutatedCapturedLocals = make(map[types.Object]bool)
			}
			sum.mutatedCapturedLocals[obj] = true
		}
	}
	for obj := range s.mutatedCapturedLocals {
		recordCapturedMut(obj)
	}
	for obj := range s.mutated {
		if s.rootLocalDefs[obj] {
			recordCapturedMut(obj)
			continue
		}
		if !isFlowTrackedMutObj(obj) {
			continue
		}
		sum.mut.set(s.f.mutVars.internVar(obj))
	}
	for obj := range s.errorsAsWritten {
		if s.rootLocalDefs[obj] {
			recordCapturedMut(obj)
			continue
		}
		if s.mutated[obj] || !isPointerType(obj.Type()) {
			continue
		}
		sum.errorsAsWrites.set(s.f.mutVars.internVar(obj))
	}
	for obj := range s.nonNilWritten {
		if s.rootLocalDefs[obj] {
			recordCapturedMut(obj)
			continue
		}
		if s.mutated[obj] || s.errorsAsWritten[obj] || !isPointerType(obj.Type()) {
			continue
		}
		sum.nonNilWrites.set(s.f.mutVars.internVar(obj))
	}
	for _, fw := range s.localFieldWrites {
		if !s.subLocalDefs[fw.root] {
			sum.capturedLocalFieldWrites = append(sum.capturedLocalFieldWrites, fw)
			continue
		}
		if fw.directRoot && !s.nonFreshLocals[fw.root] {
			continue
		}
		s.addIndirectFieldMut(fw.field, fw.guaranteedNonNil)
	}
	for _, ew := range s.localElemWrites {
		if !s.subLocalDefs[ew.root] {
			sum.capturedLocalElemWrites = append(sum.capturedLocalElemWrites, ew)
			continue
		}
		if ew.directRoot && !s.nonFreshLocals[ew.root] {
			continue
		}
		s.addIndirectElemMut(ew.contType, ew.isMap, ew.delOnly, ew.guaranteedNonNil)
	}
	for _, ls := range s.localIndirectStars {
		if !s.subLocalDefs[ls.root] {
			sum.capturedLocalIndirectStars = append(sum.capturedLocalIndirectStars, ls)
			continue
		}
		if !s.nonFreshLocals[ls.root] {
			continue
		}
		s.addIndirectStarMut(ls.elemType, ls.guaranteedNonNil)
	}
	sum.mut.union(s.compoundMut)
	sum.errorsAsWrites.union(s.compoundErrorsAs)
	sum.nonNilWrites.union(s.compoundNonNilWrite)
}

func (s *litSummarizer) expandWriteEdges() {
	if len(s.litAliases) == 0 {
		return
	}
	origEdges := s.edges
	for _, e := range origEdges {
		for _, expanded := range expandLitWriteTargets(e.target, s.litAliases) {
			if expanded == e.target {
				continue
			}
			s.edges = append(s.edges, litWriteEdge{
				target:     expanded,
				isLocal:    s.rootLocalDefs[expanded.root],
				canClosure: e.canClosure,
				canAddr:    e.canAddr,
				exprs:      e.exprs,
			})
		}
	}
}

func (s *litSummarizer) resolveIndirectStarWrites(sum *litSummary) []localStarWrite {
	f := s.f
	var outLocalStarWrites []localStarWrite
	for _, is := range s.indirectStars {
		if len(f.addrTakenObjs) == 0 {
			continue
		}
		elemType := f.info.TypeOf(is.star)
		if elemType == nil {
			continue
		}
		guaranteedNonNil := is.rhs != nil && f.isGuaranteedNonNilExpr(is.rhs)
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
			continue
		}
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
				outLocalStarWrites = appendUniqueLocalStarWrite(outLocalStarWrites, localStarWrite{
					obj:              lv,
					elemType:         elemType,
					guaranteedNonNil: guaranteedNonNil,
				})
			}
		}
	}
	return outLocalStarWrites
}

func (s *litSummarizer) resolveCallAddrArgs(sum *litSummary) {
	f := s.f
	for _, arg := range s.callAddrArgs {
		var argWT writeTaint
		s.walkExpr(arg, &argWT, nil, nil, nil)
		sum.mut.union(f.withoutUnknownAddr(argWT.addrs))
		argType := f.info.TypeOf(arg)
		if f.hasUnknownAddr(argWT.addrs) || !argWT.addrRefs.isEmpty() || isDirectUnsafePointer(argType) {
			s.killMatchingOuterAddrTaken(argType, &sum.mut)
		}
	}
}

func (s *litSummarizer) collectInvokedTaint(sum *litSummary, outLocalStarWrites []localStarWrite) writeTaint {
	f := s.f
	appendLocalStarWrite := func(lsw localStarWrite) {
		outLocalStarWrites = appendUniqueLocalStarWrite(outLocalStarWrites, lsw)
	}
	var invokedTaint writeTaint
	outLocalRefs := make(map[types.Object]bool)
	outLocalRetRefs := make(map[types.Object]bool)
	for _, expr := range s.callFunExprs {
		s.walkExpr(expr, &invokedTaint, outLocalRefs, outLocalRetRefs, appendLocalStarWrite)
	}
	for _, expr := range s.callArgExprs {
		var argWT writeTaint
		argLocalRefs := make(map[types.Object]bool)
		s.walkExpr(expr, &argWT, argLocalRefs, outLocalRetRefs, appendLocalStarWrite)
		invokedTaint.mut.union(argWT.mut)
		invokedTaint.mut.union(f.withoutUnknownAddr(argWT.addrs))
		invokedTaint.errorsAsWrites.union(argWT.errorsAsWrites)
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
			invokedTaint.errorsAsWrites.union(flat.errorsAsWrites)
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
	sum.errorsAsWrites.union(invokedTaint.errorsAsWrites)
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
	return invokedTaint
}

func (s *litSummarizer) collectReturnTaint(sum *litSummary) {
	var retTaint writeTaint
	outLocalReturnRefs := make(map[types.Object]bool)
	for _, expr := range s.returnExprs {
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
}

func (s *litSummarizer) collectWrites(sum *litSummary) {
	f := s.f
	addLocalWrite := func(k holderKey, wt writeTaint) {
		if sum.localWrites == nil {
			sum.localWrites = make(map[holderKey]writeTaint)
		}
		cur := sum.localWrites[k]
		cur.union(wt)
		sum.localWrites[k] = cur
	}
	for lv := range s.widenedLocalAddrs {
		if !s.subLocalDefs[lv] {
			var unkWT writeTaint
			unkWT.addrs.set(f.unknownAddrID())
			addLocalWrite(holderKey{root: lv}, unkWT)
		}
	}
	for _, cw := range s.childLocalWrites {
		for target, wt := range cw {
			if !s.subLocalDefs[target.root] && !wt.isEmpty() {
				addLocalWrite(target, wt)
			}
		}
	}
	for _, e := range s.edges {
		if e.isLocal {
			if !s.subLocalDefs[e.target.root] {
				wt, _ := s.evalWriteEdge(e)
				if !wt.isEmpty() {
					addLocalWrite(capHolderKey(e.target), wt)
				}
			}
			continue
		}
		wt, _ := s.evalWriteEdge(e)
		if !wt.isEmpty() {
			addWriteTaint(&sum.writes, e.target, capWriteTaint(wt, maxReturnTaintDepth, maxWriteTaintDepth-1))
		}
	}
	for _, wk := range s.widenedOuterAddrs {
		var unkWT writeTaint
		unkWT.addrs.set(f.unknownAddrID())
		addWriteTaint(&sum.writes, wk, unkWT)
	}
}

func (s *litSummarizer) resolveSelfWrites(sum *litSummary, invokedAddrRefs bitSet) {
	if len(sum.writes) == 0 {
		return
	}
	f := s.f
	// If this closure both writes and invokes (or returns) the same outer
	// holder key, propagate the written taint into its direct/return summary.
	resolved := f.resolveSelfWrittenTaint(holderTaint{
		mut:            sum.mut,
		errorsAsWrites: sum.errorsAsWrites,
		nonNilWrites:   sum.nonNilWrites,
		refs:           sum.refs,
		retRefs:        sum.retRefs,
		starWrites:     sum.starWrites,
		writes:         sum.writes,
	}, nil, true)
	sum.mut = resolved.mut
	sum.errorsAsWrites = resolved.errorsAsWrites
	sum.nonNilWrites = resolved.nonNilWrites
	sum.refs = resolved.refs
	sum.retRefs = resolved.retRefs
	sum.starWrites = resolved.starWrites
	sum.writes = resolved.writes

	collectWrittenAddrs := func(addrRefs bitSet, dst *bitSet) {
		addrRefs.forEach(func(id pathID) {
			if key, ok := f.refKeys.keyOf(id); ok {
				for target, wt := range sum.writes {
					if key.overlaps(target) {
						dst.union(wt.addrs)
					}
				}
			}
		})
	}
	collectWrittenAddrs(invokedAddrRefs, &sum.mut)
	collectWrittenAddrs(sum.returnAddrRefs, &sum.returnAddrs)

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
		litType = types.Unalias(litType)
		if _, isTP := litType.(*types.TypeParam); isTP {
			return
		}
		switch u := litType.Underlying().(type) {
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
		wt.errorsAsWrites = bitSet{}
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
func (s *litSummarizer) resolveLocalTaint() {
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
	for _, cw := range s.childLocalWrites {
		for target, wt := range cw {
			if s.subLocalDefs[target.root] {
				mergeLocal(target.root, wt)
			}
		}
	}
	if len(s.widenedLocalAddrs) > 0 {
		var unkWT writeTaint
		unkWT.addrs.set(s.f.unknownAddrID())
		for target := range s.widenedLocalAddrs {
			if s.subLocalDefs[target] {
				mergeLocal(target, unkWT)
			}
		}
	}
	for {
		changed := false
		for _, e := range s.edges {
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
		dst.errorsAsWrites.union(funWT.returns.errorsAsWrites)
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

func (s *litSummarizer) walkFuncLit(
	x *ast.FuncLit,
	out *writeTaint,
	outLocalRefs map[types.Object]bool,
	outLocalRetRefs map[types.Object]bool,
	outLocalStarWrites func(localStarWrite),
) {
	cs := s.summaries[x]
	if cs == nil {
		return
	}
	f := s.f
	out.mut.union(cs.mut)
	out.errorsAsWrites.union(cs.errorsAsWrites)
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
	for _, fw := range cs.capturedLocalFieldWrites {
		if s.subLocalDefs[fw.root] {
			if !fw.directRoot || s.nonFreshLocals[fw.root] {
				s.addIndirectFieldMutTo(fw.field, fw.guaranteedNonNil, &out.mut, &out.nonNilWrites)
			}
		} else if s.rootLocalDefs[fw.root] {
			s.forwardedCapturedFieldWrites = append(s.forwardedCapturedFieldWrites, fw)
		}
	}
	for _, ew := range cs.capturedLocalElemWrites {
		if s.subLocalDefs[ew.root] {
			if !ew.directRoot || s.nonFreshLocals[ew.root] {
				s.addIndirectElemMutTo(ew.contType, ew.isMap, ew.delOnly, ew.guaranteedNonNil, &out.mut, &out.nonNilWrites)
			}
		} else if s.rootLocalDefs[ew.root] {
			s.forwardedCapturedElemWrites = append(s.forwardedCapturedElemWrites, ew)
		}
	}
	for _, ls := range cs.capturedLocalIndirectStars {
		if s.subLocalDefs[ls.root] {
			if s.nonFreshLocals[ls.root] {
				s.addIndirectStarMutTo(ls.elemType, ls.guaranteedNonNil, &out.mut, &out.nonNilWrites)
			}
		} else if s.rootLocalDefs[ls.root] {
			s.forwardedCapturedIndirectStar = append(s.forwardedCapturedIndirectStar, ls)
		}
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
			rt := lt.holderTaint
			unionHolderTaintPtr(&out.returns, &rt)
		}
		if outLocalRetRefs != nil && !s.subLocalDefs[lv] {
			outLocalRetRefs[lv] = true
		}
	}
}

func (s *litSummarizer) walkCallExpr(
	x *ast.CallExpr,
	out *writeTaint,
	outLocalRefs map[types.Object]bool,
	outLocalRetRefs map[types.Object]bool,
	outLocalStarWrites func(localStarWrite),
) {
	f := s.f
	if isUnsafeNoEvalCall(f.info, x) {
		return
	}
	if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
		if f.isOpaqueUnsafePtrConv(tv.Type, x.Args) {
			out.addrs.set(f.unknownAddrID())
		}
		for _, arg := range x.Args {
			s.walkExpr(arg, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
		}
		return
	}
	if isRealCall(f.info, x) {
		if _, isLit := unwrapParen(x.Fun).(*ast.FuncLit); !isLit && len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
			out.addrs.set(f.unknownAddrID())
		}
	} else if f.isUnknownAddrBuiltin(x) {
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
			if outLocalRetRefs != nil {
				for lv := range funLocalRefs {
					outLocalRetRefs[lv] = true
				}
			}
		},
		func(valExpr ast.Expr) {
			s.walkExpr(valExpr, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
		},
	)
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
			s.walkFuncLit(x, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
			return false
		case *ast.CallExpr:
			s.walkCallExpr(x, out, outLocalRefs, outLocalRetRefs, outLocalStarWrites)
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
				if v := f.directAddrTrackedVar(x); v != nil && !s.rootLocalDefs[v] {
					out.addrs.set(f.mutVars.internVar(v))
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
