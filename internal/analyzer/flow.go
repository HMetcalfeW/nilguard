package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/cfg"
)

// funcFlow holds per-function analysis context and pre-indexed AST metadata
// needed to interpret go/cfg blocks accurately.
type funcFlow struct {
	// Pass context, configuration, and per-function interning tables.
	pass      *analysis.Pass
	info      *types.Info
	cfg       Config
	noLint    *noLintIndex
	fileIndex map[string]bool
	inCgoFile bool
	paths     *pathTable
	mutVars   *pathTable
	refKeys   *holderKeyTable
	starKeys  *starWriteTable

	// Prescan AST indexes and control-flow parent metadata.
	hasTrackedUse                  bool
	isFuncLit                      bool
	funcSigDefs                    map[types.Object]bool
	hasNilCheck                    map[types.Object]bool
	errorsAsAddrExprs              map[*ast.UnaryExpr]bool
	addrTakenObjs                  []types.Object
	addrTakenSet                   map[types.Object]bool
	syncIIFELits                   map[*ast.FuncLit]bool
	closureWrittenSet              map[types.Object]bool
	enclosingMutatedObjs           map[types.Object]bool
	mutatedOrAddrTakenObjs         map[types.Object]bool
	pkgAndAddrTakenKnownNilTargets bitSet
	escapedBoolObjs                map[types.Object]bool
	caseToSwitch                   map[*ast.CaseClause]*ast.SwitchStmt
	caseToTypeSwitch               map[*ast.CaseClause]*ast.TypeSwitchStmt
	assignToTypeSwitch             map[ast.Stmt]*ast.TypeSwitchStmt
	taggedSwitches                 []*ast.SwitchStmt
	switchTagMutatedExpr           map[ast.Expr]bool
	switchTagEscapedTargets        map[ast.Expr]bitSet
	selectComms                    map[ast.Stmt]bool
	rangeKeyVal                    map[ast.Expr]bool
	guaranteedForStmts             map[*ast.ForStmt]bool
	guaranteedRangeStmts           map[*ast.RangeStmt]bool
	directFuncLits                 []*ast.FuncLit
	localDefs                      map[types.Object]bool
	usedVars                       map[types.Object]bool

	// Closure taint summaries, type caches, and flow-insensitive holder state.
	closureMutates        map[*ast.FuncLit]bitSet
	closureNonNilWrites   map[*ast.FuncLit]bitSet
	closureRefs           map[*ast.FuncLit]bitSet
	closureRetRefs        map[*ast.FuncLit]bitSet
	closureStarWrites     map[*ast.FuncLit]bitSet
	closureWrites         map[*ast.FuncLit]closureWriteMap
	closureReturns        map[*ast.FuncLit]holderTaint
	closureReturnAddrs    map[*ast.FuncLit]bitSet
	closureReturnAddrRefs map[*ast.FuncLit]bitSet
	closureTypeCache      map[types.Type]bool
	addrTypeCache         map[types.Type]bool
	mutableAddrTypeCache  map[types.Type]bool
	typeCaches            *flowTypeCaches
	recoverVars           map[types.Object]bool
	nonRecoverVars        map[types.Object]bool
	unsafeFuncVars        map[types.Object]bool
	hasHolderAddr         bool
	mayFlowTaint          flowState

	// Direct-IIFE cache, recursion depth, and panic/mutation scratch state.
	iifeDepth              int
	iifeCache              map[*ast.FuncLit]*iifeCacheEntry
	trackPanicDerefs       bool
	sawUnguardedDeref      bool
	recordedMut            map[types.Object]bool
	onIIFEUnrecoveredPanic func(flowState)

	// CFG fixpoint, phased-eval tracking, and Phase-A/Phase-B emission state.
	preds                 [][]*cfg.Block
	rpoPos                []int
	loopHeaders           []int32
	loopReassigned        []bitSet
	loopBodyBlocks        []bitSet
	suppressPriorNilCheck bool
	phase1Killed          *bitSet
	phase1Derefed         *bitSet
	curBlock              *cfg.Block
	curNodeIdx            int
	recordPhaseADiags     bool
	phaseASeen            map[emittedKey]int
	phaseAUses            []phaseAUse
	emitted               map[emittedKey]bool
	emittedPluginLine     map[emittedLineKey]bool
	diags                 []pendingDiagnostic
}

// enclosingKillSummary carries flow-insensitive kill summaries (address-taken
// variables, address-holder aliases, and closure-holder taints) from an
// enclosing function into nested FuncLits so captured sibling closures and
// address aliases invalidate guards established inside the literal. It never
// carries non-nil facts.
type enclosingKillSummary struct {
	mutVars         *pathTable
	refKeys         *holderKeyTable
	starKeys        *starWriteTable
	addrTakenObjs   []types.Object
	exactAddrLocals map[types.Object]bool
	holderState
	recoverVars            map[types.Object]bool
	nonRecoverVars         map[types.Object]bool
	unsafeFuncVars         map[types.Object]bool
	mutatedOrAddrTakenObjs map[types.Object]bool
}

func (f *funcFlow) holderTables() holderTables {
	return holderTables{
		mutVars:  f.mutVars,
		refKeys:  f.refKeys,
		starKeys: f.starKeys,
	}
}

func (e *enclosingKillSummary) holderTables() holderTables {
	return holderTables{
		mutVars:  e.mutVars,
		refKeys:  e.refKeys,
		starKeys: e.starKeys,
	}
}

func (e *enclosingKillSummary) hasHolderEffect() bool {
	if e == nil {
		return false
	}
	return len(e.addrTakenObjs) > 0 || !e.isEmpty()
}

func (e *enclosingKillSummary) hasEffect() bool {
	if e == nil {
		return false
	}
	return e.hasHolderEffect() ||
		len(e.recoverVars) > 0 ||
		len(e.nonRecoverVars) > 0 ||
		len(e.unsafeFuncVars) > 0 ||
		len(e.mutatedOrAddrTakenObjs) > 0
}

func cloneObjBoolMap(m map[types.Object]bool) map[types.Object]bool {
	if len(m) == 0 {
		return nil
	}
	out := make(map[types.Object]bool, len(m))
	for obj := range m {
		out[obj] = true
	}
	return out
}

type funcFlowResult struct {
	diags      []pendingDiagnostic
	childLits  []*ast.FuncLit
	childKills *enclosingKillSummary
}

func newFuncFlow(
	pass *analysis.Pass,
	info *types.Info,
	cfgOpts Config,
	noLint *noLintIndex,
	fileIndex map[string]bool,
	inCgoFile bool,
	typeCaches *flowTypeCaches,
) *funcFlow {
	if typeCaches == nil {
		typeCaches = newFlowTypeCaches()
	}
	return &funcFlow{
		pass:                    pass,
		info:                    info,
		cfg:                     cfgOpts,
		noLint:                  noLint,
		fileIndex:               fileIndex,
		inCgoFile:               inCgoFile,
		paths:                   newPathTable(),
		mutVars:                 newPathTable(),
		refKeys:                 newHolderKeyTable(),
		starKeys:                newStarWriteTable(),
		hasNilCheck:             make(map[types.Object]bool),
		errorsAsAddrExprs:       make(map[*ast.UnaryExpr]bool),
		addrTakenSet:            make(map[types.Object]bool),
		caseToSwitch:            make(map[*ast.CaseClause]*ast.SwitchStmt),
		caseToTypeSwitch:        make(map[*ast.CaseClause]*ast.TypeSwitchStmt),
		assignToTypeSwitch:      make(map[ast.Stmt]*ast.TypeSwitchStmt),
		switchTagMutatedExpr:    make(map[ast.Expr]bool),
		switchTagEscapedTargets: make(map[ast.Expr]bitSet),
		selectComms:             make(map[ast.Stmt]bool),
		rangeKeyVal:             make(map[ast.Expr]bool),
		guaranteedForStmts:      make(map[*ast.ForStmt]bool),
		guaranteedRangeStmts:    make(map[*ast.RangeStmt]bool),
		localDefs:               make(map[types.Object]bool),
		usedVars:                make(map[types.Object]bool),
		closureMutates:          make(map[*ast.FuncLit]bitSet),
		closureNonNilWrites:     make(map[*ast.FuncLit]bitSet),
		closureRefs:             make(map[*ast.FuncLit]bitSet),
		closureRetRefs:          make(map[*ast.FuncLit]bitSet),
		closureStarWrites:       make(map[*ast.FuncLit]bitSet),
		closureWrites:           make(map[*ast.FuncLit]closureWriteMap),
		closureReturns:          make(map[*ast.FuncLit]holderTaint),
		closureReturnAddrs:      make(map[*ast.FuncLit]bitSet),
		closureReturnAddrRefs:   make(map[*ast.FuncLit]bitSet),
		closureTypeCache:        typeCaches.closure,
		addrTypeCache:           typeCaches.addr,
		mutableAddrTypeCache:    typeCaches.mutableAddr,
		typeCaches:              typeCaches,
		emitted:                 make(map[emittedKey]bool),
		emittedPluginLine:       make(map[emittedLineKey]bool),
	}
}

func (f *funcFlow) newChildFuncFlow() *funcFlow {
	sub := newFuncFlow(f.pass, f.info, f.cfg, f.noLint, f.fileIndex, f.inCgoFile, f.typeCaches)
	sub.iifeDepth = f.iifeDepth + 1
	return sub
}

// checkFuncWithCache runs the flow-sensitive forward must-non-nil Kildall
// fixpoint analysis on a single function body, propagating enclosing kill
// summaries into nested FuncLits while skipping CFG construction when no
// tracked pointer dereferences exist.
func checkFuncWithCache(
	pass *analysis.Pass,
	body *ast.BlockStmt,
	cfgOpts Config,
	noLint *noLintIndex,
	fileIndex map[string]bool,
	inCgoFile bool,
	typeCaches *flowTypeCaches,
	enclosing *enclosingKillSummary,
	funcLit *ast.FuncLit,
) funcFlowResult {
	if body == nil || pass == nil || pass.TypesInfo == nil {
		return funcFlowResult{}
	}

	f := newFuncFlow(pass, pass.TypesInfo, cfgOpts, noLint, fileIndex, inCgoFile, typeCaches)
	if funcLit != nil {
		f.isFuncLit = true
		f.recordFuncTypeDefs(funcLit.Type)
	}

	if enclosing != nil {
		for _, obj := range enclosing.addrTakenObjs {
			f.recordAddrTakenObj(obj)
		}
		for obj := range enclosing.recoverVars {
			f.markRecoverVar(obj)
		}
		for obj := range enclosing.nonRecoverVars {
			f.markNonRecoverVar(obj)
		}
		for obj := range enclosing.unsafeFuncVars {
			f.markUnsafeFuncVar(obj)
		}
		for obj := range enclosing.mutatedOrAddrTakenObjs {
			f.recordEnclosingMutatedObj(obj)
			f.recordMutatedOrAddrTakenObj(obj)
		}
	}

	f.prescan(body)

	entryState := flowState{reachable: true}
	if enclosing != nil {
		f.seedEnclosingKills(enclosing, &entryState, true)
	}
	f.seedExternalAddrHolders(enclosing, &entryState)

	var childKills *enclosingKillSummary
	needSummary := len(f.directFuncLits) > 0 || (f.hasTrackedUse && (len(f.taggedSwitches) > 0 || len(f.hasNilCheck) > 0))
	if needSummary {
		f.mayFlowTaint, childKills = f.computeFlowInsensitiveHolders(body, enclosing)
		if len(f.directFuncLits) == 0 {
			childKills = nil
		}
	}
	for _, sw := range f.taggedSwitches {
		f.prescanSwitchTagMutations(sw)
	}
	if !f.hasTrackedUse {
		return funcFlowResult{
			childLits:  f.directFuncLits,
			childKills: childKills,
		}
	}

	g := cfg.New(body, func(call *ast.CallExpr) bool {
		return mayReturn(f.info, call)
	})
	if g == nil || len(g.Blocks) == 0 {
		return funcFlowResult{
			childLits:  f.directFuncLits,
			childKills: childKills,
		}
	}

	rpo := f.computeRPO(g)
	if len(f.hasNilCheck) > 0 || len(f.directFuncLits) > 0 {
		f.preds = f.buildPredecessors(g, rpo)
		f.buildLoopReassigned(g, rpo)
	}
	f.recordPhaseADiags = true
	inStates := f.solveFixpoint(g, rpo, entryState)
	f.recordPhaseADiags = false

	// Phase B: emit diagnostics at exact dereference sites on converged states.
	for _, blk := range rpo {
		in := inStates[blk.Index]
		if !in.reachable {
			continue
		}
		_ = f.transferBlock(blk, in, true)
	}
	if len(f.phaseAUses) > 0 {
		f.emitPhaseAOnlyUses(inStates)
	}
	return funcFlowResult{
		diags:      f.diags,
		childLits:  f.directFuncLits,
		childKills: childKills,
	}
}

// computeRPO computes the reverse post-order traversal of blocks reachable
// from g.Blocks[0] over the effective CFG (routing guaranteed-first-iter loop
// entries via resolveEdgeTarget) using an explicit stack (safe for deeply
// nested CFGs).
func (f *funcFlow) computeRPO(g *cfg.CFG) []*cfg.Block {
	type frame struct {
		blk *cfg.Block
		idx int
	}
	visited := make([]bool, len(g.Blocks))
	post := make([]*cfg.Block, 0, len(g.Blocks))

	entry := g.Blocks[0]
	visited[entry.Index] = true
	stack := []frame{{blk: entry}}

	for len(stack) > 0 {
		top := &stack[len(stack)-1]
		if top.idx < len(top.blk.Succs) {
			succ := top.blk.Succs[top.idx]
			top.idx++
			target := f.resolveEdgeTarget(top.blk, succ)
			if !visited[target.Index] {
				visited[target.Index] = true
				stack = append(stack, frame{blk: target})
			}
			continue
		}
		post = append(post, top.blk)
		stack = stack[:len(stack)-1]
	}

	slices.Reverse(post)
	return post
}

// buildLoopReassigned computes RPO positions and, for every loop header (target
// of a CFG back-edge where rpoPos[target] <= rpoPos[blk]), the set of natural
// loop body blocks and tracked pointer variables written inside that loop.
func (f *funcFlow) buildLoopReassigned(g *cfg.CFG, rpo []*cfg.Block) {
	f.rpoPos = make([]int, len(g.Blocks))
	for i := range f.rpoPos {
		f.rpoPos[i] = -1
	}
	for pos, blk := range rpo {
		f.rpoPos[blk.Index] = pos
	}
	f.loopHeaders = nil
	f.loopReassigned = make([]bitSet, len(g.Blocks))
	f.loopBodyBlocks = make([]bitSet, len(g.Blocks))

	// Group back-edge sources by header so each natural loop is walked once.
	var headers []*cfg.Block
	backSources := make(map[int32][]*cfg.Block)
	for _, blk := range rpo {
		for _, succ := range blk.Succs {
			target := f.resolveEdgeTarget(blk, succ)
			if f.rpoPos[target.Index] < 0 || f.rpoPos[target.Index] > f.rpoPos[blk.Index] {
				continue
			}
			if _, seen := backSources[target.Index]; !seen {
				headers = append(headers, target)
				f.loopHeaders = append(f.loopHeaders, target.Index)
			}
			backSources[target.Index] = append(backSources[target.Index], blk)
		}
	}
	if len(headers) == 0 {
		return
	}

	// Precompute per-block written tracked variables in one linear pass over rpo.
	blockWritten := make([]bitSet, len(g.Blocks))
	for _, blk := range rpo {
		blockWritten[blk.Index] = f.collectBlockWrittenVars(blk)
	}

	inLoop := make([]bool, len(g.Blocks))
	var queue []*cfg.Block
	var loopBlocks []*cfg.Block
	for _, header := range headers {
		hIdx := header.Index
		hRPO := f.rpoPos[hIdx]
		queue = queue[:0]
		loopBlocks = loopBlocks[:0]

		inLoop[hIdx] = true
		loopBlocks = append(loopBlocks, header)
		for _, src := range backSources[hIdx] {
			if !inLoop[src.Index] {
				inLoop[src.Index] = true
				queue = append(queue, src)
				loopBlocks = append(loopBlocks, src)
			}
		}
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			for _, pred := range f.preds[cur.Index] {
				if f.rpoPos[pred.Index] >= hRPO && !inLoop[pred.Index] {
					inLoop[pred.Index] = true
					queue = append(queue, pred)
					loopBlocks = append(loopBlocks, pred)
				}
			}
		}
		for _, b := range loopBlocks {
			inLoop[b.Index] = false
			f.loopBodyBlocks[hIdx].set(pathID(b.Index))
			f.loopReassigned[hIdx].union(blockWritten[b.Index])
		}
	}
}

func (f *funcFlow) collectBlockWrittenVars(blk *cfg.Block) bitSet {
	var out bitSet
	if blk == nil || len(f.paths.objs) == 0 {
		return out
	}
	curPkg := f.curPkg()
	hasClosureTaint := len(f.closureMutates) > 0 || len(f.closureNonNilWrites) > 0 ||
		len(f.closureRefs) > 0 || len(f.closureRetRefs) > 0 || len(f.closureStarWrites) > 0 || len(f.closureReturns) > 0 ||
		f.mayFlowTaint.hasClosureTaint()

	addObj := func(obj types.Object) {
		if obj == nil {
			return
		}
		if pid, ok := f.paths.lookupVar(obj); ok {
			out.set(pid)
		}
	}
	addMutSet := func(bs bitSet) {
		if bs.isEmpty() {
			return
		}
		bs.forEach(func(id pathID) {
			addObj(f.mutVars.objOf(id))
		})
	}
	addExprMutations := func(expr ast.Expr) {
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
				if !isRealCall(f.info, x) {
					return true
				}
				f.visitCallMutationTargets(x, callMutationVisitor{
					state: &f.mayFlowTaint,
					onDirectObj: func(obj types.Object) bool {
						addObj(obj)
						return true
					},
					onHeldSet: func(held bitSet) bool {
						addMutSet(held)
						return true
					},
					onFallbackType: func(t types.Type) bool {
						if t == nil {
							return true
						}
						for _, obj := range f.addrTakenObjs {
							if typeMayContainPtrTo(t, obj.Type(), curPkg) {
								addObj(obj)
							}
						}
						return true
					},
				})
				if hasClosureTaint {
					taint := f.expandInvokedTaint(f.callTaint(x, f.mayFlowTaint), f.mayFlowTaint)
					addMutSet(taint.mut)
					addMutSet(taint.nonNilWrites)
				}
			}
			return true
		})
	}
	addTarget := func(target ast.Expr) {
		if target == nil {
			return
		}
		if id := baseIdentOf(target); id != nil && id.Name != "_" {
			addObj(f.info.ObjectOf(id))
		} else if star, isStar := unwrapParen(target).(*ast.StarExpr); isStar {
			f.forEachStarWriteTarget(star, addObj)
		}
		addExprMutations(target)
	}

	switch blk.Kind {
	case cfg.KindRangeLoop, cfg.KindRangeDone:
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok && f.isRangeOverFunc(rs) && hasClosureTaint {
			taint := f.expandInvokedTaint(f.exprTaint(rs.X, f.mayFlowTaint), f.mayFlowTaint)
			addMutSet(taint.mut)
			addMutSet(taint.nonNilWrites)
		}
	case cfg.KindRangeBody:
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok {
			addTarget(rs.Key)
			addTarget(rs.Value)
		}
	case cfg.KindSelectCaseBody:
		if cc, ok := blk.Stmt.(*ast.CommClause); ok {
			if assign, ok := cc.Comm.(*ast.AssignStmt); ok {
				for _, lhs := range assign.Lhs {
					addTarget(lhs)
				}
			}
		}
	}

	for _, n := range blk.Nodes {
		f.visitNodeEffects(n, nodeEffectsVisitor{
			includeGoCall: true,
			onWriteIdent: func(id *ast.Ident) bool {
				addObj(f.info.ObjectOf(id))
				return true
			},
			onWriteStar: func(star *ast.StarExpr) bool {
				if len(f.addrTakenObjs) > 0 {
					f.forEachStarWriteTarget(star, addObj)
				}
				return true
			},
			onExpr: func(expr ast.Expr) bool {
				addExprMutations(expr)
				return true
			},
		})
	}
	return out
}

// solveFixpoint runs Phase A (no diagnostics emitted) over rpo until every
// reachable block's entry state converges.
func (f *funcFlow) solveFixpoint(g *cfg.CFG, rpo []*cfg.Block, entry flowState) []flowState {
	inStates := make([]flowState, len(g.Blocks))
	inStates[g.Blocks[0].Index] = entry.clone()

	var preHeaderPriorCheck []bitSet
	var headerMaskedPrior []bitSet
	if len(f.loopReassigned) == len(g.Blocks) && len(f.loopHeaders) > 0 {
		preHeaderPriorCheck = make([]bitSet, len(g.Blocks))
		headerMaskedPrior = make([]bitSet, len(g.Blocks))
	}

	dirty := make([]bool, len(g.Blocks))
	dirty[g.Blocks[0].Index] = true

	for {
		changed := false
		for _, blk := range rpo {
			if !dirty[blk.Index] {
				continue
			}
			dirty[blk.Index] = false
			in := inStates[blk.Index]
			if !in.reachable {
				continue
			}

			outEdges := f.transferBlock(blk, in, false)
			for i, succ := range blk.Succs {
				edgeState := outEdges[i]
				if !edgeState.reachable {
					continue
				}
				target := f.resolveEdgeTarget(blk, succ)
				if headerMaskedPrior != nil {
					if !edgeState.maskedPriorCheck.isEmpty() {
						var restored bitSet
						for _, hdr := range f.loopHeaders {
							if headerMaskedPrior[hdr].isEmpty() {
								continue
							}
							if f.loopBodyBlocks[hdr].has(pathID(blk.Index)) && !f.loopBodyBlocks[hdr].has(pathID(target.Index)) {
								r := edgeState.maskedPriorCheck.clone()
								r.intersect(headerMaskedPrior[hdr])
								restored.union(r)
							}
						}
						if !restored.isEmpty() {
							edgeState.priorNilCheck.union(restored)
							edgeState.maskedPriorCheck.andNot(restored)
						}
					}
					isBackEdge := f.rpoPos[target.Index] >= 0 && f.rpoPos[target.Index] <= f.rpoPos[blk.Index]
					if isBackEdge {
						if !f.loopReassigned[target.Index].isEmpty() {
							cleared := f.loopReassigned[target.Index].clone()
							cleared.andNot(preHeaderPriorCheck[target.Index])
							masked := edgeState.priorNilCheck.clone()
							masked.intersect(cleared)
							if !masked.isEmpty() {
								prevMasked := headerMaskedPrior[target.Index].clone()
								headerMaskedPrior[target.Index].union(masked)
								edgeState.priorNilCheck.andNot(masked)
								edgeState.maskedPriorCheck.union(masked)
								if !headerMaskedPrior[target.Index].equal(prevMasked) {
									f.loopBodyBlocks[target.Index].forEach(func(id pathID) {
										if int(id) < len(dirty) && inStates[id].reachable {
											dirty[id] = true
										}
									})
									changed = true
								}
							}
						}
					} else {
						preHeaderPriorCheck[target.Index].union(edgeState.priorNilCheck)
						if target != succ {
							preHeaderPriorCheck[succ.Index].union(edgeState.priorNilCheck)
						}
					}
				}
				merged := meetFlowState(inStates[target.Index], edgeState)
				if !merged.equal(inStates[target.Index]) {
					inStates[target.Index] = merged
					dirty[target.Index] = true
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	return inStates
}

// resolveEdgeTarget routes the initial entry edge of a guaranteed-first-iter
// for-loop or positive constant integer range-loop directly into its body so
// the impossible 0-iteration edge does not pollute the loop-done block;
// back-edges continue to enter the loop header normally.
func (f *funcFlow) resolveEdgeTarget(blk, succ *cfg.Block) *cfg.Block {
	if len(succ.Succs) != 2 || len(blk.Nodes) == 0 {
		return succ
	}
	last := blk.Nodes[len(blk.Nodes)-1]
	switch succ.Kind {
	case cfg.KindForLoop:
		if succ.Succs[0].Kind != cfg.KindForBody {
			return succ
		}
		if fs, ok := succ.Stmt.(*ast.ForStmt); ok && f.guaranteedForStmts[fs] && last == fs.Init {
			return succ.Succs[0]
		}
	case cfg.KindRangeLoop:
		if succ.Succs[0].Kind != cfg.KindRangeBody {
			return succ
		}
		if rs, ok := succ.Stmt.(*ast.RangeStmt); ok && f.guaranteedRangeStmts[rs] && last == rangeInitNode(rs) {
			return succ.Succs[0]
		}
	}
	return succ
}

func rangeInitNode(rs *ast.RangeStmt) ast.Node {
	if rs.Value != nil {
		return rs.Value
	}
	if rs.Key != nil {
		return rs.Key
	}
	return rs.X
}

// transferBlock executes block-entry kills, sequential statements, and
// branch-edge refinements, returning one outgoing flowState per successor.
func (f *funcFlow) transferBlock(blk *cfg.Block, in flowState, emit bool) [2]flowState {
	f.curBlock = blk
	f.curNodeIdx = -1
	state := in.clone()
	startIdx := f.applyBlockEntry(blk, &state, emit)

	endIdx := len(blk.Nodes)
	branchKind := f.classifyBranch(blk)
	if branchKind == branchCond || branchKind == branchSwitch {
		endIdx--
	}

	for i := startIdx; i < endIdx; i++ {
		f.curNodeIdx = i
		state = f.transferNode(blk.Nodes[i], state, emit)
	}

	if branchKind == branchCond || branchKind == branchSwitch {
		f.curNodeIdx = len(blk.Nodes) - 1
	} else {
		f.curNodeIdx = len(blk.Nodes)
	}
	return f.dispatchEdges(blk, branchKind, state, emit)
}

// transferBlockEnd executes block-entry semantics and every node in a normal
// exit block (len(blk.Succs) == 0), returning the resulting exit flowState.
func (f *funcFlow) transferBlockEnd(blk *cfg.Block, in flowState) flowState {
	return f.transferBlockPrefix(blk, in, len(blk.Nodes))
}

func (f *funcFlow) transferBlockPrefix(blk *cfg.Block, in flowState, limit int) flowState {
	f.curBlock = blk
	f.curNodeIdx = -1
	state := in.clone()
	startIdx := f.applyBlockEntry(blk, &state, false)
	if limit > len(blk.Nodes) {
		limit = len(blk.Nodes)
	}
	for i := startIdx; i < limit; i++ {
		if !state.reachable {
			break
		}
		f.curNodeIdx = i
		state = f.transferNode(blk.Nodes[i], state, false)
	}
	return state
}

func (f *funcFlow) buildPredecessors(g *cfg.CFG, rpo []*cfg.Block) [][]*cfg.Block {
	preds := make([][]*cfg.Block, len(g.Blocks))
	for _, blk := range rpo {
		for _, succ := range blk.Succs {
			target := f.resolveEdgeTarget(blk, succ)
			preds[target.Index] = append(preds[target.Index], blk)
		}
	}
	return preds
}

type blockBranchKind uint8

const (
	branchNone blockBranchKind = iota
	branchCond
	branchSwitch
	branchTypeSwitch
)

func (f *funcFlow) classifyBranch(blk *cfg.Block) blockBranchKind {
	if len(blk.Succs) != 2 {
		return branchNone
	}
	succ0 := blk.Succs[0]
	switch succ0.Kind {
	case cfg.KindIfThen, cfg.KindForBody:
		if len(blk.Nodes) > 0 {
			if _, ok := blk.Nodes[len(blk.Nodes)-1].(ast.Expr); ok {
				return branchCond
			}
		}
	case cfg.KindSwitchCaseBody:
		cc, ok := succ0.Stmt.(*ast.CaseClause)
		if !ok {
			return branchNone
		}
		if _, isSwitch := f.caseToSwitch[cc]; isSwitch && len(blk.Nodes) > 0 {
			if _, ok := blk.Nodes[len(blk.Nodes)-1].(ast.Expr); ok {
				return branchSwitch
			}
		}
		if _, isTypeSwitch := f.caseToTypeSwitch[cc]; isTypeSwitch {
			return branchTypeSwitch
		}
	}
	return branchNone
}

// applyBlockEntry handles CFG entry semantics that go/cfg does not represent
// as normal statements: killing range loop variables on KindRangeBody entry
// (preventing back-edge leakage) and binding select receive LHS on
// KindSelectCaseBody entry.
func (f *funcFlow) applyBlockEntry(blk *cfg.Block, state *flowState, emit bool) int {
	switch blk.Kind {
	case cfg.KindRangeLoop, cfg.KindRangeDone:
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok {
			if f.isRangeOverFunc(rs) {
				f.applyInvokedTaint(f.exprTaint(rs.X, *state), state, nil)
				f.clearEscapedKnownNil(state)
			} else if f.isRangeOverChan(rs) {
				f.clearEscapedKnownNil(state)
			}
		}
		return 0

	case cfg.KindRangeBody:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		if !ok {
			return 0
		}
		srcTaint := f.exprTaint(rs.X, *state)
		var srcAddrs bitSet
		if f.isRangeOverFunc(rs) {
			if len(f.addrTakenObjs) > 0 {
				srcAddrs.set(f.unknownAddrID())
			}
		} else {
			srcAddrs = f.exprAddrHolders(rs.X, *state)
		}
		f.evalAndKillTarget(rs.Key, state, emit)
		f.evalAndKillTarget(rs.Value, state, emit)
		if !srcTaint.isEmpty() {
			f.propagateHolderTaint(rs.Key, srcTaint, state)
			f.propagateHolderTaint(rs.Value, srcTaint, state)
		}
		if !srcAddrs.isEmpty() {
			f.propagateAddrHolders(rs.Key, srcAddrs, state)
			f.propagateAddrHolders(rs.Value, srcAddrs, state)
		}
		return 0

	case cfg.KindSelectCaseBody:
		cc, ok := blk.Stmt.(*ast.CommClause)
		if !ok {
			return 0
		}
		switch comm := cc.Comm.(type) {
		case *ast.SendStmt:
			f.propagateSendTaint(comm, state)
			f.clearEscapedKnownNil(state)
		case *ast.AssignStmt:
			var rhsTaint holderTaint
			var rhsAddrs bitSet
			for _, rhs := range comm.Rhs {
				rhsTaint.union(f.exprTaint(rhs, *state))
				rhsAddrs.union(f.exprAddrHolders(rhs, *state))
			}
			for _, lhs := range comm.Lhs {
				f.evalAndKillTarget(lhs, state, emit)
			}
			if len(comm.Lhs) > 0 {
				if !rhsTaint.isEmpty() {
					f.propagateHolderTaint(comm.Lhs[0], rhsTaint, state)
				}
				if !rhsAddrs.isEmpty() {
					f.propagateAddrHolders(comm.Lhs[0], rhsAddrs, state)
				}
			}
			f.clearEscapedKnownNil(state)
			// go/cfg emits comm.Lhs[0] as Nodes[0] inside KindSelectCaseBody;
			// skip it because we already evaluated and killed all LHS targets.
			if len(blk.Nodes) > 0 && len(comm.Lhs) > 0 && blk.Nodes[0] == comm.Lhs[0] {
				return 1
			}
		case *ast.ExprStmt:
			f.clearEscapedKnownNil(state)
		}
	}
	return 0
}

func (f *funcFlow) evalAndKillTarget(target ast.Expr, state *flowState, emit bool) {
	if target == nil {
		return
	}
	f.evalExpr(target, state, emit, nil)
	if !state.reachable {
		return
	}
	if id := baseIdentOf(target); id != nil && id.Name != "_" {
		if obj := f.info.ObjectOf(id); obj != nil {
			f.killVar(state, obj)
			f.clearHolderSubtree(state, holderKey{root: obj})
		}
		return
	}
	if key, exact, _, ok := f.holderPathOf(target); ok && exact {
		f.clearHolderSubtree(state, key)
	}
	if _, isStar := unwrapParen(target).(*ast.StarExpr); isStar {
		f.killIndirectWrite(target, nil, state, nil)
	}
}

func (f *funcFlow) dispatchEdges(blk *cfg.Block, kind blockBranchKind, state flowState, emit bool) [2]flowState {
	var out [2]flowState
	if !state.reachable {
		return out
	}
	switch kind {
	case branchCond:
		condExpr := blk.Nodes[len(blk.Nodes)-1].(ast.Expr)
		out[0], out[1] = f.cond(condExpr, state, emit, nil)

	case branchSwitch:
		caseExpr := blk.Nodes[len(blk.Nodes)-1].(ast.Expr)
		cc := blk.Succs[0].Stmt.(*ast.CaseClause)
		sw := f.caseToSwitch[cc]
		if sw.Tag == nil {
			out[0], out[1] = f.cond(caseExpr, state, emit, nil)
		} else if tagBool, isBool := boolConstVal(f.info, sw.Tag); isBool {
			out[0], out[1] = f.condBoolConst(caseExpr, token.EQL, tagBool, state, emit, nil)
		} else {
			base := state.clone()
			f.evalExpr(caseExpr, &base, emit, nil)
			if !base.reachable {
				return out
			}
			f.recordPriorNilCompare(sw.Tag, caseExpr, &base)
			if f.switchTagMutatedExpr[caseExpr] {
				out[0], out[1] = base, base.clone()
			} else {
				out[0], out[1] = f.condEq(sw.Tag, caseExpr, token.EQL, base)
				if targets := f.switchTagEscapedTargets[caseExpr]; !targets.isEmpty() {
					out[0].demoteEscapedProven(targets)
					out[0].knownNil.andNot(targets)
					out[1].demoteEscapedProven(targets)
					out[1].knownNil.andNot(targets)
				}
			}
		}

	case branchTypeSwitch:
		out[0] = state.clone()
		out[1] = state.clone()
		cc := blk.Succs[0].Stmt.(*ast.CaseClause)
		sw := f.caseToTypeSwitch[cc]
		// In default mode, single-type pointer cases (case *T:) mark the
		// implicit case variable non-nil; -strict requires an explicit check
		// for typed-nil interface safety.
		if !f.cfg.Strict && len(cc.List) == 1 {
			if implObj := f.info.Implicits[cc]; implObj != nil {
				if pid, ok := f.paths.lookupVar(implObj); ok {
					out[0].setPolicyTrustedNonNil(pid)
				}
			}
		}
		// Single `case nil:` on a type switch over a tracked error variable
		// proves err == nil and unlocks companion error-linked pointers.
		if len(cc.List) == 1 && isNil(f.info, cc.List[0]) {
			if swExpr := typeSwitchExpr(sw); swExpr != nil {
				if id := baseIdentOf(swExpr); id != nil {
					if obj := f.info.ObjectOf(id); obj != nil {
						out[0].promoteErrLink(obj)
					}
				}
			}
		}

	default:
		for i := range blk.Succs {
			out[i] = state.clone()
		}
	}
	return out
}

func (f *funcFlow) transferNode(n ast.Node, in flowState, emit bool) flowState {
	if n == nil || !in.reachable {
		return in
	}
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		// RangeStmt Key/Value targets emitted before KindRangeLoop are applied
		// on entry to KindRangeBody instead.
		return in
	}
	if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
		return f.transferPreSelectComm(stmt, in, emit)
	}

	switch s := n.(type) {
	case *ast.AssignStmt:
		out := f.transferAssign(s, in, emit)
		if sw := f.assignToTypeSwitch[s]; sw != nil && out.reachable {
			f.seedTypeSwitchBindings(sw, &out)
		}
		return out
	case *ast.ValueSpec:
		return f.transferValueSpec(s, in, emit)
	case *ast.ExprStmt:
		return f.transferExprStmt(s, in, emit)
	case *ast.ReturnStmt:
		out := in.clone()
		f.evalUnsequencedExprs(s.Results, &out, emit, nil)
		return out
	case *ast.SendStmt:
		out := in.clone()
		f.evalUnsequencedExprs([]ast.Expr{s.Chan, s.Value}, &out, emit, nil)
		if out.reachable {
			f.propagateSendTaint(s, &out)
			f.clearEscapedKnownNil(&out)
		}
		return out
	case *ast.IncDecStmt:
		out := in.clone()
		f.evalExpr(s.X, &out, emit, nil)
		return out
	case *ast.GoStmt:
		out := in.clone()
		// Evaluate callee and argument subexpressions synchronously once, then
		// apply conservative concurrent kills for the launched goroutine call
		// without adopting IIFE exit state.
		f.evalCallExpr(s.Call, &out, emit, nil, false)
		if out.reachable {
			if isRealCall(f.info, s.Call) {
				f.applyCallEffects(s.Call, &out, nil)
			} else {
				f.propagateCopyTaint(s.Call, &out)
			}
		}
		return out
	case *ast.DeferStmt:
		out := in.clone()
		// Deferred calls execute at function return, not here; evaluate callee
		// and argument subexpressions synchronously once without running the
		// deferred call itself.
		f.evalCallExpr(s.Call, &out, emit, nil, false)
		return out
	case ast.Expr:
		out := in.clone()
		f.evalExpr(s, &out, emit, nil)
		return out
	default:
		return in
	}
}

// transferPreSelectComm evaluates channel and send-value expressions before a
// select statement blocks, without prematurely killing receive LHS variables
// whose case may not be chosen.
func (f *funcFlow) transferPreSelectComm(stmt ast.Stmt, in flowState, emit bool) flowState {
	out := in.clone()
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		f.evalUnsequencedExprs(s.Rhs, &out, emit, nil)
	case *ast.SendStmt:
		f.evalUnsequencedExprs([]ast.Expr{s.Chan, s.Value}, &out, emit, nil)
	case *ast.ExprStmt:
		f.evalExpr(s.X, &out, emit, nil)
	}
	return out
}

func (f *funcFlow) transferExprStmt(s *ast.ExprStmt, in flowState, emit bool) flowState {
	if bareTestifyAssertCall(f.info, s) != nil {
		out := in.clone()
		prevSuppress := f.suppressPriorNilCheck
		f.suppressPriorNilCheck = true
		f.evalExpr(s.X, &out, emit, nil)
		f.suppressPriorNilCheck = prevSuppress
		return out
	}
	call, ok := unwrapParen(s.X).(*ast.CallExpr)
	if !ok {
		out := in.clone()
		f.evalExpr(s.X, &out, emit, nil)
		return out
	}
	kind, targetArg := classifyTestifyCall(f.info, call)
	switch kind {
	case testifyRequireTrue:
		whenTrue, _ := f.evalTestifyBoolCall(call, targetArg, in, emit, nil)
		return whenTrue
	case testifyRequireFalse:
		_, whenFalse := f.evalTestifyBoolCall(call, targetArg, in, emit, nil)
		return whenFalse
	case testifyRequireNotNil, testifyRequireNil, testifyRequireNoError:
		whenTrue, _ := f.evalTestifyValueCall(call, kind, targetArg, in, emit, nil)
		return whenTrue
	}

	out := in.clone()
	f.evalExpr(s.X, &out, emit, nil)
	return out
}

func (f *funcFlow) seedTypeSwitchBindings(sw *ast.TypeSwitchStmt, state *flowState) {
	if sw == nil || sw.Body == nil || !state.reachable {
		return
	}
	swExpr := typeSwitchExpr(sw)
	if swExpr == nil {
		return
	}
	srcTaint := f.exprTaint(swExpr, *state)
	srcAddrs := f.exprAddrHolders(swExpr, *state)
	srcAliases := f.exprHolderAliases(swExpr, *state)
	swSrc := f.peelRefAliasExpr(swExpr)
	if f.hasHolderAddr || len(f.addrTakenObjs) > 0 || len(f.closureMutates) > 0 || len(f.closureRefs) > 0 || len(f.closureStarWrites) > 0 || len(f.closureWrites) > 0 {
		if srcKey, srcExact, idxExprs, ok := f.holderPathOf(swSrc); ok && srcExact && len(idxExprs) == 0 {
			srcType := f.info.TypeOf(swSrc)
			if isRefHolderType(srcType) && (f.canHoldClosure(srcType) || f.canHoldAddr(srcType)) {
				srcAliases.set(f.refKeys.internKey(capHolderKey(srcKey)))
			}
		}
	}
	for _, stmt := range sw.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		implObj := f.info.Implicits[cc]
		if implObj == nil {
			continue
		}
		f.killVar(state, implObj)
		f.clearHolderSubtree(state, holderKey{root: implObj})
		if !srcTaint.isEmpty() && f.canHoldClosure(implObj.Type()) {
			state.addHolderTaint(holderKey{root: implObj}, srcTaint)
		}
		if !srcAddrs.isEmpty() && f.canHoldAddr(implObj.Type()) {
			state.addAddrHolders(holderKey{root: implObj}, srcAddrs)
		}
		if !srcAliases.isEmpty() && (f.canHoldClosure(implObj.Type()) || f.canHoldAddr(implObj.Type())) {
			state.addHolderAliases(holderKey{root: implObj}, srcAliases)
		}
	}
}

func (f *funcFlow) transferAssign(s *ast.AssignStmt, in flowState, emit bool) flowState {
	out := in.clone()
	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		exprs := make([]ast.Expr, 0, len(s.Lhs)+len(s.Rhs))
		exprs = append(exprs, s.Lhs...)
		exprs = append(exprs, s.Rhs...)
		f.evalUnsequencedExprs(exprs, &out, emit, nil)
		return out
	}

	f.transferAssignValues(s.Lhs, s.Rhs, &out, emit)
	return out
}

func (f *funcFlow) transferValueSpec(spec *ast.ValueSpec, in flowState, emit bool) flowState {
	out := in.clone()
	lhs := make([]ast.Expr, len(spec.Names))
	for i, name := range spec.Names {
		lhs[i] = name
	}
	f.transferAssignValues(lhs, spec.Values, &out, emit)
	return out
}

func (f *funcFlow) isRefinableBoolAssignSlot(lhs, rhs ast.Expr) bool {
	if !canRefineBoolExpr(rhs) {
		return false
	}
	id := baseIdentOf(lhs)
	if id == nil || id.Name == "_" {
		return false
	}
	lhsObj := f.info.ObjectOf(id)
	if lhsObj == nil {
		return false
	}
	return isBoolType(lhsObj.Type())
}

func (f *funcFlow) transferAssignValues(lhs, rhs []ast.Expr, out *flowState, emit bool) {
	lhsEffects := make(map[types.Object]bool)
	rhsEffects := make([]map[types.Object]bool, len(rhs))

	var boolOutcomes []boolOutcomeFacts
	var boolPreSlots []flowState
	var hasBoolOutcome []bool
	if len(lhs) == len(rhs) {
		boolOutcomes = make([]boolOutcomeFacts, len(rhs))
		boolPreSlots = make([]flowState, len(rhs))
		hasBoolOutcome = make([]bool, len(rhs))
	}

	evalLHS := func() {
		for _, l := range lhs {
			if !out.reachable {
				return
			}
			f.evalExpr(l, out, emit, lhsEffects)
		}
	}
	evalRHS := func() {
		for i, r := range rhs {
			if !out.reachable {
				return
			}
			slot := make(map[types.Object]bool)
			rhsEffects[i] = slot
			if len(lhs) == len(rhs) && f.isRefinableBoolAssignSlot(lhs[i], r) {
				preSlot := out.clone()
				tState, fState := f.cond(r, *out, emit, slot)
				boolOutcomes[i] = diffBoolOutcomeFacts(preSlot, tState, fState)
				boolPreSlots[i] = preSlot
				hasBoolOutcome[i] = true
				*out = meetFlowState(tState, fState)
				f.restoreUnmutatedPolicyTrusted(preSlot, out, slot)
			} else {
				f.evalExpr(r, out, emit, slot)
			}
		}
	}

	lhsHasCallOrRecv := f.anyExprHasCallOrRecv(lhs)
	rhsCallCount := 0
	firstRHSCall := -1
	for i, r := range rhs {
		if f.exprHasCallOrRecv(r) {
			if firstRHSCall < 0 {
				firstRHSCall = i
			}
			rhsCallCount++
		}
	}
	if !lhsHasCallOrRecv && rhsCallCount == 0 {
		evalRHS()
		evalLHS()
	} else {
		f.evalAssignOperandsPhased(lhs, rhs, out, emit, lhsEffects, rhsEffects, boolOutcomes, boolPreSlots, hasBoolOutcome)
	}
	if !out.reachable {
		return
	}

	allEffects := make(map[types.Object]bool, len(lhsEffects))
	for obj := range lhsEffects {
		allEffects[obj] = true
	}
	for _, slot := range rhsEffects {
		for obj := range slot {
			allEffects[obj] = true
		}
	}

	// Collect strongly overwritten holder prefixes and materialize/detach any
	// incoming alias edges before snapshotting RHS holders so snapshots do not
	// carry stale edges into rebound keys.
	var clearedPrefixes []holderKey
	for _, l := range lhs {
		if id := baseIdentOf(l); id != nil && id.Name != "_" {
			if obj := f.info.ObjectOf(id); obj != nil {
				clearedPrefixes = append(clearedPrefixes, holderKey{root: obj})
			}
			continue
		}
		if key, exact, _, ok := f.holderPathOf(l); ok && exact {
			clearedPrefixes = append(clearedPrefixes, key)
		}
	}
	f.materializeAndDetachIncomingAliases(out, clearedPrefixes)

	preAssign := out.clone()
	rhsSnaps := make([]holderSubtree, len(rhs))
	for i, r := range rhs {
		rhsSnaps[i] = f.snapshotExprHolders(r, *out, clearedPrefixes)
	}

	lhsKilled := make(map[types.Object]bool, len(lhs))
	for i, l := range lhs {
		if id := baseIdentOf(l); id != nil && id.Name != "_" {
			if obj := f.info.ObjectOf(id); obj != nil {
				f.killVar(out, obj)
				out.deleteHolderSubtree(holderKey{root: obj})
				out.deleteAddrSubtree(holderKey{root: obj})
				out.deleteHolderAliasSubtree(holderKey{root: obj})
				lhsKilled[obj] = true
			}
			continue
		}
		if key, exact, _, ok := f.holderPathOf(l); ok && exact {
			out.deleteHolderSubtree(key)
			out.deleteAddrSubtree(key)
			out.deleteHolderAliasSubtree(key)
		}
		if _, isStar := unwrapParen(l).(*ast.StarExpr); isStar {
			var rhsExpr ast.Expr
			if len(lhs) == len(rhs) {
				rhsExpr = rhs[i]
			}
			f.killIndirectWriteWithAddrState(l, rhsExpr, preAssign, out, lhsKilled)
		}
	}

	if len(rhs) == 0 {
		for _, l := range lhs {
			if id := baseIdentOf(l); id != nil && id.Name != "_" {
				if pid, ok := f.paths.lookupVar(f.info.ObjectOf(id)); ok {
					out.knownNil.set(pid)
				}
			}
		}
		return
	}
	if len(lhs) == len(rhs) {
		for i := range lhs {
			siblingHasCallOrRecv := lhsHasCallOrRecv || rhsCallCount > 1 || (rhsCallCount == 1 && firstRHSCall != i)
			f.applySingleAssign(singleAssignInput{
				lhs:                  lhs[i],
				rhs:                  rhs[i],
				preAssign:            preAssign,
				lhsKilled:            lhsKilled,
				lhsEffects:           lhsEffects,
				rhsEffects:           rhsEffects,
				allEffects:           allEffects,
				clearedPrefixes:      clearedPrefixes,
				slot:                 i,
				rhsSnap:              rhsSnaps[i],
				hasBoolOutcome:       hasBoolOutcome[i],
				boolFacts:            boolOutcomes[i],
				boolPreSlot:          boolPreSlots[i],
				siblingHasCallOrRecv: siblingHasCallOrRecv,
			}, out)
		}
		return
	}
	if len(lhs) >= 2 && len(rhs) == 1 {
		f.applyMultiAssign(lhs, rhs[0], rhsSnaps[0], clearedPrefixes, out)
	}
}

func (f *funcFlow) evalAssignOperandsPhased(
	lhs, rhs []ast.Expr,
	out *flowState,
	emit bool,
	lhsEffects map[types.Object]bool,
	rhsEffects []map[types.Object]bool,
	boolOutcomes []boolOutcomeFacts,
	boolPreSlots []flowState,
	hasBoolOutcome []bool,
) {
	boolInPhase1 := make([]bool, len(rhs))
	if len(lhs) == len(rhs) {
		for i, r := range rhs {
			if f.isRefinableBoolAssignSlot(lhs[i], r) && f.isSequencedCondExpr(r) {
				boolInPhase1[i] = true
			}
		}
	}

	f.runPhasedEval(out, func() {
		// Phase 1: run sequenced ops across LHS then RHS in left-to-right order.
		for _, l := range lhs {
			if !out.reachable {
				return
			}
			f.evalSequencedOps(l, out, emit, lhsEffects)
		}
		for i, r := range rhs {
			if !out.reachable {
				return
			}
			slot := make(map[types.Object]bool)
			rhsEffects[i] = slot
			if boolInPhase1[i] {
				preSlot := out.clone()
				tState, fState := f.cond(r, *out, emit, slot)
				boolOutcomes[i] = diffBoolOutcomeFacts(preSlot, tState, fState)
				boolPreSlots[i] = preSlot
				hasBoolOutcome[i] = true
				*out = meetFlowState(tState, fState)
				f.restoreUnmutatedPolicyTrusted(preSlot, out, slot)
			} else {
				f.evalSequencedOps(r, out, emit, slot)
			}
		}
	}, func() {
		// Phase 2: check remaining unsequenced dereferences across RHS then LHS.
		for i, r := range rhs {
			if !out.reachable {
				return
			}
			if boolInPhase1[i] {
				continue
			}
			slot := rhsEffects[i]
			if len(lhs) == len(rhs) && f.isRefinableBoolAssignSlot(lhs[i], r) {
				if !f.exprHasSequencedOp(r) {
					preSlot := out.clone()
					tState, fState := f.cond(r, *out, emit, slot)
					boolOutcomes[i] = diffBoolOutcomeFacts(preSlot, tState, fState)
					boolPreSlots[i] = preSlot
					hasBoolOutcome[i] = true
					*out = meetFlowState(tState, fState)
					f.restoreUnmutatedPolicyTrusted(preSlot, out, slot)
				} else {
					f.evalRemainingOps(r, out, emit, slot)
					if out.reachable {
						if bin, ok := unwrapParen(r).(*ast.BinaryExpr); ok && (bin.Op == token.EQL || bin.Op == token.NEQ) {
							preSlot := out.clone()
							tState, fState := f.condEq(bin.X, bin.Y, bin.Op, *out)
							boolOutcomes[i] = diffBoolOutcomeFacts(preSlot, tState, fState)
							boolPreSlots[i] = preSlot
							hasBoolOutcome[i] = true
						}
					}
				}
			} else {
				f.evalRemainingOps(r, out, emit, slot)
			}
		}
		for _, l := range lhs {
			if !out.reachable {
				return
			}
			f.evalRemainingOps(l, out, emit, lhsEffects)
		}
	})
}

type singleAssignInput struct {
	lhs                  ast.Expr
	rhs                  ast.Expr
	preAssign            flowState
	lhsKilled            map[types.Object]bool
	lhsEffects           map[types.Object]bool
	rhsEffects           []map[types.Object]bool
	allEffects           map[types.Object]bool
	clearedPrefixes      []holderKey
	slot                 int
	rhsSnap              holderSubtree
	hasBoolOutcome       bool
	boolFacts            boolOutcomeFacts
	boolPreSlot          flowState
	siblingHasCallOrRecv bool
}

func (f *funcFlow) applySingleAssign(in singleAssignInput, out *flowState) {
	id := baseIdentOf(in.lhs)
	if id == nil {
		if _, isStar := unwrapParen(in.lhs).(*ast.StarExpr); isStar {
			f.killIndirectWriteWithAddrState(in.lhs, in.rhs, in.preAssign, out, nil)
		}
		f.applyHolderSubtree(in.lhs, in.rhsSnap, out)
		f.linkRefHolderAlias(in.lhs, in.rhs, in.clearedPrefixes, out)
		return
	}
	if id.Name == "_" {
		return
	}
	lhsObj := f.info.ObjectOf(id)
	if lhsObj == nil {
		return
	}

	// Clear any facts written by an earlier duplicate LHS slot (e.g. p, p = &S{}, nil).
	f.killVar(out, lhsObj)
	f.applyHolderSubtree(in.lhs, in.rhsSnap, out)
	f.linkRefHolderAlias(in.lhs, in.rhs, in.clearedPrefixes, out)

	if lhsPID, ok := f.paths.lookupVar(lhsObj); ok {
		f.applyPointerAssign(lhsPID, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, out)
		return
	}

	// Differential ok-link, falseOk-link, and nil-link transfer: only link facts
	// that actually distinguish the true/false outcomes (not already-invariant
	// facts that hold on both branches), tracking proven vs policy-trusted links
	// and nil-edge revocations separately.
	if in.hasBoolOutcome {
		facts := in.boolFacts
		clearDirect := func(objs map[types.Object]bool) {
			f.clearObjectsFromBitSet(&facts.okNonNil, objs)
			f.clearObjectsFromBitSet(&facts.okProven, objs)
			f.clearObjectsFromBitSet(&facts.falseNonNil, objs)
			f.clearObjectsFromBitSet(&facts.falseProven, objs)
			f.clearObjectsFromBitSet(&facts.trueNil, objs)
			f.clearObjectsFromBitSet(&facts.falseNil, objs)
		}
		clearWithLinks := func(objs map[types.Object]bool) {
			clearDirect(objs)
			clearMap := func(m map[types.Object]bitSet, obj types.Object) {
				if bs, ok := m[obj]; ok {
					facts.okNonNil.andNot(bs)
					facts.okProven.andNot(bs)
					facts.falseNonNil.andNot(bs)
					facts.falseProven.andNot(bs)
					facts.trueNil.andNot(bs)
					facts.falseNil.andNot(bs)
				}
			}
			for obj := range objs {
				clearMap(in.boolPreSlot.errLinks, obj)
				clearMap(in.boolPreSlot.okLinks, obj)
				clearMap(in.boolPreSlot.falseOkLinks, obj)
				clearMap(in.boolPreSlot.provenOkLinks, obj)
				clearMap(in.boolPreSlot.provenFalseOkLinks, obj)
				clearMap(in.boolPreSlot.trueNilLinks, obj)
				clearMap(in.boolPreSlot.falseNilLinks, obj)
			}
		}
		clearDirect(in.lhsKilled)
		clearWithLinks(in.lhsEffects)
		for j, taken := range in.rhsEffects {
			if j != in.slot {
				clearWithLinks(taken)
			}
		}
		if in.siblingHasCallOrRecv {
			if f.escapedBoolObjs[lhsObj] {
				facts.okNonNil.union(facts.okProven)
				facts.okProven = bitSet{}
				facts.falseNonNil.union(facts.falseProven)
				facts.falseProven = bitSet{}
				facts.trueNil = bitSet{}
				facts.falseNil = bitSet{}
			} else if !f.pkgAndAddrTakenKnownNilTargets.isEmpty() {
				demote := facts.okProven.clone()
				demote.intersect(f.pkgAndAddrTakenKnownNilTargets)
				facts.okNonNil.union(demote)
				facts.okProven.andNot(f.pkgAndAddrTakenKnownNilTargets)

				demoteFalse := facts.falseProven.clone()
				demoteFalse.intersect(f.pkgAndAddrTakenKnownNilTargets)
				facts.falseNonNil.union(demoteFalse)
				facts.falseProven.andNot(f.pkgAndAddrTakenKnownNilTargets)

				facts.trueNil.andNot(f.pkgAndAddrTakenKnownNilTargets)
				facts.falseNil.andNot(f.pkgAndAddrTakenKnownNilTargets)
			}
		}
		out.setOkLinkSet(lhsObj, facts.okNonNil)
		out.setProvenOkLinkSet(lhsObj, facts.okProven)
		out.setFalseOkLinkSet(lhsObj, facts.falseNonNil)
		out.setProvenFalseOkLinkSet(lhsObj, facts.falseProven)
		out.setTrueNilLinkSet(lhsObj, facts.trueNil)
		out.setFalseNilLinkSet(lhsObj, facts.falseNil)
	}
}

type boolOutcomeFacts struct {
	okNonNil    bitSet
	okProven    bitSet
	falseNonNil bitSet
	falseProven bitSet
	trueNil     bitSet
	falseNil    bitSet
}

func diffBoolOutcomeFacts(in, t, fState flowState) boolOutcomeFacts {
	var out boolOutcomeFacts
	tProven := t.provenNonNil()
	fProven := fState.provenNonNil()
	switch {
	case t.reachable && fState.reachable:
		out.okNonNil = t.nonNil.clone()
		out.okNonNil.andNot(fState.nonNil)
		out.okProven = tProven.clone()
		out.okProven.andNot(fProven)

		out.falseNonNil = fState.nonNil.clone()
		out.falseNonNil.andNot(t.nonNil)
		out.falseProven = fProven.clone()
		out.falseProven.andNot(tProven)

		out.trueNil = t.knownNil.clone()
		out.trueNil.andNot(fState.knownNil)
		out.falseNil = fState.knownNil.clone()
		out.falseNil.andNot(t.knownNil)
	case t.reachable:
		out.okNonNil = t.nonNil.clone()
		out.okNonNil.andNot(in.nonNil)
		out.okProven = tProven.clone()
		out.okProven.andNot(in.provenNonNil())
		out.trueNil = t.knownNil.clone()
		out.trueNil.andNot(in.knownNil)
	case fState.reachable:
		out.falseNonNil = fState.nonNil.clone()
		out.falseNonNil.andNot(in.nonNil)
		out.falseProven = fProven.clone()
		out.falseProven.andNot(in.provenNonNil())
		out.falseNil = fState.knownNil.clone()
		out.falseNil.andNot(in.knownNil)
	}
	return out
}

func (f *funcFlow) restoreUnmutatedPolicyTrusted(pre flowState, out *flowState, mutated map[types.Object]bool) {
	if !out.reachable || pre.policyTrusted.isEmpty() {
		return
	}
	pre.policyTrusted.forEach(func(pid pathID) {
		if out.nonNil.has(pid) || out.knownNil.has(pid) {
			return
		}
		if obj := f.paths.objOf(pid); obj != nil && mutated[obj] {
			return
		}
		out.setPolicyTrustedNonNil(pid)
	})
}

func (f *funcFlow) clearObjectsFromBitSet(bs *bitSet, objs map[types.Object]bool) {
	for obj := range objs {
		if pid, ok := f.paths.lookupVar(obj); ok {
			bs.clear(pid)
		}
	}
}

func (f *funcFlow) applyPointerAssign(lhsPID pathID, rhs ast.Expr, in flowState, lhsKilled, allEffects map[types.Object]bool, out *flowState) {
	if isGuaranteedNonNilExpr(f.info, rhs) {
		out.setProvenNonNil(lhsPID)
		return
	}
	if isNilExpr(f.info, rhs) {
		out.knownNil.set(lhsPID)
		return
	}
	srcID := unwrapPtrIdentForCopy(f.info, rhs)
	if srcID == nil {
		return
	}
	srcObj := f.info.ObjectOf(srcID)
	if srcObj == nil || allEffects[srcObj] {
		return
	}
	srcPID, ok := f.paths.lookupVar(srcObj)
	if !ok {
		return
	}
	if in.nonNil.has(srcPID) && !in.policyTrusted.has(srcPID) {
		out.setProvenNonNil(lhsPID)
		return
	}
	if in.nonNil.has(srcPID) {
		out.setPolicyTrustedNonNil(lhsPID)
	} else if in.knownNil.has(srcPID) {
		out.knownNil.set(lhsPID)
	}
	copyLinksForVar(in.errLinks, &out.errLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.okLinks, &out.okLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.falseOkLinks, &out.falseOkLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.provenOkLinks, &out.provenOkLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.provenFalseOkLinks, &out.provenFalseOkLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.trueNilLinks, &out.trueNilLinks, srcPID, lhsPID, lhsKilled, allEffects)
	copyLinksForVar(in.falseNilLinks, &out.falseNilLinks, srcPID, lhsPID, lhsKilled, allEffects)
}

func copyLinksForVar(src map[types.Object]bitSet, dst *map[types.Object]bitSet, srcPID, dstPID pathID, lhsKilled, allEffects map[types.Object]bool) {
	for keyObj, bs := range src {
		if !lhsKilled[keyObj] && !allEffects[keyObj] && bs.has(srcPID) {
			if *dst == nil {
				*dst = make(map[types.Object]bitSet)
			}
			cur := (*dst)[keyObj]
			cur.set(dstPID)
			(*dst)[keyObj] = cur
		}
	}
}

func (f *funcFlow) applyMultiAssign(lhs []ast.Expr, rhs ast.Expr, rhsSnap holderSubtree, clearedPrefixes []holderKey, out *flowState) {
	unwrapped := unwrapParen(rhs)
	if _, isTA := unwrapped.(*ast.TypeAssertExpr); isTA && len(lhs) == 2 {
		f.applyHolderSubtree(lhs[0], rhsSnap, out)
		f.linkRefHolderAlias(lhs[0], rhs, clearedPrefixes, out)
		if !f.cfg.Strict {
			f.linkOkTarget(lhs[0], lhs[1], out)
		}
		return
	}

	rhsTaint := rhsSnap.flatTaint()
	rhsAddrs := rhsSnap.flatAddrs()
	if !rhsTaint.isEmpty() {
		for _, l := range lhs {
			f.propagateHolderTaint(l, rhsTaint, out)
		}
	}
	if !rhsAddrs.isEmpty() {
		for _, l := range lhs {
			f.propagateAddrHolders(l, rhsAddrs, out)
		}
	}

	switch r := unwrapped.(type) {
	case *ast.CallExpr:
		if len(lhs) == 2 && isErrorsAsTypeCall(f.info, r) {
			f.linkOkTarget(lhs[0], lhs[1], out)
			return
		}
		f.linkErrorReturn(lhs, r, out)

	case *ast.IndexExpr:
		if len(lhs) == 2 && !f.cfg.Strict {
			f.linkOkTarget(lhs[0], lhs[1], out)
		}
	}
}

func (f *funcFlow) linkErrorReturn(lhs []ast.Expr, call *ast.CallExpr, out *flowState) {
	errID := baseIdentOf(lhs[len(lhs)-1])
	if errID == nil || errID.Name == "_" {
		return
	}
	tuple, ok := f.info.TypeOf(call).(*types.Tuple)
	if !ok || tuple.Len() != len(lhs) {
		return
	}
	if !implementsError(tuple.At(tuple.Len() - 1).Type()) {
		return
	}
	errObj := f.info.ObjectOf(errID)
	if errObj == nil {
		return
	}
	for i := range len(lhs) - 1 {
		id := baseIdentOf(lhs[i])
		if id == nil || id.Name == "_" {
			continue
		}
		obj := f.info.ObjectOf(id)
		if obj == nil || obj == errObj {
			continue
		}
		if pid, found := f.paths.lookupVar(obj); found {
			out.addErrLink(errObj, pid)
		}
	}
}

func (f *funcFlow) linkOkTarget(valExpr, okExpr ast.Expr, out *flowState) {
	okID := baseIdentOf(okExpr)
	if okID == nil || okID.Name == "_" {
		return
	}
	okObj := f.info.ObjectOf(okID)
	if okObj == nil {
		return
	}
	valID := baseIdentOf(valExpr)
	if valID == nil || valID.Name == "_" {
		return
	}
	if pid, found := f.paths.lookupVar(f.info.ObjectOf(valID)); found {
		out.addOkLink(okObj, pid)
	}
}

func (f *funcFlow) killVar(state *flowState, obj types.Object) {
	if f.recordedMut != nil {
		f.recordedMut[obj] = true
	}
	if pid, ok := f.paths.lookupVar(obj); ok {
		if f.phase1Killed != nil {
			f.phase1Killed.set(pid)
		}
		state.nonNil.clear(pid)
		state.policyTrusted.clear(pid)
		state.knownNil.clear(pid)
		state.maskedPriorCheck.clear(pid)
		clearBitInLinkMap(state.errLinks, pid)
		clearBitInLinkMap(state.okLinks, pid)
		clearBitInLinkMap(state.falseOkLinks, pid)
		clearBitInLinkMap(state.provenOkLinks, pid)
		clearBitInLinkMap(state.provenFalseOkLinks, pid)
		clearBitInLinkMap(state.trueNilLinks, pid)
		clearBitInLinkMap(state.falseNilLinks, pid)
	}
	delete(state.errLinks, obj)
	delete(state.okLinks, obj)
	delete(state.falseOkLinks, obj)
	delete(state.provenOkLinks, obj)
	delete(state.provenFalseOkLinks, obj)
	delete(state.trueNilLinks, obj)
	delete(state.falseNilLinks, obj)
}

// collectRealCallsInOrder collects real calls within expr in Go's post-order
// left-to-right evaluation order (inner calls before outer calls, left sibling
// before right sibling).
func (f *funcFlow) collectRealCallsInOrder(expr ast.Expr) []*ast.CallExpr {
	var calls []*ast.CallExpr
	var walk func(n ast.Node)
	walk = func(n ast.Node) {
		if n == nil {
			return
		}
		ast.Inspect(n, func(cur ast.Node) bool {
			if cur == nil {
				return false
			}
			switch x := cur.(type) {
			case *ast.FuncLit:
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				walk(x.Fun)
				for _, arg := range x.Args {
					walk(arg)
				}
				if isRealCall(f.info, x) {
					calls = append(calls, x)
				}
				return false
			}
			return true
		})
	}
	walk(expr)
	return calls
}

// applySingleCallSideEffects commits the side effects of a single real call
// (direct IIFE exit-state adoption, receiver tainting, address-holder kills,
// closure kills/writes, and clearing escaped knownNil facts) once in place on state.
func (f *funcFlow) applySingleCallSideEffects(call *ast.CallExpr, state *flowState, argMask phasedArgMask, recorded map[types.Object]bool) {
	if call == nil || !state.reachable {
		return
	}
	if !isRealCall(f.info, call) {
		f.propagateCopyTaint(call, state)
		return
	}
	if lit, ok := unwrapParen(call.Fun).(*ast.FuncLit); ok && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) && f.iifeDepth < 4 {
		if argMask.nonNil.isEmpty() && argMask.knownNil.isEmpty() {
			if f.applyDirectIIFE(call, lit, state, recorded) {
				return
			}
		} else {
			argState := state.clone()
			argState.nonNil.andNot(argMask.nonNil)
			argState.policyTrusted.andNot(argMask.nonNil)
			argState.knownNil.andNot(argMask.knownNil)
			if f.applyDirectIIFEWithArgState(call, lit, state, argState, recorded) {
				return
			}
		}
	}
	f.applyCallEffects(call, state, recorded)
}

func (f *funcFlow) applyCallEffects(call *ast.CallExpr, state *flowState, recorded map[types.Object]bool) {
	f.taintMethodReceiver(call, state)
	f.killCallAddrEffects(call, state, recorded)
	f.applyInvokedTaint(f.callTaint(call, *state), state, recorded)
	f.clearEscapedKnownNil(state)
}

// clearEscapedKnownNil demotes proven non-nil facts (and proven ok-links) to
// policy-trusted and clears knownNil (and nil-alias links) on tracked
// package-scope variables, address-taken locals, closure-written locals,
// captured outer variables, and escaped companion bool link keys after any
// real call, goroutine launch, or channel synchronization that may mutate them
// without leaving unescaped bare locals affected.
func (f *funcFlow) clearEscapedKnownNil(state *flowState) {
	if !state.reachable {
		return
	}
	if !f.pkgAndAddrTakenKnownNilTargets.isEmpty() {
		state.demoteEscapedProven(f.pkgAndAddrTakenKnownNilTargets)
		if !state.knownNil.isEmpty() || len(state.trueNilLinks) > 0 || len(state.falseNilLinks) > 0 {
			f.pkgAndAddrTakenKnownNilTargets.forEach(func(pid pathID) {
				state.clearKnownNilOnPossibleNonNilWrite(pid)
			})
		}
	}
	if len(f.escapedBoolObjs) > 0 {
		state.demoteEscapedBoolLinkKeys(f.escapedBoolObjs)
	}
}

// isRealCall reports whether call invokes a runtime function, method, or
// closure (excluding type conversions and predeclared/unsafe builtins).
func isRealCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
		return false
	}
	switch e := unwrapCallTarget(call.Fun).(type) {
	case *ast.Ident:
		if _, isBuiltin := info.Uses[e].(*types.Builtin); isBuiltin {
			return false
		}
	case *ast.SelectorExpr:
		if _, isBuiltin := info.Uses[e.Sel].(*types.Builtin); isBuiltin {
			return false
		}
	}
	return true
}

// evalCgoFuncLit evaluates statements inside a cmd/cgo-synthesized IIFE under
// the enclosing function's flow state so dereferences in rewritten C call
// arguments observe dominating nil checks and report unguarded uses.
func (f *funcFlow) evalCgoFuncLit(fl *ast.FuncLit, state *flowState, emit bool, recorded map[types.Object]bool) {
	if fl == nil || fl.Body == nil || !state.reachable {
		return
	}
	cur := state.clone()
	for _, stmt := range fl.Body.List {
		cur = f.evalCgoStmt(stmt, cur, emit)
	}
	if f.phase1Killed != nil {
		dropped := state.nonNil.clone()
		dropped.andNot(cur.nonNil)
		f.phase1Killed.union(dropped)
	}
	if recorded != nil {
		for id, obj := range f.paths.objs {
			pid := pathID(id)
			if state.nonNil.has(pid) != cur.nonNil.has(pid) || state.knownNil.has(pid) != cur.knownNil.has(pid) {
				recorded[obj] = true
			}
		}
	}
	*state = cur
}

func (f *funcFlow) evalCgoStmt(stmt ast.Stmt, state flowState, emit bool) flowState {
	switch s := stmt.(type) {
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok {
			return state
		}
		for _, spec := range gd.Specs {
			if vs, ok := spec.(*ast.ValueSpec); ok {
				state = f.transferValueSpec(vs, state, emit)
			}
		}
		return state
	case *ast.BlockStmt:
		for _, inner := range s.List {
			state = f.evalCgoStmt(inner, state, emit)
		}
		return state
	default:
		return f.transferNode(stmt, state, emit)
	}
}
