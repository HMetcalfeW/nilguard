package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/cfg"
)

type iifeCacheEntry struct {
	sub                   *funcFlow
	g                     *cfg.CFG
	rpo                   []*cfg.Block
	localDefs             map[types.Object]bool
	deferStmts            []*ast.DeferStmt
	mayRecoverDefers      map[*ast.DeferStmt]bool
	explicitRecoverDefers map[*ast.DeferStmt]bool
}

func (f *funcFlow) getIIFEEntry(lit *ast.FuncLit) *iifeCacheEntry {
	if lit == nil || lit.Body == nil {
		return nil
	}
	if f.iifeCache == nil {
		f.iifeCache = make(map[*ast.FuncLit]*iifeCacheEntry)
	}
	if cached, ok := f.iifeCache[lit]; ok {
		return cached
	}

	localDefs := make(map[types.Object]bool)
	var deferStmts []*ast.DeferStmt
	var mayRecoverDefers map[*ast.DeferStmt]bool
	var explicitRecoverDefers map[*ast.DeferStmt]bool
	ast.Inspect(lit, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if nested, ok := n.(*ast.FuncLit); ok && nested != lit {
			if !f.inCgoFile || !isCgoSynthesizedFuncLit(nested) {
				return false
			}
		}
		if implObj := f.info.Implicits[n]; implObj != nil {
			localDefs[implObj] = true
		}
		switch x := n.(type) {
		case *ast.Ident:
			if defObj := f.info.Defs[x]; defObj != nil {
				localDefs[defObj] = true
			}
		case *ast.DeferStmt:
			if x.Call != nil {
				deferStmts = append(deferStmts, x)
			}
		}
		return true
	})

	sub := &funcFlow{
		pass:                  f.pass,
		info:                  f.info,
		cfg:                   f.cfg,
		noLint:                f.noLint,
		fileIndex:             f.fileIndex,
		inCgoFile:             f.inCgoFile,
		paths:                 newPathTable(),
		mutVars:               newPathTable(),
		refKeys:               newHolderKeyTable(),
		starKeys:              newStarWriteTable(),
		hasNilCheck:           make(map[types.Object]bool),
		errorsAsAddrExprs:     make(map[*ast.UnaryExpr]bool),
		addrTakenSet:          make(map[types.Object]bool),
		caseToSwitch:          make(map[*ast.CaseClause]*ast.SwitchStmt),
		caseToTypeSwitch:      make(map[*ast.CaseClause]*ast.TypeSwitchStmt),
		assignToTypeSwitch:    make(map[ast.Stmt]*ast.TypeSwitchStmt),
		switchTagMutatedExpr:  make(map[ast.Expr]bool),
		selectComms:           make(map[ast.Stmt]bool),
		rangeKeyVal:           make(map[ast.Expr]bool),
		guaranteedForStmts:    make(map[*ast.ForStmt]bool),
		guaranteedRangeStmts:  make(map[*ast.RangeStmt]bool),
		localDefs:             make(map[types.Object]bool),
		usedVars:              make(map[types.Object]bool),
		closureMutates:        make(map[*ast.FuncLit]bitSet),
		closureNonNilWrites:   make(map[*ast.FuncLit]bitSet),
		closureRefs:           make(map[*ast.FuncLit]bitSet),
		closureRetRefs:        make(map[*ast.FuncLit]bitSet),
		closureStarWrites:     make(map[*ast.FuncLit]bitSet),
		closureWrites:         make(map[*ast.FuncLit]closureWriteMap),
		closureReturns:        make(map[*ast.FuncLit]holderTaint),
		closureReturnAddrs:    make(map[*ast.FuncLit]bitSet),
		closureReturnAddrRefs: make(map[*ast.FuncLit]bitSet),
		closureTypeCache:      f.closureTypeCache,
		addrTypeCache:         f.addrTypeCache,
		mutableAddrTypeCache:  f.mutableAddrTypeCache,
		typeCaches:            f.typeCaches,
		iifeDepth:             f.iifeDepth + 1,
		emitted:               make(map[emittedKey]bool),
		emittedPluginLine:     make(map[emittedLineKey]bool),
	}
	for _, obj := range f.addrTakenObjs {
		sub.recordAddrTakenObj(obj)
	}
	for obj := range f.recoverVars {
		sub.markRecoverVar(obj)
	}
	for obj := range f.nonRecoverVars {
		sub.markNonRecoverVar(obj)
	}
	for obj := range f.unsafeFuncVars {
		sub.markUnsafeFuncVar(obj)
	}
	sub.prescan(lit.Body)
	for _, ds := range deferStmts {
		if sub.deferCallMayRecover(ds.Call) {
			if mayRecoverDefers == nil {
				mayRecoverDefers = make(map[*ast.DeferStmt]bool)
			}
			mayRecoverDefers[ds] = true
		}
		if sub.deferHasExplicitRecover(ds.Call) {
			if explicitRecoverDefers == nil {
				explicitRecoverDefers = make(map[*ast.DeferStmt]bool)
			}
			explicitRecoverDefers[ds] = true
		}
	}
	for _, obj := range f.paths.objs {
		sub.paths.internVar(obj)
	}
	if len(sub.taggedSwitches) > 0 || len(sub.directFuncLits) > 0 || len(deferStmts) > 0 {
		sub.mayFlowTaint, _ = sub.computeFlowInsensitiveHolders(lit.Body, &enclosingKillSummary{
			mutVars:            f.mutVars,
			refKeys:            f.refKeys,
			starKeys:           f.starKeys,
			addrTakenObjs:      f.addrTakenObjs,
			holderMutates:      f.mayFlowTaint.holderMutates,
			holderNonNilWrites: f.mayFlowTaint.holderNonNilWrites,
			holderRefs:         f.mayFlowTaint.holderRefs,
			holderRetRefs:      f.mayFlowTaint.holderRetRefs,
			holderStarWrites:   f.mayFlowTaint.holderStarWrites,
			holderWrites:       f.mayFlowTaint.holderWrites,
			holderReturns:      f.mayFlowTaint.holderReturns,
			addrHolders:        f.mayFlowTaint.addrHolders,
			holderAliases:      f.mayFlowTaint.holderAliases,
		})
		for _, sw := range sub.taggedSwitches {
			sub.prescanSwitchTagMutations(sw)
		}
	}

	g := cfg.New(lit.Body, func(call *ast.CallExpr) bool {
		return mayReturn(sub.info, call)
	})
	var rpo []*cfg.Block
	if g != nil && len(g.Blocks) > 0 {
		rpo = computeRPO(g)
	}
	entry := &iifeCacheEntry{
		sub:                   sub,
		g:                     g,
		rpo:                   rpo,
		localDefs:             localDefs,
		deferStmts:            deferStmts,
		mayRecoverDefers:      mayRecoverDefers,
		explicitRecoverDefers: explicitRecoverDefers,
	}
	f.iifeCache[lit] = entry
	return entry
}

type iifeDeferPlan struct {
	stmtIdx        map[*ast.DeferStmt]int
	deferBlock     []int
	deferNodeIdx   []int
	multiLoc       []bool
	blockDefers    [][]int
	reachableEdges [][]*cfg.Block
	mustIn         []bitSet
	mustOut        []bitSet
}

func computeIIFEDeferPlan(entry *iifeCacheEntry, inStates []flowState) *iifeDeferPlan {
	k := len(entry.deferStmts)
	if k == 0 {
		return nil
	}
	n := len(entry.g.Blocks)
	plan := &iifeDeferPlan{
		stmtIdx:        make(map[*ast.DeferStmt]int, k),
		deferBlock:     make([]int, k),
		deferNodeIdx:   make([]int, k),
		multiLoc:       make([]bool, k),
		blockDefers:    make([][]int, n),
		reachableEdges: make([][]*cfg.Block, n),
		mustIn:         make([]bitSet, n),
		mustOut:        make([]bitSet, n),
	}
	for i, ds := range entry.deferStmts {
		plan.stmtIdx[ds] = i
		plan.deferBlock[i] = -1
		plan.deferNodeIdx[i] = -1
	}

	var allDefers bitSet
	for i := range k {
		allDefers.set(pathID(i))
	}

	sub := entry.sub
	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		for i, node := range blk.Nodes {
			if ds, ok := node.(*ast.DeferStmt); ok {
				if idx, found := plan.stmtIdx[ds]; found {
					if plan.deferBlock[idx] >= 0 {
						plan.multiLoc[idx] = true
					} else {
						plan.deferBlock[idx] = int(blk.Index)
						plan.deferNodeIdx[idx] = i
					}
					plan.blockDefers[blk.Index] = append(plan.blockDefers[blk.Index], idx)
				}
			}
		}
		if len(blk.Succs) > 0 {
			outEdges := sub.transferBlock(blk, inStates[blk.Index], false)
			for i, succ := range blk.Succs {
				if !outEdges[i].reachable {
					continue
				}
				target := sub.resolveEdgeTarget(blk, succ)
				if inStates[target.Index].reachable {
					plan.reachableEdges[blk.Index] = append(plan.reachableEdges[blk.Index], target)
				}
			}
		}
	}

	entryIdx := entry.g.Blocks[0].Index
	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		if blk.Index != entryIdx {
			plan.mustIn[blk.Index] = allDefers.clone()
		}
	}
	initialized := make([]bool, n)
	initialized[entryIdx] = true

	for {
		changed := false
		for _, blk := range entry.rpo {
			if !inStates[blk.Index].reachable || !initialized[blk.Index] {
				continue
			}
			out := plan.mustIn[blk.Index].clone()
			for _, idx := range plan.blockDefers[blk.Index] {
				out.set(pathID(idx))
			}
			if !out.equal(plan.mustOut[blk.Index]) {
				plan.mustOut[blk.Index] = out
				changed = true
			}
			for _, target := range plan.reachableEdges[blk.Index] {
				tIdx := target.Index
				if !initialized[tIdx] {
					plan.mustIn[tIdx] = out.clone()
					initialized[tIdx] = true
					changed = true
				} else {
					next := plan.mustIn[tIdx].clone()
					next.intersect(out)
					if !next.equal(plan.mustIn[tIdx]) {
						plan.mustIn[tIdx] = next
						changed = true
					}
				}
			}
		}
		if !changed {
			break
		}
	}
	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		out := plan.mustIn[blk.Index].clone()
		for _, idx := range plan.blockDefers[blk.Index] {
			out.set(pathID(idx))
		}
		plan.mustOut[blk.Index] = out
	}
	return plan
}

func (f *funcFlow) applyDirectIIFE(call *ast.CallExpr, lit *ast.FuncLit, state *flowState, recorded map[types.Object]bool) bool {
	return f.applyDirectIIFEWithArgState(call, lit, state, *state, recorded)
}

func (f *funcFlow) applyDirectIIFEWithArgState(call *ast.CallExpr, lit *ast.FuncLit, state *flowState, argState flowState, recorded map[types.Object]bool) bool {
	entry := f.getIIFEEntry(lit)
	if entry == nil || entry.g == nil || len(entry.rpo) == 0 {
		return false
	}
	sub := entry.sub
	if recorded != nil {
		sub.recordedMut = make(map[types.Object]bool)
		defer func() {
			sub.recordedMut = nil
		}()
	}
	subEntry := f.remapStateToSub(*state, sub)
	f.bindIIFEParams(call, lit, argState, sub, &subEntry)

	inStates := sub.solveFixpoint(entry.g, entry.rpo, subEntry)
	hasMayRecover := len(entry.mayRecoverDefers) > 0
	hasExplicitRecover := len(entry.explicitRecoverDefers) > 0
	var mayRecoverIn, explicitRecoverIn []bool
	if hasMayRecover || hasExplicitRecover {
		mayRecoverIn, explicitRecoverIn = computeIIFERecoverActive(entry, inStates)
	}
	if hasExplicitRecover {
		sub.trackPanicDerefs = true
		defer func() {
			sub.trackPanicDerefs = false
			sub.sawUnguardedDeref = false
		}()
	}

	deferPlan := computeIIFEDeferPlan(entry, inStates)
	var uncondDefers bitSet
	hasExitMust := false
	recordExitMust := func(must bitSet) {
		if deferPlan == nil {
			return
		}
		if !hasExitMust {
			uncondDefers = must.clone()
			hasExitMust = true
		} else {
			uncondDefers.intersect(must)
		}
	}

	var exit flowState
	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		if hasExplicitRecover {
			var blockMustIn bitSet
			if deferPlan != nil {
				blockMustIn = deferPlan.mustIn[blk.Index]
			}
			endState, mayActive, curMust := sub.collectIIFEBlockExits(
				blk,
				inStates[blk.Index],
				mayRecoverIn[blk.Index],
				explicitRecoverIn[blk.Index],
				entry,
				deferPlan,
				blockMustIn,
				recordExitMust,
				&exit,
			)
			if len(blk.Succs) == 0 && endState.reachable {
				if blk.Return() != nil || (mayActive && sub.isRecoverablePanicBlock(blk)) {
					exit = meetFlowState(exit, endState)
					recordExitMust(curMust)
				}
			}
			continue
		}
		if len(blk.Succs) != 0 {
			continue
		}
		if blk.Return() != nil {
			endState := sub.transferBlockEnd(blk, inStates[blk.Index])
			if endState.reachable {
				exit = meetFlowState(exit, endState)
				if deferPlan != nil {
					recordExitMust(deferPlan.mustOut[blk.Index])
				}
			}
			continue
		}
		if hasMayRecover && sub.isRecoverablePanicBlock(blk) {
			if mayRecoverIn[blk.Index] || blockHasRecoverDefer(blk, entry.mayRecoverDefers) {
				endState := sub.transferBlockEnd(blk, inStates[blk.Index])
				if endState.reachable {
					exit = meetFlowState(exit, endState)
					if deferPlan != nil {
						recordExitMust(deferPlan.mustOut[blk.Index])
					}
				}
			}
		}
	}
	if !exit.reachable {
		*state = flowState{}
		return true
	}
	if deferPlan != nil {
		sub.applyIIFEDefers(entry, inStates, deferPlan, uncondDefers, &exit, sub.recordedMut)
		if !exit.reachable {
			*state = flowState{}
			return true
		}
	}
	f.adoptIIFEExitState(exit, sub, entry.localDefs, lit, state, recorded)
	return true
}

func (f *funcFlow) applyIIFEDefers(
	entry *iifeCacheEntry,
	inStates []flowState,
	plan *iifeDeferPlan,
	uncondDefers bitSet,
	exit *flowState,
	recorded map[types.Object]bool,
) {
	k := len(entry.deferStmts)
	canReach := make([]bitSet, k)
	reachable := make([]bool, k)
	for a := range k {
		blkIdx := plan.deferBlock[a]
		if blkIdx < 0 {
			continue
		}
		reachable[a] = true
		blk := entry.g.Blocks[blkIdx]
		for i := plan.deferNodeIdx[a] + 1; i < len(blk.Nodes); i++ {
			if ds, ok := blk.Nodes[i].(*ast.DeferStmt); ok {
				if b, found := plan.stmtIdx[ds]; found {
					canReach[a].set(pathID(b))
				}
			}
		}
		visited := make([]bool, len(entry.g.Blocks))
		queue := append([]*cfg.Block(nil), plan.reachableEdges[blkIdx]...)
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			if visited[cur.Index] {
				continue
			}
			visited[cur.Index] = true
			for _, b := range plan.blockDefers[cur.Index] {
				canReach[a].set(pathID(b))
			}
			for _, next := range plan.reachableEdges[cur.Index] {
				if !visited[next.Index] {
					queue = append(queue, next)
				}
			}
		}
	}

	// Build a LIFO topological order: if a is strictly registered before b
	// (canReach[a].has(b) && !canReach[b].has(a)), then b executes before a.
	inDeg := make([]int, k)
	after := make([][]int, k)
	for a := range k {
		if !reachable[a] {
			continue
		}
		for b := range k {
			if !reachable[b] || a == b {
				continue
			}
			if canReach[a].has(pathID(b)) && !canReach[b].has(pathID(a)) {
				after[b] = append(after[b], a)
				inDeg[a]++
			}
		}
	}
	order := make([]int, 0, k)
	emitted := make([]bool, k)
	for {
		pick := -1
		for i := k - 1; i >= 0; i-- {
			if reachable[i] && !emitted[i] && inDeg[i] == 0 {
				pick = i
				break
			}
		}
		if pick < 0 {
			break
		}
		emitted[pick] = true
		order = append(order, pick)
		for _, next := range after[pick] {
			inDeg[next]--
		}
	}
	for i := k - 1; i >= 0; i-- {
		if reachable[i] && !emitted[i] {
			order = append(order, i)
		}
	}

	for _, a := range order {
		if !exit.reachable {
			return
		}
		ds := entry.deferStmts[a]
		dc := ds.Call
		if lit, ok := unwrapParen(dc.Fun).(*ast.FuncLit); ok &&
			(!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) &&
			f.iifeDepth < 4 &&
			uncondDefers.has(pathID(a)) &&
			!plan.multiLoc[a] &&
			!canReach[a].has(pathID(a)) {
			hasLaterRecover := false
			for e := range k {
				if e != a && reachable[e] && canReach[e].has(pathID(a)) && entry.mayRecoverDefers[entry.deferStmts[e]] {
					hasLaterRecover = true
					break
				}
			}
			if !hasLaterRecover {
				argState := *exit
				if len(dc.Args) > 0 {
					blk := entry.g.Blocks[plan.deferBlock[a]]
					regState := f.transferBlockPrefix(blk, inStates[blk.Index], plan.deferNodeIdx[a]+1)
					argState = regState.clone()
					mergedHolders := meetFlowState(regState, *exit)
					argState.holderMutates = mergedHolders.holderMutates
					argState.holderNonNilWrites = mergedHolders.holderNonNilWrites
					argState.holderRefs = mergedHolders.holderRefs
					argState.holderRetRefs = mergedHolders.holderRetRefs
					argState.holderStarWrites = mergedHolders.holderStarWrites
					argState.holderWrites = mergedHolders.holderWrites
					argState.holderReturns = mergedHolders.holderReturns
					argState.addrHolders = mergedHolders.addrHolders
					argState.holderAliases = mergedHolders.holderAliases
				}
				if f.applyDirectIIFEWithArgState(dc, lit, exit, argState, recorded) {
					continue
				}
			}
		}
		f.taintMethodReceiver(dc, exit)
		f.killCallAddrEffects(dc, exit, recorded)
		taint := f.callTaint(dc, *exit)
		if f.mayFlowTaint.reachable {
			taint.union(f.callTaint(dc, f.mayFlowTaint))
		}
		f.applyInvokedTaint(taint, exit, recorded)
	}
}

func computeIIFERecoverActive(entry *iifeCacheEntry, inStates []flowState) ([]bool, []bool) {
	n := len(entry.g.Blocks)
	mayIn := make([]bool, n)
	explIn := make([]bool, n)
	for {
		changed := false
		for _, blk := range entry.rpo {
			if !inStates[blk.Index].reachable {
				continue
			}
			may := mayIn[blk.Index]
			expl := explIn[blk.Index]
			for _, node := range blk.Nodes {
				if ds, ok := node.(*ast.DeferStmt); ok {
					if entry.mayRecoverDefers[ds] {
						may = true
					}
					if entry.explicitRecoverDefers[ds] {
						expl = true
					}
				}
			}
			if !may && !expl {
				continue
			}
			for _, succ := range blk.Succs {
				target := entry.sub.resolveEdgeTarget(blk, succ)
				if !inStates[target.Index].reachable {
					continue
				}
				if may && !mayIn[target.Index] {
					mayIn[target.Index] = true
					changed = true
				}
				if expl && !explIn[target.Index] {
					explIn[target.Index] = true
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	return mayIn, explIn
}

func blockHasRecoverDefer(blk *cfg.Block, defers map[*ast.DeferStmt]bool) bool {
	for _, node := range blk.Nodes {
		if ds, ok := node.(*ast.DeferStmt); ok && defers[ds] {
			return true
		}
	}
	return false
}

func (f *funcFlow) collectIIFEBlockExits(
	blk *cfg.Block,
	in flowState,
	mayActive, explActive bool,
	entry *iifeCacheEntry,
	deferPlan *iifeDeferPlan,
	mustIn bitSet,
	recordExitMust func(bitSet),
	exit *flowState,
) (flowState, bool, bitSet) {
	f.curBlock = blk
	f.curNodeIdx = -1
	cur := in.clone()
	curMust := mustIn.clone()

	var preEntry flowState
	if explActive {
		preEntry = cur.clone()
		f.sawUnguardedDeref = false
	}
	startIdx := f.applyBlockEntry(blk, &cur, false)
	if explActive {
		rangeFuncCanPanic := (blk.Kind == cfg.KindRangeLoop || blk.Kind == cfg.KindRangeDone) &&
			f.blockEntryIsRangeOverFunc(blk)
		if f.sawUnguardedDeref || rangeFuncCanPanic || f.blockEntryMayPanic(blk, preEntry) {
			*exit = meetFlowState(*exit, preEntry)
			recordExitMust(curMust)
			if rangeFuncCanPanic && cur.reachable {
				*exit = meetFlowState(*exit, cur)
				recordExitMust(curMust)
			}
		}
	}

	branchKind := f.classifyBranch(blk)
	endIdx := len(blk.Nodes)
	if branchKind == branchCond || branchKind == branchSwitch {
		endIdx--
	}
	for i := startIdx; i < len(blk.Nodes); i++ {
		if !cur.reachable {
			break
		}
		n := blk.Nodes[i]
		f.curNodeIdx = i
		var pre flowState
		if explActive {
			pre = cur.clone()
			f.sawUnguardedDeref = false
		}
		if i < endIdx {
			cur = f.transferNode(n, cur, false)
		} else {
			_ = f.dispatchEdges(blk, branchKind, cur, false)
		}
		if explActive {
			hasCall := f.nodeHasPanickingCall(n)
			switchComparePanic := branchKind == branchSwitch && i == endIdx && f.switchCaseCompareMayPanic(blk, n)
			if f.sawUnguardedDeref || hasCall || switchComparePanic || f.nodeMayPanic(n) {
				*exit = meetFlowState(*exit, pre)
				recordExitMust(curMust)
				if hasCall {
					panicKill := pre.clone()
					f.applyNodePanicCallKills(n, &panicKill)
					if panicKill.reachable {
						*exit = meetFlowState(*exit, panicKill)
						recordExitMust(curMust)
					}
				}
			}
		}
		if ds, ok := n.(*ast.DeferStmt); ok {
			if deferPlan != nil {
				if idx, found := deferPlan.stmtIdx[ds]; found {
					curMust.set(pathID(idx))
				}
			}
			if entry.mayRecoverDefers[ds] {
				mayActive = true
			}
			if entry.explicitRecoverDefers[ds] {
				explActive = true
			}
		}
	}
	return cur, mayActive, curMust
}

func (f *funcFlow) markRecoverVar(obj types.Object) {
	if obj == nil {
		return
	}
	if f.recoverVars == nil {
		f.recoverVars = make(map[types.Object]bool)
	}
	f.recoverVars[obj] = true
}

func (f *funcFlow) markNonRecoverVar(obj types.Object) {
	if obj == nil {
		return
	}
	if f.nonRecoverVars == nil {
		f.nonRecoverVars = make(map[types.Object]bool)
	}
	f.nonRecoverVars[obj] = true
}

func (f *funcFlow) markUnsafeFuncVar(obj types.Object) {
	if obj == nil {
		return
	}
	if f.unsafeFuncVars == nil {
		f.unsafeFuncVars = make(map[types.Object]bool)
	}
	f.unsafeFuncVars[obj] = true
}

func isFuncVarObj(obj types.Object) bool {
	if obj == nil || obj.Type() == nil {
		return false
	}
	_, isSig := types.Unalias(obj.Type()).Underlying().(*types.Signature)
	return isSig
}

func unwrapFuncExpr(info *types.Info, expr ast.Expr) ast.Expr {
	for expr != nil {
		expr = unwrapCallTarget(expr)
		if call, ok := expr.(*ast.CallExpr); ok && !isRealCall(info, call) && len(call.Args) == 1 {
			expr = call.Args[0]
			continue
		}
		return expr
	}
	return nil
}

func isContextCancelFuncType(t types.Type) bool {
	if t == nil {
		return false
	}
	named, ok := types.Unalias(t).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return false
	}
	if stripVendor(named.Obj().Pkg().Path()) != "context" {
		return false
	}
	name := named.Obj().Name()
	return name == "CancelFunc" || name == "CancelCauseFunc"
}

func isContextCancelCall(info *types.Info, expr ast.Expr) bool {
	call, ok := unwrapParen(expr).(*ast.CallExpr)
	if !ok || info == nil {
		return false
	}
	fn, _ := calleeFunc(info, call)
	if fn == nil || fn.Pkg() == nil || stripVendor(fn.Pkg().Path()) != "context" {
		return false
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig != nil && sig.Recv() != nil {
		return false
	}
	switch fn.Name() {
	case "WithCancel", "WithCancelCause",
		"WithTimeout", "WithTimeoutCause",
		"WithDeadline", "WithDeadlineCause":
		return true
	}
	return false
}

type funcVarCopyEdge struct {
	dst, src types.Object
}

type funcVarTracker struct {
	f          *funcFlow
	copies     []funcVarCopyEdge
	recovers   map[types.Object]bool
	seeded     map[types.Object]bool
	unsafe     map[types.Object]bool
	nestedDefs map[types.Object]bool
}

func newFuncVarTracker(f *funcFlow) *funcVarTracker {
	return &funcVarTracker{f: f}
}

func (t *funcVarTracker) markRecover(obj types.Object) {
	if !isFuncVarObj(obj) {
		return
	}
	if t.recovers == nil {
		t.recovers = make(map[types.Object]bool)
	}
	t.recovers[obj] = true
}

func (t *funcVarTracker) markSeeded(obj types.Object) {
	if !isFuncVarObj(obj) {
		return
	}
	if t.seeded == nil {
		t.seeded = make(map[types.Object]bool)
	}
	t.seeded[obj] = true
}

func (t *funcVarTracker) markUnsafe(obj types.Object) {
	if !isFuncVarObj(obj) {
		return
	}
	if t.unsafe == nil {
		t.unsafe = make(map[types.Object]bool)
	}
	t.unsafe[obj] = true
}

func (t *funcVarTracker) markAddrTaken(expr ast.Expr) {
	if id := baseIdentOf(expr); id != nil && id.Name != "_" {
		if obj := t.f.info.ObjectOf(id); isFuncVarObj(obj) {
			t.markUnsafe(obj)
		}
	}
}

func (t *funcVarTracker) recordAssign(lhs, rhs ast.Expr) {
	id := baseIdentOf(lhs)
	if id == nil || id.Name == "_" {
		return
	}
	lhsObj := t.f.info.ObjectOf(id)
	if !isFuncVarObj(lhsObj) {
		return
	}
	if rhs == nil {
		t.markUnsafe(lhsObj)
		return
	}
	if isNilExpr(t.f.info, rhs) {
		return
	}
	unwrapped := unwrapFuncExpr(t.f.info, rhs)
	switch e := unwrapped.(type) {
	case *ast.FuncLit:
		if funcLitCallsRecover(t.f.info, e) {
			t.markRecover(lhsObj)
			t.markUnsafe(lhsObj)
		} else {
			t.markSeeded(lhsObj)
		}
	case *ast.Ident:
		if fn, ok := t.f.info.Uses[e].(*types.Func); ok {
			if callsRecover, known := t.f.samePkgFuncCallsRecover(fn); known && callsRecover {
				t.markRecover(lhsObj)
			}
			if t.f.funcObjMayRecover(fn) {
				t.markUnsafe(lhsObj)
			} else {
				t.markSeeded(lhsObj)
			}
			return
		}
		if srcObj := t.f.info.ObjectOf(e); srcObj != nil {
			if srcObj != lhsObj {
				t.copies = append(t.copies, funcVarCopyEdge{dst: lhsObj, src: srcObj})
			}
			return
		}
		t.markUnsafe(lhsObj)
	case *ast.SelectorExpr:
		var fn *types.Func
		if sel := t.f.info.Selections[e]; sel != nil {
			fn, _ = sel.Obj().(*types.Func)
		} else {
			fn, _ = t.f.info.Uses[e.Sel].(*types.Func)
		}
		if fn != nil {
			if callsRecover, known := t.f.samePkgFuncCallsRecover(fn); known && callsRecover {
				t.markRecover(lhsObj)
			}
			if t.f.funcObjMayRecover(fn) {
				t.markUnsafe(lhsObj)
			} else {
				t.markSeeded(lhsObj)
			}
			return
		}
		t.markUnsafe(lhsObj)
	case *ast.CallExpr:
		if isRealCall(t.f.info, e) && isContextCancelFuncType(t.f.info.TypeOf(e)) {
			t.markSeeded(lhsObj)
			return
		}
		t.markUnsafe(lhsObj)
	default:
		t.markUnsafe(lhsObj)
	}
}

func (t *funcVarTracker) recordAssignList(lhs, rhs []ast.Expr) {
	if len(lhs) == len(rhs) {
		for i := range lhs {
			t.recordAssign(lhs[i], rhs[i])
		}
		return
	}
	if len(rhs) == 1 && len(lhs) == 2 && isContextCancelCall(t.f.info, rhs[0]) {
		if id := baseIdentOf(lhs[1]); id != nil && id.Name != "_" {
			if obj := t.f.info.ObjectOf(id); isFuncVarObj(obj) {
				t.markSeeded(obj)
			}
		}
		return
	}
	for _, l := range lhs {
		if id := baseIdentOf(l); id != nil && id.Name != "_" {
			if obj := t.f.info.ObjectOf(id); isFuncVarObj(obj) {
				t.markUnsafe(obj)
			}
		}
	}
}

func (t *funcVarTracker) recordValueSpec(spec *ast.ValueSpec) {
	if len(spec.Values) == 0 {
		return
	}
	lhs := make([]ast.Expr, len(spec.Names))
	for i, name := range spec.Names {
		lhs[i] = name
	}
	t.recordAssignList(lhs, spec.Values)
}

func (t *funcVarTracker) recordRangeStmt(rs *ast.RangeStmt) {
	for _, target := range []ast.Expr{rs.Key, rs.Value} {
		if id := baseIdentOf(target); id != nil && id.Name != "_" {
			if obj := t.f.info.ObjectOf(id); isFuncVarObj(obj) {
				t.markUnsafe(obj)
			}
		}
	}
}

func (t *funcVarTracker) recordTypeSwitchStmt(sw *ast.TypeSwitchStmt) {
	if sw.Body == nil {
		return
	}
	for _, stmt := range sw.Body.List {
		if cc, ok := stmt.(*ast.CaseClause); ok {
			if implObj := t.f.info.Implicits[cc]; isFuncVarObj(implObj) {
				t.markUnsafe(implObj)
			}
		}
	}
}

func (t *funcVarTracker) scanFuncLitTree(tree *funcLitTree) {
	if len(tree.rootLocalDef) > 0 {
		if t.nestedDefs == nil {
			t.nestedDefs = make(map[types.Object]bool, len(tree.rootLocalDef))
		}
		for obj := range tree.rootLocalDef {
			t.nestedDefs[obj] = true
		}
	}
	for _, lit := range tree.postOrder {
		if lit == nil || lit.Body == nil {
			continue
		}
		ast.Inspect(lit.Body, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(t.f.info, x) {
					return false
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND && !t.f.errorsAsAddrExprs[x] {
					t.markAddrTaken(x.X)
				}
			case *ast.AssignStmt:
				if x.Tok == token.ASSIGN || x.Tok == token.DEFINE {
					t.recordAssignList(x.Lhs, x.Rhs)
				}
			case *ast.ValueSpec:
				t.recordValueSpec(x)
			case *ast.RangeStmt:
				t.recordRangeStmt(x)
			case *ast.TypeSwitchStmt:
				t.recordTypeSwitchStmt(x)
			}
			return true
		})
	}
}

func (t *funcVarTracker) finalize() {
	isRecover := func(obj types.Object) bool {
		return t.recovers[obj] || t.f.recoverVars[obj]
	}
	if len(t.copies) > 0 && (len(t.recovers) > 0 || len(t.f.recoverVars) > 0) {
		for {
			changed := false
			for _, edge := range t.copies {
				if isRecover(edge.src) && !isRecover(edge.dst) {
					t.markRecover(edge.dst)
					changed = true
				}
			}
			if !changed {
				break
			}
		}
	}
	for obj := range t.recovers {
		if !t.nestedDefs[obj] {
			t.f.markRecoverVar(obj)
		}
	}

	isUnsafe := func(obj types.Object) bool {
		if t.unsafe[obj] || isRecover(obj) || t.f.unsafeFuncVars[obj] {
			return true
		}
		if t.f.nonRecoverVars[obj] {
			return false
		}
		return !t.f.localDefs[obj] || isPackageGlobalVar(obj)
	}
	if len(t.copies) > 0 {
		for {
			changed := false
			for _, edge := range t.copies {
				if isUnsafe(edge.src) && !t.unsafe[edge.dst] {
					t.markUnsafe(edge.dst)
					changed = true
				}
			}
			if !changed {
				break
			}
		}
	}
	for obj := range t.unsafe {
		if !t.nestedDefs[obj] && (t.f.localDefs[obj] || isContextCancelFuncType(obj.Type())) {
			t.f.markUnsafeFuncVar(obj)
		}
	}

	isSeeded := func(obj types.Object) bool {
		return t.seeded[obj] || t.f.nonRecoverVars[obj]
	}
	if len(t.copies) > 0 {
		for {
			changed := false
			for _, edge := range t.copies {
				if isSeeded(edge.src) && !t.seeded[edge.dst] {
					t.markSeeded(edge.dst)
					changed = true
				}
			}
			if !changed {
				break
			}
		}
	}
	for obj := range t.seeded {
		if t.f.localDefs[obj] && !isPackageGlobalVar(obj) && !isUnsafe(obj) {
			t.f.markNonRecoverVar(obj)
		}
	}
}

func (f *funcFlow) funcObjMayRecover(fn *types.Func) bool {
	if fn == nil {
		return true
	}
	if callsRecover, known := f.samePkgFuncCallsRecover(fn); known {
		return callsRecover
	}
	if fn.Pkg() != nil && isNonRecoveringStdlibPkg(stripVendor(fn.Pkg().Path())) {
		return false
	}
	return true
}

func (f *funcFlow) samePkgFuncCallsRecover(fn *types.Func) (callsRecover, known bool) {
	if fn == nil || f.pass == nil || f.pass.Pkg == nil || f.info == nil {
		return false, false
	}
	origin := fn.Origin()
	if origin == nil || origin.Pkg() == nil || origin.Pkg() != f.pass.Pkg {
		return false, false
	}
	if f.typeCaches == nil {
		f.typeCaches = newFlowTypeCaches()
	}
	if !f.typeCaches.pkgFuncBuilt {
		f.typeCaches.pkgFuncBuilt = true
		if f.typeCaches.pkgFuncRecovers == nil {
			f.typeCaches.pkgFuncRecovers = make(map[*types.Func]bool)
		}
		for _, file := range f.pass.Files {
			for _, decl := range file.Decls {
				fd, ok := decl.(*ast.FuncDecl)
				if !ok || fd.Name == nil || fd.Body == nil {
					continue
				}
				if obj, ok := f.info.Defs[fd.Name].(*types.Func); ok {
					f.typeCaches.pkgFuncRecovers[obj.Origin()] = blockCallsRecover(f.info, fd.Body)
				}
			}
		}
	}
	recovers, ok := f.typeCaches.pkgFuncRecovers[origin]
	return recovers, ok
}

// deferHasExplicitRecover reports whether call inside an IIFE is statically
// known to invoke builtin recover() directly: an inline FuncLit, a same-package
// function or method whose declaration body calls recover(), or a local closure
// variable assigned such a function/literal. Cross-package callees and
// interface methods whose bodies are unavailable in the current package return
// false (while remaining conservatively treated by deferCallMayRecover for
// explicit panics).
func (f *funcFlow) deferHasExplicitRecover(call *ast.CallExpr) bool {
	if call == nil || !isRealCall(f.info, call) {
		return false
	}
	fun := unwrapFuncExpr(f.info, call.Fun)
	if lit, ok := fun.(*ast.FuncLit); ok {
		return funcLitCallsRecover(f.info, lit)
	}
	if fn, _ := calleeFunc(f.info, call); fn != nil {
		if callsRecover, known := f.samePkgFuncCallsRecover(fn); known {
			return callsRecover
		}
	}
	switch e := fun.(type) {
	case *ast.Ident:
		if fn, ok := f.info.Uses[e].(*types.Func); ok {
			if callsRecover, known := f.samePkgFuncCallsRecover(fn); known {
				return callsRecover
			}
			return false
		}
		if obj := f.info.ObjectOf(e); obj != nil && f.recoverVars[obj] {
			return true
		}
	case *ast.SelectorExpr:
		var fn *types.Func
		if sel := f.info.Selections[e]; sel != nil {
			fn, _ = sel.Obj().(*types.Func)
		} else {
			fn, _ = f.info.Uses[e.Sel].(*types.Func)
		}
		if fn != nil {
			if callsRecover, known := f.samePkgFuncCallsRecover(fn); known {
				return callsRecover
			}
		}
	}
	return false
}

// deferCallMayRecover reports whether call inside an IIFE can recover a panic
// thrown by the IIFE, refining package-level deferCallMayRecover using
// same-package concrete function/method declarations (where a body without a
// direct builtin recover() call cannot recover caller panics per the Go spec),
// context.CancelFunc / context.CancelCauseFunc callees, and local func-typed
// variables whose visible assignments are all provably non-recovering.
func (f *funcFlow) deferCallMayRecover(call *ast.CallExpr) bool {
	if call == nil || !isRealCall(f.info, call) {
		return false
	}
	fun := unwrapFuncExpr(f.info, call.Fun)
	if lit, ok := fun.(*ast.FuncLit); ok {
		return funcLitCallsRecover(f.info, lit)
	}
	if fn, _ := calleeFunc(f.info, call); fn != nil {
		return f.funcObjMayRecover(fn)
	}
	switch e := fun.(type) {
	case *ast.Ident:
		if fn, ok := f.info.Uses[e].(*types.Func); ok {
			return f.funcObjMayRecover(fn)
		}
		if obj := f.info.ObjectOf(e); obj != nil {
			if f.recoverVars[obj] || f.unsafeFuncVars[obj] {
				return true
			}
			if f.nonRecoverVars[obj] {
				return false
			}
		}
	case *ast.SelectorExpr:
		var fn *types.Func
		if sel := f.info.Selections[e]; sel != nil {
			fn, _ = sel.Obj().(*types.Func)
		} else {
			fn, _ = f.info.Uses[e.Sel].(*types.Func)
		}
		if fn != nil {
			return f.funcObjMayRecover(fn)
		}
	}
	return !isContextCancelFuncType(f.info.TypeOf(fun))
}

// deferHasExplicitRecover reports whether call is a deferred FuncLit whose own
// body (excluding nested FuncLits) invokes builtin recover().
func deferHasExplicitRecover(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	lit, ok := unwrapFuncExpr(info, call.Fun).(*ast.FuncLit)
	if !ok {
		return false
	}
	return funcLitCallsRecover(info, lit)
}

func funcLitCallsRecover(info *types.Info, lit *ast.FuncLit) bool {
	if lit == nil {
		return false
	}
	return blockCallsRecover(info, lit.Body)
}

func blockCallsRecover(info *types.Info, body *ast.BlockStmt) bool {
	if info == nil || body == nil {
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
			if isBuiltinCall(info, x, "recover") {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

// deferCallMayRecover reports whether a deferred call inside an IIFE can
// recover a panic thrown by the IIFE. Per the Go spec, builtins (including
// direct defer recover()) cannot recover, deferred FuncLits can recover only
// when their own body calls builtin recover(), context.CancelFunc /
// context.CancelCauseFunc callees and known stdlib cleanup packages/methods
// do not recover caller panics; unknown/user functions and methods (e.g.
// defer catchPanic(), defer s.handlePanic()) are treated conservatively.
func deferCallMayRecover(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil || !isRealCall(info, call) {
		return false
	}
	fun := unwrapFuncExpr(info, call.Fun)
	if lit, ok := fun.(*ast.FuncLit); ok {
		return funcLitCallsRecover(info, lit)
	}
	if fn, _ := calleeFunc(info, call); fn != nil {
		if fn.Pkg() != nil && isNonRecoveringStdlibPkg(stripVendor(fn.Pkg().Path())) {
			return false
		}
	}
	return !isContextCancelFuncType(info.TypeOf(fun))
}

func isNonRecoveringStdlibPkg(pkgPath string) bool {
	switch pkgPath {
	case "bufio", "bytes", "cmp", "context", "database/sql", "errors",
		"fmt", "io", "io/fs", "log", "log/slog", "maps", "math", "net",
		"net/http", "net/http/httptest", "os", "path", "path/filepath",
		"regexp", "runtime", "runtime/pprof", "runtime/trace", "slices",
		"sort", "strconv", "strings", "sync", "sync/atomic", "syscall",
		"testing", "time", "unicode":
		return true
	}
	for _, prefix := range []string{
		"archive/", "compress/", "crypto/", "encoding/", "hash/", "math/", "unicode/",
	} {
		if strings.HasPrefix(pkgPath, prefix) {
			return true
		}
	}
	return false
}

func (f *funcFlow) isRecoverablePanicBlock(blk *cfg.Block) bool {
	if blk == nil || len(blk.Nodes) == 0 {
		return false
	}
	es, ok := blk.Nodes[len(blk.Nodes)-1].(*ast.ExprStmt)
	if !ok {
		return false
	}
	call, ok := unwrapParen(es.X).(*ast.CallExpr)
	return ok && isRecoverablePanicCall(f.info, call)
}

func (f *funcFlow) bindIIFEParams(call *ast.CallExpr, lit *ast.FuncLit, outerState flowState, sub *funcFlow, subEntry *flowState) {
	if lit.Type == nil || lit.Type.Params == nil || len(call.Args) == 0 {
		return
	}
	var params []types.Object
	var isVariadic bool
	for _, field := range lit.Type.Params.List {
		if _, ok := field.Type.(*ast.Ellipsis); ok {
			isVariadic = true
		}
		for _, name := range field.Names {
			if name.Name == "_" {
				params = append(params, nil)
				continue
			}
			params = append(params, f.info.Defs[name])
		}
	}
	if len(params) == 0 {
		return
	}
	bindArgToParam := func(paramObj types.Object, arg ast.Expr, flatten bool) {
		if paramObj == nil || arg == nil {
			return
		}
		paramKey := holderKey{root: paramObj}
		snap := f.snapshotExprHolders(arg, outerState, nil)
		targetFor := func(suffix string) holderKey {
			if flatten {
				return paramKey
			}
			return paramKey.join(suffix)
		}
		if f.canHoldClosure(paramObj.Type()) {
			for suffix, taint := range snap.taints {
				if !taint.isEmpty() {
					subEntry.addHolderTaint(targetFor(suffix), remapHolderTaint(taint, f.mutVars, f.refKeys, f.starKeys, sub.mutVars, sub.refKeys, sub.starKeys))
				}
			}
		}
		if f.canHoldAddr(paramObj.Type()) {
			for suffix, addrs := range snap.addrs {
				if !addrs.isEmpty() {
					subEntry.addAddrHolders(targetFor(suffix), remapMutSet(addrs, f.mutVars, sub.mutVars))
				}
			}
		}
		for suffix, aliases := range snap.aliases {
			if !aliases.isEmpty() {
				subEntry.addHolderAliases(targetFor(suffix), remapRefSet(aliases, f.refKeys, sub.refKeys))
			}
		}
		src := f.peelRefAliasExpr(arg)
		if srcKey, srcExact, idxExprs, ok := f.holderPathOf(src); ok && srcExact && len(idxExprs) == 0 {
			srcType := f.info.TypeOf(src)
			if isRefHolderType(srcType) && (f.canHoldClosure(srcType) || f.canHoldAddr(srcType)) &&
				(f.canHoldClosure(paramObj.Type()) || f.canHoldAddr(paramObj.Type())) {
				var aliasSet bitSet
				aliasSet.set(sub.refKeys.internKey(capHolderKey(srcKey)))
				subEntry.addHolderAliases(paramKey, aliasSet)
			}
		} else if recvKey, ok := f.methodValAliasTarget(src); ok &&
			(f.canHoldClosure(paramObj.Type()) || f.canHoldAddr(paramObj.Type())) {
			var aliasSet bitSet
			aliasSet.set(sub.refKeys.internKey(recvKey))
			subEntry.addHolderAliases(paramKey, aliasSet)
		}
	}
	// Multi-return forwarding `func(a, b T) { ... }(pair())`.
	if len(call.Args) == 1 && len(params) > 1 {
		for _, pObj := range params {
			bindArgToParam(pObj, call.Args[0], true)
		}
		return
	}
	for i, pObj := range params {
		if isVariadic && i == len(params)-1 {
			for j := i; j < len(call.Args); j++ {
				bindArgToParam(pObj, call.Args[j], true)
			}
			break
		}
		if i >= len(call.Args) {
			break
		}
		arg := call.Args[i]
		bindArgToParam(pObj, arg, false)
		if pObj != nil {
			if paramPID, ok := sub.paths.lookupVar(pObj); ok {
				if isGuaranteedNonNilExpr(f.info, arg) {
					subEntry.setProvenNonNil(paramPID)
				} else if isNilExpr(f.info, arg) {
					subEntry.knownNil.set(paramPID)
				} else if srcID := unwrapPtrIdent(f.info, arg); srcID != nil {
					if srcPID, found := f.paths.lookupVar(f.info.ObjectOf(srcID)); found {
						if outerState.nonNil.has(srcPID) {
							if outerState.policyTrusted.has(srcPID) {
								subEntry.setPolicyTrustedNonNil(paramPID)
							} else {
								subEntry.setProvenNonNil(paramPID)
							}
						} else if outerState.knownNil.has(srcPID) {
							subEntry.knownNil.set(paramPID)
						}
					}
				}
			}
		}
	}
}

func (f *funcFlow) remapStateToSub(outer flowState, sub *funcFlow) flowState {
	out := flowState{
		reachable:          outer.reachable,
		nonNil:             remapPathSet(outer.nonNil, f.paths, sub.paths, true),
		policyTrusted:      remapPathSet(outer.policyTrusted, f.paths, sub.paths, true),
		knownNil:           remapPathSet(outer.knownNil, f.paths, sub.paths, true),
		maskedPriorCheck:   remapPathSet(outer.maskedPriorCheck, f.paths, sub.paths, true),
		errLinks:           remapLinkMap(outer.errLinks, f.paths, sub.paths, nil, true),
		okLinks:            remapLinkMap(outer.okLinks, f.paths, sub.paths, nil, true),
		falseOkLinks:       remapLinkMap(outer.falseOkLinks, f.paths, sub.paths, nil, true),
		provenOkLinks:      remapLinkMap(outer.provenOkLinks, f.paths, sub.paths, nil, true),
		provenFalseOkLinks: remapLinkMap(outer.provenFalseOkLinks, f.paths, sub.paths, nil, true),
		trueNilLinks:       remapLinkMap(outer.trueNilLinks, f.paths, sub.paths, nil, true),
		falseNilLinks:      remapLinkMap(outer.falseNilLinks, f.paths, sub.paths, nil, true),
	}
	for k, bs := range outer.holderMutates {
		addBitSetToMap(&out.holderMutates, k, remapMutSet(bs, f.mutVars, sub.mutVars))
	}
	for k, bs := range outer.holderNonNilWrites {
		addBitSetToMap(&out.holderNonNilWrites, k, remapMutSet(bs, f.mutVars, sub.mutVars))
	}
	for k, bs := range outer.holderRefs {
		addBitSetToMap(&out.holderRefs, k, remapRefSet(bs, f.refKeys, sub.refKeys))
	}
	for k, bs := range outer.holderRetRefs {
		addBitSetToMap(&out.holderRetRefs, k, remapRefSet(bs, f.refKeys, sub.refKeys))
	}
	for k, bs := range outer.holderStarWrites {
		addBitSetToMap(&out.holderStarWrites, k, remapStarSet(bs, f.starKeys, sub.starKeys))
	}
	for k, wm := range outer.holderWrites {
		addHolderWrites(&out.holderWrites, k, remapWriteMap(wm, f.mutVars, f.refKeys, f.starKeys, sub.mutVars, sub.refKeys, sub.starKeys))
	}
	for k, ret := range outer.holderReturns {
		addHolderReturns(&out.holderReturns, k, remapHolderTaint(ret, f.mutVars, f.refKeys, f.starKeys, sub.mutVars, sub.refKeys, sub.starKeys))
	}
	for k, bs := range outer.addrHolders {
		addBitSetToMap(&out.addrHolders, k, remapMutSet(bs, f.mutVars, sub.mutVars))
	}
	for k, bs := range outer.holderAliases {
		addBitSetToMap(&out.holderAliases, k, remapRefSet(bs, f.refKeys, sub.refKeys))
	}
	return out
}

func (f *funcFlow) adoptIIFEExitState(exit flowState, sub *funcFlow, localDefs map[types.Object]bool, lit *ast.FuncLit, state *flowState, recorded map[types.Object]bool) {
	newNonNil := remapPathSet(exit.nonNil, sub.paths, f.paths, false)
	newKnownNil := remapPathSet(exit.knownNil, sub.paths, f.paths, false)
	if recorded != nil {
		recordMutSet := func(bs bitSet) {
			bs.forEach(func(id pathID) {
				if obj := f.mutVars.objOf(id); obj != nil {
					recorded[obj] = true
				}
			})
		}
		recordMutSet(f.closureMutates[lit])
		recordMutSet(f.closureNonNilWrites[lit])
		for id, obj := range f.paths.objs {
			pid := pathID(id)
			if state.nonNil.has(pid) != newNonNil.has(pid) || state.knownNil.has(pid) != newKnownNil.has(pid) {
				recorded[obj] = true
			}
		}
		for obj := range sub.recordedMut {
			if !localDefs[obj] {
				recorded[obj] = true
			}
		}
	}

	state.nonNil = newNonNil
	state.policyTrusted = remapPathSet(exit.policyTrusted, sub.paths, f.paths, false)
	state.knownNil = newKnownNil
	state.priorNilCheck.union(remapPathSet(exit.priorNilCheck, sub.paths, f.paths, false))
	state.maskedPriorCheck = remapPathSet(exit.maskedPriorCheck, sub.paths, f.paths, false)
	state.errLinks = remapLinkMap(exit.errLinks, sub.paths, f.paths, localDefs, false)
	state.okLinks = remapLinkMap(exit.okLinks, sub.paths, f.paths, localDefs, false)
	state.falseOkLinks = remapLinkMap(exit.falseOkLinks, sub.paths, f.paths, localDefs, false)
	state.provenOkLinks = remapLinkMap(exit.provenOkLinks, sub.paths, f.paths, localDefs, false)
	state.provenFalseOkLinks = remapLinkMap(exit.provenFalseOkLinks, sub.paths, f.paths, localDefs, false)
	state.trueNilLinks = remapLinkMap(exit.trueNilLinks, sub.paths, f.paths, localDefs, false)
	state.falseNilLinks = remapLinkMap(exit.falseNilLinks, sub.paths, f.paths, localDefs, false)

	state.holderMutates = nil
	state.holderNonNilWrites = nil
	state.holderRefs = nil
	state.holderRetRefs = nil
	state.holderStarWrites = nil
	state.holderWrites = nil
	state.holderReturns = nil
	state.addrHolders = nil
	state.holderAliases = nil

	f.adoptIIFEHolders(exit, sub, localDefs, state)
}

func (f *funcFlow) adoptIIFEHolders(exit flowState, sub *funcFlow, localDefs map[types.Object]bool, state *flowState) {
	if len(localDefs) == 0 {
		for k, bs := range exit.holderMutates {
			addBitSetToMap(&state.holderMutates, k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
		for k, bs := range exit.holderNonNilWrites {
			addBitSetToMap(&state.holderNonNilWrites, k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
		for k, bs := range exit.holderRefs {
			addBitSetToMap(&state.holderRefs, k, remapRefSet(bs, sub.refKeys, f.refKeys))
		}
		for k, bs := range exit.holderRetRefs {
			addBitSetToMap(&state.holderRetRefs, k, remapRefSet(bs, sub.refKeys, f.refKeys))
		}
		for k, bs := range exit.holderStarWrites {
			addBitSetToMap(&state.holderStarWrites, k, remapStarSet(bs, sub.starKeys, f.starKeys))
		}
		for k, wm := range exit.holderWrites {
			addHolderWrites(&state.holderWrites, k, remapWriteMap(wm, sub.mutVars, sub.refKeys, sub.starKeys, f.mutVars, f.refKeys, f.starKeys))
		}
		for k, ret := range exit.holderReturns {
			addHolderReturns(&state.holderReturns, k, remapHolderTaint(ret, sub.mutVars, sub.refKeys, sub.starKeys, f.mutVars, f.refKeys, f.starKeys))
		}
		for k, bs := range exit.addrHolders {
			addBitSetToMap(&state.addrHolders, k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
		for k, bs := range exit.holderAliases {
			addBitSetToMap(&state.holderAliases, k, remapRefSet(bs, sub.refKeys, f.refKeys))
		}
		return
	}

	// Step 1: Materialize every alias from a surviving outer key into dropped
	// localDefs keys (transitively, preserving sub-paths capped at
	// maxHolderKeyDepth, surviving outer aliases, and sibling outer links).
	type localAliasItem struct {
		outerDst holderKey
		localKey holderKey
	}
	var aliasWork []localAliasItem
	visitedAlias := make(map[localAliasItem]bool)
	enqueueAlias := func(outerDst, localKey holderKey) {
		item := localAliasItem{
			outerDst: capHolderKey(outerDst),
			localKey: capHolderKey(localKey),
		}
		if item.outerDst.isZero() || item.localKey.isZero() || visitedAlias[item] {
			return
		}
		visitedAlias[item] = true
		aliasWork = append(aliasWork, item)
	}

	var matTaints map[holderKey]holderTaint
	addMatTaint := func(dst holderKey, taint holderTaint) {
		if dst.isZero() || taint.isEmpty() {
			return
		}
		dst = capHolderKey(dst)
		if matTaints == nil {
			matTaints = make(map[holderKey]holderTaint)
		}
		cur := matTaints[dst]
		cur.union(taint)
		matTaints[dst] = cur
	}
	var matAddrs map[holderKey]bitSet
	var matAliases map[holderKey]bitSet
	addMatAlias := func(dst, target holderKey) {
		dst = capHolderKey(dst)
		target = capHolderKey(target)
		if dst.isZero() || target.isZero() || dst == target || localDefs[dst.root] || localDefs[target.root] {
			return
		}
		var bs bitSet
		bs.set(sub.refKeys.internKey(target))
		addBitSetToMap(&matAliases, dst, bs)
	}

	for aliasKey, targets := range exit.holderAliases {
		if localDefs[aliasKey.root] {
			continue
		}
		targets.forEach(func(refID pathID) {
			tk, ok := sub.refKeys.keyOf(refID)
			if !ok || tk.isZero() {
				return
			}
			if localDefs[tk.root] {
				enqueueAlias(aliasKey, tk)
			} else {
				addMatAlias(aliasKey, tk)
			}
		})
	}

	localToOuter := make(map[holderKey]map[holderKey]bool)
	for len(aliasWork) > 0 {
		item := aliasWork[len(aliasWork)-1]
		aliasWork = aliasWork[:len(aliasWork)-1]

		if localToOuter[item.localKey] == nil {
			localToOuter[item.localKey] = make(map[holderKey]bool)
		}
		localToOuter[item.localKey][item.outerDst] = true

		var snap holderSubtree
		collectHolderSubtree(exit, item.localKey, true, true, &snap)
		for suffix, taint := range snap.taints {
			addMatTaint(item.outerDst.join(suffix), taint)
		}
		for suffix, addrs := range snap.addrs {
			addBitSetToMap(&matAddrs, item.outerDst.join(suffix), addrs)
		}

		for ak, bs := range exit.holderAliases {
			switch {
			case ak.isPrefixOf(item.localKey):
				rel := ak.relativeSuffix(item.localKey)
				bs.forEach(func(refID pathID) {
					tk, ok := sub.refKeys.keyOf(refID)
					if !ok || tk.isZero() {
						return
					}
					next := tk.join(rel)
					if localDefs[next.root] {
						enqueueAlias(item.outerDst, next)
					} else {
						addMatAlias(item.outerDst, next)
					}
				})
			case item.localKey.isPrefixOf(ak):
				rel := item.localKey.relativeSuffix(ak)
				subDst := item.outerDst.join(rel)
				bs.forEach(func(refID pathID) {
					tk, ok := sub.refKeys.keyOf(refID)
					if !ok || tk.isZero() {
						return
					}
					tk = capHolderKey(tk)
					if localDefs[tk.root] {
						enqueueAlias(subDst, tk)
					} else {
						addMatAlias(subDst, tk)
					}
				})
			}
		}
	}

	// Preserve sibling alias links between surviving outer keys that reached
	// the same dropped local object (including prefix/sub-field pairs).
	for lk1, outers1 := range localToOuter {
		for a := range outers1 {
			for b := range outers1 {
				if a != b {
					addMatAlias(a, b)
				}
			}
		}
		for lk2, outers2 := range localToOuter {
			if lk1 == lk2 || !lk1.isPrefixOf(lk2) {
				continue
			}
			rel := lk1.relativeSuffix(lk2)
			for o1 := range outers1 {
				o1Sub := o1.join(rel)
				for o2 := range outers2 {
					if o1Sub != o2 {
						addMatAlias(o1Sub, o2)
						addMatAlias(o2, o1Sub)
					}
				}
			}
		}
	}

	// Step 2: Assemble and resolve every surviving outer holder key's taint so
	// no ref/retRef/write/return/addrRef points to a dropped localDefs root.
	outerTaintKeys := make(map[holderKey]bool)
	recordOuterKey := func(k holderKey) {
		if !k.isZero() && !localDefs[k.root] {
			outerTaintKeys[k] = true
		}
	}
	for k := range exit.holderMutates {
		recordOuterKey(k)
	}
	for k := range exit.holderNonNilWrites {
		recordOuterKey(k)
	}
	for k := range exit.holderRefs {
		recordOuterKey(k)
	}
	for k := range exit.holderRetRefs {
		recordOuterKey(k)
	}
	for k := range exit.holderStarWrites {
		recordOuterKey(k)
	}
	for k := range exit.holderWrites {
		recordOuterKey(k)
	}
	for k := range exit.holderReturns {
		recordOuterKey(k)
	}
	for k := range matTaints {
		recordOuterKey(k)
	}

	for k := range outerTaintKeys {
		var raw holderTaint
		if bs, ok := exit.holderMutates[k]; ok {
			raw.mut.union(bs)
		}
		if bs, ok := exit.holderNonNilWrites[k]; ok {
			raw.nonNilWrites.union(bs)
		}
		if bs, ok := exit.holderRefs[k]; ok {
			raw.refs.union(bs)
		}
		if bs, ok := exit.holderRetRefs[k]; ok {
			raw.retRefs.union(bs)
		}
		if bs, ok := exit.holderStarWrites[k]; ok {
			raw.starWrites.union(bs)
		}
		if wm, ok := exit.holderWrites[k]; ok {
			unionWriteMap(&raw.writes, wm)
		}
		if ret, ok := exit.holderReturns[k]; ok {
			r := ret
			unionHolderTaintPtr(&raw.returns, &r)
		}
		if mt, ok := matTaints[k]; ok {
			raw.union(mt)
		}
		resolved := sub.resolveLocalHolderTaint(raw, exit, localDefs, localToOuter, maxReturnTaintDepth, maxWriteTaintDepth)
		if !resolved.isEmpty() {
			state.addHolderTaint(k, remapHolderTaint(resolved, sub.mutVars, sub.refKeys, sub.starKeys, f.mutVars, f.refKeys, f.starKeys))
		}
	}

	for k, bs := range exit.addrHolders {
		if !localDefs[k.root] {
			state.addAddrHolders(k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
	}
	for k, bs := range matAddrs {
		if !localDefs[k.root] {
			state.addAddrHolders(k, remapMutSet(bs, sub.mutVars, f.mutVars))
		}
	}
	for k, bs := range matAliases {
		if !localDefs[k.root] {
			state.addHolderAliases(k, remapRefSet(bs, sub.refKeys, f.refKeys))
		}
	}
}

func forEachReverseOuterKey(localToOuter map[holderKey]map[holderKey]bool, target holderKey, fn func(holderKey)) {
	for lk, outers := range localToOuter {
		switch {
		case lk.isPrefixOf(target):
			rel := lk.relativeSuffix(target)
			for o := range outers {
				fn(o.join(rel))
			}
		case target.isPrefixOf(lk):
			for o := range outers {
				fn(o)
			}
		}
	}
}

func (f *funcFlow) recordStarWriteObj(
	obj types.Object,
	elemType types.Type,
	guaranteedNonNil bool,
	skipObjs map[types.Object]bool,
	mut, nonNilWrites *bitSet,
) bool {
	if obj == nil || obj == unknownAddrVar || skipObjs[obj] || !isFlowTrackedMutObj(obj) || !sameUnderlyingType(obj.Type(), elemType) {
		return false
	}
	id := f.mutVars.internVar(obj)
	if isPointerType(obj.Type()) && guaranteedNonNil {
		if !mut.has(id) {
			nonNilWrites.set(id)
		}
		return true
	}
	mut.set(id)
	return true
}

func holderKeyListsOverlap(a, b []holderKey) bool {
	for _, ka := range a {
		for _, kb := range b {
			if ka.overlaps(kb) {
				return true
			}
		}
	}
	return false
}

func holderKeyListHasPrefix(prefixes, targets []holderKey) bool {
	for _, p := range prefixes {
		for _, t := range targets {
			if p.isPrefixOf(t) {
				return true
			}
		}
	}
	return false
}

func (f *funcFlow) resolveLocalHolderTaint(
	t holderTaint,
	exit flowState,
	localDefs map[types.Object]bool,
	localToOuter map[holderKey]map[holderKey]bool,
	retDepth, writeDepth int,
) holderTaint {
	return f.resolveLocalHolderTaintWithWrites(t, exit, localDefs, localToOuter, nil, retDepth, writeDepth)
}

func (f *funcFlow) resolveLocalHolderTaintWithWrites(
	t holderTaint,
	exit flowState,
	localDefs map[types.Object]bool,
	localToOuter map[holderKey]map[holderKey]bool,
	inheritedWrites closureWriteMap,
	retDepth, writeDepth int,
) holderTaint {
	if t.isEmpty() {
		return holderTaint{}
	}
	var out holderTaint
	var visitedRefs, visitedRetRefs bitSet
	var localStarWrites bitSet
	var refWork, retRefWork []pathID
	var ownWrites closureWriteMap
	matchWrites := cloneWriteMap(inheritedWrites)

	addOrEnqueueRef := func(id pathID) {
		key, ok := f.refKeys.keyOf(id)
		if !ok || key.isZero() {
			return
		}
		if !localDefs[key.root] {
			out.refs.set(id)
			return
		}
		if !visitedRefs.has(id) {
			visitedRefs.set(id)
			refWork = append(refWork, id)
		}
	}
	addOrEnqueueRetRef := func(id pathID) {
		key, ok := f.refKeys.keyOf(id)
		if !ok || key.isZero() {
			return
		}
		if !localDefs[key.root] {
			out.retRefs.set(id)
			return
		}
		if !visitedRetRefs.has(id) {
			visitedRetRefs.set(id)
			retRefWork = append(retRefWork, id)
		}
	}
	addOrRecordStarWrite := func(id pathID) {
		if f.starKeys == nil {
			return
		}
		sk, ok := f.starKeys.keyOf(id)
		if !ok || sk.ref.isZero() {
			return
		}
		if !localDefs[sk.ref.root] {
			out.starWrites.set(id)
			return
		}
		localStarWrites.set(id)
	}
	addReverseOuterRefs := func(dst *bitSet, localTarget holderKey) {
		forEachReverseOuterKey(localToOuter, localTarget, func(k holderKey) {
			dst.set(f.refKeys.internKey(k))
		})
	}

	var absorbDirect func(src holderTaint)
	absorbDirect = func(src holderTaint) {
		out.mut.union(src.mut)
		out.nonNilWrites.union(src.nonNilWrites)
		src.refs.forEach(addOrEnqueueRef)
		src.retRefs.forEach(addOrEnqueueRetRef)
		src.starWrites.forEach(addOrRecordStarWrite)
		if len(src.writes) > 0 {
			if writeDepth <= 0 {
				var cMut, cNNW, cRefs, cRetRefs, cStarWrites bitSet
				collapseWritesInto(&cMut, &cNNW, &cRefs, &cRetRefs, &cStarWrites, src.writes)
				out.mut.union(cMut)
				out.nonNilWrites.union(cNNW)
				cRefs.forEach(addOrEnqueueRef)
				cRetRefs.forEach(addOrEnqueueRetRef)
				cStarWrites.forEach(addOrRecordStarWrite)
			} else {
				unionWriteMap(&ownWrites, src.writes)
				unionWriteMap(&matchWrites, src.writes)
			}
		}
		if src.returns != nil && !src.returns.isEmpty() {
			if retDepth <= 0 {
				flat := flattenReturnsIntoDirect(holderTaint{returns: src.returns})
				absorbDirect(flat)
			} else {
				unionHolderTaintPtr(&out.returns, src.returns)
			}
		}
	}

	absorbDirect(t)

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
				if !ok || key.isZero() {
					continue
				}
				var keyAddrs bitSet
				f.collectMethodValAliasedAddrHolders(exit, key, &keyAddrs)
				out.mut.union(f.withoutUnknownAddr(keyAddrs))

				for _, target := range f.expandAliasedReadTargets(key, exit) {
					if !localDefs[target.root] {
						out.refs.set(f.refKeys.internKey(target))
						continue
					}
					var targetTaint holderTaint
					exit.collectOverlappingHolderTaint(target, &targetTaint)
					absorbDirect(targetTaint)
					addReverseOuterRefs(&out.refs, target)
				}
			}
			for len(retRefWork) > 0 {
				id := retRefWork[len(retRefWork)-1]
				retRefWork = retRefWork[:len(retRefWork)-1]
				key, ok := f.refKeys.keyOf(id)
				if !ok || key.isZero() {
					continue
				}
				for _, target := range f.expandAliasedReadTargets(key, exit) {
					if !localDefs[target.root] {
						out.retRefs.set(f.refKeys.internKey(target))
						continue
					}
					var targetTaint holderTaint
					exit.collectOverlappingHolderTaint(target, &targetTaint)
					if targetTaint.returns != nil && !targetTaint.returns.isEmpty() {
						absorbDirect(*targetTaint.returns)
					}
					targetTaint.refs.forEach(addOrEnqueueRetRef)
					addReverseOuterRefs(&out.retRefs, target)
				}
			}
		}

		if len(matchWrites) == 0 {
			break
		}

		// Snapshot accumulated writes and re-resolve ALL refs/retRefs (including
		// already-visited local refs) against them to a monotone fixpoint before
		// localDefs are dropped so multi-level local write chains (a -> b -> c)
		// resolve completely and deterministically.
		entries := make([]writeEntry, 0, len(matchWrites))
		for wTarget, wt := range matchWrites {
			if wTarget.isZero() || wt.isEmpty() {
				continue
			}
			entries = append(entries, writeEntry{
				target:          wTarget,
				expandedTargets: f.expandAliasedTargets(wTarget, exit),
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
		prevStarWrites := out.starWrites.clone()
		prevLocalStarWrites := localStarWrites.clone()
		prevVisitedRefs := visitedRefs.clone()
		prevVisitedRetRefs := visitedRetRefs.clone()
		prevOwnWrites := cloneWriteMap(ownWrites)
		prevMatchWrites := cloneWriteMap(matchWrites)
		prevReturns := cloneHolderTaintPtr(out.returns)

		var allRefs bitSet
		allRefs.union(visitedRefs)
		allRefs.union(out.refs)
		allRefs.forEach(func(vid pathID) {
			vk, ok := f.refKeys.keyOf(vid)
			if !ok || vk.isZero() {
				return
			}
			readTargets := f.expandAliasedReadTargets(vk, exit)
			for _, e := range entries {
				if !holderKeyListsOverlap(readTargets, e.expandedTargets) {
					continue
				}
				wt := e.wt
				absorbDirect(holderTaint{
					mut:          wt.mut,
					nonNilWrites: wt.nonNilWrites,
					refs:         wt.refs,
					retRefs:      wt.retRefs,
					starWrites:   wt.starWrites,
					writes:       wt.writes,
					returns:      wt.returns,
				})
				if !wt.addrs.isEmpty() && holderKeyListHasPrefix(readTargets, e.expandedTargets) {
					out.mut.union(f.withoutUnknownAddr(wt.addrs))
				}
			}
		})

		var allRetRefs bitSet
		allRetRefs.union(visitedRetRefs)
		allRetRefs.union(out.retRefs)
		allRetRefs.forEach(func(vid pathID) {
			vk, ok := f.refKeys.keyOf(vid)
			if !ok || vk.isZero() {
				return
			}
			readTargets := f.expandAliasedReadTargets(vk, exit)
			for _, e := range entries {
				if !holderKeyListsOverlap(readTargets, e.expandedTargets) {
					continue
				}
				wt := e.wt
				if wt.returns != nil && !wt.returns.isEmpty() {
					absorbDirect(*wt.returns)
				}
				wt.refs.forEach(addOrEnqueueRetRef)
			}
		})

		changed := len(refWork) > 0 || len(retRefWork) > 0 ||
			!out.mut.equal(prevMut) ||
			!out.nonNilWrites.equal(prevNonNil) ||
			!out.refs.equal(prevRefs) ||
			!out.retRefs.equal(prevRetRefs) ||
			!out.starWrites.equal(prevStarWrites) ||
			!localStarWrites.equal(prevLocalStarWrites) ||
			!visitedRefs.equal(prevVisitedRefs) ||
			!visitedRetRefs.equal(prevVisitedRetRefs) ||
			!writeMapsEqual(ownWrites, prevOwnWrites) ||
			!writeMapsEqual(matchWrites, prevMatchWrites) ||
			!holderTaintPtrsEqual(out.returns, prevReturns)
		if !changed {
			break
		}
	}

	if !localStarWrites.isEmpty() && f.starKeys != nil {
		localStarWrites.forEach(func(id pathID) {
			sk, ok := f.starKeys.keyOf(id)
			if !ok || sk.ref.isZero() || sk.elemType == nil {
				return
			}
			var addrs bitSet
			emitOuterStar := func(outerKey holderKey) {
				out.starWrites.set(f.starKeys.internKey(starWriteKey{
					ref:              outerKey,
					elemType:         sk.elemType,
					guaranteedNonNil: sk.guaranteedNonNil,
				}))
			}
			readTargets := f.expandAliasedReadTargets(sk.ref, exit)
			for _, target := range readTargets {
				if !localDefs[target.root] {
					emitOuterStar(target)
					continue
				}
				exit.collectOverlappingAddrHolders(target, &addrs)
				forEachReverseOuterKey(localToOuter, target, emitOuterStar)
			}
			for wTarget, wt := range matchWrites {
				if (wt.addrs.isEmpty() && wt.addrRefs.isEmpty()) || !holderKeyListsOverlap(readTargets, f.expandAliasedTargets(wTarget, exit)) {
					continue
				}
				addrs.union(wt.addrs)
				wt.addrRefs.forEach(func(aid pathID) {
					if ak, ok := f.refKeys.keyOf(aid); ok && !ak.isZero() {
						for _, target := range f.expandAliasedReadTargets(ak, exit) {
							if !localDefs[target.root] {
								emitOuterStar(target)
							} else {
								exit.collectOverlappingAddrHolders(target, &addrs)
							}
						}
					}
				})
			}
			if !exit.reachable || f.hasUnknownAddr(addrs) {
				for _, obj := range f.addrTakenObjs {
					f.recordStarWriteObj(obj, sk.elemType, sk.guaranteedNonNil, localDefs, &out.mut, &out.nonNilWrites)
				}
				return
			}
			addrs.forEach(func(mid pathID) {
				f.recordStarWriteObj(f.mutVars.objOf(mid), sk.elemType, sk.guaranteedNonNil, localDefs, &out.mut, &out.nonNilWrites)
			})
		})
	}

	if writeDepth > 0 && len(ownWrites) > 0 {
		var resolvedWrites closureWriteMap
		for wTarget, wt := range ownWrites {
			if wTarget.isZero() || wt.isEmpty() {
				continue
			}
			var outerTargets []holderKey
			if !localDefs[wTarget.root] {
				outerTargets = append(outerTargets, wTarget)
			} else {
				for _, ot := range f.expandAliasedTargets(wTarget, exit) {
					if !localDefs[ot.root] {
						outerTargets = append(outerTargets, ot)
					}
				}
				for lk, outers := range localToOuter {
					if lk.isPrefixOf(wTarget) {
						rel := lk.relativeSuffix(wTarget)
						for o := range outers {
							outerTargets = append(outerTargets, o.join(rel))
						}
					}
				}
			}
			if len(outerTargets) == 0 {
				continue
			}
			resolvedWT := f.resolveLocalWriteTaint(wt, exit, localDefs, localToOuter, retDepth, writeDepth-1)
			if resolvedWT.isEmpty() {
				continue
			}
			for _, ot := range outerTargets {
				addWriteTaint(&resolvedWrites, ot, resolvedWT)
			}
		}
		out.writes = resolvedWrites
	} else {
		out.writes = nil
	}

	if retDepth > 0 && out.returns != nil && !out.returns.isEmpty() {
		r := f.resolveLocalHolderTaintWithWrites(*out.returns, exit, localDefs, localToOuter, matchWrites, retDepth-1, writeDepth)
		if !r.isEmpty() {
			out.returns = &r
		} else {
			out.returns = nil
		}
	} else {
		out.returns = nil
	}

	out.nonNilWrites.andNot(out.mut)
	return capHolderTaint(out, maxReturnTaintDepth, maxWriteTaintDepth)
}

func (f *funcFlow) resolveLocalWriteTaint(
	wt writeTaint,
	exit flowState,
	localDefs map[types.Object]bool,
	localToOuter map[holderKey]map[holderKey]bool,
	retDepth, writeDepth int,
) writeTaint {
	ct := f.resolveLocalHolderTaint(holderTaint{
		mut:          wt.mut,
		nonNilWrites: wt.nonNilWrites,
		refs:         wt.refs,
		retRefs:      wt.retRefs,
		starWrites:   wt.starWrites,
		writes:       wt.writes,
		returns:      wt.returns,
	}, exit, localDefs, localToOuter, retDepth, writeDepth)
	addrs := wt.addrs.clone()
	var addrRefs bitSet
	wt.addrRefs.forEach(func(id pathID) {
		ak, ok := f.refKeys.keyOf(id)
		if !ok || ak.isZero() {
			return
		}
		if !localDefs[ak.root] {
			addrRefs.set(id)
			return
		}
		for _, target := range f.expandAliasedReadTargets(ak, exit) {
			if !localDefs[target.root] {
				addrRefs.set(f.refKeys.internKey(target))
				continue
			}
			exit.collectOverlappingAddrHolders(target, &addrs)
			forEachReverseOuterKey(localToOuter, target, func(k holderKey) {
				addrRefs.set(f.refKeys.internKey(k))
			})
		}
	})
	return writeTaint{
		mut:          ct.mut,
		nonNilWrites: ct.nonNilWrites,
		refs:         ct.refs,
		retRefs:      ct.retRefs,
		starWrites:   ct.starWrites,
		writes:       ct.writes,
		returns:      ct.returns,
		addrs:        addrs,
		addrRefs:     addrRefs,
	}
}
