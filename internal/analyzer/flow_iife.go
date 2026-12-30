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
	childKills            *enclosingKillSummary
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
		if id, ok := n.(*ast.Ident); ok {
			if defObj := f.info.Defs[id]; defObj != nil {
				localDefs[defObj] = true
			}
		}
		return true
	})

	sub := f.newChildFuncFlow()
	sub.funcType = lit.Type
	sub.suppressAllNoLint = f.suppressAllNoLint ||
		(!f.cfg.DisableNoLint && f.pass != nil && f.noLint != nil && f.noLint.hasFunc(f.pass.Fset, lit))
	for _, obj := range f.addrTakenObjs {
		sub.recordAddrTakenObj(obj)
	}
	for obj := range f.addrTakenAnySet {
		sub.recordAddrTakenAnyObj(obj)
	}
	for obj := range f.closureWrittenSet {
		sub.recordClosureWrittenObj(obj)
	}
	for obj := range f.closureMayNilSet {
		sub.recordClosureMayNilObj(obj)
	}
	for obj := range f.enclosingMutatedObjs {
		sub.recordEnclosingMutatedObj(obj)
		sub.recordMutatedOrAddrTakenObj(obj)
	}
	for obj := range f.mutatedOrAddrTakenObjs {
		sub.recordMutatedOrAddrTakenObj(obj)
	}
	if f.isFuncLit {
		sub.isFuncLit = true
		sub.recordFuncTypeDefs(lit.Type)
		if sub.funcSigDefs == nil {
			sub.funcSigDefs = make(map[types.Object]bool, len(f.localDefs)+len(f.funcSigDefs))
		}
		for obj := range f.localDefs {
			sub.funcSigDefs[obj] = true
		}
		for obj := range f.funcSigDefs {
			sub.funcSigDefs[obj] = true
		}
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
	for _, ds := range sub.deferStmts {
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
	for i := range f.paths.len() {
		sub.paths.remapPath(f.paths, pathID(i), true)
	}
	for _, cp := range f.containers.paths {
		sub.containers.intern(cp)
	}
	if f.cMeta != nil && sub.cMeta != nil {
		for fld := range f.cMeta.addrTakenFields {
			sub.cMeta.addrTakenFields[fld] = true
		}
		for obj := range f.cMeta.elemAddrTakenRoot {
			sub.cMeta.elemAddrTakenRoot[obj] = true
		}
		for obj := range f.cMeta.elementAliased {
			sub.cMeta.elementAliased[obj] = true
		}
		for obj := range f.cMeta.escapedContainers {
			sub.cMeta.escapedContainers[obj] = true
		}
		for obj := range f.cMeta.nonFreshLocal {
			sub.cMeta.nonFreshLocal[obj] = true
		}
		for obj := range f.cMeta.phase0FreshLocal {
			if !localDefs[obj] {
				sub.cMeta.phase0FreshLocal[obj] = true
			}
		}
		for dstID, ancSet := range f.cMeta.backingAncestors {
			dstP := f.containers.pathOf(dstID)
			if dstP.root == nil {
				continue
			}
			subDst := sub.containers.intern(dstP)
			cur := sub.cMeta.backingAncestors[subDst]
			ancSet.forEach(func(srcID pathID) {
				srcP := f.containers.pathOf(srcID)
				if srcP.root != nil {
					cur.set(sub.containers.intern(srcP))
				}
			})
			sub.cMeta.backingAncestors[subDst] = cur
		}
	}
	sub.buildPkgAndAddrTakenKnownNilTargets()
	for obj := range f.escapedBoolObjs {
		if sub.escapedBoolObjs == nil {
			sub.escapedBoolObjs = make(map[types.Object]bool, len(f.escapedBoolObjs))
		}
		sub.escapedBoolObjs[obj] = true
	}
	var childKills *enclosingKillSummary
	if sub.needsFlowInsensitiveSummary() {
		parentKills := f.enclosingForChildren
		if parentKills == nil && (len(f.addrTakenObjs) > 0 || !f.mayFlowTaint.isEmpty()) {
			parentKills = &enclosingKillSummary{
				mutVars:       f.mutVars,
				refKeys:       f.refKeys,
				starKeys:      f.starKeys,
				addrTakenObjs: f.addrTakenObjs,
				holderState:   f.mayFlowTaint.holderState,
			}
		}
		sub.mayFlowTaint, childKills = sub.computeFlowInsensitiveHolders(lit.Body, parentKills)
		if len(sub.directFuncLits) == 0 {
			childKills = nil
		}
		sub.enclosingForChildren = childKills
		for _, sw := range sub.taggedSwitches {
			sub.prescanSwitchTagMutations(sw)
		}
	}

	g := cfg.New(lit.Body, func(call *ast.CallExpr) bool {
		return mayReturn(sub.info, call)
	})
	var rpo []*cfg.Block
	if g != nil && len(g.Blocks) > 0 {
		rpo = sub.computeRPO(g)
		sub.buildRangeOverFuncBlocks(g)
		if !sub.hasNilCheck.isEmpty() || sub.hasPtrCompare || len(sub.directFuncLits) > 0 {
			sub.preds = sub.buildPredecessors(g, rpo)
			sub.buildLoopReassigned(g, rpo)
		}
	}
	entry := &iifeCacheEntry{
		sub:                   sub,
		g:                     g,
		rpo:                   rpo,
		localDefs:             localDefs,
		deferStmts:            sub.deferStmts,
		mayRecoverDefers:      mayRecoverDefers,
		explicitRecoverDefers: explicitRecoverDefers,
		childKills:            childKills,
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

func computeIIFEDeferPlan(entry *iifeCacheEntry, inStates []flowState, hardOnly bool) *iifeDeferPlan {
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
	planEC := &evalCtx{hardOnly: hardOnly}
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
			outEdges := sub.transferBlock(blk, inStates[blk.Index], planEC)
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

func (f *funcFlow) applyDirectIIFE(call *ast.CallExpr, lit *ast.FuncLit, state *flowState, ec *evalCtx, recorded map[types.Object]bool) bool {
	return f.applyDirectIIFEWithArgState(call, lit, state, *state, false, ec, recorded)
}

func (f *funcFlow) applyDirectIIFEWithArgState(call *ast.CallExpr, lit *ast.FuncLit, state *flowState, argState flowState, isDefer bool, ec *evalCtx, recorded map[types.Object]bool) bool {
	entry := f.getIIFEEntry(lit)
	if entry == nil || entry.g == nil || len(entry.rpo) == 0 {
		return false
	}
	sub := entry.sub
	hardOnly := ec != nil && ec.hardOnly
	var subRecordedMut map[types.Object]bool
	if recorded != nil || (ec != nil && (ec.phase1Killed != nil || ec.recordedMut != nil)) {
		subRecordedMut = make(map[types.Object]bool)
	}
	subEntry := f.remapStateToSub(*state, sub)
	if hardOnly {
		subEntry = subEntry.hardProjection()
	}
	f.bindIIFEParams(call, lit, argState, sub, &subEntry, hardOnly, isDefer)
	sub.seedNamedResultKnownNil(lit.Type, &subEntry)

	var inStates1a, inStates []flowState
	var phase1a *phase1aFeasibility
	if hardOnly {
		inStates, phase1a = sub.solvePhase1a(entry.g, entry.rpo, subEntry)
	} else {
		inStates1a, inStates, phase1a = sub.solveFixpoint(entry.g, entry.rpo, subEntry)
	}

	// Emit diagnostics for direct synchronous IIFEs inline using the converged
	// call-site-seeded state (per F1-19 and [R-CLOSURE]) so guarded captures
	// and post-report deduplication flow seamlessly into and out of the IIFE.
	if ec != nil && ec.emit && ec.emitter != nil {
		if sub.suppressAllNoLint {
			ec.emitter.markHandledIIFE(lit, false)
		} else {
			subEmitEC := &evalCtx{emit: true, emitter: ec.emitter, phase1a: phase1a}
			for _, blk := range entry.rpo {
				in := inStates[blk.Index]
				if !in.reachable {
					continue
				}
				_ = sub.transferBlock(blk, in, subEmitEC)
			}
			ec.emitter.markHandledIIFE(lit, true)
			if sub.canInlineIIFE() {
				for _, child := range sub.directFuncLits {
					if sub.syncIIFELits[child] {
						if _, seen := ec.emitter.handledIIFEs[child]; !seen {
							ec.emitter.markHandledIIFE(child, false)
						}
					}
				}
			}
			ec.emitter.recordChildKills(sub.directFuncLits, entry.childKills)
			if len(sub.directFuncLits) > 0 {
				if childEntries := sub.collectNonIIFEClosureSeeds(lit.Body, entry.g, entry.rpo, inStates1a, inStates, phase1a); len(childEntries) > 0 {
					ec.emitter.recordChildEntries(childEntries)
				}
			}
		}
	}

	hasMayRecover := len(entry.mayRecoverDefers) > 0
	hasExplicitRecover := len(entry.explicitRecoverDefers) > 0
	var mayRecoverIn, explicitRecoverIn []bool
	if hasMayRecover || hasExplicitRecover {
		mayRecoverIn, explicitRecoverIn = computeIIFERecoverActive(entry, inStates)
	}

	deferPlan := computeIIFEDeferPlan(entry, inStates, hardOnly)
	var uncondDefers, uncondPanicDefers bitSet
	hasExitMust, hasPanicMust := false, false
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
	recordPanicMust := func(must bitSet) {
		if deferPlan == nil {
			return
		}
		if !hasPanicMust {
			uncondPanicDefers = must.clone()
			hasPanicMust = true
		} else {
			uncondPanicDefers.intersect(must)
		}
	}

	outerPanicHook := func(flowState) {}
	hasOuterPanicHook := ec != nil && ec.onIIFEUnrecoveredPanic != nil
	if hasOuterPanicHook {
		outerPanicHook = ec.onIIFEUnrecoveredPanic
	}
	var exit, unrecoveredPanicExit flowState
	onPanic := func(ps flowState, mayActive bool, curMust bitSet) {
		if !ps.reachable {
			return
		}
		if mayActive {
			exit = meetFlowState(exit, ps)
			recordExitMust(curMust)
		}
		// A mayActive defer only *may* recover (e.g., cross-package cleanup
		// `defer other.Flush()`, conditional `if c { defer func() { _ = recover() }() }`,
		// or a recovering defer that conditionally re-panics). Whenever an
		// enclosing IIFE has a panic hook, also propagate the unrecovered
		// unwind state so outer recovery paths cannot silently skip it.
		if hasOuterPanicHook {
			unrecoveredPanicExit = meetFlowState(unrecoveredPanicExit, ps)
			recordPanicMust(curMust)
		}
	}
	collectPanicExits := hasMayRecover || hasOuterPanicHook
	walkBlocks := hasExplicitRecover || (collectPanicExits && len(sub.syncIIFELits) > 0)
	subEC := &evalCtx{
		hardOnly:         hardOnly,
		trackPanicDerefs: hasExplicitRecover,
		recordedMut:      subRecordedMut,
	}

	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		if walkBlocks {
			var blockMustIn bitSet
			if deferPlan != nil {
				blockMustIn = deferPlan.mustIn[blk.Index]
			}
			var mayIn, explIn bool
			if mayRecoverIn != nil {
				mayIn = mayRecoverIn[blk.Index]
				explIn = explicitRecoverIn[blk.Index]
			}
			endState, mayActive, curMust := sub.collectIIFEBlockExits(
				blk,
				inStates[blk.Index],
				mayIn,
				explIn,
				entry,
				deferPlan,
				blockMustIn,
				recordExitMust,
				&exit,
				onPanic,
				subEC,
			)
			if len(blk.Succs) == 0 && endState.reachable {
				if blk.Return() != nil {
					exit = meetFlowState(exit, endState)
					recordExitMust(curMust)
				} else if sub.isRecoverablePanicBlock(blk) {
					sub.applyBlockRangeOverFuncExits(blk, &endState, subEC)
					onPanic(endState, mayActive, curMust)
				}
			}
			continue
		}
		if len(blk.Succs) != 0 {
			continue
		}
		if blk.Return() != nil {
			endState := sub.transferBlockEnd(blk, inStates[blk.Index], subEC)
			if endState.reachable {
				exit = meetFlowState(exit, endState)
				if deferPlan != nil {
					recordExitMust(deferPlan.mustOut[blk.Index])
				}
			}
			continue
		}
		if collectPanicExits && sub.isRecoverablePanicBlock(blk) {
			mayActive := hasMayRecover && (mayRecoverIn[blk.Index] || blockHasRecoverDefer(blk, entry.mayRecoverDefers))
			if mayActive || hasOuterPanicHook {
				endState := sub.transferBlockEnd(blk, inStates[blk.Index], subEC)
				if endState.reachable {
					sub.applyBlockRangeOverFuncExits(blk, &endState, subEC)
					var must bitSet
					if deferPlan != nil {
						must = deferPlan.mustOut[blk.Index]
					}
					onPanic(endState, mayActive, must)
				}
			}
		}
	}
	if unrecoveredPanicExit.reachable && hasOuterPanicHook && deferPlan != nil {
		var deferPanic flowState
		panicDeferEC := &evalCtx{
			hardOnly: hardOnly,
			onIIFEUnrecoveredPanic: func(ps flowState) {
				deferPanic = meetFlowState(deferPanic, ps)
			},
		}
		sub.applyIIFEDefers(entry, inStates, deferPlan, uncondPanicDefers, &unrecoveredPanicExit, panicDeferEC, nil)
		if deferPanic.reachable {
			unrecoveredPanicExit = meetFlowState(unrecoveredPanicExit, deferPanic)
		}
	}
	if exit.reachable && deferPlan != nil {
		exitDeferEC := &evalCtx{
			hardOnly:    hardOnly,
			recordedMut: subRecordedMut,
		}
		if hasOuterPanicHook {
			exitDeferEC.onIIFEUnrecoveredPanic = func(ps flowState) {
				unrecoveredPanicExit = meetFlowState(unrecoveredPanicExit, ps)
			}
		}
		sub.applyIIFEDefers(entry, inStates, deferPlan, uncondDefers, &exit, exitDeferEC, subRecordedMut)
	}
	if unrecoveredPanicExit.reachable && hasOuterPanicHook {
		projected := f.projectIIFEState(unrecoveredPanicExit, sub, entry.localDefs, state.priorNilCheck)
		projected.reachable = true
		outerPanicHook(projected)
	}
	if !exit.reachable {
		*state = flowState{}
		return true
	}
	f.adoptIIFEExitState(exit, sub, entry.localDefs, lit, state, ec, subRecordedMut, recorded)
	return true
}

func (f *funcFlow) applyIIFEDefers(
	entry *iifeCacheEntry,
	inStates []flowState,
	plan *iifeDeferPlan,
	uncondDefers bitSet,
	exit *flowState,
	ec *evalCtx,
	recorded map[types.Object]bool,
) {
	if ec == nil {
		ec = &evalCtx{}
	}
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
		if dc == nil {
			continue
		}
		hasLaterRecover := false
		for e := range k {
			if e != a && reachable[e] && canReach[e].has(pathID(a)) && entry.mayRecoverDefers[entry.deferStmts[e]] {
				hasLaterRecover = true
				break
			}
		}
		isUncond := uncondDefers.has(pathID(a))
		isMultiExec := plan.multiLoc[a] || canReach[a].has(pathID(a))

		if lit, ok := unwrapParen(dc.Fun).(*ast.FuncLit); ok &&
			(!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) &&
			f.canInlineIIFE() {
			argState := f.computeIIFEDeferArgState(entry, inStates, plan, a, ds, dc, *exit, ec != nil && ec.hardOnly)
			if isUncond && !isMultiExec && !hasLaterRecover {
				// Deferred FuncLits inside an IIFE are non-IIFE defer closures
				// analyzed independently by run(); evaluate with emit=false here.
				deferRunEC := &evalCtx{
					hardOnly:               ec != nil && ec.hardOnly,
					recordedMut:            ec.recordedMut,
					onIIFEUnrecoveredPanic: ec.onIIFEUnrecoveredPanic,
				}
				if f.applyDirectIIFEWithArgState(dc, lit, exit, argState, true, deferRunEC, recorded) {
					continue
				}
			} else {
				var innerPanic flowState
				deferRunEC := &evalCtx{
					hardOnly:    ec != nil && ec.hardOnly,
					recordedMut: ec.recordedMut,
					onIIFEUnrecoveredPanic: func(ps flowState) {
						innerPanic = meetFlowState(innerPanic, ps)
						if ec.onIIFEUnrecoveredPanic != nil {
							ec.onIIFEUnrecoveredPanic(ps)
						}
					},
				}
				post := exit.clone()
				if f.applyDirectIIFEWithArgState(dc, lit, &post, argState, true, deferRunEC, recorded) {
					if post.reachable && isMultiExec {
						post2 := post.clone()
						if f.applyDirectIIFEWithArgState(dc, lit, &post2, argState, true, deferRunEC, recorded) && post2.reachable {
							post = meetFlowState(post, post2)
						}
					}
					if isUncond && !hasLaterRecover {
						*exit = post
					} else {
						if post.reachable {
							*exit = meetFlowState(*exit, post)
						}
						if hasLaterRecover && innerPanic.reachable {
							*exit = meetFlowState(*exit, innerPanic)
						}
					}
					continue
				}
			}
		}

		var deferCallEC evalCtx
		if ec != nil {
			deferCallEC = *ec
		}
		deferCallEC.curCall = dc
		post := exit.clone()
		if !isRealCall(f.info, dc) {
			prePost := post.clone()
			f.propagateCopyTaint(dc, &post)
			f.applyBuiltinDeleteOrClear(dc, &post, &deferCallEC)
			f.applyBuiltinCopy(dc, &post, &deferCallEC)
			f.applyNonFreshAppendToOtherContainers(dc, prePost, &post, &deferCallEC)
			if isRecoverablePanicCall(f.info, dc) {
				if deferCallEC.onIIFEUnrecoveredPanic != nil {
					deferCallEC.onIIFEUnrecoveredPanic(prePost)
				}
				if !hasLaterRecover {
					post = flowState{}
				}
			}
		} else if isUnrecoverableTerminatorCall(f.info, dc) {
			post = flowState{}
		} else {
			prePost := post.clone()
			f.applyCallEffects(dc, &post, &deferCallEC, recorded)
			if f.mayFlowTaint.reachable {
				f.applyInvokedTaint(f.callTaint(dc, f.mayFlowTaint), &post, &deferCallEC, recorded)
			}
			if isRecoverablePanicCall(f.info, dc) {
				if deferCallEC.onIIFEUnrecoveredPanic != nil {
					deferCallEC.onIIFEUnrecoveredPanic(prePost)
				}
				if !hasLaterRecover {
					post = flowState{}
				}
			}
		}
		if isUncond && !hasLaterRecover {
			*exit = post
		} else if post.reachable {
			*exit = meetFlowState(*exit, post)
		}
	}
}

func (f *funcFlow) computeIIFEDeferArgState(
	entry *iifeCacheEntry,
	inStates []flowState,
	plan *iifeDeferPlan,
	deferIdx int,
	ds *ast.DeferStmt,
	dc *ast.CallExpr,
	exit flowState,
	hardOnly bool,
) flowState {
	if len(dc.Args) == 0 {
		return exit
	}
	evalSite := func(blk *cfg.Block, nodeIdx int) flowState {
		regEC := &evalCtx{hardOnly: hardOnly}
		regState := f.transferBlockPrefix(blk, inStates[blk.Index], nodeIdx, regEC)
		if !regState.reachable {
			return flowState{}
		}
		argMask := f.evalCallCalleeAndArgs(dc, dc.Args, &regState, regEC, nil)
		out := regState.clone()
		f.applyPhasedArgMask(&out, argMask)
		return out
	}
	if !plan.multiLoc[deferIdx] && plan.deferBlock[deferIdx] >= 0 {
		blk := entry.g.Blocks[plan.deferBlock[deferIdx]]
		if siteState := evalSite(blk, plan.deferNodeIdx[deferIdx]); siteState.reachable {
			siteState.holderState = siteState.union(exit.holderState)
			return siteState
		}
		return exit
	}
	var met flowState
	for _, blk := range entry.rpo {
		if !inStates[blk.Index].reachable {
			continue
		}
		for i, node := range blk.Nodes {
			if node == ds {
				if siteState := evalSite(blk, i); siteState.reachable {
					met = meetFlowState(met, siteState)
				}
			}
		}
	}
	if met.reachable {
		met.holderState = met.union(exit.holderState)
		return met
	}
	return exit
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
	onPanic func(flowState, bool, bitSet),
	ec *evalCtx,
) (flowState, bool, bitSet) {
	ec.curBlock = blk
	ec.curNodeIdx = -1
	cur := in.clone()
	curMust := mustIn.clone()
	mergePanicExit := func(ps flowState) {
		if !ps.reachable {
			return
		}
		f.applyBlockRangeOverFuncExits(blk, &ps, ec)
		if ps.reachable {
			*exit = meetFlowState(*exit, ps)
			recordExitMust(curMust)
		}
	}
	if onPanic != nil {
		prevHook := ec.onIIFEUnrecoveredPanic
		ec.onIIFEUnrecoveredPanic = func(ps flowState) {
			f.applyBlockRangeOverFuncExits(blk, &ps, ec)
			onPanic(ps, mayActive, curMust)
		}
		defer func() {
			ec.onIIFEUnrecoveredPanic = prevHook
		}()
	}

	var preEntry flowState
	if explActive {
		preEntry = cur.clone()
		ec.sawUnguardedDeref = false
	}
	startIdx := f.applyBlockEntry(blk, &cur, ec)
	if explActive {
		rangeFuncCanPanic := (blk.Kind == cfg.KindRangeLoop || blk.Kind == cfg.KindRangeDone) &&
			f.blockEntryIsRangeOverFunc(blk)
		if ec.sawUnguardedDeref || rangeFuncCanPanic || f.blockEntryMayPanic(blk, preEntry) {
			mergePanicExit(preEntry)
			if rangeFuncCanPanic && cur.reachable {
				mergePanicExit(cur)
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
		ec.curNodeIdx = i
		var pre flowState
		if explActive {
			pre = cur.clone()
			ec.sawUnguardedDeref = false
		}
		if i < endIdx {
			cur = f.transferNode(n, cur, ec)
		} else {
			_ = f.dispatchEdges(blk, branchKind, cur, ec)
		}
		if explActive {
			hasCall := f.nodeHasPanickingCall(n)
			switchComparePanic := branchKind == branchSwitch && i == endIdx && f.switchCaseCompareMayPanic(blk, n)
			if ec.sawUnguardedDeref || hasCall || switchComparePanic || f.nodeMayPanic(n) {
				mergePanicExit(pre)
				if hasCall {
					panicKill := pre.clone()
					f.applyNodePanicCallKills(n, &panicKill, ec)
					if panicKill.reachable {
						mergePanicExit(panicKill)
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
	if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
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
	tc := f.typeCaches
	if tc == nil {
		tc = &flowTypeCaches{
			closure:     make(map[types.Type]bool),
			addr:        make(map[types.Type]bool),
			mutableAddr: make(map[types.Type]bool),
		}
		f.typeCaches = tc
	}
	if !tc.pkgFuncBuilt {
		tc.pkgFuncBuilt = true
		if tc.pkgFuncRecovers == nil {
			tc.pkgFuncRecovers = make(map[*types.Func]bool)
		}
		for _, file := range f.pass.Files {
			for _, decl := range file.Decls {
				fd, ok := decl.(*ast.FuncDecl)
				if !ok || fd.Name == nil || fd.Body == nil {
					continue
				}
				if obj, ok := f.info.Defs[fd.Name].(*types.Func); ok {
					tc.pkgFuncRecovers[obj.Origin()] = blockCallsRecover(f.info, fd.Body)
				}
			}
		}
	}
	recovers, ok := tc.pkgFuncRecovers[origin]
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
	if f == nil || f.info == nil || call == nil || !isRealCall(f.info, call) {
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
// thrown by the IIFE. Per the Go spec, builtins (including direct defer
// recover()) cannot recover, deferred FuncLits can recover only when their own
// body calls builtin recover(), same-package concrete functions/methods without
// a direct builtin recover() call cannot recover caller panics, context cancel
// functions and concrete stdlib cleanup functions/methods do not recover caller
// panics, and local func-typed variables whose visible assignments are all
// provably non-recovering do not recover. Interface methods (including stdlib
// interfaces like io.Closer.Close) and unknown/user functions/methods are
// treated conservatively as potentially recovering.
func (f *funcFlow) deferCallMayRecover(call *ast.CallExpr) bool {
	if f == nil || f.info == nil || call == nil || !isRealCall(f.info, call) {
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

func (f *funcFlow) bindIIFEParams(call *ast.CallExpr, lit *ast.FuncLit, outerState flowState, sub *funcFlow, subEntry *flowState, hardOnly, isDefer bool) {
	if lit.Type == nil || lit.Type.Params == nil || len(call.Args) == 0 {
		return
	}
	var params []types.Object
	var isVariadic bool
	paramSet := make(map[types.Object]bool)
	for _, field := range lit.Type.Params.List {
		if _, ok := field.Type.(*ast.Ellipsis); ok {
			isVariadic = true
		}
		for _, name := range field.Names {
			if name.Name == "_" {
				params = append(params, nil)
				continue
			}
			obj := f.info.Defs[name]
			params = append(params, obj)
			if obj != nil {
				paramSet[obj] = true
			}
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
		if !hardOnly {
			if fwdCall, ok := unwrapParen(call.Args[0]).(*ast.CallExpr); ok {
				isAsType := len(params) == 2 && isErrorsAsTypeCall(f.info, fwdCall)
				tuple, okT := f.info.TypeOf(fwdCall).(*types.Tuple)
				isErrCall := !isAsType && okT && tuple.Len() == len(params) && implementsError(tuple.At(tuple.Len()-1).Type())
				if !isDefer && !isVariadic {
					if isAsType {
						sub.linkOkTargetObjs(params[0], params[1], subEntry)
					} else {
						sub.linkErrorReturnObjs(params, fwdCall, subEntry)
					}
				}
				for idx, pObj := range params {
					if pObj == nil {
						continue
					}
					paramPID, okP := sub.paths.lookupVar(pObj)
					if !okP {
						continue
					}
					isNN := subEntry.nonNil.has(paramPID)
					kind := OriginCallResult
					nilEv := false
					var okComp types.Object
					if isAsType && idx == 0 {
						nilEv = !isNN
						if !isDefer {
							okComp = params[1]
						}
					} else if isErrCall && idx < len(params)-1 {
						kind = OriginErrorReturnCall
						nilEv = !isNN
					}
					subEntry.setPathPolicy(paramPID, pathPolicyState{
						slot: makeSlotFromToken(OriginToken{
							Kind:       kind,
							Depth:      ExportedDepthInf,
							LocalNilEv: nilEv,
							AssignPos:  pObj.Pos(),
						}, isNN),
						hasSlot:          true,
						exportedDepth:    ExportedDepthInf,
						hasExportedDepth: true,
						defPos:           pObj.Pos(),
						okCompanion:      okComp,
					})
				}
			}
		}
		return
	}
	type boolCompanionTarget struct {
		paramObj types.Object
		negated  bool
	}
	var ptrArgParams map[pathID][]pathID
	var errCompanionParams map[types.Object][]types.Object
	var boolCompanionParams map[types.Object][]boolCompanionTarget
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
		if pObj == nil {
			continue
		}
		if pVar, okV := pObj.(*types.Var); okV && isContainerType(pVar.Type()) {
			if dstCID, okD := sub.containers.lookup(bareVarPath(pVar)); okD {
				if srcP, st := decomposePath(f.info, arg); st == pathOK {
					if srcCID, okS := f.containers.lookup(srcP); okS {
						subEntry.setContainerFact(dstCID, f.getContainerFact(outerState, srcCID).clone())
					} else {
						subEntry.setContainerFact(dstCID, f.evalContainerExprFact(arg, outerState, hardOnly))
					}
				} else {
					subEntry.setContainerFact(dstCID, f.evalContainerExprFact(arg, outerState, hardOnly))
				}
			}
		}
		if paramPID, ok := sub.paths.lookupVar(pObj); ok {
			if f.isGuaranteedNonNilExpr(arg) {
				subEntry.setProvenNonNil(paramPID)
			} else if isNilExpr(f.info, arg) {
				subEntry.knownNil.set(paramPID)
			} else if srcPath, st := resolveTrackedPath(f.info, arg); st == pathOK {
				srcPID, found := f.paths.lookupPath(srcPath)
				srcHard := found && outerState.isHardProvenNonNil(srcPID)
				srcNonNil := found && outerState.nonNil.has(srcPID)
				srcKnownNil := found && outerState.knownNil.has(srcPID)
				elemHard, elemSoft := f.containerProvesElemNonNil(srcPath, outerState, hardOnly)
				elemZeroNil := f.containerElemKnownZeroNil(srcPath, outerState)
				if srcHard || elemHard {
					subEntry.setProvenNonNil(paramPID)
				} else if !hardOnly && (srcNonNil || elemSoft) && !srcKnownNil {
					if !elemSoft && found && outerState.defaultOnlyTrusted.has(srcPID) {
						subEntry.setDefaultOnlyTrustedNonNil(paramPID)
					} else {
						subEntry.setPolicyTrustedNonNil(paramPID)
					}
				} else if srcKnownNil || (!srcNonNil && elemZeroNil) {
					subEntry.knownNil.set(paramPID)
				}
				if found {
					if !hardOnly {
						if outerState.postReportNonNil.has(srcPID) {
							subEntry.postReportNonNil.set(paramPID)
						}
						if outerState.priorNilCheck.has(srcPID) || outerState.transferredPriorCheck.has(srcPID) {
							subEntry.transferredPriorCheck.set(paramPID)
						}
					}
					if !isDefer {
						if ptrArgParams == nil {
							ptrArgParams = make(map[pathID][]pathID)
						}
						ptrArgParams[srcPID] = append(ptrArgParams[srcPID], paramPID)
					}
				}
			} else if idx, isIdx := unwrapParen(arg).(*ast.IndexExpr); isIdx && !isMapType(f.info.TypeOf(idx.X)) {
				fact := f.evalContainerExprFact(idx.X, outerState, hardOnly)
				if fact.allElemsHard {
					subEntry.setProvenNonNil(paramPID)
				} else if !hardOnly && fact.allElemsSoft {
					subEntry.setPolicyTrustedNonNil(paramPID)
				} else if fact.knownZeroInit && fact.initConst.isEmpty() && fact.softInitConst.isEmpty() {
					subEntry.knownNil.set(paramPID)
				}
			} else if nsID, _, okNS := f.nonStable.lookup(f.info, f.fset(), arg); okNS && outerState.nonStableLitNil.has(nsID) {
				subEntry.knownNil.set(paramPID)
			}
			if !hardOnly {
				argPS := f.evalExprPolicy(arg, pObj.Pos(), outerState, nil, subEntry.nonNil.has(paramPID))
				subEntry.setPathPolicy(paramPID, argPS)
			}
		}
		// Deferred call parameters bind registration-time values, not
		// registration-time companion links, because companion variables
		// (ok, err, etc.) may be reassigned before the defer executes.
		if isDefer {
			continue
		}
		if !hardOnly {
			if id := baseIdentOf(arg); id != nil && id.Name != "_" {
				if argObj := f.info.ObjectOf(id); argObj != nil && !paramSet[argObj] &&
					(!outerState.errLinks[argObj].isEmpty() || !outerState.errNotNilLinks[argObj].isEmpty() ||
						!outerState.defaultErrLinks[argObj].isEmpty() || !outerState.defaultErrNotNilLinks[argObj].isEmpty()) {
					if errCompanionParams == nil {
						errCompanionParams = make(map[types.Object][]types.Object)
					}
					errCompanionParams[argObj] = append(errCompanionParams[argObj], pObj)
				}
			}
		}
		if isBoolType(pObj.Type()) {
			inner, negated := peelBoolNegation(f.info, arg)
			if id := baseIdentOf(inner); id != nil && id.Name != "_" {
				if argObj := f.info.ObjectOf(id); argObj != nil && !paramSet[argObj] && isBoolType(argObj.Type()) {
					if boolCompanionParams == nil {
						boolCompanionParams = make(map[types.Object][]boolCompanionTarget)
					}
					boolCompanionParams[argObj] = append(boolCompanionParams[argObj], boolCompanionTarget{
						paramObj: pObj,
						negated:  negated,
					})
				}
			}
		}
	}
	if isDefer || (len(ptrArgParams) == 0 && len(errCompanionParams) == 0 && len(boolCompanionParams) == 0) {
		return
	}
	collectTargets := func(bs bitSet) (paramTargets, allTargets bitSet) {
		bs.forEach(func(srcPID pathID) {
			if mapped, ok := ptrArgParams[srcPID]; ok {
				for _, paramPID := range mapped {
					paramTargets.set(paramPID)
					allTargets.set(paramPID)
				}
			}
			if subPID, ok := sub.paths.remapPath(f.paths, srcPID, false); ok {
				allTargets.set(subPID)
			}
		})
		return paramTargets, allTargets
	}
	forwardBoolLinks := func(src map[types.Object]bitSet, dst, invDst *map[types.Object]bitSet) {
		for keyObj, bs := range src {
			if paramSet[keyObj] {
				continue
			}
			paramTargets, allTargets := collectTargets(bs)
			if !paramTargets.isEmpty() {
				addBitSetToMap(dst, keyObj, paramTargets)
			}
			if !allTargets.isEmpty() {
				for _, bt := range boolCompanionParams[keyObj] {
					if bt.negated {
						addBitSetToMap(invDst, bt.paramObj, allTargets)
					} else {
						addBitSetToMap(dst, bt.paramObj, allTargets)
					}
				}
			}
		}
	}
	outerPairs := outerState.boolLinkPairs()
	subPairs := subEntry.boolLinkPairs()
	for i, op := range outerPairs {
		if hardOnly && !op.hard {
			continue
		}
		forwardBoolLinks(*op.pos, subPairs[i].pos, subPairs[i].neg)
		forwardBoolLinks(*op.neg, subPairs[i].neg, subPairs[i].pos)
	}
	if !hardOnly {
		forwardErrLinks := func(src map[types.Object]bitSet, dst *map[types.Object]bitSet) {
			for keyObj, bs := range src {
				if paramSet[keyObj] {
					continue
				}
				paramTargets, allTargets := collectTargets(bs)
				if !paramTargets.isEmpty() {
					addBitSetToMap(dst, keyObj, paramTargets)
				}
				if !allTargets.isEmpty() {
					for _, errParam := range errCompanionParams[keyObj] {
						addBitSetToMap(dst, errParam, allTargets)
					}
				}
			}
		}
		forwardErrLinks(outerState.errLinks, &subEntry.errLinks)
		forwardErrLinks(outerState.errNotNilLinks, &subEntry.errNotNilLinks)
		forwardErrLinks(outerState.defaultErrLinks, &subEntry.defaultErrLinks)
		forwardErrLinks(outerState.defaultErrNotNilLinks, &subEntry.defaultErrNotNilLinks)
	}
	for keyObj, targets := range boolCompanionParams {
		if _, ok := outerState.infeasibleTrueBools[keyObj]; ok {
			for _, bt := range targets {
				if sub.escapedBoolObjs[bt.paramObj] {
					continue
				}
				if bt.negated {
					subEntry.setInfeasibleFalseBool(bt.paramObj)
				} else {
					subEntry.setInfeasibleTrueBool(bt.paramObj)
				}
			}
		}
		if _, ok := outerState.infeasibleFalseBools[keyObj]; ok {
			for _, bt := range targets {
				if sub.escapedBoolObjs[bt.paramObj] {
					continue
				}
				if bt.negated {
					subEntry.setInfeasibleTrueBool(bt.paramObj)
				} else {
					subEntry.setInfeasibleFalseBool(bt.paramObj)
				}
			}
		}
	}
}

// remapStateToSub projects the enclosing function's flowState into sub's
// interned path/holder tables for direct synchronous IIFE inline analysis
// (inheriting active call-site hardProvenNonNil, policyTrusted,
// postReportNonNil, knownNil, priorNilCheck, links, and holderState).
func (f *funcFlow) remapStateToSub(outer flowState, sub *funcFlow) flowState {
	out := flowState{
		reachable:             outer.reachable,
		nonNil:                remapPathSet(outer.nonNil, f.paths, sub.paths, true),
		policyTrusted:         remapPathSet(outer.policyTrusted, f.paths, sub.paths, true),
		defaultOnlyTrusted:    remapPathSet(outer.defaultOnlyTrusted, f.paths, sub.paths, true),
		postReportNonNil:      remapPathSet(outer.postReportNonNil, f.paths, sub.paths, true),
		knownNil:              remapPathSet(outer.knownNil, f.paths, sub.paths, true),
		priorNilCheck:         remapPathSet(outer.priorNilCheck, f.paths, sub.paths, true),
		transferredPriorCheck: remapPathSet(outer.transferredPriorCheck, f.paths, sub.paths, true),
		maskedPriorCheck:      remapPathSet(outer.maskedPriorCheck, f.paths, sub.paths, true),
		nonStableLitNil:       remapNonStableSet(outer.nonStableLitNil, f.nonStable, sub.nonStable, nil, true),
		nonStableCovered:      remapNonStableSet(outer.nonStableCovered, f.nonStable, sub.nonStable, nil, true),
		nonStableChecked:      remapNonStableSet(outer.nonStableChecked, f.nonStable, sub.nonStable, nil, true),
		nonStablePos:          remapNonStablePos(outer.nonStablePos, f.nonStable, sub.nonStable, nil, true),
		aliases:               remapAliasMap(outer.aliases, f.paths, sub.paths, nil, true),
		containers:            remapContainerMap(outer.containers, f.containers, sub.containers, nil, true),
		pathPolicy:            remapPathPolicyMap(outer.pathPolicy, f.paths, sub.paths, nil, true),
		errLinks:              remapLinkMap(outer.errLinks, f.paths, sub.paths, nil, true),
		errNotNilLinks:        remapLinkMap(outer.errNotNilLinks, f.paths, sub.paths, nil, true),
		defaultErrLinks:       remapLinkMap(outer.defaultErrLinks, f.paths, sub.paths, nil, true),
		defaultErrNotNilLinks: remapLinkMap(outer.defaultErrNotNilLinks, f.paths, sub.paths, nil, true),
		okLinks:               remapLinkMap(outer.okLinks, f.paths, sub.paths, nil, true),
		falseOkLinks:          remapLinkMap(outer.falseOkLinks, f.paths, sub.paths, nil, true),
		defaultOkLinks:        remapLinkMap(outer.defaultOkLinks, f.paths, sub.paths, nil, true),
		defaultFalseOkLinks:   remapLinkMap(outer.defaultFalseOkLinks, f.paths, sub.paths, nil, true),
		provenOkLinks:         remapLinkMap(outer.provenOkLinks, f.paths, sub.paths, nil, true),
		provenFalseOkLinks:    remapLinkMap(outer.provenFalseOkLinks, f.paths, sub.paths, nil, true),
		trueNilLinks:          remapLinkMap(outer.trueNilLinks, f.paths, sub.paths, nil, true),
		falseNilLinks:         remapLinkMap(outer.falseNilLinks, f.paths, sub.paths, nil, true),
		trueNilCheckLinks:     remapLinkMap(outer.trueNilCheckLinks, f.paths, sub.paths, nil, true),
		falseNilCheckLinks:    remapLinkMap(outer.falseNilCheckLinks, f.paths, sub.paths, nil, true),
		infeasibleTrueBools:   remapObjSet(outer.infeasibleTrueBools, nil),
		infeasibleFalseBools:  remapObjSet(outer.infeasibleFalseBools, nil),
		errorsAsRestores:      remapErrorsAsRestores(outer.errorsAsRestores, f.paths, sub.paths, nil, true),
		holderState:           outer.remap(f.holderTables(), sub.holderTables(), nil),
	}
	return out
}

func (f *funcFlow) projectIIFEState(exit flowState, sub *funcFlow, localDefs map[types.Object]bool, priorNilCheck bitSet) flowState {
	out := flowState{
		nonNil:                remapPathSetSkip(exit.nonNil, sub.paths, f.paths, localDefs, false),
		policyTrusted:         remapPathSetSkip(exit.policyTrusted, sub.paths, f.paths, localDefs, false),
		defaultOnlyTrusted:    remapPathSetSkip(exit.defaultOnlyTrusted, sub.paths, f.paths, localDefs, false),
		postReportNonNil:      remapPathSetSkip(exit.postReportNonNil, sub.paths, f.paths, localDefs, false),
		knownNil:              remapPathSetSkip(exit.knownNil, sub.paths, f.paths, localDefs, false),
		priorNilCheck:         priorNilCheck.clone(),
		transferredPriorCheck: remapPathSetSkip(exit.transferredPriorCheck, sub.paths, f.paths, localDefs, false),
		maskedPriorCheck:      remapPathSetSkip(exit.maskedPriorCheck, sub.paths, f.paths, localDefs, false),
		nonStableLitNil:       remapNonStableSet(exit.nonStableLitNil, sub.nonStable, f.nonStable, localDefs, false),
		nonStableCovered:      remapNonStableSet(exit.nonStableCovered, sub.nonStable, f.nonStable, localDefs, false),
		nonStableChecked:      remapNonStableSet(exit.nonStableChecked, sub.nonStable, f.nonStable, localDefs, false),
		nonStablePos:          remapNonStablePos(exit.nonStablePos, sub.nonStable, f.nonStable, localDefs, false),
		aliases:               remapAliasMap(exit.aliases, sub.paths, f.paths, localDefs, false),
		containers:            remapContainerMap(exit.containers, sub.containers, f.containers, localDefs, false),
		pathPolicy:            remapPathPolicyMap(exit.pathPolicy, sub.paths, f.paths, localDefs, false),
		errLinks:              remapLinkMap(exit.errLinks, sub.paths, f.paths, localDefs, false),
		errNotNilLinks:        remapLinkMap(exit.errNotNilLinks, sub.paths, f.paths, localDefs, false),
		defaultErrLinks:       remapLinkMap(exit.defaultErrLinks, sub.paths, f.paths, localDefs, false),
		defaultErrNotNilLinks: remapLinkMap(exit.defaultErrNotNilLinks, sub.paths, f.paths, localDefs, false),
		okLinks:               remapLinkMap(exit.okLinks, sub.paths, f.paths, localDefs, false),
		falseOkLinks:          remapLinkMap(exit.falseOkLinks, sub.paths, f.paths, localDefs, false),
		defaultOkLinks:        remapLinkMap(exit.defaultOkLinks, sub.paths, f.paths, localDefs, false),
		defaultFalseOkLinks:   remapLinkMap(exit.defaultFalseOkLinks, sub.paths, f.paths, localDefs, false),
		provenOkLinks:         remapLinkMap(exit.provenOkLinks, sub.paths, f.paths, localDefs, false),
		provenFalseOkLinks:    remapLinkMap(exit.provenFalseOkLinks, sub.paths, f.paths, localDefs, false),
		trueNilLinks:          remapLinkMap(exit.trueNilLinks, sub.paths, f.paths, localDefs, false),
		falseNilLinks:         remapLinkMap(exit.falseNilLinks, sub.paths, f.paths, localDefs, false),
		trueNilCheckLinks:     remapLinkMap(exit.trueNilCheckLinks, sub.paths, f.paths, localDefs, false),
		falseNilCheckLinks:    remapLinkMap(exit.falseNilCheckLinks, sub.paths, f.paths, localDefs, false),
		infeasibleTrueBools:   remapObjSet(exit.infeasibleTrueBools, localDefs),
		infeasibleFalseBools:  remapObjSet(exit.infeasibleFalseBools, localDefs),
		errorsAsRestores:      remapErrorsAsRestores(exit.errorsAsRestores, sub.paths, f.paths, localDefs, false),
	}
	for obj := range f.escapedBoolObjs {
		delete(out.infeasibleTrueBools, obj)
		delete(out.infeasibleFalseBools, obj)
	}
	out.priorNilCheck.union(remapPathSetSkip(exit.priorNilCheck, sub.paths, f.paths, localDefs, false))
	f.adoptIIFEHolders(exit, sub, localDefs, &out)
	return out
}

func (f *funcFlow) adoptIIFEExitState(exit flowState, sub *funcFlow, localDefs map[types.Object]bool, lit *ast.FuncLit, state *flowState, ec *evalCtx, subRecordedMut, recorded map[types.Object]bool) {
	projected := f.projectIIFEState(exit, sub, localDefs, state.priorNilCheck)
	newNonNil := projected.nonNil
	newKnownNil := projected.knownNil
	if ec != nil && ec.phase1Killed != nil {
		// Record every outer pointer killed by this IIFE: either it was non-nil
		// on entry and is no longer non-nil at exit, or the IIFE mutated it and
		// did not leave it non-nil at exit.
		dropped := state.nonNil.clone()
		dropped.andNot(newNonNil)
		ec.phase1Killed.union(dropped)
		droppedPR := state.postReportNonNil.clone()
		droppedPR.andNot(projected.postReportNonNil)
		droppedPR.andNot(newNonNil)
		ec.phase1Killed.union(droppedPR)
		markKilled := func(obj types.Object) {
			if obj == nil || localDefs[obj] {
				return
			}
			if pid, ok := f.paths.lookupVar(obj); ok && !newNonNil.has(pid) {
				ec.phase1Killed.set(pid)
			}
		}
		f.closureMutates[lit].forEach(func(id pathID) {
			markKilled(f.mutVars.objOf(id))
		})
		for obj := range subRecordedMut {
			markKilled(obj)
		}
	}
	if recorded != nil || (ec != nil && ec.recordedMut != nil) {
		recordObj := func(obj types.Object) {
			if obj == nil || localDefs[obj] {
				return
			}
			if recorded != nil {
				recorded[obj] = true
			}
			if ec != nil && ec.recordedMut != nil {
				ec.recordedMut[obj] = true
			}
		}
		recordMutSet := func(bs bitSet) {
			bs.forEach(func(id pathID) {
				recordObj(f.mutVars.objOf(id))
			})
		}
		recordMutSet(f.closureMutates[lit])
		recordMutSet(f.closureErrorsAsWrites[lit])
		recordMutSet(f.closureNonNilWrites[lit])
		for i := range f.paths.len() {
			pid := pathID(i)
			if state.nonNil.has(pid) != newNonNil.has(pid) || state.knownNil.has(pid) != newKnownNil.has(pid) {
				recordObj(f.paths.rootOf(pid))
			}
		}
		for cidIdx, cp := range f.containers.paths {
			cid := pathID(cidIdx)
			if !f.getContainerFact(*state, cid).equal(f.getContainerFact(projected, cid)) {
				recordObj(cp.root)
			}
		}
		for obj := range subRecordedMut {
			recordObj(obj)
		}
	}

	reachable := state.reachable
	*state = projected
	state.reachable = reachable
}

func (f *funcFlow) adoptIIFEHolders(exit flowState, sub *funcFlow, localDefs map[types.Object]bool, state *flowState) {
	if len(localDefs) == 0 {
		state.holderState = exit.remap(sub.holderTables(), f.holderTables(), nil)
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
	exit.forEachTaintKey(recordOuterKey)
	for k := range matTaints {
		recordOuterKey(k)
	}

	for k := range outerTaintKeys {
		raw := exit.taintAt(k)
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
	res := f.resolveTaintFixpoint(t, taintFixpointConfig{
		state:             exit,
		hasState:          true,
		inheritedWrites:   inheritedWrites,
		includeWriteAddrs: true,
		localDefs:         localDefs,
		localToOuter:      localToOuter,
		retDepth:          retDepth,
		writeDepth:        writeDepth,
	})
	out := res.out
	ownWrites := out.writes
	matchWrites := res.matchWrites
	localStarWrites := res.localStarWrites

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

	out.errorsAsWrites.andNot(out.mut)
	out.nonNilWrites.andNot(out.mut)
	out.nonNilWrites.andNot(out.errorsAsWrites)
	return capHolderTaint(out, maxReturnTaintDepth, maxWriteTaintDepth)
}

func (f *funcFlow) resolveLocalWriteTaint(
	wt writeTaint,
	exit flowState,
	localDefs map[types.Object]bool,
	localToOuter map[holderKey]map[holderKey]bool,
	retDepth, writeDepth int,
) writeTaint {
	ct := f.resolveLocalHolderTaint(wt.holderTaint, exit, localDefs, localToOuter, retDepth, writeDepth)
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
		holderTaint: ct,
		addrs:       addrs,
		addrRefs:    addrRefs,
	}
}

func (f *funcFlow) containerElemKnownZeroNil(p canonPath, state flowState) bool {
	if !p.isSliceOrArrayIndex() {
		return false
	}
	parent, ok := p.parentPath()
	if !ok {
		return false
	}
	cid, okC := f.containers.lookup(parent)
	if !okC {
		return false
	}
	fact := f.getContainerFact(state, cid)
	if !fact.knownZeroInit || fact.allElemsHard || fact.allElemsSoft {
		return false
	}
	if cIdx, isConst := p.lastConstIndex(); isConst && cIdx < 64 {
		return !fact.initConst.has(pathID(cIdx)) && !fact.softInitConst.has(pathID(cIdx))
	}
	return fact.initConst.isEmpty() && fact.softInitConst.isEmpty()
}
