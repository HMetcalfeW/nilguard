package corpus

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
)

func (sim *loopBackEdgeSim) computeNestedLoopHead(loop ast.Node, d *loopDirtyState, includeRangeMapEntry bool) loopHeadState {
	probe := sim.base.clone()
	probe.nonNilPaths = maps.Clone(d.nonNilPaths)
	probe.indepNonNil = maps.Clone(d.indepNonNil)
	probe.knownNilPaths = maps.Clone(d.knownNilPaths)
	probe.allElemsNonNil = maps.Clone(d.allElemsNonNil)
	probe.localFreshContainer = maps.Clone(d.localFreshContainer)
	probe.knownSliceLen = maps.Clone(d.knownSliceLen)
	probe.constInitElems = maps.Clone(d.constInitElems)
	probe.sliceBases = maps.Clone(d.sliceBases)
	probe.boolNilLinks = maps.Clone(d.boolNilLinks)
	probe.errLinks = maps.Clone(d.errLinks)
	probe.eqAliases = d.eqAliases.clone()
	return sim.c.computeLoopHeadState(loop, probe, includeRangeMapEntry)
}

func (sim *loopBackEdgeSim) walkNestedForStmt(s *ast.ForStmt, stmtLabel string, d *loopDirtyState) bool {
	if s.Init != nil && sim.walkStmt(s.Init, d) {
		return true
	}
	info := sim.c.ctx.pkg.TypesInfo
	if s.Cond != nil {
		if val, isConst := boolConstValue(info, s.Cond); isConst && !val {
			_, condFalse := sim.evalLoopCondDirty(s.Cond, d)
			*d = *condFalse
			return false
		}
	}

	innerHead := sim.computeNestedLoopHead(s, d, false)
	innerBreakCol := &loopDirtyBreakCollector{}
	innerSim := &loopBackEdgeSim{
		c:          sim.c,
		parent:     sim,
		base:       sim.base,
		loopLabel:  stmtLabel,
		post:       s.Post,
		backEdge:   newLoopDirtyState(sim.base, loopHeadState{}),
		breakEdge:  newLoopDirtyState(sim.base, loopHeadState{}),
		breakStack: append(slices.Clone(sim.breakStack), loopBreakTarget{label: stmtLabel, collector: innerBreakCol}),
	}
	entry := d.clone()
	entry.nonNilPaths = maps.Clone(innerHead.nonNilPaths)
	entry.indepNonNil = maps.Clone(innerHead.indepNonNil)
	entry.knownNilPaths = maps.Clone(innerHead.knownNilPaths)
	entry.allElemsNonNil = maps.Clone(innerHead.allElemsNonNil)
	entry.localFreshContainer = maps.Clone(innerHead.localFreshContainer)
	entry.knownSliceLen = maps.Clone(innerHead.knownSliceLen)
	entry.constInitElems = maps.Clone(innerHead.constInitElems)
	entry.sliceBases = maps.Clone(innerHead.sliceBases)
	entry.boolNilLinks = maps.Clone(innerHead.boolNilLinks)
	entry.errLinks = maps.Clone(innerHead.errLinks)
	entry.eqAliases = innerHead.eqAliases.clone()

	const maxNestedLoopDirtyPasses = 4
	passInput := entry.clone()
	for pass := 0; pass < maxNestedLoopDirtyPasses; pass++ {
		cur := passInput.clone()
		if s.Cond != nil {
			cur, _ = innerSim.evalLoopCondDirty(s.Cond, cur)
		}
		exited := false
		if s.Body != nil {
			exited = innerSim.walkStmtList(s.Body.List, cur)
		}
		if !exited {
			if s.Post != nil {
				innerSim.walkStmt(s.Post, cur)
			}
			innerSim.backEdge.mergeDirtyOr(cur)
		}
		if !passInput.mergeDirtyOrChanged(innerSim.backEdge) {
			break
		}
	}

	alwaysEnters := s.Cond == nil
	if !alwaysEnters {
		if val, isConst := boolConstValue(info, s.Cond); isConst && val {
			alwaysEnters = true
		}
	}
	if alwaysEnters {
		if len(innerBreakCol.states) == 0 {
			return true
		}
		merged := innerBreakCol.states[0].clone()
		for _, bs := range innerBreakCol.states[1:] {
			merged.mergeOr(sim.c.ctx.paths, bs)
		}
		*d = *merged
		return false
	}

	// Conditioned loop: join 0-iteration cond-false exit, back-edge cond-false exit, and explicit breaks.
	var exits []*loopDirtyState
	_, zeroExit := innerSim.evalLoopCondDirty(s.Cond, d)
	exits = append(exits, zeroExit)

	backExit := innerSim.backEdge.clone()
	backExit.nonNilPaths = maps.Clone(innerHead.nonNilPaths)
	backExit.indepNonNil = maps.Clone(innerHead.indepNonNil)
	backExit.knownNilPaths = maps.Clone(innerHead.knownNilPaths)
	backExit.allElemsNonNil = maps.Clone(innerHead.allElemsNonNil)
	backExit.localFreshContainer = maps.Clone(innerHead.localFreshContainer)
	backExit.knownSliceLen = maps.Clone(innerHead.knownSliceLen)
	backExit.constInitElems = maps.Clone(innerHead.constInitElems)
	backExit.sliceBases = maps.Clone(innerHead.sliceBases)
	backExit.boolNilLinks = maps.Clone(innerHead.boolNilLinks)
	backExit.errLinks = maps.Clone(innerHead.errLinks)
	backExit.eqAliases = innerHead.eqAliases.clone()
	_, backExit = innerSim.evalLoopCondDirty(s.Cond, backExit)
	exits = append(exits, backExit)
	exits = append(exits, innerBreakCol.states...)

	merged := exits[0]
	for _, next := range exits[1:] {
		merged.mergeOr(sim.c.ctx.paths, next)
	}
	*d = *merged
	return false
}

func (sim *loopBackEdgeSim) walkNestedRangeStmt(s *ast.RangeStmt, stmtLabel string, d *loopDirtyState) bool {
	if !isUnevaluatedRangeExpr(sim.c.ctx.pkg.TypesInfo, s) {
		sim.applyNodeDirty(s.X, d)
	}
	postHead := sim.computeNestedLoopHead(s, d, false)
	bodyHead := sim.computeNestedLoopHead(s, d, true)
	innerBreakCol := &loopDirtyBreakCollector{}
	innerSim := &loopBackEdgeSim{
		c:          sim.c,
		parent:     sim,
		base:       sim.base,
		loopLabel:  stmtLabel,
		backEdge:   newLoopDirtyState(sim.base, loopHeadState{}),
		breakEdge:  newLoopDirtyState(sim.base, loopHeadState{}),
		breakStack: append(slices.Clone(sim.breakStack), loopBreakTarget{label: stmtLabel, collector: innerBreakCol}),
	}
	entry := d.clone()
	entry.nonNilPaths = maps.Clone(bodyHead.nonNilPaths)
	entry.indepNonNil = maps.Clone(bodyHead.indepNonNil)
	entry.knownNilPaths = maps.Clone(bodyHead.knownNilPaths)
	entry.allElemsNonNil = maps.Clone(bodyHead.allElemsNonNil)
	entry.localFreshContainer = maps.Clone(bodyHead.localFreshContainer)
	entry.knownSliceLen = maps.Clone(bodyHead.knownSliceLen)
	entry.constInitElems = maps.Clone(bodyHead.constInitElems)
	entry.sliceBases = maps.Clone(bodyHead.sliceBases)
	entry.boolNilLinks = maps.Clone(bodyHead.boolNilLinks)
	entry.errLinks = maps.Clone(bodyHead.errLinks)
	entry.eqAliases = bodyHead.eqAliases.clone()

	const maxNestedRangeDirtyPasses = 4
	innerSim.initRangeDemotion(s)
	rangeValAllNonNil := sim.c.isRangeSourceAllElemsNonNil(s.X, bodyHead.eqAliases, bodyHead.nonNilPaths, bodyHead.allElemsNonNil, bodyHead.knownSliceLen, bodyHead.constInitElems, bodyHead.knownNilPaths)
	passInput := entry.clone()
	for pass := 0; pass < maxNestedRangeDirtyPasses; pass++ {
		prevDem := innerSim.rangeBackEdgeDem
		cur := passInput.clone()
		innerSim.probeInto(cur, func(probe *postFlowState) {
			if isChanOrFuncRange(sim.c.ctx.pkg.TypesInfo, s) {
				sim.c.demotePostStateForNonTargetingOp(probe)
			}
			sim.c.applyRangeHeaderInvalidation(s, probe, rangeValAllNonNil)
		})
		applyRangeBodyEntryEqLinkToPartitionWithDemotion(sim.c.ctx.pkg.TypesInfo, sim.c.curScope, sim.c.ctx.paths, s, &cur.eqAliases, innerSim.rangeBackEdgeDem)
		if rangeValAllNonNil && s.Value != nil {
			if vp, st := resolveGuardPath(sim.c.ctx.pkg.TypesInfo, s.Value); st == pathOK {
				vid := sim.c.ctx.paths.intern(vp)
				cur.nonNilPaths[vid] = true
				cur.indepNonNil[vid] = true
				delete(cur.knownNilPaths, vid)
				for k, a := range sim.base.aliases {
					if (!a.stopped || a.isLiveStoppedForJoin()) && a.path.equal(vp) {
						cur.aliasDirty[k] = false
					}
				}
			}
		}
		exited := false
		if s.Body != nil {
			exited = innerSim.walkStmtList(s.Body.List, cur)
		}
		if !exited {
			innerSim.backEdge.mergeDirtyOr(cur)
			innerSim.recordRangeBackEdgeDemotion(cur)
		}
		if !passInput.mergeDirtyOrChanged(innerSim.backEdge) && innerSim.rangeBackEdgeDem == prevDem {
			break
		}
	}

	merged := d.clone()
	merged.mergeDirtyOr(innerSim.backEdge)
	for _, bs := range innerBreakCol.states {
		merged.mergeDirtyOr(bs)
	}
	merged.nonNilPaths = maps.Clone(postHead.nonNilPaths)
	merged.indepNonNil = maps.Clone(postHead.indepNonNil)
	merged.knownNilPaths = maps.Clone(postHead.knownNilPaths)
	merged.allElemsNonNil = maps.Clone(postHead.allElemsNonNil)
	merged.localFreshContainer = maps.Clone(postHead.localFreshContainer)
	merged.knownSliceLen = maps.Clone(postHead.knownSliceLen)
	merged.constInitElems = maps.Clone(postHead.constInitElems)
	merged.sliceBases = maps.Clone(postHead.sliceBases)
	merged.boolNilLinks = maps.Clone(postHead.boolNilLinks)
	merged.errLinks = maps.Clone(postHead.errLinks)
	merged.eqAliases = postHead.eqAliases.clone()
	if isChanOrFuncRange(sim.c.ctx.pkg.TypesInfo, s) {
		sim.probeInto(merged, func(probe *postFlowState) {
			sim.c.demotePostStateForNonTargetingOp(probe)
		})
	}
	*d = *merged
	return false
}

type loopHeadState struct {
	nonNilPaths         map[pathID]bool
	indepNonNil         map[pathID]bool
	knownNilPaths       map[pathID]bool
	allElemsNonNil      map[pathID]bool
	localFreshContainer map[pathID]bool
	knownSliceLen       map[pathID]int
	constInitElems      map[pathID]uint64
	sliceBases          map[pathID][]pathID
	boolNilLinks        map[*types.Var]*boolGuardLink
	errLinks            map[pathID]*types.Var
	eqAliases           eqPartition
}

func (h loopHeadState) applyTo(state *postFlowState) {
	state.nonNilPaths = maps.Clone(h.nonNilPaths)
	state.indepNonNil = maps.Clone(h.indepNonNil)
	state.knownNilPaths = maps.Clone(h.knownNilPaths)
	state.allElemsNonNil = maps.Clone(h.allElemsNonNil)
	state.localFreshContainer = maps.Clone(h.localFreshContainer)
	state.knownSliceLen = maps.Clone(h.knownSliceLen)
	state.constInitElems = maps.Clone(h.constInitElems)
	state.sliceBases = maps.Clone(h.sliceBases)
	state.boolNilLinks = maps.Clone(h.boolNilLinks)
	state.errLinks = maps.Clone(h.errLinks)
	state.eqAliases = h.eqAliases.clone()
}

func (c *postUseCollector) computeLoopHeadState(
	loop ast.Node,
	bodyState *postFlowState,
	includeRangeMapEntry bool,
) loopHeadState {
	preNonNil := maps.Clone(bodyState.nonNilPaths)
	probe := &postFlowState{
		closures:            bodyState.closures,
		addrAliases:         bodyState.addrAliases,
		sliceBases:          maps.Clone(bodyState.sliceBases),
		nonNilPaths:         maps.Clone(bodyState.nonNilPaths),
		indepNonNil:         maps.Clone(bodyState.indepNonNil),
		knownNilPaths:       maps.Clone(bodyState.knownNilPaths),
		allElemsNonNil:      maps.Clone(bodyState.allElemsNonNil),
		localFreshContainer: maps.Clone(bodyState.localFreshContainer),
		knownSliceLen:       maps.Clone(bodyState.knownSliceLen),
		constInitElems:      maps.Clone(bodyState.constInitElems),
		boolNilLinks:        maps.Clone(bodyState.boolNilLinks),
		errLinks:            maps.Clone(bodyState.errLinks),
		eqAliases:           bodyState.eqAliases.clone(),
	}
	if probe.nonNilPaths == nil {
		probe.nonNilPaths = make(map[pathID]bool)
	}
	if probe.indepNonNil == nil {
		probe.indepNonNil = make(map[pathID]bool)
	}
	if probe.knownNilPaths == nil {
		probe.knownNilPaths = make(map[pathID]bool)
	}
	if probe.allElemsNonNil == nil {
		probe.allElemsNonNil = make(map[pathID]bool)
	}
	if probe.localFreshContainer == nil {
		probe.localFreshContainer = make(map[pathID]bool)
	}
	if probe.knownSliceLen == nil {
		probe.knownSliceLen = make(map[pathID]int)
	}
	if probe.constInitElems == nil {
		probe.constInitElems = make(map[pathID]uint64)
	}
	switch s := loop.(type) {
	case *ast.ForStmt:
		c.applyNodeInvalidationToState(s.Cond, probe, false, false, nil, nil)
		c.applyNodeInvalidationToState(s.Body, probe, false, false, nil, nil)
		c.applyNodeInvalidationToState(s.Post, probe, false, false, nil, nil)
	case *ast.RangeStmt:
		if isChanOrFuncRange(c.ctx.pkg.TypesInfo, s) {
			c.demotePostStateForNonTargetingOp(probe)
		}
		if includeRangeMapEntry {
			if mapPath, st := resolveGuardPath(c.ctx.pkg.TypesInfo, s.X); st == pathOK && mapPath.isMap {
				for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, probe.eqAliases, c.ctx.paths.intern(mapPath)) {
					probe.nonNilPaths[mid] = true
					probe.indepNonNil[mid] = true
					delete(probe.knownNilPaths, mid)
				}
			}
		}
		c.applyRangeHeaderInvalidation(s, probe, false)
		c.applyNodeInvalidationToState(s.Body, probe, false, false, nil, nil)
		if includeRangeMapEntry && s.Value != nil && c.isRangeSourceAllElemsNonNil(s.X, probe.eqAliases, preNonNil, probe.allElemsNonNil, probe.knownSliceLen, probe.constInitElems, probe.knownNilPaths) {
			if vp, st := resolveGuardPath(c.ctx.pkg.TypesInfo, s.Value); st == pathOK {
				vid := c.ctx.paths.intern(vp)
				probe.nonNilPaths[vid] = true
				probe.indepNonNil[vid] = true
				delete(probe.knownNilPaths, vid)
			}
		}
	}
	return loopHeadState{
		nonNilPaths:         probe.nonNilPaths,
		indepNonNil:         probe.indepNonNil,
		knownNilPaths:       probe.knownNilPaths,
		allElemsNonNil:      probe.allElemsNonNil,
		localFreshContainer: probe.localFreshContainer,
		knownSliceLen:       probe.knownSliceLen,
		constInitElems:      probe.constInitElems,
		sliceBases:          probe.sliceBases,
		boolNilLinks:        probe.boolNilLinks,
		errLinks:            probe.errLinks,
		eqAliases:           probe.eqAliases,
	}
}

// applyLoopBackEdgeInvalidation computes flow-sensitive back-edge and break-edge
// invalidation for a ForStmt or RangeStmt body: an invalidating write (e.g.,
// `n = n.Next`) followed unconditionally before loop end or `continue` by an
// exiting nil-guard (`if n == nil { return 1 }` / `break`) or flow-proven
// non-nil reassignment (`for n.Next != nil { n = n.Next }`) does NOT mark
// pre-write or post-loop uses as invalidated.
func (c *postUseCollector) applyLoopBackEdgeInvalidation(
	loop ast.Node,
	loopLabel string,
	bodyState *postFlowState,
	head loopHeadState,
) *loopBackEdgeSim {
	if c.curScope != nil && c.curScope.hasGoto {
		switch s := loop.(type) {
		case *ast.ForStmt:
			c.applyNodeInvalidationToState(s.Cond, bodyState, false, false, nil, nil)
			c.applyNodeInvalidationToState(s.Body, bodyState, false, false, nil, nil)
			c.applyNodeInvalidationToState(s.Post, bodyState, false, false, nil, nil)
		case *ast.RangeStmt:
			c.applyNodeInvalidationToState(s.Body, bodyState, false, false, nil, nil)
		}
		return nil
	}

	loopBreakCol := &loopDirtyBreakCollector{}
	sim := &loopBackEdgeSim{
		c:          c,
		base:       bodyState,
		loopLabel:  loopLabel,
		backEdge:   newLoopDirtyState(bodyState, loopHeadState{}),
		breakEdge:  newLoopDirtyState(bodyState, loopHeadState{}),
		breakStack: []loopBreakTarget{{label: loopLabel, collector: loopBreakCol}},
	}
	cur := newLoopDirtyState(bodyState, head)

	switch s := loop.(type) {
	case *ast.ForStmt:
		sim.post = s.Post
		if s.Cond != nil {
			cur, _ = sim.evalLoopCondDirty(s.Cond, cur)
		}
		exited := false
		if s.Body != nil {
			exited = sim.walkStmtList(s.Body.List, cur)
		}
		if !exited {
			if s.Post != nil {
				sim.walkStmt(s.Post, cur)
			}
			sim.backEdge.mergeDirtyOr(cur)
		}
	case *ast.RangeStmt:
		sim.initRangeDemotion(s)
		rangeValAllNonNil := c.isRangeSourceAllElemsNonNil(s.X, head.eqAliases, head.nonNilPaths, head.allElemsNonNil, head.knownSliceLen, head.constInitElems, head.knownNilPaths)
		sim.probeInto(cur, func(probe *postFlowState) {
			if isChanOrFuncRange(c.ctx.pkg.TypesInfo, s) {
				c.demotePostStateForNonTargetingOp(probe)
			}
			c.applyRangeHeaderInvalidation(s, probe, rangeValAllNonNil)
		})
		applyRangeBodyEntryEqLinkToPartition(c.ctx.pkg.TypesInfo, c.curScope, c.ctx.paths, s, &cur.eqAliases)
		if rangeValAllNonNil && s.Value != nil {
			if vp, st := resolveGuardPath(c.ctx.pkg.TypesInfo, s.Value); st == pathOK {
				vid := c.ctx.paths.intern(vp)
				cur.nonNilPaths[vid] = true
				cur.indepNonNil[vid] = true
				delete(cur.knownNilPaths, vid)
				for k, a := range sim.base.aliases {
					if (!a.stopped || a.isLiveStoppedForJoin()) && a.path.equal(vp) {
						cur.aliasDirty[k] = false
					}
				}
			}
		}
		exited := false
		if s.Body != nil {
			exited = sim.walkStmtList(s.Body.List, cur)
		}
		if !exited {
			sim.backEdge.mergeDirtyOr(cur)
			sim.recordRangeBackEdgeDemotion(cur)
		}
	}

	for _, bs := range loopBreakCol.states {
		sim.sawBreak = true
		sim.breakEdge.mergeDirtyOr(bs)
	}

	applyLoopDirtyToState(sim.backEdge, bodyState)
	return sim
}

func applyLoopDirtyToState(dirty *loopDirtyState, state *postFlowState) {
	for i := range state.aliases {
		a := &state.aliases[i]
		if i >= len(dirty.aliasDirty) {
			continue
		}
		if a.stopped {
			if a.isLiveStoppedForJoin() && dirty.aliasDirty[i] {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if dirty.aliasDirty[i] {
			a.invalidated = true
		}
		for j := range a.prefixSafe {
			if a.prefixSafe[j] && j < len(dirty.prefixDirty[i]) && dirty.prefixDirty[i][j] {
				a.prefixSafe[j] = false
			}
		}
	}
}

func (c *postUseCollector) applyPostLoopDirtyToState(
	loop ast.Node,
	sim *loopBackEdgeSim,
	state *postFlowState,
	head loopHeadState,
) {
	info := c.ctx.pkg.TypesInfo
	postDirty := newLoopDirtyState(state, loopHeadState{})
	switch s := loop.(type) {
	case *ast.ForStmt:
		var condFalseD *loopDirtyState
		if s.Cond != nil {
			if val, isConst := boolConstValue(info, s.Cond); !isConst || !val {
				condFalseD = sim.backEdge.clone()
				condFalseD.nonNilPaths = maps.Clone(head.nonNilPaths)
				condFalseD.indepNonNil = maps.Clone(head.indepNonNil)
				condFalseD.knownNilPaths = maps.Clone(head.knownNilPaths)
				condFalseD.allElemsNonNil = maps.Clone(head.allElemsNonNil)
				condFalseD.localFreshContainer = maps.Clone(head.localFreshContainer)
				condFalseD.knownSliceLen = maps.Clone(head.knownSliceLen)
				condFalseD.constInitElems = maps.Clone(head.constInitElems)
				condFalseD.sliceBases = maps.Clone(head.sliceBases)
				condFalseD.boolNilLinks = maps.Clone(head.boolNilLinks)
				condFalseD.errLinks = maps.Clone(head.errLinks)
				condFalseD.eqAliases = head.eqAliases.clone()
				_, condFalseD = sim.evalLoopCondDirty(s.Cond, condFalseD)
				postDirty.mergeDirtyOr(condFalseD)
			}
		}
		postDirty.mergeDirtyOr(sim.breakEdge)
		head.applyTo(state)
		if condFalseD != nil && !sim.sawBreak {
			state.nonNilPaths = maps.Clone(condFalseD.nonNilPaths)
			state.indepNonNil = maps.Clone(condFalseD.indepNonNil)
			state.knownNilPaths = maps.Clone(condFalseD.knownNilPaths)
			state.allElemsNonNil = maps.Clone(condFalseD.allElemsNonNil)
			state.localFreshContainer = maps.Clone(condFalseD.localFreshContainer)
			state.knownSliceLen = maps.Clone(condFalseD.knownSliceLen)
			state.constInitElems = maps.Clone(condFalseD.constInitElems)
			state.sliceBases = maps.Clone(condFalseD.sliceBases)
			state.boolNilLinks = maps.Clone(condFalseD.boolNilLinks)
			state.errLinks = maps.Clone(condFalseD.errLinks)
			state.eqAliases = condFalseD.eqAliases.clone()
		}
	case *ast.RangeStmt:
		postDirty.mergeDirtyOr(sim.backEdge)
		postDirty.mergeDirtyOr(sim.breakEdge)
		head.applyTo(state)
	}
	applyLoopDirtyToState(postDirty, state)
}

type loopDirtyBreakCollector struct {
	states []*loopDirtyState
}

type loopBreakTarget struct {
	label     string
	collector *loopDirtyBreakCollector
}

type loopDirtyState struct {
	aliasDirty          []bool
	prefixDirty         [][]bool
	nonNilPaths         map[pathID]bool
	indepNonNil         map[pathID]bool
	knownNilPaths       map[pathID]bool
	allElemsNonNil      map[pathID]bool
	localFreshContainer map[pathID]bool
	knownSliceLen       map[pathID]int
	constInitElems      map[pathID]uint64
	sliceBases          map[pathID][]pathID
	boolNilLinks        map[*types.Var]*boolGuardLink
	errLinks            map[pathID]*types.Var
	eqAliases           eqPartition
}

func newLoopDirtyState(
	state *postFlowState,
	head loopHeadState,
) *loopDirtyState {
	out := &loopDirtyState{
		aliasDirty:          make([]bool, len(state.aliases)),
		prefixDirty:         make([][]bool, len(state.aliases)),
		nonNilPaths:         maps.Clone(head.nonNilPaths),
		indepNonNil:         maps.Clone(head.indepNonNil),
		knownNilPaths:       maps.Clone(head.knownNilPaths),
		allElemsNonNil:      maps.Clone(head.allElemsNonNil),
		localFreshContainer: maps.Clone(head.localFreshContainer),
		knownSliceLen:       maps.Clone(head.knownSliceLen),
		constInitElems:      maps.Clone(head.constInitElems),
		sliceBases:          maps.Clone(head.sliceBases),
		boolNilLinks:        maps.Clone(head.boolNilLinks),
		errLinks:            maps.Clone(head.errLinks),
		eqAliases:           head.eqAliases.clone(),
	}
	if out.nonNilPaths == nil {
		out.nonNilPaths = make(map[pathID]bool)
	}
	if out.indepNonNil == nil {
		out.indepNonNil = make(map[pathID]bool)
	}
	if out.knownNilPaths == nil {
		out.knownNilPaths = make(map[pathID]bool)
	}
	if out.allElemsNonNil == nil {
		out.allElemsNonNil = make(map[pathID]bool)
	}
	if out.localFreshContainer == nil {
		out.localFreshContainer = make(map[pathID]bool)
	}
	if out.knownSliceLen == nil {
		out.knownSliceLen = make(map[pathID]int)
	}
	if out.constInitElems == nil {
		out.constInitElems = make(map[pathID]uint64)
	}
	for i, a := range state.aliases {
		if len(a.prefixes) > 0 {
			out.prefixDirty[i] = make([]bool, len(a.prefixes))
		}
	}
	return out
}

func (d *loopDirtyState) clone() *loopDirtyState {
	out := &loopDirtyState{
		aliasDirty:          slices.Clone(d.aliasDirty),
		prefixDirty:         make([][]bool, len(d.prefixDirty)),
		nonNilPaths:         maps.Clone(d.nonNilPaths),
		indepNonNil:         maps.Clone(d.indepNonNil),
		knownNilPaths:       maps.Clone(d.knownNilPaths),
		allElemsNonNil:      maps.Clone(d.allElemsNonNil),
		localFreshContainer: maps.Clone(d.localFreshContainer),
		knownSliceLen:       maps.Clone(d.knownSliceLen),
		constInitElems:      maps.Clone(d.constInitElems),
		sliceBases:          maps.Clone(d.sliceBases),
		boolNilLinks:        maps.Clone(d.boolNilLinks),
		errLinks:            maps.Clone(d.errLinks),
		eqAliases:           d.eqAliases.clone(),
	}
	if out.nonNilPaths == nil {
		out.nonNilPaths = make(map[pathID]bool)
	}
	if out.indepNonNil == nil {
		out.indepNonNil = make(map[pathID]bool)
	}
	if out.knownNilPaths == nil {
		out.knownNilPaths = make(map[pathID]bool)
	}
	if out.allElemsNonNil == nil {
		out.allElemsNonNil = make(map[pathID]bool)
	}
	if out.localFreshContainer == nil {
		out.localFreshContainer = make(map[pathID]bool)
	}
	if out.knownSliceLen == nil {
		out.knownSliceLen = make(map[pathID]int)
	}
	if out.constInitElems == nil {
		out.constInitElems = make(map[pathID]uint64)
	}
	for i, p := range d.prefixDirty {
		out.prefixDirty[i] = slices.Clone(p)
	}
	return out
}

func (d *loopDirtyState) mergeDirtyOr(other *loopDirtyState) {
	_ = d.mergeDirtyOrChanged(other)
}

func (d *loopDirtyState) mergeDirtyOrChanged(other *loopDirtyState) bool {
	changed := false
	for i := range d.aliasDirty {
		if i < len(other.aliasDirty) && other.aliasDirty[i] && !d.aliasDirty[i] {
			d.aliasDirty[i] = true
			changed = true
		}
		for j := range d.prefixDirty[i] {
			if i < len(other.prefixDirty) && j < len(other.prefixDirty[i]) && other.prefixDirty[i][j] && !d.prefixDirty[i][j] {
				d.prefixDirty[i][j] = true
				changed = true
			}
		}
	}
	return changed
}

func (d *loopDirtyState) mergeOr(paths *pathTable, other *loopDirtyState) {
	d.mergeDirtyOr(other)
	d.boolNilLinks = joinBoolNilLinkMaps(paths, d.boolNilLinks, other.boolNilLinks, d.nonNilPaths, other.nonNilPaths)
	d.errLinks = joinErrLinks(d.errLinks, other.errLinks, d.nonNilPaths, other.nonNilPaths)
	d.nonNilPaths = intersectNonNilPaths(d.nonNilPaths, other.nonNilPaths)
	d.indepNonNil = intersectNonNilPaths(d.indepNonNil, other.indepNonNil)
	d.knownNilPaths = intersectNonNilPaths(d.knownNilPaths, other.knownNilPaths)
	d.constInitElems = intersectConstInitElems(paths, d.allElemsNonNil, other.allElemsNonNil, d.knownSliceLen, other.knownSliceLen, d.constInitElems, other.constInitElems)
	d.allElemsNonNil = intersectNonNilPaths(d.allElemsNonNil, other.allElemsNonNil)
	d.localFreshContainer = intersectNonNilPaths(d.localFreshContainer, other.localFreshContainer)
	d.sliceBases, d.knownSliceLen = joinContainerTrackingMaps(
		d.sliceBases, other.sliceBases,
		d.knownSliceLen, other.knownSliceLen,
	)
	d.eqAliases = intersectEqPartitions(d.eqAliases, other.eqAliases)
}

type loopBackEdgeSim struct {
	c                *postUseCollector
	parent           *loopBackEdgeSim
	base             *postFlowState
	loopLabel        string
	post             ast.Stmt
	backEdge         *loopDirtyState
	breakEdge        *loopDirtyState
	breakStack       []loopBreakTarget
	sawBreak         bool
	rangeValID       pathID
	rangeElemID      pathID
	rangeBackEdgeDem linkDemotion
	rangeFallbackDem linkDemotion
}

func (sim *loopBackEdgeSim) initRangeDemotion(s *ast.RangeStmt) {
	info := sim.c.ctx.pkg.TypesInfo
	valPath, elemPath, containerPath, isValueArray, ok := resolveRangeElemEqPaths(info, s)
	if !ok || rangeLoopSuppressesBodyEntryLink(info, sim.c.curScope, sim.c.ctx.paths, s, containerPath, isValueArray) {
		return
	}
	sim.rangeValID = sim.c.ctx.paths.intern(valPath)
	sim.rangeElemID = sim.c.ctx.paths.intern(elemPath)
	sim.rangeFallbackDem = rangeLoopBodyFallbackDemotionInScope(info, sim.c.curScope, sim.c.ctx.pkgNonNilVars, s, containerPath, elemPath)
}

func (sim *loopBackEdgeSim) recordRangeBackEdgeDemotion(d *loopDirtyState) {
	if sim == nil || d == nil || sim.rangeValID == 0 || sim.rangeElemID == 0 {
		return
	}
	if slices.Contains(d.eqAliases.peers[sim.rangeValID], sim.rangeElemID) {
		sim.rangeBackEdgeDem |= d.eqAliases.pairDemotion(sim.rangeValID, sim.rangeElemID) & (linkTargeting | linkNonTargeting)
		return
	}
	sim.rangeBackEdgeDem |= sim.rangeFallbackDem
}

func (sim *loopBackEdgeSim) recordBreakDirty(label *ast.Ident, d *loopDirtyState) {
	if len(sim.breakStack) == 0 {
		return
	}
	if label == nil {
		top := sim.breakStack[len(sim.breakStack)-1]
		if top.collector != nil {
			top.collector.states = append(top.collector.states, d.clone())
		}
		return
	}
	for i := len(sim.breakStack) - 1; i >= 0; i-- {
		if sim.breakStack[i].label == label.Name {
			if sim.breakStack[i].collector != nil {
				sim.breakStack[i].collector.states = append(sim.breakStack[i].collector.states, d.clone())
			}
			return
		}
	}
}

func (sim *loopBackEdgeSim) probeInto(d *loopDirtyState, fn func(*postFlowState)) {
	probe := sim.base.clone()
	probe.nonNilPaths = maps.Clone(d.nonNilPaths)
	probe.indepNonNil = maps.Clone(d.indepNonNil)
	probe.knownNilPaths = maps.Clone(d.knownNilPaths)
	probe.allElemsNonNil = maps.Clone(d.allElemsNonNil)
	probe.localFreshContainer = maps.Clone(d.localFreshContainer)
	probe.knownSliceLen = maps.Clone(d.knownSliceLen)
	probe.constInitElems = maps.Clone(d.constInitElems)
	probe.sliceBases = maps.Clone(d.sliceBases)
	probe.boolNilLinks = maps.Clone(d.boolNilLinks)
	probe.errLinks = maps.Clone(d.errLinks)
	probe.eqAliases = d.eqAliases.clone()
	for i := range probe.aliases {
		probe.aliases[i].invalidated = false
		for j := range probe.aliases[i].prefixSafe {
			probe.aliases[i].prefixSafe[j] = true
		}
	}
	fn(probe)
	d.nonNilPaths = probe.nonNilPaths
	d.indepNonNil = probe.indepNonNil
	d.knownNilPaths = probe.knownNilPaths
	d.allElemsNonNil = probe.allElemsNonNil
	d.localFreshContainer = probe.localFreshContainer
	d.knownSliceLen = probe.knownSliceLen
	d.constInitElems = probe.constInitElems
	d.sliceBases = probe.sliceBases
	d.boolNilLinks = probe.boolNilLinks
	d.errLinks = probe.errLinks
	d.eqAliases = probe.eqAliases
	for i, a := range probe.aliases {
		if a.invalidated {
			d.aliasDirty[i] = true
		}
		for j, safe := range a.prefixSafe {
			if !safe {
				d.prefixDirty[i][j] = true
			}
		}
	}
}

func (sim *loopBackEdgeSim) applyNodeDirty(node ast.Node, d *loopDirtyState) {
	sim.applyNodeDirtyWithSkip(node, d, nil)
}

func (sim *loopBackEdgeSim) applyNodeDirtyWithSkip(node ast.Node, d *loopDirtyState, skipErrorsAs map[*ast.CallExpr]bool) {
	if node == nil {
		return
	}
	sim.probeInto(d, func(probe *postFlowState) {
		sim.c.applyNodeInvalidationToState(node, probe, false, false, nil, skipErrorsAs)
	})
}

type loopCondBranchState struct {
	dirty     *loopDirtyState
	eqPairs   [][2]guardPath
	uneqPairs [][2]guardPath
}

func (s loopCondBranchState) clone() loopCondBranchState {
	return loopCondBranchState{
		dirty:     s.dirty.clone(),
		eqPairs:   slices.Clone(s.eqPairs),
		uneqPairs: slices.Clone(s.uneqPairs),
	}
}

func joinLoopCondBranchStates(paths *pathTable, a, b loopCondBranchState) loopCondBranchState {
	joined := a.dirty.clone()
	joined.mergeOr(paths, b.dirty)
	return loopCondBranchState{
		dirty:     joined,
		eqPairs:   intersectCondPairs(a.eqPairs, b.eqPairs),
		uneqPairs: intersectCondPairs(a.uneqPairs, b.uneqPairs),
	}
}

func (sim *loopBackEdgeSim) evalLoopCondDirty(cond ast.Expr, in *loopDirtyState) (whenTrue, whenFalse *loopDirtyState) {
	tState, fState := sim.evalLoopCondDirtyBranch(loopCondBranchState{dirty: in.clone()}, cond, true)
	return tState.dirty, fState.dirty
}

func (sim *loopBackEdgeSim) evalLoopCondDirtyBranch(
	in loopCondBranchState,
	cond ast.Expr,
	evalExpr bool,
) (whenTrue, whenFalse loopCondBranchState) {
	info := sim.c.ctx.pkg.TypesInfo
	return evalShortCircuitCond(
		info,
		in,
		cond,
		true,
		false,
		func(s loopCondBranchState) loopCondBranchState { return s.clone() },
		func(a, b loopCondBranchState) loopCondBranchState {
			return joinLoopCondBranchStates(sim.c.ctx.paths, a, b)
		},
		func(cur loopCondBranchState, expr ast.Expr, _, _ bool) (loopCondBranchState, loopCondBranchState) {
			// Atomic sub-expression: apply side effects FIRST, then leaf refinements.
			base := cur.clone()
			if evalExpr {
				branchErrorsAs := collectBranchControlledErrorsAsCalls(info, expr)
				sim.applyNodeDirtyWithSkip(expr, base.dirty, branchErrorsAs)
				if (len(base.eqPairs) > 0 || len(base.uneqPairs) > 0) && condLeafHasPotentialCall(info, expr, branchErrorsAs) {
					base.eqPairs = nil
					base.uneqPairs = nil
				}
			}
			tState := base.clone()
			sim.applyAtomicCondDirty(&tState, expr, true)
			fState := base.clone()
			sim.applyAtomicCondDirty(&fState, expr, false)
			return tState, fState
		},
	)
}

func (d *loopDirtyState) mapRef(scope *funcScopeInfo) mapFlowStateRef {
	return mapFlowStateRef{
		scope:               scope,
		indepNonNil:         d.indepNonNil,
		nonNilPaths:         d.nonNilPaths,
		knownNilPaths:       d.knownNilPaths,
		allElemsNonNil:      d.allElemsNonNil,
		localFreshContainer: d.localFreshContainer,
		knownSliceLen:       d.knownSliceLen,
		constInitElems:      d.constInitElems,
		sliceBases:          d.sliceBases,
		boolNilLinks:        d.boolNilLinks,
		errLinks:            d.errLinks,
		eqAliases:           &d.eqAliases,
	}
}

func (sim *loopBackEdgeSim) applyAtomicCondDirty(st *loopCondBranchState, cond ast.Expr, condTrue bool) {
	d := st.dirty
	impliedNonNil := applyAtomicCondToMapState(
		sim.c.ctx, d.mapRef(sim.c.curScope), &st.eqPairs, &st.uneqPairs, cond, condTrue, true,
		func(vars []*types.Var) {
			sim.probeInto(d, func(probe *postFlowState) {
				for _, ptrVar := range vars {
					sim.c.invalidateStrictSubPathsByVar(ptrVar, probe)
				}
			})
		},
	)
	sim.markLoopDirtyImpliedAliases(impliedNonNil, d)
}

func (sim *loopBackEdgeSim) applyCondDirty(cond ast.Expr, condTrue bool, d *loopDirtyState) {
	tState, fState := sim.evalLoopCondDirtyBranch(loopCondBranchState{dirty: d.clone()}, cond, false)
	if condTrue {
		*d = *tState.dirty
	} else {
		*d = *fState.dirty
	}
}

func (sim *loopBackEdgeSim) walkStmtList(stmts []ast.Stmt, d *loopDirtyState) bool {
	for _, stmt := range stmts {
		if sim.walkStmt(stmt, d) {
			return true
		}
	}
	return false
}

func (sim *loopBackEdgeSim) walkStmt(stmt ast.Stmt, d *loopDirtyState) bool {
	return sim.walkStmtWithLabel(stmt, d, "")
}

func (sim *loopBackEdgeSim) walkStmtWithLabel(stmt ast.Stmt, d *loopDirtyState, stmtLabel string) bool {
	if stmt == nil {
		return false
	}
	info := sim.c.ctx.pkg.TypesInfo
	scope := sim.c.curScope
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return sim.walkStmtList(s.List, d)

	case *ast.ReturnStmt:
		return true

	case *ast.BranchStmt:
		switch s.Tok {
		case token.CONTINUE:
			target := sim
			if s.Label != nil {
				target = nil
				for cur := sim; cur != nil; cur = cur.parent {
					if cur.loopLabel == s.Label.Name {
						target = cur
						break
					}
				}
			}
			if target != nil {
				contD := d.clone()
				if target.post != nil {
					target.walkStmt(target.post, contD)
				}
				target.backEdge.mergeDirtyOr(contD)
				target.recordRangeBackEdgeDemotion(contD)
			}
			return true
		case token.BREAK:
			sim.recordBreakDirty(s.Label, d)
			return true
		case token.GOTO:
			return true
		}
		return false

	case *ast.ExprStmt:
		if kind, arg := matchTestifyRequireCall(info, s.X); kind == requireTrue || kind == requireFalse {
			if call, ok := unwrapParens(s.X).(*ast.CallExpr); ok {
				sim.applyNodeDirty(call.Fun, d)
				for _, a := range call.Args {
					if a == arg {
						tD, fD := sim.evalLoopCondDirty(arg, d)
						if kind == requireTrue {
							*d = *tD
						} else {
							*d = *fD
						}
						continue
					}
					sim.applyNodeDirty(a, d)
				}
				return false
			}
		}
		sim.applyNodeDirty(s.X, d)
		sim.applyTestifyRequireDirty(s.X, d)
		return isTerminatingCall(info, s.X)

	case *ast.IfStmt:
		if s.Init != nil && sim.walkStmt(s.Init, d) {
			return true
		}
		thenD, elseD := sim.evalLoopCondDirty(s.Cond, d)
		thenExits := false
		if s.Body != nil {
			thenExits = sim.walkStmtList(s.Body.List, thenD)
		}
		elseExits := false
		if s.Else != nil {
			elseExits = sim.walkStmt(s.Else, elseD)
		}

		switch {
		case thenExits && elseExits:
			return true
		case thenExits:
			*d = *elseD
		case elseExits:
			*d = *thenD
		default:
			thenD.mergeOr(sim.c.ctx.paths, elseD)
			*d = *thenD
		}
		return false

	case *ast.AssignStmt:
		isDirect := (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs)
		for _, rhs := range s.Rhs {
			sim.applyNodeDirty(rhs, d)
		}
		var rhsFlowNonNil []bool
		var rhsIndepNonNil []bool
		var rhsKnownNil []bool
		var rhsContainers []containerElemsInfo
		var rhsSliceBases [][]pathID
		var preBoolLinks map[*types.Var]*boolGuardLink
		var preIndepKnown func(guardPath) bool
		var preKnownNil func(guardPath) bool
		preEq := d.eqAliases.clone()
		preSliceBases := maps.Clone(d.sliceBases)
		var eqBindings []directCopyEqBinding
		if isDirect {
			rhsFlowNonNil = make([]bool, len(s.Rhs))
			rhsIndepNonNil = make([]bool, len(s.Rhs))
			rhsKnownNil = make([]bool, len(s.Rhs))
			rhsContainers = make([]containerElemsInfo, len(s.Rhs))
			rhsSliceBases = make([][]pathID, len(s.Rhs))
			containerEnv := postContainerElemsEnv(info, sim.c.ctx.paths, preEq, d.indepNonNil, d.allElemsNonNil, d.knownSliceLen, d.constInitElems, d.knownNilPaths, sim.c.ctx.pkgNonNilVars)
			for i, rhs := range s.Rhs {
				rhsFlowNonNil[i] = sim.c.isExprFlowNonNil(rhs, d.nonNilPaths, preEq, d.allElemsNonNil, d.constInitElems, d.knownNilPaths)
				rhsIndepNonNil[i] = sim.c.isExprFlowNonNil(rhs, d.indepNonNil, preEq, d.allElemsNonNil, d.constInitElems, d.knownNilPaths)
				rhsKnownNil[i] = sim.c.isExprFlowKnownNil(rhs, d.knownNilPaths)
				rhsContainers[i] = evalContainerElemsExpr(containerEnv, rhs, info.TypeOf(s.Lhs[i]))
				rhsSliceBases[i] = evalSliceBasesForRHS(info, sim.c.ctx.paths, preEq, preSliceBases, rhs)
			}
			preBoolLinks = maps.Clone(d.boolNilLinks)
			preIndepKnown = knownNonNilFromMap(sim.c.ctx.paths, d.indepNonNil, sim.c.ctx.pkgNonNilVars, preEq)
			preKnownNil = knownNilFromMap(sim.c.ctx.paths, d.knownNilPaths, preEq)
			eqBindings = collectDirectCopyEqBindings(
				info, scope, sim.c.ctx.paths, preEq, preSliceBases, s.Lhs, s.Rhs,
				func(id pathID) []pathID { return eqPartitionSorted(preEq, id) },
				nil,
			)
		}
		for i, lhs := range s.Lhs {
			var rhsExpr ast.Expr
			rhsNonNil := false
			rhsIndep := false
			rhsNil := false
			var rhsContainer containerElemsInfo
			var rhsSliceBase []pathID
			if isDirect {
				rhsExpr = s.Rhs[i]
				rhsNonNil = rhsFlowNonNil[i]
				rhsIndep = rhsIndepNonNil[i]
				rhsNil = rhsKnownNil[i]
				rhsContainer = rhsContainers[i]
				rhsSliceBase = rhsSliceBases[i]
				if isEscapingAssignLHS(lhs) {
					sim.probeInto(d, func(probe *postFlowState) {
						sim.c.applyStorageEscapeInvalidation(rhsExpr, probe)
					})
				}
			}
			_, isSelfAppend := isDirectSelfAppend(info, lhs, rhsExpr)
			var writeTargets []guardPath
			var starBases []guardPath
			if star, isStar := unwrapParens(lhs).(*ast.StarExpr); isStar {
				if bp, st := resolveGuardPath(info, star.X); st == pathOK && !bp.isMap {
					for _, id := range expandEqPathsWithPrefixes(sim.c.ctx.paths, preEq, sim.c.ctx.paths.intern(bp)) {
						if gp := sim.c.ctx.paths.get(id); gp.root != nil && !containsGuardPath(starBases, gp) {
							starBases = append(starBases, gp)
						}
					}
				}
			} else if lp, st := decomposePath(info, lhs); st == pathOK {
				if !isSelfAppend && isTrackedContainerBaseType(lp.typ) {
					removeSliceBaseInMap(d.sliceBases, sim.c.ctx.paths.intern(lp))
				}
				writeTargets = expandStorageWriteTargets(sim.c.ctx.paths, preEq, lp)
			}
			for _, wt := range writeTargets {
				wtID := sim.c.ctx.paths.intern(wt)
				if sb := removePathID(rhsSliceBase, wtID); len(sb) > 0 {
					if d.sliceBases == nil {
						d.sliceBases = make(map[pathID][]pathID)
					}
					d.sliceBases[wtID] = sb
				} else {
					delete(d.sliceBases, wtID)
				}
			}
			rhsLit := extractCompositeLit(info, rhsExpr)
			preIndepForLit := maps.Clone(d.indepNonNil)
			updateNonNilPathsForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsNonNil, writeTargets, starBases, d.nonNilPaths)
			updateNonNilPathsForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsIndep, writeTargets, starBases, d.indepNonNil)
			updateAllElemsNonNilForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsIndep, writeTargets, starBases, preIndepForLit, rhsContainer, d.allElemsNonNil, d.knownSliceLen, d.constInitElems)
			for _, wt := range writeTargets {
				wtID := sim.c.ctx.paths.intern(wt)
				if rhsContainer.localFreshContainer && sim.c.isPostUnescapedLocalStorage(wt) {
					d.localFreshContainer[wtID] = true
				} else {
					delete(d.localFreshContainer, wtID)
				}
			}
			updateKnownNilPathsForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsNil && !rhsNonNil, writeTargets, starBases, d.knownNilPaths)
			killBoolNilLinksForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, d.boolNilLinks)
			killErrLinksForAssignLHSWithEq(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, d.errLinks)
			killEqPartitionForAssignLHS(info, scope, sim.c.ctx.paths, lhs, rhsExpr, &d.eqAliases, preSliceBases)
			if isSelfAppend {
				continue
			}
			for k, a := range sim.base.aliases {
				if a.stopped && !a.isLiveStoppedForJoin() {
					continue
				}
				litCoversDirect := false
				if isDirect && rhsLit != nil {
					for _, wt := range writeTargets {
						if a.path.hasStrictPrefix(wt) && compositeLitPathGuaranteedNonNil(info, wt, rhsLit, nil, a.path) {
							litCoversDirect = true
							break
						}
					}
				}
				if isDirect && (litCoversDirect || (rhsNonNil && (exprMatchesPath(info, lhs, a.path) || containsGuardPath(writeTargets, a.path)))) {
					d.aliasDirty[k] = false
				} else if isDirect && rhsLit != nil && len(starBases) > 0 {
					starHit := false
					starSafe := false
					for _, sb := range starBases {
						if a.path.hasStrictPrefix(sb) {
							starHit = true
							if compositeLitPathGuaranteedNonNil(info, sb, rhsLit, nil, a.path) {
								starSafe = true
							}
							break
						}
					}
					if starHit {
						d.aliasDirty[k] = !starSafe
					} else if pathInvalidatedByWriteTargets(a.path, writeTargets) || assignLHSMayInvalidateTargetWithEq(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsNonNil, a.path) {
						d.aliasDirty[k] = true
					}
				} else if pathInvalidatedByWriteTargets(a.path, writeTargets) || assignLHSMayInvalidateTargetWithEq(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsNonNil, a.path) {
					d.aliasDirty[k] = true
				}
				for j, pref := range a.prefixes {
					if isDirect && rhsNonNil && (exprMatchesPath(info, lhs, pref) || containsGuardPath(writeTargets, pref)) {
						d.prefixDirty[k][j] = false
					} else if pathInvalidatedByWriteTargets(pref, writeTargets) || assignLHSMayInvalidateTargetWithEq(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsNonNil, pref) {
						d.prefixDirty[k][j] = true
					}
				}
			}
		}
		if isDirect {
			recordBoolNilLinksForDirectAssignWithKnown(info, scope, sim.c.ctx.paths, preEq, s.Lhs, s.Rhs, preBoolLinks, preIndepKnown, preKnownNil, &d.boolNilLinks)
			applyDirectCopyEqBindings(info, scope, sim.c.ctx.paths, preEq, preSliceBases, s.Lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
				linkEqPartitionGroupWithOrigins(&d.eqAliases, group, origins, preEq)
			})
		} else if len(s.Lhs) >= 2 && len(s.Rhs) == 1 {
			recordMultiReturnErrLinks(info, sim.c.ctx.paths, preEq, s.Lhs, s.Rhs, &d.errLinks)
			if len(s.Lhs) == 2 {
				recordMapCommaOkBoolLink(info, scope, sim.c.ctx.paths, preEq, s.Lhs, s.Rhs, &d.boolNilLinks)
				linkCommaOkMapEqInPartition(info, scope, sim.c.ctx.paths, preEq, s.Lhs, s.Rhs[0], &d.eqAliases)
			}
		}
		return false

	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return false
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			if len(vs.Values) == 0 {
				for _, name := range vs.Names {
					if v, ok := isPtrOrMapVar(info, name); ok {
						id := sim.c.ctx.paths.bareVar(v)
						d.knownNilPaths[id] = true
						if mp, isMap := v.Type().Underlying().(*types.Map); isMap && isPtrOrMapType(mp.Elem()) {
							d.allElemsNonNil[id] = true
							d.localFreshContainer[id] = true
							d.knownSliceLen[id] = 0
						}
					} else if v, ok := info.ObjectOf(name).(*types.Var); ok && v.Type() != nil {
						id := sim.c.ctx.paths.bareVar(v)
						switch u := v.Type().Underlying().(type) {
						case *types.Slice:
							if isPtrOrMapType(u.Elem()) {
								d.allElemsNonNil[id] = true
								d.localFreshContainer[id] = true
								d.knownSliceLen[id] = 0
							}
						case *types.Array:
							if u.Len() == 0 && isPtrOrMapType(u.Elem()) {
								d.allElemsNonNil[id] = true
								d.knownSliceLen[id] = 0
							}
						}
					}
				}
				continue
			}
			for _, val := range vs.Values {
				sim.applyNodeDirty(val, d)
			}
			if len(vs.Names) == len(vs.Values) {
				preBoolLinks := maps.Clone(d.boolNilLinks)
				preEq := d.eqAliases.clone()
				preSliceBases := maps.Clone(d.sliceBases)
				preIndepKnown := knownNonNilFromMap(sim.c.ctx.paths, d.indepNonNil, sim.c.ctx.pkgNonNilVars, preEq)
				preKnownNil := knownNilFromMap(sim.c.ctx.paths, d.knownNilPaths, preEq)
				lhs := make([]ast.Expr, len(vs.Names))
				rhsNonNil := make([]bool, len(vs.Values))
				rhsIndep := make([]bool, len(vs.Values))
				rhsNil := make([]bool, len(vs.Values))
				rhsContainers := make([]containerElemsInfo, len(vs.Values))
				rhsSliceBases := make([][]pathID, len(vs.Values))
				containerEnv := postContainerElemsEnv(info, sim.c.ctx.paths, preEq, d.indepNonNil, d.allElemsNonNil, d.knownSliceLen, d.constInitElems, d.knownNilPaths, sim.c.ctx.pkgNonNilVars)
				for i, val := range vs.Values {
					lhs[i] = vs.Names[i]
					rhsNonNil[i] = sim.c.isExprFlowNonNil(val, d.nonNilPaths, preEq, d.allElemsNonNil, d.constInitElems, d.knownNilPaths)
					rhsIndep[i] = sim.c.isExprFlowNonNil(val, d.indepNonNil, preEq, d.allElemsNonNil, d.constInitElems, d.knownNilPaths)
					rhsNil[i] = sim.c.isExprFlowKnownNil(val, d.knownNilPaths)
					rhsContainers[i] = evalContainerElemsExpr(containerEnv, val, info.TypeOf(vs.Names[i]))
					rhsSliceBases[i] = evalSliceBasesForRHS(info, sim.c.ctx.paths, preEq, preSliceBases, val)
				}
				eqBindings := collectDirectCopyEqBindings(
					info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, vs.Values,
					func(id pathID) []pathID { return eqPartitionSorted(preEq, id) },
					nil,
				)
				for i, name := range vs.Names {
					if gp, st := resolveGuardPath(info, name); st == pathOK {
						id := sim.c.ctx.paths.intern(gp)
						if rhsNonNil[i] {
							d.nonNilPaths[id] = true
						}
						if rhsIndep[i] {
							d.indepNonNil[id] = true
						}
						if rhsNil[i] && !rhsNonNil[i] {
							d.knownNilPaths[id] = true
						}
					}
					if lp, st := decomposePath(info, name); st == pathOK {
						id := sim.c.ctx.paths.intern(lp)
						if sb := removePathID(rhsSliceBases[i], id); len(sb) > 0 {
							if d.sliceBases == nil {
								d.sliceBases = make(map[pathID][]pathID)
							}
							d.sliceBases[id] = sb
						}
						if rhsContainers[i].hasAllElemsNonNil() {
							d.allElemsNonNil[id] = true
						}
						if rhsContainers[i].localFreshContainer && sim.c.isPostUnescapedLocalStorage(lp) {
							d.localFreshContainer[id] = true
						}
						if rhsContainers[i].knownLenPlusOne > 0 {
							d.knownSliceLen[id] = rhsContainers[i].knownLenPlusOne - 1
						}
						if mask := rhsContainers[i].initConstIndices | rhsContainers[i].softInitConstIndices; mask != 0 {
							d.constInitElems[id] = mask
						}
					}
					if lit := extractCompositeLit(info, vs.Values[i]); lit != nil {
						if bp, ok := structAssignTargetPath(info, name); ok {
							markCompositeLitNonNilPaths(info, sim.c.ctx.paths, bp, lit, nil, d.nonNilPaths, nil)
							markCompositeLitNonNilPaths(info, sim.c.ctx.paths, bp, lit, nil, d.indepNonNil, nil)
							markCompositeLitAllElemsNonNil(info, sim.c.ctx.paths, bp, lit, nil, d.indepNonNil, d.allElemsNonNil, d.knownSliceLen, d.constInitElems)
						}
					}
				}
				recordBoolNilLinksForDirectAssignWithKnown(info, scope, sim.c.ctx.paths, preEq, lhs, vs.Values, preBoolLinks, preIndepKnown, preKnownNil, &d.boolNilLinks)
				applyDirectCopyEqBindings(info, scope, sim.c.ctx.paths, preEq, preSliceBases, lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
					linkEqPartitionGroupWithOrigins(&d.eqAliases, group, origins, preEq)
				})
			}
		}
		return false

	case *ast.SwitchStmt:
		if s.Init != nil && sim.walkStmt(s.Init, d) {
			return true
		}
		sim.applyNodeDirty(s.Tag, d)
		if s.Body == nil {
			return false
		}
		col := &loopDirtyBreakCollector{}
		sim.breakStack = append(sim.breakStack, loopBreakTarget{label: stmtLabel, collector: col})
		exited := sim.walkSwitchClauses(s.Tag, s.Body.List, d, col, true)
		sim.breakStack = sim.breakStack[:len(sim.breakStack)-1]
		return exited

	case *ast.TypeSwitchStmt:
		if s.Init != nil && sim.walkStmt(s.Init, d) {
			return true
		}
		sim.applyNodeDirty(s.Assign, d)
		if s.Body == nil {
			return false
		}
		col := &loopDirtyBreakCollector{}
		sim.breakStack = append(sim.breakStack, loopBreakTarget{label: stmtLabel, collector: col})
		exited := sim.walkSwitchClauses(nil, s.Body.List, d, col, false)
		sim.breakStack = sim.breakStack[:len(sim.breakStack)-1]
		return exited

	case *ast.SelectStmt:
		if s.Body == nil {
			return false
		}
		// Per Go spec, evaluate all clause channel and send-value operands
		// once in source order upon entering select before cloning per case.
		for _, item := range s.Body.List {
			cc, ok := item.(*ast.CommClause)
			if !ok || cc.Comm == nil {
				continue
			}
			for _, op := range selectCommEntryOperands(cc.Comm) {
				if op != nil {
					sim.applyNodeDirty(op, d)
				}
			}
		}
		col := &loopDirtyBreakCollector{}
		sim.breakStack = append(sim.breakStack, loopBreakTarget{label: stmtLabel, collector: col})
		var surviving []*loopDirtyState
		for _, item := range s.Body.List {
			cc, ok := item.(*ast.CommClause)
			if !ok {
				continue
			}
			commD := d.clone()
			if cc.Comm != nil {
				sim.applySelectCommSelectedDirty(cc.Comm, commD)
			}
			exited := sim.walkStmtList(cc.Body, commD)
			if !exited {
				surviving = append(surviving, commD)
			}
		}
		sim.breakStack = sim.breakStack[:len(sim.breakStack)-1]
		surviving = append(surviving, col.states...)
		if len(surviving) == 0 {
			return true
		}
		merged := surviving[0]
		for _, next := range surviving[1:] {
			merged.mergeOr(sim.c.ctx.paths, next)
		}
		*d = *merged
		return false

	case *ast.ForStmt:
		return sim.walkNestedForStmt(s, stmtLabel, d)

	case *ast.RangeStmt:
		return sim.walkNestedRangeStmt(s, stmtLabel, d)

	case *ast.LabeledStmt:
		lbl := ""
		if s.Label != nil {
			lbl = s.Label.Name
		}
		return sim.walkStmtWithLabel(s.Stmt, d, lbl)

	default:
		sim.applyNodeDirty(s, d)
		return false
	}
}

func (sim *loopBackEdgeSim) applySelectCommSelectedDirty(comm ast.Stmt, d *loopDirtyState) {
	switch s := comm.(type) {
	case *ast.SendStmt:
		sim.probeInto(d, func(probe *postFlowState) {
			sim.c.recordPostSendClosuresAndAddrs(s.Chan, s.Value, probe)
			sim.c.applyStorageEscapeInvalidation(s.Value, probe)
			sim.c.demotePostStateForNonTargetingOp(probe)
		})
	case *ast.ExprStmt:
		sim.probeInto(d, func(probe *postFlowState) {
			sim.c.demotePostStateForNonTargetingOp(probe)
		})
	case *ast.AssignStmt:
		sim.probeInto(d, func(probe *postFlowState) {
			sim.c.demotePostStateForNonTargetingOp(probe)
		})
		for _, lhs := range s.Lhs {
			if _, isID := unwrapParens(lhs).(*ast.Ident); !isID {
				sim.applyNodeDirty(lhs, d)
			}
		}
		sim.walkStmt(&ast.AssignStmt{Lhs: s.Lhs, TokPos: s.TokPos, Tok: s.Tok}, d)
	}
}

func (sim *loopBackEdgeSim) walkSwitchClauses(
	tag ast.Expr,
	stmts []ast.Stmt,
	d *loopDirtyState,
	breakCol *loopDirtyBreakCollector,
	refineConds bool,
) bool {
	remaining := d.clone()
	caseEntries := make(map[int]*loopDirtyState, len(stmts))
	if refineConds {
		for idx, item := range stmts {
			cc, ok := item.(*ast.CaseClause)
			if !ok || len(cc.List) == 0 {
				continue
			}
			var matchEdges []*loopDirtyState
			for _, expr := range cc.List {
				if tag == nil {
					exprD, nextRemaining := sim.evalLoopCondDirty(expr, remaining)
					matchEdges = append(matchEdges, exprD)
					remaining = nextRemaining
					continue
				}
				sim.applyNodeDirtyWithSkip(expr, remaining, nil)
				exprD := remaining.clone()
				cond := switchCaseCondExpr(tag, expr)
				sim.applyCondDirty(cond, true, exprD)
				matchEdges = append(matchEdges, exprD)
				sim.applyCondDirty(cond, false, remaining)
			}
			if len(matchEdges) > 0 {
				joined := matchEdges[0]
				for _, next := range matchEdges[1:] {
					joined.mergeOr(sim.c.ctx.paths, next)
				}
				caseEntries[idx] = joined
			}
		}
	}

	var surviving []*loopDirtyState
	hasDefault := false
	var prevFallthrough *loopDirtyState
	for idx, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}
		var caseD *loopDirtyState
		if len(cc.List) == 0 {
			hasDefault = true
			caseD = remaining.clone()
		} else if entry := caseEntries[idx]; entry != nil {
			caseD = entry
		} else {
			caseD = d.clone()
		}
		if prevFallthrough != nil {
			caseD.mergeOr(sim.c.ctx.paths, prevFallthrough)
		}
		exited := sim.walkStmtList(cc.Body, caseD)
		if !exited && caseClauseEndsWithFallthrough(cc.Body) {
			prevFallthrough = caseD
			continue
		}
		prevFallthrough = nil
		if !exited {
			surviving = append(surviving, caseD)
		}
	}
	if breakCol != nil {
		surviving = append(surviving, breakCol.states...)
	}
	if !hasDefault {
		surviving = append(surviving, remaining)
	}
	if len(surviving) == 0 {
		return true
	}
	merged := surviving[0]
	for _, next := range surviving[1:] {
		merged.mergeOr(sim.c.ctx.paths, next)
	}
	*d = *merged
	return false
}

func nodeHasUnprotectedUse(info *types.Info, node ast.Node, target guardPath) bool {
	if node == nil {
		return false
	}
	found := false
	calledSels := make(map[*ast.SelectorExpr]bool)
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				if nodeHasUnprotectedUse(info, x.X, target) {
					found = true
					return false
				}
				if !condImpliesPathNilState(info, x.X, target, x.Op == token.LAND, true) &&
					nodeHasUnprotectedUse(info, x.Y, target) {
					found = true
				}
				return false
			}
		}
		if isUseOfPath(info, n, target, calledSels) {
			found = true
			return false
		}
		return true
	})
	return found
}

func (sim *loopBackEdgeSim) markLoopDirtyImpliedAliases(impliedNonNil map[pathID]bool, d *loopDirtyState) {
	for i, a := range sim.base.aliases {
		if a.stopped && !a.isLiveStoppedForJoin() {
			continue
		}
		if impliedNonNil[sim.c.ctx.paths.intern(a.path)] {
			d.aliasDirty[i] = false
		}
		for j, pref := range a.prefixes {
			if impliedNonNil[sim.c.ctx.paths.intern(pref)] {
				d.prefixDirty[i][j] = false
			}
		}
	}
}

func (sim *loopBackEdgeSim) applyTestifyRequireDirty(expr ast.Expr, d *loopDirtyState) {
	applyTestifyRequireToMapState(
		sim.c.ctx, d.mapRef(sim.c.curScope), expr,
		func(implied map[pathID]bool) { sim.markLoopDirtyImpliedAliases(implied, d) },
		func(arg ast.Expr, condTrue bool) { sim.applyCondDirty(arg, condTrue, d) },
	)
}

func runFactsOnlyPruned(ctx *fileGuardCtx, guardStmt *ast.IfStmt, fn func()) {
	savedFactsOnly := ctx.factsOnly
	savedPrune := ctx.pruneGuard
	savedFrames := ctx.enclosingFrames
	savedBreaks := ctx.breakStack
	savedConts := ctx.continueStack
	savedLoops := ctx.activeLoops
	savedReturns := ctx.returnExitFacts
	savedDefers := ctx.iifeDeferCalls
	savedRecoverDefer := ctx.iifeHasRecoverDefer
	savedExplicitRecover := ctx.iifeHasExplicitRecover

	ctx.factsOnly = true
	ctx.pruneGuard = guardStmt
	ctx.enclosingFrames = nil
	ctx.breakStack = nil
	ctx.continueStack = nil
	ctx.activeLoops = make(map[ast.Node]bool)
	ctx.returnExitFacts = nil
	ctx.iifeDeferCalls = nil
	ctx.iifeHasRecoverDefer = false
	ctx.iifeHasExplicitRecover = false

	fn()

	ctx.factsOnly = savedFactsOnly
	ctx.pruneGuard = savedPrune
	ctx.enclosingFrames = savedFrames
	ctx.breakStack = savedBreaks
	ctx.continueStack = savedConts
	ctx.activeLoops = savedLoops
	ctx.returnExitFacts = savedReturns
	ctx.iifeDeferCalls = savedDefers
	ctx.iifeHasRecoverDefer = savedRecoverDefer
	ctx.iifeHasExplicitRecover = savedExplicitRecover
}

func evalOtherIfExits(ctx *fileGuardCtx, f enclosingFrame, guardStmt *ast.IfStmt) []map[pathID]ptrFacts {
	var exits []map[pathID]ptrFacts
	runFactsOnlyPruned(ctx, guardStmt, func() {
		thenFacts, thenReach, elseFacts, elseReach := evalCondFactsReachable(ctx, f.entryFacts, f.ifStmt.Cond)
		if thenReach {
			if f.ifStmt.Body != nil {
				thenOut, thenExited := scanStmtListGuards(ctx, f.ifStmt.Body.List, thenFacts)
				if !thenExited {
					exits = append(exits, thenOut)
				}
			} else {
				exits = append(exits, thenFacts)
			}
		}

		if elseReach {
			if f.ifStmt.Else == nil {
				exits = append(exits, elseFacts)
			} else {
				elseOut, elseExited := scanNestedStmtGuards(ctx, f.ifStmt.Else, elseFacts)
				if !elseExited {
					exits = append(exits, elseOut)
				}
			}
		}
	})
	return exits
}

func evalOtherSwitchExits(ctx *fileGuardCtx, f enclosingFrame, guardStmt *ast.IfStmt) []map[pathID]ptrFacts {
	var exits []map[pathID]ptrFacts
	runFactsOnlyPruned(ctx, guardStmt, func() {
		col := &loopBreakCollector{}
		ctx.breakStack = []breakTarget{{label: f.label, collector: col}}
		caseExits, remaining, remainingReach, hasDefault := scanCaseClauses(ctx, f.caseClauses, maps.Clone(f.swBaseFacts), f.swTag, f.refineConds, f.switchNode, f.label)
		exits = append(exits, caseExits...)
		exits = append(exits, col.breakFacts...)
		if !hasDefault && remainingReach {
			exits = append(exits, remaining)
		}
	})
	return exits
}

func evalFallthroughDirectEntry(f enclosingFrame, caseIdx int) map[pathID]ptrFacts {
	if caseIdx < 0 || caseIdx >= len(f.caseClauses) {
		return f.swBaseFacts
	}
	cc, ok := f.caseClauses[caseIdx].(*ast.CaseClause)
	if !ok {
		return f.swBaseFacts
	}
	if len(cc.List) == 0 {
		if f.refineConds {
			return f.swRemaining
		}
		return f.swBaseFacts
	}
	if f.refineConds && f.caseEntries[caseIdx] != nil {
		return f.caseEntries[caseIdx]
	}
	return f.swBaseFacts
}

func evalOtherSelectExits(ctx *fileGuardCtx, f enclosingFrame, guardStmt *ast.IfStmt) []map[pathID]ptrFacts {
	if f.selectStmt == nil || f.selectStmt.Body == nil {
		return nil
	}
	var exits []map[pathID]ptrFacts
	runFactsOnlyPruned(ctx, guardStmt, func() {
		col := &loopBreakCollector{}
		ctx.breakStack = []breakTarget{{label: f.label, collector: col}}
		commExits := scanCommClauses(ctx, f.selectStmt.Body.List, maps.Clone(f.selBaseFacts), f.selectStmt, f.label)
		exits = append(exits, commExits...)
		exits = append(exits, col.breakFacts...)
	})
	return exits
}

func buildForIterBodyFacts(ctx *fileGuardCtx, s *ast.ForStmt, headFacts map[pathID]ptrFacts) map[pathID]ptrFacts {
	if s.Cond != nil {
		if exprMayPanic(ctx.pkg.TypesInfo, s.Cond) {
			ctx.recordExplicitRecoverPrePanic(headFacts)
		}
		out, _ := evalCondFacts(ctx, headFacts, s.Cond)
		return out
	}
	return maps.Clone(headFacts)
}

func invalidateRangeHeaderTarget(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs ast.Expr) {
	if lhs == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	recordUnconditionalDerefs(ctx, facts, lhs)
	applyClosureCallsInExpr(ctx, facts, lhs, callSiteNormal)
	invalidateAddrTakenVars(ctx, facts, lhs, addrEscapeNone)
	preEq := eqPartitionFromFacts(facts)
	switch ul := unwrapParens(lhs).(type) {
	case *ast.Ident:
		if ul.Name != "_" {
			if v, ok := info.ObjectOf(ul).(*types.Var); ok {
				invalidateVarAndDerivedPaths(ctx, facts, v)
			}
		}
	case *ast.SelectorExpr:
		lp, lpOK := decomposePath(info, ul)
		if lpOK == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
		}
		if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
			invalidateFieldAliases(ctx, facts, ul, nil, false, false)
		}
		if lpOK == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
			for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, lp) {
				deleteFact(facts, ctx.paths.intern(wt))
			}
		}
	case *ast.IndexExpr:
		baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, ul.X)
		lp, lpOK := decomposePath(info, ul)
		if lpOK == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, lp)
		} else if base, bst := decomposePath(info, baseExpr); bst == pathOK {
			recordValueStructDivergenceInFacts(ctx.paths, facts, base)
		}
		if base, st := decomposePath(info, baseExpr); st == pathOK {
			writtenKey, hasConstKey := constantIndexKey(info, ul.Index)
			if isInlineSlice {
				hasConstKey = false
			}
			invalidateIndexedSiblings(ctx, facts, base, writtenKey, hasConstKey, false, false, isInlineSlice)
		}
		if lpOK == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
			for _, wt := range expandStorageWriteTargets(ctx.paths, preEq, lp) {
				if isPtrOrMapType(wt.typ) && hasElemsZeroNilPrefix(ctx, wt, facts) {
					resetFact(facts, ctx.paths.intern(wt), ptrFacts{zeroElemOverwritten: true})
				} else {
					deleteFact(facts, ctx.paths.intern(wt))
				}
			}
		}
	case *ast.StarExpr:
		invalidateStarWritePaths(ctx, facts, ul, nil, false, false)
	}
}

func applyRangeValueSliceBasesToFacts(
	ctx *fileGuardCtx,
	s *ast.RangeStmt,
	preEq eqPartition,
	preSliceBases map[pathID][]pathID,
	facts map[pathID]ptrFacts,
) {
	if ctx == nil || s == nil || facts == nil {
		return
	}
	bindings := collectRangeValueSliceBaseBindings(ctx.pkg.TypesInfo, ctx.paths, preEq, preSliceBases, s)
	for dstID, bases := range bindings {
		if len(bases) == 0 {
			continue
		}
		pf := facts[dstID]
		pf.sliceBases = unionSortedPathIDs(pf.sliceBases, removePathID(bases, dstID))
		if !pf.isEmpty() {
			facts[dstID] = pf
		}
	}
}

func buildRangeIter0BodyFacts(ctx *fileGuardCtx, s *ast.RangeStmt, preLoopFacts map[pathID]ptrFacts) map[pathID]ptrFacts {
	out := maps.Clone(preLoopFacts)
	if isChanOrFuncRange(ctx.pkg.TypesInfo, s) {
		demoteFactsForNonTargetingOp(ctx, out)
	}
	applyRangeMapEntryNonNil(ctx, s, out)
	if assignLHSMayPanic(ctx.pkg.TypesInfo, s.Key) || assignLHSMayPanic(ctx.pkg.TypesInfo, s.Value) {
		ctx.recordExplicitRecoverPrePanic(out)
	}
	preEq := eqPartitionFromFacts(out)
	preSB := sliceBasesFromFacts(out)
	invalidateRangeHeaderTarget(ctx, out, s.Key)
	invalidateRangeHeaderTarget(ctx, out, s.Value)
	applyRangeValueCompositeLitFacts(ctx, s, preLoopFacts, out)
	applyRangeValueSliceBasesToFacts(ctx, s, preEq, preSB, out)
	applyRangeBodyEntryEqLink(ctx, s, out)
	return out
}

func rangeLoopBodyFallbackDemotionForRange(ctx *fileGuardCtx, s *ast.RangeStmt) linkDemotion {
	if ctx == nil || s == nil {
		return 0
	}
	_, elemPath, containerPath, isValueArray, ok := resolveRangeElemEqPaths(ctx.pkg.TypesInfo, s)
	if !ok || rangeLoopSuppressesBodyEntryLink(ctx.pkg.TypesInfo, ctx.funcScope, ctx.paths, s, containerPath, isValueArray) {
		return 0
	}
	return rangeLoopBodyFallbackDemotionInScope(ctx.pkg.TypesInfo, ctx.funcScope, ctx.pkgNonNilVars, s, containerPath, elemPath)
}

func rangeLoopBodyFallbackDemotionInScope(
	info *types.Info,
	scope *funcScopeInfo,
	pkgNonNilVars map[*types.Var]string,
	s *ast.RangeStmt,
	containerPath guardPath,
	elemPath guardPath,
) linkDemotion {
	if info == nil || s == nil || s.Body == nil {
		return 0
	}
	elemUnescaped := isUnescapedLocalStorageInScope(scope, pkgNonNilVars, elemPath)
	var dem linkDemotion
	if isChanOrFuncRange(info, s) && !elemUnescaped {
		dem |= linkNonTargeting
	}
	ast.Inspect(s.Body, func(n ast.Node) bool {
		if n == nil || (dem&(linkTargeting|linkNonTargeting)) == (linkTargeting|linkNonTargeting) {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if scope != nil {
				if _, isSync := scope.syncIIFEs[x]; isSync {
					return true
				}
			}
			return false
		case *ast.CallExpr:
			if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
				return true
			}
			if op, c, matched := resolveContainerMutationCall(info, x); matched && (op == "delete" || op == "clear") && c.equal(containerPath) {
				dem |= linkTargeting
			}
			if _, c, matched := resolveSliceAppendOrCopyCall(info, x); matched && c.equal(containerPath) {
				dem |= linkTargeting
			}
			if _, isBuiltin := resolveBuiltinCallName(info, x); !isBuiltin {
				if !elemUnescaped {
					dem |= linkNonTargeting
				}
				for _, arg := range x.Args {
					baseExpr, _ := unwrapSliceBaseExpr(info, arg)
					if u, isU := unwrapParens(baseExpr).(*ast.UnaryExpr); isU && u.Op == token.AND {
						baseExpr = unwrapParens(u.X)
					}
					if ap, st := decomposePath(info, baseExpr); st == pathOK && (ap.equal(containerPath) || containerPath.hasPrefix(ap) || ap.hasPrefix(containerPath)) {
						dem |= linkTargeting
					}
				}
			}
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr); isIdx {
					baseExpr, _ := unwrapSliceBaseExpr(info, idx.X)
					if base, st := decomposePath(info, baseExpr); st == pathOK && base.equal(containerPath) {
						dem |= linkTargeting
					}
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.ARROW && !elemUnescaped {
				dem |= linkNonTargeting
			}
		case *ast.SendStmt:
			if !elemUnescaped {
				dem |= linkNonTargeting
			}
		}
		return true
	})
	return dem
}

func rangeBackEdgeLinkDemotion(ctx *fileGuardCtx, s *ast.RangeStmt, edge map[pathID]ptrFacts) linkDemotion {
	if ctx == nil || s == nil {
		return 0
	}
	valPath, elemPath, containerPath, isValueArray, ok := resolveRangeElemEqPaths(ctx.pkg.TypesInfo, s)
	if !ok || rangeLoopSuppressesBodyEntryLink(ctx.pkg.TypesInfo, ctx.funcScope, ctx.paths, s, containerPath, isValueArray) {
		return 0
	}
	valID := ctx.paths.intern(valPath)
	elemID := ctx.paths.intern(elemPath)
	if slices.Contains(edge[valID].eqAliases, elemID) {
		return lookupPeerDemotion(edge[valID].eqDemotion, elemID) & (linkTargeting | linkNonTargeting)
	}
	return rangeLoopBodyFallbackDemotionInScope(ctx.pkg.TypesInfo, ctx.funcScope, ctx.pkgNonNilVars, s, containerPath, elemPath)
}

func buildRangeBackEdgeBodyFacts(ctx *fileGuardCtx, s *ast.RangeStmt, preLoopFacts, edge map[pathID]ptrFacts) map[pathID]ptrFacts {
	out := maps.Clone(edge)
	if isChanOrFuncRange(ctx.pkg.TypesInfo, s) {
		demoteFactsForNonTargetingOp(ctx, out)
	}
	backEdgeDem := rangeBackEdgeLinkDemotion(ctx, s, out)
	if assignLHSMayPanic(ctx.pkg.TypesInfo, s.Key) || assignLHSMayPanic(ctx.pkg.TypesInfo, s.Value) {
		ctx.recordExplicitRecoverPrePanic(out)
	}
	preEq := eqPartitionFromFacts(out)
	preSB := unionSliceBaseMaps(sliceBasesFromFacts(preLoopFacts), sliceBasesFromFacts(out))
	invalidateRangeHeaderTarget(ctx, out, s.Key)
	invalidateRangeHeaderTarget(ctx, out, s.Value)
	applyRangeValueCompositeLitFacts(ctx, s, preLoopFacts, out)
	applyRangeValueSliceBasesToFacts(ctx, s, preEq, preSB, out)
	applyRangeBodyEntryEqLinkWithDemotion(ctx, s, out, backEdgeDem)
	return out
}

const maxLoopFactsPasses = 4

type collectorLenSnap struct {
	col *loopBreakCollector
	n   int
}

func snapshotStackCollectors(stack []breakTarget) []collectorLenSnap {
	var snaps []collectorLenSnap
	for _, bt := range stack {
		if bt.collector != nil {
			snaps = append(snaps, collectorLenSnap{col: bt.collector, n: len(bt.collector.breakFacts)})
		}
	}
	return snaps
}

func restoreStackCollectors(snaps []collectorLenSnap) {
	for _, sn := range snaps {
		sn.col.breakFacts = sn.col.breakFacts[:sn.n]
	}
}

// evalLoopBodyPasses computes back-edge (pre-Post, post-Post), break-edge, and
// converged body-entry facts for a ForStmt or RangeStmt by walking its body in
// factsOnly mode. When already inside a factsOnly walk, ctx.pruneGuard and any
// enclosing break/continue collectors are preserved so nested loops respect
// guard pruning and labeled outer breaks/continues.
func evalLoopBodyPasses(
	ctx *fileGuardCtx,
	loopNode ast.Node,
	label string,
	preLoopFacts map[pathID]ptrFacts,
) (prePost, postPost, breaks []map[pathID]ptrFacts, convergedSeed map[pathID]ptrFacts, writtenNil map[pathID]bool) {
	var body *ast.BlockStmt
	var forStmt *ast.ForStmt
	var rangeStmt *ast.RangeStmt
	var iter0 map[pathID]ptrFacts

	switch s := loopNode.(type) {
	case *ast.ForStmt:
		forStmt = s
		body = s.Body
		iter0 = buildForIterBodyFacts(ctx, s, preLoopFacts)
	case *ast.RangeStmt:
		rangeStmt = s
		body = s.Body
		iter0 = buildRangeIter0BodyFacts(ctx, s, preLoopFacts)
	default:
		return nil, nil, nil, maps.Clone(preLoopFacts), nil
	}
	if body == nil {
		return nil, nil, nil, iter0, nil
	}

	savedFactsOnly := ctx.factsOnly
	savedFrames := ctx.enclosingFrames
	savedReturns := ctx.returnExitFacts
	savedDefers := ctx.iifeDeferCalls
	savedRecoverDefer := ctx.iifeHasRecoverDefer
	savedExplicitRecover := ctx.iifeHasExplicitRecover
	savedPrune := ctx.pruneGuard
	savedBreaks := ctx.breakStack
	savedConts := ctx.continueStack
	savedLoops := ctx.activeLoops
	savedLoopWrittenNil := ctx.loopWrittenNilStack

	ctx.factsOnly = true
	ctx.enclosingFrames = nil
	if !savedFactsOnly {
		ctx.returnExitFacts = nil
		ctx.iifeDeferCalls = nil
		ctx.iifeHasRecoverDefer = false
		ctx.iifeHasExplicitRecover = false
		ctx.pruneGuard = nil
		ctx.breakStack = nil
		ctx.continueStack = nil
		ctx.activeLoops = make(map[ast.Node]bool)
		ctx.loopWrittenNilStack = nil
	} else if ctx.activeLoops == nil {
		ctx.activeLoops = make(map[ast.Node]bool)
	}
	defer func() {
		ctx.factsOnly = savedFactsOnly
		ctx.enclosingFrames = savedFrames
		ctx.returnExitFacts = savedReturns
		ctx.iifeDeferCalls = savedDefers
		if !savedFactsOnly {
			ctx.iifeHasRecoverDefer = savedRecoverDefer
			ctx.iifeHasExplicitRecover = savedExplicitRecover
		}
		ctx.pruneGuard = savedPrune
		ctx.breakStack = savedBreaks
		ctx.continueStack = savedConts
		ctx.activeLoops = savedLoops
		ctx.loopWrittenNilStack = savedLoopWrittenNil
		if len(ctx.loopWrittenNilStack) > 0 {
			parent := ctx.loopWrittenNilStack[len(ctx.loopWrittenNilStack)-1]
			for id := range writtenNil {
				parent[id] = true
			}
		}
	}()

	outerBreakSnaps := snapshotStackCollectors(ctx.breakStack)
	outerContSnaps := snapshotStackCollectors(ctx.continueStack)
	outerReturnLen := 0
	if ctx.returnExitFacts != nil {
		outerReturnLen = len(*ctx.returnExitFacts)
	}
	outerDeferLen := 0
	if ctx.iifeDeferCalls != nil {
		outerDeferLen = len(*ctx.iifeDeferCalls)
	}

	runPass := func(seed map[pathID]ptrFacts) (pPre, pPost, pBreaks []map[pathID]ptrFacts, writtenNil map[pathID]bool) {
		restoreStackCollectors(outerBreakSnaps)
		restoreStackCollectors(outerContSnaps)
		if ctx.returnExitFacts != nil {
			*ctx.returnExitFacts = (*ctx.returnExitFacts)[:outerReturnLen]
		}
		if ctx.iifeDeferCalls != nil {
			*ctx.iifeDeferCalls = (*ctx.iifeDeferCalls)[:outerDeferLen]
		}
		breakCol := &loopBreakCollector{}
		contCol := &loopBreakCollector{}
		writtenNil = make(map[pathID]bool)
		ctx.breakStack = append(ctx.breakStack, breakTarget{label: label, collector: breakCol})
		ctx.continueStack = append(ctx.continueStack, breakTarget{label: label, collector: contCol})
		ctx.loopWrittenNilStack = append(ctx.loopWrittenNilStack, writtenNil)
		prevActive := ctx.activeLoops[loopNode]
		ctx.activeLoops[loopNode] = true

		endFacts, exited := scanStmtListGuards(ctx, body.List, maps.Clone(seed))

		if prevActive {
			ctx.activeLoops[loopNode] = true
		} else {
			delete(ctx.activeLoops, loopNode)
		}
		ctx.loopWrittenNilStack = ctx.loopWrittenNilStack[:len(ctx.loopWrittenNilStack)-1]
		ctx.continueStack = ctx.continueStack[:len(ctx.continueStack)-1]
		ctx.breakStack = ctx.breakStack[:len(ctx.breakStack)-1]

		pPre = append(pPre, contCol.breakFacts...)
		if !exited {
			pPre = append(pPre, endFacts)
		}
		pBreaks = breakCol.breakFacts
		if forStmt != nil && forStmt.Post != nil {
			postMayPanic := simpleStmtMayPanic(ctx.pkg.TypesInfo, forStmt.Post)
			ctx.loopWrittenNilStack = append(ctx.loopWrittenNilStack, writtenNil)
			for _, edge := range pPre {
				if postMayPanic {
					ctx.recordExplicitRecoverPrePanic(edge)
				}
				afterPost := maps.Clone(edge)
				updateFactsForSimpleStmt(ctx, afterPost, forStmt.Post)
				pPost = append(pPost, afterPost)
			}
			ctx.loopWrittenNilStack = ctx.loopWrittenNilStack[:len(ctx.loopWrittenNilStack)-1]
		} else {
			pPost = pPre
		}
		return pPre, pPost, pBreaks, writtenNil
	}

	seed := maps.Clone(iter0)
	for pass := range maxLoopFactsPasses {
		prevRecover := ctx.iifeHasRecoverDefer
		prevExplicit := ctx.iifeHasExplicitRecover
		prePost, postPost, breaks, writtenNil = runPass(seed)
		recoverFlipped := (!prevRecover && ctx.iifeHasRecoverDefer) || (!prevExplicit && ctx.iifeHasExplicitRecover)
		if len(postPost) == 0 {
			return prePost, postPost, breaks, seed, writtenNil
		}
		nextSeed := maps.Clone(iter0)
		for _, edge := range postPost {
			var nextEntry map[pathID]ptrFacts
			if forStmt != nil {
				nextEntry = buildForIterBodyFacts(ctx, forStmt, edge)
			} else {
				nextEntry = buildRangeBackEdgeBodyFacts(ctx, rangeStmt, preLoopFacts, edge)
			}
			nextSeed = joinFacts(ctx.paths, nextSeed, nextEntry)
		}
		if factsEqual(seed, nextSeed) && !recoverFlipped {
			return prePost, postPost, breaks, seed, writtenNil
		}
		seed = nextSeed
		if pass == maxLoopFactsPasses-1 {
			widened := maps.Clone(seed)
			if forStmt != nil {
				invalidateMutatedVars(ctx, widened, forStmt.Cond)
				invalidateMutatedVars(ctx, widened, forStmt.Post)
				invalidateMutatedVars(ctx, widened, forStmt.Body)
			} else {
				invalidateMutatedVars(ctx, widened, rangeStmt)
				applyRangeValueSliceBasesToFacts(ctx, rangeStmt, eqPartitionFromFacts(preLoopFacts), sliceBasesFromFacts(preLoopFacts), widened)
				applyRangeBodyEntryEqLinkWithDemotion(ctx, rangeStmt, widened, rangeLoopBodyFallbackDemotionForRange(ctx, rangeStmt))
			}
			prePost, postPost, breaks, writtenNil = runPass(widened)
			return prePost, postPost, breaks, widened, writtenNil
		}
	}
	return prePost, postPost, breaks, seed, writtenNil
}

func evalForLoopFacts(
	ctx *fileGuardCtx,
	s *ast.ForStmt,
	label string,
	preLoopFacts map[pathID]ptrFacts,
) (loopHeadFacts, exitFacts map[pathID]ptrFacts, exitsEarly bool) {
	info := ctx.pkg.TypesInfo
	if s.Cond != nil {
		if val, isConst := boolConstValue(info, s.Cond); isConst && !val {
			head := maps.Clone(preLoopFacts)
			_, exit := evalCondFacts(ctx, preLoopFacts, s.Cond)
			return head, exit, false
		}
	}

	alwaysEnters := s.Cond == nil
	if !alwaysEnters {
		if val, isConst := boolConstValue(info, s.Cond); isConst && val {
			alwaysEnters = true
		}
	}

	if s.Body == nil {
		head := maps.Clone(preLoopFacts)
		if alwaysEnters {
			trueFacts, _ := evalCondFacts(ctx, preLoopFacts, s.Cond)
			return head, trueFacts, true
		}
		_, exit := evalCondFacts(ctx, preLoopFacts, s.Cond)
		return head, exit, false
	}

	_, postPost, breaks, _, loopWrittenNil := evalLoopBodyPasses(ctx, s, label, preLoopFacts)

	convergedHead := maps.Clone(preLoopFacts)
	for _, edge := range postPost {
		convergedHead = joinFacts(ctx.paths, convergedHead, edge)
	}

	var normalExits []map[pathID]ptrFacts
	if !alwaysEnters {
		addCondFalse := func(head map[pathID]ptrFacts) {
			_, out := evalCondFacts(ctx, head, s.Cond)
			normalExits = append(normalExits, out)
		}
		addCondFalse(preLoopFacts)
		for _, edge := range postPost {
			addCondFalse(edge)
		}
	}
	if len(normalExits) > 0 && len(postPost) > 0 {
		applyPopulationLoopExitClears(ctx, s, label, preLoopFacts, normalExits, loopWrittenNil)
	}
	exitEdges := make([]map[pathID]ptrFacts, 0, len(normalExits)+len(breaks))
	exitEdges = append(exitEdges, normalExits...)
	exitEdges = append(exitEdges, breaks...)
	if len(exitEdges) == 0 {
		return convergedHead, convergedHead, true
	}
	merged := exitEdges[0]
	for _, next := range exitEdges[1:] {
		merged = joinFacts(ctx.paths, merged, next)
	}
	return convergedHead, merged, false
}

func evalRangeLoopFacts(
	ctx *fileGuardCtx,
	s *ast.RangeStmt,
	label string,
	preLoopFacts map[pathID]ptrFacts,
) (bodyHeadFacts, exitFacts map[pathID]ptrFacts) {
	_, postPost, breaks, bodyHeadFacts, loopWrittenNil := evalLoopBodyPasses(ctx, s, label, preLoopFacts)
	isChanFunc := isChanOrFuncRange(ctx.pkg.TypesInfo, s)
	isFuncIter := isFuncIterRange(ctx.pkg.TypesInfo, s)
	normalExits := make([]map[pathID]ptrFacts, 0, 1+len(postPost))
	zeroExit := maps.Clone(preLoopFacts)
	if isChanFunc {
		demoteFactsForNonTargetingOp(ctx, zeroExit)
	}
	normalExits = append(normalExits, zeroExit)
	for _, edge := range postPost {
		if isChanFunc {
			demoted := maps.Clone(edge)
			demoteFactsForNonTargetingOp(ctx, demoted)
			normalExits = append(normalExits, demoted)
		} else {
			normalExits = append(normalExits, maps.Clone(edge))
		}
	}
	if len(postPost) > 0 && s.Body != nil {
		applyPopulationLoopExitClears(ctx, s, label, preLoopFacts, normalExits, loopWrittenNil)
	}
	exitEdges := make([]map[pathID]ptrFacts, 0, len(normalExits)+len(breaks))
	exitEdges = append(exitEdges, normalExits...)
	for _, brk := range breaks {
		if isFuncIter {
			demoted := maps.Clone(brk)
			demoteFactsForNonTargetingOp(ctx, demoted)
			exitEdges = append(exitEdges, demoted)
		} else {
			exitEdges = append(exitEdges, brk)
		}
	}
	merged := exitEdges[0]
	for _, next := range exitEdges[1:] {
		merged = joinFacts(ctx.paths, merged, next)
	}
	return bodyHeadFacts, merged
}

// applyPopulationLoopExitClears implements Policy [R-COPY] trigger (a): on
// normal exit of a natural loop whose body writes a non-literal-nil element to
// a slice/array container on every reachable back-edge without any literal-nil
// element write or clear(xs) inside the loop (and explicitly excluding
// append(xs, ...) on xs or its live must-equal aliases), downgrade pre-trigger
// container-init and pre-existing written-nil slots via downgradeContainerLocalNil
// BEFORE re-unioning any nil-evidence written inside the loop body
// (`loopBodyWritten(H, xs)`).
func applyPopulationLoopExitClears(
	ctx *fileGuardCtx,
	loopNode ast.Node,
	loopLabel string,
	preLoopFacts map[pathID]ptrFacts,
	normalExits []map[pathID]ptrFacts,
	loopWrittenNil map[pathID]bool,
) {
	if ctx == nil || loopNode == nil || len(normalExits) == 0 {
		return
	}
	var body *ast.BlockStmt
	switch l := loopNode.(type) {
	case *ast.ForStmt:
		body = l.Body
	case *ast.RangeStmt:
		body = l.Body
	}
	if body == nil {
		return
	}
	candidates := make(map[pathID]bool)
	for _, ex := range normalExits {
		for id, pf := range ex {
			if pf.elemsZeroNilEvidence || pf.hasElemsWrittenNilEvidence() {
				gp := ctx.paths.get(id)
				if gp.root != nil && !isMapType(gp.typ) && (isSliceType(gp.typ) || isArrayOrArrayPtrType(gp.typ)) {
					candidates[id] = true
				}
			}
		}
	}
	if len(candidates) == 0 {
		return
	}
	preEq := eqPartitionFromFacts(preLoopFacts)
	preSliceBases := sliceBasesFromFacts(preLoopFacts)
	info := ctx.pkg.TypesInfo
	for cid := range candidates {
		gp := ctx.paths.get(cid)
		exact, mayAlias := expandSliceStorageAliases(ctx.paths, preEq, preSliceBases, gp, false)
		_, derivedBacking := expandDerivedBackingAliases(ctx.paths, preEq, preSliceBases, gp)
		allAliases := append(slices.Clone(exact), mayAlias...)
		if !loopPopulatesContainerOnAllBackEdges(info, exact, derivedBacking, allAliases, loopNode, loopLabel) {
			continue
		}
		wroteNilInLoop := false
		for _, c := range allAliases {
			if loopWrittenNil[ctx.paths.intern(c)] {
				wroteNilInLoop = true
				break
			}
		}
		for _, ex := range normalExits {
			for _, c := range exact {
				id := ctx.paths.intern(c)
				if pf, ok := ex[id]; ok {
					changed := pf.downgradeContainerLocalNil()
					if wroteNilInLoop && !pf.elemsOverflowWrittenNil {
						pf.elemsOverflowWrittenNil = true
						changed = true
					}
					if changed {
						if pf.isEmpty() {
							delete(ex, id)
						} else {
							ex[id] = pf
						}
					}
				}
			}
			// Also downgrade pre-header tracked element paths indexing exact
			// containers (Policy [R-JOIN] populatedSliceElements(H)); when
			// wroteNilInLoop is true, container elemsOverflowWrittenNil supplies
			// the loop-body-written nil-evidence to every element.
			for eid, epf := range ex {
				if !epf.localNilEvidence && !epf.knownNil {
					continue
				}
				egp := ctx.paths.get(eid)
				for _, c := range exact {
					if egp.hasStrictPrefix(c) && len(egp.segs) == len(c.segs)+1 {
						nextSeg := egp.segs[len(c.segs)]
						if nextSeg.kind == segIndexConst || nextSeg.kind == segIndexVar || nextSeg.kind == segIndexPath {
							epf.localNilEvidence = false
							epf.knownNil = false
							if epf.isEmpty() {
								delete(ex, eid)
							} else {
								ex[eid] = epf
							}
							break
						}
					}
				}
			}
		}
	}
}

func isIntegerType(t types.Type) bool {
	if t == nil {
		return false
	}
	if basic, ok := t.Underlying().(*types.Basic); ok {
		return basic.Info()&types.IsInteger != 0
	}
	if tp, ok := types.Unalias(t).(*types.TypeParam); ok {
		return constraintMatchesType(tp.Constraint(), isIntegerType)
	}
	return false
}

func collectLoopPopulationIndexVars(info *types.Info, loopNode ast.Node) map[*types.Var]bool {
	if info == nil || loopNode == nil {
		return nil
	}
	out := make(map[*types.Var]bool)
	var body *ast.BlockStmt
	var post ast.Stmt
	switch l := loopNode.(type) {
	case *ast.RangeStmt:
		body = l.Body
		if l.Key != nil {
			if id, ok := unwrapParens(l.Key).(*ast.Ident); ok && id.Name != "_" {
				if v, ok := info.ObjectOf(id).(*types.Var); ok && !isPackageScopeVar(v) && isIntegerType(v.Type()) {
					out[v] = true
				}
			}
		}
	case *ast.ForStmt:
		body = l.Body
		post = l.Post
	default:
		return nil
	}
	if body == nil {
		return out
	}
	recordMutated := func(expr ast.Expr) {
		id, ok := unwrapParens(expr).(*ast.Ident)
		if !ok || id.Name == "_" {
			return
		}
		// Require info.Uses[id] (mutating an existing variable, NOT a loop-body `:=` local)
		// declared outside body (e.g. ForStmt.Init or enclosing block).
		v, ok := info.Uses[id].(*types.Var)
		if !ok || v == nil || isPackageScopeVar(v) || !isIntegerType(v.Type()) {
			return
		}
		if v.Pos() > body.Lbrace && v.Pos() < body.Rbrace {
			return
		}
		out[v] = true
	}
	scanMutated := func(node ast.Node) {
		if node == nil {
			return
		}
		ast.Inspect(node, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			switch x := n.(type) {
			case *ast.AssignStmt:
				for _, lhs := range x.Lhs {
					recordMutated(lhs)
				}
			case *ast.IncDecStmt:
				recordMutated(x.X)
			case *ast.RangeStmt:
				recordMutated(x.Key)
				recordMutated(x.Value)
			}
			return true
		})
	}
	scanMutated(body)
	scanMutated(post)
	return out
}

func isValidLoopPopulationIndexExpr(info *types.Info, expr ast.Expr, validIndexVars map[*types.Var]bool) bool {
	if info == nil || expr == nil || len(validIndexVars) == 0 {
		return false
	}
	e := unwrapParens(expr)
	if tv, ok := info.Types[e]; ok && tv.Value != nil {
		// Explicitly reject compile-time constants (e.g. xs[0], xs[constIdx]).
		return false
	}
	// Allow integer type conversion of a valid induction variable (e.g. int(i)).
	if call, isCall := e.(*ast.CallExpr); isCall && len(call.Args) == 1 {
		if tv, ok := info.Types[call.Fun]; ok && tv.IsType() && isIntegerType(tv.Type) {
			e = unwrapParens(call.Args[0])
			if tv2, ok2 := info.Types[e]; ok2 && tv2.Value != nil {
				return false
			}
		}
	}
	id, ok := e.(*ast.Ident)
	if !ok || id.Name == "_" {
		return false
	}
	v, ok := info.ObjectOf(id).(*types.Var)
	return ok && validIndexVars[v]
}

type popBreakCollector struct {
	label  string
	hit    bool
	allPop bool
}

func (c *popBreakCollector) record(pop bool) {
	if !c.hit {
		c.hit = true
		c.allPop = pop
		return
	}
	c.allPop = c.allPop && pop
}

func loopNodeReassignsContainerOrPrefix(info *types.Info, body *ast.BlockStmt, post ast.Stmt, target guardPath) bool {
	if target.root == nil {
		return false
	}
	reassigned := false
	scan := func(node ast.Node) {
		if node == nil || reassigned {
			return
		}
		ast.Inspect(node, func(n ast.Node) bool {
			if n == nil || reassigned {
				return false
			}
			switch x := n.(type) {
			case *ast.AssignStmt:
				for _, lhs := range x.Lhs {
					if lp, st := decomposePath(info, lhs); st == pathOK && target.hasPrefix(lp) {
						reassigned = true
						return false
					}
					if lhsInvalidatesPath(info, lhs, target) {
						reassigned = true
						return false
					}
				}
			case *ast.IncDecStmt:
				if lhsInvalidatesPath(info, x.X, target) {
					reassigned = true
					return false
				}
			case *ast.RangeStmt:
				for _, l := range []ast.Expr{x.Key, x.Value} {
					if l != nil && lhsInvalidatesPath(info, l, target) {
						reassigned = true
						return false
					}
				}
			}
			return true
		})
	}
	scan(body)
	scan(post)
	return reassigned
}

func loopPopulatesContainerOnAllBackEdges(
	info *types.Info,
	exact []guardPath,
	derivedBacking []guardPath,
	allAliases []guardPath,
	loopNode ast.Node,
	loopLabel string,
) bool {
	var body *ast.BlockStmt
	var post ast.Stmt
	switch l := loopNode.(type) {
	case *ast.ForStmt:
		body = l.Body
		post = l.Post
	case *ast.RangeStmt:
		body = l.Body
	}
	if body == nil || len(exact) == 0 {
		return false
	}
	indexedTargets := slices.Clone(exact)
	for _, db := range derivedBacking {
		if !containsGuardPath(indexedTargets, db) && !loopNodeReassignsContainerOrPrefix(info, body, post, db) {
			indexedTargets = append(indexedTargets, db)
		}
	}
	validIndexVars := collectLoopPopulationIndexVars(info, loopNode)
	// Reject if any literal-nil element write or clear(xs) occurs anywhere in
	// the loop body, post statement, or invoked/escaped FuncLit bodies.
	hasDisqualifier := false
	var checkDisqualifier func(node ast.Node)
	checkDisqualifier = func(node ast.Node) {
		if node == nil || hasDisqualifier {
			return
		}
		ast.Inspect(node, func(n ast.Node) bool {
			if n == nil || hasDisqualifier {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			switch x := n.(type) {
			case *ast.AssignStmt:
				if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
					for i, lhs := range x.Lhs {
						if idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr); isIdx && isExplicitNilExpr(info, x.Rhs[i]) {
							baseExpr, _ := unwrapSliceBaseExpr(info, idx.X)
							if base, st := decomposePath(info, baseExpr); st == pathOK && containsGuardPath(allAliases, base) {
								hasDisqualifier = true
								return false
							}
						}
					}
				}
			case *ast.CallExpr:
				if op, container, ok := resolveContainerMutationCall(info, x); ok && op == "clear" && containsGuardPath(allAliases, container) {
					hasDisqualifier = true
					return false
				}
				if lit, isLit := unwrapParens(x.Fun).(*ast.FuncLit); isLit && lit.Body != nil {
					checkDisqualifier(lit.Body)
				}
				for _, arg := range x.Args {
					if lit, isLit := unwrapParens(arg).(*ast.FuncLit); isLit && lit.Body != nil {
						checkDisqualifier(lit.Body)
					}
				}
			}
			return true
		})
	}
	checkDisqualifier(body)
	checkDisqualifier(post)
	if hasDisqualifier {
		return false
	}

	funcLitPopulatesExact := func(lit *ast.FuncLit, callArgs []ast.Expr) bool {
		if lit == nil || lit.Body == nil {
			return false
		}
		litIndexVars := validIndexVars
		clonedIndexVars := false
		if len(callArgs) > 0 {
			for _, pb := range matchDirectFuncLitParamArgs(info, lit.Type, callArgs) {
				if isValidLoopPopulationIndexExpr(info, pb.arg, validIndexVars) {
					if !clonedIndexVars {
						litIndexVars = maps.Clone(validIndexVars)
						if litIndexVars == nil {
							litIndexVars = make(map[*types.Var]bool)
						}
						clonedIndexVars = true
					}
					litIndexVars[pb.param] = true
				}
			}
		}
		pop := false
		ast.Inspect(lit.Body, func(n ast.Node) bool {
			if n == nil || pop {
				return false
			}
			if _, isInnerLit := n.(*ast.FuncLit); isInnerLit {
				return false
			}
			assign, isAssign := n.(*ast.AssignStmt)
			if !isAssign || (assign.Tok != token.ASSIGN && assign.Tok != token.DEFINE) {
				return true
			}
			isDirect := len(assign.Lhs) == len(assign.Rhs)
			for i, lhs := range assign.Lhs {
				idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr)
				if !isIdx || !isValidLoopPopulationIndexExpr(info, idx.Index, litIndexVars) {
					continue
				}
				baseExpr, _ := unwrapSliceBaseExpr(info, idx.X)
				if base, st := decomposePath(info, baseExpr); st == pathOK && containsGuardPath(indexedTargets, base) {
					if !isDirect || !isExplicitNilExpr(info, assign.Rhs[i]) {
						pop = true
						return false
					}
				}
			}
			return true
		})
		return pop
	}

	assignsExactContainer := func(lhs ast.Expr) bool {
		if lp, st := decomposePath(info, lhs); st == pathOK {
			for _, c := range exact {
				if c.hasPrefix(lp) {
					return true
				}
			}
		}
		return false
	}

	exprPopulatesExact := func(expr ast.Expr) bool {
		if expr == nil {
			return false
		}
		populated := false
		ast.Inspect(expr, func(n ast.Node) bool {
			if n == nil || populated {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			call, isCall := n.(*ast.CallExpr)
			if !isCall {
				return true
			}
			if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
				return true
			}
			if bName, isBuiltin := resolveBuiltinCallName(info, call); isBuiltin {
				if bName == "copy" && len(call.Args) >= 2 {
					baseExpr, isInline := unwrapSliceBaseExpr(info, call.Args[0])
					if !isInline {
						if dst, st := decomposePath(info, baseExpr); st == pathOK && containsGuardPath(exact, dst) {
							populated = true
							return false
						}
					}
				}
				// Explicitly exclude append(xs, ...) and clear(xs)!
				return true
			}
			// Trigger (e): non-literal-nil element write inside an invoked/spawned
			// FuncLit (e.g. `g.Go(func() error { reqs[i] = build(); return nil })`,
			// `go func() { reqs[i] = build() }()`, `go func(idx int) { reqs[idx] = build() }(i)`).
			if lit, isLit := unwrapParens(call.Fun).(*ast.FuncLit); isLit && funcLitPopulatesExact(lit, call.Args) {
				populated = true
				return false
			}
			// Non-builtin call targeting exact container directly (e.g., fill(xs),
			// fill(xs[:]), json.Unmarshal(b, &xs), load(&xs[i]), (&xs[i]).M(), xs[i].M(), xs.Fill()).
			if recv, _, ok := pointerReceiverMethodPath(info, call.Fun); ok && containsGuardPath(exact, recv) {
				populated = true
				return false
			}
			if sel, isSel := unwrapParens(call.Fun).(*ast.SelectorExpr); isSel {
				if selection, hasSel := info.Selections[sel]; hasSel && selection.Kind() == types.MethodVal {
					if fn, isFn := selection.Obj().(*types.Func); isFn {
						if sig, isSig := fn.Type().(*types.Signature); isSig && sig.Recv() != nil {
							if _, isPtrRecv := sig.Recv().Type().Underlying().(*types.Pointer); isPtrRecv {
								recvExpr := unwrapParens(sel.X)
								if u, isU := recvExpr.(*ast.UnaryExpr); isU && u.Op == token.AND {
									recvExpr = unwrapParens(u.X)
								}
								if idx, isIdx := recvExpr.(*ast.IndexExpr); isIdx && isValidLoopPopulationIndexExpr(info, idx.Index, validIndexVars) {
									baseExpr, _ := unwrapSliceBaseExpr(info, idx.X)
									if base, st := decomposePath(info, baseExpr); st == pathOK && containsGuardPath(indexedTargets, base) {
										populated = true
										return false
									}
								}
							} else if isSliceOrMapType(selection.Recv()) {
								baseExpr, _ := unwrapSliceBaseExpr(info, sel.X)
								if recv, st := decomposePath(info, baseExpr); st == pathOK && containsGuardPath(exact, recv) {
									populated = true
									return false
								}
							}
						}
					}
				}
			}
			for _, arg := range call.Args {
				if arg == nil {
					continue
				}
				if lit, isLit := unwrapParens(arg).(*ast.FuncLit); isLit && funcLitPopulatesExact(lit, nil) {
					populated = true
					return false
				}
				if u, isU := unwrapParens(arg).(*ast.UnaryExpr); isU && u.Op == token.AND {
					if idx, isIdx := unwrapParens(u.X).(*ast.IndexExpr); isIdx {
						if isValidLoopPopulationIndexExpr(info, idx.Index, validIndexVars) {
							baseExpr, _ := unwrapSliceBaseExpr(info, idx.X)
							if base, st := decomposePath(info, baseExpr); st == pathOK && containsGuardPath(indexedTargets, base) {
								populated = true
								return false
							}
						}
					} else if ap, st := decomposePath(info, u.X); st == pathOK && containsGuardPath(exact, ap) {
						populated = true
						return false
					}
					continue
				}
				baseExpr, _ := unwrapSliceBaseExpr(info, arg)
				if ap, st := decomposePath(info, baseExpr); st == pathOK && containsGuardPath(exact, ap) {
					populated = true
					return false
				}
			}
			return true
		})
		return populated
	}

	stepSimpleStmt := func(stmt ast.Stmt, pop bool) (bool, bool) {
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			for _, rhs := range s.Rhs {
				if exprPopulatesExact(rhs) {
					pop = true
				}
			}
			isDirect := (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs)
			for i, lhs := range s.Lhs {
				if assignsExactContainer(lhs) {
					pop = false
					continue
				}
				if idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr); isIdx && isValidLoopPopulationIndexExpr(info, idx.Index, validIndexVars) {
					baseExpr, _ := unwrapSliceBaseExpr(info, idx.X)
					if base, st := decomposePath(info, baseExpr); st == pathOK && containsGuardPath(indexedTargets, base) {
						if !isDirect || !isExplicitNilExpr(info, s.Rhs[i]) {
							pop = true
						}
					}
				}
			}
			return false, pop
		case *ast.ExprStmt:
			if exprPopulatesExact(s.X) {
				pop = true
			}
			if isTerminatingCall(info, s.X) {
				return true, pop
			}
			return false, pop
		case *ast.SendStmt:
			if exprPopulatesExact(s.Chan) || exprPopulatesExact(s.Value) {
				pop = true
			}
			return false, pop
		case *ast.GoStmt:
			if exprPopulatesExact(s.Call) {
				pop = true
			}
			return false, pop
		}
		return false, pop
	}

	nestedLoopMayContinueOuterOrReassign := func(nested ast.Node) (mayContOuter, mayReassign bool) {
		ast.Inspect(nested, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			switch x := n.(type) {
			case *ast.BranchStmt:
				if x.Tok == token.CONTINUE && loopLabel != "" && x.Label != nil && x.Label.Name == loopLabel {
					mayContOuter = true
				} else if x.Tok == token.GOTO {
					mayContOuter = true
				}
			case *ast.AssignStmt:
				for _, lhs := range x.Lhs {
					if assignsExactContainer(lhs) {
						mayReassign = true
					}
				}
			}
			return true
		})
		return mayContOuter, mayReassign
	}

	var walkStmts func(stmts []ast.Stmt, pop bool, breakStack []*popBreakCollector, pendingLabel string) (exitsAll bool, outPop bool, allContinuesOK bool)
	walkStmts = func(stmts []ast.Stmt, pop bool, breakStack []*popBreakCollector, pendingLabel string) (bool, bool, bool) {
		allContOK := true
		for idxStmt, stmt := range stmts {
			stmtLabel := ""
			if idxStmt == 0 {
				stmtLabel = pendingLabel
			}
			switch s := stmt.(type) {
			case *ast.BlockStmt:
				ex, nextPop, contOK := walkStmts(s.List, pop, breakStack, "")
				allContOK = allContOK && contOK
				if ex {
					return true, nextPop, allContOK
				}
				pop = nextPop
			case *ast.ReturnStmt:
				return true, pop, allContOK
			case *ast.BranchStmt:
				switch s.Tok {
				case token.BREAK:
					if s.Label == nil {
						if len(breakStack) > 0 {
							// Unlabeled break inside switch/typeswitch/select exits that
							// construct (continuing after it), NOT the enclosing loop.
							breakStack[len(breakStack)-1].record(pop)
						}
						return true, pop, allContOK
					}
					for bi := len(breakStack) - 1; bi >= 0; bi-- {
						if breakStack[bi].label == s.Label.Name {
							breakStack[bi].record(pop)
							return true, pop, allContOK
						}
					}
					// Labeled break targeting the enclosing loop or an outer construct exits the loop.
					return true, pop, allContOK
				case token.CONTINUE:
					if s.Label == nil || s.Label.Name == loopLabel {
						contPop := pop
						if post != nil {
							_, contPop = stepSimpleStmt(post, contPop)
						}
						return true, pop, allContOK && contPop
					}
					// Labeled continue targeting an outer loop exits this loop.
					return true, pop, allContOK
				case token.GOTO:
					return false, false, false
				}
			case *ast.IfStmt:
				if s.Init != nil {
					ex, nextPop := stepSimpleStmt(s.Init, pop)
					if ex {
						return true, nextPop, allContOK
					}
					pop = nextPop
				}
				if exprPopulatesExact(s.Cond) {
					pop = true
				}
				tEx, tPop, tCont := walkStmts(s.Body.List, pop, breakStack, "")
				allContOK = allContOK && tCont
				eEx, ePop, eCont := false, pop, true
				if s.Else != nil {
					switch e := s.Else.(type) {
					case *ast.BlockStmt:
						eEx, ePop, eCont = walkStmts(e.List, pop, breakStack, "")
					default:
						eEx, ePop, eCont = walkStmts([]ast.Stmt{e}, pop, breakStack, "")
					}
				}
				allContOK = allContOK && eCont
				switch {
				case tEx && eEx:
					return true, tPop && ePop, allContOK
				case tEx:
					pop = ePop
				case eEx:
					pop = tPop
				default:
					pop = tPop && ePop
				}
			case *ast.SwitchStmt:
				if s.Init != nil {
					ex, nextPop := stepSimpleStmt(s.Init, pop)
					if ex {
						return true, nextPop, allContOK
					}
					pop = nextPop
				}
				if exprPopulatesExact(s.Tag) {
					pop = true
				}
				if s.Body == nil {
					continue
				}
				col := &popBreakCollector{label: stmtLabel}
				swBreakStack := append(breakStack, col)
				hasDefault := false
				allEx := true
				joinedPop := true
				var fallthroughPop bool
				hasFallthrough := false
				for _, item := range s.Body.List {
					cc, ok := item.(*ast.CaseClause)
					if !ok {
						continue
					}
					if len(cc.List) == 0 {
						hasDefault = true
					}
					casePop := pop
					if hasFallthrough {
						casePop = casePop && fallthroughPop
						hasFallthrough = false
					}
					endsWithFallthrough := false
					bodyList := cc.Body
					if len(bodyList) > 0 {
						if br, isBr := bodyList[len(bodyList)-1].(*ast.BranchStmt); isBr && br.Tok == token.FALLTHROUGH {
							endsWithFallthrough = true
							bodyList = bodyList[:len(bodyList)-1]
						}
					}
					cEx, cPop, cCont := walkStmts(bodyList, casePop, swBreakStack, "")
					allContOK = allContOK && cCont
					if endsWithFallthrough {
						if !cEx {
							hasFallthrough = true
							fallthroughPop = cPop
						}
						continue
					}
					if !cEx {
						allEx = false
						joinedPop = joinedPop && cPop
					}
				}
				if !hasDefault {
					allEx = false
					joinedPop = joinedPop && pop
				}
				if col.hit {
					allEx = false
					joinedPop = joinedPop && col.allPop
				}
				if allEx {
					return true, joinedPop, allContOK
				}
				pop = joinedPop
			case *ast.TypeSwitchStmt:
				if s.Init != nil {
					ex, nextPop := stepSimpleStmt(s.Init, pop)
					if ex {
						return true, nextPop, allContOK
					}
					pop = nextPop
				}
				if s.Assign != nil {
					ex, nextPop := stepSimpleStmt(s.Assign, pop)
					if ex {
						return true, nextPop, allContOK
					}
					pop = nextPop
				}
				if s.Body == nil {
					continue
				}
				col := &popBreakCollector{label: stmtLabel}
				swBreakStack := append(breakStack, col)
				hasDefault := false
				allEx := true
				joinedPop := true
				for _, item := range s.Body.List {
					cc, ok := item.(*ast.CaseClause)
					if !ok {
						continue
					}
					if len(cc.List) == 0 {
						hasDefault = true
					}
					cEx, cPop, cCont := walkStmts(cc.Body, pop, swBreakStack, "")
					allContOK = allContOK && cCont
					if !cEx {
						allEx = false
						joinedPop = joinedPop && cPop
					}
				}
				if !hasDefault {
					allEx = false
					joinedPop = joinedPop && pop
				}
				if col.hit {
					allEx = false
					joinedPop = joinedPop && col.allPop
				}
				if allEx {
					return true, joinedPop, allContOK
				}
				pop = joinedPop
			case *ast.SelectStmt:
				if s.Body == nil {
					continue
				}
				if len(s.Body.List) == 0 {
					return true, pop, allContOK
				}
				col := &popBreakCollector{label: stmtLabel}
				selBreakStack := append(breakStack, col)
				allEx := true
				joinedPop := true
				for _, item := range s.Body.List {
					cc, ok := item.(*ast.CommClause)
					if !ok {
						continue
					}
					casePop := pop
					if cc.Comm != nil {
						ex, nextPop := stepSimpleStmt(cc.Comm, casePop)
						if ex {
							continue
						}
						casePop = nextPop
					}
					cEx, cPop, cCont := walkStmts(cc.Body, casePop, selBreakStack, "")
					allContOK = allContOK && cCont
					if !cEx {
						allEx = false
						joinedPop = joinedPop && cPop
					}
				}
				if col.hit {
					allEx = false
					joinedPop = joinedPop && col.allPop
				}
				if allEx {
					return true, joinedPop, allContOK
				}
				pop = joinedPop
			case *ast.ForStmt, *ast.RangeStmt:
				mayCont, mayReassign := nestedLoopMayContinueOuterOrReassign(s)
				if mayCont && !pop {
					allContOK = false
				}
				if mayReassign {
					pop = false
				}
			case *ast.LabeledStmt:
				ex, nextPop, contOK := walkStmts([]ast.Stmt{s.Stmt}, pop, breakStack, s.Label.Name)
				allContOK = allContOK && contOK
				if ex {
					return true, nextPop, allContOK
				}
				pop = nextPop
			default:
				ex, nextPop := stepSimpleStmt(stmt, pop)
				if ex {
					return true, nextPop, allContOK
				}
				pop = nextPop
			}
		}
		return false, pop, allContOK
	}

	exitsAll, endPop, allContOK := walkStmts(body.List, false, nil, "")
	if !allContOK {
		return false
	}
	if !exitsAll {
		if post != nil {
			_, endPop = stepSimpleStmt(post, endPop)
		}
		if !endPop {
			return false
		}
	}
	return true
}

func evalOtherLoopBackEdges(
	ctx *fileGuardCtx,
	f enclosingFrame,
	guardStmt *ast.IfStmt,
) (prePost, postPost, breaks []map[pathID]ptrFacts) {
	runFactsOnlyPruned(ctx, guardStmt, func() {
		prePost, postPost, breaks, _, _ = evalLoopBodyPasses(ctx, f.loopNode, f.label, f.preLoopFacts)
	})
	return prePost, postPost, breaks
}

func evalOtherLoopBreakExits(ctx *fileGuardCtx, f enclosingFrame, guardStmt *ast.IfStmt) []map[pathID]ptrFacts {
	info := ctx.pkg.TypesInfo
	_, otherPostPost, otherBreaks := evalOtherLoopBackEdges(ctx, f, guardStmt)
	var exits []map[pathID]ptrFacts

	switch s := f.loopNode.(type) {
	case *ast.ForStmt:
		exits = append(exits, otherBreaks...)
		alwaysEnters := s.Cond == nil
		if !alwaysEnters {
			if val, isConst := boolConstValue(info, s.Cond); isConst && val {
				alwaysEnters = true
			}
		}
		if !alwaysEnters {
			addCondFalse := func(head map[pathID]ptrFacts) {
				_, out := evalCondFacts(ctx, head, s.Cond)
				exits = append(exits, out)
			}
			addCondFalse(f.preLoopFacts)
			for _, edge := range otherPostPost {
				addCondFalse(edge)
			}
		}
	case *ast.RangeStmt:
		isChanFunc := isChanOrFuncRange(info, s)
		isFuncIter := isFuncIterRange(info, s)
		for _, brk := range otherBreaks {
			if isFuncIter {
				demoted := maps.Clone(brk)
				demoteFactsForNonTargetingOp(ctx, demoted)
				exits = append(exits, demoted)
			} else {
				exits = append(exits, brk)
			}
		}
		zeroExit := maps.Clone(f.preLoopFacts)
		if isChanFunc {
			demoteFactsForNonTargetingOp(ctx, zeroExit)
		}
		exits = append(exits, zeroExit)
		for _, edge := range otherPostPost {
			if isChanFunc {
				demoted := maps.Clone(edge)
				demoteFactsForNonTargetingOp(ctx, demoted)
				exits = append(exits, demoted)
			} else {
				exits = append(exits, edge)
			}
		}
	default:
		exits = append(exits, otherBreaks...)
	}
	return exits
}
