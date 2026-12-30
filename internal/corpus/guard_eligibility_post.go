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

type aliasStopReason uint8

const (
	aliasNotStopped aliasStopReason = iota
	aliasStoppedByUse
	aliasStoppedByGuard
	aliasStoppedByReassign
	aliasStoppedByExit
	aliasStoppedByUnguardedSibling
)

type trackedAlias struct {
	path          guardPath
	prefixes      []guardPath
	prefixSafe    []bool
	invalidated   bool
	stopped       bool
	stopReason    aliasStopReason
	reassignedRaw bool
}

func (a trackedAlias) clone() trackedAlias {
	a.prefixSafe = slices.Clone(a.prefixSafe)
	return a
}

func (a trackedAlias) isLiveStoppedForJoin() bool {
	return a.stopped &&
		a.stopReason != aliasStoppedByExit &&
		a.stopReason != aliasStoppedByUnguardedSibling
}

type postFlowState struct {
	aliases             []trackedAlias
	closures            map[pathID][]*ast.FuncLit
	addrAliases         map[pathID][]pathID
	sliceBases          map[pathID][]pathID
	nonNilPaths         map[pathID]bool
	indepNonNil         map[pathID]bool
	knownNilPaths       map[pathID]bool
	allElemsNonNil      map[pathID]bool
	localFreshContainer map[pathID]bool
	knownSliceLen       map[pathID]int
	constInitElems      map[pathID]uint64
	boolNilLinks        map[*types.Var]*boolGuardLink
	errLinks            map[pathID]*types.Var
	eqAliases           eqPartition
}

func (s *postFlowState) clone() *postFlowState {
	out := &postFlowState{
		aliases:             make([]trackedAlias, len(s.aliases)),
		closures:            maps.Clone(s.closures),
		addrAliases:         maps.Clone(s.addrAliases),
		sliceBases:          maps.Clone(s.sliceBases),
		nonNilPaths:         maps.Clone(s.nonNilPaths),
		indepNonNil:         maps.Clone(s.indepNonNil),
		knownNilPaths:       maps.Clone(s.knownNilPaths),
		allElemsNonNil:      maps.Clone(s.allElemsNonNil),
		localFreshContainer: maps.Clone(s.localFreshContainer),
		knownSliceLen:       maps.Clone(s.knownSliceLen),
		constInitElems:      maps.Clone(s.constInitElems),
		boolNilLinks:        maps.Clone(s.boolNilLinks),
		errLinks:            maps.Clone(s.errLinks),
		eqAliases:           s.eqAliases.clone(),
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
	for i, a := range s.aliases {
		out.aliases[i] = a.clone()
	}
	return out
}

func (s *postFlowState) allStopped() bool {
	for _, a := range s.aliases {
		if !a.stopped {
			return false
		}
	}
	return true
}

func (s *postFlowState) markAllStopped() {
	for i := range s.aliases {
		if !s.aliases[i].stopped {
			s.aliases[i].stopped = true
			s.aliases[i].stopReason = aliasStoppedByExit
		}
	}
}

func (s *postFlowState) findAlias(p guardPath) int {
	for i, a := range s.aliases {
		if a.path.equal(p) {
			return i
		}
	}
	return -1
}

func intersectNonNilPaths(a, b map[pathID]bool) map[pathID]bool {
	out := make(map[pathID]bool)
	if len(a) == 0 || len(b) == 0 {
		return out
	}
	for id := range a {
		if b[id] {
			out[id] = true
		}
	}
	return out
}

func joinErrLinks(a, b map[pathID]*types.Var, aNonNil, bNonNil map[pathID]bool) map[pathID]*types.Var {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	var out map[pathID]*types.Var
	for id, ev := range a {
		if ev != nil && (b[id] == ev || bNonNil[id]) {
			if out == nil {
				out = make(map[pathID]*types.Var)
			}
			out[id] = ev
		}
	}
	for id, ev := range b {
		if ev != nil && a[id] == nil && aNonNil[id] {
			if out == nil {
				out = make(map[pathID]*types.Var)
			}
			out[id] = ev
		}
	}
	return out
}

func joinAliasStopReasons(a, b aliasStopReason) aliasStopReason {
	if a == b {
		return a
	}
	if a == aliasStoppedByGuard || b == aliasStoppedByGuard {
		return aliasStoppedByGuard
	}
	if a == aliasStoppedByReassign || b == aliasStoppedByReassign {
		return aliasStoppedByReassign
	}
	if a == aliasStoppedByUnguardedSibling || b == aliasStoppedByUnguardedSibling {
		return aliasStoppedByUnguardedSibling
	}
	if a == aliasStoppedByUse || b == aliasStoppedByUse {
		return aliasStoppedByUse
	}
	return aliasStoppedByExit
}

func intersectKnownSliceLen(a, b map[pathID]int) map[pathID]int {
	out := make(map[pathID]int)
	if len(a) == 0 || len(b) == 0 {
		return out
	}
	for id, va := range a {
		if vb, ok := b[id]; ok && va == vb {
			out[id] = va
		}
	}
	return out
}

func intersectConstInitElems(
	paths *pathTable,
	aAll, bAll map[pathID]bool,
	aLen, bLen map[pathID]int,
	aMask, bMask map[pathID]uint64,
) map[pathID]uint64 {
	out := make(map[pathID]uint64)
	if (len(aAll) == 0 && len(aMask) == 0) || (len(bAll) == 0 && len(bMask) == 0) {
		return out
	}
	maskOf := func(all map[pathID]bool, knownLen map[pathID]int, m map[pathID]uint64, id pathID) uint64 {
		mask := m[id]
		if all[id] {
			kl := 0
			if n, ok := knownLen[id]; ok {
				kl = n + 1
			}
			var gp guardPath
			if paths != nil {
				gp = paths.get(id)
			}
			if !isMapType(gp.typ) {
				if n, hasN := constContainerLen(gp, kl); hasN && n > 0 {
					if full, ok := fullConstIndexMask(n); ok {
						mask |= full
					}
				}
			}
		}
		return mask
	}
	joinID := func(id pathID) uint64 {
		if aAll[id] && bAll[id] {
			return aMask[id] & bMask[id]
		}
		return maskOf(aAll, aLen, aMask, id) & maskOf(bAll, bLen, bMask, id)
	}
	for id := range aMask {
		if joined := joinID(id); joined != 0 {
			out[id] = joined
		}
	}
	for id := range bMask {
		if _, seen := out[id]; seen {
			continue
		}
		if joined := joinID(id); joined != 0 {
			out[id] = joined
		}
	}
	return out
}

func joinPostFlowState(paths *pathTable, a, b *postFlowState) *postFlowState {
	joinedSliceBases, joinedKnownLen := joinContainerTrackingMaps(
		a.sliceBases, b.sliceBases,
		a.knownSliceLen, b.knownSliceLen,
	)
	out := &postFlowState{
		closures:            make(map[pathID][]*ast.FuncLit, len(a.closures)+len(b.closures)),
		addrAliases:         make(map[pathID][]pathID, len(a.addrAliases)+len(b.addrAliases)),
		sliceBases:          joinedSliceBases,
		nonNilPaths:         intersectNonNilPaths(a.nonNilPaths, b.nonNilPaths),
		indepNonNil:         intersectNonNilPaths(a.indepNonNil, b.indepNonNil),
		knownNilPaths:       intersectNonNilPaths(a.knownNilPaths, b.knownNilPaths),
		allElemsNonNil:      intersectNonNilPaths(a.allElemsNonNil, b.allElemsNonNil),
		localFreshContainer: intersectNonNilPaths(a.localFreshContainer, b.localFreshContainer),
		knownSliceLen:       joinedKnownLen,
		constInitElems:      intersectConstInitElems(paths, a.allElemsNonNil, b.allElemsNonNil, a.knownSliceLen, b.knownSliceLen, a.constInitElems, b.constInitElems),
		boolNilLinks:        joinBoolNilLinkMaps(paths, a.boolNilLinks, b.boolNilLinks, a.nonNilPaths, b.nonNilPaths),
		errLinks:            joinErrLinks(a.errLinks, b.errLinks, a.nonNilPaths, b.nonNilPaths),
		eqAliases:           intersectEqPartitions(a.eqAliases, b.eqAliases),
	}
	for id, lits := range a.closures {
		if u := unionFuncLits(lits, b.closures[id]); len(u) > 0 {
			out.closures[id] = u
		}
	}
	for id, lits := range b.closures {
		if _, seen := a.closures[id]; !seen && len(lits) > 0 {
			out.closures[id] = slices.Clone(lits)
		}
	}
	for id, tgts := range a.addrAliases {
		if u := unionPathIDs(tgts, b.addrAliases[id]); len(u) > 0 {
			out.addrAliases[id] = u
		}
	}
	for id, tgts := range b.addrAliases {
		if _, seen := a.addrAliases[id]; !seen && len(tgts) > 0 {
			out.addrAliases[id] = slices.Clone(tgts)
		}
	}

	for _, aa := range a.aliases {
		idx := b.findAlias(aa.path)
		if idx < 0 {
			continue
		}
		ba := b.aliases[idx]
		joined := aa.clone()
		switch {
		case aa.stopped && ba.stopped:
			joined.stopped = true
			joined.stopReason = joinAliasStopReasons(aa.stopReason, ba.stopReason)
			joined.reassignedRaw = aa.reassignedRaw || ba.reassignedRaw
			joined.invalidated = aa.invalidated || ba.invalidated
		case aa.stopped:
			joined = ba.clone()
			if aa.reassignedRaw {
				joined.invalidated = true
			}
		case ba.stopped:
			joined = aa.clone()
			if ba.reassignedRaw {
				joined.invalidated = true
			}
		default:
			joined.stopped = false
			joined.stopReason = aliasNotStopped
			joined.invalidated = aa.invalidated || ba.invalidated
			for i := range joined.prefixSafe {
				if i < len(ba.prefixSafe) {
					joined.prefixSafe[i] = joined.prefixSafe[i] && ba.prefixSafe[i]
				}
			}
		}
		out.aliases = append(out.aliases, joined)
	}
	return out
}

func joinPostFlowStates(paths *pathTable, states []*postFlowState) *postFlowState {
	merged := states[0].clone()
	for _, next := range states[1:] {
		merged = joinPostFlowState(paths, merged, next)
	}
	return merged
}

type postBreakCollector struct {
	states []*postFlowState
}

type postBreakTarget struct {
	label     string
	collector *postBreakCollector
}

type escapingBranch struct {
	label          string
	state          *postFlowState
	originFrameIdx int
}

type postUseResult struct {
	postUses                 []guardUseLoc
	matchTargets             []string
	prefixTargets            []string
	allowedLitSpans          []posSpan
	sawInheritableClosureUse bool
	sawUntrackedControlFlow  bool
	sawGuardedUse            bool
	sawReassignedBeforeUse   bool
	sawUnguardedSiblingUse   bool
}

type postUseCollector struct {
	ctx                      *fileGuardCtx
	target                   guardPath
	initFacts                map[pathID]ptrFacts
	curScope                 *funcScopeInfo
	activeLoops              map[ast.Node]bool
	breakStack               []postBreakTarget
	continueStack            []postBreakTarget
	currentFrameIdx          int
	inLoopBackEdge           bool
	stopAtStmt               ast.Stmt
	inFuncSuppressed         bool
	inClosure                bool
	directUseRecorded        bool
	iifeReturnExits          *[]*postFlowState
	iifeDeferCalls           *[]*ast.CallExpr
	iifeHasRecoverDefer      bool
	iifeHasExplicitRecover   bool
	activeSyncIIFEs          map[*ast.FuncLit]bool
	out                      []guardUseLoc
	usedMatchTargets         []string
	usedPrefixTargets        []string
	allowedLitSpans          []posSpan
	escapingBreaks           []escapingBranch
	escapingContinues        []escapingBranch
	sawInheritableClosureUse bool
	sawUntrackedControlFlow  bool
	sawGuardedUse            bool
	sawReassignedBeforeUse   bool
	sawUnguardedSiblingUse   bool
}

// collectPostGuardUses collects the frontier of unprotected dereferences or
// nil-map writes of target (and copy-mediated aliases such as `u := req.User`,
// `r := req`, or `cfg := *in`, plus inherited captures inside closures) across
// trailing statements and reachable enclosing continuations / loop back-edges,
// tracking per-use branch-aware invalidation, flow-proven non-nil paths,
// outer-prefix safety, stored closures, and address-taken aliases.
func collectPostGuardUses(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	trailing []ast.Stmt,
	target guardPath,
	facts map[pathID]ptrFacts,
) postUseResult {
	closures := make(map[pathID][]*ast.FuncLit)
	addrAliases := make(map[pathID][]pathID)
	var sliceBases map[pathID][]pathID
	nonNilPaths := make(map[pathID]bool)
	indepNonNil := make(map[pathID]bool)
	knownNilPaths := make(map[pathID]bool)
	allElemsNonNil := make(map[pathID]bool)
	localFreshContainer := make(map[pathID]bool)
	knownSliceLen := make(map[pathID]int)
	constInitElems := make(map[pathID]uint64)
	var errLinks map[pathID]*types.Var
	for id, pf := range facts {
		if len(pf.closureLits) > 0 {
			closures[id] = slices.Clone(pf.closureLits)
		}
		if len(pf.addrTargets) > 0 {
			addrAliases[id] = slices.Clone(pf.addrTargets)
		}
		if len(pf.sliceBases) > 0 {
			if sliceBases == nil {
				sliceBases = make(map[pathID][]pathID)
			}
			sliceBases[id] = slices.Clone(pf.sliceBases)
		}
		if isProvenNonNil(pf) {
			nonNilPaths[id] = true
			indepNonNil[id] = true
		} else if pf.knownNil {
			knownNilPaths[id] = true
		}
		if pf.hasAllElemsNonNil() {
			allElemsNonNil[id] = true
		}
		if pf.localFreshContainer {
			localFreshContainer[id] = true
		}
		if pf.knownLenPlusOne > 0 {
			knownSliceLen[id] = pf.knownLenPlusOne - 1
		}
		if mask := pf.initConstIndices | pf.softInitConstIndices; mask != 0 {
			constInitElems[id] = mask
		}
		if pf.fromErrVar != nil {
			if errLinks == nil {
				errLinks = make(map[pathID]*types.Var)
			}
			errLinks[id] = pf.fromErrVar
		}
	}

	// Policy [R-COPY]: seed initial activeAliases from ALL paths in the
	// guarded target's live must-equal equivalence class (including sub-path
	// prefix expansions such as `r == req` -> `r.User` <-> `req.User`).
	initialPaths := eqAliasPaths(ctx, target, facts)
	aliases := make([]trackedAlias, 0, len(initialPaths))
	for _, ap := range initialPaths {
		prefixes := ap.strictPointerPrefixes()
		prefixSafe := make([]bool, len(prefixes))
		for i, pref := range prefixes {
			prefixSafe[i] = isPathGuaranteedSafe(ctx, pref, facts)
		}
		aliases = append(aliases, trackedAlias{
			path:       ap,
			prefixes:   prefixes,
			prefixSafe: prefixSafe,
		})
		nonNilPaths[ctx.paths.intern(ap)] = true
	}

	state := &postFlowState{
		aliases:             aliases,
		closures:            closures,
		addrAliases:         addrAliases,
		sliceBases:          sliceBases,
		nonNilPaths:         nonNilPaths,
		indepNonNil:         indepNonNil,
		knownNilPaths:       knownNilPaths,
		allElemsNonNil:      allElemsNonNil,
		localFreshContainer: localFreshContainer,
		knownSliceLen:       knownSliceLen,
		constInitElems:      constInitElems,
		boolNilLinks:        factsBoolNilLinks(ctx.paths, facts),
		errLinks:            errLinks,
		eqAliases:           eqPartitionFromFacts(facts),
	}
	activeLoops := maps.Clone(ctx.activeLoops)
	if activeLoops == nil {
		activeLoops = make(map[ast.Node]bool)
	}
	c := &postUseCollector{
		ctx:              ctx,
		target:           target,
		initFacts:        facts,
		curScope:         ctx.funcScope,
		activeLoops:      activeLoops,
		currentFrameIdx:  len(ctx.enclosingFrames) - 1,
		inFuncSuppressed: ctx.funcSuppressed,
	}
	c.collectStmtList(trailing, true, state)
	if len(ctx.enclosingFrames) > 0 {
		c.propagateEnclosingFrames(guardStmt, trailing, state)
	}
	return postUseResult{
		postUses:                 c.out,
		matchTargets:             c.usedMatchTargets,
		prefixTargets:            c.usedPrefixTargets,
		allowedLitSpans:          c.allowedLitSpans,
		sawInheritableClosureUse: c.sawInheritableClosureUse,
		sawUntrackedControlFlow:  c.sawUntrackedControlFlow,
		sawGuardedUse:            c.sawGuardedUse,
		sawReassignedBeforeUse:   c.sawReassignedBeforeUse,
		sawUnguardedSiblingUse:   c.sawUnguardedSiblingUse,
	}
}

func (c *postUseCollector) isExprFlowNonNil(
	expr ast.Expr,
	nonNilPaths map[pathID]bool,
	eq eqPartition,
	allElemsNonNil map[pathID]bool,
	constInitElems map[pathID]uint64,
	knownNilPaths map[pathID]bool,
) bool {
	if expr == nil {
		return false
	}
	info := c.ctx.pkg.TypesInfo
	if guaranteedNonNilOrigin(info, expr) != "" {
		return true
	}
	expr = unwrapTransparentPtrConv(info, expr)
	if gp, st := resolveGuardPath(info, expr); st == pathOK {
		id := c.ctx.paths.intern(gp)
		if nonNilPaths[id] {
			return true
		}
		if gp.depth == 0 && c.ctx.pkgNonNilVars[gp.root] != "" {
			return true
		}
		if !knownNilPaths[id] && postContainerAllElemsNonNilForIndexPath(c.ctx.paths, eq, allElemsNonNil, constInitElems, gp) {
			return true
		}
	}
	return false
}

func (c *postUseCollector) isExprFlowKnownNil(expr ast.Expr, knownNilPaths map[pathID]bool) bool {
	if expr == nil {
		return false
	}
	info := c.ctx.pkg.TypesInfo
	if isExplicitNilExpr(info, expr) {
		return true
	}
	expr = unwrapTransparentPtrConv(info, expr)
	if gp, st := resolveGuardPath(info, expr); st == pathOK {
		return knownNilPaths[c.ctx.paths.intern(gp)]
	}
	return false
}

func (c *postUseCollector) recordBreakState(label *ast.Ident, state *postFlowState) bool {
	if len(c.breakStack) == 0 {
		return false
	}
	if label == nil {
		top := c.breakStack[len(c.breakStack)-1]
		if top.collector != nil {
			top.collector.states = append(top.collector.states, state.clone())
		}
		return true
	}
	for i := len(c.breakStack) - 1; i >= 0; i-- {
		if c.breakStack[i].label == label.Name {
			if c.breakStack[i].collector != nil {
				c.breakStack[i].collector.states = append(c.breakStack[i].collector.states, state.clone())
			}
			return true
		}
	}
	return false
}

func (c *postUseCollector) recordContinueState(label *ast.Ident, state *postFlowState) bool {
	if len(c.continueStack) == 0 {
		return false
	}
	if label == nil {
		top := c.continueStack[len(c.continueStack)-1]
		if top.collector != nil {
			top.collector.states = append(top.collector.states, state.clone())
		}
		return true
	}
	for i := len(c.continueStack) - 1; i >= 0; i-- {
		if c.continueStack[i].label == label.Name {
			if c.continueStack[i].collector != nil {
				c.continueStack[i].collector.states = append(c.continueStack[i].collector.states, state.clone())
			}
			return true
		}
	}
	return false
}

func (c *postUseCollector) noteStoppedAliasUse(a *trackedAlias) {
	switch a.stopReason {
	case aliasStoppedByGuard:
		c.sawGuardedUse = true
	case aliasStoppedByReassign:
		c.sawReassignedBeforeUse = true
	case aliasStoppedByUnguardedSibling:
		c.sawUnguardedSiblingUse = true
	}
}

func (c *postUseCollector) recordSkippedUseReason(stmts []ast.Stmt, state *postFlowState) {
	if len(stmts) == 0 || state == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	var guardedPaths, reassignedPaths, siblingPaths []guardPath
	for _, a := range state.aliases {
		if !a.stopped {
			continue
		}
		switch a.stopReason {
		case aliasStoppedByGuard:
			guardedPaths = append(guardedPaths, a.path)
		case aliasStoppedByReassign:
			reassignedPaths = append(reassignedPaths, a.path)
		case aliasStoppedByUnguardedSibling:
			siblingPaths = append(siblingPaths, a.path)
		}
	}
	scanStmts := stmts
	if c.stopAtStmt != nil {
		for i, stmt := range stmts {
			if stmt == c.stopAtStmt {
				scanStmts = stmts[:i]
				break
			}
		}
	}
	if len(scanStmts) == 0 {
		return
	}
	if len(guardedPaths) > 0 && !c.sawGuardedUse {
		if stmtListHasUseAliases(info, scanStmts, guardedPaths, c.stopAtStmt) ||
			stmtListHasClosureOnlyUseAliases(info, scanStmts, guardedPaths) {
			c.sawGuardedUse = true
		}
	}
	if len(reassignedPaths) > 0 && !c.sawReassignedBeforeUse {
		if stmtListHasUseAliases(info, scanStmts, reassignedPaths, c.stopAtStmt) ||
			stmtListHasClosureOnlyUseAliases(info, scanStmts, reassignedPaths) {
			c.sawReassignedBeforeUse = true
		}
	}
	if len(siblingPaths) > 0 && !c.sawUnguardedSiblingUse {
		if stmtListHasUseAliases(info, scanStmts, siblingPaths, c.stopAtStmt) ||
			stmtListHasClosureOnlyUseAliases(info, scanStmts, siblingPaths) {
			c.sawUnguardedSiblingUse = true
		}
	}
}

func (c *postUseCollector) recordSkippedExprUseReason(expr ast.Expr, state *postFlowState) {
	if expr == nil || state == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	var guardedPaths, reassignedPaths, siblingPaths []guardPath
	for _, a := range state.aliases {
		if !a.stopped {
			continue
		}
		switch a.stopReason {
		case aliasStoppedByGuard:
			guardedPaths = append(guardedPaths, a.path)
		case aliasStoppedByReassign:
			reassignedPaths = append(reassignedPaths, a.path)
		case aliasStoppedByUnguardedSibling:
			siblingPaths = append(siblingPaths, a.path)
		}
	}
	hasExprClosureUse := func(paths []guardPath) bool {
		found := false
		ast.Inspect(expr, func(n ast.Node) bool {
			if n == nil || found {
				return false
			}
			if lit, ok := n.(*ast.FuncLit); ok && lit.Body != nil {
				if stmtListHasUseAliases(info, lit.Body.List, paths, nil) ||
					stmtListHasClosureOnlyUseAliases(info, lit.Body.List, paths) {
					found = true
				}
				return false
			}
			return true
		})
		return found
	}
	if len(guardedPaths) > 0 && !c.sawGuardedUse {
		if nodeHasUseAliases(info, expr, guardedPaths, nil) || hasExprClosureUse(guardedPaths) {
			c.sawGuardedUse = true
		}
	}
	if len(reassignedPaths) > 0 && !c.sawReassignedBeforeUse {
		if nodeHasUseAliases(info, expr, reassignedPaths, nil) || hasExprClosureUse(reassignedPaths) {
			c.sawReassignedBeforeUse = true
		}
	}
	if len(siblingPaths) > 0 && !c.sawUnguardedSiblingUse {
		if nodeHasUseAliases(info, expr, siblingPaths, nil) || hasExprClosureUse(siblingPaths) {
			c.sawUnguardedSiblingUse = true
		}
	}
}

type postCondBranchState struct {
	state     *postFlowState
	eqPairs   [][2]guardPath
	uneqPairs [][2]guardPath
}

func (s postCondBranchState) clone() postCondBranchState {
	return postCondBranchState{
		state:     s.state.clone(),
		eqPairs:   slices.Clone(s.eqPairs),
		uneqPairs: slices.Clone(s.uneqPairs),
	}
}

func joinPostCondBranchStates(paths *pathTable, a, b postCondBranchState) postCondBranchState {
	return postCondBranchState{
		state:     joinPostFlowState(paths, a.state, b.state),
		eqPairs:   intersectCondPairs(a.eqPairs, b.eqPairs),
		uneqPairs: intersectCondPairs(a.uneqPairs, b.uneqPairs),
	}
}

func (c *postUseCollector) evalPostCond(
	in *postFlowState,
	cond ast.Expr,
	localUncond, dominates, evalExpr bool,
) (whenTrue, whenFalse *postFlowState) {
	tState, fState := c.evalPostCondBranch(postCondBranchState{state: in.clone()}, cond, localUncond, dominates, evalExpr)
	return tState.state, fState.state
}

func (c *postUseCollector) evalPostCondBranch(
	in postCondBranchState,
	cond ast.Expr,
	localUncond, dominates, evalExpr bool,
) (whenTrue, whenFalse postCondBranchState) {
	info := c.ctx.pkg.TypesInfo
	return evalShortCircuitCond(
		info,
		in,
		cond,
		localUncond,
		dominates,
		func(s postCondBranchState) postCondBranchState { return s.clone() },
		func(a, b postCondBranchState) postCondBranchState { return joinPostCondBranchStates(c.ctx.paths, a, b) },
		func(cur postCondBranchState, expr ast.Expr, lu, dom bool) (postCondBranchState, postCondBranchState) {
			// Atomic sub-expression: apply side effects FIRST, then leaf refinements.
			base := cur.clone()
			if evalExpr {
				branchErrorsAs := collectBranchControlledErrorsAsCalls(info, expr)
				c.collectExprWithSkip(expr, lu, dom, base.state, false, branchErrorsAs)
				if (len(base.eqPairs) > 0 || len(base.uneqPairs) > 0) && condLeafHasPotentialCall(info, expr, branchErrorsAs) {
					base.eqPairs = nil
					base.uneqPairs = nil
				}
			}
			tState := base.clone()
			c.applyAtomicCondToPostState(&tState, expr, true)
			fState := base.clone()
			c.applyAtomicCondToPostState(&fState, expr, false)
			return tState, fState
		},
	)
}

func (s *postFlowState) mapRef(scope *funcScopeInfo) mapFlowStateRef {
	return mapFlowStateRef{
		scope:               scope,
		indepNonNil:         s.indepNonNil,
		nonNilPaths:         s.nonNilPaths,
		knownNilPaths:       s.knownNilPaths,
		allElemsNonNil:      s.allElemsNonNil,
		localFreshContainer: s.localFreshContainer,
		knownSliceLen:       s.knownSliceLen,
		constInitElems:      s.constInitElems,
		sliceBases:          s.sliceBases,
		boolNilLinks:        s.boolNilLinks,
		errLinks:            s.errLinks,
		eqAliases:           &s.eqAliases,
	}
}

func (c *postUseCollector) applyAtomicCondToPostState(st *postCondBranchState, cond ast.Expr, condTrue bool) {
	state := st.state
	impliedNonNil := applyAtomicCondToMapState(
		c.ctx, state.mapRef(c.curScope), &st.eqPairs, &st.uneqPairs, cond, condTrue, false,
		func(vars []*types.Var) {
			for _, ptrVar := range vars {
				c.invalidateStrictSubPathsByVar(ptrVar, state)
			}
		},
	)
	c.markPostStateImpliedNonNilAliases(impliedNonNil, state)
}

func (c *postUseCollector) applyCondToState(info *types.Info, cond ast.Expr, condTrue bool, state *postFlowState) {
	tState, fState := c.evalPostCond(state, cond, true, false, false)
	if condTrue {
		*state = *tState
	} else {
		*state = *fState
	}
}

func (c *postUseCollector) needsPostStopFlowTracking(dominates bool, state *postFlowState) bool {
	if state == nil || !state.allStopped() {
		return false
	}
	if dominates && len(c.breakStack) == 0 && len(c.continueStack) == 0 && len(c.ctx.enclosingFrames) == 0 {
		return false
	}
	for _, a := range state.aliases {
		if a.isLiveStoppedForJoin() {
			return true
		}
	}
	return false
}

func (c *postUseCollector) shouldStopCollecting(dominates bool, state *postFlowState) bool {
	return state.allStopped() && !c.needsPostStopFlowTracking(dominates, state)
}

func (c *postUseCollector) collectStmtList(stmts []ast.Stmt, dominates bool, state *postFlowState) bool {
	if c.shouldStopCollecting(dominates, state) {
		c.recordSkippedUseReason(stmts, state)
		c.recordStoppedEscapingBranches(stmts, state)
		return true
	}
	for i, stmt := range stmts {
		if c.stopAtStmt != nil && stmt == c.stopAtStmt {
			state.markAllStopped()
			return true
		}
		if c.collectStmt(stmt, dominates, state) || c.shouldStopCollecting(dominates, state) {
			rest := stmts[i+1:]
			if len(rest) > 0 {
				if !stmtExitsEarly(c.ctx.pkg.TypesInfo, stmt) {
					c.recordSkippedUseReason(rest, state)
					c.recordStoppedEscapingBranches(rest, state)
				}
				if c.curScope != nil && c.curScope.hasGoto && stmtListHasGotoTargetLabel(rest, c.curScope) {
					c.sawUntrackedControlFlow = true
				}
			}
			return true
		}
	}
	return c.shouldStopCollecting(dominates, state)
}

func (c *postUseCollector) collectStmt(stmt ast.Stmt, dominates bool, state *postFlowState) bool {
	return c.collectStmtWithLabel(stmt, dominates, state, "")
}

func (c *postUseCollector) collectStmtWithLabel(stmt ast.Stmt, dominates bool, state *postFlowState, label string) bool {
	if stmt == nil || c.shouldStopCollecting(dominates, state) {
		return c.shouldStopCollecting(dominates, state)
	}
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return c.collectStmtList(s.List, dominates, state)
	case *ast.IfStmt, *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt, *ast.LabeledStmt:
		return c.collectControlFlowStmt(s, dominates, state, label)
	default:
		return c.collectSimpleStmt(s, dominates, state)
	}
}

func (c *postUseCollector) collectControlFlowStmt(stmt ast.Stmt, dominates bool, state *postFlowState, label string) bool {
	info := c.ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.IfStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, state) {
			return true
		}
		if exprMayPanic(info, s.Cond) {
			c.recordExplicitRecoverPrePanic(state)
		}
		thenState, elseState := c.evalPostCond(state, s.Cond, true, dominates, true)
		if s.Body != nil {
			if c.shouldStopCollecting(false, thenState) {
				c.recordSkippedUseReason(s.Body.List, thenState)
				c.recordStoppedEscapingBranches(s.Body.List, thenState)
			} else {
				c.collectStmtList(s.Body.List, false, thenState)
			}
		}
		if s.Else != nil {
			if c.shouldStopCollecting(false, elseState) {
				c.recordSkippedUseReason([]ast.Stmt{s.Else}, elseState)
				c.recordStoppedEscapingBranches([]ast.Stmt{s.Else}, elseState)
			} else {
				c.collectStmt(s.Else, false, elseState)
			}
		}
		thenExits := blockExitsEarly(info, s.Body)
		elseExits := s.Else != nil && stmtExitsEarly(info, s.Else)
		switch {
		case thenExits && elseExits:
			state.markAllStopped()
			return true
		case thenExits && !elseExits:
			*state = *elseState
		case elseExits && !thenExits:
			*state = *thenState
		default:
			*state = *joinPostFlowState(c.ctx.paths, thenState, elseState)
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.ForStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, state) {
			return true
		}
		loopClosures, loopAddrs := collectScopedClosuresAndAddrs(c.ctx, s, state.closures, state.addrAliases)
		bodyState := state.clone()
		bodyState.closures = loopClosures
		bodyState.addrAliases = loopAddrs
		head := c.computeLoopHeadState(s, bodyState, false)
		head.applyTo(bodyState)
		// Flow-sensitive back-edge invalidation across Cond, Body, and Post.
		sim := c.applyLoopBackEdgeInvalidation(s, label, bodyState, head)

		alwaysEnters := s.Cond == nil
		if !alwaysEnters {
			if val, isConst := boolConstValue(info, s.Cond); isConst && val {
				alwaysEnters = true
			}
		}
		var breakCol *postBreakCollector
		if alwaysEnters {
			breakCol = &postBreakCollector{}
		}
		contCol := &postBreakCollector{}
		c.activeLoops[s] = true
		c.breakStack = append(c.breakStack, postBreakTarget{label: label, collector: breakCol})
		c.continueStack = append(c.continueStack, postBreakTarget{label: label, collector: contCol})
		condStopped := false
		if s.Cond != nil {
			if exprMayPanic(info, s.Cond) {
				c.recordExplicitRecoverPrePanic(bodyState)
			}
			condTrue, condFalse := c.evalPostCond(bodyState, s.Cond, true, dominates, true)
			condMerged := joinPostFlowState(c.ctx.paths, condTrue, condFalse)
			for i := range state.aliases {
				if i < len(condMerged.aliases) && condMerged.aliases[i].stopped {
					state.aliases[i].stopped = true
					if state.aliases[i].stopReason == aliasNotStopped {
						state.aliases[i].stopReason = condMerged.aliases[i].stopReason
					}
					if condMerged.aliases[i].reassignedRaw {
						state.aliases[i].reassignedRaw = true
					}
				}
			}
			condStopped = c.shouldStopCollecting(dominates, condMerged)
			bodyState = condTrue
		}
		if !condStopped {
			if c.shouldStopCollecting(false, bodyState) {
				if s.Body != nil {
					c.recordSkippedUseReason(s.Body.List, bodyState)
				}
				if s.Post != nil {
					c.recordSkippedUseReason([]ast.Stmt{s.Post}, bodyState)
				}
			} else {
				if s.Body != nil {
					if c.iifeReturnExits != nil && blockCanBackEdge(info, s.Body) {
						c.latchLoopRecoverDefers(s.Body)
					}
					c.collectStmtList(s.Body.List, false, bodyState)
				}
				if s.Post != nil {
					var postEntries []*postFlowState
					if s.Body == nil || !stmtListExitsEarly(info, s.Body.List) {
						postEntries = append(postEntries, bodyState)
					}
					postEntries = append(postEntries, contCol.states...)
					if len(postEntries) > 0 {
						postState := joinPostFlowStates(c.ctx.paths, postEntries)
						if c.shouldStopCollecting(false, postState) {
							c.recordSkippedUseReason([]ast.Stmt{s.Post}, postState)
						} else {
							c.collectStmt(s.Post, false, postState)
						}
					}
				}
			}
		}
		c.continueStack = c.continueStack[:len(c.continueStack)-1]
		c.breakStack = c.breakStack[:len(c.breakStack)-1]
		delete(c.activeLoops, s)
		if condStopped {
			return c.shouldStopCollecting(dominates, state)
		}
		if alwaysEnters && breakCol != nil && (c.curScope == nil || !c.curScope.hasGoto) {
			if len(breakCol.states) == 0 {
				for i := range state.aliases {
					state.aliases[i].stopped = true
					state.aliases[i].stopReason = aliasStoppedByExit
					state.aliases[i].reassignedRaw = false
				}
				return true
			}
			joined := joinPostFlowStates(c.ctx.paths, breakCol.states)
			joined.closures = loopClosures
			joined.addrAliases = loopAddrs
			if sim != nil {
				applyLoopDirtyToState(sim.breakEdge, joined)
			}
			*state = *joined
			return c.shouldStopCollecting(dominates, state)
		}
		state.closures = loopClosures
		state.addrAliases = loopAddrs
		if sim != nil {
			c.applyPostLoopDirtyToState(s, sim, state, head)
		} else {
			c.applyNodeInvalidationToState(s.Cond, state, false, false, nil, nil)
			c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
			c.applyNodeInvalidationToState(s.Post, state, false, false, nil, nil)
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.RangeStmt:
		if !isUnevaluatedRangeExpr(info, s) {
			if exprMayPanic(info, s.X) || rangeExprIsPanickingArrayPtr(info, s) {
				c.recordExplicitRecoverPrePanic(state)
			}
			if c.collectExpr(s.X, true, dominates, state, false) {
				return true
			}
			c.collectRangeArrayTarget(s, dominates, state)
			if c.shouldStopCollecting(dominates, state) {
				return true
			}
		}
		loopClosures, loopAddrs := collectScopedClosuresAndAddrs(c.ctx, s, state.closures, state.addrAliases)
		bodyState := state.clone()
		bodyState.closures = loopClosures
		bodyState.addrAliases = loopAddrs
		postHead := c.computeLoopHeadState(s, bodyState, false)
		bodyHead := c.computeLoopHeadState(s, bodyState, true)
		bodyHead.applyTo(bodyState)
		if isChanOrFuncRange(info, s) {
			c.demotePostStateForNonTargetingOp(bodyState)
		}
		rangeValAllNonNil := c.isRangeSourceAllElemsNonNil(s.X, bodyHead.eqAliases, state.nonNilPaths, bodyHead.allElemsNonNil, bodyHead.knownSliceLen, bodyHead.constInitElems, bodyHead.knownNilPaths)
		c.applyRangeHeaderInvalidation(s, bodyState, rangeValAllNonNil)
		sim := c.applyLoopBackEdgeInvalidation(s, label, bodyState, bodyHead)
		var backEdgeDem linkDemotion
		if sim != nil {
			backEdgeDem = sim.rangeBackEdgeDem
		} else {
			backEdgeDem = rangeLoopBodyFallbackDemotionForRange(c.ctx, s)
		}
		applyRangeBodyEntryEqLinkToPartitionWithDemotion(info, c.curScope, c.ctx.paths, s, &bodyState.eqAliases, backEdgeDem)
		// Policy [R-JOIN] / F2-23: entering `for range m` proves the map base m
		// (and any path must-equal to m at loop entry, including prefix aliases)
		// non-nil inside the loop body independently of any pre-loop nil guard on m.
		// Run AFTER applyLoopBackEdgeInvalidation so post-loop invalidations (e.g.
		// `m = nil` inside the loop before a post-loop write) are still tracked in
		// `sim`, and leave post-loop `state` unstopped because a nil map runs 0 times.
		if mapPath, st := resolveGuardPath(info, s.X); st == pathOK && mapPath.isMap {
			for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, c.ctx.paths.intern(mapPath)) {
				mp := c.ctx.paths.get(mid)
				for i := range bodyState.aliases {
					if bodyState.aliases[i].path.equal(mp) {
						if !bodyState.aliases[i].stopped {
							bodyState.aliases[i].stopped = true
							bodyState.aliases[i].stopReason = aliasStoppedByGuard
							bodyState.aliases[i].reassignedRaw = false
						} else if bodyState.aliases[i].isLiveStoppedForJoin() {
							bodyState.aliases[i].reassignedRaw = false
						}
					}
				}
			}
		}
		// Policy [R-COPY] / F2-09: ranging over an all-non-nil composite literal
		// (or tracked container with allElemsNonNil) proves the range value
		// variable non-nil on every iteration entry.
		if rangeValAllNonNil && s.Value != nil {
			if vp, st := resolveGuardPath(info, s.Value); st == pathOK {
				vid := c.ctx.paths.intern(vp)
				bodyState.nonNilPaths[vid] = true
				bodyState.indepNonNil[vid] = true
				delete(bodyState.knownNilPaths, vid)
				for i := range bodyState.aliases {
					if bodyState.aliases[i].path.equal(vp) {
						if !bodyState.aliases[i].stopped {
							bodyState.aliases[i].stopped = true
							bodyState.aliases[i].stopReason = aliasStoppedByReassign
							bodyState.aliases[i].reassignedRaw = false
						} else if bodyState.aliases[i].isLiveStoppedForJoin() {
							bodyState.aliases[i].reassignedRaw = false
						}
					}
				}
			}
		}

		c.activeLoops[s] = true
		c.breakStack = append(c.breakStack, postBreakTarget{label: label})
		c.continueStack = append(c.continueStack, postBreakTarget{label: label})
		if c.shouldStopCollecting(false, bodyState) {
			if s.Key != nil {
				c.recordSkippedExprUseReason(s.Key, bodyState)
			}
			if s.Body != nil {
				c.recordSkippedUseReason(s.Body.List, bodyState)
			}
		} else if c.collectExpr(s.Key, true, false, bodyState, false) {
			if s.Body != nil {
				c.recordSkippedUseReason(s.Body.List, bodyState)
			}
		} else if s.Body != nil {
			if assignLHSMayPanic(info, s.Key) || assignLHSMayPanic(info, s.Value) {
				c.recordExplicitRecoverPrePanic(bodyState)
			}
			if c.iifeReturnExits != nil && blockCanBackEdge(info, s.Body) {
				c.latchLoopRecoverDefers(s.Body)
			}
			c.collectStmtList(s.Body.List, false, bodyState)
		}
		c.continueStack = c.continueStack[:len(c.continueStack)-1]
		c.breakStack = c.breakStack[:len(c.breakStack)-1]
		delete(c.activeLoops, s)
		state.closures = loopClosures
		state.addrAliases = loopAddrs
		if sim != nil {
			c.applyPostLoopDirtyToState(s, sim, state, postHead)
		} else {
			c.applyRangeHeaderInvalidation(s, state, rangeValAllNonNil)
			c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
		}
		if isChanOrFuncRange(info, s) {
			c.demotePostStateForNonTargetingOp(state)
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.SwitchStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, state) {
			return true
		}
		if exprMayPanic(info, s.Tag) {
			c.recordExplicitRecoverPrePanic(state)
		}
		if c.collectExpr(s.Tag, true, dominates, state, false) {
			return true
		}
		if s.Body != nil {
			col := &postBreakCollector{}
			c.breakStack = append(c.breakStack, postBreakTarget{label: label, collector: col})
			surviving, remaining, hasDefault := c.collectSwitchClauses(s.Tag, s.Body.List, state)
			c.breakStack = c.breakStack[:len(c.breakStack)-1]
			if c.curScope != nil && c.curScope.hasGoto && hasSwitchBreak(s.Body) {
				c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
			} else {
				surviving = append(surviving, col.states...)
				if !hasDefault {
					surviving = append(surviving, remaining)
				}
				if len(surviving) == 0 {
					state.markAllStopped()
					return true
				}
				*state = *joinPostFlowStates(c.ctx.paths, surviving)
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.TypeSwitchStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, state) {
			return true
		}
		if s.Assign != nil {
			if typeSwitchAssignMayPanic(info, s.Assign) {
				c.recordExplicitRecoverPrePanic(state)
			}
			if c.collectStmt(s.Assign, dominates, state) {
				return true
			}
		}
		if s.Body != nil {
			col := &postBreakCollector{}
			c.breakStack = append(c.breakStack, postBreakTarget{label: label, collector: col})
			var surviving []*postFlowState
			hasDefault := false
			for _, item := range s.Body.List {
				cc, ok := item.(*ast.CaseClause)
				if !ok {
					continue
				}
				if len(cc.List) == 0 {
					hasDefault = true
				}
				caseState := state.clone()
				c.collectStmtList(cc.Body, false, caseState)
				if !stmtListExitsEarly(info, cc.Body) {
					surviving = append(surviving, caseState)
				}
			}
			c.breakStack = c.breakStack[:len(c.breakStack)-1]
			if c.curScope != nil && c.curScope.hasGoto && hasSwitchBreak(s.Body) {
				c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
			} else {
				surviving = append(surviving, col.states...)
				if !hasDefault {
					surviving = append(surviving, state.clone())
				}
				if len(surviving) == 0 {
					state.markAllStopped()
					return true
				}
				*state = *joinPostFlowStates(c.ctx.paths, surviving)
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.SelectStmt:
		if s.Body != nil {
			// Per Go spec, evaluate all clause channel and send-value operands
			// once in source order upon entering select before cloning per case.
			for _, item := range s.Body.List {
				cc, ok := item.(*ast.CommClause)
				if !ok || cc.Comm == nil {
					continue
				}
				for _, op := range selectCommEntryOperands(cc.Comm) {
					if op == nil {
						continue
					}
					if c.iifeReturnExits != nil && c.iifeHasExplicitRecover && exprMayPanic(info, op) {
						c.recordExplicitRecoverPrePanic(state)
					}
					if c.collectExpr(op, true, dominates, state, false) {
						return true
					}
				}
			}
			col := &postBreakCollector{}
			c.breakStack = append(c.breakStack, postBreakTarget{label: label, collector: col})
			var surviving []*postFlowState
			for _, item := range s.Body.List {
				if cc, ok := item.(*ast.CommClause); ok {
					commState := state.clone()
					if cc.Comm == nil || !c.collectSelectCommSelected(cc.Comm, commState) {
						c.collectStmtList(cc.Body, false, commState)
					}
					if !stmtListExitsEarly(info, cc.Body) {
						surviving = append(surviving, commState)
					}
				}
			}
			c.breakStack = c.breakStack[:len(c.breakStack)-1]
			if c.curScope != nil && c.curScope.hasGoto && hasSwitchBreak(s.Body) {
				c.applyNodeInvalidationToState(s.Body, state, false, false, nil, nil)
			} else {
				surviving = append(surviving, col.states...)
				if len(surviving) == 0 {
					state.markAllStopped()
					return true
				}
				*state = *joinPostFlowStates(c.ctx.paths, surviving)
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.LabeledStmt:
		lbl := ""
		if s.Label != nil {
			lbl = s.Label.Name
		}
		if c.curScope != nil && c.curScope.isGotoTargetLabel(lbl) {
			c.sawUntrackedControlFlow = true
			for i := range state.aliases {
				if state.aliases[i].isLiveStoppedForJoin() {
					state.aliases[i].reassignedRaw = true
				}
			}
			state.markAllStopped()
			return true
		}
		labelDominates := dominates && (c.curScope == nil || !c.curScope.hasGoto)
		return c.collectStmtWithLabel(s.Stmt, labelDominates, state, lbl)
	}
	return false
}

func (c *postUseCollector) collectSelectCommSelected(comm ast.Stmt, state *postFlowState) bool {
	switch s := comm.(type) {
	case *ast.SendStmt:
		c.recordPostSendClosuresAndAddrs(s.Chan, s.Value, state)
		c.applyStorageEscapeInvalidation(s.Value, state)
		c.demotePostStateForNonTargetingOp(state)
		return c.shouldStopCollecting(false, state)
	case *ast.ExprStmt:
		c.demotePostStateForNonTargetingOp(state)
		return c.shouldStopCollecting(false, state)
	case *ast.AssignStmt:
		c.demotePostStateForNonTargetingOp(state)
		return c.collectSimpleStmt(&ast.AssignStmt{Lhs: s.Lhs, TokPos: s.TokPos, Tok: s.Tok}, false, state)
	}
	return false
}

func (c *postUseCollector) collectRangeArrayTarget(s *ast.RangeStmt, dominates bool, state *postFlowState) {
	info := c.ctx.pkg.TypesInfo
	matched := false
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.path.isMap {
			continue
		}
		if a.stopped {
			if isPanickingArrayRange(info, s, a.path) {
				c.noteStoppedAliasUse(a)
			}
			continue
		}
		if isPanickingArrayRange(info, s, a.path) {
			usedPath := a.path
			if gp, st := resolveGuardPath(info, s.X); st == pathOK && gp.equal(a.path) {
				usedPath = gp
			}
			c.recordAliasUse(a, usedPath, state, s.Pos(), s.X.Pos(), true, true, dominates)
			matched = true
		}
	}
	if !matched {
		if gp, st := resolveGuardPath(info, s.X); st == pathOK && !gp.isMap && isPanickingArrayRange(info, s, gp) {
			if !c.ctx.isPosNoLintSuppressed(s.Pos()) && !c.ctx.isPosNoLintSuppressed(s.X.Pos()) {
				c.tryAdvanceAllPrefixes(state, gp)
			}
		}
	}
}

func (c *postUseCollector) collectSwitchClauses(
	tag ast.Expr,
	stmts []ast.Stmt,
	baseState *postFlowState,
) (surviving []*postFlowState, remaining *postFlowState, hasDefault bool) {
	info := c.ctx.pkg.TypesInfo

	// Pass 1: evaluate non-default case expressions strictly top-to-bottom and
	// left-to-right (Go spec), threading unconditional dereferences and negated
	// conditions into remaining so later case expressions and default clauses
	// observe Policy §5 propagation from earlier case expressions.
	remaining = baseState.clone()
	caseEntries := make(map[int]*postFlowState, len(stmts))
	for idx, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok || len(cc.List) == 0 {
			continue
		}
		allMatchState := make([]*postFlowState, 0, len(cc.List))
		for _, expr := range cc.List {
			if exprMayPanic(info, expr) {
				c.recordExplicitRecoverPrePanic(remaining)
			}
			if tag == nil {
				exprState, nextRemaining := c.evalPostCond(remaining, expr, true, false, true)
				allMatchState = append(allMatchState, exprState)
				remaining = nextRemaining
				continue
			}
			c.collectExprWithSkip(expr, true, false, remaining, false, nil)
			exprState := remaining.clone()
			cond := switchCaseCondExpr(tag, expr)
			c.applyCondToState(info, cond, true, exprState)
			allMatchState = append(allMatchState, exprState)
			c.applyCondToState(info, cond, false, remaining)
		}
		if len(allMatchState) > 0 {
			caseEntries[idx] = joinPostFlowStates(c.ctx.paths, allMatchState)
		}
	}

	var prevFallthrough *postFlowState
	for idx, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}

		var caseState *postFlowState
		if len(cc.List) == 0 {
			hasDefault = true
			caseState = remaining.clone()
		} else if entry := caseEntries[idx]; entry != nil {
			caseState = entry
		} else {
			caseState = baseState.clone()
		}

		if prevFallthrough != nil {
			caseState = joinPostFlowState(c.ctx.paths, caseState, prevFallthrough)
		}

		if c.shouldStopCollecting(false, caseState) {
			c.recordSkippedUseReason(cc.Body, caseState)
		} else {
			c.collectStmtList(cc.Body, false, caseState)
		}

		if !stmtListExitsEarly(info, cc.Body) && caseClauseEndsWithFallthrough(cc.Body) {
			prevFallthrough = caseState
			continue
		}
		prevFallthrough = nil
		if !stmtListExitsEarly(info, cc.Body) {
			surviving = append(surviving, caseState)
		}
	}
	return surviving, remaining, hasDefault
}

func (c *postUseCollector) collectSimpleStmt(stmt ast.Stmt, dominates bool, state *postFlowState) bool {
	info := c.ctx.pkg.TypesInfo
	if c.iifeReturnExits != nil && c.iifeHasExplicitRecover && simpleStmtMayPanic(info, stmt) {
		c.recordExplicitRecoverPrePanic(state)
	}
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		for i, rhs := range s.Rhs {
			if c.collectExpr(rhs, true, dominates, state, false) {
				return true
			}
			if len(s.Lhs) == len(s.Rhs) && isEscapingAssignLHS(s.Lhs[i]) {
				c.applyStorageEscapeInvalidation(rhs, state)
			}
		}

		isDirect := (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs)
		isCommaOkMap := (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == 2 && len(s.Rhs) == 1 && isMapLookupExpr(info, s.Rhs[0])
		var derivedAliases []trackedAlias
		var rhsClosures [][]*ast.FuncLit
		var rhsAddrs [][]pathID
		var rhsFlowNonNil []bool
		var rhsIndepNonNil []bool
		var rhsKnownNil []bool
		var rhsContainers []containerElemsInfo
		var rhsSliceBases [][]pathID
		var commaOkFlowNonNil bool
		var commaOkIndepNonNil bool
		var commaOkDerived []trackedAlias
		var preBoolLinks map[*types.Var]*boolGuardLink
		var preIndepKnown func(guardPath) bool
		var preKnownNil func(guardPath) bool
		preEq := state.eqAliases.clone()
		preSliceBases := maps.Clone(state.sliceBases)
		var eqBindings []directCopyEqBinding
		if isDirect {
			derivedAliases = c.deriveTrackedAliases(s.Lhs, s.Rhs, state)
			rhsClosures, rhsAddrs = c.snapshotPostAssignClosuresAndAddrs(s.Rhs, state)
			rhsFlowNonNil = make([]bool, len(s.Rhs))
			rhsIndepNonNil = make([]bool, len(s.Rhs))
			rhsKnownNil = make([]bool, len(s.Rhs))
			rhsContainers = make([]containerElemsInfo, len(s.Rhs))
			rhsSliceBases = make([][]pathID, len(s.Rhs))
			containerEnv := postContainerElemsEnv(info, c.ctx.paths, preEq, state.indepNonNil, state.allElemsNonNil, state.knownSliceLen, state.constInitElems, state.knownNilPaths, c.ctx.pkgNonNilVars)
			for i, rhs := range s.Rhs {
				rhsFlowNonNil[i] = c.isExprFlowNonNil(rhs, state.nonNilPaths, preEq, state.allElemsNonNil, state.constInitElems, state.knownNilPaths)
				rhsIndepNonNil[i] = c.isExprFlowNonNil(rhs, state.indepNonNil, preEq, state.allElemsNonNil, state.constInitElems, state.knownNilPaths)
				rhsKnownNil[i] = c.isExprFlowKnownNil(rhs, state.knownNilPaths)
				rhsContainers[i] = evalContainerElemsExpr(containerEnv, rhs, info.TypeOf(s.Lhs[i]))
				rhsSliceBases[i] = evalSliceBasesForRHS(info, c.ctx.paths, preEq, preSliceBases, rhs)
			}
			preBoolLinks = maps.Clone(state.boolNilLinks)
			preIndepKnown = knownNonNilFromMap(c.ctx.paths, state.indepNonNil, c.ctx.pkgNonNilVars, preEq)
			preKnownNil = knownNilFromMap(c.ctx.paths, state.knownNilPaths, preEq)
			eqBindings = collectDirectCopyEqBindings(
				info, c.curScope, c.ctx.paths, preEq, preSliceBases, s.Lhs, s.Rhs,
				func(id pathID) []pathID { return eqPartitionSorted(preEq, id) },
				nil,
			)
		} else if isCommaOkMap {
			if vPath, elemPath, ok := resolveCommaOkMapEqBinding(info, c.curScope, c.ctx.paths, preEq, s.Lhs, s.Rhs[0]); ok {
				elemID := c.ctx.paths.intern(elemPath)
				commaOkFlowNonNil = state.nonNilPaths[elemID]
				commaOkIndepNonNil = state.indepNonNil[elemID]
				if idx := state.findAlias(elemPath); idx >= 0 && !state.aliases[idx].stopped && state.findAlias(vPath) < 0 {
					prefs := vPath.strictPointerPrefixes()
					prefSafe := make([]bool, len(prefs))
					for k := range prefs {
						prefSafe[k] = true
					}
					commaOkDerived = append(commaOkDerived, trackedAlias{
						path:        vPath,
						prefixes:    prefs,
						prefixSafe:  prefSafe,
						invalidated: state.aliases[idx].invalidated,
					})
				}
			}
		}

		for i, lhs := range s.Lhs {
			if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
				if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
					mapPrefixesSafe := c.allStrictPointerPrefixesSafeInPostState(mapPath, state)
					for j := range state.aliases {
						a := &state.aliases[j]
						if !a.path.isMap || !a.path.equal(mapPath) {
							continue
						}
						if a.stopped {
							c.noteStoppedAliasUse(a)
							continue
						}
						c.recordAliasUse(a, mapPath, state, idx.Pos(), idx.Lbrack, true, true, dominates)
					}
					if c.shouldStopCollecting(dominates, state) {
						return true
					}
					if c.collectExpr(idx.X, true, dominates, state, false) {
						return true
					}
					if c.collectExpr(idx.Index, true, dominates, state, false) {
						return true
					}
					if mapPrefixesSafe && !c.ctx.isPosNoLintSuppressed(idx.Pos()) {
						mid := c.ctx.paths.intern(mapPath)
						state.nonNilPaths[mid] = true
						delete(state.knownNilPaths, mid)
						if state.findAlias(mapPath) < 0 {
							state.indepNonNil[mid] = true
						}
					}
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
					}
					c.applyPostAssignLHS(lhs, rhsExpr, rhsNonNil, rhsIndep, rhsNil, rhsContainer, rhsSliceBase, preEq, preSliceBases, state)
					continue
				}
			}
			if c.collectExpr(lhs, true, dominates, state, false) {
				return true
			}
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
			}
			c.applyPostAssignLHS(lhs, rhsExpr, rhsNonNil, rhsIndep, rhsNil, rhsContainer, rhsSliceBase, preEq, preSliceBases, state)
		}

		if isDirect {
			c.applyPostAssignClosuresAndAddrs(s.Lhs, s.Rhs, preEq, rhsClosures, rhsAddrs, state)
			recordBoolNilLinksForDirectAssignWithKnown(info, c.curScope, c.ctx.paths, preEq, s.Lhs, s.Rhs, preBoolLinks, preIndepKnown, preKnownNil, &state.boolNilLinks)
			applyDirectCopyEqBindings(info, c.curScope, c.ctx.paths, preEq, preSliceBases, s.Lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
				linkEqPartitionGroupWithOrigins(&state.eqAliases, group, origins, preEq)
			})
			for _, da := range derivedAliases {
				if state.findAlias(da.path) < 0 {
					state.aliases = append(state.aliases, da)
				}
			}
		} else if len(s.Lhs) >= 2 && len(s.Rhs) == 1 {
			recordMultiReturnErrLinks(info, c.ctx.paths, preEq, s.Lhs, s.Rhs, &state.errLinks)
			if len(s.Lhs) == 2 {
				recordMapCommaOkBoolLink(info, c.curScope, c.ctx.paths, preEq, s.Lhs, s.Rhs, &state.boolNilLinks)
				if vPath, _, ok := resolveCommaOkMapEqBinding(info, c.curScope, c.ctx.paths, preEq, s.Lhs, s.Rhs[0]); ok {
					vid := c.ctx.paths.intern(vPath)
					if commaOkFlowNonNil {
						state.nonNilPaths[vid] = true
						delete(state.knownNilPaths, vid)
					}
					if commaOkIndepNonNil {
						state.indepNonNil[vid] = true
					}
					linkCommaOkMapEqInPartition(info, c.curScope, c.ctx.paths, preEq, s.Lhs, s.Rhs[0], &state.eqAliases)
					for _, da := range commaOkDerived {
						if state.findAlias(da.path) < 0 {
							state.aliases = append(state.aliases, da)
						}
					}
				}
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.IncDecStmt:
		preEq := state.eqAliases.clone()
		if idx, ok := unwrapParens(s.X).(*ast.IndexExpr); ok {
			if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
				mapPrefixesSafe := c.allStrictPointerPrefixesSafeInPostState(mapPath, state)
				for j := range state.aliases {
					a := &state.aliases[j]
					if !a.path.isMap || !a.path.equal(mapPath) {
						continue
					}
					if a.stopped {
						c.noteStoppedAliasUse(a)
						continue
					}
					c.recordAliasUse(a, mapPath, state, idx.Pos(), idx.Lbrack, true, true, dominates)
				}
				if c.shouldStopCollecting(dominates, state) {
					return true
				}
				if c.collectExpr(idx.X, true, dominates, state, false) {
					return true
				}
				if c.collectExpr(idx.Index, true, dominates, state, false) {
					return true
				}
				if mapPrefixesSafe && !c.ctx.isPosNoLintSuppressed(idx.Pos()) {
					mid := c.ctx.paths.intern(mapPath)
					state.nonNilPaths[mid] = true
					delete(state.knownNilPaths, mid)
					if state.findAlias(mapPath) < 0 {
						state.indepNonNil[mid] = true
					}
				}
				c.applyPostAssignLHS(s.X, nil, false, false, false, containerElemsInfo{}, nil, preEq, maps.Clone(state.sliceBases), state)
				return c.shouldStopCollecting(dominates, state)
			}
		}
		if c.collectExpr(s.X, true, dominates, state, false) {
			return true
		}
		c.applyPostAssignLHS(s.X, nil, false, false, false, containerElemsInfo{}, nil, preEq, maps.Clone(state.sliceBases), state)
		return c.shouldStopCollecting(dominates, state)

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
						id := c.ctx.paths.bareVar(v)
						state.knownNilPaths[id] = true
						if mp, isMap := v.Type().Underlying().(*types.Map); isMap && isPtrOrMapType(mp.Elem()) {
							state.allElemsNonNil[id] = true
							state.localFreshContainer[id] = true
							state.knownSliceLen[id] = 0
						}
					} else if v, ok := info.ObjectOf(name).(*types.Var); ok && v.Type() != nil {
						id := c.ctx.paths.bareVar(v)
						switch u := v.Type().Underlying().(type) {
						case *types.Slice:
							if isPtrOrMapType(u.Elem()) {
								state.allElemsNonNil[id] = true
								state.localFreshContainer[id] = true
								state.knownSliceLen[id] = 0
							}
						case *types.Array:
							if u.Len() == 0 && isPtrOrMapType(u.Elem()) {
								state.allElemsNonNil[id] = true
								state.knownSliceLen[id] = 0
							}
						}
					}
				}
				continue
			}
			for _, val := range vs.Values {
				if c.collectExpr(val, true, dominates, state, false) {
					return true
				}
			}
			if len(vs.Names) == len(vs.Values) && len(vs.Values) > 0 {
				preBoolLinks := maps.Clone(state.boolNilLinks)
				preEq := state.eqAliases.clone()
				preSliceBases := maps.Clone(state.sliceBases)
				preIndepKnown := knownNonNilFromMap(c.ctx.paths, state.indepNonNil, c.ctx.pkgNonNilVars, preEq)
				preKnownNil := knownNilFromMap(c.ctx.paths, state.knownNilPaths, preEq)
				lhs := make([]ast.Expr, len(vs.Names))
				rhsNonNil := make([]bool, len(vs.Values))
				rhsIndep := make([]bool, len(vs.Values))
				rhsNil := make([]bool, len(vs.Values))
				rhsContainers := make([]containerElemsInfo, len(vs.Values))
				rhsSliceBases := make([][]pathID, len(vs.Values))
				containerEnv := postContainerElemsEnv(info, c.ctx.paths, preEq, state.indepNonNil, state.allElemsNonNil, state.knownSliceLen, state.constInitElems, state.knownNilPaths, c.ctx.pkgNonNilVars)
				for i, name := range vs.Names {
					lhs[i] = name
					rhsNonNil[i] = c.isExprFlowNonNil(vs.Values[i], state.nonNilPaths, preEq, state.allElemsNonNil, state.constInitElems, state.knownNilPaths)
					rhsIndep[i] = c.isExprFlowNonNil(vs.Values[i], state.indepNonNil, preEq, state.allElemsNonNil, state.constInitElems, state.knownNilPaths)
					rhsNil[i] = c.isExprFlowKnownNil(vs.Values[i], state.knownNilPaths)
					rhsContainers[i] = evalContainerElemsExpr(containerEnv, vs.Values[i], info.TypeOf(name))
					rhsSliceBases[i] = evalSliceBasesForRHS(info, c.ctx.paths, preEq, preSliceBases, vs.Values[i])
				}
				eqBindings := collectDirectCopyEqBindings(
					info, c.curScope, c.ctx.paths, preEq, preSliceBases, lhs, vs.Values,
					func(id pathID) []pathID { return eqPartitionSorted(preEq, id) },
					nil,
				)
				derived := c.deriveTrackedAliases(lhs, vs.Values, state)
				rhsClosures, rhsAddrs := c.snapshotPostAssignClosuresAndAddrs(vs.Values, state)
				c.applyPostAssignClosuresAndAddrs(lhs, vs.Values, preEq, rhsClosures, rhsAddrs, state)
				for i, l := range lhs {
					if gp, st := resolveGuardPath(info, l); st == pathOK {
						id := c.ctx.paths.intern(gp)
						if rhsNonNil[i] {
							state.nonNilPaths[id] = true
						}
						if rhsIndep[i] {
							state.indepNonNil[id] = true
						}
						if rhsNil[i] && !rhsNonNil[i] {
							state.knownNilPaths[id] = true
						}
					}
					if lp, st := decomposePath(info, l); st == pathOK {
						id := c.ctx.paths.intern(lp)
						if sb := removePathID(rhsSliceBases[i], id); len(sb) > 0 {
							if state.sliceBases == nil {
								state.sliceBases = make(map[pathID][]pathID)
							}
							state.sliceBases[id] = sb
						}
						if rhsContainers[i].hasAllElemsNonNil() {
							state.allElemsNonNil[id] = true
						}
						if rhsContainers[i].localFreshContainer && c.isPostUnescapedLocalStorage(lp) {
							state.localFreshContainer[id] = true
						}
						if rhsContainers[i].knownLenPlusOne > 0 {
							state.knownSliceLen[id] = rhsContainers[i].knownLenPlusOne - 1
						}
						if mask := rhsContainers[i].initConstIndices | rhsContainers[i].softInitConstIndices; mask != 0 {
							state.constInitElems[id] = mask
						}
					}
					if lit := extractCompositeLit(info, vs.Values[i]); lit != nil {
						if bp, ok := structAssignTargetPath(info, l); ok {
							markCompositeLitNonNilPaths(info, c.ctx.paths, bp, lit, nil, state.nonNilPaths, nil)
							markCompositeLitNonNilPaths(info, c.ctx.paths, bp, lit, nil, state.indepNonNil, nil)
							markCompositeLitAllElemsNonNil(info, c.ctx.paths, bp, lit, nil, state.indepNonNil, state.allElemsNonNil, state.knownSliceLen, state.constInitElems)
						}
					}
				}
				recordBoolNilLinksForDirectAssignWithKnown(info, c.curScope, c.ctx.paths, preEq, lhs, vs.Values, preBoolLinks, preIndepKnown, preKnownNil, &state.boolNilLinks)
				applyDirectCopyEqBindings(info, c.curScope, c.ctx.paths, preEq, preSliceBases, lhs, eqBindings, func(group []pathID, origins map[pathID]pathID) {
					linkEqPartitionGroupWithOrigins(&state.eqAliases, group, origins, preEq)
				})
				for _, da := range derived {
					if state.findAlias(da.path) < 0 {
						state.aliases = append(state.aliases, da)
					}
				}
			}
		}
		return c.shouldStopCollecting(dominates, state)

	case *ast.BranchStmt:
		lbl := ""
		if s.Label != nil {
			lbl = s.Label.Name
		}
		switch s.Tok {
		case token.BREAK:
			if !c.recordBreakState(s.Label, state) && !c.inClosure && stateCanContinueEnclosing(state) {
				c.escapingBreaks = append(c.escapingBreaks, escapingBranch{
					label:          lbl,
					state:          state.clone(),
					originFrameIdx: c.currentFrameIdx,
				})
			}
			state.markAllStopped()
			return true
		case token.CONTINUE:
			if !c.recordContinueState(s.Label, state) && !c.inClosure && stateCanContinueEnclosing(state) {
				c.escapingContinues = append(c.escapingContinues, escapingBranch{
					label:          lbl,
					state:          state.clone(),
					originFrameIdx: c.currentFrameIdx,
				})
			}
			state.markAllStopped()
			return true
		case token.GOTO:
			c.sawUntrackedControlFlow = true
			state.markAllStopped()
			return true
		}
		return false

	case *ast.ExprStmt:
		if kind, arg := matchTestifyRequireCall(info, s.X); kind == requireTrue || kind == requireFalse {
			if call, ok := unwrapParens(s.X).(*ast.CallExpr); ok {
				if c.collectExpr(call.Fun, true, dominates, state, false) {
					return true
				}
				for _, a := range call.Args {
					if a == arg {
						tState, fState := c.evalPostCond(state, arg, true, dominates, true)
						if kind == requireTrue {
							*state = *tState
						} else {
							*state = *fState
						}
						if c.shouldStopCollecting(dominates, state) {
							return true
						}
						continue
					}
					if c.collectExpr(a, true, dominates, state, false) {
						return true
					}
				}
				return c.shouldStopCollecting(dominates, state)
			}
		}
		if c.collectExpr(s.X, true, dominates, state, false) {
			return true
		}
		if isTerminatingCall(info, s.X) {
			if c.iifeReturnExits != nil && !c.iifeHasExplicitRecover && c.iifeHasRecoverDefer && isRecoverablePanicCall(info, s.X) {
				*c.iifeReturnExits = append(*c.iifeReturnExits, state.clone())
			}
			state.markAllStopped()
			return true
		}
		c.applyTestifyRequirePostCallState(s.X, state)
		return c.shouldStopCollecting(dominates, state)

	case *ast.ReturnStmt:
		for _, r := range s.Results {
			if c.collectExpr(r, true, dominates, state, false) {
				if c.iifeReturnExits != nil {
					*c.iifeReturnExits = append(*c.iifeReturnExits, state.clone())
				}
				return true
			}
			c.applyCallArgInvalidation(r, state)
		}
		if c.iifeReturnExits != nil {
			*c.iifeReturnExits = append(*c.iifeReturnExits, state.clone())
		}
		state.markAllStopped()
		return true

	case *ast.SendStmt:
		if c.collectExpr(s.Chan, true, dominates, state, false) {
			return true
		}
		if c.collectExpr(s.Value, true, dominates, state, false) {
			return true
		}
		c.recordPostSendClosuresAndAddrs(s.Chan, s.Value, state)
		c.applyStorageEscapeInvalidation(s.Value, state)
		c.demotePostStateForNonTargetingOp(state)
		return c.shouldStopCollecting(dominates, state)

	case *ast.DeferStmt:
		stopped := c.collectExpr(s.Call, true, dominates, state, true)
		if c.iifeDeferCalls != nil && s.Call != nil {
			*c.iifeDeferCalls = append(*c.iifeDeferCalls, s.Call)
			if deferCallMayRecover(c.ctx, c.curScope, s.Call) {
				c.iifeHasRecoverDefer = true
			}
			if deferCallVisiblyRecovers(c.ctx, c.curScope, s.Call) {
				c.iifeHasRecoverDefer = true
				c.iifeHasExplicitRecover = true
			}
		}
		return stopped

	case *ast.GoStmt:
		return c.collectExpr(s.Call, true, dominates, state, false)

	default:
		return false
	}
}

func (c *postUseCollector) deriveTrackedAliases(lhs, rhs []ast.Expr, state *postFlowState) []trackedAlias {
	info := c.ctx.pkg.TypesInfo
	var added []trackedAlias
	hasPath := func(p guardPath) bool {
		if state.findAlias(p) >= 0 {
			return true
		}
		for _, a := range added {
			if a.path.equal(p) {
				return true
			}
		}
		return false
	}

	for i, l := range lhs {
		if isBlankIdent(unwrapParens(l)) {
			continue
		}
		r := unwrapTransparentPtrConv(info, rhs[i])
		for _, src := range state.aliases {
			if src.stopped {
				continue
			}
			if exprMatchesPath(info, r, src.path) {
				dst, st := resolveGuardPath(info, l)
				if st == pathOK && !hasPath(dst) {
					prefs := dst.strictPointerPrefixes()
					prefSafe := make([]bool, len(prefs))
					for k := range prefs {
						// Writing to dst.Field already dereferenced any pointer prefix of dst.
						prefSafe[k] = true
					}
					added = append(added, trackedAlias{
						path:        dst,
						prefixes:    prefs,
						prefixSafe:  prefSafe,
						invalidated: src.invalidated,
					})
				}
				continue
			}
			srcBase, hasSrc := copySourceBasePath(info, r)
			if !hasSrc || !src.path.hasStrictPrefix(srcBase) {
				continue
			}
			dstBase, hasDst := structAssignTargetPath(info, l)
			if !hasDst {
				continue
			}
			rebased, ok := dstBase.appendSuffix(src.path, len(srcBase.segs))
			if !ok || !isPtrOrMapType(rebased.typ) || hasPath(rebased) {
				continue
			}
			prefs := rebased.strictPointerPrefixes()
			prefSafe := make([]bool, len(prefs))
			for k, pref := range prefs {
				switch {
				case len(pref.segs) < len(dstBase.segs):
					prefSafe[k] = true
				case len(pref.segs) == len(dstBase.segs):
					if guaranteedNonNilOrigin(info, r) != "" {
						prefSafe[k] = true
					} else if isPointerType(srcBase.typ) {
						prefSafe[k] = c.isPrefixSafeOnAlias(src, srcBase)
					}
				default:
					srcSegLen := len(srcBase.segs) + (len(pref.segs) - len(dstBase.segs))
					prefSafe[k] = c.isPrefixSafeAtSegLen(src, srcSegLen)
				}
			}
			added = append(added, trackedAlias{
				path:        rebased,
				prefixes:    prefs,
				prefixSafe:  prefSafe,
				invalidated: src.invalidated,
			})
		}
	}
	return added
}

func (c *postUseCollector) isPrefixSafeOnAlias(src trackedAlias, pref guardPath) bool {
	for i, p := range src.prefixes {
		if p.equal(pref) {
			return src.prefixSafe[i]
		}
	}
	return isPathGuaranteedSafe(c.ctx, pref, c.initFacts)
}

func (c *postUseCollector) isPrefixSafeAtSegLen(src trackedAlias, segLen int) bool {
	for i, p := range src.prefixes {
		if len(p.segs) == segLen {
			return src.prefixSafe[i]
		}
	}
	return false
}

func collectMapClosuresAndAddrsUnderPrefix(
	paths *pathTable,
	eq eqPartition,
	base guardPath,
	closures map[pathID][]*ast.FuncLit,
	addrs map[pathID][]pathID,
) ([]*ast.FuncLit, []pathID) {
	if base.root == nil {
		return nil, nil
	}
	prefixes := []guardPath{base}
	if !eq.isEmpty() {
		for _, mid := range expandEqPathsWithPrefixes(paths, eq, paths.intern(base)) {
			if mp := paths.get(mid); mp.root != nil && !containsGuardPath(prefixes, mp) {
				prefixes = append(prefixes, mp)
			}
		}
	}
	var outClosures []*ast.FuncLit
	var outAddrs []pathID
	matchesAny := func(gp guardPath) bool {
		for _, pref := range prefixes {
			if gp.hasPrefix(pref) {
				return true
			}
		}
		return false
	}
	for id, lits := range closures {
		if len(lits) > 0 && matchesAny(paths.get(id)) {
			outClosures = unionFuncLits(outClosures, lits)
		}
	}
	for id, tgts := range addrs {
		if len(tgts) > 0 && matchesAny(paths.get(id)) {
			outAddrs = unionPathIDs(outAddrs, tgts)
		}
	}
	slices.SortFunc(outClosures, func(a, b *ast.FuncLit) int {
		return cmp.Compare(a.Pos(), b.Pos())
	})
	slices.Sort(outAddrs)
	return outClosures, outAddrs
}

func extractMapExprClosuresAndAddrs(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	expr ast.Expr,
	closures map[pathID][]*ast.FuncLit,
	addrs map[pathID][]pathID,
) ([]*ast.FuncLit, []pathID) {
	if expr == nil {
		return nil, nil
	}
	ur := unwrapTransparentPtrConv(info, expr)
	switch e := ur.(type) {
	case *ast.FuncLit:
		return []*ast.FuncLit{e}, nil
	case *ast.CallExpr:
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			return extractMapExprClosuresAndAddrs(info, paths, eq, e.Args[0], closures, addrs)
		}
		if id, isID := unwrapParens(e.Fun).(*ast.Ident); isID {
			if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin && b.Name() == "append" {
				var outCls []*ast.FuncLit
				var outAddrs []pathID
				for _, arg := range e.Args {
					cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, arg, closures, addrs)
					outCls = unionFuncLits(outCls, cls)
					outAddrs = unionPathIDs(outAddrs, ad)
				}
				return outCls, outAddrs
			}
		}
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if gp, st := decomposePath(info, e.X); st == pathOK {
				cls, held := collectMapClosuresAndAddrsUnderPrefix(paths, eq, gp, closures, addrs)
				return cls, unionPathIDs(held, []pathID{paths.intern(gp)})
			}
			return extractMapExprClosuresAndAddrs(info, paths, eq, e.X, closures, addrs)
		}
	case *ast.CompositeLit:
		var outCls []*ast.FuncLit
		var outAddrs []pathID
		for _, elt := range e.Elts {
			val := elt
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				val = kv.Value
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, val, closures, addrs)
			outCls = unionFuncLits(outCls, cls)
			outAddrs = unionPathIDs(outAddrs, ad)
		}
		return outCls, outAddrs
	default:
		if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, ur); ok {
			addrTargets, _ := resolveMethodRecvTargets(paths, recvPath, implicitAddr, func(id pathID) []pathID {
				return addrs[id]
			})
			return nil, internGuardPaths(paths, addrTargets)
		}
		if sp, st := decomposePath(info, ur); st == pathOK {
			return collectMapClosuresAndAddrsUnderPrefix(paths, eq, sp, closures, addrs)
		}
	}
	return nil, nil
}

func recordCompositeLitFieldAddrsInMap(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	basePath guardPath,
	lit *ast.CompositeLit,
	expectedElemType types.Type,
	closures map[pathID][]*ast.FuncLit,
	addrs map[pathID][]pathID,
	setTarget func(pathID, []*ast.FuncLit, []pathID),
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
		for i, elt := range lit.Elts {
			var fld *types.Var
			var valExpr ast.Expr
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
					fld, _ = info.ObjectOf(keyID).(*types.Var)
				}
				valExpr = kv.Value
			} else if i < u.NumFields() {
				fld = u.Field(i)
				valExpr = elt
			}
			if fld == nil || valExpr == nil {
				continue
			}
			fieldPath := basePath.appendField(fld)
			if fieldPath.depth > maxTrackedPathDepth {
				continue
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, valExpr, closures, addrs)
			if len(cls) > 0 || len(ad) > 0 {
				setTarget(paths.intern(fieldPath), cls, ad)
			}
			if innerLit := extractCompositeLitForElem(info, fld.Type(), valExpr); innerLit != nil {
				recordCompositeLitFieldAddrsInMap(info, paths, eq, fieldPath, innerLit, fld.Type(), closures, addrs, setTarget)
			}
		}
	case *types.Map:
		elemType := u.Elem()
		for _, elt := range lit.Elts {
			kv, isKV := elt.(*ast.KeyValueExpr)
			if !isKV {
				continue
			}
			constKey, hasKey := constantIndexKey(info, kv.Key)
			if !hasKey {
				continue
			}
			elemPath := basePath.appendConstIndex(constKey, elemType, true)
			if elemPath.depth > maxTrackedPathDepth {
				continue
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, kv.Value, closures, addrs)
			if len(cls) > 0 || len(ad) > 0 {
				setTarget(paths.intern(elemPath), cls, ad)
			}
			if innerLit := extractCompositeLitForElem(info, elemType, kv.Value); innerLit != nil {
				recordCompositeLitFieldAddrsInMap(info, paths, eq, elemPath, innerLit, elemType, closures, addrs, setTarget)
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
		provided, keys, _, _, _ := parseSeqCompositeLitElts(info, lit, fixedLen)
		for _, idx := range keys {
			valExpr := provided[idx]
			elemPath := basePath.appendConstIndex(formatConstantKey(constant.MakeInt64(idx)), elemType, false)
			if elemPath.depth > maxTrackedPathDepth {
				continue
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, paths, eq, valExpr, closures, addrs)
			if len(cls) > 0 || len(ad) > 0 {
				setTarget(paths.intern(elemPath), cls, ad)
			}
			if innerLit := extractCompositeLitForElem(info, elemType, valExpr); innerLit != nil {
				recordCompositeLitFieldAddrsInMap(info, paths, eq, elemPath, innerLit, elemType, closures, addrs, setTarget)
			}
		}
	}
}

func fallbackAddrHolderPath(info *types.Info, lhs ast.Expr) (guardPath, bool) {
	cur := unwrapParens(lhs)
	for {
		switch e := cur.(type) {
		case *ast.IndexExpr:
			cur = unwrapParens(e.X)
		case *ast.SelectorExpr:
			cur = unwrapParens(e.X)
		case *ast.StarExpr:
			cur = unwrapParens(e.X)
		default:
			return guardPath{}, false
		}
		if gp, st := decomposePath(info, cur); st == pathOK {
			return gp, true
		}
	}
}

func (c *postUseCollector) snapshotPostAssignClosuresAndAddrs(
	rhs []ast.Expr,
	state *postFlowState,
) ([][]*ast.FuncLit, [][]pathID) {
	info := c.ctx.pkg.TypesInfo
	closures := make([][]*ast.FuncLit, len(rhs))
	addrs := make([][]pathID, len(rhs))
	for i, r := range rhs {
		closures[i], addrs[i] = extractMapExprClosuresAndAddrs(
			info, c.ctx.paths, state.eqAliases, r, state.closures, state.addrAliases,
		)
	}
	return closures, addrs
}

func (c *postUseCollector) applyPostAssignClosuresAndAddrs(
	lhs, rhs []ast.Expr,
	preEq eqPartition,
	rhsClosures [][]*ast.FuncLit,
	rhsAddrs [][]pathID,
	state *postFlowState,
) {
	info := c.ctx.pkg.TypesInfo
	preClosures := maps.Clone(state.closures)
	preAddrs := maps.Clone(state.addrAliases)
	for i, l := range lhs {
		if isBlankIdent(unwrapParens(l)) {
			continue
		}
		if lp, st := decomposePath(info, l); st == pathOK {
			targets := expandStorageWriteTargets(c.ctx.paths, preEq, lp)
			for _, wt := range targets {
				id := c.ctx.paths.intern(wt)
				if len(rhsClosures[i]) > 0 {
					state.closures[id] = rhsClosures[i]
				} else {
					delete(state.closures, id)
				}
				if len(rhsAddrs[i]) > 0 {
					state.addrAliases[id] = rhsAddrs[i]
				} else {
					delete(state.addrAliases, id)
				}
				if i < len(rhs) {
					if lit := extractCompositeLit(info, rhs[i]); lit != nil {
						recordCompositeLitFieldAddrsInMap(info, c.ctx.paths, preEq, wt, lit, nil, preClosures, preAddrs, func(fid pathID, cls []*ast.FuncLit, ad []pathID) {
							if len(cls) > 0 {
								state.closures[fid] = cls
							}
							if len(ad) > 0 {
								state.addrAliases[fid] = ad
							}
						})
					}
				}
			}
			continue
		}
		if len(rhsClosures[i]) > 0 || len(rhsAddrs[i]) > 0 {
			if base, ok := fallbackAddrHolderPath(info, l); ok {
				id := c.ctx.paths.intern(base)
				if len(rhsClosures[i]) > 0 {
					state.closures[id] = unionFuncLits(state.closures[id], rhsClosures[i])
				}
				if len(rhsAddrs[i]) > 0 {
					state.addrAliases[id] = unionPathIDs(state.addrAliases[id], rhsAddrs[i])
				}
			}
		}
	}
}

func (c *postUseCollector) recordPostSendClosuresAndAddrs(chExpr, valExpr ast.Expr, state *postFlowState) {
	info := c.ctx.pkg.TypesInfo
	chPath, st := decomposePath(info, chExpr)
	if st != pathOK {
		return
	}
	cls, ad := extractMapExprClosuresAndAddrs(info, c.ctx.paths, state.eqAliases, valExpr, state.closures, state.addrAliases)
	if len(cls) == 0 && len(ad) == 0 {
		return
	}
	for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, c.ctx.paths.intern(chPath)) {
		if len(cls) > 0 {
			state.closures[mid] = unionFuncLits(state.closures[mid], cls)
		}
		if len(ad) > 0 {
			state.addrAliases[mid] = unionPathIDs(state.addrAliases[mid], ad)
		}
	}
}

func (c *postUseCollector) applyPostAssignLHS(
	lhs, rhsExpr ast.Expr,
	rhsFlowNonNil, rhsIndepNonNil, rhsKnownNil bool,
	rhsContainer containerElemsInfo,
	rhsSliceBase []pathID,
	preEq eqPartition,
	preSliceBases map[pathID][]pathID,
	state *postFlowState,
) {
	info := c.ctx.pkg.TypesInfo
	scope := c.curScope
	_, isSelfAppend := isDirectSelfAppend(info, lhs, rhsExpr)
	if !isSelfAppend {
		if id, ok := unwrapParens(lhs).(*ast.Ident); ok && id.Name != "_" {
			if v, isVar := info.ObjectOf(id).(*types.Var); isVar {
				if isTrackedContainerBaseType(v.Type()) {
					removeSliceBaseInMap(state.sliceBases, c.ctx.paths.bareVar(v))
				}
				for cid := range state.closures {
					if c.ctx.paths.get(cid).root == v {
						delete(state.closures, cid)
					}
				}
				for aid := range state.addrAliases {
					if c.ctx.paths.get(aid).root == v {
						delete(state.addrAliases, aid)
					}
				}
				for sid := range state.sliceBases {
					if c.ctx.paths.get(sid).root == v {
						delete(state.sliceBases, sid)
					}
				}
			}
		}
	}
	var writeTargets []guardPath
	var starBases []guardPath
	if star, isStar := unwrapParens(lhs).(*ast.StarExpr); isStar {
		if bp, st := resolveGuardPath(info, star.X); st == pathOK && !bp.isMap {
			for _, id := range expandEqPathsWithPrefixes(c.ctx.paths, preEq, c.ctx.paths.intern(bp)) {
				if gp := c.ctx.paths.get(id); gp.root != nil && !containsGuardPath(starBases, gp) {
					starBases = append(starBases, gp)
				}
			}
		}
	} else if lp, st := decomposePath(info, lhs); st == pathOK {
		if !isSelfAppend && isTrackedContainerBaseType(lp.typ) {
			removeSliceBaseInMap(state.sliceBases, c.ctx.paths.intern(lp))
		}
		writeTargets = expandStorageWriteTargets(c.ctx.paths, preEq, lp)
	}
	for _, wt := range writeTargets {
		wtID := c.ctx.paths.intern(wt)
		if sb := removePathID(rhsSliceBase, wtID); len(sb) > 0 {
			if state.sliceBases == nil {
				state.sliceBases = make(map[pathID][]pathID)
			}
			state.sliceBases[wtID] = sb
		} else {
			delete(state.sliceBases, wtID)
		}
	}
	rhsGuaranteedNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
	rhsProvenNonNil := rhsFlowNonNil || rhsGuaranteedNonNil
	rhsIndepProvenNonNil := rhsIndepNonNil || rhsGuaranteedNonNil
	preIndepForLit := maps.Clone(state.indepNonNil)
	updateNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsProvenNonNil, writeTargets, starBases, state.nonNilPaths)
	updateNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsIndepProvenNonNil, writeTargets, starBases, state.indepNonNil)
	updateAllElemsNonNilForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsIndepProvenNonNil, writeTargets, starBases, preIndepForLit, rhsContainer, state.allElemsNonNil, state.knownSliceLen, state.constInitElems)
	for _, wt := range writeTargets {
		wtID := c.ctx.paths.intern(wt)
		if rhsContainer.localFreshContainer && c.isPostUnescapedLocalStorage(wt) {
			state.localFreshContainer[wtID] = true
		} else {
			delete(state.localFreshContainer, wtID)
		}
	}
	updateKnownNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsKnownNil && !rhsProvenNonNil, writeTargets, starBases, state.knownNilPaths)
	killBoolNilLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, state.boolNilLinks)
	killErrLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, state.errLinks)
	killEqPartitionForAssignLHS(info, scope, c.ctx.paths, lhs, rhsExpr, &state.eqAliases, preSliceBases)
	if isSelfAppend {
		return
	}
	rhsLit := extractCompositeLit(info, rhsExpr)
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped && !a.isLiveStoppedForJoin() {
			continue
		}
		directWrite := lhsInvalidatesPath(info, lhs, a.path) || pathInvalidatedByWriteTargets(a.path, writeTargets)
		starDirect := false
		var matchedStarBase guardPath
		if !directWrite {
			for _, sb := range starBases {
				if a.path.hasStrictPrefix(sb) {
					starDirect = true
					matchedStarBase = sb
					break
				}
			}
		}
		if directWrite || starDirect {
			rawWrite := false
			switch {
			case directWrite:
				litCoversAlias := false
				if rhsLit != nil {
					for _, wt := range writeTargets {
						if a.path.hasStrictPrefix(wt) && compositeLitPathGuaranteedNonNil(info, wt, rhsLit, nil, a.path) {
							litCoversAlias = true
							break
						}
					}
				}
				if !litCoversAlias && ((!containsGuardPath(writeTargets, a.path) && !exprMatchesPath(info, lhs, a.path)) || !rhsProvenNonNil) {
					rawWrite = true
				}
			case starDirect:
				if rhsLit == nil || !compositeLitPathGuaranteedNonNil(info, matchedStarBase, rhsLit, nil, a.path) {
					rawWrite = true
				}
			}
			if !a.stopped {
				a.stopped = true
				a.stopReason = aliasStoppedByReassign
			}
			a.reassignedRaw = rawWrite
			continue
		}
		if a.stopped {
			if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsProvenNonNil, a.path) {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsProvenNonNil, a.path) {
			a.invalidated = true
		}
		for j, pref := range a.prefixes {
			if !a.prefixSafe[j] {
				continue
			}
			if (containsGuardPath(writeTargets, pref) || exprMatchesPath(info, lhs, pref)) && rhsProvenNonNil {
				continue
			}
			if pathInvalidatedByWriteTargets(pref, writeTargets) ||
				assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, lhs, rhsExpr, rhsProvenNonNil, pref) {
				a.prefixSafe[j] = false
			}
		}
	}
}

func (c *postUseCollector) collectExpr(
	expr ast.Expr,
	localUncond, dominates bool,
	state *postFlowState,
	deferTopCall bool,
) bool {
	return c.collectExprWithSkip(expr, localUncond, dominates, state, deferTopCall, nil)
}

func (c *postUseCollector) collectExprWithSkip(
	expr ast.Expr,
	localUncond, dominates bool,
	state *postFlowState,
	deferTopCall bool,
	skipErrorsAs map[*ast.CallExpr]bool,
) bool {
	if expr == nil {
		return c.shouldStopCollecting(dominates, state)
	}
	if c.shouldStopCollecting(dominates, state) {
		c.recordSkippedExprUseReason(expr, state)
		return true
	}
	calledSels := make(map[*ast.SelectorExpr]bool)
	return c.collectExprWithCalled(expr, localUncond, dominates, state, calledSels, deferTopCall, skipErrorsAs)
}

func (c *postUseCollector) collectExprWithCalled(
	expr ast.Expr,
	localUncond, dominates bool,
	state *postFlowState,
	calledSels map[*ast.SelectorExpr]bool,
	deferTopCall bool,
	skipErrorsAs map[*ast.CallExpr]bool,
) bool {
	if expr == nil || c.shouldStopCollecting(dominates, state) {
		return c.shouldStopCollecting(dominates, state)
	}
	info := c.ctx.pkg.TypesInfo
	var topCall *ast.CallExpr
	if deferTopCall {
		topCall, _ = unwrapParens(expr).(*ast.CallExpr)
	}
	stopped := false

	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || stopped || c.shouldStopCollecting(dominates, state) {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			c.collectInheritableClosureWithArgs(x, nil, state)
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
			if lit, isLit := unwrapParens(x.Fun).(*ast.FuncLit); isLit {
				for _, arg := range x.Args {
					if c.collectExprWithCalled(arg, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
						return false
					}
				}
				adopted := c.collectInheritableClosureWithArgs(lit, x.Args, state)
				if !deferTopCall || x != topCall {
					if adopted {
						for _, arg := range x.Args {
							c.applyCallArgInvalidation(arg, state)
						}
					} else {
						c.applyCallInvalidation(x, state, nil, skipErrorsAs)
					}
				}
				if c.shouldStopCollecting(dominates, state) {
					stopped = true
				}
				return false
			}
			if c.collectExprWithCalled(x.Fun, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
				stopped = true
				return false
			}
			for _, arg := range x.Args {
				if c.collectExprWithCalled(arg, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
					stopped = true
					return false
				}
			}
			if !deferTopCall || x != topCall {
				c.applyCallInvalidation(x, state, nil, skipErrorsAs)
			}
			return false
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					if c.collectExprWithCalled(kv.Key, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
						return false
					}
					if c.collectExprWithCalled(kv.Value, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
						return false
					}
					c.applyStorageEscapeInvalidation(kv.Value, state)
				} else {
					if c.collectExprWithCalled(elt, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
						return false
					}
					c.applyStorageEscapeInvalidation(elt, state)
				}
			}
			return false
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				tState, fState := c.evalPostCond(state, x, localUncond, dominates, true)
				if val, isConst := boolConstValue(info, x); isConst {
					if val {
						*state = *tState
					} else {
						*state = *fState
					}
				} else {
					*state = *joinPostFlowState(c.ctx.paths, tState, fState)
				}
				if c.shouldStopCollecting(dominates, state) {
					stopped = true
				}
				return false
			}
		case *ast.SelectorExpr:
			events := selectorDerefsWithNilSafe(info, x, calledSels[x], c.ctx.pkgNilSafeMethods)
			matchedAny := false
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.stopped {
					if !a.path.isMap {
						for _, ev := range events {
							if ev.path.equal(a.path) {
								c.noteStoppedAliasUse(a)
								break
							}
						}
					}
					continue
				}
				matched := false
				if !a.path.isMap {
					for _, ev := range events {
						if ev.path.equal(a.path) {
							c.recordAliasUse(a, ev.path, state, x.Pos(), x.Sel.Pos(), ev.panicking, localUncond, dominates)
							matched = true
							matchedAny = true
							break
						}
					}
				}
				if !matched && localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					for _, ev := range events {
						if ev.panicking && c.tryAdvanceAliasPrefix(a, ev.path) {
							break
						}
					}
				}
			}
			if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
				for _, ev := range events {
					if ev.path.root == nil {
						continue
					}
					if c.isPathSafeInPostState(ev.path, state) {
						continue
					}
					if c.allStrictPointerPrefixesSafeInPostState(ev.path, state) && ev.panicking {
						evID := c.ctx.paths.intern(ev.path)
						state.nonNilPaths[evID] = true
						delete(state.knownNilPaths, evID)
						if state.findAlias(ev.path) < 0 {
							state.indepNonNil[evID] = true
						}
					}
					break
				}
			}
			if c.shouldStopCollecting(dominates, state) {
				stopped = true
				return false
			}
			if matchedAny && !exprHasCallOrReceive(x.X) {
				return false
			}
		case *ast.StarExpr:
			matchedAny := false
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.path.isMap {
					continue
				}
				if a.stopped {
					if exprMatchesPath(info, x.X, a.path) {
						c.noteStoppedAliasUse(a)
					}
					continue
				}
				if exprMatchesPath(info, x.X, a.path) {
					usedPath := a.path
					if gp, st := resolveGuardPath(info, x.X); st == pathOK && gp.equal(a.path) {
						usedPath = gp
					}
					c.recordAliasUse(a, usedPath, state, x.Pos(), unwrapParens(x.X).Pos(), true, localUncond, dominates)
					matchedAny = true
				}
			}
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && !gp.isMap {
				if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					c.tryAdvanceAllPrefixes(state, gp)
					if c.allStrictPointerPrefixesSafeInPostState(gp, state) {
						gpID := c.ctx.paths.intern(gp)
						state.nonNilPaths[gpID] = true
						delete(state.knownNilPaths, gpID)
						if state.findAlias(gp) < 0 {
							state.indepNonNil[gpID] = true
						}
					}
				}
			}
			if c.shouldStopCollecting(dominates, state) {
				stopped = true
				return false
			}
			if matchedAny && !exprHasCallOrReceive(x.X) {
				return false
			}
		case *ast.IndexExpr:
			matchedAny := false
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.path.isMap || !isArrayPointer(a.path.typ) {
					continue
				}
				if a.stopped {
					if exprMatchesPath(info, x.X, a.path) {
						c.noteStoppedAliasUse(a)
					}
					continue
				}
				if exprMatchesPath(info, x.X, a.path) {
					usedPath := a.path
					if gp, st := resolveGuardPath(info, x.X); st == pathOK && gp.equal(a.path) {
						usedPath = gp
					}
					c.recordAliasUse(a, usedPath, state, x.Pos(), x.Lbrack, true, localUncond, dominates)
					matchedAny = true
				}
			}
			if matchedAny {
				if c.shouldStopCollecting(dominates, state) {
					stopped = true
					return false
				}
				if c.collectExprWithCalled(x.Index, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
					stopped = true
				}
				return false
			}
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && isArrayPointer(gp.typ) {
				if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					c.tryAdvanceAllPrefixes(state, gp)
				}
			}
		case *ast.SliceExpr:
			matchedAny := false
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.path.isMap || !isArrayPointer(a.path.typ) {
					continue
				}
				if a.stopped {
					if exprMatchesPath(info, x.X, a.path) {
						c.noteStoppedAliasUse(a)
					}
					continue
				}
				if exprMatchesPath(info, x.X, a.path) {
					usedPath := a.path
					if gp, st := resolveGuardPath(info, x.X); st == pathOK && gp.equal(a.path) {
						usedPath = gp
					}
					c.recordAliasUse(a, usedPath, state, x.Pos(), x.Lbrack, true, localUncond, dominates)
					matchedAny = true
				}
			}
			if matchedAny {
				if c.shouldStopCollecting(dominates, state) {
					stopped = true
					return false
				}
				for _, bound := range []ast.Expr{x.Low, x.High, x.Max} {
					if !stopped && c.collectExprWithCalled(bound, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
						stopped = true
					}
				}
				return false
			}
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && isArrayPointer(gp.typ) {
				if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					c.tryAdvanceAllPrefixes(state, gp)
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				if c.collectExprWithCalled(x.X, localUncond, dominates, state, calledSels, false, skipErrorsAs) {
					stopped = true
					return false
				}
				c.demotePostStateForNonTargetingOp(state)
				return false
			}
		}
		return true
	})

	return stopped || c.shouldStopCollecting(dominates, state)
}

func (c *postUseCollector) collectInheritableClosureWithArgs(lit *ast.FuncLit, callArgs []ast.Expr, state *postFlowState) bool {
	if lit == nil || lit.Body == nil {
		return false
	}
	info := c.ctx.pkg.TypesInfo
	isSyncIIFE := hasSyncIIFE(c.curScope, lit)
	if isSyncIIFE && c.activeSyncIIFEs[lit] {
		return false
	}
	paramBindings := matchDirectFuncLitParamArgs(info, lit.Type, callArgs)

	canInheritVar := func(v *types.Var) bool {
		return v != nil && !isPackageScopeVar(v) && canInheritVarInClosure(v, lit, c.activeLoops, c.curScope)
	}
	canInheritBarePath := func(id pathID) bool {
		gp := c.ctx.paths.get(id)
		return len(gp.segs) == 0 && canInheritVar(gp.root)
	}

	var inheritable []trackedAlias
	var inheritablePaths []guardPath
	var childAliasPaths []guardPath
	addChildAlias := func(a trackedAlias, recordInheritable bool) {
		if !containsGuardPath(childAliasPaths, a.path) {
			inheritable = append(inheritable, a)
			childAliasPaths = append(childAliasPaths, a.path)
		}
		if recordInheritable && !containsGuardPath(inheritablePaths, a.path) {
			inheritablePaths = append(inheritablePaths, a.path)
		}
	}

	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.stopReason == aliasStoppedByGuard || a.stopReason == aliasStoppedByReassign || a.stopReason == aliasStoppedByUnguardedSibling {
				var checkPaths []guardPath
				checkPaths = append(checkPaths, a.path)
				for _, pb := range paramBindings {
					arg := unwrapTransparentPtrConv(info, pb.arg)
					if exprMatchesPath(info, arg, a.path) {
						checkPaths = append(checkPaths, bareVarPath(pb.param))
					} else if isSyncIIFE {
						if srcBase, hasSrc := copySourceBasePath(info, arg); hasSrc && a.path.hasStrictPrefix(srcBase) {
							if rebased, ok := bareVarPath(pb.param).appendSuffix(a.path, len(srcBase.segs)); ok && isPtrOrMapType(rebased.typ) {
								checkPaths = append(checkPaths, rebased)
							}
						}
					}
				}
				if stmtListHasUseAliases(info, lit.Body.List, checkPaths, nil) ||
					stmtListHasClosureOnlyUseAliases(info, lit.Body.List, checkPaths) {
					c.noteStoppedAliasUse(a)
				}
			}
			if isSyncIIFE {
				addChildAlias(a.clone(), false)
			}
			continue
		}
		if isSyncIIFE {
			addChildAlias(a.clone(), true)
		} else if len(a.path.segs) == 0 && a.path.root != nil && !isPackageScopeVar(a.path.root) &&
			canInheritVarInClosure(a.path.root, lit, c.activeLoops, c.curScope) {
			addChildAlias(a.clone(), true)
		}
		// Direct FuncLit invocation arguments are evaluated synchronously at the
		// call/go/defer site under [R-COPY] regardless of later writes to the arg var.
		for _, pb := range paramBindings {
			arg := unwrapTransparentPtrConv(info, pb.arg)
			if exprMatchesPath(info, arg, a.path) {
				paramPath := bareVarPath(pb.param)
				if isPtrOrMapType(paramPath.typ) {
					addChildAlias(trackedAlias{
						path:        paramPath,
						invalidated: a.invalidated,
					}, true)
				}
				continue
			}
			if !isSyncIIFE {
				continue
			}
			srcBase, hasSrc := copySourceBasePath(info, arg)
			if !hasSrc || !a.path.hasStrictPrefix(srcBase) {
				continue
			}
			dstBase := bareVarPath(pb.param)
			rebased, ok := dstBase.appendSuffix(a.path, len(srcBase.segs))
			if !ok || !isPtrOrMapType(rebased.typ) {
				continue
			}
			prefs := rebased.strictPointerPrefixes()
			prefSafe := make([]bool, len(prefs))
			for k, pref := range prefs {
				switch {
				case len(pref.segs) == 0:
					if guaranteedNonNilOrigin(info, pb.arg) != "" {
						prefSafe[k] = true
					} else if isPointerType(srcBase.typ) {
						prefSafe[k] = c.isPrefixSafeOnAlias(*a, srcBase)
					}
				default:
					srcSegLen := len(srcBase.segs) + len(pref.segs)
					prefSafe[k] = c.isPrefixSafeAtSegLen(*a, srcSegLen)
				}
			}
			addChildAlias(trackedAlias{
				path:        rebased,
				prefixes:    prefs,
				prefixSafe:  prefSafe,
				invalidated: a.invalidated,
			}, true)
		}
	}
	if len(inheritable) == 0 {
		return false
	}
	if len(inheritablePaths) > 0 && (stmtListHasUseAliases(info, lit.Body.List, inheritablePaths, nil) ||
		stmtListHasClosureOnlyUseAliases(info, lit.Body.List, inheritablePaths)) {
		c.sawInheritableClosureUse = true
	}

	var childNonNil map[pathID]bool
	var childIndepNonNil map[pathID]bool
	var childKnownNil map[pathID]bool
	var childAllElemsNonNil map[pathID]bool
	var childLocalFresh map[pathID]bool
	var childKnownSliceLen map[pathID]int
	var childConstInitElems map[pathID]uint64
	var childSliceBases map[pathID][]pathID
	var childBoolLinks map[*types.Var]*boolGuardLink
	var childErrLinks map[pathID]*types.Var
	var childEqAliases eqPartition
	if isSyncIIFE {
		childNonNil = maps.Clone(state.nonNilPaths)
		if childNonNil == nil {
			childNonNil = make(map[pathID]bool)
		}
		childIndepNonNil = maps.Clone(state.indepNonNil)
		if childIndepNonNil == nil {
			childIndepNonNil = make(map[pathID]bool)
		}
		childKnownNil = maps.Clone(state.knownNilPaths)
		if childKnownNil == nil {
			childKnownNil = make(map[pathID]bool)
		}
		childAllElemsNonNil, childLocalFresh, childKnownSliceLen, childConstInitElems = seedPostClosureContainers(c.ctx.paths, lit, c.activeLoops, c.curScope, state, true)
		childSliceBases = maps.Clone(state.sliceBases)
		childBoolLinks = maps.Clone(state.boolNilLinks)
		childErrLinks = maps.Clone(state.errLinks)
		childEqAliases = state.eqAliases.clone()
	} else {
		childAllElemsNonNil, childLocalFresh, childKnownSliceLen, childConstInitElems = seedPostClosureContainers(c.ctx.paths, lit, c.activeLoops, c.curScope, state, false)
		childNonNil = make(map[pathID]bool)
		for id := range state.nonNilPaths {
			if canInheritBarePath(id) {
				childNonNil[id] = true
			}
		}
		childIndepNonNil = make(map[pathID]bool)
		for id := range state.indepNonNil {
			if canInheritBarePath(id) {
				childIndepNonNil[id] = true
			}
		}
		childKnownNil = make(map[pathID]bool)
		for id := range state.knownNilPaths {
			if canInheritBarePath(id) {
				childKnownNil[id] = true
			}
		}
		for v, link := range state.boolNilLinks {
			if !canInheritVar(v) {
				continue
			}
			if filtered := filterBoolGuardLink(c.ctx.paths, link, canInheritBarePath, canInheritVar); filtered != nil {
				if childBoolLinks == nil {
					childBoolLinks = make(map[*types.Var]*boolGuardLink)
				}
				childBoolLinks[v] = filtered
			}
		}
		for id, ev := range state.errLinks {
			if canInheritBarePath(id) && canInheritVar(ev) {
				if childErrLinks == nil {
					childErrLinks = make(map[pathID]*types.Var)
				}
				childErrLinks[id] = ev
			}
		}
		// Policy [R-CLOSURE]: non-IIFE closures keep must-equal pairs (a, b)
		// where BOTH a and b are inheritable captured bare locals.
		childEqAliases = filterEqPartition(state.eqAliases, canInheritBarePath)
	}

	// Seed direct FuncLit call parameters into child flow state.
	for _, pb := range paramBindings {
		paramPath := bareVarPath(pb.param)
		paramID := c.ctx.paths.bareVar(pb.param)
		if isPtrOrMapType(paramPath.typ) {
			if c.isExprFlowNonNil(pb.arg, state.nonNilPaths, state.eqAliases, state.allElemsNonNil, state.constInitElems, state.knownNilPaths) {
				childNonNil[paramID] = true
			}
			if c.isExprFlowNonNil(pb.arg, state.indepNonNil, state.eqAliases, state.allElemsNonNil, state.constInitElems, state.knownNilPaths) {
				childIndepNonNil[paramID] = true
			}
			if c.isExprFlowKnownNil(pb.arg, state.knownNilPaths) && !childNonNil[paramID] {
				childKnownNil[paramID] = true
			}
		}
		if isSyncIIFE {
			if cl := extractCompositeLit(info, pb.arg); cl != nil {
				markCompositeLitNonNilPaths(info, c.ctx.paths, paramPath, cl, nil, childNonNil, nil)
				markCompositeLitNonNilPaths(info, c.ctx.paths, paramPath, cl, nil, childIndepNonNil, nil)
				markCompositeLitAllElemsNonNil(info, c.ctx.paths, paramPath, cl, nil, state.indepNonNil, childAllElemsNonNil, childKnownSliceLen, childConstInitElems)
			} else if srcBase, hasSrc := copySourceBasePath(info, pb.arg); hasSrc {
				for id := range state.nonNilPaths {
					if gp := c.ctx.paths.get(id); gp.hasStrictPrefix(srcBase) {
						if rebased, ok := paramPath.appendSuffix(gp, len(srcBase.segs)); ok {
							childNonNil[c.ctx.paths.intern(rebased)] = true
						}
					}
				}
				for id := range state.indepNonNil {
					if gp := c.ctx.paths.get(id); gp.hasStrictPrefix(srcBase) {
						if rebased, ok := paramPath.appendSuffix(gp, len(srcBase.segs)); ok {
							childIndepNonNil[c.ctx.paths.intern(rebased)] = true
						}
					}
				}
			}
		}
		allowFullContainer, _ := canSeedDirectFuncLitContainerArg(info, c.curScope, pb.param, pb.arg, isSyncIIFE)
		if isSyncIIFE || allowFullContainer {
			if !isSyncIIFE {
				if cl := extractCompositeLit(info, pb.arg); cl != nil {
					markCompositeLitAllElemsNonNil(info, c.ctx.paths, paramPath, cl, nil, state.indepNonNil, childAllElemsNonNil, childKnownSliceLen, childConstInitElems)
				}
			}
			ci := evalContainerElemsExpr(postContainerElemsEnv(info, c.ctx.paths, state.eqAliases, state.indepNonNil, state.allElemsNonNil, state.knownSliceLen, state.constInitElems, state.knownNilPaths, c.ctx.pkgNonNilVars), pb.arg, paramPath.typ)
			if ci.hasAllElemsNonNil() {
				childAllElemsNonNil[paramID] = true
			}
			if ci.knownLenPlusOne > 0 {
				childKnownSliceLen[paramID] = ci.knownLenPlusOne - 1
			}
			if mask := ci.initConstIndices | ci.softInitConstIndices; mask != 0 {
				childConstInitElems[paramID] = mask
			}
			if isSyncIIFE {
				if sb := removePathID(evalSliceBasesForRHS(info, c.ctx.paths, state.eqAliases, state.sliceBases, pb.arg), paramID); len(sb) > 0 {
					if childSliceBases == nil {
						childSliceBases = make(map[pathID][]pathID)
					}
					childSliceBases[paramID] = sb
				}
			}
		}
		if src, srcOK := resolveEqCopyPath(info, pb.arg); srcOK &&
			isPtrOrMapType(paramPath.typ) == isPtrOrMapType(src.typ) &&
			isStructType(paramPath.typ) == isStructType(src.typ) &&
			isSliceType(paramPath.typ) == isSliceType(src.typ) {
			if isSyncIIFE || (len(src.segs) == 0 && canInheritVar(src.root)) {
				srcID := c.ctx.paths.intern(src)
				preEq := childEqAliases.clone()
				linkEqPartitionGroupWithOrigins(&childEqAliases, []pathID{paramID, srcID}, map[pathID]pathID{
					paramID: srcID,
					srcID:   srcID,
				}, preEq)
			}
		}
	}

	closureState := &postFlowState{
		aliases:             inheritable,
		closures:            maps.Clone(state.closures),
		addrAliases:         maps.Clone(state.addrAliases),
		sliceBases:          childSliceBases,
		nonNilPaths:         childNonNil,
		indepNonNil:         childIndepNonNil,
		knownNilPaths:       childKnownNil,
		allElemsNonNil:      childAllElemsNonNil,
		localFreshContainer: childLocalFresh,
		knownSliceLen:       childKnownSliceLen,
		constInitElems:      childConstInitElems,
		boolNilLinks:        childBoolLinks,
		errLinks:            childErrLinks,
		eqAliases:           childEqAliases,
	}

	savedScope := c.curScope
	savedLoops := c.activeLoops
	savedBreakStack := c.breakStack
	savedContinueStack := c.continueStack
	savedFuncSuppressed := c.inFuncSuppressed
	savedInClosure := c.inClosure
	savedDirectUse := c.directUseRecorded
	savedReturnExits := c.iifeReturnExits
	savedDeferCalls := c.iifeDeferCalls
	savedRecoverDefer := c.iifeHasRecoverDefer
	savedExplicitRecover := c.iifeHasExplicitRecover

	var returnExits []*postFlowState
	var deferCalls []*ast.CallExpr
	iifeScope := collectFuncScopeInfo(info, c.ctx.file, lit, lit.Type, lit.Body, savedScope)

	c.curScope = iifeScope
	c.activeLoops = make(map[ast.Node]bool)
	c.breakStack = nil
	c.continueStack = nil
	c.inFuncSuppressed = savedFuncSuppressed || c.ctx.noLint.hasFunc(lit)
	c.inClosure = true
	c.directUseRecorded = false
	if isSyncIIFE {
		if c.activeSyncIIFEs == nil {
			c.activeSyncIIFEs = make(map[*ast.FuncLit]bool)
		}
		c.activeSyncIIFEs[lit] = true
		c.iifeReturnExits = &returnExits
		c.iifeDeferCalls = &deferCalls
		c.iifeHasRecoverDefer = false
		c.iifeHasExplicitRecover = false
	} else {
		c.iifeReturnExits = nil
		c.iifeDeferCalls = nil
		c.iifeHasRecoverDefer = false
		c.iifeHasExplicitRecover = false
	}

	c.collectStmtList(lit.Body.List, false, closureState)

	if c.directUseRecorded {
		span := nodePosSpan(c.ctx.tf, lit)
		if !slices.Contains(c.allowedLitSpans, span) {
			c.allowedLitSpans = append(c.allowedLitSpans, span)
		}
	}

	if isSyncIIFE {
		delete(c.activeSyncIIFEs, lit)
	}
	c.curScope = savedScope
	c.activeLoops = savedLoops
	c.breakStack = savedBreakStack
	c.continueStack = savedContinueStack
	c.inFuncSuppressed = savedFuncSuppressed
	c.inClosure = savedInClosure
	c.directUseRecorded = savedDirectUse
	c.iifeReturnExits = savedReturnExits
	c.iifeDeferCalls = savedDeferCalls
	c.iifeHasRecoverDefer = savedRecoverDefer
	c.iifeHasExplicitRecover = savedExplicitRecover

	if !isSyncIIFE || iifeScope.hasGoto {
		return false
	}
	exits := returnExits
	if !stmtListExitsEarly(info, lit.Body.List) && !allAliasesStoppedByExit(closureState) {
		exits = append(exits, closureState)
	}
	if len(exits) == 0 {
		return false
	}
	joined := joinPostFlowStates(c.ctx.paths, exits)
	for i := len(deferCalls) - 1; i >= 0; i-- {
		c.applyCallInvalidation(deferCalls[i], joined, nil, nil)
	}
	c.adoptSyncIIFEPostState(lit, joined, state)
	return true
}

func allAliasesStoppedByExit(s *postFlowState) bool {
	if s == nil || len(s.aliases) == 0 {
		return false
	}
	for _, a := range s.aliases {
		if !a.stopped || a.stopReason != aliasStoppedByExit {
			return false
		}
	}
	return true
}

func isGuardPathCapturedForLit(gp guardPath, lit *ast.FuncLit) bool {
	if !isCapturedVarForLit(gp.root, lit) {
		return false
	}
	for _, seg := range gp.segs {
		if (seg.kind == segIndexVar || seg.kind == segIndexPath) && seg.indexVar != nil && !isCapturedVarForLit(seg.indexVar, lit) {
			return false
		}
	}
	return true
}

func (c *postUseCollector) adoptSyncIIFEPostState(lit *ast.FuncLit, joined, dst *postFlowState) {
	keepCapturedVar := func(v *types.Var) bool {
		return v != nil && isCapturedVarForLit(v, lit)
	}
	keepCapturedPath := func(id pathID) bool {
		return isGuardPathCapturedForLit(c.ctx.paths.get(id), lit)
	}

	nextAliases := make([]trackedAlias, 0, len(dst.aliases))
	for _, a := range joined.aliases {
		if isGuardPathCapturedForLit(a.path, lit) {
			nextAliases = append(nextAliases, a.clone())
		}
	}
	dst.aliases = nextAliases

	nextClosures := make(map[pathID][]*ast.FuncLit, len(joined.closures))
	for id, lits := range joined.closures {
		if keepCapturedPath(id) && len(lits) > 0 {
			nextClosures[id] = slices.Clone(lits)
		}
	}
	dst.closures = nextClosures

	nextAddrs := make(map[pathID][]pathID, len(joined.addrAliases))
	for id, tgts := range joined.addrAliases {
		if !keepCapturedPath(id) {
			continue
		}
		var kept []pathID
		for _, tid := range tgts {
			if keepCapturedPath(tid) {
				kept = append(kept, tid)
			}
		}
		if len(kept) > 0 {
			nextAddrs[id] = kept
		}
	}
	dst.addrAliases = nextAddrs

	var nextSliceBases map[pathID][]pathID
	for id, bases := range joined.sliceBases {
		if !keepCapturedPath(id) {
			continue
		}
		var kept []pathID
		for _, bid := range bases {
			if keepCapturedPath(bid) {
				kept = append(kept, bid)
			}
		}
		if len(kept) > 0 {
			if nextSliceBases == nil {
				nextSliceBases = make(map[pathID][]pathID)
			}
			nextSliceBases[id] = kept
		}
	}
	dst.sliceBases = nextSliceBases

	filterPathSet := func(src map[pathID]bool) map[pathID]bool {
		out := make(map[pathID]bool, len(src))
		for id := range src {
			if keepCapturedPath(id) {
				out[id] = true
			}
		}
		return out
	}
	dst.nonNilPaths = filterPathSet(joined.nonNilPaths)
	dst.indepNonNil = filterPathSet(joined.indepNonNil)
	dst.knownNilPaths = filterPathSet(joined.knownNilPaths)
	dst.allElemsNonNil = filterPathSet(joined.allElemsNonNil)
	dst.localFreshContainer = filterPathSet(joined.localFreshContainer)
	nextKnownLen := make(map[pathID]int, len(joined.knownSliceLen))
	for id, n := range joined.knownSliceLen {
		if keepCapturedPath(id) {
			nextKnownLen[id] = n
		}
	}
	dst.knownSliceLen = nextKnownLen
	nextConstInit := make(map[pathID]uint64, len(joined.constInitElems))
	for id, mask := range joined.constInitElems {
		if keepCapturedPath(id) {
			nextConstInit[id] = mask
		}
	}
	dst.constInitElems = nextConstInit

	var nextBoolLinks map[*types.Var]*boolGuardLink
	for v, link := range joined.boolNilLinks {
		if !keepCapturedVar(v) {
			continue
		}
		if filtered := filterBoolGuardLink(c.ctx.paths, link, keepCapturedPath, keepCapturedVar); filtered != nil {
			if nextBoolLinks == nil {
				nextBoolLinks = make(map[*types.Var]*boolGuardLink)
			}
			nextBoolLinks[v] = filtered
		}
	}
	dst.boolNilLinks = nextBoolLinks

	var nextErrLinks map[pathID]*types.Var
	for id, ev := range joined.errLinks {
		if keepCapturedPath(id) && keepCapturedVar(ev) {
			if nextErrLinks == nil {
				nextErrLinks = make(map[pathID]*types.Var)
			}
			nextErrLinks[id] = ev
		}
	}
	dst.errLinks = nextErrLinks
	dst.eqAliases = filterEqPartition(joined.eqAliases, keepCapturedPath)
}

func (c *postUseCollector) isPathSafeInPostState(gp guardPath, state *postFlowState) bool {
	if gp.root == nil {
		return false
	}
	id := c.ctx.paths.intern(gp)
	if state.nonNilPaths[id] {
		return true
	}
	if gp.depth == 0 && c.ctx.pkgNonNilVars[gp.root] != "" {
		return true
	}
	if !state.knownNilPaths[id] && postContainerAllElemsNonNilForIndexPath(c.ctx.paths, state.eqAliases, state.allElemsNonNil, state.constInitElems, gp) {
		return true
	}
	pf := c.initFacts[id]
	if !pf.localNilEvidence && !gp.isMapLookup() && trustedTypeReason(gp.typ, c.ctx.trustedTypes) != "" {
		return true
	}
	return trustedPathReason(c.ctx, gp, c.initFacts) != ""
}

func (c *postUseCollector) allStrictPointerPrefixesSafeInPostState(gp guardPath, state *postFlowState) bool {
	for _, pref := range gp.strictPointerPrefixes() {
		if !c.isPathSafeInPostState(pref, state) {
			return false
		}
	}
	return true
}

func (c *postUseCollector) collectUseTargetNames(
	alias *trackedAlias,
	usedPath guardPath,
	state *postFlowState,
) (matchTargets, prefixTargets []string) {
	addMatch := func(p guardPath) {
		for _, mt := range p.matchTargets() {
			if mt != "" && !slices.Contains(matchTargets, mt) {
				matchTargets = append(matchTargets, mt)
			}
		}
	}
	addMatch(alias.path)
	if usedPath.root != nil {
		addMatch(usedPath)
	}
	if state != nil {
		aliasID := c.ctx.paths.intern(alias.path)
		for _, pid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, aliasID) {
			if gp := c.ctx.paths.get(pid); gp.root != nil {
				addMatch(gp)
			}
		}
	}

	addPrefix := func(p guardPath) {
		for _, pt := range p.matchTargets() {
			if pt != "" && !slices.Contains(matchTargets, pt) && !slices.Contains(prefixTargets, pt) {
				prefixTargets = append(prefixTargets, pt)
			}
		}
	}
	addPrefixesForPath := func(p guardPath) {
		for _, pref := range p.strictPointerPrefixes() {
			addPrefix(pref)
			if state != nil {
				prefID := c.ctx.paths.intern(pref)
				for _, pid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, prefID) {
					if gp := c.ctx.paths.get(pid); gp.root != nil {
						addPrefix(gp)
					}
				}
			}
		}
	}
	addPrefixesForPath(alias.path)
	if usedPath.root != nil {
		addPrefixesForPath(usedPath)
	}
	return matchTargets, prefixTargets
}

func (c *postUseCollector) recordAliasUse(
	alias *trackedAlias,
	usedPath guardPath,
	state *postFlowState,
	pos token.Pos,
	altPos token.Pos,
	panicking bool,
	localUncond bool,
	dominates bool,
) {
	unsafeIdx := firstUnsafePrefixIdx(alias.prefixSafe)
	masked := unsafeIdx >= 0
	maskedBy := ""
	if masked {
		maskedBy = alias.prefixes[unsafeIdx].display
	}
	posn := c.ctx.tf.Position(pos)
	altCol := 0
	if altPos.IsValid() {
		altPosn := c.ctx.tf.Position(altPos)
		if altPosn.Line == posn.Line && altPosn.Column != posn.Column {
			altCol = altPosn.Column
		}
	}
	useMatchTargets, usePrefixTargets := c.collectUseTargetNames(alias, usedPath, state)
	suppressed := !c.ctx.disableNoLint && (c.inFuncSuppressed || (c.ctx.noLint != nil && c.ctx.noLint.hasLine(pos)))
	c.directUseRecorded = true
	c.out = append(c.out, guardUseLoc{
		pos:            pos,
		line:           posn.Line,
		col:            posn.Column,
		altCol:         altCol,
		matchTargets:   useMatchTargets,
		prefixTargets:  usePrefixTargets,
		panicking:      panicking,
		unconditional:  dominates && localUncond,
		masked:         masked,
		maskedBy:       maskedBy,
		invalidated:    alias.invalidated,
		suppressed:     suppressed,
		funcSuppressed: c.inFuncSuppressed,
		viaBackEdge:    c.inLoopBackEdge,
	})
	for _, mt := range useMatchTargets {
		if mt != "" && !slices.Contains(c.usedMatchTargets, mt) {
			c.usedMatchTargets = append(c.usedMatchTargets, mt)
		}
	}
	for _, pt := range usePrefixTargets {
		if pt != "" && !slices.Contains(c.usedPrefixTargets, pt) {
			c.usedPrefixTargets = append(c.usedPrefixTargets, pt)
		}
	}
	if masked {
		if localUncond && !c.ctx.isPosNoLintSuppressed(pos) {
			alias.prefixSafe[unsafeIdx] = true
		}
		return
	}
	if !localUncond || !panicking {
		return
	}
	// Suppressed panicking derefs do not propagate non-nil in either mode.
	if c.ctx.isPosNoLintSuppressed(pos) {
		return
	}
	alias.stopped = true
	alias.stopReason = aliasStoppedByUse
	alias.reassignedRaw = false
}

func (c *postUseCollector) invalidateByAddrPath(addrPath guardPath, state *postFlowState) {
	preEq := state.eqAliases.clone()
	targets := expandStorageWriteTargets(c.ctx.paths, preEq, addrPath)
	for _, tp := range targets {
		killBoolNilLinksForAddrPath(c.ctx.paths, tp, state.boolNilLinks)
		killErrLinksForAddrPath(c.ctx.paths, tp, state.errLinks)
	}
	killEqPartitionForAddrPath(c.ctx.paths, addrPath, &state.eqAliases)
	for id := range state.nonNilPaths {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.nonNilPaths, id)
		}
	}
	for id := range state.indepNonNil {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.indepNonNil, id)
		}
	}
	for id := range state.knownNilPaths {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.knownNilPaths, id)
		}
	}
	for id := range state.allElemsNonNil {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.allElemsNonNil, id)
		}
	}
	for id := range state.constInitElems {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.constInitElems, id)
		}
	}
	for _, tp := range targets {
		if len(tp.segs) > 0 {
			last := tp.segs[len(tp.segs)-1]
			if last.kind == segIndexConst || last.kind == segIndexVar || last.kind == segIndexPath {
				if parent, ok := tp.parentPath(); ok {
					if constIdx, hasConst := segNonNegConstInt(last); hasConst && !isMapType(parent.typ) {
						clearPostMapContainerConstSlotOnExact(c.ctx.paths, c.curScope, preEq, state.sliceBases, parent, constIdx, state.allElemsNonNil, state.knownSliceLen, state.constInitElems)
					} else {
						clearPostMapContainerAllElemsNonNil(c.ctx.paths, c.curScope, preEq, state.sliceBases, parent, state.allElemsNonNil, state.constInitElems)
					}
				}
			}
		}
	}
	for id := range state.knownSliceLen {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.knownSliceLen, id)
		}
	}
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.isLiveStoppedForJoin() && pathInvalidatedByWriteTargets(a.path, targets) {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if pathInvalidatedByWriteTargets(a.path, targets) {
			a.invalidated = true
		}
		for j, pref := range a.prefixes {
			if a.prefixSafe[j] && pathInvalidatedByWriteTargets(pref, targets) {
				a.prefixSafe[j] = false
			}
		}
	}
}

func (c *postUseCollector) applyClosureInvalidation(
	lit *ast.FuncLit,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
) {
	if lit == nil || lit.Body == nil {
		return
	}
	if visited == nil {
		visited = make(map[*ast.FuncLit]bool)
	}
	if visited[lit] {
		return
	}
	visited[lit] = true
	c.applyNodeInvalidationToState(lit.Body, state, true, true, visited, nil)
}

func (c *postUseCollector) clearKnownNilByAddrPath(addrPath guardPath, state *postFlowState) {
	if len(state.knownNilPaths) == 0 {
		return
	}
	preEq := state.eqAliases.clone()
	targets := expandStorageWriteTargets(c.ctx.paths, preEq, addrPath)
	for id := range state.knownNilPaths {
		if pathInvalidatedByWriteTargets(c.ctx.paths.get(id), targets) {
			delete(state.knownNilPaths, id)
		}
	}
}

func (c *postUseCollector) applyCallArgInvalidation(expr ast.Expr, state *postFlowState) {
	c.applyCallArgInvalidationVisited(expr, state, nil)
}

func (c *postUseCollector) applyStorageEscapeInvalidation(expr ast.Expr, state *postFlowState) {
	c.applyStorageEscapeInvalidationVisited(expr, state, nil)
}

func (c *postUseCollector) applyCallArgInvalidationVisited(
	expr ast.Expr,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
) {
	c.applyEscapingExprInvalidationWithMode(expr, state, visited, true)
}

func (c *postUseCollector) applyStorageEscapeInvalidationVisited(
	expr ast.Expr,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
) {
	c.applyEscapingExprInvalidationWithMode(expr, state, visited, false)
}

func (c *postUseCollector) applyEscapingExprInvalidationWithMode(
	expr ast.Expr,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
	callLevel bool,
) {
	if expr == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	invalidateAddr := func(tp guardPath) {
		if callLevel {
			c.invalidateByAddrPath(tp, state)
		} else {
			c.clearKnownNilByAddrPath(tp, state)
		}
	}
	invalidateUnderPath := func(sp guardPath) {
		cls, ad := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, sp, state.closures, state.addrAliases)
		for _, tid := range ad {
			invalidateAddr(c.ctx.paths.get(tid))
		}
		for _, lit := range cls {
			c.applyClosureInvalidation(lit, state, visited)
		}
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			c.applyClosureInvalidation(x, state, visited)
			return false
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if gp, st := decomposePath(info, x.X); st == pathOK {
					cls, held := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, gp, state.closures, state.addrAliases)
					invalidateAddr(gp)
					for _, tid := range held {
						invalidateAddr(c.ctx.paths.get(tid))
					}
					for _, lit := range cls {
						c.applyClosureInvalidation(lit, state, visited)
					}
					return false
				}
			}
		case *ast.SelectorExpr:
			if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, x); ok {
				addrTargets, _ := resolveMethodRecvTargets(c.ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
					return state.addrAliases[id]
				})
				for _, tp := range addrTargets {
					invalidateAddr(tp)
				}
			}
			if sp, st := decomposePath(info, x); st == pathOK {
				invalidateUnderPath(sp)
				return false
			}
		case *ast.IndexExpr:
			if sp, st := decomposePath(info, x); st == pathOK {
				invalidateUnderPath(sp)
				return false
			}
		case *ast.Ident:
			if v, ok := info.ObjectOf(x).(*types.Var); ok {
				invalidateUnderPath(bareVarPath(v))
			}
		}
		return true
	})
}

func (c *postUseCollector) invalidateStrictSubPathsByVar(targetVar *types.Var, state *postFlowState) {
	if targetVar == nil {
		return
	}
	killBoolNilLinksForStrictSubPaths(c.ctx.paths, targetVar, state.boolNilLinks)
	killErrLinksForStrictSubPaths(c.ctx.paths, targetVar, state.errLinks)
	killEqPartitionForStrictSubPaths(c.ctx.paths, targetVar, &state.eqAliases)
	bare := bareVarPath(targetVar)
	for id := range state.nonNilPaths {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.nonNilPaths, id)
		}
	}
	for id := range state.indepNonNil {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.indepNonNil, id)
		}
	}
	for id := range state.knownNilPaths {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.knownNilPaths, id)
		}
	}
	for id := range state.allElemsNonNil {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.allElemsNonNil, id)
		}
	}
	for id := range state.localFreshContainer {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.localFreshContainer, id)
		}
	}
	for id := range state.knownSliceLen {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.knownSliceLen, id)
		}
	}
	for id := range state.constInitElems {
		gp := c.ctx.paths.get(id)
		if gp.hasStrictPrefix(bare) || gp.usesIndexKeyPrefix(bare) {
			delete(state.constInitElems, id)
		}
	}
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.isLiveStoppedForJoin() && (a.path.hasStrictPrefix(bare) || a.path.usesIndexKeyPrefix(bare)) {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if a.path.hasStrictPrefix(bare) || a.path.usesIndexKeyPrefix(bare) {
			a.invalidated = true
		}
		for j, pref := range a.prefixes {
			if a.prefixSafe[j] && (pref.hasStrictPrefix(bare) || pref.usesIndexKeyPrefix(bare)) {
				a.prefixSafe[j] = false
			}
		}
	}
}

func (c *postUseCollector) applyCallInvalidation(
	call *ast.CallExpr,
	state *postFlowState,
	visited map[*ast.FuncLit]bool,
	skipErrorsAs map[*ast.CallExpr]bool,
) {
	if call == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
		return
	}
	// 1. Builtin container mutations: delete(m, k) / clear(m) / clear(slice).
	preEq := state.eqAliases.clone()
	preSliceBases := maps.Clone(state.sliceBases)
	killBoolNilLinksForContainerMutationWithEq(info, c.ctx.paths, preEq, preSliceBases, call, state.boolNilLinks)
	killErrLinksForContainerMutationWithEq(info, c.ctx.paths, preEq, preSliceBases, call, state.errLinks)
	killEqPartitionForContainerMutation(info, c.ctx.paths, call, &state.eqAliases, preSliceBases)
	for id := range state.nonNilPaths {
		if mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, preSliceBases, call, c.ctx.paths.get(id)) {
			delete(state.nonNilPaths, id)
		}
	}
	for id := range state.indepNonNil {
		if mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, preSliceBases, call, c.ctx.paths.get(id)) {
			delete(state.indepNonNil, id)
		}
	}
	for id := range state.knownNilPaths {
		if mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, preSliceBases, call, c.ctx.paths.get(id)) {
			delete(state.knownNilPaths, id)
		}
	}
	if op, container, ok := resolveContainerMutationCall(info, call); ok {
		if !isMapOrMapParamType(container.typ) {
			clearPostMapContainerAllElemsNonNil(c.ctx.paths, c.curScope, preEq, preSliceBases, container, state.allElemsNonNil, state.constInitElems)
		} else {
			exact, mayAlias := expandSliceStorageAliases(c.ctx.paths, preEq, preSliceBases, container, false)
			if op == "clear" {
				demotedPeers := expandDemotedContainerPeers(c.ctx.paths, preEq, container)
				severDemotedContainerPeersInPartition(c.ctx.paths, &state.eqAliases, &state.sliceBases, container, demotedPeers)
				for _, ct := range exact {
					cid := c.ctx.paths.intern(ct)
					if cid == 0 || ct.depth > maxTrackedPathDepth {
						continue
					}
					if mapHasPtrOrMapElemType(ct.typ) && state.allElemsNonNil != nil {
						state.allElemsNonNil[cid] = true
					}
					if state.knownSliceLen != nil {
						state.knownSliceLen[cid] = 0
					}
					delete(state.constInitElems, cid)
				}
			} else {
				for _, ct := range append(exact, mayAlias...) {
					delete(state.knownSliceLen, c.ctx.paths.intern(ct))
				}
			}
		}
	}
	if op, container, affected, ok := sliceAppendOrCopyAffectedContainers(info, c.ctx.paths, preEq, preSliceBases, call); ok && len(affected) > 0 {
		rhsAllNonNilIndep := false
		rhsAllNonNilFlow := false
		if op == "append" {
			rhsAllNonNilIndep = postAppendArgsAllNonNil(info, c.ctx.paths, preEq, state.indepNonNil, state.allElemsNonNil, state.knownSliceLen, state.constInitElems, state.knownNilPaths, c.ctx.pkgNonNilVars, call)
			rhsAllNonNilFlow = rhsAllNonNilIndep || postAppendArgsAllNonNil(info, c.ctx.paths, preEq, state.nonNilPaths, state.allElemsNonNil, state.knownSliceLen, state.constInitElems, state.knownNilPaths, c.ctx.pkgNonNilVars, call)
		} else if len(call.Args) >= 2 {
			indepEnv := postContainerElemsEnv(info, c.ctx.paths, preEq, state.indepNonNil, state.allElemsNonNil, state.knownSliceLen, state.constInitElems, state.knownNilPaths, c.ctx.pkgNonNilVars)
			rhsAllNonNilIndep = evalContainerElemsExpr(indepEnv, call.Args[1], nil).hasAllElemsNonNil()
			if rhsAllNonNilIndep {
				rhsAllNonNilFlow = true
			} else {
				flowEnv := postContainerElemsEnv(info, c.ctx.paths, preEq, state.nonNilPaths, state.allElemsNonNil, state.knownSliceLen, state.constInitElems, state.knownNilPaths, c.ctx.pkgNonNilVars)
				rhsAllNonNilFlow = evalContainerElemsExpr(flowEnv, call.Args[1], nil).hasAllElemsNonNil()
			}
		}
		if !rhsAllNonNilIndep {
			clearPostMapContainerAllElemsNonNil(c.ctx.paths, c.curScope, preEq, preSliceBases, container, state.allElemsNonNil, state.constInitElems)
		}
		for v, link := range state.boolNilLinks {
			if link == nil {
				continue
			}
			for _, rid := range link.referencedPaths {
				if matched, _ := pathAffectedBySliceContainerWrite(c.ctx.paths.get(rid), affected); matched {
					delete(state.boolNilLinks, v)
					break
				}
			}
		}
		for id := range state.errLinks {
			if matched, _ := pathAffectedBySliceContainerWrite(c.ctx.paths.get(id), affected); matched {
				delete(state.errLinks, id)
			}
		}
		var unlinkIDs []pathID
		for id := range state.eqAliases.peers {
			if matched, _ := pathAffectedBySliceContainerWrite(c.ctx.paths.get(id), affected); matched {
				unlinkIDs = append(unlinkIDs, id)
			}
		}
		for _, id := range unlinkIDs {
			unlinkEqPartition(&state.eqAliases, id)
		}
		for id := range state.knownNilPaths {
			if matched, _ := pathAffectedBySliceContainerWrite(c.ctx.paths.get(id), affected); matched {
				delete(state.knownNilPaths, id)
			}
		}
		for id := range state.indepNonNil {
			if matched, isElem := pathAffectedBySliceContainerWrite(c.ctx.paths.get(id), affected); matched && (!isElem || !rhsAllNonNilIndep) {
				delete(state.indepNonNil, id)
			}
		}
		for id := range state.nonNilPaths {
			if matched, isElem := pathAffectedBySliceContainerWrite(c.ctx.paths.get(id), affected); matched && (!isElem || !rhsAllNonNilFlow) {
				delete(state.nonNilPaths, id)
			}
		}
		for i := range state.aliases {
			a := &state.aliases[i]
			if a.stopped {
				if a.isLiveStoppedForJoin() {
					if matched, isElem := pathAffectedBySliceContainerWrite(a.path, affected); matched && (!isElem || !rhsAllNonNilFlow) {
						a.reassignedRaw = true
						a.invalidated = true
					}
				}
				continue
			}
			if matched, isElem := pathAffectedBySliceContainerWrite(a.path, affected); matched && (!isElem || !rhsAllNonNilFlow) {
				a.invalidated = true
			}
			for j, pref := range a.prefixes {
				if a.prefixSafe[j] {
					if matched, isElem := pathAffectedBySliceContainerWrite(pref, affected); matched && (!isElem || !rhsAllNonNilFlow) {
						a.prefixSafe[j] = false
					}
				}
			}
		}
	}
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.isLiveStoppedForJoin() && mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, preSliceBases, call, a.path) {
				a.reassignedRaw = true
				a.invalidated = true
			}
			continue
		}
		if mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, preSliceBases, call, a.path) {
			a.invalidated = true
		}
		for j, pref := range a.prefixes {
			if a.prefixSafe[j] && mapMutationCallMayInvalidateTargetWithEq(info, c.ctx.paths, preEq, preSliceBases, call, pref) {
				a.prefixSafe[j] = false
			}
		}
	}

	// 2. Method calls: pointer-receiver implicit (&cfg).Load() / m.Reset() AND
	// address aliases held on the receiver (even for value-receiver methods).
	if recvPath, implicitAddr, ok := pointerReceiverMethodPath(info, call.Fun); ok {
		addrTargets, subPathTargets := resolveMethodRecvTargets(c.ctx.paths, recvPath, implicitAddr, func(id pathID) []pathID {
			return state.addrAliases[id]
		})
		for _, tp := range addrTargets {
			c.invalidateByAddrPath(tp, state)
		}
		for _, sp := range subPathTargets {
			c.clearPostSubPathAllElemsNonNil(sp, state)
		}
		cls, held := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, recvPath, state.closures, state.addrAliases)
		for _, tid := range held {
			c.invalidateByAddrPath(c.ctx.paths.get(tid), state)
		}
		for _, lit := range cls {
			c.applyClosureInvalidation(lit, state, visited)
		}
	} else if sel, isSel := unwrapParens(call.Fun).(*ast.SelectorExpr); isSel {
		if selection, hasSel := info.Selections[sel]; hasSel && selection.Kind() == types.MethodVal {
			if isPointerReceiverMethod(selection) {
				// Explicit address/converted pointer receiver such as `(&xs).M()` or `(*MySlice)(&xs).M()`.
				c.applyCallArgInvalidationVisited(sel.X, state, visited)
				c.clearPostCallArgAllElemsNonNil(sel.X, state)
			} else {
				if recvBase, st := decomposePath(info, sel.X); st == pathOK {
					cls, held := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, recvBase, state.closures, state.addrAliases)
					for _, tid := range held {
						c.invalidateByAddrPath(c.ctx.paths.get(tid), state)
					}
					for _, lit := range cls {
						c.applyClosureInvalidation(lit, state, visited)
					}
				}
				if isSliceOrMapType(selection.Recv()) {
					c.clearPostCallArgAllElemsNonNil(sel.X, state)
				}
			}
		}
	}

	// 3. Direct IIFE or stored closure / method-value invocation in call.Fun.
	fun := unwrapParens(call.Fun)
	if lit, ok := fun.(*ast.FuncLit); ok {
		c.applyClosureInvalidation(lit, state, visited)
	} else if fp, st := decomposePath(info, fun); st == pathOK {
		cls, held := collectMapClosuresAndAddrsUnderPrefix(c.ctx.paths, state.eqAliases, fp, state.closures, state.addrAliases)
		for _, lit := range cls {
			c.applyClosureInvalidation(lit, state, visited)
		}
		for _, tid := range held {
			c.invalidateByAddrPath(c.ctx.paths.get(tid), state)
		}
	}

	// 4. Call arguments: &path (exempting bare target in errors.As while killing
	// strict sub-paths t.* on unchecked calls), addrAliases, inline/stored closures.
	if bName, isBuiltin := resolveBuiltinCallName(info, call); isBuiltin {
		switch bName {
		case "append":
			for _, arg := range call.Args[1:] {
				c.applyStorageEscapeInvalidationVisited(arg, state, visited)
			}
		case "copy":
			if len(call.Args) >= 2 {
				baseExpr, _ := unwrapSliceBaseExpr(info, call.Args[0])
				if dstPath, st := decomposePath(info, baseExpr); st == pathOK {
					cls, ad := extractMapExprClosuresAndAddrs(info, c.ctx.paths, state.eqAliases, unwrapSliceExpr(call.Args[1]), state.closures, state.addrAliases)
					if len(cls) > 0 || len(ad) > 0 {
						for _, ct := range expandContainerAliases(c.ctx.paths, preEq, dstPath) {
							id := c.ctx.paths.intern(ct)
							if len(cls) > 0 {
								state.closures[id] = unionFuncLits(state.closures[id], cls)
							}
							if len(ad) > 0 {
								state.addrAliases[id] = unionPathIDs(state.addrAliases[id], ad)
							}
						}
					}
				}
			}
		}
		return
	}
	var directLit *ast.FuncLit
	isDirectSyncIIFE := false
	if lit, isLit := unwrapParens(call.Fun).(*ast.FuncLit); isLit && !call.Ellipsis.IsValid() {
		directLit = lit
		if c.curScope != nil && hasSyncIIFE(c.curScope, lit) {
			isDirectSyncIIFE = true
		}
	}
	for idx, arg := range call.Args {
		if isErrorsAsTargetAddr(info, call, arg) {
			if !skipErrorsAs[call] {
				if targetVar := matchErrorsAsTarget(info, call); targetVar != nil {
					tid := c.ctx.paths.bareVar(targetVar)
					unlinkEqPartition(&state.eqAliases, tid)
					killBoolNilLinksForVar(c.ctx.paths, targetVar, state.boolNilLinks)
					delete(state.errLinks, tid)
					delete(state.knownNilPaths, tid)
					c.invalidateStrictSubPathsByVar(targetVar, state)
				}
			}
			continue
		}
		c.applyCallArgInvalidationVisited(arg, state, visited)
		if directLit == nil || !directLitArgSkipsCallerContainerClear(info, c.curScope, directLit, call.Args, idx, arg, isDirectSyncIIFE) {
			c.clearPostCallArgAllElemsNonNil(arg, state)
		}
	}
	c.demotePostStateForNonTargetingOp(state)
}

func (c *postUseCollector) clearPostSubPathAllElemsNonNil(target guardPath, state *postFlowState) {
	// Row 4b: header-reaching pointer/field ops (`s.load()`, `json.Unmarshal(b, s)`)
	// can replace slice headers, mutate maps, or overwrite array elements -> clear
	// BOTH allElemsNonNil and constInitElems on strict sub-paths (and their storage/
	// field aliases), clear knownSliceLen on slices/maps (keeping compile-time N
	// for [N]*T), clear knownNilPaths & localFreshContainer, and demote links to {T}.
	targets := []guardPath{target}
	for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, c.ctx.paths.intern(target)) {
		if mp := c.ctx.paths.get(mid); mp.root != nil && !containsGuardPath(targets, mp) {
			targets = append(targets, mp)
		}
	}
	hasTargetPrefix := func(gp guardPath) bool {
		for _, t := range targets {
			if gp.hasStrictPrefix(t) {
				return true
			}
		}
		return false
	}
	var containerSubPaths []guardPath
	recordContainerSubPath := func(gp guardPath) {
		if (isSliceOrMapType(gp.typ) || isArrayType(gp.typ)) && !containsGuardPath(containerSubPaths, gp) {
			containerSubPaths = append(containerSubPaths, gp)
		}
	}
	for id := range state.allElemsNonNil {
		gp := c.ctx.paths.get(id)
		if hasTargetPrefix(gp) {
			delete(state.allElemsNonNil, id)
			recordContainerSubPath(gp)
		}
	}
	for id := range state.constInitElems {
		gp := c.ctx.paths.get(id)
		if hasTargetPrefix(gp) {
			delete(state.constInitElems, id)
			recordContainerSubPath(gp)
		}
	}
	for id := range state.localFreshContainer {
		gp := c.ctx.paths.get(id)
		if hasTargetPrefix(gp) {
			delete(state.localFreshContainer, id)
			recordContainerSubPath(gp)
		}
	}
	for id := range state.knownSliceLen {
		gp := c.ctx.paths.get(id)
		if hasTargetPrefix(gp) {
			recordContainerSubPath(gp)
			if !isArrayOrArrayPtrType(gp.typ) {
				delete(state.knownSliceLen, id)
			}
		}
	}
	for id := range state.knownNilPaths {
		if hasTargetPrefix(c.ctx.paths.get(id)) {
			delete(state.knownNilPaths, id)
		}
	}
	for _, cp := range containerSubPaths {
		c.demotePostContainerTargetingOp(cp, true, state)
	}
	state.eqAliases.demotePairsMatching(c.ctx.paths, linkTargeting, hasTargetPrefix)
	for v, link := range state.boolNilLinks {
		if link == nil {
			continue
		}
		for _, rid := range link.referencedPaths {
			if hasTargetPrefix(c.ctx.paths.get(rid)) {
				state.boolNilLinks[v] = link.withDemotion(linkTargeting)
				break
			}
		}
	}
}

// seedPostClosureContainers mirrors seedClosureFacts's container inheritance
// for postFlowState using the shared canInheritContainerInClosure policy:
//   - Direct IIFEs inherit all container state.
//   - Non-IIFE closures inherit full container state iff the captured container
//     is read-only across the entire function and not escaped except by capture.
func seedPostClosureContainers(
	paths *pathTable,
	lit *ast.FuncLit,
	activeLoops map[ast.Node]bool,
	scope *funcScopeInfo,
	state *postFlowState,
	isSyncIIFE bool,
) (allElems, localFresh map[pathID]bool, knownLen map[pathID]int, constInit map[pathID]uint64) {
	if isSyncIIFE {
		allElems = maps.Clone(state.allElemsNonNil)
		if allElems == nil {
			allElems = make(map[pathID]bool)
		}
		localFresh = maps.Clone(state.localFreshContainer)
		if localFresh == nil {
			localFresh = make(map[pathID]bool)
		}
		knownLen = maps.Clone(state.knownSliceLen)
		if knownLen == nil {
			knownLen = make(map[pathID]int)
		}
		constInit = maps.Clone(state.constInitElems)
		if constInit == nil {
			constInit = make(map[pathID]uint64)
		}
		return allElems, localFresh, knownLen, constInit
	}
	allElems = make(map[pathID]bool)
	localFresh = make(map[pathID]bool)
	knownLen = make(map[pathID]int)
	constInit = make(map[pathID]uint64)
	canInheritContainerPath := func(id pathID) bool {
		gp := paths.get(id)
		return len(gp.segs) == 0 && canInheritContainerInClosure(gp.root, lit, activeLoops, scope)
	}
	for id := range state.allElemsNonNil {
		if canInheritContainerPath(id) {
			allElems[id] = true
		}
	}
	for id := range state.localFreshContainer {
		if canInheritContainerPath(id) {
			localFresh[id] = true
		}
	}
	for id, n := range state.knownSliceLen {
		if canInheritContainerPath(id) {
			knownLen[id] = n
		}
	}
	for id, mask := range state.constInitElems {
		if canInheritContainerPath(id) {
			constInit[id] = mask
		}
	}
	return allElems, localFresh, knownLen, constInit
}

// applyPostContainerTargetingMask applies Policy [R-COPY] Row 4a vs Row 4b
// softInit retention to postFlowState.constInitElems using the same shared
// isContainerTargetingRow4b helper as forward ptrFacts: Row 4a retains
// constInitElems (softInit' = softInit | init) even when knownConstLen becomes
// top; Row 4b clears it.
func applyPostContainerTargetingMask(
	_ *funcScopeInfo,
	id pathID,
	gp guardPath,
	state *postFlowState,
	clearSoft bool,
	isStrictSub bool,
) {
	if isContainerTargetingRow4b(gp, clearSoft, isStrictSub) {
		delete(state.constInitElems, id)
	}
}

func (c *postUseCollector) demotePostContainerTargetingOp(container guardPath, clearSoft bool, state *postFlowState) {
	exact, mayAlias := expandSliceStorageAliases(c.ctx.paths, state.eqAliases, state.sliceBases, container, false)
	containers := append(exact, mayAlias...)
	var fields []*types.Var
	for _, ac := range containers {
		if len(ac.segs) > 0 && ac.segs[len(ac.segs)-1].kind == segField &&
			!isNonAliasingValueStructPath(c.curScope, ac, len(ac.segs)) {
			if fld := ac.segs[len(ac.segs)-1].field; fld != nil && !slices.Contains(fields, fld) {
				fields = append(fields, fld)
			}
		}
	}
	matchesContainer := func(gp guardPath) (matched, isStrictSub bool) {
		for _, ac := range containers {
			if gp.hasPrefix(ac) {
				return true, gp.hasStrictPrefix(ac)
			}
		}
		if len(fields) > 0 && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			slices.Contains(fields, gp.segs[len(gp.segs)-1].field) &&
			!isNonAliasingValueStructPath(c.curScope, gp, len(gp.segs)) {
			return true, false
		}
		return false, false
	}
	for id := range state.localFreshContainer {
		if matched, _ := matchesContainer(c.ctx.paths.get(id)); matched {
			delete(state.localFreshContainer, id)
		}
	}
	for id := range state.constInitElems {
		gp := c.ctx.paths.get(id)
		if matched, isStrictSub := matchesContainer(gp); matched {
			applyPostContainerTargetingMask(c.curScope, id, gp, state, clearSoft, isStrictSub)
		}
	}
	for id := range state.allElemsNonNil {
		gp := c.ctx.paths.get(id)
		if matched, isStrictSub := matchesContainer(gp); matched && isContainerTargetingRow4b(gp, clearSoft, isStrictSub) {
			delete(state.allElemsNonNil, id)
		}
	}
	for id := range state.knownSliceLen {
		gp := c.ctx.paths.get(id)
		if matched, isStrictSub := matchesContainer(gp); matched {
			row4b := isContainerTargetingRow4b(gp, clearSoft, isStrictSub)
			if !containerRetainsConstLen(c.curScope, gp, row4b) {
				delete(state.knownSliceLen, id)
			}
		}
	}
	matchesElem := func(gp guardPath) bool {
		for _, ac := range containers {
			if gp.hasStrictPrefix(ac) {
				nextSeg := gp.segs[len(ac.segs)]
				if nextSeg.kind == segIndexConst || nextSeg.kind == segIndexVar || nextSeg.kind == segIndexPath {
					return true
				}
			}
		}
		return false
	}
	for id := range state.knownNilPaths {
		if matchesElem(c.ctx.paths.get(id)) {
			delete(state.knownNilPaths, id)
		}
	}
	state.eqAliases.demotePairsMatching(c.ctx.paths, linkTargeting, matchesElem)
	for v, link := range state.boolNilLinks {
		if link == nil {
			continue
		}
		for _, rid := range link.referencedPaths {
			if matchesElem(c.ctx.paths.get(rid)) {
				state.boolNilLinks[v] = link.withDemotion(linkTargeting)
				break
			}
		}
	}
}

func (c *postUseCollector) clearPostCallArgAllElemsNonNil(arg ast.Expr, state *postFlowState) {
	if arg == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	if call, isConv := unwrapParens(arg).(*ast.CallExpr); isConv && len(call.Args) == 1 {
		if tv, isType := info.Types[call.Fun]; isType && tv.IsType() {
			c.clearPostCallArgAllElemsNonNil(call.Args[0], state)
			return
		}
	}
	if lit, isLit := unwrapParens(arg).(*ast.CompositeLit); isLit {
		for _, elt := range lit.Elts {
			val := elt
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				val = kv.Value
			}
			c.clearPostCallArgAllElemsNonNil(val, state)
		}
		return
	}
	if gp, st := resolveGuardPath(info, arg); st == pathOK {
		if gp.isMap {
			// Row 4b: opaque map args/methods (`populate(m)`, `m.Load()`).
			c.demotePostContainerTargetingOp(gp, true, state)
		} else if isArrayPointer(gp.typ) {
			// Row 4a: array-pointer args (`fill(p)` for `*[N]*T`).
			c.demotePostContainerTargetingOp(gp, false, state)
		}
		c.clearPostSubPathAllElemsNonNil(gp, state)
		return
	}
	if baseExpr, isSliceExpr := unwrapSliceBaseExpr(info, arg); isSliceExpr {
		if sp, st := decomposePath(info, baseExpr); st == pathOK && (isSliceType(sp.typ) || isArrayOrArrayPtrType(sp.typ)) {
			c.demotePostContainerTargetingOp(sp, false, state)
		}
		return
	}
	if sp, st := decomposePath(info, arg); st == pathOK {
		if isSliceType(sp.typ) {
			c.demotePostContainerTargetingOp(sp, false, state)
		} else if isStructType(sp.typ) {
			targets := []guardPath{sp}
			for _, mid := range expandEqPathsWithPrefixes(c.ctx.paths, state.eqAliases, c.ctx.paths.intern(sp)) {
				if mp := c.ctx.paths.get(mid); mp.root != nil && !containsGuardPath(targets, mp) {
					targets = append(targets, mp)
				}
			}
			matchesShared := func(gp guardPath) bool {
				for _, t := range targets {
					if gp.hasStrictPrefix(t) && (suffixCrossesPtrOrMap(gp, len(t.segs)) || isSliceOrMapType(gp.typ)) {
						return true
					}
				}
				return false
			}
			matchesRow4b := func(gp guardPath) bool {
				if isMapType(gp.typ) {
					return true
				}
				for _, t := range targets {
					if gp.hasStrictPrefix(t) && suffixCrossesPtrOrMap(gp, len(t.segs)) {
						return true
					}
				}
				return false
			}
			type containerOp struct {
				path      guardPath
				clearSoft bool
			}
			var toApply []containerOp
			recordContainerOp := func(gp guardPath) {
				if !isSliceOrMapType(gp.typ) && !isArrayType(gp.typ) {
					return
				}
				isRow4b := matchesRow4b(gp)
				for i := range toApply {
					if toApply[i].path.equal(gp) {
						toApply[i].clearSoft = toApply[i].clearSoft || isRow4b
						return
					}
				}
				toApply = append(toApply, containerOp{path: gp, clearSoft: isRow4b})
			}
			for id := range state.allElemsNonNil {
				gp := c.ctx.paths.get(id)
				if matchesShared(gp) {
					recordContainerOp(gp)
					if matchesRow4b(gp) {
						delete(state.allElemsNonNil, id)
					}
				}
			}
			for id := range state.constInitElems {
				gp := c.ctx.paths.get(id)
				if matchesShared(gp) {
					recordContainerOp(gp)
					applyPostContainerTargetingMask(c.curScope, id, gp, state, matchesRow4b(gp), false)
				}
			}
			for id := range state.localFreshContainer {
				gp := c.ctx.paths.get(id)
				if matchesShared(gp) {
					recordContainerOp(gp)
					delete(state.localFreshContainer, id)
				}
			}
			for id := range state.knownSliceLen {
				gp := c.ctx.paths.get(id)
				if matchesShared(gp) {
					recordContainerOp(gp)
					row4b := isContainerTargetingRow4b(gp, matchesRow4b(gp), false)
					if !containerRetainsConstLen(c.curScope, gp, row4b) {
						delete(state.knownSliceLen, id)
					}
				}
			}
			for id := range state.knownNilPaths {
				if matchesShared(c.ctx.paths.get(id)) {
					delete(state.knownNilPaths, id)
				}
			}
			for _, cp := range toApply {
				c.demotePostContainerTargetingOp(cp.path, cp.clearSoft, state)
			}
			state.eqAliases.demotePairsMatching(c.ctx.paths, linkTargeting, matchesShared)
			for v, link := range state.boolNilLinks {
				if link == nil {
					continue
				}
				for _, rid := range link.referencedPaths {
					if matchesShared(c.ctx.paths.get(rid)) {
						state.boolNilLinks[v] = link.withDemotion(linkTargeting)
						break
					}
				}
			}
		}
	}
}

func (c *postUseCollector) isPostUnescapedLocalStorage(gp guardPath) bool {
	return isUnescapedLocalStorageInScope(c.curScope, c.ctx.pkgNonNilVars, gp)
}

func (c *postUseCollector) isPostContainerUnescapedLocal(state *postFlowState, id pathID, gp guardPath) bool {
	if !c.isPostUnescapedLocalStorage(gp) || isContainerEscapedInScope(c.curScope, gp.root) {
		return false
	}
	if isArrayType(gp.typ) {
		if isVarElemAliased(c.curScope, gp.root) {
			return false
		}
	} else if !state.localFreshContainer[id] {
		return false
	}
	for _, peer := range state.eqAliases.peers[id] {
		pgp := c.ctx.paths.get(peer)
		if !c.isPostUnescapedLocalStorage(pgp) || isContainerEscapedInScope(c.curScope, pgp.root) {
			return false
		}
	}
	for _, bid := range state.sliceBases[id] {
		bgp := c.ctx.paths.get(bid)
		if !c.isPostUnescapedLocalStorage(bgp) || isContainerEscapedInScope(c.curScope, bgp.root) {
			return false
		}
	}
	return true
}

func (c *postUseCollector) demotePostStateForNonTargetingOp(state *postFlowState) {
	for id := range state.knownNilPaths {
		if !c.isPostUnescapedLocalStorage(c.ctx.paths.get(id)) {
			delete(state.knownNilPaths, id)
		}
	}
	// Policy [R-COND]/[R-COPY]: NonTargetingOps demotes allElemsHard -> allElemsSoft
	// and initConstIndices -> softInitConstIndices (keeping optimistic
	// allElemsNonNil and constInitElems intact even when knownConstLen becomes top)
	// while retaining knownSliceLen whenever knownConstLen is retained and demoting
	// surviving eq/bool links {U} -> {NT}.
	retainPostConstLen := func(id pathID, gp guardPath) bool {
		return containerRetainsConstLen(c.curScope, gp, false) || c.isPostContainerUnescapedLocal(state, id, gp)
	}
	for id := range state.knownSliceLen {
		gp := c.ctx.paths.get(id)
		if !retainPostConstLen(id, gp) {
			delete(state.knownSliceLen, id)
		}
	}
	state.eqAliases.demotePairsMatching(c.ctx.paths, linkNonTargeting, func(gp guardPath) bool {
		return !c.isPostUnescapedLocalStorage(gp)
	})
	for v, link := range state.boolNilLinks {
		if link == nil {
			continue
		}
		touchesNonLocal := false
		for _, rid := range link.referencedPaths {
			if !c.isPostUnescapedLocalStorage(c.ctx.paths.get(rid)) {
				touchesNonLocal = true
				break
			}
		}
		if touchesNonLocal {
			next := link.effectiveDemotion().mapNonTargeting()
			if next != link.effectiveDemotion() {
				state.boolNilLinks[v] = link.withDemotion(next)
			}
		}
	}
}

func collectScopedClosuresAndAddrs(
	ctx *fileGuardCtx,
	node ast.Node,
	baseClosures map[pathID][]*ast.FuncLit,
	baseAddrs map[pathID][]pathID,
) (map[pathID][]*ast.FuncLit, map[pathID][]pathID) {
	closures := make(map[pathID][]*ast.FuncLit, len(baseClosures))
	maps.Copy(closures, baseClosures)
	addrs := make(map[pathID][]pathID, len(baseAddrs))
	maps.Copy(addrs, baseAddrs)
	if node == nil {
		return closures, addrs
	}
	info := ctx.pkg.TypesInfo
	recordAssign := func(lhs, rhs []ast.Expr) {
		if len(lhs) != len(rhs) {
			return
		}
		for i, l := range lhs {
			if isBlankIdent(unwrapParens(l)) {
				continue
			}
			cls, ad := extractMapExprClosuresAndAddrs(info, ctx.paths, eqPartition{}, rhs[i], closures, addrs)
			if lp, st := decomposePath(info, l); st == pathOK {
				id := ctx.paths.intern(lp)
				if len(cls) > 0 {
					closures[id] = unionFuncLits(closures[id], cls)
				}
				if len(ad) > 0 {
					addrs[id] = unionPathIDs(addrs[id], ad)
				}
				if lit := extractCompositeLit(info, rhs[i]); lit != nil {
					recordCompositeLitFieldAddrsInMap(info, ctx.paths, eqPartition{}, lp, lit, nil, closures, addrs, func(fid pathID, fcls []*ast.FuncLit, fad []pathID) {
						if len(fcls) > 0 {
							closures[fid] = unionFuncLits(closures[fid], fcls)
						}
						if len(fad) > 0 {
							addrs[fid] = unionPathIDs(addrs[fid], fad)
						}
					})
				}
				continue
			}
			if len(cls) > 0 || len(ad) > 0 {
				if base, ok := fallbackAddrHolderPath(info, l); ok {
					id := ctx.paths.intern(base)
					if len(cls) > 0 {
						closures[id] = unionFuncLits(closures[id], cls)
					}
					if len(ad) > 0 {
						addrs[id] = unionPathIDs(addrs[id], ad)
					}
				}
			}
		}
	}
	ast.Inspect(node, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN || x.Tok == token.DEFINE {
				recordAssign(x.Lhs, x.Rhs)
			}
		case *ast.SendStmt:
			if chPath, st := decomposePath(info, x.Chan); st == pathOK {
				cls, ad := extractMapExprClosuresAndAddrs(info, ctx.paths, eqPartition{}, x.Value, closures, addrs)
				id := ctx.paths.intern(chPath)
				if len(cls) > 0 {
					closures[id] = unionFuncLits(closures[id], cls)
				}
				if len(ad) > 0 {
					addrs[id] = unionPathIDs(addrs[id], ad)
				}
			}
		case *ast.DeclStmt:
			if gd, ok := x.Decl.(*ast.GenDecl); ok && gd.Tok == token.VAR {
				for _, spec := range gd.Specs {
					if vs, ok := spec.(*ast.ValueSpec); ok && len(vs.Names) == len(vs.Values) {
						lhs := make([]ast.Expr, len(vs.Names))
						for i, name := range vs.Names {
							lhs[i] = name
						}
						recordAssign(lhs, vs.Values)
					}
				}
			}
		}
		return true
	})
	return closures, addrs
}

func clearPostMapContainerConstSlotOnExact(
	paths *pathTable,
	scope *funcScopeInfo,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	container guardPath,
	constIdx int,
	allElemsNonNil map[pathID]bool,
	knownSliceLen map[pathID]int,
	constInitElems map[pathID]uint64,
) {
	if len(allElemsNonNil) == 0 && len(constInitElems) == 0 {
		return
	}
	exact, mayAlias := expandSliceStorageAliases(paths, preEq, sliceBases, container, false)
	for _, ec := range exact {
		cid := paths.intern(ec)
		if cid == 0 {
			continue
		}
		mask := constInitElems[cid]
		if allElemsNonNil[cid] && constInitElems != nil {
			kl := 0
			if knownSliceLen != nil {
				if n, ok := knownSliceLen[cid]; ok {
					kl = n + 1
				}
			}
			if n, hasN := constContainerLen(ec, kl); hasN {
				if fullMask, mok := fullConstIndexMask(n); mok {
					mask |= fullMask
				}
			}
		}
		delete(allElemsNonNil, cid)
		if constInitElems != nil {
			if constIdx >= 0 && constIdx < maxZeroIndexedElems {
				mask &^= uint64(1) << uint(constIdx)
			}
			if mask == 0 {
				delete(constInitElems, cid)
			} else {
				constInitElems[cid] = mask
			}
		}
	}
	var fields []*types.Var
	for _, c := range append(exact, mayAlias...) {
		if len(c.segs) > 0 && c.segs[len(c.segs)-1].kind == segField &&
			!isNonAliasingValueStructPath(scope, c, len(c.segs)) {
			if fld := c.segs[len(c.segs)-1].field; fld != nil && !slices.Contains(fields, fld) {
				fields = append(fields, fld)
			}
		}
	}
	shouldClear := func(gp guardPath) bool {
		if containsGuardPath(exact, gp) {
			return false
		}
		for _, c := range mayAlias {
			if gp.hasPrefix(c) {
				return true
			}
		}
		return len(fields) > 0 && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			slices.Contains(fields, gp.segs[len(gp.segs)-1].field) &&
			!isNonAliasingValueStructPath(scope, gp, len(gp.segs))
	}
	for id := range allElemsNonNil {
		if shouldClear(paths.get(id)) {
			delete(allElemsNonNil, id)
		}
	}
	for id := range constInitElems {
		if shouldClear(paths.get(id)) {
			delete(constInitElems, id)
		}
	}
}

func clearPostMapContainerAllElemsNonNil(
	paths *pathTable,
	scope *funcScopeInfo,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	container guardPath,
	allElemsNonNil map[pathID]bool,
	constInitElems map[pathID]uint64,
) {
	if len(allElemsNonNil) == 0 && len(constInitElems) == 0 {
		return
	}
	exact, mayAlias := expandSliceStorageAliases(paths, preEq, sliceBases, container, false)
	containers := append(exact, mayAlias...)
	var fields []*types.Var
	for _, c := range containers {
		if len(c.segs) > 0 && c.segs[len(c.segs)-1].kind == segField &&
			!isNonAliasingValueStructPath(scope, c, len(c.segs)) {
			if fld := c.segs[len(c.segs)-1].field; fld != nil && !slices.Contains(fields, fld) {
				fields = append(fields, fld)
			}
		}
	}
	shouldClear := func(gp guardPath) bool {
		for _, c := range containers {
			if gp.hasPrefix(c) {
				return true
			}
		}
		return len(fields) > 0 && len(gp.segs) > 0 && gp.segs[len(gp.segs)-1].kind == segField &&
			slices.Contains(fields, gp.segs[len(gp.segs)-1].field) &&
			!isNonAliasingValueStructPath(scope, gp, len(gp.segs))
	}
	for id := range allElemsNonNil {
		if shouldClear(paths.get(id)) {
			delete(allElemsNonNil, id)
		}
	}
	for id := range constInitElems {
		if shouldClear(paths.get(id)) {
			delete(constInitElems, id)
		}
	}
}

func (c *postUseCollector) isRangeSourceAllElemsNonNil(
	rangeX ast.Expr,
	eq eqPartition,
	preNonNil map[pathID]bool,
	allElemsNonNil map[pathID]bool,
	knownSliceLen map[pathID]int,
	constInitElems map[pathID]uint64,
	knownNilPaths map[pathID]bool,
) bool {
	if rangeX == nil {
		return false
	}
	env := postContainerElemsEnv(c.ctx.pkg.TypesInfo, c.ctx.paths, eq, preNonNil, allElemsNonNil, knownSliceLen, constInitElems, knownNilPaths, c.ctx.pkgNonNilVars)
	return evalContainerElemsExpr(env, rangeX, nil).hasAllElemsNonNil()
}

func (c *postUseCollector) applyRangeHeaderInvalidation(rs *ast.RangeStmt, state *postFlowState, valAllNonNil bool) {
	info := c.ctx.pkg.TypesInfo
	scope := c.curScope
	origEq := state.eqAliases.clone()
	origSliceBases := maps.Clone(state.sliceBases)
	for _, l := range []ast.Expr{rs.Key, rs.Value} {
		if l == nil {
			continue
		}
		rhsNonNil := valAllNonNil && l == rs.Value
		preEq := state.eqAliases.clone()
		preSliceBases := maps.Clone(state.sliceBases)
		if lp, st := decomposePath(info, l); st == pathOK && isTrackedContainerBaseType(lp.typ) {
			removeSliceBaseInMap(state.sliceBases, c.ctx.paths.intern(lp))
			delete(state.sliceBases, c.ctx.paths.intern(lp))
		} else if lp, st := decomposePath(info, l); st == pathOK && isStructType(lp.typ) && len(state.sliceBases) > 0 {
			for sid := range state.sliceBases {
				if c.ctx.paths.get(sid).hasPrefix(lp) {
					removeSliceBaseInMap(state.sliceBases, sid)
					delete(state.sliceBases, sid)
				}
			}
		}
		killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, nil, rhsNonNil, state.nonNilPaths)
		killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, nil, rhsNonNil, state.indepNonNil)
		killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, nil, false, state.knownNilPaths)
		killAllElemsNonNilForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, nil, nil, nil, state.allElemsNonNil, state.knownSliceLen, state.constInitElems)
		killBoolNilLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, nil, state.boolNilLinks)
		killErrLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, nil, state.errLinks)
		killEqPartitionForAssignLHS(info, scope, c.ctx.paths, l, nil, &state.eqAliases, preSliceBases)
		for i := range state.aliases {
			a := &state.aliases[i]
			if a.stopped {
				if a.isLiveStoppedForJoin() {
					if lhsInvalidatesPath(info, l, a.path) {
						a.reassignedRaw = !rhsNonNil || !exprMatchesPath(info, l, a.path)
						if a.reassignedRaw {
							a.invalidated = true
						}
					} else if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, nil, rhsNonNil, a.path) {
						a.reassignedRaw = true
						a.invalidated = true
					}
				}
				continue
			}
			if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, nil, rhsNonNil, a.path) {
				a.invalidated = true
			}
			for j, pref := range a.prefixes {
				if a.prefixSafe[j] && assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, nil, rhsNonNil, pref) {
					a.prefixSafe[j] = false
				}
			}
		}
	}
	if bindings := collectRangeValueSliceBaseBindings(info, c.ctx.paths, origEq, origSliceBases, rs); len(bindings) > 0 {
		if state.sliceBases == nil {
			state.sliceBases = make(map[pathID][]pathID, len(bindings))
		}
		for dstID, bases := range bindings {
			if kept := removePathID(bases, dstID); len(kept) > 0 {
				state.sliceBases[dstID] = unionSortedPathIDs(state.sliceBases[dstID], kept)
			}
		}
	}
}

func killNonNilPathsForAssignLHSWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhs, rhsExpr ast.Expr,
	rhsNonNil bool,
	nonNilPaths map[pathID]bool,
) {
	if nonNilPaths == nil {
		return
	}
	var writeTargets []guardPath
	if lp, st := decomposePath(info, lhs); st == pathOK {
		writeTargets = expandStorageWriteTargets(paths, preEq, lp)
	}
	for id := range nonNilPaths {
		gp := paths.get(id)
		if rhsNonNil && (exprMatchesPath(info, lhs, gp) || containsGuardPath(writeTargets, gp)) {
			continue
		}
		if lhsOrWriteTargetsInvalidateForAssign(info, lhs, rhsExpr, writeTargets, gp) ||
			assignLHSMayInvalidateTargetWithEq(info, scope, paths, preEq, sliceBases, lhs, rhsExpr, rhsNonNil, gp) {
			delete(nonNilPaths, id)
		}
	}
}

func (c *postUseCollector) applyNodeInvalidationToState(
	node ast.Node,
	state *postFlowState,
	includeDeferCalls bool,
	isClosureBody bool,
	visited map[*ast.FuncLit]bool,
	skipErrorsAs map[*ast.CallExpr]bool,
) {
	if node == nil {
		return
	}
	info := c.ctx.pkg.TypesInfo
	scope := c.curScope
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt:
			if x.Call == nil {
				return false
			}
			if includeDeferCalls {
				c.applyCallInvalidation(x.Call, state, visited, skipErrorsAs)
				return false
			}
			// Enclosing-function defer runs at function exit; only nested calls in args run now.
			for _, arg := range x.Call.Args {
				c.applyNodeInvalidationToState(arg, state, false, false, visited, nil)
			}
			return false
		case *ast.AssignStmt:
			isDirect := (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs)
			preEq := state.eqAliases.clone()
			preSliceBases := maps.Clone(state.sliceBases)
			for i, l := range x.Lhs {
				var rhsExpr ast.Expr
				if isDirect {
					rhsExpr = x.Rhs[i]
				}
				rhsNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
				if isDirect && isEscapingAssignLHS(l) {
					c.applyStorageEscapeInvalidationVisited(rhsExpr, state, visited)
				}
				var prevAllElems bool
				var prevConstMask uint64
				var prevKnownLen int
				var hasPrevKnownLen bool
				var lhsDecomp guardPath
				var hasLHSDecomp bool
				if isDirect && rhsExpr != nil {
					if lp, st := decomposePath(info, l); st == pathOK && lp.depth <= maxTrackedPathDepth {
						id := c.ctx.paths.intern(lp)
						lhsDecomp = lp
						hasLHSDecomp = true
						prevAllElems = state.allElemsNonNil[id]
						prevConstMask = state.constInitElems[id]
						prevKnownLen, hasPrevKnownLen = state.knownSliceLen[id]
					}
				}
				killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, rhsExpr, isDirect && rhsNonNil, state.nonNilPaths)
				killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, rhsExpr, isDirect && rhsNonNil, state.indepNonNil)
				killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, rhsExpr, false, state.knownNilPaths)
				killAllElemsNonNilForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, rhsExpr, nil, nil, state.allElemsNonNil, state.knownSliceLen, state.constInitElems)
				if hasLHSDecomp && (prevAllElems || prevConstMask != 0) {
					id := c.ctx.paths.intern(lhsDecomp)
					seededMask := prevConstMask
					if prevAllElems && hasPrevKnownLen {
						if full, ok := fullConstIndexMask(prevKnownLen); ok {
							seededMask |= full
						}
					}
					synElemNonNil := func(elemType types.Type, valExpr ast.Expr) bool {
						if isElidedPtrCompositeLit(elemType, valExpr) || guaranteedNonNilOrigin(info, valExpr) != "" {
							return true
						}
						if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, valExpr)); st == pathOK && gp.depth == 0 && c.ctx.pkgNonNilVars[gp.root] != "" {
							return true
						}
						return false
					}
					synEnv := containerElemsEnv{
						info:             info,
						paths:            c.ctx.paths,
						isElemHardNonNil: synElemNonNil,
						isElemSoftNonNil: synElemNonNil,
						lookupAllElemsHard: func(qid pathID) bool {
							return qid == id && prevAllElems
						},
						lookupAllElemsSoft: func(qid pathID) bool {
							return qid == id && prevAllElems
						},
						lookupKnownLen: func(pathID) int { return 0 },
						lookupConstMasks: func(qid pathID) (uint64, uint64, uint64) {
							if qid == id {
								return seededMask, seededMask, 0
							}
							return 0, 0, 0
						},
					}
					ci := evalContainerElemsExpr(synEnv, rhsExpr, lhsDecomp.typ)
					if prevAllElems && ci.hasAllElemsNonNil() && state.allElemsNonNil != nil {
						state.allElemsNonNil[id] = true
					}
					if kept := seededMask & (ci.initConstIndices | ci.softInitConstIndices); kept != 0 && state.constInitElems != nil {
						state.constInitElems[id] = kept
					}
				}
				killBoolNilLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, rhsExpr, state.boolNilLinks)
				killErrLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, rhsExpr, state.errLinks)
				killEqPartitionForAssignLHS(info, scope, c.ctx.paths, l, rhsExpr, &state.eqAliases, preSliceBases)
				if isDirect {
					if sb := evalSliceBasesForRHS(info, c.ctx.paths, preEq, preSliceBases, rhsExpr); len(sb) > 0 {
						if lp, st := decomposePath(info, l); st == pathOK {
							id := c.ctx.paths.intern(lp)
							if kept := removePathID(sb, id); len(kept) > 0 {
								if state.sliceBases == nil {
									state.sliceBases = make(map[pathID][]pathID)
								}
								state.sliceBases[id] = unionSortedPathIDs(state.sliceBases[id], kept)
							}
						}
					}
				}
				for k := range state.aliases {
					a := &state.aliases[k]
					if a.stopped && !a.isLiveStoppedForJoin() {
						continue
					}
					if isClosureBody && isDirect && rhsNonNil && exprMatchesPath(info, l, a.path) {
						continue
					}
					if a.stopped {
						if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, rhsExpr, rhsNonNil, a.path) {
							a.reassignedRaw = true
							a.invalidated = true
						}
						continue
					}
					if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, rhsExpr, rhsNonNil, a.path) {
						a.invalidated = true
					}
					for j, pref := range a.prefixes {
						if a.prefixSafe[j] && assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, l, rhsExpr, rhsNonNil, pref) {
							a.prefixSafe[j] = false
						}
					}
				}
			}
		case *ast.IncDecStmt:
			preEq := state.eqAliases.clone()
			preSliceBases := maps.Clone(state.sliceBases)
			killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, x.X, nil, false, state.nonNilPaths)
			killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, x.X, nil, false, state.indepNonNil)
			killNonNilPathsForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, x.X, nil, false, state.knownNilPaths)
			killAllElemsNonNilForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, x.X, nil, nil, nil, state.allElemsNonNil, state.knownSliceLen, state.constInitElems)
			killBoolNilLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, x.X, nil, state.boolNilLinks)
			killErrLinksForAssignLHSWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, x.X, nil, state.errLinks)
			killEqPartitionForAssignLHS(info, scope, c.ctx.paths, x.X, nil, &state.eqAliases, preSliceBases)
			for k := range state.aliases {
				a := &state.aliases[k]
				if a.stopped && !a.isLiveStoppedForJoin() {
					continue
				}
				if a.stopped {
					if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, x.X, nil, false, a.path) {
						a.reassignedRaw = true
						a.invalidated = true
					}
					continue
				}
				if assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, x.X, nil, false, a.path) {
					a.invalidated = true
				}
				for j, pref := range a.prefixes {
					if a.prefixSafe[j] && assignLHSMayInvalidateTargetWithEq(info, scope, c.ctx.paths, preEq, preSliceBases, x.X, nil, false, pref) {
						a.prefixSafe[j] = false
					}
				}
			}
		case *ast.RangeStmt:
			if isChanOrFuncRange(info, x) {
				c.demotePostStateForNonTargetingOp(state)
			}
			c.applyRangeHeaderInvalidation(x, state, false)
		case *ast.CallExpr:
			c.applyCallInvalidation(x, state, visited, skipErrorsAs)
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					c.applyStorageEscapeInvalidationVisited(kv.Value, state, visited)
				} else {
					c.applyStorageEscapeInvalidationVisited(elt, state, visited)
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				c.demotePostStateForNonTargetingOp(state)
			}
		case *ast.SendStmt:
			c.applyStorageEscapeInvalidationVisited(x.Value, state, visited)
			c.demotePostStateForNonTargetingOp(state)
		}
		return true
	})
}

func (c *postUseCollector) markPostStateImpliedNonNilAliases(impliedNonNil map[pathID]bool, state *postFlowState) {
	for i := range state.aliases {
		a := &state.aliases[i]
		if a.stopped {
			if a.isLiveStoppedForJoin() && impliedNonNil[c.ctx.paths.intern(a.path)] {
				a.reassignedRaw = false
			}
			continue
		}
		for j, pref := range a.prefixes {
			if !a.prefixSafe[j] && impliedNonNil[c.ctx.paths.intern(pref)] {
				a.prefixSafe[j] = true
			}
		}
		if impliedNonNil[c.ctx.paths.intern(a.path)] {
			a.stopped = true
			a.stopReason = aliasStoppedByGuard
			a.reassignedRaw = false
		}
	}
}

func (c *postUseCollector) applyTestifyRequirePostCallState(expr ast.Expr, state *postFlowState) {
	applyTestifyRequireToMapState(
		c.ctx, state.mapRef(c.curScope), expr,
		func(implied map[pathID]bool) { c.markPostStateImpliedNonNilAliases(implied, state) },
		func(arg ast.Expr, condTrue bool) { c.applyCondToState(c.ctx.pkg.TypesInfo, arg, condTrue, state) },
	)
}

func stateHasSkippedDiagnosticReason(state *postFlowState) bool {
	if state == nil {
		return false
	}
	for _, a := range state.aliases {
		if !a.stopped {
			continue
		}
		switch a.stopReason {
		case aliasStoppedByGuard, aliasStoppedByReassign, aliasStoppedByUnguardedSibling:
			return true
		}
	}
	return false
}

func stateCanContinueEnclosing(state *postFlowState) bool {
	if state == nil {
		return false
	}
	if !state.allStopped() || stateHasSkippedDiagnosticReason(state) {
		return true
	}
	for _, a := range state.aliases {
		if a.isLiveStoppedForJoin() && a.reassignedRaw {
			return true
		}
	}
	return false
}

func collectTrailingDerivedAliases(info *types.Info, stmts []ast.Stmt, initial []guardPath) []guardPath {
	cur := slices.Clone(initial)
	var walk func(list []ast.Stmt)
	walk = func(list []ast.Stmt) {
		for _, stmt := range list {
			switch s := stmt.(type) {
			case *ast.AssignStmt:
				if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && (len(s.Lhs) == len(s.Rhs) || (len(s.Lhs) == 2 && len(s.Rhs) == 1)) {
					cur = appendUniquePaths(cur, deriveCopyAliasesForAssign(info, s.Lhs, s.Rhs, cur))
				}
			case *ast.DeclStmt:
				cur = addDeclCopyAliases(info, s, cur)
			case *ast.BlockStmt:
				walk(s.List)
			case *ast.IfStmt:
				if assign, ok := s.Init.(*ast.AssignStmt); ok && (assign.Tok == token.ASSIGN || assign.Tok == token.DEFINE) && (len(assign.Lhs) == len(assign.Rhs) || (len(assign.Lhs) == 2 && len(assign.Rhs) == 1)) {
					cur = appendUniquePaths(cur, deriveCopyAliasesForAssign(info, assign.Lhs, assign.Rhs, cur))
				}
				if s.Body != nil {
					walk(s.Body.List)
				}
				if s.Else != nil {
					walk([]ast.Stmt{s.Else})
				}
			}
		}
	}
	walk(stmts)
	return cur
}

type escapingBranchTargets struct {
	breaks    []string // "" means unlabeled
	continues []string // "" means unlabeled
	gotos     []string
}

func collectEscapingBranchTargets(stmts []ast.Stmt) escapingBranchTargets {
	return collectEscapingBranchTargetsExcluding(stmts, nil)
}

func collectEscapingBranchTargetsExcluding(stmts []ast.Stmt, exclude ast.Node) escapingBranchTargets {
	var out escapingBranchTargets
	addUnique := func(dst *[]string, lbl string) {
		if !slices.Contains(*dst, lbl) {
			*dst = append(*dst, lbl)
		}
	}
	var walk func(n ast.Node, breakDepth, contDepth int, localLabels map[string]bool)
	walk = func(n ast.Node, breakDepth, contDepth int, localLabels map[string]bool) {
		if n == nil || (exclude != nil && n == exclude) {
			return
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return
		case *ast.BlockStmt:
			for _, st := range x.List {
				walk(st, breakDepth, contDepth, localLabels)
			}
		case *ast.IfStmt:
			walk(x.Body, breakDepth, contDepth, localLabels)
			walk(x.Else, breakDepth, contDepth, localLabels)
		case *ast.ForStmt:
			walk(x.Body, breakDepth+1, contDepth+1, localLabels)
		case *ast.RangeStmt:
			walk(x.Body, breakDepth+1, contDepth+1, localLabels)
		case *ast.SwitchStmt:
			walk(x.Body, breakDepth+1, contDepth, localLabels)
		case *ast.TypeSwitchStmt:
			walk(x.Body, breakDepth+1, contDepth, localLabels)
		case *ast.SelectStmt:
			walk(x.Body, breakDepth+1, contDepth, localLabels)
		case *ast.CaseClause:
			for _, st := range x.Body {
				walk(st, breakDepth, contDepth, localLabels)
			}
		case *ast.CommClause:
			for _, st := range x.Body {
				walk(st, breakDepth, contDepth, localLabels)
			}
		case *ast.LabeledStmt:
			nextLabels := localLabels
			if x.Label != nil {
				nextLabels = maps.Clone(localLabels)
				if nextLabels == nil {
					nextLabels = make(map[string]bool)
				}
				nextLabels[x.Label.Name] = true
			}
			walk(x.Stmt, breakDepth, contDepth, nextLabels)
		case *ast.BranchStmt:
			lbl := ""
			if x.Label != nil {
				lbl = x.Label.Name
			}
			switch x.Tok {
			case token.BREAK:
				if lbl == "" {
					if breakDepth == 0 {
						addUnique(&out.breaks, "")
					}
				} else if !localLabels[lbl] {
					addUnique(&out.breaks, lbl)
				}
			case token.CONTINUE:
				if lbl == "" {
					if contDepth == 0 {
						addUnique(&out.continues, "")
					}
				} else if !localLabels[lbl] {
					addUnique(&out.continues, lbl)
				}
			case token.GOTO:
				if lbl != "" {
					addUnique(&out.gotos, lbl)
				}
			}
		}
	}
	for _, st := range stmts {
		walk(st, 0, 0, nil)
	}
	return out
}

func (c *postUseCollector) recordStoppedEscapingBranches(stmts []ast.Stmt, state *postFlowState) {
	if c.inClosure || len(stmts) == 0 || !stateHasSkippedDiagnosticReason(state) {
		return
	}
	targets := collectEscapingBranchTargets(stmts)
	for _, lbl := range targets.breaks {
		if c.hasLocalBreakTarget(lbl) {
			continue
		}
		c.escapingBreaks = append(c.escapingBreaks, escapingBranch{
			label:          lbl,
			state:          state.clone(),
			originFrameIdx: c.currentFrameIdx,
		})
	}
	for _, lbl := range targets.continues {
		if c.hasLocalContinueTarget(lbl) {
			continue
		}
		c.escapingContinues = append(c.escapingContinues, escapingBranch{
			label:          lbl,
			state:          state.clone(),
			originFrameIdx: c.currentFrameIdx,
		})
	}
}

func (c *postUseCollector) hasLocalBreakTarget(lbl string) bool {
	if len(c.breakStack) == 0 {
		return false
	}
	if lbl == "" {
		return true
	}
	for i := len(c.breakStack) - 1; i >= 0; i-- {
		if c.breakStack[i].label == lbl {
			return true
		}
	}
	return false
}

func (c *postUseCollector) hasLocalContinueTarget(lbl string) bool {
	if len(c.continueStack) == 0 {
		return false
	}
	if lbl == "" {
		return true
	}
	for i := len(c.continueStack) - 1; i >= 0; i-- {
		if c.continueStack[i].label == lbl {
			return true
		}
	}
	return false
}

func resolveEnclosingBreakFrame(frames []enclosingFrame, fromIdx int, label string) int {
	if fromIdx >= len(frames) {
		fromIdx = len(frames) - 1
	}
	for i := fromIdx; i >= 0; i-- {
		switch frames[i].kind {
		case frameSwitchCase, frameSelectCase, frameLoop:
			if label == "" || frames[i].label == label {
				return i
			}
		}
	}
	return -1
}

func resolveEnclosingContinueFrame(frames []enclosingFrame, fromIdx int, label string) int {
	if fromIdx >= len(frames) {
		fromIdx = len(frames) - 1
	}
	for i := fromIdx; i >= 0; i-- {
		if frames[i].kind == frameLoop && (label == "" || frames[i].label == label) {
			return i
		}
	}
	return -1
}

func loopHasBackEdgeClosureUseAliases(info *types.Info, loop ast.Node, aliases []guardPath) bool {
	switch s := loop.(type) {
	case *ast.ForStmt:
		if s.Cond != nil && stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{&ast.ExprStmt{X: s.Cond}}, aliases) {
			return true
		}
		if s.Post != nil && stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{s.Post}, aliases) {
			return true
		}
		return s.Body != nil && stmtListHasClosureOnlyUseAliases(info, s.Body.List, aliases)
	case *ast.RangeStmt:
		if s.X != nil && !isUnevaluatedRangeExpr(info, s) && stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{&ast.ExprStmt{X: s.X}}, aliases) {
			return true
		}
		return s.Body != nil && stmtListHasClosureOnlyUseAliases(info, s.Body.List, aliases)
	}
	return false
}

func hasReachableEnclosingUse(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	trailing []ast.Stmt,
	initialAliases []guardPath,
) (hasDirect, hasClosure bool) {
	info := ctx.pkg.TypesInfo
	frames := ctx.enclosingFrames
	if len(frames) == 0 {
		return false, false
	}
	aliases := collectTrailingDerivedAliases(info, trailing, initialAliases)

	type probeTask struct {
		frameIdx int
		isBreak  bool
		isCont   bool
	}
	var queue []probeTask
	visited := make(map[probeTask]bool)
	enqueue := func(t probeTask) {
		if t.frameIdx < 0 || t.frameIdx >= len(frames) || visited[t] {
			return
		}
		visited[t] = true
		queue = append(queue, t)
	}

	if !stmtListExitsEarly(info, trailing) {
		enqueue(probeTask{frameIdx: len(frames) - 1})
	}
	branches := collectEscapingBranchTargets(trailing)
	for _, lbl := range branches.breaks {
		if idx := resolveEnclosingBreakFrame(frames, len(frames)-1, lbl); idx >= 0 {
			enqueue(probeTask{frameIdx: idx, isBreak: true})
		}
	}
	for _, lbl := range branches.continues {
		if idx := resolveEnclosingContinueFrame(frames, len(frames)-1, lbl); idx >= 0 {
			enqueue(probeTask{frameIdx: idx, isCont: true})
		}
	}

	checkStmts := func(stmts []ast.Stmt, originIdx int) {
		aliases = collectTrailingDerivedAliases(info, stmts, aliases)
		if !hasDirect && stmtListHasUseAliases(info, stmts, aliases, nil) {
			hasDirect = true
		}
		if !hasDirect && !hasClosure && stmtListHasClosureOnlyUseAliases(info, stmts, aliases) {
			hasClosure = true
		}
		brs := collectEscapingBranchTargets(stmts)
		for _, lbl := range brs.breaks {
			if idx := resolveEnclosingBreakFrame(frames, originIdx, lbl); idx >= 0 {
				enqueue(probeTask{frameIdx: idx, isBreak: true})
			}
		}
		for _, lbl := range brs.continues {
			if idx := resolveEnclosingContinueFrame(frames, originIdx, lbl); idx >= 0 {
				enqueue(probeTask{frameIdx: idx, isCont: true})
			}
		}
	}

	for len(queue) > 0 && !hasDirect {
		task := queue[0]
		queue = queue[1:]
		f := frames[task.frameIdx]
		if task.isBreak {
			enqueue(probeTask{frameIdx: task.frameIdx - 1})
			continue
		}
		if task.isCont || f.kind == frameLoop {
			if loopHasBackEdgeUseAliases(info, f.loopNode, guardStmt, aliases) {
				hasDirect = true
				break
			}
			if !hasClosure && loopHasBackEdgeClosureUseAliases(info, f.loopNode, aliases) {
				hasClosure = true
			}
			// A conditioned ForStmt or RangeStmt can exit normally after the back-edge.
			canExitLoop := true
			if fs, ok := f.loopNode.(*ast.ForStmt); ok {
				if fs.Cond == nil {
					canExitLoop = false
				} else if val, isConst := boolConstValue(info, fs.Cond); isConst && val {
					canExitLoop = false
				}
			}
			if canExitLoop {
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
			}
			continue
		}
		switch f.kind {
		case frameTrailing:
			checkStmts(f.stmts, task.frameIdx-1)
			if !stmtListExitsEarly(info, f.stmts) {
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
			}
		case frameIfBranch, frameSwitchCase, frameSelectCase:
			enqueue(probeTask{frameIdx: task.frameIdx - 1})
		case frameFallthrough:
			for idx := f.caseIdx; idx < len(f.caseClauses); idx++ {
				cc, ok := f.caseClauses[idx].(*ast.CaseClause)
				if !ok {
					break
				}
				checkStmts(cc.Body, task.frameIdx-1)
				if stmtListExitsEarly(info, cc.Body) {
					break
				}
				if caseClauseEndsWithFallthrough(cc.Body) && idx+1 < len(f.caseClauses) {
					continue
				}
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
				break
			}
		}
	}
	return hasDirect, !hasDirect && hasClosure
}

func (c *postUseCollector) collectStmtListAtFrame(stmts []ast.Stmt, dominates bool, state *postFlowState, frameIdx int) bool {
	saved := c.currentFrameIdx
	c.currentFrameIdx = frameIdx
	res := c.collectStmtList(stmts, dominates, state)
	c.currentFrameIdx = saved
	return res
}

func (c *postUseCollector) propagateEnclosingFrames(guardStmt *ast.IfStmt, trailing []ast.Stmt, state *postFlowState) {
	info := c.ctx.pkg.TypesInfo
	frames := c.ctx.enclosingFrames
	fallthroughStates := make([][]*postFlowState, len(frames))
	breakStates := make([][]*postFlowState, len(frames))
	continueStates := make([][]*postFlowState, len(frames))

	drainEscaping := func(maxBreakIdx, maxContIdx int) {
		for _, br := range c.escapingBreaks {
			if idx := resolveEnclosingBreakFrame(frames, br.originFrameIdx, br.label); idx >= 0 && idx <= maxBreakIdx && stateCanContinueEnclosing(br.state) {
				breakStates[idx] = append(breakStates[idx], br.state)
			}
		}
		c.escapingBreaks = nil
		for _, ct := range c.escapingContinues {
			if idx := resolveEnclosingContinueFrame(frames, ct.originFrameIdx, ct.label); idx >= 0 && idx <= maxContIdx && stateCanContinueEnclosing(ct.state) {
				continueStates[idx] = append(continueStates[idx], ct.state)
			}
		}
		c.escapingContinues = nil
	}

	if stateCanContinueEnclosing(state) && !stmtListExitsEarly(info, trailing) {
		fallthroughStates[len(frames)-1] = append(fallthroughStates[len(frames)-1], state.clone())
	}
	drainEscaping(len(frames)-1, len(frames)-1)

	// Walk enclosing frames strictly from innermost to outermost so every
	// post-guard path arriving at the same continuation frame (fallthrough,
	// escaping break, or escaping continue) is joined via joinPostFlowStates
	// before walking that frame's statements or propagating outward.
	for frameIdx := len(frames) - 1; frameIdx >= 0; frameIdx-- {
		f := frames[frameIdx]
		switch f.kind {
		case frameTrailing:
			if len(fallthroughStates[frameIdx]) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, fallthroughStates[frameIdx])
			c.collectStmtListAtFrame(f.stmts, false, merged, frameIdx-1)
			drainEscaping(frameIdx-1, frameIdx-1)
			if frameIdx > 0 && stateCanContinueEnclosing(merged) && !stmtListExitsEarly(info, f.stmts) {
				fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
			}

		case frameIfBranch:
			if len(fallthroughStates[frameIdx]) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, fallthroughStates[frameIdx])
			siblings := evalOtherIfExits(c.ctx, f, guardStmt)
			c.mergeStateWithSiblingFacts(merged, siblings)
			if frameIdx > 0 && stateCanContinueEnclosing(merged) {
				fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
			}

		case frameSwitchCase:
			incoming := slices.Concat(fallthroughStates[frameIdx], breakStates[frameIdx])
			if len(incoming) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, incoming)
			siblings := evalOtherSwitchExits(c.ctx, f, guardStmt)
			c.mergeStateWithSiblingFacts(merged, siblings)
			if frameIdx > 0 && stateCanContinueEnclosing(merged) {
				fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
			}

		case frameSelectCase:
			incoming := slices.Concat(fallthroughStates[frameIdx], breakStates[frameIdx])
			if len(incoming) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, incoming)
			siblings := evalOtherSelectExits(c.ctx, f, guardStmt)
			c.mergeStateWithSiblingFacts(merged, siblings)
			if frameIdx > 0 && stateCanContinueEnclosing(merged) {
				fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
			}

		case frameFallthrough:
			if len(fallthroughStates[frameIdx]) == 0 {
				continue
			}
			merged := joinPostFlowStates(c.ctx.paths, fallthroughStates[frameIdx])
			for idx := f.caseIdx; idx < len(f.caseClauses); idx++ {
				cc, ok := f.caseClauses[idx].(*ast.CaseClause)
				if !ok {
					break
				}
				directEntry := evalFallthroughDirectEntry(f, idx)
				c.mergeStateWithSiblingFacts(merged, []map[pathID]ptrFacts{directEntry})
				c.collectStmtListAtFrame(cc.Body, false, merged, frameIdx-1)
				drainEscaping(frameIdx-1, frameIdx-1)
				if !stateCanContinueEnclosing(merged) || stmtListExitsEarly(info, cc.Body) {
					break
				}
				if caseClauseEndsWithFallthrough(cc.Body) && idx+1 < len(f.caseClauses) {
					continue
				}
				if frameIdx > 0 {
					fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], merged)
				}
				break
			}

		case frameLoop:
			// Phase A: join all back-edge paths (fallthrough + continue) and walk
			// the loop back-edge once before processing breaks out of this loop.
			backEdges := slices.Concat(fallthroughStates[frameIdx], continueStates[frameIdx])
			if len(backEdges) > 0 {
				backState := joinPostFlowStates(c.ctx.paths, backEdges)
				if exitState := c.propagateLoopBackEdge(guardStmt, backState, frameIdx); exitState != nil && frameIdx > 0 {
					fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], exitState)
				}
				// Allow breaks discovered on the back-edge to join into breakStates[frameIdx];
				// continues to frameIdx are dropped since this loop's back-edge already ran.
				drainEscaping(frameIdx, frameIdx-1)
			}
			// Phase B: join all break paths targeting this loop (including any
			// emitted during Phase A's back-edge walk) before forwarding outward.
			if len(breakStates[frameIdx]) > 0 {
				breakState := joinPostFlowStates(c.ctx.paths, breakStates[frameIdx])
				siblings := evalOtherLoopBreakExits(c.ctx, f, guardStmt)
				c.mergeStateWithSiblingFacts(breakState, siblings)
				if frameIdx > 0 && stateCanContinueEnclosing(breakState) {
					fallthroughStates[frameIdx-1] = append(fallthroughStates[frameIdx-1], breakState)
				}
			}
		}
	}
}

func loopHasGotoTargetLabel(loop ast.Node, scope *funcScopeInfo) bool {
	if loop == nil || scope == nil || !scope.hasGoto {
		return false
	}
	found := false
	ast.Inspect(loop, func(n ast.Node) bool {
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
	return found
}

func (c *postUseCollector) propagateLoopBackEdge(
	guardStmt *ast.IfStmt,
	state *postFlowState,
	frameIdx int,
) *postFlowState {
	f := c.ctx.enclosingFrames[frameIdx]
	if c.curScope != nil && c.curScope.hasGoto && loopHasGotoTargetLabel(f.loopNode, c.curScope) {
		c.sawUntrackedControlFlow = true
		return nil
	}

	info := c.ctx.pkg.TypesInfo
	otherPrePost, otherPostPost, otherBreaks := evalOtherLoopBackEdges(c.ctx, f, guardStmt)

	savedBackEdge := c.inLoopBackEdge
	savedStop := c.stopAtStmt
	defer func() {
		c.inLoopBackEdge = savedBackEdge
		c.stopAtStmt = savedStop
	}()

	var postLoopExit *postFlowState
	switch s := f.loopNode.(type) {
	case *ast.ForStmt:
		if s.Post != nil {
			c.mergeStateWithSiblingFacts(state, otherPrePost)
			c.inLoopBackEdge = true
			if state.allStopped() {
				c.recordSkippedUseReason([]ast.Stmt{s.Post}, state)
			} else {
				c.collectStmt(s.Post, false, state)
			}
			c.inLoopBackEdge = savedBackEdge
			if !stateCanContinueEnclosing(state) {
				return nil
			}
		}

		headerSiblings := make([]map[pathID]ptrFacts, 0, 1+len(otherPostPost))
		headerSiblings = append(headerSiblings, f.preLoopFacts)
		headerSiblings = append(headerSiblings, otherPostPost...)
		c.mergeStateWithSiblingFacts(state, headerSiblings)

		c.inLoopBackEdge = true
		var condTrueState, condFalseState *postFlowState
		if s.Cond != nil {
			if c.shouldStopCollecting(false, state) {
				c.recordSkippedExprUseReason(s.Cond, state)
				condTrueState = state.clone()
				condFalseState = state.clone()
			} else {
				condTrueState, condFalseState = c.evalPostCond(state, s.Cond, true, false, true)
			}
		} else {
			condTrueState = state.clone()
			condFalseState = state.clone()
		}

		alwaysEnters := s.Cond == nil
		if !alwaysEnters {
			if val, isConst := boolConstValue(info, s.Cond); isConst && val {
				alwaysEnters = true
			}
		}
		if !alwaysEnters && stateCanContinueEnclosing(condFalseState) {
			exitState := condFalseState.clone()
			c.mergeStateWithSiblingFacts(exitState, otherBreaks)
			if stateCanContinueEnclosing(exitState) {
				postLoopExit = exitState
			}
		}

		if s.Body != nil && stateCanContinueEnclosing(condTrueState) {
			c.stopAtStmt = guardStmt
			c.collectStmtListAtFrame(s.Body.List, false, condTrueState, frameIdx)
		}

	case *ast.RangeStmt:
		// Post-loop exit after finishing range iterations.
		exitState := state.clone()
		exitSiblings := make([]map[pathID]ptrFacts, 0, 1+len(otherPostPost)+len(otherBreaks))
		exitSiblings = append(exitSiblings, f.preLoopFacts)
		exitSiblings = append(exitSiblings, otherPostPost...)
		exitSiblings = append(exitSiblings, otherBreaks...)
		c.mergeStateWithSiblingFacts(exitState, exitSiblings)
		if isChanOrFuncRange(info, s) {
			c.demotePostStateForNonTargetingOp(exitState)
			c.demotePostStateForNonTargetingOp(state)
		}
		if stateCanContinueEnclosing(exitState) {
			postLoopExit = exitState
		}

		rangeValAllNonNil := c.isRangeSourceAllElemsNonNil(s.X, state.eqAliases, state.nonNilPaths, state.allElemsNonNil, state.knownSliceLen, state.constInitElems, state.knownNilPaths)
		c.applyRangeHeaderInvalidation(s, state, rangeValAllNonNil)
		for _, l := range []ast.Expr{s.Key, s.Value} {
			if l == nil {
				continue
			}
			rhsNonNil := rangeValAllNonNil && l == s.Value
			for i := range state.aliases {
				a := &state.aliases[i]
				if a.stopped && !a.isLiveStoppedForJoin() {
					continue
				}
				if lhsInvalidatesPath(info, l, a.path) {
					rawWrite := !rhsNonNil || !exprMatchesPath(info, l, a.path)
					if !a.stopped {
						a.stopped = true
						a.stopReason = aliasStoppedByReassign
					}
					a.reassignedRaw = rawWrite
				}
			}
		}
		if rangeValAllNonNil && s.Value != nil {
			if vp, st := resolveGuardPath(info, s.Value); st == pathOK {
				vid := c.ctx.paths.intern(vp)
				state.nonNilPaths[vid] = true
				state.indepNonNil[vid] = true
				delete(state.knownNilPaths, vid)
			}
		}

		rangeIter0 := buildRangeIter0BodyFacts(c.ctx, s, f.preLoopFacts)
		bodySiblings := make([]map[pathID]ptrFacts, 0, 1+len(otherPostPost))
		bodySiblings = append(bodySiblings, rangeIter0)
		bodySiblings = append(bodySiblings, otherPostPost...)
		c.mergeStateWithSiblingFacts(state, bodySiblings)

		c.inLoopBackEdge = true
		c.stopAtStmt = guardStmt
		if s.Key != nil {
			if state.allStopped() {
				c.recordSkippedExprUseReason(s.Key, state)
			} else {
				c.collectExpr(s.Key, true, false, state, false)
			}
		}
		if s.Body != nil && stateCanContinueEnclosing(state) {
			c.collectStmtListAtFrame(s.Body.List, false, state, frameIdx)
		}
	}
	return postLoopExit
}

func (c *postUseCollector) mergeStateWithSiblingFacts(state *postFlowState, siblingEdges []map[pathID]ptrFacts) {
	if state == nil || len(siblingEdges) == 0 {
		return
	}
	ctx := c.ctx
	for _, sf := range siblingEdges {
		for i := range state.aliases {
			a := &state.aliases[i]
			if a.stopped {
				continue
			}
			if !isPathGuaranteedSafe(ctx, a.path, sf) {
				a.stopped = true
				a.stopReason = aliasStoppedByUnguardedSibling
				continue
			}
			for j, pref := range a.prefixes {
				if a.prefixSafe[j] && !isPathGuaranteedSafe(ctx, pref, sf) {
					a.prefixSafe[j] = false
				}
			}
		}

		sfNonNil := make(map[pathID]bool, len(sf))
		sfIndep := make(map[pathID]bool, len(sf))
		sfKnownNil := make(map[pathID]bool)
		sfAllElems := make(map[pathID]bool)
		sfLocalFresh := make(map[pathID]bool)
		sfConstInit := make(map[pathID]uint64)
		var sfErrLinks map[pathID]*types.Var
		for id, pf := range sf {
			if isProvenNonNil(pf) {
				sfNonNil[id] = true
				sfIndep[id] = true
			}
			if pf.knownNil {
				sfKnownNil[id] = true
			}
			if pf.hasAllElemsNonNil() {
				sfAllElems[id] = true
			}
			if pf.localFreshContainer {
				sfLocalFresh[id] = true
			}
			if mask := pf.initConstIndices | pf.softInitConstIndices; mask != 0 {
				sfConstInit[id] = mask
			}
			if pf.fromErrVar != nil {
				if sfErrLinks == nil {
					sfErrLinks = make(map[pathID]*types.Var)
				}
				sfErrLinks[id] = pf.fromErrVar
			}
			if len(pf.closureLits) > 0 {
				state.closures[id] = unionFuncLits(state.closures[id], pf.closureLits)
			}
			if len(pf.addrTargets) > 0 {
				state.addrAliases[id] = unionPathIDs(state.addrAliases[id], pf.addrTargets)
			}
		}
		for id := range state.nonNilPaths {
			if !sfNonNil[id] && isPathGuaranteedSafe(ctx, ctx.paths.get(id), sf) {
				sfNonNil[id] = true
			}
		}
		for id := range state.indepNonNil {
			if !sfIndep[id] && isPathGuaranteedSafe(ctx, ctx.paths.get(id), sf) {
				sfIndep[id] = true
			}
		}

		sfBoolLinks := factsBoolNilLinks(ctx.paths, sf)
		state.boolNilLinks = joinBoolNilLinkMaps(ctx.paths, state.boolNilLinks, sfBoolLinks, state.nonNilPaths, sfNonNil)
		state.errLinks = joinErrLinks(state.errLinks, sfErrLinks, state.nonNilPaths, sfNonNil)
		state.nonNilPaths = intersectNonNilPaths(state.nonNilPaths, sfNonNil)
		state.indepNonNil = intersectNonNilPaths(state.indepNonNil, sfIndep)
		state.knownNilPaths = intersectNonNilPaths(state.knownNilPaths, sfKnownNil)
		sfKnownLen := knownSliceLenFromFacts(sf)
		state.constInitElems = intersectConstInitElems(ctx.paths, state.allElemsNonNil, sfAllElems, state.knownSliceLen, sfKnownLen, state.constInitElems, sfConstInit)
		state.allElemsNonNil = intersectNonNilPaths(state.allElemsNonNil, sfAllElems)
		state.localFreshContainer = intersectNonNilPaths(state.localFreshContainer, sfLocalFresh)
		state.sliceBases, state.knownSliceLen = joinContainerTrackingMaps(
			state.sliceBases, sliceBasesFromFacts(sf),
			state.knownSliceLen, sfKnownLen,
		)
		state.eqAliases = intersectEqPartitions(state.eqAliases, eqPartitionFromFacts(sf))
	}
}
