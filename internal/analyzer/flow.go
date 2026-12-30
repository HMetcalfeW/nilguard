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
// needed to interpret go/cfg blocks accurately. After prescan and CFG setup,
// funcFlow is immutable aside from its lazy type and IIFE prescan memo caches;
// all per-transfer mutable evaluation state lives in explicit evalCtx values.
type funcFlow struct {
	// Pass context, configuration, and per-function interning tables.
	pass       *analysis.Pass
	info       *types.Info
	cfg        Config
	noLint     *noLintIndex
	fileIndex  map[string]bool
	inCgoFile  bool
	paths      *pathTable
	containers *containerTable
	cMeta      *containerMeta
	nonStable  *nonStableTable
	mutVars    *pathTable
	refKeys    *holderKeyTable
	starKeys   *starWriteTable

	// Prescan AST indexes and control-flow parent metadata.
	funcDecl                       *ast.FuncDecl
	funcType                       *ast.FuncType
	isExportedFunc                 bool
	inlinedInExportedFunc          bool
	trusted                        *TrustedTypeMatcher
	hasTrackedUse                  bool
	hasPtrCompare                  bool
	isFuncLit                      bool
	suppressAllNoLint              bool
	funcSigDefs                    map[types.Object]bool
	hasNilCheck                    bitSet
	errorsAsAddrExprs              map[*ast.UnaryExpr]bool
	addrTakenObjs                  []types.Object
	addrTakenSet                   map[types.Object]bool
	addrTakenAnySet                map[types.Object]bool
	syncIIFELits                   map[*ast.FuncLit]bool
	closureWrittenSet              map[types.Object]bool
	closureMayNilSet               map[types.Object]bool
	enclosingMutatedObjs           map[types.Object]bool
	mutatedOrAddrTakenObjs         map[types.Object]bool
	pkgAndAddrTakenKnownNilTargets bitSet
	escapedProvenDemoteTargets     bitSet
	escapedBoolObjs                map[types.Object]bool
	caseToSwitch                   map[*ast.CaseClause]*ast.SwitchStmt
	caseToTypeSwitch               map[*ast.CaseClause]*ast.TypeSwitchStmt
	assignToTypeSwitch             map[ast.Stmt]*ast.TypeSwitchStmt
	taggedSwitches                 []*ast.SwitchStmt
	switchTagMutatedExpr           map[ast.Expr]bool
	switchTagEscapedTargets        map[ast.Expr]bitSet
	selectComms                    map[ast.Stmt]bool
	rangeKeyVal                    map[ast.Expr]bool
	nonPanickingRangeX             map[ast.Expr]bool
	panickingArrayPtrRangeX        map[ast.Expr]bool
	rangeOverFuncStmts             []*ast.RangeStmt
	guaranteedForStmts             map[*ast.ForStmt]bool
	guaranteedRangeStmts           map[*ast.RangeStmt]bool
	directFuncLits                 []*ast.FuncLit
	deferStmts                     []*ast.DeferStmt
	localDefs                      map[types.Object]bool
	usedVars                       map[types.Object]bool

	// Closure taint summaries and flow-insensitive holder state.
	closureMutates        map[*ast.FuncLit]bitSet
	closureErrorsAsWrites map[*ast.FuncLit]bitSet
	closureNonNilWrites   map[*ast.FuncLit]bitSet
	closureRefs           map[*ast.FuncLit]bitSet
	closureRetRefs        map[*ast.FuncLit]bitSet
	closureStarWrites     map[*ast.FuncLit]bitSet
	closureWrites         map[*ast.FuncLit]closureWriteMap
	closureReturns        map[*ast.FuncLit]holderTaint
	closureReturnAddrs    map[*ast.FuncLit]bitSet
	closureReturnAddrRefs map[*ast.FuncLit]bitSet
	closureMutWritePos    map[pathID]token.Pos
	recoverVars           map[types.Object]bool
	nonRecoverVars        map[types.Object]bool
	unsafeFuncVars        map[types.Object]bool
	hasHolderAddr         bool
	mayFlowTaint          flowState
	enclosingForChildren  *enclosingKillSummary

	// CFG loop metadata and nesting depth.
	iifeDepth       int
	preds           [][]*cfg.Block
	rpoPos          []int
	dom             []bitSet
	loopHeaders     []int32
	loopReassigned  []bitSet
	loopBodyBlocks  []bitSet
	blockRangeFuncs [][]*ast.RangeStmt
	loopPopSites    map[ast.Stmt][]loopPopSite

	// Lazy read-through memo caches (safe across repeated evalCtx passes).
	closureTypeCache      map[types.Type]bool
	addrTypeCache         map[types.Type]bool
	mutableAddrTypeCache  map[types.Type]bool
	typeCaches            *flowTypeCaches
	iifeCache             map[*ast.FuncLit]*iifeCacheEntry
	mayFlowCallTaintCache map[*ast.CallExpr]holderTaint
	mayFlowExprTaintCache map[ast.Expr]holderTaint
	rangeBodyTargetCache  map[rangeTargetCacheKey]bool
	rangeMapStaticCache   map[*ast.RangeStmt]uint8
}

type rangeTargetCacheKey struct {
	body      *ast.BlockStmt
	elemCanon string
}

// diagEmitter accumulates emitted diagnostics and inline-handled direct IIFE
// metadata during Phase 2 emission. One diagEmitter is shared across an
// enclosing function and any direct synchronous IIFEs emitted inline.
type diagEmitter struct {
	emitted           map[emittedKey]bool
	emittedPluginLine map[emittedLineKey]bool
	diags             []pendingDiagnostic
	handledIIFEs      map[*ast.FuncLit]bool
	childKillsByLit   map[*ast.FuncLit]*enclosingKillSummary
	childEntryByLit   map[*ast.FuncLit]*closureEntrySeed
}

func newDiagEmitter() *diagEmitter {
	return &diagEmitter{
		emitted:           make(map[emittedKey]bool),
		emittedPluginLine: make(map[emittedLineKey]bool),
	}
}

func (e *diagEmitter) markHandledIIFE(lit *ast.FuncLit, reachable bool) {
	if lit == nil {
		return
	}
	if e.handledIIFEs == nil {
		e.handledIIFEs = make(map[*ast.FuncLit]bool)
	}
	if reachable || !e.handledIIFEs[lit] {
		e.handledIIFEs[lit] = reachable
	}
}

func (e *diagEmitter) recordChildKills(lits []*ast.FuncLit, kills *enclosingKillSummary) {
	if kills == nil || len(lits) == 0 {
		return
	}
	if e.childKillsByLit == nil {
		e.childKillsByLit = make(map[*ast.FuncLit]*enclosingKillSummary)
	}
	for _, child := range lits {
		e.childKillsByLit[child] = kills
	}
}

func (e *diagEmitter) recordChildEntries(entries map[*ast.FuncLit]*closureEntrySeed) {
	if len(entries) == 0 {
		return
	}
	if e.childEntryByLit == nil {
		e.childEntryByLit = make(map[*ast.FuncLit]*closureEntrySeed, len(entries))
	}
	for lit, seed := range entries {
		e.childEntryByLit[lit] = seed
	}
}

// phase1aFeasibility records the converged frozen Phase 1a block and outgoing
// edge feasibility so Phase 2 NG001/NG004 forward/sibling nil-check searches
// skip dead Phase 1a branches and infeasible edges.
type phase1aFeasibility struct {
	blockReachable []bool
	edgeFeasible   [][2]bool
}

func (p *phase1aFeasibility) isBlockReachable(blk *cfg.Block) bool {
	if p == nil || blk == nil || int(blk.Index) >= len(p.blockReachable) {
		return true
	}
	return p.blockReachable[blk.Index]
}

func (p *phase1aFeasibility) isEdgeFeasible(blk *cfg.Block, succIdx int) bool {
	if p == nil || blk == nil || int(blk.Index) >= len(p.edgeFeasible) || succIdx < 0 || succIdx >= 2 {
		return true
	}
	return p.edgeFeasible[blk.Index][succIdx]
}

// evalCtx holds per-transfer / per-statement mutable evaluation state threaded
// explicitly through CFG block, statement, condition, and expression transfer
// helpers so funcFlow remains free of ambient mutable scratch fields.
type evalCtx struct {
	emit                   bool
	hardOnly               bool
	suppressPriorNilCheck  bool
	phase1Killed           *bitSet
	phase1Derefed          *bitSet
	killedPaths            *bitSet
	curBlock               *cfg.Block
	curNodeIdx             int
	curCall                *ast.CallExpr
	trackPanicDerefs       bool
	sawUnguardedDeref      bool
	recordedMut            map[types.Object]bool
	onIIFEUnrecoveredPanic func(flowState)
	emitter                *diagEmitter
	phase1a                *phase1aFeasibility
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
	addrTakenAny    map[types.Object]bool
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
		len(e.addrTakenAny) > 0 ||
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
	diags           []pendingDiagnostic
	childLits       []*ast.FuncLit
	childKills      *enclosingKillSummary
	handledIIFEs    map[*ast.FuncLit]bool
	childKillsByLit map[*ast.FuncLit]*enclosingKillSummary
	childEntryByLit map[*ast.FuncLit]*closureEntrySeed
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
	tc := typeCaches
	if tc == nil {
		tc = &flowTypeCaches{
			closure:     make(map[types.Type]bool),
			addr:        make(map[types.Type]bool),
			mutableAddr: make(map[types.Type]bool),
		}
	}
	if tc.trusted == nil {
		tc.trusted = NewTrustedTypeMatcher(cfgOpts.TrustedTypes)
	}
	return &funcFlow{
		pass:                    pass,
		info:                    info,
		cfg:                     cfgOpts,
		noLint:                  noLint,
		fileIndex:               fileIndex,
		inCgoFile:               inCgoFile,
		trusted:                 tc.trusted,
		paths:                   newPathTable(),
		containers:              newContainerTable(),
		nonStable:               newNonStableTable(),
		mutVars:                 newPathTable(),
		refKeys:                 newHolderKeyTable(),
		starKeys:                newStarWriteTable(),
		errorsAsAddrExprs:       make(map[*ast.UnaryExpr]bool),
		addrTakenSet:            make(map[types.Object]bool),
		caseToSwitch:            make(map[*ast.CaseClause]*ast.SwitchStmt),
		caseToTypeSwitch:        make(map[*ast.CaseClause]*ast.TypeSwitchStmt),
		assignToTypeSwitch:      make(map[ast.Stmt]*ast.TypeSwitchStmt),
		switchTagMutatedExpr:    make(map[ast.Expr]bool),
		switchTagEscapedTargets: make(map[ast.Expr]bitSet),
		selectComms:             make(map[ast.Stmt]bool),
		rangeKeyVal:             make(map[ast.Expr]bool),
		nonPanickingRangeX:      make(map[ast.Expr]bool),
		panickingArrayPtrRangeX: make(map[ast.Expr]bool),
		guaranteedForStmts:      make(map[*ast.ForStmt]bool),
		guaranteedRangeStmts:    make(map[*ast.RangeStmt]bool),
		localDefs:               make(map[types.Object]bool),
		usedVars:                make(map[types.Object]bool),
		closureMutates:          make(map[*ast.FuncLit]bitSet),
		closureErrorsAsWrites:   make(map[*ast.FuncLit]bitSet),
		closureNonNilWrites:     make(map[*ast.FuncLit]bitSet),
		closureRefs:             make(map[*ast.FuncLit]bitSet),
		closureRetRefs:          make(map[*ast.FuncLit]bitSet),
		closureStarWrites:       make(map[*ast.FuncLit]bitSet),
		closureWrites:           make(map[*ast.FuncLit]closureWriteMap),
		closureReturns:          make(map[*ast.FuncLit]holderTaint),
		closureReturnAddrs:      make(map[*ast.FuncLit]bitSet),
		closureReturnAddrRefs:   make(map[*ast.FuncLit]bitSet),
		closureTypeCache:        tc.closure,
		addrTypeCache:           tc.addr,
		mutableAddrTypeCache:    tc.mutableAddr,
		typeCaches:              tc,
	}
}

const maxInlineIIFEDepth = 4

func (f *funcFlow) canInlineIIFE() bool {
	return f.iifeDepth < maxInlineIIFEDepth
}

func (f *funcFlow) newChildFuncFlow() *funcFlow {
	sub := newFuncFlow(f.pass, f.info, f.cfg, f.noLint, f.fileIndex, f.inCgoFile, f.typeCaches)
	sub.iifeDepth = f.iifeDepth + 1
	sub.isFuncLit = true
	sub.inlinedInExportedFunc = f.isExportedFunc || f.inlinedInExportedFunc
	return sub
}

// needsFlowInsensitiveSummary reports whether f requires flow-insensitive
// holder/mutation summaries (mayFlowTaint / enclosingForChildren) for nested
// FuncLits, tagged switch tag-mutation analysis, forward/sibling nil-check
// classification, or deferred calls inside an IIFE.
func (f *funcFlow) needsFlowInsensitiveSummary() bool {
	return len(f.directFuncLits) > 0 ||
		len(f.taggedSwitches) > 0 ||
		!f.hasNilCheck.isEmpty() ||
		(f.iifeDepth > 0 && len(f.deferStmts) > 0)
}

// checkFuncWithCache runs the flow-sensitive forward must-non-nil Kildall
// fixpoint analysis on a single function body, propagating enclosing kill
// summaries into nested FuncLits while skipping CFG construction when no
// tracked pointer dereferences exist.
func checkFuncWithCache(
	pass *analysis.Pass,
	body *ast.BlockStmt,
	ft *ast.FuncType,
	cfgOpts Config,
	noLint *noLintIndex,
	fileIndex map[string]bool,
	inCgoFile bool,
	typeCaches *flowTypeCaches,
	enclosing *enclosingKillSummary,
	funcDecl *ast.FuncDecl,
	funcLit *ast.FuncLit,
	entrySeed *closureEntrySeed,
) funcFlowResult {
	if body == nil || pass == nil || pass.TypesInfo == nil {
		return funcFlowResult{}
	}
	tc := typeCaches
	if tc == nil {
		tc = &flowTypeCaches{
			closure:     make(map[types.Type]bool),
			addr:        make(map[types.Type]bool),
			mutableAddr: make(map[types.Type]bool),
		}
	}
	if tc.trusted == nil {
		tc.trusted = NewTrustedTypeMatcher(cfgOpts.TrustedTypes)
	}
	if tc.pkgSummary == nil {
		tc.pkgSummary = buildPkgSummary(pass)
	}
	if tc.pkgVars == nil {
		tc.pkgVars = buildPkgVarIndexWithSummary(pass, tc.pkgSummary)
	}
	if funcDecl == nil && funcLit == nil {
		for _, file := range pass.Files {
			for _, decl := range file.Decls {
				if fd, ok := decl.(*ast.FuncDecl); ok && fd.Body == body {
					funcDecl = fd
					break
				}
			}
			if funcDecl != nil {
				break
			}
		}
	}

	f := newFuncFlow(pass, pass.TypesInfo, cfgOpts, noLint, fileIndex, inCgoFile, tc)
	if funcDecl != nil {
		f.funcDecl = funcDecl
		pkgPath := ""
		pkgName := ""
		if pass != nil && pass.Pkg != nil {
			pkgPath = pass.Pkg.Path()
			pkgName = pass.Pkg.Name()
		}
		f.isExportedFunc = IsExportedFunc(funcDecl) && !IsInternalPackagePath(pkgPath) && pkgName != "main"
		if ft == nil {
			ft = funcDecl.Type
		}
	}
	if funcLit != nil {
		f.isFuncLit = true
		f.recordFuncTypeDefs(funcLit.Type)
		if ft == nil {
			ft = funcLit.Type
		}
	}
	f.funcType = ft

	if enclosing != nil {
		for _, obj := range enclosing.addrTakenObjs {
			f.recordAddrTakenObj(obj)
		}
		for obj := range enclosing.addrTakenAny {
			f.recordAddrTakenAnyObj(obj)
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
	if !f.hasTrackedUse && len(f.directFuncLits) == 0 {
		return funcFlowResult{}
	}
	f.prescanPopulationLoops(body)

	entryState := flowState{reachable: true}
	if enclosing != nil {
		f.seedEnclosingKills(enclosing, &entryState, true)
	}
	f.seedExternalAddrHolders(enclosing, &entryState)
	f.seedPkgVars(&entryState)
	f.seedNamedResultKnownNil(ft, &entryState)
	f.seedEntryPolicy(&entryState)
	f.applyClosureEntrySeed(entrySeed, &entryState)

	var childKills *enclosingKillSummary
	if f.needsFlowInsensitiveSummary() {
		f.mayFlowTaint, childKills = f.computeFlowInsensitiveHolders(body, enclosing)
		if len(f.directFuncLits) == 0 {
			childKills = nil
		}
		f.enclosingForChildren = childKills
	}
	for _, sw := range f.taggedSwitches {
		f.prescanSwitchTagMutations(sw)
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
	f.buildRangeOverFuncBlocks(g)
	if !f.hasNilCheck.isEmpty() || f.hasPtrCompare || len(f.directFuncLits) > 0 {
		f.preds = f.buildPredecessors(g, rpo)
		f.buildLoopReassigned(g, rpo)
	}
	inStates1a, inStates, phase1a := f.solveFixpoint(g, rpo, entryState)

	// Phase 2: emit diagnostics deterministically over converged states.
	emitter := newDiagEmitter()
	emitEC := &evalCtx{emit: true, emitter: emitter, phase1a: phase1a}
	for _, blk := range rpo {
		in := inStates[blk.Index]
		if !in.reachable {
			continue
		}
		_ = f.transferBlock(blk, in, emitEC)
	}
	if f.canInlineIIFE() {
		for _, child := range f.directFuncLits {
			if f.syncIIFELits[child] {
				if _, seen := emitter.handledIIFEs[child]; !seen {
					emitter.markHandledIIFE(child, false)
				}
			}
		}
	}
	if len(f.directFuncLits) > 0 {
		if ownEntries := f.collectNonIIFEClosureSeeds(body, g, rpo, inStates1a, inStates, phase1a); len(ownEntries) > 0 {
			emitter.recordChildEntries(ownEntries)
		}
	}
	return funcFlowResult{
		diags:           emitter.diags,
		childLits:       f.directFuncLits,
		childKills:      childKills,
		handledIIFEs:    emitter.handledIIFEs,
		childKillsByLit: emitter.childKillsByLit,
		childEntryByLit: emitter.childEntryByLit,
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

// computeDominators computes the dominator bitSet for every reachable block in
// rpo over the effective CFG (with edges routed via resolveEdgeTarget).
func (f *funcFlow) computeDominators(g *cfg.CFG, rpo []*cfg.Block) []bitSet {
	dom := make([]bitSet, len(g.Blocks))
	if len(rpo) == 0 {
		return dom
	}
	var allReachable bitSet
	for _, blk := range rpo {
		allReachable.set(pathID(blk.Index))
	}
	entry := rpo[0]
	dom[entry.Index].set(pathID(entry.Index))
	for _, blk := range rpo[1:] {
		dom[blk.Index] = allReachable.clone()
	}
	for {
		changed := false
		for _, blk := range rpo[1:] {
			var next bitSet
			first := true
			for _, pred := range f.preds[blk.Index] {
				if f.rpoPos[pred.Index] < 0 {
					continue
				}
				if first {
					next = dom[pred.Index].clone()
					first = false
				} else {
					next.intersect(dom[pred.Index])
				}
			}
			next.set(pathID(blk.Index))
			if !next.equal(dom[blk.Index]) {
				dom[blk.Index] = next
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	return dom
}

// isNaturalBackEdge reports whether edge src -> target is a natural-loop
// back-edge (target is reachable and dominates src). Irreducible multi-entry
// goto cycles fail header dominance and return false.
func (f *funcFlow) isNaturalBackEdge(src, target *cfg.Block) bool {
	if src == nil || target == nil || int(src.Index) >= len(f.dom) || int(target.Index) >= len(f.rpoPos) {
		return false
	}
	return f.rpoPos[target.Index] >= 0 && f.dom[src.Index].has(pathID(target.Index))
}

// buildLoopReassigned computes RPO positions, dominators, and — for every true
// natural-loop header (target of a CFG back-edge u -> H where H dominates u) —
// the set of natural loop body blocks and tracked pointer variables directly
// reassigned or rebound inside that loop.
func (f *funcFlow) buildLoopReassigned(g *cfg.CFG, rpo []*cfg.Block) {
	f.rpoPos = make([]int, len(g.Blocks))
	for i := range f.rpoPos {
		f.rpoPos[i] = -1
	}
	for pos, blk := range rpo {
		f.rpoPos[blk.Index] = pos
	}
	f.dom = f.computeDominators(g, rpo)
	f.loopHeaders = nil
	f.loopReassigned = make([]bitSet, len(g.Blocks))
	f.loopBodyBlocks = make([]bitSet, len(g.Blocks))

	// Group natural back-edge sources by dominating header so each natural loop
	// is walked once; irreducible goto cycles are skipped per [R-JOIN].
	var headers []*cfg.Block
	backSources := make(map[int32][]*cfg.Block)
	for _, blk := range rpo {
		for _, succ := range blk.Succs {
			target := f.resolveEdgeTarget(blk, succ)
			if !f.isNaturalBackEdge(blk, target) {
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

	// Precompute per-block directly written/rebound tracked variables in one linear pass over rpo.
	blockWritten := make([]bitSet, len(g.Blocks))
	for _, blk := range rpo {
		blockWritten[blk.Index] = f.collectBlockWrittenVars(blk)
	}

	inLoop := make([]bool, len(g.Blocks))
	var queue []*cfg.Block
	var loopBlocks []*cfg.Block
	for _, header := range headers {
		hIdx := header.Index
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
				if f.rpoPos[pred.Index] >= 0 && !inLoop[pred.Index] {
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

// collectBlockWrittenVars collects tracked pointer variables directly
// reassigned or rebound inside blk — including outer captured variables
// directly written inside direct synchronous IIFEs (`func() { ... }()`) —
// while excluding opaque address-taken calls, indirect pointer writes, and
// stored/go/defer closure writes per [R-JOIN].
func (f *funcFlow) collectBlockWrittenVars(blk *cfg.Block) bitSet {
	var out bitSet
	if blk == nil || f.paths.len() == 0 {
		return out
	}

	addObj := func(obj types.Object) {
		if obj == nil {
			return
		}
		out.union(f.paths.pathsDependingOnVar(obj))
	}
	addTarget := func(target ast.Expr) {
		if target == nil {
			return
		}
		if id := baseIdentOf(target); id != nil && id.Name != "_" {
			addObj(f.info.ObjectOf(id))
			return
		}
		if p, st := decomposePath(f.info, target); st == pathOK {
			out.union(f.paths.pathsDependingOnPrefix(p))
		}
	}

	switch blk.Kind {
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

	var walkSyncIIFE func(node ast.Node, depth int, inIIFE bool)
	walkSyncIIFE = func(node ast.Node, depth int, inIIFE bool) {
		if node == nil {
			return
		}
		ast.Inspect(node, func(cur ast.Node) bool {
			if cur == nil {
				return false
			}
			switch x := cur.(type) {
			case *ast.FuncLit:
				// Stored/passed/go/defer closures are excluded; direct sync IIFEs
				// are entered exclusively via their enclosing CallExpr below.
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.AssignStmt:
				if inIIFE {
					for _, l := range x.Lhs {
						addTarget(l)
					}
				}
			case *ast.IncDecStmt:
				if inIIFE {
					addTarget(x.X)
				}
			case *ast.RangeStmt:
				if inIIFE {
					addTarget(x.Key)
					addTarget(x.Value)
				}
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
					return false
				}
				if lit, ok := unwrapParen(x.Fun).(*ast.FuncLit); ok && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) {
					for _, arg := range x.Args {
						walkSyncIIFE(arg, depth, false)
					}
					if f.syncIIFELits[lit] && lit.Body != nil && depth < maxInlineIIFEDepth {
						walkSyncIIFE(lit.Body, depth+1, true)
					}
					return false
				}
			}
			return true
		})
	}

	for _, n := range blk.Nodes {
		f.visitNodeEffects(n, nodeEffectsVisitor{
			onWriteIdent: func(id *ast.Ident) bool {
				addObj(f.info.ObjectOf(id))
				return true
			},
			onWriteExpr: func(l ast.Expr) bool {
				addTarget(l)
				return true
			},
			onExpr: func(expr ast.Expr) bool {
				walkSyncIIFE(expr, f.iifeDepth, false)
				return true
			},
		})
	}
	return out
}

// solvePhase1a computes the stratified Phase 1a hard-fact fixpoint over rpo
// (excluding policyTrusted, soft companion links, check history, and
// postReportNonNil) and freezes both the converged states and block/edge
// feasibility before Phase 1b runs.
func (f *funcFlow) solvePhase1a(g *cfg.CFG, rpo []*cfg.Block, entry flowState) ([]flowState, *phase1aFeasibility) {
	inStates := make([]flowState, len(g.Blocks))
	edgeFeasible := make([][2]bool, len(g.Blocks))
	entryIdx := g.Blocks[0].Index
	entry1a := entry.hardProjection()
	inStates[entryIdx] = entry1a

	dirty := make([]bool, len(g.Blocks))
	dirty[entryIdx] = true
	ec := &evalCtx{hardOnly: true}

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

			outEdges := f.transferBlock(blk, in, ec)
			edgeFeasible[blk.Index] = [2]bool{outEdges[0].reachable, outEdges[1].reachable}
			for i, succ := range blk.Succs {
				edgeState := outEdges[i]
				if !edgeState.reachable {
					continue
				}
				target := f.resolveEdgeTarget(blk, succ)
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
	blockReachable := make([]bool, len(g.Blocks))
	for i := range inStates {
		blockReachable[i] = inStates[i].reachable
	}
	return inStates, &phase1aFeasibility{
		blockReachable: blockReachable,
		edgeFeasible:   edgeFeasible,
	}
}

// solveFixpoint runs the stratified two-phase fixpoint solver per [R-JOIN]:
// Phase 1a solves and freezes hard facts (reachability, hardProvenNonNil,
// knownNil, hard bool links, holderState), then Phase 1b solves policyTrusted,
// soft companion links, priorNilCheck (with loop-header masking), and
// postReportNonNil over the frozen Phase 1a states.
func (f *funcFlow) solveFixpoint(g *cfg.CFG, rpo []*cfg.Block, entry flowState) ([]flowState, []flowState, *phase1aFeasibility) {
	p1a, feas := f.solvePhase1a(g, rpo, entry)
	p1b := f.solvePhase1b(g, rpo, entry, p1a)
	return p1a, p1b, feas
}

func (f *funcFlow) solvePhase1b(g *cfg.CFG, rpo []*cfg.Block, entry flowState, p1a []flowState) []flowState {
	inStates := make([]flowState, len(g.Blocks))
	entryIdx := g.Blocks[0].Index
	entry1b := entry.clone()
	entry1b.clampToPhase1a(p1a[entryIdx])
	inStates[entryIdx] = entry1b

	var preHeaderPriorCheck []bitSet
	var headerMaskedPrior []bitSet
	if len(f.loopReassigned) == len(g.Blocks) && len(f.loopHeaders) > 0 {
		preHeaderPriorCheck = make([]bitSet, len(g.Blocks))
		headerMaskedPrior = make([]bitSet, len(g.Blocks))
	}

	dirty := make([]bool, len(g.Blocks))
	dirty[entryIdx] = true
	ec := &evalCtx{}

	for {
		changed := false
		for _, blk := range rpo {
			if !dirty[blk.Index] {
				continue
			}
			dirty[blk.Index] = false
			in := inStates[blk.Index]
			if !in.reachable || !p1a[blk.Index].reachable {
				continue
			}

			outEdges := f.transferBlock(blk, in, ec)
			for i, succ := range blk.Succs {
				edgeState := outEdges[i]
				if !edgeState.reachable {
					continue
				}
				target := f.resolveEdgeTarget(blk, succ)
				if !p1a[target.Index].reachable {
					continue
				}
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
							edgeState.restoreLoopExitChecksPolicy(restored)
						}
					}
					isBackEdge := f.isNaturalBackEdge(blk, target)
					if isBackEdge {
						if !f.loopReassigned[target.Index].isEmpty() {
							cleared := f.loopReassigned[target.Index].clone()
							cleared.andNot(preHeaderPriorCheck[target.Index])
							edgeState.transferredPriorCheck.andNot(cleared)
							masked := edgeState.priorNilCheck.clone()
							masked.intersect(cleared)
							edgeState.maskBackEdgeChecksPolicy(cleared, masked)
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
				merged.clampToPhase1a(p1a[target.Index])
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
func (f *funcFlow) transferBlock(blk *cfg.Block, in flowState, ec *evalCtx) [2]flowState {
	ec.curBlock = blk
	ec.curNodeIdx = -1
	state := in.clone()
	startIdx := f.applyBlockEntry(blk, &state, ec)

	endIdx := len(blk.Nodes)
	branchKind := f.classifyBranch(blk)
	if branchKind == branchCond || branchKind == branchSwitch {
		endIdx--
	}

	for i := startIdx; i < endIdx; i++ {
		ec.curNodeIdx = i
		state = f.transferNode(blk.Nodes[i], state, ec)
	}

	if branchKind == branchCond || branchKind == branchSwitch {
		ec.curNodeIdx = len(blk.Nodes) - 1
	} else {
		ec.curNodeIdx = len(blk.Nodes)
	}
	return f.dispatchEdges(blk, branchKind, state, ec)
}

// transferBlockEnd executes block-entry semantics and every node in a normal
// exit block (len(blk.Succs) == 0), returning the resulting exit flowState.
func (f *funcFlow) transferBlockEnd(blk *cfg.Block, in flowState, ec *evalCtx) flowState {
	return f.transferBlockPrefix(blk, in, len(blk.Nodes), ec)
}

func (f *funcFlow) transferBlockPrefix(blk *cfg.Block, in flowState, limit int, ec *evalCtx) flowState {
	ec.curBlock = blk
	ec.curNodeIdx = -1
	state := in.clone()
	startIdx := f.applyBlockEntry(blk, &state, ec)
	if limit > len(blk.Nodes) {
		limit = len(blk.Nodes)
	}
	for i := startIdx; i < limit; i++ {
		if !state.reachable {
			break
		}
		ec.curNodeIdx = i
		state = f.transferNode(blk.Nodes[i], state, ec)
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

// buildRangeOverFuncBlocks precomputes, for every CFG block inside one or more
// range-over-func loop bodies, the enclosing *ast.RangeStmt stack ordered
// innermost-to-outermost so non-local exits (labeled break/continue, goto,
// return, and panic) apply iterator post-yield exit effects in exact Go order.
func (f *funcFlow) buildRangeOverFuncBlocks(g *cfg.CFG) {
	if len(f.rangeOverFuncStmts) == 0 || g == nil || len(g.Blocks) == 0 {
		return
	}
	stmtEnclosing := make(map[ast.Stmt][]*ast.RangeStmt)
	for i := len(f.rangeOverFuncStmts) - 1; i >= 0; i-- {
		rs := f.rangeOverFuncStmts[i]
		if rs.Body == nil {
			continue
		}
		ast.Inspect(rs.Body, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if lit, ok := n.(*ast.FuncLit); ok {
				return f.inCgoFile && isCgoSynthesizedFuncLit(lit)
			}
			if st, ok := n.(ast.Stmt); ok {
				stmtEnclosing[st] = append(stmtEnclosing[st], rs)
			}
			return true
		})
	}
	blockFuncs := make([][]*ast.RangeStmt, len(g.Blocks))
	for _, blk := range g.Blocks {
		if blk.Stmt == nil {
			continue
		}
		if blk.Kind == cfg.KindRangeBody {
			if rs, ok := blk.Stmt.(*ast.RangeStmt); ok && f.isRangeOverFunc(rs) {
				outer := stmtEnclosing[rs]
				stack := make([]*ast.RangeStmt, 0, 1+len(outer))
				stack = append(stack, rs)
				stack = append(stack, outer...)
				blockFuncs[blk.Index] = stack
				continue
			}
		}
		if stack := stmtEnclosing[blk.Stmt]; len(stack) > 0 {
			blockFuncs[blk.Index] = stack
		}
	}
	f.blockRangeFuncs = blockFuncs
}

func (f *funcFlow) applyRangeOverFuncEffect(rs *ast.RangeStmt, state *flowState, ec *evalCtx) {
	if rs == nil || !state.reachable {
		return
	}
	f.applyInvokedTaint(f.exprTaint(rs.X, *state), state, ec, nil)
	f.clearEscapedKnownNil(state, ec)
}

func (f *funcFlow) exitedRangeOverFuncs(src, dst *cfg.Block) []*ast.RangeStmt {
	if src == nil || int(src.Index) >= len(f.blockRangeFuncs) {
		return nil
	}
	srcFuncs := f.blockRangeFuncs[src.Index]
	if len(srcFuncs) == 0 {
		return nil
	}
	var dstFuncs []*ast.RangeStmt
	if dst != nil && int(dst.Index) < len(f.blockRangeFuncs) {
		dstFuncs = f.blockRangeFuncs[dst.Index]
	}
	var exited []*ast.RangeStmt
	for _, rs := range srcFuncs {
		if slices.Contains(dstFuncs, rs) {
			continue
		}
		// Normal continuation (KindRangeLoop) and local break (KindRangeDone)
		// already apply rs's iterator effects in applyBlockEntry.
		if dst != nil && dst.Stmt == rs && (dst.Kind == cfg.KindRangeLoop || dst.Kind == cfg.KindRangeDone) {
			continue
		}
		exited = append(exited, rs)
	}
	return exited
}

func (f *funcFlow) applyBlockRangeOverFuncExits(blk *cfg.Block, state *flowState, ec *evalCtx) {
	if blk == nil || !state.reachable || int(blk.Index) >= len(f.blockRangeFuncs) {
		return
	}
	for _, rs := range f.blockRangeFuncs[blk.Index] {
		f.applyRangeOverFuncEffect(rs, state, ec)
	}
}

// applyBlockEntry handles CFG entry semantics that go/cfg does not represent
// as normal statements: killing range loop variables on KindRangeBody entry
// (preventing back-edge leakage) and binding select receive LHS on
// KindSelectCaseBody entry.
func (f *funcFlow) applyBlockEntry(blk *cfg.Block, state *flowState, ec *evalCtx) int {
	switch blk.Kind {
	case cfg.KindRangeLoop, cfg.KindRangeDone:
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok {
			if f.isRangeOverFunc(rs) {
				f.applyRangeOverFuncEffect(rs, state, ec)
			} else if f.isRangeOverChan(rs) {
				f.clearEscapedKnownNil(state, ec)
			}
		}
		return 0

	case cfg.KindRangeBody:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		if !ok {
			return 0
		}
		preRange := state.clone()
		srcTaint := f.exprTaint(rs.X, *state)
		var srcAddrs bitSet
		if f.isRangeOverFunc(rs) {
			if len(f.addrTakenObjs) > 0 {
				srcAddrs.set(f.unknownAddrID())
			}
		} else {
			srcAddrs = f.exprAddrHolders(rs.X, *state)
		}
		f.evalAndKillTarget(rs.Key, state, ec)
		f.evalAndKillTarget(rs.Value, state, ec)
		f.applyRangeMapBodyProofs(rs, state, ec)
		f.applyRangeContainerProofs(rs, state, ec)
		f.applyRangeBodyPolicy(rs, preRange, state, ec)
		f.applyRangeCopyAlias(rs, state, ec)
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
			f.clearEscapedKnownNil(state, ec)
		case *ast.AssignStmt:
			var rhsTaint holderTaint
			var rhsAddrs bitSet
			for _, rhs := range comm.Rhs {
				rhsTaint.union(f.exprTaint(rhs, *state))
				rhsAddrs.union(f.exprAddrHolders(rhs, *state))
			}
			for _, lhs := range comm.Lhs {
				f.evalAndKillTarget(lhs, state, ec)
			}
			f.applySelectRecvPolicy(comm, state, ec)
			if len(comm.Lhs) > 0 {
				if !rhsTaint.isEmpty() {
					f.propagateHolderTaint(comm.Lhs[0], rhsTaint, state)
				}
				if !rhsAddrs.isEmpty() {
					f.propagateAddrHolders(comm.Lhs[0], rhsAddrs, state)
				}
			}
			f.clearEscapedKnownNil(state, ec)
			// go/cfg emits comm.Lhs[0] as Nodes[0] inside KindSelectCaseBody;
			// skip it because we already evaluated and killed all LHS targets.
			if len(blk.Nodes) > 0 && len(comm.Lhs) > 0 && blk.Nodes[0] == comm.Lhs[0] {
				return 1
			}
		case *ast.ExprStmt:
			f.clearEscapedKnownNil(state, ec)
		}
	}
	return 0
}

func (f *funcFlow) evalLHSTarget(target ast.Expr, state *flowState, ec *evalCtx, recorded map[types.Object]bool, remainingOnly bool) {
	if target == nil || !state.reachable {
		return
	}
	if idx, ok := unwrapParen(target).(*ast.IndexExpr); ok && isMapType(f.info.TypeOf(idx.X)) {
		var chainOK bool
		if remainingOnly {
			chainOK = f.evalExprChain(idx.X, state, ec, recorded, true)
			f.evalRemainingOps(idx.Index, state, ec, recorded)
		} else if f.anyExprHasCallOrRecv([]ast.Expr{idx.X, idx.Index}) {
			f.evalPhasedExprs([]ast.Expr{idx.X, idx.Index}, nil, state, ec, recorded)
			chainOK = true
		} else {
			chainOK = f.evalExprChain(idx.X, state, ec, recorded, false)
			if state.reachable {
				f.evalExpr(idx.Index, state, ec, recorded)
			}
		}
		if chainOK && state.reachable {
			f.checkMapWrite(idx.X, idx.Pos(), state, ec)
		}
		return
	}
	if remainingOnly {
		f.evalRemainingOps(target, state, ec, recorded)
	} else {
		f.evalExpr(target, state, ec, recorded)
	}
}

func (f *funcFlow) evalAndKillTarget(target ast.Expr, state *flowState, ec *evalCtx) {
	if target == nil {
		return
	}
	f.evalLHSTarget(target, state, ec, nil, false)
	if !state.reachable {
		return
	}
	if id := baseIdentOf(target); id != nil && id.Name != "_" {
		if obj := f.info.ObjectOf(id); obj != nil {
			f.killVar(state, obj, ec)
			f.clearHolderSubtree(state, holderKey{root: obj})
		}
		return
	}
	if key, exact, _, ok := f.holderPathOf(target); ok && exact {
		f.clearHolderSubtree(state, key)
	}
	f.killOpAssignTarget(target, state.clone(), state, ec)
}

func (f *funcFlow) killOpAssignTarget(target ast.Expr, preMut flowState, out *flowState, ec *evalCtx) {
	if target == nil || !out.reachable {
		return
	}
	if id := baseIdentOf(target); id != nil && id.Name != "_" {
		if obj := f.info.ObjectOf(id); obj != nil {
			if v, okV := obj.(*types.Var); okV {
				f.recordPrefixKillPolicy(out, bareVarPath(v), target.Pos(), true, ec)
			}
			f.killVar(out, obj, ec)
		}
		return
	}
	if _, isStar := unwrapParen(target).(*ast.StarExpr); isStar {
		if tp, st := decomposePath(f.info, target); st == pathOK {
			f.recordPrefixKillPolicy(out, tp, target.Pos(), true, ec)
			f.killPaths(out, f.paths.strictSubPaths(tp), ec)
		}
		f.killIndirectWrite(target, nil, out, ec, nil)
		return
	}
	if tp, st := decomposePath(f.info, target); st == pathOK {
		f.recordPrefixKillPolicy(out, tp, target.Pos(), false, ec)
		f.killPathPrefix(out, tp, ec)
		f.propagateSharedStorageWrite(tp, nil, preMut, nil, nil, multiAssignScope{}, out, ec)
		f.applyContainerElementWrite(tp, nil, preMut, out, ec)
		f.applyFieldAliasingInvalidation(tp, nil, preMut, out, ec)
		return
	}
	if baseP, _, _, _, isElem := f.extractLHSElemWrite(target); isElem {
		wild := baseP.appendSeg(pathSeg{kind: pathSegVarIdx, isMapIndex: baseP.isMap}, "[*]", "[*]", containerElemType(baseP.typ))
		f.applyContainerElementWrite(wild, nil, preMut, out, ec)
		return
	}
	if _, contType, idxExpr, shifted, isDerefElem := extractDerefContainerElemWriteWithIndex(f.info, target); isDerefElem {
		f.applyDerefContainerElemWrite(contType, idxExpr, shifted, nil, preMut, out, ec)
		return
	}
	if sel, isSel := unwrapParen(target).(*ast.SelectorExpr); isSel {
		if selection := f.info.Selections[sel]; selection != nil && selection.Kind() == types.FieldVal {
			if fld, okF := selection.Obj().(*types.Var); okF {
				f.applyFieldAliasingInvalidation(bareVarPath(unknownAddrVar).appendField(fld), nil, preMut, out, ec)
			}
		}
	}
}

// extractMapKeysRangeTarget recognizes Go 1.23+ stdlib map-key range idioms:
//   - maps.Keys(m)                         -> (m, keyPos=0, true)
//   - slices.Sorted(maps.Keys(m))          -> (m, keyPos=1, true)
//   - slices.SortedFunc(maps.Keys(m), cmp) -> (m, keyPos=1, true)
//   - slices.Collect(maps.Keys(m))         -> (m, keyPos=1, true)
//
// keyPos 0 means rs.Key holds the map key (`for k := range maps.Keys(m)`);
// keyPos 1 means rs.Value holds the map key (`for _, k := range slices.Sorted(...)`).
func extractMapKeysRangeTarget(info *types.Info, x ast.Expr) (mapExpr ast.Expr, keyPos int, ok bool) {
	if info == nil || x == nil {
		return nil, 0, false
	}
	call, isCall := unwrapParen(x).(*ast.CallExpr)
	if !isCall || len(call.Args) == 0 {
		return nil, 0, false
	}
	fn, _ := calleeFunc(info, call)
	if fn == nil {
		return nil, 0, false
	}
	fn = fn.Origin()
	if isPkgFunc(fn, "maps", "Keys") && len(call.Args) == 1 {
		if isMapType(info.TypeOf(call.Args[0])) {
			return call.Args[0], 0, true
		}
		return nil, 0, false
	}
	switch {
	case (isPkgFunc(fn, "slices", "Sorted") || isPkgFunc(fn, "slices", "Collect")) && len(call.Args) == 1:
	case isPkgFunc(fn, "slices", "SortedFunc") && len(call.Args) == 2:
	default:
		return nil, 0, false
	}
	inner, innerPos, innerOK := extractMapKeysRangeTarget(info, call.Args[0])
	if !innerOK || innerPos != 0 {
		return nil, 0, false
	}
	return inner, 1, true
}

func rangeMapKeyTarget(info *types.Info, rs *ast.RangeStmt) (mapExpr, keyExpr, cmpArg ast.Expr, isSnapshot, ok bool) {
	if info == nil || rs == nil || rs.X == nil {
		return nil, nil, nil, false, false
	}
	if isMapType(info.TypeOf(rs.X)) {
		return rs.X, rs.Key, nil, false, true
	}
	extracted, keyPos, matched := extractMapKeysRangeTarget(info, rs.X)
	if !matched {
		return nil, nil, nil, false, false
	}
	if keyPos == 0 {
		return extracted, rs.Key, nil, false, true
	}
	if call, isCall := unwrapParen(rs.X).(*ast.CallExpr); isCall && len(call.Args) == 2 {
		cmpArg = call.Args[1]
	}
	return extracted, rs.Value, cmpArg, true, true
}

// applyRangeMapBodyProofs establishes map-base non-nil proof #4 (`m != nil`)
// and default-mode key presence (`m[k]`) on entry to `for ... := range m` as
// well as stdlib map-key range idioms (`maps.Keys(m)`, `slices.Sorted(maps.Keys(m))`,
// `slices.SortedFunc(maps.Keys(m), cmp)`, `slices.Collect(maps.Keys(m))`),
// respecting self-rebind and loop-body prefix reassignment/mutation suppression.
func (f *funcFlow) applyRangeMapBodyProofs(rs *ast.RangeStmt, state *flowState, ec *evalCtx) {
	if rs == nil || rs.X == nil || !state.reachable {
		return
	}
	mapExpr, keyExpr, cmpArg, isSnapshot, okTarget := rangeMapKeyTarget(f.info, rs)
	if !okTarget {
		return
	}
	mp, st := resolveTrackedPath(f.info, mapExpr)
	if st != pathOK || !mp.isMap {
		return
	}
	mPID, ok := f.paths.lookupPath(mp)
	if !ok {
		return
	}
	// Static AST classification per *ast.RangeStmt: 1 == suppressed, 2 == hard proof, 3 == demoted soft proof.
	staticKind := f.rangeMapStaticCache[rs]
	if staticKind == 0 {
		cmpMutatesMap := cmpArg != nil && (f.exprTaintMutatesPath(cmpArg, mp) || f.exprCanMutatePath(cmpArg, mp) || (f.exprHasCallOrRecv(cmpArg) && !f.isUnescapedLocalHeader(mp)))
		if cmpMutatesMap || f.targetWritesPath(rs.Key, mp) || f.targetWritesPath(rs.Value, mp) ||
			f.stmtReassignsPrefix(rs.Body, mp) || f.stmtSuppressesRangeTarget(rs.Body, mp) || f.bodyMutatesMapBinding(rs.Body, mp) {
			staticKind = 1
		} else if f.bodyHasTargetingOpOnRangeElem(rs.Body, mp, mp) || (f.bodyHasDemotingOp(rs.Body) && !f.isUnescapedLocalHeader(mp)) {
			staticKind = 3
		} else {
			staticKind = 2
		}
		if f.rangeMapStaticCache == nil {
			f.rangeMapStaticCache = make(map[*ast.RangeStmt]uint8)
		}
		f.rangeMapStaticCache[rs] = staticKind
	}
	if staticKind == 1 {
		return
	}
	if state.knownNil.has(mPID) {
		*state = flowState{}
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	if staticKind == 3 {
		if !hardOnly {
			f.propagatePolicyTrusted(state, mPID)
		}
	} else {
		f.propagateProvenNonNil(state, mPID, hardOnly)
	}
	if hardOnly {
		return
	}
	if f.cfg.Strict || keyExpr == nil || isBlankIdent(keyExpr) {
		return
	}
	kID := baseIdentOf(keyExpr)
	if kID == nil {
		return
	}
	kv, ok := f.info.ObjectOf(kID).(*types.Var)
	if !ok || isPackageGlobalVar(kv) {
		return
	}
	mapT := underlyingMapType(mp.typ)
	if mapT == nil || isFloatOrComplexType(mapT.Key()) || !isPtrOrMapType(mapT.Elem()) || mp.depth+1 > maxTrackedPathDepth {
		return
	}
	if cmpArg != nil {
		dummyElem := mp.appendSeg(pathSeg{kind: pathSegVarIdx, isMapIndex: true}, "[*]", "[*]", types.Typ[types.Invalid])
		if f.exprTaintMutatesPath(cmpArg, dummyElem) || f.exprCanMutatePath(cmpArg, dummyElem) ||
			(f.exprHasCallOrRecv(cmpArg) && !f.isUnescapedLocalStorageContainer(mp)) {
			return
		}
	}
	if f.bodyMayInsertUnprovenMapElem(rs.Body, mp, *state, isSnapshot, kv) {
		return
	}
	seg := pathSeg{kind: pathSegVarIdx, indexVar: kv, isMapIndex: true}
	mkp := mp.appendSeg(seg, "["+kID.Name+"]", "["+kID.Name+"]", mapT.Elem())
	if mkPID, ok := f.paths.lookupPath(mkp); ok {
		state.setDefaultOnlyTrustedNonNil(mkPID)
	}
}

// bodyMutatesMapBinding reports whether any statement in body may overwrite or
// invalidate the map binding mp itself (including range/select header writes,
// indirect *pm writes, or closure/taint writes to mp or its prefixes).
func (f *funcFlow) bodyMutatesMapBinding(body *ast.BlockStmt, mp canonPath) bool {
	if body == nil || mp.root == nil {
		return false
	}
	mutated := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || mutated {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.RangeStmt:
			if f.targetWritesPath(x.Key, mp) || f.targetWritesPath(x.Value, mp) {
				mutated = true
				return false
			}
			if f.isRangeOverFunc(x) && f.exprTaintMutatesPath(x.X, mp) {
				mutated = true
				return false
			}
		case *ast.CommClause:
			if as, ok := x.Comm.(*ast.AssignStmt); ok {
				for _, l := range as.Lhs {
					if f.targetWritesPath(l, mp) {
						mutated = true
						return false
					}
				}
			}
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				if star, isStar := unwrapParen(l).(*ast.StarExpr); isStar && f.starWriteMayMutateObj(star, mp.root) {
					mutated = true
					return false
				}
			}
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
				return false
			}
			if (isRealCall(f.info, x) && f.callCanMutateObj(x, mp.root)) || f.callTargetsMapHeader(x, mp) {
				mutated = true
				return false
			}
		}
		return true
	})
	return mutated
}

// callTargetsMapHeader reports whether call targets mp's binding itself (or a
// strict prefix of mp), excluding in-place entry operations on mp (`populate(m)`).
func (f *funcFlow) callTargetsMapHeader(call *ast.CallExpr, mp canonPath) bool {
	if mp.isBare() {
		return f.callCanMutatePathViaTaint(call, mp)
	}
	return f.callTargetsCompoundPath(call, mp)
}

// bodyMayInsertUnprovenMapElem reports whether body writes a possibly-nil map
// entry into mp (or an alias/derivedBacking map), invokes an opaque map
// TargetingOp on mp (`populate(m)`, `m.Load()`, `&m`), or — when iterating a
// pre-collected key snapshot (`isSnapshot`) — deletes another key or clears mp.
func (f *funcFlow) bodyMayInsertUnprovenMapElem(body *ast.BlockStmt, mp canonPath, state flowState, isSnapshot bool, keyVar *types.Var) bool {
	if body == nil || mp.root == nil {
		return false
	}
	mpCID, hasCID := f.containers.lookup(mp)
	sharesMap := func(cand canonPath) bool {
		if cand.equal(mp) {
			return true
		}
		if hasCID {
			if candCID, okC := f.containers.lookup(cand); okC && (f.derivedBacking(mpCID, candCID) || f.derivedBacking(candCID, mpCID)) {
				return true
			}
		}
		if mPID, okM := f.paths.lookupPath(mp); okM {
			if cPID, okC := f.paths.lookupPath(cand); okC {
				if _, linked := state.aliases[makeAliasPair(mPID, cPID)]; linked {
					return true
				}
			}
		}
		return false
	}
	mayInsert := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || mayInsert {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.AssignStmt:
			for i, l := range x.Lhs {
				idx, isIdx := unwrapParen(l).(*ast.IndexExpr)
				if !isIdx || !isMapType(f.info.TypeOf(idx.X)) {
					continue
				}
				baseP, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, idx.X))
				if st != pathOK || !sharesMap(baseP) {
					continue
				}
				if (x.Tok != token.ASSIGN && x.Tok != token.DEFINE) || i >= len(x.Rhs) || !f.isGuaranteedNonNilRHS(x.Rhs[i], state, false) {
					mayInsert = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if idx, isIdx := unwrapParen(x.X).(*ast.IndexExpr); isIdx && isMapType(f.info.TypeOf(idx.X)) {
				if baseP, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, idx.X)); st == pathOK && sharesMap(baseP) {
					mayInsert = true
					return false
				}
			}
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
				return false
			}
			if !isRealCall(f.info, x) {
				if isSnapshot && f.isSnapshotMapDeleteOrClear(x, body, keyVar, sharesMap) {
					mayInsert = true
					return false
				}
				return true
			}
			// Opaque map receiver or map argument (`m.Load()`, `populate(m)`).
			if sel, isSel := unwrapParen(x.Fun).(*ast.SelectorExpr); isSel {
				if finalP, finalT, okR := resolveMethodFinalReceiver(f.info, sel); okR && isMapType(finalT) && sharesMap(finalP) {
					mayInsert = true
					return false
				}
			}
			for _, arg := range x.Args {
				if argP, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, arg)); st == pathOK && argP.isMap && sharesMap(argP) {
					mayInsert = true
					return false
				}
			}
			// Closure taint writing map entries of mp.
			dummyElem := mp.appendSeg(pathSeg{kind: pathSegVarIdx, isMapIndex: true}, "[*]", "[*]", types.Typ[types.Invalid])
			if f.callCanMutatePathViaTaint(x, dummyElem) {
				mayInsert = true
				return false
			}
		}
		return true
	})
	return mayInsert
}

func (f *funcFlow) isSnapshotMapDeleteOrClear(call *ast.CallExpr, body *ast.BlockStmt, kv *types.Var, sharesMap func(canonPath) bool) bool {
	if isBuiltinCall(f.info, call, "clear") && len(call.Args) == 1 {
		baseP, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, call.Args[0]))
		return st == pathOK && sharesMap(baseP)
	}
	if isBuiltinCall(f.info, call, "delete") && len(call.Args) == 2 {
		baseP, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, call.Args[0]))
		if st != pathOK || !sharesMap(baseP) {
			return false
		}
		delID := baseIdentOf(call.Args[1])
		if kv == nil || delID == nil || f.info.ObjectOf(delID) != kv {
			return true
		}
		return f.addrTakenSet[kv] || f.closureWrittenSet[kv] || f.stmtReassignsPrefix(body, bareVarPath(kv))
	}
	return false
}

func (f *funcFlow) stmtReassignsPrefix(body *ast.BlockStmt, target canonPath) bool {
	if body == nil || target.root == nil {
		return false
	}
	reassigned := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || reassigned {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				if id := baseIdentOf(l); id != nil && id.Name != "_" {
					obj := f.info.ObjectOf(id)
					if obj == target.root || target.usesIndexVar(obj) {
						reassigned = true
						return false
					}
					continue
				}
				if _, isStar := unwrapParen(l).(*ast.StarExpr); isStar {
					if lp, st := decomposePath(f.info, l); st == pathOK && target.hasStrictPrefix(lp) {
						reassigned = true
						return false
					}
					continue
				}
				if lp, st := decomposePath(f.info, l); st == pathOK {
					if target.hasPrefix(lp) || target.usesIndexKeyPrefix(lp) {
						reassigned = true
						return false
					}
					// Field-aliasing write (e.g. `b.Headers = nil` inside `for k := range a.Headers`).
					if fld := lp.lastField(); fld != nil {
						lpNoPtr := !lp.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(lp.root)
						targetNoPtr := !target.hasPointerOrMapHop() && !isPackageGlobalVar(target.root)
						lpNonAliasingVal := lpNoPtr && !f.hasAddrTakenValuePrefix(lp)
						targetNonAliasingVal := targetNoPtr && !f.hasAddrTakenValuePrefix(target)
						if (!lpNoPtr || !targetNoPtr || lp.root == target.root) && !lpNonAliasingVal && !targetNonAliasingVal {
							for _, seg := range target.segs {
								if seg.kind == pathSegField && seg.field == fld {
									reassigned = true
									return false
								}
							}
						}
					}
				}
			}
		case *ast.IncDecStmt:
			if lp, st := decomposePath(f.info, x.X); st == pathOK {
				if target.hasPrefix(lp) || target.usesIndexKeyPrefix(lp) {
					reassigned = true
					return false
				}
			}
		}
		return true
	})
	return reassigned
}

func (f *funcFlow) dispatchEdges(blk *cfg.Block, kind blockBranchKind, state flowState, ec *evalCtx) [2]flowState {
	var out [2]flowState
	if !state.reachable {
		return out
	}
	switch kind {
	case branchCond:
		condExpr := blk.Nodes[len(blk.Nodes)-1].(ast.Expr)
		out[0], out[1] = f.cond(condExpr, state, ec, nil)

	case branchSwitch:
		caseExpr := blk.Nodes[len(blk.Nodes)-1].(ast.Expr)
		cc := blk.Succs[0].Stmt.(*ast.CaseClause)
		sw := f.caseToSwitch[cc]
		if sw == nil {
			return out
		}
		if sw.Tag == nil {
			out[0], out[1] = f.cond(caseExpr, state, ec, nil)
		} else if tagBool, isBool := boolConstVal(f.info, sw.Tag); isBool {
			out[0], out[1] = f.condBoolConst(caseExpr, token.EQL, tagBool, state, ec, nil)
		} else {
			base := state.clone()
			f.evalExpr(caseExpr, &base, ec, nil)
			if !base.reachable {
				return out
			}
			if f.switchTagMutatedExpr[caseExpr] {
				f.recordPriorNilCompare(sw.Tag, caseExpr, &base, ec)
				out[0], out[1] = base, base.clone()
			} else {
				out[0], out[1] = f.condEq(sw.Tag, caseExpr, token.EQL, base, ec)
				if targets := f.switchTagEscapedTargets[caseExpr]; !targets.isEmpty() {
					demote := targets.clone()
					demote.intersect(f.escapedProvenDemoteTargets)
					if !demote.isEmpty() {
						out[0].demoteEscapedProven(demote, ec.hardOnly)
						out[1].demoteEscapedProven(demote, ec.hardOnly)
					}
					out[0].knownNil.andNot(targets)
					out[1].knownNil.andNot(targets)
				}
			}
		}

	case branchTypeSwitch:
		out[0] = state.clone()
		out[1] = state.clone()
		cc := blk.Succs[0].Stmt.(*ast.CaseClause)
		sw := f.caseToTypeSwitch[cc]
		// In default mode (Phase 1b), single-type pointer cases (case *T:)
		// mark the implicit case variable policy-trusted non-nil; -strict
		// requires an explicit check for typed-nil interface safety.
		if !ec.hardOnly && !f.cfg.Strict && len(cc.List) == 1 {
			if implObj := f.info.Implicits[cc]; implObj != nil {
				if pid, ok := f.paths.lookupVar(implObj); ok {
					out[0].setDefaultOnlyTrustedNonNil(pid)
				}
			}
		}
		// Single `case nil:` on a type switch over a tracked error variable
		// proves err == nil and unlocks companion error-linked pointers.
		if !ec.hardOnly && len(cc.List) == 1 && isNil(f.info, cc.List[0]) {
			if swExpr := typeSwitchExpr(sw); swExpr != nil {
				if id := baseIdentOf(swExpr); id != nil {
					if obj := f.info.ObjectOf(id); obj != nil {
						f.promoteErrLink(&out[0], obj)
					}
				}
			}
		}

	default:
		for i := range blk.Succs {
			out[i] = state.clone()
		}
	}
	if len(f.blockRangeFuncs) > 0 {
		for i, succ := range blk.Succs {
			if !out[i].reachable {
				continue
			}
			target := f.resolveEdgeTarget(blk, succ)
			for _, rs := range f.exitedRangeOverFuncs(blk, target) {
				f.applyRangeOverFuncEffect(rs, &out[i], ec)
			}
		}
	}
	f.onDispatchImplicitEdges(blk, state, &out, ec)
	return out
}

func (f *funcFlow) transferNode(n ast.Node, in flowState, ec *evalCtx) flowState {
	if n == nil || !in.reachable {
		return in
	}
	if expr, ok := n.(ast.Expr); ok {
		if f.rangeKeyVal[expr] || f.nonPanickingRangeX[expr] {
			// RangeStmt Key/Value targets emitted before KindRangeLoop are applied
			// on entry to KindRangeBody instead; non-panicking array range operands
			// are unevaluated per [R-DEREF].
			return in
		}
		if f.panickingArrayPtrRangeX[expr] {
			out := in.clone()
			f.evalDerefChain(expr, expr.Pos(), &out, ec, true, nil, false)
			return out
		}
	}
	if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
		return f.transferPreSelectComm(stmt, in, ec)
	}

	switch s := n.(type) {
	case *ast.AssignStmt:
		out := f.transferAssign(s, in, ec)
		if sw := f.assignToTypeSwitch[s]; sw != nil && out.reachable {
			f.seedTypeSwitchBindings(sw, &out, ec)
		}
		return out
	case *ast.ValueSpec:
		return f.transferValueSpec(s, in, ec)
	case *ast.ExprStmt:
		return f.transferExprStmt(s, in, ec)
	case *ast.ReturnStmt:
		out := in.clone()
		if len(s.Results) > 0 {
			if lhs := namedResultExprs(f.funcType); len(lhs) > 0 {
				f.transferAssignValues(lhs, s.Results, &out, ec)
				if ec != nil {
					f.applyBlockRangeOverFuncExits(ec.curBlock, &out, ec)
				}
				return out
			}
		}
		f.evalUnsequencedExprs(s.Results, &out, ec, nil)
		if ec != nil {
			f.applyBlockRangeOverFuncExits(ec.curBlock, &out, ec)
		}
		return out
	case *ast.SendStmt:
		out := in.clone()
		f.evalUnsequencedExprs([]ast.Expr{s.Chan, s.Value}, &out, ec, nil)
		if out.reachable {
			f.propagateSendTaint(s, &out)
			f.clearEscapedKnownNil(&out, ec)
		}
		return out
	case *ast.IncDecStmt:
		out := in.clone()
		f.evalLHSTarget(s.X, &out, ec, nil, false)
		if out.reachable {
			f.killOpAssignTarget(s.X, out.clone(), &out, ec)
		}
		return out
	case *ast.GoStmt:
		out := in.clone()
		// Evaluate callee and argument subexpressions synchronously once, then
		// apply conservative concurrent kills for the launched goroutine call
		// without adopting IIFE exit state.
		f.evalCallExpr(s.Call, &out, ec, nil, false)
		if out.reachable {
			if isRealCall(f.info, s.Call) {
				f.applyCallEffects(s.Call, &out, ec, nil)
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
		f.evalCallExpr(s.Call, &out, ec, nil, false)
		return out
	case ast.Expr:
		out := in.clone()
		f.evalExpr(s, &out, ec, nil)
		return out
	default:
		return in
	}
}

// transferPreSelectComm evaluates channel and send-value expressions before a
// select statement blocks, without prematurely killing receive LHS variables
// whose case may not be chosen.
func (f *funcFlow) transferPreSelectComm(stmt ast.Stmt, in flowState, ec *evalCtx) flowState {
	out := in.clone()
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		f.evalUnsequencedExprs(s.Rhs, &out, ec, nil)
	case *ast.SendStmt:
		f.evalUnsequencedExprs([]ast.Expr{s.Chan, s.Value}, &out, ec, nil)
	case *ast.ExprStmt:
		f.evalExpr(s.X, &out, ec, nil)
	}
	return out
}

func (f *funcFlow) transferExprStmt(s *ast.ExprStmt, in flowState, ec *evalCtx) flowState {
	if bareTestifyAssertCall(f.info, s) != nil {
		out := in.clone()
		prevSuppress := ec.suppressPriorNilCheck
		ec.suppressPriorNilCheck = true
		f.evalExpr(s.X, &out, ec, nil)
		ec.suppressPriorNilCheck = prevSuppress
		return out
	}
	call, ok := unwrapParen(s.X).(*ast.CallExpr)
	if !ok {
		out := in.clone()
		f.evalExpr(s.X, &out, ec, nil)
		return out
	}
	kind, targetArg := classifyTestifyCall(f.info, call)
	switch kind {
	case testifyRequireTrue:
		whenTrue, _ := f.evalTestifyBoolCall(call, targetArg, in, ec, nil)
		return whenTrue
	case testifyRequireFalse:
		_, whenFalse := f.evalTestifyBoolCall(call, targetArg, in, ec, nil)
		return whenFalse
	case testifyRequireNotNil, testifyRequireNil, testifyRequireNoError:
		whenTrue, _ := f.evalTestifyValueCall(call, kind, targetArg, in, ec, nil)
		return whenTrue
	}

	out := in.clone()
	f.evalExpr(s.X, &out, ec, nil)
	return out
}

func (f *funcFlow) seedTypeSwitchBindings(sw *ast.TypeSwitchStmt, state *flowState, ec *evalCtx) {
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
		f.killVar(state, implObj, ec)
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
	f.applyTypeSwitchPolicy(sw, state, ec)
}

func (f *funcFlow) transferAssign(s *ast.AssignStmt, in flowState, ec *evalCtx) flowState {
	out := in.clone()
	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		if !f.anyExprHasCallOrRecv(s.Lhs) && !f.anyExprHasCallOrRecv(s.Rhs) {
			for _, r := range s.Rhs {
				if !out.reachable {
					return out
				}
				f.evalExpr(r, &out, ec, nil)
			}
			for _, l := range s.Lhs {
				if !out.reachable {
					return out
				}
				f.evalLHSTarget(l, &out, ec, nil, false)
			}
		} else {
			f.runPhasedEval(&out, ec, func() {
				for _, l := range s.Lhs {
					if !out.reachable {
						return
					}
					f.evalSequencedOps(l, &out, ec, nil)
				}
				for _, r := range s.Rhs {
					if !out.reachable {
						return
					}
					f.evalSequencedOps(r, &out, ec, nil)
				}
			}, func() {
				for _, r := range s.Rhs {
					if !out.reachable {
						return
					}
					f.evalRemainingOps(r, &out, ec, nil)
				}
				for _, l := range s.Lhs {
					if !out.reachable {
						return
					}
					f.evalLHSTarget(l, &out, ec, nil, true)
				}
			})
		}
		if out.reachable {
			preMut := out.clone()
			for _, l := range s.Lhs {
				f.killOpAssignTarget(l, preMut, &out, ec)
			}
		}
		return out
	}

	f.transferAssignValues(s.Lhs, s.Rhs, &out, ec)
	return out
}

func namedResultExprs(ft *ast.FuncType) []ast.Expr {
	if ft == nil || ft.Results == nil {
		return nil
	}
	var lhs []ast.Expr
	for _, field := range ft.Results.List {
		if len(field.Names) == 0 {
			return nil
		}
		for _, name := range field.Names {
			lhs = append(lhs, name)
		}
	}
	return lhs
}

func (f *funcFlow) transferValueSpec(spec *ast.ValueSpec, in flowState, ec *evalCtx) flowState {
	out := in.clone()
	lhs := make([]ast.Expr, len(spec.Names))
	for i, name := range spec.Names {
		lhs[i] = name
	}
	f.transferAssignValues(lhs, spec.Values, &out, ec)
	return out
}

func (f *funcFlow) refinableBoolAssignObj(lhs, rhs ast.Expr) (types.Object, bool) {
	if !canRefineBoolExpr(rhs) {
		return nil, false
	}
	id := baseIdentOf(lhs)
	if id == nil || id.Name == "_" {
		return nil, false
	}
	lhsObj := f.info.ObjectOf(id)
	if lhsObj == nil || !isBoolType(lhsObj.Type()) {
		return nil, false
	}
	return lhsObj, true
}

func (f *funcFlow) isRefinableBoolAssignSlot(lhs, rhs ast.Expr) bool {
	_, ok := f.refinableBoolAssignObj(lhs, rhs)
	return ok
}

type rhsSlot struct {
	effects            map[types.Object]bool
	boolFacts          boolOutcomeFacts
	boolPreSlot        flowState
	hasBoolOutcome     bool
	errorsAsRestore    errorsAsRestore
	hasErrorsAsRestore bool
	boolInPhase1       bool
	boolLHSEscaped     bool
}

func (f *funcFlow) evalBoolAssignRHSSlot(r ast.Expr, out *flowState, ec *evalCtx, slot *rhsSlot, lhsEscaped bool) {
	facts, preSlot, eaRestore, hasRestore := f.evalBoolAssignRHS(r, out, ec, slot.effects, lhsEscaped)
	slot.boolFacts = facts
	slot.boolPreSlot = preSlot
	slot.hasBoolOutcome = true
	slot.errorsAsRestore = eaRestore
	slot.hasErrorsAsRestore = hasRestore
}

func (f *funcFlow) transferAssignValues(lhs, rhs []ast.Expr, out *flowState, ec *evalCtx) {
	lhsEffects := make(map[types.Object]bool)
	slots := make([]rhsSlot, len(rhs))

	evalLHS := func() {
		for _, l := range lhs {
			if !out.reachable {
				return
			}
			f.evalLHSTarget(l, out, ec, lhsEffects, false)
		}
	}
	evalRHS := func() {
		for i, r := range rhs {
			if !out.reachable {
				return
			}
			slot := &slots[i]
			slot.effects = make(map[types.Object]bool)
			if len(lhs) == len(rhs) {
				if lhsObj, ok := f.refinableBoolAssignObj(lhs[i], r); ok {
					f.evalBoolAssignRHSSlot(r, out, ec, slot, f.escapedBoolObjs[lhsObj])
					continue
				}
			}
			f.evalExpr(r, out, ec, slot.effects)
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
		f.evalAssignOperandsPhased(lhs, rhs, out, ec, lhsEffects, slots)
	}
	if !out.reachable {
		return
	}

	allEffects := make(map[types.Object]bool, len(lhsEffects))
	for obj := range lhsEffects {
		allEffects[obj] = true
	}
	for i := range slots {
		for obj := range slots[i].effects {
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
	var lhsKilledPaths bitSet
	for i, l := range lhs {
		// Direct self-append (`items = append(items, ...)`) preserves existing
		// [0, len(items)) per-index facts, check history, postReportNonNil, and
		// element links per [R-COPY]; do NOT kill items.* here!
		if len(lhs) == len(rhs) && f.isDirectSelfAppend(l, rhs[i]) {
			if id := baseIdentOf(l); id != nil && id.Name != "_" {
				if obj := f.info.ObjectOf(id); obj != nil {
					out.deleteHolderSubtree(holderKey{root: obj})
					out.deleteAddrSubtree(holderKey{root: obj})
					out.deleteHolderAliasSubtree(holderKey{root: obj})
					lhsKilled[obj] = true
				}
			}
			continue
		}
		if id := baseIdentOf(l); id != nil && id.Name != "_" {
			if obj := f.info.ObjectOf(id); obj != nil {
				if v, okV := obj.(*types.Var); okV {
					_, isSt := v.Type().Underlying().(*types.Struct)
					f.recordPrefixKillPolicy(out, bareVarPath(v), l.Pos(), isSt, ec)
				}
				f.killVar(out, obj, ec)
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
			if tp, st := decomposePath(f.info, l); st == pathOK {
				f.recordPrefixKillPolicy(out, tp, l.Pos(), true, ec)
				subPids := f.paths.strictSubPaths(tp)
				lhsKilledPaths.union(subPids)
				f.killPaths(out, subPids, ec)
			}
			var rhsExpr ast.Expr
			if len(lhs) == len(rhs) {
				rhsExpr = rhs[i]
			}
			f.killIndirectWriteWithAddrState(l, rhsExpr, preAssign, allEffects, out, ec, lhsKilled)
			continue
		}
		if tp, st := decomposePath(f.info, l); st == pathOK {
			_, isSt := tp.typ.Underlying().(*types.Struct)
			f.recordPrefixKillPolicy(out, tp, l.Pos(), isSt, ec)
			lhsKilledPaths.union(f.paths.pathsDependingOnPrefix(tp))
			f.killPathPrefix(out, tp, ec)
		}
	}

	if len(rhs) == 0 {
		for _, l := range lhs {
			if id := baseIdentOf(l); id != nil && id.Name != "_" {
				obj := f.info.ObjectOf(id)
				if pid, ok := f.paths.lookupVar(obj); ok {
					out.knownNil.set(pid)
				} else if v, ok := obj.(*types.Var); ok && isBoolType(v.Type()) && !f.escapedBoolObjs[v] {
					out.setInfeasibleTrueBool(v)
				}
				f.seedZeroValueDecl(l, out)
				if ec == nil || !ec.hardOnly {
					if v, ok := obj.(*types.Var); ok && v.Type() != nil {
						f.applyZeroValuePolicy(bareVarPath(v), v.Type(), id.Pos(), false, out, nil)
					}
				}
			}
		}
		return
	}
	isDefineStmt := false
	if ec != nil && ec.curBlock != nil && ec.curNodeIdx >= 0 && ec.curNodeIdx < len(ec.curBlock.Nodes) {
		switch stmt := ec.curBlock.Nodes[ec.curNodeIdx].(type) {
		case *ast.AssignStmt:
			isDefineStmt = stmt.Tok == token.DEFINE
		case *ast.ValueSpec:
			isDefineStmt = true
		}
	}
	if len(lhs) == len(rhs) {
		for i := range lhs {
			isReassign := !isDefineStmt
			if isDefineStmt {
				if id := baseIdentOf(lhs[i]); id != nil && f.info.Defs[id] == nil {
					// Short variable declaration `a, b := ...` where `a` is an already-declared variable!
					isReassign = true
				}
			}
			siblingHasCallOrRecv := lhsHasCallOrRecv || rhsCallCount > 1 || (rhsCallCount == 1 && firstRHSCall != i)
			f.applySingleAssign(singleAssignInput{
				lhs:                  lhs[i],
				rhs:                  rhs[i],
				isReassign:           isReassign,
				allLHS:               lhs,
				allRHS:               rhs,
				preAssign:            preAssign,
				lhsKilled:            lhsKilled,
				lhsKilledPaths:       lhsKilledPaths,
				lhsEffects:           lhsEffects,
				rhsSlots:             slots,
				allEffects:           allEffects,
				clearedPrefixes:      clearedPrefixes,
				slot:                 i,
				rhsSnap:              rhsSnaps[i],
				siblingHasCallOrRecv: siblingHasCallOrRecv,
			}, out, ec)
		}
		if len(lhs) >= 2 {
			f.syncMultiAssignLinkedSubPaths(lhs, rhs, lhsKilled, out, ec)
		}
		return
	}
	if len(lhs) >= 2 && len(rhs) == 1 {
		f.applyMultiAssign(lhs, rhs[0], preAssign, lhsKilled, allEffects, rhsSnaps[0], clearedPrefixes, out, ec)
		f.applyMultiAssignPolicy(lhs, rhs[0], preAssign, out, ec)
	}
}

func (f *funcFlow) evalBoolAssignRHS(
	r ast.Expr,
	out *flowState,
	ec *evalCtx,
	slot map[types.Object]bool,
	lhsEscaped bool,
) (boolOutcomeFacts, flowState, errorsAsRestore, bool) {
	preSlot := out.clone()
	inner, negated := peelBoolNegation(f.info, r)
	if call, ok := inner.(*ast.CallExpr); ok {
		if targetID := errorsAsTarget(f.info, call); targetID != nil {
			argMask := f.evalCallCalleeAndArgs(call, call.Args, out, ec, slot)
			if !out.reachable {
				return boolOutcomeFacts{}, preSlot, errorsAsRestore{}, false
			}
			hardOnly := ec != nil && ec.hardOnly
			var targetPID pathID
			var hasTarget bool
			var saved errorsAsRestore
			if targetObj := f.info.ObjectOf(targetID); targetObj != nil {
				if pid, found := f.paths.lookupVar(targetObj); found {
					targetPID = pid
					hasTarget = true
					saved = f.captureErrorsAsRestore(*out, pid, hardOnly)
					saved.onTrue = negated
				}
			}
			f.applySingleCallSideEffects(call, out, argMask, ec, slot)
			var facts boolOutcomeFacts
			if hasTarget && !hardOnly {
				if negated {
					facts.falseNonNil.set(targetPID)
				} else {
					facts.okNonNil.set(targetPID)
				}
			}
			return facts, preSlot, saved, hasTarget && !saved.isEmpty()
		}
	}

	var copiedRestore errorsAsRestore
	hasCopied := false
	if id, ok := inner.(*ast.Ident); ok {
		if srcObj := f.info.ObjectOf(id); srcObj != nil {
			if saved, found := preSlot.errorsAsRestores[srcObj]; found && !saved.isEmpty() {
				copiedRestore = saved
				copiedRestore.onTrue = saved.onTrue != negated
				hasCopied = true
			}
		}
	}

	var tState, fState flowState
	slotKilled := f.withKilledPaths(ec, func(subEC *evalCtx) {
		tState, fState = f.cond(r, *out, subEC, slot)
	})
	facts := diffBoolOutcomeFacts(preSlot, tState, fState, lhsEscaped)
	refineNilCheckOutcomeFacts(preSlot, &facts, ec, func(base flowState, pureEC *evalCtx) (flowState, flowState) {
		return f.cond(r, base, pureEC, nil)
	})
	mergePolicyStrippedSoftFacts(preSlot, &facts, ec, lhsEscaped, func(base flowState, pureEC *evalCtx) (flowState, flowState) {
		return f.cond(r, base, pureEC, nil)
	})
	*out = meetFlowState(tState, fState)
	f.restoreUnmutatedPolicyTrusted(preSlot, out, slot, slotKilled)
	f.restoreUnmutatedPostReportNonNil(preSlot, out, slot, slotKilled)
	if hasCopied {
		// Preserve errorsAsRestore semantics on bool copy/negation without
		// leaking silent knownNil into trueNilLinks/falseNilLinks (or check
		// links) or fabricating postReportNonNil on the unchecked out state.
		clearCopiedTarget := func(pid pathID) {
			facts.trueNil.clear(pid)
			facts.falseNil.clear(pid)
			facts.trueNilCheck.clear(pid)
			facts.falseNilCheck.clear(pid)
			facts.okProven.clear(pid)
			facts.falseProven.clear(pid)
			if !preSlot.postReportNonNil.has(pid) {
				out.postReportNonNil.clear(pid)
			}
		}
		clearCopiedTarget(copiedRestore.target)
		for spid := range copiedRestore.subPaths {
			clearCopiedTarget(spid)
		}
	}
	return facts, preSlot, copiedRestore, hasCopied
}

func (f *funcFlow) evalAssignOperandsPhased(
	lhs, rhs []ast.Expr,
	out *flowState,
	ec *evalCtx,
	lhsEffects map[types.Object]bool,
	slots []rhsSlot,
) {
	if len(lhs) == len(rhs) {
		for i, r := range rhs {
			if lhsObj, ok := f.refinableBoolAssignObj(lhs[i], r); ok {
				slots[i].boolLHSEscaped = f.escapedBoolObjs[lhsObj]
				if f.isSequencedCondExpr(r) {
					slots[i].boolInPhase1 = true
				}
			}
		}
	}

	f.runPhasedEval(out, ec, func() {
		// Phase 1: run sequenced ops across LHS then RHS in left-to-right order.
		for _, l := range lhs {
			if !out.reachable {
				return
			}
			f.evalSequencedOps(l, out, ec, lhsEffects)
		}
		for i, r := range rhs {
			if !out.reachable {
				return
			}
			slot := &slots[i]
			slot.effects = make(map[types.Object]bool)
			if slot.boolInPhase1 {
				f.evalBoolAssignRHSSlot(r, out, ec, slot, slot.boolLHSEscaped)
			} else {
				f.evalSequencedOps(r, out, ec, slot.effects)
			}
		}
	}, func() {
		// Phase 2: check remaining unsequenced dereferences across RHS then LHS.
		for i, r := range rhs {
			if !out.reachable {
				return
			}
			slot := &slots[i]
			if slot.boolInPhase1 {
				continue
			}
			if len(lhs) == len(rhs) && f.isRefinableBoolAssignSlot(lhs[i], r) {
				if !f.exprHasSequencedOp(r) {
					f.evalBoolAssignRHSSlot(r, out, ec, slot, slot.boolLHSEscaped)
				} else {
					f.evalRemainingOps(r, out, ec, slot.effects)
					if out.reachable {
						if bin, ok := unwrapParen(r).(*ast.BinaryExpr); ok && (bin.Op == token.EQL || bin.Op == token.NEQ) {
							preSlot := out.clone()
							tState, fState := f.condEq(bin.X, bin.Y, bin.Op, *out, ec)
							facts := diffBoolOutcomeFacts(preSlot, tState, fState, slot.boolLHSEscaped)
							refineNilCheckOutcomeFacts(preSlot, &facts, ec, func(base flowState, pureEC *evalCtx) (flowState, flowState) {
								return f.condEq(bin.X, bin.Y, bin.Op, base, pureEC)
							})
							mergePolicyStrippedSoftFacts(preSlot, &facts, ec, slot.boolLHSEscaped, func(base flowState, pureEC *evalCtx) (flowState, flowState) {
								return f.condEq(bin.X, bin.Y, bin.Op, base, pureEC)
							})
							slot.boolFacts = facts
							slot.boolPreSlot = preSlot
							slot.hasBoolOutcome = true
						}
					}
				}
			} else {
				f.evalRemainingOps(r, out, ec, slot.effects)
			}
		}
		for _, l := range lhs {
			if !out.reachable {
				return
			}
			f.evalLHSTarget(l, out, ec, lhsEffects, true)
		}
	})
}

type singleAssignInput struct {
	lhs                  ast.Expr
	rhs                  ast.Expr
	isReassign           bool
	allLHS               []ast.Expr
	allRHS               []ast.Expr
	preAssign            flowState
	lhsKilled            map[types.Object]bool
	lhsKilledPaths       bitSet
	lhsEffects           map[types.Object]bool
	rhsSlots             []rhsSlot
	allEffects           map[types.Object]bool
	clearedPrefixes      []holderKey
	slot                 int
	rhsSnap              holderSubtree
	siblingHasCallOrRecv bool
}

// otherLHSWrittenObjs returns the set of root variables written by value in any
// other slot j != slot of a multi-assignment (bare writes `v = ...` or value
// subpath writes `v.Field = ...` / `v[0] = ...` without pointer indirection).
func (f *funcFlow) otherLHSWrittenObjs(allLHS []ast.Expr, slot int) map[types.Object]bool {
	if len(allLHS) < 2 {
		return nil
	}
	var res map[types.Object]bool
	for j, other := range allLHS {
		if j == slot || isBlankIdent(other) {
			continue
		}
		if id := baseIdentOf(other); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil {
				if res == nil {
					res = make(map[types.Object]bool, len(allLHS)-1)
				}
				res[obj] = true
			}
			continue
		}
		if op, st := decomposePath(f.info, other); st == pathOK && op.root != nil && op.isValueSubpathFrom(0, op.root.Type()) {
			if res == nil {
				res = make(map[types.Object]bool, len(allLHS)-1)
			}
			res[op.root] = true
		}
	}
	return res
}

type multiAssignScope struct {
	allLHS []ast.Expr
	allRHS []ast.Expr
	slot   int
}

func (m multiAssignScope) active() bool {
	return len(m.allLHS) >= 2
}

// extractLHSElemWrite extracts container element write metadata from an LHS
// expression, handling both stable decomposed paths (`ys[0]`, `m2["a"]`) and
// non-stable / resliced / converted index targets (`ys[i+1]`, `xs[1:][0]`,
// `MySlice(xs)[0]`, `k.Arr[:][0]`).
func (f *funcFlow) extractLHSElemWrite(expr ast.Expr) (parent canonPath, seg pathSeg, hasSeg, partial, ok bool) {
	if expr == nil || f.info == nil {
		return canonPath{}, pathSeg{}, false, false, false
	}
	u := unwrapParen(expr)
	if p, st := decomposePath(f.info, u); st == pathOK && p.root != nil && len(p.segs) > 0 {
		last := p.segs[len(p.segs)-1]
		if last.kind != pathSegField {
			if par, okP := p.parentPath(); okP && isContainerType(par.typ) {
				return par, last, true, false, true
			}
		}
		return canonPath{}, pathSeg{}, false, false, false
	}
	idx, isIdx := u.(*ast.IndexExpr)
	if !isIdx {
		return canonPath{}, pathSeg{}, false, false, false
	}
	if isMapType(f.info.TypeOf(idx.X)) {
		if mp, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, idx.X)); st == pathOK && isContainerType(mp.typ) {
			if s, _, _, okS := resolveStableIndex(f.info, idx.Index, true); okS {
				s.isMapIndex = true
				return mp, s, true, false, true
			}
			return mp, pathSeg{}, false, false, true
		}
		return canonPath{}, pathSeg{}, false, false, false
	}
	if sp, _, shifted, okS := unwrapSharedSliceTargetOffset(f.info, idx.X); okS {
		if !shifted {
			if s, _, _, okIdx := resolveStableIndex(f.info, idx.Index, false); okIdx {
				return sp, s, true, false, true
			}
		}
		return sp, pathSeg{}, false, shifted, true
	}
	if ap, st := decomposePath(f.info, idx.X); st == pathOK && isContainerType(ap.typ) {
		return ap, pathSeg{}, false, false, true
	}
	return canonPath{}, pathSeg{}, false, false, false
}

// containersShareOrMayAliasBacking reports whether containers a and b refer to
// the same or potentially overlapping backing storage (equal path, live
// slice/map alias, derivedBacking, or speculativeExternalAlias).
func (f *funcFlow) containersShareOrMayAliasBacking(a, b canonPath, preAssign flowState) bool {
	if !compatibleContainers(a, b) {
		return false
	}
	if a.equal(b) {
		return true
	}
	if a.isMap && b.isMap && f.paths != nil && len(preAssign.aliases) > 0 {
		if p1, ok1 := f.paths.lookupPath(a); ok1 {
			if p2, ok2 := f.paths.lookupPath(b); ok2 {
				if _, linked := preAssign.aliases[makeAliasPair(p1, p2)]; linked {
					return true
				}
			}
		}
	}
	if f.containers != nil {
		c1, ok1 := f.containers.lookup(a)
		c2, ok2 := f.containers.lookup(b)
		if ok1 && ok2 {
			if f.derivedBacking(c1, c2) || f.speculativeExternalAlias(c1, c2) {
				return true
			}
			if len(preAssign.sliceAliases) > 0 {
				if _, linked := preAssign.sliceAliases[makeAliasPair(c1, c2)]; linked {
					return true
				}
			}
			return false
		}
	}
	return !f.isPhase0FreshLocalContainer(a) && !f.isPhase0FreshLocalContainer(b)
}

// containersMayAliasElem reports whether writing an element of otherParent
// (at optional segment otherSeg, with partial reslice flag otherPartial) may
// clobber element prefParent[prefSeg].
func (f *funcFlow) containersMayAliasElem(
	prefParent, otherParent canonPath,
	prefSeg, otherSeg pathSeg,
	hasOtherSeg, otherPartial bool,
	preAssign flowState,
) bool {
	if !compatibleContainers(prefParent, otherParent) {
		return false
	}
	distinctConst := prefSeg.kind == pathSegConstIdx && hasOtherSeg && otherSeg.kind == pathSegConstIdx && prefSeg.indexKey != otherSeg.indexKey
	mayAlias, sameHeader := f.containerParentsMayAlias(prefParent, otherParent, preAssign)
	if !mayAlias {
		_, isValArrA := isArrayType(prefParent.typ)
		_, isValArrB := isArrayType(otherParent.typ)
		if (!isValArrA || !isValArrB) && f.containersShareOrMayAliasBacking(prefParent, otherParent, preAssign) {
			mayAlias = true
		}
	}
	if !mayAlias {
		return false
	}
	if sameHeader {
		if otherPartial && !prefParent.isMap {
			return true
		}
		return !distinctConst
	}
	if prefParent.isMap && otherParent.isMap {
		return !distinctConst
	}
	// Slices/arrays with derivedBacking/demoted/speculative aliases may have
	// shifted offsets (e.g. `ys := xs[1:]`, where `ys[0]` is `xs[1]`).
	return true
}

// elemWriteMayMutateIndexKey reports whether writing an element of container
// otherParent (or a derivedBacking array container of otherParent) mutates a
// value array map key referenced by tp (e.g. `s := k.Arr[:]; s[0], m[k] = 1, &T{}`).
func (f *funcFlow) elemWriteMayMutateIndexKey(otherParent, tp canonPath) bool {
	if otherParent.root == nil || tp.root == nil {
		return false
	}
	hasIdxVar := false
	for _, seg := range tp.segs {
		if seg.indexVar != nil {
			hasIdxVar = true
			break
		}
	}
	if !hasIdxVar {
		return false
	}
	checkArr := func(arrP canonPath) bool {
		if _, isArr := isArrayType(arrP.typ); !isArr {
			return false
		}
		if tp.usesIndexKeyPrefix(arrP) {
			return true
		}
		if fld := arrP.lastField(); fld != nil {
			noPtr := !arrP.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(arrP.root)
			nonAliasing := noPtr && !f.hasAddrTakenValuePrefix(arrP)
			if f.pathIndexKeyMayAliasFieldWrite(tp, fld, arrP, noPtr, nonAliasing) {
				return true
			}
		}
		return false
	}
	if checkArr(otherParent) {
		return true
	}
	if f.cMeta != nil && f.containers != nil {
		if cid, okC := f.containers.lookup(otherParent); okC {
			for otherIdx, cp := range f.containers.paths {
				if otherCID := pathID(otherIdx); otherCID != cid && f.derivedBacking(cid, otherCID) {
					if checkArr(cp) {
						return true
					}
				}
			}
		}
	}
	return false
}

func compatibleContainerTypes(a, b types.Type) bool {
	famA := containerFamily(a)
	famB := containerFamily(b)
	if famA == 0 || famA != famB {
		return false
	}
	if famA == 2 {
		return sameUnderlyingType(a, b)
	}
	return sameUnderlyingType(containerElemType(a), containerElemType(b))
}

func (f *funcFlow) isUnescapedFreshLocalPtr(obj types.Object) bool {
	if obj == nil || f.cMeta == nil {
		return false
	}
	return f.cMeta.unescapedFreshLocalPtr[obj]
}

func (f *funcFlow) derefContainerMayAlias(contType types.Type, cp canonPath) bool {
	if contType == nil || cp.root == nil || !compatibleContainerTypes(contType, cp.typ) {
		return false
	}
	if f.isUnescapedLocalStorageContainer(cp) {
		return false
	}
	if f.cMeta != nil && f.containers != nil && cp.isBare() && f.localDefs[cp.root] && !f.funcSigDefs[cp.root] && !isPackageGlobalVar(cp.root) {
		if cid, okC := f.containers.lookup(cp); okC && !f.cMeta.compDerefReachable[cid] {
			return false
		}
	}
	if _, isArr := isArrayType(cp.typ); isArr && !cp.hasPointerOrMapHop() && !isPackageGlobalVar(cp.root) {
		if !f.addrTakenSet[cp.root] && !f.addrTakenAnySet[cp.root] &&
			(f.cMeta == nil || (!f.cMeta.elementAliased[cp.root] && !f.cMeta.elemAddrTakenRoot[cp.root] && !f.cMeta.escapedContainers[cp.root])) {
			return false
		}
	}
	return true
}

func (f *funcFlow) canPreserveDistinctConstIdxForDeref(contType types.Type, cp canonPath) bool {
	if contType == nil || cp.root == nil {
		return false
	}
	if cp.isMap {
		return true
	}
	if _, isArr := isArrayType(contType); isArr {
		return true
	}
	if _, isArrPtr := isArrayPtrType(contType); isArrPtr {
		return true
	}
	if f.cMeta == nil || f.cMeta.hasEscapedSlicePtrOrUnsafe {
		return false
	}
	elemT := containerElemType(cp.typ)
	for _, st := range f.cMeta.shiftedSliceElemTypes {
		if sameUnderlyingType(st, elemT) {
			return false
		}
	}
	if !cp.isBare() || !f.localDefs[cp.root] || f.funcSigDefs[cp.root] || isPackageGlobalVar(cp.root) {
		return false
	}
	if f.containers != nil {
		if cid, okC := f.containers.lookup(cp); okC {
			return !f.cMeta.compExternallyEscaped[cid]
		}
	}
	return !f.cMeta.externallyEscapedContainers[cp.root] && !f.cMeta.elemAddrTakenRoot[cp.root] && !f.cMeta.elementAliased[cp.root]
}

// syncMultiAssignLinkedSubPaths propagates sibling-slot proven non-nil subpath
// facts across newly established undemoted header/pointer/map aliases after all
// slots of a multi-assignment complete (e.g. `xs[0], ys = &T{}, xs` or
// `ys, xs[0] = xs, &T{}` on maps, slices, or pointers).
func (f *funcFlow) syncMultiAssignLinkedSubPaths(
	lhs, rhs []ast.Expr,
	lhsKilled map[types.Object]bool,
	out *flowState,
	ec *evalCtx,
) {
	if out == nil || !out.reachable || f.paths == nil {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	for i := range lhs {
		if isBlankIdent(lhs[i]) || rhs[i] == nil {
			continue
		}
		dstP, stD := decomposePath(f.info, lhs[i])
		srcP, stS := decomposePath(f.info, unwrapParen(rhs[i]))
		if stD != pathOK || stS != pathOK || dstP.equal(srcP) || srcP.usesAnyObj(lhsKilled) {
			continue
		}
		linked := false
		if (dstP.isPtr || dstP.isMap) && (srcP.isPtr || srcP.isMap) && len(out.aliases) > 0 {
			if dPID, okD := f.paths.lookupPath(dstP); okD {
				if sPID, okS := f.paths.lookupPath(srcP); okS {
					if mask, exists := out.aliases[makeAliasPair(dPID, sPID)]; exists && mask.isUndemoted() {
						linked = true
					}
				}
			}
		} else if isSliceType(dstP.typ) && isSliceType(srcP.typ) && f.containers != nil && len(out.sliceAliases) > 0 {
			if dCID, okD := f.containers.lookup(dstP); okD {
				if sCID, okS := f.containers.lookup(srcP); okS {
					if mask, exists := out.sliceAliases[makeAliasPair(dCID, sCID)]; exists && mask.isUndemoted() {
						linked = true
					}
				}
			}
		}
		if !linked {
			continue
		}
		f.paths.strictSubPaths(dstP).forEach(func(dstSubPID pathID) {
			dp := f.paths.pathOf(dstSubPID)
			sp, okR := srcP.appendSuffix(dp, len(dstP.segs))
			if !okR {
				return
			}
			srcSubPID, okS := f.paths.lookupPath(sp)
			if !okS || srcSubPID == dstSubPID {
				return
			}
			if out.isHardProvenNonNil(srcSubPID) {
				out.setProvenNonNil(dstSubPID)
				out.addAlias(dstSubPID, srcSubPID, linkU)
			} else if !hardOnly && out.nonNil.has(srcSubPID) {
				if !out.isHardProvenNonNil(dstSubPID) {
					if out.defaultOnlyTrusted.has(srcSubPID) {
						out.setDefaultOnlyTrustedNonNil(dstSubPID)
					} else {
						out.setPolicyTrustedNonNil(dstSubPID)
					}
				}
				out.addAlias(dstSubPID, srcSubPID, linkU)
			}
		})
	}
}

func (f *funcFlow) containersShareSameHeader(a, b canonPath, preAssign flowState) bool {
	if a.equal(b) {
		return true
	}
	if a.isMap && b.isMap && f.paths != nil && len(preAssign.aliases) > 0 {
		if p1, ok1 := f.paths.lookupPath(a); ok1 {
			if p2, ok2 := f.paths.lookupPath(b); ok2 {
				if mask, linked := preAssign.aliases[makeAliasPair(p1, p2)]; linked && mask.isUndemoted() {
					return true
				}
			}
		}
	}
	if isSliceType(a.typ) && isSliceType(b.typ) && f.containers != nil && len(preAssign.sliceAliases) > 0 {
		if c1, ok1 := f.containers.lookup(a); ok1 {
			if c2, ok2 := f.containers.lookup(b); ok2 {
				if mask, linked := preAssign.sliceAliases[makeAliasPair(c1, c2)]; linked && mask.isUndemoted() {
					return true
				}
			}
		}
	}
	return false
}

// otherLHSMutatesContainerBacking reports whether any other slot j != ms.slot
// of a multi-assignment mutates the backing storage of container srcP (e.g.
// `xs[0], ys = nil, xs`, `ys, xs[0] = xs, nil`, `zs := xs; zs[0], ys = nil, xs`,
// `(*p)[0], ys = nil, xs`, `zs, ys = S(append(xs[:0], nil)), xs`,
// `m[0], m2 = nil, m`, or `arr[0], p = nil, &arr`). When includeValueArray is
// false, value arrays return false because assigning a value array snapshots
// its elements before LHS writes execute.
func (f *funcFlow) otherLHSMutatesContainerBacking(
	ms multiAssignScope,
	srcP canonPath,
	preAssign flowState,
	includeValueArray bool,
) bool {
	return f.adjustCopiedContainerFactForMultiAssign(nil, ms, srcP, preAssign, false, includeValueArray, 0)
}

// adjustCopiedContainerFactForMultiAssign refines a copied containerFact for
// srcP across sibling LHS writes and sibling non-fresh append calls in ms,
// preserving unaffected constant indices, reslice offsets below minAffectedIdx,
// and guaranteed-non-nil sibling element writes. When fact is nil, it probes
// and returns true on the first matching backing mutation.
func (f *funcFlow) adjustCopiedContainerFactForMultiAssign(
	fact *containerFact,
	ms multiAssignScope,
	srcP canonPath,
	preAssign flowState,
	hardOnly, includeValueArray bool,
	minAffectedIdx int64,
) bool {
	if !ms.active() || srcP.root == nil || !isContainerType(srcP.typ) {
		return false
	}
	if _, isArr := isArrayType(srcP.typ); isArr && !includeValueArray {
		return false
	}
	mutated := false

	applyElemEffect := func(mustSameHeader, preserveDistinct bool, constIdx int, hasConstIdx, g1a, g1b, isLitNil, isKN bool) {
		mutated = true
		if fact == nil {
			return
		}
		if (mustSameHeader || preserveDistinct) && hasConstIdx && !srcP.isMap && minAffectedIdx > 0 && int64(constIdx) < minAffectedIdx {
			return
		}
		preAll := fact.allElemsHard || fact.allElemsSoft
		if !isKN {
			fact.allElemsKnownNil = false
		}
		if g1a {
			if mustSameHeader && hasConstIdx && !srcP.isMap && constIdx < 64 {
				fact.initConst.set(pathID(constIdx))
				fact.softInitConst.set(pathID(constIdx))
				fact.promoteIfComplete()
			}
			fact.normalize()
			return
		}
		if srcP.isMap {
			fact.allElemsHard = false
			if !g1b {
				fact.allElemsSoft = false
			} else if !hardOnly && preAll {
				fact.allElemsSoft = true
			}
			fact.normalize()
			return
		}
		if (mustSameHeader || preserveDistinct) && hasConstIdx {
			fact.allElemsHard = false
			wasHardOrSoft := preAll
			if constIdx < 64 {
				wasHardOrSoft = wasHardOrSoft || fact.initConst.has(pathID(constIdx)) || fact.softInitConst.has(pathID(constIdx))
				fact.initConst.clear(pathID(constIdx))
			}
			if !g1b {
				fact.allElemsSoft = false
				if constIdx < 64 {
					fact.softInitConst.clear(pathID(constIdx))
				}
			} else if !hardOnly {
				if preAll {
					fact.allElemsSoft = true
				}
				if constIdx < 64 && (mustSameHeader || wasHardOrSoft) {
					fact.softInitConst.set(pathID(constIdx))
				}
			}
			if isLitNil {
				fact.knownZeroInit = true
			}
			fact.normalize()
			return
		}
		fact.allElemsHard = false
		if !g1b {
			fact.allElemsSoft = false
			fact.softInitConst = bitSet{}
		} else if !hardOnly {
			fact.softInitConst.union(fact.initConst)
			if preAll {
				fact.allElemsSoft = true
			}
		}
		fact.initConst = bitSet{}
		if isLitNil {
			fact.knownZeroInit = true
		}
		fact.normalize()
	}

	evalOtherRHS := func(j int) (g1a, g1b, isLitNil, isKN bool) {
		if len(ms.allLHS) != len(ms.allRHS) || j < 0 || j >= len(ms.allRHS) || ms.allRHS[j] == nil {
			return false, false, false, false
		}
		r := ms.allRHS[j]
		g1a = f.isGuaranteedNonNilRHS(r, preAssign, true)
		g1b = g1a || (!hardOnly && f.isGuaranteedNonNilRHS(r, preAssign, false))
		isLitNil = isNilExpr(f.info, r)
		isKN = isLitNil
		if !isKN {
			if rp, stR := resolveTrackedPath(f.info, r); stR == pathOK {
				if rpid, okR := f.paths.lookupPath(rp); okR && preAssign.knownNil.has(rpid) {
					isKN = true
				}
			}
		}
		return g1a, g1b, isLitNil, isKN
	}

	for j, other := range ms.allLHS {
		if j == ms.slot || isBlankIdent(other) {
			continue
		}
		uOther := unwrapParen(other)
		if _, isStar := uOther.(*ast.StarExpr); isStar {
			if !f.isUnescapedLocalStorageContainer(srcP) {
				if fact != nil {
					fact.clearElemFacts()
				}
				return true
			}
			continue
		}
		if _, contType, idxExpr, shifted, isDerefElem := extractDerefContainerElemWriteWithIndex(f.info, uOther); isDerefElem {
			if f.derefContainerMayAlias(contType, srcP) {
				if fact == nil {
					return true
				}
				preserveDistinct := !shifted && idxExpr != nil && f.canPreserveDistinctConstIdxForDeref(contType, srcP)
				constIdx, hasConstIdx := 0, false
				if preserveDistinct && !srcP.isMap {
					if seg, _, _, okIdx := resolveStableIndex(f.info, idxExpr, false); okIdx && seg.kind == pathSegConstIdx {
						constIdx, hasConstIdx = seg.nonNegConstInt()
					}
				}
				g1a, g1b, isLitNil, isKN := evalOtherRHS(j)
				applyElemEffect(false, preserveDistinct, constIdx, hasConstIdx, g1a, g1b, isLitNil, isKN)
			}
			continue
		}
		if otherParent, otherSeg, hasOtherSeg, otherPartial, isElem := f.extractLHSElemWrite(uOther); isElem {
			if f.containersShareOrMayAliasBacking(srcP, otherParent, preAssign) {
				if fact == nil {
					return true
				}
				sameHeader := !otherPartial && f.containersShareSameHeader(srcP, otherParent, preAssign)
				mustSameHeader := sameHeader && !f.lhsSlotClobbered(ms.allLHS, j, preAssign)
				constIdx, hasConstIdx := 0, false
				if sameHeader && hasOtherSeg && !srcP.isMap {
					constIdx, hasConstIdx = otherSeg.nonNegConstInt()
				}
				g1a, g1b, isLitNil, isKN := evalOtherRHS(j)
				applyElemEffect(mustSameHeader, sameHeader, constIdx, hasConstIdx, g1a, g1b, isLitNil, isKN)
			}
			continue
		}
		if includeValueArray {
			if otherP, st := decomposePath(f.info, uOther); st == pathOK && otherP.root != nil {
				if srcP.hasPrefix(otherP) || otherP.hasPrefix(srcP) {
					if fact != nil {
						fact.clearElemFacts()
					}
					return true
				}
				if fld := otherP.lastField(); fld != nil && f.fieldWriteMayAliasTarget(otherP, fld, srcP) {
					if fact != nil {
						fact.clearElemFacts()
					}
					return true
				}
			}
		}
	}

	for j, otherRHS := range ms.allRHS {
		if j == ms.slot || otherRHS == nil {
			continue
		}
		for _, call := range collectNonFreshAppendCalls(f.info, otherRHS) {
			matched := false
			if baseP, partial, okS := unwrapSharedSliceTarget(f.info, call.Args[0]); okS {
				matched = (partial || !baseP.equal(srcP)) && f.containersShareOrMayAliasBacking(srcP, baseP, preAssign)
			} else if _, contType, _, okD := extractDerefContainerBase(f.info, call.Args[0]); okD {
				matched = f.derefContainerMayAlias(contType, srcP)
			}
			if matched {
				if fact == nil {
					return true
				}
				allG1a, allG1b, allKN, hasLitNil := f.evalAppendArgsNonNil(call, preAssign, hardOnly)
				applyElemEffect(false, false, 0, false, allG1a, allG1b, hasLitNil, allKN)
			}
		}
	}
	return mutated
}

// targetPathClobberedByOtherRHSAppend reports whether a sibling RHS non-fresh
// append call (e.g. `zs, ys = append(xs[:0], &T{}), xs` or `S(append(xs[:0], nil))`)
// mutates the backing storage of a container prefix of tp, making pre-assign
// element and descendant facts on tp stale.
func (f *funcFlow) targetPathClobberedByOtherRHSAppend(ms multiAssignScope, tp canonPath, preAssign flowState) bool {
	if !ms.active() || tp.root == nil || len(tp.segs) == 0 {
		return false
	}
	for j, otherRHS := range ms.allRHS {
		if j == ms.slot || otherRHS == nil {
			continue
		}
		for _, call := range collectNonFreshAppendCalls(f.info, otherRHS) {
			baseP, partial, okS := unwrapSharedSliceTarget(f.info, call.Args[0])
			_, contType, _, okD := extractDerefContainerBase(f.info, call.Args[0])
			if !okS && !okD {
				continue
			}
			for k := 1; k <= len(tp.segs); k++ {
				if tp.segs[k-1].kind == pathSegField {
					continue
				}
				prefParent := tp.prefixAt(k - 1)
				if !isContainerType(prefParent.typ) {
					continue
				}
				if okS && (partial || !baseP.equal(prefParent)) && f.containersShareOrMayAliasBacking(prefParent, baseP, preAssign) {
					return true
				}
				if okD && f.derefContainerMayAlias(contType, prefParent) {
					return true
				}
			}
		}
	}
	return false
}

// targetClobberedByOtherLHS reports whether compound LHS path tp in slot
// `slot` of a multi-assignment has its evaluated base, strict prefix, or
// index/key dependencies mutated by another LHS slot j != slot (e.g.
// `i, xs[i] = 1, &T{}`, `k.ID, m[k] = 2, &T{}`, `p, p.Next = &T{}, &T{}`,
// `ys := xs; ys[0], xs[0].P = &T{}, &T{}`).
// When true, tp after the assignment no longer refers to the written memory
// location, so post-assignment positive/negative facts MUST NOT be seeded on tp.
func (f *funcFlow) targetClobberedByOtherLHS(allLHS []ast.Expr, slot int, tp canonPath, preAssign flowState) bool {
	return f.targetPathClobberedByOtherLHS(allLHS, slot, tp, preAssign, false)
}

func (f *funcFlow) targetPathClobberedByOtherLHS(
	allLHS []ast.Expr,
	slot int,
	tp canonPath,
	preAssign flowState,
	includeExact bool,
) bool {
	if len(allLHS) < 2 || tp.root == nil {
		return false
	}
	if !includeExact && len(tp.segs) == 0 {
		return false
	}
	maxPrefixSegs := len(tp.segs) - 1
	if includeExact {
		maxPrefixSegs = len(tp.segs)
	}
	for j, other := range allLHS {
		if j == slot || isBlankIdent(other) {
			continue
		}
		uOther := unwrapParen(other)
		if _, isStar := uOther.(*ast.StarExpr); isStar {
			if tp.hasPointerHopBeforeLastSeg() || isPackageGlobalVar(tp.root) || f.addrTakenSet[tp.root] || f.addrTakenAnySet[tp.root] {
				return true
			}
			if includeExact && !tp.isBare() && f.hasAddrTakenValuePrefix(tp) {
				return true
			}
			for _, seg := range tp.segs {
				if seg.indexVar != nil {
					return true
				}
			}
			continue
		}
		if otherP, st := decomposePath(f.info, uOther); st == pathOK && otherP.root != nil {
			if (includeExact && tp.hasPrefix(otherP)) || (!includeExact && tp.hasStrictPrefix(otherP)) || tp.usesIndexKeyPrefix(otherP) {
				return true
			}
			// May-alias field write affecting a prefix field or index-key
			// field of tp (e.g. `p1.ID, m[p2.ID] = 2, &T{}` or `b.Sub, a.Sub.P = &Sub{}, &T{}`).
			if fld := otherP.lastField(); fld != nil {
				otherNoPtrHop := !otherP.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(otherP.root)
				otherNonAliasingVal := otherNoPtrHop && !f.hasAddrTakenValuePrefix(otherP)
				if f.pathIndexKeyMayAliasFieldWrite(tp, fld, otherP, otherNoPtrHop, otherNonAliasingVal) {
					return true
				}
				for i := range maxPrefixSegs {
					if tp.segs[i].kind != pathSegField || tp.segs[i].field != fld {
						continue
					}
					pref := tp.prefixAt(i + 1)
					if pref.root == otherP.root {
						if sameRootDisjointValuePaths(pref, otherP) {
							continue
						}
						return true
					}
					if otherNonAliasingVal {
						continue
					}
					prefNoPtrHop := !pref.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(pref.root)
					if otherNoPtrHop && prefNoPtrHop {
						continue
					}
					if prefNoPtrHop && !f.hasAddrTakenValuePrefix(pref) {
						continue
					}
					return true
				}
			}
		}
		// Pointer-deref container element write (e.g. `(*ys)[0], xs[0].P = &T{}, &T{}`
		// or `(*p)[0], ys = nil, xs`).
		if _, contType, idxExpr, shifted, isDerefElem := extractDerefContainerElemWriteWithIndex(f.info, uOther); isDerefElem {
			for k := 1; k <= maxPrefixSegs; k++ {
				if tp.segs[k-1].kind == pathSegField {
					continue
				}
				prefParent := tp.prefixAt(k - 1)
				if !isContainerType(prefParent.typ) {
					continue
				}
				if f.derefContainerMayAlias(contType, prefParent) {
					if !shifted && idxExpr != nil && tp.segs[k-1].kind == pathSegConstIdx && f.canPreserveDistinctConstIdxForDeref(contType, prefParent) {
						if seg, _, _, okIdx := resolveStableIndex(f.info, idxExpr, prefParent.isMap); okIdx && seg.kind == pathSegConstIdx && seg.indexKey != tp.segs[k-1].indexKey {
							continue
						}
					}
					return true
				}
			}
			if f.containers != nil {
				for _, cp := range f.containers.paths {
					if f.derefContainerMayAlias(contType, cp) && f.elemWriteMayMutateIndexKey(cp, tp) {
						return true
					}
				}
			}
			continue
		}
		// May-alias container element prefix across identical, aliased, subslice,
		// map-aliased, or speculative external containers (e.g. `xs[i], xs[0].P`,
		// `ys := xs; ys[0], xs[0].P`, `ys := xs[1:]; ys[0], xs[1].P`,
		// `m2 := m1; m2["a"], m1["a"].P`, `ys[i+1], xs[0].P`, `s := k.Arr[:]; s[0], m[k]`).
		if otherParent, otherSeg, hasOtherSeg, otherPartial, isElem := f.extractLHSElemWrite(uOther); isElem {
			for k := 1; k <= maxPrefixSegs; k++ {
				if tp.segs[k-1].kind == pathSegField {
					continue
				}
				prefParent := tp.prefixAt(k - 1)
				if !isContainerType(prefParent.typ) {
					continue
				}
				if f.containersMayAliasElem(prefParent, otherParent, tp.segs[k-1], otherSeg, hasOtherSeg, otherPartial, preAssign) {
					return true
				}
			}
			if f.elemWriteMayMutateIndexKey(otherParent, tp) {
				return true
			}
		}
	}
	return false
}

// starLHSTargetClobbered reports whether an indirect LHS write `*star.X`
// (with resolved pointer baseP) has its base pointer mutated by another slot
// in the same multi-assignment (e.g. `p, *p = &S{}, S{P: &T{}}`,
// `ys := xs; ys[0], *xs[0] = &S{}, S{P: &T{}}`).
func (f *funcFlow) starLHSTargetClobbered(allLHS []ast.Expr, slot int, baseP canonPath, preAssign flowState) bool {
	if len(allLHS) < 2 || baseP.root == nil {
		return false
	}
	for j, other := range allLHS {
		if j == slot || isBlankIdent(other) {
			continue
		}
		uOther := unwrapParen(other)
		if _, isStar := uOther.(*ast.StarExpr); isStar {
			return true
		}
		if otherP, st := decomposePath(f.info, uOther); st == pathOK && otherP.root != nil {
			if baseP.hasPrefix(otherP) || baseP.usesIndexKeyPrefix(otherP) {
				return true
			}
		}
	}
	return f.targetPathClobberedByOtherLHS(allLHS, slot, baseP, preAssign, true)
}

func (f *funcFlow) lhsSlotClobbered(allLHS []ast.Expr, slot int, preAssign flowState) bool {
	if len(allLHS) < 2 || slot < 0 || slot >= len(allLHS) {
		return false
	}
	l := allLHS[slot]
	if isBlankIdent(l) {
		return false
	}
	if id := baseIdentOf(l); id != nil {
		lhsObj := f.info.ObjectOf(id)
		if lhsObj == nil {
			return false
		}
		for j := slot + 1; j < len(allLHS); j++ {
			other := allLHS[j]
			if isBlankIdent(other) {
				continue
			}
			uOther := unwrapParen(other)
			if _, isStar := uOther.(*ast.StarExpr); isStar {
				if isPackageGlobalVar(lhsObj) || f.addrTakenSet[lhsObj] {
					return true
				}
				continue
			}
			if otherID := baseIdentOf(uOther); otherID != nil && f.info.ObjectOf(otherID) == lhsObj {
				return true
			}
		}
		return false
	}
	if star, isStar := unwrapParen(l).(*ast.StarExpr); isStar {
		baseP, st := resolveTrackedPath(f.info, star.X)
		if st != pathOK || f.starLHSTargetClobbered(allLHS, slot, baseP, preAssign) {
			return true
		}
		for j := slot + 1; j < len(allLHS); j++ {
			if !isBlankIdent(allLHS[j]) {
				return true
			}
		}
		return false
	}
	if tp, st := decomposePath(f.info, l); st == pathOK {
		if f.targetClobberedByOtherLHS(allLHS, slot, tp, preAssign) {
			return true
		}
		return f.targetOverwrittenByLaterLHS(allLHS, slot, tp, preAssign)
	}
	return true
}

// targetOverwrittenByLaterLHS reports whether a later LHS slot j > slot in the
// same multi-assignment writes to the same location as compound path tp (or a
// may-alias location such as `xs[i], xs[j] = pair()`, `xs[0], ys[0] = pair()`,
// `a.P, b.P = pair()`, `xs[0], xs[i+1] = pair()`, or `p.Next, *pp = pair()`).
func (f *funcFlow) targetOverwrittenByLaterLHS(allLHS []ast.Expr, slot int, tp canonPath, preAssign flowState) bool {
	if tp.root == nil || len(tp.segs) == 0 {
		return false
	}
	tpNoPtrHop := !tp.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(tp.root)
	tpFld := tp.lastField()
	for j := slot + 1; j < len(allLHS); j++ {
		other := allLHS[j]
		if isBlankIdent(other) {
			continue
		}
		uOther := unwrapParen(other)
		if _, isStar := uOther.(*ast.StarExpr); isStar {
			return true
		}
		if otherP, st := decomposePath(f.info, uOther); st == pathOK && otherP.root != nil {
			if tp.equal(otherP) || tp.hasPrefix(otherP) {
				return true
			}
			if len(otherP.segs) > 0 && otherP.segs[len(otherP.segs)-1].kind != pathSegField {
				for i := range len(tp.segs) {
					if tp.segs[i].kind != pathSegField && f.containerElemWriteMayAlias(tp.prefixAt(i+1), otherP, preAssign) {
						return true
					}
				}
			}
			if tpFld != nil && otherP.lastField() == tpFld {
				if tp.root == otherP.root {
					if sameRootDisjointValuePaths(tp, otherP) {
						continue
					}
					return true
				}
				otherNoPtrHop := !otherP.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(otherP.root)
				if tpNoPtrHop && otherNoPtrHop {
					continue
				}
				if tpNoPtrHop && !f.hasAddrTakenValuePrefix(tp) {
					continue
				}
				if otherNoPtrHop && !f.hasAddrTakenValuePrefix(otherP) {
					continue
				}
				return true
			}
			continue
		}
		if idx, isIdx := uOther.(*ast.IndexExpr); isIdx {
			var baseP canonPath
			var hasBase bool
			if isMapType(f.info.TypeOf(idx.X)) {
				if mp, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, idx.X)); st == pathOK && isContainerType(mp.typ) {
					baseP, hasBase = mp, true
				}
			} else if sp, _, okS := unwrapSharedSliceTarget(f.info, idx.X); okS {
				baseP, hasBase = sp, true
			} else if ap, st := decomposePath(f.info, idx.X); st == pathOK && isContainerType(ap.typ) {
				baseP, hasBase = ap, true
			}
			if hasBase {
				if tp.hasStrictPrefix(baseP) {
					return true
				}
				for i := range len(tp.segs) {
					if tp.segs[i].kind != pathSegField {
						if prefParent, okP := tp.prefixAt(i + 1).parentPath(); okP {
							if mayAlias, _ := f.containerParentsMayAlias(prefParent, baseP, preAssign); mayAlias {
								return true
							}
						}
					}
				}
			}
		}
	}
	return false
}

// applyClobberedCompoundWrite applies conservative invalidation for a compound
// LHS write whose base/prefix or index/key was clobbered by another slot in the
// same multi-assignment, WITHOUT establishing any facts on the post-assignment
// syntactic path tp.
func (f *funcFlow) applyClobberedCompoundWrite(
	tp canonPath,
	rhs ast.Expr,
	preAssign flowState,
	lhsKilled, allEffects map[types.Object]bool,
	allLHS []ast.Expr,
	slot int,
	out *flowState,
	ec *evalCtx,
) {
	ms := multiAssignScope{allLHS: allLHS, slot: slot}
	f.killPathPrefix(out, tp, ec)
	if parent, ok := tp.parentPath(); ok && isContainerType(parent.typ) {
		wild := parent.appendSeg(pathSeg{kind: pathSegVarIdx, isMapIndex: parent.isMap}, "[*]", "[*]", containerElemType(parent.typ))
		f.applyContainerElementWrite(wild, rhs, preAssign, out, ec)
		if len(parent.segs) > 0 && f.targetClobberedByOtherLHS(allLHS, slot, parent, preAssign) {
			for k := len(parent.segs) - 1; k >= 0; k-- {
				if parent.segs[k].kind == pathSegField {
					continue
				}
				anc := parent.prefixAt(k)
				if isContainerType(anc.typ) {
					f.mayAliasInvalidateContainerElems(out, anc, "", false, canonPath{}, len(anc.segs)+1, nil, preAssign, ec)
				}
			}
		}
	} else {
		otherWritten := f.otherLHSWrittenObjs(allLHS, slot)
		if !tp.usesAnyObj(otherWritten) {
			f.propagateSharedStorageWrite(tp, nil, preAssign, lhsKilled, allEffects, ms, out, ec)
		}
		f.applyFieldAliasingInvalidation(tp, rhs, preAssign, out, ec)
	}
}

func (f *funcFlow) applySingleAssign(in singleAssignInput, out *flowState, ec *evalCtx) {
	ms := multiAssignScope{allLHS: in.allLHS, allRHS: in.allRHS, slot: in.slot}
	// Direct self-append (`items = append(items, ...)`): preserve existing
	// [0, len(items)) per-index facts, update container state, and apply
	// non-fresh append effects only to other backing-sharing containers.
	if f.isDirectSelfAppend(in.lhs, in.rhs) && !f.lhsSlotClobbered(in.allLHS, in.slot, in.preAssign) {
		if lhsPath, st := decomposePath(f.info, in.lhs); st == pathOK && !f.otherLHSMutatesContainerBacking(ms, lhsPath, in.preAssign, false) {
			f.applyHolderSubtree(in.lhs, in.rhsSnap, out)
			f.linkRefHolderAlias(in.lhs, in.rhs, in.clearedPrefixes, out)
			hardOnly := ec != nil && ec.hardOnly
			call, isCall := unwrapParen(in.rhs).(*ast.CallExpr)
			if isCall && len(call.Args) >= 2 {
				if cid, okC := f.containers.lookup(lhsPath); okC {
					removeAliasesInMap(&out.sliceAliases, singleBit(cid))
				}
				preFact := f.evalContainerExprFactScoped(call.Args[0], in.preAssign, hardOnly, in.allEffects, ms, false)
				preLen := preFact.knownLen
				allArgsNonNil := true
				for _, arg := range call.Args[1:] {
					if !f.isGuaranteedNonNilLitElem(arg, in.preAssign, hardOnly, in.allEffects, false) {
						allArgsNonNil = false
						break
					}
				}
				var weakInvalidate bitSet
				f.paths.pathsInContainer(lhsPath).forEach(func(pid pathID) {
					ep := f.paths.pathOf(pid)
					// Check inBounds on the direct element prefix lhsPath[idx].
					elemP := ep.prefixAt(len(lhsPath.segs) + 1)
					provenInBounds := false
					if cIdx, isConst := elemP.lastConstIndex(); isConst && preLen > 0 && cIdx < preLen {
						provenInBounds = true
					} else if elemPID, okE := f.paths.lookupPath(elemP); okE && in.preAssign.inBounds.has(elemPID) {
						provenInBounds = true
					} else if in.preAssign.inBounds.has(pid) {
						provenInBounds = true
					}
					if provenInBounds {
						return
					}
					if len(ep.segs) == len(lhsPath.segs)+1 && allArgsNonNil {
						out.clearKnownNilOnPossibleNonNilWrite(pid)
						out.removeAliases(singleBit(pid))
					} else {
						weakInvalidate.set(pid)
					}
				})
				if !weakInvalidate.isEmpty() {
					f.mayAliasInvalidatePathsFull(out, weakInvalidate, ec)
				}
				if len(out.containers) > 0 || len(out.sliceAliases) > 0 {
					n := len(lhsPath.segs)
					for cidIdx, cp := range f.containers.paths {
						if len(cp.segs) <= n || !cp.hasPrefix(lhsPath) || cp.segs[n].kind == pathSegField {
							continue
						}
						elemP := cp.prefixAt(n + 1)
						provenInBounds := false
						if cIdx, isConst := elemP.lastConstIndex(); isConst && preLen > 0 && cIdx < preLen {
							provenInBounds = true
						} else if elemPID, okE := f.paths.lookupPath(elemP); okE && in.preAssign.inBounds.has(elemPID) {
							provenInBounds = true
						}
						if !provenInBounds {
							f.clearContainerAllElems(out, pathID(cidIdx))
						}
					}
				}
			}
			f.applyRHSCompositeAndContainerInit(lhsPath, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
			return
		}
	}
	id := baseIdentOf(in.lhs)
	if id == nil {
		if star, isStar := unwrapParen(in.lhs).(*ast.StarExpr); isStar {
			f.killIndirectWriteWithAddrState(in.lhs, in.rhs, in.preAssign, in.allEffects, out, ec, nil)
			// Direct whole-struct or whole-array assignment through a pointer (`*x = S{...}`, `*arrPtr = [2]*T{...}`).
			if baseP, st := resolveTrackedPath(f.info, star.X); st == pathOK && baseP.isPtr {
				starClobbered := f.starLHSTargetClobbered(in.allLHS, in.slot, baseP, in.preAssign)
				derefUnder := derefType(baseP.typ).Underlying()
				if stType, isStruct := derefUnder.(*types.Struct); isStruct {
					f.killPaths(out, f.paths.strictSubPaths(baseP), ec)
					for cidIdx, cp := range f.containers.paths {
						if cp.hasStrictPrefix(baseP) {
							f.clearContainerAllElems(out, pathID(cidIdx))
						}
					}
					for fi := range stType.NumFields() {
						fld := stType.Field(fi)
						fp := baseP.appendField(fld)
						f.applyFieldAliasingInvalidation(fp, nil, in.preAssign, out, ec)
					}
					if !starClobbered {
						f.applyRHSCompositeAndContainerInit(baseP, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
						f.copySubPathsForAssign(baseP, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
					}
					return
				}
				if _, isArr := derefUnder.(*types.Array); isArr {
					f.killPaths(out, f.paths.strictSubPaths(baseP), ec)
					if cid, okC := f.containers.lookup(baseP); okC {
						f.clearContainerAllElems(out, cid)
					}
					if !starClobbered {
						f.applyRHSCompositeAndContainerInit(baseP, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
						f.copySubPathsForAssign(baseP, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
					}
					return
				}
			}
		}
		f.applyHolderSubtree(in.lhs, in.rhsSnap, out)
		f.linkRefHolderAlias(in.lhs, in.rhs, in.clearedPrefixes, out)
		if lhsPath, st := resolveTrackedPath(f.info, in.lhs); st == pathOK {
			if lhsPID, ok := f.paths.lookupPath(lhsPath); ok {
				if f.targetClobberedByOtherLHS(in.allLHS, in.slot, lhsPath, in.preAssign) {
					f.applyClobberedCompoundWrite(lhsPath, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, in.allLHS, in.slot, out, ec)
					return
				}
				f.killPathPrefix(out, lhsPath, ec)
				f.applyPointerAssign(lhsPID, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, out, ec)
				f.applyDirectAssignPolicy(lhsPID, in.lhs, in.rhs, true, in.preAssign, in.allEffects, out, ec)
				f.applyRHSCompositeAndContainerInit(lhsPath, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
				f.copySubPathsForAssign(lhsPath, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
				f.propagateSharedStorageWrite(lhsPath, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
				f.applyContainerElementWrite(lhsPath, in.rhs, in.preAssign, out, ec)
				f.markSliceElemInBounds(lhsPath, out)
				f.applyFieldAliasingInvalidation(lhsPath, in.rhs, in.preAssign, out, ec)
				return
			}
		}
		if lhsDecomp, st := decomposePath(f.info, in.lhs); st == pathOK {
			if f.targetClobberedByOtherLHS(in.allLHS, in.slot, lhsDecomp, in.preAssign) {
				f.applyClobberedCompoundWrite(lhsDecomp, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, in.allLHS, in.slot, out, ec)
				return
			}
			f.killPathPrefix(out, lhsDecomp, ec)
			f.applyRHSCompositeAndContainerInit(lhsDecomp, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
			f.copySubPathsForAssign(lhsDecomp, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
			f.propagateSharedStorageWrite(lhsDecomp, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
			f.applyContainerElementWrite(lhsDecomp, in.rhs, in.preAssign, out, ec)
			f.markSliceElemInBounds(lhsDecomp, out)
			f.applyFieldAliasingInvalidation(lhsDecomp, in.rhs, in.preAssign, out, ec)
			return
		}
		// Shared-storage container conversion / subslice or non-stable index element write:
		// `MySlice(items)[0] = nil`, `items[1:][0] = nil`, `items[i+1] = nil`, `m[fn()] = nil`,
		// or pointer-deref container element write `(*p)[0] = nil`.
		if idx, isIdx := unwrapParen(in.lhs).(*ast.IndexExpr); isIdx {
			var baseP canonPath
			var partial, hasBase bool
			if isMapType(f.info.TypeOf(idx.X)) {
				if mp, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, idx.X)); st == pathOK && isContainerType(mp.typ) {
					baseP, hasBase = mp, true
				}
			} else if sp, _, shifted, okS := unwrapSharedSliceTargetOffset(f.info, idx.X); okS {
				baseP, partial, hasBase = sp, shifted, true
			} else if ap, st := decomposePath(f.info, idx.X); st == pathOK && isContainerType(ap.typ) {
				baseP, hasBase = ap, true
			}
			if hasBase {
				elemT := containerElemType(baseP.typ)
				if !partial {
					if seg, srcK, canonK, okIdx := resolveStableIndex(f.info, idx.Index, baseP.isMap); okIdx {
						ep := baseP.appendSeg(seg, "["+srcK+"]", "["+canonK+"]", elemT)
						if !f.targetClobberedByOtherLHS(in.allLHS, in.slot, ep, in.preAssign) {
							f.killPathPrefix(out, ep, ec)
							f.applyContainerElementWrite(ep, in.rhs, in.preAssign, out, ec)
							return
						}
					}
				}
				ep := baseP.appendSeg(pathSeg{kind: pathSegVarIdx, isMapIndex: baseP.isMap}, "[*]", "[*]", elemT)
				f.applyContainerElementWrite(ep, in.rhs, in.preAssign, out, ec)
			} else if _, contType, idxExpr, shifted, isDerefElem := extractDerefContainerElemWriteWithIndex(f.info, in.lhs); isDerefElem {
				f.applyDerefContainerElemWrite(contType, idxExpr, shifted, in.rhs, in.preAssign, out, ec)
			}
		} else if sel, isSel := unwrapParen(in.lhs).(*ast.SelectorExpr); isSel {
			if selection := f.info.Selections[sel]; selection != nil && selection.Kind() == types.FieldVal {
				if fld, okF := selection.Obj().(*types.Var); okF {
					f.applyFieldAliasingInvalidation(bareVarPath(unknownAddrVar).appendField(fld), in.rhs, in.preAssign, out, ec)
				}
			}
		}
		// Non-stable or depth->3 LHS write (e.g. *pp = nil, items[i+1].Ptr = nil,
		// a.B.C.D.E = nil, m[fn()] = &T{}).
		if nsID, entry, ok := f.nonStable.lookup(f.info, f.fset(), in.lhs); ok {
			if entry.usesAnyVar(f.otherLHSWrittenObjs(in.allLHS, in.slot)) {
				out.nonStableLitNil.clear(nsID)
				out.clearNonStableCovered(nsID)
			} else if isNilExpr(f.info, in.rhs) {
				out.nonStableLitNil.set(nsID)
				out.clearNonStableCovered(nsID)
			} else {
				out.nonStableLitNil.clear(nsID)
				if ec == nil || !ec.hardOnly {
					rhsNonNil := f.isGuaranteedNonNilExpr(in.rhs)
					if !rhsNonNil && !in.siblingHasCallOrRecv {
						if rp, st := resolveTrackedPath(f.info, in.rhs); st == pathOK && !rp.usesAnyObj(in.allEffects) {
							if rpid, found := f.paths.lookupPath(rp); found {
								rhsNonNil = in.preAssign.nonNil.has(rpid)
							}
							if !rhsNonNil && rp.isSliceOrArrayIndex() {
								elemHard, elemSoft := f.containerProvesElemNonNil(rp, in.preAssign, false)
								rhsNonNil = elemHard || elemSoft
							}
						}
					}
					if rhsNonNil {
						out.recordNonStableWrite(nsID, in.lhs.Pos())
					} else {
						out.clearNonStableCovered(nsID)
					}
				}
			}
		}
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
	f.killVar(out, lhsObj, ec)
	f.applyHolderSubtree(in.lhs, in.rhsSnap, out)
	f.linkRefHolderAlias(in.lhs, in.rhs, in.clearedPrefixes, out)

	if lhsPID, ok := f.paths.lookupVar(lhsObj); ok {
		f.applyPointerAssign(lhsPID, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, out, ec)
		f.applyDirectAssignPolicy(lhsPID, in.lhs, in.rhs, in.isReassign, in.preAssign, in.allEffects, out, ec)
		if v, okV := lhsObj.(*types.Var); okV {
			bp := bareVarPath(v)
			f.applyRHSCompositeAndContainerInit(bp, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
			f.copySubPathsForAssign(bp, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
		}
		return
	}
	if v, okV := lhsObj.(*types.Var); okV {
		bp := bareVarPath(v)
		f.applyRHSCompositeAndContainerInit(bp, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
		f.copySubPathsForAssign(bp, in.rhs, in.preAssign, in.lhsKilled, in.allEffects, ms, out, ec)
	}
	if (ec == nil || !ec.hardOnly) && implementsError(lhsObj.Type()) {
		filterTargets := func(bs bitSet) bitSet {
			var res bitSet
			bs.forEach(func(pid pathID) {
				if in.lhsKilledPaths.has(pid) {
					return
				}
				p := f.paths.pathOf(pid)
				if p.root != nil && !p.usesAnyObj(in.lhsKilled) && !p.usesAnyObj(in.allEffects) {
					res.set(pid)
				}
			})
			return res
		}
		preservedErrLinks := false
		if rhsID := baseIdentOf(in.rhs); rhsID != nil && rhsID.Name != "_" {
			if err2Obj := f.info.ObjectOf(rhsID); err2Obj != nil && err2Obj != lhsObj && !in.lhsKilled[err2Obj] && !in.allEffects[err2Obj] {
				if el := filterTargets(in.preAssign.errLinks[err2Obj]); !el.isEmpty() {
					if out.errLinks == nil {
						out.errLinks = make(map[types.Object]bitSet)
					}
					out.errLinks[lhsObj] = el
					preservedErrLinks = true
				}
				if enl := filterTargets(in.preAssign.errNotNilLinks[err2Obj]); !enl.isEmpty() {
					if out.errNotNilLinks == nil {
						out.errNotNilLinks = make(map[types.Object]bitSet)
					}
					out.errNotNilLinks[lhsObj] = enl
				}
				if del := filterTargets(in.preAssign.defaultErrLinks[err2Obj]); !del.isEmpty() {
					if out.defaultErrLinks == nil {
						out.defaultErrLinks = make(map[types.Object]bitSet)
					}
					out.defaultErrLinks[lhsObj] = del
					preservedErrLinks = true
				}
				if denl := filterTargets(in.preAssign.defaultErrNotNilLinks[err2Obj]); !denl.isEmpty() {
					if out.defaultErrNotNilLinks == nil {
						out.defaultErrNotNilLinks = make(map[types.Object]bitSet)
					}
					out.defaultErrNotNilLinks[lhsObj] = denl
				}
			}
		}
		// Non-nil error wrapping (`err = connectError{err, trace}`, `err = fmt.Errorf(...)`,
		// `err = errors.New(...)`, etc.) makes `err == nil` unreachable on this branch,
		// so `(err == nil) => targets != nil` remains vacuously valid across the merge.
		if !preservedErrLinks && (!in.preAssign.errLinks[lhsObj].isEmpty() || !in.preAssign.defaultErrLinks[lhsObj].isEmpty()) && f.isProvablyNonNilErrExpr(in.rhs) {
			if el := filterTargets(in.preAssign.errLinks[lhsObj]); !el.isEmpty() {
				if out.errLinks == nil {
					out.errLinks = make(map[types.Object]bitSet)
				}
				out.errLinks[lhsObj] = el
			}
			if del := filterTargets(in.preAssign.defaultErrLinks[lhsObj]); !del.isEmpty() {
				if out.defaultErrLinks == nil {
					out.defaultErrLinks = make(map[types.Object]bitSet)
				}
				out.defaultErrLinks[lhsObj] = del
			}
		}
	}

	curSlot := &in.rhsSlots[in.slot]

	// Differential ok-link, falseOk-link, and nil-link transfer: only link facts
	// that actually distinguish the true/false outcomes (not already-invariant
	// facts that hold on both branches), tracking proven vs policy-trusted links
	// and nil-edge revocations separately.
	if curSlot.hasBoolOutcome {
		facts := curSlot.boolFacts
		clearDirect := func(objs map[types.Object]bool) {
			f.clearObjectsFromBitSet(&facts.okNonNil, objs)
			f.clearObjectsFromBitSet(&facts.okProven, objs)
			f.clearObjectsFromBitSet(&facts.defaultOkNonNil, objs)
			f.clearObjectsFromBitSet(&facts.falseNonNil, objs)
			f.clearObjectsFromBitSet(&facts.falseProven, objs)
			f.clearObjectsFromBitSet(&facts.defaultFalseNonNil, objs)
			f.clearObjectsFromBitSet(&facts.trueNil, objs)
			f.clearObjectsFromBitSet(&facts.falseNil, objs)
			f.clearObjectsFromBitSet(&facts.trueNilCheck, objs)
			f.clearObjectsFromBitSet(&facts.falseNilCheck, objs)
		}
		clearWithLinks := func(objs map[types.Object]bool) {
			clearDirect(objs)
			clearMap := func(m map[types.Object]bitSet, obj types.Object) {
				if bs, ok := m[obj]; ok {
					facts.okNonNil.andNot(bs)
					facts.okProven.andNot(bs)
					facts.defaultOkNonNil.andNot(bs)
					facts.falseNonNil.andNot(bs)
					facts.falseProven.andNot(bs)
					facts.defaultFalseNonNil.andNot(bs)
					facts.trueNil.andNot(bs)
					facts.falseNil.andNot(bs)
					facts.trueNilCheck.andNot(bs)
					facts.falseNilCheck.andNot(bs)
				}
			}
			for obj := range objs {
				clearMap(curSlot.boolPreSlot.errLinks, obj)
				clearMap(curSlot.boolPreSlot.defaultErrLinks, obj)
				clearMap(curSlot.boolPreSlot.okLinks, obj)
				clearMap(curSlot.boolPreSlot.falseOkLinks, obj)
				clearMap(curSlot.boolPreSlot.defaultOkLinks, obj)
				clearMap(curSlot.boolPreSlot.defaultFalseOkLinks, obj)
				clearMap(curSlot.boolPreSlot.provenOkLinks, obj)
				clearMap(curSlot.boolPreSlot.provenFalseOkLinks, obj)
				clearMap(curSlot.boolPreSlot.trueNilLinks, obj)
				clearMap(curSlot.boolPreSlot.falseNilLinks, obj)
			}
		}
		clearDirect(in.lhsKilled)
		clearWithLinks(in.lhsEffects)
		for j := range in.rhsSlots {
			if j != in.slot {
				clearWithLinks(in.rhsSlots[j].effects)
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
				facts.trueNilCheck = bitSet{}
				facts.falseNilCheck = bitSet{}
			} else {
				if !f.escapedProvenDemoteTargets.isEmpty() {
					demote := facts.okProven.clone()
					demote.intersect(f.escapedProvenDemoteTargets)
					facts.okNonNil.union(demote)
					facts.okProven.andNot(f.escapedProvenDemoteTargets)

					demoteFalse := facts.falseProven.clone()
					demoteFalse.intersect(f.escapedProvenDemoteTargets)
					facts.falseNonNil.union(demoteFalse)
					facts.falseProven.andNot(f.escapedProvenDemoteTargets)
				}
				if !f.pkgAndAddrTakenKnownNilTargets.isEmpty() {
					facts.trueNil.andNot(f.pkgAndAddrTakenKnownNilTargets)
					facts.falseNil.andNot(f.pkgAndAddrTakenKnownNilTargets)
					facts.trueNilCheck.andNot(f.pkgAndAddrTakenKnownNilTargets)
					facts.falseNilCheck.andNot(f.pkgAndAddrTakenKnownNilTargets)
				}
			}
		}
		if (facts.infeasibleTrue || facts.infeasibleFalse) && !f.isSequencedCondExpr(in.rhs) {
			clearInfeasibleIfMutated := func(objs map[types.Object]bool, refs map[types.Object]bool) {
				for obj := range objs {
					if refs[obj] {
						facts.infeasibleTrue = false
						facts.infeasibleFalse = false
						return
					}
				}
			}
			hasSiblingMut := len(in.lhsEffects) > 0
			if !hasSiblingMut {
				for j := range in.rhsSlots {
					if j != in.slot && len(in.rhsSlots[j].effects) > 0 {
						hasSiblingMut = true
						break
					}
				}
			}
			if hasSiblingMut {
				refs := f.collectReferencedVars(in.rhs)
				clearInfeasibleIfMutated(in.lhsEffects, refs)
				for j := range in.rhsSlots {
					if j != in.slot && (facts.infeasibleTrue || facts.infeasibleFalse) {
						clearInfeasibleIfMutated(in.rhsSlots[j].effects, refs)
					}
				}
			}
		}
		if facts.infeasibleTrue && !f.escapedBoolObjs[lhsObj] {
			out.setInfeasibleTrueBool(lhsObj)
		} else {
			if ec == nil || !ec.hardOnly {
				out.setOkLinkSet(lhsObj, facts.okNonNil)
				out.setDefaultOkLinkSet(lhsObj, facts.defaultOkNonNil)
				out.setTrueNilCheckLinkSet(lhsObj, facts.trueNilCheck)
			}
			out.setProvenOkLinkSet(lhsObj, facts.okProven)
			out.setTrueNilLinkSet(lhsObj, facts.trueNil)
		}
		if facts.infeasibleFalse && !f.escapedBoolObjs[lhsObj] {
			out.setInfeasibleFalseBool(lhsObj)
		} else {
			if ec == nil || !ec.hardOnly {
				out.setFalseOkLinkSet(lhsObj, facts.falseNonNil)
				out.setDefaultFalseOkLinkSet(lhsObj, facts.defaultFalseNonNil)
				out.setFalseNilCheckLinkSet(lhsObj, facts.falseNilCheck)
			}
			out.setProvenFalseOkLinkSet(lhsObj, facts.falseProven)
			out.setFalseNilLinkSet(lhsObj, facts.falseNil)
		}
	}
	if (ec == nil || !ec.hardOnly) && isBoolType(lhsObj.Type()) && (!in.siblingHasCallOrRecv || !f.escapedBoolObjs[lhsObj]) {
		if inner, negated := peelBoolNegation(f.info, in.rhs); inner != nil {
			if srcID := baseIdentOf(inner); srcID != nil && srcID.Name != "_" {
				if srcObj := f.info.ObjectOf(srcID); srcObj != nil && srcObj != lhsObj && !in.lhsKilled[srcObj] && !in.allEffects[srcObj] {
					filterDemoted := func(bs bitSet) bitSet {
						var res bitSet
						bs.forEach(func(pid pathID) {
							if in.siblingHasCallOrRecv && f.pkgAndAddrTakenKnownNilTargets.has(pid) {
								return
							}
							p := f.paths.pathOf(pid)
							if p.root != nil && !p.usesAnyObj(in.lhsKilled) && !p.usesAnyObj(in.allEffects) {
								res.set(pid)
							}
						})
						return res
					}
					srcTrue := filterDemoted(in.preAssign.demotedTrueNilLinks[srcObj])
					srcFalse := filterDemoted(in.preAssign.demotedFalseNilLinks[srcObj])
					if negated {
						srcTrue, srcFalse = srcFalse, srcTrue
					}
					if !srcTrue.isEmpty() {
						addBitSetToMap(&out.demotedTrueNilLinks, lhsObj, srcTrue)
					}
					if !srcFalse.isEmpty() {
						addBitSetToMap(&out.demotedFalseNilLinks, lhsObj, srcFalse)
					}
				}
			}
		}
	}
	if curSlot.hasErrorsAsRestore {
		r := curSlot.errorsAsRestore
		targetObj := f.paths.objOf(r.target)
		invalid := targetObj == nil || in.lhsKilled[targetObj] || in.lhsEffects[targetObj]
		if !invalid {
			for j := range in.rhsSlots {
				if j != in.slot && in.rhsSlots[j].effects[targetObj] {
					invalid = true
					break
				}
			}
		}
		if !invalid && in.siblingHasCallOrRecv {
			canBecomeNil := f.escapedBoolObjs[lhsObj] || f.escapedProvenDemoteTargets.has(r.target)
			canBecomeNonNil := f.escapedBoolObjs[lhsObj] || f.pkgAndAddrTakenKnownNilTargets.has(r.target)
			if canBecomeNil {
				if ec != nil && ec.hardOnly {
					invalid = true
				} else {
					if r.hardProvenNonNil {
						r.hardProvenNonNil = false
						r.policyTrusted = true
					}
					r.knownNil = false
					invalid = r.isEmpty()
				}
			} else if canBecomeNonNil {
				r.knownNil = false
				invalid = r.isEmpty()
			}
		}
		if !invalid {
			out.setErrorsAsRestore(lhsObj, r)
		}
	}
}

type boolOutcomeFacts struct {
	okNonNil           bitSet
	okProven           bitSet
	defaultOkNonNil    bitSet
	falseNonNil        bitSet
	falseProven        bitSet
	defaultFalseNonNil bitSet
	trueNil            bitSet
	falseNil           bitSet
	trueNilCheck       bitSet
	falseNilCheck      bitSet
	infeasibleTrue     bool
	infeasibleFalse    bool
}

// refineNilCheckOutcomeFacts strips pre-existing priorNilCheck bits that did
// not arise from a genuine nil comparison inside the boolean RHS itself (e.g.
// copying a plain-assignment knownNil flag when the pointer happened to have
// an earlier priorNilCheck before reassignment), keeping nil-check provenance
// exact and monotone in Phase 1b.
func refineNilCheckOutcomeFacts(
	preSlot flowState,
	facts *boolOutcomeFacts,
	ec *evalCtx,
	evalCond func(flowState, *evalCtx) (flowState, flowState),
) {
	if (ec != nil && (ec.hardOnly || ec.suppressPriorNilCheck)) || preSlot.priorNilCheck.isEmpty() {
		return
	}
	if !facts.trueNilCheck.intersects(preSlot.priorNilCheck) && !facts.falseNilCheck.intersects(preSlot.priorNilCheck) {
		return
	}
	baseNoPrior := preSlot.clone()
	baseNoPrior.priorNilCheck = bitSet{}
	tNoPrior, fNoPrior := evalCond(baseNoPrior, &evalCtx{})
	if tNoPrior.reachable {
		facts.trueNilCheck.intersect(tNoPrior.priorNilCheck)
	} else {
		facts.trueNilCheck = bitSet{}
	}
	if fNoPrior.reachable {
		facts.falseNilCheck.intersect(fNoPrior.priorNilCheck)
	} else {
		facts.falseNilCheck = bitSet{}
	}
}

// mergePolicyStrippedSoftFacts recomputes soft ok/falseOk differentials with
// entry policyTrusted bits stripped and unions them into facts (never
// overwriting), preserving both monotone err/ok links for already-trusted
// targets and policy-trusted pointer-equality transfers such as `ok := p == res`.
func mergePolicyStrippedSoftFacts(
	preSlot flowState,
	facts *boolOutcomeFacts,
	ec *evalCtx,
	lhsEscaped bool,
	evalCond func(flowState, *evalCtx) (flowState, flowState),
) {
	if (ec != nil && ec.hardOnly) || preSlot.policyTrusted.isEmpty() {
		return
	}
	baseNoSoft := preSlot.withoutPolicyTrusted()
	pureEC := &evalCtx{suppressPriorNilCheck: true}
	tNoSoft, fNoSoft := evalCond(baseNoSoft, pureEC)
	softFacts := diffBoolOutcomeFacts(baseNoSoft, tNoSoft, fNoSoft, lhsEscaped)
	facts.okNonNil.union(softFacts.okNonNil)
	facts.defaultOkNonNil.union(softFacts.defaultOkNonNil)
	facts.defaultOkNonNil.andNot(facts.okNonNil)
	facts.falseNonNil.union(softFacts.falseNonNil)
	facts.defaultFalseNonNil.union(softFacts.defaultFalseNonNil)
	facts.defaultFalseNonNil.andNot(facts.falseNonNil)
}

func diffBoolOutcomeFacts(in, t, fState flowState, lhsEscaped bool) boolOutcomeFacts {
	var out boolOutcomeFacts
	tProven := t.provenNonNil()
	fProven := fState.provenNonNil()
	tStrictNN := t.nonNil.clone()
	tStrictNN.andNot(t.defaultOnlyTrusted)
	fStrictNN := fState.nonNil.clone()
	fStrictNN.andNot(fState.defaultOnlyTrusted)
	inStrictNN := in.nonNil.clone()
	inStrictNN.andNot(in.defaultOnlyTrusted)
	switch {
	case t.reachable && fState.reachable:
		out.okNonNil = tStrictNN.clone()
		out.okNonNil.andNot(fStrictNN)
		out.defaultOkNonNil = t.nonNil.clone()
		out.defaultOkNonNil.andNot(fState.nonNil)
		out.defaultOkNonNil.andNot(out.okNonNil)
		out.okProven = tProven.clone()
		out.okProven.andNot(fProven)

		out.falseNonNil = fStrictNN.clone()
		out.falseNonNil.andNot(tStrictNN)
		out.defaultFalseNonNil = fState.nonNil.clone()
		out.defaultFalseNonNil.andNot(t.nonNil)
		out.defaultFalseNonNil.andNot(out.falseNonNil)
		out.falseProven = fProven.clone()
		out.falseProven.andNot(tProven)

		out.trueNil = t.knownNil.clone()
		out.trueNil.andNot(fState.knownNil)
		out.falseNil = fState.knownNil.clone()
		out.falseNil.andNot(t.knownNil)
		out.trueNilCheck = out.trueNil.clone()
		out.trueNilCheck.intersect(t.priorNilCheck)
		out.falseNilCheck = out.falseNil.clone()
		out.falseNilCheck.intersect(fState.priorNilCheck)
	case t.reachable:
		out.okNonNil = tStrictNN.clone()
		out.okNonNil.andNot(inStrictNN)
		out.defaultOkNonNil = t.nonNil.clone()
		out.defaultOkNonNil.andNot(in.nonNil)
		out.defaultOkNonNil.andNot(out.okNonNil)
		out.okProven = tProven.clone()
		out.okProven.andNot(in.provenNonNil())
		out.trueNil = t.knownNil.clone()
		out.trueNil.andNot(in.knownNil)
		out.trueNilCheck = out.trueNil.clone()
		out.trueNilCheck.intersect(t.priorNilCheck)

		if !lhsEscaped {
			// False outcome is infeasible: mark the unescaped bool as TOP on
			// its false edge (infeasibleFalseBools) so joins with reachable
			// iterations/branches preserve every false-outcome link (including
			// multi-pointer compound &&/|| guards) and keep Phase 1a/1b
			// monotone. Never mark escaped bools, which an opaque call or
			// concurrent mutation can flip to the previously infeasible outcome.
			out.infeasibleFalse = true
		}
	case fState.reachable:
		out.falseNonNil = fStrictNN.clone()
		out.falseNonNil.andNot(inStrictNN)
		out.defaultFalseNonNil = fState.nonNil.clone()
		out.defaultFalseNonNil.andNot(in.nonNil)
		out.defaultFalseNonNil.andNot(out.falseNonNil)
		out.falseProven = fProven.clone()
		out.falseProven.andNot(in.provenNonNil())
		out.falseNil = fState.knownNil.clone()
		out.falseNil.andNot(in.knownNil)
		out.falseNilCheck = out.falseNil.clone()
		out.falseNilCheck.intersect(fState.priorNilCheck)

		if !lhsEscaped {
			// True outcome is infeasible: mark the unescaped bool as TOP on
			// its true edge (infeasibleTrueBools) so joins with reachable
			// iterations/branches preserve every true-outcome link (including
			// multi-pointer compound &&/|| guards) and keep Phase 1a/1b
			// monotone. Never mark escaped bools, which an opaque call or
			// concurrent mutation can flip to the previously infeasible outcome.
			out.infeasibleTrue = true
		}
	}
	return out
}

func (f *funcFlow) withKilledPaths(ec *evalCtx, fn func(*evalCtx)) bitSet {
	var killed bitSet
	if ec == nil {
		subEC := &evalCtx{killedPaths: &killed}
		fn(subEC)
		return killed
	}
	prev := ec.killedPaths
	ec.killedPaths = &killed
	fn(ec)
	ec.killedPaths = prev
	if prev != nil {
		prev.union(killed)
	}
	return killed
}

func (f *funcFlow) restoreUnmutatedPolicyTrusted(pre flowState, out *flowState, mutated map[types.Object]bool, killedPaths bitSet) {
	if !out.reachable || pre.policyTrusted.isEmpty() {
		return
	}
	pre.policyTrusted.forEach(func(pid pathID) {
		if out.nonNil.has(pid) || out.knownNil.has(pid) || killedPaths.has(pid) {
			return
		}
		if p := f.paths.pathOf(pid); p.root != nil && p.usesAnyObj(mutated) {
			return
		}
		if obj := f.paths.objOf(pid); obj != nil && mutated[obj] {
			return
		}
		if pre.defaultOnlyTrusted.has(pid) {
			out.setDefaultOnlyTrustedNonNil(pid)
		} else {
			out.setPolicyTrustedNonNil(pid)
		}
	})
}

func (f *funcFlow) restoreUnmutatedPostReportNonNil(pre flowState, out *flowState, mutated map[types.Object]bool, killedPaths bitSet) {
	if !out.reachable || pre.postReportNonNil.isEmpty() {
		return
	}
	pre.postReportNonNil.forEach(func(pid pathID) {
		if out.postReportNonNil.has(pid) || killedPaths.has(pid) {
			return
		}
		if out.knownNil.has(pid) && !pre.knownNil.has(pid) {
			return
		}
		if p := f.paths.pathOf(pid); p.root != nil && p.usesAnyObj(mutated) {
			return
		}
		if obj := f.paths.objOf(pid); obj != nil && mutated[obj] {
			return
		}
		out.postReportNonNil.set(pid)
	})
}

func (f *funcFlow) clearObjectsFromBitSet(bs *bitSet, objs map[types.Object]bool) {
	for obj := range objs {
		if pid, ok := f.paths.lookupVar(obj); ok {
			bs.clear(pid)
		}
	}
}

// applyPointerAssign transfers non-nil/known-nil facts, post-report
// deduplication bits, and companion links on a bare pointer assignment.
// It deliberately does not copy priorNilCheck in flow-1: per [R-COPY] and
// [R-CHECK], bare pointer copies require separate `transferred` check-history
// records (distinct from direct priorNilCheck so a subsequent reassignment
// drops transferred history without erasing direct checks), which are owned
// by downstream stacked PR flow-2.
func (f *funcFlow) copySubPathsForAssign(dstPath canonPath, rhs ast.Expr, in flowState, lhsKilled, allEffects map[types.Object]bool, ms multiAssignScope, out *flowState, ec *evalCtx) {
	if rhs == nil || dstPath.root == nil {
		return
	}
	unwrapped := unwrapParen(rhs)
	if star, isStar := unwrapped.(*ast.StarExpr); isStar {
		if srcPath, st := decomposePath(f.info, star.X); st == pathOK {
			f.copySubPathFactsAndAliases(dstPath, srcPath, in, lhsKilled, allEffects, ms, out, ec)
		}
		return
	}
	if srcPath, st := decomposePath(f.info, unwrapped); st == pathOK {
		f.copySubPathFactsAndAliases(dstPath, srcPath, in, lhsKilled, allEffects, ms, out, ec)
	}
}

func (f *funcFlow) applyPointerAssign(lhsPID pathID, rhs ast.Expr, in flowState, lhsKilled, allEffects map[types.Object]bool, out *flowState, ec *evalCtx) {
	f.applyPointerAssignCore(lhsPID, rhs, in, lhsKilled, allEffects, out, ec, true)
}

func (f *funcFlow) applyPointerAssignNoAliasWrite(lhsPID pathID, rhs ast.Expr, in flowState, lhsKilled, allEffects map[types.Object]bool, out *flowState, ec *evalCtx) {
	f.applyPointerAssignCore(lhsPID, rhs, in, lhsKilled, allEffects, out, ec, false)
}

func (f *funcFlow) applyPointerAssignCore(lhsPID pathID, rhs ast.Expr, in flowState, lhsKilled, allEffects map[types.Object]bool, out *flowState, ec *evalCtx, recordAlias bool) {
	if f.isGuaranteedNonNilExpr(rhs) {
		out.setProvenNonNil(lhsPID)
		return
	}
	if isNilExpr(f.info, rhs) {
		out.knownNil.set(lhsPID)
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	if srcPath, st := resolveTrackedPath(f.info, rhs); st == pathOK {
		if srcPath.usesAnyObj(allEffects) {
			return
		}
		srcPID, ok := f.paths.lookupPath(srcPath)
		elemHard, elemSoft := f.containerProvesElemNonNil(srcPath, in, hardOnly)
		elemAllKN := f.containerProvesElemKnownNil(srcPath, in)
		if !ok {
			if elemHard {
				out.setProvenNonNil(lhsPID)
			} else if !hardOnly && elemSoft {
				out.setPolicyTrustedNonNil(lhsPID)
			} else if elemAllKN {
				out.knownNil.set(lhsPID)
			}
			return
		}
		if in.isHardProvenNonNil(srcPID) || elemHard {
			out.setProvenNonNil(lhsPID)
		} else if !hardOnly && (in.nonNil.has(srcPID) || (elemSoft && !in.knownNil.has(srcPID))) {
			if (!elemSoft || in.knownNil.has(srcPID)) && in.defaultOnlyTrusted.has(srcPID) {
				out.setDefaultOnlyTrustedNonNil(lhsPID)
			} else {
				out.setPolicyTrustedNonNil(lhsPID)
			}
		} else if in.knownNil.has(srcPID) || (elemAllKN && !in.nonNil.has(srcPID)) {
			out.knownNil.set(lhsPID)
		}
		if !hardOnly {
			if in.postReportNonNil.has(srcPID) {
				out.postReportNonNil.set(lhsPID)
			}
			if in.priorNilCheck.has(srcPID) || in.transferredPriorCheck.has(srcPID) {
				out.transferredPriorCheck.set(lhsPID)
			}
		}
		out.copyPathLinks(in, srcPID, lhsPID, hardOnly, lhsKilled, allEffects)
		// Producer (1): establish must-equal alias dst == src when src was not
		// itself killed by any LHS target (handles self-keyed `node = nodes[node.ID]`
		// and `n = n.next` cleanly).
		if recordAlias && lhsPID != srcPID && !srcPath.usesAnyObj(lhsKilled) {
			lhsPath := f.paths.pathOf(lhsPID)
			if lhsPath.root == nil || (!srcPath.hasPrefix(lhsPath) && !srcPath.usesIndexKeyPrefix(lhsPath)) {
				out.addAlias(lhsPID, srcPID, linkU)
			}
		}
		return
	}
	// Non-stable slice/array element copy (e.g. `p := xs[i+1]`): inherit
	// container-wide allElemsHard / allElemsSoft / allElemsKnownNil facts.
	if idx, isIdx := unwrapParen(rhs).(*ast.IndexExpr); isIdx && !isMapType(f.info.TypeOf(idx.X)) && !f.exprUsesAnyVar(rhs, allEffects) {
		fact := f.evalContainerExprFact(idx.X, in, hardOnly)
		if fact.allElemsHard {
			out.setProvenNonNil(lhsPID)
			return
		}
		if !hardOnly && fact.allElemsSoft {
			out.setPolicyTrustedNonNil(lhsPID)
			return
		}
		if fact.allElemsKnownNil {
			out.knownNil.set(lhsPID)
			return
		}
	}
	// Copy from non-stable or depth->3 expression with a reaching identical
	// literal-nil write (e.g. a.B.C.D.E = nil; v := a.B.C.D.E; _ = v.X).
	if nsID, entry, ok := f.nonStable.lookup(f.info, f.fset(), rhs); ok {
		if !entry.usesAnyVar(allEffects) && in.nonStableLitNil.has(nsID) {
			out.knownNil.set(lhsPID)
		}
	}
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

func (f *funcFlow) applyMultiAssign(
	lhs []ast.Expr,
	rhs ast.Expr,
	preAssign flowState,
	lhsKilled, allEffects map[types.Object]bool,
	rhsSnap holderSubtree,
	clearedPrefixes []holderKey,
	out *flowState,
	ec *evalCtx,
) {
	// Apply conservative alias / container / field invalidations for any
	// compound LHS target written by the multi-value expression (e.g.
	// `i, xs[i] = getNextPair()`, `xs[i], err = getPair()`, `a.P, err = getPair()`).
	for slotIdx, l := range lhs {
		if isBlankIdent(l) || baseIdentOf(l) != nil {
			continue
		}
		if _, isStar := unwrapParen(l).(*ast.StarExpr); isStar {
			continue
		}
		if tp, st := decomposePath(f.info, l); st == pathOK {
			if f.targetClobberedByOtherLHS(lhs, slotIdx, tp, preAssign) {
				f.applyClobberedCompoundWrite(tp, nil, preAssign, lhsKilled, allEffects, lhs, slotIdx, out, ec)
			} else {
				f.propagateSharedStorageWrite(tp, nil, preAssign, lhsKilled, allEffects, multiAssignScope{allLHS: lhs, slot: slotIdx}, out, ec)
				f.applyContainerElementWrite(tp, nil, preAssign, out, ec)
				f.applyFieldAliasingInvalidation(tp, nil, preAssign, out, ec)
			}
			continue
		}
		if idx, isIdx := unwrapParen(l).(*ast.IndexExpr); isIdx {
			var baseP canonPath
			var hasBase bool
			if isMapType(f.info.TypeOf(idx.X)) {
				if mp, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, idx.X)); st == pathOK && isContainerType(mp.typ) {
					baseP, hasBase = mp, true
				}
			} else if sp, _, okS := unwrapSharedSliceTarget(f.info, idx.X); okS {
				baseP, hasBase = sp, true
			} else if ap, st := decomposePath(f.info, idx.X); st == pathOK && isContainerType(ap.typ) {
				baseP, hasBase = ap, true
			}
			if hasBase {
				ep := baseP.appendSeg(pathSeg{kind: pathSegVarIdx, isMapIndex: baseP.isMap}, "[*]", "[*]", containerElemType(baseP.typ))
				f.applyContainerElementWrite(ep, nil, preAssign, out, ec)
			} else if _, contType, idxExpr, shifted, isDerefElem := extractDerefContainerElemWriteWithIndex(f.info, l); isDerefElem {
				f.applyDerefContainerElemWrite(contType, idxExpr, shifted, nil, preAssign, out, ec)
			}
		} else if sel, isSel := unwrapParen(l).(*ast.SelectorExpr); isSel {
			if selection := f.info.Selections[sel]; selection != nil && selection.Kind() == types.FieldVal {
				if fld, okF := selection.Obj().(*types.Var); okF {
					f.applyFieldAliasingInvalidation(bareVarPath(unknownAddrVar).appendField(fld), nil, preAssign, out, ec)
				}
			}
		}
	}

	unwrapped := unwrapParen(rhs)
	if _, isTA := unwrapped.(*ast.TypeAssertExpr); isTA && len(lhs) == 2 {
		f.applyHolderSubtree(lhs[0], rhsSnap, out)
		f.linkRefHolderAlias(lhs[0], rhs, clearedPrefixes, out)
		if !ec.hardOnly && !f.cfg.Strict && !f.lhsSlotClobbered(lhs, 0, preAssign) {
			f.linkDefaultOkTarget(lhs[0], lhs[1], out)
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

	// Map comma-ok proof #2 (`v, ok := m[k]` / `_, ok := m[k]`): `ok == true`
	// proves map base `m != nil` in BOTH Phase 1a (hard) and Phase 1b (both
	// modes), unless `m` or a prefix of `m` is an LHS target. Also records
	// [R-COPY] producer (2) `v == m[k]` when stable & non-self-keyed/self-base.
	if idx, isIdx := unwrapped.(*ast.IndexExpr); isIdx && len(lhs) == 2 && isMapType(f.info.TypeOf(idx.X)) {
		valClobbered := f.lhsSlotClobbered(lhs, 0, preAssign)
		mkp, mkSt := resolveTrackedPath(f.info, idx)
		mkSelfBlocked := mkSt != pathOK || f.targetWritesPath(lhs[0], mkp) || f.targetWritesPath(lhs[1], mkp)
		if !mkSelfBlocked && !valClobbered {
			if !isBlankIdent(lhs[0]) {
				if vp, vSt := decomposePath(f.info, lhs[0]); vSt == pathOK {
					f.copySubPathFactsAndAliases(vp, mkp, *out, nil, nil, multiAssignScope{}, out, ec)
				}
			}
			if mkPID, okMK := f.paths.lookupPath(mkp); okMK {
				if !isBlankIdent(lhs[0]) {
					if vp, vSt := resolveTrackedPath(f.info, lhs[0]); vSt == pathOK {
						if vPID, okV := f.paths.lookupPath(vp); okV && vPID != mkPID {
							out.addAlias(vPID, mkPID, linkU)
						}
					}
				}
			}
		}
		if okID := baseIdentOf(lhs[1]); okID != nil && okID.Name != "_" {
			if okObj := f.info.ObjectOf(okID); okObj != nil {
				mapSelfBlocked := false
				if mp, st := resolveTrackedPath(f.info, idx.X); st == pathOK && mp.isMap {
					if f.targetWritesPath(lhs[0], mp) || f.targetWritesPath(lhs[1], mp) {
						mapSelfBlocked = true
					} else if mPID, ok := f.paths.lookupPath(mp); ok {
						out.addProvenOkLink(okObj, mPID)
					}
				}
				mapFact := f.evalContainerExprFact(idx.X, *out, ec.hardOnly)
				if !mapSelfBlocked && mapFact.allElemsHard {
					if !isBlankIdent(lhs[0]) && !valClobbered {
						if vp, vSt := resolveTrackedPath(f.info, lhs[0]); vSt == pathOK && vp.root != okObj {
							if vPID, okV := f.paths.lookupPath(vp); okV {
								out.addProvenOkLink(okObj, vPID)
							}
						}
					}
					if !mkSelfBlocked {
						if mkPID, ok := f.paths.lookupPath(mkp); ok {
							out.addProvenOkLink(okObj, mkPID)
						}
					}
				} else if !ec.hardOnly && (!mapSelfBlocked && mapFact.allElemsSoft) {
					if !valClobbered {
						f.linkOkTarget(lhs[0], lhs[1], out)
					}
					if !mkSelfBlocked {
						if mkPID, ok := f.paths.lookupPath(mkp); ok {
							out.addOkLink(okObj, mkPID)
						}
					}
				} else if !ec.hardOnly && !f.cfg.Strict {
					if !valClobbered {
						f.linkDefaultOkTarget(lhs[0], lhs[1], out)
					}
					if !mkSelfBlocked {
						if mkPID, ok := f.paths.lookupPath(mkp); ok {
							out.addDefaultOkLink(okObj, mkPID)
						}
					}
				}
			}
		}
		return
	}

	if r, ok := unwrapped.(*ast.CallExpr); ok {
		for i, l := range lhs {
			if isBlankIdent(l) || f.lhsSlotClobbered(lhs, i, preAssign) || !f.isGuaranteedNonNilMultiReturnSlot(r, i) {
				continue
			}
			if p, st := resolveTrackedPath(f.info, l); st == pathOK {
				if pid, found := f.paths.lookupPath(p); found {
					out.setProvenNonNil(pid)
				}
			}
		}
	}

	if ec.hardOnly {
		return
	}

	if r, ok := unwrapped.(*ast.CallExpr); ok {
		if len(lhs) == 2 && isErrorsAsTypeCall(f.info, r) {
			if !f.lhsSlotClobbered(lhs, 0, preAssign) {
				f.linkOkTarget(lhs[0], lhs[1], out)
			}
			return
		}
		f.linkErrorReturn(lhs, r, preAssign, out)
	}
}

func (f *funcFlow) pkgSummary() *pkgSummary {
	if f == nil || f.typeCaches == nil {
		return nil
	}
	return f.typeCaches.pkgSummary
}

func (f *funcFlow) isGuaranteedNonNilExpr(expr ast.Expr) bool {
	if f == nil {
		return false
	}
	return isGuaranteedNonNilExprWithSummary(f.info, expr, f.pkgSummary())
}

func (f *funcFlow) isGuaranteedNonNilMultiReturnSlot(call *ast.CallExpr, slot int) bool {
	if f == nil || f.info == nil || call == nil {
		return false
	}
	fn, _ := calleeFunc(f.info, call)
	return f.pkgSummary().hasNonNilReturn(fn, slot)
}

func (f *funcFlow) isProvablyNonNilErrExpr(expr ast.Expr) bool {
	if f == nil || f.info == nil || expr == nil {
		return false
	}
	var pv *pkgVarIndex
	if f.typeCaches != nil {
		pv = f.typeCaches.pkgVars
	}
	return isProvablyNonNilErrExprWithSummary(f.info, expr, pv, f.pkgSummary())
}

func (f *funcFlow) isNilSafeDirectMethodCall(sel *ast.SelectorExpr, isCalled bool) bool {
	if !isCalled || f == nil || f.info == nil || sel == nil {
		return false
	}
	sum := f.pkgSummary()
	if sum == nil {
		return false
	}
	selection := f.info.Selections[sel]
	if selection == nil || selection.Kind() != types.MethodVal || len(selection.Index()) != 1 {
		return false
	}
	fn, ok := selection.Obj().(*types.Func)
	if !ok || fn == nil {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil || !isPointerType(sig.Recv().Type()) {
		return false
	}
	return sum.isNilSafeReceiver(fn)
}

func (f *funcFlow) linkErrorReturn(lhs []ast.Expr, call *ast.CallExpr, preAssign flowState, out *flowState) {
	if len(lhs) < 2 {
		return
	}
	errID := baseIdentOf(lhs[len(lhs)-1])
	if errID == nil || errID.Name == "_" {
		return
	}
	errObj := f.info.ObjectOf(errID)
	if errObj == nil {
		return
	}
	tuple, ok := f.info.TypeOf(call).(*types.Tuple)
	if !ok || tuple.Len() != len(lhs) {
		return
	}
	if !implementsError(tuple.At(tuple.Len() - 1).Type()) {
		return
	}
	for i := range len(lhs) - 1 {
		if isBlankIdent(lhs[i]) || f.lhsSlotClobbered(lhs, i, preAssign) {
			continue
		}
		if p, st := resolveTrackedPath(f.info, lhs[i]); st == pathOK {
			if p.isBare() && p.root == errObj {
				continue
			}
			if pid, found := f.paths.lookupPath(p); found {
				out.addErrLink(errObj, pid)
			}
		}
	}
}

func (f *funcFlow) linkErrorReturnObjs(objs []types.Object, call *ast.CallExpr, out *flowState) {
	if len(objs) < 2 {
		return
	}
	errObj := objs[len(objs)-1]
	if errObj == nil {
		return
	}
	tuple, ok := f.info.TypeOf(call).(*types.Tuple)
	if !ok || tuple.Len() != len(objs) {
		return
	}
	if !implementsError(tuple.At(tuple.Len() - 1).Type()) {
		return
	}
	for i := range len(objs) - 1 {
		obj := objs[i]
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
	if okObj == nil || isBlankIdent(valExpr) {
		return
	}
	if p, st := resolveTrackedPath(f.info, valExpr); st == pathOK {
		if p.isBare() && p.root == okObj {
			return
		}
		if pid, found := f.paths.lookupPath(p); found {
			out.addOkLink(okObj, pid)
		}
	}
}

func (f *funcFlow) linkDefaultOkTarget(valExpr, okExpr ast.Expr, out *flowState) {
	okID := baseIdentOf(okExpr)
	if okID == nil || okID.Name == "_" {
		return
	}
	okObj := f.info.ObjectOf(okID)
	if okObj == nil || isBlankIdent(valExpr) {
		return
	}
	if p, st := resolveTrackedPath(f.info, valExpr); st == pathOK {
		if p.isBare() && p.root == okObj {
			return
		}
		if pid, found := f.paths.lookupPath(p); found {
			out.addDefaultOkLink(okObj, pid)
		}
	}
}

func (f *funcFlow) linkOkTargetObjs(valObj, okObj types.Object, out *flowState) {
	if valObj == nil || okObj == nil || valObj == okObj {
		return
	}
	if pid, found := f.paths.lookupVar(valObj); found {
		out.addOkLink(okObj, pid)
	}
}

func (f *funcFlow) killPaths(state *flowState, pids bitSet, ec *evalCtx) {
	if pids.isEmpty() {
		return
	}
	if ec != nil && ec.phase1Killed != nil {
		ec.phase1Killed.union(pids)
	}
	if ec != nil && ec.killedPaths != nil {
		ec.killedPaths.union(pids)
	}
	state.nonNil.andNot(pids)
	state.policyTrusted.andNot(pids)
	state.defaultOnlyTrusted.andNot(pids)
	state.postReportNonNil.andNot(pids)
	state.knownNil.andNot(pids)
	state.inBounds.andNot(pids)
	state.transferredPriorCheck.andNot(pids)
	state.clearPathsLinks(pids)
	state.removeAliases(pids)
}

func (f *funcFlow) killPathPrefix(state *flowState, prefix canonPath, ec *evalCtx) {
	if prefix.root == nil {
		return
	}
	if ec != nil && ec.recordedMut != nil {
		ec.recordedMut[prefix.root] = true
	}
	f.killPaths(state, f.paths.pathsDependingOnPrefix(prefix), ec)
	if len(state.containers) > 0 || len(state.sliceAliases) > 0 {
		var killedCIDs bitSet
		for cidIdx, cp := range f.containers.paths {
			if cp.hasPrefix(prefix) || cp.usesIndexKeyPrefix(prefix) {
				cid := pathID(cidIdx)
				killedCIDs.set(cid)
				delete(state.containers, cid)
			}
		}
		if len(state.containers) == 0 {
			state.containers = nil
		}
		if !killedCIDs.isEmpty() && len(state.sliceAliases) > 0 {
			removeAliasesInMap(&state.sliceAliases, killedCIDs)
		}
	}
	if nsIDs := f.nonStable.idsUsingVar(prefix.root); !nsIDs.isEmpty() {
		state.nonStableLitNil.andNot(nsIDs)
		state.clearNonStableCoveredSet(nsIDs)
	}
}

func (f *funcFlow) killVar(state *flowState, obj types.Object, ec *evalCtx) {
	if ec != nil && ec.recordedMut != nil {
		ec.recordedMut[obj] = true
	}
	f.killPaths(state, f.paths.pathsDependingOnVar(obj), ec)
	if len(state.containers) > 0 || len(state.sliceAliases) > 0 {
		var killedCIDs bitSet
		for cidIdx, cp := range f.containers.paths {
			if cp.root == obj || cp.usesIndexVar(obj) {
				cid := pathID(cidIdx)
				killedCIDs.set(cid)
				delete(state.containers, cid)
			}
		}
		if len(state.containers) == 0 {
			state.containers = nil
		}
		if !killedCIDs.isEmpty() && len(state.sliceAliases) > 0 {
			removeAliasesInMap(&state.sliceAliases, killedCIDs)
		}
	}
	state.clearKeyLinks(obj)
	state.clearOkCompanionPolicy(obj)
	if nsIDs := f.nonStable.idsUsingVar(obj); !nsIDs.isEmpty() {
		state.nonStableLitNil.andNot(nsIDs)
		state.clearNonStableCoveredSet(nsIDs)
	}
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
func (f *funcFlow) applySingleCallSideEffects(call *ast.CallExpr, state *flowState, argMask phasedArgMask, ec *evalCtx, recorded map[types.Object]bool) {
	if call == nil || !state.reachable {
		return
	}
	if !isRealCall(f.info, call) {
		f.propagateCopyTaint(call, state)
		f.applyBuiltinDeleteOrClear(call, state, ec)
		f.applyBuiltinCopy(call, state, ec)
		if isBuiltinCall(f.info, call, "append") && len(call.Args) >= 2 && !isProvablyFreshAppendBase(f.info, call.Args[0]) {
			pre := state.clone()
			f.applyNonFreshAppendToOtherContainers(call, pre, state, ec)
		}
		return
	}
	if lit, ok := unwrapParen(call.Fun).(*ast.FuncLit); ok && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) && f.canInlineIIFE() {
		var preNN, prePR bitSet
		trackKilled := ec != nil && ec.killedPaths != nil
		if trackKilled {
			preNN = state.nonNil.clone()
			prePR = state.postReportNonNil.clone()
		}
		recordIIFEKilled := func() {
			if !trackKilled || !state.reachable {
				return
			}
			dropped := preNN
			dropped.andNot(state.nonNil)
			ec.killedPaths.union(dropped)
			droppedPR := prePR
			droppedPR.andNot(state.postReportNonNil)
			droppedPR.andNot(state.nonNil)
			ec.killedPaths.union(droppedPR)
		}
		if argMask.isEmpty() {
			if f.applyDirectIIFE(call, lit, state, ec, recorded) {
				recordIIFEKilled()
				return
			}
		} else {
			argState := state.clone()
			f.applyPhasedArgMask(&argState, argMask)
			if f.applyDirectIIFEWithArgState(call, lit, state, argState, false, ec, recorded) {
				recordIIFEKilled()
				return
			}
		}
	}
	f.applyCallEffects(call, state, ec, recorded)
}

func activeSiteNode(ec *evalCtx) (ast.Node, token.Pos) {
	if ec == nil {
		return nil, token.NoPos
	}
	if ec.curCall != nil {
		return ec.curCall, ec.curCall.Pos()
	}
	if ec.curBlock != nil && ec.curNodeIdx >= 0 && ec.curNodeIdx < len(ec.curBlock.Nodes) {
		n := ec.curBlock.Nodes[ec.curNodeIdx]
		if es, ok := n.(*ast.ExprStmt); ok && es.X != nil {
			return es.X, es.X.Pos()
		}
		return n, n.Pos()
	}
	if ec.curBlock != nil && ec.curBlock.Stmt != nil {
		return ec.curBlock.Stmt, ec.curBlock.Stmt.Pos()
	}
	return nil, token.NoPos
}

func (f *funcFlow) applyCallEffects(call *ast.CallExpr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	var prevCall *ast.CallExpr
	if ec != nil {
		prevCall = ec.curCall
		ec.curCall = call
	}
	f.taintMethodReceiver(call, state)
	f.killCallAddrEffects(call, state, ec, recorded)
	f.applyInvokedTaint(f.callTaint(call, *state), state, ec, recorded)
	f.applyCallTargetingAndContainerEffects(call, state, ec)
	f.clearEscapedKnownNil(state, ec)
	if ec != nil {
		ec.curCall = prevCall
	}
}

// clearEscapedKnownNil demotes proven non-nil facts (and proven ok-links) to
// policy-trusted (or clears them in Phase 1a) and clears knownNil (and
// nil-alias links) on tracked package-scope variables, address-taken locals,
// closure-written locals, captured outer variables, and escaped companion bool
// link keys after any real call, goroutine launch, or channel synchronization
// that may mutate them without leaving unescaped bare locals affected.
// Post-report deduplication bits (postReportNonNil) remain preserved per
// [R-EMIT] for NonTargetingOps.
func (f *funcFlow) clearEscapedKnownNil(state *flowState, ec *evalCtx) {
	if !state.reachable {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	preKN := state.knownNil.clone()
	if !f.escapedProvenDemoteTargets.isEmpty() {
		state.demoteEscapedProven(f.escapedProvenDemoteTargets, hardOnly)
	}
	if !f.pkgAndAddrTakenKnownNilTargets.isEmpty() &&
		(!state.knownNil.isEmpty() || len(state.trueNilLinks) > 0 || len(state.falseNilLinks) > 0 ||
			len(state.trueNilCheckLinks) > 0 || len(state.falseNilCheckLinks) > 0 || len(state.errorsAsRestores) > 0) {
		f.pkgAndAddrTakenKnownNilTargets.forEach(func(pid pathID) {
			state.clearKnownNilForNonTargetingCall(pid, hardOnly)
		})
	}
	if !hardOnly {
		_, opPos := activeSiteNode(ec)
		f.onNonTargetingOpPolicy(state, preKN, f.pkgAndAddrTakenKnownNilTargets, opPos, ec)
	}
	if len(f.escapedBoolObjs) > 0 {
		state.demoteEscapedBoolLinkKeys(f.escapedBoolObjs, hardOnly)
	}
	f.demoteEscapedContainersOnNonTargeting(state, hardOnly)
	// Any opaque call or channel sync invalidates reaching literal-nil writes on
	// non-stable expressions (*pp, items[i+1].Ptr, a.B.C.D.E).
	state.nonStableLitNil = bitSet{}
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
func (f *funcFlow) evalCgoFuncLit(fl *ast.FuncLit, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	if fl == nil || fl.Body == nil || !state.reachable {
		return
	}
	cur := state.clone()
	for _, stmt := range fl.Body.List {
		cur = f.evalCgoStmt(stmt, cur, ec)
	}
	if ec != nil && ec.phase1Killed != nil {
		dropped := state.nonNil.clone()
		dropped.andNot(cur.nonNil)
		ec.phase1Killed.union(dropped)
	}
	if recorded != nil {
		for i := range f.paths.len() {
			pid := pathID(i)
			if state.nonNil.has(pid) != cur.nonNil.has(pid) || state.knownNil.has(pid) != cur.knownNil.has(pid) {
				if root := f.paths.rootOf(pid); root != nil {
					recorded[root] = true
				}
			}
		}
	}
	*state = cur
}

func (f *funcFlow) evalCgoStmt(stmt ast.Stmt, state flowState, ec *evalCtx) flowState {
	switch s := stmt.(type) {
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok {
			return state
		}
		for _, spec := range gd.Specs {
			if vs, ok := spec.(*ast.ValueSpec); ok {
				state = f.transferValueSpec(vs, state, ec)
			}
		}
		return state
	case *ast.BlockStmt:
		for _, inner := range s.List {
			state = f.evalCgoStmt(inner, state, ec)
		}
		return state
	case *ast.ReturnStmt:
		// A return inside a cmd/cgo-synthesized wrapper returns from the wrapper
		// literal itself, never assigning the enclosing Go function's named results.
		out := state.clone()
		f.evalUnsequencedExprs(s.Results, &out, ec, nil)
		return out
	default:
		return f.transferNode(stmt, state, ec)
	}
}
