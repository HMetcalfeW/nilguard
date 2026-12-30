package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
	"go/version"

	"golang.org/x/tools/go/cfg"
)

// errVarStatus classifies whether an error variable is provably nil or provably
// non-nil on entry to a CFG block for [R-DEFER] Step 1 evaluation.
type errVarStatus uint8

const (
	errVarUnknown errVarStatus = iota
	errVarNil
	errVarNonNil
)

// closureCreationSite records a reachable CFG location where a direct non-IIFE
// FuncLit is created (or registered for go/defer).
type closureCreationSite struct {
	blk     *cfg.Block
	nodeIdx int
}

type closurePostWriteInfo struct {
	pos            token.Pos
	line           int
	isLitNil       bool
	isClosureWrite bool
}

// namedDeferResultPlan captures the 3-step [R-DEFER] (valState, errState)
// evaluation for one named pointer/map result variable of an enclosing function.
type namedDeferResultPlan struct {
	uncondHardNonNil          bool
	uncondSoftNonNil          bool
	uncondDefaultOnly         bool
	uncondKnownNil            bool
	unlockOnErrNil            bool
	unlockOnErrNilDefaultOnly bool
	unlockOnErrNotNil         bool
	unlockOnErrNotNilDefault  bool
	exitSlot                  SlotState
	unstableErrLine           int
	unstableErrName           string
}

// namedDeferSeed carries evaluated named-result plans for a deferred closure.
type namedDeferSeed struct {
	errObj types.Object
	plans  map[types.Object]namedDeferResultPlan
}

// closureEntrySeed carries converged enclosing-function state projected for a
// direct non-IIFE FuncLit (stored, go, or defer) per [R-CLOSURE] and [R-DEFER].
type closureEntrySeed struct {
	lit                   *ast.FuncLit
	state1a               flowState
	state1b               flowState
	parentPaths           *pathTable
	parentConts           *containerTable
	directCall            *ast.CallExpr
	isDeferCall           bool
	argState1a            flowState
	argState1b            flowState
	inheritableObjs       map[types.Object]bool
	inheritableContainers map[types.Object]bool
	postMutatedContainers map[types.Object]bool
	postLitNilContainers  map[types.Object]bool
	carriedCheckPaths     bitSet
	postWrites            map[types.Object]closurePostWriteInfo
	namedDefer            *namedDeferSeed
}

// fileHasGo122LoopVar reports whether the Go file containing pos uses Go 1.22+
// per-iteration loop-header variable scoping via types.Info.FileVersions.
func fileHasGo122LoopVar(info *types.Info, fset *token.FileSet, files []*ast.File, pos token.Pos) bool {
	if info == nil || fset == nil || !pos.IsValid() {
		return true
	}
	targetFile := fset.File(pos)
	if targetFile == nil {
		return true
	}
	for _, af := range files {
		if fset.File(af.Pos()) == targetFile {
			fv := info.FileVersions[af]
			if fv == "" {
				return true
			}
			return version.Compare(fv, "go1.22") >= 0
		}
	}
	return true
}

// collectLoopDeclVars computes, for every local variable declared inside a
// loop body (all Go versions) or loop header := (Go >= 1.22), whether
// re-execution starts a fresh variable instance per [R-CLOSURE], and maps
// Go >= 1.22 ForStmt.Init := variables to their enclosing *ast.ForStmt so
// entering KindForPost acts as a per-iteration declaration barrier.
func (f *funcFlow) collectLoopDeclVars(body *ast.BlockStmt) (map[types.Object]bool, map[types.Object]*ast.ForStmt) {
	out := make(map[types.Object]bool)
	forInit := make(map[types.Object]*ast.ForStmt)
	if body == nil || f.info == nil {
		return out, forInit
	}
	var files []*ast.File
	if f.pass != nil {
		files = f.pass.Files
	}
	go122 := fileHasGo122LoopVar(f.info, f.fset(), files, body.Pos())

	var walk func(n ast.Node, inLoop bool)
	walk = func(n ast.Node, inLoop bool) {
		if n == nil {
			return
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				walk(x.Body, inLoop)
			}
			return
		case *ast.ForStmt:
			if go122 && x.Init != nil {
				if as, ok := x.Init.(*ast.AssignStmt); ok && as.Tok == token.DEFINE {
					for _, l := range as.Lhs {
						if id := baseIdentOf(l); id != nil && id.Name != "_" {
							if obj := f.info.Defs[id]; obj != nil {
								out[obj] = true
								forInit[obj] = x
							}
						}
					}
				}
			}
			walk(x.Body, true)
			return
		case *ast.RangeStmt:
			if go122 && x.Tok == token.DEFINE {
				for _, target := range []ast.Expr{x.Key, x.Value} {
					if id := baseIdentOf(target); id != nil && id.Name != "_" {
						if obj := f.info.Defs[id]; obj != nil {
							out[obj] = true
						}
					}
				}
			}
			walk(x.Body, true)
			return
		case *ast.AssignStmt:
			if inLoop && x.Tok == token.DEFINE {
				for _, l := range x.Lhs {
					if id := baseIdentOf(l); id != nil && id.Name != "_" {
						if obj := f.info.Defs[id]; obj != nil {
							out[obj] = true
						}
					}
				}
			}
		case *ast.ValueSpec:
			if inLoop {
				for _, name := range x.Names {
					if name != nil && name.Name != "_" {
						if obj := f.info.Defs[name]; obj != nil {
							out[obj] = true
						}
					}
				}
			}
		}
		ast.Inspect(n, func(child ast.Node) bool {
			if child == nil || child == n {
				return true
			}
			walk(child, inLoop)
			return false
		})
	}
	walk(body, false)
	return out, forInit
}

// collectNonIIFEClosureSeeds computes entry-state seeds for every direct
// non-IIFE FuncLit inside f after Phase 1a and Phase 1b fixpoints converge.
func (f *funcFlow) collectNonIIFEClosureSeeds(
	body *ast.BlockStmt,
	g *cfg.CFG,
	rpo []*cfg.Block,
	inStates1a, inStates1b []flowState,
	feas *phase1aFeasibility,
) map[*ast.FuncLit]*closureEntrySeed {
	if len(f.directFuncLits) == 0 || g == nil || len(rpo) == 0 {
		return nil
	}
	nonIIFE := make(map[*ast.FuncLit]bool)
	for _, lit := range f.directFuncLits {
		if !f.syncIIFELits[lit] {
			nonIIFE[lit] = true
		}
	}
	if len(nonIIFE) == 0 {
		return nil
	}

	// Map single-assigned local func vars to their FuncLit so `defer cleanup()`
	// and non-escaping sync stored closures `g := func() { ... }; g()` are
	// classified accurately per [R-CLOSURE] & [R-DEFER].
	litByVar, varByLit, varSyncCalled, varEscaped, varDeferred := f.classifyLocalFuncLitVars(body, nonIIFE)

	type rawSeed struct {
		sites       []closureCreationSite
		state1a     flowState
		state1b     flowState
		directCall  *ast.CallExpr
		isDeferCall bool
		argState1a  flowState
		argState1b  flowState
		deferSites  []closureCreationSite
		isGoLit     bool
		isDeferLit  bool
	}
	seeds := make(map[*ast.FuncLit]*rawSeed, len(nonIIFE))
	getSeed := func(lit *ast.FuncLit) *rawSeed {
		rs := seeds[lit]
		if rs == nil {
			rs = &rawSeed{}
			seeds[lit] = rs
		}
		return rs
	}

	// Identify which CFG blocks contain any direct non-IIFE FuncLit or defer of
	// a local FuncLit variable.
	blockHasTarget := make([]bool, len(g.Blocks))
	for _, blk := range rpo {
		if !inStates1b[blk.Index].reachable {
			continue
		}
		for _, node := range blk.Nodes {
			found := false
			ast.Inspect(node, func(n ast.Node) bool {
				if n == nil || found {
					return false
				}
				if fl, ok := n.(*ast.FuncLit); ok {
					if nonIIFE[fl] {
						found = true
						return false
					}
					return f.inCgoFile && isCgoSynthesizedFuncLit(fl)
				}
				if ds, ok := n.(*ast.DeferStmt); ok && ds.Call != nil {
					if id := baseIdentOf(ds.Call.Fun); id != nil {
						if litByVar[f.info.ObjectOf(id)] != nil {
							found = true
							return false
						}
					}
				}
				return true
			})
			if found {
				blockHasTarget[blk.Index] = true
				break
			}
		}
	}

	// Replay Phase 1a and Phase 1b across blocks containing non-IIFE FuncLits
	// to capture exact pre-creation and direct-call arg states.
	for _, blk := range rpo {
		if !blockHasTarget[blk.Index] || !inStates1b[blk.Index].reachable {
			continue
		}
		s1a := inStates1a[blk.Index].clone()
		s1b := inStates1b[blk.Index].clone()
		ec1a := &evalCtx{hardOnly: true, curBlock: blk, curNodeIdx: -1, phase1a: feas}
		ec1b := &evalCtx{curBlock: blk, curNodeIdx: -1, phase1a: feas}
		start1a := f.applyBlockEntry(blk, &s1a, ec1a)
		start1b := f.applyBlockEntry(blk, &s1b, ec1b)
		start := max(start1a, start1b)

		for i := start; i < len(blk.Nodes); i++ {
			if !s1b.reachable {
				break
			}
			node := blk.Nodes[i]
			// Capture direct `go func(...){...}(args)` / `defer func(...){...}(args)`
			// and any direct non-IIFE FuncLit appearing inside node.
			switch stmt := node.(type) {
			case *ast.GoStmt:
				if stmt.Call != nil {
					if lit, ok := unwrapParen(stmt.Call.Fun).(*ast.FuncLit); ok && nonIIFE[lit] {
						rs := getSeed(lit)
						rs.isGoLit = true
						rs.directCall = stmt.Call
						rs.sites = append(rs.sites, closureCreationSite{blk: blk, nodeIdx: i})
						a1a := s1a.clone()
						a1b := s1b.clone()
						m1a := f.evalCallCalleeAndArgs(stmt.Call, stmt.Call.Args, &a1a, ec1a, nil)
						m1b := f.evalCallCalleeAndArgs(stmt.Call, stmt.Call.Args, &a1b, ec1b, nil)
						rs.state1a = meetFlowState(rs.state1a, a1a)
						rs.state1b = meetFlowState(rs.state1b, a1b)
						if !m1a.isEmpty() {
							f.applyPhasedArgMask(&a1a, m1a)
						}
						if !m1b.isEmpty() {
							f.applyPhasedArgMask(&a1b, m1b)
						}
						rs.argState1a = meetFlowState(rs.argState1a, a1a)
						rs.argState1b = meetFlowState(rs.argState1b, a1b)
					}
				}
			case *ast.DeferStmt:
				if stmt.Call != nil {
					if lit, ok := unwrapParen(stmt.Call.Fun).(*ast.FuncLit); ok && nonIIFE[lit] {
						rs := getSeed(lit)
						rs.isDeferLit = true
						rs.isDeferCall = true
						rs.directCall = stmt.Call
						rs.sites = append(rs.sites, closureCreationSite{blk: blk, nodeIdx: i})
						rs.deferSites = append(rs.deferSites, closureCreationSite{blk: blk, nodeIdx: i})
						a1a := s1a.clone()
						a1b := s1b.clone()
						m1a := f.evalCallCalleeAndArgs(stmt.Call, stmt.Call.Args, &a1a, ec1a, nil)
						m1b := f.evalCallCalleeAndArgs(stmt.Call, stmt.Call.Args, &a1b, ec1b, nil)
						rs.state1a = meetFlowState(rs.state1a, a1a)
						rs.state1b = meetFlowState(rs.state1b, a1b)
						if !m1a.isEmpty() {
							f.applyPhasedArgMask(&a1a, m1a)
						}
						if !m1b.isEmpty() {
							f.applyPhasedArgMask(&a1b, m1b)
						}
						rs.argState1a = meetFlowState(rs.argState1a, a1a)
						rs.argState1b = meetFlowState(rs.argState1b, a1b)
					} else if id := baseIdentOf(stmt.Call.Fun); id != nil {
						if lit := litByVar[f.info.ObjectOf(id)]; lit != nil {
							rs := getSeed(lit)
							rs.isDeferLit = true
							rs.deferSites = append(rs.deferSites, closureCreationSite{blk: blk, nodeIdx: i})
						}
					}
				}
			}
			// Record any other direct non-IIFE FuncLit created inside node (stored, callback arg, etc.).
			ast.Inspect(node, func(n ast.Node) bool {
				if n == nil {
					return false
				}
				if fl, ok := n.(*ast.FuncLit); ok {
					if nonIIFE[fl] {
						rs := getSeed(fl)
						// Avoid duplicating direct go/defer FuncLit already recorded for this node.
						already := false
						for _, existing := range rs.sites {
							if existing.blk == blk && existing.nodeIdx == i {
								already = true
								break
							}
						}
						if !already {
							rs.sites = append(rs.sites, closureCreationSite{blk: blk, nodeIdx: i})
							rs.state1a = meetFlowState(rs.state1a, s1a)
							rs.state1b = meetFlowState(rs.state1b, s1b)
						}
						return false
					}
					return f.inCgoFile && isCgoSynthesizedFuncLit(fl)
				}
				return true
			})

			ec1a.curNodeIdx = i
			ec1b.curNodeIdx = i
			if s1a.reachable {
				s1a = f.transferNode(node, s1a, ec1a)
			}
			s1b = f.transferNode(node, s1b, ec1b)
		}
	}

	// Precompute per-FuncLit written outer vars (for invariant 2 exemption on
	// same-function defer writes and self-writes in named-result defers).
	litWritesObj := make(map[*ast.FuncLit]map[types.Object]bool, len(nonIIFE))
	litIsDefer := make(map[*ast.FuncLit]bool, len(nonIIFE))
	litIsSyncStored := make(map[*ast.FuncLit]bool, len(nonIIFE))
	for lit := range nonIIFE {
		litWritesObj[lit] = f.collectDirectClosureWrittenVars(lit)
		rs := seeds[lit]
		if rs != nil && rs.isDeferLit {
			litIsDefer[lit] = true
		}
		if fnObj := varByLit[lit]; fnObj != nil {
			if varDeferred[fnObj] && !varSyncCalled[fnObj] && !varEscaped[fnObj] {
				litIsDefer[lit] = true
			}
			if !varEscaped[fnObj] && !varDeferred[fnObj] && (rs == nil || (!rs.isGoLit && !rs.isDeferLit)) {
				litIsSyncStored[lit] = true
			}
		}
	}
	loopDeclVars, forInitLoops := f.collectLoopDeclVars(body)
	namedResults := f.collectNamedResultObjs()
	trailingErrObj := f.trailingNamedErrObj()

	result := make(map[*ast.FuncLit]*closureEntrySeed, len(seeds))
	for lit, rs := range seeds {
		if len(rs.sites) == 0 || !rs.state1b.reachable {
			continue
		}
		isNonEscapingSyncStored := litIsSyncStored[lit]
		isDirectGoOrDefer := rs.directCall != nil

		// Compute disqualifying closure writes (invariant 2), including nested
		// non-IIFE closures inside synchronous IIFEs.
		disqualClosureWrite := f.collectDisqualifyingClosureWrites(
			body,
			lit,
			litIsDefer[lit],
			isNonEscapingSyncStored,
			false,
			litIsDefer,
			litIsSyncStored,
			namedResults,
		)
		for otherLit, written := range litWritesObj {
			if otherLit == lit && litIsDefer[lit] {
				// Same-defer self-writes to named results are exempt.
				for obj := range written {
					if !namedResults[obj] {
						disqualClosureWrite[obj] = true
					}
				}
				continue
			}
			if isNonEscapingSyncStored && litIsDefer[otherLit] {
				// Exemption 2(b): same-function defer writes do not disqualify
				// non-escaping synchronously invoked stored closures.
				continue
			}
			for obj := range written {
				disqualClosureWrite[obj] = true
			}
		}

		// Determine inheritable bare locals (invariants 1-3) and carried checks.
		inheritableObjs := make(map[types.Object]bool)
		postWrites := make(map[types.Object]closurePostWriteInfo)
		var carriedChecks bitSet
		candObjs := make(map[types.Object]bool)
		for i := range f.paths.len() {
			p := f.paths.pathOf(pathID(i))
			if p.isBare() && p.root != nil && !isPackageGlobalVar(p.root) {
				candObjs[p.root] = true
			}
		}
		// Also include companion bool and error variables used in links.
		for _, entry := range rs.state1b.linkMaps() {
			for kObj := range *entry.m {
				if kObj != nil && !isPackageGlobalVar(kObj) {
					candObjs[kObj] = true
				}
			}
		}
		for obj := range candObjs {
			// Named results in defer closures are NEVER inherited from the defer
			// registration site (defer executes at function exit; named results
			// are seeded exclusively by buildNamedDeferSeed Step 7).
			if litIsDefer[lit] && namedResults[obj] {
				continue
			}
			if f.addrTakenSet[obj] || disqualClosureWrite[obj] {
				if disqualClosureWrite[obj] {
					pos, isNilW := f.findFirstWriteInfoInNode(body, obj)
					postWrites[obj] = closurePostWriteInfo{
						pos:            pos,
						line:           f.lineOf(pos),
						isLitNil:       isNilW,
						isClosureWrite: !isNilW,
					}
				}
				continue
			}
			if (f.isFuncLit || f.iifeDepth > 0) && !f.localDefs[obj] && !f.funcSigDefs[obj] &&
				(f.enclosingMutatedObjs[obj] || f.mutatedOrAddrTakenObjs[obj]) {
				continue
			}
			if f.hasReachablePostCreationWrite(rs.sites, obj, loopDeclVars[obj], forInitLoops[obj], namedResults[obj] && !litIsDefer[lit], isDirectGoOrDefer, feas) {
				pos, isNilW := f.findFirstWriteInfoInNode(body, obj)
				postWrites[obj] = closurePostWriteInfo{
					pos:      pos,
					line:     f.lineOf(pos),
					isLitNil: isNilW,
				}
				continue
			}
			inheritableObjs[obj] = true
		}

		// Carry outer checks/guards for non-inheritable bare locals and compound paths.
		for i := range f.paths.len() {
			pid := pathID(i)
			p := f.paths.pathOf(pid)
			if p.root == nil {
				continue
			}
			if p.isBare() && inheritableObjs[p.root] {
				continue
			}
			if rs.state1b.priorNilCheck.has(pid) || rs.state1b.transferredPriorCheck.has(pid) ||
				(rs.state1b.nonNil.has(pid) && f.hasNilCheck.has(pid)) {
				carriedChecks.set(pid)
			}
		}

		// Determine inheritable local containers (slices, arrays, maps).
		inheritableContainers := make(map[types.Object]bool)
		postMutatedContainers := make(map[types.Object]bool)
		postLitNilContainers := make(map[types.Object]bool)
		for cidIdx, cp := range f.containers.paths {
			if !cp.isBare() || cp.root == nil || isPackageGlobalVar(cp.root) {
				continue
			}
			cObj := cp.root
			if litIsDefer[lit] && namedResults[cObj] {
				continue
			}
			if f.addrTakenSet[cObj] || disqualClosureWrite[cObj] ||
				(f.cMeta != nil && (f.cMeta.elemAddrTakenRoot[cObj] || f.cMeta.elementAliased[cObj])) {
				postMutatedContainers[cObj] = true
				continue
			}
			if (f.isFuncLit || f.iifeDepth > 0) && !f.localDefs[cObj] && !f.funcSigDefs[cObj] &&
				(f.enclosingMutatedObjs[cObj] || f.mutatedOrAddrTakenObjs[cObj]) {
				postMutatedContainers[cObj] = true
				continue
			}
			if f.hasReachablePostCreationWrite(rs.sites, cObj, loopDeclVars[cObj], forInitLoops[cObj], namedResults[cObj], isDirectGoOrDefer, feas) {
				postMutatedContainers[cObj] = true
				continue
			}
			mutElem, litNilElem := f.hasReachablePostCreationContainerMutation(rs.sites, pathID(cidIdx), loopDeclVars[cObj], rs.directCall, lit, litByVar, feas)
			if mutElem {
				postMutatedContainers[cObj] = true
				if litNilElem {
					postLitNilContainers[cObj] = true
				}
				continue
			}
			// Check whether any other non-IIFE closure (or concurrent go/defer call) writes elements of this container.
			if f.anyNonIIFEClosureMutatesContainer(body, nonIIFE, lit, rs.directCall, isNonEscapingSyncStored, litIsDefer, pathID(cidIdx)) {
				postMutatedContainers[cObj] = true
				continue
			}
			inheritableContainers[cObj] = true
		}

		// Named-result defer evaluation (F2-21, [R-DEFER]).
		var ndSeed *namedDeferSeed
		if len(namedResults) > 0 && litIsDefer[lit] && len(rs.deferSites) > 0 {
			ndSeed = f.buildNamedDeferSeed(body, lit, rs.deferSites, namedResults, trailingErrObj, litWritesObj, litIsDefer, litIsSyncStored, rpo, inStates1a, inStates1b, feas)
		}

		result[lit] = &closureEntrySeed{
			lit:                   lit,
			state1a:               rs.state1a,
			state1b:               rs.state1b,
			parentPaths:           f.paths,
			parentConts:           f.containers,
			directCall:            rs.directCall,
			isDeferCall:           rs.isDeferCall,
			argState1a:            rs.argState1a,
			argState1b:            rs.argState1b,
			inheritableObjs:       inheritableObjs,
			inheritableContainers: inheritableContainers,
			postMutatedContainers: postMutatedContainers,
			postLitNilContainers:  postLitNilContainers,
			carriedCheckPaths:     carriedChecks,
			postWrites:            postWrites,
			namedDefer:            ndSeed,
		}
	}
	return result
}

func (f *funcFlow) classifyLocalFuncLitVars(
	body *ast.BlockStmt,
	nonIIFE map[*ast.FuncLit]bool,
) (
	litByVar map[types.Object]*ast.FuncLit,
	varByLit map[*ast.FuncLit]types.Object,
	syncCalled map[types.Object]bool,
	escaped map[types.Object]bool,
	deferred map[types.Object]bool,
) {
	litByVar = make(map[types.Object]*ast.FuncLit)
	varByLit = make(map[*ast.FuncLit]types.Object)
	syncCalled = make(map[types.Object]bool)
	escaped = make(map[types.Object]bool)
	deferred = make(map[types.Object]bool)
	if body == nil || f.info == nil {
		return
	}
	assignCount := make(map[types.Object]int)
	multiAssigned := make(map[types.Object]bool)

	recordAssign := func(lhs, rhs ast.Expr) {
		id := baseIdentOf(lhs)
		if id == nil || id.Name == "_" {
			return
		}
		obj := f.info.ObjectOf(id)
		if obj == nil || isPackageGlobalVar(obj) {
			return
		}
		assignCount[obj]++
		if assignCount[obj] > 1 {
			multiAssigned[obj] = true
			delete(litByVar, obj)
			return
		}
		if fl, ok := unwrapParen(rhs).(*ast.FuncLit); ok && nonIIFE[fl] {
			litByVar[obj] = fl
			varByLit[fl] = obj
		} else {
			multiAssigned[obj] = true
		}
	}

	// Pass 1: find single-assigned local func vars.
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if fl, ok := n.(*ast.FuncLit); ok {
			return f.inCgoFile && isCgoSynthesizedFuncLit(fl)
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
				for i := range x.Lhs {
					recordAssign(x.Lhs[i], x.Rhs[i])
				}
			}
		case *ast.ValueSpec:
			if len(x.Names) == len(x.Values) {
				for i := range x.Names {
					recordAssign(x.Names[i], x.Values[i])
				}
			}
		}
		return true
	})
	for obj, lit := range litByVar {
		if multiAssigned[obj] || f.addrTakenSet[obj] {
			delete(litByVar, obj)
			delete(varByLit, lit)
		}
	}
	if len(litByVar) == 0 {
		return
	}

	// Pass 2: classify calls (sync, defer, go) vs escapes on those func vars.
	var inspectUses func(n ast.Node, parent ast.Node)
	inspectUses = func(n ast.Node, parent ast.Node) {
		if n == nil {
			return
		}
		if fl, ok := n.(*ast.FuncLit); ok {
			if !f.inCgoFile || !isCgoSynthesizedFuncLit(fl) {
				// Any reference inside another FuncLit escapes.
				ast.Inspect(fl.Body, func(inner ast.Node) bool {
					if id, ok := inner.(*ast.Ident); ok {
						if obj := f.info.Uses[id]; litByVar[obj] != nil {
							escaped[obj] = true
						}
					}
					return true
				})
				return
			}
		}
		switch x := n.(type) {
		case *ast.DeferStmt:
			if x.Call != nil {
				if id := baseIdentOf(x.Call.Fun); id != nil {
					if obj := f.info.Uses[id]; litByVar[obj] != nil {
						deferred[obj] = true
						for _, arg := range x.Call.Args {
							inspectUses(arg, x.Call)
						}
						return
					}
				}
			}
		case *ast.GoStmt:
			if x.Call != nil {
				if id := baseIdentOf(x.Call.Fun); id != nil {
					if obj := f.info.Uses[id]; litByVar[obj] != nil {
						escaped[obj] = true
					}
				}
			}
		case *ast.CallExpr:
			if id := baseIdentOf(x.Fun); id != nil {
				if obj := f.info.Uses[id]; litByVar[obj] != nil {
					syncCalled[obj] = true
					for _, arg := range x.Args {
						inspectUses(arg, x)
					}
					return
				}
			}
		case *ast.Ident:
			if obj := f.info.Uses[x]; litByVar[obj] != nil {
				escaped[obj] = true
			}
		}
		ast.Inspect(n, func(child ast.Node) bool {
			if child == nil || child == n {
				return true
			}
			inspectUses(child, n)
			return false
		})
	}
	inspectUses(body, nil)
	return
}

func (f *funcFlow) collectDirectClosureWrittenVars(lit *ast.FuncLit) map[types.Object]bool {
	out := make(map[types.Object]bool)
	if lit == nil || lit.Body == nil || f.info == nil {
		return out
	}
	localDefs := make(map[types.Object]bool)
	ast.Inspect(lit, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if id, ok := n.(*ast.Ident); ok {
			if def := f.info.Defs[id]; def != nil {
				localDefs[def] = true
			}
		}
		if impl := f.info.Implicits[n]; impl != nil {
			localDefs[impl] = true
		}
		return true
	})
	mark := func(expr ast.Expr) {
		if id := baseIdentOf(expr); id != nil && id.Name != "_" {
			if obj := f.info.Uses[id]; obj != nil && !localDefs[obj] {
				out[obj] = true
			}
		}
	}
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				mark(l)
			}
		case *ast.IncDecStmt:
			mark(x.X)
		case *ast.RangeStmt:
			if x.Tok == token.ASSIGN {
				mark(x.Key)
				mark(x.Value)
			}
		case *ast.CallExpr:
			if targetID := errorsAsTarget(f.info, x); targetID != nil {
				mark(targetID)
			}
		}
		return true
	})
	return out
}

// collectDisqualifyingClosureWrites scans body across all nesting levels
// (including non-IIFE closures nested inside synchronous IIFEs or sync-stored
// closures) and returns outer variables written by non-exempt closures.
func (f *funcFlow) collectDisqualifyingClosureWrites(
	body *ast.BlockStmt,
	selfLit *ast.FuncLit,
	selfIsDefer bool,
	selfIsSyncStored bool,
	forNamedDefer bool,
	litIsDefer map[*ast.FuncLit]bool,
	litIsSyncStored map[*ast.FuncLit]bool,
	namedResults map[types.Object]bool,
) map[types.Object]bool {
	out := make(map[types.Object]bool)
	if body == nil || f.info == nil {
		return out
	}

	collectLitDefs := func(fl *ast.FuncLit) map[types.Object]bool {
		defs := make(map[types.Object]bool)
		ast.Inspect(fl, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if nested, ok := n.(*ast.FuncLit); ok && nested != fl {
				return false
			}
			if id, ok := n.(*ast.Ident); ok {
				if def := f.info.Defs[id]; def != nil {
					defs[def] = true
				}
			}
			if impl := f.info.Implicits[n]; impl != nil {
				defs[impl] = true
			}
			return true
		})
		return defs
	}

	type walkMode uint8
	const (
		modeEnclosing walkMode = iota
		modeSelfDefer
		modeDisqual
	)

	var walk func(n ast.Node, mode walkMode, inSyncIIFE bool, innerDefs map[types.Object]bool)
	recordWrite := func(expr ast.Expr, mode walkMode, innerDefs map[types.Object]bool) {
		if mode == modeEnclosing {
			return
		}
		id := baseIdentOf(expr)
		if id == nil || id.Name == "_" {
			return
		}
		obj := f.info.Uses[id]
		if obj == nil || innerDefs[obj] {
			return
		}
		if mode == modeSelfDefer {
			if forNamedDefer || namedResults[obj] {
				return
			}
		}
		out[obj] = true
	}

	mergeDefs := func(base, add map[types.Object]bool) map[types.Object]bool {
		if len(base) == 0 {
			return add
		}
		m := make(map[types.Object]bool, len(base)+len(add))
		for k := range base {
			m[k] = true
		}
		for k := range add {
			m[k] = true
		}
		return m
	}

	enterFuncLit := func(fl *ast.FuncLit, curMode walkMode, isDirectIIFE, isGo bool, innerDefs map[types.Object]bool) {
		if fl == nil || fl.Body == nil {
			return
		}
		if f.inCgoFile && isCgoSynthesizedFuncLit(fl) {
			walk(fl.Body, curMode, false, innerDefs)
			return
		}
		nextDefs := mergeDefs(innerDefs, collectLitDefs(fl))
		if isDirectIIFE {
			walk(fl.Body, curMode, true, nextDefs)
			return
		}
		if curMode == modeDisqual || isGo {
			walk(fl.Body, modeDisqual, false, nextDefs)
			return
		}
		if fl == selfLit && selfIsDefer {
			walk(fl.Body, modeSelfDefer, false, nextDefs)
			return
		}
		if selfIsSyncStored && litIsDefer[fl] {
			walk(fl.Body, modeEnclosing, false, nextDefs)
			return
		}
		if forNamedDefer && litIsSyncStored[fl] {
			walk(fl.Body, modeEnclosing, false, nextDefs)
			return
		}
		walk(fl.Body, modeDisqual, false, nextDefs)
	}

	walk = func(n ast.Node, mode walkMode, inSyncIIFE bool, innerDefs map[types.Object]bool) {
		if n == nil {
			return
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			enterFuncLit(x, mode, false, false, innerDefs)
			return
		case *ast.GoStmt:
			if x.Call != nil {
				for _, arg := range x.Call.Args {
					walk(arg, mode, inSyncIIFE, innerDefs)
				}
				if fl, ok := unwrapParen(x.Call.Fun).(*ast.FuncLit); ok {
					enterFuncLit(fl, mode, false, true, innerDefs)
				} else {
					walk(x.Call.Fun, mode, inSyncIIFE, innerDefs)
				}
			}
			return
		case *ast.DeferStmt:
			if x.Call != nil {
				for _, arg := range x.Call.Args {
					walk(arg, mode, inSyncIIFE, innerDefs)
				}
				if fl, ok := unwrapParen(x.Call.Fun).(*ast.FuncLit); ok {
					if mode != modeDisqual && inSyncIIFE {
						// Defer registered directly inside a synchronous IIFE executes before the IIFE returns.
						nextDefs := mergeDefs(innerDefs, collectLitDefs(fl))
						if fl.Body != nil {
							walk(fl.Body, mode, false, nextDefs)
						}
					} else {
						enterFuncLit(fl, mode, false, false, innerDefs)
					}
				} else {
					walk(x.Call.Fun, mode, inSyncIIFE, innerDefs)
				}
			}
			return
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
				return
			}
			if targetID := errorsAsTarget(f.info, x); targetID != nil {
				recordWrite(targetID, mode, innerDefs)
			}
			if fl, ok := unwrapParen(x.Fun).(*ast.FuncLit); ok {
				for _, arg := range x.Args {
					walk(arg, mode, inSyncIIFE, innerDefs)
				}
				enterFuncLit(fl, mode, true, false, innerDefs)
				return
			}
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				recordWrite(l, mode, innerDefs)
			}
		case *ast.IncDecStmt:
			recordWrite(x.X, mode, innerDefs)
		case *ast.RangeStmt:
			if x.Tok == token.ASSIGN {
				recordWrite(x.Key, mode, innerDefs)
				recordWrite(x.Value, mode, innerDefs)
			}
		}
		ast.Inspect(n, func(child ast.Node) bool {
			if child == nil || child == n {
				return true
			}
			walk(child, mode, inSyncIIFE, innerDefs)
			return false
		})
	}

	walk(body, modeEnclosing, false, nil)
	return out
}

func (f *funcFlow) hasReachablePostCreationWrite(
	sites []closureCreationSite,
	obj types.Object,
	hasDeclBarrier bool,
	forInitLoop *ast.ForStmt,
	returnWritesNamedResult bool,
	isDirectGoOrDeferLit bool,
	feas *phase1aFeasibility,
) bool {
	if obj == nil || len(sites) == 0 {
		return false
	}
	v, ok := obj.(*types.Var)
	if !ok || v == nil {
		return false
	}
	p := bareVarPath(v)
	nodeDefinesObj := func(n ast.Node) bool {
		if !hasDeclBarrier || n == nil {
			return false
		}
		switch s := n.(type) {
		case *ast.AssignStmt:
			if s.Tok == token.DEFINE {
				for _, l := range s.Lhs {
					if id := baseIdentOf(l); id != nil && f.info.Defs[id] == obj {
						return true
					}
				}
			}
		case *ast.ValueSpec:
			for _, name := range s.Names {
				if name != nil && f.info.Defs[name] == obj {
					return true
				}
			}
		}
		return false
	}
	blockEntryDefinesObj := func(blk *cfg.Block) bool {
		if !hasDeclBarrier || blk == nil {
			return false
		}
		if forInitLoop != nil && blk.Kind == cfg.KindForPost && blk.Stmt == forInitLoop {
			return true
		}
		if blk.Kind != cfg.KindRangeBody {
			return false
		}
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		if !ok || rs.Tok != token.DEFINE {
			return false
		}
		for _, target := range []ast.Expr{rs.Key, rs.Value} {
			if id := baseIdentOf(target); id != nil && f.info.Defs[id] == obj {
				return true
			}
		}
		return false
	}
	nodeWritesObj := func(blk *cfg.Block, idx int) bool {
		if returnWritesNamedResult {
			if ret, ok := blk.Nodes[idx].(*ast.ReturnStmt); ok && len(ret.Results) > 0 {
				return true
			}
		}
		return f.nodeWritesPath(blk, idx, p)
	}

	visited := make(map[*cfg.Block]bool)
	var queue []*cfg.Block
	enqueueSuccs := func(blk *cfg.Block) {
		for i, succ := range blk.Succs {
			if !feas.isEdgeFeasible(blk, i) {
				continue
			}
			target := f.resolveEdgeTarget(blk, succ)
			if !visited[target] && feas.isBlockReachable(target) {
				visited[target] = true
				queue = append(queue, target)
			}
		}
	}

	for _, site := range sites {
		blk := site.blk
		if blk == nil {
			continue
		}
		// Check if the creation statement itself assigns obj (e.g. `p, fn = nil, func(){...}`
		// or `go run(func() { _ = p.X }, func() int { p = nil; return 0 }())`),
		// excluding the initial `:=` declaration of obj itself.
		if site.nodeIdx >= 0 && site.nodeIdx < len(blk.Nodes) && !nodeDefinesObj(blk.Nodes[site.nodeIdx]) {
			if isDirectGoOrDeferLit {
				var directArgs []ast.Expr
				switch stmt := blk.Nodes[site.nodeIdx].(type) {
				case *ast.GoStmt:
					if stmt.Call != nil {
						directArgs = stmt.Call.Args
					}
				case *ast.DeferStmt:
					if stmt.Call != nil {
						directArgs = stmt.Call.Args
					}
				}
				for _, arg := range directArgs {
					if f.exprCanMutatePath(arg, p) {
						return true
					}
				}
			} else if nodeWritesObj(blk, site.nodeIdx) {
				return true
			}
		}
		stopped := false
		for i := site.nodeIdx + 1; i < len(blk.Nodes); i++ {
			if nodeDefinesObj(blk.Nodes[i]) {
				stopped = true
				break
			}
			if nodeWritesObj(blk, i) {
				return true
			}
		}
		if !stopped {
			enqueueSuccs(blk)
		}
	}

	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		if blockEntryDefinesObj(blk) {
			continue
		}
		if f.blockEntryWritesPath(blk, p) {
			return true
		}
		stopped := false
		for i := range blk.Nodes {
			if nodeDefinesObj(blk.Nodes[i]) {
				stopped = true
				break
			}
			if nodeWritesObj(blk, i) {
				return true
			}
		}
		if !stopped {
			enqueueSuccs(blk)
		}
	}
	return false
}

func (f *funcFlow) inspectNodeContainerMutation(
	root ast.Node,
	cid pathID,
	skipCall *ast.CallExpr,
	skipLit *ast.FuncLit,
	descendAllFuncLits bool,
	litByVar map[types.Object]*ast.FuncLit,
) (mutated, litNil bool) {
	if root == nil {
		return false, false
	}
	cp := f.containers.pathOf(cid)
	if cp.root == nil {
		return false, false
	}
	matchesContainer := func(expr ast.Expr) bool {
		ep, st := decomposePath(f.info, expr)
		if st != pathOK {
			return false
		}
		if ep.equal(cp) {
			return true
		}
		if otherCID, ok := f.containers.lookup(ep); ok {
			return f.derivedBacking(cid, otherCID)
		}
		return false
	}
	matchesContainerOrSlice := func(expr ast.Expr) bool {
		cur := unwrapParen(expr)
		for {
			sl, ok := cur.(*ast.SliceExpr)
			if !ok {
				break
			}
			cur = unwrapParen(sl.X)
		}
		return matchesContainer(cur)
	}
	checkSharedAppend := func(call *ast.CallExpr) (bool, bool) {
		if !isBuiltinCall(f.info, call, "append") || len(call.Args) < 2 {
			return false, false
		}
		arg0 := unwrapParen(call.Args[0])
		targetsCID := false
		if sl, isSlice := arg0.(*ast.SliceExpr); isSlice {
			targetsCID = matchesContainerOrSlice(sl.X)
		} else if ep, st := decomposePath(f.info, arg0); st == pathOK && !ep.equal(cp) {
			if otherCID, ok := f.containers.lookup(ep); ok && f.derivedBacking(cid, otherCID) {
				targetsCID = true
			}
		}
		if !targetsCID {
			return false, false
		}
		hasNil := false
		if call.Ellipsis.IsValid() && len(call.Args) == 2 {
			if cl, okCL := unwrapParen(call.Args[1]).(*ast.CompositeLit); okCL {
				for _, elt := range cl.Elts {
					v := elt
					if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
						v = kv.Value
					}
					if isNilExpr(f.info, v) {
						hasNil = true
						break
					}
				}
			}
		} else {
			for _, arg := range call.Args[1:] {
				if isNilExpr(f.info, arg) {
					hasNil = true
					break
				}
			}
		}
		return true, hasNil
	}

	visitedLits := make(map[*ast.FuncLit]bool)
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
				if x == skipLit || x.Body == nil {
					return false
				}
				if descendAllFuncLits || (f.inCgoFile && isCgoSynthesizedFuncLit(x)) || f.syncIIFELits[x] {
					if !visitedLits[x] {
						visitedLits[x] = true
						walk(x.Body)
					}
				}
				return false
			case *ast.AssignStmt:
				for i, l := range x.Lhs {
					if idx, ok := unwrapParen(l).(*ast.IndexExpr); ok && matchesContainerOrSlice(idx.X) {
						mutated = true
						if len(x.Lhs) == len(x.Rhs) && isNilExpr(f.info, x.Rhs[i]) {
							litNil = true
						}
					}
				}
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
					return false
				}
				if fl, isFL := unwrapParen(x.Fun).(*ast.FuncLit); isFL && fl != skipLit && fl.Body != nil && !visitedLits[fl] {
					visitedLits[fl] = true
					walk(fl.Body)
				} else if litByVar != nil {
					if id := baseIdentOf(x.Fun); id != nil {
						if calledLit := litByVar[f.info.ObjectOf(id)]; calledLit != nil && calledLit != skipLit && calledLit.Body != nil && !visitedLits[calledLit] {
							visitedLits[calledLit] = true
							walk(calledLit.Body)
						}
					}
				}
				if x == skipCall {
					for _, arg := range x.Args {
						walk(arg)
					}
					return false
				}
				if isBuiltinCall(f.info, x, "clear") && len(x.Args) == 1 && matchesContainerOrSlice(x.Args[0]) {
					mutated = true
					if isSliceType(cp.typ) {
						litNil = true
					}
				} else if isBuiltinCall(f.info, x, "delete") && len(x.Args) == 2 && matchesContainerOrSlice(x.Args[0]) {
					mutated = true
				} else if isBuiltinCall(f.info, x, "copy") && len(x.Args) == 2 && matchesContainerOrSlice(x.Args[0]) {
					mutated = true
				} else if appMut, appNil := checkSharedAppend(x); appMut {
					mutated = true
					if appNil {
						litNil = true
					}
				} else if isRealCall(f.info, x) {
					if sel, ok := unwrapCallTarget(x.Fun).(*ast.SelectorExpr); ok && f.info.Selections[sel] != nil {
						if matchesContainerOrSlice(sel.X) {
							mutated = true
						}
					}
					for _, arg := range x.Args {
						if matchesContainerOrSlice(arg) {
							mutated = true
						} else if u, ok := unwrapParen(arg).(*ast.UnaryExpr); ok && u.Op == token.AND {
							if matchesContainerOrSlice(u.X) {
								mutated = true
							} else if idx, okI := unwrapParen(u.X).(*ast.IndexExpr); okI && matchesContainerOrSlice(idx.X) {
								mutated = true
							}
						}
					}
				}
			}
			return true
		})
	}
	walk(root)
	return mutated, litNil
}

func (f *funcFlow) hasReachablePostCreationContainerMutation(
	sites []closureCreationSite,
	cid pathID,
	hasDeclBarrier bool,
	directCall *ast.CallExpr,
	selfLit *ast.FuncLit,
	litByVar map[types.Object]*ast.FuncLit,
	feas *phase1aFeasibility,
) (mutated, litNil bool) {
	cp := f.containers.pathOf(cid)
	if cp.root == nil || len(sites) == 0 {
		return false, false
	}
	nodeMutatesContainer := func(n ast.Node) (bool, bool) {
		return f.inspectNodeContainerMutation(n, cid, directCall, selfLit, false, litByVar)
	}
	nodeDefinesRoot := func(n ast.Node) bool {
		if !hasDeclBarrier || n == nil {
			return false
		}
		if as, ok := n.(*ast.AssignStmt); ok && as.Tok == token.DEFINE {
			for _, l := range as.Lhs {
				if id := baseIdentOf(l); id != nil && f.info.Defs[id] == cp.root {
					return true
				}
			}
		}
		return false
	}

	visited := make(map[*cfg.Block]bool)
	var queue []*cfg.Block
	enqueueSuccs := func(blk *cfg.Block) {
		for i, succ := range blk.Succs {
			if !feas.isEdgeFeasible(blk, i) {
				continue
			}
			target := f.resolveEdgeTarget(blk, succ)
			if !visited[target] && feas.isBlockReachable(target) {
				visited[target] = true
				queue = append(queue, target)
			}
		}
	}
	for _, site := range sites {
		blk := site.blk
		if blk == nil {
			continue
		}
		if site.nodeIdx >= 0 && site.nodeIdx < len(blk.Nodes) && !nodeDefinesRoot(blk.Nodes[site.nodeIdx]) {
			if m, ln := nodeMutatesContainer(blk.Nodes[site.nodeIdx]); m {
				mutated = true
				if ln {
					litNil = true
				}
			}
		}
		stopped := false
		for i := site.nodeIdx + 1; i < len(blk.Nodes); i++ {
			if nodeDefinesRoot(blk.Nodes[i]) {
				stopped = true
				break
			}
			m, ln := nodeMutatesContainer(blk.Nodes[i])
			if m {
				mutated = true
				if ln {
					litNil = true
				}
			}
		}
		if !stopped {
			enqueueSuccs(blk)
		}
	}
	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		stopped := false
		for i := range blk.Nodes {
			if nodeDefinesRoot(blk.Nodes[i]) {
				stopped = true
				break
			}
			m, ln := nodeMutatesContainer(blk.Nodes[i])
			if m {
				mutated = true
				if ln {
					litNil = true
				}
			}
		}
		if !stopped {
			enqueueSuccs(blk)
		}
	}
	return mutated, litNil
}

func (f *funcFlow) anyNonIIFEClosureMutatesContainer(
	body *ast.BlockStmt,
	nonIIFE map[*ast.FuncLit]bool,
	selfLit *ast.FuncLit,
	directCall *ast.CallExpr,
	isNonEscapingSyncStored bool,
	litIsDefer map[*ast.FuncLit]bool,
	cid pathID,
) bool {
	cp := f.containers.pathOf(cid)
	if cp.root == nil {
		return false
	}
	for other := range nonIIFE {
		if other == nil || other == selfLit || other.Body == nil {
			continue
		}
		if isNonEscapingSyncStored && litIsDefer[other] {
			continue
		}
		if m, _ := f.inspectNodeContainerMutation(other.Body, cid, nil, selfLit, true, nil); m {
			return true
		}
	}
	if body == nil {
		return false
	}
	// Also check concurrent `go fill(xs)` / non-exempt `defer clear(xs)` statements
	// anywhere in body (even before closure creation) and non-IIFE closures nested
	// inside synchronous IIFEs.
	found := false
	var scanBody func(n ast.Node, inSyncIIFE bool)
	scanBody = func(n ast.Node, inSyncIIFE bool) {
		if n == nil || found {
			return
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if nonIIFE[x] {
				return
			}
			if x != selfLit && x.Body != nil {
				if (f.inCgoFile && isCgoSynthesizedFuncLit(x)) || f.syncIIFELits[x] {
					scanBody(x.Body, true)
				} else if m, _ := f.inspectNodeContainerMutation(x.Body, cid, nil, selfLit, true, nil); m {
					found = true
				}
			}
			return
		case *ast.GoStmt:
			if x.Call != nil && x.Call != directCall {
				if m, _ := f.inspectNodeContainerMutation(x.Call, cid, directCall, selfLit, true, nil); m {
					found = true
					return
				}
			}
			return
		case *ast.DeferStmt:
			if x.Call != nil && x.Call != directCall && !inSyncIIFE && !isNonEscapingSyncStored {
				if m, _ := f.inspectNodeContainerMutation(x.Call, cid, directCall, selfLit, true, nil); m {
					found = true
					return
				}
			}
			return
		case *ast.CallExpr:
			if fl, ok := unwrapParen(x.Fun).(*ast.FuncLit); ok && !nonIIFE[fl] && fl.Body != nil {
				for _, arg := range x.Args {
					scanBody(arg, inSyncIIFE)
				}
				scanBody(fl.Body, true)
				return
			}
		}
		ast.Inspect(n, func(child ast.Node) bool {
			if child == nil || child == n || found {
				return true
			}
			scanBody(child, inSyncIIFE)
			return false
		})
	}
	scanBody(body, false)
	return found
}

func (f *funcFlow) collectNamedResultObjs() map[types.Object]bool {
	out := make(map[types.Object]bool)
	if f.funcType == nil || f.funcType.Results == nil || f.info == nil {
		return out
	}
	for _, field := range f.funcType.Results.List {
		for _, name := range field.Names {
			if name == nil || name.Name == "_" {
				continue
			}
			if obj := f.info.Defs[name]; obj != nil {
				out[obj] = true
			}
		}
	}
	return out
}

func (f *funcFlow) trailingNamedErrObj() types.Object {
	if f.funcType == nil || f.funcType.Results == nil || f.info == nil || len(f.funcType.Results.List) == 0 {
		return nil
	}
	lastField := f.funcType.Results.List[len(f.funcType.Results.List)-1]
	if len(lastField.Names) == 0 {
		return nil
	}
	lastName := lastField.Names[len(lastField.Names)-1]
	if lastName == nil || lastName.Name == "_" {
		return nil
	}
	obj := f.info.Defs[lastName]
	if obj != nil && implementsError(obj.Type()) {
		return obj
	}
	return nil
}

// buildNamedDeferSeed implements [R-DEFER]'s 3-step (valState, errState) pair
// evaluation for named pointer/map results read inside a deferred closure.
func (f *funcFlow) buildNamedDeferSeed(
	body *ast.BlockStmt,
	lit *ast.FuncLit,
	deferSites []closureCreationSite,
	namedResults map[types.Object]bool,
	errObj types.Object,
	litWritesObj map[*ast.FuncLit]map[types.Object]bool,
	litIsDefer map[*ast.FuncLit]bool,
	litIsSyncStored map[*ast.FuncLit]bool,
	rpo []*cfg.Block,
	inStates1a, inStates1b []flowState,
	feas *phase1aFeasibility,
) *namedDeferSeed {
	// Collect all CFG blocks reachable after the defer registration site(s).
	reachableAfterDefer := make(map[*cfg.Block]int) // blk -> earliest nodeIdx where defer is registered (-1 = registered before blk)
	var queue []*cfg.Block
	markBlock := func(blk *cfg.Block, startIdx int) {
		if blk == nil || !feas.isBlockReachable(blk) {
			return
		}
		if prev, seen := reachableAfterDefer[blk]; seen {
			if startIdx < prev {
				reachableAfterDefer[blk] = startIdx
				queue = append(queue, blk)
			}
			return
		}
		reachableAfterDefer[blk] = startIdx
		queue = append(queue, blk)
	}
	for _, site := range deferSites {
		markBlock(site.blk, site.nodeIdx+1)
	}
	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		for i, succ := range blk.Succs {
			if !feas.isEdgeFeasible(blk, i) {
				continue
			}
			markBlock(f.resolveEdgeTarget(blk, succ), 0)
		}
	}

	// Track simple flow-sensitive err-variable non-nil / known-nil status
	// across blocks to classify `if err != nil { return nil, err }` and
	// `if err == nil { return ... }` accurately in Step 1.
	var errVarStatusIn []map[types.Object]errVarStatus
	if errObj != nil {
		errVarStatusIn = f.solveErrVarStatus(rpo, inStates1a, feas)
	}

	type exitInfo struct {
		state1a        flowState
		state1b        flowState
		errProvNil     bool
		errProvNonNil  bool
		retLinkedNamed map[types.Object]bool
	}
	var exits []exitInfo

	namedLHS := namedResultExprs(f.funcType)
	var pkgVars *pkgVarIndex
	if f.typeCaches != nil {
		pkgVars = f.typeCaches.pkgVars
	}

	for _, blk := range rpo {
		startAfter, ok := reachableAfterDefer[blk]
		if !ok || !inStates1b[blk.Index].reachable {
			continue
		}
		hasReturn := false
		for i := startAfter; i < len(blk.Nodes); i++ {
			if _, isRet := blk.Nodes[i].(*ast.ReturnStmt); isRet {
				hasReturn = true
				break
			}
		}
		if !hasReturn {
			continue
		}
		s1a := inStates1a[blk.Index].clone()
		s1b := inStates1b[blk.Index].clone()
		ec1a := &evalCtx{hardOnly: true, curBlock: blk, curNodeIdx: -1, phase1a: feas}
		ec1b := &evalCtx{curBlock: blk, curNodeIdx: -1, phase1a: feas}
		sStart := max(f.applyBlockEntry(blk, &s1a, ec1a), f.applyBlockEntry(blk, &s1b, ec1b))
		var curErrMap map[types.Object]errVarStatus
		if errObj != nil && int(blk.Index) < len(errVarStatusIn) {
			curErrMap = make(map[types.Object]errVarStatus, len(errVarStatusIn[blk.Index]))
			for k, v := range errVarStatusIn[blk.Index] {
				curErrMap[k] = v
			}
			f.clearBlockEntryErrStatus(blk, curErrMap, pkgVars)
		}

		for i := sStart; i < len(blk.Nodes); i++ {
			if !s1b.reachable {
				break
			}
			node := blk.Nodes[i]
			if ret, isRet := node.(*ast.ReturnStmt); isRet && i >= startAfter {
				// Also inspect pre-return companion links directly on (valExpr, errExpr)
				// so `conn, dErr := dial(); return conn, dErr` satisfies [R-DEFER] Step 2
				// without relying on parallel-assignment link re-keying.
				var retLinked map[types.Object]bool
				if errObj != nil && len(ret.Results) == len(namedLHS) && len(ret.Results) >= 2 {
					errExpr := ret.Results[len(ret.Results)-1]
					if dErrID := baseIdentOf(errExpr); dErrID != nil && dErrID.Name != "_" {
						if dErrObj := f.info.ObjectOf(dErrID); dErrObj != nil {
							dErrVar, okDE := dErrObj.(*types.Var)
							dErrEscSync := okDE && f.isEscapedErrObj(dErrVar, pkgVars) && f.nodeHasSyncCallOrChanOp(ret)
							if okDE && !f.nodeWritesPath(blk, i, bareVarPath(dErrVar)) && !dErrEscSync {
								for slotIdx := 0; slotIdx < len(namedLHS)-1; slotIdx++ {
									lhsID := baseIdentOf(namedLHS[slotIdx])
									if lhsID == nil || lhsID.Name == "_" {
										continue
									}
									resObj := f.info.ObjectOf(lhsID)
									if resObj == nil {
										continue
									}
									valPath, st := resolveTrackedPath(f.info, ret.Results[slotIdx])
									if st != pathOK || f.nodeWritesPath(blk, i, valPath) {
										continue
									}
									if valPID, okV := f.paths.lookupPath(valPath); okV {
										if !s1a.knownNil.has(valPID) && s1b.errLinks[dErrObj].has(valPID) {
											if retLinked == nil {
												retLinked = make(map[types.Object]bool)
											}
											retLinked[resObj] = true
										}
									}
								}
							}
						}
					}
				}

				// Evaluate return assignment onto s1a/s1b so named results & errLinks are populated.
				ec1a.curNodeIdx = i
				ec1b.curNodeIdx = i
				post1a := s1a
				if post1a.reachable {
					post1a = f.transferNode(ret, post1a, ec1a)
				}
				post1b := f.transferNode(ret, s1b, ec1b)
				if !post1b.reachable {
					break
				}
				errProvNil := false
				errProvNN := false
				if errObj != nil {
					if len(ret.Results) == 0 {
						// Naked return: use curErrMap[errObj].
						switch curErrMap[errObj] {
						case errVarNil:
							errProvNil = true
						case errVarNonNil:
							errProvNN = true
						}
					} else if len(ret.Results) == len(namedLHS) && len(ret.Results) > 0 {
						errExpr := ret.Results[len(ret.Results)-1]
						if isNilForErrType(f.info, errObj.Type(), errExpr) {
							errProvNil = true
						} else if isClosedProvablyNonNilErrExpr(f.info, errExpr, pkgVars) {
							errProvNN = true
						} else if id := baseIdentOf(errExpr); id != nil {
							if vObj := f.info.ObjectOf(id); vObj != nil {
								vVar, okVV := vObj.(*types.Var)
								vEscSync := okVV && f.isEscapedErrObj(vVar, pkgVars) && f.nodeHasSyncCallOrChanOp(ret)
								if !okVV || (!f.nodeWritesPath(blk, i, bareVarPath(vVar)) && !vEscSync) {
									switch curErrMap[vObj] {
									case errVarNil:
										if !isInterfaceType(errObj.Type()) || isInterfaceType(vObj.Type()) {
											errProvNil = true
										}
									case errVarNonNil:
										errProvNN = true
									}
								}
							}
						}
					}
				}
				exits = append(exits, exitInfo{
					state1a:        post1a,
					state1b:        post1b,
					errProvNil:     errProvNil,
					errProvNonNil:  errProvNN,
					retLinkedNamed: retLinked,
				})
				break
			}
			// Update curErrMap on assignments/mutations inside the block.
			if curErrMap != nil {
				f.updateErrStatusBlockNode(blk, i, curErrMap, pkgVars)
			}
			ec1a.curNodeIdx = i
			ec1b.curNodeIdx = i
			if s1a.reachable {
				s1a = f.transferNode(node, s1a, ec1a)
			}
			s1b = f.transferNode(node, s1b, ec1b)
		}
	}

	if len(exits) == 0 {
		return nil
	}

	// Check stability of errObj and each named result (not addr-taken and not
	// written by another defer, go, or escaping closure — exempting non-escaping
	// non-deferred sync stored closures and same-defer self-writes, while catching
	// nested escaping closures at any depth).
	nestedExternalWrites := f.collectDisqualifyingClosureWrites(
		body,
		lit,
		true,
		false,
		true,
		litIsDefer,
		litIsSyncStored,
		namedResults,
	)
	exemptOnlyWritten := func(obj types.Object) bool {
		// Check whether f.closureWrittenSet[obj] can be explained solely by
		// non-escaping sync stored closures or same-defer self-writes (without
		// any nested escaping closure caught by nestedExternalWrites).
		if nestedExternalWrites[obj] {
			return false
		}
		for otherLit, written := range litWritesObj {
			if otherLit == lit || litIsSyncStored[otherLit] {
				continue
			}
			if written[obj] {
				return false
			}
		}
		return true
	}
	externalClosureWrites := func(obj types.Object) bool {
		if nestedExternalWrites[obj] {
			return true
		}
		for otherLit, written := range litWritesObj {
			if otherLit == lit || litIsSyncStored[otherLit] {
				continue
			}
			if written[obj] {
				return true
			}
		}
		if f.closureWrittenSet[obj] && !exemptOnlyWritten(obj) {
			return true
		}
		return false
	}
	errStable := errObj != nil && !f.addrTakenSet[errObj] && !externalClosureWrites(errObj)

	plans := make(map[types.Object]namedDeferResultPlan)
	for obj := range namedResults {
		if !isPtrOrMapType(obj.Type()) {
			continue
		}
		pid, ok := f.paths.lookupVar(obj)
		if !ok {
			continue
		}
		if f.addrTakenSet[obj] || externalClosureWrites(obj) {
			continue
		}

		// Unconditional join over ALL exits.
		allHard := true
		allSoft := true
		anyDefaultOnly := false
		allKN := true
		for _, ex := range exits {
			if !ex.state1a.isHardProvenNonNil(pid) {
				allHard = false
			}
			if !ex.state1b.nonNil.has(pid) {
				allSoft = false
			} else if ex.state1b.defaultOnlyTrusted.has(pid) {
				anyDefaultOnly = true
			}
			if !ex.state1a.knownNil.has(pid) {
				allKN = false
			}
		}
		var joinedExitSlot SlotState
		for _, ex := range exits {
			if exPS, okPS := ex.state1b.getPathPolicy(pid); okPS && exPS.hasSlot {
				if ex.state1b.nonNil.has(pid) {
					joinedExitSlot.Retained = JoinOriginSets(joinedExitSlot.Retained, exPS.slot.Retained)
				} else {
					joinedExitSlot = joinedExitSlot.Join(exPS.slot)
				}
			}
		}
		if !allHard && !allSoft {
			reseedSlotIfNeeded(&joinedExitSlot)
		}
		plan := namedDeferResultPlan{
			uncondHardNonNil:  allHard,
			uncondSoftNonNil:  !allHard && allSoft,
			uncondDefaultOnly: !allHard && allSoft && anyDefaultOnly,
			uncondKnownNil:    allKN && !allHard && !allSoft,
			exitSlot:          joinedExitSlot,
		}
		if errObj != nil && !errStable {
			errWritePos, _ := f.findFirstWriteInfoInNode(body, errObj)
			plan.unstableErrLine = f.lineOf(errWritePos)
			plan.unstableErrName = errObj.Name()
		}

		// Step 1 + Step 2 under reliable dominating err == nil and err != nil.
		if errStable {
			okErrNil := true
			errNilDefaultOnly := false
			for _, ex := range exits {
				if ex.errProvNonNil {
					continue
				}
				if ex.state1b.nonNil.has(pid) {
					strictErrProven := (!ex.state1a.knownNil.has(pid) && ex.state1b.errLinks[errObj].has(pid)) || ex.retLinkedNamed[obj]
					if ex.state1b.defaultOnlyTrusted.has(pid) && !strictErrProven {
						errNilDefaultOnly = true
					}
					continue
				}
				if (!ex.state1a.knownNil.has(pid) && ex.state1b.errLinks[errObj].has(pid)) || ex.retLinkedNamed[obj] {
					continue
				}
				if !ex.state1a.knownNil.has(pid) && ex.state1b.defaultErrLinks[errObj].has(pid) {
					errNilDefaultOnly = true
					continue
				}
				okErrNil = false
				break
			}
			plan.unlockOnErrNil = okErrNil
			plan.unlockOnErrNilDefaultOnly = okErrNil && errNilDefaultOnly

			okErrNotNil := true
			errNotNilDefaultOnly := false
			for _, ex := range exits {
				if ex.errProvNil {
					continue
				}
				if ex.state1b.nonNil.has(pid) {
					if ex.state1b.defaultOnlyTrusted.has(pid) {
						errNotNilDefaultOnly = true
					}
					continue
				}
				okErrNotNil = false
				break
			}
			plan.unlockOnErrNotNil = okErrNotNil
			plan.unlockOnErrNotNilDefault = okErrNotNil && errNotNilDefaultOnly
			if okErrNil || okErrNotNil {
				// Do not seed knownNil when one err polarity unlocks pid (e.g. every
				// exit returns `nil, sentinel` so `err == nil` has 0 remaining exits
				// per [R-DEFER] Step 3), because promoteErrLink skips knownNil targets.
				plan.uncondKnownNil = false
			}
		}
		plans[obj] = plan
	}

	if len(plans) == 0 {
		return nil
	}
	return &namedDeferSeed{
		errObj: errObj,
		plans:  plans,
	}
}

// solveErrVarStatus runs a lightweight forward analysis tracking whether each
// error variable is provably nil or provably non-nil on entry to each CFG block
// (used strictly by [R-DEFER] Step 1).
func (f *funcFlow) solveErrVarStatus(rpo []*cfg.Block, inStates1a []flowState, feas *phase1aFeasibility) []map[types.Object]errVarStatus {
	var seed map[types.Object]errVarStatus
	if errObj := f.trailingNamedErrObj(); errObj != nil {
		seed = map[types.Object]errVarStatus{errObj: errVarNil}
	}
	var pkgVars *pkgVarIndex
	if f.typeCaches != nil {
		pkgVars = f.typeCaches.pkgVars
	}
	return f.solveErrVarStatusWithSeed(len(inStates1a), rpo, seed, feas, pkgVars)
}

func (f *funcFlow) solveErrVarStatusWithSeed(
	numBlocks int,
	rpo []*cfg.Block,
	entrySeed map[types.Object]errVarStatus,
	feas *phase1aFeasibility,
	pkgVars *pkgVarIndex,
) []map[types.Object]errVarStatus {
	in := make([]map[types.Object]errVarStatus, numBlocks)
	reached := make([]bool, numBlocks)
	if len(rpo) == 0 {
		return in
	}
	entryIdx := rpo[0].Index
	in[entryIdx] = make(map[types.Object]errVarStatus, len(entrySeed))
	for k, v := range entrySeed {
		if v != errVarUnknown {
			in[entryIdx][k] = v
		}
	}
	reached[entryIdx] = true

	isBlockReach := func(b *cfg.Block) bool {
		return b != nil && (feas == nil || feas.isBlockReachable(b))
	}
	isEdgeFeas := func(b *cfg.Block, idx int) bool {
		return feas == nil || feas.isEdgeFeasible(b, idx)
	}

	meetMap := func(dst, src map[types.Object]errVarStatus) (map[types.Object]errVarStatus, bool) {
		if dst == nil {
			cp := make(map[types.Object]errVarStatus, len(src))
			for k, v := range src {
				if v != errVarUnknown {
					cp[k] = v
				}
			}
			return cp, true
		}
		changed := false
		for k, vD := range dst {
			if vS, ok := src[k]; !ok || vS == errVarUnknown || vS != vD {
				delete(dst, k)
				changed = true
			}
		}
		return dst, changed
	}

	for {
		changed := false
		for _, blk := range rpo {
			if !reached[blk.Index] || !isBlockReach(blk) {
				continue
			}
			cur := make(map[types.Object]errVarStatus, len(in[blk.Index]))
			for k, v := range in[blk.Index] {
				if v != errVarUnknown {
					cur[k] = v
				}
			}
			f.clearBlockEntryErrStatus(blk, cur, pkgVars)
			startIdx := 0
			if blk.Kind == cfg.KindSelectCaseBody {
				if cc, ok := blk.Stmt.(*ast.CommClause); ok {
					if assign, okA := cc.Comm.(*ast.AssignStmt); okA && len(blk.Nodes) > 0 && len(assign.Lhs) > 0 && blk.Nodes[0] == assign.Lhs[0] {
						startIdx = 1
					}
				}
			}
			for i := startIdx; i < len(blk.Nodes); i++ {
				f.updateErrStatusBlockNode(blk, i, cur, pkgVars)
			}
			kind := f.classifyBranch(blk)
			outT := cur
			outF := make(map[types.Object]errVarStatus, len(cur))
			for k, v := range cur {
				outF[k] = v
			}
			if kind == branchCond && len(blk.Nodes) > 0 {
				if condExpr, okE := blk.Nodes[len(blk.Nodes)-1].(ast.Expr); okE {
					if bin, ok := unwrapParen(condExpr).(*ast.BinaryExpr); ok && (bin.Op == token.EQL || bin.Op == token.NEQ) {
						var errID *ast.Ident
						var nilSide ast.Expr
						if idX := baseIdentOf(bin.X); idX != nil {
							if objX := f.info.ObjectOf(idX); objX != nil && implementsError(objX.Type()) && isNilForErrType(f.info, objX.Type(), bin.Y) {
								errID = idX
								nilSide = bin.Y
							}
						}
						if errID == nil {
							if idY := baseIdentOf(bin.Y); idY != nil {
								if objY := f.info.ObjectOf(idY); objY != nil && implementsError(objY.Type()) && isNilForErrType(f.info, objY.Type(), bin.X) {
									errID = idY
									nilSide = bin.X
								}
							}
						}
						_ = nilSide
						if errID != nil {
							if obj := f.info.ObjectOf(errID); obj != nil && implementsError(obj.Type()) {
								if bin.Op == token.EQL {
									outT[obj] = errVarNil
									outF[obj] = errVarNonNil
								} else {
									outT[obj] = errVarNonNil
									outF[obj] = errVarNil
								}
							}
						}
					}
				}
			}
			for i, succ := range blk.Succs {
				if !isEdgeFeas(blk, i) {
					continue
				}
				target := f.resolveEdgeTarget(blk, succ)
				if !isBlockReach(target) {
					continue
				}
				edge := outT
				if i == 1 {
					edge = outF
				}
				if !reached[target.Index] {
					in[target.Index], _ = meetMap(nil, edge)
					reached[target.Index] = true
					changed = true
				} else {
					var c bool
					in[target.Index], c = meetMap(in[target.Index], edge)
					if c {
						changed = true
					}
				}
			}
		}
		if !changed {
			break
		}
	}
	return in
}

func isNilForErrType(info *types.Info, targetType types.Type, expr ast.Expr) bool {
	if info == nil || expr == nil {
		return false
	}
	if targetType == nil || isInterfaceType(targetType) {
		return isNilInterfaceExpr(info, expr)
	}
	for {
		expr = unwrapParen(expr)
		if isNil(info, expr) {
			return true
		}
		call, ok := expr.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return false
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() || tv.Type == nil {
			return false
		}
		t := types.Unalias(tv.Type)
		if isInterfaceType(t) || !isNillableType(t) {
			return false
		}
		expr = call.Args[0]
	}
}

func (f *funcFlow) isEscapedErrObj(v *types.Var, pkgVars *pkgVarIndex) bool {
	if v == nil {
		return false
	}
	if isPackageGlobalVar(v) {
		return pkgVars == nil || !pkgVars.guaranteedNonNilErrVars[v]
	}
	if f.addrTakenSet[v] || f.closureWrittenSet[v] {
		return true
	}
	return f.isFuncLit && !f.localDefs[v] && !f.funcSigDefs[v] && f.enclosingMutatedObjs[v]
}

func (f *funcFlow) blockEntryHasSyncEffect(blk *cfg.Block) bool {
	if blk == nil {
		return false
	}
	switch blk.Kind {
	case cfg.KindSelectCaseBody:
		return true
	case cfg.KindRangeLoop, cfg.KindRangeDone:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		return ok && (f.isRangeOverFunc(rs) || f.isRangeOverChan(rs))
	}
	return false
}

func (f *funcFlow) nodeHasSyncCallOrChanOp(n ast.Node) bool {
	if n == nil {
		return false
	}
	if _, isSend := n.(*ast.SendStmt); isSend {
		return true
	}
	if _, isGo := n.(*ast.GoStmt); isGo {
		return true
	}
	found := false
	f.forEachEvaluatedNodeExpr(n, func(expr ast.Expr) {
		if !found && f.exprHasCallOrRecv(expr) {
			found = true
		}
	})
	return found
}

func (f *funcFlow) clearBlockEntryErrStatus(blk *cfg.Block, cur map[types.Object]errVarStatus, pkgVars *pkgVarIndex) {
	if blk == nil || len(cur) == 0 {
		return
	}
	syncEff := f.blockEntryHasSyncEffect(blk)
	for obj := range cur {
		v, ok := obj.(*types.Var)
		if !ok || f.blockEntryWritesPath(blk, bareVarPath(v)) || (syncEff && f.isEscapedErrObj(v, pkgVars)) {
			cur[obj] = errVarUnknown
			delete(cur, obj)
		}
	}
}

func (f *funcFlow) updateErrStatusBlockNode(blk *cfg.Block, nodeIdx int, cur map[types.Object]errVarStatus, pkgVars *pkgVarIndex) {
	if blk == nil || nodeIdx < 0 || nodeIdx >= len(blk.Nodes) {
		return
	}
	n := blk.Nodes[nodeIdx]
	pre := make(map[types.Object]errVarStatus, len(cur))
	for k, v := range cur {
		if v != errVarUnknown {
			pre[k] = v
		}
	}
	syncEff := f.nodeHasSyncCallOrChanOp(n)
	for obj := range cur {
		v, ok := obj.(*types.Var)
		if !ok || f.nodeWritesPath(blk, nodeIdx, bareVarPath(v)) || (syncEff && f.isEscapedErrObj(v, pkgVars)) {
			cur[obj] = errVarUnknown
			delete(cur, obj)
		}
	}

	switch s := n.(type) {
	case *ast.AssignStmt:
		if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs) {
			for i, l := range s.Lhs {
				id := baseIdentOf(l)
				if id == nil || id.Name == "_" {
					continue
				}
				obj := f.info.ObjectOf(id)
				if obj == nil || !implementsError(obj.Type()) {
					continue
				}
				r := s.Rhs[i]
				if isNilForErrType(f.info, obj.Type(), r) {
					cur[obj] = errVarNil
				} else if isClosedProvablyNonNilErrExpr(f.info, r, pkgVars) {
					cur[obj] = errVarNonNil
				} else if rID := baseIdentOf(r); rID != nil {
					if rObj := f.info.ObjectOf(rID); rObj != nil {
						rMut := false
						if rv, okRV := rObj.(*types.Var); okRV {
							for _, rhsExpr := range s.Rhs {
								if f.exprCanMutatePath(rhsExpr, bareVarPath(rv)) || (f.isEscapedErrObj(rv, pkgVars) && f.exprHasCallOrRecv(rhsExpr)) {
									rMut = true
									break
								}
							}
						}
						if !rMut {
							if v, ok := pre[rObj]; ok && v != errVarUnknown {
								if v == errVarNonNil || !isInterfaceType(obj.Type()) || isInterfaceType(rObj.Type()) {
									cur[obj] = v
								} else {
									cur[obj] = errVarUnknown
									delete(cur, obj)
								}
							} else {
								cur[obj] = errVarUnknown
								delete(cur, obj)
							}
						} else {
							cur[obj] = errVarUnknown
							delete(cur, obj)
						}
					} else {
						cur[obj] = errVarUnknown
						delete(cur, obj)
					}
				} else {
					cur[obj] = errVarUnknown
					delete(cur, obj)
				}
			}
		} else {
			for _, l := range s.Lhs {
				if id := baseIdentOf(l); id != nil && id.Name != "_" {
					if obj := f.info.ObjectOf(id); obj != nil && implementsError(obj.Type()) {
						cur[obj] = errVarUnknown
						delete(cur, obj)
					}
				}
			}
		}
	case *ast.ValueSpec:
		for i, name := range s.Names {
			if name == nil || name.Name == "_" {
				continue
			}
			if obj := f.info.Defs[name]; obj != nil && implementsError(obj.Type()) {
				if len(s.Values) == 0 {
					cur[obj] = errVarNil
				} else if len(s.Values) == len(s.Names) {
					r := s.Values[i]
					if isNilForErrType(f.info, obj.Type(), r) {
						cur[obj] = errVarNil
					} else if isClosedProvablyNonNilErrExpr(f.info, r, pkgVars) {
						cur[obj] = errVarNonNil
					} else if rID := baseIdentOf(r); rID != nil {
						if rObj := f.info.ObjectOf(rID); rObj != nil {
							rMut := false
							if rv, okRV := rObj.(*types.Var); okRV {
								for _, rhsExpr := range s.Values {
									if f.exprCanMutatePath(rhsExpr, bareVarPath(rv)) || (f.isEscapedErrObj(rv, pkgVars) && f.exprHasCallOrRecv(rhsExpr)) {
										rMut = true
										break
									}
								}
							}
							if !rMut {
								if v, ok := pre[rObj]; ok && v != errVarUnknown && (v == errVarNonNil || !isInterfaceType(obj.Type()) || isInterfaceType(rObj.Type())) {
									cur[obj] = v
								} else {
									cur[obj] = errVarUnknown
									delete(cur, obj)
								}
							}
						}
					} else {
						cur[obj] = errVarUnknown
						delete(cur, obj)
					}
				} else {
					cur[obj] = errVarUnknown
					delete(cur, obj)
				}
			}
		}
	case *ast.ExprStmt:
		// Direct synchronous IIFE modifying outer error vars: solve across the
		// IIFE's full CFG so conditional writes (e.g. `if cond { e = nil }`)
		// meet to unknown while unconditional writes establish exit status.
		if call, ok := unwrapParen(s.X).(*ast.CallExpr); ok && len(call.Args) == 0 {
			if lit, okL := unwrapParen(call.Fun).(*ast.FuncLit); okL && lit.Body != nil && f.syncIIFELits[lit] {
				f.evalSyncIIFEErrStatus(lit, pre, cur, pkgVars)
			}
		}
	}
}

func (f *funcFlow) evalSyncIIFEErrStatus(
	lit *ast.FuncLit,
	pre map[types.Object]errVarStatus,
	cur map[types.Object]errVarStatus,
	pkgVars *pkgVarIndex,
) {
	entry := f.getIIFEEntry(lit)
	if entry == nil || entry.g == nil || len(entry.rpo) == 0 || len(entry.deferStmts) > 0 {
		return
	}
	sub := entry.sub
	in := sub.solveErrVarStatusWithSeed(len(entry.g.Blocks), entry.rpo, pre, nil, pkgVars)
	var exitMap map[types.Object]errVarStatus
	hasExit := false
	for _, blk := range entry.rpo {
		if len(blk.Succs) != 0 || blk.Return() == nil || in[blk.Index] == nil {
			continue
		}
		end := make(map[types.Object]errVarStatus, len(in[blk.Index]))
		for k, v := range in[blk.Index] {
			if v != errVarUnknown {
				end[k] = v
			}
		}
		sub.clearBlockEntryErrStatus(blk, end, pkgVars)
		startIdx := 0
		if blk.Kind == cfg.KindSelectCaseBody {
			if cc, ok := blk.Stmt.(*ast.CommClause); ok {
				if assign, okA := cc.Comm.(*ast.AssignStmt); okA && len(blk.Nodes) > 0 && len(assign.Lhs) > 0 && blk.Nodes[0] == assign.Lhs[0] {
					startIdx = 1
				}
			}
		}
		for i := startIdx; i < len(blk.Nodes); i++ {
			sub.updateErrStatusBlockNode(blk, i, end, pkgVars)
		}
		if !hasExit {
			exitMap = end
			hasExit = true
		} else {
			for k, vD := range exitMap {
				if vS, ok := end[k]; !ok || vS != vD {
					delete(exitMap, k)
				}
			}
		}
	}
	if !hasExit {
		return
	}
	for k, v := range exitMap {
		if !entry.localDefs[k] && v != errVarUnknown {
			cur[k] = v
		}
	}
}

// applyClosureEntrySeed seeds a non-IIFE FuncLit's entry flowState from its
// enclosing function's converged closureEntrySeed per [R-CLOSURE] and [R-DEFER].
func (f *funcFlow) applyClosureEntrySeed(seed *closureEntrySeed, entryState *flowState) {
	if seed == nil || !entryState.reachable {
		return
	}

	// 1. Inherit read-only bare locals (invariants 1-3).
	for obj := range seed.inheritableObjs {
		srcPID, okS := seed.parentPaths.lookupVar(obj)
		dstPID, okD := f.paths.lookupVar(obj)
		if !okS || !okD {
			continue
		}
		if seed.state1a.isHardProvenNonNil(srcPID) {
			entryState.setProvenNonNil(dstPID)
		} else if seed.state1b.nonNil.has(srcPID) {
			if seed.state1b.defaultOnlyTrusted.has(srcPID) {
				entryState.setDefaultOnlyTrustedNonNil(dstPID)
			} else {
				entryState.setPolicyTrustedNonNil(dstPID)
			}
		} else if seed.state1a.knownNil.has(srcPID) {
			entryState.knownNil.set(dstPID)
		}
		if seed.state1b.priorNilCheck.has(srcPID) {
			entryState.priorNilCheck.set(dstPID)
		}
		if seed.state1b.transferredPriorCheck.has(srcPID) {
			entryState.transferredPriorCheck.set(dstPID)
		}
	}

	// 2. Carry outer check history for non-inherited paths (for NG004 classification).
	seed.carriedCheckPaths.forEach(func(srcPID pathID) {
		if dstPID, ok := f.paths.remapPath(seed.parentPaths, srcPID, false); ok {
			entryState.transferredPriorCheck.set(dstPID)
		}
	})

	// 3. Inherit bare-local companion links ONLY when BOTH key and target are inheritable.
	srcLinks := seed.state1b.linkMaps()
	dstLinks := entryState.linkMaps()
	for idx, srcEntry := range srcLinks {
		for keyObj, bs := range *srcEntry.m {
			if !seed.inheritableObjs[keyObj] {
				continue
			}
			bs.forEach(func(srcPID pathID) {
				sp := seed.parentPaths.pathOf(srcPID)
				if !sp.isBare() || !seed.inheritableObjs[sp.root] {
					return
				}
				if dstPID, ok := f.paths.lookupVar(sp.root); ok {
					addBitSetToMap(dstLinks[idx].m, keyObj, singleBit(dstPID))
				}
			})
		}
	}

	// 4. Inherit bare-local must-equal alias pairs ONLY when BOTH vars are inheritable.
	for pair, mask := range seed.state1b.aliases {
		pa := seed.parentPaths.pathOf(pair.a)
		pb := seed.parentPaths.pathOf(pair.b)
		if !pa.isBare() || !pb.isBare() || !seed.inheritableObjs[pa.root] || !seed.inheritableObjs[pb.root] {
			continue
		}
		dstA, okA := f.paths.lookupVar(pa.root)
		dstB, okB := f.paths.lookupVar(pb.root)
		if okA && okB && dstA != dstB {
			entryState.addAlias(dstA, dstB, mask)
		}
	}

	// 5. Inherit read-only local container state; strip mutated/escaped containers.
	for cObj := range seed.inheritableContainers {
		v, ok := cObj.(*types.Var)
		if !ok {
			continue
		}
		bp := bareVarPath(v)
		srcCID, okS := seed.parentConts.lookup(bp)
		dstCID, okD := f.containers.lookup(bp)
		if !okS || !okD {
			continue
		}
		if fact, exists := seed.state1b.containers[srcCID]; exists {
			entryState.setContainerFact(dstCID, fact.clone())
		}
	}
	for cObj := range seed.postMutatedContainers {
		v, ok := cObj.(*types.Var)
		if !ok {
			continue
		}
		bp := bareVarPath(v)
		dstCID, okD := f.containers.lookup(bp)
		if !okD {
			continue
		}
		fact := f.defaultContainerFactForType(v.Type())
		if seed.postLitNilContainers[cObj] {
			fact.knownZeroInit = true
		} else if srcCID, okS := seed.parentConts.lookup(bp); okS {
			if srcFact, exists := seed.state1b.containers[srcCID]; exists && srcFact.knownZeroInit {
				fact.knownZeroInit = true
			}
		}
		entryState.setContainerFact(dstCID, fact)
	}

	// 6. Direct `go`/`defer` invocation argument inheritance (`go func(p *T){...}(arg)`).
	if seed.directCall != nil && seed.lit != nil {
		f.bindDirectNonIIFEArgs(seed, entryState)
	}

	// 7. Named-result defer 3-step (valState, errState) seed (F2-21, [R-DEFER]).
	if seed.namedDefer != nil {
		if seed.namedDefer.errObj != nil {
			entryState.clearKeyLinks(seed.namedDefer.errObj)
		}
		for obj, plan := range seed.namedDefer.plans {
			pid, ok := f.paths.lookupVar(obj)
			if !ok {
				continue
			}
			entryState.nonNil.clear(pid)
			entryState.policyTrusted.clear(pid)
			entryState.defaultOnlyTrusted.clear(pid)
			entryState.knownNil.clear(pid)
			entryState.clearKeyLinks(obj)
			if plan.uncondHardNonNil {
				entryState.setProvenNonNil(pid)
			} else if plan.uncondSoftNonNil {
				if plan.uncondDefaultOnly {
					entryState.setDefaultOnlyTrustedNonNil(pid)
				} else {
					entryState.setPolicyTrustedNonNil(pid)
				}
			} else if plan.uncondKnownNil {
				entryState.knownNil.set(pid)
			}
			if seed.namedDefer.errObj != nil {
				if plan.unlockOnErrNil {
					if plan.unlockOnErrNilDefaultOnly {
						entryState.addDefaultErrLink(seed.namedDefer.errObj, pid)
					} else {
						entryState.addErrLink(seed.namedDefer.errObj, pid)
					}
				}
				if plan.unlockOnErrNotNil {
					if plan.unlockOnErrNotNilDefault {
						entryState.addDefaultErrNotNilLink(seed.namedDefer.errObj, pid)
					} else {
						entryState.addErrNotNilLink(seed.namedDefer.errObj, pid)
					}
				}
			}
		}
	}
	f.applyClosureEntryPolicy(seed, entryState)
}

func (f *funcFlow) findFirstWriteInfoInNode(root ast.Node, target types.Object) (token.Pos, bool) {
	if root == nil || target == nil {
		return token.NoPos, false
	}
	bestPos := token.NoPos
	hasNil := false
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch s := n.(type) {
		case *ast.AssignStmt:
			for i, l := range s.Lhs {
				if id := baseIdentOf(l); id != nil && f.info.ObjectOf(id) == target {
					if s.Tok == token.DEFINE && f.info.Defs[id] == target {
						continue
					}
					bestPos = minPos(bestPos, s.Pos())
					if len(s.Lhs) == len(s.Rhs) && isNilExpr(f.info, s.Rhs[i]) {
						hasNil = true
					}
				}
			}
		case *ast.CallExpr:
			for _, arg := range s.Args {
				if u, ok := unwrapParen(arg).(*ast.UnaryExpr); ok && u.Op == token.AND {
					if id := baseIdentOf(u.X); id != nil && f.info.ObjectOf(id) == target {
						bestPos = minPos(bestPos, s.Pos())
					}
				}
			}
		}
		return true
	})
	return bestPos, hasNil
}

func (f *funcFlow) bindDirectNonIIFEArgs(seed *closureEntrySeed, entryState *flowState) {
	call := seed.directCall
	lit := seed.lit
	if call == nil || lit == nil || lit.Type == nil || lit.Type.Params == nil || call.Ellipsis.IsValid() {
		return
	}
	var params []*ast.Ident
	for _, field := range lit.Type.Params.List {
		if _, isEllipsis := field.Type.(*ast.Ellipsis); isEllipsis {
			return
		}
		if len(field.Names) == 0 {
			params = append(params, nil)
			continue
		}
		params = append(params, field.Names...)
	}
	if len(params) != len(call.Args) {
		return
	}
	for i, pID := range params {
		if pID == nil || pID.Name == "_" {
			continue
		}
		pObj := f.info.Defs[pID]
		if pObj == nil {
			continue
		}
		arg := call.Args[i]
		// Container argument inheritance (value arrays or read-only local slices/maps).
		if pVar, okV := pObj.(*types.Var); okV && isContainerType(pVar.Type()) {
			if dstCID, okD := f.containers.lookup(bareVarPath(pVar)); okD {
				if srcP, st := decomposePath(f.info, arg); st == pathOK {
					_, isArr := isArrayType(srcP.typ)
					if isArr || (srcP.isBare() && seed.inheritableContainers[srcP.root]) {
						if srcCID, okS := seed.parentConts.lookup(srcP); okS {
							if sf, exists := seed.argState1b.containers[srcCID]; exists {
								entryState.setContainerFact(dstCID, sf.clone())
							}
						}
					}
				}
			}
		}
		paramPID, ok := f.paths.lookupVar(pObj)
		if !ok {
			continue
		}
		if f.isGuaranteedNonNilExpr(arg) {
			entryState.setProvenNonNil(paramPID)
			continue
		}
		if isNilExpr(f.info, arg) {
			entryState.knownNil.set(paramPID)
			continue
		}
		if srcPath, st := resolveTrackedPath(f.info, arg); st == pathOK {
			srcPID, found := seed.parentPaths.lookupPath(srcPath)
			srcHard := found && seed.argState1a.isHardProvenNonNil(srcPID)
			srcNonNil := found && seed.argState1b.nonNil.has(srcPID)
			srcKnownNil := found && seed.argState1a.knownNil.has(srcPID)
			elemHard1a, _, elemZero1a := containerElemProofFromTable(seed.parentConts, srcPath, seed.argState1a, true)
			elemHard1b, elemSoft1b, elemZero1b := containerElemProofFromTable(seed.parentConts, srcPath, seed.argState1b, false)
			if srcHard || elemHard1a {
				entryState.setProvenNonNil(paramPID)
			} else if (srcNonNil || elemHard1b || elemSoft1b) && !srcKnownNil {
				if !elemHard1b && !elemSoft1b && found && seed.argState1b.defaultOnlyTrusted.has(srcPID) {
					entryState.setDefaultOnlyTrustedNonNil(paramPID)
				} else {
					entryState.setPolicyTrustedNonNil(paramPID)
				}
			} else if srcKnownNil || (!srcNonNil && (elemZero1a || elemZero1b)) {
				entryState.knownNil.set(paramPID)
			}
			if found {
				if seed.argState1b.priorNilCheck.has(srcPID) || seed.argState1b.transferredPriorCheck.has(srcPID) {
					entryState.transferredPriorCheck.set(paramPID)
				}
				// Link q == arg ONLY if arg is a bare local satisfying invariants 1-3.
				if srcPath.isBare() && seed.inheritableObjs[srcPath.root] {
					if outerPID, okO := f.paths.lookupVar(srcPath.root); okO && outerPID != paramPID {
						entryState.addAlias(paramPID, outerPID, linkU)
					}
				}
			}
		} else if idx, isIdx := unwrapParen(arg).(*ast.IndexExpr); isIdx && !isMapType(f.info.TypeOf(idx.X)) {
			hard1a, soft1b, zeroNil := f.evalParentContainerIndexArgProof(seed, idx.X)
			if hard1a {
				entryState.setProvenNonNil(paramPID)
			} else if soft1b {
				entryState.setPolicyTrustedNonNil(paramPID)
			} else if zeroNil {
				entryState.knownNil.set(paramPID)
			}
		}
	}
}

func containerElemProofFromTable(
	conts *containerTable,
	p canonPath,
	state flowState,
	hardOnly bool,
) (elemHard, elemSoft, zeroNil bool) {
	if conts == nil || !p.isSliceOrArrayIndex() {
		return false, false, false
	}
	parent, ok := p.parentPath()
	if !ok {
		return false, false, false
	}
	cid, okC := conts.lookup(parent)
	if !okC {
		return false, false, false
	}
	fact, exists := state.containers[cid]
	if !exists {
		return false, false, false
	}
	if fact.allElemsHard {
		return true, false, false
	}
	if cIdx, isConst := p.lastConstIndex(); isConst && cIdx < 64 {
		if fact.initConst.has(pathID(cIdx)) {
			return true, false, false
		}
		if !hardOnly && (fact.allElemsSoft || fact.softInitConst.has(pathID(cIdx))) {
			return false, true, false
		}
		return false, false, fact.knownZeroInit
	}
	if !hardOnly && fact.allElemsSoft {
		return false, true, false
	}
	return false, false, fact.knownZeroInit && fact.initConst.isEmpty() && fact.softInitConst.isEmpty()
}

func (f *funcFlow) evalParentContainerIndexArgProof(seed *closureEntrySeed, baseExpr ast.Expr) (hard1a, soft1b, zeroNil bool) {
	if baseExpr == nil {
		return false, false, false
	}
	cur := unwrapParen(baseExpr)
	if cl, okCL := cur.(*ast.CompositeLit); okCL {
		if len(cl.Elts) == 0 {
			return true, false, false
		}
		allHard, anyNil := true, false
		for _, elt := range cl.Elts {
			val := elt
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				val = kv.Value
			}
			if !f.isGuaranteedNonNilExpr(val) {
				allHard = false
				if isNilExpr(f.info, val) {
					anyNil = true
				}
			}
		}
		if allHard {
			if n, isArr := isArrayType(f.info.TypeOf(cl)); !isArr || int(n) == len(cl.Elts) {
				return true, false, false
			}
			return false, false, true
		}
		return false, false, anyNil
	}
	if seed.parentConts == nil {
		return false, false, false
	}
	baseP, st := decomposePath(f.info, cur)
	if st != pathOK {
		return false, false, false
	}
	cid, okC := seed.parentConts.lookup(baseP)
	if !okC {
		return false, false, false
	}
	fact1a := seed.argState1a.containers[cid]
	fact1b := seed.argState1b.containers[cid]
	if fact1a.allElemsHard {
		return true, false, false
	}
	if fact1b.allElemsHard || fact1b.allElemsSoft {
		return false, true, false
	}
	z := (fact1a.knownZeroInit && fact1a.initConst.isEmpty()) ||
		(fact1b.knownZeroInit && fact1b.initConst.isEmpty() && fact1b.softInitConst.isEmpty())
	return false, false, z
}
