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

// namedDeferResultPlan captures the 3-step [R-DEFER] (valState, errState)
// evaluation for one named pointer/map result variable of an enclosing function.
type namedDeferResultPlan struct {
	uncondHardNonNil  bool
	uncondSoftNonNil  bool
	uncondKnownNil    bool
	unlockOnErrNil    bool
	unlockOnErrNotNil bool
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
	for lit := range nonIIFE {
		litWritesObj[lit] = f.collectDirectClosureWrittenVars(lit)
		if rs := seeds[lit]; rs != nil && rs.isDeferLit {
			litIsDefer[lit] = true
		}
		if fnObj := varByLit[lit]; fnObj != nil && varDeferred[fnObj] && !varSyncCalled[fnObj] && !varEscaped[fnObj] {
			litIsDefer[lit] = true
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
		fnObj := varByLit[lit]
		isNonEscapingSyncStored := fnObj != nil && !varEscaped[fnObj] && !varDeferred[fnObj] && !rs.isGoLit && !rs.isDeferLit

		// Compute disqualifying closure writes (invariant 2).
		disqualClosureWrite := make(map[types.Object]bool)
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
			if f.addrTakenSet[obj] || disqualClosureWrite[obj] {
				continue
			}
			if (f.isFuncLit || f.iifeDepth > 0) && !f.localDefs[obj] && !f.funcSigDefs[obj] &&
				(f.enclosingMutatedObjs[obj] || f.mutatedOrAddrTakenObjs[obj]) {
				continue
			}
			if f.hasReachablePostCreationWrite(rs.sites, obj, loopDeclVars[obj], forInitLoops[obj], namedResults[obj] && !litIsDefer[lit], feas) {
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
			if f.addrTakenSet[cObj] || disqualClosureWrite[cObj] {
				postMutatedContainers[cObj] = true
				continue
			}
			if (f.isFuncLit || f.iifeDepth > 0) && !f.localDefs[cObj] && !f.funcSigDefs[cObj] &&
				(f.enclosingMutatedObjs[cObj] || f.mutatedOrAddrTakenObjs[cObj]) {
				postMutatedContainers[cObj] = true
				continue
			}
			if f.hasReachablePostCreationWrite(rs.sites, cObj, loopDeclVars[cObj], forInitLoops[cObj], false, feas) {
				postMutatedContainers[cObj] = true
				continue
			}
			mutElem, litNilElem := f.hasReachablePostCreationContainerMutation(rs.sites, pathID(cidIdx), loopDeclVars[cObj], feas)
			if mutElem {
				postMutatedContainers[cObj] = true
				if litNilElem {
					postLitNilContainers[cObj] = true
				}
				continue
			}
			// Check whether any other non-IIFE closure writes elements of this container.
			if f.anyNonIIFEClosureMutatesContainer(nonIIFE, lit, isNonEscapingSyncStored, litIsDefer, pathID(cidIdx)) {
				postMutatedContainers[cObj] = true
				continue
			}
			inheritableContainers[cObj] = true
		}

		// Named-result defer evaluation (F2-21, [R-DEFER]).
		var ndSeed *namedDeferSeed
		if len(namedResults) > 0 && litIsDefer[lit] && len(rs.deferSites) > 0 {
			ndSeed = f.buildNamedDeferSeed(lit, rs.deferSites, namedResults, trailingErrObj, litWritesObj, litIsDefer, rpo, inStates1a, inStates1b, feas)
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

func (f *funcFlow) hasReachablePostCreationWrite(
	sites []closureCreationSite,
	obj types.Object,
	hasDeclBarrier bool,
	forInitLoop *ast.ForStmt,
	returnWritesNamedResult bool,
	feas *phase1aFeasibility,
) bool {
	if obj == nil || len(sites) == 0 {
		return false
	}
	p := bareVarPath(obj.(*types.Var))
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
		// Check if the creation statement itself assigns obj (e.g. `p, fn = nil, func(){...}`),
		// excluding the initial `:=` declaration of obj itself.
		if site.nodeIdx >= 0 && site.nodeIdx < len(blk.Nodes) {
			if !nodeDefinesObj(blk.Nodes[site.nodeIdx]) && nodeWritesObj(blk, site.nodeIdx) {
				// Ignore `go`/`defer` statements unless they mutate obj directly in their args (already handled if so).
				if _, isDefer := blk.Nodes[site.nodeIdx].(*ast.DeferStmt); !isDefer {
					if _, isGo := blk.Nodes[site.nodeIdx].(*ast.GoStmt); !isGo {
						return true
					}
				}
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

func (f *funcFlow) hasReachablePostCreationContainerMutation(
	sites []closureCreationSite,
	cid pathID,
	hasDeclBarrier bool,
	feas *phase1aFeasibility,
) (mutated, litNil bool) {
	cp := f.containers.pathOf(cid)
	if cp.root == nil || len(sites) == 0 {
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
	nodeMutatesContainer := func(n ast.Node) (bool, bool) {
		m, ln := false, false
		ast.Inspect(n, func(cur ast.Node) bool {
			if cur == nil {
				return false
			}
			switch x := cur.(type) {
			case *ast.FuncLit:
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.AssignStmt:
				for i, l := range x.Lhs {
					if idx, ok := unwrapParen(l).(*ast.IndexExpr); ok && matchesContainer(idx.X) {
						m = true
						if len(x.Lhs) == len(x.Rhs) && isNilExpr(f.info, x.Rhs[i]) {
							ln = true
						}
					}
				}
			case *ast.CallExpr:
				if isBuiltinCall(f.info, x, "clear") && len(x.Args) == 1 && matchesContainer(x.Args[0]) {
					m = true
					if isSliceType(cp.typ) {
						ln = true
					}
				} else if isBuiltinCall(f.info, x, "delete") && len(x.Args) == 2 && matchesContainer(x.Args[0]) {
					m = true
				} else if isBuiltinCall(f.info, x, "copy") && len(x.Args) == 2 && matchesContainer(x.Args[0]) {
					m = true
				} else if isRealCall(f.info, x) {
					for _, arg := range x.Args {
						if matchesContainer(arg) {
							m = true
						}
					}
				}
			}
			return true
		})
		return m, ln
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
	nonIIFE map[*ast.FuncLit]bool,
	selfLit *ast.FuncLit,
	isNonEscapingSyncStored bool,
	litIsDefer map[*ast.FuncLit]bool,
	cid pathID,
) bool {
	cp := f.containers.pathOf(cid)
	if cp.root == nil {
		return false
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
	for other := range nonIIFE {
		if other == selfLit {
			continue
		}
		if isNonEscapingSyncStored && litIsDefer[other] {
			continue
		}
		found := false
		ast.Inspect(other.Body, func(n ast.Node) bool {
			if n == nil || found {
				return false
			}
			switch x := n.(type) {
			case *ast.AssignStmt:
				for _, l := range x.Lhs {
					if idx, ok := unwrapParen(l).(*ast.IndexExpr); ok && matchesContainer(idx.X) {
						found = true
						return false
					}
				}
			case *ast.CallExpr:
				if (isBuiltinCall(f.info, x, "clear") || isBuiltinCall(f.info, x, "delete") || isBuiltinCall(f.info, x, "copy")) &&
					len(x.Args) >= 1 && matchesContainer(x.Args[0]) {
					found = true
					return false
				}
			}
			return true
		})
		if found {
			return true
		}
	}
	return false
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
	lit *ast.FuncLit,
	deferSites []closureCreationSite,
	namedResults map[types.Object]bool,
	errObj types.Object,
	litWritesObj map[*ast.FuncLit]map[types.Object]bool,
	litIsDefer map[*ast.FuncLit]bool,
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
		state1a       flowState
		state1b       flowState
		errProvNil    bool
		errProvNonNil bool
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
		}

		for i := sStart; i < len(blk.Nodes); i++ {
			if !s1b.reachable {
				break
			}
			node := blk.Nodes[i]
			if ret, isRet := node.(*ast.ReturnStmt); isRet && i >= startAfter {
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
						if isNilInterfaceExpr(f.info, errExpr) {
							errProvNil = true
						} else if isClosedProvablyNonNilErrExpr(f.info, errExpr, pkgVars) {
							errProvNN = true
						} else if id := baseIdentOf(errExpr); id != nil {
							if vObj := f.info.ObjectOf(id); vObj != nil {
								switch curErrMap[vObj] {
								case errVarNil:
									errProvNil = true
								case errVarNonNil:
									errProvNN = true
								}
							}
						}
					}
				}
				exits = append(exits, exitInfo{
					state1a:       post1a,
					state1b:       post1b,
					errProvNil:    errProvNil,
					errProvNonNil: errProvNN,
				})
				break
			}
			// Update curErrMap on assignments to error vars inside the block.
			if curErrMap != nil {
				f.updateErrStatusNode(node, curErrMap, pkgVars)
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
	// written by another defer, go, or escaping closure).
	externalClosureWrites := func(obj types.Object) bool {
		for otherLit, written := range litWritesObj {
			if otherLit == lit {
				continue
			}
			if written[obj] {
				return true
			}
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
		allKN := true
		for _, ex := range exits {
			if !ex.state1a.isHardProvenNonNil(pid) {
				allHard = false
			}
			if !ex.state1b.nonNil.has(pid) {
				allSoft = false
			}
			if !ex.state1a.knownNil.has(pid) {
				allKN = false
			}
		}
		plan := namedDeferResultPlan{
			uncondHardNonNil: allHard,
			uncondSoftNonNil: !allHard && allSoft,
			uncondKnownNil:   allKN && !allHard && !allSoft,
		}

		// Step 1 + Step 2 under reliable dominating err == nil and err != nil.
		if errStable {
			okErrNil := true
			for _, ex := range exits {
				if ex.errProvNonNil {
					continue
				}
				if ex.state1b.nonNil.has(pid) {
					continue
				}
				if !ex.state1a.knownNil.has(pid) && ex.state1b.errLinks[errObj].has(pid) {
					continue
				}
				okErrNil = false
				break
			}
			plan.unlockOnErrNil = okErrNil

			okErrNotNil := true
			for _, ex := range exits {
				if ex.errProvNil {
					continue
				}
				if ex.state1b.nonNil.has(pid) {
					continue
				}
				okErrNotNil = false
				break
			}
			plan.unlockOnErrNotNil = okErrNotNil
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
	n := len(inStates1a)
	in := make([]map[types.Object]errVarStatus, n)
	reached := make([]bool, n)
	if len(rpo) == 0 {
		return in
	}
	entryIdx := rpo[0].Index
	in[entryIdx] = make(map[types.Object]errVarStatus)
	// Named error result starts nil at function entry.
	if errObj := f.trailingNamedErrObj(); errObj != nil {
		in[entryIdx][errObj] = errVarNil
	}
	reached[entryIdx] = true

	var pkgVars *pkgVarIndex
	if f.typeCaches != nil {
		pkgVars = f.typeCaches.pkgVars
	}
	meetMap := func(dst, src map[types.Object]errVarStatus) (map[types.Object]errVarStatus, bool) {
		if dst == nil {
			cp := make(map[types.Object]errVarStatus, len(src))
			for k, v := range src {
				cp[k] = v
			}
			return cp, true
		}
		changed := false
		for k, vD := range dst {
			if vS, ok := src[k]; !ok || vS != vD {
				delete(dst, k)
				changed = true
			}
		}
		return dst, changed
	}

	for {
		changed := false
		for _, blk := range rpo {
			if !reached[blk.Index] || !feas.isBlockReachable(blk) {
				continue
			}
			cur := make(map[types.Object]errVarStatus, len(in[blk.Index]))
			for k, v := range in[blk.Index] {
				cur[k] = v
			}
			kind := f.classifyBranch(blk)
			limit := len(blk.Nodes)
			if kind == branchCond || kind == branchSwitch {
				limit--
			}
			for i := 0; i < limit; i++ {
				f.updateErrStatusNode(blk.Nodes[i], cur, pkgVars)
			}
			outT := cur
			outF := make(map[types.Object]errVarStatus, len(cur))
			for k, v := range cur {
				outF[k] = v
			}
			if kind == branchCond && len(blk.Nodes) > 0 {
				if bin, ok := unwrapParen(blk.Nodes[len(blk.Nodes)-1].(ast.Expr)).(*ast.BinaryExpr); ok {
					if bin.Op == token.EQL || bin.Op == token.NEQ {
						var errID *ast.Ident
						if isNilInterfaceExpr(f.info, bin.Y) {
							errID = baseIdentOf(bin.X)
						} else if isNilInterfaceExpr(f.info, bin.X) {
							errID = baseIdentOf(bin.Y)
						}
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
				if !feas.isEdgeFeasible(blk, i) {
					continue
				}
				target := f.resolveEdgeTarget(blk, succ)
				if !feas.isBlockReachable(target) {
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

func (f *funcFlow) updateErrStatusNode(n ast.Node, cur map[types.Object]errVarStatus, pkgVars *pkgVarIndex) {
	switch s := n.(type) {
	case *ast.AssignStmt:
		if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs) {
			for i, l := range s.Lhs {
				if id := baseIdentOf(l); id != nil && id.Name != "_" {
					if obj := f.info.ObjectOf(id); obj != nil && implementsError(obj.Type()) {
						r := s.Rhs[i]
						if isNilInterfaceExpr(f.info, r) {
							cur[obj] = errVarNil
						} else if isClosedProvablyNonNilErrExpr(f.info, r, pkgVars) {
							cur[obj] = errVarNonNil
						} else if rID := baseIdentOf(r); rID != nil {
							if rObj := f.info.ObjectOf(rID); rObj != nil {
								if v, ok := cur[rObj]; ok {
									cur[obj] = v
								} else {
									delete(cur, obj)
								}
							} else {
								delete(cur, obj)
							}
						} else {
							delete(cur, obj)
						}
					}
				}
			}
		} else {
			for _, l := range s.Lhs {
				if id := baseIdentOf(l); id != nil && id.Name != "_" {
					if obj := f.info.ObjectOf(id); obj != nil && implementsError(obj.Type()) {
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
					if isNilInterfaceExpr(f.info, r) {
						cur[obj] = errVarNil
					} else if isClosedProvablyNonNilErrExpr(f.info, r, pkgVars) {
						cur[obj] = errVarNonNil
					} else {
						delete(cur, obj)
					}
				} else {
					delete(cur, obj)
				}
			}
		}
	case *ast.ExprStmt:
		// Handle direct synchronous IIFE modifying named err var inside enclosing func.
		if call, ok := unwrapParen(s.X).(*ast.CallExpr); ok {
			if lit, okL := unwrapParen(call.Fun).(*ast.FuncLit); okL && f.syncIIFELits[lit] {
				for _, inner := range lit.Body.List {
					f.updateErrStatusNode(inner, cur, pkgVars)
				}
			}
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
			entryState.setPolicyTrustedNonNil(dstPID)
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
		for obj, plan := range seed.namedDefer.plans {
			pid, ok := f.paths.lookupVar(obj)
			if !ok {
				continue
			}
			entryState.knownNil.clear(pid)
			if plan.uncondHardNonNil {
				entryState.setProvenNonNil(pid)
			} else if plan.uncondSoftNonNil {
				entryState.setPolicyTrustedNonNil(pid)
			} else if plan.uncondKnownNil {
				entryState.knownNil.set(pid)
			}
			if seed.namedDefer.errObj != nil {
				if plan.unlockOnErrNil {
					entryState.addErrLink(seed.namedDefer.errObj, pid)
				}
				if plan.unlockOnErrNotNil {
					entryState.addErrNotNilLink(seed.namedDefer.errObj, pid)
				}
			}
		}
	}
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
		if isGuaranteedNonNilExpr(f.info, arg) {
			entryState.setProvenNonNil(paramPID)
			continue
		}
		if isNilExpr(f.info, arg) {
			entryState.knownNil.set(paramPID)
			continue
		}
		if srcPath, st := resolveTrackedPath(f.info, arg); st == pathOK {
			if srcPID, found := seed.parentPaths.lookupPath(srcPath); found {
				if seed.argState1a.isHardProvenNonNil(srcPID) {
					entryState.setProvenNonNil(paramPID)
				} else if seed.argState1b.nonNil.has(srcPID) {
					entryState.setPolicyTrustedNonNil(paramPID)
				} else if seed.argState1a.knownNil.has(srcPID) {
					entryState.knownNil.set(paramPID)
				}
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
		}
	}
}
