package analyzer

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/cfg"
)

type emittedKey struct {
	pos token.Pos
	id  pathID
}

type emittedLineKey struct {
	line lineKey
	id   pathID
}

type phaseAUse struct {
	blk          *cfg.Block
	nodeIdx      int
	pos          token.Pos
	obj          types.Object
	pid          pathID
	priorNil     bool
	suppressProp bool
}

// funcFlow holds per-function analysis context and pre-indexed AST metadata
// needed to interpret go/cfg blocks accurately.
type funcFlow struct {
	pass                  *analysis.Pass
	info                  *types.Info
	cfg                   Config
	noLint                *noLintIndex
	fileIndex             map[string]bool
	inCgoFile             bool
	paths                 *pathTable
	mutVars               *pathTable
	refKeys               *holderKeyTable
	starKeys              *starWriteTable
	hasTrackedUse         bool
	hasNilCheck           map[types.Object]bool
	errorsAsAddrExprs     map[*ast.UnaryExpr]bool
	addrTakenObjs         []types.Object
	addrTakenSet          map[types.Object]bool
	caseToSwitch          map[*ast.CaseClause]*ast.SwitchStmt
	caseToTypeSwitch      map[*ast.CaseClause]*ast.TypeSwitchStmt
	assignToTypeSwitch    map[ast.Stmt]*ast.TypeSwitchStmt
	taggedSwitches        []*ast.SwitchStmt
	switchTagMutatedExpr  map[ast.Expr]bool
	selectComms           map[ast.Stmt]bool
	rangeKeyVal           map[ast.Expr]bool
	guaranteedForStmts    map[*ast.ForStmt]bool
	guaranteedRangeStmts  map[*ast.RangeStmt]bool
	directFuncLits        []*ast.FuncLit
	localDefs             map[types.Object]bool
	usedVars              map[types.Object]bool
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
	iifeDepth             int
	iifeCache             map[*ast.FuncLit]*iifeCacheEntry
	preds                 [][]*cfg.Block
	rpoPos                []int
	loopHeaders           []int32
	loopReassigned        []bitSet
	loopBodyBlocks        []bitSet
	trackPanicDerefs      bool
	sawUnguardedDeref     bool
	suppressPriorNilCheck bool
	recordedMut           map[types.Object]bool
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
	mutVars            *pathTable
	refKeys            *holderKeyTable
	starKeys           *starWriteTable
	addrTakenObjs      []types.Object
	exactAddrLocals    map[types.Object]bool
	holderMutates      map[holderKey]bitSet
	holderNonNilWrites map[holderKey]bitSet
	holderRefs         map[holderKey]bitSet
	holderRetRefs      map[holderKey]bitSet
	holderStarWrites   map[holderKey]bitSet
	holderWrites       map[holderKey]closureWriteMap
	holderReturns      map[holderKey]holderTaint
	addrHolders        map[holderKey]bitSet
	holderAliases      map[holderKey]bitSet
	recoverVars        map[types.Object]bool
	nonRecoverVars     map[types.Object]bool
	unsafeFuncVars     map[types.Object]bool
}

func (e *enclosingKillSummary) hasHolderEffect() bool {
	if e == nil {
		return false
	}
	return len(e.addrTakenObjs) > 0 ||
		len(e.holderMutates) > 0 ||
		len(e.holderNonNilWrites) > 0 ||
		len(e.holderStarWrites) > 0 ||
		len(e.holderWrites) > 0 ||
		len(e.holderReturns) > 0 ||
		len(e.addrHolders) > 0 ||
		len(e.holderAliases) > 0
}

func (e *enclosingKillSummary) hasEffect() bool {
	if e == nil {
		return false
	}
	return e.hasHolderEffect() ||
		len(e.recoverVars) > 0 ||
		len(e.nonRecoverVars) > 0 ||
		len(e.unsafeFuncVars) > 0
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
		pass:                  pass,
		info:                  info,
		cfg:                   cfgOpts,
		noLint:                noLint,
		fileIndex:             fileIndex,
		inCgoFile:             inCgoFile,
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
		closureTypeCache:      typeCaches.closure,
		addrTypeCache:         typeCaches.addr,
		mutableAddrTypeCache:  typeCaches.mutableAddr,
		typeCaches:            typeCaches,
		emitted:               make(map[emittedKey]bool),
		emittedPluginLine:     make(map[emittedLineKey]bool),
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
) funcFlowResult {
	if body == nil || pass == nil || pass.TypesInfo == nil {
		return funcFlowResult{}
	}

	f := newFuncFlow(pass, pass.TypesInfo, cfgOpts, noLint, fileIndex, inCgoFile, typeCaches)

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

// prescan walks body once (analyzing nested FuncLits only for outer variable
// mutations) to detect tracked pointer uses, intern pointer variables, record
// whether any nil check exists for each pointer (for NG001 vs NG004
// classification), and index control-flow parent context dropped by go/cfg.
func (f *funcFlow) prescan(body *ast.BlockStmt) {
	var funcLits []*ast.FuncLit
	skipNilCompare := make(map[*ast.BinaryExpr]bool)
	skipAssertCall := make(map[*ast.CallExpr]bool)
	fv := newFuncVarTracker(f)
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if implObj := f.info.Implicits[n]; implObj != nil {
			f.localDefs[implObj] = true
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				// Walk cmd/cgo-synthesized IIFEs as part of the enclosing function.
				return true
			}
			funcLits = append(funcLits, x)
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if addr, _ := errorsAsAddrAndTarget(f.info, x); addr != nil {
				f.errorsAsAddrExprs[addr] = true
			}
			if !skipAssertCall[x] {
				if kind, targetArg := classifyTestifyCall(f.info, x); kind == testifyAssertNotNil || kind == testifyAssertNil {
					f.recordNilCheckIdent(baseIdentOf(targetArg))
				}
			}
			if selExpr, ok := unwrapParen(x.Fun).(*ast.SelectorExpr); ok && isDirectPtrMethodVal(f.info, selExpr) {
				f.prescanDerefBase(selExpr.X)
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
					if v, ok := f.info.ObjectOf(id).(*types.Var); ok && isFlowTrackedMutObj(v) {
						f.recordAddrTakenObj(v)
					}
				}
				fv.markAddrTaken(x.X)
				if t := f.info.TypeOf(x.X); t != nil && (f.canHoldClosure(t) || f.canHoldAddr(t)) {
					f.hasHolderAddr = true
				}
			}
		case *ast.CompositeLit:
			if !f.hasHolderAddr && len(x.Elts) > 0 {
				if t := f.info.TypeOf(x); t != nil && (f.canHoldClosure(t) || f.canHoldAddr(t)) {
					f.hasHolderAddr = true
				}
			}
		case *ast.StarExpr:
			f.prescanDerefBase(x.X)
		case *ast.SelectorExpr:
			if !isDirectPtrMethodVal(f.info, x) {
				f.prescanDerefBase(x.X)
			}
		case *ast.Ident:
			if defObj := f.info.Defs[x]; defObj != nil {
				f.localDefs[defObj] = true
			}
			if v, ok := f.info.Uses[x].(*types.Var); ok {
				f.usedVars[v] = true
			}
			if isPointerIdent(f.info, x) && !f.isCgoSynthetic(x) {
				if obj := f.info.ObjectOf(x); obj != nil {
					f.paths.internVar(obj)
				}
			}
		case *ast.BinaryExpr:
			if !skipNilCompare[x] {
				f.prescanNilCompare(x)
			}
		case *ast.ExprStmt:
			if bareTestifyAssertCall(f.info, x) != nil {
				ast.Inspect(x.X, func(inner ast.Node) bool {
					if inner == nil {
						return false
					}
					if _, isLit := inner.(*ast.FuncLit); isLit {
						return false
					}
					switch node := inner.(type) {
					case *ast.BinaryExpr:
						skipNilCompare[node] = true
					case *ast.CallExpr:
						skipAssertCall[node] = true
					}
					return true
				})
			}
			f.prescanExprStmt(x)
		case *ast.ForStmt:
			if forLoopEntersFirstIter(f.info, x) {
				f.guaranteedForStmts[x] = true
			}
		case *ast.SwitchStmt:
			f.prescanSwitchStmt(x)
		case *ast.TypeSwitchStmt:
			f.prescanTypeSwitchStmt(x)
			fv.recordTypeSwitchStmt(x)
		case *ast.SelectStmt:
			f.prescanSelectStmt(x)
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN || x.Tok == token.DEFINE {
				if len(x.Lhs) == len(x.Rhs) {
					if !f.hasHolderAddr {
						f.prescanRefHolderCopy(x.Lhs, x.Rhs)
					}
				} else if !f.hasHolderAddr && len(x.Lhs) == 2 && len(x.Rhs) == 1 {
					if _, isTA := unwrapParen(x.Rhs[0]).(*ast.TypeAssertExpr); isTA {
						f.prescanRefHolderCopy(x.Lhs[:1], x.Rhs)
					}
				}
				fv.recordAssignList(x.Lhs, x.Rhs)
			}
		case *ast.ValueSpec:
			if len(x.Names) == len(x.Values) {
				if !f.hasHolderAddr {
					lhs := make([]ast.Expr, len(x.Names))
					for i, name := range x.Names {
						lhs[i] = name
					}
					f.prescanRefHolderCopy(lhs, x.Values)
				}
			} else if !f.hasHolderAddr && len(x.Names) == 2 && len(x.Values) == 1 {
				if _, isTA := unwrapParen(x.Values[0]).(*ast.TypeAssertExpr); isTA {
					f.prescanRefHolderCopy([]ast.Expr{x.Names[0]}, x.Values)
				}
			}
			fv.recordValueSpec(x)
		case *ast.RangeStmt:
			f.prescanRangeStmt(x)
			fv.recordRangeStmt(x)
		}
		return true
	})

	f.directFuncLits = funcLits

	// Collect each FuncLit tree (post-order), closure-local definitions, and any
	// outer address-taken variables before summarizing FuncLit bodies so indirect
	// *pp = ... writes inside closures see the complete addrTakenObjs set
	// regardless of AST order and each nested FuncLit is analyzed once (O(N)).
	trees := make([]funcLitTree, len(funcLits))
	for i, lit := range funcLits {
		trees[i] = f.collectFuncLitTree(lit)
		fv.scanFuncLitTree(&trees[i])
	}
	fv.finalize()
	for i := range trees {
		f.prescanFuncLitTree(&trees[i])
	}
}

func (f *funcFlow) recordAddrTakenObj(obj types.Object) {
	if obj == nil || f.addrTakenSet[obj] {
		return
	}
	f.addrTakenSet[obj] = true
	f.addrTakenObjs = append(f.addrTakenObjs, obj)
}

// forLoopEntersFirstIter reports whether s is a classic constant-initialized
// loop (e.g. `for i := 0; i < 3; i++`) whose condition is statically true on
// the initial entry, so the 0-iteration exit edge is unreachable.
func forLoopEntersFirstIter(info *types.Info, s *ast.ForStmt) bool {
	if info == nil || s == nil || s.Init == nil || s.Cond == nil {
		return false
	}
	initAssign, ok := s.Init.(*ast.AssignStmt)
	if !ok || initAssign.Tok != token.DEFINE || len(initAssign.Lhs) != 1 || len(initAssign.Rhs) != 1 {
		return false
	}
	initID := baseIdentOf(initAssign.Lhs[0])
	if initID == nil || initID.Name == "_" {
		return false
	}
	initObj := info.ObjectOf(initID)
	if initObj == nil {
		return false
	}
	initVal, ok := intConstVal(info, initAssign.Rhs[0])
	if !ok {
		return false
	}
	condBin, ok := unwrapParen(s.Cond).(*ast.BinaryExpr)
	if !ok || !isOrderOrEqOp(condBin.Op) {
		return false
	}
	if lhsID := baseIdentOf(condBin.X); lhsID != nil && info.ObjectOf(lhsID) == initObj {
		if rhsVal, ok := intConstVal(info, condBin.Y); ok {
			return constant.Compare(initVal, condBin.Op, rhsVal)
		}
	}
	if rhsID := baseIdentOf(condBin.Y); rhsID != nil && info.ObjectOf(rhsID) == initObj {
		if lhsVal, ok := intConstVal(info, condBin.X); ok {
			return constant.Compare(lhsVal, condBin.Op, initVal)
		}
	}
	return false
}

// rangeLoopEntersFirstIter reports whether rs is a Go 1.22+ integer range loop
// over a strictly positive compile-time constant (e.g. `for range 3`), so the
// 0-iteration exit edge is unreachable.
func rangeLoopEntersFirstIter(info *types.Info, rs *ast.RangeStmt) bool {
	if info == nil || rs == nil || rs.X == nil {
		return false
	}
	val, ok := intConstVal(info, rs.X)
	return ok && constant.Sign(val) > 0
}

func intConstVal(info *types.Info, expr ast.Expr) (constant.Value, bool) {
	tv, ok := info.Types[unwrapParen(expr)]
	if !ok || tv.Value == nil || tv.Value.Kind() != constant.Int {
		return nil, false
	}
	return tv.Value, true
}

func isOrderOrEqOp(op token.Token) bool {
	switch op {
	case token.LSS, token.LEQ, token.GTR, token.GEQ, token.EQL, token.NEQ:
		return true
	default:
		return false
	}
}

func (f *funcFlow) isCgoSynthetic(id *ast.Ident) bool {
	return f.inCgoFile && id != nil && isCgoSyntheticIdent(id.Name)
}

func (f *funcFlow) prescanDerefBase(base ast.Expr) {
	id := unwrapPtrIdent(f.info, base)
	if id == nil || f.isCgoSynthetic(id) {
		return
	}
	obj := f.info.ObjectOf(id)
	if obj == nil || isTestingPointerType(obj.Type()) {
		return
	}
	f.paths.internVar(obj)
	f.hasTrackedUse = true
}

func (f *funcFlow) prescanNilCompare(b *ast.BinaryExpr) {
	if b.Op != token.EQL && b.Op != token.NEQ {
		return
	}
	if isNilExpr(f.info, b.Y) {
		f.recordNilCheckIdent(unwrapPtrIdent(f.info, b.X))
	} else if isNilExpr(f.info, b.X) {
		f.recordNilCheckIdent(unwrapPtrIdent(f.info, b.Y))
	}
}

func (f *funcFlow) prescanExprStmt(s *ast.ExprStmt) {
	call, ok := unwrapParen(s.X).(*ast.CallExpr)
	if !ok {
		return
	}
	kind, targetArg := classifyTestifyCall(f.info, call)
	switch kind {
	case testifyRequireNotNil, testifyRequireNil:
		f.recordNilCheckIdent(baseIdentOf(targetArg))
	}
}

func (f *funcFlow) prescanSwitchStmt(s *ast.SwitchStmt) {
	if s.Body == nil {
		return
	}
	_, tagIsBoolConst := boolConstVal(f.info, s.Tag)
	if s.Tag != nil && !tagIsBoolConst {
		f.taggedSwitches = append(f.taggedSwitches, s)
	}
	tagID := nilCompareIdent(f.info, s.Tag)
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		f.caseToSwitch[cc] = s
		for _, expr := range cc.List {
			if s.Tag == nil || tagIsBoolConst {
				continue
			}
			if tagID != nil && isNilForCompare(f.info, tagID, expr) {
				f.recordNilCheckIdent(tagID)
			}
		}
	}
}

func (f *funcFlow) prescanSwitchTagMutations(s *ast.SwitchStmt) {
	tagObjs := f.collectReferencedVars(s.Tag)
	if len(tagObjs) == 0 {
		return
	}
	tagMutated := false
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		for _, expr := range cc.List {
			if f.exprCanMutateAnyObj(expr, tagObjs) {
				tagMutated = true
			}
			if tagMutated {
				f.switchTagMutatedExpr[expr] = true
			}
		}
	}
}

func (f *funcFlow) collectReferencedVars(expr ast.Expr) map[types.Object]bool {
	if expr == nil {
		return nil
	}
	var vars map[types.Object]bool
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
		case *ast.Ident:
			if v, ok := f.info.ObjectOf(x).(*types.Var); ok {
				if vars == nil {
					vars = make(map[types.Object]bool)
				}
				vars[v] = true
			}
		}
		return true
	})
	return vars
}

func (f *funcFlow) exprCanMutateAnyObj(expr ast.Expr, targets map[types.Object]bool) bool {
	if expr == nil || len(targets) == 0 {
		return false
	}
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) && f.callCanMutateAnyTarget(x, targets) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func (f *funcFlow) exprCanMutateObj(expr ast.Expr, target types.Object) bool {
	if expr == nil || target == nil {
		return false
	}
	return f.exprCanMutateAnyObj(expr, map[types.Object]bool{target: true})
}

func (f *funcFlow) callCanMutateAnyTarget(call *ast.CallExpr, targets map[types.Object]bool) bool {
	if f.callCanMutateAnyTargetViaAddr(call, targets) {
		return true
	}
	if len(f.closureMutates) == 0 && len(f.closureNonNilWrites) == 0 && len(f.closureRefs) == 0 &&
		len(f.closureRetRefs) == 0 && len(f.closureStarWrites) == 0 && len(f.closureReturns) == 0 &&
		len(f.mayFlowTaint.holderMutates) == 0 && len(f.mayFlowTaint.holderNonNilWrites) == 0 &&
		len(f.mayFlowTaint.holderStarWrites) == 0 && len(f.mayFlowTaint.holderReturns) == 0 {
		return false
	}
	taint := f.expandInvokedTaint(f.callTaint(call, f.mayFlowTaint), f.mayFlowTaint)
	if taint.mut.isEmpty() && taint.nonNilWrites.isEmpty() {
		return false
	}
	for obj := range targets {
		if id, ok := f.mutVars.lookupVar(obj); ok && (taint.mut.has(id) || taint.nonNilWrites.has(id)) {
			return true
		}
	}
	return false
}

func (f *funcFlow) callCanMutateObj(call *ast.CallExpr, target types.Object) bool {
	if target == nil {
		return false
	}
	return f.callCanMutateAnyTarget(call, map[types.Object]bool{target: true})
}

func (f *funcFlow) exprTaintMutatesObj(expr ast.Expr, target types.Object) bool {
	if expr == nil || target == nil {
		return false
	}
	id, ok := f.mutVars.lookupVar(target)
	if !ok {
		return false
	}
	taint := f.expandInvokedTaint(f.exprTaint(expr, f.mayFlowTaint), f.mayFlowTaint)
	return taint.mut.has(id) || taint.nonNilWrites.has(id)
}

func (f *funcFlow) prescanTypeSwitchStmt(s *ast.TypeSwitchStmt) {
	if s.Assign != nil {
		f.assignToTypeSwitch[s.Assign] = s
	}
	if s.Body == nil {
		return
	}
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		f.caseToTypeSwitch[cc] = s
		if implObj := f.info.Implicits[cc]; implObj != nil && isPointerType(implObj.Type()) {
			f.paths.internVar(implObj)
		}
	}
}

func (f *funcFlow) prescanSelectStmt(s *ast.SelectStmt) {
	if s.Body == nil {
		return
	}
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CommClause)
		if !ok || cc.Comm == nil {
			continue
		}
		f.selectComms[cc.Comm] = true
	}
}

func (f *funcFlow) prescanRangeStmt(s *ast.RangeStmt) {
	if s.Key != nil {
		f.rangeKeyVal[s.Key] = true
	}
	if s.Value != nil {
		f.rangeKeyVal[s.Value] = true
	}
	if rangeLoopEntersFirstIter(f.info, s) {
		f.guaranteedRangeStmts[s] = true
	}
}

func (f *funcFlow) recordNilCheckIdent(id *ast.Ident) {
	if id == nil || !isPointerIdent(f.info, id) {
		return
	}
	if obj := f.info.ObjectOf(id); obj != nil {
		f.paths.internVar(obj)
		f.hasNilCheck[obj] = true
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
		len(f.mayFlowTaint.holderMutates) > 0 || len(f.mayFlowTaint.holderNonNilWrites) > 0 ||
		len(f.mayFlowTaint.holderStarWrites) > 0 || len(f.mayFlowTaint.holderReturns) > 0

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
				f.forEachCallAddrArg(x, func(arg ast.Expr) {
					f.walkExprDirectAddrs(arg, addObj)
					var held bitSet
					if f.mayFlowTaint.reachable {
						held = f.exprAddrHolders(arg, f.mayFlowTaint)
						if !held.isEmpty() {
							addMutSet(held)
						}
					}
					if len(f.addrTakenObjs) > 0 {
						argType := f.info.TypeOf(arg)
						if !f.mayFlowTaint.reachable || f.hasUnknownAddr(held) || isDirectUnsafePointer(argType) {
							for _, obj := range f.addrTakenObjs {
								if typeMayContainPtrTo(argType, obj.Type(), curPkg) {
									addObj(obj)
								}
							}
						}
					}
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
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok && f.isRangeOverFunc(rs) {
			f.applyInvokedTaint(f.exprTaint(rs.X, *state), state, nil)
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
			// go/cfg emits comm.Lhs[0] as Nodes[0] inside KindSelectCaseBody;
			// skip it because we already evaluated and killed all LHS targets.
			if len(blk.Nodes) > 0 && len(comm.Lhs) > 0 && blk.Nodes[0] == comm.Lhs[0] {
				return 1
			}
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
				f.taintMethodReceiver(s.Call, &out)
				f.killCallAddrEffects(s.Call, &out, nil)
				f.applyInvokedTaint(f.callTaint(s.Call, out), &out, nil)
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

func (f *funcFlow) splitTestifyTargetArg(call *ast.CallExpr, targetArg ast.Expr) (headArgs, postArgs []ast.Expr, found bool) {
	for i, arg := range call.Args {
		if arg == targetArg {
			return call.Args[:i], call.Args[i+1:], true
		}
	}
	return nil, nil, false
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

func (f *funcFlow) evalTestifyBoolCall(call *ast.CallExpr, targetArg ast.Expr, in flowState, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
	preArgs, postArgs, found := f.splitTestifyTargetArg(call, targetArg)
	if !found {
		cur := in.clone()
		f.evalExpr(call, &cur, emit, recorded)
		return cur, cur.clone()
	}
	cur := in.clone()
	f.evalCallCalleeAndArgs(call, preArgs, &cur, emit, recorded)
	if !cur.reachable {
		return flowState{}, flowState{}
	}
	if len(postArgs) == 0 {
		return f.cond(targetArg, cur, emit, recorded)
	}
	preCond := cur.clone()
	condMut := make(map[types.Object]bool)
	whenTrue, whenFalse := f.cond(targetArg, cur, emit, condMut)
	if recorded != nil {
		for obj := range condMut {
			recorded[obj] = true
		}
	}
	// Go evaluates all call arguments before require/assert executes: evaluate
	// trailing message args ONCE on the pre-refinement post-target state so
	// PolicyTrusted pointers are not falsely flagged on whenFalse while
	// unguarded derefs in message args still report accurately.
	postTarget := meetFlowState(whenTrue, whenFalse)
	if !postTarget.reachable {
		return flowState{}, flowState{}
	}
	if !preCond.policyTrusted.isEmpty() {
		f.restoreUnmutatedPolicyTrusted(preCond, &postTarget, condMut)
	}
	postMut := make(map[types.Object]bool)
	f.evalUnsequencedExprs(postArgs, &postTarget, emit, postMut)
	if recorded != nil {
		for obj := range postMut {
			recorded[obj] = true
		}
	}
	if !postTarget.reachable {
		return flowState{}, flowState{}
	}
	// If targetArg has no sequenced ops (calls/receives) and postArgs killed
	// a pointer that was non-nil before targetArg, re-check unsequenced derefs
	// in targetArg against those kills (Go does not sequence plain derefs in
	// targetArg before sibling calls in postArgs).
	if (emit || f.trackPanicDerefs) && !f.exprHasSequencedOp(targetArg) && len(postMut) > 0 {
		var killedPre flowState
		hasKilled := false
		for obj := range postMut {
			if pid, ok := f.paths.lookupVar(obj); ok && preCond.nonNil.has(pid) && !postTarget.nonNil.has(pid) {
				if !hasKilled {
					killedPre = preCond.clone()
					hasKilled = true
				}
				f.killVar(&killedPre, obj)
			}
		}
		if hasKilled {
			f.cond(targetArg, killedPre, emit, nil)
		}
	}
	applyPostToBranch := func(branch *flowState) {
		if !branch.reachable {
			return
		}
		prevRecord := f.recordPhaseADiags
		f.recordPhaseADiags = false
		branchMut := make(map[types.Object]bool)
		f.evalUnsequencedExprs(postArgs, branch, false, branchMut)
		f.recordPhaseADiags = prevRecord
		if !branch.reachable {
			return
		}
		f.revokeTestifyPostArgRefinements(branch, preCond, targetArg, branchMut)
	}
	applyPostToBranch(&whenTrue)
	applyPostToBranch(&whenFalse)
	return whenTrue, whenFalse
}

func (f *funcFlow) evalTestifyValueCall(call *ast.CallExpr, kind testifyGuardKind, targetArg ast.Expr, in flowState, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
	if _, _, found := f.splitTestifyTargetArg(call, targetArg); !found {
		cur := in.clone()
		f.evalExpr(call, &cur, emit, recorded)
		return cur, cur.clone()
	}
	// Evaluate callee and ALL arguments (pre-target, target, and trailing
	// message args) ONCE on the pre-refinement state following Go's real
	// argument evaluation order, skipping target/link refinement if any
	// argument may mutate the target variable.
	cur := in.clone()
	argMut := make(map[types.Object]bool)
	f.evalCallCalleeAndArgs(call, call.Args, &cur, emit, argMut)
	if recorded != nil {
		for obj := range argMut {
			recorded[obj] = true
		}
	}
	if !cur.reachable {
		return flowState{}, flowState{}
	}
	whenTrue, whenFalse := cur.clone(), cur.clone()
	switch kind {
	case testifyRequireNotNil, testifyAssertNotNil:
		if id := baseIdentOf(targetArg); id != nil && isPointerIdent(f.info, id) {
			if obj := f.info.ObjectOf(id); obj != nil {
				if pid, ok := f.paths.lookupVar(obj); ok {
					if !f.suppressPriorNilCheck {
						whenTrue.priorNilCheck.set(pid)
						whenFalse.priorNilCheck.set(pid)
					}
					if !argMut[obj] {
						whenTrue.setProvenNonNil(pid)
						whenFalse.revokeAndMarkKnownNil(pid)
					}
				}
			}
		}
	case testifyRequireNil, testifyAssertNil:
		if id := baseIdentOf(targetArg); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil {
				if isPointerIdent(f.info, id) {
					if pid, ok := f.paths.lookupVar(obj); ok {
						if !f.suppressPriorNilCheck {
							whenTrue.priorNilCheck.set(pid)
							whenFalse.priorNilCheck.set(pid)
						}
						if !argMut[obj] {
							whenFalse.setProvenNonNil(pid)
							whenTrue.revokeAndMarkKnownNil(pid)
						}
					}
				}
				if !argMut[obj] {
					whenTrue.promoteErrLink(obj)
				}
			}
		}
	case testifyRequireNoError, testifyAssertNoError:
		if id := baseIdentOf(targetArg); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil && !argMut[obj] {
				whenTrue.promoteErrLink(obj)
			}
		}
	}
	return whenTrue, whenFalse
}

func (f *funcFlow) revokeTestifyPostArgRefinements(branch *flowState, preCond flowState, targetArg ast.Expr, mut map[types.Object]bool) {
	if !branch.reachable || len(mut) == 0 {
		return
	}
	revokeMap := func(m map[types.Object]bitSet, obj types.Object, proven bool) {
		if bs, ok := m[obj]; ok {
			bs.forEach(func(pid pathID) {
				if !preCond.nonNil.has(pid) {
					if proven {
						branch.nonNil.clear(pid)
						branch.policyTrusted.clear(pid)
					} else {
						branch.revokePolicyTrusted(pid)
					}
				}
			})
		}
	}
	for obj := range mut {
		revokeMap(preCond.errLinks, obj, false)
		revokeMap(preCond.okLinks, obj, false)
		revokeMap(preCond.falseOkLinks, obj, false)
		revokeMap(preCond.provenOkLinks, obj, true)
		revokeMap(preCond.provenFalseOkLinks, obj, true)
	}
	// If targetArg is unsequenced with postArgs and refines a pointer via
	// pointer equality `p == q` / `p != q` where one side was mutated by
	// postArgs, revoke any newly gained nonNil on the other side.
	if targetArg != nil && !f.exprHasSequencedOp(targetArg) {
		ast.Inspect(targetArg, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			bin, ok := n.(*ast.BinaryExpr)
			if !ok || (bin.Op != token.EQL && bin.Op != token.NEQ) {
				return true
			}
			lhsID, rhsID := unwrapPtrIdent(f.info, bin.X), unwrapPtrIdent(f.info, bin.Y)
			if lhsID == nil || rhsID == nil {
				return true
			}
			lhsObj, rhsObj := f.info.ObjectOf(lhsID), f.info.ObjectOf(rhsID)
			if lhsObj == nil || rhsObj == nil {
				return true
			}
			revokeIfNew := func(obj types.Object) {
				if pid, ok := f.paths.lookupVar(obj); ok && !preCond.nonNil.has(pid) {
					branch.nonNil.clear(pid)
					branch.policyTrusted.clear(pid)
				}
			}
			if mut[rhsObj] {
				revokeIfNew(lhsObj)
			}
			if mut[lhsObj] {
				revokeIfNew(rhsObj)
			}
			return true
		})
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

	if !f.anyExprHasRealCall(lhs) && !f.anyExprHasRealCall(rhs) {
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
			f.applySingleAssign(
				lhs[i],
				rhs[i],
				preAssign,
				lhsKilled,
				lhsEffects,
				rhsEffects,
				allEffects,
				clearedPrefixes,
				i,
				rhsSnaps[i],
				hasBoolOutcome[i],
				boolOutcomes[i],
				boolPreSlots[i],
				out,
			)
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

	var lastKillIdx map[pathID]int
	var firstInitIdx map[pathID]int
	recordPhase1 := func(beforeNonNil bitSet, slotMut map[types.Object]bool, idx int) {
		for obj := range slotMut {
			pid, ok := f.paths.lookupVar(obj)
			if !ok {
				continue
			}
			if !out.nonNil.has(pid) {
				if lastKillIdx == nil {
					lastKillIdx = make(map[pathID]int)
				}
				lastKillIdx[pid] = idx
				delete(firstInitIdx, pid)
			} else if !beforeNonNil.has(pid) {
				if firstInitIdx == nil {
					firstInitIdx = make(map[pathID]int)
				}
				if _, seen := firstInitIdx[pid]; !seen {
					firstInitIdx[pid] = idx
				}
			}
		}
	}

	// Phase 1: run sequenced ops across LHS then RHS in left-to-right order.
	for i, l := range lhs {
		if !out.reachable {
			return
		}
		beforeP1 := out.nonNil.clone()
		slotMut := make(map[types.Object]bool)
		f.evalSequencedOps(l, out, emit, slotMut)
		for obj := range slotMut {
			lhsEffects[obj] = true
		}
		recordPhase1(beforeP1, slotMut, i)
	}
	for i, r := range rhs {
		if !out.reachable {
			return
		}
		beforeP1 := out.nonNil.clone()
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
		recordPhase1(beforeP1, slot, len(lhs)+i)
	}
	if !out.reachable {
		return
	}

	// Phase 2: check remaining unsequenced dereferences across RHS then LHS.
	postPhase1NonNil := out.nonNil.clone()
	var provedAtIdx map[pathID]int
	runPhase2Slot := func(initHideIdx, proveIdx int, run func()) {
		hiddenNN, hiddenPT := hideLaterPhase1Inits(out, firstInitIdx, initHideIdx)
		beforeNonNil := out.nonNil.clone()
		run()
		if len(lastKillIdx) > 0 && out.reachable {
			added := out.nonNil.clone()
			added.andNot(beforeNonNil)
			added.andNot(hiddenNN)
			if !added.isEmpty() {
				if provedAtIdx == nil {
					provedAtIdx = make(map[pathID]int)
				}
				added.forEach(func(pid pathID) {
					provedAtIdx[pid] = proveIdx
				})
			}
		}
		restoreHiddenPhase1Inits(out, hiddenNN, hiddenPT)
	}

	for i, r := range rhs {
		if !out.reachable {
			return
		}
		if boolInPhase1[i] {
			continue
		}
		slot := rhsEffects[i]
		rhsIdx := len(lhs) + i
		runPhase2Slot(rhsIdx, rhsIdx, func() {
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
		})
	}
	for i, l := range lhs {
		if !out.reachable {
			return
		}
		// Use the source LHS slot index i when hiding Phase-1 inits (reading
		// an LHS base pointer is unsequenced with LHS/RHS calls), while
		// keeping len(lhs)+len(rhs)+i for provedAtIdx so post-store dedup is
		// preserved.
		runPhase2Slot(i, len(lhs)+len(rhs)+i, func() {
			f.evalRemainingOps(l, out, emit, lhsEffects)
		})
	}
	revertKilledPhase2NonNil(out, postPhase1NonNil, lastKillIdx, provedAtIdx)
}

func (f *funcFlow) applySingleAssign(
	lhs, rhs ast.Expr,
	in flowState,
	lhsKilled, lhsEffects map[types.Object]bool,
	rhsEffects []map[types.Object]bool,
	allEffects map[types.Object]bool,
	clearedPrefixes []holderKey,
	slot int,
	rhsSnap holderSubtree,
	hasBoolOutcome bool,
	facts boolOutcomeFacts,
	boolPreSlot flowState,
	out *flowState,
) {
	id := baseIdentOf(lhs)
	if id == nil {
		if _, isStar := unwrapParen(lhs).(*ast.StarExpr); isStar {
			f.killIndirectWriteWithAddrState(lhs, rhs, in, out, nil)
		}
		f.applyHolderSubtree(lhs, rhsSnap, out)
		f.linkRefHolderAlias(lhs, rhs, clearedPrefixes, out)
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
	f.applyHolderSubtree(lhs, rhsSnap, out)
	f.linkRefHolderAlias(lhs, rhs, clearedPrefixes, out)

	if lhsPID, ok := f.paths.lookupVar(lhsObj); ok {
		f.applyPointerAssign(lhsPID, rhs, in, lhsKilled, allEffects, out)
		return
	}

	// Differential ok-link, falseOk-link, and nil-link transfer: only link facts
	// that actually distinguish the true/false outcomes (not already-invariant
	// facts that hold on both branches), tracking proven vs policy-trusted links
	// and nil-edge revocations separately.
	if hasBoolOutcome {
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
				clearMap(boolPreSlot.errLinks, obj)
				clearMap(boolPreSlot.okLinks, obj)
				clearMap(boolPreSlot.falseOkLinks, obj)
				clearMap(boolPreSlot.provenOkLinks, obj)
				clearMap(boolPreSlot.provenFalseOkLinks, obj)
				clearMap(boolPreSlot.trueNilLinks, obj)
				clearMap(boolPreSlot.falseNilLinks, obj)
			}
		}
		clearDirect(lhsKilled)
		clearWithLinks(lhsEffects)
		for j, taken := range rhsEffects {
			if j != slot {
				clearWithLinks(taken)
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
// and closure kills/writes) once in place on state.
func (f *funcFlow) applySingleCallSideEffects(call *ast.CallExpr, state *flowState, recorded map[types.Object]bool) {
	if call == nil || !state.reachable {
		return
	}
	if !isRealCall(f.info, call) {
		f.propagateCopyTaint(call, state)
		return
	}
	if lit, ok := unwrapParen(call.Fun).(*ast.FuncLit); ok && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) && f.iifeDepth < 4 {
		if f.applyDirectIIFE(call, lit, state, recorded) {
			return
		}
	}
	f.taintMethodReceiver(call, state)
	f.killCallAddrEffects(call, state, recorded)
	f.applyInvokedTaint(f.callTaint(call, *state), state, recorded)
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

func (f *funcFlow) isSuppressedLine(pos token.Pos) bool {
	if f.cfg.DisableNoLint {
		return f.noLint.hasPluginNoLintLine(f.pass.Fset, pos)
	}
	return f.noLint.hasLine(f.pass.Fset, pos)
}

func (f *funcFlow) checkUse(id *ast.Ident, pos token.Pos, state *flowState, emit, propagate bool) {
	if !state.reachable || f.isCgoSynthetic(id) {
		return
	}
	obj := f.info.ObjectOf(id)
	if obj == nil || isTestingPointerType(obj.Type()) {
		return
	}
	pid, ok := f.paths.lookupVar(obj)
	if !ok {
		return
	}
	if state.nonNil.has(pid) {
		// Any propagating, unsuppressed dereference proves pid non-nil at
		// runtime, upgrading PolicyTrusted -> Proven so transfer stays monotone.
		if propagate && (state.policyTrusted.has(pid) || state.knownNil.has(pid)) &&
			isFileInPackage(f.pass.Fset, f.fileIndex, pos) && !f.isSuppressedLine(pos) {
			state.setProvenNonNil(pid)
		}
		return
	}
	if propagate && f.trackPanicDerefs {
		f.sawUnguardedDeref = true
	}
	if !isFileInPackage(f.pass.Fset, f.fileIndex, pos) {
		return
	}
	var suppressProp bool
	if f.cfg.DisableNoLint {
		suppressProp = f.noLint.hasPluginNoLintLine(f.pass.Fset, pos)
	} else if f.noLint.hasLine(f.pass.Fset, pos) {
		return
	}

	// Execution only reaches subsequent statements/blocks if a panicking
	// dereference did not panic; recording pid in both fixpoint (Phase A) and
	// emit (Phase B) avoids cascading duplicate reports across dominating
	// blocks. Never propagate after pointer-receiver method calls (which do
	// not panic at the call site) or on nolint-covered lines.
	if propagate && !suppressProp {
		state.setProvenNonNil(pid)
	}
	if !emit {
		if f.recordPhaseADiags {
			f.recordPhaseAUse(obj, pid, pos, state, suppressProp)
		}
		return
	}

	if suppressProp {
		// In plugin mode (DisableNoLint=true), emit at most one diagnostic per
		// pointer per nolint-covered logical line so expressions like
		// `_ = a.X + a.Y //nolint:nilguard` do not emit duplicate reports.
		lk := emittedLineKey{line: positionKey(f.pass.Fset, pos), id: pid}
		if f.emittedPluginLine[lk] {
			return
		}
		f.emittedPluginLine[lk] = true
	}

	key := emittedKey{pos: pos, id: pid}
	if f.emitted[key] {
		return
	}
	f.emitted[key] = true

	f.appendDiagnostic(obj, pos, f.hasIncompleteNilCheck(obj, pid, pos, state))
}

func (f *funcFlow) appendDiagnostic(obj types.Object, pos token.Pos, incomplete bool) {
	category := CategoryUnguardedPointer
	message := fmt.Sprintf("pointer %q is used in this function but never nil-checked", obj.Name())
	if incomplete {
		category = CategoryIncompleteGuard
		message = fmt.Sprintf("pointer %q has a nil check that may not cover this use", obj.Name())
	}

	posn := f.pass.Fset.Position(pos)
	f.diags = append(f.diags, pendingDiagnostic{
		file:     posn.Filename,
		line:     posn.Line,
		col:      posn.Column,
		pos:      pos,
		category: category,
		message:  message,
	})
}

func (f *funcFlow) recordPhaseAUse(obj types.Object, pid pathID, pos token.Pos, state *flowState, suppressProp bool) {
	key := emittedKey{pos: pos, id: pid}
	priorNil := state.priorNilCheck.has(pid)
	if idx, seen := f.phaseASeen[key]; seen {
		if priorNil {
			f.phaseAUses[idx].priorNil = true
		}
		return
	}
	if f.phaseASeen == nil {
		f.phaseASeen = make(map[emittedKey]int)
	}
	f.phaseASeen[key] = len(f.phaseAUses)
	f.phaseAUses = append(f.phaseAUses, phaseAUse{
		blk:          f.curBlock,
		nodeIdx:      f.curNodeIdx,
		pos:          pos,
		obj:          obj,
		pid:          pid,
		priorNil:     priorNil,
		suppressProp: suppressProp,
	})
}

// emitPhaseAOnlyUses unions unguarded dereferences observed during Phase A that
// were not emitted in Phase B (for example, loop-entry knownNil blocking err/ok
// link promotion on iteration 1 before a back-edge drops knownNil at the loop
// header). Because solveFixpoint traverses blocks in Reverse Postorder, acyclic
// diamond merges (such as `if res != nil { defer res.Close() }; if err == nil`)
// converge before the join block is visited, so Phase-A recording does not
// introduce false positives on those patterns.
func (f *funcFlow) emitPhaseAOnlyUses(inStates []flowState) {
	slices.SortFunc(f.phaseAUses, func(a, b phaseAUse) int {
		if c := cmp.Compare(a.pos, b.pos); c != 0 {
			return c
		}
		return cmp.Compare(a.pid, b.pid)
	})
	emittedAny := false
	for _, u := range f.phaseAUses {
		key := emittedKey{pos: u.pos, id: u.pid}
		if f.emitted[key] {
			continue
		}
		if u.suppressProp {
			lk := emittedLineKey{line: positionKey(f.pass.Fset, u.pos), id: u.pid}
			if f.emittedPluginLine[lk] {
				continue
			}
			f.emittedPluginLine[lk] = true
		}
		f.emitted[key] = true

		f.curBlock = u.blk
		f.curNodeIdx = u.nodeIdx
		hasIncomplete := u.priorNil
		if !hasIncomplete && u.blk != nil && int(u.blk.Index) < len(inStates) && inStates[u.blk.Index].priorNilCheck.has(u.pid) {
			hasIncomplete = true
		}
		if !hasIncomplete && f.hasNilCheck[u.obj] {
			hasIncomplete = f.hasReachableSameValueNilCheck(u.blk, u.nodeIdx, u.pos, u.obj)
		}
		f.appendDiagnostic(u.obj, u.pos, hasIncomplete)
		emittedAny = true
	}
	if emittedAny {
		sortDiagnostics(f.diags)
	}
}

func (f *funcFlow) hasIncompleteNilCheck(obj types.Object, pid pathID, usePos token.Pos, state *flowState) bool {
	if state.priorNilCheck.has(pid) {
		return true
	}
	if !f.hasNilCheck[obj] {
		return false
	}
	return f.hasReachableSameValueNilCheck(f.curBlock, f.curNodeIdx, usePos, obj)
}

// hasReachableSameValueNilCheck reports whether a genuine nil check on obj
// exists either forward from (curBlock, curNodeIdx) or on a sibling branch
// sharing the same value of obj with no intervening write to obj.
func (f *funcFlow) hasReachableSameValueNilCheck(curBlock *cfg.Block, curNodeIdx int, usePos token.Pos, obj types.Object) bool {
	if curBlock == nil {
		return false
	}
	if f.nodeHasNilCheckAfter(curBlock, curNodeIdx, usePos, obj) {
		return true
	}
	curWrites := curNodeIdx >= 0 && f.nodeWritesObj(curBlock, curNodeIdx, obj)
	if curNodeIdx < 0 {
		curWrites = f.blockEntryWritesObj(curBlock, obj)
	}
	if !curWrites {
		written := false
		for i := curNodeIdx + 1; i < len(curBlock.Nodes); i++ {
			if f.nodeHasNilCheck(curBlock, i, obj) {
				return true
			}
			if f.nodeWritesObj(curBlock, i, obj) {
				written = true
				break
			}
		}
		if !written {
			seeds := make([]*cfg.Block, 0, len(curBlock.Succs))
			for _, succ := range curBlock.Succs {
				seeds = append(seeds, f.resolveEdgeTarget(curBlock, succ))
			}
			if f.forwardSearchNilCheck(seeds, obj, nil) {
				return true
			}
		}
	}

	// Check sibling branches sharing the same value of obj (e.g.
	// `switch p { case q: _ = p.X; case nil: return }`). If curBlock already
	// wrote obj before curNodeIdx, no outer branch sees this value.
	if f.blockEntryWritesObj(curBlock, obj) {
		return false
	}
	if curNodeIdx > 0 {
		for i := range curNodeIdx {
			if f.nodeWritesObj(curBlock, i, obj) {
				return false
			}
		}
	}

	seeds := f.collectSiblingForwardSeeds(curBlock, obj)
	return f.forwardSearchNilCheck(seeds, obj, curBlock)
}

func (f *funcFlow) collectSiblingForwardSeeds(curBlock *cfg.Block, obj types.Object) []*cfg.Block {
	if len(f.preds) == 0 {
		return nil
	}
	pid, hasPID := f.paths.lookupVar(obj)
	visited := make([]bool, len(f.preds))
	visited[curBlock.Index] = true
	queue := []*cfg.Block{curBlock}
	var seeds []*cfg.Block

	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		for _, pred := range f.preds[blk.Index] {
			if hasPID && len(f.rpoPos) > 0 && f.rpoPos[blk.Index] >= 0 && f.rpoPos[blk.Index] <= f.rpoPos[pred.Index] && f.loopReassigned[blk.Index].has(pid) {
				continue
			}
			if visited[pred.Index] {
				continue
			}
			visited[pred.Index] = true
			for _, succ := range pred.Succs {
				seeds = append(seeds, f.resolveEdgeTarget(pred, succ))
			}
			if !f.blockWritesObj(pred, obj) {
				queue = append(queue, pred)
			}
		}
	}
	return seeds
}

func (f *funcFlow) forwardSearchNilCheck(seeds []*cfg.Block, obj types.Object, skip *cfg.Block) bool {
	if len(seeds) == 0 {
		return false
	}
	visited := make(map[*cfg.Block]bool, len(seeds))
	if skip != nil {
		visited[skip] = true
	}
	queue := make([]*cfg.Block, 0, len(seeds))
	for _, s := range seeds {
		if s != nil && !visited[s] {
			visited[s] = true
			queue = append(queue, s)
		}
	}
	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		if f.blockEntryWritesObj(blk, obj) {
			continue
		}
		written := false
		for i := range blk.Nodes {
			if f.nodeHasNilCheck(blk, i, obj) {
				return true
			}
			if f.nodeWritesObj(blk, i, obj) {
				written = true
				break
			}
		}
		if written {
			continue
		}
		for _, succ := range blk.Succs {
			target := f.resolveEdgeTarget(blk, succ)
			if !visited[target] {
				visited[target] = true
				queue = append(queue, target)
			}
		}
	}
	return false
}

func (f *funcFlow) blockWritesObj(blk *cfg.Block, obj types.Object) bool {
	if f.blockEntryWritesObj(blk, obj) {
		return true
	}
	for i := range blk.Nodes {
		if f.nodeWritesObj(blk, i, obj) {
			return true
		}
	}
	return false
}

func (f *funcFlow) blockEntryWritesObj(blk *cfg.Block, obj types.Object) bool {
	switch blk.Kind {
	case cfg.KindRangeLoop, cfg.KindRangeDone:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		return ok && f.isRangeOverFunc(rs) && f.exprTaintMutatesObj(rs.X, obj)
	case cfg.KindRangeBody:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		if !ok {
			return false
		}
		return f.targetWritesObj(rs.Key, obj) || f.targetWritesObj(rs.Value, obj)
	case cfg.KindSelectCaseBody:
		cc, ok := blk.Stmt.(*ast.CommClause)
		if !ok {
			return false
		}
		assign, ok := cc.Comm.(*ast.AssignStmt)
		if !ok {
			return false
		}
		for _, lhs := range assign.Lhs {
			if f.targetWritesObj(lhs, obj) {
				return true
			}
		}
	}
	return false
}

func (f *funcFlow) forEachStarWriteTarget(star *ast.StarExpr, fn func(types.Object)) {
	if star == nil || len(f.addrTakenObjs) == 0 {
		return
	}
	elemType := f.info.TypeOf(star)
	if elemType == nil {
		return
	}
	if f.mayFlowTaint.reachable && !exprHasDirectUnsafePointer(f.info, star.X) {
		held := f.exprAddrHolders(star.X, f.mayFlowTaint)
		if !f.hasUnknownAddr(held) {
			held.forEach(func(id pathID) {
				if obj := f.mutVars.objOf(id); obj != nil && obj != unknownAddrVar && sameUnderlyingType(obj.Type(), elemType) {
					fn(obj)
				}
			})
			return
		}
	}
	for _, obj := range f.addrTakenObjs {
		if sameUnderlyingType(obj.Type(), elemType) {
			fn(obj)
		}
	}
}

func (f *funcFlow) starWriteMayMutateObj(star *ast.StarExpr, obj types.Object) bool {
	if obj == nil || !f.addrTakenSet[obj] {
		return false
	}
	matched := false
	f.forEachStarWriteTarget(star, func(target types.Object) {
		if target == obj {
			matched = true
		}
	})
	return matched
}

func (f *funcFlow) targetWritesObj(target ast.Expr, obj types.Object) bool {
	if target == nil {
		return false
	}
	if id := baseIdentOf(target); id != nil && id.Name != "_" && f.info.ObjectOf(id) == obj {
		return true
	}
	if star, isStar := unwrapParen(target).(*ast.StarExpr); isStar && f.starWriteMayMutateObj(star, obj) {
		return true
	}
	return f.exprCanMutateObj(target, obj)
}

type nodeEffectsVisitor struct {
	// includeGoCall visits GoStmt.Call as a call expression (including its
	// asynchronous body/effects) instead of only its synchronously evaluated
	// callee and arguments.
	includeGoCall bool
	onWriteIdent  func(*ast.Ident) bool
	onWriteStar   func(*ast.StarExpr) bool
	onExpr        func(ast.Expr) bool
}

// visitNodeEffects walks the direct write targets and evaluated expressions of
// a CFG block node, stopping early if any callback returns false.
func (f *funcFlow) visitNodeEffects(n ast.Node, v nodeEffectsVisitor) bool {
	if n == nil {
		return true
	}
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		return true
	}
	visitExpr := func(expr ast.Expr) bool {
		if v.onExpr == nil {
			return true
		}
		return v.onExpr(expr)
	}
	if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			for _, r := range s.Rhs {
				if !visitExpr(r) {
					return false
				}
			}
		case *ast.SendStmt:
			return visitExpr(s.Chan) && visitExpr(s.Value)
		case *ast.ExprStmt:
			return visitExpr(s.X)
		}
		return true
	}
	switch s := n.(type) {
	case *ast.AssignStmt:
		if s.Tok == token.ASSIGN || s.Tok == token.DEFINE {
			for _, l := range s.Lhs {
				if v.onWriteIdent != nil {
					if id := baseIdentOf(l); id != nil && id.Name != "_" && !v.onWriteIdent(id) {
						return false
					}
				}
				if v.onWriteStar != nil {
					if star, isStar := unwrapParen(l).(*ast.StarExpr); isStar && !v.onWriteStar(star) {
						return false
					}
				}
			}
		}
		for _, r := range s.Rhs {
			if !visitExpr(r) {
				return false
			}
		}
		for _, l := range s.Lhs {
			if !visitExpr(l) {
				return false
			}
		}
	case *ast.ValueSpec:
		if v.onWriteIdent != nil {
			for _, name := range s.Names {
				if name != nil && name.Name != "_" && !v.onWriteIdent(name) {
					return false
				}
			}
		}
		for _, val := range s.Values {
			if !visitExpr(val) {
				return false
			}
		}
	case *ast.ExprStmt:
		return visitExpr(s.X)
	case *ast.ReturnStmt:
		for _, r := range s.Results {
			if !visitExpr(r) {
				return false
			}
		}
	case *ast.SendStmt:
		return visitExpr(s.Chan) && visitExpr(s.Value)
	case *ast.IncDecStmt:
		return visitExpr(s.X)
	case *ast.GoStmt:
		if s.Call == nil {
			return true
		}
		if v.includeGoCall {
			return visitExpr(s.Call)
		}
		if _, isLit := unwrapParen(s.Call.Fun).(*ast.FuncLit); !isLit && !visitExpr(s.Call.Fun) {
			return false
		}
		for _, arg := range s.Call.Args {
			if !visitExpr(arg) {
				return false
			}
		}
	case *ast.DeferStmt:
		if s.Call == nil {
			return true
		}
		if _, isLit := unwrapParen(s.Call.Fun).(*ast.FuncLit); !isLit && !visitExpr(s.Call.Fun) {
			return false
		}
		for _, arg := range s.Call.Args {
			if _, isLit := unwrapParen(arg).(*ast.FuncLit); isLit {
				continue
			}
			if !visitExpr(arg) {
				return false
			}
		}
	case ast.Expr:
		return visitExpr(s)
	}
	return true
}

func (f *funcFlow) nodeWritesObj(blk *cfg.Block, nodeIdx int, obj types.Object) bool {
	if nodeIdx < 0 || nodeIdx >= len(blk.Nodes) {
		return false
	}
	written := false
	f.visitNodeEffects(blk.Nodes[nodeIdx], nodeEffectsVisitor{
		includeGoCall: true,
		onWriteIdent: func(id *ast.Ident) bool {
			if f.info.ObjectOf(id) == obj {
				written = true
				return false
			}
			return true
		},
		onWriteStar: func(star *ast.StarExpr) bool {
			if f.addrTakenSet[obj] && f.starWriteMayMutateObj(star, obj) {
				written = true
				return false
			}
			return true
		},
		onExpr: func(expr ast.Expr) bool {
			if f.exprCanMutateObj(expr, obj) {
				written = true
				return false
			}
			return true
		},
	})
	return written
}

func (f *funcFlow) nodeHasNilCheck(blk *cfg.Block, nodeIdx int, obj types.Object) bool {
	if nodeIdx < 0 || nodeIdx >= len(blk.Nodes) {
		return false
	}
	n := blk.Nodes[nodeIdx]
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		return false
	}
	if nodeIdx == len(blk.Nodes)-1 {
		switch f.classifyBranch(blk) {
		case branchSwitch:
			cc := blk.Succs[0].Stmt.(*ast.CaseClause)
			sw := f.caseToSwitch[cc]
			caseExpr := n.(ast.Expr)
			_, tagIsBoolConst := boolConstVal(f.info, sw.Tag)
			if sw.Tag == nil || tagIsBoolConst {
				return f.nodeContainsNilCheck(caseExpr, obj, true, token.NoPos)
			}
			if isNilExpr(f.info, caseExpr) {
				if id := unwrapPtrIdent(f.info, sw.Tag); id != nil && f.info.ObjectOf(id) == obj {
					return true
				}
			}
			return f.nodeContainsNilCheck(caseExpr, obj, false, token.NoPos)
		case branchCond:
			return f.nodeContainsNilCheck(n, obj, true, token.NoPos)
		}
	}
	if es, ok := n.(*ast.ExprStmt); ok {
		if bareTestifyAssertCall(f.info, es) != nil {
			return false
		}
		if call, ok := unwrapParen(es.X).(*ast.CallExpr); ok {
			kind, targetArg := classifyTestifyCall(f.info, call)
			switch kind {
			case testifyRequireNotNil, testifyRequireNil:
				if id := baseIdentOf(targetArg); id != nil && isPointerIdent(f.info, id) && f.info.ObjectOf(id) == obj {
					return true
				}
			case testifyRequireTrue, testifyRequireFalse:
				if f.nodeContainsNilCheck(targetArg, obj, true, token.NoPos) {
					return true
				}
			}
		}
	}
	if has, handled := f.assignNodeHasNilCheck(n, obj, token.NoPos); handled {
		return has
	}
	return f.nodeContainsNilCheck(n, obj, false, token.NoPos)
}

func (f *funcFlow) assignNodeHasNilCheck(n ast.Node, obj types.Object, afterPos token.Pos) (has, handled bool) {
	switch s := n.(type) {
	case *ast.AssignStmt:
		if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs) {
			for i := range s.Rhs {
				if f.nodeContainsNilCheck(s.Rhs[i], obj, f.isRefinableBoolAssignSlot(s.Lhs[i], s.Rhs[i]), afterPos) {
					return true, true
				}
			}
			for _, l := range s.Lhs {
				if f.nodeContainsNilCheck(l, obj, false, afterPos) {
					return true, true
				}
			}
			return false, true
		}
	case *ast.ValueSpec:
		if len(s.Names) == len(s.Values) {
			for i := range s.Values {
				if f.nodeContainsNilCheck(s.Values[i], obj, f.isRefinableBoolAssignSlot(s.Names[i], s.Values[i]), afterPos) {
					return true, true
				}
			}
			return false, true
		}
	}
	return false, false
}

func (f *funcFlow) nodeHasNilCheckAfter(blk *cfg.Block, nodeIdx int, usePos token.Pos, obj types.Object) bool {
	if nodeIdx < 0 || nodeIdx >= len(blk.Nodes) || !usePos.IsValid() {
		return false
	}
	if bareTestifyAssertCall(f.info, blk.Nodes[nodeIdx]) != nil {
		return false
	}
	if has, handled := f.assignNodeHasNilCheck(blk.Nodes[nodeIdx], obj, usePos); handled {
		return has
	}
	inCond := nodeIdx == len(blk.Nodes)-1 && (f.classifyBranch(blk) == branchCond || f.classifyBranch(blk) == branchSwitch)
	return f.nodeContainsNilCheck(blk.Nodes[nodeIdx], obj, inCond, usePos)
}

func (f *funcFlow) nodeContainsNilCheck(node ast.Node, obj types.Object, inCond bool, afterPos token.Pos) bool {
	if node == nil {
		return false
	}
	found := false
	stopped := false
	var walk func(n ast.Node, condCtx bool)
	walk = func(n ast.Node, condCtx bool) {
		if n == nil || found || stopped {
			return
		}
		ast.Inspect(n, func(cur ast.Node) bool {
			if cur == nil || found || stopped {
				return false
			}
			switch x := cur.(type) {
			case *ast.FuncLit:
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				if !afterPos.IsValid() || x.End() > afterPos {
					kind, targetArg := classifyTestifyCall(f.info, x)
					isQualifying := kind == testifyRequireNotNil || kind == testifyRequireNil ||
						(condCtx && (kind == testifyAssertNotNil || kind == testifyAssertNil))
					if isQualifying {
						if id := baseIdentOf(targetArg); id != nil && isPointerIdent(f.info, id) && f.info.ObjectOf(id) == obj {
							found = true
							return false
						}
					}
				}
				if afterPos.IsValid() && x.Pos() > afterPos && isRealCall(f.info, x) && f.callCanMutateObj(x, obj) {
					stopped = true
					return false
				}
			case *ast.BinaryExpr:
				if !condCtx && (x.Op == token.LAND || x.Op == token.LOR) {
					walk(x.X, true)
					walk(x.Y, true)
					return false
				}
				if (x.Op == token.EQL || x.Op == token.NEQ) && (!afterPos.IsValid() || x.Pos() > afterPos) {
					var id *ast.Ident
					if isNilExpr(f.info, x.Y) {
						id = unwrapPtrIdent(f.info, x.X)
					} else if isNilExpr(f.info, x.X) {
						id = unwrapPtrIdent(f.info, x.Y)
					}
					if id != nil && f.info.ObjectOf(id) == obj {
						found = true
						return false
					}
				}
			}
			return true
		})
	}
	walk(node, inCond)
	return found
}
