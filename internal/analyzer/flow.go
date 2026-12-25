package analyzer

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/cfg"
)

// flowState is the forward must-non-nil abstract state at a CFG program point.
// Unreachable states (reachable == false) represent lattice bottom.
type flowState struct {
	reachable      bool
	nonNil         bitSet
	errLinks       map[types.Object]bitSet
	okLinks        map[types.Object]bitSet
	falseOkLinks   map[types.Object]bitSet
	closureEscaped map[types.Object]bool
	closureHolders map[types.Object]bool
}

func (s flowState) clone() flowState {
	if !s.reachable {
		return flowState{}
	}
	return flowState{
		reachable:      true,
		nonNil:         s.nonNil.clone(),
		errLinks:       cloneLinkMap(s.errLinks),
		okLinks:        cloneLinkMap(s.okLinks),
		falseOkLinks:   cloneLinkMap(s.falseOkLinks),
		closureEscaped: cloneObjectSet(s.closureEscaped),
		closureHolders: cloneObjectSet(s.closureHolders),
	}
}

func (s flowState) equal(other flowState) bool {
	if s.reachable != other.reachable {
		return false
	}
	if !s.reachable {
		return true
	}
	return s.nonNil.equal(other.nonNil) &&
		linkMapsEqual(s.errLinks, other.errLinks) &&
		linkMapsEqual(s.okLinks, other.okLinks) &&
		linkMapsEqual(s.falseOkLinks, other.falseOkLinks) &&
		objectSetsEqual(s.closureEscaped, other.closureEscaped) &&
		objectSetsEqual(s.closureHolders, other.closureHolders)
}

func (s *flowState) promoteErrLink(obj types.Object) {
	if s.errLinks == nil {
		return
	}
	if bs, ok := s.errLinks[obj]; ok {
		s.nonNil.union(bs)
	}
}

func (s *flowState) promoteOkLink(obj types.Object) {
	if s.okLinks == nil {
		return
	}
	if bs, ok := s.okLinks[obj]; ok {
		s.nonNil.union(bs)
	}
}

func (s *flowState) promoteFalseOkLink(obj types.Object) {
	if s.falseOkLinks == nil {
		return
	}
	if bs, ok := s.falseOkLinks[obj]; ok {
		s.nonNil.union(bs)
	}
}

func (s *flowState) addErrLink(errObj types.Object, pid pathID) {
	if s.errLinks == nil {
		s.errLinks = make(map[types.Object]bitSet)
	}
	bs := s.errLinks[errObj]
	bs.set(pid)
	s.errLinks[errObj] = bs
}

func (s *flowState) addOkLink(okObj types.Object, pid pathID) {
	if s.okLinks == nil {
		s.okLinks = make(map[types.Object]bitSet)
	}
	bs := s.okLinks[okObj]
	bs.set(pid)
	s.okLinks[okObj] = bs
}

func (s *flowState) addFalseOkLink(okObj types.Object, pid pathID) {
	if s.falseOkLinks == nil {
		s.falseOkLinks = make(map[types.Object]bitSet)
	}
	bs := s.falseOkLinks[okObj]
	bs.set(pid)
	s.falseOkLinks[okObj] = bs
}

func (s *flowState) setOkLinkSet(okObj types.Object, bs bitSet) {
	if bs.isEmpty() {
		return
	}
	if s.okLinks == nil {
		s.okLinks = make(map[types.Object]bitSet)
	}
	s.okLinks[okObj] = bs.clone()
}

func (s *flowState) setFalseOkLinkSet(okObj types.Object, bs bitSet) {
	if bs.isEmpty() {
		return
	}
	if s.falseOkLinks == nil {
		s.falseOkLinks = make(map[types.Object]bitSet)
	}
	s.falseOkLinks[okObj] = bs.clone()
}

func (s *flowState) addClosureEscaped(objs map[types.Object]bool) {
	if len(objs) == 0 {
		return
	}
	if s.closureEscaped == nil {
		s.closureEscaped = make(map[types.Object]bool, len(objs))
	}
	for obj := range objs {
		s.closureEscaped[obj] = true
	}
}

func (s *flowState) addClosureHolder(obj types.Object) {
	if obj == nil {
		return
	}
	if s.closureHolders == nil {
		s.closureHolders = make(map[types.Object]bool)
	}
	s.closureHolders[obj] = true
}

func meetFlowState(a, b flowState) flowState {
	if !a.reachable {
		return b.clone()
	}
	if !b.reachable {
		return a.clone()
	}
	nn := a.nonNil.clone()
	nn.intersect(b.nonNil)
	return flowState{
		reachable:      true,
		nonNil:         nn,
		errLinks:       meetLinkMaps(a.errLinks, b.errLinks, a.nonNil, b.nonNil, nn),
		okLinks:        meetLinkMaps(a.okLinks, b.okLinks, a.nonNil, b.nonNil, nn),
		falseOkLinks:   meetLinkMaps(a.falseOkLinks, b.falseOkLinks, a.nonNil, b.nonNil, nn),
		closureEscaped: unionObjectSets(a.closureEscaped, b.closureEscaped),
		closureHolders: unionObjectSets(a.closureHolders, b.closureHolders),
	}
}

func cloneLinkMap(m map[types.Object]bitSet) map[types.Object]bitSet {
	if len(m) == 0 {
		return nil
	}
	out := make(map[types.Object]bitSet, len(m))
	for k, v := range m {
		if !v.isEmpty() {
			out[k] = v.clone()
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func linkMapsEqual(a, b map[types.Object]bitSet) bool {
	if len(a) != len(b) {
		return false
	}
	for k, vA := range a {
		vB, ok := b[k]
		if !ok || !vA.equal(vB) {
			return false
		}
	}
	return true
}

func meetLinkMaps(a, b map[types.Object]bitSet, aNonNil, bNonNil, outNonNil bitSet) map[types.Object]bitSet {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	var out map[types.Object]bitSet
	mergeKey := func(k types.Object, vA, vB bitSet) {
		effA := vA.clone()
		effA.union(aNonNil)
		effB := vB.clone()
		effB.union(bNonNil)
		effA.intersect(effB)
		effA.andNot(outNonNil)
		if effA.isEmpty() {
			return
		}
		if out == nil {
			out = make(map[types.Object]bitSet)
		}
		out[k] = effA
	}
	for k, vA := range a {
		mergeKey(k, vA, b[k])
	}
	for k, vB := range b {
		if _, seen := a[k]; !seen {
			mergeKey(k, bitSet{}, vB)
		}
	}
	return out
}

func cloneObjectSet(m map[types.Object]bool) map[types.Object]bool {
	if len(m) == 0 {
		return nil
	}
	out := make(map[types.Object]bool, len(m))
	for k := range m {
		out[k] = true
	}
	return out
}

func objectSetsEqual(a, b map[types.Object]bool) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if !b[k] {
			return false
		}
	}
	return true
}

func unionObjectSets(a, b map[types.Object]bool) map[types.Object]bool {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make(map[types.Object]bool, len(a)+len(b))
	for k := range a {
		out[k] = true
	}
	for k := range b {
		out[k] = true
	}
	return out
}

func clearBitInLinkMap(m map[types.Object]bitSet, pid pathID) {
	for k, bs := range m {
		if !bs.has(pid) {
			continue
		}
		bs.clear(pid)
		if bs.isEmpty() {
			delete(m, k)
		} else {
			m[k] = bs
		}
	}
}

type emittedKey struct {
	pos token.Pos
	id  pathID
}

type emittedLineKey struct {
	line lineKey
	id   pathID
}

// funcFlow holds per-function analysis context and pre-indexed AST metadata
// needed to interpret go/cfg blocks accurately.
type funcFlow struct {
	pass                 *analysis.Pass
	info                 *types.Info
	cfg                  Config
	noLint               *noLintIndex
	fileIndex            map[string]bool
	inCgoFile            bool
	paths                *pathTable
	hasTrackedUse        bool
	hasNilCheck          map[types.Object]bool
	caseToSwitch         map[*ast.CaseClause]*ast.SwitchStmt
	caseToTypeSwitch     map[*ast.CaseClause]*ast.TypeSwitchStmt
	taggedSwitches       []*ast.SwitchStmt
	switchTagMutatedExpr map[ast.Expr]bool
	selectComms          map[ast.Stmt]bool
	rangeKeyVal          map[ast.Expr]bool
	guaranteedForStmts   map[*ast.ForStmt]bool
	guaranteedRangeStmts map[*ast.RangeStmt]bool
	closureMutates       map[*ast.FuncLit]map[types.Object]bool
	anyClosureMutates    map[types.Object]bool
	emitted              map[emittedKey]bool
	emittedPluginLine    map[emittedLineKey]bool
	diags                []pendingDiagnostic
}

// checkFunc runs the flow-sensitive forward must-non-nil Kildall fixpoint
// analysis on a single function body, skipping CFG construction when no
// tracked pointer dereferences exist.
func checkFunc(pass *analysis.Pass, body *ast.BlockStmt, cfgOpts Config, noLint *noLintIndex, fileIndex map[string]bool, inCgoFile bool) []pendingDiagnostic {
	if body == nil || pass == nil || pass.TypesInfo == nil {
		return nil
	}

	f := &funcFlow{
		pass:                 pass,
		info:                 pass.TypesInfo,
		cfg:                  cfgOpts,
		noLint:               noLint,
		fileIndex:            fileIndex,
		inCgoFile:            inCgoFile,
		paths:                newPathTable(),
		hasNilCheck:          make(map[types.Object]bool),
		caseToSwitch:         make(map[*ast.CaseClause]*ast.SwitchStmt),
		caseToTypeSwitch:     make(map[*ast.CaseClause]*ast.TypeSwitchStmt),
		switchTagMutatedExpr: make(map[ast.Expr]bool),
		selectComms:          make(map[ast.Stmt]bool),
		rangeKeyVal:          make(map[ast.Expr]bool),
		guaranteedForStmts:   make(map[*ast.ForStmt]bool),
		guaranteedRangeStmts: make(map[*ast.RangeStmt]bool),
		closureMutates:       make(map[*ast.FuncLit]map[types.Object]bool),
		anyClosureMutates:    make(map[types.Object]bool),
		emitted:              make(map[emittedKey]bool),
		emittedPluginLine:    make(map[emittedLineKey]bool),
	}

	f.prescan(body)
	if !f.hasTrackedUse {
		return nil
	}

	g := cfg.New(body, func(call *ast.CallExpr) bool {
		return mayReturn(f.info, call)
	})
	if g == nil || len(g.Blocks) == 0 {
		return nil
	}

	rpo := computeRPO(g)
	inStates := f.solveFixpoint(g, rpo)

	// Phase B: emit diagnostics at exact dereference sites on converged states.
	for _, blk := range rpo {
		in := inStates[blk.Index]
		if !in.reachable {
			continue
		}
		_ = f.transferBlock(blk, in, true)
	}
	return f.diags
}

// prescan walks body once (analyzing nested FuncLits only for outer variable
// mutations) to detect tracked pointer uses, intern pointer variables, record
// whether any nil check exists for each pointer (for NG001 vs NG004
// classification), and index control-flow parent context dropped by go/cfg.
func (f *funcFlow) prescan(body *ast.BlockStmt) {
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				// Walk cmd/cgo-synthesized IIFEs as part of the enclosing function.
				return true
			}
			f.prescanFuncLit(x)
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
		case *ast.StarExpr:
			f.prescanDerefBase(x.X)
		case *ast.SelectorExpr:
			f.prescanDerefBase(x.X)
		case *ast.Ident:
			if isPointerIdent(f.info, x) && !f.isCgoSynthetic(x) {
				if obj := f.info.ObjectOf(x); obj != nil {
					f.paths.internVar(obj)
				}
			}
		case *ast.BinaryExpr:
			f.prescanNilCompare(x)
		case *ast.ExprStmt:
			f.prescanExprStmt(x)
		case *ast.IfStmt:
			f.prescanCondChecks(x.Cond)
		case *ast.ForStmt:
			f.prescanCondChecks(x.Cond)
			if forLoopEntersFirstIter(f.info, x) {
				f.guaranteedForStmts[x] = true
			}
		case *ast.SwitchStmt:
			f.prescanSwitchStmt(x)
		case *ast.TypeSwitchStmt:
			f.prescanTypeSwitchStmt(x)
		case *ast.SelectStmt:
			f.prescanSelectStmt(x)
		case *ast.RangeStmt:
			f.prescanRangeStmt(x)
		}
		return true
	})

	for _, sw := range f.taggedSwitches {
		f.prescanSwitchTagMutations(sw)
	}
}

// prescanFuncLit walks lit (including nested FuncLits) to collect outer
// variables that the closure assigns to or takes the address of.
func (f *funcFlow) prescanFuncLit(lit *ast.FuncLit) {
	localDefs := make(map[types.Object]bool)
	mutated := make(map[types.Object]bool)

	recordTarget := func(expr ast.Expr) {
		id := baseIdentOf(expr)
		if id == nil || id.Name == "_" {
			return
		}
		if obj := f.info.ObjectOf(id); obj != nil {
			mutated[obj] = true
		}
	}

	ast.Inspect(lit, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if implObj := f.info.Implicits[n]; implObj != nil {
			localDefs[implObj] = true
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
		case *ast.Ident:
			if defObj := f.info.Defs[x]; defObj != nil {
				localDefs[defObj] = true
			}
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				recordTarget(l)
			}
		case *ast.RangeStmt:
			recordTarget(x.Key)
			recordTarget(x.Value)
		case *ast.IncDecStmt:
			recordTarget(x.X)
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				recordTarget(x.X)
			}
		}
		return true
	})

	for obj := range localDefs {
		delete(mutated, obj)
	}
	if len(mutated) == 0 {
		return
	}
	f.closureMutates[lit] = mutated
	for obj := range mutated {
		f.anyClosureMutates[obj] = true
	}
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
	if isNil(f.info, b.Y) {
		f.recordNilCheckIdent(unwrapPtrIdent(f.info, b.X))
	} else if isNil(f.info, b.X) {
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
	case testifyRequireNotNil:
		f.recordNilCheckIdent(baseIdentOf(targetArg))
	case testifyRequireTrue, testifyRequireFalse:
		f.prescanCondChecks(targetArg)
	}
}

// prescanCondChecks records conditional nil checks from assert.NotNil* and
// errors.As(err, &target) that appear inside a condition expression (not bare
// ExprStmts).
func (f *funcFlow) prescanCondChecks(expr ast.Expr) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if targetID := errorsAsTarget(f.info, call); targetID != nil {
			f.recordNilCheckIdent(targetID)
		}
		kind, targetArg := classifyTestifyCall(f.info, call)
		if kind == testifyAssertNotNil {
			f.recordNilCheckIdent(baseIdentOf(targetArg))
		}
		return true
	})
}

func (f *funcFlow) prescanSwitchStmt(s *ast.SwitchStmt) {
	if s.Body == nil {
		return
	}
	tagID := nilCompareIdent(f.info, s.Tag)
	if s.Tag != nil && tagID != nil {
		f.taggedSwitches = append(f.taggedSwitches, s)
	}
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		f.caseToSwitch[cc] = s
		_, tagIsBoolConst := boolConstVal(f.info, s.Tag)
		for _, expr := range cc.List {
			if s.Tag == nil || tagIsBoolConst {
				f.prescanCondChecks(expr)
				continue
			}
			if tagID != nil && isNil(f.info, expr) {
				f.recordNilCheckIdent(tagID)
			}
		}
	}
}

func (f *funcFlow) prescanSwitchTagMutations(s *ast.SwitchStmt) {
	tagID := nilCompareIdent(f.info, s.Tag)
	if tagID == nil {
		return
	}
	tagObj := f.info.ObjectOf(tagID)
	if tagObj == nil {
		return
	}
	tagMutated := false
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		for _, expr := range cc.List {
			if f.exprCanMutateObj(expr, tagObj) {
				tagMutated = true
			}
			if tagMutated {
				f.switchTagMutatedExpr[expr] = true
			}
		}
	}
}

func (f *funcFlow) exprCanMutateObj(expr ast.Expr, target types.Object) bool {
	found := false
	closureCanMutate := f.anyClosureMutates[target]
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if closureCanMutate && isRealCall(f.info, x) {
				found = true
				return false
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id := baseIdentOf(x.X); id != nil && f.info.ObjectOf(id) == target {
					found = true
					return false
				}
			}
		}
		return true
	})
	return found
}

func (f *funcFlow) prescanTypeSwitchStmt(s *ast.TypeSwitchStmt) {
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
// from g.Blocks[0] using an explicit stack (safe for deeply nested CFGs).
func computeRPO(g *cfg.CFG) []*cfg.Block {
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
			if !visited[succ.Index] {
				visited[succ.Index] = true
				stack = append(stack, frame{blk: succ})
			}
			continue
		}
		post = append(post, top.blk)
		stack = stack[:len(stack)-1]
	}

	slices.Reverse(post)
	return post
}

// solveFixpoint runs Phase A (no diagnostics emitted) over rpo until every
// reachable block's entry state converges.
func (f *funcFlow) solveFixpoint(g *cfg.CFG, rpo []*cfg.Block) []flowState {
	inStates := make([]flowState, len(g.Blocks))
	inStates[g.Blocks[0].Index] = flowState{reachable: true}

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
	state := in.clone()
	startIdx := f.applyBlockEntry(blk, &state, emit)

	endIdx := len(blk.Nodes)
	branchKind := f.classifyBranch(blk)
	if branchKind == branchCond || branchKind == branchSwitch {
		endIdx--
	}

	for i := startIdx; i < endIdx; i++ {
		state = f.transferNode(blk.Nodes[i], state, emit)
	}

	return f.dispatchEdges(blk, branchKind, state, emit)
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
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok && f.rangeOverFuncMayInvokeClosure(rs, *state) {
			f.killClosureEscaped(state, nil)
		}
		return 0

	case cfg.KindRangeBody:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		if !ok {
			return 0
		}
		f.evalAndKillTarget(rs.Key, state, emit)
		f.evalAndKillTarget(rs.Value, state, emit)
		return 0

	case cfg.KindSelectCaseBody:
		cc, ok := blk.Stmt.(*ast.CommClause)
		if !ok {
			return 0
		}
		assign, ok := cc.Comm.(*ast.AssignStmt)
		if !ok {
			return 0
		}
		for _, lhs := range assign.Lhs {
			f.evalAndKillTarget(lhs, state, emit)
		}
		// go/cfg emits assign.Lhs[0] as Nodes[0] inside KindSelectCaseBody;
		// skip it because we already evaluated and killed all LHS targets.
		if len(blk.Nodes) > 0 && len(assign.Lhs) > 0 && blk.Nodes[0] == assign.Lhs[0] {
			return 1
		}
	}
	return 0
}

func (f *funcFlow) evalAndKillTarget(target ast.Expr, state *flowState, emit bool) {
	if target == nil {
		return
	}
	f.evalExpr(target, state, emit)
	f.killExprSideEffects(target, state, nil)
	if id := baseIdentOf(target); id != nil && id.Name != "_" {
		if obj := f.info.ObjectOf(id); obj != nil {
			f.killVar(state, obj)
		}
	}
}

func (f *funcFlow) dispatchEdges(blk *cfg.Block, kind blockBranchKind, state flowState, emit bool) [2]flowState {
	var out [2]flowState
	switch kind {
	case branchCond:
		condExpr := blk.Nodes[len(blk.Nodes)-1].(ast.Expr)
		out[0], out[1] = f.cond(condExpr, state, emit)

	case branchSwitch:
		caseExpr := blk.Nodes[len(blk.Nodes)-1].(ast.Expr)
		cc := blk.Succs[0].Stmt.(*ast.CaseClause)
		sw := f.caseToSwitch[cc]
		if sw.Tag == nil {
			out[0], out[1] = f.cond(caseExpr, state, emit)
		} else if tagBool, isBool := boolConstVal(f.info, sw.Tag); isBool {
			out[0], out[1] = f.condBoolConst(caseExpr, token.EQL, tagBool, state, emit)
		} else {
			base := state.clone()
			f.evalExpr(caseExpr, &base, emit)
			f.killExprSideEffects(caseExpr, &base, nil)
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
		// In default mode, single-type pointer cases (case *T:) mark the
		// implicit case variable non-nil; -strict requires an explicit check
		// for typed-nil interface safety.
		if !f.cfg.Strict && len(cc.List) == 1 {
			if implObj := f.info.Implicits[cc]; implObj != nil {
				if pid, ok := f.paths.lookupVar(implObj); ok {
					out[0].nonNil.set(pid)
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
		return f.transferAssign(s, in, emit)
	case *ast.ValueSpec:
		return f.transferValueSpec(s, in, emit)
	case *ast.ExprStmt:
		return f.transferExprStmt(s, in, emit)
	case *ast.ReturnStmt:
		out := in.clone()
		for _, r := range s.Results {
			f.evalExpr(r, &out, emit)
		}
		return out
	case *ast.SendStmt:
		out := in.clone()
		f.evalExpr(s.Chan, &out, emit)
		f.evalExpr(s.Value, &out, emit)
		f.killExprSideEffects(s.Chan, &out, nil)
		f.killExprSideEffects(s.Value, &out, nil)
		return out
	case *ast.IncDecStmt:
		out := in.clone()
		f.evalExpr(s.X, &out, emit)
		f.killExprSideEffects(s.X, &out, nil)
		return out
	case *ast.GoStmt:
		out := in.clone()
		f.evalExpr(s.Call, &out, emit)
		f.killExprSideEffects(s.Call, &out, nil)
		return out
	case *ast.DeferStmt:
		out := in.clone()
		f.evalExpr(s.Call, &out, emit)
		f.killDeferSideEffects(s.Call, &out)
		return out
	case ast.Expr:
		out := in.clone()
		f.evalExpr(s, &out, emit)
		f.killExprSideEffects(s, &out, nil)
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
		for _, r := range s.Rhs {
			f.evalExpr(r, &out, emit)
			f.killExprSideEffects(r, &out, nil)
		}
	case *ast.SendStmt:
		f.evalExpr(s.Chan, &out, emit)
		f.evalExpr(s.Value, &out, emit)
		f.killExprSideEffects(s.Chan, &out, nil)
		f.killExprSideEffects(s.Value, &out, nil)
	case *ast.ExprStmt:
		f.evalExpr(s.X, &out, emit)
		f.killExprSideEffects(s.X, &out, nil)
	}
	return out
}

func (f *funcFlow) transferExprStmt(s *ast.ExprStmt, in flowState, emit bool) flowState {
	out := in.clone()
	f.evalExpr(s.X, &out, emit)

	call, ok := unwrapParen(s.X).(*ast.CallExpr)
	if !ok {
		f.killExprSideEffects(s.X, &out, nil)
		return out
	}
	kind, targetArg := classifyTestifyCall(f.info, call)
	switch kind {
	case testifyRequireTrue:
		whenTrue, _ := f.applyTestifyBoolCond(call, targetArg, out)
		return whenTrue
	case testifyRequireFalse:
		_, whenFalse := f.applyTestifyBoolCond(call, targetArg, out)
		return whenFalse
	}

	f.killExprSideEffects(s.X, &out, nil)
	switch kind {
	case testifyRequireNotNil:
		if id := baseIdentOf(targetArg); id != nil && isPointerIdent(f.info, id) {
			if pid, found := f.paths.lookupVar(f.info.ObjectOf(id)); found {
				out.nonNil.set(pid)
			}
		}
	case testifyRequireNoError:
		if id := baseIdentOf(targetArg); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil {
				out.promoteErrLink(obj)
			}
		}
	}
	return out
}

func (f *funcFlow) applyTestifyBoolCond(call *ast.CallExpr, targetArg ast.Expr, in flowState) (flowState, flowState) {
	pre := in.clone()
	f.killExprSideEffects(call.Fun, &pre, nil)
	afterTarget := false
	var postArgs []ast.Expr
	for _, arg := range call.Args {
		if arg == targetArg {
			afterTarget = true
			continue
		}
		if !afterTarget {
			f.killExprSideEffects(arg, &pre, nil)
		} else {
			postArgs = append(postArgs, arg)
		}
	}
	whenTrue, whenFalse := f.cond(targetArg, pre, false)
	for _, arg := range postArgs {
		f.killExprSideEffects(arg, &whenTrue, nil)
		f.killExprSideEffects(arg, &whenFalse, nil)
	}
	return whenTrue, whenFalse
}

func (f *funcFlow) transferAssign(s *ast.AssignStmt, in flowState, emit bool) flowState {
	out := in.clone()
	// Check uses in RHS and LHS expressions BEFORE applying any kills.
	for _, r := range s.Rhs {
		f.evalExpr(r, &out, emit)
	}
	for _, l := range s.Lhs {
		f.evalExpr(l, &out, emit)
	}

	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		for _, r := range s.Rhs {
			f.killExprSideEffects(r, &out, nil)
		}
		for _, l := range s.Lhs {
			f.killExprSideEffects(l, &out, nil)
		}
		return out
	}

	f.transferAssignValues(s.Lhs, s.Rhs, out.clone(), &out)
	return out
}

func (f *funcFlow) transferValueSpec(spec *ast.ValueSpec, in flowState, emit bool) flowState {
	out := in.clone()
	for _, v := range spec.Values {
		f.evalExpr(v, &out, emit)
	}

	lhs := make([]ast.Expr, len(spec.Names))
	for i, name := range spec.Names {
		lhs[i] = name
	}
	f.transferAssignValues(lhs, spec.Values, out.clone(), &out)
	return out
}

func (f *funcFlow) transferAssignValues(lhs, rhs []ast.Expr, in flowState, out *flowState) {
	lhsEffects := make(map[types.Object]bool)
	for _, l := range lhs {
		f.killExprSideEffects(l, out, lhsEffects)
	}

	rhsEffects := make([]map[types.Object]bool, len(rhs))
	allEffects := make(map[types.Object]bool, len(lhsEffects))
	for obj := range lhsEffects {
		allEffects[obj] = true
	}
	for i, r := range rhs {
		slot := make(map[types.Object]bool)
		f.killExprSideEffects(r, out, slot)
		rhsEffects[i] = slot
		for obj := range slot {
			allEffects[obj] = true
		}
	}

	rhsCarries := make([]bool, len(rhs))
	for i, r := range rhs {
		rhsCarries[i] = f.exprCarriesClosure(r, *out)
	}

	lhsKilled := make(map[types.Object]bool, len(lhs))
	for _, l := range lhs {
		if id := baseIdentOf(l); id != nil && id.Name != "_" {
			if obj := f.info.ObjectOf(id); obj != nil {
				f.killVar(out, obj)
				delete(out.closureHolders, obj)
				lhsKilled[obj] = true
			}
		}
	}

	if len(rhs) == 0 {
		return
	}
	if len(lhs) == len(rhs) {
		for i := range lhs {
			f.applySingleAssign(lhs[i], rhs[i], in, lhsKilled, lhsEffects, rhsEffects, allEffects, i, rhsCarries[i], out)
		}
		return
	}
	if len(lhs) >= 2 && len(rhs) == 1 {
		f.applyMultiAssign(lhs, rhs[0], rhsCarries[0], out)
	}
}

func (f *funcFlow) applySingleAssign(
	lhs, rhs ast.Expr,
	in flowState,
	lhsKilled, lhsEffects map[types.Object]bool,
	rhsEffects []map[types.Object]bool,
	allEffects map[types.Object]bool,
	slot int,
	carriesClosure bool,
	out *flowState,
) {
	id := baseIdentOf(lhs)
	if id == nil {
		if carriesClosure && typeCanHoldClosure(f.lhsTargetType(lhs)) {
			if root := rootIdentOf(lhs); root != nil && root.Name != "_" {
				if rootObj := f.info.ObjectOf(root); rootObj != nil && typeCanHoldClosure(rootObj.Type()) {
					out.addClosureHolder(rootObj)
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
	f.killVar(out, lhsObj)
	delete(out.closureHolders, lhsObj)
	if carriesClosure && typeCanHoldClosure(lhsObj.Type()) {
		out.addClosureHolder(lhsObj)
	}

	if lhsPID, ok := f.paths.lookupVar(lhsObj); ok {
		f.applyPointerAssign(lhsPID, rhs, in, lhsKilled, allEffects, out)
		return
	}

	// Monotone ok-link and falseOk-link transfer: pre-kill objects mutated by
	// LHS or other RHS slots before evaluating cond so mutated err/ok/pointer
	// variables cannot promote stale links, then clear LHS-overwritten and
	// side-effect-killed paths from both outcome bitsets.
	if isBoolType(lhsObj.Type()) && canRefineBoolExpr(rhs) {
		condIn := in.clone()
		f.killObjectsInState(&condIn, lhsEffects)
		for j, taken := range rhsEffects {
			if j != slot {
				f.killObjectsInState(&condIn, taken)
			}
		}
		t, fState := f.cond(rhs, condIn, false)
		f.clearObjectsFromBitSet(&t.nonNil, lhsKilled)
		f.clearObjectsFromBitSet(&t.nonNil, lhsEffects)
		f.clearObjectsFromBitSet(&fState.nonNil, lhsKilled)
		f.clearObjectsFromBitSet(&fState.nonNil, lhsEffects)
		for j, taken := range rhsEffects {
			if j != slot {
				f.clearObjectsFromBitSet(&t.nonNil, taken)
				f.clearObjectsFromBitSet(&fState.nonNil, taken)
			}
		}
		out.setOkLinkSet(lhsObj, t.nonNil)
		out.setFalseOkLinkSet(lhsObj, fState.nonNil)
	}
}

func (f *funcFlow) killObjectsInState(state *flowState, objs map[types.Object]bool) {
	for obj := range objs {
		f.killVar(state, obj)
	}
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
		out.nonNil.set(lhsPID)
		return
	}
	srcID := unwrapPtrIdent(f.info, rhs)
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
	if in.nonNil.has(srcPID) {
		out.nonNil.set(lhsPID)
		return
	}
	for errObj, bs := range in.errLinks {
		if !lhsKilled[errObj] && !allEffects[errObj] && bs.has(srcPID) {
			out.addErrLink(errObj, lhsPID)
		}
	}
	for okObj, bs := range in.okLinks {
		if !lhsKilled[okObj] && !allEffects[okObj] && bs.has(srcPID) {
			out.addOkLink(okObj, lhsPID)
		}
	}
	for okObj, bs := range in.falseOkLinks {
		if !lhsKilled[okObj] && !allEffects[okObj] && bs.has(srcPID) {
			out.addFalseOkLink(okObj, lhsPID)
		}
	}
}

func (f *funcFlow) applyMultiAssign(lhs []ast.Expr, rhs ast.Expr, carriesClosure bool, out *flowState) {
	if carriesClosure {
		for _, l := range lhs {
			if !typeCanHoldClosure(f.lhsTargetType(l)) {
				continue
			}
			root := rootIdentOf(l)
			if root == nil || root.Name == "_" {
				continue
			}
			if obj := f.info.ObjectOf(root); obj != nil && typeCanHoldClosure(obj.Type()) {
				out.addClosureHolder(obj)
			}
		}
	}

	unwrapped := unwrapParen(rhs)
	switch r := unwrapped.(type) {
	case *ast.CallExpr:
		if len(lhs) == 2 && isErrorsAsTypeCall(f.info, r) {
			f.linkOkTarget(lhs[0], lhs[1], out)
			return
		}
		f.linkErrorReturn(lhs, r, out)

	case *ast.TypeAssertExpr:
		if len(lhs) == 2 && !f.cfg.Strict {
			f.linkOkTarget(lhs[0], lhs[1], out)
		}

	case *ast.IndexExpr:
		if len(lhs) == 2 && !f.cfg.Strict && isMapType(f.info.TypeOf(r.X)) {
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
	if pid, ok := f.paths.lookupVar(obj); ok {
		state.nonNil.clear(pid)
		clearBitInLinkMap(state.errLinks, pid)
		clearBitInLinkMap(state.okLinks, pid)
		clearBitInLinkMap(state.falseOkLinks, pid)
	}
	delete(state.errLinks, obj)
	delete(state.okLinks, obj)
	delete(state.falseOkLinks, obj)
}

// killExprSideEffects invalidates variables whose address is taken in expr,
// records outer variables mutated by any FuncLit evaluated in expr as escaped
// to a closure writer, and kills escaped closure-written variables when expr
// invokes a call that can reach a mutating closure (immediate/indirect calls or
// calls receiving a mutating FuncLit or closure-holding variable).
func (f *funcFlow) killExprSideEffects(expr ast.Expr, state *flowState, recorded map[types.Object]bool) {
	if expr == nil {
		return
	}
	var realCalls []*ast.CallExpr
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				return true
			}
			if muts := f.closureMutates[x]; len(muts) > 0 {
				state.addClosureEscaped(muts)
			}
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) {
				realCalls = append(realCalls, x)
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id := baseIdentOf(x.X); id != nil {
					if obj := f.info.ObjectOf(id); obj != nil {
						f.killVar(state, obj)
						if recorded != nil {
							recorded[obj] = true
						}
					}
				}
			}
		}
		return true
	})
	if len(realCalls) == 0 {
		return
	}
	// Process inner calls before outer calls so chained calls like
	// srv.OnReset(fn).Start() taint the receiver before evaluating outer calls.
	for i := len(realCalls) - 1; i >= 0; i-- {
		f.taintMethodReceiver(realCalls[i], state)
	}
	if len(state.closureEscaped) == 0 {
		return
	}
	for _, call := range realCalls {
		if f.callMayInvokeClosure(call, *state) {
			f.killClosureEscaped(state, recorded)
			return
		}
	}
}

func (f *funcFlow) killClosureEscaped(state *flowState, recorded map[types.Object]bool) {
	for obj := range state.closureEscaped {
		f.killVar(state, obj)
		if recorded != nil {
			recorded[obj] = true
		}
	}
}

// taintMethodReceiver marks the root variable of a method call's receiver as a
// closure holder when any argument carries a mutating closure.
func (f *funcFlow) taintMethodReceiver(call *ast.CallExpr, state *flowState) {
	selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return
	}
	sel := f.info.Selections[selExpr]
	if sel == nil {
		return
	}

	var recvExpr ast.Expr
	var args []ast.Expr
	if sel.Kind() == types.MethodExpr {
		if len(call.Args) < 2 {
			return
		}
		recvExpr = call.Args[0]
		args = call.Args[1:]
	} else {
		recvExpr = selExpr.X
		args = call.Args
	}

	carries := false
	for _, arg := range args {
		if f.exprCarriesClosure(arg, *state) {
			carries = true
			break
		}
	}
	if !carries {
		return
	}

	root := rootIdentOf(recvExpr)
	if root == nil || root.Name == "_" {
		return
	}
	if rootVar, ok := f.info.ObjectOf(root).(*types.Var); ok && typeCanHoldClosure(rootVar.Type()) {
		state.addClosureHolder(rootVar)
	}
}

func (f *funcFlow) isRangeOverFunc(rs *ast.RangeStmt) bool {
	if rs == nil || rs.X == nil {
		return false
	}
	t := f.info.TypeOf(rs.X)
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

func (f *funcFlow) rangeOverFuncMayInvokeClosure(rs *ast.RangeStmt, state flowState) bool {
	return f.isRangeOverFunc(rs) && f.exprCarriesClosure(rs.X, state)
}

func (f *funcFlow) callMayInvokeClosure(call *ast.CallExpr, state flowState) bool {
	if f.exprCarriesClosure(call.Fun, state) {
		return true
	}
	for _, arg := range call.Args {
		if f.exprCarriesClosure(arg, state) {
			return true
		}
	}
	return false
}

func (f *funcFlow) exprCarriesClosure(expr ast.Expr, state flowState) bool {
	if expr == nil {
		return false
	}
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if sub, ok := n.(ast.Expr); ok {
			if tv, hasType := f.info.Types[sub]; hasType && tv.IsValue() && tv.Type != nil && !typeCanHoldClosure(tv.Type) {
				return false
			}
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				return true
			}
			if len(f.closureMutates[x]) > 0 || f.funcLitMayInvokeHolder(x, state) {
				found = true
			}
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
		case *ast.Ident:
			if state.closureHolders[f.info.ObjectOf(x)] {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func (f *funcFlow) funcLitMayInvokeHolder(lit *ast.FuncLit, state flowState) bool {
	if lit == nil || lit.Body == nil || len(state.closureHolders) == 0 {
		return false
	}
	found := false
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) && f.callMayInvokeClosure(x, state) {
				found = true
				return false
			}
		case *ast.RangeStmt:
			if f.rangeOverFuncMayInvokeClosure(x, state) {
				found = true
				return false
			}
		case *ast.ReturnStmt:
			for _, r := range x.Results {
				if f.exprCarriesClosure(r, state) {
					found = true
					return false
				}
			}
		}
		return true
	})
	return found
}

func (f *funcFlow) lhsTargetType(l ast.Expr) types.Type {
	if id := baseIdentOf(l); id != nil {
		if obj := f.info.ObjectOf(id); obj != nil {
			return obj.Type()
		}
		return nil
	}
	return f.info.TypeOf(l)
}

func rootIdentOf(expr ast.Expr) *ast.Ident {
	for {
		switch e := unwrapParen(expr).(type) {
		case *ast.Ident:
			return e
		case *ast.SelectorExpr:
			expr = e.X
		case *ast.IndexExpr:
			expr = e.X
		default:
			return nil
		}
	}
}

func (f *funcFlow) killDeferSideEffects(call *ast.CallExpr, state *flowState) {
	if call == nil {
		return
	}
	// Deferred calls execute at function return, not here. Evaluate side
	// effects of callee/argument subexpressions that run immediately while
	// skipping direct deferred FuncLits and direct &x arguments.
	if _, isLit := unwrapParen(call.Fun).(*ast.FuncLit); !isLit {
		f.killExprSideEffects(call.Fun, state, nil)
	}
	for _, arg := range call.Args {
		if _, isLit := unwrapParen(arg).(*ast.FuncLit); isLit {
			continue
		}
		if isDirectAddrOfIdent(f.info, arg) {
			continue
		}
		f.killExprSideEffects(arg, state, nil)
	}
}

func isDirectAddrOfIdent(info *types.Info, expr ast.Expr) bool {
	for {
		expr = unwrapParen(expr)
		call, ok := expr.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			break
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() {
			break
		}
		expr = call.Args[0]
	}
	u, ok := expr.(*ast.UnaryExpr)
	return ok && u.Op == token.AND && baseIdentOf(u.X) != nil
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
func (f *funcFlow) evalCgoFuncLit(fl *ast.FuncLit, state *flowState, emit bool) {
	if fl == nil || fl.Body == nil || !state.reachable {
		return
	}
	cur := state.clone()
	for _, stmt := range fl.Body.List {
		cur = f.evalCgoStmt(stmt, cur, emit)
	}
	state.nonNil.union(cur.nonNil)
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

func (f *funcFlow) checkUse(id *ast.Ident, pos token.Pos, state *flowState, emit bool) {
	if !state.reachable || f.isCgoSynthetic(id) {
		return
	}
	obj := f.info.ObjectOf(id)
	if obj == nil || isTestingPointerType(obj.Type()) {
		return
	}
	pid, ok := f.paths.lookupVar(obj)
	if !ok || state.nonNil.has(pid) {
		return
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

	// Execution only reaches subsequent statements/blocks if this dereference
	// did not panic; recording pid in both fixpoint (Phase A) and emit
	// (Phase B) avoids cascading duplicate reports across dominating blocks.
	// Never record pid on nolint-covered lines (even when DisableNoLint is true
	// in golangci-lint plugin mode) so a suppressed use cannot silently hide
	// subsequent unannotated uses of the same pointer.
	if !suppressProp {
		state.nonNil.set(pid)
	}
	if !emit {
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

	category := CategoryUnguardedPointer
	message := fmt.Sprintf("pointer %q is used in this function but never nil-checked", obj.Name())
	if f.hasNilCheck[obj] {
		category = CategoryIncompleteGuard
		message = fmt.Sprintf("pointer %q has a nil check that does not dominate this use", obj.Name())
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

// isGuaranteedNonNilExpr reports whether expr is a local allocation or address
// expression guaranteed to evaluate to a non-nil pointer. In Go, any
// successfully evaluated &x yields a non-nil pointer (dereferencing a nil base
// in &p.Field or &(*p) panics and is checked independently by evalDeref).
func isGuaranteedNonNilExpr(info *types.Info, expr ast.Expr) bool {
	expr = unwrapParen(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return e.Op == token.AND
	case *ast.CallExpr:
		if isBuiltinCall(info, e, "new") {
			return true
		}
		// Type conversion of a guaranteed non-nil expression, e.g. NamedPtr(&S{}).
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			return isGuaranteedNonNilExpr(info, e.Args[0])
		}
		return false
	default:
		return false
	}
}

// isPointerOrUnsafePointer reports whether t is a concrete pointer type or
// unsafe.Pointer (preserving nilness across conversions, unlike interface types).
func isPointerOrUnsafePointer(t types.Type) bool {
	if isPointerType(t) {
		return true
	}
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.UnsafePointer
}

// unwrapPtrIdent strips parentheses and single-argument pointer-preserving
// type conversions (e.g. (*S)(p), NamedSPtr(p), unsafe.Pointer(p), never
// interface conversions like error(e) or any(p)) and returns the underlying
// pointer variable identifier if expr resolves to one.
func unwrapPtrIdent(info *types.Info, expr ast.Expr) *ast.Ident {
	if info == nil {
		return nil
	}
	for {
		expr = unwrapParen(expr)
		call, ok := expr.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			break
		}
		tv, ok := info.Types[call.Fun]
		if !ok || !tv.IsType() || !isPointerOrUnsafePointer(tv.Type) {
			break
		}
		expr = call.Args[0]
	}
	id := baseIdentOf(expr)
	if id == nil || !isPointerIdent(info, id) {
		return nil
	}
	return id
}

func canRefineBoolExpr(expr ast.Expr) bool {
	switch unwrapParen(expr).(type) {
	case *ast.BinaryExpr, *ast.UnaryExpr, *ast.CallExpr, *ast.Ident:
		return true
	default:
		return false
	}
}

var (
	errorType      = types.Universe.Lookup("error").Type()
	errorInterface = errorType.Underlying().(*types.Interface)
)

// typeCanHoldClosure reports whether a value of type t can store or be a
// function closure (directly, via a non-error interface, a type parameter, or
// recursively through composite types). Basic types, plain error, and testing
// harness types return false so non-closure values such as resp.StatusCode,
// srv.URL, err, or *testing.T are never tainted as closure holders.
func typeCanHoldClosure(t types.Type) bool {
	return typeCanHoldClosureVisited(t, nil)
}

func typeCanHoldClosureVisited(t types.Type, visited map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if types.Identical(t, errorType) || isTestingReceiverType(t) {
		return false
	}
	switch u := t.(type) {
	case *types.Basic:
		return false
	case *types.Signature, *types.Interface, *types.TypeParam:
		return true
	case *types.Pointer:
		return typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Slice:
		return typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Array:
		return typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Chan:
		return typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Map:
		return typeCanHoldClosureVisited(u.Key(), visited) || typeCanHoldClosureVisited(u.Elem(), visited)
	case *types.Struct:
		for i := range u.NumFields() {
			if typeCanHoldClosureVisited(u.Field(i).Type(), visited) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for i := range u.Len() {
			if typeCanHoldClosureVisited(u.At(i).Type(), visited) {
				return true
			}
		}
		return false
	case *types.Named:
		if visited[u] {
			return false
		}
		if visited == nil {
			visited = make(map[*types.Named]bool)
		}
		visited[u] = true
		return typeCanHoldClosureVisited(u.Underlying(), visited)
	default:
		return false
	}
}

func implementsError(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	return types.Implements(t, errorInterface)
}

func isMapType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	_, ok := t.Underlying().(*types.Map)
	return ok
}

func isBoolType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}
