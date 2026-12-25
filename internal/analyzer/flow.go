package analyzer

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/cfg"
)

// flowState is the forward must-non-nil abstract state at a CFG program point.
// Unreachable states (reachable == false) represent lattice bottom.
type flowState struct {
	reachable bool
	nonNil    bitSet
	errLinks  map[types.Object]bitSet
	okLinks   map[types.Object]bitSet
}

func (s flowState) clone() flowState {
	if !s.reachable {
		return flowState{}
	}
	return flowState{
		reachable: true,
		nonNil:    s.nonNil.clone(),
		errLinks:  cloneLinkMap(s.errLinks),
		okLinks:   cloneLinkMap(s.okLinks),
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
		linkMapsEqual(s.okLinks, other.okLinks)
}

func (s *flowState) promoteErrLink(obj types.Object) {
	if s.errLinks == nil {
		return
	}
	if bs, ok := s.errLinks[obj]; ok {
		s.nonNil.union(bs)
		delete(s.errLinks, obj)
	}
}

func (s *flowState) promoteOkLink(obj types.Object) {
	if s.okLinks == nil {
		return
	}
	if bs, ok := s.okLinks[obj]; ok {
		s.nonNil.union(bs)
		delete(s.okLinks, obj)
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

func (s *flowState) setOkLinkSet(okObj types.Object, bs bitSet) {
	if bs.isEmpty() {
		return
	}
	if s.okLinks == nil {
		s.okLinks = make(map[types.Object]bitSet)
	}
	s.okLinks[okObj] = bs.clone()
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
		reachable: true,
		nonNil:    nn,
		errLinks:  intersectLinkMaps(a.errLinks, b.errLinks),
		okLinks:   intersectLinkMaps(a.okLinks, b.okLinks),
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

func intersectLinkMaps(a, b map[types.Object]bitSet) map[types.Object]bitSet {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	var out map[types.Object]bitSet
	for k, vA := range a {
		vB, ok := b[k]
		if !ok {
			continue
		}
		inter := vA.clone()
		inter.intersect(vB)
		if inter.isEmpty() {
			continue
		}
		if out == nil {
			out = make(map[types.Object]bitSet)
		}
		out[k] = inter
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

// funcFlow holds per-function analysis context and pre-indexed AST metadata
// needed to interpret go/cfg blocks accurately.
type funcFlow struct {
	pass                 *analysis.Pass
	info                 *types.Info
	cfg                  Config
	noLint               *noLintIndex
	fileIndex            map[string]bool
	paths                *pathTable
	hasTrackedUse        bool
	hasNilCheck          map[types.Object]bool
	caseToSwitch         map[*ast.CaseClause]*ast.SwitchStmt
	caseToTypeSwitch     map[*ast.CaseClause]*ast.TypeSwitchStmt
	switchTagMutatedExpr map[ast.Expr]bool
	selectComms          map[ast.Stmt]bool
	rangeKeyVal          map[ast.Expr]bool
	emitted              map[emittedKey]bool
	diags                []pendingDiagnostic
}

// checkFunc runs the flow-sensitive forward must-non-nil Kildall fixpoint
// analysis on a single function body, skipping CFG construction when no
// tracked pointer dereferences exist.
func checkFunc(pass *analysis.Pass, body *ast.BlockStmt, cfgOpts Config, noLint *noLintIndex, fileIndex map[string]bool) []pendingDiagnostic {
	if body == nil || pass == nil || pass.TypesInfo == nil {
		return nil
	}

	f := &funcFlow{
		pass:                 pass,
		info:                 pass.TypesInfo,
		cfg:                  cfgOpts,
		noLint:               noLint,
		fileIndex:            fileIndex,
		paths:                newPathTable(),
		hasNilCheck:          make(map[types.Object]bool),
		caseToSwitch:         make(map[*ast.CaseClause]*ast.SwitchStmt),
		caseToTypeSwitch:     make(map[*ast.CaseClause]*ast.TypeSwitchStmt),
		switchTagMutatedExpr: make(map[ast.Expr]bool),
		selectComms:          make(map[ast.Stmt]bool),
		rangeKeyVal:          make(map[ast.Expr]bool),
		emitted:              make(map[emittedKey]bool),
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

// prescan walks body once (stopping at nested FuncLits) to detect tracked
// pointer uses, intern pointer variables, record whether any nil check exists
// for each pointer (for NG001 vs NG004 classification), and index control-flow
// parent context dropped by go/cfg.
func (f *funcFlow) prescan(body *ast.BlockStmt) {
	ast.Inspect(body, func(n ast.Node) bool {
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
		case *ast.StarExpr:
			f.prescanDerefBase(x.X)
		case *ast.SelectorExpr:
			f.prescanDerefBase(x.X)
		case *ast.Ident:
			if isPointerIdent(f.info, x) {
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
}

func (f *funcFlow) prescanDerefBase(base ast.Expr) {
	id := unwrapPtrIdent(f.info, base)
	if id == nil {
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
	if kind == testifyRequireNotNil {
		f.recordNilCheckIdent(baseIdentOf(targetArg))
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
	var tagObj types.Object
	if tagID != nil {
		tagObj = f.info.ObjectOf(tagID)
	}
	tagAddrTaken := false
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		f.caseToSwitch[cc] = s
		for _, expr := range cc.List {
			if s.Tag == nil {
				f.prescanCondChecks(expr)
				continue
			}
			if tagObj != nil && f.exprTakesAddrOf(expr, tagObj) {
				tagAddrTaken = true
			}
			if tagAddrTaken {
				f.switchTagMutatedExpr[expr] = true
			}
			if tagID != nil && isNil(f.info, expr) {
				f.recordNilCheckIdent(tagID)
			}
		}
	}
}

func (f *funcFlow) exprTakesAddrOf(expr ast.Expr, target types.Object) bool {
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		if call, ok := n.(*ast.CallExpr); ok && isUnsafeNoEvalCall(f.info, call) {
			return false
		}
		u, ok := n.(*ast.UnaryExpr)
		if !ok || u.Op != token.AND {
			return true
		}
		if id := baseIdentOf(u.X); id != nil && f.info.ObjectOf(id) == target {
			found = true
			return false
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
				merged := meetFlowState(inStates[succ.Index], edgeState)
				if !merged.equal(inStates[succ.Index]) {
					inStates[succ.Index] = merged
					dirty[succ.Index] = true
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
	f.evalExpr(target, *state, emit)
	f.killAddrTakenInExpr(target, state)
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
		} else {
			f.evalExpr(caseExpr, state, emit)
			base := state.clone()
			f.killAddrTakenInExpr(caseExpr, &base)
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
		for _, r := range s.Results {
			f.evalExpr(r, in, emit)
		}
		return in
	case *ast.SendStmt:
		f.evalExpr(s.Chan, in, emit)
		f.evalExpr(s.Value, in, emit)
		out := in.clone()
		f.killAddrTakenInExpr(s.Chan, &out)
		f.killAddrTakenInExpr(s.Value, &out)
		return out
	case *ast.IncDecStmt:
		f.evalExpr(s.X, in, emit)
		out := in.clone()
		f.killAddrTakenInExpr(s.X, &out)
		return out
	case *ast.GoStmt:
		f.evalExpr(s.Call, in, emit)
		out := in.clone()
		f.killAddrTakenInExpr(s.Call, &out)
		return out
	case *ast.DeferStmt:
		f.evalExpr(s.Call, in, emit)
		out := in.clone()
		f.killAddrTakenInExpr(s.Call, &out)
		return out
	case ast.Expr:
		f.evalExpr(s, in, emit)
		out := in.clone()
		f.killAddrTakenInExpr(s, &out)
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
			f.evalExpr(r, in, emit)
			f.killAddrTakenInExpr(r, &out)
		}
	case *ast.SendStmt:
		f.evalExpr(s.Chan, in, emit)
		f.evalExpr(s.Value, in, emit)
		f.killAddrTakenInExpr(s.Chan, &out)
		f.killAddrTakenInExpr(s.Value, &out)
	case *ast.ExprStmt:
		f.evalExpr(s.X, in, emit)
		f.killAddrTakenInExpr(s.X, &out)
	}
	return out
}

func (f *funcFlow) transferExprStmt(s *ast.ExprStmt, in flowState, emit bool) flowState {
	f.evalExpr(s.X, in, emit)
	out := in.clone()
	f.killAddrTakenInExpr(s.X, &out)

	call, ok := unwrapParen(s.X).(*ast.CallExpr)
	if !ok {
		return out
	}
	kind, targetArg := classifyTestifyCall(f.info, call)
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

func (f *funcFlow) transferAssign(s *ast.AssignStmt, in flowState, emit bool) flowState {
	// Check uses in RHS and LHS expressions BEFORE applying any kills.
	for _, r := range s.Rhs {
		f.evalExpr(r, in, emit)
	}
	for _, l := range s.Lhs {
		f.evalExpr(l, in, emit)
	}

	out := in.clone()
	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		for _, r := range s.Rhs {
			f.killAddrTakenInExpr(r, &out)
		}
		for _, l := range s.Lhs {
			f.killAddrTakenInExpr(l, &out)
		}
		return out
	}

	f.transferAssignValues(s.Lhs, s.Rhs, in, &out)
	return out
}

func (f *funcFlow) transferValueSpec(spec *ast.ValueSpec, in flowState, emit bool) flowState {
	for _, v := range spec.Values {
		f.evalExpr(v, in, emit)
	}

	lhs := make([]ast.Expr, len(spec.Names))
	for i, name := range spec.Names {
		lhs[i] = name
	}
	out := in.clone()
	f.transferAssignValues(lhs, spec.Values, in, &out)
	return out
}

func (f *funcFlow) transferAssignValues(lhs, rhs []ast.Expr, in flowState, out *flowState) {
	lhsAddrTaken := make(map[types.Object]bool)
	for _, l := range lhs {
		f.killAddrTakenAndRecord(l, out, lhsAddrTaken)
	}

	rhsAddrTaken := make([]map[types.Object]bool, len(rhs))
	allAddrTaken := make(map[types.Object]bool, len(lhsAddrTaken))
	for obj := range lhsAddrTaken {
		allAddrTaken[obj] = true
	}
	for i, r := range rhs {
		slot := make(map[types.Object]bool)
		f.killAddrTakenAndRecord(r, out, slot)
		rhsAddrTaken[i] = slot
		for obj := range slot {
			allAddrTaken[obj] = true
		}
	}

	lhsKilled := make(map[types.Object]bool, len(lhs))
	for _, l := range lhs {
		if id := baseIdentOf(l); id != nil && id.Name != "_" {
			if obj := f.info.ObjectOf(id); obj != nil {
				f.killVar(out, obj)
				lhsKilled[obj] = true
			}
		}
	}

	if len(rhs) == 0 {
		return
	}
	if len(lhs) == len(rhs) {
		for i := range lhs {
			f.applySingleAssign(lhs[i], rhs[i], in, lhsKilled, lhsAddrTaken, rhsAddrTaken, allAddrTaken, i, out)
		}
		return
	}
	if len(lhs) >= 2 && len(rhs) == 1 {
		f.applyMultiAssign(lhs, rhs[0], out)
	}
}

func (f *funcFlow) applySingleAssign(
	lhs, rhs ast.Expr,
	in flowState,
	lhsKilled, lhsAddrTaken map[types.Object]bool,
	rhsAddrTaken []map[types.Object]bool,
	allAddrTaken map[types.Object]bool,
	slot int,
	out *flowState,
) {
	id := baseIdentOf(lhs)
	if id == nil || id.Name == "_" {
		return
	}
	lhsObj := f.info.ObjectOf(id)
	if lhsObj == nil {
		return
	}

	// Clear any facts written by an earlier duplicate LHS slot (e.g. p, p = &S{}, nil).
	f.killVar(out, lhsObj)

	if lhsPID, ok := f.paths.lookupVar(lhsObj); ok {
		f.applyPointerAssign(lhsPID, rhs, in, lhsKilled, allAddrTaken, out)
		return
	}

	// Monotone ok-link transfer: pre-kill objects whose address is taken in
	// LHS or other RHS slots before evaluating cond so mutated err/ok/pointer
	// variables cannot promote stale links, then clear LHS-overwritten and
	// addr-taken paths from the resulting bitset.
	if isBoolType(lhsObj.Type()) && canRefineBoolExpr(rhs) {
		condIn := in.clone()
		f.killObjectsInState(&condIn, lhsAddrTaken)
		for j, taken := range rhsAddrTaken {
			if j != slot {
				f.killObjectsInState(&condIn, taken)
			}
		}
		t, _ := f.cond(rhs, condIn, false)
		f.clearObjectsFromBitSet(&t.nonNil, lhsKilled)
		f.clearObjectsFromBitSet(&t.nonNil, lhsAddrTaken)
		for j, taken := range rhsAddrTaken {
			if j != slot {
				f.clearObjectsFromBitSet(&t.nonNil, taken)
			}
		}
		out.setOkLinkSet(lhsObj, t.nonNil)
	}
}

func (f *funcFlow) killObjectsInState(state *flowState, objs map[types.Object]bool) {
	for obj := range objs {
		f.killVar(state, obj)
	}
}

func (f *funcFlow) clearObjectsFromBitSet(bs *bitSet, objs map[types.Object]bool) {
	for obj := range objs {
		for _, pid := range f.paths.idsForRoot(obj) {
			bs.clear(pid)
		}
	}
}

func (f *funcFlow) applyPointerAssign(lhsPID pathID, rhs ast.Expr, in flowState, lhsKilled, allAddrTaken map[types.Object]bool, out *flowState) {
	if isGuaranteedNonNilExpr(f.info, rhs) {
		out.nonNil.set(lhsPID)
		return
	}
	srcID := unwrapPtrIdent(f.info, rhs)
	if srcID == nil {
		return
	}
	srcObj := f.info.ObjectOf(srcID)
	if srcObj == nil || allAddrTaken[srcObj] {
		return
	}
	srcPID, ok := f.paths.lookupVar(srcObj)
	if !ok {
		return
	}
	if in.nonNil.has(srcPID) {
		out.nonNil.set(lhsPID)
	}
	for errObj, bs := range in.errLinks {
		if !lhsKilled[errObj] && !allAddrTaken[errObj] && bs.has(srcPID) {
			out.addErrLink(errObj, lhsPID)
		}
	}
	for okObj, bs := range in.okLinks {
		if !lhsKilled[okObj] && !allAddrTaken[okObj] && bs.has(srcPID) {
			out.addOkLink(okObj, lhsPID)
		}
	}
}

func (f *funcFlow) applyMultiAssign(lhs []ast.Expr, rhs ast.Expr, out *flowState) {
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
	for _, pid := range f.paths.idsForRoot(obj) {
		state.nonNil.clear(pid)
		clearBitInLinkMap(state.errLinks, pid)
		clearBitInLinkMap(state.okLinks, pid)
	}
	delete(state.errLinks, obj)
	delete(state.okLinks, obj)
}

func (f *funcFlow) killAddrTakenInExpr(expr ast.Expr, state *flowState) {
	f.killAddrTakenAndRecord(expr, state, nil)
}

func (f *funcFlow) killAddrTakenAndRecord(expr ast.Expr, state *flowState, recorded map[types.Object]bool) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		if call, ok := n.(*ast.CallExpr); ok && isUnsafeNoEvalCall(f.info, call) {
			return false
		}
		u, ok := n.(*ast.UnaryExpr)
		if !ok || u.Op != token.AND {
			return true
		}
		if id := baseIdentOf(u.X); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil {
				f.killVar(state, obj)
				if recorded != nil {
					recorded[obj] = true
				}
			}
		}
		return true
	})
}

func (f *funcFlow) checkUse(id *ast.Ident, pos token.Pos, state flowState, emit bool) {
	if !emit || !state.reachable {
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
	key := emittedKey{pos: pos, id: pid}
	if f.emitted[key] {
		return
	}
	f.emitted[key] = true

	if !isFileInPackage(f.pass.Fset, f.fileIndex, pos) {
		return
	}
	if f.noLint.hasLine(f.pass.Fset, pos) {
		return
	}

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
// expression guaranteed to evaluate to a non-nil pointer or map.
func isGuaranteedNonNilExpr(info *types.Info, expr ast.Expr) bool {
	expr = unwrapParen(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return e.Op == token.AND && isSafeAddrTarget(info, e.X)
	case *ast.CallExpr:
		if isBuiltinCall(info, e, "new") {
			return true
		}
		if isBuiltinCall(info, e, "make") && len(e.Args) >= 1 && isMapType(info.TypeOf(e)) {
			return true
		}
		// Type conversion of a guaranteed non-nil expression, e.g. NamedPtr(&S{}).
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			return isGuaranteedNonNilExpr(info, e.Args[0])
		}
		return false
	case *ast.CompositeLit:
		return isMapType(info.TypeOf(e))
	default:
		return false
	}
}

// isSafeAddrTarget reports whether taking the address of x produces a non-nil
// pointer without dereferencing a pointer (excluding &ptr.Field and &(*ptr)).
func isSafeAddrTarget(info *types.Info, x ast.Expr) bool {
	x = unwrapParen(x)
	switch e := x.(type) {
	case *ast.CompositeLit, *ast.Ident:
		return true
	case *ast.SelectorExpr:
		sel := info.Selections[e]
		return sel != nil && !sel.Indirect() && isSafeAddrTarget(info, e.X)
	case *ast.IndexExpr:
		return !isPointerType(info.TypeOf(e.X))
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

var errorInterface = types.Universe.Lookup("error").Type().Underlying().(*types.Interface)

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
