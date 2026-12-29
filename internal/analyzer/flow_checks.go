package analyzer

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/cfg"
)

type emittedKey struct {
	pos token.Pos
	obj types.Object
}

type emittedLineKey struct {
	line lineKey
	obj  types.Object
}

// prescan walks body once (analyzing nested FuncLits only for outer variable
// mutations) to detect tracked pointer uses, intern pointer variables, record
// whether any nil check exists for each pointer (for NG001 vs NG004
// classification), and index control-flow parent context dropped by go/cfg.
func (f *funcFlow) prescan(body *ast.BlockStmt) {
	var funcLits []*ast.FuncLit
	skipNilCompare := make(map[*ast.BinaryExpr]bool)
	skipAssertCall := make(map[*ast.CallExpr]bool)
	nonSyncCalls := make(map[*ast.CallExpr]bool)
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
		case *ast.GoStmt:
			if x.Call != nil {
				nonSyncCalls[x.Call] = true
			}
		case *ast.DeferStmt:
			if x.Call != nil {
				nonSyncCalls[x.Call] = true
				f.deferStmts = append(f.deferStmts, x)
			}
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if !nonSyncCalls[x] {
				if lit, ok := unwrapParen(x.Fun).(*ast.FuncLit); ok {
					f.markSyncIIFELit(lit)
				}
			}
			if addr, targetID := errorsAsAddrAndTarget(f.info, x); addr != nil {
				f.errorsAsAddrExprs[addr] = true
				if targetID != nil {
					if v, ok := f.info.ObjectOf(targetID).(*types.Var); ok && isPointerType(v.Type()) {
						f.recordMutatedOrAddrTakenObj(v)
					}
				}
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
			if obj := f.implicitPtrRecvAddrObj(x); obj != nil {
				f.recordAddrTakenObj(obj)
			}
			if !isDirectPtrMethodVal(f.info, x) {
				f.prescanDerefBase(x.X)
			}
		case *ast.Ident:
			if defObj := f.info.Defs[x]; defObj != nil {
				f.localDefs[defObj] = true
			}
			if v, ok := f.info.Uses[x].(*types.Var); ok && !v.IsField() {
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
			for _, l := range x.Lhs {
				if id := baseIdentOf(l); id != nil && id.Name != "_" {
					if v, ok := f.info.Uses[id].(*types.Var); ok && (isPointerType(v.Type()) || isBoolType(v.Type())) {
						f.recordMutatedOrAddrTakenObj(v)
					}
				}
			}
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
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if id := baseIdentOf(target); id != nil && id.Name != "_" {
					if v, ok := f.info.Uses[id].(*types.Var); ok && (isPointerType(v.Type()) || isBoolType(v.Type())) {
						f.recordMutatedOrAddrTakenObj(v)
					}
				}
			}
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
	f.internNamedResultVars()
	f.buildPkgAndAddrTakenKnownNilTargets()
}

func (f *funcFlow) isEscapedObj(obj types.Object) bool {
	if isPackageGlobalVar(obj) || f.addrTakenSet[obj] || f.closureWrittenSet[obj] {
		return true
	}
	return f.isFuncLit && !f.localDefs[obj] && !f.funcSigDefs[obj] && f.enclosingMutatedObjs[obj]
}

func (f *funcFlow) isProvenDemoteEscapedObj(obj types.Object) bool {
	if isPackageGlobalVar(obj) || f.addrTakenSet[obj] || f.closureMayNilSet[obj] {
		return true
	}
	return f.isFuncLit && !f.localDefs[obj] && !f.funcSigDefs[obj] && f.enclosingMutatedObjs[obj]
}

// buildPkgAndAddrTakenKnownNilTargets precomputes the bitSets of tracked
// pointer pathIDs and the set of escaped companion bool variables whose
// underlying variable is externally reachable (package global, address-taken,
// written by a non-IIFE closure, or captured from an enclosing function where
// it is reassigned/mutated/address-taken), so real calls and goroutine/channel
// operations can clear stale knownNil facts (pkgAndAddrTakenKnownNilTargets)
// and demote proven non-nil proofs only on variables that may be written to nil
// or typed-nil (escapedProvenDemoteTargets) in O(1) while leaving read-only
// captures and guaranteed-non-nil-only closure writes intact.
func (f *funcFlow) buildPkgAndAddrTakenKnownNilTargets() {
	var knTargets, demoteTargets bitSet
	for id, obj := range f.paths.objs {
		if f.isEscapedObj(obj) {
			knTargets.set(pathID(id))
		}
		if f.isProvenDemoteEscapedObj(obj) {
			demoteTargets.set(pathID(id))
		}
	}
	f.pkgAndAddrTakenKnownNilTargets = knTargets
	f.escapedProvenDemoteTargets = demoteTargets

	var escapedBools map[types.Object]bool
	recordEscapedBool := func(obj types.Object) {
		if obj == nil || !isBoolType(obj.Type()) || !f.isEscapedObj(obj) {
			return
		}
		if escapedBools == nil {
			escapedBools = make(map[types.Object]bool)
		}
		escapedBools[obj] = true
	}
	for obj := range f.usedVars {
		recordEscapedBool(obj)
	}
	for obj := range f.addrTakenSet {
		recordEscapedBool(obj)
	}
	for obj := range f.closureWrittenSet {
		recordEscapedBool(obj)
	}
	for obj := range f.enclosingMutatedObjs {
		recordEscapedBool(obj)
	}
	f.escapedBoolObjs = escapedBools
}

func (f *funcFlow) recordFuncTypeDefs(ft *ast.FuncType) {
	if ft == nil || f.info == nil {
		return
	}
	recordFields := func(fl *ast.FieldList) {
		if fl == nil {
			return
		}
		for _, field := range fl.List {
			for _, name := range field.Names {
				if name.Name == "_" {
					continue
				}
				if obj := f.info.Defs[name]; obj != nil {
					if f.funcSigDefs == nil {
						f.funcSigDefs = make(map[types.Object]bool)
					}
					f.funcSigDefs[obj] = true
				}
			}
		}
	}
	recordFields(ft.Params)
	recordFields(ft.Results)
}

func (f *funcFlow) markSyncIIFELit(lit *ast.FuncLit) {
	if lit == nil {
		return
	}
	if f.syncIIFELits == nil {
		f.syncIIFELits = make(map[*ast.FuncLit]bool)
	}
	f.syncIIFELits[lit] = true
}

func (f *funcFlow) internNamedResultVars() {
	if f.funcType == nil || f.funcType.Results == nil || f.info == nil {
		return
	}
	for _, field := range f.funcType.Results.List {
		for _, name := range field.Names {
			if name == nil || name.Name == "_" || f.isCgoSynthetic(name) {
				continue
			}
			obj := f.info.Defs[name]
			if obj != nil && isPointerType(obj.Type()) {
				f.paths.internVar(obj)
			}
		}
	}
}

func (f *funcFlow) seedNamedResultKnownNil(ft *ast.FuncType, state *flowState) {
	if ft == nil || ft.Results == nil || f.info == nil || !state.reachable {
		return
	}
	for _, field := range ft.Results.List {
		for _, name := range field.Names {
			if name == nil || name.Name == "_" {
				continue
			}
			obj := f.info.Defs[name]
			if obj == nil || !isPointerType(obj.Type()) {
				continue
			}
			if pid, ok := f.paths.lookupVar(obj); ok {
				state.knownNil.set(pid)
			}
		}
	}
}

func (f *funcFlow) recordClosureWrittenObj(obj types.Object) {
	if obj == nil {
		return
	}
	if f.closureWrittenSet == nil {
		f.closureWrittenSet = make(map[types.Object]bool)
	}
	f.closureWrittenSet[obj] = true
}

func (f *funcFlow) recordClosureMayNilObj(obj types.Object) {
	if obj == nil {
		return
	}
	if f.closureMayNilSet == nil {
		f.closureMayNilSet = make(map[types.Object]bool)
	}
	f.closureMayNilSet[obj] = true
}

func (f *funcFlow) recordEnclosingMutatedObj(obj types.Object) {
	if obj == nil {
		return
	}
	if f.enclosingMutatedObjs == nil {
		f.enclosingMutatedObjs = make(map[types.Object]bool)
	}
	f.enclosingMutatedObjs[obj] = true
}

func (f *funcFlow) recordMutatedOrAddrTakenObj(obj types.Object) {
	if obj == nil {
		return
	}
	if f.mutatedOrAddrTakenObjs == nil {
		f.mutatedOrAddrTakenObjs = make(map[types.Object]bool)
	}
	f.mutatedOrAddrTakenObjs[obj] = true
}

func (f *funcFlow) recordAddrTakenObj(obj types.Object) {
	if obj == nil || f.addrTakenSet[obj] {
		return
	}
	f.addrTakenSet[obj] = true
	f.addrTakenObjs = append(f.addrTakenObjs, obj)
	if isPointerType(obj.Type()) || isBoolType(obj.Type()) {
		f.recordMutatedOrAddrTakenObj(obj)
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
	if isNilExpr(f.info, b.Y) {
		f.recordNilCheckIdent(unwrapPtrIdent(f.info, b.X))
	} else if isNilExpr(f.info, b.X) {
		f.recordNilCheckIdent(unwrapPtrIdent(f.info, b.Y))
	} else if unwrapPtrIdent(f.info, b.X) != nil && unwrapPtrIdent(f.info, b.Y) != nil {
		f.hasPtrCompare = true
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
			} else if tagID != nil && isPointerIdent(f.info, tagID) && unwrapPtrIdent(f.info, expr) != nil {
				f.hasPtrCompare = true
			}
		}
	}
}

func (f *funcFlow) prescanSwitchTagMutations(s *ast.SwitchStmt) {
	tagObjs := f.collectReferencedVars(s.Tag)
	if len(tagObjs) == 0 {
		return
	}
	var tagEscaped bitSet
	if !f.pkgAndAddrTakenKnownNilTargets.isEmpty() {
		for obj := range tagObjs {
			if pid, ok := f.paths.lookupVar(obj); ok && f.pkgAndAddrTakenKnownNilTargets.has(pid) {
				tagEscaped.set(pid)
			}
		}
	}
	tagMutated := false
	tagEscapedEffect := false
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
			if !tagEscaped.isEmpty() && f.exprHasCallOrRecv(expr) {
				tagEscapedEffect = true
			}
			if tagEscapedEffect {
				f.switchTagEscapedTargets[expr] = tagEscaped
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
			if v, ok := f.info.ObjectOf(x).(*types.Var); ok && !v.IsField() {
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
	if len(f.closureMutates) == 0 && len(f.closureErrorsAsWrites) == 0 && len(f.closureNonNilWrites) == 0 &&
		len(f.closureRefs) == 0 && len(f.closureRetRefs) == 0 && len(f.closureStarWrites) == 0 &&
		len(f.closureReturns) == 0 && !f.mayFlowTaint.hasClosureTaint() {
		return false
	}
	taint := f.expandInvokedTaint(f.callTaint(call, f.mayFlowTaint), f.mayFlowTaint)
	if taint.mut.isEmpty() && taint.errorsAsWrites.isEmpty() && taint.nonNilWrites.isEmpty() {
		return false
	}
	for obj := range targets {
		if id, ok := f.mutVars.lookupVar(obj); ok && (taint.mut.has(id) || taint.errorsAsWrites.has(id) || taint.nonNilWrites.has(id)) {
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
	return taint.mut.has(id) || taint.errorsAsWrites.has(id) || taint.nonNilWrites.has(id)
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
	if f.isRangeOverFunc(s) {
		f.rangeOverFuncStmts = append(f.rangeOverFuncStmts, s)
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

func (f *funcFlow) checkUse(id *ast.Ident, pos token.Pos, state *flowState, ec *evalCtx, propagate bool) {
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
	// Recovered-panic exits in direct IIFEs depend exclusively on Phase-1a
	// hard proofs (!isHardProvenNonNil) in both Phase 1a and Phase 1b so soft
	// policyTrusted/postReportNonNil coverage never suppresses a panic exit.
	if propagate && ec != nil && ec.trackPanicDerefs && !state.isHardProvenNonNil(pid) {
		ec.sawUnguardedDeref = true
	}
	if ec != nil && ec.hardOnly {
		return
	}
	covered := state.nonNil.has(pid) || state.postReportNonNil.has(pid)
	if !isFileInPackage(f.pass.Fset, f.fileIndex, pos) {
		return
	}
	if f.suppressAllNoLint {
		return
	}
	var suppressProp bool
	if f.cfg.DisableNoLint {
		suppressProp = f.noLint.hasPluginNoLintLine(f.pass.Fset, pos)
	} else if f.noLint.hasLine(f.pass.Fset, pos) {
		return
	}

	// Execution only reaches subsequent statements/blocks if a panicking
	// dereference did not panic; recording pid in postReportNonNil (never in
	// hardProvenNonNil) suppresses cascading duplicate reports across dominating
	// blocks without pruning subsequent explicit nil checks or altering Phase 1a
	// reachability. Never propagate after pointer-receiver method calls (which
	// do not panic at the call site) or on nolint-covered lines.
	if propagate && !suppressProp {
		state.postReportNonNil.set(pid)
		if ec != nil && ec.phase1Derefed != nil {
			ec.phase1Derefed.set(pid)
		}
	}
	if covered || ec == nil || !ec.emit || ec.emitter == nil {
		return
	}

	if suppressProp {
		// In plugin mode (DisableNoLint=true), emit at most one diagnostic per
		// pointer per nolint-covered logical line so expressions like
		// `_ = a.X + a.Y //nolint:nilguard` do not emit duplicate reports.
		lk := emittedLineKey{line: positionKey(f.pass.Fset, pos), obj: obj}
		if ec.emitter.emittedPluginLine[lk] {
			return
		}
		ec.emitter.emittedPluginLine[lk] = true
	}

	key := emittedKey{pos: pos, obj: obj}
	if ec.emitter.emitted[key] {
		return
	}
	ec.emitter.emitted[key] = true

	f.appendDiagnostic(ec.emitter, obj, pos, f.hasIncompleteNilCheck(obj, pid, pos, state, ec))
}

func (f *funcFlow) appendDiagnostic(emitter *diagEmitter, obj types.Object, pos token.Pos, incomplete bool) {
	category := CategoryUnguardedPointer
	message := fmt.Sprintf("pointer %q is used in this function but never nil-checked", obj.Name())
	if incomplete {
		category = CategoryIncompleteGuard
		message = fmt.Sprintf("pointer %q has a nil check that may not cover this use", obj.Name())
	}

	posn := f.pass.Fset.Position(pos)
	emitter.diags = append(emitter.diags, pendingDiagnostic{
		file:     posn.Filename,
		line:     posn.Line,
		col:      posn.Column,
		pos:      pos,
		category: category,
		message:  message,
	})
}

func (f *funcFlow) hasIncompleteNilCheck(obj types.Object, pid pathID, usePos token.Pos, state *flowState, ec *evalCtx) bool {
	if state.priorNilCheck.has(pid) {
		return true
	}
	if !f.hasNilCheck[obj] {
		return false
	}
	return f.hasReachableSameValueNilCheck(ec.curBlock, ec.curNodeIdx, usePos, obj, ec.phase1a)
}

// hasReachableSameValueNilCheck reports whether a genuine nil check on obj
// exists either forward from (curBlock, curNodeIdx) or on a sibling branch
// sharing the same value of obj with no intervening write to obj, skipping
// blocks and edges infeasible in frozen Phase 1a.
func (f *funcFlow) hasReachableSameValueNilCheck(curBlock *cfg.Block, curNodeIdx int, usePos token.Pos, obj types.Object, feas *phase1aFeasibility) bool {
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
			for i, succ := range curBlock.Succs {
				if !feas.isEdgeFeasible(curBlock, i) {
					continue
				}
				target := f.resolveEdgeTarget(curBlock, succ)
				if f.edgeRangeOverFuncWritesObj(curBlock, target, obj) {
					continue
				}
				if feas.isBlockReachable(target) {
					seeds = append(seeds, target)
				}
			}
			if f.forwardSearchNilCheck(seeds, obj, nil, feas) {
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

	seeds := f.collectSiblingForwardSeeds(curBlock, obj, feas)
	return f.forwardSearchNilCheck(seeds, obj, curBlock, feas)
}

func (f *funcFlow) hasFeasibleEdge(pred, target *cfg.Block, feas *phase1aFeasibility) bool {
	if feas == nil {
		return true
	}
	for i, succ := range pred.Succs {
		if f.resolveEdgeTarget(pred, succ) == target && feas.isEdgeFeasible(pred, i) {
			return true
		}
	}
	return false
}

func (f *funcFlow) collectSiblingForwardSeeds(curBlock *cfg.Block, obj types.Object, feas *phase1aFeasibility) []*cfg.Block {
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
			if !feas.isBlockReachable(pred) || !f.hasFeasibleEdge(pred, blk, feas) {
				continue
			}
			if f.edgeRangeOverFuncWritesObj(pred, blk, obj) {
				continue
			}
			if hasPID && f.isNaturalBackEdge(pred, blk) && f.loopReassigned[blk.Index].has(pid) {
				continue
			}
			if visited[pred.Index] {
				continue
			}
			visited[pred.Index] = true
			for i, succ := range pred.Succs {
				if !feas.isEdgeFeasible(pred, i) {
					continue
				}
				target := f.resolveEdgeTarget(pred, succ)
				if f.edgeRangeOverFuncWritesObj(pred, target, obj) {
					continue
				}
				if feas.isBlockReachable(target) {
					seeds = append(seeds, target)
				}
			}
			if !f.blockWritesObj(pred, obj) {
				queue = append(queue, pred)
			}
		}
	}
	return seeds
}

func (f *funcFlow) forwardSearchNilCheck(seeds []*cfg.Block, obj types.Object, skip *cfg.Block, feas *phase1aFeasibility) bool {
	if len(seeds) == 0 {
		return false
	}
	visited := make(map[*cfg.Block]bool, len(seeds))
	if skip != nil {
		visited[skip] = true
	}
	queue := make([]*cfg.Block, 0, len(seeds))
	for _, s := range seeds {
		if s != nil && !visited[s] && feas.isBlockReachable(s) {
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
		for i, succ := range blk.Succs {
			if !feas.isEdgeFeasible(blk, i) {
				continue
			}
			target := f.resolveEdgeTarget(blk, succ)
			if f.edgeRangeOverFuncWritesObj(blk, target, obj) {
				continue
			}
			if !visited[target] && feas.isBlockReachable(target) {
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

func (f *funcFlow) edgeRangeOverFuncWritesObj(src, dst *cfg.Block, obj types.Object) bool {
	for _, rs := range f.exitedRangeOverFuncs(src, dst) {
		if f.exprTaintMutatesObj(rs.X, obj) {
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
