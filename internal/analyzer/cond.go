package analyzer

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// cond evaluates a boolean expression recursively under in and returns the
// refined abstract states for the true and false outcomes.
//
// It handles parentheses, logical negation (!), short-circuit && and ||,
// nil comparisons, ok-linked boolean identifiers, errors.As(err, &target),
// and testify assert.NotNil* / assert.NoError* calls.
func (f *funcFlow) cond(expr ast.Expr, in flowState, emit bool) (flowState, flowState) {
	if !in.reachable || expr == nil {
		return in, in
	}
	if val, ok := boolConstVal(f.info, expr); ok {
		if val {
			return in.clone(), flowState{}
		}
		return flowState{}, in.clone()
	}

	switch e := expr.(type) {
	case *ast.ParenExpr:
		return f.cond(e.X, in, emit)

	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			t, fl := f.cond(e.X, in, emit)
			return fl, t
		}
		return f.condFallback(e, in, emit)

	case *ast.BinaryExpr:
		return f.condBinary(e, in, emit)

	case *ast.Ident:
		return f.condIdent(e, in)

	case *ast.CallExpr:
		return f.condCall(e, in, emit)

	default:
		return f.condFallback(expr, in, emit)
	}
}

func (f *funcFlow) condFallback(expr ast.Expr, in flowState, emit bool) (flowState, flowState) {
	next := in.clone()
	f.evalExpr(expr, &next, emit)
	f.killExprSideEffects(expr, &next, nil)
	return next, next.clone()
}

func (f *funcFlow) condBinary(e *ast.BinaryExpr, in flowState, emit bool) (flowState, flowState) {
	switch e.Op {
	case token.LAND:
		tA, fA := f.cond(e.X, in, emit)
		tB, fB := f.cond(e.Y, tA, emit)
		return tB, meetFlowState(fA, fB)

	case token.LOR:
		tA, fA := f.cond(e.X, in, emit)
		tB, fB := f.cond(e.Y, fA, emit)
		return meetFlowState(tA, tB), fB

	case token.EQL, token.NEQ:
		if val, isBool := boolConstVal(f.info, e.Y); isBool {
			return f.condBoolConst(e.X, e.Op, val, in, emit)
		}
		if val, isBool := boolConstVal(f.info, e.X); isBool {
			return f.condBoolConst(e.Y, e.Op, val, in, emit)
		}
		base := in.clone()
		f.evalExpr(e.X, &base, emit)
		f.killExprSideEffects(e.X, &base, nil)
		f.evalExpr(e.Y, &base, emit)
		f.killExprSideEffects(e.Y, &base, nil)
		return f.condEq(e.X, e.Y, e.Op, base)

	default:
		return f.condFallback(e, in, emit)
	}
}

func (f *funcFlow) condBoolConst(expr ast.Expr, op token.Token, val bool, in flowState, emit bool) (flowState, flowState) {
	t, fl := f.cond(expr, in, emit)
	if (op == token.EQL && !val) || (op == token.NEQ && val) {
		return fl, t
	}
	return t, fl
}

// condEq computes branch refinements for `lhs == rhs` or `lhs != rhs` without
// re-evaluating dereferences in lhs/rhs (callers evaluate them once).
func (f *funcFlow) condEq(lhs, rhs ast.Expr, op token.Token, in flowState) (flowState, flowState) {
	whenTrue, whenFalse := in.clone(), in.clone()

	if isNil(f.info, rhs) {
		if id := nilCompareIdent(f.info, lhs); id != nil {
			f.applyNilCompare(id, op, &whenTrue, &whenFalse)
		}
		return whenTrue, whenFalse
	}
	if isNil(f.info, lhs) {
		if id := nilCompareIdent(f.info, rhs); id != nil {
			f.applyNilCompare(id, op, &whenTrue, &whenFalse)
		}
		return whenTrue, whenFalse
	}

	if val, isBool := boolConstVal(f.info, rhs); isBool {
		return f.condBoolConst(lhs, op, val, in, false)
	}
	if val, isBool := boolConstVal(f.info, lhs); isBool {
		return f.condBoolConst(rhs, op, val, in, false)
	}

	if op == token.EQL {
		f.applyPtrEq(lhs, rhs, in, &whenTrue)
	} else {
		f.applyPtrEq(lhs, rhs, in, &whenFalse)
	}
	return whenTrue, whenFalse
}

func (f *funcFlow) applyNilCompare(id *ast.Ident, op token.Token, whenTrue, whenFalse *flowState) {
	obj, ok := f.info.ObjectOf(id).(*types.Var)
	if !ok {
		return
	}
	if isPointerIdent(f.info, id) {
		if pid, found := f.paths.lookupVar(obj); found {
			whenTrue.priorNilCheck.set(pid)
			whenFalse.priorNilCheck.set(pid)
			if op == token.NEQ {
				whenTrue.setProvenNonNil(pid)
				whenFalse.revokeAndMarkKnownNil(pid)
			} else {
				whenFalse.setProvenNonNil(pid)
				whenTrue.revokeAndMarkKnownNil(pid)
			}
		}
	}
	// Promote linked pointers on the branch where err == nil.
	if op == token.NEQ {
		whenFalse.promoteErrLink(obj)
	} else {
		whenTrue.promoteErrLink(obj)
	}
}

func (f *funcFlow) applyPtrEq(lhs, rhs ast.Expr, in flowState, whenTrue *flowState) {
	lhsID, rhsID := unwrapPtrIdent(f.info, lhs), unwrapPtrIdent(f.info, rhs)
	if lhsID == nil || rhsID == nil {
		return
	}
	lhsPID, okL := f.paths.lookupVar(f.info.ObjectOf(lhsID))
	rhsPID, okR := f.paths.lookupVar(f.info.ObjectOf(rhsID))
	if !okL || !okR {
		return
	}
	if in.nonNil.has(rhsPID) {
		if in.policyTrusted.has(rhsPID) {
			whenTrue.setPolicyTrustedNonNil(lhsPID)
		} else {
			whenTrue.setProvenNonNil(lhsPID)
		}
	} else if in.knownNil.has(rhsPID) {
		whenTrue.revokeAndMarkKnownNil(lhsPID)
	}
	if in.nonNil.has(lhsPID) {
		if in.policyTrusted.has(lhsPID) {
			whenTrue.setPolicyTrustedNonNil(rhsPID)
		} else {
			whenTrue.setProvenNonNil(rhsPID)
		}
	} else if in.knownNil.has(lhsPID) {
		whenTrue.revokeAndMarkKnownNil(rhsPID)
	}
}

// nilCompareIdent extracts the variable identifier compared against nil.
// It matches direct variable identifiers (including error/ok variables) and
// pointer-preserving conversions (e.g. (*S)(p), unsafe.Pointer(p)), while
// rejecting interface conversions such as error(e) or any(p).
func nilCompareIdent(info *types.Info, expr ast.Expr) *ast.Ident {
	if id := baseIdentOf(expr); id != nil {
		return id
	}
	return unwrapPtrIdent(info, expr)
}

func (f *funcFlow) condIdent(id *ast.Ident, in flowState) (flowState, flowState) {
	whenTrue, whenFalse := in.clone(), in.clone()
	if obj := f.info.ObjectOf(id); obj != nil {
		whenTrue.applyNilLinks(whenTrue.trueNilLinks, obj)
		whenTrue.promoteOkLink(obj)
		whenFalse.applyNilLinks(whenFalse.falseNilLinks, obj)
		whenFalse.promoteFalseOkLink(obj)
	}
	return whenTrue, whenFalse
}

func (f *funcFlow) condCall(call *ast.CallExpr, in flowState, emit bool) (flowState, flowState) {
	base := in.clone()
	f.evalExpr(call, &base, emit)

	kind, targetArg := classifyTestifyCall(f.info, call)
	switch kind {
	case testifyAssertTrue:
		return f.applyTestifyBoolCond(call, targetArg, base)
	case testifyAssertFalse:
		whenTrue, whenFalse := f.applyTestifyBoolCond(call, targetArg, base)
		return whenFalse, whenTrue
	}

	f.killExprSideEffects(call, &base, nil)
	whenTrue, whenFalse := base, base.clone()

	if targetID := errorsAsTarget(f.info, call); targetID != nil {
		if pid, ok := f.paths.lookupVar(f.info.ObjectOf(targetID)); ok {
			whenTrue.setPolicyTrustedNonNil(pid)
		}
		return whenTrue, whenFalse
	}

	switch kind {
	case testifyAssertNotNil:
		if id := baseIdentOf(targetArg); id != nil && isPointerIdent(f.info, id) {
			if pid, ok := f.paths.lookupVar(f.info.ObjectOf(id)); ok {
				whenTrue.priorNilCheck.set(pid)
				whenFalse.priorNilCheck.set(pid)
				whenTrue.setProvenNonNil(pid)
				whenFalse.revokeAndMarkKnownNil(pid)
			}
		}
	case testifyAssertNil:
		if id := baseIdentOf(targetArg); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil {
				if isPointerIdent(f.info, id) {
					if pid, ok := f.paths.lookupVar(obj); ok {
						whenTrue.priorNilCheck.set(pid)
						whenFalse.priorNilCheck.set(pid)
						whenFalse.setProvenNonNil(pid)
						whenTrue.revokeAndMarkKnownNil(pid)
					}
				}
				whenTrue.promoteErrLink(obj)
			}
		}
	case testifyAssertNoError:
		if id := baseIdentOf(targetArg); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil {
				whenTrue.promoteErrLink(obj)
			}
		}
	}
	return whenTrue, whenFalse
}

// evalExpr checks pointer dereferences inside expr under state, delegating
// short-circuit && and || subexpressions to cond so expressions like
// `return p != nil && p.X > 0` observe the refined state on the RHS.
func (f *funcFlow) evalExpr(expr ast.Expr, state *flowState, emit bool) {
	if expr == nil || !state.reachable {
		return
	}
	if tv, ok := f.info.Types[expr]; ok && tv.IsType() {
		return
	}

	switch e := expr.(type) {
	case *ast.FuncLit:
		if f.inCgoFile && isCgoSynthesizedFuncLit(e) {
			f.evalCgoFuncLit(e, state, emit)
			return
		}
		// Nested function literals are analyzed independently by run().
		return

	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			t, fl := f.cond(e, *state, emit)
			merged := meetFlowState(t, fl)
			state.mergeEvaluatedNonNil(merged)
			return
		}
		f.evalExprSeq([]ast.Expr{e.X, e.Y}, state, emit)
		if e.Op == token.EQL || e.Op == token.NEQ {
			f.recordPriorNilCompare(e.X, e.Y, state)
		}

	case *ast.StarExpr:
		f.evalDeref(e.X, e.Pos(), state, emit, true)

	case *ast.SelectorExpr:
		// Direct pointer-receiver method values (e.g. f := p.Method or
		// mux.HandleFunc("/", s.Handle)) capture the pointer without
		// dereferencing it at creation; evaluate e.X only for inner derefs.
		if isDirectPtrMethodVal(f.info, e) {
			f.evalExpr(e.X, state, emit)
			return
		}
		f.evalDeref(e.X, e.Pos(), state, emit, true)

	case *ast.CallExpr:
		if isUnsafeNoEvalCall(f.info, e) {
			return
		}
		cur := state
		if selExpr, ok := unwrapParen(e.Fun).(*ast.SelectorExpr); ok && isDirectPtrMethodVal(f.info, selExpr) {
			// Direct pointer-receiver method calls do not panic at the call
			// site on a nil receiver, so check the receiver without
			// propagating post-report nonNil to subsequent dereferences.
			f.evalDeref(selExpr.X, selExpr.Pos(), cur, emit, false)
		} else {
			f.evalExpr(e.Fun, cur, emit)
		}
		if hasNonTrivialExpr(e.Args) && f.exprHasRealCall(e.Fun) {
			cloned := state.clone()
			cur = &cloned
			f.killExprSideEffects(e.Fun, cur, nil)
		}
		for i, arg := range e.Args {
			if !cur.reachable {
				break
			}
			f.evalExpr(arg, cur, emit)
			if hasNonTrivialExpr(e.Args[i+1:]) && f.exprHasRealCall(arg) {
				if cur == state {
					cloned := state.clone()
					cur = &cloned
				}
				f.killExprSideEffects(arg, cur, nil)
			}
		}
		if cur != state {
			state.priorNilCheck.union(cur.priorNilCheck)
		}

	default:
		f.evalSubExprs(expr, state, emit)
	}
}

func (f *funcFlow) evalDeref(base ast.Expr, pos token.Pos, state *flowState, emit, propagate bool) {
	if id := unwrapPtrIdent(f.info, base); id != nil {
		f.checkUse(id, pos, state, emit, propagate)
		return
	}
	f.evalExpr(base, state, emit)
}

// isDirectPtrMethodVal reports whether selExpr selects a direct (non-promoted)
// pointer-receiver method value on a receiver expression. In Go, creating such
// a method value does not dereference the receiver, and calling it passes nil
// without panicking at the call site itself.
func isDirectPtrMethodVal(info *types.Info, selExpr *ast.SelectorExpr) bool {
	if info == nil || selExpr == nil {
		return false
	}
	sel := info.Selections[selExpr]
	if sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 {
		return false
	}
	fn, ok := sel.Obj().(*types.Func)
	if !ok {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return false
	}
	return isPointerType(sig.Recv().Type())
}

func (f *funcFlow) recordPriorNilCompare(lhs, rhs ast.Expr, state *flowState) {
	var id *ast.Ident
	if isNil(f.info, rhs) {
		id = unwrapPtrIdent(f.info, lhs)
	} else if isNil(f.info, lhs) {
		id = unwrapPtrIdent(f.info, rhs)
	}
	if id == nil {
		return
	}
	if pid, ok := f.paths.lookupVar(f.info.ObjectOf(id)); ok {
		state.priorNilCheck.set(pid)
	}
}

func (f *funcFlow) evalSubExprs(expr ast.Expr, state *flowState, emit bool) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		f.evalExpr(e.X, state, emit)

	case *ast.ParenExpr:
		f.evalExpr(e.X, state, emit)

	case *ast.IndexExpr:
		f.evalExprSeq([]ast.Expr{e.X, e.Index}, state, emit)

	case *ast.IndexListExpr:
		exprs := make([]ast.Expr, 0, 1+len(e.Indices))
		exprs = append(exprs, e.X)
		exprs = append(exprs, e.Indices...)
		f.evalExprSeq(exprs, state, emit)

	case *ast.SliceExpr:
		f.evalExprSeq([]ast.Expr{e.X, e.Low, e.High, e.Max}, state, emit)

	case *ast.TypeAssertExpr:
		f.evalExpr(e.X, state, emit)

	case *ast.CompositeLit:
		f.evalExprSeq(e.Elts, state, emit)

	case *ast.KeyValueExpr:
		f.evalExprSeq([]ast.Expr{e.Key, e.Value}, state, emit)
	}
}

// evalExprSeq evaluates exprs left-to-right, applying call side effects onto a
// lazy local copy whenever an expression contains a real call followed by a
// non-trivial expression so later operands observe kills from earlier calls
// without double-executing side effects on the caller's state.
func (f *funcFlow) evalExprSeq(exprs []ast.Expr, state *flowState, emit bool) {
	f.evalExprSeqTwo(exprs, nil, state, emit)
}

func (f *funcFlow) evalExprSeqTwo(first, second []ast.Expr, state *flowState, emit bool) {
	cur := state
	secondNonTrivial := hasNonTrivialExpr(second)
	step := func(expr ast.Expr, moreNonTrivial bool) {
		if expr == nil || !cur.reachable {
			return
		}
		f.evalExpr(expr, cur, emit)
		if moreNonTrivial && f.exprHasRealCall(expr) {
			if cur == state {
				cloned := state.clone()
				cur = &cloned
			}
			f.killExprSideEffects(expr, cur, nil)
		}
	}
	for i, expr := range first {
		if !cur.reachable {
			break
		}
		step(expr, secondNonTrivial || hasNonTrivialExpr(first[i+1:]))
	}
	for i, expr := range second {
		if !cur.reachable {
			break
		}
		step(expr, hasNonTrivialExpr(second[i+1:]))
	}
	if cur != state {
		state.priorNilCheck.union(cur.priorNilCheck)
	}
}

func hasNonTrivialExpr(exprs []ast.Expr) bool {
	for _, expr := range exprs {
		if expr == nil {
			continue
		}
		switch unwrapParen(expr).(type) {
		case *ast.Ident, *ast.BasicLit:
		default:
			return true
		}
	}
	return false
}

func (f *funcFlow) anyExprHasRealCall(exprs []ast.Expr) bool {
	for _, expr := range exprs {
		if f.exprHasRealCall(expr) {
			return true
		}
	}
	return false
}

func (f *funcFlow) exprHasRealCall(expr ast.Expr) bool {
	if expr == nil {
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
			if isRealCall(f.info, x) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

// boolConstVal reports whether expr is a boolean literal expression composed
// solely of predeclared true/false identifiers, parentheses, and boolean
// operators (!, &&, ||, ==, !=), returning its constant value. Named constants
// and non-boolean constant comparisons (e.g. `runtime.GOOS == "windows"` or
// `const debug = false`) deliberately return false so build- or config-gated
// branches are still analyzed rather than pruned.
func boolConstVal(info *types.Info, expr ast.Expr) (bool, bool) {
	if info == nil || expr == nil {
		return false, false
	}
	expr = unwrapParen(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		c, ok := info.ObjectOf(e).(*types.Const)
		if !ok || c.Pkg() != nil {
			return false, false
		}
		if c.Val() == nil || c.Val().Kind() != constant.Bool {
			return false, false
		}
		return constant.BoolVal(c.Val()), true
	case *ast.UnaryExpr:
		if e.Op != token.NOT {
			return false, false
		}
		v, ok := boolConstVal(info, e.X)
		if !ok {
			return false, false
		}
		return !v, true
	case *ast.BinaryExpr:
		lv, lok := boolConstVal(info, e.X)
		if !lok {
			return false, false
		}
		rv, rok := boolConstVal(info, e.Y)
		if !rok {
			return false, false
		}
		switch e.Op {
		case token.LAND:
			return lv && rv, true
		case token.LOR:
			return lv || rv, true
		case token.EQL:
			return lv == rv, true
		case token.NEQ:
			return lv != rv, true
		default:
			return false, false
		}
	default:
		return false, false
	}
}

func unwrapParen(expr ast.Expr) ast.Expr {
	for {
		p, ok := expr.(*ast.ParenExpr)
		if !ok {
			return expr
		}
		expr = p.X
	}
}
