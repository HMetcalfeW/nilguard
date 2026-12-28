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
func (f *funcFlow) cond(expr ast.Expr, in flowState, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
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
		return f.cond(e.X, in, emit, recorded)

	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			t, fl := f.cond(e.X, in, emit, recorded)
			return fl, t
		}
		return f.condFallback(e, in, emit, recorded)

	case *ast.BinaryExpr:
		return f.condBinary(e, in, emit, recorded)

	case *ast.Ident:
		return f.condIdent(e, in)

	case *ast.CallExpr:
		return f.condCall(e, in, emit, recorded)

	default:
		return f.condFallback(expr, in, emit, recorded)
	}
}

func (f *funcFlow) condFallback(expr ast.Expr, in flowState, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
	next := in.clone()
	f.evalExpr(expr, &next, emit, recorded)
	return next, next.clone()
}

func (f *funcFlow) condBinary(e *ast.BinaryExpr, in flowState, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
	switch e.Op {
	case token.LAND:
		tA, fA := f.cond(e.X, in, emit, recorded)
		tB, fB := f.cond(e.Y, tA, emit, recorded)
		return tB, meetFlowState(fA, fB)

	case token.LOR:
		tA, fA := f.cond(e.X, in, emit, recorded)
		tB, fB := f.cond(e.Y, fA, emit, recorded)
		return meetFlowState(tA, tB), fB

	case token.EQL, token.NEQ:
		if val, isBool := boolConstVal(f.info, e.Y); isBool {
			return f.condBoolConst(e.X, e.Op, val, in, emit, recorded)
		}
		if val, isBool := boolConstVal(f.info, e.X); isBool {
			return f.condBoolConst(e.Y, e.Op, val, in, emit, recorded)
		}
		base := in.clone()
		f.evalExpr(e.X, &base, emit, recorded)
		f.evalExpr(e.Y, &base, emit, recorded)
		return f.condEq(e.X, e.Y, e.Op, base)

	default:
		return f.condFallback(e, in, emit, recorded)
	}
}

func (f *funcFlow) condBoolConst(expr ast.Expr, op token.Token, val bool, in flowState, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
	t, fl := f.cond(expr, in, emit, recorded)
	if (op == token.EQL && !val) || (op == token.NEQ && val) {
		return fl, t
	}
	return t, fl
}

// condEq computes branch refinements for `lhs == rhs` or `lhs != rhs` without
// re-evaluating dereferences in lhs/rhs (callers evaluate them once).
func (f *funcFlow) condEq(lhs, rhs ast.Expr, op token.Token, in flowState) (flowState, flowState) {
	whenTrue, whenFalse := in.clone(), in.clone()

	if id := nilCompareIdent(f.info, lhs); id != nil && isNilForCompare(f.info, id, rhs) {
		f.applyNilCompare(id, op, &whenTrue, &whenFalse)
		return whenTrue, whenFalse
	}
	if id := nilCompareIdent(f.info, rhs); id != nil && isNilForCompare(f.info, id, lhs) {
		f.applyNilCompare(id, op, &whenTrue, &whenFalse)
		return whenTrue, whenFalse
	}

	if val, isBool := boolConstVal(f.info, rhs); isBool {
		if f.exprHasDirectIIFE(lhs) {
			return whenTrue, whenFalse
		}
		return f.condBoolConst(lhs, op, val, in, false, nil)
	}
	if val, isBool := boolConstVal(f.info, lhs); isBool {
		if f.exprHasDirectIIFE(rhs) {
			return whenTrue, whenFalse
		}
		return f.condBoolConst(rhs, op, val, in, false, nil)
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
			if !f.suppressPriorNilCheck {
				whenTrue.priorNilCheck.set(pid)
				whenFalse.priorNilCheck.set(pid)
			}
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

func (f *funcFlow) condCall(call *ast.CallExpr, in flowState, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
	kind, targetArg := classifyTestifyCall(f.info, call)
	switch kind {
	case testifyAssertTrue:
		return f.evalTestifyBoolCall(call, targetArg, in, emit, recorded)
	case testifyAssertFalse:
		whenTrue, whenFalse := f.evalTestifyBoolCall(call, targetArg, in, emit, recorded)
		return whenFalse, whenTrue
	}

	base := in.clone()
	f.evalExpr(call, &base, emit, recorded)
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
				if !f.suppressPriorNilCheck {
					whenTrue.priorNilCheck.set(pid)
					whenFalse.priorNilCheck.set(pid)
				}
				whenTrue.setProvenNonNil(pid)
				whenFalse.revokeAndMarkKnownNil(pid)
			}
		}
	case testifyAssertNil:
		if id := baseIdentOf(targetArg); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil {
				if isPointerIdent(f.info, id) {
					if pid, ok := f.paths.lookupVar(obj); ok {
						if !f.suppressPriorNilCheck {
							whenTrue.priorNilCheck.set(pid)
							whenFalse.priorNilCheck.set(pid)
						}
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

// evalExpr evaluates expr in Go's left-to-right order, mutating state directly
// to commit pointer dereference checks, post-deref proven non-nil facts, prior
// nil comparisons, and real-call side effects (IIFEs, receiver tainting, addr
// and closure kills) exactly once. Short-circuit && and || delegate to cond
// and adopt the joined post-state directly.
func (f *funcFlow) evalExpr(expr ast.Expr, state *flowState, emit bool, recorded map[types.Object]bool) {
	if expr == nil || !state.reachable {
		return
	}
	if tv, ok := f.info.Types[expr]; ok && tv.IsType() {
		return
	}

	switch e := expr.(type) {
	case *ast.FuncLit:
		if f.inCgoFile && isCgoSynthesizedFuncLit(e) {
			f.evalCgoFuncLit(e, state, emit, recorded)
			return
		}
		// Nested function literals are analyzed independently by run().
		return

	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			pre := state.clone()
			rec := recorded
			var localMut map[types.Object]bool
			if !pre.policyTrusted.isEmpty() {
				localMut = make(map[types.Object]bool)
				rec = localMut
			}
			t, fl := f.cond(e, *state, emit, rec)
			if recorded != nil && localMut != nil {
				for obj := range localMut {
					recorded[obj] = true
				}
			}
			*state = meetFlowState(t, fl)
			if localMut != nil {
				f.restoreUnmutatedPolicyTrusted(pre, state, localMut)
			}
			return
		}
		f.evalExpr(e.X, state, emit, recorded)
		f.evalExpr(e.Y, state, emit, recorded)
		if state.reachable && (e.Op == token.EQL || e.Op == token.NEQ) {
			f.recordPriorNilCompare(e.X, e.Y, state)
		}

	case *ast.StarExpr:
		f.evalDeref(e.X, e.Pos(), state, emit, true, recorded)

	case *ast.SelectorExpr:
		// Direct pointer-receiver method values (e.g. f := p.Method or
		// mux.HandleFunc("/", s.Handle)) capture the pointer without
		// dereferencing it at creation; evaluate e.X only for inner derefs.
		if isDirectPtrMethodVal(f.info, e) {
			f.evalExpr(e.X, state, emit, recorded)
			return
		}
		f.evalDeref(e.X, e.Pos(), state, emit, true, recorded)

	case *ast.CallExpr:
		f.evalCallExpr(e, state, emit, recorded, true)

	default:
		f.evalSubExprs(expr, state, emit, recorded)
	}
}

func (f *funcFlow) evalCallCallee(e *ast.CallExpr, state *flowState, emit bool, recorded map[types.Object]bool) {
	if selExpr, ok := unwrapParen(e.Fun).(*ast.SelectorExpr); ok && isDirectPtrMethodVal(f.info, selExpr) {
		// Direct pointer-receiver method calls do not panic at the call
		// site on a nil receiver, so check the receiver without
		// propagating post-report nonNil to subsequent dereferences.
		f.evalDeref(selExpr.X, selExpr.Pos(), state, emit, false, recorded)
		return
	}
	f.evalExpr(e.Fun, state, emit, recorded)
}

func (f *funcFlow) evalCallExpr(e *ast.CallExpr, state *flowState, emit bool, recorded map[types.Object]bool, runCall bool) {
	if e == nil || !state.reachable || isUnsafeNoEvalCall(f.info, e) {
		return
	}
	f.evalCallCallee(e, state, emit, recorded)
	for _, arg := range e.Args {
		if !state.reachable {
			return
		}
		f.evalExpr(arg, state, emit, recorded)
	}
	if runCall && state.reachable {
		f.applySingleCallSideEffects(e, state, recorded)
	}
}

func (f *funcFlow) evalDeref(base ast.Expr, pos token.Pos, state *flowState, emit, propagate bool, recorded map[types.Object]bool) {
	if id := unwrapPtrIdent(f.info, base); id != nil {
		f.checkUse(id, pos, state, emit, propagate)
		return
	}
	f.evalExpr(base, state, emit, recorded)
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
	if f.suppressPriorNilCheck {
		return
	}
	var id *ast.Ident
	if isNilExpr(f.info, rhs) {
		id = unwrapPtrIdent(f.info, lhs)
	} else if isNilExpr(f.info, lhs) {
		id = unwrapPtrIdent(f.info, rhs)
	}
	if id == nil {
		return
	}
	if pid, ok := f.paths.lookupVar(f.info.ObjectOf(id)); ok {
		state.priorNilCheck.set(pid)
	}
}

func (f *funcFlow) evalSubExprs(expr ast.Expr, state *flowState, emit bool, recorded map[types.Object]bool) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		f.evalExpr(e.X, state, emit, recorded)

	case *ast.ParenExpr:
		f.evalExpr(e.X, state, emit, recorded)

	case *ast.IndexExpr:
		f.evalExpr(e.X, state, emit, recorded)
		f.evalExpr(e.Index, state, emit, recorded)

	case *ast.IndexListExpr:
		f.evalExpr(e.X, state, emit, recorded)
		f.evalExprSeq(e.Indices, state, emit, recorded)

	case *ast.SliceExpr:
		f.evalExpr(e.X, state, emit, recorded)
		f.evalExpr(e.Low, state, emit, recorded)
		f.evalExpr(e.High, state, emit, recorded)
		f.evalExpr(e.Max, state, emit, recorded)

	case *ast.TypeAssertExpr:
		f.evalExpr(e.X, state, emit, recorded)

	case *ast.CompositeLit:
		f.evalExprSeq(e.Elts, state, emit, recorded)

	case *ast.KeyValueExpr:
		f.evalExpr(e.Key, state, emit, recorded)
		f.evalExpr(e.Value, state, emit, recorded)
	}
}

// evalExprSeq evaluates exprs left-to-right on state, stopping early if any
// expression makes the continuation unreachable.
func (f *funcFlow) evalExprSeq(exprs []ast.Expr, state *flowState, emit bool, recorded map[types.Object]bool) {
	for _, expr := range exprs {
		if !state.reachable {
			return
		}
		f.evalExpr(expr, state, emit, recorded)
	}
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

func (f *funcFlow) exprHasDirectIIFE(expr ast.Expr) bool {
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
			if lit, ok := unwrapParen(x.Fun).(*ast.FuncLit); ok && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) {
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
