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
		tB, fB := f.condShortCircuitRHS(e.Y, tA, fA.reachable, emit, recorded)
		return tB, meetFlowState(fA, fB)

	case token.LOR:
		tA, fA := f.cond(e.X, in, emit, recorded)
		tB, fB := f.condShortCircuitRHS(e.Y, fA, tA.reachable, emit, recorded)
		return meetFlowState(tA, tB), fB

	case token.EQL, token.NEQ:
		if val, isBool := boolConstVal(f.info, e.Y); isBool {
			return f.condBoolConst(e.X, e.Op, val, in, emit, recorded)
		}
		if val, isBool := boolConstVal(f.info, e.X); isBool {
			return f.condBoolConst(e.Y, e.Op, val, in, emit, recorded)
		}
		base := in.clone()
		f.evalUnsequencedExprs([]ast.Expr{e.X, e.Y}, &base, emit, recorded)
		return f.condEq(e.X, e.Y, e.Op, base)

	default:
		return f.condFallback(e, in, emit, recorded)
	}
}

// condShortCircuitRHS evaluates the conditionally-executed RHS of && or ||.
// When shortCircuitReachable is true, the RHS is skipped along the short-circuit
// branch, so its dereferences must not leak into phase1Derefed (which tracks
// must-dereferenced pointers for Phase-2 deduplication).
func (f *funcFlow) condShortCircuitRHS(rhs ast.Expr, rhsIn flowState, shortCircuitReachable, emit bool, recorded map[types.Object]bool) (flowState, flowState) {
	if f.phase1Derefed == nil {
		return f.cond(rhs, rhsIn, emit, recorded)
	}
	origDerefed := f.phase1Derefed
	rhsDerefed := origDerefed.clone()
	f.phase1Derefed = &rhsDerefed
	tB, fB := f.cond(rhs, rhsIn, emit, recorded)
	f.phase1Derefed = origDerefed
	if !shortCircuitReachable && (tB.reachable || fB.reachable) {
		origDerefed.union(rhsDerefed)
	}
	return tB, fB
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
		prevRecord := f.recordPhaseADiags
		f.recordPhaseADiags = false
		t, fl := f.condBoolConst(lhs, op, val, in, false, nil)
		f.recordPhaseADiags = prevRecord
		return t, fl
	}
	if val, isBool := boolConstVal(f.info, lhs); isBool {
		if f.exprHasDirectIIFE(rhs) {
			return whenTrue, whenFalse
		}
		prevRecord := f.recordPhaseADiags
		f.recordPhaseADiags = false
		t, fl := f.condBoolConst(rhs, op, val, in, false, nil)
		f.recordPhaseADiags = prevRecord
		return t, fl
	}

	if op == token.EQL {
		f.applyPtrEq(lhs, rhs, in, &whenTrue, &whenFalse)
	} else {
		f.applyPtrEq(lhs, rhs, in, &whenFalse, &whenTrue)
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

func (f *funcFlow) applyPtrEq(lhs, rhs ast.Expr, in flowState, whenEq, whenNeq *flowState) {
	lhsID, rhsID := unwrapPtrIdent(f.info, lhs), unwrapPtrIdent(f.info, rhs)
	if lhsID == nil || rhsID == nil {
		return
	}
	lhsPID, okL := f.paths.lookupVar(f.info.ObjectOf(lhsID))
	rhsPID, okR := f.paths.lookupVar(f.info.ObjectOf(rhsID))
	if !okL || !okR || lhsPID == rhsPID {
		return
	}
	if in.nonNil.has(rhsPID) {
		if in.policyTrusted.has(rhsPID) {
			whenEq.setPolicyTrustedNonNil(lhsPID)
		} else {
			whenEq.setProvenNonNil(lhsPID)
		}
	} else if in.knownNil.has(rhsPID) {
		whenEq.revokeAndMarkKnownNil(lhsPID)
		whenNeq.setProvenNonNil(lhsPID)
	}
	if in.nonNil.has(lhsPID) {
		if in.policyTrusted.has(lhsPID) {
			whenEq.setPolicyTrustedNonNil(rhsPID)
		} else {
			whenEq.setProvenNonNil(rhsPID)
		}
	} else if in.knownNil.has(lhsPID) {
		whenEq.revokeAndMarkKnownNil(rhsPID)
		whenNeq.setProvenNonNil(rhsPID)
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
	case testifyAssertNotNil, testifyAssertNil, testifyAssertNoError:
		return f.evalTestifyValueCall(call, kind, targetArg, in, emit, recorded)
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
	return whenTrue, whenFalse
}

// evalExpr evaluates expr following Go's evaluation order: calls, channel
// receives, and short-circuit &&/|| are sequenced left-to-right, while plain
// operand dereferences within an unsequenced operand list observe kills from
// sibling calls before being checked. Each call/IIFE side effect is committed
// once directly on state.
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
		f.evalUnsequencedExprs([]ast.Expr{e.X, e.Y}, state, emit, recorded)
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

func (f *funcFlow) evalCallCalleeRemaining(e *ast.CallExpr, state *flowState, emit bool, recorded map[types.Object]bool) {
	if selExpr, ok := unwrapParen(e.Fun).(*ast.SelectorExpr); ok && isDirectPtrMethodVal(f.info, selExpr) {
		f.evalDerefRemaining(selExpr.X, selExpr.Pos(), state, emit, false, recorded)
		return
	}
	f.evalRemainingOps(e.Fun, state, emit, recorded)
}

func (f *funcFlow) evalCallCalleeAndArgs(e *ast.CallExpr, args []ast.Expr, state *flowState, emit bool, recorded map[types.Object]bool) phasedArgMask {
	if e == nil || !state.reachable {
		return phasedArgMask{}
	}
	if !f.exprHasCallOrRecv(e.Fun) && !f.anyExprHasCallOrRecv(args) {
		f.evalCallCallee(e, state, emit, recorded)
		for _, arg := range args {
			if !state.reachable {
				return phasedArgMask{}
			}
			f.evalExpr(arg, state, emit, recorded)
		}
		return phasedArgMask{}
	}
	all := make([]ast.Expr, 0, 1+len(args))
	all = append(all, e.Fun)
	all = append(all, args...)
	return f.evalPhasedExprs(all, e, state, emit, recorded)
}

func (f *funcFlow) evalCallExpr(e *ast.CallExpr, state *flowState, emit bool, recorded map[types.Object]bool, runCall bool) {
	if e == nil || !state.reachable || isUnsafeNoEvalCall(f.info, e) {
		return
	}
	argMask := f.evalCallCalleeAndArgs(e, e.Args, state, emit, recorded)
	if runCall && state.reachable {
		f.applySingleCallSideEffects(e, state, argMask, recorded)
	}
}

func (f *funcFlow) evalDeref(base ast.Expr, pos token.Pos, state *flowState, emit, propagate bool, recorded map[types.Object]bool) {
	if id := unwrapPtrIdent(f.info, base); id != nil {
		f.checkUse(id, pos, state, emit, propagate)
		return
	}
	f.evalExpr(base, state, emit, recorded)
}

func (f *funcFlow) evalDerefRemaining(base ast.Expr, pos token.Pos, state *flowState, emit, propagate bool, recorded map[types.Object]bool) {
	if id := unwrapPtrIdent(f.info, base); id != nil {
		f.checkUse(id, pos, state, emit, propagate)
		return
	}
	f.evalRemainingOps(base, state, emit, recorded)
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
		if e.Op == token.ARROW {
			f.clearEscapedKnownNil(state)
		}

	case *ast.ParenExpr:
		f.evalExpr(e.X, state, emit, recorded)

	case *ast.IndexExpr:
		f.evalUnsequencedExprs([]ast.Expr{e.X, e.Index}, state, emit, recorded)

	case *ast.IndexListExpr:
		all := make([]ast.Expr, 0, 1+len(e.Indices))
		all = append(all, e.X)
		all = append(all, e.Indices...)
		f.evalUnsequencedExprs(all, state, emit, recorded)

	case *ast.SliceExpr:
		f.evalUnsequencedExprs([]ast.Expr{e.X, e.Low, e.High, e.Max}, state, emit, recorded)

	case *ast.TypeAssertExpr:
		f.evalExpr(e.X, state, emit, recorded)

	case *ast.CompositeLit:
		f.evalUnsequencedExprs(e.Elts, state, emit, recorded)

	case *ast.KeyValueExpr:
		f.evalUnsequencedExprs([]ast.Expr{e.Key, e.Value}, state, emit, recorded)
	}
}

// evalUnsequencedExprs evaluates a sibling list of operands that Go does not
// sequence relative to each other: all calls, channel receives, and binary
// logical &&/|| run left-to-right in Phase 1, then remaining unsequenced
// dereferences are checked in Phase 2 with all Phase-1 initializations and
// transient kills hidden regardless of lexical slot order. Any nonNil fact
// newly proved by a Phase-2 dereference is reverted if Phase 1 ended with that
// variable killed, while Phase-1 end-state nonNil facts are restored after
// Phase 2 completes.
func (f *funcFlow) evalUnsequencedExprs(exprs []ast.Expr, state *flowState, emit bool, recorded map[types.Object]bool) {
	if !state.reachable || len(exprs) == 0 {
		return
	}
	if len(exprs) == 1 || !f.anyExprHasCallOrRecv(exprs) {
		for _, expr := range exprs {
			if !state.reachable {
				return
			}
			f.evalExpr(expr, state, emit, recorded)
		}
		return
	}
	f.evalPhasedExprs(exprs, nil, state, emit, recorded)
}

// phasedArgMask records pointer proofs introduced or transiently killed during
// Phase 1 of an unsequenced operand list so direct-IIFE parameter binding does
// not copy sibling-argument proofs onto unsequenced identifier arguments.
type phasedArgMask struct {
	nonNil   bitSet
	knownNil bitSet
}

// phasedEval coordinates Go-spec two-phase evaluation for an unsequenced
// operand list (call arguments, binary/composite/index/slice/return/send
// operands, and assignment LHS/RHS expressions):
//   - Phase 1 executes sequenced operations left-to-right while tracking every
//     transient pointer kill and direct Phase-1 dereference proof.
//   - Phase 2 checks remaining unsequenced dereferences and comparisons with
//     only pointers whose nonNil/knownNil facts already held before Phase 1
//     (or were unconditionally proved by a direct Phase-1 dereference),
//     remained valid through Phase 1, and were never killed at any point during
//     Phase 1 — hiding all Phase-1 inits, Phase-1 nil assignments, and
//     transient kills uniformly across all slots.
//   - Finalization reverts Phase-2 post-report proofs for pointers that Phase 1
//     ended with killed, and restores pointers that Phase 1 ended with non-nil
//     or known-nil for subsequent statements.
type phasedEval struct {
	preNonNil   bitSet
	preKnownNil bitSet
	killed      bitSet
	derefed     bitSet
	prevKilled  *bitSet
	prevDerefed *bitSet
	phase1EndNN bitSet
	phase1EndKN bitSet
	hiddenNN    bitSet
	hiddenPT    bitSet
	hiddenKN    bitSet
	phase2PreNN bitSet
}

func (f *funcFlow) runPhasedEval(state *flowState, phase1, phase2 func()) phasedArgMask {
	pe := phasedEval{
		preNonNil:   state.nonNil.clone(),
		preKnownNil: state.knownNil.clone(),
		prevKilled:  f.phase1Killed,
		prevDerefed: f.phase1Derefed,
	}
	f.phase1Killed = &pe.killed
	f.phase1Derefed = &pe.derefed
	defer func() {
		f.phase1Killed = pe.prevKilled
		f.phase1Derefed = pe.prevDerefed
	}()

	phase1()
	if pe.prevKilled != nil {
		pe.prevKilled.union(pe.killed)
	}
	if !state.reachable {
		return phasedArgMask{}
	}

	pe.phase1EndNN = state.nonNil.clone()
	available := pe.preNonNil.clone()
	available.union(pe.derefed)
	available.intersect(pe.phase1EndNN)
	available.andNot(pe.killed)

	pe.hiddenNN = pe.phase1EndNN.clone()
	pe.hiddenNN.andNot(available)
	pe.hiddenPT = state.policyTrusted.clone()
	pe.hiddenPT.intersect(pe.hiddenNN)

	pe.phase1EndKN = state.knownNil.clone()
	availableKN := pe.preKnownNil.clone()
	availableKN.intersect(pe.phase1EndKN)
	availableKN.andNot(pe.killed)

	pe.hiddenKN = pe.phase1EndKN.clone()
	pe.hiddenKN.andNot(availableKN)

	state.nonNil.andNot(pe.hiddenNN)
	state.policyTrusted.andNot(pe.hiddenNN)
	state.knownNil.andNot(pe.hiddenKN)
	pe.phase2PreNN = state.nonNil.clone()

	// Suspend enclosing Phase-1 trackers during Phase 2 so dereferences checked
	// under hidden bits do not leak directly into an enclosing Phase 1; net
	// unhidden proofs are propagated back after Phase 2 finishes.
	f.phase1Killed = nil
	f.phase1Derefed = nil
	phase2()
	if !state.reachable {
		return phasedArgMask{}
	}

	if pe.prevDerefed != nil {
		netDerefed := pe.derefed.clone()
		netDerefed.intersect(pe.phase1EndNN)
		netDerefed.andNot(pe.killed)
		p2Added := state.nonNil.clone()
		p2Added.andNot(pe.phase2PreNN)
		p2Added.andNot(pe.hiddenNN)
		p2Added.andNot(pe.killed)
		netDerefed.union(p2Added)
		pe.prevDerefed.union(netDerefed)
	}

	endKilled := pe.killed.clone()
	endKilled.andNot(pe.phase1EndNN)
	state.nonNil.andNot(endKilled)
	state.policyTrusted.andNot(endKilled)

	pe.hiddenNN.forEach(func(pid pathID) {
		if pe.hiddenPT.has(pid) {
			state.setPolicyTrustedNonNil(pid)
		} else {
			state.setProvenNonNil(pid)
		}
	})
	pe.hiddenKN.forEach(func(pid pathID) {
		if !state.nonNil.has(pid) {
			state.knownNil.set(pid)
		}
	})

	mask := phasedArgMask{
		nonNil:   pe.hiddenNN.clone(),
		knownNil: pe.hiddenKN.clone(),
	}
	mask.nonNil.union(pe.killed)
	mask.knownNil.union(pe.killed)
	return mask
}

func (f *funcFlow) evalPhasedExprs(exprs []ast.Expr, callCallee *ast.CallExpr, state *flowState, emit bool, recorded map[types.Object]bool) phasedArgMask {
	return f.runPhasedEval(state, func() {
		for _, expr := range exprs {
			if !state.reachable {
				return
			}
			if expr == nil {
				continue
			}
			f.evalSequencedOps(expr, state, emit, recorded)
		}
	}, func() {
		for i, expr := range exprs {
			if !state.reachable {
				return
			}
			if expr == nil {
				continue
			}
			if callCallee != nil && i == 0 {
				f.evalCallCalleeRemaining(callCallee, state, emit, recorded)
			} else {
				f.evalRemainingOps(expr, state, emit, recorded)
			}
		}
	})
}

func evalExprChildren(expr ast.Expr, state *flowState, visit func(ast.Expr)) {
	switch e := expr.(type) {
	case *ast.ParenExpr:
		visit(e.X)
	case *ast.IndexExpr:
		visit(e.X)
		visit(e.Index)
	case *ast.IndexListExpr:
		visit(e.X)
		for _, idx := range e.Indices {
			if !state.reachable {
				return
			}
			visit(idx)
		}
	case *ast.SliceExpr:
		visit(e.X)
		visit(e.Low)
		visit(e.High)
		visit(e.Max)
	case *ast.TypeAssertExpr:
		visit(e.X)
	case *ast.CompositeLit:
		for _, elt := range e.Elts {
			if !state.reachable {
				return
			}
			visit(elt)
		}
	case *ast.KeyValueExpr:
		visit(e.Key)
		visit(e.Value)
	}
}

// evalSequencedOps executes Phase 1 of unsequenced operand evaluation: every
// real call, channel receive, cgo synthesized FuncLit, and binary logical
// &&/|| is evaluated completely in left-to-right lexical order, while plain
// dereferences outside those operations are deferred to evalRemainingOps.
func (f *funcFlow) evalSequencedOps(expr ast.Expr, state *flowState, emit bool, recorded map[types.Object]bool) {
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
		}
	case *ast.CallExpr:
		if isUnsafeNoEvalCall(f.info, e) {
			return
		}
		if isRealCall(f.info, e) {
			f.evalCallExpr(e, state, emit, recorded, true)
			return
		}
		for _, arg := range e.Args {
			if !state.reachable {
				return
			}
			f.evalSequencedOps(arg, state, emit, recorded)
		}
		if state.reachable {
			f.propagateCopyTaint(e, state)
		}
	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			f.evalExpr(e, state, emit, recorded)
			return
		}
		f.evalSequencedOps(e.X, state, emit, recorded)
		f.evalSequencedOps(e.Y, state, emit, recorded)
	case *ast.UnaryExpr:
		if e.Op == token.ARROW {
			f.evalExpr(e, state, emit, recorded)
			return
		}
		f.evalSequencedOps(e.X, state, emit, recorded)
	case *ast.StarExpr:
		f.evalSequencedOps(e.X, state, emit, recorded)
	case *ast.SelectorExpr:
		f.evalSequencedOps(e.X, state, emit, recorded)
	default:
		evalExprChildren(expr, state, func(child ast.Expr) {
			f.evalSequencedOps(child, state, emit, recorded)
		})
	}
}

// evalRemainingOps executes Phase 2 of unsequenced operand evaluation: checks
// dereferences and prior nil comparisons while skipping operations already
// evaluated completely by evalSequencedOps (including all &&/||).
func (f *funcFlow) evalRemainingOps(expr ast.Expr, state *flowState, emit bool, recorded map[types.Object]bool) {
	if expr == nil || !state.reachable {
		return
	}
	if tv, ok := f.info.Types[expr]; ok && tv.IsType() {
		return
	}
	switch e := expr.(type) {
	case *ast.FuncLit:
		return
	case *ast.CallExpr:
		if isUnsafeNoEvalCall(f.info, e) || isRealCall(f.info, e) {
			return
		}
		for _, arg := range e.Args {
			if !state.reachable {
				return
			}
			f.evalRemainingOps(arg, state, emit, recorded)
		}
	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			return
		}
		f.evalRemainingOps(e.X, state, emit, recorded)
		f.evalRemainingOps(e.Y, state, emit, recorded)
		if state.reachable && (e.Op == token.EQL || e.Op == token.NEQ) {
			f.recordPriorNilCompare(e.X, e.Y, state)
		}
	case *ast.UnaryExpr:
		if e.Op == token.ARROW {
			return
		}
		f.evalRemainingOps(e.X, state, emit, recorded)
	case *ast.StarExpr:
		f.evalDerefRemaining(e.X, e.Pos(), state, emit, true, recorded)
	case *ast.SelectorExpr:
		if isDirectPtrMethodVal(f.info, e) {
			f.evalRemainingOps(e.X, state, emit, recorded)
			return
		}
		f.evalDerefRemaining(e.X, e.Pos(), state, emit, true, recorded)
	default:
		evalExprChildren(expr, state, func(child ast.Expr) {
			f.evalRemainingOps(child, state, emit, recorded)
		})
	}
}

func (f *funcFlow) exprHasSequencedOp(expr ast.Expr) bool {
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
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				found = true
			}
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) {
				found = true
				return false
			}
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				found = true
				return false
			}
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

// isSequencedCondExpr reports whether a refinable bool RHS expression should
// be evaluated via cond() during Phase 1 of assignment evaluation (so its
// calls/receives/short-circuit operators run in lexical order without double
// execution).
func (f *funcFlow) isSequencedCondExpr(expr ast.Expr) bool {
	if expr == nil || !f.exprHasSequencedOp(expr) {
		return false
	}
	for {
		expr = unwrapParen(expr)
		switch e := expr.(type) {
		case *ast.UnaryExpr:
			if e.Op == token.NOT {
				expr = e.X
				continue
			}
			return e.Op == token.ARROW
		case *ast.BinaryExpr:
			if e.Op == token.LAND || e.Op == token.LOR {
				return true
			}
			if e.Op == token.EQL || e.Op == token.NEQ {
				if _, ok := boolConstVal(f.info, e.Y); ok {
					expr = e.X
					continue
				}
				if _, ok := boolConstVal(f.info, e.X); ok {
					expr = e.Y
					continue
				}
			}
			return false
		case *ast.CallExpr:
			return isRealCall(f.info, e)
		default:
			return false
		}
	}
}

// anyExprHasCallOrRecv / exprHasCallOrRecv gate two-phase operand evaluation
// on side-effecting Go Phase-1 operations (real calls and channel receives),
// leaving pure boolean &&/|| expressions on the fast path.
func (f *funcFlow) anyExprHasCallOrRecv(exprs []ast.Expr) bool {
	for _, expr := range exprs {
		if f.exprHasCallOrRecv(expr) {
			return true
		}
	}
	return false
}

func (f *funcFlow) exprHasCallOrRecv(expr ast.Expr) bool {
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
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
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
