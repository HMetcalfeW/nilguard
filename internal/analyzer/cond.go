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
func (f *funcFlow) cond(expr ast.Expr, in flowState, ec *evalCtx, recorded map[types.Object]bool) (flowState, flowState) {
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
		return f.cond(e.X, in, ec, recorded)

	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			t, fl := f.cond(e.X, in, ec, recorded)
			return fl, t
		}
		return f.condFallback(e, in, ec, recorded)

	case *ast.BinaryExpr:
		return f.condBinary(e, in, ec, recorded)

	case *ast.Ident:
		return f.condIdent(e, in, ec)

	case *ast.CallExpr:
		return f.condCall(e, in, ec, recorded)

	default:
		return f.condFallback(expr, in, ec, recorded)
	}
}

func (f *funcFlow) condFallback(expr ast.Expr, in flowState, ec *evalCtx, recorded map[types.Object]bool) (flowState, flowState) {
	next := in.clone()
	f.evalExpr(expr, &next, ec, recorded)
	return next, next.clone()
}

func (f *funcFlow) condBinary(e *ast.BinaryExpr, in flowState, ec *evalCtx, recorded map[types.Object]bool) (flowState, flowState) {
	switch e.Op {
	case token.LAND:
		tA, fA := f.cond(e.X, in, ec, recorded)
		tB, fB := f.condShortCircuitRHS(e.Y, tA, fA.reachable, ec, recorded)
		return tB, meetFlowState(fA, fB)

	case token.LOR:
		tA, fA := f.cond(e.X, in, ec, recorded)
		tB, fB := f.condShortCircuitRHS(e.Y, fA, tA.reachable, ec, recorded)
		return meetFlowState(tA, tB), fB

	case token.EQL, token.NEQ:
		if val, isBool := boolConstVal(f.info, e.Y); isBool {
			return f.condBoolConst(e.X, e.Op, val, in, ec, recorded)
		}
		if val, isBool := boolConstVal(f.info, e.X); isBool {
			return f.condBoolConst(e.Y, e.Op, val, in, ec, recorded)
		}
		base := in.clone()
		f.evalUnsequencedExprs([]ast.Expr{e.X, e.Y}, &base, ec, recorded)
		return f.condEq(e.X, e.Y, e.Op, base, ec)

	case token.LSS, token.LEQ, token.GTR, token.GEQ:
		base := in.clone()
		f.evalUnsequencedExprs([]ast.Expr{e.X, e.Y}, &base, ec, recorded)
		whenTrue, whenFalse := base.clone(), base.clone()
		f.applyLenCompare(e.X, e.Y, e.Op, &whenTrue, &whenFalse, ec != nil && ec.hardOnly)
		return whenTrue, whenFalse

	default:
		return f.condFallback(e, in, ec, recorded)
	}
}

// extractLenArg returns the single argument to an unshadowed builtin len(...)
// call, or (nil, false) otherwise.
func extractLenArg(info *types.Info, expr ast.Expr) (ast.Expr, bool) {
	call, ok := unwrapParen(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || !isBuiltinCall(info, call, "len") {
		return nil, false
	}
	return call.Args[0], true
}

// applyLenCompare refines tracked map non-nil facts from length comparisons
// against compile-time integer constants (e.g. len(m) > 0, len(m) != 0,
// len(m) >= 1, len(m) == 0, len(m) <= 0, len(m) < 1, both operand orders).
func (f *funcFlow) applyLenCompare(lhs, rhs ast.Expr, op token.Token, whenTrue, whenFalse *flowState, hardOnly bool) {
	var mExpr ast.Expr
	var cVal constant.Value
	var normOp token.Token
	if arg, ok := extractLenArg(f.info, lhs); ok {
		if val, okC := intConstVal(f.info, rhs); okC {
			mExpr, cVal, normOp = arg, val, op
		}
	} else if arg, ok := extractLenArg(f.info, rhs); ok {
		if val, okC := intConstVal(f.info, lhs); okC {
			mExpr, cVal = arg, val
			switch op {
			case token.LSS:
				normOp = token.GTR
			case token.LEQ:
				normOp = token.GEQ
			case token.GTR:
				normOp = token.LSS
			case token.GEQ:
				normOp = token.LEQ
			default:
				normOp = op
			}
		}
	}
	if mExpr == nil || cVal == nil {
		return
	}
	p, st := resolveTrackedPath(f.info, mExpr)
	if st != pathOK || !p.isMap {
		return
	}
	pid, ok := f.paths.lookupPath(p)
	if !ok {
		return
	}
	c, exact := constant.Int64Val(cVal)
	if !exact {
		return
	}
	proveNonNil := func(branch *flowState) {
		if !branch.reachable {
			return
		}
		if branch.knownNil.has(pid) {
			*branch = flowState{}
			return
		}
		f.propagateProvenNonNil(branch, pid, hardOnly)
	}
	switch normOp {
	case token.GTR:
		if c >= 0 {
			proveNonNil(whenTrue)
		}
	case token.GEQ:
		if c >= 1 {
			proveNonNil(whenTrue)
		}
	case token.NEQ:
		if c == 0 {
			proveNonNil(whenTrue)
		}
	case token.EQL:
		if c == 0 {
			proveNonNil(whenFalse)
		} else if c >= 1 {
			proveNonNil(whenTrue)
		}
	case token.LEQ:
		if c >= 0 {
			proveNonNil(whenFalse)
		}
	case token.LSS:
		if c >= 1 {
			proveNonNil(whenFalse)
		}
	}
}

// condShortCircuitRHS evaluates the conditionally-executed RHS of && or ||.
// When shortCircuitReachable is true, the RHS is skipped along the short-circuit
// branch, so its dereferences must not leak into phase1Derefed (which tracks
// must-dereferenced pointers for Phase-2 deduplication).
func (f *funcFlow) condShortCircuitRHS(rhs ast.Expr, rhsIn flowState, shortCircuitReachable bool, ec *evalCtx, recorded map[types.Object]bool) (flowState, flowState) {
	if ec == nil || ec.phase1Derefed == nil {
		return f.cond(rhs, rhsIn, ec, recorded)
	}
	origDerefed := ec.phase1Derefed
	rhsDerefed := origDerefed.clone()
	ec.phase1Derefed = &rhsDerefed
	tB, fB := f.cond(rhs, rhsIn, ec, recorded)
	ec.phase1Derefed = origDerefed
	if !shortCircuitReachable && (tB.reachable || fB.reachable) {
		origDerefed.union(rhsDerefed)
	}
	return tB, fB
}

func (f *funcFlow) condBoolConst(expr ast.Expr, op token.Token, val bool, in flowState, ec *evalCtx, recorded map[types.Object]bool) (flowState, flowState) {
	t, fl := f.cond(expr, in, ec, recorded)
	if (op == token.EQL && !val) || (op == token.NEQ && val) {
		return fl, t
	}
	return t, fl
}

// condEq computes branch refinements for `lhs == rhs` or `lhs != rhs` without
// re-evaluating dereferences in lhs/rhs (callers evaluate them once).
func (f *funcFlow) condEq(lhs, rhs ast.Expr, op token.Token, in flowState, ec *evalCtx) (flowState, flowState) {
	whenTrue, whenFalse := in.clone(), in.clone()

	if f.tryNilCompareExpr(lhs, rhs, op, &whenTrue, &whenFalse, ec) {
		return whenTrue, whenFalse
	}
	if f.tryNilCompareExpr(rhs, lhs, op, &whenTrue, &whenFalse, ec) {
		return whenTrue, whenFalse
	}

	if _, ok := extractLenArg(f.info, lhs); ok {
		f.applyLenCompare(lhs, rhs, op, &whenTrue, &whenFalse, ec != nil && ec.hardOnly)
		return whenTrue, whenFalse
	}
	if _, ok := extractLenArg(f.info, rhs); ok {
		f.applyLenCompare(lhs, rhs, op, &whenTrue, &whenFalse, ec != nil && ec.hardOnly)
		return whenTrue, whenFalse
	}

	if val, isBool := boolConstVal(f.info, rhs); isBool {
		if f.exprHasDirectIIFE(lhs) {
			return whenTrue, whenFalse
		}
		subEC := &evalCtx{
			hardOnly:              ec != nil && ec.hardOnly,
			suppressPriorNilCheck: ec != nil && ec.suppressPriorNilCheck,
		}
		return f.condBoolConst(lhs, op, val, in, subEC, nil)
	}
	if val, isBool := boolConstVal(f.info, lhs); isBool {
		if f.exprHasDirectIIFE(rhs) {
			return whenTrue, whenFalse
		}
		subEC := &evalCtx{
			hardOnly:              ec != nil && ec.hardOnly,
			suppressPriorNilCheck: ec != nil && ec.suppressPriorNilCheck,
		}
		return f.condBoolConst(rhs, op, val, in, subEC, nil)
	}

	if op == token.EQL {
		f.applyPtrEq(lhs, rhs, in, &whenTrue, &whenFalse, ec)
	} else {
		f.applyPtrEq(lhs, rhs, in, &whenFalse, &whenTrue, ec)
	}
	return whenTrue, whenFalse
}

func (f *funcFlow) tryNilCompareExpr(target, nilCand ast.Expr, op token.Token, whenTrue, whenFalse *flowState, ec *evalCtx) bool {
	if target == nil || nilCand == nil {
		return false
	}
	hardOnly := ec != nil && ec.hardOnly
	suppressPrior := ec != nil && ec.suppressPriorNilCheck
	eqBranch, neqBranch := whenTrue, whenFalse
	if op == token.NEQ {
		eqBranch, neqBranch = whenFalse, whenTrue
	}

	// 1. Tracked pointer or map path (bare variable or depth 1..3 compound path).
	if p, st := resolveNilComparePath(f.info, target); st == pathOK && isNilForCompareType(f.info, p.typ, nilCand) {
		if pid, found := f.paths.lookupPath(p); found {
			f.applyNilComparePID(pid, eqBranch, neqBranch, hardOnly, suppressPrior)
			f.onNilCompareBranchPolicy(pid, target.Pos(), eqBranch, neqBranch, hardOnly, suppressPrior, false, false)
		}
		if p.isBare() && !hardOnly {
			if eqBranch.reachable {
				f.promoteErrLink(eqBranch, p.root)
			}
			if neqBranch.reachable {
				f.promoteErrNotNilLink(neqBranch, p.root)
				f.onErrCompareBranchPolicy(p.root, target.Pos(), neqBranch, hardOnly)
			}
		}
		f.proveMapBaseFromElemNotNil(target, neqBranch, hardOnly)
		return true
	}

	// 2. Non-pointer/non-map bare identifier (e.g. error variable `err == nil`).
	if id := nilCompareIdent(f.info, target); id != nil && isNilForCompare(f.info, id, nilCand) {
		if obj, ok := f.info.ObjectOf(id).(*types.Var); ok {
			if !hardOnly {
				if eqBranch.reachable {
					f.promoteErrLink(eqBranch, obj)
				}
				if neqBranch.reachable {
					f.promoteErrNotNilLink(neqBranch, obj)
					f.onErrCompareBranchPolicy(obj, target.Pos(), neqBranch, hardOnly)
				}
			}
		}
		return true
	}

	// 3. Non-stable or depth->3 pointer/map nil comparison (e.g. m[fn()] != nil,
	// items[i+1] != nil) and map-element non-nil proving map base m != nil.
	t := f.info.TypeOf(target)
	if isNillableType(t) && isNilForCompareType(f.info, t, nilCand) {
		f.proveMapBaseFromElemNotNil(target, neqBranch, hardOnly)
		if isPtrOrMapType(t) {
			if nsID, _, ok := f.nonStable.lookup(f.info, f.fset(), target); ok {
				if !hardOnly {
					if !suppressPrior {
						eqBranch.recordNonStableCheck(nsID, target.Pos())
						neqBranch.recordNonStableCheck(nsID, target.Pos())
					}
					neqBranch.nonStableCovered.set(nsID)
					eqBranch.clearNonStableCovered(nsID)
				}
			}
		}
		return true
	}
	return false
}

func (f *funcFlow) applyNilComparePID(pid pathID, eqBranch, neqBranch *flowState, hardOnly, suppressPrior bool) {
	p := f.paths.pathOf(pid)
	if p.isSliceOrArrayIndex() {
		f.markSliceElemInBounds(p, eqBranch)
		f.markSliceElemInBounds(p, neqBranch)
	}
	elemHard, elemSoft := f.containerProvesElemNonNil(p, *eqBranch, hardOnly)
	elemAllKN := f.containerProvesElemKnownNil(p, *eqBranch)
	wasKN := eqBranch.knownNil.has(pid) || (elemAllKN && !eqBranch.nonNil.has(pid))
	if elemHard {
		*eqBranch = flowState{}
	} else {
		f.propagateKnownNil(eqBranch, pid, hardOnly, suppressPrior)
		if elemSoft {
			f.revokeContainerSoftElemOnNilCheck(p, eqBranch)
		}
	}
	if wasKN {
		*neqBranch = flowState{}
	} else {
		if !hardOnly && !suppressPrior {
			f.propagatePriorCheck(neqBranch, pid)
		}
		f.propagateProvenNonNil(neqBranch, pid, hardOnly)
	}
}

// proveMapBaseFromElemNotNil implements [R-JOIN] map-base proof #3:
// `m[k] != nil` (for any nillable element type and any key k) proves `m != nil`.
func (f *funcFlow) proveMapBaseFromElemNotNil(target ast.Expr, neqBranch *flowState, hardOnly bool) {
	if neqBranch == nil || !neqBranch.reachable {
		return
	}
	idx, ok := unwrapParen(target).(*ast.IndexExpr)
	if !ok || !isMapType(f.info.TypeOf(idx.X)) {
		return
	}
	p, st := resolveTrackedPath(f.info, idx.X)
	if st != pathOK || !p.isMap {
		return
	}
	if mPID, ok := f.paths.lookupPath(p); ok {
		if neqBranch.knownNil.has(mPID) {
			*neqBranch = flowState{}
			return
		}
		f.propagateProvenNonNil(neqBranch, mPID, hardOnly)
	}
}

func (f *funcFlow) applyPtrEq(lhs, rhs ast.Expr, in flowState, whenEq, whenNeq *flowState, ec *evalCtx) {
	lhsPath, stL := resolveNilComparePath(f.info, lhs)
	rhsPath, stR := resolveNilComparePath(f.info, rhs)
	if stL != pathOK || stR != pathOK || !lhsPath.isPtr || !rhsPath.isPtr {
		return
	}
	lhsPID, okL := f.paths.lookupPath(lhsPath)
	rhsPID, okR := f.paths.lookupPath(rhsPath)
	if !okL || !okR || lhsPID == rhsPID {
		return
	}

	hardOnly := ec != nil && ec.hardOnly
	suppressPrior := ec != nil && ec.suppressPriorNilCheck
	lhsKN := in.knownNil.has(lhsPID)
	rhsKN := in.knownNil.has(rhsPID)
	lhsHard := in.isHardProvenNonNil(lhsPID)
	rhsHard := in.isHardProvenNonNil(rhsPID)

	// Per [R-COND] and [R-CHECK], handle knownNil FIRST:
	// - both knownNil => unequal edge is infeasible; equal edge records priorNilCheck on both.
	// - one knownNil + other hardProvenNonNil => equal edge is infeasible (pruned).
	// - one knownNil + other unknown/policyTrusted/postReportNonNil => knownNil wins on equal
	//   edge (revokes non-hard nonNil, sets knownNil + priorNilCheck, skips reverse transfer)
	//   and proves the other operand non-nil on the unequal edge.
	if lhsKN && rhsKN {
		*whenNeq = flowState{}
		f.propagateKnownNil(whenEq, lhsPID, hardOnly, suppressPrior)
		f.propagateKnownNil(whenEq, rhsPID, hardOnly, suppressPrior)
		return
	}
	if rhsKN {
		f.propagateKnownNil(whenEq, lhsPID, hardOnly, suppressPrior)
		f.propagateProvenNonNil(whenNeq, lhsPID, hardOnly)
		return
	}
	if lhsKN {
		f.propagateKnownNil(whenEq, rhsPID, hardOnly, suppressPrior)
		f.propagateProvenNonNil(whenNeq, rhsPID, hardOnly)
		return
	}

	// Neither operand is knownNil: transfer nonNil across the equal edge,
	// preserving hardProvenNonNil vs policyTrusted (and never transferring postReportNonNil).
	if rhsHard {
		f.propagateProvenNonNil(whenEq, lhsPID, hardOnly)
	} else if !hardOnly && in.nonNil.has(rhsPID) {
		if in.defaultOnlyTrusted.has(rhsPID) {
			f.propagateDefaultOnlyTrusted(whenEq, lhsPID)
		} else {
			f.propagatePolicyTrusted(whenEq, lhsPID)
		}
	}
	if lhsHard {
		f.propagateProvenNonNil(whenEq, rhsPID, hardOnly)
	} else if !hardOnly && in.nonNil.has(lhsPID) {
		if in.defaultOnlyTrusted.has(lhsPID) {
			f.propagateDefaultOnlyTrusted(whenEq, rhsPID)
		} else {
			f.propagatePolicyTrusted(whenEq, rhsPID)
		}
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

func (f *funcFlow) condIdent(id *ast.Ident, in flowState, ec *evalCtx) (flowState, flowState) {
	whenTrue, whenFalse := in.clone(), in.clone()
	hardOnly := ec != nil && ec.hardOnly
	suppressPrior := ec != nil && ec.suppressPriorNilCheck
	if obj := f.info.ObjectOf(id); obj != nil {
		if _, infeasible := in.infeasibleTrueBools[obj]; infeasible {
			whenTrue = flowState{}
		} else {
			f.applyNilLinks(&whenTrue, whenTrue.trueNilLinks, whenTrue.trueNilCheckLinks, obj, hardOnly, suppressPrior)
			if !hardOnly && whenTrue.reachable {
				f.applyDemotedNilLinks(&whenTrue, whenTrue.demotedTrueNilLinks, obj, suppressPrior)
			}
			f.promoteOkLink(&whenTrue, obj, hardOnly)
		}
		if _, infeasible := in.infeasibleFalseBools[obj]; infeasible {
			whenFalse = flowState{}
		} else {
			f.applyNilLinks(&whenFalse, whenFalse.falseNilLinks, whenFalse.falseNilCheckLinks, obj, hardOnly, suppressPrior)
			if !hardOnly && whenFalse.reachable {
				f.applyDemotedNilLinks(&whenFalse, whenFalse.demotedFalseNilLinks, obj, suppressPrior)
			}
			f.promoteFalseOkLink(&whenFalse, obj, hardOnly)
		}
		if r, ok := in.errorsAsRestores[obj]; ok {
			if r.onTrue {
				whenTrue.applyErrorsAsRestore(r, hardOnly)
			} else {
				whenFalse.applyErrorsAsRestore(r, hardOnly)
			}
		}
		f.onOkIdentBranchPolicy(obj, id.Pos(), &whenTrue, &whenFalse, hardOnly)
	}
	return whenTrue, whenFalse
}

// peelBoolNegation strips parentheses, logical negation (!), and comparisons
// against predeclared true/false literals, returning the inner expression and
// whether the overall boolean polarity is inverted.
func peelBoolNegation(info *types.Info, expr ast.Expr) (ast.Expr, bool) {
	negated := false
	for expr != nil {
		expr = unwrapParen(expr)
		switch e := expr.(type) {
		case *ast.UnaryExpr:
			if e.Op == token.NOT {
				negated = !negated
				expr = e.X
				continue
			}
		case *ast.BinaryExpr:
			if e.Op == token.EQL || e.Op == token.NEQ {
				if val, ok := boolConstVal(info, e.Y); ok {
					if (e.Op == token.EQL && !val) || (e.Op == token.NEQ && val) {
						negated = !negated
					}
					expr = e.X
					continue
				}
				if val, ok := boolConstVal(info, e.X); ok {
					if (e.Op == token.EQL && !val) || (e.Op == token.NEQ && val) {
						negated = !negated
					}
					expr = e.Y
					continue
				}
			}
		}
		return expr, negated
	}
	return nil, negated
}

func (f *funcFlow) captureErrorsAsRestore(state flowState, pid pathID, hardOnly bool) errorsAsRestore {
	canBecomeNil := f.escapedProvenDemoteTargets.has(pid)
	canBecomeNonNil := f.pkgAndAddrTakenKnownNilTargets.has(pid)
	r := errorsAsRestore{
		target:           pid,
		hardProvenNonNil: !canBecomeNil && state.isHardProvenNonNil(pid),
		knownNil:         !canBecomeNonNil && state.knownNil.has(pid),
	}
	if !hardOnly {
		r.policyTrusted = state.policyTrusted.has(pid) || (canBecomeNil && state.nonNil.has(pid))
		r.defaultOnlyTrusted = !r.hardProvenNonNil && state.defaultOnlyTrusted.has(pid)
		r.postReportNonNil = state.postReportNonNil.has(pid)
		r.priorNilCheck = state.priorNilCheck.has(pid)
	}
	// Save target.* strict sub-paths per [R-COND] so the !ok branch restores them intact.
	p := f.paths.pathOf(pid)
	if p.root != nil {
		subs := f.paths.strictSubPaths(p)
		subs.forEach(func(spid pathID) {
			sr := errorsAsSubRestore{
				hardProvenNonNil: state.isHardProvenNonNil(spid),
				knownNil:         state.knownNil.has(spid),
			}
			if !hardOnly {
				sr.policyTrusted = state.policyTrusted.has(spid)
				sr.defaultOnlyTrusted = !sr.hardProvenNonNil && state.defaultOnlyTrusted.has(spid)
				sr.postReportNonNil = state.postReportNonNil.has(spid)
				sr.priorNilCheck = state.priorNilCheck.has(spid)
				sr.transferredPriorCheck = state.transferredPriorCheck.has(spid)
				if sps, okSPS := state.getPathPolicy(spid); okSPS {
					sr.savedPolicy = sps
					sr.hasSavedPolicy = true
				}
			}
			if !sr.isEmpty() {
				if r.subPaths == nil {
					r.subPaths = make(map[pathID]errorsAsSubRestore)
				}
				r.subPaths[spid] = sr
			}
		})
	}
	// Save live alias pairs touching target (or its strict sub-paths) for !ok restore.
	if len(state.aliases) > 0 {
		for pair, mask := range state.aliases {
			if pair.a == pid || pair.b == pid {
				if r.savedAliases == nil {
					r.savedAliases = make(aliasMap)
				}
				r.savedAliases[pair] = mask
			}
		}
	}
	return r
}

func (f *funcFlow) condCall(call *ast.CallExpr, in flowState, ec *evalCtx, recorded map[types.Object]bool) (flowState, flowState) {
	kind, targetArg := classifyTestifyCall(f.info, call)
	switch kind {
	case testifyAssertTrue:
		return f.evalTestifyBoolCall(call, targetArg, in, ec, recorded)
	case testifyAssertFalse:
		whenTrue, whenFalse := f.evalTestifyBoolCall(call, targetArg, in, ec, recorded)
		return whenFalse, whenTrue
	case testifyAssertNotNil, testifyAssertNil, testifyAssertNoError:
		return f.evalTestifyValueCall(call, kind, targetArg, in, ec, recorded)
	}

	if targetID := errorsAsTarget(f.info, call); targetID != nil {
		base := in.clone()
		argMask := f.evalCallCalleeAndArgs(call, call.Args, &base, ec, recorded)
		if !base.reachable {
			return flowState{}, flowState{}
		}
		hardOnly := ec != nil && ec.hardOnly
		var targetPID pathID
		var hasTarget bool
		var saved errorsAsRestore
		if targetObj := f.info.ObjectOf(targetID); targetObj != nil {
			if pid, ok := f.paths.lookupVar(targetObj); ok {
				targetPID = pid
				hasTarget = true
				saved = f.captureErrorsAsRestore(base, pid, hardOnly)
			}
		}
		f.applySingleCallSideEffects(call, &base, argMask, ec, recorded)
		if !base.reachable {
			return flowState{}, flowState{}
		}
		whenTrue, whenFalse := base, base.clone()
		if hasTarget {
			if !hardOnly {
				whenTrue.setPolicyTrustedNonNil(targetPID)
			}
			whenFalse.applyErrorsAsRestore(saved, hardOnly)
			if !hardOnly && whenFalse.reachable && !whenFalse.nonNil.has(targetPID) {
				ps := f.effectivePathPolicy(targetPID, whenFalse)
				if ps.tier == TierAuto || ps.tier >= Tier5BranchOrFallThrough {
					ps.clearActiveTier()
					ps.tier = Tier5BranchOrFallThrough
					ps.tier5Sub = Tier5SubNotErrorsAsFallThrough
					ps.writePos = call.Pos()
					ps.writeLine = f.lineOf(call.Pos())
					whenFalse.setPathPolicy(targetPID, ps)
				}
			}
		}
		return whenTrue, whenFalse
	}

	base := in.clone()
	f.evalExpr(call, &base, ec, recorded)
	return base, base.clone()
}

// evalExpr evaluates expr following Go's evaluation order: calls, channel
// receives, and short-circuit &&/|| are sequenced left-to-right, while plain
// operand dereferences within an unsequenced operand list observe kills from
// sibling calls before being checked. Each call/IIFE side effect is committed
// once directly on state.
func (f *funcFlow) evalExpr(expr ast.Expr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	f.evalExprChain(expr, state, ec, recorded, false)
}

// evalExprChain evaluates expr and returns true if no uncovered dereference
// stopped the current dereference chain (for left-to-right chain deduplication
// per [R-EMIT]). When remainingOnly is true, sequenced operations already run
// in Phase 1 are skipped.
func (f *funcFlow) evalExprChain(expr ast.Expr, state *flowState, ec *evalCtx, recorded map[types.Object]bool, remainingOnly bool) bool {
	if expr == nil || !state.reachable {
		return true
	}
	if tv, ok := f.info.Types[expr]; ok && tv.IsType() {
		return true
	}

	switch e := expr.(type) {
	case *ast.FuncLit:
		if !remainingOnly && f.inCgoFile && isCgoSynthesizedFuncLit(e) {
			f.evalCgoFuncLit(e, state, ec, recorded)
		}
		return true

	case *ast.ParenExpr:
		return f.evalExprChain(e.X, state, ec, recorded, remainingOnly)

	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			if remainingOnly {
				return true
			}
			pre := state.clone()
			rec := recorded
			var localMut map[types.Object]bool
			var localKilled bitSet
			trackRestore := !pre.policyTrusted.isEmpty() || !pre.postReportNonNil.isEmpty()
			var t, fl flowState
			if trackRestore {
				localMut = make(map[types.Object]bool)
				rec = localMut
				localKilled = f.withKilledPaths(ec, func(subEC *evalCtx) {
					t, fl = f.cond(e, *state, subEC, rec)
				})
			} else {
				t, fl = f.cond(e, *state, ec, rec)
			}
			if recorded != nil && localMut != nil {
				for obj := range localMut {
					recorded[obj] = true
				}
			}
			*state = meetFlowState(t, fl)
			if trackRestore {
				f.restoreUnmutatedPolicyTrusted(pre, state, localMut, localKilled)
				f.restoreUnmutatedPostReportNonNil(pre, state, localMut, localKilled)
			}
			return true
		}
		if remainingOnly {
			f.evalRemainingOps(e.X, state, ec, recorded)
			f.evalRemainingOps(e.Y, state, ec, recorded)
		} else {
			f.evalUnsequencedExprs([]ast.Expr{e.X, e.Y}, state, ec, recorded)
		}
		if state.reachable && (e.Op == token.EQL || e.Op == token.NEQ) {
			f.recordPriorNilCompare(e.X, e.Y, state, ec)
		}
		return true

	case *ast.StarExpr:
		return f.evalDerefChain(e.X, e.Pos(), state, ec, true, recorded, remainingOnly)

	case *ast.SelectorExpr:
		return f.evalSelectorChain(e, false, state, ec, recorded, remainingOnly)

	case *ast.IndexExpr:
		var chainOK bool
		if remainingOnly {
			chainOK = f.evalExprChain(e.X, state, ec, recorded, true)
			f.evalRemainingOps(e.Index, state, ec, recorded)
		} else if f.anyExprHasCallOrRecv([]ast.Expr{e.X, e.Index}) {
			f.evalPhasedExprs([]ast.Expr{e.X, e.Index}, nil, state, ec, recorded)
			chainOK = true
		} else {
			chainOK = f.evalExprChain(e.X, state, ec, recorded, false)
			if state.reachable {
				f.evalExpr(e.Index, state, ec, recorded)
			}
		}
		if chainOK && state.reachable {
			if !isMapType(f.info.TypeOf(e.X)) {
				if ep, st := decomposePath(f.info, e); st == pathOK && ep.isSliceOrArrayIndex() {
					f.markSliceElemInBounds(ep, state)
				}
			}
			if _, isArrPtr := isArrayPtrType(f.info.TypeOf(e.X)); isArrPtr {
				return f.checkDerefTarget(e.X, e.Pos(), state, ec, true)
			}
		}
		return chainOK

	case *ast.SliceExpr:
		var chainOK bool
		if remainingOnly {
			chainOK = f.evalExprChain(e.X, state, ec, recorded, true)
			f.evalRemainingOps(e.Low, state, ec, recorded)
			f.evalRemainingOps(e.High, state, ec, recorded)
			f.evalRemainingOps(e.Max, state, ec, recorded)
		} else if f.anyExprHasCallOrRecv([]ast.Expr{e.X, e.Low, e.High, e.Max}) {
			f.evalPhasedExprs([]ast.Expr{e.X, e.Low, e.High, e.Max}, nil, state, ec, recorded)
			chainOK = true
		} else {
			chainOK = f.evalExprChain(e.X, state, ec, recorded, false)
			for _, bnd := range []ast.Expr{e.Low, e.High, e.Max} {
				if state.reachable {
					f.evalExpr(bnd, state, ec, recorded)
				}
			}
		}
		if chainOK && state.reachable {
			if !isMapType(f.info.TypeOf(e.X)) {
				if ep, st := decomposePath(f.info, e); st == pathOK && ep.isSliceOrArrayIndex() {
					f.markSliceElemInBounds(ep, state)
				}
			}
			if _, isArrPtr := isArrayPtrType(f.info.TypeOf(e.X)); isArrPtr {
				return f.checkDerefTarget(e.X, e.Pos(), state, ec, true)
			}
		}
		return chainOK

	case *ast.CallExpr:
		if isUnsafeNoEvalCall(f.info, e) || isUnevaluatedLenCapCall(f.info, e) {
			return true
		}
		if remainingOnly {
			if isRealCall(f.info, e) || isMutatingBuiltinCall(f.info, e) {
				return true
			}
			// Non-real call (type conversion or builtin): propagate chainOK for
			// single-argument pointer conversions like (*S)(p).
			if len(e.Args) == 1 {
				if tv, ok := f.info.Types[e.Fun]; ok && tv.IsType() && isPointerOrUnsafePointer(tv.Type) {
					return f.evalExprChain(e.Args[0], state, ec, recorded, true)
				}
			}
			for _, arg := range e.Args {
				if !state.reachable {
					return true
				}
				f.evalRemainingOps(arg, state, ec, recorded)
			}
			return true
		}
		// Single-argument pointer conversion: preserve chainOK.
		if len(e.Args) == 1 {
			if tv, ok := f.info.Types[e.Fun]; ok && tv.IsType() && isPointerOrUnsafePointer(tv.Type) {
				okChain := f.evalExprChain(e.Args[0], state, ec, recorded, false)
				if state.reachable {
					f.propagateCopyTaint(e, state)
				}
				return okChain
			}
		}
		f.evalCallExpr(e, state, ec, recorded, true)
		return true

	default:
		if remainingOnly {
			if u, ok := expr.(*ast.UnaryExpr); ok {
				if u.Op == token.ARROW {
					return true
				}
				f.evalRemainingOps(u.X, state, ec, recorded)
				return true
			}
			evalExprChildren(expr, state, func(child ast.Expr) {
				f.evalRemainingOps(child, state, ec, recorded)
			})
			return true
		}
		f.evalSubExprs(expr, state, ec, recorded)
		return true
	}
}

func (f *funcFlow) evalSelectorChain(sel *ast.SelectorExpr, isCalled bool, state *flowState, ec *evalCtx, recorded map[types.Object]bool, remainingOnly bool) bool {
	if sel == nil || !state.reachable {
		return true
	}
	if xID, ok := unwrapParen(sel.X).(*ast.Ident); ok {
		if _, isPkg := f.info.Uses[xID].(*types.PkgName); isPkg {
			return true
		}
	}
	chainOK := f.evalExprChain(sel.X, state, ec, recorded, remainingOnly)
	if !chainOK || !state.reachable {
		return false
	}
	if f.isNilSafeDirectMethodCall(sel, isCalled) {
		return true
	}
	if steps, ok := selectorDerefSteps(f.info, sel, isCalled); ok {
		for _, step := range steps {
			pid, found := f.paths.lookupPath(step.path)
			if !found {
				continue
			}
			if !f.checkPathUse(pid, step.display, sel.Pos(), state, ec, step.panicking, false) {
				return false
			}
		}
		return true
	}
	selection := f.info.Selections[sel]
	if selection == nil {
		if f.info.Selections == nil {
			if tv, ok := f.info.Types[sel.X]; ok && tv.IsType() {
				return true
			}
			return f.checkDerefTarget(sel.X, sel.Pos(), state, ec, true)
		}
		return true
	}
	if selection.Kind() == types.MethodExpr {
		return true
	}
	propagate := true
	if selection.Kind() == types.MethodVal && len(selection.Index()) == 1 && isFinalPtrMethodVal(f.info, sel) {
		if !isCalled {
			return true
		}
		propagate = false
	}
	if isPointerType(selection.Recv()) {
		return f.checkNonStableUse(sel.X, sel.Pos(), state, ec, propagate, false)
	}
	return true
}

func (f *funcFlow) evalDerefChain(base ast.Expr, pos token.Pos, state *flowState, ec *evalCtx, propagate bool, recorded map[types.Object]bool, remainingOnly bool) bool {
	chainOK := f.evalExprChain(base, state, ec, recorded, remainingOnly)
	if !chainOK || !state.reachable {
		return false
	}
	return f.checkDerefTarget(base, pos, state, ec, propagate)
}

func (f *funcFlow) checkDerefTarget(base ast.Expr, pos token.Pos, state *flowState, ec *evalCtx, propagate bool) bool {
	if base == nil || !state.reachable {
		return true
	}
	p, status := resolveTrackedPath(f.info, base)
	switch status {
	case pathOK:
		if !p.isPtr {
			return true
		}
		if pid, ok := f.paths.lookupPath(p); ok {
			return f.checkPathUse(pid, p.display, pos, state, ec, propagate, false)
		}
		return true
	case pathTooDeep:
		return true
	case pathNonStable:
		if isPointerType(f.info.TypeOf(base)) {
			return f.checkNonStableUse(base, pos, state, ec, propagate, false)
		}
		return true
	default:
		return true
	}
}

func (f *funcFlow) checkMapWrite(mapExpr ast.Expr, pos token.Pos, state *flowState, ec *evalCtx) bool {
	if mapExpr == nil || !state.reachable {
		return true
	}
	if isGuaranteedNonNilMapExpr(f.info, mapExpr) || f.isGuaranteedNonNilExpr(mapExpr) {
		return true
	}
	p, status := resolveTrackedPath(f.info, mapExpr)
	switch status {
	case pathOK:
		if !p.isMap {
			return true
		}
		if pid, ok := f.paths.lookupPath(p); ok {
			return f.checkPathUse(pid, p.display, pos, state, ec, true, true)
		}
		return true
	case pathTooDeep:
		return true
	case pathNonStable:
		if isMapType(f.info.TypeOf(mapExpr)) {
			return f.checkNonStableUse(mapExpr, pos, state, ec, true, true)
		}
		return true
	default:
		return true
	}
}

func (f *funcFlow) evalCallCallee(e *ast.CallExpr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	if selExpr, ok := unwrapParen(e.Fun).(*ast.SelectorExpr); ok {
		f.evalSelectorChain(selExpr, true, state, ec, recorded, false)
		return
	}
	f.evalExpr(e.Fun, state, ec, recorded)
}

func (f *funcFlow) evalCallCalleeRemaining(e *ast.CallExpr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	if selExpr, ok := unwrapParen(e.Fun).(*ast.SelectorExpr); ok {
		f.evalSelectorChain(selExpr, true, state, ec, recorded, true)
		return
	}
	f.evalRemainingOps(e.Fun, state, ec, recorded)
}

func (f *funcFlow) evalCallCalleeAndArgs(e *ast.CallExpr, args []ast.Expr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) phasedArgMask {
	if e == nil || !state.reachable {
		return phasedArgMask{}
	}
	if !f.exprHasCallOrRecv(e.Fun) && !f.anyExprHasCallOrRecv(args) {
		f.evalCallCallee(e, state, ec, recorded)
		for _, arg := range args {
			if !state.reachable {
				return phasedArgMask{}
			}
			f.evalExpr(arg, state, ec, recorded)
		}
		return phasedArgMask{}
	}
	all := make([]ast.Expr, 0, 1+len(args))
	all = append(all, e.Fun)
	all = append(all, args...)
	return f.evalPhasedExprs(all, e, state, ec, recorded)
}

func (f *funcFlow) evalCallExpr(e *ast.CallExpr, state *flowState, ec *evalCtx, recorded map[types.Object]bool, runCall bool) {
	if e == nil || !state.reachable || isUnsafeNoEvalCall(f.info, e) || isUnevaluatedLenCapCall(f.info, e) {
		return
	}
	argMask := f.evalCallCalleeAndArgs(e, e.Args, state, ec, recorded)
	if runCall && state.reachable {
		f.applySingleCallSideEffects(e, state, argMask, ec, recorded)
	}
}

func (f *funcFlow) recordPriorNilCompare(lhs, rhs ast.Expr, state *flowState, ec *evalCtx) {
	if ec != nil && (ec.hardOnly || ec.suppressPriorNilCheck) {
		return
	}
	recordOne := func(target, nilCand ast.Expr) bool {
		if target == nil || nilCand == nil {
			return false
		}
		if p, st := resolveNilComparePath(f.info, target); st == pathOK && isNilForCompareType(f.info, p.typ, nilCand) {
			if pid, ok := f.paths.lookupPath(p); ok {
				f.propagatePriorCheck(state, pid)
				state.recordDirectCheckPolicy(pid, f.lineOf(target.Pos()))
			}
			return true
		}
		t := f.info.TypeOf(target)
		if isPtrOrMapType(t) && isNilForCompareType(f.info, t, nilCand) {
			if nsID, _, ok := f.nonStable.lookup(f.info, f.fset(), target); ok {
				state.recordNonStableCheck(nsID, target.Pos())
			}
			return true
		}
		return false
	}
	if !recordOne(lhs, rhs) {
		recordOne(rhs, lhs)
	}
}

func (f *funcFlow) evalSubExprs(expr ast.Expr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		f.evalExpr(e.X, state, ec, recorded)
		if e.Op == token.ARROW {
			f.clearEscapedKnownNil(state, ec)
		}

	case *ast.ParenExpr:
		f.evalExpr(e.X, state, ec, recorded)

	case *ast.IndexExpr:
		f.evalUnsequencedExprs([]ast.Expr{e.X, e.Index}, state, ec, recorded)

	case *ast.IndexListExpr:
		all := make([]ast.Expr, 0, 1+len(e.Indices))
		all = append(all, e.X)
		all = append(all, e.Indices...)
		f.evalUnsequencedExprs(all, state, ec, recorded)

	case *ast.SliceExpr:
		f.evalUnsequencedExprs([]ast.Expr{e.X, e.Low, e.High, e.Max}, state, ec, recorded)

	case *ast.TypeAssertExpr:
		f.evalExpr(e.X, state, ec, recorded)

	case *ast.CompositeLit:
		f.evalUnsequencedExprs(e.Elts, state, ec, recorded)

	case *ast.KeyValueExpr:
		f.evalUnsequencedExprs([]ast.Expr{e.Key, e.Value}, state, ec, recorded)
	}
}

// evalUnsequencedExprs evaluates a sibling list of operands that Go does not
// sequence relative to each other: all calls, channel receives, and binary
// logical &&/|| run left-to-right in Phase 1, then remaining unsequenced
// dereferences are checked in Phase 2 with all Phase-1 initializations and
// transient kills hidden regardless of lexical slot order. Any post-report
// nonNil fact newly proved by a Phase-2 dereference is reverted if Phase 1
// ended with that variable killed, while Phase-1 end-state facts are restored
// after Phase 2 completes.
func (f *funcFlow) evalUnsequencedExprs(exprs []ast.Expr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	if !state.reachable || len(exprs) == 0 {
		return
	}
	if len(exprs) == 1 || !f.anyExprHasCallOrRecv(exprs) {
		for _, expr := range exprs {
			if !state.reachable {
				return
			}
			f.evalExpr(expr, state, ec, recorded)
		}
		return
	}
	f.evalPhasedExprs(exprs, nil, state, ec, recorded)
}

// phasedArgMask records pointer proofs and mutated variables introduced or
// transiently killed during Phase 1 of an unsequenced operand list so
// direct-IIFE parameter binding does not copy sibling-argument proofs or
// companion links onto unsequenced identifier arguments.
type phasedArgMask struct {
	nonNil           bitSet
	postReportNonNil bitSet
	knownNil         bitSet
	priorNilCheck    bitSet
	mutated          map[types.Object]bool
}

func (m phasedArgMask) isEmpty() bool {
	return m.nonNil.isEmpty() && m.postReportNonNil.isEmpty() && m.knownNil.isEmpty() && m.priorNilCheck.isEmpty() && len(m.mutated) == 0
}

func (f *funcFlow) applyPhasedArgMask(argState *flowState, mask phasedArgMask) {
	argState.nonNil.andNot(mask.nonNil)
	argState.policyTrusted.andNot(mask.nonNil)
	argState.defaultOnlyTrusted.andNot(mask.nonNil)
	argState.postReportNonNil.andNot(mask.postReportNonNil)
	argState.knownNil.andNot(mask.knownNil)
	argState.priorNilCheck.andNot(mask.priorNilCheck)
	mask.nonNil.forEach(func(pid pathID) {
		argState.onRevokeNonNilReseed(pid)
	})
	mask.priorNilCheck.forEach(func(pid pathID) {
		if ps, ok := argState.getPathPolicy(pid); ok {
			ps.checkBits &^= chkActiveMask
			ps.checkLine = 0
			if ps.tier >= Tier5BranchOrFallThrough {
				ps.clearActiveTier()
			}
			argState.setPathPolicy(pid, ps)
		}
	})
	for obj := range mask.mutated {
		if deps := f.paths.pathsDependingOnVar(obj); !deps.isEmpty() {
			argState.clearPathsLinks(deps)
			deps.forEach(func(pid pathID) {
				if ps, ok := argState.getPathPolicy(pid); ok {
					ps.checkBits &^= chkActiveMask
					ps.checkLine = 0
					if ps.tier >= Tier5BranchOrFallThrough {
						ps.clearActiveTier()
					}
					argState.setPathPolicy(pid, ps)
				}
			})
		}
		if len(argState.containers) > 0 || len(argState.sliceAliases) > 0 {
			var killedCIDs bitSet
			for cidIdx, cp := range f.containers.paths {
				if cp.root == obj || cp.usesIndexVar(obj) {
					cid := pathID(cidIdx)
					killedCIDs.set(cid)
					delete(argState.containers, cid)
				}
			}
			if len(argState.containers) == 0 {
				argState.containers = nil
			}
			if !killedCIDs.isEmpty() && len(argState.sliceAliases) > 0 {
				removeAliasesInMap(&argState.sliceAliases, killedCIDs)
			}
		}
		argState.clearKeyLinks(obj)
		argState.clearOkCompanionPolicy(obj)
	}
}

// phasedEval coordinates Go-spec two-phase evaluation for an unsequenced
// operand list (call arguments, binary/composite/index/slice/return/send
// operands, and assignment LHS/RHS expressions):
//   - Phase 1 executes sequenced operations left-to-right while tracking every
//     transient pointer kill and direct Phase-1 dereference proof.
//   - Phase 2 checks remaining unsequenced dereferences and comparisons with
//     only pointers whose nonNil/postReportNonNil/knownNil facts already held
//     before Phase 1 (or were unconditionally dereferenced directly in Phase 1),
//     remained valid through Phase 1, and were never killed at any point during
//     Phase 1 — hiding all Phase-1 inits, Phase-1 nil assignments, and
//     transient kills uniformly across all slots.
//   - Finalization reverts Phase-2 post-report proofs for pointers that Phase 1
//     ended with killed, and restores pointers that Phase 1 ended with non-nil,
//     post-report non-nil, or known-nil for subsequent statements.
type phasedEval struct {
	preNonNil     bitSet
	prePostReport bitSet
	preKnownNil   bitSet
	prePriorCheck bitSet
	killed        bitSet
	derefed       bitSet
	prevKilled    *bitSet
	prevDerefed   *bitSet
	phase1EndNN   bitSet
	phase1EndPR   bitSet
	phase1EndKN   bitSet
	hiddenNN      bitSet
	hiddenPT      bitSet
	hiddenDOT     bitSet
	hiddenPR      bitSet
	hiddenKN      bitSet
	phase2PrePR   bitSet
}

func (f *funcFlow) runPhasedEval(state *flowState, ec *evalCtx, phase1, phase2 func()) phasedArgMask {
	pe := phasedEval{
		preNonNil:     state.nonNil.clone(),
		prePostReport: state.postReportNonNil.clone(),
		preKnownNil:   state.knownNil.clone(),
		prePriorCheck: state.priorNilCheck.clone(),
		prevKilled:    ec.phase1Killed,
		prevDerefed:   ec.phase1Derefed,
	}
	prevRec := ec.recordedMut
	p1Mut := make(map[types.Object]bool)
	ec.phase1Killed = &pe.killed
	ec.phase1Derefed = &pe.derefed
	ec.recordedMut = p1Mut
	defer func() {
		ec.phase1Killed = pe.prevKilled
		ec.phase1Derefed = pe.prevDerefed
		ec.recordedMut = prevRec
	}()

	phase1()
	if pe.prevKilled != nil {
		pe.prevKilled.union(pe.killed)
	}
	if prevRec != nil {
		for obj := range p1Mut {
			prevRec[obj] = true
		}
	}
	if !state.reachable {
		return phasedArgMask{}
	}

	pe.phase1EndNN = state.nonNil.clone()
	availableNN := pe.preNonNil.clone()
	availableNN.intersect(pe.phase1EndNN)
	availableNN.andNot(pe.killed)

	pe.hiddenNN = pe.phase1EndNN.clone()
	pe.hiddenNN.andNot(availableNN)
	pe.hiddenPT = state.policyTrusted.clone()
	pe.hiddenPT.intersect(pe.hiddenNN)
	pe.hiddenDOT = state.defaultOnlyTrusted.clone()
	pe.hiddenDOT.intersect(pe.hiddenNN)

	pe.phase1EndPR = state.postReportNonNil.clone()
	phase1EndCovered := pe.phase1EndNN.clone()
	phase1EndCovered.union(pe.phase1EndPR)

	availablePR := pe.prePostReport.clone()
	availablePR.union(pe.derefed)
	availablePR.intersect(phase1EndCovered)
	availablePR.andNot(pe.killed)

	pe.hiddenPR = pe.phase1EndPR.clone()
	pe.hiddenPR.andNot(availablePR)

	pe.phase1EndKN = state.knownNil.clone()
	availableKN := pe.preKnownNil.clone()
	availableKN.intersect(pe.phase1EndKN)
	availableKN.andNot(pe.killed)

	pe.hiddenKN = pe.phase1EndKN.clone()
	pe.hiddenKN.andNot(availableKN)

	state.nonNil.andNot(pe.hiddenNN)
	state.policyTrusted.andNot(pe.hiddenNN)
	state.defaultOnlyTrusted.andNot(pe.hiddenNN)
	state.postReportNonNil.andNot(pe.hiddenPR)
	state.postReportNonNil.union(availablePR)
	state.knownNil.andNot(pe.hiddenKN)
	pe.phase2PrePR = state.postReportNonNil.clone()

	// Suspend enclosing Phase-1 trackers during Phase 2 so dereferences checked
	// under hidden bits do not leak directly into an enclosing Phase 1; net
	// unhidden proofs are propagated back after Phase 2 finishes.
	ec.phase1Killed = nil
	ec.phase1Derefed = nil
	ec.recordedMut = prevRec
	phase2()
	if !state.reachable {
		return phasedArgMask{}
	}

	if pe.prevDerefed != nil {
		netDerefed := pe.derefed.clone()
		netDerefed.intersect(phase1EndCovered)
		netDerefed.andNot(pe.killed)
		p2Added := state.postReportNonNil.clone()
		p2Added.andNot(pe.phase2PrePR)
		p2Added.andNot(pe.hiddenPR)
		p2Added.andNot(pe.hiddenNN)
		p2Added.andNot(pe.killed)
		netDerefed.union(p2Added)
		pe.prevDerefed.union(netDerefed)
	}

	endKilledNN := pe.killed.clone()
	endKilledNN.andNot(pe.phase1EndNN)
	state.nonNil.andNot(endKilledNN)
	state.policyTrusted.andNot(endKilledNN)
	state.defaultOnlyTrusted.andNot(endKilledNN)

	endKilledPR := pe.killed.clone()
	endKilledPR.andNot(pe.phase1EndPR)
	state.postReportNonNil.andNot(endKilledPR)

	tempAvailPR := availablePR.clone()
	tempAvailPR.andNot(pe.phase1EndPR)
	state.postReportNonNil.andNot(tempAvailPR)

	pe.hiddenNN.forEach(func(pid pathID) {
		if pe.hiddenDOT.has(pid) {
			state.setDefaultOnlyTrustedNonNil(pid)
		} else if pe.hiddenPT.has(pid) {
			state.setPolicyTrustedNonNil(pid)
		} else {
			state.setProvenNonNil(pid)
		}
	})
	state.postReportNonNil.union(pe.hiddenPR)
	pe.hiddenKN.forEach(func(pid pathID) {
		if !state.nonNil.has(pid) {
			state.knownNil.set(pid)
		}
	})

	hiddenPrior := state.priorNilCheck.clone()
	hiddenPrior.andNot(pe.prePriorCheck)
	mask := phasedArgMask{
		nonNil:           pe.hiddenNN.clone(),
		postReportNonNil: pe.hiddenPR.clone(),
		knownNil:         pe.hiddenKN.clone(),
		priorNilCheck:    hiddenPrior,
	}
	mask.nonNil.union(pe.killed)
	mask.postReportNonNil.union(pe.killed)
	mask.knownNil.union(pe.killed)
	if len(p1Mut) > 0 {
		mask.mutated = p1Mut
	}
	return mask
}

func (f *funcFlow) evalPhasedExprs(exprs []ast.Expr, callCallee *ast.CallExpr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) phasedArgMask {
	return f.runPhasedEval(state, ec, func() {
		for _, expr := range exprs {
			if !state.reachable {
				return
			}
			if expr == nil {
				continue
			}
			f.evalSequencedOps(expr, state, ec, recorded)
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
				f.evalCallCalleeRemaining(callCallee, state, ec, recorded)
			} else {
				f.evalRemainingOps(expr, state, ec, recorded)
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
func (f *funcFlow) evalSequencedOps(expr ast.Expr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	if expr == nil || !state.reachable {
		return
	}
	if tv, ok := f.info.Types[expr]; ok && tv.IsType() {
		return
	}
	switch e := expr.(type) {
	case *ast.FuncLit:
		if f.inCgoFile && isCgoSynthesizedFuncLit(e) {
			f.evalCgoFuncLit(e, state, ec, recorded)
		}
	case *ast.CallExpr:
		if isUnsafeNoEvalCall(f.info, e) || isUnevaluatedLenCapCall(f.info, e) {
			return
		}
		if isRealCall(f.info, e) || isMutatingBuiltinCall(f.info, e) {
			f.evalCallExpr(e, state, ec, recorded, true)
			return
		}
		for _, arg := range e.Args {
			if !state.reachable {
				return
			}
			f.evalSequencedOps(arg, state, ec, recorded)
		}
		if state.reachable {
			f.propagateCopyTaint(e, state)
		}
	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			f.evalExpr(e, state, ec, recorded)
			return
		}
		f.evalSequencedOps(e.X, state, ec, recorded)
		f.evalSequencedOps(e.Y, state, ec, recorded)
	case *ast.UnaryExpr:
		if e.Op == token.ARROW {
			f.evalExpr(e, state, ec, recorded)
			return
		}
		f.evalSequencedOps(e.X, state, ec, recorded)
	case *ast.StarExpr:
		f.evalSequencedOps(e.X, state, ec, recorded)
	case *ast.SelectorExpr:
		f.evalSequencedOps(e.X, state, ec, recorded)
	default:
		evalExprChildren(expr, state, func(child ast.Expr) {
			f.evalSequencedOps(child, state, ec, recorded)
		})
	}
}

// evalRemainingOps executes Phase 2 of unsequenced operand evaluation: checks
// dereferences and prior nil comparisons while skipping operations already
// evaluated completely by evalSequencedOps (including all &&/||).
func (f *funcFlow) evalRemainingOps(expr ast.Expr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	f.evalExprChain(expr, state, ec, recorded, true)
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
			if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) || isMutatingBuiltinCall(f.info, x) {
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
			if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
				return false
			}
			if isRealCall(f.info, x) || isMutatingBuiltinCall(f.info, x) {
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
