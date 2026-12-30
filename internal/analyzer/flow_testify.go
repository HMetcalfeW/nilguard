package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
)

const (
	testifyRequirePkg = "github.com/stretchr/testify/require"
	testifyAssertPkg  = "github.com/stretchr/testify/assert"
)

// testifyGuardKind classifies testify require/assert nil and error guards.
type testifyGuardKind uint8

const (
	testifyGuardNone testifyGuardKind = iota
	testifyRequireNotNil
	testifyRequireNil
	testifyRequireNoError
	testifyRequireTrue
	testifyRequireFalse
	testifyAssertNotNil
	testifyAssertNil
	testifyAssertNoError
	testifyAssertTrue
	testifyAssertFalse
)

// classifyTestifyCall recognizes github.com/stretchr/testify/require and
// github.com/stretchr/testify/assert NotNil/NotNilf/NoError/NoErrorf/True/
// Truef/False/Falsef calls, both as package functions and as (*Assertions)
// methods, returning the guard kind and the checked target expression.
func classifyTestifyCall(info *types.Info, call *ast.CallExpr) (testifyGuardKind, ast.Expr) {
	if info == nil || call == nil {
		return testifyGuardNone, nil
	}
	fn, sel := calleeFunc(info, call)
	if fn == nil || fn.Pkg() == nil {
		return testifyGuardNone, nil
	}

	pkgPath := stripVendor(fn.Pkg().Path())
	isRequire := pkgPath == testifyRequirePkg
	isAssert := pkgPath == testifyAssertPkg
	if !isRequire && !isAssert {
		return testifyGuardNone, nil
	}

	sig, _ := fn.Type().(*types.Signature)
	hasRecv := sig != nil && sig.Recv() != nil
	argIdx := 1
	if hasRecv {
		if !hasNamedType(sig.Recv().Type(), pkgPath, "Assertions") {
			return testifyGuardNone, nil
		}
		if sel != nil && sel.Kind() == types.MethodVal {
			// Method call (req.NotNil(p)): checked target is Args[0].
			// Method expression ((*Assertions).NotNil(req, p)): target is Args[1].
			argIdx = 0
		}
	}
	if len(call.Args) <= argIdx {
		return testifyGuardNone, nil
	}

	kind := matchTestifyMethodKind(isRequire, fn.Name())
	if kind == testifyGuardNone {
		return testifyGuardNone, nil
	}
	return kind, call.Args[argIdx]
}

func matchTestifyMethodKind(isRequire bool, name string) testifyGuardKind {
	switch name {
	case "NotNil", "NotNilf":
		if isRequire {
			return testifyRequireNotNil
		}
		return testifyAssertNotNil
	case "Nil", "Nilf":
		if isRequire {
			return testifyRequireNil
		}
		return testifyAssertNil
	case "NoError", "NoErrorf":
		if isRequire {
			return testifyRequireNoError
		}
		return testifyAssertNoError
	case "True", "Truef":
		if isRequire {
			return testifyRequireTrue
		}
		return testifyAssertTrue
	case "False", "Falsef":
		if isRequire {
			return testifyRequireFalse
		}
		return testifyAssertFalse
	default:
		return testifyGuardNone
	}
}

// isTestifyNewCall reports whether call invokes require.New or assert.New,
// which always allocate and return a non-nil *Assertions pointer.
func isTestifyNewCall(info *types.Info, call *ast.CallExpr) bool {
	fn, _ := calleeFunc(info, call)
	return isPkgFunc(fn, testifyRequirePkg, "New") || isPkgFunc(fn, testifyAssertPkg, "New")
}

// isTestifyAssertCall reports whether call invokes any function or
// (*Assertions) method from github.com/stretchr/testify/assert.
func isTestifyAssertCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	fn, _ := calleeFunc(info, call)
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	if stripVendor(fn.Pkg().Path()) != testifyAssertPkg {
		return false
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig != nil && sig.Recv() != nil {
		return hasNamedType(sig.Recv().Type(), testifyAssertPkg, "Assertions")
	}
	return true
}

// bareTestifyAssertCall returns the call expression if n is a bare
// statement-level testify assert.* call (*ast.ExprStmt), or nil otherwise.
func bareTestifyAssertCall(info *types.Info, n ast.Node) *ast.CallExpr {
	es, ok := n.(*ast.ExprStmt)
	if !ok {
		return nil
	}
	call, ok := unwrapParen(es.X).(*ast.CallExpr)
	if !ok || !isTestifyAssertCall(info, call) {
		return nil
	}
	return call
}

func (f *funcFlow) splitTestifyTargetArg(call *ast.CallExpr, targetArg ast.Expr) (headArgs, postArgs []ast.Expr, found bool) {
	for i, arg := range call.Args {
		if arg == targetArg {
			return call.Args[:i], call.Args[i+1:], true
		}
	}
	return nil, nil, false
}

func (f *funcFlow) evalTestifyBoolCall(call *ast.CallExpr, targetArg ast.Expr, in flowState, ec *evalCtx, recorded map[types.Object]bool) (flowState, flowState) {
	preArgs, postArgs, found := f.splitTestifyTargetArg(call, targetArg)
	if !found {
		cur := in.clone()
		f.evalExpr(call, &cur, ec, recorded)
		return cur, cur.clone()
	}
	cur := in.clone()
	f.evalCallCalleeAndArgs(call, preArgs, &cur, ec, recorded)
	if !cur.reachable {
		return flowState{}, flowState{}
	}
	if len(postArgs) == 0 {
		return f.cond(targetArg, cur, ec, recorded)
	}
	preCond := cur.clone()
	condMut := make(map[types.Object]bool)
	var whenTrue, whenFalse flowState
	condKilled := f.withKilledPaths(ec, func(subEC *evalCtx) {
		whenTrue, whenFalse = f.cond(targetArg, cur, subEC, condMut)
	})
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
		f.restoreUnmutatedPolicyTrusted(preCond, &postTarget, condMut, condKilled)
	}
	if !preCond.postReportNonNil.isEmpty() {
		f.restoreUnmutatedPostReportNonNil(preCond, &postTarget, condMut, condKilled)
	}
	postMut := make(map[types.Object]bool)
	postKilled := f.withKilledPaths(ec, func(subEC *evalCtx) {
		f.evalUnsequencedExprs(postArgs, &postTarget, subEC, postMut)
	})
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
	if ec != nil && (ec.emit || ec.trackPanicDerefs) && !f.exprHasSequencedOp(targetArg) {
		var killedPre flowState
		hasKilled := false
		killOnPre := func(obj types.Object) {
			if !hasKilled {
				killedPre = preCond.clone()
				hasKilled = true
			}
			f.killVar(&killedPre, obj, nil)
		}
		if ec.emit && !postKilled.isEmpty() {
			postKilled.forEach(func(pid pathID) {
				if (preCond.nonNil.has(pid) || preCond.postReportNonNil.has(pid)) &&
					!postTarget.nonNil.has(pid) && !postTarget.postReportNonNil.has(pid) {
					if !hasKilled {
						killedPre = preCond.clone()
						hasKilled = true
					}
					f.killPaths(&killedPre, singleBit(pid), nil)
				}
			})
		}
		if ec.emit && len(postMut) > 0 {
			for obj := range postMut {
				if pid, ok := f.paths.lookupVar(obj); ok &&
					(preCond.nonNil.has(pid) || preCond.postReportNonNil.has(pid)) &&
					!postTarget.nonNil.has(pid) && !postTarget.postReportNonNil.has(pid) {
					killOnPre(obj)
				}
			}
		}
		if ec.trackPanicDerefs && !preCond.provenNonNil().isEmpty() {
			lostHard := preCond.provenNonNil()
			lostHard.andNot(postTarget.provenNonNil())
			lostHard.forEach(func(pid pathID) {
				if obj := f.paths.objOf(pid); obj != nil {
					killOnPre(obj)
				}
			})
		}
		if hasKilled {
			recheckEC := &evalCtx{
				emit:                  ec.emit,
				hardOnly:              ec.hardOnly,
				suppressPriorNilCheck: ec.suppressPriorNilCheck,
				curBlock:              ec.curBlock,
				curNodeIdx:            ec.curNodeIdx,
				trackPanicDerefs:      ec.trackPanicDerefs,
				emitter:               ec.emitter,
				phase1a:               ec.phase1a,
			}
			f.cond(targetArg, killedPre, recheckEC, nil)
			if recheckEC.sawUnguardedDeref {
				ec.sawUnguardedDeref = true
			}
		}
	}
	if (!whenTrue.reachable || !whenFalse.reachable) && len(postMut) > 0 && targetArg != nil && !f.exprHasSequencedOp(targetArg) {
		for obj := range f.collectReferencedVars(targetArg) {
			if !postMut[obj] {
				continue
			}
			_, wasInfTrue := preCond.infeasibleTrueBools[obj]
			_, wasInfFalse := preCond.infeasibleFalseBools[obj]
			if wasInfTrue || wasInfFalse {
				return postTarget, postTarget.clone()
			}
		}
	}
	postHasCallOrRecv := f.anyExprHasCallOrRecv(postArgs)
	hardOnly := ec != nil && ec.hardOnly
	suppressPrior := ec != nil && ec.suppressPriorNilCheck
	applyPostToBranch := func(branch *flowState) {
		if !branch.reachable {
			return
		}
		branchMut := make(map[types.Object]bool)
		branchEC := &evalCtx{
			hardOnly:              hardOnly,
			suppressPriorNilCheck: suppressPrior,
		}
		f.evalUnsequencedExprs(postArgs, branch, branchEC, branchMut)
		if !branch.reachable {
			return
		}
		f.revokeTestifyPostArgRefinements(branch, preCond, targetArg, branchMut, postHasCallOrRecv, hardOnly)
	}
	applyPostToBranch(&whenTrue)
	applyPostToBranch(&whenFalse)
	return whenTrue, whenFalse
}

func (f *funcFlow) evalTestifyValueCall(call *ast.CallExpr, kind testifyGuardKind, targetArg ast.Expr, in flowState, ec *evalCtx, recorded map[types.Object]bool) (flowState, flowState) {
	_, postArgs, found := f.splitTestifyTargetArg(call, targetArg)
	if !found {
		cur := in.clone()
		f.evalExpr(call, &cur, ec, recorded)
		return cur, cur.clone()
	}
	postHasCallOrRecv := f.anyExprHasCallOrRecv(postArgs)
	hardOnly := ec != nil && ec.hardOnly
	suppressPrior := ec != nil && ec.suppressPriorNilCheck
	// Evaluate callee and ALL arguments (pre-target, target, and trailing
	// message args) ONCE on the pre-refinement state following Go's real
	// argument evaluation order, skipping target/link refinement if any
	// argument may mutate the target variable.
	cur := in.clone()
	argMut := make(map[types.Object]bool)
	argKilled := f.withKilledPaths(ec, func(subEC *evalCtx) {
		f.evalCallCalleeAndArgs(call, call.Args, &cur, subEC, argMut)
	})
	if recorded != nil {
		for obj := range argMut {
			recorded[obj] = true
		}
	}
	if !cur.reachable {
		return flowState{}, flowState{}
	}
	whenTrue, whenFalse := cur.clone(), cur.clone()
	applyPtrTestify := func(pid pathID, mutated bool, neqBranch, eqBranch *flowState) {
		if mutated {
			if !hardOnly && !suppressPrior {
				neqBranch.priorNilCheck.set(pid)
				eqBranch.priorNilCheck.set(pid)
			}
			return
		}
		if postHasCallOrRecv && f.pkgAndAddrTakenKnownNilTargets.has(pid) {
			if !hardOnly {
				if !suppressPrior {
					neqBranch.priorNilCheck.set(pid)
					eqBranch.priorNilCheck.set(pid)
				}
				neqBranch.setPolicyTrustedNonNil(pid)
				eqBranch.revokePolicyTrusted(pid)
				eqBranch.postReportNonNil.clear(pid)
				f.revokeContainerSoftElemOnNilCheck(f.paths.pathOf(pid), eqBranch)
			}
			return
		}
		f.applyNilComparePID(pid, eqBranch, neqBranch, hardOnly, suppressPrior)
	}
	switch kind {
	case testifyRequireNotNil, testifyAssertNotNil:
		if p, st := resolveNilComparePath(f.info, targetArg); st == pathOK {
			if pid, ok := f.paths.lookupPath(p); ok {
				applyPtrTestify(pid, p.usesAnyObj(argMut) || argKilled.has(pid), &whenTrue, &whenFalse)
			}
		}
	case testifyRequireNil, testifyAssertNil:
		if p, st := resolveNilComparePath(f.info, targetArg); st == pathOK {
			if pid, ok := f.paths.lookupPath(p); ok {
				applyPtrTestify(pid, p.usesAnyObj(argMut) || argKilled.has(pid), &whenFalse, &whenTrue)
			}
		}
		if id := baseIdentOf(targetArg); id != nil {
			if obj := f.info.ObjectOf(id); obj != nil && !argMut[obj] && !hardOnly && whenTrue.reachable {
				f.promoteErrLink(&whenTrue, obj)
			}
		}
	case testifyRequireNoError, testifyAssertNoError:
		if !hardOnly {
			if id := baseIdentOf(targetArg); id != nil {
				if obj := f.info.ObjectOf(id); obj != nil && !argMut[obj] {
					f.promoteErrLink(&whenTrue, obj)
				}
			}
		}
	}
	return whenTrue, whenFalse
}

func (f *funcFlow) revokeTestifyPostArgRefinements(branch *flowState, preCond flowState, targetArg ast.Expr, mut map[types.Object]bool, postHasCallOrRecv, hardOnly bool) {
	if !branch.reachable {
		return
	}
	if postHasCallOrRecv && len(f.escapedBoolObjs) > 0 && targetArg != nil && !f.exprHasSequencedOp(targetArg) {
		var demoteTargets, clearNilTargets bitSet
		for obj := range f.collectReferencedVars(targetArg) {
			if !f.escapedBoolObjs[obj] {
				continue
			}
			demoteTargets.union(preCond.provenOkLinks[obj])
			demoteTargets.union(preCond.provenFalseOkLinks[obj])
			clearNilTargets.union(preCond.trueNilLinks[obj])
			clearNilTargets.union(preCond.falseNilLinks[obj])
			if r, ok := preCond.errorsAsRestores[obj]; ok {
				if r.hardProvenNonNil {
					demoteTargets.set(r.target)
				}
				if r.knownNil {
					clearNilTargets.set(r.target)
				}
			}
		}
		demoteTargets.andNot(preCond.provenNonNil())
		if !demoteTargets.isEmpty() {
			branch.demoteEscapedProven(demoteTargets, hardOnly)
		}
		clearNilTargets.andNot(preCond.knownNil)
		if !clearNilTargets.isEmpty() {
			branch.knownNil.andNot(clearNilTargets)
		}
	}
	if len(mut) == 0 {
		return
	}
	revokeMap := func(m map[types.Object]bitSet, obj types.Object, proven bool) {
		if bs, ok := m[obj]; ok {
			bs.forEach(func(pid pathID) {
				if !preCond.nonNil.has(pid) {
					if proven {
						branch.nonNil.clear(pid)
						branch.policyTrusted.clear(pid)
						branch.defaultOnlyTrusted.clear(pid)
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
		revokeMap(preCond.defaultOkLinks, obj, false)
		revokeMap(preCond.defaultFalseOkLinks, obj, false)
		revokeMap(preCond.provenOkLinks, obj, true)
		revokeMap(preCond.provenFalseOkLinks, obj, true)
		if r, ok := preCond.errorsAsRestores[obj]; ok {
			if r.hardProvenNonNil && !preCond.isHardProvenNonNil(r.target) {
				if preCond.nonNil.has(r.target) {
					branch.policyTrusted.set(r.target)
				} else {
					branch.nonNil.clear(r.target)
					branch.policyTrusted.clear(r.target)
					branch.defaultOnlyTrusted.clear(r.target)
				}
			} else if r.policyTrusted && !preCond.nonNil.has(r.target) {
				branch.revokePolicyTrusted(r.target)
			}
			if r.knownNil && !preCond.knownNil.has(r.target) {
				branch.knownNil.clear(r.target)
			}
		}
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
					branch.defaultOnlyTrusted.clear(pid)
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
