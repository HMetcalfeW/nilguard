package corpus

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"strings"
)

// IneligibleGuard records a standalone nil guard excluded from recall scoring
// because nilguard is not expected to report a diagnostic when it is deleted
// (for example, trusted types, non-nil origins, or redundant guards).
type IneligibleGuard struct {
	Site   GuardSite
	Reason string
}

var (
	errorInterfaceType = types.Universe.Lookup("error").Type().Underlying().(*types.Interface)

	builtinTrustedTypes = map[string]bool{
		"*net/http.Request": true,
		"*testing.T":        true,
		"*testing.B":        true,
		"*testing.F":        true,
		"*testing.M":        true,
		"*testing.PB":       true,
	}

	nonNilConstructors = map[string]map[string]bool{
		"github.com/aws/aws-sdk-go-v2/aws": {
			"String":  true,
			"Int32":   true,
			"Int64":   true,
			"Bool":    true,
			"Float32": true,
			"Float64": true,
			"Time":    true,
		},
		"github.com/aws/aws-sdk-go/aws": {
			"String":  true,
			"Int32":   true,
			"Int64":   true,
			"Bool":    true,
			"Float32": true,
			"Float64": true,
			"Time":    true,
		},
		"k8s.io/utils/ptr": {
			"To": true,
		},
	}
)

// ptrFacts records dominating facts known to hold for a pointer variable at a
// specific point in a function body along every execution path from entry.
type ptrFacts struct {
	nonNilOrigin string
	fromErrVar   *types.Var
	errGuarded   bool
	nilGuarded   bool
	dereferenced bool
}

func buildTrustedTypeSet(extra []string) map[string]bool {
	set := maps.Clone(builtinTrustedTypes)
	for _, t := range extra {
		if trimmed := strings.TrimSpace(t); trimmed != "" {
			set[trimmed] = true
		}
	}
	return set
}

func trustedTypeReason(v *types.Var, trusted map[string]bool) string {
	if v == nil || v.Type() == nil {
		return ""
	}
	ptr, ok := v.Type().Underlying().(*types.Pointer)
	if !ok {
		return ""
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return ""
	}
	canon := "*" + named.Obj().Pkg().Path() + "." + named.Obj().Name()
	if trusted[canon] {
		return "trusted type " + canon
	}
	return ""
}

func classifyGuardIneligibility(
	info *types.Info,
	ptrObj *types.Var,
	facts map[*types.Var]ptrFacts,
	trailing []ast.Stmt,
	trusted map[string]bool,
) string {
	if reason := trustedTypeReason(ptrObj, trusted); reason != "" {
		return reason
	}
	if pf, ok := facts[ptrObj]; ok {
		if pf.nonNilOrigin != "" {
			return "non-nil origin: " + pf.nonNilOrigin
		}
		if pf.errGuarded {
			return "pointer from error-checked (T, error) call"
		}
		if pf.nilGuarded {
			return "already guarded by dominating nil check"
		}
		if pf.dereferenced {
			return "already dereferenced before guard"
		}
	}
	return postGuardIneligibleReason(info, trailing, ptrObj)
}

func postGuardIneligibleReason(info *types.Info, trailing []ast.Stmt, target *types.Var) string {
	for _, stmt := range trailing {
		if isDominatingEarlyNilGuard(info, stmt, target) {
			return "redundant before subsequent nil check"
		}
		if reason, ok := stmtReassignsGuaranteedNonNil(info, stmt, target); ok {
			return "reassigned to " + reason + " before dereference"
		}
		if nodeHasUnprotectedDeref(info, stmt, target) {
			return ""
		}
	}
	return "subsequent dereference independently nil-guarded"
}

func isDominatingEarlyNilGuard(info *types.Info, stmt ast.Stmt, target *types.Var) bool {
	ifStmt, ok := stmt.(*ast.IfStmt)
	if !ok || ifStmt.Init != nil || ifStmt.Else != nil {
		return false
	}
	return blockExitsEarly(info, ifStmt.Body) &&
		condImpliesNilState(info, ifStmt.Cond, target, false, true) &&
		!nodeHasUnprotectedDeref(info, ifStmt.Cond, target)
}

func stmtReassignsGuaranteedNonNil(info *types.Info, stmt ast.Stmt, target *types.Var) (string, bool) {
	assign, ok := stmt.(*ast.AssignStmt)
	if !ok || assign.Tok != token.ASSIGN || len(assign.Lhs) != len(assign.Rhs) {
		return "", false
	}
	for _, rhs := range assign.Rhs {
		if nodeHasUnprotectedDeref(info, rhs, target) {
			return "", false
		}
	}
	for _, lhs := range assign.Lhs {
		if _, isID := unwrapParens(lhs).(*ast.Ident); !isID && nodeHasUnprotectedDeref(info, lhs, target) {
			return "", false
		}
	}
	for i, lhs := range assign.Lhs {
		if identIsVar(info, unwrapParens(lhs), target) {
			if reason := guaranteedNonNilOrigin(info, assign.Rhs[i]); reason != "" {
				return reason, true
			}
		}
	}
	return "", false
}

func stmtListHasUnprotectedDeref(info *types.Info, stmts []ast.Stmt, target *types.Var) bool {
	for _, stmt := range stmts {
		if isDominatingEarlyNilGuard(info, stmt, target) {
			return false
		}
		if _, ok := stmtReassignsGuaranteedNonNil(info, stmt, target); ok {
			return false
		}
		if nodeHasUnprotectedDeref(info, stmt, target) {
			return true
		}
	}
	return false
}

func nodeHasUnprotectedDeref(info *types.Info, node ast.Node, target *types.Var) bool {
	if node == nil {
		return false
	}
	found := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				if nodeHasUnprotectedDeref(info, x.X, target) {
					found = true
					return false
				}
				if !condImpliesNilState(info, x.X, target, x.Op == token.LAND, true) &&
					nodeHasUnprotectedDeref(info, x.Y, target) {
					found = true
				}
				return false
			}
		case *ast.IfStmt:
			if nodeHasUnprotectedDeref(info, x.Init, target) ||
				nodeHasUnprotectedDeref(info, x.Cond, target) {
				found = true
				return false
			}
			if !condImpliesNilState(info, x.Cond, target, true, true) &&
				x.Body != nil && stmtListHasUnprotectedDeref(info, x.Body.List, target) {
				found = true
				return false
			}
			if !condImpliesNilState(info, x.Cond, target, false, true) &&
				nodeHasUnprotectedDeref(info, x.Else, target) {
				found = true
			}
			return false
		case *ast.BlockStmt:
			if stmtListHasUnprotectedDeref(info, x.List, target) {
				found = true
			}
			return false
		}
		if isDerefOfVar(info, n, target) {
			found = true
			return false
		}
		return true
	})
	return found
}

func updateFactsForSimpleStmt(info *types.Info, facts map[*types.Var]ptrFacts, stmt ast.Stmt) {
	if stmt == nil {
		return
	}
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		for _, rhs := range s.Rhs {
			recordUnconditionalDerefs(info, facts, rhs)
			invalidateAddrTakenVars(info, facts, rhs)
		}
		for _, lhs := range s.Lhs {
			if _, isID := unwrapParens(lhs).(*ast.Ident); !isID {
				recordUnconditionalDerefs(info, facts, lhs)
			}
		}
		applyAssignFacts(info, facts, s.Lhs, s.Rhs)
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok || len(vs.Values) == 0 {
				continue
			}
			for _, val := range vs.Values {
				recordUnconditionalDerefs(info, facts, val)
				invalidateAddrTakenVars(info, facts, val)
			}
			lhs := make([]ast.Expr, len(vs.Names))
			for i, name := range vs.Names {
				lhs[i] = name
			}
			applyAssignFacts(info, facts, lhs, vs.Values)
		}
	case *ast.ExprStmt:
		recordUnconditionalDerefs(info, facts, s.X)
		invalidateAddrTakenVars(info, facts, s.X)
	case *ast.ReturnStmt:
		for _, r := range s.Results {
			recordUnconditionalDerefs(info, facts, r)
			invalidateAddrTakenVars(info, facts, r)
		}
	case *ast.SendStmt:
		recordUnconditionalDerefs(info, facts, s.Chan)
		recordUnconditionalDerefs(info, facts, s.Value)
		invalidateAddrTakenVars(info, facts, s.Value)
	case *ast.IncDecStmt:
		recordUnconditionalDerefs(info, facts, s.X)
	}
}

func applyAssignFacts(info *types.Info, facts map[*types.Var]ptrFacts, lhs, rhs []ast.Expr) {
	for _, l := range lhs {
		if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
			if v, ok := info.ObjectOf(id).(*types.Var); ok {
				invalidateVarFacts(facts, v)
			}
		}
	}

	if len(lhs) >= 2 && len(rhs) == 1 {
		if _, isCall := unwrapParens(rhs[0]).(*ast.CallExpr); isCall {
			lastID, ok := unwrapParens(lhs[len(lhs)-1]).(*ast.Ident)
			if !ok || lastID.Name == "_" {
				return
			}
			errVar, ok := info.ObjectOf(lastID).(*types.Var)
			if !ok || !isErrorType(errVar.Type()) {
				return
			}
			for _, l := range lhs[:len(lhs)-1] {
				if ptrVar, ok := isPointerVar(info, unwrapParens(l)); ok {
					facts[ptrVar] = ptrFacts{fromErrVar: errVar}
				}
			}
		}
		return
	}

	if len(lhs) != len(rhs) {
		return
	}
	for i, l := range lhs {
		ptrVar, ok := isPointerVar(info, unwrapParens(l))
		if !ok {
			continue
		}
		if reason := guaranteedNonNilOrigin(info, rhs[i]); reason != "" {
			facts[ptrVar] = ptrFacts{nonNilOrigin: reason}
		}
	}
}

func invalidateVarFacts(facts map[*types.Var]ptrFacts, v *types.Var) {
	delete(facts, v)
	for ptrVar, pf := range facts {
		if pf.fromErrVar == v {
			pf.fromErrVar = nil
			pf.errGuarded = false
			facts[ptrVar] = pf
		}
	}
}

func invalidateMutatedVars(info *types.Info, facts map[*types.Var]ptrFacts, node ast.Node) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						invalidateVarFacts(facts, v)
					}
				}
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						invalidateVarFacts(facts, v)
					}
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id, ok := unwrapParens(x.X).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						invalidateVarFacts(facts, v)
					}
				}
			}
		}
		return true
	})
}

func invalidateAddrTakenVars(info *types.Info, facts map[*types.Var]ptrFacts, expr ast.Expr) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		u, ok := n.(*ast.UnaryExpr)
		if !ok || u.Op != token.AND {
			return true
		}
		if id, ok := unwrapParens(u.X).(*ast.Ident); ok {
			if v, ok := info.ObjectOf(id).(*types.Var); ok {
				invalidateVarFacts(facts, v)
			}
		}
		return true
	})
}

func recordUnconditionalDerefs(info *types.Info, facts map[*types.Var]ptrFacts, expr ast.Expr) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				recordUnconditionalDerefs(info, facts, x.X)
				return false
			}
		}
		if v := derefedPointerVar(info, n); v != nil {
			pf := facts[v]
			pf.dereferenced = true
			facts[v] = pf
		}
		return true
	})
}

func derefedPointerVar(info *types.Info, n ast.Node) *types.Var {
	var base ast.Expr
	requireArrayPtr := false
	switch x := n.(type) {
	case *ast.StarExpr:
		base = x.X
	case *ast.SelectorExpr:
		base = x.X
	case *ast.IndexExpr:
		base = x.X
		requireArrayPtr = true
	case *ast.SliceExpr:
		base = x.X
		requireArrayPtr = true
	default:
		return nil
	}
	v, ok := isPointerVar(info, unwrapParens(base))
	if !ok {
		return nil
	}
	if requireArrayPtr && !isArrayPointer(v.Type()) {
		return nil
	}
	return v
}

func applyCondTrueFacts(info *types.Info, facts map[*types.Var]ptrFacts, cond ast.Expr) {
	for _, ptrVar := range collectCondImpliedNonNilPtrs(info, cond, true) {
		pf := facts[ptrVar]
		pf.nilGuarded = true
		facts[ptrVar] = pf
	}
	for ptrVar, pf := range facts {
		if pf.fromErrVar != nil && condImpliesNilState(info, cond, pf.fromErrVar, true, false) {
			pf.errGuarded = true
			facts[ptrVar] = pf
		}
	}
}

func applyCondFalseFacts(info *types.Info, facts map[*types.Var]ptrFacts, cond ast.Expr) {
	for _, ptrVar := range collectCondImpliedNonNilPtrs(info, cond, false) {
		pf := facts[ptrVar]
		pf.nilGuarded = true
		facts[ptrVar] = pf
	}
	for ptrVar, pf := range facts {
		if pf.fromErrVar != nil && condImpliesNilState(info, cond, pf.fromErrVar, false, false) {
			pf.errGuarded = true
			facts[ptrVar] = pf
		}
	}
}

func collectCondImpliedNonNilPtrs(info *types.Info, expr ast.Expr, condTrue bool) []*types.Var {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondImpliedNonNilPtrs(info, e.X, !condTrue)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondImpliedNonNilPtrs(info, e.X, condTrue)
			right := collectCondImpliedNonNilPtrs(info, e.Y, condTrue)
			return append(left, right...)
		}
		wantOp := token.EQL
		if condTrue {
			wantOp = token.NEQ
		}
		if v := matchPtrNilComparison(info, e, wantOp); v != nil {
			return []*types.Var{v}
		}
	}
	return nil
}

// condImpliesNilState reports whether expr evaluating to condTrue guarantees
// target is non-nil (when wantNonNil is true) or nil (when wantNonNil is false).
func condImpliesNilState(info *types.Info, expr ast.Expr, target *types.Var, condTrue, wantNonNil bool) bool {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return condImpliesNilState(info, e.X, target, !condTrue, wantNonNil)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			return condImpliesNilState(info, e.X, target, condTrue, wantNonNil) ||
				condImpliesNilState(info, e.Y, target, condTrue, wantNonNil)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			return condImpliesNilState(info, e.X, target, condTrue, wantNonNil) &&
				condImpliesNilState(info, e.Y, target, condTrue, wantNonNil)
		}
		wantOp := token.EQL
		if condTrue == wantNonNil {
			wantOp = token.NEQ
		}
		return matchVarNilComparison(info, e, wantOp, target)
	}
	return false
}

func matchPtrNilComparison(info *types.Info, bin *ast.BinaryExpr, wantOp token.Token) *types.Var {
	if bin.Op != wantOp {
		return nil
	}
	if isNilExpr(info, bin.Y) {
		if v, ok := isPointerVar(info, unwrapParens(bin.X)); ok {
			return v
		}
	}
	if isNilExpr(info, bin.X) {
		if v, ok := isPointerVar(info, unwrapParens(bin.Y)); ok {
			return v
		}
	}
	return nil
}

func matchVarNilComparison(info *types.Info, bin *ast.BinaryExpr, wantOp token.Token, target *types.Var) bool {
	if bin.Op != wantOp {
		return false
	}
	return (isNilExpr(info, bin.Y) && identIsVar(info, unwrapParens(bin.X), target)) ||
		(isNilExpr(info, bin.X) && identIsVar(info, unwrapParens(bin.Y), target))
}

func guaranteedNonNilOrigin(info *types.Info, expr ast.Expr) string {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if _, isStar := unwrapParens(e.X).(*ast.StarExpr); !isStar {
				return "address-of expression (&...)"
			}
		}
	case *ast.CallExpr:
		if isBuiltinNewCall(info, e) {
			return "new(...) allocation"
		}
		if ctor := nonNilConstructorName(info, e); ctor != "" {
			return "non-nil constructor " + ctor
		}
	}
	return ""
}

func isBuiltinNewCall(info *types.Info, call *ast.CallExpr) bool {
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || id.Name != "new" {
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	return ok && builtin.Name() == "new"
}

func nonNilConstructorName(info *types.Info, call *ast.CallExpr) string {
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil {
		return ""
	}
	names := nonNilConstructors[fn.Pkg().Path()]
	if names != nil && names[fn.Name()] {
		return fn.Pkg().Path() + "." + fn.Name()
	}
	return ""
}

func calledFunc(info *types.Info, fun ast.Expr) *types.Func {
	fun = unwrapParens(fun)
	switch f := fun.(type) {
	case *ast.IndexExpr:
		fun = unwrapParens(f.X)
	case *ast.IndexListExpr:
		fun = unwrapParens(f.X)
	}
	var id *ast.Ident
	switch f := fun.(type) {
	case *ast.SelectorExpr:
		id = f.Sel
	case *ast.Ident:
		id = f
	default:
		return nil
	}
	fn, _ := info.ObjectOf(id).(*types.Func)
	return fn
}

func blockExitsEarly(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil || len(body.List) == 0 {
		return false
	}
	switch last := body.List[len(body.List)-1].(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.BranchStmt:
		return last.Tok == token.BREAK || last.Tok == token.CONTINUE || last.Tok == token.GOTO
	case *ast.ExprStmt:
		return isPanicCall(info, last.X)
	}
	return false
}

func isErrorType(t types.Type) bool {
	if t == nil {
		return false
	}
	return types.Implements(t, errorInterfaceType)
}

func identIsVar(info *types.Info, expr ast.Expr, target *types.Var) bool {
	id, ok := expr.(*ast.Ident)
	return ok && info.ObjectOf(id) == target
}

func isBlankIdent(expr ast.Expr) bool {
	id, ok := expr.(*ast.Ident)
	return ok && id.Name == "_"
}

func isArrayPointer(t types.Type) bool {
	_, ok := arrayPointerElem(t)
	return ok
}

func arrayPointerElem(t types.Type) (*types.Array, bool) {
	if t == nil {
		return nil, false
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return nil, false
	}
	arr, ok := ptr.Elem().Underlying().(*types.Array)
	return arr, ok
}

func isUnsafeCompileTimeCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	var id *ast.Ident
	switch fn := unwrapParens(call.Fun).(type) {
	case *ast.SelectorExpr:
		id = fn.Sel
	case *ast.Ident:
		id = fn
	default:
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	if !ok {
		return false
	}
	switch builtin.Name() {
	case "Sizeof", "Alignof", "Offsetof":
		return true
	default:
		return false
	}
}

func isNonPanickingLenCapCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil || len(call.Args) != 1 {
		return false
	}
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	if !ok || (builtin.Name() != "len" && builtin.Name() != "cap") {
		return false
	}
	if tv, ok := info.Types[call]; ok && tv.Value != nil {
		return true
	}
	return false
}

func hasNonPanickingUse(info *types.Info, trailing []ast.Stmt, target *types.Var) bool {
	for _, stmt := range trailing {
		if stmtHasNonPanickingUse(info, stmt, target) {
			return true
		}
	}
	return false
}

func stmtHasNonPanickingUse(info *types.Info, stmt ast.Stmt, target *types.Var) bool {
	found := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				if nodeMentionsVar(info, x, target) {
					found = true
				}
				return false
			}
		case *ast.RangeStmt:
			if isArrayPointer(target.Type()) && identIsVar(info, unwrapParens(x.X), target) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func nodeMentionsVar(info *types.Info, node ast.Node, target *types.Var) bool {
	found := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if id, ok := n.(*ast.Ident); ok && info.ObjectOf(id) == target {
			found = true
			return false
		}
		return true
	})
	return found
}
