package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/analysis"
)

// pkgSummary holds immutable, deterministic per-package interprocedural
// summaries built once per analysis pass and shared read-only across workers.
type pkgSummary struct {
	// nilSafeReceivers records same-package pointer-receiver methods (keyed by
	// fn.Origin()) whose body explicitly guards against a nil receiver before
	// any dereference.
	nilSafeReceivers map[*types.Func]bool

	// nonNilReturnPos maps each same-package function or method (keyed by
	// fn.Origin()) to a 64-bit mask where bit i is set iff return position i
	// is guaranteed non-nil on every return statement in the body.
	nonNilReturnPos map[*types.Func]uint64
}

func (s *pkgSummary) isNilSafeReceiver(fn *types.Func) bool {
	return s != nil && fn != nil && s.nilSafeReceivers[fn.Origin()]
}

func (s *pkgSummary) hasNonNilReturn(fn *types.Func, pos int) bool {
	if s == nil || fn == nil || pos < 0 || pos >= 64 {
		return false
	}
	return s.nonNilReturnPos[fn.Origin()]&(uint64(1)<<pos) != 0
}

// IsStdlibNonNilFunc reports whether fn is a standard-library package-level
// function guaranteed to return a non-nil pointer, map, or interface value.
func IsStdlibNonNilFunc(fn *types.Func) bool {
	if fn == nil {
		return false
	}
	fn = fn.Origin()
	if fn.Pkg() == nil {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() != nil {
		return false
	}
	switch stripVendor(fn.Pkg().Path()) {
	case "log/slog", "log":
		return fn.Name() == "Default"
	case "net/http":
		return fn.Name() == "NewServeMux"
	case "bytes":
		switch fn.Name() {
		case "NewBuffer", "NewBufferString", "NewReader":
			return true
		}
	case "strings":
		return fn.Name() == "NewReader" || fn.Name() == "NewReplacer"
	case "sync":
		return fn.Name() == "NewCond"
	case "regexp":
		return fn.Name() == "MustCompile" || fn.Name() == "MustCompilePOSIX"
	case "context":
		return fn.Name() == "Background" || fn.Name() == "TODO"
	case "errors":
		return fn.Name() == "New"
	case "fmt":
		return fn.Name() == "Errorf"
	case "time":
		return fn.Name() == "NewTimer" || fn.Name() == "NewTicker"
	case "bufio":
		switch fn.Name() {
		case "NewReader", "NewReaderSize", "NewWriter", "NewWriterSize", "NewScanner":
			return true
		}
	case "flag":
		return fn.Name() == "NewFlagSet"
	case "encoding/json":
		return fn.Name() == "NewEncoder" || fn.Name() == "NewDecoder"
	}
	return false
}

func isStdlibNonNilCall(info *types.Info, call *ast.CallExpr) bool {
	fn, _ := calleeFunc(info, call)
	return IsStdlibNonNilFunc(fn)
}

// isGuaranteedNonNilExprWithSummary extends isGuaranteedNonNilExpr with
// same-package non-nil return summaries (including pointer/map type conversions
// wrapping such calls).
func isGuaranteedNonNilExprWithSummary(info *types.Info, expr ast.Expr, summary *pkgSummary) bool {
	if isGuaranteedNonNilExpr(info, expr) {
		return true
	}
	if info == nil || summary == nil || expr == nil {
		return false
	}
	for {
		expr = unwrapParen(expr)
		call, ok := expr.(*ast.CallExpr)
		if !ok {
			return false
		}
		if tv, okT := info.Types[call.Fun]; okT && tv.IsType() && len(call.Args) == 1 {
			if !isPointerType(tv.Type) && !isMapType(tv.Type) {
				return false
			}
			expr = call.Args[0]
			continue
		}
		fn, _ := calleeFunc(info, call)
		return summary.hasNonNilReturn(fn, 0)
	}
}

// isProvablyNonNilErrExprWithSummary reports whether expr is guaranteed to
// produce a non-nil error value via either the closed error expression list or
// a same-package single-return error constructor summary.
func isProvablyNonNilErrExprWithSummary(info *types.Info, expr ast.Expr, pkgVars *pkgVarIndex, summary *pkgSummary) bool {
	if info == nil || expr == nil {
		return false
	}
	if isClosedProvablyNonNilErrExpr(info, expr, pkgVars) {
		return true
	}
	if summary == nil {
		return false
	}
	expr = unwrapParen(expr)
	call, ok := expr.(*ast.CallExpr)
	if !ok {
		return false
	}
	if tv, okT := info.Types[call.Fun]; okT && tv.IsType() && len(call.Args) == 1 {
		if _, isIface := types.Unalias(tv.Type).Underlying().(*types.Interface); isIface {
			return isProvablyNonNilErrExprWithSummary(info, call.Args[0], pkgVars, summary)
		}
		return false
	}
	fn, _ := calleeFunc(info, call)
	if fn == nil {
		return false
	}
	if isPkgFunc(fn, "errors", "Join") {
		if call.Ellipsis.IsValid() {
			return false
		}
		for _, arg := range call.Args {
			if isProvablyNonNilErrExprWithSummary(info, arg, pkgVars, summary) {
				return true
			}
		}
		return false
	}
	return summary.hasNonNilReturn(fn, 0)
}

type summaryLocalWrite struct {
	expr    ast.Expr // single-value RHS or call expression for multi-return
	multi   bool     // true when assigned from slot of multi-return call
	slot    int
	unknown bool // zero-init, range, type-switch, or non-call multi-assign
}

type summaryFuncInfo struct {
	fn          *types.Func
	origin      *types.Func
	sig         *types.Signature
	numResults  int
	isSingleErr bool
	returns     []*ast.ReturnStmt
	localWrites map[*types.Var][]summaryLocalWrite
	disqualVars map[*types.Var]bool
}

// CollectNilSafeReceiverMethods returns the set of same-package pointer-receiver
// methods (keyed by fn.Origin()) proven nil-safe by leading receiver guards.
// Used internally by internal/corpus to classify calls to proven nil-safe
// methods as non-panicking operations.
func CollectNilSafeReceiverMethods(info *types.Info, files []*ast.File) map[*types.Func]bool {
	if info == nil || len(files) == 0 {
		return nil
	}
	out := make(map[*types.Func]bool)
	for _, file := range files {
		if file == nil {
			continue
		}
		for _, decl := range file.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || fd.Body == nil || fd.Name == nil {
				continue
			}
			fn, ok := info.Defs[fd.Name].(*types.Func)
			if !ok || fn == nil {
				continue
			}
			if isNilSafeMethodDecl(info, fd, fn) {
				out[fn.Origin()] = true
			}
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// buildPkgSummary scans all function and method declarations in pass.Files to
// compute nil-safe pointer-receiver methods and guaranteed non-nil return
// positions via a deterministic least fixed-point.
func buildPkgSummary(pass *analysis.Pass) *pkgSummary {
	sum := &pkgSummary{
		nilSafeReceivers: make(map[*types.Func]bool),
		nonNilReturnPos:  make(map[*types.Func]uint64),
	}
	if pass == nil || pass.TypesInfo == nil {
		return sum
	}
	info := pass.TypesInfo

	var funcs []*summaryFuncInfo
	for _, file := range pass.Files {
		if file == nil {
			continue
		}
		for _, decl := range file.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || fd.Body == nil || fd.Name == nil {
				continue
			}
			fn, ok := info.Defs[fd.Name].(*types.Func)
			if !ok || fn == nil {
				continue
			}
			if isNilSafeMethodDecl(info, fd, fn) {
				sum.nilSafeReceivers[fn.Origin()] = true
			}
			if fi := collectSummaryFuncInfo(info, fd, fn); fi != nil {
				funcs = append(funcs, fi)
			}
		}
	}

	// Compute least fixed-point over same-package non-nil return positions.
	for changed := true; changed; {
		changed = false
		for _, fi := range funcs {
			localNonNil := computeSummaryLocalNonNil(info, fi, sum.nonNilReturnPos)
			mask := sum.nonNilReturnPos[fi.origin]
			limit := min(fi.numResults, 64)
			for i := range limit {
				bit := uint64(1) << i
				if mask&bit != 0 {
					continue
				}
				resType := fi.sig.Results().At(i).Type()
				isErrPos := fi.isSingleErr && i == 0
				if !isPtrOrMapType(resType) && !isErrPos {
					continue
				}
				if allReturnsNonNilAt(info, fi, i, isErrPos, sum.nonNilReturnPos, localNonNil) {
					mask |= bit
					changed = true
				}
			}
			if mask != 0 {
				sum.nonNilReturnPos[fi.origin] = mask
			}
		}
	}
	return sum
}

// --- Nil-safe pointer-receiver detection ---

func isNilSafeMethodDecl(info *types.Info, fd *ast.FuncDecl, fn *types.Func) bool {
	if fd.Recv == nil || len(fd.Recv.List) != 1 || fd.Body == nil {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil || !isPointerType(sig.Recv().Type()) {
		return false
	}
	recvField := fd.Recv.List[0]
	if len(recvField.Names) != 1 || recvField.Names[0] == nil || recvField.Names[0].Name == "_" {
		return false
	}
	recvObj, ok := info.Defs[recvField.Names[0]].(*types.Var)
	if !ok || recvObj == nil {
		return false
	}
	stmts := nonEmptyStmts(fd.Body.List)
	if len(stmts) == 0 {
		return false
	}

	// Skip leading statements that do not reference recvObj at all, rejecting
	// any goto before the guard that could jump past it.
	idx := 0
	for idx < len(stmts) && !nodeRefsObj(info, stmts[idx], recvObj) {
		if nodeHasGoto(stmts[idx]) {
			return false
		}
		idx++
	}
	if idx >= len(stmts) {
		return false
	}

	switch stmt := stmts[idx].(type) {
	case *ast.IfStmt:
		return isNilSafeLeadingIf(info, stmt, stmts[idx+1:], recvObj)
	case *ast.ReturnStmt:
		return idx == len(stmts)-1 && isNilSafeReturnStmt(info, stmt, recvObj)
	default:
		return false
	}
}

func nodeHasGoto(node ast.Node) bool {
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
		case *ast.BranchStmt:
			if x.Tok == token.GOTO {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func nonEmptyStmts(list []ast.Stmt) []ast.Stmt {
	out := make([]ast.Stmt, 0, len(list))
	for _, s := range list {
		if _, empty := s.(*ast.EmptyStmt); !empty && s != nil {
			out = append(out, s)
		}
	}
	return out
}

func isNilSafeLeadingIf(info *types.Info, ifStmt *ast.IfStmt, trailing []ast.Stmt, recvObj types.Object) bool {
	if ifStmt.Init != nil && nodeRefsObj(info, ifStmt.Init, recvObj) {
		return false
	}
	// Pattern A1a: `if r == nil { ...; return ... }` (or `if r == nil || ... { ...; return ... }`).
	if isRecvNilGuardCondition(info, ifStmt.Cond, recvObj, true) {
		return blockAlwaysReturns(ifStmt.Body) && !nodeHasGoto(ifStmt.Body) && !nodeMayDerefObj(info, ifStmt.Body, recvObj)
	}
	// Pattern A1b: `if r != nil { ... }` covering the body (with safe optional else & trailing stmts)
	// or `if r != nil { ... } else { ...; return ... }`.
	if isRecvNilGuardCondition(info, ifStmt.Cond, recvObj, false) {
		if ifStmt.Else != nil && (nodeHasGoto(ifStmt.Else) || nodeMayDerefObj(info, ifStmt.Else, recvObj)) {
			return false
		}
		if ifStmt.Else != nil && stmtAlwaysReturns(ifStmt.Else) {
			return true
		}
		for _, s := range trailing {
			if nodeMayDerefObj(info, s, recvObj) {
				return false
			}
		}
		return true
	}
	return false
}

func isNilSafeReturnStmt(info *types.Info, ret *ast.ReturnStmt, recvObj types.Object) bool {
	if len(ret.Results) == 0 {
		return false
	}
	hasCheck := false
	for _, res := range ret.Results {
		if !isRecvNilSafeReturnExpr(info, res, recvObj) {
			return false
		}
		if exprHasRecvNilCompare(info, res, recvObj) {
			hasCheck = true
		}
	}
	return hasCheck
}

func isRecvNilSafeReturnExpr(info *types.Info, expr ast.Expr, recvObj types.Object) bool {
	if expr == nil {
		return true
	}
	if !nodeMayDerefObj(info, expr, recvObj) {
		return true
	}
	if isRecvNilGuardCondition(info, expr, recvObj, false) || isRecvNilGuardCondition(info, expr, recvObj, true) {
		return true
	}
	cur := unwrapParen(expr)
	if u, ok := cur.(*ast.UnaryExpr); ok && u.Op == token.NOT {
		return isRecvNilSafeReturnExpr(info, u.X, recvObj)
	}
	b, ok := cur.(*ast.BinaryExpr)
	if !ok {
		return false
	}
	switch b.Op {
	case token.LAND:
		if isRecvNilGuardCondition(info, b.X, recvObj, false) {
			return true
		}
		return isRecvNilSafeReturnExpr(info, b.X, recvObj) && isRecvNilSafeReturnExpr(info, b.Y, recvObj)
	case token.LOR:
		if isRecvNilGuardCondition(info, b.X, recvObj, true) {
			return true
		}
		return isRecvNilSafeReturnExpr(info, b.X, recvObj) && isRecvNilSafeReturnExpr(info, b.Y, recvObj)
	default:
		return false
	}
}

func isObjIdent(info *types.Info, expr ast.Expr, obj types.Object) bool {
	id := baseIdentOf(expr)
	return id != nil && info.Uses[id] == obj
}

func isRecvNilCompare(info *types.Info, expr ast.Expr, recvObj types.Object) (isEqNil bool, ok bool) {
	cur := unwrapParen(expr)
	if u, isU := cur.(*ast.UnaryExpr); isU && u.Op == token.NOT {
		eq, matched := isRecvNilCompare(info, u.X, recvObj)
		return !eq, matched
	}
	b, isB := cur.(*ast.BinaryExpr)
	if !isB || (b.Op != token.EQL && b.Op != token.NEQ) {
		return false, false
	}
	if (isObjIdent(info, b.X, recvObj) && isNilExpr(info, b.Y)) ||
		(isObjIdent(info, b.Y, recvObj) && isNilExpr(info, b.X)) {
		return b.Op == token.EQL, true
	}
	return false, false
}

// isRecvNilGuardCondition reports whether expr deterministically short-circuits
// to true (wantEqNil=true) or false (wantEqNil=false) when recvObj == nil
// without dereferencing recvObj.
func isRecvNilGuardCondition(info *types.Info, expr ast.Expr, recvObj types.Object, wantEqNil bool) bool {
	if expr == nil {
		return false
	}
	cur := unwrapParen(expr)
	if eq, ok := isRecvNilCompare(info, cur, recvObj); ok {
		return eq == wantEqNil
	}
	if u, ok := cur.(*ast.UnaryExpr); ok && u.Op == token.NOT {
		return isRecvNilGuardCondition(info, u.X, recvObj, !wantEqNil)
	}
	b, ok := cur.(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if wantEqNil && b.Op == token.LOR {
		if isRecvNilGuardCondition(info, b.X, recvObj, true) {
			return true
		}
		return !nodeMayDerefObj(info, b.X, recvObj) && isRecvNilGuardCondition(info, b.Y, recvObj, true)
	}
	if !wantEqNil && b.Op == token.LAND {
		if isRecvNilGuardCondition(info, b.X, recvObj, false) {
			return true
		}
		return !nodeMayDerefObj(info, b.X, recvObj) && isRecvNilGuardCondition(info, b.Y, recvObj, false)
	}
	return false
}

func exprHasRecvNilCompare(info *types.Info, expr ast.Expr, recvObj types.Object) bool {
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if found || n == nil {
			return false
		}
		if e, ok := n.(ast.Expr); ok {
			if _, matched := isRecvNilCompare(info, e, recvObj); matched {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func nodeRefsObj(info *types.Info, node ast.Node, obj types.Object) bool {
	if node == nil || obj == nil {
		return false
	}
	found := false
	ast.Inspect(node, func(n ast.Node) bool {
		if found || n == nil {
			return false
		}
		if id, ok := n.(*ast.Ident); ok && info.Uses[id] == obj {
			found = true
			return false
		}
		return true
	})
	return found
}

// nodeMayDerefObj reports whether node contains any reference to obj other than
// a direct nil comparison, a bare return result, or a blank-identifier discard.
func nodeMayDerefObj(info *types.Info, node ast.Node, obj types.Object) bool {
	if node == nil || obj == nil {
		return false
	}
	safeIdents := make(map[*ast.Ident]bool)
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.BinaryExpr:
			if x.Op == token.EQL || x.Op == token.NEQ {
				if isObjIdent(info, x.X, obj) && isNilExpr(info, x.Y) {
					safeIdents[baseIdentOf(x.X)] = true
				}
				if isObjIdent(info, x.Y, obj) && isNilExpr(info, x.X) {
					safeIdents[baseIdentOf(x.Y)] = true
				}
			}
		case *ast.ReturnStmt:
			for _, res := range x.Results {
				if isObjIdent(info, res, obj) {
					safeIdents[baseIdentOf(res)] = true
				}
			}
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN && len(x.Lhs) == len(x.Rhs) {
				for i, l := range x.Lhs {
					if isBlankIdent(l) && isObjIdent(info, x.Rhs[i], obj) {
						safeIdents[baseIdentOf(x.Rhs[i])] = true
					}
				}
			}
		}
		return true
	})

	unsafe := false
	ast.Inspect(node, func(n ast.Node) bool {
		if unsafe || n == nil {
			return false
		}
		if id, ok := n.(*ast.Ident); ok && info.Uses[id] == obj && !safeIdents[id] {
			unsafe = true
			return false
		}
		return true
	})
	return unsafe
}

func blockAlwaysReturns(blk *ast.BlockStmt) bool {
	if blk == nil {
		return false
	}
	stmts := nonEmptyStmts(blk.List)
	if len(stmts) == 0 {
		return false
	}
	return stmtAlwaysReturns(stmts[len(stmts)-1])
}

func stmtAlwaysReturns(stmt ast.Stmt) bool {
	switch s := stmt.(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.BlockStmt:
		return blockAlwaysReturns(s)
	case *ast.IfStmt:
		return s.Else != nil && blockAlwaysReturns(s.Body) && stmtAlwaysReturns(s.Else)
	default:
		return false
	}
}

// --- Non-nil return position summaries ---

func collectSummaryFuncInfo(info *types.Info, fd *ast.FuncDecl, fn *types.Func) *summaryFuncInfo {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Results() == nil || sig.Results().Len() == 0 {
		return nil
	}
	numResults := sig.Results().Len()
	// Skip multi-return error-returning functions `(..., error)`: callers must
	// honor the Go error-check contract rather than bypassing err != nil checks.
	if numResults >= 2 && implementsError(sig.Results().At(numResults-1).Type()) {
		return nil
	}
	isSingleErr := numResults == 1 && implementsError(sig.Results().At(0).Type())
	hasEligible := isSingleErr
	if !hasEligible {
		for i := range min(numResults, 64) {
			if isPtrOrMapType(sig.Results().At(i).Type()) {
				hasEligible = true
				break
			}
		}
	}
	if !hasEligible {
		return nil
	}

	fi := &summaryFuncInfo{
		fn:          fn,
		origin:      fn.Origin(),
		sig:         sig,
		numResults:  numResults,
		isSingleErr: isSingleErr,
		localWrites: make(map[*types.Var][]summaryLocalWrite),
		disqualVars: make(map[*types.Var]bool),
	}

	// Disqualify parameters, receiver, and named results from local-var promotion.
	disqualFieldList := func(fl *ast.FieldList) {
		if fl == nil {
			return
		}
		for _, field := range fl.List {
			for _, name := range field.Names {
				if v, okV := info.Defs[name].(*types.Var); okV && v != nil {
					fi.disqualVars[v] = true
				}
			}
		}
	}
	disqualFieldList(fd.Recv)
	if fd.Type != nil {
		disqualFieldList(fd.Type.Params)
		disqualFieldList(fd.Type.Results)
	}

	// Walk fd.Body collecting top-level returns, defers, and local-variable writes;
	// inspect nested FuncLits only to disqualify outer locals written or address-taken.
	var deferCalls []*ast.CallExpr
	var walk func(node ast.Node, inClosure bool)
	walk = func(node ast.Node, inClosure bool) {
		if node == nil {
			return
		}
		ast.Inspect(node, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				walk(x.Body, true)
				return false
			case *ast.DeferStmt:
				if !inClosure {
					deferCalls = append(deferCalls, x.Call)
				}
			case *ast.ReturnStmt:
				if !inClosure {
					fi.returns = append(fi.returns, x)
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND {
					if id := baseIdentOf(x.X); id != nil {
						if v, okV := info.ObjectOf(id).(*types.Var); okV && v != nil {
							fi.disqualVars[v] = true
						}
					}
				}
			case *ast.SelectorExpr:
				// Implicit address-taking by pointer-receiver method values/calls on
				// non-pointer locals (e.g. `type M map[int]int; func (m *M) Drop() { *m = nil }`).
				if sel := info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal && !selectionDerefsEmbeddedPtr(sel) {
					if fnObj, okF := sel.Obj().(*types.Func); okF {
						if recvSig, okS := fnObj.Type().(*types.Signature); okS && recvSig.Recv() != nil {
							if _, recvIsPtr := types.Unalias(recvSig.Recv().Type()).(*types.Pointer); recvIsPtr {
								if recvT := info.TypeOf(x.X); recvT != nil {
									if _, xIsPtr := types.Unalias(recvT).(*types.Pointer); !xIsPtr {
										if id := baseIdentOf(x.X); id != nil {
											if v, okV := info.ObjectOf(id).(*types.Var); okV && v != nil {
												fi.disqualVars[v] = true
											}
										}
									}
								}
							}
						}
					}
				}
			case *ast.AssignStmt:
				recordSummaryAssign(info, fi, x.Lhs, x.Rhs, x.Tok, inClosure)
			case *ast.ValueSpec:
				lhs := make([]ast.Expr, len(x.Names))
				for i, nm := range x.Names {
					lhs[i] = nm
				}
				recordSummaryAssign(info, fi, lhs, x.Values, token.DEFINE, inClosure)
			case *ast.RangeStmt:
				disqualExprIdent(info, fi, x.Key)
				disqualExprIdent(info, fi, x.Value)
			case *ast.TypeSwitchStmt:
				if assign, okA := x.Assign.(*ast.AssignStmt); okA {
					for _, l := range assign.Lhs {
						disqualExprIdent(info, fi, l)
					}
				}
			}
			return true
		})
	}
	walk(fd.Body, false)

	hasDefer := len(deferCalls) > 0
	if hasDefer && fd.Type != nil && hasNamedResults(fd.Type.Results) {
		return nil
	}
	for _, dc := range deferCalls {
		if summaryDeferMayRecover(info, fi, dc) {
			return nil
		}
	}
	if len(fi.returns) == 0 {
		return nil
	}
	return fi
}

func hasNamedResults(results *ast.FieldList) bool {
	if results == nil {
		return false
	}
	for _, field := range results.List {
		if len(field.Names) > 0 {
			return true
		}
	}
	return false
}

func summaryDeferMayRecover(info *types.Info, fi *summaryFuncInfo, call *ast.CallExpr) bool {
	if info == nil || call == nil || !isRealCall(info, call) {
		return false
	}
	fun := unwrapFuncExpr(info, call.Fun)
	if lit, ok := fun.(*ast.FuncLit); ok {
		return funcLitCallsRecover(info, lit)
	}
	if fn, _ := calleeFunc(info, call); fn != nil {
		if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && isInterfaceType(sig.Recv().Type()) {
			return true
		}
		if fn.Pkg() != nil && isNonRecoveringStdlibPkg(stripVendor(fn.Pkg().Path())) {
			return false
		}
		return true
	}
	return !isSafeSummaryContextCancelVar(info, fi, fun)
}

func isSafeSummaryContextCancelVar(info *types.Info, fi *summaryFuncInfo, expr ast.Expr) bool {
	if info == nil || fi == nil || expr == nil {
		return false
	}
	id, ok := expr.(*ast.Ident)
	if !ok {
		return false
	}
	v, ok := info.Uses[id].(*types.Var)
	if !ok || v == nil || isPackageGlobalVar(v) || fi.disqualVars[v] {
		return false
	}
	writes := fi.localWrites[v]
	return len(writes) == 1 && writes[0].multi && writes[0].slot == 1 && isContextCancelCall(info, writes[0].expr)
}

func disqualExprIdent(info *types.Info, fi *summaryFuncInfo, expr ast.Expr) {
	if id := baseIdentOf(expr); id != nil && id.Name != "_" {
		if v, ok := info.ObjectOf(id).(*types.Var); ok && v != nil {
			fi.disqualVars[v] = true
		}
	}
}

func recordSummaryAssign(info *types.Info, fi *summaryFuncInfo, lhs, rhs []ast.Expr, tok token.Token, inClosure bool) {
	for i, l := range lhs {
		id := baseIdentOf(l)
		if id == nil || id.Name == "_" {
			continue
		}
		v, ok := info.ObjectOf(id).(*types.Var)
		if !ok || v == nil || isPackageGlobalVar(v) {
			continue
		}
		if inClosure {
			fi.disqualVars[v] = true
			continue
		}
		if tok != token.ASSIGN && tok != token.DEFINE {
			fi.disqualVars[v] = true
			continue
		}
		if len(rhs) == 0 {
			fi.disqualVars[v] = true
			continue
		}
		if len(lhs) == len(rhs) {
			fi.localWrites[v] = append(fi.localWrites[v], summaryLocalWrite{expr: rhs[i]})
			continue
		}
		if len(rhs) == 1 {
			if call, isCall := unwrapParen(rhs[0]).(*ast.CallExpr); isCall {
				fi.localWrites[v] = append(fi.localWrites[v], summaryLocalWrite{
					expr:  call,
					multi: true,
					slot:  i,
				})
				continue
			}
		}
		fi.localWrites[v] = append(fi.localWrites[v], summaryLocalWrite{unknown: true})
	}
}

func computeSummaryLocalNonNil(info *types.Info, fi *summaryFuncInfo, nonNilReturnPos map[*types.Func]uint64) map[*types.Var]bool {
	if len(fi.localWrites) == 0 {
		return nil
	}
	localNonNil := make(map[*types.Var]bool)
	for changed := true; changed; {
		changed = false
		for v, writes := range fi.localWrites {
			if localNonNil[v] || fi.disqualVars[v] || len(writes) == 0 {
				continue
			}
			isErr := implementsError(v.Type()) && !isPtrOrMapType(v.Type())
			if !isPtrOrMapType(v.Type()) && !isErr {
				continue
			}
			allOK := true
			for _, w := range writes {
				if w.unknown || w.expr == nil {
					allOK = false
					break
				}
				if w.multi {
					call, ok := w.expr.(*ast.CallExpr)
					if !ok || w.slot < 0 || w.slot >= 64 {
						allOK = false
						break
					}
					callee, _ := calleeFunc(info, call)
					if callee == nil || nonNilReturnPos[callee.Origin()]&(uint64(1)<<w.slot) == 0 {
						allOK = false
						break
					}
					continue
				}
				if !isSummaryNonNilExpr(info, w.expr, isErr, nonNilReturnPos, localNonNil) {
					allOK = false
					break
				}
			}
			if allOK {
				localNonNil[v] = true
				changed = true
			}
		}
	}
	return localNonNil
}

func allReturnsNonNilAt(
	info *types.Info,
	fi *summaryFuncInfo,
	pos int,
	isErr bool,
	nonNilReturnPos map[*types.Func]uint64,
	localNonNil map[*types.Var]bool,
) bool {
	for _, ret := range fi.returns {
		switch {
		case len(ret.Results) == fi.numResults:
			if !isSummaryNonNilExpr(info, ret.Results[pos], isErr, nonNilReturnPos, localNonNil) {
				return false
			}
		case len(ret.Results) == 1 && fi.numResults > 1:
			call, ok := unwrapParen(ret.Results[0]).(*ast.CallExpr)
			if !ok {
				return false
			}
			callee, _ := calleeFunc(info, call)
			if callee == nil || nonNilReturnPos[callee.Origin()]&(uint64(1)<<pos) == 0 {
				return false
			}
		default:
			// Naked return or mismatched arity: conservatively reject.
			return false
		}
	}
	return true
}

func isSummaryNonNilExpr(
	info *types.Info,
	expr ast.Expr,
	isErr bool,
	nonNilReturnPos map[*types.Func]uint64,
	localNonNil map[*types.Var]bool,
) bool {
	if info == nil || expr == nil {
		return false
	}
	cur := unwrapParen(expr)
	if isErr {
		if isClosedProvablyNonNilErrExpr(info, cur, nil) {
			return true
		}
	} else {
		if isGuaranteedNonNilExpr(info, cur) {
			return true
		}
	}
	switch e := cur.(type) {
	case *ast.Ident:
		if v, ok := info.Uses[e].(*types.Var); ok && localNonNil[v] {
			return true
		}
	case *ast.CompositeLit:
		// Slice/map/struct composite literal (pointer/map already handled above;
		// value struct error handled by isClosedProvablyNonNilErrExpr).
		if t := info.TypeOf(e); t != nil {
			switch t.Underlying().(type) {
			case *types.Slice, *types.Map:
				return true
			}
		}
	case *ast.FuncLit:
		return true
	case *ast.CallExpr:
		if !isErr && isBuiltinCall(info, e, "make") {
			return true
		}
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			if isErr {
				if _, isIface := types.Unalias(tv.Type).Underlying().(*types.Interface); isIface {
					return isSummaryNonNilExpr(info, e.Args[0], true, nonNilReturnPos, localNonNil)
				}
				return false
			}
			if isPointerType(tv.Type) || isMapType(tv.Type) {
				return isSummaryNonNilExpr(info, e.Args[0], false, nonNilReturnPos, localNonNil)
			}
			return false
		}
		callee, _ := calleeFunc(info, e)
		if callee == nil {
			return false
		}
		if IsBuiltinNonNilConstructor(callee) || IsStdlibNonNilFunc(callee) {
			return true
		}
		if isErr && isPkgFunc(callee, "errors", "Join") {
			if e.Ellipsis.IsValid() {
				return false
			}
			for _, arg := range e.Args {
				if isSummaryNonNilExpr(info, arg, true, nonNilReturnPos, localNonNil) {
					return true
				}
			}
			return false
		}
		return nonNilReturnPos[callee.Origin()]&1 != 0
	}
	return false
}
