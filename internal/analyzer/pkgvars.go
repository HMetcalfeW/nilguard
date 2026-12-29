package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/analysis"
)

// pkgVarIndex summarizes package-scope variable initialization and mutation
// across all files in an analysis pass (F2-23, [R-COND], [R-DEFER]).
type pkgVarIndex struct {
	// guaranteedNonNil holds unexported package-level pointer/map vars whose
	// package-level initializer is guaranteed non-nil (allocating or built-in
	// non-nil constructor) and that have NO package-local nil/unproven write
	// and NO bare &v address-take anywhere in the package. Bare reads of these
	// vars are hardProvenNonNil and immune to NonTargetingOps demotion.
	guaranteedNonNil map[types.Object]bool

	// exportedAllocNonNil holds exported package-level pointer/map vars with
	// guaranteed non-nil initializers and no package-local literal-nil write.
	// They are NEVER hardProvenNonNil (importing packages can mutate them),
	// stay default-trusted in default mode, and report in -strict.
	exportedAllocNonNil map[types.Object]bool

	// guaranteedNonNilErrVars holds same-package error vars initialized to a
	// closed-list provably non-nil error expression with no package-local
	// nil/unproven write or address-take (used by [R-DEFER] Step 1).
	guaranteedNonNilErrVars map[types.Object]bool

	// pkgFuncAssignsVar maps each same-package *types.Func to the set of
	// package-level vars visibly assigned in its own body (including nested
	// FuncLits, without transitive call-graph recursion).
	pkgFuncAssignsVar map[*types.Func]map[types.Object]bool
}

func buildPkgVarIndex(pass *analysis.Pass) *pkgVarIndex {
	idx := &pkgVarIndex{
		guaranteedNonNil:        make(map[types.Object]bool),
		exportedAllocNonNil:     make(map[types.Object]bool),
		guaranteedNonNilErrVars: make(map[types.Object]bool),
		pkgFuncAssignsVar:       make(map[*types.Func]map[types.Object]bool),
	}
	if pass == nil || pass.TypesInfo == nil {
		return idx
	}
	info := pass.TypesInfo

	ptrMapCandidates := make(map[*types.Var]bool)
	exportedCandidates := make(map[*types.Var]bool)
	errCandidates := make(map[*types.Var]bool)
	addrTaken := make(map[*types.Var]bool)
	nilWritten := make(map[*types.Var]bool)
	unprovenWritten := make(map[*types.Var]bool)

	// Pass 1: inspect package-level var declarations.
	for _, file := range pass.Files {
		for _, decl := range file.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, spec := range gd.Specs {
				vs, ok := spec.(*ast.ValueSpec)
				if !ok {
					continue
				}
				for i, name := range vs.Names {
					if name == nil || name.Name == "_" {
						continue
					}
					v, ok := info.Defs[name].(*types.Var)
					if !ok || !isPackageGlobalVar(v) {
						continue
					}
					var initExpr ast.Expr
					if len(vs.Values) == len(vs.Names) {
						initExpr = vs.Values[i]
					}
					if isPtrOrMapType(v.Type()) {
						if initExpr != nil && isGuaranteedNonNilExpr(info, initExpr) {
							if v.Exported() {
								exportedCandidates[v] = true
							} else {
								ptrMapCandidates[v] = true
							}
						} else if initExpr != nil && isNilExpr(info, initExpr) {
							nilWritten[v] = true
						}
					} else if implementsError(v.Type()) {
						if initExpr != nil && isClosedProvablyNonNilErrExpr(info, initExpr, nil) {
							errCandidates[v] = true
						}
					}
				}
			}
		}
	}

	// Pass 2: scan all package function/method bodies (including init() and
	// nested FuncLits) for package-var writes and address-takes.
	recordFuncAssign := func(fn *types.Func, v *types.Var) {
		if fn == nil || v == nil {
			return
		}
		origin := fn.Origin()
		if idx.pkgFuncAssignsVar[origin] == nil {
			idx.pkgFuncAssignsVar[origin] = make(map[types.Object]bool)
		}
		idx.pkgFuncAssignsVar[origin][v] = true
	}

	checkWrite := func(fn *types.Func, lhs, rhs ast.Expr, hasSingleRHS bool) {
		id := baseIdentOf(lhs)
		if id == nil || id.Name == "_" {
			return
		}
		v, ok := info.ObjectOf(id).(*types.Var)
		if !ok || !isPackageGlobalVar(v) {
			return
		}
		recordFuncAssign(fn, v)
		if !hasSingleRHS || rhs == nil {
			unprovenWritten[v] = true
			return
		}
		if isPtrOrMapType(v.Type()) {
			if isNilExpr(info, rhs) {
				nilWritten[v] = true
				unprovenWritten[v] = true
				return
			}
			if !isGuaranteedNonNilExpr(info, rhs) {
				unprovenWritten[v] = true
			}
			return
		}
		if implementsError(v.Type()) {
			if !isClosedProvablyNonNilErrExpr(info, rhs, nil) {
				unprovenWritten[v] = true
			}
		}
	}

	inspectNode := func(fnObj *types.Func, root ast.Node) {
		if root == nil {
			return
		}
		errorsAsAddrs := make(map[*ast.UnaryExpr]bool)
		ast.Inspect(root, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(info, x) || isUnevaluatedLenCapCall(info, x) {
					return false
				}
				if addr, targetID := errorsAsAddrAndTarget(info, x); addr != nil {
					errorsAsAddrs[addr] = true
					if targetID != nil {
						if v, ok := info.ObjectOf(targetID).(*types.Var); ok && isPackageGlobalVar(v) {
							recordFuncAssign(fnObj, v)
							unprovenWritten[v] = true
						}
					}
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND && !errorsAsAddrs[x] {
					if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
						if v, ok := info.ObjectOf(id).(*types.Var); ok && isPackageGlobalVar(v) {
							recordFuncAssign(fnObj, v)
							addrTaken[v] = true
							unprovenWritten[v] = true
						}
					}
				}
			case *ast.SelectorExpr:
				if sel := info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
					if mfn, ok := sel.Obj().(*types.Func); ok {
						if sig, ok := mfn.Type().(*types.Signature); ok && sig.Recv() != nil && isPointerType(sig.Recv().Type()) && !isPointerType(sel.Recv()) {
							if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
								if v, ok := info.ObjectOf(id).(*types.Var); ok && isPackageGlobalVar(v) {
									recordFuncAssign(fnObj, v)
									addrTaken[v] = true
									unprovenWritten[v] = true
								}
							}
						}
					}
				}
			case *ast.AssignStmt:
				if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
					for i := range x.Lhs {
						checkWrite(fnObj, x.Lhs[i], x.Rhs[i], true)
					}
				} else {
					for _, l := range x.Lhs {
						checkWrite(fnObj, l, nil, false)
					}
				}
			case *ast.IncDecStmt:
				checkWrite(fnObj, x.X, nil, false)
			case *ast.RangeStmt:
				if x.Key != nil {
					checkWrite(fnObj, x.Key, nil, false)
				}
				if x.Value != nil {
					checkWrite(fnObj, x.Value, nil, false)
				}
			}
			return true
		})
	}

	for _, file := range pass.Files {
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Body == nil {
					continue
				}
				var fnObj *types.Func
				if d.Name != nil {
					fnObj, _ = info.Defs[d.Name].(*types.Func)
				}
				inspectNode(fnObj, d.Body)
			case *ast.GenDecl:
				if d.Tok != token.VAR {
					continue
				}
				for _, spec := range d.Specs {
					if vs, ok := spec.(*ast.ValueSpec); ok {
						for _, val := range vs.Values {
							inspectNode(nil, val)
						}
					}
				}
			}
		}
	}

	for v := range ptrMapCandidates {
		if !addrTaken[v] && !nilWritten[v] && !unprovenWritten[v] {
			idx.guaranteedNonNil[v] = true
		}
	}
	for v := range exportedCandidates {
		if !nilWritten[v] {
			idx.exportedAllocNonNil[v] = true
		}
	}
	for v := range errCandidates {
		if !addrTaken[v] && !unprovenWritten[v] {
			idx.guaranteedNonNilErrVars[v] = true
		}
	}
	return idx
}

func (p *pkgVarIndex) isGuaranteedNonNilPkgVar(obj types.Object) bool {
	return p != nil && p.guaranteedNonNil[obj]
}

func (p *pkgVarIndex) isExportedAllocPkgVar(obj types.Object) bool {
	return p != nil && p.exportedAllocNonNil[obj]
}

// isClosedProvablyNonNilErrExpr implements [R-DEFER] Step 1's closed list of
// provably non-nil error expressions:
//  1. &MyErr{...}, new(MyErr), or non-pointer value-type error composite literal
//  2. errors.New(...), fmt.Errorf(...), or errors.Join(...) with >=1 closed-list arg
//  3. Same-package guaranteedNonNilErrVars or imported exported error sentinel
//     (io.EOF, sql.ErrNoRows, context.Canceled, context.DeadlineExceeded, or
//     any imported package-level error var matching Err* / EOF)
func isClosedProvablyNonNilErrExpr(info *types.Info, expr ast.Expr, pkgVars *pkgVarIndex) bool {
	if info == nil || expr == nil {
		return false
	}
	expr = unwrapParen(expr)
	if isNilInterfaceExpr(info, expr) || isNilExpr(info, expr) {
		return false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			return true
		}
	case *ast.CompositeLit:
		return true
	case *ast.CallExpr:
		if isBuiltinCall(info, e, "new") {
			return true
		}
		if tv, ok := info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			// Value-type conversion (e.g. myErr("x")) is always non-nil;
			// interface conversion wraps its inner expression.
			if isPointerType(tv.Type) {
				return isGuaranteedNonNilExpr(info, e.Args[0])
			}
			if _, isIface := tv.Type.Underlying().(*types.Interface); isIface {
				return isClosedProvablyNonNilErrExpr(info, e.Args[0], pkgVars)
			}
			return true
		}
		fn, _ := calleeFunc(info, e)
		if fn != nil && fn.Pkg() != nil {
			pkg := stripVendor(fn.Pkg().Path())
			switch {
			case pkg == "errors" && fn.Name() == "New":
				return true
			case pkg == "fmt" && fn.Name() == "Errorf":
				return true
			case pkg == "errors" && fn.Name() == "Join":
				for _, arg := range e.Args {
					if isClosedProvablyNonNilErrExpr(info, arg, pkgVars) {
						return true
					}
				}
			}
		}
	case *ast.Ident:
		if v, ok := info.Uses[e].(*types.Var); ok && isPackageGlobalVar(v) && implementsError(v.Type()) {
			if pkgVars != nil && pkgVars.guaranteedNonNilErrVars[v] {
				return true
			}
		}
	case *ast.SelectorExpr:
		if xID, ok := unwrapParen(e.X).(*ast.Ident); ok {
			if _, isPkg := info.Uses[xID].(*types.PkgName); isPkg {
				if v, ok := info.Uses[e.Sel].(*types.Var); ok && isPackageGlobalVar(v) && v.Exported() && implementsError(v.Type()) {
					name := v.Name()
					if name == "EOF" || name == "Canceled" || name == "DeadlineExceeded" ||
						(len(name) >= 3 && name[:3] == "Err") {
						return true
					}
				}
			}
		}
	}
	return false
}
