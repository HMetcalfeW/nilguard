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

	// nilWritten holds package-level pointer/map vars with an explicit `= nil`
	// package-level initializer or a package-local literal-nil write (`g = nil`,
	// `clear(g)` on non-empty slice), seeding local nil-evidence per [R-ORIGIN].
	nilWritten map[types.Object]bool

	// guaranteedNonNilErrVars holds same-package error vars initialized to a
	// closed-list provably non-nil error expression with no package-local
	// nil/unproven write or address-take (used by [R-DEFER] Step 1).
	guaranteedNonNilErrVars map[types.Object]bool

	// locallyMutatedPkgVars holds package-level vars (same-package or imported)
	// visibly written or address-taken anywhere in the current package, used to
	// disqualify locally mutated imported error sentinels (e.g. otherpkg.ErrFoo = nil).
	locallyMutatedPkgVars map[types.Object]bool

	// pkgFuncAssignsVar maps each same-package *types.Func to the set of
	// bare package-level root vars visibly assigned or address-taken in its own
	// body (including nested FuncLits, without transitive call-graph recursion).
	pkgFuncAssignsVar map[*types.Func]map[types.Object]bool

	// pkgFuncAssignsPaths maps each same-package *types.Func to the deduplicated
	// list of canonical paths rooted at package globals (both bare `g = ...` and
	// compound `g.conn = ...`, `g[0] = ...`, `clear(g)`, `delete(g, k)`, etc.)
	// visibly assigned or address-taken in its own body.
	pkgFuncAssignsPaths map[*types.Func][]canonPath
}

func buildPkgVarIndex(pass *analysis.Pass) *pkgVarIndex {
	return buildPkgVarIndexWithSummary(pass, nil)
}

func buildPkgVarIndexWithSummary(pass *analysis.Pass, summary *pkgSummary) *pkgVarIndex {
	idx := &pkgVarIndex{
		guaranteedNonNil:        make(map[types.Object]bool),
		exportedAllocNonNil:     make(map[types.Object]bool),
		nilWritten:              make(map[types.Object]bool),
		guaranteedNonNilErrVars: make(map[types.Object]bool),
		locallyMutatedPkgVars:   make(map[types.Object]bool),
		pkgFuncAssignsVar:       make(map[*types.Func]map[types.Object]bool),
		pkgFuncAssignsPaths:     make(map[*types.Func][]canonPath),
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
						if initExpr != nil && isGuaranteedNonNilExprWithSummary(info, initExpr, summary) {
							if v.Exported() {
								exportedCandidates[v] = true
							} else {
								ptrMapCandidates[v] = true
							}
						} else if initExpr != nil && isNilExpr(info, initExpr) {
							nilWritten[v] = true
						}
					} else if implementsError(v.Type()) {
						if initExpr != nil && isProvablyNonNilErrExprWithSummary(info, initExpr, nil, summary) {
							errCandidates[v] = true
						}
					}
				}
			}
		}
	}

	// Pass 2: scan all package function/method bodies (including init() and
	// nested FuncLits) for package-var writes and address-takes.
	recordFuncAssignBare := func(fn *types.Func, v *types.Var) {
		if fn == nil || v == nil {
			return
		}
		origin := fn.Origin()
		if idx.pkgFuncAssignsVar[origin] == nil {
			idx.pkgFuncAssignsVar[origin] = make(map[types.Object]bool)
		}
		idx.pkgFuncAssignsVar[origin][v] = true
	}

	recordFuncAssignPath := func(fn *types.Func, p canonPath) {
		if fn == nil || p.root == nil {
			return
		}
		origin := fn.Origin()
		existing := idx.pkgFuncAssignsPaths[origin]
		for _, ep := range existing {
			if ep.equal(p) {
				return
			}
		}
		idx.pkgFuncAssignsPaths[origin] = append(existing, p)
	}

	checkWrite := func(fn *types.Func, lhs, rhs ast.Expr, hasSingleRHS bool) {
		p, isBare, ok := extractPkgGlobalWritePath(info, lhs)
		if !ok || p.root == nil {
			return
		}
		v := p.root
		idx.locallyMutatedPkgVars[v] = true
		recordFuncAssignPath(fn, p)
		if !isBare {
			return
		}
		recordFuncAssignBare(fn, v)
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
			if !isGuaranteedNonNilExprWithSummary(info, rhs, summary) {
				unprovenWritten[v] = true
			}
			return
		}
		if implementsError(v.Type()) {
			if !isProvablyNonNilErrExprWithSummary(info, rhs, nil, summary) {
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
							idx.locallyMutatedPkgVars[v] = true
							bp := bareVarPath(v)
							recordFuncAssignBare(fnObj, v)
							recordFuncAssignPath(fnObj, bp)
							unprovenWritten[v] = true
						}
					}
				} else if (isBuiltinCall(info, x, "clear") && len(x.Args) == 1) ||
					(isBuiltinCall(info, x, "delete") && len(x.Args) == 2) ||
					(isBuiltinCall(info, x, "copy") && len(x.Args) == 2) {
					if p, _, ok := extractPkgGlobalWritePath(info, x.Args[0]); ok && p.root != nil {
						idx.locallyMutatedPkgVars[p.root] = true
						targetPath := p
						if isBuiltinCall(info, x, "delete") && p.isMap && p.depth+1 <= maxTrackedPathDepth {
							if seg, srcK, canonK, okK := resolveStableIndex(info, x.Args[1], true); okK {
								seg.isMapIndex = true
								targetPath = p.appendSeg(seg, "["+srcK+"]", "["+canonK+"]", containerElemType(p.typ))
							}
						}
						recordFuncAssignPath(fnObj, targetPath)
					}
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND && !errorsAsAddrs[x] {
					if p, isBare, ok := extractPkgGlobalWritePath(info, x.X); ok && p.root != nil {
						v := p.root
						idx.locallyMutatedPkgVars[v] = true
						recordFuncAssignPath(fnObj, p)
						if isBare {
							recordFuncAssignBare(fnObj, v)
							addrTaken[v] = true
							unprovenWritten[v] = true
						}
					}
				}
			case *ast.SelectorExpr:
				if sel := info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
					if mfn, ok := sel.Obj().(*types.Func); ok {
						if sig, ok := mfn.Type().(*types.Signature); ok && sig.Recv() != nil && isPointerType(sig.Recv().Type()) && !isPointerType(sel.Recv()) {
							if p, isBare, ok := extractPkgGlobalWritePath(info, x.X); ok && p.root != nil {
								v := p.root
								idx.locallyMutatedPkgVars[v] = true
								recordFuncAssignPath(fnObj, p)
								if isBare {
									recordFuncAssignBare(fnObj, v)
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

	for v := range nilWritten {
		idx.nilWritten[v] = true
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

// extractPkgGlobalWritePath resolves expr (an assignment LHS or address-take
// operand) to its longest canonical path rooted at a package-level *types.Var,
// reporting whether expr directly targets the bare package variable itself
// (as opposed to a field, slice/map element, or subslice).
func extractPkgGlobalWritePath(info *types.Info, expr ast.Expr) (canonPath, bool, bool) {
	if info == nil || expr == nil {
		return canonPath{}, false, false
	}
	cur := unwrapParen(expr)
	if id, ok := cur.(*ast.Ident); ok && id.Name == "_" {
		return canonPath{}, false, false
	}
	if p, st := decomposePath(info, cur); st == pathOK && p.root != nil && isPackageGlobalVar(p.root) {
		return p, p.isBare(), true
	}
	// Peel unstable/deep compound selectors, indices, or slice expressions down
	// to the longest canonical prefix rooted at a package global.
	for cur != nil {
		switch e := unwrapParen(cur).(type) {
		case *ast.IndexExpr:
			cur = e.X
		case *ast.SliceExpr:
			cur = e.X
		case *ast.SelectorExpr:
			if info.Selections[e] == nil {
				return canonPath{}, false, false
			}
			cur = e.X
		default:
			return canonPath{}, false, false
		}
		if p, st := decomposePath(info, cur); st == pathOK && p.root != nil && isPackageGlobalVar(p.root) {
			return p, false, true
		}
	}
	return canonPath{}, false, false
}

func resolveArgFuncOrigin(info *types.Info, expr ast.Expr) *types.Func {
	if info == nil || expr == nil {
		return nil
	}
	switch e := unwrapFuncExpr(info, expr).(type) {
	case *ast.Ident:
		if fn, ok := info.Uses[e].(*types.Func); ok && fn != nil {
			return fn.Origin()
		}
	case *ast.SelectorExpr:
		if sel := info.Selections[e]; sel != nil {
			if fn, ok := sel.Obj().(*types.Func); ok && fn != nil {
				return fn.Origin()
			}
		}
		if fn, ok := info.Uses[e.Sel].(*types.Func); ok && fn != nil {
			return fn.Origin()
		}
	}
	return nil
}

// callTargetsPkgPaths returns all canonical package-global paths visibly
// assigned or address-taken by call's direct same-package callee or by any
// same-package *types.Func passed as a call argument (e.g. once.Do(initG)).
func (f *funcFlow) callTargetsPkgPaths(call *ast.CallExpr) []canonPath {
	if f == nil || f.info == nil || call == nil || f.typeCaches == nil || f.typeCaches.pkgVars == nil {
		return nil
	}
	pv := f.typeCaches.pkgVars
	var out []canonPath
	addFrom := func(fn *types.Func) {
		if fn == nil {
			return
		}
		for _, p := range pv.pkgFuncAssignsPaths[fn.Origin()] {
			dup := false
			for _, ep := range out {
				if ep.equal(p) {
					dup = true
					break
				}
			}
			if !dup {
				out = append(out, p)
			}
		}
	}
	if fn, _ := calleeFunc(f.info, call); fn != nil {
		addFrom(fn)
	}
	for _, arg := range call.Args {
		if fn := resolveArgFuncOrigin(f.info, arg); fn != nil {
			addFrom(fn)
		}
	}
	return out
}

// callTargetsPkgObj reports whether call's direct same-package callee or any
// same-package *types.Func passed as a call argument visibly assigns or takes
// the address of bare package-global variable root.
func (f *funcFlow) callTargetsPkgObj(call *ast.CallExpr, root types.Object) bool {
	if root == nil || f == nil || f.info == nil || call == nil || f.typeCaches == nil || f.typeCaches.pkgVars == nil {
		return false
	}
	pv := f.typeCaches.pkgVars
	if fn, _ := calleeFunc(f.info, call); fn != nil {
		if pv.pkgFuncAssignsVar[fn.Origin()][root] {
			return true
		}
	}
	for _, arg := range call.Args {
		if fn := resolveArgFuncOrigin(f.info, arg); fn != nil {
			if pv.pkgFuncAssignsVar[fn][root] {
				return true
			}
		}
	}
	return false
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
			t := types.Unalias(tv.Type)
			if isPointerType(t) {
				return isGuaranteedNonNilExpr(info, e.Args[0])
			}
			if isMapType(t) {
				return isGuaranteedNonNilMapExpr(info, e.Args[0])
			}
			if _, isIface := t.Underlying().(*types.Interface); isIface {
				return isClosedProvablyNonNilErrExpr(info, e.Args[0], pkgVars)
			}
			// Value-type conversion (e.g. myStrErr("x"), myIntErr(1), MyStructErr(s))
			// is non-nillable and always produces a non-nil error value.
			if !isNillableType(t) {
				return true
			}
			// Other nillable concrete conversions (slice/func/chan, e.g. MultiErr(...)):
			// ONLY provably non-nil when converting a fresh composite/func literal or make(...),
			// NEVER for MultiErr(nil) or unproven slice/func/chan operands.
			switch arg := unwrapParen(e.Args[0]).(type) {
			case *ast.CompositeLit, *ast.FuncLit:
				return true
			case *ast.CallExpr:
				return isBuiltinCall(info, arg, "make")
			default:
				return false
			}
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
				if e.Ellipsis.IsValid() {
					return false
				}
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
			if pkgName, isPkg := info.Uses[xID].(*types.PkgName); isPkg {
				if v, ok := info.Uses[e.Sel].(*types.Var); ok && isPackageGlobalVar(v) && v.Exported() && implementsError(v.Type()) {
					if pkgVars != nil && pkgVars.locallyMutatedPkgVars[v] {
						return false
					}
					pkgPath := ""
					if v.Pkg() != nil {
						pkgPath = stripVendor(v.Pkg().Path())
					} else if pkgName.Imported() != nil {
						pkgPath = stripVendor(pkgName.Imported().Path())
					}
					name := v.Name()
					if name == "EOF" || (len(name) >= 3 && name[:3] == "Err") ||
						(pkgPath == "context" && (name == "Canceled" || name == "DeadlineExceeded")) {
						return true
					}
				}
			}
		}
	}
	return false
}
