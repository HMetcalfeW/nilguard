package analyzer

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/cfg"
)

type emittedKey struct {
	pos    token.Pos
	target string
}

type emittedLineKey struct {
	line   lineKey
	target string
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
	var walkPrescan func(root ast.Node)
	walkPrescan = func(root ast.Node) {
		ast.Inspect(root, func(n ast.Node) bool {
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
				if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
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
						f.recordNilCheckExpr(targetArg)
					}
				}
				if selExpr, ok := unwrapParen(x.Fun).(*ast.SelectorExpr); ok {
					f.prescanSelector(selExpr, true)
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
					if id := baseIdentOf(x.X); id != nil && id.Name != "_" {
						if v, ok := f.info.ObjectOf(id).(*types.Var); ok && !v.IsField() {
							f.recordAddrTakenAnyObj(v)
							if isFlowTrackedMutObj(v) || isUnderlyingStructType(v.Type()) {
								f.recordAddrTakenObj(v)
							}
						}
					} else {
						if v := valueAddrTakenRoot(f.info, x.X); v != nil {
							f.recordAddrTakenAnyObj(v)
						}
						if tp, st := decomposePath(f.info, x.X); st == pathOK && tp.root != nil && !tp.hasPointerOrMapHop() {
							f.recordMutatedOrAddrTakenObj(tp.root)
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
			case *ast.IndexExpr:
				if _, isArrPtr := isArrayPtrType(f.info.TypeOf(x.X)); isArrPtr {
					f.prescanDerefBase(x.X)
				}
				if p, status := resolveTrackedPath(f.info, x); status == pathOK {
					f.paths.internPath(p)
				}
			case *ast.SliceExpr:
				if _, isArrPtr := isArrayPtrType(f.info.TypeOf(x.X)); isArrPtr {
					f.prescanDerefBase(x.X)
				}
			case *ast.SelectorExpr:
				if obj := f.implicitPtrRecvAddrObj(x); obj != nil {
					f.recordAddrTakenObj(obj)
				} else if sel := f.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal && selectionHasPtrRecv(sel) && !selectionDerefsEmbeddedPtr(sel) && !isPointerType(f.info.TypeOf(x.X)) {
					if v := valueAddrTakenRoot(f.info, x.X); v != nil {
						f.recordAddrTakenAnyObj(v)
					}
				}
				f.prescanSelector(x, false)
			case *ast.Ident:
				if defObj := f.info.Defs[x]; defObj != nil {
					f.localDefs[defObj] = true
				}
				if v, ok := f.info.Uses[x].(*types.Var); ok && !v.IsField() {
					f.usedVars[v] = true
				}
				if isPtrOrMapIdent(f.info, x) && !f.isCgoSynthetic(x) {
					if obj := f.info.ObjectOf(x); obj != nil {
						f.paths.internVar(obj)
					}
				}
			case *ast.BinaryExpr:
				if !skipNilCompare[x] {
					f.prescanNilCompare(x)
				}
				f.prescanLenCompare(x)
			case *ast.IncDecStmt:
				f.prescanMapWriteTarget(x.X)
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
				for i, l := range x.Lhs {
					f.prescanMapWriteTarget(l)
					if id := baseIdentOf(l); id != nil && id.Name != "_" {
						if v, ok := f.info.Uses[id].(*types.Var); ok && (isFlowTrackedMutType(v.Type()) || isUnderlyingStructType(v.Type())) {
							f.recordMutatedOrAddrTakenObj(v)
						}
					} else {
						if _, isStar := unwrapParen(l).(*ast.StarExpr); !isStar {
							if lp, stL := decomposePath(f.info, l); stL == pathOK && lp.root != nil && !lp.hasPointerOrMapHop() {
								f.recordMutatedOrAddrTakenObj(lp.root)
							}
						}
						if p, status := resolveTrackedPath(f.info, l); status == pathOK {
							f.paths.internPath(p)
						} else if status == pathNonStable || status == pathTooDeep {
							if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
								f.nonStable.intern(f.info, f.fset(), l)
							}
						}
					}
					if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
						f.prescanAssignCompositeLit(l, x.Rhs[i])
					}
					if i == 0 && len(x.Lhs) == 2 && len(x.Rhs) == 1 {
						if idx, ok := unwrapParen(x.Rhs[0]).(*ast.IndexExpr); ok && isMapType(f.info.TypeOf(idx.X)) {
							if mp, st := resolveTrackedPath(f.info, idx.X); st == pathOK {
								f.paths.internPath(mp)
							}
							if mkp, st := resolveTrackedPath(f.info, idx); st == pathOK {
								f.paths.internPath(mkp)
							} else if st == pathNonStable || st == pathTooDeep {
								f.nonStable.intern(f.info, f.fset(), idx)
							}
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
				if len(x.Values) == 0 {
					for _, name := range x.Names {
						if name == nil || name.Name == "_" {
							continue
						}
						if obj, ok := f.info.Defs[name].(*types.Var); ok {
							if st, isStruct := obj.Type().Underlying().(*types.Struct); isStruct {
								f.prescanZeroStructSubPaths(bareVarPath(obj), st)
							}
						}
					}
				} else if len(x.Names) == len(x.Values) {
					for i, name := range x.Names {
						f.prescanAssignCompositeLit(name, x.Values[i])
					}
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
					f.prescanMapWriteTarget(target)
					if id := baseIdentOf(target); id != nil && id.Name != "_" {
						if v, ok := f.info.Uses[id].(*types.Var); ok && (isFlowTrackedMutType(v.Type()) || isUnderlyingStructType(v.Type())) {
							f.recordMutatedOrAddrTakenObj(v)
						}
					} else if target != nil {
						if _, isStar := unwrapParen(target).(*ast.StarExpr); !isStar {
							if tp, stT := decomposePath(f.info, target); stT == pathOK && tp.root != nil && !tp.hasPointerOrMapHop() {
								f.recordMutatedOrAddrTakenObj(tp.root)
							}
						}
					}
				}
				f.prescanRangeStmt(x)
				fv.recordRangeStmt(x)
				if f.nonPanickingRangeX[x.X] {
					if x.Key != nil {
						walkPrescan(x.Key)
					}
					if x.Value != nil {
						walkPrescan(x.Value)
					}
					if x.Body != nil {
						walkPrescan(x.Body)
					}
					return false
				}
			}
			return true
		})
	}
	walkPrescan(body)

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
	f.buildContainerMeta(body)
	f.buildPkgAndAddrTakenKnownNilTargets()
}

func (f *funcFlow) prescanAssignCompositeLit(lhs, rhs ast.Expr) {
	if lhs == nil || rhs == nil || isBlankIdent(lhs) {
		return
	}
	lhsTarget := unwrapParen(lhs)
	if star, isStar := lhsTarget.(*ast.StarExpr); isStar {
		lhsTarget = star.X
	}
	dstP, st := decomposePath(f.info, lhsTarget)
	if st != pathOK || dstP.depth >= maxTrackedPathDepth {
		return
	}
	r := unwrapParen(rhs)
	if call, isCall := r.(*ast.CallExpr); isCall && isBuiltinCall(f.info, call, "new") && len(call.Args) == 1 {
		argTV, okArg := f.info.Types[call.Args[0]]
		if okArg && argTV.IsType() {
			if newT := f.info.TypeOf(call); newT != nil {
				if stType, isStruct := derefType(newT).Underlying().(*types.Struct); isStruct {
					f.prescanZeroStructSubPaths(dstP, stType)
				} else if _, isArr := isArrayPtrType(newT); isArr {
					f.containers.intern(dstP)
				}
			}
			return
		}
		// Go 1.26+ new(expr) value form: prescan composite literal initializers
		// and array-pointer containers without assuming zero initialization.
		if newT := f.info.TypeOf(call); newT != nil {
			if _, isArr := isArrayPtrType(newT); isArr {
				f.containers.intern(dstP)
			}
		}
		if cl, okCL := unwrapParen(call.Args[0]).(*ast.CompositeLit); okCL {
			f.prescanCompositeLitStruct(dstP, cl)
		}
		return
	}
	var cl *ast.CompositeLit
	if u, ok := r.(*ast.UnaryExpr); ok && u.Op == token.AND {
		cl, _ = unwrapParen(u.X).(*ast.CompositeLit)
	} else {
		cl, _ = r.(*ast.CompositeLit)
	}
	if cl == nil {
		return
	}
	f.prescanCompositeLitStruct(dstP, cl)
}

func (f *funcFlow) prescanZeroStructSubPaths(dstPath canonPath, st *types.Struct) {
	if st == nil || dstPath.root == nil || dstPath.depth >= maxTrackedPathDepth {
		return
	}
	for i := range st.NumFields() {
		fld := st.Field(i)
		fieldPath := dstPath.appendField(fld)
		if fieldPath.depth > maxTrackedPathDepth {
			continue
		}
		ft := fld.Type()
		if isPtrOrMapType(ft) {
			f.paths.internPath(fieldPath)
		}
		if isContainerType(ft) {
			f.containers.intern(fieldPath)
		}
		if !isPtrOrMapType(ft) {
			if nestedSt, isStruct := ft.Underlying().(*types.Struct); isStruct {
				f.prescanZeroStructSubPaths(fieldPath, nestedSt)
			}
		}
	}
}

func (f *funcFlow) prescanCompositeLitStruct(dstPath canonPath, cl *ast.CompositeLit) {
	if cl == nil || dstPath.root == nil || dstPath.depth >= maxTrackedPathDepth {
		return
	}
	t := f.info.TypeOf(cl)
	if t == nil {
		return
	}
	if isContainerType(t) {
		f.containers.intern(dstPath)
		if isMapType(t) && dstPath.depth+1 <= maxTrackedPathDepth {
			elemType := containerElemType(dstPath.typ)
			if isPtrOrMapType(elemType) {
				for _, elt := range cl.Elts {
					kv, isKV := elt.(*ast.KeyValueExpr)
					if !isKV {
						continue
					}
					if seg, srcK, canonK, okK := resolveStableIndex(f.info, kv.Key, true); okK && seg.kind == pathSegConstIdx {
						seg.isMapIndex = true
						ep := dstPath.appendSeg(seg, "["+srcK+"]", "["+canonK+"]", elemType)
						f.paths.internPath(ep)
					}
				}
			}
		}
		return
	}
	st, ok := derefType(t).Underlying().(*types.Struct)
	if !ok {
		return
	}
	initFields := make(map[*types.Var]ast.Expr, len(cl.Elts))
	for i, elt := range cl.Elts {
		if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
			if fid := baseIdentOf(kv.Key); fid != nil {
				if fv, okF := f.info.ObjectOf(fid).(*types.Var); okF {
					initFields[fv] = kv.Value
				}
			}
		} else if i < st.NumFields() {
			initFields[st.Field(i)] = elt
		}
	}
	for i := range st.NumFields() {
		fld := st.Field(i)
		fieldPath := dstPath.appendField(fld)
		if fieldPath.depth > maxTrackedPathDepth {
			continue
		}
		if isPtrOrMapType(fld.Type()) {
			f.paths.internPath(fieldPath)
		}
		if isContainerType(fld.Type()) {
			f.containers.intern(fieldPath)
		}
		if valExpr, ok := initFields[fld]; ok {
			val := unwrapParen(valExpr)
			if u, isU := val.(*ast.UnaryExpr); isU && u.Op == token.AND {
				if nested, isCL := unwrapParen(u.X).(*ast.CompositeLit); isCL {
					f.prescanCompositeLitStruct(fieldPath, nested)
				}
			} else if nested, isCL := val.(*ast.CompositeLit); isCL {
				f.prescanCompositeLitStruct(fieldPath, nested)
			}
		} else if !isPtrOrMapType(fld.Type()) {
			if nestedSt, isStruct := fld.Type().Underlying().(*types.Struct); isStruct {
				f.prescanZeroStructSubPaths(fieldPath, nestedSt)
			}
		}
	}
}

func (f *funcFlow) isGuaranteedNonNilPkgVar(obj types.Object) bool {
	return f.typeCaches != nil && f.typeCaches.pkgVars.isGuaranteedNonNilPkgVar(obj)
}

func (f *funcFlow) seedPkgVars(state *flowState) {
	if !state.reachable || f.typeCaches == nil || f.typeCaches.pkgVars == nil {
		return
	}
	pv := f.typeCaches.pkgVars
	for i := range f.paths.len() {
		pid := pathID(i)
		p := f.paths.pathOf(pid)
		if !p.isBare() || p.root == nil || !isPackageGlobalVar(p.root) {
			continue
		}
		if pv.isGuaranteedNonNilPkgVar(p.root) {
			state.setProvenNonNil(pid)
		} else if !f.cfg.Strict && pv.isExportedAllocPkgVar(p.root) {
			state.setPolicyTrustedNonNil(pid)
		}
	}
}

func (f *funcFlow) isEscapedObj(obj types.Object) bool {
	if isPackageGlobalVar(obj) {
		return !f.isGuaranteedNonNilPkgVar(obj)
	}
	if f.addrTakenSet[obj] || f.closureWrittenSet[obj] {
		return true
	}
	return f.isFuncLit && !f.localDefs[obj] && !f.funcSigDefs[obj] && f.enclosingMutatedObjs[obj]
}

func (f *funcFlow) isProvenDemoteEscapedObj(obj types.Object) bool {
	if isPackageGlobalVar(obj) {
		return !f.isGuaranteedNonNilPkgVar(obj)
	}
	if f.addrTakenSet[obj] || f.closureMayNilSet[obj] {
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
	for i := range f.paths.len() {
		pid := pathID(i)
		p := f.paths.pathOf(pid)
		if p.root == nil {
			if obj := f.paths.objOf(pid); obj != nil {
				if f.isEscapedObj(obj) {
					knTargets.set(pid)
				}
				if f.isProvenDemoteEscapedObj(obj) {
					demoteTargets.set(pid)
				}
			}
			continue
		}
		if p.isBare() {
			if f.isEscapedObj(p.root) {
				knTargets.set(pid)
			}
			if f.isProvenDemoteEscapedObj(p.root) {
				demoteTargets.set(pid)
			}
			continue
		}
		// Compound paths: check [R-COND] isUnescapedLocalStorage(P).
		if !f.isUnescapedLocalCompoundPath(p) {
			knTargets.set(pid)
			demoteTargets.set(pid)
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
			if obj != nil && isPtrOrMapType(obj.Type()) {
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
			if obj == nil || !isPtrOrMapType(obj.Type()) {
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

func (f *funcFlow) recordAddrTakenAnyObj(obj types.Object) {
	if obj == nil {
		return
	}
	if f.addrTakenAnySet == nil {
		f.addrTakenAnySet = make(map[types.Object]bool)
	}
	f.addrTakenAnySet[obj] = true
}

func (f *funcFlow) recordAddrTakenObj(obj types.Object) {
	if obj == nil {
		return
	}
	f.recordAddrTakenAnyObj(obj)
	if f.addrTakenSet[obj] {
		return
	}
	f.addrTakenSet[obj] = true
	f.addrTakenObjs = append(f.addrTakenObjs, obj)
	if isFlowTrackedMutObj(obj) || isUnderlyingStructType(obj.Type()) {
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

func (f *funcFlow) fset() *token.FileSet {
	if f.pass == nil {
		return nil
	}
	return f.pass.Fset
}

// isUnescapedLocalCompoundPath implements [R-COND] clauses (b) and (c) of
// isUnescapedLocalStorage(P) for compound paths.
func (f *funcFlow) isUnescapedLocalCompoundPath(p canonPath) bool {
	if p.root == nil || f.isEscapedObj(p.root) || f.pathHasEscapedIndexVar(p) {
		return false
	}
	if f.cMeta != nil {
		if f.cMeta.closureMutatedHeaders[p.root] {
			return false
		}
		for _, seg := range p.segs {
			if seg.kind == pathSegField && seg.field != nil && (f.cMeta.addrTakenFields[seg.field] || f.cMeta.closureMutatedFields[seg.field]) {
				return false
			}
		}
	}
	// Clause (b): direct value-struct field chain (zero pointer/map/index hops).
	hasIdx := false
	for _, seg := range p.segs {
		if seg.kind != pathSegField {
			hasIdx = true
			break
		}
	}
	if !hasIdx {
		return !p.hasPointerOrMapHop() && (f.cMeta == nil || !f.cMeta.elementAliased[p.root])
	}
	// Clause (c): element of a phase0FreshLocal container (with no element
	// addr-taken or closure-mutated on container and zero further pointer/map/index hops).
	if f.cMeta == nil || !f.cMeta.phase0FreshLocal[p.root] || f.cMeta.elemAddrTakenRoot[p.root] || f.cMeta.elemClosureMutated[p.root] {
		return false
	}
	if p.segs[0].kind == pathSegField {
		return false
	}
	for i := 1; i < len(p.segs); i++ {
		if p.segs[i].kind != pathSegField {
			return false
		}
		if i < len(p.segs)-1 && i < len(p.segTypes) && isPtrOrMapType(p.segTypes[i]) {
			return false
		}
	}
	return true
}

func (f *funcFlow) prescanDerefBase(base ast.Expr) {
	if base == nil {
		return
	}
	if id := unwrapPtrIdentForCopy(f.info, base); id != nil {
		if f.isCgoSynthetic(id) {
			return
		}
		obj := f.info.ObjectOf(id)
		if obj == nil || isTestingPointerType(obj.Type()) {
			return
		}
		f.paths.internVar(obj)
		f.hasTrackedUse = true
		return
	}
	p, status := resolveTrackedPath(f.info, base)
	switch status {
	case pathOK:
		if p.root != nil && isTestingPointerType(p.typ) {
			return
		}
		if p.isPtr {
			f.paths.internPath(p)
			f.hasTrackedUse = true
		}
	case pathNonStable:
		t := f.info.TypeOf(base)
		if isPointerType(t) && !isTestingPointerType(t) && exprSegmentDepth(f.info, base) <= maxTrackedPathDepth {
			f.nonStable.intern(f.info, f.fset(), base)
			f.hasTrackedUse = true
		}
	}
}

func (f *funcFlow) prescanSelector(sel *ast.SelectorExpr, isCalled bool) {
	if sel == nil || f.info == nil {
		return
	}
	if xID, ok := unwrapParen(sel.X).(*ast.Ident); ok {
		if _, isPkg := f.info.Uses[xID].(*types.PkgName); isPkg {
			if v, ok := f.info.ObjectOf(sel.Sel).(*types.Var); ok && isPtrOrMapType(v.Type()) {
				f.paths.internVar(v)
			}
			return
		}
	}
	if p, status := resolveTrackedPath(f.info, sel); status == pathOK {
		f.paths.internPath(p)
	}
	if steps, ok := selectorDerefSteps(f.info, sel, isCalled); ok {
		for _, step := range steps {
			if isTestingPointerType(step.path.typ) {
				continue
			}
			if step.path.isBare() && f.inCgoFile && isCgoSyntheticIdent(step.path.root.Name()) {
				continue
			}
			f.paths.internPath(step.path)
			f.hasTrackedUse = true
		}
		return
	}
	selection := f.info.Selections[sel]
	if selection == nil {
		if f.info.Selections == nil {
			// Fallback when a caller constructs types.Info without a Selections map.
			if tv, ok := f.info.Types[sel.X]; ok && tv.IsType() {
				return
			}
			f.prescanDerefBase(sel.X)
		}
		return
	}
	if selection.Kind() == types.MethodExpr {
		return
	}
	if selection.Kind() == types.MethodVal && len(selection.Index()) == 1 && isFinalPtrMethodVal(f.info, sel) && !isCalled {
		return
	}
	if isPointerType(selection.Recv()) && !isTestingPointerType(selection.Recv()) && exprSegmentDepth(f.info, sel.X) <= maxTrackedPathDepth {
		f.nonStable.intern(f.info, f.fset(), sel.X)
		f.hasTrackedUse = true
	}
}

func (f *funcFlow) prescanMapWriteTarget(target ast.Expr) {
	if target == nil || f.info == nil {
		return
	}
	idx, ok := unwrapParen(target).(*ast.IndexExpr)
	if !ok || !isMapType(f.info.TypeOf(idx.X)) {
		return
	}
	p, status := resolveTrackedPath(f.info, idx.X)
	switch status {
	case pathOK:
		f.paths.internPath(p)
		f.hasTrackedUse = true
	case pathNonStable:
		if exprSegmentDepth(f.info, idx.X) <= maxTrackedPathDepth {
			f.nonStable.intern(f.info, f.fset(), idx.X)
			f.hasTrackedUse = true
		}
	}
}

func (f *funcFlow) prescanLenCompare(b *ast.BinaryExpr) {
	if b == nil || !isOrderOrEqOp(b.Op) {
		return
	}
	if mExpr, ok := extractLenArg(f.info, b.X); ok {
		if _, okC := intConstVal(f.info, b.Y); okC {
			if p, st := resolveTrackedPath(f.info, mExpr); st == pathOK && p.isMap {
				f.paths.internPath(p)
			}
		}
	}
	if mExpr, ok := extractLenArg(f.info, b.Y); ok {
		if _, okC := intConstVal(f.info, b.X); okC {
			if p, st := resolveTrackedPath(f.info, mExpr); st == pathOK && p.isMap {
				f.paths.internPath(p)
			}
		}
	}
}

func (f *funcFlow) prescanNilCompare(b *ast.BinaryExpr) {
	if b.Op != token.EQL && b.Op != token.NEQ {
		return
	}
	if isNilExpr(f.info, b.Y) {
		f.recordNilCheckExpr(b.X)
		f.prescanMapElemNilCompare(b.X)
	} else if isNilExpr(f.info, b.X) {
		f.recordNilCheckExpr(b.Y)
		f.prescanMapElemNilCompare(b.Y)
	} else {
		_, stX := resolveNilComparePath(f.info, b.X)
		_, stY := resolveNilComparePath(f.info, b.Y)
		if stX == pathOK && stY == pathOK {
			f.hasPtrCompare = true
		}
	}
}

func (f *funcFlow) prescanMapElemNilCompare(expr ast.Expr) {
	idx, ok := unwrapParen(expr).(*ast.IndexExpr)
	if !ok || !isMapType(f.info.TypeOf(idx.X)) {
		return
	}
	if p, st := resolveTrackedPath(f.info, idx.X); st == pathOK && p.isMap {
		f.paths.internPath(p)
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
		f.recordNilCheckExpr(targetArg)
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
	if mExpr, ok := extractLenArg(f.info, s.Tag); ok {
		if p, st := resolveTrackedPath(f.info, mExpr); st == pathOK && p.isMap {
			f.paths.internPath(p)
		}
	}
	tagPath, tagStatus := resolveNilComparePath(f.info, s.Tag)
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
			if tagStatus == pathOK && isNilForCompareType(f.info, tagPath.typ, expr) {
				f.recordNilCheckExpr(s.Tag)
			} else if tagID != nil && isNilForCompare(f.info, tagID, expr) {
				f.recordNilCheckExpr(s.Tag)
			} else if tagStatus == pathOK && tagPath.isPtr {
				if _, stE := resolveNilComparePath(f.info, expr); stE == pathOK {
					f.hasPtrCompare = true
				}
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

func (f *funcFlow) callCanMutatePathViaTaint(call *ast.CallExpr, p canonPath) bool {
	if call == nil || p.root == nil {
		return false
	}
	if len(f.closureMutates) == 0 && len(f.closureErrorsAsWrites) == 0 && len(f.closureNonNilWrites) == 0 &&
		len(f.closureRefs) == 0 && len(f.closureRetRefs) == 0 && len(f.closureStarWrites) == 0 &&
		len(f.closureReturns) == 0 && !f.mayFlowTaint.hasClosureTaint() {
		return false
	}
	taint := f.expandInvokedTaint(f.callTaint(call, f.mayFlowTaint), f.mayFlowTaint)
	return f.taintMutatesCompoundPath(taint, p)
}

func (f *funcFlow) taintMutatesCompoundPath(taint holderTaint, p canonPath) bool {
	if p.root == nil || (taint.mut.isEmpty() && taint.errorsAsWrites.isEmpty() && taint.nonNilWrites.isEmpty()) {
		return false
	}
	var all bitSet
	all.union(taint.mut)
	all.union(taint.errorsAsWrites)
	all.union(taint.nonNilWrites)
	matched := false
	all.forEach(func(id pathID) {
		if matched {
			return
		}
		if obj := f.mutVars.objOf(id); obj != nil {
			if obj == p.root || p.usesIndexVar(obj) {
				matched = true
			}
			return
		}
		mp := f.mutVars.pathOf(id)
		if mp.root == nil {
			return
		}
		if f.mutPathAffectsTarget(mp, p) {
			matched = true
		}
	})
	return matched
}

func (f *funcFlow) mutPathAffectsTarget(mp, target canonPath) bool {
	if mp.root == nil || target.root == nil {
		return false
	}
	last := mp.segs[len(mp.segs)-1]
	// Sentinel `*litnil` only tags slice/array knownZeroInit alongside an element entry.
	if last.kind == pathSegConstIdx && last.indexKey == "*litnil" {
		return false
	}
	// Sentinel `*indirect:<type>` from an indirect write `*p = ...` inside a closure.
	if last.kind == pathSegConstIdx && strings.HasPrefix(last.indexKey, "*indirect:") {
		return f.pathIndexKeyMayAliasIndirectWrite(target, mp.typ) ||
			f.pathMayAliasIndirectFieldWrite(target, mp.typ) ||
			f.pathMayAliasIndirectStructWrite(target, mp.typ) ||
			f.pathMayAliasIndirectElemWrite(target, mp.typ)
	}
	// Synthetic pointer-based struct-field write (`<unknownAddr>.<fld>`) through a
	// closure-local alias or closure parameter.
	if mp.root == unknownAddrVar && last.kind == pathSegField && last.field != nil {
		fld := last.field
		return f.fieldWriteMayAliasTarget(mp, fld, target) ||
			f.pathIndexKeyMayAliasFieldWrite(target, fld, mp, false, false)
	}
	// Synthetic container element write (`*elem:<type>` / `*elem-del:<type>`) through
	// a closure-local/param slice/map alias or dereferenced container pointer.
	if mp.root == unknownAddrVar && last.kind == pathSegConstIdx &&
		(strings.HasPrefix(last.indexKey, "*elem:") || strings.HasPrefix(last.indexKey, "*elem-del:")) {
		if f.containers != nil {
			for _, cp := range f.containers.paths {
				if f.derefContainerMayAlias(mp.typ, cp) && (target.hasStrictPrefix(cp) || f.elemWriteMayMutateIndexKey(cp, target)) {
					return true
				}
			}
		}
		return false
	}
	// Sentinel `*deref` on prefix baseP (`*s.ptr = ...`, `s.ptr.Reset()`, `load(s.ptr)`).
	if last.kind == pathSegConstIdx && last.indexKey == "*deref" {
		baseP := mp.prefixAt(len(mp.segs) - 1)
		if target.hasStrictPrefix(baseP) || target.usesStrictIndexKeyPrefix(baseP) {
			return true
		}
		return isPointerType(baseP.typ) && f.pathIndexKeyMayAliasIndirectWrite(target, derefType(baseP.typ))
	}
	// Sentinel `*del:<constKey>` on map prefix (`delete(m, k)`, `clear(m)`).
	if last.kind == pathSegConstIdx && last.isMapIndex && len(last.indexKey) >= 5 && last.indexKey[:5] == "*del:" {
		mapP := mp.prefixAt(len(mp.segs) - 1)
		constKey := last.indexKey[5:]
		return f.mapElementMutationAffects(mapP, constKey, target)
	}
	// Container wildcard `cp[*]` or `mp[*]`.
	if last.kind == pathSegVarIdx && last.indexVar == nil {
		contP := mp.prefixAt(len(mp.segs) - 1)
		if last.isMapIndex {
			return f.mapElementMutationAffects(contP, "", target)
		}
		return f.sliceElementMutationAffects(contP, "", target) || f.elemWriteMayMutateIndexKey(contP, target)
	}
	// Exact or wildcard-prefixed compound path write (`s.conn = ...`, `xs[0] = ...`, `m[k] = ...`, `boxes[*].Ptr = ...`).
	if pathMatchesWithWildcardPrefix(mp, target) || target.usesIndexKeyPrefix(mp) {
		return true
	}
	if mp.isMapLookup() {
		if mapP, ok := mp.parentPath(); ok {
			constKey := ""
			if last.kind == pathSegConstIdx {
				constKey = last.indexKey
			}
			if f.mapElementMutationAffects(mapP, constKey, target) {
				return true
			}
		}
	}
	if mp.isSliceOrArrayIndex() {
		if contP, ok := mp.parentPath(); ok {
			constKey := ""
			if last.kind == pathSegConstIdx {
				constKey = last.indexKey
			}
			if f.sliceElementMutationAffects(contP, constKey, target) || f.elemWriteMayMutateIndexKey(contP, target) {
				return true
			}
		}
	}
	if fld := mp.lastField(); fld != nil {
		if f.fieldWriteMayAliasTarget(mp, fld, target) {
			return true
		}
		mpNoPtr := !mp.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(mp.root)
		mpNonAliasing := mpNoPtr && !f.hasAddrTakenValuePrefix(mp)
		if f.pathIndexKeyMayAliasFieldWrite(target, fld, mp, mpNoPtr, mpNonAliasing) {
			return true
		}
	}
	return false
}

func pathMatchesWithWildcardPrefix(pattern, target canonPath) bool {
	if pattern.root != target.root || len(target.segs) < len(pattern.segs) {
		return false
	}
	for i, pSeg := range pattern.segs {
		tSeg := target.segs[i]
		if pSeg.kind == pathSegVarIdx && pSeg.indexVar == nil {
			if (tSeg.kind != pathSegVarIdx && tSeg.kind != pathSegConstIdx && tSeg.kind != pathSegSelKey) || pSeg.isMapIndex != tSeg.isMapIndex {
				return false
			}
			continue
		}
		if !pSeg.equal(tSeg) {
			return false
		}
	}
	return true
}

func (f *funcFlow) sliceElementMutationAffects(contP canonPath, constKey string, target canonPath) bool {
	if target.hasStrictPrefix(contP) {
		if constKey == "" {
			return true
		}
		tSeg := target.segs[len(contP.segs)]
		if tSeg.kind != pathSegConstIdx || tSeg.indexKey == constKey {
			return true
		}
	}
	if f.cMeta != nil {
		if cid, okC := f.containers.lookup(contP); okC {
			for otherIdx, otherP := range f.containers.paths {
				otherCID := pathID(otherIdx)
				if otherCID != cid && (f.derivedBacking(cid, otherCID) || f.speculativeExternalAlias(cid, otherCID)) && target.hasStrictPrefix(otherP) {
					return true
				}
			}
		}
	}
	return false
}

func (f *funcFlow) mapElementMutationAffects(mapP canonPath, constKey string, target canonPath) bool {
	matchesMap := func(mp canonPath) bool {
		if !target.hasStrictPrefix(mp) {
			return false
		}
		if constKey == "" {
			return true
		}
		tSeg := target.segs[len(mp.segs)]
		return tSeg.kind != pathSegConstIdx || tSeg.indexKey == constKey
	}
	if matchesMap(mapP) {
		return true
	}
	if f.cMeta != nil {
		if cid, okC := f.containers.lookup(mapP); okC {
			for otherIdx, otherP := range f.containers.paths {
				otherCID := pathID(otherIdx)
				if otherCID != cid && otherP.isMap && (f.derivedBacking(cid, otherCID) || f.speculativeExternalAlias(cid, otherCID)) && matchesMap(otherP) {
					return true
				}
			}
		}
	}
	return false
}

func (f *funcFlow) fieldWriteMayAliasTarget(writtenPath canonPath, fld *types.Var, target canonPath) bool {
	if fld == nil || target.root == nil {
		return false
	}
	writtenNoPtrHop := writtenPath.root != unknownAddrVar && !writtenPath.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(writtenPath.root)
	writtenNonAliasing := writtenNoPtrHop && !f.hasAddrTakenValuePrefix(writtenPath)
	writtenFreshUnescapedPtr := writtenPath.root != unknownAddrVar && len(writtenPath.segs) == 1 && f.isUnescapedFreshLocalPtr(writtenPath.root)
	for i, seg := range target.segs {
		if seg.kind != pathSegField || seg.field != fld {
			continue
		}
		if target.root == writtenPath.root {
			return true
		}
		if writtenNonAliasing || writtenFreshUnescapedPtr {
			return false
		}
		if i == 0 && f.isUnescapedFreshLocalPtr(target.root) {
			continue
		}
		otherNoPtrHop := !target.hasPointerHopBeforeSeg(i) && !isPackageGlobalVar(target.root)
		if writtenNoPtrHop && otherNoPtrHop {
			continue
		}
		if otherNoPtrHop && !f.hasAddrTakenValuePrefix(target.prefixAt(i+1)) {
			continue
		}
		return true
	}
	return false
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
		if assign, ok := cc.Comm.(*ast.AssignStmt); ok {
			for _, lhs := range assign.Lhs {
				f.prescanMapWriteTarget(lhs)
			}
		}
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
	if isNonPanickingArrayRange(f.info, s) {
		f.nonPanickingRangeX[s.X] = true
	} else if arrLen, ok := isArrayPtrType(f.info.TypeOf(s.X)); ok && arrLen > 0 && s.Value != nil && !isBlankIdent(s.Value) {
		f.panickingArrayPtrRangeX[s.X] = true
		f.prescanDerefBase(s.X)
	}
	if s.X != nil {
		if base, st := decomposePath(f.info, s.X); st == pathOK && base.depth+1 <= maxTrackedPathDepth {
			if base.isMap {
				f.paths.internPath(base)
			}
			if kID := baseIdentOf(s.Key); kID != nil && kID.Name != "_" {
				if kv, ok := f.info.ObjectOf(kID).(*types.Var); ok && !isPackageGlobalVar(kv) {
					var elemType types.Type
					isMapIdx := false
					if mt := underlyingMapType(base.typ); mt != nil && !isFloatOrComplexType(mt.Key()) {
						elemType = mt.Elem()
						isMapIdx = true
					} else if sl, ok := base.typ.Underlying().(*types.Slice); ok {
						elemType = sl.Elem()
					} else if _, ok := isArrayPtrType(base.typ); ok {
						elemType = base.typ.Underlying().(*types.Pointer).Elem().Underlying().(*types.Array).Elem()
					} else if _, ok := isArrayType(base.typ); ok {
						elemType = base.typ.Underlying().(*types.Array).Elem()
					}
					if isPtrOrMapType(elemType) {
						seg := pathSeg{kind: pathSegVarIdx, indexVar: kv, isMapIndex: isMapIdx}
						elemPath := base.appendSeg(seg, "["+kID.Name+"]", "["+kID.Name+"]", elemType)
						f.paths.internPath(elemPath)
					}
				}
			}
		}
	}
}

func (f *funcFlow) recordNilCheckExpr(expr ast.Expr) {
	if expr == nil {
		return
	}
	p, status := resolveNilComparePath(f.info, expr)
	switch status {
	case pathOK:
		pid := f.paths.internPath(p)
		f.hasNilCheck.set(pid)
	case pathNonStable, pathTooDeep:
		if isPtrOrMapType(f.info.TypeOf(expr)) {
			f.nonStable.intern(f.info, f.fset(), expr)
		}
	}
}

func (f *funcFlow) checkPathUse(pid pathID, display string, pos token.Pos, state *flowState, ec *evalCtx, propagate, isMapWrite bool) bool {
	if !state.reachable {
		return true
	}
	p := f.paths.pathOf(pid)
	if p.root != nil && isTestingPointerType(p.typ) {
		return true
	}
	if p.isBare() && p.root != nil && f.inCgoFile && isCgoSyntheticIdent(p.root.Name()) {
		return true
	}
	// Recovered-panic exits in direct IIFEs depend exclusively on Phase-1a
	// hard proofs (!isHardProvenNonNil) in both Phase 1a and Phase 1b so soft
	// policyTrusted/postReportNonNil coverage never suppresses a panic exit.
	if p.isSliceOrArrayIndex() {
		f.markSliceElemInBounds(p, state)
	}
	elemHard, elemSoft := f.containerProvesElemNonNil(p, *state, ec != nil && ec.hardOnly)
	if propagate && ec != nil && ec.trackPanicDerefs && !state.isHardProvenNonNil(pid) && !elemHard {
		ec.sawUnguardedDeref = true
	}
	if ec != nil && ec.hardOnly {
		return true
	}
	covered := state.nonNil.has(pid) || state.postReportNonNil.has(pid) || elemHard || (elemSoft && !state.knownNil.has(pid))
	if !isFileInPackage(f.pass.Fset, f.fileIndex, pos) {
		return true
	}
	if f.suppressAllNoLint {
		return true
	}
	var suppressProp bool
	if f.cfg.DisableNoLint {
		suppressProp = f.noLint.hasPluginNoLintLine(f.pass.Fset, pos)
	} else if f.noLint.hasLine(f.pass.Fset, pos) {
		return covered
	}

	if propagate && !suppressProp {
		f.propagatePostReport(state, pid)
		if ec != nil && ec.phase1Derefed != nil {
			ec.phase1Derefed.set(pid)
		}
	}
	if covered {
		return true
	}
	if ec == nil || !ec.emit || ec.emitter == nil {
		return false
	}

	if display == "" {
		display = f.paths.displayOf(pid)
	}
	if suppressProp {
		lk := emittedLineKey{line: positionKey(f.pass.Fset, pos), target: display}
		if ec.emitter.emittedPluginLine[lk] {
			return false
		}
		ec.emitter.emittedPluginLine[lk] = true
	}

	key := emittedKey{pos: pos, target: display}
	if ec.emitter.emitted[key] {
		return false
	}
	ec.emitter.emitted[key] = true

	incomplete := f.hasIncompleteNilCheckPath(pid, pos, state, ec)
	f.appendPathDiagnostic(ec.emitter, p, display, pos, incomplete, isMapWrite)
	return false
}

func (f *funcFlow) appendPathDiagnostic(emitter *diagEmitter, p canonPath, display string, pos token.Pos, incomplete, isMapWrite bool) {
	if display == "" {
		display = p.display
	}
	var category, message string
	switch {
	case isMapWrite && incomplete:
		category = CategoryIncompleteGuard
		message = fmt.Sprintf("map %q has a nil check that may not cover this write", display)
	case isMapWrite:
		category = CategoryNilMapWrite
		message = fmt.Sprintf("map %q is written to in this function without a nil check", display)
	case p.depth == 0 && incomplete:
		category = CategoryIncompleteGuard
		message = fmt.Sprintf("pointer %q has a nil check that may not cover this use", display)
	case p.depth == 0:
		category = CategoryUnguardedPointer
		message = fmt.Sprintf("pointer %q is used in this function but never nil-checked", display)
	case incomplete:
		category = CategoryIncompleteGuard
		message = fmt.Sprintf("path %q has a nil check that may not cover this use", display)
	default:
		category = CategoryUnguardedPath
		message = fmt.Sprintf("path %q is used in this function but never nil-checked", display)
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

func (f *funcFlow) checkNonStableUse(expr ast.Expr, pos token.Pos, state *flowState, ec *evalCtx, propagate, isMapWrite bool) bool {
	if !state.reachable || expr == nil {
		return true
	}
	if isGuaranteedNonNilExpr(f.info, expr) {
		return true
	}
	t := f.info.TypeOf(expr)
	if isTestingPointerType(t) {
		return true
	}
	if exprSegmentDepth(f.info, expr) > maxTrackedPathDepth {
		return true
	}
	// [R-PATH] Row 0 & concrete container local nil-evidence for non-stable
	// slice/array indexing `xs[expr]` (never arbitrary map indexing `m[expr]`).
	elemContainerZeroNil := false
	if idx, isIdx := unwrapParen(expr).(*ast.IndexExpr); isIdx && !isMapType(f.info.TypeOf(idx.X)) {
		if baseP, st := decomposePath(f.info, idx.X); st == pathOK {
			if cid, okC := f.containers.lookup(baseP); okC {
				fact := f.getContainerFact(*state, cid)
				if fact.allElemsHard {
					return true
				}
				if (ec == nil || !ec.hardOnly) && fact.allElemsSoft {
					return true
				}
				if fact.knownZeroInit {
					elemContainerZeroNil = true
				}
			}
		}
	}
	if propagate && ec != nil && ec.trackPanicDerefs {
		ec.sawUnguardedDeref = true
	}
	if ec != nil && ec.hardOnly {
		return true
	}
	nsID, entry, ok := f.nonStable.lookup(f.info, f.fset(), expr)
	if !ok {
		entry, ok = buildNonStableEntry(f.info, f.fset(), expr)
		if !ok {
			return true
		}
		nsID = pathID(len(f.nonStable.entries))
	}
	hasLitNil := isNilExpr(f.info, expr) || (int(nsID) < len(f.nonStable.entries) && state.nonStableLitNil.has(nsID))
	isCovered := int(nsID) < len(f.nonStable.entries) && state.nonStableCovered.has(nsID)
	hasCheck := int(nsID) < len(f.nonStable.entries) && state.nonStableChecked.has(nsID)

	shouldReport := false
	if hasLitNil {
		shouldReport = true
	} else if entry.isMapLookup || elemContainerZeroNil {
		shouldReport = !isCovered || f.cfg.Strict
	} else {
		shouldReport = f.cfg.Strict
	}
	if !shouldReport {
		return true
	}
	if !isFileInPackage(f.pass.Fset, f.fileIndex, pos) || f.suppressAllNoLint {
		return true
	}
	var suppressProp bool
	if f.cfg.DisableNoLint {
		suppressProp = f.noLint.hasPluginNoLintLine(f.pass.Fset, pos)
	} else if f.noLint.hasLine(f.pass.Fset, pos) {
		return false
	}
	if ec == nil || !ec.emit || ec.emitter == nil {
		return false
	}
	if suppressProp {
		lk := emittedLineKey{line: positionKey(f.pass.Fset, pos), target: entry.display}
		if ec.emitter.emittedPluginLine[lk] {
			return false
		}
		ec.emitter.emittedPluginLine[lk] = true
	}
	key := emittedKey{pos: pos, target: entry.display}
	if ec.emitter.emitted[key] {
		return false
	}
	ec.emitter.emitted[key] = true

	// Classify category per [R-PATH] Authoritative Non-Stable Decision Table.
	isPathCat := entry.isMapLookup || elemContainerZeroNil
	if !isPathCat && entry.isFieldOrIdx {
		// Field extensions (m[fn()].Ptr, items[i+1].Ptr) and index extensions
		// of non-stable bases (getSlice()[i]) use NG002; bare non-stable slice
		// indexing (items[i+1]) without container nil-evidence uses NG001.
		if _, isSel := unwrapParen(expr).(*ast.SelectorExpr); isSel {
			isPathCat = true
		} else if idx, isIdx := unwrapParen(expr).(*ast.IndexExpr); isIdx {
			if _, st := decomposePath(f.info, idx.X); st != pathOK {
				isPathCat = true
			}
		}
	}
	var p canonPath
	if isPathCat {
		p.depth = 1
	}
	f.appendPathDiagnostic(ec.emitter, p, entry.display, pos, hasCheck, isMapWrite)
	return false
}

func (f *funcFlow) hasIncompleteNilCheckPath(pid pathID, usePos token.Pos, state *flowState, ec *evalCtx) bool {
	if state.priorNilCheck.has(pid) || state.transferredPriorCheck.has(pid) {
		return true
	}
	if f.hasNilCheck.has(pid) && f.hasReachableSameValueNilCheck(ec.curBlock, ec.curNodeIdx, usePos, pid, ec.phase1a) {
		return true
	}
	// Alias-aware forward/sibling check per [R-COPY] & [R-CHECK].
	foundAliasCheck := false
	f.forEachEffectivePathAlias(*state, pid, func(other pathID, mask linkDemoteMask) {
		if foundAliasCheck || !mask.isUndemoted() {
			return
		}
		if f.hasNilCheck.has(other) && f.hasReachableSameValueNilCheck(ec.curBlock, ec.curNodeIdx, usePos, other, ec.phase1a) {
			foundAliasCheck = true
		}
	})
	return foundAliasCheck
}

func (f *funcFlow) hasReachableSameValueNilCheck(curBlock *cfg.Block, curNodeIdx int, usePos token.Pos, pid pathID, feas *phase1aFeasibility) bool {
	if curBlock == nil {
		return false
	}
	p := f.paths.pathOf(pid)
	if p.root == nil {
		return false
	}
	if f.nodeHasNilCheckAfter(curBlock, curNodeIdx, usePos, p) {
		return true
	}
	curWrites := curNodeIdx >= 0 && f.nodeWritesPath(curBlock, curNodeIdx, p)
	if curNodeIdx < 0 {
		curWrites = f.blockEntryWritesPath(curBlock, p)
	}
	if !curWrites {
		written := false
		for i := curNodeIdx + 1; i < len(curBlock.Nodes); i++ {
			if f.nodeHasNilCheck(curBlock, i, p) {
				return true
			}
			if f.nodeWritesPath(curBlock, i, p) {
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
				if f.edgeRangeOverFuncWritesPath(curBlock, target, p) {
					continue
				}
				if feas.isBlockReachable(target) {
					seeds = append(seeds, target)
				}
			}
			if f.forwardSearchNilCheck(seeds, p, nil, feas) {
				return true
			}
		}
	}

	if f.blockEntryWritesPath(curBlock, p) {
		return false
	}
	if curNodeIdx > 0 {
		for i := range curNodeIdx {
			if f.nodeWritesPath(curBlock, i, p) {
				return false
			}
		}
	}

	seeds := f.collectSiblingForwardSeeds(curBlock, pid, p, feas)
	return f.forwardSearchNilCheck(seeds, p, curBlock, feas)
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

func (f *funcFlow) collectSiblingForwardSeeds(curBlock *cfg.Block, pid pathID, p canonPath, feas *phase1aFeasibility) []*cfg.Block {
	if len(f.preds) == 0 {
		return nil
	}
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
			if f.edgeRangeOverFuncWritesPath(pred, blk, p) {
				continue
			}
			if f.isNaturalBackEdge(pred, blk) && f.loopReassigned[blk.Index].has(pid) {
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
				if f.edgeRangeOverFuncWritesPath(pred, target, p) {
					continue
				}
				if feas.isBlockReachable(target) {
					seeds = append(seeds, target)
				}
			}
			if !f.blockWritesPath(pred, p) {
				queue = append(queue, pred)
			}
		}
	}
	return seeds
}

func (f *funcFlow) forwardSearchNilCheck(seeds []*cfg.Block, p canonPath, skip *cfg.Block, feas *phase1aFeasibility) bool {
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
		if f.blockEntryWritesPath(blk, p) {
			continue
		}
		written := false
		for i := range blk.Nodes {
			if f.nodeHasNilCheck(blk, i, p) {
				return true
			}
			if f.nodeWritesPath(blk, i, p) {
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
			if f.edgeRangeOverFuncWritesPath(blk, target, p) {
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

func (f *funcFlow) blockWritesPath(blk *cfg.Block, p canonPath) bool {
	if f.blockEntryWritesPath(blk, p) {
		return true
	}
	for i := range blk.Nodes {
		if f.nodeWritesPath(blk, i, p) {
			return true
		}
	}
	return false
}

func (f *funcFlow) edgeRangeOverFuncWritesPath(src, dst *cfg.Block, p canonPath) bool {
	for _, rs := range f.exitedRangeOverFuncs(src, dst) {
		if f.exprTaintMutatesPath(rs.X, p) {
			return true
		}
	}
	return false
}

func (f *funcFlow) exprTaintMutatesPath(expr ast.Expr, p canonPath) bool {
	if f.exprTaintMutatesObj(expr, p.root) {
		return true
	}
	for _, seg := range p.segs {
		if (seg.kind == pathSegVarIdx || seg.kind == pathSegSelKey) && seg.indexVar != nil && f.exprTaintMutatesObj(expr, seg.indexVar) {
			return true
		}
	}
	if !p.isBare() {
		taint := f.expandInvokedTaint(f.exprTaint(expr, f.mayFlowTaint), f.mayFlowTaint)
		if f.taintMutatesCompoundPath(taint, p) {
			return true
		}
	}
	return false
}

func (f *funcFlow) exprCanMutatePath(expr ast.Expr, p canonPath) bool {
	if f.exprCanMutateObj(expr, p.root) {
		return true
	}
	for _, seg := range p.segs {
		if (seg.kind == pathSegVarIdx || seg.kind == pathSegSelKey) && seg.indexVar != nil && f.exprCanMutateObj(expr, seg.indexVar) {
			return true
		}
	}
	if expr == nil || p.root == nil {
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
			if f.callTargetsCompoundPath(x, p) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

// callTargetsCompoundPath reports whether call is an intervening invalidating
// operation for tracked path p under [R-CHECK] kinds (b) and (c) — including
// pointer/map/slice receiver TargetingOps, implicit pointer-receiver address
// takes, pointer/map/slice arguments, explicit &sub arguments, errors.As(&sub),
// mutating builtins (delete, clear, copy, non-fresh append), same-package
// callees/callbacks targeting package globals, and closure compound writes.
func (f *funcFlow) callTargetsCompoundPath(call *ast.CallExpr, p canonPath) bool {
	if call == nil || p.root == nil {
		return false
	}
	addrTargetsPath := func(tp canonPath) bool {
		if p.hasPrefix(tp) || p.usesIndexKeyPrefix(tp) {
			return true
		}
		if tp.isSliceOrArrayIndex() {
			if parent, ok := tp.parentPath(); ok {
				constKey := ""
				if last := tp.segs[len(tp.segs)-1]; last.kind == pathSegConstIdx {
					constKey = last.indexKey
				}
				if f.sliceElementMutationAffects(parent, constKey, p) {
					return true
				}
			}
		}
		if fld := tp.lastField(); fld != nil && f.fieldWriteMayAliasTarget(tp, fld, p) {
			return true
		}
		return false
	}

	if !isRealCall(f.info, call) {
		derefMatchesPath := func(contType types.Type, constKey string, isMap bool) bool {
			if f.containers == nil {
				return false
			}
			for _, cp := range f.containers.paths {
				if isMap && !cp.isMap {
					continue
				}
				if !f.derefContainerMayAlias(contType, cp) {
					continue
				}
				if isMap {
					if f.mapElementMutationAffects(cp, constKey, p) {
						return true
					}
				} else if f.sliceElementMutationAffects(cp, "", p) {
					return true
				}
			}
			return false
		}
		if isBuiltinCall(f.info, call, "delete") && len(call.Args) == 2 {
			constKey := ""
			if seg, _, _, okK := resolveStableIndex(f.info, call.Args[1], true); okK && seg.kind == pathSegConstIdx {
				constKey = seg.indexKey
			}
			if mp, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, call.Args[0])); st == pathOK {
				return f.mapElementMutationAffects(mp, constKey, p)
			}
			if _, contType, _, okD := extractDerefContainerBase(f.info, call.Args[0]); okD && isMapType(contType) {
				return derefMatchesPath(contType, constKey, true)
			}
			return false
		}
		if isBuiltinCall(f.info, call, "clear") && len(call.Args) == 1 {
			if isMapType(f.info.TypeOf(call.Args[0])) {
				if mp, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, call.Args[0])); st == pathOK {
					return f.mapElementMutationAffects(mp, "", p)
				}
				if _, contType, _, okD := extractDerefContainerBase(f.info, call.Args[0]); okD && isMapType(contType) {
					return derefMatchesPath(contType, "", true)
				}
			} else if sp, _, okS := unwrapSharedSliceTarget(f.info, call.Args[0]); okS {
				return f.sliceElementMutationAffects(sp, "", p)
			} else if _, contType, _, okD := extractDerefContainerBase(f.info, call.Args[0]); okD && isSliceType(contType) {
				return derefMatchesPath(contType, "", false)
			}
			return false
		}
		if isBuiltinCall(f.info, call, "copy") && len(call.Args) == 2 {
			if dstP, _, okD := unwrapSharedSliceTarget(f.info, call.Args[0]); okD {
				return f.sliceElementMutationAffects(dstP, "", p)
			}
			if _, contType, _, okD := extractDerefContainerBase(f.info, call.Args[0]); okD && isSliceType(contType) {
				return derefMatchesPath(contType, "", false)
			}
			return false
		}
		if isBuiltinCall(f.info, call, "append") && len(call.Args) >= 2 && !isProvablyFreshAppendBase(f.info, call.Args[0]) {
			if baseP, partial, okB := unwrapSharedSliceTarget(f.info, call.Args[0]); okB {
				if partial && f.sliceElementMutationAffects(baseP, "", p) {
					return true
				}
				// Non-fresh append mutates derivedBacking / speculativeExternalAlias containers
				// (and out-of-bounds elements if assigned back, where AssignStmt already checks LHS).
				if f.cMeta != nil {
					if cid, okC := f.containers.lookup(baseP); okC {
						for otherIdx, otherP := range f.containers.paths {
							otherCID := pathID(otherIdx)
							if otherCID != cid && (f.derivedBacking(cid, otherCID) || f.speculativeExternalAlias(cid, otherCID)) && p.hasStrictPrefix(otherP) {
								return true
							}
						}
					}
				}
			} else if _, contType, _, okD := extractDerefContainerBase(f.info, call.Args[0]); okD && isSliceType(contType) {
				return derefMatchesPath(contType, "", false)
			}
		}
		return false
	}

	if f.callTargetsPkgPath(call, p) {
		return true
	}

	// Real call: check method receiver.
	if sel, isSel := unwrapParen(call.Fun).(*ast.SelectorExpr); isSel {
		if selection := f.info.Selections[sel]; selection != nil && selection.Kind() == types.MethodVal {
			if finalRecvP, finalRecvType, okR := resolveMethodFinalReceiver(f.info, sel); okR {
				isPtrRecvSig := selectionHasPtrRecv(selection)
				if !isPointerType(finalRecvType) && isPtrRecvSig {
					if addrTargetsPath(finalRecvP) {
						return true
					}
				} else if isPointerType(finalRecvType) {
					if p.hasStrictPrefix(finalRecvP) || p.usesStrictIndexKeyPrefix(finalRecvP) {
						return true
					}
				} else if isMapType(finalRecvType) {
					if p.usesStrictIndexKeyPrefix(finalRecvP) || f.mapElementMutationAffects(finalRecvP, "", p) {
						return true
					}
				} else if sliceBase, _, okS := unwrapSharedSliceTarget(f.info, sel.X); okS && finalRecvP.equal(sliceBase) {
					if f.sliceElementMutationAffects(sliceBase, "", p) {
						return true
					}
				} else if isSliceType(finalRecvType) {
					if f.sliceElementMutationAffects(finalRecvP, "", p) {
						return true
					}
				}
			}
		}
	}

	// Real call arguments (including errors.As(&target)).
	if isErrorsAsCall(f.info, call) && len(call.Args) >= 2 {
		if u, isU := unwrapParen(call.Args[1]).(*ast.UnaryExpr); isU && u.Op == token.AND {
			if tp, st := decomposePath(f.info, u.X); st == pathOK {
				if p.hasPrefix(tp) || p.usesIndexKeyPrefix(tp) {
					return true
				}
			}
		}
	}
	for _, arg := range call.Args {
		a := unwrapParen(arg)
		if u, isAddr := a.(*ast.UnaryExpr); isAddr && u.Op == token.AND && !f.errorsAsAddrExprs[u] {
			if tp, st := decomposePath(f.info, u.X); st == pathOK && addrTargetsPath(tp) {
				return true
			}
			continue
		}
		if sliceBase, _, okS := unwrapSharedSliceTarget(f.info, a); okS {
			if f.sliceElementMutationAffects(sliceBase, "", p) {
				return true
			}
			continue
		}
		if argP, st := decomposePath(f.info, unwrapSharedMapConvExpr(f.info, a)); st == pathOK {
			if argP.isPtr {
				if p.hasStrictPrefix(argP) || p.usesStrictIndexKeyPrefix(argP) {
					return true
				}
			} else if argP.isMap {
				if p.usesStrictIndexKeyPrefix(argP) || f.mapElementMutationAffects(argP, "", p) {
					return true
				}
			}
		}
	}

	return f.callCanMutatePathViaTaint(call, p)
}

func (f *funcFlow) callTargetsPkgPath(call *ast.CallExpr, p canonPath) bool {
	if f.callTargetsPkgObj(call, p.root) {
		return true
	}
	for _, tp := range f.callTargetsPkgPaths(call) {
		if p.hasPrefix(tp) {
			return true
		}
		if tp.isMap && f.mapElementMutationAffects(tp, "", p) {
			return true
		}
		if containerFamily(tp.typ) == 1 && f.sliceElementMutationAffects(tp, "", p) {
			return true
		}
		if tp.isSliceOrArrayIndex() {
			if parent, ok := tp.parentPath(); ok {
				constKey := ""
				if last := tp.segs[len(tp.segs)-1]; last.kind == pathSegConstIdx {
					constKey = last.indexKey
				}
				if f.sliceElementMutationAffects(parent, constKey, p) {
					return true
				}
			}
		}
		if tp.isMapLookup() {
			if mapP, ok := tp.parentPath(); ok {
				constKey := ""
				if last := tp.segs[len(tp.segs)-1]; last.kind == pathSegConstIdx {
					constKey = last.indexKey
				}
				if f.mapElementMutationAffects(mapP, constKey, p) {
					return true
				}
			}
		}
		if fld := tp.lastField(); fld != nil && f.fieldWriteMayAliasTarget(tp, fld, p) {
			return true
		}
	}
	return false
}

func (f *funcFlow) blockEntryWritesPath(blk *cfg.Block, p canonPath) bool {
	switch blk.Kind {
	case cfg.KindRangeLoop, cfg.KindRangeDone:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		return ok && f.isRangeOverFunc(rs) && f.exprTaintMutatesPath(rs.X, p)
	case cfg.KindRangeBody:
		rs, ok := blk.Stmt.(*ast.RangeStmt)
		if !ok {
			return false
		}
		return f.targetWritesPath(rs.Key, p) || f.targetWritesPath(rs.Value, p)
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
			if f.targetWritesPath(lhs, p) {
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

func (f *funcFlow) targetWritesPath(target ast.Expr, p canonPath) bool {
	if target == nil || p.root == nil {
		return false
	}
	if id := baseIdentOf(target); id != nil && id.Name != "_" {
		obj := f.info.ObjectOf(id)
		if obj == p.root || p.usesIndexVar(obj) {
			return true
		}
	} else if star, isStar := unwrapParen(target).(*ast.StarExpr); isStar {
		if tp, st := decomposePath(f.info, target); st == pathOK && (p.hasStrictPrefix(tp) || p.usesStrictIndexKeyPrefix(tp)) {
			return true
		}
		if f.starWriteMayMutateObj(star, p.root) {
			return true
		}
	} else if tp, st := decomposePath(f.info, target); st == pathOK {
		if p.hasPrefix(tp) || p.usesIndexKeyPrefix(tp) {
			return true
		}
	}
	return f.exprCanMutatePath(target, p)
}

type nodeEffectsVisitor struct {
	// includeGoCall visits GoStmt.Call as a call expression (including its
	// asynchronous body/effects) instead of only its synchronously evaluated
	// callee and arguments.
	includeGoCall bool
	onWriteIdent  func(*ast.Ident) bool
	onWriteExpr   func(ast.Expr) bool
	onWriteStar   func(*ast.StarExpr) bool
	onExpr        func(ast.Expr) bool
}

// visitNodeEffects walks the direct write targets and evaluated expressions of
// a CFG block node, stopping early if any callback returns false.
func (f *funcFlow) visitNodeEffects(n ast.Node, v nodeEffectsVisitor) bool {
	if n == nil {
		return true
	}
	if expr, ok := n.(ast.Expr); ok && (f.rangeKeyVal[expr] || f.nonPanickingRangeX[expr]) {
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
		for _, l := range s.Lhs {
			if s.Tok == token.ASSIGN || s.Tok == token.DEFINE {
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
			if v.onWriteExpr != nil && !v.onWriteExpr(l) {
				return false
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
		if v.onWriteExpr != nil {
			for _, name := range s.Names {
				if name != nil && name.Name != "_" && !v.onWriteExpr(name) {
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
		if v.onWriteExpr != nil && !v.onWriteExpr(s.X) {
			return false
		}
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

func (f *funcFlow) nodeWritesPath(blk *cfg.Block, nodeIdx int, p canonPath) bool {
	if nodeIdx < 0 || nodeIdx >= len(blk.Nodes) || p.root == nil {
		return false
	}
	written := false
	f.visitNodeEffects(blk.Nodes[nodeIdx], nodeEffectsVisitor{
		includeGoCall: true,
		onWriteIdent: func(id *ast.Ident) bool {
			obj := f.info.ObjectOf(id)
			if obj == p.root || p.usesIndexVar(obj) {
				written = true
				return false
			}
			return true
		},
		onWriteExpr: func(l ast.Expr) bool {
			if id := baseIdentOf(l); id != nil && id.Name != "_" {
				obj := f.info.ObjectOf(id)
				if obj == p.root || p.usesIndexVar(obj) {
					written = true
					return false
				}
				return true
			}
			if _, isStar := unwrapParen(l).(*ast.StarExpr); isStar {
				if tp, st := decomposePath(f.info, l); st == pathOK && (p.hasStrictPrefix(tp) || p.usesStrictIndexKeyPrefix(tp)) {
					written = true
					return false
				}
				return true
			}
			if tp, st := decomposePath(f.info, l); st == pathOK {
				if p.hasPrefix(tp) || p.usesIndexKeyPrefix(tp) {
					written = true
					return false
				}
				if tp.isSliceOrArrayIndex() {
					if parent, ok := tp.parentPath(); ok {
						constKey := ""
						if last := tp.segs[len(tp.segs)-1]; last.kind == pathSegConstIdx {
							constKey = last.indexKey
						}
						if f.sliceElementMutationAffects(parent, constKey, p) {
							written = true
							return false
						}
					}
				} else if tp.isMapLookup() {
					if mapP, ok := tp.parentPath(); ok {
						constKey := ""
						if last := tp.segs[len(tp.segs)-1]; last.kind == pathSegConstIdx {
							constKey = last.indexKey
						}
						if f.mapElementMutationAffects(mapP, constKey, p) {
							written = true
							return false
						}
					}
				}
				if fld := tp.lastField(); fld != nil && f.fieldWriteMayAliasTarget(tp, fld, p) {
					written = true
					return false
				}
			}
			return true
		},
		onWriteStar: func(star *ast.StarExpr) bool {
			if f.addrTakenSet[p.root] && f.starWriteMayMutateObj(star, p.root) {
				written = true
				return false
			}
			return true
		},
		onExpr: func(expr ast.Expr) bool {
			if f.exprCanMutatePath(expr, p) {
				written = true
				return false
			}
			if p.isMapLookup() || p.isSliceOrArrayIndex() {
				if call, ok := unwrapParen(expr).(*ast.CallExpr); ok {
					if isBuiltinCall(f.info, call, "delete") && len(call.Args) == 2 {
						if mp, st := decomposePath(f.info, call.Args[0]); st == pathOK && p.hasStrictPrefix(mp) {
							written = true
							return false
						}
					} else if isBuiltinCall(f.info, call, "clear") && len(call.Args) == 1 {
						if cp, st := decomposePath(f.info, call.Args[0]); st == pathOK && p.hasStrictPrefix(cp) {
							written = true
							return false
						}
					}
				}
			}
			return true
		},
	})
	return written
}

func (f *funcFlow) exprMatchesPath(expr ast.Expr, p canonPath) bool {
	cand, st := resolveNilComparePath(f.info, expr)
	return st == pathOK && cand.equal(p)
}

func (f *funcFlow) nodeHasNilCheck(blk *cfg.Block, nodeIdx int, p canonPath) bool {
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
			if sw == nil {
				return false
			}
			caseExpr := n.(ast.Expr)
			_, tagIsBoolConst := boolConstVal(f.info, sw.Tag)
			if sw.Tag == nil || tagIsBoolConst {
				return f.nodeContainsNilCheck(caseExpr, p, true, token.NoPos)
			}
			if isNilExpr(f.info, caseExpr) && f.exprMatchesPath(sw.Tag, p) {
				return true
			}
			return f.nodeContainsNilCheck(caseExpr, p, false, token.NoPos)
		case branchCond:
			return f.nodeContainsNilCheck(n, p, true, token.NoPos)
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
				if f.exprMatchesPath(targetArg, p) {
					return true
				}
			case testifyRequireTrue, testifyRequireFalse:
				if f.nodeContainsNilCheck(targetArg, p, true, token.NoPos) {
					return true
				}
			}
		}
	}
	if has, handled := f.assignNodeHasNilCheck(n, p, token.NoPos); handled {
		return has
	}
	return f.nodeContainsNilCheck(n, p, false, token.NoPos)
}

func (f *funcFlow) assignNodeHasNilCheck(n ast.Node, p canonPath, afterPos token.Pos) (has, handled bool) {
	switch s := n.(type) {
	case *ast.AssignStmt:
		if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs) {
			for i := range s.Rhs {
				if f.nodeContainsNilCheck(s.Rhs[i], p, f.isRefinableBoolAssignSlot(s.Lhs[i], s.Rhs[i]), afterPos) {
					return true, true
				}
			}
			for _, l := range s.Lhs {
				if f.nodeContainsNilCheck(l, p, false, afterPos) {
					return true, true
				}
			}
			return false, true
		}
	case *ast.ValueSpec:
		if len(s.Names) == len(s.Values) {
			for i := range s.Values {
				if f.nodeContainsNilCheck(s.Values[i], p, f.isRefinableBoolAssignSlot(s.Names[i], s.Values[i]), afterPos) {
					return true, true
				}
			}
			return false, true
		}
	}
	return false, false
}

func (f *funcFlow) nodeHasNilCheckAfter(blk *cfg.Block, nodeIdx int, usePos token.Pos, p canonPath) bool {
	if nodeIdx < 0 || nodeIdx >= len(blk.Nodes) || !usePos.IsValid() {
		return false
	}
	if bareTestifyAssertCall(f.info, blk.Nodes[nodeIdx]) != nil {
		return false
	}
	if has, handled := f.assignNodeHasNilCheck(blk.Nodes[nodeIdx], p, usePos); handled {
		return has
	}
	inCond := nodeIdx == len(blk.Nodes)-1 && (f.classifyBranch(blk) == branchCond || f.classifyBranch(blk) == branchSwitch)
	return f.nodeContainsNilCheck(blk.Nodes[nodeIdx], p, inCond, usePos)
}

func (f *funcFlow) nodeContainsNilCheck(node ast.Node, p canonPath, inCond bool, afterPos token.Pos) bool {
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
				if isUnsafeNoEvalCall(f.info, x) || isUnevaluatedLenCapCall(f.info, x) {
					return false
				}
				if !afterPos.IsValid() || x.End() > afterPos {
					kind, targetArg := classifyTestifyCall(f.info, x)
					isQualifying := kind == testifyRequireNotNil || kind == testifyRequireNil ||
						(condCtx && (kind == testifyAssertNotNil || kind == testifyAssertNil))
					if isQualifying && f.exprMatchesPath(targetArg, p) {
						found = true
						return false
					}
				}
				if afterPos.IsValid() && x.Pos() > afterPos && ((isRealCall(f.info, x) && f.callCanMutateObj(x, p.root)) || f.callTargetsCompoundPath(x, p)) {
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
					if isNilExpr(f.info, x.Y) && f.exprMatchesPath(x.X, p) {
						found = true
						return false
					}
					if isNilExpr(f.info, x.X) && f.exprMatchesPath(x.Y, p) {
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
