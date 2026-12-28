package analyzer

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/cfg"
)

func (f *funcFlow) blockEntryIsRangeOverFunc(blk *cfg.Block) bool {
	rs, ok := blk.Stmt.(*ast.RangeStmt)
	return ok && f.isRangeOverFunc(rs)
}

func (f *funcFlow) blockEntryMayPanic(blk *cfg.Block, state flowState) bool {
	switch blk.Kind {
	case cfg.KindRangeBody:
		if rs, ok := blk.Stmt.(*ast.RangeStmt); ok {
			return f.rangeArrayPtrMayPanic(rs, state) ||
				f.isMapIndexExpr(rs.Key) || f.isMapIndexExpr(rs.Value) ||
				f.exprMayPanic(rs.Key) || f.exprMayPanic(rs.Value)
		}
	case cfg.KindSelectCaseBody:
		if cc, ok := blk.Stmt.(*ast.CommClause); ok {
			switch comm := cc.Comm.(type) {
			case *ast.SendStmt:
				return true
			case *ast.AssignStmt:
				for _, l := range comm.Lhs {
					if f.isMapIndexExpr(l) || f.exprMayPanic(l) {
						return true
					}
				}
			}
		}
	}
	return false
}

// nodeMayPanic reports whether evaluating n can trigger a recoverable Go
// runtime panic (panicking call or builtin, compound pointer dereference,
// single-value type assertion, slice/array/string indexing or slicing, map
// write, non-constant integer division/remainder, or channel send). Bare
// tracked-pointer dereferences are handled with short-circuit precision via
// f.sawUnguardedDeref.
func (f *funcFlow) nodeMayPanic(n ast.Node) bool {
	if n == nil {
		return false
	}
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		return false
	}
	if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
		found := false
		f.forEachEvaluatedNodeExpr(stmt, func(expr ast.Expr) {
			if !found && f.exprMayPanic(expr) {
				found = true
			}
		})
		return found
	}
	switch s := n.(type) {
	case *ast.SendStmt:
		return true
	case *ast.AssignStmt:
		if (s.Tok == token.QUO_ASSIGN || s.Tok == token.REM_ASSIGN) && len(s.Lhs) == 1 && len(s.Rhs) == 1 {
			if isIntegerType(f.info.TypeOf(s.Lhs[0])) && !isNonZeroIntConst(f.info, s.Rhs[0]) {
				return true
			}
		}
		if (s.Tok == token.SHL_ASSIGN || s.Tok == token.SHR_ASSIGN) && len(s.Lhs) == 1 && len(s.Rhs) == 1 {
			if f.shiftCountMayBeNegative(s.Rhs[0]) {
				return true
			}
		}
		for _, l := range s.Lhs {
			if f.isMapIndexExpr(l) {
				return true
			}
		}
	case *ast.IncDecStmt:
		if f.isMapIndexExpr(s.X) {
			return true
		}
	}
	found := false
	f.forEachEvaluatedNodeExpr(n, func(expr ast.Expr) {
		if !found && f.exprMayPanic(expr) {
			found = true
		}
	})
	return found
}

func (f *funcFlow) exprMayPanic(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	found := false
	ast.Inspect(expr, func(cur ast.Node) bool {
		if cur == nil || found {
			return false
		}
		if sub, ok := cur.(ast.Expr); ok {
			if tv, hasType := f.info.Types[sub]; hasType && tv.IsType() {
				return false
			}
		}
		switch x := cur.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
				if isSliceToArrayConversion(f.info, tv.Type, x.Args) {
					found = true
					return false
				}
				return true
			}
			if !isRealCall(f.info, x) {
				if f.builtinCallMayPanic(x) {
					found = true
					return false
				}
				return true
			}
			if isUnrecoverableTerminatorCall(f.info, x) {
				if selExpr, ok := unwrapCallTarget(x.Fun).(*ast.SelectorExpr); ok {
					if f.info.Selections[selExpr] != nil && f.exprMayPanic(selExpr.X) {
						found = true
						return false
					}
				}
				for _, arg := range x.Args {
					if f.exprMayPanic(arg) {
						found = true
						return false
					}
				}
				return false
			}
			found = true
			return false
		case *ast.StarExpr:
			if unwrapPtrIdent(f.info, x.X) == nil && !isGuaranteedNonNilExpr(f.info, x.X) {
				found = true
				return false
			}
		case *ast.SelectorExpr:
			sel := f.info.Selections[x]
			if sel != nil {
				if sel.Kind() == types.MethodVal && isDirectPtrMethodVal(f.info, x) {
					return true
				}
				if sel.Kind() == types.MethodVal && isInterfaceType(sel.Recv()) {
					found = true
					return false
				}
				if sel.Indirect() {
					if selectionDerefsEmbeddedPtr(sel) ||
						(unwrapPtrIdent(f.info, x.X) == nil && !isGuaranteedNonNilExpr(f.info, x.X)) {
						found = true
						return false
					}
				}
			}
		case *ast.TypeAssertExpr:
			if x.Type != nil {
				if _, isTuple := f.info.TypeOf(x).(*types.Tuple); !isTuple {
					found = true
					return false
				}
			}
		case *ast.IndexExpr:
			if f.indexExprMayPanic(x) {
				found = true
				return false
			}
		case *ast.SliceExpr:
			if x.Low != nil || x.High != nil || x.Max != nil || isPointerType(f.info.TypeOf(x.X)) {
				found = true
				return false
			}
		case *ast.CompositeLit:
			if f.compositeLitMayPanic(x) {
				found = true
				return false
			}
		case *ast.BinaryExpr:
			switch x.Op {
			case token.QUO, token.REM:
				if isIntegerType(f.info.TypeOf(x)) && !isNonZeroIntConst(f.info, x.Y) {
					found = true
					return false
				}
			case token.SHL, token.SHR:
				if f.shiftCountMayBeNegative(x.Y) {
					found = true
					return false
				}
			case token.EQL, token.NEQ:
				if f.equalityMayPanic(x.X, x.Y) {
					found = true
					return false
				}
			}
		}
		return true
	})
	return found
}

func (f *funcFlow) isMapIndexExpr(expr ast.Expr) bool {
	idx, ok := unwrapParen(expr).(*ast.IndexExpr)
	if !ok {
		return false
	}
	t := f.info.TypeOf(idx.X)
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	_, isMap := t.Underlying().(*types.Map)
	return isMap
}

func (f *funcFlow) indexExprMayPanic(x *ast.IndexExpr) bool {
	if x == nil {
		return false
	}
	baseType := f.info.TypeOf(x.X)
	if baseType == nil {
		return false
	}
	if _, isTP := baseType.(*types.TypeParam); isTP {
		return true
	}
	switch u := baseType.Underlying().(type) {
	case *types.Slice:
		return true
	case *types.Basic:
		return u.Info()&types.IsString != 0
	case *types.Array:
		_, isConst := intConstVal(f.info, x.Index)
		return !isConst
	case *types.Pointer:
		if _, isArr := u.Elem().Underlying().(*types.Array); isArr {
			_, isConst := intConstVal(f.info, x.Index)
			return !isConst || !isGuaranteedNonNilExpr(f.info, x.X)
		}
		return false
	case *types.Map:
		return f.mapKeyMayPanic(u.Key(), x.Index)
	default:
		return false
	}
}

func (f *funcFlow) builtinCallMayPanic(call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	var id *ast.Ident
	switch fn := unwrapCallTarget(call.Fun).(type) {
	case *ast.Ident:
		id = fn
	case *ast.SelectorExpr:
		id = fn.Sel
	default:
		return false
	}
	b, ok := f.info.Uses[id].(*types.Builtin)
	if !ok {
		return false
	}
	switch b.Name() {
	case "panic", "close", "Slice", "String":
		return true
	case "make":
		return f.makeCallMayPanic(call)
	case "delete":
		return f.deleteCallMayPanic(call)
	default:
		return false
	}
}

func (f *funcFlow) deleteCallMayPanic(call *ast.CallExpr) bool {
	if call == nil || len(call.Args) != 2 {
		return false
	}
	t := f.info.TypeOf(call.Args[0])
	if t == nil {
		return false
	}
	if tp, isTP := types.Unalias(t).(*types.TypeParam); isTP {
		return typeParamMatchesAnyTerm(tp, func(elem types.Type) bool {
			m, ok := elem.Underlying().(*types.Map)
			return ok && f.mapKeyMayPanic(m.Key(), call.Args[1])
		})
	}
	m, ok := t.Underlying().(*types.Map)
	return ok && f.mapKeyMayPanic(m.Key(), call.Args[1])
}

func (f *funcFlow) mapKeyMayPanic(keyType types.Type, keyExpr ast.Expr) bool {
	if !typeMayContainInterface(keyType) {
		return false
	}
	if isNilInterfaceExpr(f.info, keyExpr) {
		return false
	}
	exprType := f.info.TypeOf(keyExpr)
	return exprType == nil || !types.Comparable(exprType) || typeMayContainInterface(exprType)
}

func (f *funcFlow) compositeLitMayPanic(lit *ast.CompositeLit) bool {
	if lit == nil || len(lit.Elts) == 0 {
		return false
	}
	t := f.info.TypeOf(lit)
	if t == nil {
		return false
	}
	m, ok := t.Underlying().(*types.Map)
	if !ok || !typeMayContainInterface(m.Key()) {
		return false
	}
	for _, elt := range lit.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			continue
		}
		if f.mapKeyMayPanic(m.Key(), kv.Key) {
			return true
		}
	}
	return false
}

func isBlankIdent(expr ast.Expr) bool {
	id := baseIdentOf(expr)
	return id != nil && id.Name == "_"
}

func (f *funcFlow) rangeArrayPtrMayPanic(rs *ast.RangeStmt, state flowState) bool {
	if rs == nil || rs.X == nil || rs.Value == nil || isBlankIdent(rs.Value) {
		return false
	}
	t := f.info.TypeOf(rs.X)
	if t == nil {
		return false
	}
	nonEmptyArrayPtr := func(typ types.Type) bool {
		ptr, ok := typ.Underlying().(*types.Pointer)
		if !ok {
			return false
		}
		arr, ok := ptr.Elem().Underlying().(*types.Array)
		return ok && arr.Len() > 0
	}
	var isArrPtr bool
	if tp, isTP := types.Unalias(t).(*types.TypeParam); isTP {
		isArrPtr = typeParamMatchesAnyTerm(tp, nonEmptyArrayPtr)
	} else {
		isArrPtr = nonEmptyArrayPtr(t)
	}
	if !isArrPtr {
		return false
	}
	if isGuaranteedNonNilExpr(f.info, rs.X) {
		return false
	}
	if id := unwrapPtrIdent(f.info, rs.X); id != nil {
		if pid, ok := f.paths.lookupVar(f.info.ObjectOf(id)); ok && state.nonNil.has(pid) {
			return false
		}
	}
	return true
}

func (f *funcFlow) shiftCountMayBeNegative(rhs ast.Expr) bool {
	if rhs == nil {
		return false
	}
	if val, ok := intConstVal(f.info, rhs); ok {
		return constant.Sign(val) < 0
	}
	return isSignedIntegerType(f.info.TypeOf(rhs))
}

func (f *funcFlow) equalityMayPanic(lhs, rhs ast.Expr) bool {
	if lhs == nil || rhs == nil {
		return false
	}
	if isNilInterfaceExpr(f.info, lhs) || isNilInterfaceExpr(f.info, rhs) {
		return false
	}
	lt := f.info.TypeOf(lhs)
	rt := f.info.TypeOf(rhs)
	return typeMayContainInterface(lt) && typeMayContainInterface(rt)
}

func (f *funcFlow) switchCaseCompareMayPanic(blk *cfg.Block, n ast.Node) bool {
	caseExpr, ok := n.(ast.Expr)
	if !ok || blk == nil || len(blk.Succs) == 0 {
		return false
	}
	cc, ok := blk.Succs[0].Stmt.(*ast.CaseClause)
	if !ok {
		return false
	}
	sw := f.caseToSwitch[cc]
	if sw == nil || sw.Tag == nil {
		return false
	}
	return f.equalityMayPanic(sw.Tag, caseExpr)
}

func (f *funcFlow) makeCallMayPanic(call *ast.CallExpr) bool {
	if len(call.Args) <= 1 {
		return false
	}
	if len(call.Args) == 2 {
		v, ok := intConstVal(f.info, call.Args[1])
		return !ok || constant.Sign(v) < 0
	}
	if len(call.Args) == 3 {
		l, okL := intConstVal(f.info, call.Args[1])
		c, okC := intConstVal(f.info, call.Args[2])
		if !okL || !okC {
			return true
		}
		return constant.Sign(l) < 0 || constant.Sign(c) < 0 || constant.Compare(l, token.GTR, c)
	}
	return true
}

func typeParamMatchesAnyTerm(tp *types.TypeParam, pred func(types.Type) bool) bool {
	if tp == nil {
		return false
	}
	return constraintMatchesAnyTerm(tp.Constraint(), pred, nil)
}

func constraintMatchesAnyTerm(t types.Type, pred func(types.Type) bool, visited map[*types.Interface]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return pred(t)
	}
	if visited[iface] {
		return false
	}
	if visited == nil {
		visited = make(map[*types.Interface]bool)
	}
	visited[iface] = true
	for i := range iface.NumEmbeddeds() {
		emb := types.Unalias(iface.EmbeddedType(i))
		if u, isUnion := emb.(*types.Union); isUnion {
			for j := range u.Len() {
				if constraintMatchesAnyTerm(u.Term(j).Type(), pred, visited) {
					return true
				}
			}
			continue
		}
		if constraintMatchesAnyTerm(emb, pred, visited) {
			return true
		}
	}
	return false
}

func constraintHasTypeTerms(t types.Type, visited map[*types.Interface]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return true
	}
	if visited[iface] {
		return false
	}
	if visited == nil {
		visited = make(map[*types.Interface]bool)
	}
	visited[iface] = true
	for i := range iface.NumEmbeddeds() {
		emb := types.Unalias(iface.EmbeddedType(i))
		if _, isUnion := emb.(*types.Union); isUnion {
			return true
		}
		if constraintHasTypeTerms(emb, visited) {
			return true
		}
	}
	return false
}

func isIntegerType(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if tp, isTP := t.(*types.TypeParam); isTP {
		return typeParamMatchesAnyTerm(tp, isIntegerType)
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func isSignedIntegerType(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if tp, isTP := t.(*types.TypeParam); isTP {
		return typeParamMatchesAnyTerm(tp, isSignedIntegerType)
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0 && b.Info()&types.IsUnsigned == 0
}

func typeMayContainInterface(t types.Type) bool {
	return typeMayContainInterfaceVisited(t, nil)
}

func typeMayContainInterfaceVisited(t types.Type, visited map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	switch u := t.(type) {
	case *types.Interface:
		return true
	case *types.TypeParam:
		if !constraintHasTypeTerms(u.Constraint(), nil) {
			return true
		}
		return typeParamMatchesAnyTerm(u, func(elem types.Type) bool {
			return typeMayContainInterfaceVisited(elem, visited)
		})
	case *types.Array:
		return typeMayContainInterfaceVisited(u.Elem(), visited)
	case *types.Struct:
		for i := range u.NumFields() {
			if typeMayContainInterfaceVisited(u.Field(i).Type(), visited) {
				return true
			}
		}
		return false
	case *types.Named:
		if visited[u] {
			return false
		}
		if visited == nil {
			visited = make(map[*types.Named]bool)
		}
		visited[u] = true
		return typeMayContainInterfaceVisited(u.Underlying(), visited)
	default:
		return false
	}
}

func isNonZeroIntConst(info *types.Info, expr ast.Expr) bool {
	val, ok := intConstVal(info, expr)
	return ok && constant.Sign(val) != 0
}

func isInterfaceType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	_, ok := t.Underlying().(*types.Interface)
	return ok
}

func isSliceToArrayConversion(info *types.Info, target types.Type, args []ast.Expr) bool {
	if info == nil || target == nil || len(args) != 1 {
		return false
	}
	argType := info.TypeOf(args[0])
	if argType == nil {
		return false
	}
	if _, isTP := argType.(*types.TypeParam); isTP {
		return false
	}
	if _, isSlice := argType.Underlying().(*types.Slice); !isSlice {
		return false
	}
	if _, isTP := target.(*types.TypeParam); isTP {
		return false
	}
	u := target.Underlying()
	if ptr, ok := u.(*types.Pointer); ok {
		u = ptr.Elem().Underlying()
	}
	arr, ok := u.(*types.Array)
	return ok && arr.Len() > 0
}

func selectionDerefsEmbeddedPtr(sel *types.Selection) bool {
	if sel == nil || len(sel.Index()) <= 1 {
		return false
	}
	idx := sel.Index()
	t := sel.Recv()
	for _, i := range idx[:len(idx)-1] {
		t = derefType(t)
		if t == nil {
			return false
		}
		if _, isTP := t.(*types.TypeParam); isTP {
			return false
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok || i < 0 || i >= st.NumFields() {
			return false
		}
		ft := st.Field(i).Type()
		if isPointerType(ft) {
			return true
		}
		t = ft
	}
	return false
}

func (f *funcFlow) forEachEvaluatedNodeExpr(n ast.Node, fn func(ast.Expr)) {
	if n == nil {
		return
	}
	if expr, ok := n.(ast.Expr); ok && f.rangeKeyVal[expr] {
		return
	}
	if stmt, ok := n.(ast.Stmt); ok && f.selectComms[stmt] {
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			for _, r := range s.Rhs {
				fn(r)
			}
		case *ast.SendStmt:
			fn(s.Chan)
			fn(s.Value)
		case *ast.ExprStmt:
			fn(s.X)
		}
		return
	}
	switch s := n.(type) {
	case *ast.AssignStmt:
		for _, r := range s.Rhs {
			fn(r)
		}
		for _, l := range s.Lhs {
			fn(l)
		}
	case *ast.ValueSpec:
		for _, v := range s.Values {
			fn(v)
		}
	case *ast.ExprStmt:
		fn(s.X)
	case *ast.ReturnStmt:
		for _, r := range s.Results {
			fn(r)
		}
	case *ast.SendStmt:
		fn(s.Chan)
		fn(s.Value)
	case *ast.IncDecStmt:
		fn(s.X)
	case *ast.GoStmt:
		if s.Call != nil {
			if _, isLit := unwrapParen(s.Call.Fun).(*ast.FuncLit); !isLit {
				fn(s.Call.Fun)
			}
			for _, arg := range s.Call.Args {
				fn(arg)
			}
		}
	case *ast.DeferStmt:
		if s.Call != nil {
			if _, isLit := unwrapParen(s.Call.Fun).(*ast.FuncLit); !isLit {
				fn(s.Call.Fun)
			}
			for _, arg := range s.Call.Args {
				if _, isLit := unwrapParen(arg).(*ast.FuncLit); !isLit {
					fn(arg)
				}
			}
		}
	case ast.Expr:
		fn(s)
	}
}

func (f *funcFlow) nodeHasPanickingCall(n ast.Node) bool {
	found := false
	f.forEachEvaluatedNodeExpr(n, func(expr ast.Expr) {
		if expr == nil || found {
			return
		}
		ast.Inspect(expr, func(cur ast.Node) bool {
			if cur == nil || found {
				return false
			}
			switch x := cur.(type) {
			case *ast.FuncLit:
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				if isRealCall(f.info, x) && !isUnrecoverableTerminatorCall(f.info, x) {
					found = true
					return false
				}
			}
			return true
		})
	})
	return found
}

func (f *funcFlow) applyNodePanicCallKills(n ast.Node, state *flowState) {
	f.forEachEvaluatedNodeExpr(n, func(expr ast.Expr) {
		for _, call := range f.collectRealCallsInOrder(expr) {
			if !state.reachable {
				return
			}
			if isUnrecoverableTerminatorCall(f.info, call) {
				continue
			}
			f.taintMethodReceiver(call, state)
			f.killCallAddrEffects(call, state, nil)
			f.applyInvokedTaint(f.callTaint(call, *state), state, nil)
		}
	})
}
