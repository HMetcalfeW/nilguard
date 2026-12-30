package corpus

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"go/version"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/cfg"
	"golang.org/x/tools/go/packages"
)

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

	logExitFuncs = map[string]bool{
		"Fatal":   true,
		"Fatalf":  true,
		"Fatalln": true,
		"Panic":   true,
		"Panicf":  true,
		"Panicln": true,
	}

	testingExitMethods = map[string]bool{
		"Fatal":   true,
		"Fatalf":  true,
		"FailNow": true,
		"Skip":    true,
		"Skipf":   true,
		"SkipNow": true,
	}

	nonRecoveringStdlibPkgs = map[string]bool{
		"archive/tar":    true,
		"archive/zip":    true,
		"bufio":          true,
		"bytes":          true,
		"compress/flate": true,
		"compress/gzip":  true,
		"compress/lzw":   true,
		"compress/zlib":  true,
		"context":        true,
		"database/sql":   true,
		"encoding/csv":   true,
		"fmt":            true,
		"io":             true,
		"log":            true,
		"log/slog":       true,
		"mime/multipart": true,
		"net":            true,
		"net/http":       true,
		"os":             true,
		"runtime/pprof":  true,
		"runtime/trace":  true,
		"strings":        true,
		"sync":           true,
		"sync/atomic":    true,
		"syscall":        true,
		"text/tabwriter": true,
		"time":           true,
	}
)

func buildTrustedTypeSet(extra []string) map[string]bool {
	set := maps.Clone(builtinTrustedTypes)
	for _, t := range extra {
		if trimmed := strings.TrimSpace(t); trimmed != "" {
			set[trimmed] = true
		}
	}
	return set
}

// collectPkgNonNilVars returns package-level pointer and map variables
// initialized with a guaranteed non-nil expression that are never address-taken
// or reassigned to a non-guaranteed-non-nil expression anywhere in pkg.
func collectPkgNonNilVars(pkg *packages.Package) map[*types.Var]string {
	if pkg == nil || pkg.TypesInfo == nil {
		return nil
	}
	info := pkg.TypesInfo
	candidates := make(map[*types.Var]string)

	for _, f := range pkg.Syntax {
		if f == nil {
			continue
		}
		collectPkgVarInitializers(info, f, candidates)
	}
	if len(candidates) == 0 {
		return nil
	}

	for _, f := range pkg.Syntax {
		if f == nil {
			continue
		}
		pruneUnsafePkgVars(info, f, candidates)
	}
	return candidates
}

// collectPkgNilEvidenceVars returns package-level pointer and map variables
// that have package-level local nil-evidence: either an explicit `= nil` (or
// typed `(*T)(nil)`) initializer or an explicit `nil` assignment anywhere in
// pkg (Policy §3). Uninitialized `var p *T` without an explicit nil init or
// nil write is intentionally excluded per Policy §3 (default-trusted unless
// another nil-evidence source applies).
func collectPkgNilEvidenceVars(pkg *packages.Package) map[*types.Var]bool {
	if pkg == nil || pkg.TypesInfo == nil {
		return nil
	}
	info := pkg.TypesInfo
	var nilEv map[*types.Var]bool
	mark := func(v *types.Var) {
		if v == nil || !isPackageScopeVar(v) || !isPtrOrMapType(v.Type()) {
			return
		}
		if nilEv == nil {
			nilEv = make(map[*types.Var]bool)
		}
		nilEv[v] = true
	}

	for _, f := range pkg.Syntax {
		if f == nil {
			continue
		}
		for _, decl := range f.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, spec := range gd.Specs {
				vs, ok := spec.(*ast.ValueSpec)
				if !ok || len(vs.Names) != len(vs.Values) {
					continue
				}
				for i, name := range vs.Names {
					if v, ok := isPtrOrMapVar(info, name); ok && isExplicitNilExpr(info, vs.Values[i]) {
						mark(v)
					}
				}
			}
		}
		ast.Inspect(f, func(n ast.Node) bool {
			assign, ok := n.(*ast.AssignStmt)
			if !ok || assign.Tok != token.ASSIGN || len(assign.Lhs) != len(assign.Rhs) {
				return true
			}
			for i, l := range assign.Lhs {
				if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.ObjectOf(id).(*types.Var); ok && isPackageScopeVar(v) && isPtrOrMapType(v.Type()) {
						if isExplicitNilExpr(info, assign.Rhs[i]) {
							mark(v)
						}
					}
				}
			}
			return true
		})
	}
	return nilEv
}

func seedPkgNilEvidenceVars(ctx *fileGuardCtx, facts map[pathID]ptrFacts) {
	if ctx == nil || len(ctx.pkgNilEvidenceVars) == 0 {
		return
	}
	for v := range ctx.pkgNilEvidenceVars {
		id := ctx.paths.bareVar(v)
		pf := facts[id]
		if !isProvenNonNil(pf) {
			pf.localNilEvidence = true
			facts[id] = pf
		}
	}
}

func collectPkgVarInitializers(info *types.Info, f *ast.File, candidates map[*types.Var]string) {
	for _, decl := range f.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			continue
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok || len(vs.Names) != len(vs.Values) {
				continue
			}
			for i, name := range vs.Names {
				v, ok := isPtrOrMapVar(info, name)
				if !ok || v.Exported() {
					continue
				}
				if origin := guaranteedNonNilOrigin(info, vs.Values[i]); origin != "" {
					candidates[v] = origin
				}
			}
		}
	}
}

func pruneUnsafePkgVars(info *types.Info, node ast.Node, candidates map[*types.Var]string) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.CallExpr:
			if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
				pruneUnsafePkgVars(info, x.Fun, candidates)
				pruneUnsafePkgVars(info, x.Args[0], candidates)
				return false
			}
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN && len(x.Lhs) == len(x.Rhs) {
				for i, l := range x.Lhs {
					if id, ok := unwrapParens(l).(*ast.Ident); ok {
						if v, ok := info.ObjectOf(id).(*types.Var); ok {
							if _, tracked := candidates[v]; tracked && guaranteedNonNilOrigin(info, x.Rhs[i]) == "" {
								delete(candidates, v)
							}
						}
					}
				}
				return true
			}
			for _, l := range x.Lhs {
				if id, ok := unwrapParens(l).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						delete(candidates, v)
					}
				}
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(l).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						delete(candidates, v)
					}
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id, ok := unwrapParens(x.X).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						delete(candidates, v)
					}
				}
			}
		case *ast.SelectorExpr:
			if gp, ok := exprImplicitlyTakesAddr(info, x); ok && len(gp.segs) == 0 {
				delete(candidates, gp.root)
			}
		}
		return true
	})
}

func canonPtrTypeName(t types.Type) string {
	if t == nil {
		return ""
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return ""
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return ""
	}
	return "*" + named.Obj().Pkg().Path() + "." + named.Obj().Name()
}

func trustedTypeReason(t types.Type, trusted map[string]bool) string {
	canon := canonPtrTypeName(t)
	if canon != "" && trusted[canon] {
		return "trusted type " + canon
	}
	return ""
}

func trustedPathReason(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) string {
	if len(target.segs) == 0 {
		return ""
	}
	last := target.segs[len(target.segs)-1]
	if last.kind != segField || last.field == nil || last.field.Name() != "URL" {
		return ""
	}
	if canonPtrTypeName(target.typ) != "*net/url.URL" {
		return ""
	}
	base, ok := target.parentPath()
	if !ok || canonPtrTypeName(base.typ) != "*net/http.Request" {
		return ""
	}
	if base.isMapLookup() {
		return ""
	}
	if pathHasLocalNilEvidence(ctx, base, facts) || pathHasLocalNilEvidence(ctx, target, facts) {
		return ""
	}
	return "trusted type (*net/http.Request).URL"
}

func pathHasLocalNilEvidence(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) bool {
	if target.root == nil {
		return false
	}
	pf := facts[ctx.paths.intern(target)]
	if pf.localNilEvidence {
		return true
	}
	if isProvenNonNil(pf) || pf.zeroElemOverwritten {
		return false
	}
	return hasElemsZeroNilPrefix(ctx, target, facts)
}

func containerFactHasSlotNilEvidence(pf ptrFacts, idxSeg pathSeg) bool {
	if pf.elemsOverflowWrittenNil {
		return true
	}
	if c, ok := segNonNegConstInt(idxSeg); ok {
		if c < maxWrittenNilMaskElems && pf.elemsWrittenNilMask&(uint16(1)<<uint(c)) != 0 {
			return true
		}
		if pf.elemsZeroNilEvidence {
			if c >= maxZeroIndexedElems || pf.overwrittenConstIndices&(uint64(1)<<uint(c)) == 0 {
				return true
			}
		}
		return false
	}
	return pf.elemsZeroNilEvidence || pf.elemsWrittenNilMask != 0
}

func hasElemsZeroNilPrefix(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) bool {
	if target.root == nil || len(target.segs) == 0 || len(facts) == 0 {
		return false
	}
	prefixes := target.prefixPaths()
	for segLen := 0; segLen < len(target.segs); segLen++ {
		nextSeg := target.segs[segLen]
		if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
			continue
		}
		valueChain := true
		for k := segLen + 1; k < len(target.segs); k++ {
			if k-1 >= len(target.segTypes) || target.segTypes[k-1] == nil {
				valueChain = false
				break
			}
			switch target.segTypes[k-1].Underlying().(type) {
			case *types.Struct, *types.Array:
			default:
				valueChain = false
			}
			if !valueChain {
				break
			}
		}
		if !valueChain {
			continue
		}
		prefID := ctx.paths.intern(prefixes[segLen])
		if containerFactHasSlotNilEvidence(facts[prefID], nextSeg) {
			return true
		}
		for _, mid := range expandFactsEqPathsWithPrefixes(ctx.paths, facts, prefID) {
			if containerFactHasSlotNilEvidence(facts[mid], nextSeg) {
				return true
			}
		}
	}
	return false
}

func isPathGuaranteedSafe(ctx *fileGuardCtx, gp guardPath, facts map[pathID]ptrFacts) bool {
	pf := facts[ctx.paths.intern(gp)]
	if isProvenNonNil(pf) {
		return true
	}
	if !pf.knownNil {
		if cHard, cSoft := containerAllElemsStateForIndexPath(ctx, gp, facts); cHard || cSoft {
			return true
		}
	}
	if !pathHasLocalNilEvidence(ctx, gp, facts) && !gp.isMapLookup() && trustedTypeReason(gp.typ, ctx.trustedTypes) != "" {
		return true
	}
	if trustedPathReason(ctx, gp, facts) != "" {
		return true
	}
	if gp.depth == 0 {
		if _, ok := ctx.pkgNonNilVars[gp.root]; ok {
			return true
		}
	}
	return false
}

func hasUnsafeStrictPointerPrefix(ctx *fileGuardCtx, gp guardPath, facts map[pathID]ptrFacts) bool {
	for _, pref := range gp.strictPointerPrefixes() {
		if !isPathGuaranteedSafe(ctx, pref, facts) {
			return true
		}
	}
	return false
}

func isRecoverablePanicCall(info *types.Info, expr ast.Expr) bool {
	if isPanicCall(info, expr) {
		return true
	}
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "log" {
		return false
	}
	switch fn.Name() {
	case "Panic", "Panicf", "Panicln":
		return true
	default:
		return false
	}
}

func collectPkgFuncRecovers(pkg *packages.Package) map[*types.Func]bool {
	if pkg == nil || pkg.TypesInfo == nil {
		return nil
	}
	info := pkg.TypesInfo
	out := make(map[*types.Func]bool)
	for _, f := range pkg.Syntax {
		if f == nil {
			continue
		}
		for _, decl := range f.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || fd.Name == nil || fd.Body == nil {
				continue
			}
			fn, ok := info.Defs[fd.Name].(*types.Func)
			if !ok || fn == nil {
				continue
			}
			out[fn.Origin()] = blockDirectlyCallsRecover(info, fd.Body)
		}
	}
	return out
}

func (c *fileGuardCtx) samePkgFuncRecovers(fn *types.Func) (recovers, known bool) {
	if c == nil || c.pkg == nil || c.pkg.Types == nil || fn == nil || fn.Pkg() != c.pkg.Types {
		return false, false
	}
	if c.pkgFuncRecovers == nil {
		c.pkgFuncRecovers = collectPkgFuncRecovers(c.pkg)
	}
	recovers, known = c.pkgFuncRecovers[fn.Origin()]
	return recovers, known
}

func isContextCancelFuncType(t types.Type) bool {
	if t == nil {
		return false
	}
	named, ok := types.Unalias(t).(*types.Named)
	if !ok {
		return false
	}
	obj := named.Obj()
	if obj == nil || obj.Pkg() == nil || obj.Pkg().Path() != "context" {
		return false
	}
	return obj.Name() == "CancelFunc" || obj.Name() == "CancelCauseFunc"
}

func isInterfaceMethodFunc(fn *types.Func) bool {
	if fn == nil {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	return ok && sig.Recv() != nil && types.IsInterface(sig.Recv().Type())
}

func isConcreteNonRecoveringStdlibFunc(fn *types.Func) bool {
	if fn == nil || fn.Pkg() == nil || isInterfaceMethodFunc(fn) {
		return false
	}
	return nonRecoveringStdlibPkgs[fn.Pkg().Path()]
}

func findLocalNonParamDeclScope(scope *funcScopeInfo, v *types.Var) *funcScopeInfo {
	if scope == nil || v == nil || isPackageScopeVar(v) || !v.Pos().IsValid() {
		return nil
	}
	for s := scope; s != nil; s = s.parent {
		if s.body == nil {
			continue
		}
		if s.lit != nil {
			if s.lit.Pos() <= v.Pos() && v.Pos() < s.lit.End() {
				if v.Pos() < s.body.Pos() {
					return nil
				}
				return s
			}
			continue
		}
		if s.body.Pos() <= v.Pos() && v.Pos() < s.body.End() {
			return s
		}
		return nil
	}
	return nil
}

func nodeWritesVar(info *types.Info, node ast.Node, v *types.Var) bool {
	if info == nil || node == nil || v == nil {
		return false
	}
	written := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || written {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if id, ok := unwrapParens(lhs).(*ast.Ident); ok && info.ObjectOf(id) == v {
					written = true
					return false
				}
			}
		case *ast.RangeStmt:
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(target).(*ast.Ident); ok && info.ObjectOf(id) == v {
					written = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if id, ok := unwrapParens(x.X).(*ast.Ident); ok && info.ObjectOf(id) == v {
				written = true
				return false
			}
		}
		return true
	})
	return written
}

func deferFuncVarMayRecover(
	ctx *fileGuardCtx,
	scope *funcScopeInfo,
	v *types.Var,
	visited map[*types.Var]bool,
) bool {
	if visited[v] {
		return false
	}
	declScope := findLocalNonParamDeclScope(scope, v)
	if declScope == nil || declScope.addrTaken[v] {
		return true
	}
	visited[v] = true

	info := ctx.pkg.TypesInfo
	var rhsExprs []ast.Expr
	unknownWrite := false
	ast.Inspect(declScope.body, func(n ast.Node) bool {
		if n == nil || unknownWrite {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if nodeWritesVar(info, x.Body, v) {
				unknownWrite = true
			}
			return false
		case *ast.AssignStmt:
			isDirect := (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs)
			for i, lhs := range x.Lhs {
				id, ok := unwrapParens(lhs).(*ast.Ident)
				if !ok || info.ObjectOf(id) != v {
					continue
				}
				if !isDirect {
					unknownWrite = true
					return false
				}
				rhsExprs = append(rhsExprs, x.Rhs[i])
			}
		case *ast.ValueSpec:
			for i, name := range x.Names {
				if info.ObjectOf(name) != v {
					continue
				}
				if len(x.Values) == 0 {
					continue
				}
				if len(x.Names) != len(x.Values) {
					unknownWrite = true
					return false
				}
				rhsExprs = append(rhsExprs, x.Values[i])
			}
		case *ast.RangeStmt:
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(target).(*ast.Ident); ok && info.ObjectOf(id) == v {
					unknownWrite = true
					return false
				}
			}
		}
		return true
	})
	if unknownWrite || len(rhsExprs) == 0 {
		return true
	}
	for _, rhs := range rhsExprs {
		if deferFuncExprMayRecover(ctx, scope, rhs, visited) {
			return true
		}
	}
	return false
}

func deferFuncExprMayRecover(
	ctx *fileGuardCtx,
	scope *funcScopeInfo,
	expr ast.Expr,
	visited map[*types.Var]bool,
) bool {
	if expr == nil || ctx == nil || ctx.pkg == nil || ctx.pkg.TypesInfo == nil {
		return true
	}
	info := ctx.pkg.TypesInfo
	fun := unwrapParens(expr)
	for {
		conv, ok := fun.(*ast.CallExpr)
		if !ok || len(conv.Args) != 1 {
			break
		}
		tv, ok := info.Types[conv.Fun]
		if !ok || !tv.IsType() {
			break
		}
		fun = unwrapParens(conv.Args[0])
	}
	if isExplicitNilExpr(info, fun) {
		return false
	}
	if id, ok := fun.(*ast.Ident); ok {
		if _, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin {
			return false
		}
	}
	if lit, ok := fun.(*ast.FuncLit); ok {
		return blockDirectlyCallsRecover(info, lit.Body)
	}
	if isContextCancelFuncType(info.TypeOf(fun)) {
		return false
	}
	if fn := calledFunc(info, fun); fn != nil {
		if isInterfaceMethodFunc(fn) {
			return true
		}
		if isConcreteNonRecoveringStdlibFunc(fn) {
			return false
		}
		if recovers, known := ctx.samePkgFuncRecovers(fn); known {
			return recovers
		}
		return true
	}
	if id, ok := fun.(*ast.Ident); ok {
		if v, ok := info.ObjectOf(id).(*types.Var); ok {
			if visited == nil {
				visited = make(map[*types.Var]bool)
			}
			return deferFuncVarMayRecover(ctx, scope, v, visited)
		}
	}
	return true
}

func deferCallMayRecover(ctx *fileGuardCtx, scope *funcScopeInfo, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	return deferFuncExprMayRecover(ctx, scope, call.Fun, nil)
}

func deferFuncVarVisiblyRecovers(
	ctx *fileGuardCtx,
	scope *funcScopeInfo,
	v *types.Var,
	visited map[*types.Var]bool,
) bool {
	if visited[v] {
		return false
	}
	declScope := findLocalNonParamDeclScope(scope, v)
	if declScope == nil {
		return false
	}
	visited[v] = true
	info := ctx.pkg.TypesInfo
	var rhsExprs []ast.Expr
	ast.Inspect(declScope.body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			if (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs) {
				for i, lhs := range x.Lhs {
					if id, ok := unwrapParens(lhs).(*ast.Ident); ok && info.ObjectOf(id) == v {
						rhsExprs = append(rhsExprs, x.Rhs[i])
					}
				}
			}
		case *ast.ValueSpec:
			if len(x.Names) == len(x.Values) {
				for i, name := range x.Names {
					if info.ObjectOf(name) == v {
						rhsExprs = append(rhsExprs, x.Values[i])
					}
				}
			}
		}
		return true
	})
	for _, rhs := range rhsExprs {
		if deferFuncExprVisiblyRecovers(ctx, scope, rhs, visited) {
			return true
		}
	}
	return false
}

func deferFuncExprVisiblyRecovers(
	ctx *fileGuardCtx,
	scope *funcScopeInfo,
	expr ast.Expr,
	visited map[*types.Var]bool,
) bool {
	if expr == nil || ctx == nil || ctx.pkg == nil || ctx.pkg.TypesInfo == nil {
		return false
	}
	info := ctx.pkg.TypesInfo
	fun := unwrapParens(expr)
	for {
		conv, ok := fun.(*ast.CallExpr)
		if !ok || len(conv.Args) != 1 {
			break
		}
		tv, ok := info.Types[conv.Fun]
		if !ok || !tv.IsType() {
			break
		}
		fun = unwrapParens(conv.Args[0])
	}
	if lit, ok := fun.(*ast.FuncLit); ok {
		return blockDirectlyCallsRecover(info, lit.Body)
	}
	if fn := calledFunc(info, fun); fn != nil {
		if recovers, known := ctx.samePkgFuncRecovers(fn); known {
			return recovers
		}
		return false
	}
	if id, ok := fun.(*ast.Ident); ok {
		if v, ok := info.ObjectOf(id).(*types.Var); ok {
			if visited == nil {
				visited = make(map[*types.Var]bool)
			}
			return deferFuncVarVisiblyRecovers(ctx, scope, v, visited)
		}
	}
	return false
}

func deferCallVisiblyRecovers(ctx *fileGuardCtx, scope *funcScopeInfo, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	return deferFuncExprVisiblyRecovers(ctx, scope, call.Fun, nil)
}

func (c *fileGuardCtx) recordExplicitRecoverPrePanic(facts map[pathID]ptrFacts) {
	if c.returnExitFacts != nil && c.iifeHasExplicitRecover {
		*c.returnExitFacts = append(*c.returnExitFacts, maps.Clone(facts))
	}
}

func (c *postUseCollector) recordExplicitRecoverPrePanic(state *postFlowState) {
	if c.iifeReturnExits != nil && c.iifeHasExplicitRecover {
		*c.iifeReturnExits = append(*c.iifeReturnExits, state.clone())
	}
}

func blockCanBackEdge(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil {
		return false
	}
	if !stmtListExitsEarly(info, body.List) {
		return true
	}
	esc := collectEscapingBranchTargets(body.List)
	return slices.Contains(esc.continues, "")
}

func (c *postUseCollector) latchLoopRecoverDefers(body *ast.BlockStmt) {
	if body == nil || (c.iifeHasRecoverDefer && c.iifeHasExplicitRecover) {
		return
	}
	info := c.ctx.pkg.TypesInfo
	for _, st := range body.List {
		ast.Inspect(st, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.DeferStmt:
				if x.Call != nil {
					if deferCallMayRecover(c.ctx, c.curScope, x.Call) {
						c.iifeHasRecoverDefer = true
					}
					if deferCallVisiblyRecovers(c.ctx, c.curScope, x.Call) {
						c.iifeHasRecoverDefer = true
						c.iifeHasExplicitRecover = true
					}
				}
			}
			return true
		})
		if stmtExitsEarly(info, st) {
			break
		}
	}
}

func recordGotoLoopIIFEExitsAndDefers(ctx *fileGuardCtx, body *ast.BlockStmt, exitFacts map[pathID]ptrFacts) {
	if body == nil || (ctx.returnExitFacts == nil && ctx.iifeDeferCalls == nil) {
		return
	}
	hasReturn := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt:
			if ctx.iifeDeferCalls != nil && x.Call != nil {
				*ctx.iifeDeferCalls = append(*ctx.iifeDeferCalls, x.Call)
				if deferCallMayRecover(ctx, ctx.funcScope, x.Call) {
					ctx.iifeHasRecoverDefer = true
				}
				if deferCallVisiblyRecovers(ctx, ctx.funcScope, x.Call) {
					ctx.iifeHasRecoverDefer = true
					ctx.iifeHasExplicitRecover = true
				}
			}
		case *ast.ReturnStmt:
			hasReturn = true
		}
		return true
	})
	if hasReturn && ctx.returnExitFacts != nil {
		*ctx.returnExitFacts = append(*ctx.returnExitFacts, maps.Clone(exitFacts))
	}
}

func rangeExprIsPanickingArrayPtr(info *types.Info, rs *ast.RangeStmt) bool {
	if info == nil || rs == nil || rs.X == nil || rs.Value == nil || isBlankIdent(rs.Value) {
		return false
	}
	t := info.TypeOf(rs.X)
	if t == nil {
		return false
	}
	arr, ok := arrayPointerElem(t)
	return ok && arr.Len() > 0
}

func exprMayPanic(info *types.Info, expr ast.Expr) bool {
	if info == nil || expr == nil {
		return false
	}
	mayPanic := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || mayPanic {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.StarExpr:
			if tv, ok := info.Types[x]; ok && !tv.IsType() {
				mayPanic = true
				return false
			}
		case *ast.SelectorExpr:
			if sel, ok := info.Selections[x]; ok {
				if sel.Indirect() {
					mayPanic = true
					return false
				}
				if sel.Kind() == types.MethodVal {
					if types.IsInterface(sel.Recv()) {
						mayPanic = true
						return false
					}
					if isPointerType(sel.Recv()) {
						if fn, ok := sel.Obj().(*types.Func); ok {
							if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && !isPointerType(sig.Recv().Type()) {
								mayPanic = true
								return false
							}
						}
					}
				}
			}
		case *ast.IndexExpr:
			if tv, ok := info.Types[x]; ok && tv.IsType() {
				return false
			}
			if xt := info.TypeOf(x.X); xt != nil {
				switch u := xt.Underlying().(type) {
				case *types.Slice, *types.Array, *types.TypeParam:
					mayPanic = true
					return false
				case *types.Basic:
					if u.Info()&types.IsString != 0 {
						mayPanic = true
						return false
					}
				case *types.Pointer:
					if _, isArr := u.Elem().Underlying().(*types.Array); isArr {
						mayPanic = true
						return false
					}
				case *types.Map:
					if typeMayPanicOnEquality(u.Key()) {
						mayPanic = true
						return false
					}
				}
			}
		case *ast.SliceExpr:
			mayPanic = true
			return false
		case *ast.TypeAssertExpr:
			if x.Type != nil {
				mayPanic = true
				return false
			}
		case *ast.BinaryExpr:
			switch x.Op {
			case token.QUO, token.REM:
				if intDivisorMayBeZero(info, info.TypeOf(x), x.Y) {
					mayPanic = true
					return false
				}
			case token.SHL, token.SHR:
				if shiftCountMayBeNegative(info, x.Y) {
					mayPanic = true
					return false
				}
			case token.EQL, token.NEQ:
				if !isNilExpr(info, x.X) && !isNilExpr(info, x.Y) &&
					(typeMayPanicOnEquality(info.TypeOf(x.X)) || typeMayPanicOnEquality(info.TypeOf(x.Y))) {
					mayPanic = true
					return false
				}
			}
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
			if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
				if len(x.Args) == 1 {
					dst := tv.Type.Underlying()
					isArrDst := false
					if _, ok := dst.(*types.Array); ok {
						isArrDst = true
					} else if ptr, ok := dst.(*types.Pointer); ok {
						if _, ok := ptr.Elem().Underlying().(*types.Array); ok {
							isArrDst = true
						}
					}
					if isArrDst {
						if argT := info.TypeOf(x.Args[0]); argT != nil {
							if _, isSlice := argT.Underlying().(*types.Slice); isSlice {
								mayPanic = true
								return false
							}
						}
					}
				}
				return true
			}
			if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
				if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin {
					switch b.Name() {
					case "panic", "close", "make":
						mayPanic = true
						return false
					case "delete":
						if len(x.Args) > 0 {
							if mt := info.TypeOf(x.Args[0]); mt != nil {
								if m, ok := mt.Underlying().(*types.Map); ok && typeMayPanicOnEquality(m.Key()) {
									mayPanic = true
									return false
								}
							}
						}
						return true
					default:
						return true
					}
				}
			}
			mayPanic = true
			return false
		}
		return true
	})
	return mayPanic
}

func intDivisorMayBeZero(info *types.Info, exprType types.Type, divisor ast.Expr) bool {
	if exprType == nil || !typeMayBeInt(exprType) {
		return false
	}
	tv, ok := info.Types[divisor]
	return !ok || tv.Value == nil || constant.Sign(tv.Value) == 0
}

func typeMayBeInt(t types.Type) bool {
	if tp, ok := types.Unalias(t).(*types.TypeParam); ok {
		return constraintMayMatchType(tp.Constraint(), typeMayBeInt)
	}
	basic, ok := t.Underlying().(*types.Basic)
	return ok && basic.Info()&types.IsInteger != 0
}

func constraintMayMatchType(c types.Type, pred func(types.Type) bool) bool {
	return constraintMayMatchTypeVisited(c, pred, nil)
}

func constraintMayMatchTypeVisited(c types.Type, pred func(types.Type) bool, visited map[types.Type]bool) bool {
	if c == nil {
		return true
	}
	c = types.Unalias(c)
	if visited[c] {
		return false
	}
	iface, ok := c.Underlying().(*types.Interface)
	if !ok || iface.NumEmbeddeds() == 0 {
		return true
	}
	if visited == nil {
		visited = make(map[types.Type]bool)
	}
	visited[c] = true
	matchTerm := func(t types.Type) bool {
		if t == nil {
			return true
		}
		if _, isIface := t.Underlying().(*types.Interface); isIface {
			return constraintMayMatchTypeVisited(t, pred, visited)
		}
		return pred(t)
	}
	for i := range iface.NumEmbeddeds() {
		emb := iface.EmbeddedType(i)
		if u, isUnion := emb.(*types.Union); isUnion {
			for j := range u.Len() {
				if matchTerm(u.Term(j).Type()) {
					return true
				}
			}
			continue
		}
		if matchTerm(emb) {
			return true
		}
	}
	return false
}

func shiftCountMayBeNegative(info *types.Info, count ast.Expr) bool {
	if tv, ok := info.Types[count]; ok && tv.Value != nil {
		return constant.Sign(tv.Value) < 0
	}
	t := info.TypeOf(count)
	return t == nil || typeMayBeSignedInt(t)
}

func typeMayBeSignedInt(t types.Type) bool {
	if tp, ok := types.Unalias(t).(*types.TypeParam); ok {
		return constraintMayMatchType(tp.Constraint(), typeMayBeSignedInt)
	}
	basic, ok := t.Underlying().(*types.Basic)
	return !ok || (basic.Info()&types.IsInteger != 0 && basic.Info()&types.IsUnsigned == 0)
}

func typeMayPanicOnEquality(t types.Type) bool {
	return typeMayPanicOnEqualityVisited(t, nil)
}

func typeMayPanicOnEqualityVisited(t types.Type, visited map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if visited[t] {
		return false
	}
	if tp, ok := t.(*types.TypeParam); ok {
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		return constraintMayMatchType(tp.Constraint(), func(sub types.Type) bool {
			return typeMayPanicOnEqualityVisited(sub, visited)
		})
	}
	switch u := t.Underlying().(type) {
	case *types.Interface:
		return true
	case *types.Struct:
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		for i := range u.NumFields() {
			if typeMayPanicOnEqualityVisited(u.Field(i).Type(), visited) {
				return true
			}
		}
		return false
	case *types.Array:
		if u.Len() == 0 {
			return false
		}
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[t] = true
		return typeMayPanicOnEqualityVisited(u.Elem(), visited)
	default:
		return false
	}
}

func assignLHSMayPanic(info *types.Info, lhs ast.Expr) bool {
	if info == nil || lhs == nil {
		return false
	}
	if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
		if xt := info.TypeOf(idx.X); xt != nil {
			if _, isMap := xt.Underlying().(*types.Map); isMap {
				return true
			}
		}
	}
	return exprMayPanic(info, lhs)
}

func typeSwitchAssignMayPanic(info *types.Info, assign ast.Stmt) bool {
	if info == nil || assign == nil {
		return false
	}
	checkAssert := func(e ast.Expr) bool {
		if ta, ok := unwrapParens(e).(*ast.TypeAssertExpr); ok && ta.Type == nil {
			return exprMayPanic(info, ta.X)
		}
		return exprMayPanic(info, e)
	}
	switch a := assign.(type) {
	case *ast.ExprStmt:
		return checkAssert(a.X)
	case *ast.AssignStmt:
		for _, rhs := range a.Rhs {
			if checkAssert(rhs) {
				return true
			}
		}
	}
	return false
}

func simpleStmtMayPanic(info *types.Info, stmt ast.Stmt) bool {
	if info == nil || stmt == nil {
		return false
	}
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		if len(s.Lhs) == 1 && len(s.Rhs) == 1 {
			switch s.Tok {
			case token.QUO_ASSIGN, token.REM_ASSIGN:
				if intDivisorMayBeZero(info, info.TypeOf(s.Lhs[0]), s.Rhs[0]) {
					return true
				}
			case token.SHL_ASSIGN, token.SHR_ASSIGN:
				if shiftCountMayBeNegative(info, s.Rhs[0]) {
					return true
				}
			}
		}
		isCommaOkAssert := len(s.Lhs) == 2 && len(s.Rhs) == 1
		for i, rhs := range s.Rhs {
			if isCommaOkAssert && i == 0 {
				if ta, ok := unwrapParens(rhs).(*ast.TypeAssertExpr); ok && ta.Type != nil {
					if exprMayPanic(info, ta.X) {
						return true
					}
					continue
				}
			}
			if exprMayPanic(info, rhs) {
				return true
			}
		}
		for _, lhs := range s.Lhs {
			if assignLHSMayPanic(info, lhs) {
				return true
			}
		}
		return false
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return false
		}
		for _, spec := range gd.Specs {
			if vs, ok := spec.(*ast.ValueSpec); ok {
				for _, val := range vs.Values {
					if exprMayPanic(info, val) {
						return true
					}
				}
			}
		}
		return false
	case *ast.ExprStmt:
		return exprMayPanic(info, s.X)
	case *ast.ReturnStmt:
		for _, r := range s.Results {
			if exprMayPanic(info, r) {
				return true
			}
		}
		return false
	case *ast.SendStmt:
		return true
	case *ast.IncDecStmt:
		return assignLHSMayPanic(info, s.X)
	case *ast.DeferStmt:
		if s.Call == nil {
			return false
		}
		if _, isLit := unwrapParens(s.Call.Fun).(*ast.FuncLit); !isLit {
			if exprMayPanic(info, s.Call.Fun) {
				return true
			}
		}
		for _, arg := range s.Call.Args {
			if exprMayPanic(info, arg) {
				return true
			}
		}
		return false
	case *ast.GoStmt:
		if s.Call == nil {
			return false
		}
		if _, isLit := unwrapParens(s.Call.Fun).(*ast.FuncLit); !isLit {
			if exprMayPanic(info, s.Call.Fun) {
				return true
			}
		}
		for _, arg := range s.Call.Args {
			if exprMayPanic(info, arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func blockDirectlyCallsRecover(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil || info == nil {
		return false
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if _, isNestedLit := n.(*ast.FuncLit); isNestedLit {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		id, ok := unwrapParens(call.Fun).(*ast.Ident)
		if !ok || id.Name != "recover" {
			return true
		}
		if _, isBuiltin := info.Uses[id].(*types.Builtin); isBuiltin {
			found = true
			return false
		}
		return true
	})
	return found
}

func blockExitsEarlyWithoutGoto(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil {
		return false
	}
	return stmtListExitsEarlyFlags(info, body.List, false)
}

func stmtListExitsEarly(info *types.Info, stmts []ast.Stmt) bool {
	return stmtListExitsEarlyFlags(info, stmts, true)
}

func stmtListExitsEarlyFlags(info *types.Info, stmts []ast.Stmt, countGoto bool) bool {
	exits := false
	for _, stmt := range stmts {
		if _, isLabeled := stmt.(*ast.LabeledStmt); isLabeled {
			exits = false
		}
		if stmtExitsEarlyFlags(info, stmt, countGoto) {
			exits = true
		}
	}
	return exits
}

func stmtExitsEarly(info *types.Info, stmt ast.Stmt) bool {
	return stmtExitsEarlyFlags(info, stmt, true)
}

func stmtExitsEarlyFlags(info *types.Info, stmt ast.Stmt, countGoto bool) bool {
	if stmt == nil {
		return false
	}
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return stmtListExitsEarlyFlags(info, s.List, countGoto)
	case *ast.ReturnStmt:
		return true
	case *ast.BranchStmt:
		if s.Tok == token.GOTO {
			return countGoto
		}
		return s.Tok == token.BREAK || s.Tok == token.CONTINUE
	case *ast.ExprStmt:
		return isTerminatingCall(info, s.X)
	case *ast.IfStmt:
		return s.Else != nil &&
			s.Body != nil &&
			stmtListExitsEarlyFlags(info, s.Body.List, countGoto) &&
			stmtExitsEarlyFlags(info, s.Else, countGoto)
	case *ast.SwitchStmt:
		return switchBodyExitsEarlyFlags(info, s.Body, countGoto)
	case *ast.TypeSwitchStmt:
		return switchBodyExitsEarlyFlags(info, s.Body, countGoto)
	case *ast.SelectStmt:
		return selectBodyExitsEarlyFlags(info, s.Body, "", countGoto)
	case *ast.ForStmt:
		return forStmtNeverFallsThrough(info, s, "", countGoto)
	case *ast.LabeledStmt:
		lbl := ""
		if s.Label != nil {
			lbl = s.Label.Name
		}
		switch inner := s.Stmt.(type) {
		case *ast.SelectStmt:
			return selectBodyExitsEarlyFlags(info, inner.Body, lbl, countGoto)
		case *ast.ForStmt:
			return forStmtNeverFallsThrough(info, inner, lbl, countGoto)
		default:
			return stmtExitsEarlyFlags(info, s.Stmt, countGoto)
		}
	}
	return false
}

func selectHasLocalBreak(body *ast.BlockStmt, label string) bool {
	if body == nil {
		return false
	}
	for _, item := range body.List {
		cc, ok := item.(*ast.CommClause)
		if !ok {
			continue
		}
		esc := collectEscapingBranchTargets(cc.Body)
		if slices.Contains(esc.breaks, "") || (label != "" && slices.Contains(esc.breaks, label)) {
			return true
		}
	}
	return false
}

func selectBodyExitsEarlyFlags(info *types.Info, body *ast.BlockStmt, label string, countGoto bool) bool {
	if body == nil {
		return false
	}
	if len(body.List) == 0 {
		return true
	}
	if selectHasLocalBreak(body, label) {
		return false
	}
	for _, item := range body.List {
		cc, ok := item.(*ast.CommClause)
		if !ok {
			return false
		}
		if !stmtListExitsEarlyFlags(info, cc.Body, countGoto) {
			return false
		}
	}
	return true
}

func forStmtNeverFallsThrough(info *types.Info, s *ast.ForStmt, label string, countGoto bool) bool {
	if s == nil {
		return false
	}
	alwaysEnters := s.Cond == nil
	if !alwaysEnters {
		if val, isConst := boolConstValue(info, s.Cond); isConst && val {
			alwaysEnters = true
		}
	}
	if !alwaysEnters {
		return false
	}
	if s.Body == nil {
		return true
	}
	esc := collectEscapingBranchTargets(s.Body.List)
	if slices.Contains(esc.breaks, "") || (label != "" && slices.Contains(esc.breaks, label)) {
		return false
	}
	if !countGoto && hasEscapingGotoTarget(s.Body.List, esc.gotos) {
		return false
	}
	return true
}

func switchBodyExitsEarlyFlags(info *types.Info, body *ast.BlockStmt, countGoto bool) bool {
	if body == nil || len(body.List) == 0 || hasSwitchBreak(body) {
		return false
	}
	hasDefault := false
	lastFellThrough := false
	for _, item := range body.List {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}
		if len(cc.List) == 0 {
			hasDefault = true
		}
		if stmtListExitsEarlyFlags(info, cc.Body, countGoto) {
			lastFellThrough = false
			continue
		}
		if caseClauseEndsWithFallthrough(cc.Body) {
			lastFellThrough = true
			continue
		}
		return false
	}
	return hasDefault && !lastFellThrough
}

// --- Closure scope analysis (Finding 3a) ---

type cfgNodeLoc struct {
	block   *cfg.Block
	nodeIdx int
}

type funcScopeCFG struct {
	graph            *cfg.CFG
	nodeLocs         map[ast.Node]cfgNodeLoc
	rangeLoopBlocks  map[*ast.RangeStmt]*cfg.Block
	selectCaseBlocks map[*ast.CommClause]*cfg.Block
}

type varWrite struct {
	node         ast.Node  // writing AST node (AssignStmt, IncDecStmt, ReturnStmt, CallExpr, RangeStmt)
	pos          token.Pos // End() of writing statement (or header end for RangeStmt)
	inClosure    bool
	ownerLit     *ast.FuncLit // direct child FuncLit of this scope containing the write, if inClosure
	loops        map[ast.Node]bool
	rangeLoop    *ast.RangeStmt  // non-nil for RangeStmt header writes (`for _, v = range ...`)
	selectClause *ast.CommClause // non-nil for SelectStmt CommClause AssignStmt writes (`case v = <-ch:`)
	forPostLoop  *ast.ForStmt    // non-nil for Go 1.22+ ForStmt.Post write to ForStmt.Init-defined loop var
	explicitNil  bool            // true when the write assigns literal nil / (*T)(nil)
}

type funcScopeInfo struct {
	parent                      *funcScopeInfo
	lit                         *ast.FuncLit // non-nil when this scope belongs to a FuncLit body
	body                        *ast.BlockStmt
	info                        *types.Info
	cfgBuilt                    bool
	scopeCFG                    *funcScopeCFG
	namedResults                map[*types.Var]int
	hasResultReturn             bool
	writes                      map[*types.Var][]varWrite
	addrTaken                   map[*types.Var]bool
	addrTakenExact              map[*types.Var]bool
	addrTakenFieldPaths         map[*types.Var][]guardPath
	elemAliased                 map[*types.Var]bool
	escapedContainers           map[*types.Var]bool
	nonClosureEscapedContainers map[*types.Var]bool
	containerMutated            map[*types.Var]bool
	containerNilWrites          map[*types.Var][]varWrite
	phase0FreshContainers       map[*types.Var]bool
	loopHeaderDefVars           map[*types.Var]ast.Node
	syncIIFEs                   map[*ast.FuncLit]token.Pos
	syncStoredLits              map[*ast.FuncLit]bool
	deferStoredLits             map[*ast.FuncLit]bool
	deferOnlyLits               map[*ast.FuncLit]bool
	hasGoto                     bool
	gotoTargetLabels            map[string]bool
	go122LoopVar                bool
}

func (s *funcScopeInfo) isGotoTargetLabel(name string) bool {
	return s != nil && name != "" && s.gotoTargetLabels[name]
}

type scopeClosureTracker struct {
	inlineDeferLits       map[*ast.FuncLit]bool
	varLits               map[*types.Var][]*ast.FuncLit
	varCopiedTo           map[*types.Var][]*types.Var
	varNonLitWrite        map[*types.Var]bool
	varCalledSync         map[*types.Var]bool
	varCalledDefer        map[*types.Var]bool
	varEscapes            map[*types.Var]bool
	callFunIdents         map[*ast.Ident]bool
	assignLHSIdents       map[*ast.Ident]bool
	containerCopiedTo     map[*types.Var][]*types.Var
	litCapturedContainers map[*ast.FuncLit][]*types.Var
	freshContainerDefs    map[*types.Var]bool
	nonFreshContainers    map[*types.Var]bool
}

func newScopeClosureTracker() *scopeClosureTracker {
	return &scopeClosureTracker{
		inlineDeferLits:       make(map[*ast.FuncLit]bool),
		varLits:               make(map[*types.Var][]*ast.FuncLit),
		varCopiedTo:           make(map[*types.Var][]*types.Var),
		varNonLitWrite:        make(map[*types.Var]bool),
		varCalledSync:         make(map[*types.Var]bool),
		varCalledDefer:        make(map[*types.Var]bool),
		varEscapes:            make(map[*types.Var]bool),
		callFunIdents:         make(map[*ast.Ident]bool),
		assignLHSIdents:       make(map[*ast.Ident]bool),
		containerCopiedTo:     make(map[*types.Var][]*types.Var),
		litCapturedContainers: make(map[*ast.FuncLit][]*types.Var),
		freshContainerDefs:    make(map[*types.Var]bool),
		nonFreshContainers:    make(map[*types.Var]bool),
	}
}

type scopeWalkState struct {
	loops        []ast.Node
	inClosure    bool
	ownerLit     *ast.FuncLit
	forPostLoop  *ast.ForStmt
	forPostDefs  map[*types.Var]bool
	selectClause *ast.CommClause
	nonSyncCalls map[*ast.CallExpr]bool
	ct           *scopeClosureTracker
}

func isGo122LoopVarSemantics(info *types.Info, file *ast.File) bool {
	if file != nil && info != nil && info.FileVersions != nil {
		if ver := info.FileVersions[file]; ver != "" && version.Compare(ver, "go1.22") < 0 {
			return false
		}
	}
	return true
}

func collectFuncScopeInfo(
	info *types.Info,
	file *ast.File,
	lit *ast.FuncLit,
	fnType *ast.FuncType,
	body *ast.BlockStmt,
	parent *funcScopeInfo,
) *funcScopeInfo {
	go122 := isGo122LoopVarSemantics(info, file)
	namedResults, _ := collectNamedResultVars(info, fnType)
	scope := &funcScopeInfo{
		parent:                      parent,
		lit:                         lit,
		body:                        body,
		info:                        info,
		namedResults:                namedResults,
		writes:                      make(map[*types.Var][]varWrite),
		addrTaken:                   make(map[*types.Var]bool),
		addrTakenExact:              make(map[*types.Var]bool),
		addrTakenFieldPaths:         make(map[*types.Var][]guardPath),
		elemAliased:                 make(map[*types.Var]bool),
		escapedContainers:           make(map[*types.Var]bool),
		nonClosureEscapedContainers: make(map[*types.Var]bool),
		containerMutated:            make(map[*types.Var]bool),
		containerNilWrites:          make(map[*types.Var][]varWrite),
		phase0FreshContainers:       make(map[*types.Var]bool),
		loopHeaderDefVars:           make(map[*types.Var]ast.Node),
		syncIIFEs:                   make(map[*ast.FuncLit]token.Pos),
		syncStoredLits:              make(map[*ast.FuncLit]bool),
		deferStoredLits:             make(map[*ast.FuncLit]bool),
		deferOnlyLits:               make(map[*ast.FuncLit]bool),
		go122LoopVar:                go122,
	}
	if body == nil {
		return scope
	}
	if fnType != nil && fnType.Params != nil {
		for _, field := range fnType.Params.List {
			for _, name := range field.Names {
				if name == nil || name.Name == "_" {
					continue
				}
				if v, ok := info.Defs[name].(*types.Var); ok && !isPackageScopeVar(v) && (isSliceOrMapType(v.Type()) || isArrayPointer(v.Type())) {
					scope.nonClosureEscapedContainers[v] = true
				}
			}
		}
	}
	ct := newScopeClosureTracker()
	walkFuncScopeNode(info, scope, body, scopeWalkState{
		nonSyncCalls: make(map[*ast.CallExpr]bool),
		ct:           ct,
	})
	finalizeClosureTracker(scope, ct)
	return scope
}

func (s *funcScopeInfo) ensureCFG() *funcScopeCFG {
	if s == nil || s.body == nil {
		return nil
	}
	if s.cfgBuilt {
		return s.scopeCFG
	}
	s.cfgBuilt = true
	g := cfg.New(s.body, func(call *ast.CallExpr) bool {
		return !isTerminatingCall(s.info, call)
	})
	sc := &funcScopeCFG{
		graph:            g,
		nodeLocs:         make(map[ast.Node]cfgNodeLoc),
		rangeLoopBlocks:  make(map[*ast.RangeStmt]*cfg.Block),
		selectCaseBlocks: make(map[*ast.CommClause]*cfg.Block),
	}
	for _, b := range g.Blocks {
		switch b.Kind {
		case cfg.KindRangeLoop:
			if rs, ok := b.Stmt.(*ast.RangeStmt); ok {
				sc.rangeLoopBlocks[rs] = b
			}
		case cfg.KindSelectCaseBody:
			if cc, ok := b.Stmt.(*ast.CommClause); ok {
				sc.selectCaseBlocks[cc] = b
			}
		}
		for idx, node := range b.Nodes {
			loc := cfgNodeLoc{block: b, nodeIdx: idx}
			ast.Inspect(node, func(n ast.Node) bool {
				if n == nil {
					return false
				}
				switch n.(type) {
				case *ast.FuncLit:
					if _, exists := sc.nodeLocs[n]; !exists {
						sc.nodeLocs[n] = loc
					}
					return false
				case *ast.AssignStmt, *ast.IncDecStmt, *ast.ReturnStmt, *ast.CallExpr:
					if _, exists := sc.nodeLocs[n]; !exists {
						sc.nodeLocs[n] = loc
					}
				}
				return true
			})
		}
	}
	s.scopeCFG = sc
	return sc
}

// isFreshLoopBackEdgeTarget reports whether entering block b transitions to
// the next iteration of a loop in which v gets a fresh per-iteration binding.
func isFreshLoopBackEdgeTarget(b *cfg.Block, v *types.Var, s *funcScopeInfo) bool {
	if b == nil || b.Stmt == nil {
		return false
	}
	switch b.Kind {
	case cfg.KindRangeLoop:
		return isVarFreshInLoop(v, b.Stmt, s)
	case cfg.KindForPost:
		return isVarFreshInLoop(v, b.Stmt, s)
	case cfg.KindForLoop:
		if fs, ok := b.Stmt.(*ast.ForStmt); ok && fs.Post == nil {
			return isVarFreshInLoop(v, fs, s)
		}
	case cfg.KindForBody:
		if fs, ok := b.Stmt.(*ast.ForStmt); ok && fs.Post == nil && fs.Cond == nil {
			return isVarFreshInLoop(v, fs, s)
		}
	}
	return false
}

// isBlockReachableFromSuccs reports whether targetBlock is reachable via one or
// more CFG edges starting from startBlock.Succs, without crossing next-iteration
// back-edges of any loop where v gets a fresh per-iteration binding.
func (s *funcScopeInfo) isBlockReachableFromSuccs(v *types.Var, startBlock, targetBlock *cfg.Block) bool {
	if startBlock == nil || targetBlock == nil {
		return false
	}
	visited := make(map[*cfg.Block]bool)
	queue := make([]*cfg.Block, 0, len(startBlock.Succs))
	for _, succ := range startBlock.Succs {
		if succ == nil || visited[succ] || isFreshLoopBackEdgeTarget(succ, v, s) {
			continue
		}
		if succ == targetBlock {
			return true
		}
		visited[succ] = true
		queue = append(queue, succ)
	}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, succ := range cur.Succs {
			if succ == nil || visited[succ] || isFreshLoopBackEdgeTarget(succ, v, s) {
				continue
			}
			if succ == targetBlock {
				return true
			}
			visited[succ] = true
			queue = append(queue, succ)
		}
	}
	return false
}

func (s *funcScopeInfo) isLitReachableFromSelf(v *types.Var, lit *ast.FuncLit) bool {
	sc := s.ensureCFG()
	if sc == nil || lit == nil {
		return true
	}
	litLoc, ok := sc.nodeLocs[lit]
	if !ok || litLoc.block == nil {
		return true
	}
	return s.isBlockReachableFromSuccs(v, litLoc.block, litLoc.block)
}

func (s *funcScopeInfo) isRangeLoopReachableFromLit(
	v *types.Var,
	lit *ast.FuncLit,
	rs *ast.RangeStmt,
	activeLoops map[ast.Node]bool,
) bool {
	sc := s.ensureCFG()
	if sc == nil || lit == nil || rs == nil {
		return activeLoops[rs]
	}
	litLoc, ok := sc.nodeLocs[lit]
	loopBlock := sc.rangeLoopBlocks[rs]
	if !ok || litLoc.block == nil || loopBlock == nil {
		return activeLoops[rs]
	}
	return s.isBlockReachableFromSuccs(v, litLoc.block, loopBlock)
}

func (s *funcScopeInfo) isWriteReachableFromLit(
	v *types.Var,
	lit *ast.FuncLit,
	w varWrite,
	activeLoops map[ast.Node]bool,
) bool {
	if lit == nil {
		return true
	}
	sc := s.ensureCFG()
	if sc != nil {
		if litLoc, hasLit := sc.nodeLocs[lit]; hasLit && litLoc.block != nil {
			if w.rangeLoop != nil {
				if loopBlock := sc.rangeLoopBlocks[w.rangeLoop]; loopBlock != nil {
					return s.isBlockReachableFromSuccs(v, litLoc.block, loopBlock)
				}
			} else if w.selectClause != nil {
				if caseBlock := sc.selectCaseBlocks[w.selectClause]; caseBlock != nil {
					return s.isBlockReachableFromSuccs(v, litLoc.block, caseBlock)
				}
			} else if wLoc, hasW := sc.nodeLocs[w.node]; hasW && wLoc.block != nil {
				if wLoc.block == litLoc.block {
					if wLoc.nodeIdx > litLoc.nodeIdx || (wLoc.nodeIdx == litLoc.nodeIdx && w.pos > lit.Pos()) {
						return true
					}
				}
				return s.isBlockReachableFromSuccs(v, litLoc.block, wLoc.block)
			}
		}
	}
	// Defensive fallback when CFG lookup cannot resolve lit or w.
	if !s.hasGoto && w.forPostLoop != nil &&
		w.forPostLoop.Body != nil &&
		lit.Pos() >= w.forPostLoop.Body.Pos() &&
		lit.Pos() < w.forPostLoop.Body.End() {
		return false
	}
	if s.hasGoto || w.pos > lit.Pos() {
		return true
	}
	for l := range w.loops {
		if activeLoops[l] && !isVarFreshInLoop(v, l, s) {
			return true
		}
	}
	return false
}

func finalizeClosureTracker(scope *funcScopeInfo, ct *scopeClosureTracker) {
	for lit := range ct.inlineDeferLits {
		scope.deferOnlyLits[lit] = true
	}
	// Propagate defer invocations backwards through simple local aliases (`alias := cleanup; defer alias()`).
	changed := true
	for changed {
		changed = false
		for src, dsts := range ct.varCopiedTo {
			if ct.varCalledDefer[src] {
				continue
			}
			for _, dst := range dsts {
				if ct.varCalledDefer[dst] {
					ct.varCalledDefer[src] = true
					changed = true
					break
				}
			}
		}
	}
	for v, lits := range ct.varLits {
		if ct.varCalledDefer[v] {
			for _, lit := range lits {
				scope.deferStoredLits[lit] = true
			}
		}
		if ct.varCalledDefer[v] && !ct.varCalledSync[v] && !ct.varEscapes[v] && !scope.addrTaken[v] && !ct.varNonLitWrite[v] {
			for _, lit := range lits {
				scope.deferOnlyLits[lit] = true
			}
		}
		if ct.varCalledSync[v] && !ct.varCalledDefer[v] && !ct.varEscapes[v] && !scope.addrTaken[v] && !ct.varNonLitWrite[v] {
			for _, lit := range lits {
				scope.syncStoredLits[lit] = true
			}
		}
	}
	// Snapshot non-closure escapes BEFORE marking non-IIFE closure captures in
	// escapedContainers so Policy [R-CLOSURE] read-only captured containers can
	// distinguish read-only capture from true escapes ("not in Phase-0 escaped
	// except by this read-only capture").
	for v := range scope.escapedContainers {
		scope.nonClosureEscapedContainers[v] = true
	}
	for v := range ct.nonFreshContainers {
		if isSliceOrMapType(v.Type()) {
			scope.nonClosureEscapedContainers[v] = true
		}
	}
	// Propagate non-closure escapes, container mutations, and container nil-writes
	// across derivedBacking edges (backward dst->src first, then forward src->dst,
	// matching ancestor reachability without conflating unrelated co-sources
	// a -> cur <- b).
	propagateDerivedBackingBool := func(m map[*types.Var]bool) {
		for changed := true; changed; {
			changed = false
			for src, dsts := range ct.containerCopiedTo {
				if m[src] {
					continue
				}
				for _, dst := range dsts {
					if m[dst] {
						m[src] = true
						changed = true
						break
					}
				}
			}
		}
		for changed := true; changed; {
			changed = false
			for src, dsts := range ct.containerCopiedTo {
				if !m[src] {
					continue
				}
				for _, dst := range dsts {
					if !m[dst] {
						m[dst] = true
						changed = true
					}
				}
			}
		}
	}
	propagateDerivedBackingBool(scope.nonClosureEscapedContainers)
	for v, ws := range scope.writes {
		if len(ws) > 0 && typeContainsInPlaceArray(v.Type()) {
			scope.containerMutated[v] = true
		}
	}
	propagateDerivedBackingBool(scope.containerMutated)
	propagateDerivedBackingWrites := func(m map[*types.Var][]varWrite) {
		appendUnique := func(dst *types.Var, ws []varWrite) bool {
			added := false
			for _, w := range ws {
				seen := false
				for _, existing := range m[dst] {
					if existing.node == w.node && existing.pos == w.pos && existing.ownerLit == w.ownerLit {
						seen = true
						break
					}
				}
				if !seen {
					m[dst] = append(m[dst], w)
					added = true
				}
			}
			return added
		}
		for changed := true; changed; {
			changed = false
			for src, dsts := range ct.containerCopiedTo {
				for _, dst := range dsts {
					if len(m[dst]) > 0 && appendUnique(src, m[dst]) {
						changed = true
					}
				}
			}
		}
		for changed := true; changed; {
			changed = false
			for src, dsts := range ct.containerCopiedTo {
				if len(m[src]) == 0 {
					continue
				}
				for _, dst := range dsts {
					if appendUnique(dst, m[src]) {
						changed = true
					}
				}
			}
		}
	}
	propagateDerivedBackingWrites(scope.containerNilWrites)
	// Any container variable captured by a non-IIFE closure escapes.
	for lit, vars := range ct.litCapturedContainers {
		if _, isSyncIIFE := scope.syncIIFEs[lit]; isSyncIIFE {
			continue
		}
		for _, v := range vars {
			scope.escapedContainers[v] = true
		}
	}
	// Propagate container escape backwards through local copy/sub-slice/append aliases.
	changed = true
	for changed {
		changed = false
		for src, dsts := range ct.containerCopiedTo {
			if scope.escapedContainers[src] {
				continue
			}
			for _, dst := range dsts {
				if scope.escapedContainers[dst] {
					scope.escapedContainers[src] = true
					changed = true
					break
				}
			}
		}
	}
	// Compute phase0FreshLocal slice/map containers: local definitions whose
	// every assignment comes from fresh local allocations (or other fresh
	// unescaped local containers), never escaped, address-taken, or
	// element-aliased.
	for src := range ct.containerCopiedTo {
		if !ct.freshContainerDefs[src] || scope.escapedContainers[src] {
			ct.nonFreshContainers[src] = true
		}
	}
	changed = true
	for changed {
		changed = false
		for src, dsts := range ct.containerCopiedTo {
			if !ct.nonFreshContainers[src] {
				continue
			}
			for _, dst := range dsts {
				if !ct.nonFreshContainers[dst] {
					ct.nonFreshContainers[dst] = true
					changed = true
				}
			}
		}
	}
	for v := range ct.freshContainerDefs {
		if !ct.nonFreshContainers[v] && !scope.escapedContainers[v] && !scope.addrTaken[v] && !scope.elemAliased[v] {
			scope.phase0FreshContainers[v] = true
		}
	}
}

func classifyFreshContainerRHS(info *types.Info, expr ast.Expr) (isFresh bool, srcVar *types.Var) {
	if info == nil || expr == nil {
		return false, nil
	}
	e := unwrapParens(expr)
	if isExplicitNilExpr(info, e) {
		return true, nil
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		t := info.TypeOf(x)
		if t != nil && isSliceOrMapType(t) {
			return true, nil
		}
		return false, nil
	case *ast.CallExpr:
		if tv, ok := info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
			t := info.TypeOf(x)
			if t == nil || !isSliceOrMapType(t) {
				return false, nil
			}
			if isExplicitNilExpr(info, x.Args[0]) {
				return true, nil
			}
			return classifyFreshContainerRHS(info, x.Args[0])
		}
		if bName, isBuiltin := resolveBuiltinCallName(info, x); isBuiltin {
			switch bName {
			case "make":
				t := info.TypeOf(x)
				if t != nil && isSliceOrMapType(t) {
					return true, nil
				}
			case "append":
				if len(x.Args) >= 1 {
					return classifyFreshContainerRHS(info, x.Args[0])
				}
			}
		}
		return false, nil
	case *ast.SliceExpr:
		baseType := info.TypeOf(x.X)
		if baseType == nil || !isSliceType(baseType) {
			return false, nil
		}
		return classifyFreshContainerRHS(info, x.X)
	case *ast.Ident:
		if v, ok := info.ObjectOf(x).(*types.Var); ok && !isPackageScopeVar(v) && isSliceOrMapType(v.Type()) {
			return true, v
		}
		return false, nil
	}
	return false, nil
}

func typeContainsInPlaceArray(t types.Type) bool {
	return typeContainsInPlaceArrayVisited(t, nil)
}

func typeContainsInPlaceArrayVisited(t types.Type, seen map[*types.Struct]bool) bool {
	if t == nil {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Array:
		return true
	case *types.Struct:
		if seen[u] {
			return false
		}
		if seen == nil {
			seen = make(map[*types.Struct]bool)
		}
		seen[u] = true
		for i := range u.NumFields() {
			if typeContainsInPlaceArrayVisited(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

func typeMayContainSharedBackingContainer(t types.Type) bool {
	return typeMayContainSharedBackingVisited(t, nil)
}

func typeMayContainSharedBackingVisited(t types.Type, seen map[*types.Struct]bool) bool {
	if t == nil {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Slice, *types.Map, *types.Interface, *types.TypeParam:
		return true
	case *types.Pointer:
		return true
	case *types.Array:
		return typeMayContainSharedBackingVisited(u.Elem(), seen)
	case *types.Struct:
		if seen[u] {
			return false
		}
		if seen == nil {
			seen = make(map[*types.Struct]bool)
		}
		seen[u] = true
		for i := range u.NumFields() {
			if typeMayContainSharedBackingVisited(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

func typeMayContainContainer(t types.Type) bool {
	return typeMayContainContainerVisited(t, nil)
}

func typeMayContainContainerVisited(t types.Type, seen map[*types.Struct]bool) bool {
	if t == nil {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Slice, *types.Map, *types.Array, *types.Interface, *types.TypeParam:
		return true
	case *types.Pointer:
		_, isArr := u.Elem().Underlying().(*types.Array)
		return isArr
	case *types.Struct:
		if seen[u] {
			return false
		}
		if seen == nil {
			seen = make(map[*types.Struct]bool)
		}
		seen[u] = true
		for i := range u.NumFields() {
			if typeMayContainContainerVisited(u.Field(i).Type(), seen) {
				return true
			}
		}
		return false
	}
	return false
}

func extractContainerBaseVars(info *types.Info, expr ast.Expr) []*types.Var {
	if info == nil || expr == nil {
		return nil
	}
	var out []*types.Var
	add := func(v *types.Var) {
		if v != nil && !isPackageScopeVar(v) && typeMayContainContainer(v.Type()) && !slices.Contains(out, v) {
			out = append(out, v)
		}
	}
	var visit func(e ast.Expr)
	visit = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch x := unwrapParens(e).(type) {
		case *ast.SliceExpr:
			visit(x.X)
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if idx, isIdx := unwrapParens(x.X).(*ast.IndexExpr); isIdx {
					baseExpr, _ := unwrapSliceBaseExpr(info, idx.X)
					if base, st := decomposePath(info, baseExpr); st == pathOK {
						add(base.root)
					}
					return
				}
				visit(x.X)
			}
		case *ast.CallExpr:
			if tv, ok := info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
				// Go 1.20+ slice-to-value-array conversion `[N]T(s)` copies elements
				// into independent value storage unless T itself carries shared backing
				// headers (`[N][]*T(grid)`).
				if arr, isArr := info.TypeOf(x).Underlying().(*types.Array); isArr && !typeMayContainSharedBackingContainer(arr.Elem()) {
					return
				}
				visit(x.Args[0])
				return
			}
			if bName, isBuiltin := resolveBuiltinCallName(info, x); isBuiltin && bName == "append" && len(x.Args) >= 1 {
				visit(x.Args[0])
			}
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
					visit(kv.Value)
				} else {
					visit(elt)
				}
			}
		case *ast.Ident:
			if v, ok := info.ObjectOf(x).(*types.Var); ok {
				add(v)
			}
		case *ast.SelectorExpr:
			if typeMayContainContainer(info.TypeOf(x)) {
				if gp, st := decomposePath(info, x); st == pathOK {
					add(gp.root)
				}
			}
		case *ast.IndexExpr:
			if typeMayContainContainer(info.TypeOf(x)) {
				baseExpr, _ := unwrapSliceBaseExpr(info, x.X)
				if base, st := decomposePath(info, baseExpr); st == pathOK {
					add(base.root)
				}
			}
		}
	}
	visit(expr)
	return out
}

func recordContainerNilWrite(
	scope *funcScopeInfo,
	v *types.Var,
	node ast.Node,
	pos token.Pos,
	inClosure bool,
	ownerLit *ast.FuncLit,
	loops []ast.Node,
) {
	if scope == nil || v == nil || isPackageScopeVar(v) {
		return
	}
	var loopSet map[ast.Node]bool
	if len(loops) > 0 {
		loopSet = make(map[ast.Node]bool, len(loops))
		for _, l := range loops {
			loopSet[l] = true
		}
	}
	scope.containerNilWrites[v] = append(scope.containerNilWrites[v], varWrite{
		node:        node,
		pos:         pos,
		inClosure:   inClosure,
		ownerLit:    ownerLit,
		loops:       loopSet,
		explicitNil: true,
	})
}

func markMutatedContainerLHS(
	info *types.Info,
	scope *funcScopeInfo,
	lhs ast.Expr,
	node ast.Node,
	pos token.Pos,
	explicitNil bool,
	st scopeWalkState,
) {
	if info == nil || scope == nil || lhs == nil {
		return
	}
	switch ul := unwrapParens(lhs).(type) {
	case *ast.IndexExpr:
		baseType := info.TypeOf(ul.X)
		isMap := baseType != nil && isMapType(baseType)
		for _, v := range extractContainerBaseVars(info, ul.X) {
			scope.containerMutated[v] = true
			if explicitNil && !isMap {
				recordContainerNilWrite(scope, v, node, pos, st.inClosure, st.ownerLit, st.loops)
			}
		}
	case *ast.StarExpr:
		if isArrayPointer(info.TypeOf(ul.X)) {
			for _, v := range extractContainerBaseVars(info, ul.X) {
				scope.containerMutated[v] = true
			}
		}
	case *ast.SelectorExpr:
		if lp, ok := decomposePath(info, ul); ok == pathOK && lp.root != nil && !isPackageScopeVar(lp.root) {
			if len(lp.segs) > 0 && isContainerType(lp.root.Type()) {
				seg0 := lp.segs[0]
				if (seg0.kind == segIndexConst || seg0.kind == segIndexVar || seg0.kind == segIndexPath) &&
					len(lp.segTypes) > 0 && lp.segTypes[0] != nil && !isPtrOrMapType(lp.segTypes[0]) {
					scope.containerMutated[lp.root] = true
				}
			} else if isDirectValueStructPrefix(lp, len(lp.segs)) && typeMayContainContainer(lp.root.Type()) {
				scope.containerMutated[lp.root] = true
			}
		}
	}
}

func markEscapedContainerExpr(info *types.Info, scope *funcScopeInfo, expr ast.Expr) {
	if scope == nil {
		return
	}
	for _, v := range extractContainerBaseVars(info, expr) {
		scope.escapedContainers[v] = true
	}
}

func isNonEscapingContainerBuiltin(name string) bool {
	switch name {
	case "len", "cap", "delete", "clear", "copy", "make", "new", "close", "min", "max", "real", "imag", "complex":
		return true
	}
	return false
}

func collectNamedResultVars(info *types.Info, fnType *ast.FuncType) (map[*types.Var]int, int) {
	if fnType == nil || fnType.Results == nil {
		return nil, 0
	}
	var out map[*types.Var]int
	slot := 0
	for _, field := range fnType.Results.List {
		if len(field.Names) == 0 {
			slot++
			continue
		}
		for _, name := range field.Names {
			if name != nil && name.Name != "_" {
				if v, ok := info.ObjectOf(name).(*types.Var); ok {
					if out == nil {
						out = make(map[*types.Var]int)
					}
					out[v] = slot
				}
			}
			slot++
		}
	}
	return out, slot
}

func walkFuncScopeNode(
	info *types.Info,
	scope *funcScopeInfo,
	node ast.Node,
	st scopeWalkState,
) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			owner := st.ownerLit
			if !st.inClosure {
				owner = x
			}
			walkFuncScopeNode(info, scope, x.Body, scopeWalkState{
				loops:        st.loops,
				inClosure:    true,
				ownerLit:     owner,
				nonSyncCalls: st.nonSyncCalls,
				ct:           st.ct,
			})
			return false
		case *ast.DeferStmt:
			if x.Call != nil {
				st.nonSyncCalls[x.Call] = true
				if !st.inClosure && st.ct != nil {
					switch fun := unwrapParens(x.Call.Fun).(type) {
					case *ast.FuncLit:
						st.ct.inlineDeferLits[fun] = true
					case *ast.Ident:
						if v, ok := info.ObjectOf(fun).(*types.Var); ok {
							st.ct.varCalledDefer[v] = true
							st.ct.callFunIdents[fun] = true
						}
					}
				}
				walkFuncScopeNode(info, scope, x.Call, st)
			}
			return false
		case *ast.GoStmt:
			if x.Call != nil {
				st.nonSyncCalls[x.Call] = true
				walkFuncScopeNode(info, scope, x.Call, st)
			}
			return false
		case *ast.CallExpr:
			if !st.inClosure && !st.nonSyncCalls[x] {
				switch fun := unwrapParens(x.Fun).(type) {
				case *ast.FuncLit:
					scope.syncIIFEs[fun] = x.End()
				case *ast.Ident:
					if st.ct != nil {
						if v, ok := info.ObjectOf(fun).(*types.Var); ok {
							st.ct.varCalledSync[v] = true
							st.ct.callFunIdents[fun] = true
						}
					}
				}
			}
			if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
				walkFuncScopeNode(info, scope, x.Fun, st)
				walkFuncScopeNode(info, scope, x.Args[0], st)
				if targetVar := matchErrorsAsTarget(info, x); targetVar != nil {
					recordScopeWrite(scope, targetVar, x, x.End(), st.inClosure, st.ownerLit, st.loops, nil, nil, nil, false)
				}
				return false
			}
			if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
				if len(x.Args) == 1 && isArrayPointer(tv.Type) {
					for _, v := range extractContainerBaseVars(info, x.Args[0]) {
						scope.elemAliased[v] = true
						scope.escapedContainers[v] = true
					}
				}
			} else {
				if bName, isBuiltin := resolveBuiltinCallName(info, x); isBuiltin {
					switch bName {
					case "append":
						if len(x.Args) >= 2 {
							for _, v := range extractContainerBaseVars(info, x.Args[0]) {
								scope.containerMutated[v] = true
							}
						}
						for _, arg := range x.Args[1:] {
							markEscapedContainerExpr(info, scope, arg)
						}
					case "copy", "delete":
						if len(x.Args) >= 1 {
							for _, v := range extractContainerBaseVars(info, x.Args[0]) {
								scope.containerMutated[v] = true
							}
						}
					case "clear":
						if len(x.Args) >= 1 {
							argType := info.TypeOf(x.Args[0])
							isSliceClear := argType != nil && isSliceType(argType)
							for _, v := range extractContainerBaseVars(info, x.Args[0]) {
								scope.containerMutated[v] = true
								if isSliceClear {
									recordContainerNilWrite(scope, v, x, x.End(), st.inClosure, st.ownerLit, st.loops)
								}
							}
						}
					default:
						if !isNonEscapingContainerBuiltin(bName) {
							for _, arg := range x.Args {
								markEscapedContainerExpr(info, scope, arg)
							}
						}
					}
				} else if lit, isDirectLit := unwrapParens(x.Fun).(*ast.FuncLit); isDirectLit && !x.Ellipsis.IsValid() {
					// Direct FuncLit call (`func(q){...}(xs)`, `go func(q){...}(xs)`,
					// `defer func(q){...}(xs)`): link matched parameter bindings in
					// containerCopiedTo instead of treating the call as an opaque escape.
					bindings := matchDirectFuncLitParamArgs(info, lit.Type, x.Args)
					isNonSync := st.inClosure || st.nonSyncCalls[x]
					nonVariadicCount := 0
					isTupleSpread := false
					if lit.Type != nil && lit.Type.Params != nil {
						if len(x.Args) == 1 {
							if _, isTuple := info.TypeOf(x.Args[0]).(*types.Tuple); isTuple {
								isTupleSpread = true
							}
						}
						if !isTupleSpread {
							for _, field := range lit.Type.Params.List {
								if _, isEll := field.Type.(*ast.Ellipsis); isEll {
									break
								}
								if len(field.Names) == 0 {
									nonVariadicCount++
								} else {
									nonVariadicCount += len(field.Names)
								}
							}
						}
					}
					for idx, arg := range x.Args {
						if idx >= nonVariadicCount {
							markEscapedContainerExpr(info, scope, arg)
							continue
						}
						if isNonSync && st.ct != nil {
							for _, srcVar := range extractContainerBaseVars(info, arg) {
								if !slices.Contains(st.ct.litCapturedContainers[lit], srcVar) {
									st.ct.litCapturedContainers[lit] = append(st.ct.litCapturedContainers[lit], srcVar)
								}
							}
						}
					}
					if st.ct != nil {
						for _, pb := range bindings {
							if !typeMayContainSharedBackingContainer(pb.param.Type()) {
								continue
							}
							for _, srcVar := range extractContainerBaseVars(info, pb.arg) {
								if srcVar != pb.param && !slices.Contains(st.ct.containerCopiedTo[srcVar], pb.param) {
									st.ct.containerCopiedTo[srcVar] = append(st.ct.containerCopiedTo[srcVar], pb.param)
								}
							}
							if !isNonSync && isSliceOrMapType(pb.param.Type()) {
								if fresh, _ := classifyFreshContainerRHS(info, pb.arg); fresh {
									st.ct.freshContainerDefs[pb.param] = true
								}
							}
						}
					}
				} else {
					for _, arg := range x.Args {
						markEscapedContainerExpr(info, scope, arg)
					}
					if sel, isSel := unwrapParens(x.Fun).(*ast.SelectorExpr); isSel {
						if selection, ok := info.Selections[sel]; ok && selection.Kind() == types.MethodVal {
							markEscapedContainerExpr(info, scope, sel.X)
						}
					}
				}
			}
		case *ast.CommClause:
			if x.Comm != nil {
				commSt := st
				commSt.selectClause = x
				walkFuncScopeNode(info, scope, x.Comm, commSt)
			}
			for _, stmt := range x.Body {
				walkFuncScopeNode(info, scope, stmt, st)
			}
			return false
		case *ast.ForStmt:
			var initDefs map[*types.Var]bool
			if x.Init != nil {
				walkFuncScopeNode(info, scope, x.Init, scopeWalkState{
					loops:        st.loops,
					inClosure:    st.inClosure,
					ownerLit:     st.ownerLit,
					nonSyncCalls: st.nonSyncCalls,
					ct:           st.ct,
				})
				initDefs = collectForInitLoopDefs(info, x.Init)
				for v := range initDefs {
					scope.loopHeaderDefVars[v] = x
				}
			}
			nextLoops := append(slices.Clone(st.loops), x)
			loopSt := scopeWalkState{
				loops:        nextLoops,
				inClosure:    st.inClosure,
				ownerLit:     st.ownerLit,
				nonSyncCalls: st.nonSyncCalls,
				ct:           st.ct,
			}
			walkFuncScopeNode(info, scope, x.Cond, loopSt)
			postSt := loopSt
			if scope.go122LoopVar && len(initDefs) > 0 {
				postSt.forPostLoop = x
				postSt.forPostDefs = initDefs
			}
			walkFuncScopeNode(info, scope, x.Post, postSt)
			walkFuncScopeNode(info, scope, x.Body, loopSt)
			return false
		case *ast.RangeStmt:
			walkFuncScopeNode(info, scope, x.X, scopeWalkState{
				loops:        st.loops,
				inClosure:    st.inClosure,
				ownerLit:     st.ownerLit,
				nonSyncCalls: st.nonSyncCalls,
				ct:           st.ct,
			})
			nextLoops := append(slices.Clone(st.loops), x)
			headerEnd := x.Pos()
			if x.X != nil {
				headerEnd = x.X.End()
			}
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(target).(*ast.Ident); ok && id.Name != "_" {
					var targetVar *types.Var
					if v, ok := info.Uses[id].(*types.Var); ok {
						targetVar = v
						recordScopeWrite(scope, v, x, headerEnd, st.inClosure, st.ownerLit, nextLoops, x, nil, nil, false)
						if st.ct != nil {
							st.ct.varNonLitWrite[v] = true
							if isSliceOrMapType(v.Type()) {
								st.ct.nonFreshContainers[v] = true
							}
						}
					} else if v, ok := info.Defs[id].(*types.Var); ok {
						targetVar = v
						scope.loopHeaderDefVars[v] = x
						if st.ct != nil && isSliceOrMapType(v.Type()) {
							st.ct.nonFreshContainers[v] = true
						}
					}
					if target == x.Value && x.X != nil && st.ct != nil && targetVar != nil && !isPackageScopeVar(targetVar) &&
						typeMayContainSharedBackingContainer(targetVar.Type()) {
						for _, srcVar := range extractContainerBaseVars(info, x.X) {
							if srcVar != targetVar && !slices.Contains(st.ct.containerCopiedTo[srcVar], targetVar) {
								st.ct.containerCopiedTo[srcVar] = append(st.ct.containerCopiedTo[srcVar], targetVar)
							}
						}
					}
				}
			}
			walkFuncScopeNode(info, scope, x.Body, scopeWalkState{
				loops:        nextLoops,
				inClosure:    st.inClosure,
				ownerLit:     st.ownerLit,
				nonSyncCalls: st.nonSyncCalls,
				ct:           st.ct,
			})
			return false
		case *ast.BranchStmt:
			if !st.inClosure && x.Tok == token.GOTO {
				scope.hasGoto = true
				if x.Label != nil && x.Label.Name != "" {
					if scope.gotoTargetLabels == nil {
						scope.gotoTargetLabels = make(map[string]bool)
					}
					scope.gotoTargetLabels[x.Label.Name] = true
				}
			}
		case *ast.AssignStmt:
			isDirect := (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs)
			for i, lhs := range x.Lhs {
				if id, ok := unwrapParens(lhs).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.Uses[id].(*types.Var); ok {
						var postLoop *ast.ForStmt
						if !st.inClosure && st.forPostLoop != nil && st.forPostDefs[v] {
							postLoop = st.forPostLoop
						}
						var selClause *ast.CommClause
						if !st.inClosure && st.selectClause != nil && st.selectClause.Comm == x {
							selClause = st.selectClause
						}
						explicitNil := isDirect && isExplicitNilExpr(info, x.Rhs[i])
						recordScopeWrite(scope, v, x, x.End(), st.inClosure, st.ownerLit, st.loops, nil, selClause, postLoop, explicitNil)
					}
					if !st.inClosure && st.ct != nil {
						if v, ok := info.ObjectOf(id).(*types.Var); ok && !isPackageScopeVar(v) {
							if isDirect {
								switch r := unwrapParens(x.Rhs[i]).(type) {
								case *ast.FuncLit:
									st.ct.varLits[v] = append(st.ct.varLits[v], r)
									st.ct.assignLHSIdents[id] = true
								case *ast.Ident:
									if srcVar, ok := info.ObjectOf(r).(*types.Var); ok {
										st.ct.varCopiedTo[srcVar] = append(st.ct.varCopiedTo[srcVar], v)
									}
									st.ct.varNonLitWrite[v] = true
								default:
									st.ct.varNonLitWrite[v] = true
								}
							} else {
								st.ct.varNonLitWrite[v] = true
							}
						}
					}
					if isDirect {
						if dstVar, ok := info.ObjectOf(id).(*types.Var); ok {
							if isPackageScopeVar(dstVar) {
								markEscapedContainerExpr(info, scope, x.Rhs[i])
							} else if st.ct != nil {
								for _, srcVar := range extractContainerBaseVars(info, x.Rhs[i]) {
									if srcVar != dstVar {
										st.ct.containerCopiedTo[srcVar] = append(st.ct.containerCopiedTo[srcVar], dstVar)
									}
								}
								if isSliceOrMapType(dstVar.Type()) {
									if fresh, srcVar := classifyFreshContainerRHS(info, x.Rhs[i]); fresh {
										if !st.inClosure && info.Defs[id] == dstVar {
											st.ct.freshContainerDefs[dstVar] = true
										}
										if srcVar != nil && srcVar != dstVar && !slices.Contains(st.ct.containerCopiedTo[srcVar], dstVar) {
											st.ct.containerCopiedTo[srcVar] = append(st.ct.containerCopiedTo[srcVar], dstVar)
										}
									} else {
										st.ct.nonFreshContainers[dstVar] = true
									}
								}
							}
						}
					} else if st.ct != nil {
						if dstVar, ok := info.ObjectOf(id).(*types.Var); ok && !isPackageScopeVar(dstVar) && isSliceOrMapType(dstVar.Type()) {
							st.ct.nonFreshContainers[dstVar] = true
						}
					}
				} else if !isBlankIdent(unwrapParens(lhs)) {
					markMutatedContainerLHS(info, scope, lhs, x, x.End(), isDirect && isExplicitNilExpr(info, x.Rhs[i]), st)
					if isDirect {
						// Self-reslice (`cfg.Items = cfg.Items[lo:hi]`) does not escape storage.
						isSelfReslice := false
						if lp, lOK := decomposePath(info, lhs); lOK == pathOK {
							if baseExpr, isSlice := unwrapSliceBaseExpr(info, x.Rhs[i]); isSlice {
								if rp, rOK := decomposePath(info, baseExpr); rOK == pathOK && lp.equal(rp) {
									isSelfReslice = true
								}
							}
						}
						if !isSelfReslice {
							// Storing a container into a struct field, map/slice/array element, or *ptr escapes it.
							markEscapedContainerExpr(info, scope, x.Rhs[i])
						}
					}
				}
			}
		case *ast.ValueSpec:
			if len(x.Values) == 0 {
				if !st.inClosure && st.ct != nil {
					for _, name := range x.Names {
						if name == nil || name.Name == "_" {
							continue
						}
						if v, ok := info.Defs[name].(*types.Var); ok && !isPackageScopeVar(v) && isSliceOrMapType(v.Type()) {
							st.ct.freshContainerDefs[v] = true
						}
					}
				}
			} else if len(x.Names) == len(x.Values) {
				for i, name := range x.Names {
					if name == nil || name.Name == "_" {
						continue
					}
					if v, ok := info.ObjectOf(name).(*types.Var); ok && !isPackageScopeVar(v) {
						if !st.inClosure && st.ct != nil {
							switch r := unwrapParens(x.Values[i]).(type) {
							case *ast.FuncLit:
								st.ct.varLits[v] = append(st.ct.varLits[v], r)
								st.ct.assignLHSIdents[name] = true
							case *ast.Ident:
								if srcVar, ok := info.ObjectOf(r).(*types.Var); ok {
									st.ct.varCopiedTo[srcVar] = append(st.ct.varCopiedTo[srcVar], v)
								}
								st.ct.varNonLitWrite[v] = true
							default:
								st.ct.varNonLitWrite[v] = true
							}
						}
						if st.ct != nil {
							for _, srcVar := range extractContainerBaseVars(info, x.Values[i]) {
								if srcVar != v {
									st.ct.containerCopiedTo[srcVar] = append(st.ct.containerCopiedTo[srcVar], v)
								}
							}
							if isSliceOrMapType(v.Type()) {
								if fresh, srcVar := classifyFreshContainerRHS(info, x.Values[i]); fresh {
									if !st.inClosure && info.Defs[name] == v {
										st.ct.freshContainerDefs[v] = true
									}
									if srcVar != nil && srcVar != v && !slices.Contains(st.ct.containerCopiedTo[srcVar], v) {
										st.ct.containerCopiedTo[srcVar] = append(st.ct.containerCopiedTo[srcVar], v)
									}
								} else {
									st.ct.nonFreshContainers[v] = true
								}
							}
						}
					}
				}
			} else if st.ct != nil {
				for _, name := range x.Names {
					if name == nil || name.Name == "_" {
						continue
					}
					if v, ok := info.ObjectOf(name).(*types.Var); ok && !isPackageScopeVar(v) && isSliceOrMapType(v.Type()) {
						st.ct.nonFreshContainers[v] = true
					}
				}
			}
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
					markEscapedContainerExpr(info, scope, kv.Key)
					markEscapedContainerExpr(info, scope, kv.Value)
				} else {
					markEscapedContainerExpr(info, scope, elt)
				}
			}
		case *ast.SendStmt:
			markEscapedContainerExpr(info, scope, x.Value)
		case *ast.IncDecStmt:
			if id, ok := unwrapParens(x.X).(*ast.Ident); ok && id.Name != "_" {
				if v, ok := info.Uses[id].(*types.Var); ok {
					var postLoop *ast.ForStmt
					if !st.inClosure && st.forPostLoop != nil && st.forPostDefs[v] {
						postLoop = st.forPostLoop
					}
					recordScopeWrite(scope, v, x, x.End(), st.inClosure, st.ownerLit, st.loops, nil, nil, postLoop, false)
				}
			} else if !isBlankIdent(unwrapParens(x.X)) {
				markMutatedContainerLHS(info, scope, x.X, x, x.End(), false, st)
			}
		case *ast.ReturnStmt:
			for _, res := range x.Results {
				markEscapedContainerExpr(info, scope, res)
			}
			if !st.inClosure {
				if len(x.Results) > 0 {
					scope.hasResultReturn = true
					for nr, slot := range scope.namedResults {
						explicitNil := slot < len(x.Results) && isExplicitNilExpr(info, x.Results[slot])
						recordScopeWrite(scope, nr, x, x.End(), false, nil, st.loops, nil, nil, nil, explicitNil)
					}
				} else {
					for nr := range scope.namedResults {
						if typeMayContainContainer(nr.Type()) {
							scope.escapedContainers[nr] = true
						}
					}
				}
			}
		case *ast.SliceExpr:
			baseExpr, _ := unwrapSliceBaseExpr(info, x)
			if gp, st := decomposePath(info, baseExpr); st == pathOK && gp.root != nil && isArrayType(gp.typ) {
				scope.elemAliased[gp.root] = true
				if !isPackageScopeVar(gp.root) {
					scope.escapedContainers[gp.root] = true
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id, ok := unwrapParens(x.X).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						scope.addrTaken[v] = true
						scope.addrTakenExact[v] = true
						if !isPackageScopeVar(v) && typeMayContainContainer(v.Type()) {
							scope.escapedContainers[v] = true
						}
					}
				} else if idx, ok := unwrapParens(x.X).(*ast.IndexExpr); ok {
					baseExpr, _ := unwrapSliceBaseExpr(info, idx.X)
					if base, bst := decomposePath(info, baseExpr); bst == pathOK && base.root != nil {
						if !isPackageScopeVar(base.root) {
							scope.escapedContainers[base.root] = true
						}
						if isArrayType(base.typ) {
							scope.elemAliased[base.root] = true
						}
					}
					if gp, st := decomposePath(info, x.X); st == pathOK && gp.root != nil && isDirectValueArrayOrStructElemPath(gp) {
						scope.elemAliased[gp.root] = true
					}
				} else if gp, st := decomposePath(info, x.X); st == pathOK && gp.root != nil {
					if !isPackageScopeVar(gp.root) && typeMayContainContainer(gp.root.Type()) {
						scope.escapedContainers[gp.root] = true
					}
					if isDirectValueStructPrefix(gp, len(gp.segs)) {
						// Taking &cfg.Field on a value-struct local exposes cfg's stack
						// memory to aliasing without marking pointer roots address-taken.
						scope.addrTaken[gp.root] = true
						if !containsGuardPath(scope.addrTakenFieldPaths[gp.root], gp) {
							scope.addrTakenFieldPaths[gp.root] = append(scope.addrTakenFieldPaths[gp.root], gp)
						}
					} else if isDirectValueArrayOrStructElemPath(gp) {
						scope.elemAliased[gp.root] = true
					}
				}
			}
		case *ast.SelectorExpr:
			if gp, ok := exprImplicitlyTakesAddr(info, x); ok && gp.root != nil {
				if !isPackageScopeVar(gp.root) && typeMayContainContainer(gp.root.Type()) {
					scope.escapedContainers[gp.root] = true
				}
				if len(gp.segs) == 0 {
					scope.addrTaken[gp.root] = true
					scope.addrTakenExact[gp.root] = true
				} else if isDirectValueStructPrefix(gp, len(gp.segs)) {
					scope.addrTaken[gp.root] = true
					if !containsGuardPath(scope.addrTakenFieldPaths[gp.root], gp) {
						scope.addrTakenFieldPaths[gp.root] = append(scope.addrTakenFieldPaths[gp.root], gp)
					}
				} else if isDirectValueArrayOrStructElemPath(gp) {
					scope.elemAliased[gp.root] = true
				}
			}
		case *ast.Ident:
			if st.ct != nil {
				if v, ok := info.ObjectOf(x).(*types.Var); ok {
					if st.inClosure || (!st.ct.callFunIdents[x] && !st.ct.assignLHSIdents[x]) {
						st.ct.varEscapes[v] = true
					}
					if st.inClosure && st.ownerLit != nil && !isPackageScopeVar(v) && typeMayContainContainer(v.Type()) && isCapturedVarForLit(v, st.ownerLit) {
						st.ct.litCapturedContainers[st.ownerLit] = append(st.ct.litCapturedContainers[st.ownerLit], v)
					}
				}
			}
		}
		return true
	})
}

func collectForInitLoopDefs(info *types.Info, init ast.Stmt) map[*types.Var]bool {
	assign, ok := init.(*ast.AssignStmt)
	if !ok || assign.Tok != token.DEFINE {
		return nil
	}
	var out map[*types.Var]bool
	for _, lhs := range assign.Lhs {
		if id, ok := unwrapParens(lhs).(*ast.Ident); ok && id.Name != "_" {
			if v, ok := info.Defs[id].(*types.Var); ok {
				if out == nil {
					out = make(map[*types.Var]bool)
				}
				out[v] = true
			}
		}
	}
	return out
}

func recordScopeWrite(
	scope *funcScopeInfo,
	v *types.Var,
	node ast.Node,
	pos token.Pos,
	inClosure bool,
	ownerLit *ast.FuncLit,
	loops []ast.Node,
	rangeLoop *ast.RangeStmt,
	selectClause *ast.CommClause,
	forPostLoop *ast.ForStmt,
	explicitNil bool,
) {
	var loopSet map[ast.Node]bool
	if len(loops) > 0 {
		loopSet = make(map[ast.Node]bool, len(loops))
		for _, l := range loops {
			loopSet[l] = true
		}
	}
	scope.writes[v] = append(scope.writes[v], varWrite{
		node:         node,
		pos:          pos,
		inClosure:    inClosure,
		ownerLit:     ownerLit,
		loops:        loopSet,
		rangeLoop:    rangeLoop,
		selectClause: selectClause,
		forPostLoop:  forPostLoop,
		explicitNil:  explicitNil,
	})
}

func isUnsupportedDeferNamedResult(ctx *fileGuardCtx, target guardPath, facts map[pathID]ptrFacts) bool {
	if ctx.deferEnclosingScope == nil || len(target.segs) > 0 || target.root == nil {
		return false
	}
	if _, isNamedResult := ctx.deferEnclosingScope.namedResults[target.root]; !isNamedResult {
		return false
	}
	if isProvenNonNil(facts[ctx.paths.intern(target)]) {
		return false
	}
	return ctx.deferEnclosingScope.hasResultReturn
}

// isVarFreshInLoop reports whether v gets a fresh per-iteration binding on
// every iteration of loop l:
//   - Always true (in every Go version regardless of FileVersions) when v is
//     declared inside l's body (`l.Body.Lbrace < v.Pos() < l.Body.Rbrace`).
//   - True when v is a loop-header `:=` variable of l and Go 1.22+ loop-var
//     semantics apply to the file (`s.go122LoopVar`).
func isVarFreshInLoop(v *types.Var, l ast.Node, s *funcScopeInfo) bool {
	if v == nil || l == nil {
		return false
	}
	var body *ast.BlockStmt
	switch loop := l.(type) {
	case *ast.ForStmt:
		body = loop.Body
	case *ast.RangeStmt:
		body = loop.Body
	}
	if body != nil && v.Pos() > body.Lbrace && v.Pos() < body.Rbrace {
		return true
	}
	return s != nil && s.go122LoopVar && s.loopHeaderDefVars[v] == l
}

// classifyFailedClosureCaptureWrites inspects reachable post-creation enclosing
// writes and qualifying closure writes to v when closure inheritance fails for
// lit (Policy [R-CLOSURE] / [R-DOWNGRADE]):
//   - hasExplicitNil is true if any reachable write assigns literal nil / (*T)(nil);
//   - hasNonNilWrite is true if any reachable write assigns a non-literal-nil value.
func classifyFailedClosureCaptureWrites(
	v *types.Var,
	lit *ast.FuncLit,
	activeLoops map[ast.Node]bool,
	scope *funcScopeInfo,
) (hasExplicitNil, hasNonNilWrite bool) {
	if scope == nil || v == nil || lit == nil {
		return false, false
	}
	// Direct synchronous IIFEs execute before any post-creation enclosing write.
	if _, isDirectSyncIIFE := scope.syncIIFEs[lit]; isDirectSyncIIFE {
		return false, false
	}
	isDirectSyncStored := scope.syncStoredLits[lit]
	isDirectDeferOnly := scope.deferOnlyLits[lit]
	curLit := lit
	var prevLit *ast.FuncLit
	allAncestorsSingleShot := true
	for s := scope; s != nil; s = s.parent {
		if prevLit != nil {
			_, isSyncIIFE := s.syncIIFEs[prevLit]
			allAncestorsSingleShot = allAncestorsSingleShot && isSyncIIFE && !s.isLitReachableFromSelf(v, prevLit)
		}
		if !s.go122LoopVar {
			if loopNode, ok := s.loopHeaderDefVars[v]; ok {
				if rs, isRange := loopNode.(*ast.RangeStmt); isRange && s.isRangeLoopReachableFromLit(v, curLit, rs, activeLoops) {
					hasNonNilWrite = true
				}
			}
		}
		for _, w := range s.writes[v] {
			if w.inClosure {
				if prevLit != nil && w.ownerLit == prevLit && allAncestorsSingleShot {
					continue
				}
				if s == scope && w.ownerLit != nil {
					if isDirectSyncStored && s.deferOnlyLits[w.ownerLit] {
						continue
					}
					if isDirectDeferOnly && w.ownerLit == lit {
						continue
					}
				}
				if w.explicitNil {
					hasExplicitNil = true
				} else {
					hasNonNilWrite = true
				}
				continue
			}
			if !s.isWriteReachableFromLit(v, curLit, w, activeLoops) {
				continue
			}
			if w.explicitNil {
				hasExplicitNil = true
			} else {
				hasNonNilWrite = true
			}
		}
		if s.lit == nil || !isCapturedVarForLit(v, s.lit) {
			break
		}
		prevLit = s.lit
		curLit = s.lit
	}
	return hasExplicitNil, hasNonNilWrite
}

func hasSyncIIFE(scope *funcScopeInfo, lit *ast.FuncLit) bool {
	if scope == nil || lit == nil {
		return false
	}
	_, ok := scope.syncIIFEs[lit]
	return ok
}

type funcLitParamArg struct {
	param *types.Var
	arg   ast.Expr
}

func isContainerVarReadOnlyInScope(scope *funcScopeInfo, v *types.Var) bool {
	if scope == nil || v == nil || isPackageScopeVar(v) {
		return false
	}
	for s := scope; s != nil; s = s.parent {
		if s.addrTaken[v] || s.elemAliased[v] || s.containerMutated[v] || s.nonClosureEscapedContainers[v] {
			return false
		}
	}
	return true
}

func isDirectFuncLitContainerArgReadOnly(info *types.Info, scope *funcScopeInfo, param *types.Var, arg ast.Expr) bool {
	if info == nil || scope == nil || param == nil || arg == nil {
		return false
	}
	if !isContainerVarReadOnlyInScope(scope, param) {
		return false
	}
	var checkExpr func(e ast.Expr) bool
	checkExpr = func(e ast.Expr) bool {
		if e == nil {
			return false
		}
		switch x := unwrapParens(e).(type) {
		case *ast.Ident:
			if isExplicitNilExpr(info, x) {
				return true
			}
			v, ok := info.ObjectOf(x).(*types.Var)
			return ok && isContainerVarReadOnlyInScope(scope, v)
		case *ast.CompositeLit:
			return true
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if extractCompositeLit(info, x.X) != nil {
					return true
				}
				return checkExpr(x.X)
			}
			return false
		case *ast.SliceExpr:
			return checkExpr(x.X)
		case *ast.SelectorExpr:
			gp, st := decomposePath(info, x)
			if st != pathOK || gp.root == nil || !isDirectValueStructPrefix(gp, len(gp.segs)) {
				return false
			}
			return isContainerVarReadOnlyInScope(scope, gp.root)
		case *ast.CallExpr:
			if tv, isT := info.Types[x.Fun]; isT && tv.IsType() && len(x.Args) == 1 {
				if isExplicitNilExpr(info, x.Args[0]) {
					return true
				}
				if arr, isArr := tv.Type.Underlying().(*types.Array); isArr && !typeMayContainSharedBackingContainer(arr.Elem()) {
					return true
				}
				return checkExpr(x.Args[0])
			}
			if bName, isB := resolveBuiltinCallName(info, x); isB {
				switch bName {
				case "make", "new":
					return true
				case "append":
					if len(x.Args) >= 1 {
						return checkExpr(x.Args[0])
					}
				}
			}
			return false
		}
		return false
	}
	return checkExpr(arg)
}

// canSeedDirectFuncLitContainerArg reports whether a direct FuncLit invocation
// parameter `param` bound to `arg` (`func(q){...}(arg)`, `go func(q){...}(arg)`,
// `defer func(q){...}(arg)`) inherits full call-site container state per
// Policy [R-CLOSURE]:
//   - Direct synchronous IIFEs inherit full container state unconditionally.
//   - Value arrays (`[N]E`) copy elements by value synchronously at the call
//     site and inherit full container state unconditionally.
//   - Non-IIFE slice, map, and array-pointer arguments inherit full container
//     state (stripping localFreshContainer / hasZeroedSpareCap) iff neither the
//     parameter nor any underlying argument backing container is mutated or
//     escaped outside read-only closure passing.
func canSeedDirectFuncLitContainerArg(
	info *types.Info,
	scope *funcScopeInfo,
	param *types.Var,
	arg ast.Expr,
	isSyncIIFE bool,
) (allowFull, isContainer bool) {
	if param == nil || param.Type() == nil || !isContainerType(param.Type()) {
		return false, false
	}
	if isSyncIIFE || isArrayType(param.Type()) {
		return true, true
	}
	return isDirectFuncLitContainerArgReadOnly(info, scope, param, arg), true
}

func directLitArgSkipsCallerContainerClear(
	info *types.Info,
	scope *funcScopeInfo,
	lit *ast.FuncLit,
	args []ast.Expr,
	argIdx int,
	arg ast.Expr,
	isSyncIIFE bool,
) bool {
	if isSyncIIFE {
		return true
	}
	if lit == nil || argIdx < 0 || argIdx >= len(args) {
		return false
	}
	for _, pb := range matchDirectFuncLitParamArgs(info, lit.Type, args) {
		if pb.arg == arg {
			allowFull, isCont := canSeedDirectFuncLitContainerArg(info, scope, pb.param, pb.arg, false)
			return isCont && allowFull
		}
	}
	return false
}

// matchDirectFuncLitParamArgs pairs each named non-variadic parameter of fnType
// with its corresponding call-site argument expression, skipping blank/unnamed
// parameters, variadic `...` parameters, and single-argument multi-return
// tuple forwarding calls (Policy [R-CLOSURE]).
func matchDirectFuncLitParamArgs(info *types.Info, fnType *ast.FuncType, args []ast.Expr) []funcLitParamArg {
	if info == nil || fnType == nil || fnType.Params == nil || len(args) == 0 {
		return nil
	}
	if len(args) == 1 {
		if _, isTuple := info.TypeOf(args[0]).(*types.Tuple); isTuple {
			return nil
		}
	}
	var out []funcLitParamArg
	argIdx := 0
	for _, field := range fnType.Params.List {
		if _, isEllipsis := field.Type.(*ast.Ellipsis); isEllipsis {
			break
		}
		if len(field.Names) == 0 {
			argIdx++
			continue
		}
		for _, name := range field.Names {
			if argIdx >= len(args) {
				return out
			}
			arg := args[argIdx]
			argIdx++
			if name == nil || name.Name == "_" {
				continue
			}
			v, ok := info.Defs[name].(*types.Var)
			if !ok {
				v, ok = info.ObjectOf(name).(*types.Var)
			}
			if ok && v != nil && v.Type() != nil {
				out = append(out, funcLitParamArg{param: v, arg: arg})
			}
		}
	}
	return out
}

// seedDirectFuncLitParamFacts initializes each parameter of a directly invoked
// FuncLit (`func(params){...}(args)`, `go func(params){...}(args)`,
// `defer func(params){...}(args)`) from its corresponding call-site argument
// under [R-COPY] (Policy [R-CLOSURE]).
func seedDirectFuncLitParamFacts(
	ctx *fileGuardCtx,
	lit *ast.FuncLit,
	args []ast.Expr,
	enclosingFacts map[pathID]ptrFacts,
	childFacts map[pathID]ptrFacts,
	isSyncIIFE bool,
) {
	if lit == nil || len(args) == 0 {
		return
	}
	info := ctx.pkg.TypesInfo
	bindings := matchDirectFuncLitParamArgs(info, lit.Type, args)
	if len(bindings) == 0 {
		return
	}
	canInheritVar := func(v *types.Var) bool {
		return v != nil && !isPackageScopeVar(v) && canInheritVarInClosure(v, lit, ctx.activeLoops, ctx.funcScope)
	}
	canInheritBarePath := func(id pathID) bool {
		gp := ctx.paths.get(id)
		return len(gp.segs) == 0 && canInheritVar(gp.root)
	}
	preBoolLinks := factsBoolNilLinks(ctx.paths, enclosingFacts)
	preKnownNonNil := knownNonNilFromFacts(ctx, enclosingFacts)
	preKnownNil := knownNilFromFacts(ctx, enclosingFacts)
	depthOK := func(gp guardPath) bool {
		return gp.depth <= maxTrackedPathDepth
	}
	for _, pb := range bindings {
		paramPath := bareVarPath(pb.param)
		paramID := ctx.paths.bareVar(pb.param)
		if isPtrOrMapType(pb.param.Type()) {
			argFact := evalAssignRHSFact(ctx, enclosingFacts, pb.arg)
			if isSyncIIFE {
				argFact.closureLits, argFact.addrTargets, argFact.methodRecvPaths = evalAssignRHSClosuresAndAddrs(ctx, enclosingFacts, pb.arg)
			}
			if !argFact.isEmpty() {
				childFacts[paramID] = argFact
			}
		} else if basic, isBasic := pb.param.Type().Underlying().(*types.Basic); isBasic && basic.Info()&types.IsBoolean != 0 {
			if link := extractBoolGuardLinkWithKnown(info, pb.arg, ctx.paths, preBoolLinks, depthOK, preKnownNonNil, preKnownNil); link != nil {
				if !isSyncIIFE {
					link = filterBoolGuardLink(ctx.paths, link, canInheritBarePath, canInheritVar)
				}
				if link != nil {
					pf := childFacts[paramID]
					pf.boolLink = link
					childFacts[paramID] = pf
				}
			}
		} else if isSyncIIFE {
			cl, addrs, methodRecvs := evalAssignRHSClosuresAndAddrs(ctx, enclosingFacts, pb.arg)
			if len(cl) > 0 || len(addrs) > 0 || len(methodRecvs) > 0 {
				pf := childFacts[paramID]
				pf.closureLits = cl
				pf.addrTargets = addrs
				pf.methodRecvPaths = methodRecvs
				childFacts[paramID] = pf
			}
		}

		if isSyncIIFE {
			if cl := extractCompositeLit(info, pb.arg); cl != nil {
				propagateCompositeLitElements(ctx, childFacts, enclosingFacts, paramPath, cl, nil)
			} else if st := newStructElemType(info, pb.arg); st != nil {
				markZeroStructFieldsNilEvidence(ctx, childFacts, paramPath, st)
			} else if elemType, ok := makeSliceZeroElemType(info, pb.arg); ok && typeContainsPtrOrMap(elemType) {
				pf := childFacts[paramID]
				pf.elemsZeroNilEvidence = true
				childFacts[paramID] = pf
			} else if srcBase, hasSrc := copySourceBasePath(info, pb.arg); hasSrc {
				if srcBase.depth <= maxTrackedPathDepth {
					srcZeroElems := enclosingFacts[ctx.paths.intern(srcBase)].elemsZeroNilEvidence
					if srcZeroElems {
						pf := childFacts[paramID]
						pf.elemsZeroNilEvidence = true
						childFacts[paramID] = pf
					}
					rebaseSubPathFacts(ctx, childFacts, enclosingFacts, paramPath, srcBase)
				}
			}
		}

		allowFullContainer, isContainerParam := canSeedDirectFuncLitContainerArg(info, ctx.funcScope, pb.param, pb.arg, isSyncIIFE)
		if isSyncIIFE || isContainerParam {
			enclEq := eqPartitionFromFacts(enclosingFacts)
			ci := evalContainerElemsExpr(factsContainerElemsEnv(ctx, enclosingFacts, enclEq), pb.arg, paramPath.typ)
			var sb []pathID
			if isSyncIIFE {
				sb = evalSliceBasesForRHS(info, ctx.paths, enclEq, sliceBasesFromFacts(enclosingFacts), pb.arg)
			}
			if allowFullContainer || isSyncIIFE {
				stripFreshAndSpareCap := !isSyncIIFE && !isArrayType(paramPath.typ)
				if stripFreshAndSpareCap {
					ci.localFreshContainer = false
					ci.hasZeroedSpareCap = false
				}
				if ci.allElemsHardNonNil || ci.allElemsSoftNonNil || ci.elemsZeroNilEvidence || ci.hasElemsWrittenNilEvidence() || ci.hasZeroedSpareCap || ci.knownLenPlusOne > 0 || ci.initConstIndices != 0 || ci.softInitConstIndices != 0 || ci.overwrittenConstIndices != 0 || ci.localFreshContainer || len(sb) > 0 {
					pf := childFacts[paramID]
					if ci.allElemsHardNonNil {
						pf.allElemsHardNonNil = true
						pf.allElemsSoftNonNil = false
					} else if ci.allElemsSoftNonNil {
						pf.allElemsSoftNonNil = true
					}
					if ci.elemsZeroNilEvidence {
						pf.elemsZeroNilEvidence = true
						pf.allElemsHardNonNil = false
						pf.allElemsSoftNonNil = false
					}
					if ci.elemsWrittenNilMask != 0 {
						pf.elemsWrittenNilMask = ci.elemsWrittenNilMask
					}
					if ci.elemsOverflowWrittenNil {
						pf.elemsOverflowWrittenNil = true
					}
					if ci.hasZeroedSpareCap {
						pf.hasZeroedSpareCap = true
					}
					if ci.localFreshContainer {
						pf.localFreshContainer = true
					}
					if ci.knownLenPlusOne > 0 {
						pf.knownLenPlusOne = ci.knownLenPlusOne
					}
					pf.initConstIndices = ci.initConstIndices
					pf.softInitConstIndices = ci.softInitConstIndices
					pf.overwrittenConstIndices = ci.overwrittenConstIndices
					if len(sb) > 0 {
						pf.sliceBases = removePathID(sb, paramID)
					}
					if n, hasN := constContainerLen(paramPath, pf.knownLenPlusOne); !hasN || n > maxWrittenNilMaskElems {
						pf.foldWrittenNilMaskToOverflow()
					}
					childFacts[paramID] = pf
				}
			} else {
				hasPostNil := hasPostCreationContainerNilWrite(pb.param, lit, ctx.activeLoops, ctx.funcScope)
				if !hasPostNil {
					for _, srcVar := range extractContainerBaseVars(info, pb.arg) {
						if hasPostCreationContainerNilWrite(srcVar, lit, ctx.activeLoops, ctx.funcScope) {
							hasPostNil = true
							break
						}
					}
				}
				if ci.elemsZeroNilEvidence || ci.hasElemsWrittenNilEvidence() || hasPostNil {
					pf := childFacts[paramID]
					pf.elemsZeroNilEvidence = ci.elemsZeroNilEvidence
					pf.elemsOverflowWrittenNil = ci.hasElemsWrittenNilEvidence() || hasPostNil
					childFacts[paramID] = pf
				}
			}
		}

		if src, srcOK := resolveEqCopyPath(info, pb.arg); srcOK &&
			isPtrOrMapType(paramPath.typ) == isPtrOrMapType(src.typ) &&
			isStructType(paramPath.typ) == isStructType(src.typ) &&
			isSliceType(paramPath.typ) == isSliceType(src.typ) &&
			src.depth <= maxTrackedPathDepth {
			if isSyncIIFE || (len(src.segs) == 0 && canInheritVar(src.root)) {
				srcID := ctx.paths.intern(src)
				preEq := eqPartitionFromFacts(childFacts)
				linkEqGroupWithOrigins(childFacts, []pathID{paramID, srcID}, map[pathID]pathID{
					paramID: srcID,
					srcID:   srcID,
				}, preEq)
			}
		}
	}
}

// seedClosureFacts computes the initial fact map for a nested FuncLit from its
// enclosing facts:
//   - Direct synchronous IIFEs inherit ALL active enclosing tracked-path facts
//     (depth 0..3, including compound paths and stable map lookups), companion
//     links, and the full active must-equal partition inline (Policy [R-CLOSURE]).
//   - Non-IIFE closures (`go`, `defer`, stored) inherit non-nil facts, companion
//     links, and must-equal pairs (a, b) where both a and b are captured bare
//     locals satisfying invariants 1..3, dropping compound-path and
//     non-inheritable pairs, and applying post-creation write nil-evidence
//     injection/downgrade when inheritance fails.
//   - Direct FuncLit invocations with arguments (`func(params){...}(args)`,
//     `go func(params){...}(args)`, `defer func(params){...}(args)`) bind each
//     parameter from its call-site argument under [R-COPY].
//
// applyClosureContainerInheritance transfers container state into a nested
// FuncLit's entry ptrFacts per Policy [R-COPY] "Closure capture":
//   - Direct IIFEs and read-only non-IIFE captures (canInheritContainer == true)
//     inherit ALL Phase-1a/1b/2a/2 container state.
//   - Mutated or escaped non-IIFE captures strip allElems*, knownLenPlusOne,
//     const-index masks, hasZeroedSpareCap, and localFreshContainer, apply the
//     Universal elemSlot -> elemOverflow fold, and preserve enclosing nil-evidence
//     (plus any reachable post-creation literal-nil / clear(slice) element write).
func applyClosureContainerInheritance(
	dst *ptrFacts,
	src ptrFacts,
	isContainer bool,
	canInheritContainer bool,
	hasPostNilElemWrite bool,
) {
	if !isContainer {
		return
	}
	if canInheritContainer {
		dst.allElemsHardNonNil = src.allElemsHardNonNil
		dst.allElemsSoftNonNil = src.allElemsSoftNonNil
		dst.elemsZeroNilEvidence = src.elemsZeroNilEvidence
		dst.elemsWrittenNilMask = src.elemsWrittenNilMask
		dst.elemsOverflowWrittenNil = src.elemsOverflowWrittenNil
		dst.hasZeroedSpareCap = src.hasZeroedSpareCap
		dst.localFreshContainer = src.localFreshContainer
		dst.zeroElemOverwritten = src.zeroElemOverwritten
		dst.knownLenPlusOne = src.knownLenPlusOne
		dst.initConstIndices = src.initConstIndices
		dst.softInitConstIndices = src.softInitConstIndices
		dst.overwrittenConstIndices = src.overwrittenConstIndices
		return
	}
	dst.elemsZeroNilEvidence = src.elemsZeroNilEvidence
	dst.elemsOverflowWrittenNil = src.hasElemsWrittenNilEvidence() || hasPostNilElemWrite
}

// hasPostCreationContainerNilWrite reports whether captured container v (or a
// derivedBacking alias) has a reachable post-creation literal-nil element write
// or slice clear(xs) relative to non-IIFE closure lit (Policy [R-CLOSURE]).
func hasPostCreationContainerNilWrite(
	v *types.Var,
	lit *ast.FuncLit,
	activeLoops map[ast.Node]bool,
	scope *funcScopeInfo,
) bool {
	if scope == nil || v == nil || lit == nil || hasSyncIIFE(scope, lit) {
		return false
	}
	isDirectSyncStored := scope.syncStoredLits[lit]
	isDirectDeferOnly := scope.deferOnlyLits[lit]
	curLit := lit
	var prevLit *ast.FuncLit
	allAncestorsSingleShot := true
	for s := scope; s != nil; s = s.parent {
		if prevLit != nil {
			_, isSyncIIFE := s.syncIIFEs[prevLit]
			allAncestorsSingleShot = allAncestorsSingleShot && isSyncIIFE && !s.isLitReachableFromSelf(v, prevLit)
		}
		for _, w := range s.containerNilWrites[v] {
			if w.inClosure {
				if prevLit != nil && w.ownerLit == prevLit && allAncestorsSingleShot {
					continue
				}
				if s == scope && w.ownerLit != nil {
					if isDirectSyncStored && s.deferOnlyLits[w.ownerLit] {
						continue
					}
					if isDirectDeferOnly && w.ownerLit == lit {
						continue
					}
				}
				return true
			}
			if s.isWriteReachableFromLit(v, curLit, w, activeLoops) {
				return true
			}
		}
		if s.lit == nil || !isCapturedVarForLit(v, s.lit) {
			break
		}
		prevLit = s.lit
		curLit = s.lit
	}
	return false
}

// canInheritContainerInClosure implements Policy [R-COPY] "Closure capture" /
// [R-CLOSURE] read-only captured container inheritance, shared by both forward
// (`seedClosureFacts`) and post-guard (`collectInheritableClosureWithArgs`).
func canInheritContainerInClosure(
	v *types.Var,
	lit *ast.FuncLit,
	activeLoops map[ast.Node]bool,
	scope *funcScopeInfo,
) bool {
	if scope == nil || v == nil || lit == nil || isPackageScopeVar(v) || !isContainerType(v.Type()) {
		return false
	}
	if hasSyncIIFE(scope, lit) {
		return true
	}
	if !canInheritVarInClosure(v, lit, activeLoops, scope) {
		return false
	}
	for s := scope; s != nil; s = s.parent {
		if len(s.writes[v]) > 0 || s.addrTaken[v] || s.elemAliased[v] || s.containerMutated[v] || s.nonClosureEscapedContainers[v] {
			return false
		}
		if s.lit == nil || !isCapturedVarForLit(v, s.lit) {
			break
		}
	}
	return true
}

func seedClosureFacts(
	ctx *fileGuardCtx,
	lit *ast.FuncLit,
	callArgs []ast.Expr,
	enclosingFacts map[pathID]ptrFacts,
	isSyncIIFE bool,
) map[pathID]ptrFacts {
	child := make(map[pathID]ptrFacts)
	if isSyncIIFE {
		for id, pf := range enclosingFacts {
			var childPF ptrFacts
			if isProvenNonNil(pf) {
				childPF = ptrFacts{
					inheritedNonNil: true,
					softNonNil:      !isHardProvenNonNil(pf),
					closureLits:     slices.Clone(pf.closureLits),
					addrTargets:     slices.Clone(pf.addrTargets),
					methodRecvPaths: slices.Clone(pf.methodRecvPaths),
					sliceBases:      slices.Clone(pf.sliceBases),
					eqAliases:       slices.Clone(pf.eqAliases),
					eqDiverged:      clonePeerDiverged(pf.eqDiverged),
					eqDemotion:      slices.Clone(pf.eqDemotion),
				}
			} else {
				childPF = ptrFacts{
					fromErrVar:       pf.fromErrVar,
					fromAsTypeOk:     pf.fromAsTypeOk,
					fromCommaOk:      pf.fromCommaOk,
					boolLink:         pf.boolLink,
					knownNil:         pf.knownNil,
					localNilEvidence: pf.localNilEvidence,
					closureLits:      slices.Clone(pf.closureLits),
					addrTargets:      slices.Clone(pf.addrTargets),
					methodRecvPaths:  slices.Clone(pf.methodRecvPaths),
					sliceBases:       slices.Clone(pf.sliceBases),
					eqAliases:        slices.Clone(pf.eqAliases),
					eqDiverged:       clonePeerDiverged(pf.eqDiverged),
					eqDemotion:       slices.Clone(pf.eqDemotion),
				}
			}
			applyClosureContainerInheritance(&childPF, pf, true, true, false)
			if !childPF.isEmpty() {
				child[id] = childPF
			}
		}
		seedDirectFuncLitParamFacts(ctx, lit, callArgs, enclosingFacts, child, true)
		seedNamedResultNilEvidence(ctx, lit.Type, child)
		return child
	}

	seenBareVars := make(map[*types.Var]bool)
	seenContainers := make(map[*types.Var]bool)
	canInheritVar := func(v *types.Var) bool {
		return v != nil && !isPackageScopeVar(v) && canInheritVarInClosure(v, lit, ctx.activeLoops, ctx.funcScope)
	}
	canInheritBarePath := func(id pathID) bool {
		gp := ctx.paths.get(id)
		return len(gp.segs) == 0 && canInheritVar(gp.root)
	}
	filterInheritableEq := func(peers []pathID, diverged []eqPeerDiverged, demotion []eqPeerDemotion) ([]pathID, []eqPeerDiverged, []eqPeerDemotion) {
		if len(peers) == 0 {
			return nil, nil, nil
		}
		var kept []pathID
		for _, peer := range peers {
			if canInheritBarePath(peer) {
				kept = append(kept, peer)
			}
		}
		if len(kept) == 0 {
			return nil, nil, nil
		}
		return kept, filterPeerDiverged(diverged, kept), filterPeerDemotion(demotion, kept)
	}
	for id, pf := range enclosingFacts {
		gp := ctx.paths.get(id)
		if gp.root == nil || isPackageScopeVar(gp.root) {
			continue
		}
		if len(gp.segs) == 0 {
			seenBareVars[gp.root] = true
			if isContainerType(gp.typ) {
				seenContainers[gp.root] = true
			}
		}
		canInheritTarget := len(gp.segs) == 0 && canInheritVarInClosure(gp.root, lit, ctx.activeLoops, ctx.funcScope)
		isContainer := isContainerType(gp.typ)
		canInheritContainer := len(gp.segs) == 0 && isContainer && canInheritContainerInClosure(gp.root, lit, ctx.activeLoops, ctx.funcScope)
		hasPostNilElemWrite := len(gp.segs) == 0 && isContainer && !canInheritContainer &&
			hasPostCreationContainerNilWrite(gp.root, lit, ctx.activeLoops, ctx.funcScope)

		var childPF ptrFacts
		// Non-IIFE closures inherit proven non-nil facts from enclosing guards/origins,
		// but do NOT inherit post-report dereference deduplication (pf.dereferenced-only)
		// matching internal/analyzer/closures.go:applyClosureEntrySeed.
		nonDerefProven := pf.nonNilOrigin != "" || pf.errGuarded || pf.errorsAsGuarded || pf.nilGuarded || pf.inheritedNonNil
		if nonDerefProven {
			if canInheritTarget {
				keptEq, keptDiv, keptDem := filterInheritableEq(pf.eqAliases, pf.eqDiverged, pf.eqDemotion)
				childPF = ptrFacts{
					inheritedNonNil: true,
					softNonNil:      !isHardProvenNonNil(pf),
					closureLits:     slices.Clone(pf.closureLits),
					addrTargets:     slices.Clone(pf.addrTargets),
					methodRecvPaths: slices.Clone(pf.methodRecvPaths),
					eqAliases:       keptEq,
					eqDiverged:      keptDiv,
					eqDemotion:      keptDem,
				}
			} else if len(gp.segs) == 0 {
				if hasExplicitNil, _ := classifyFailedClosureCaptureWrites(gp.root, lit, ctx.activeLoops, ctx.funcScope); hasExplicitNil {
					childPF.localNilEvidence = true
				}
			}
			applyClosureContainerInheritance(&childPF, pf, isContainer, canInheritContainer, hasPostNilElemWrite)
			if !childPF.isEmpty() {
				child[id] = childPF
			}
			continue
		}
		if canInheritTarget {
			childPF.knownNil = pf.knownNil
			childPF.localNilEvidence = pf.localNilEvidence
			childPF.closureLits = slices.Clone(pf.closureLits)
			childPF.addrTargets = slices.Clone(pf.addrTargets)
			childPF.methodRecvPaths = slices.Clone(pf.methodRecvPaths)
			childPF.eqAliases, childPF.eqDiverged, childPF.eqDemotion = filterInheritableEq(pf.eqAliases, pf.eqDiverged, pf.eqDemotion)
			if canInheritVar(pf.fromErrVar) {
				childPF.fromErrVar = pf.fromErrVar
			}
			if canInheritVar(pf.fromAsTypeOk) {
				childPF.fromAsTypeOk = pf.fromAsTypeOk
			}
			if canInheritVar(pf.fromCommaOk) {
				childPF.fromCommaOk = pf.fromCommaOk
			}
			if pf.boolLink != nil {
				childPF.boolLink = filterBoolGuardLink(ctx.paths, pf.boolLink, canInheritBarePath, canInheritVar)
			}
		} else if len(gp.segs) == 0 {
			hasExplicitNil, hasNonNilWrite := classifyFailedClosureCaptureWrites(gp.root, lit, ctx.activeLoops, ctx.funcScope)
			switch {
			case hasExplicitNil:
				childPF.localNilEvidence = true
			case hasNonNilWrite:
				childPF.localNilEvidence = false
			default:
				childPF.localNilEvidence = pf.localNilEvidence
			}
		} else if pf.localNilEvidence {
			childPF.localNilEvidence = true
		}
		applyClosureContainerInheritance(&childPF, pf, isContainer, canInheritContainer, hasPostNilElemWrite)
		if !childPF.isEmpty() {
			child[id] = childPF
		}
	}
	// Also inject localNilEvidence for captured variables absent from
	// enclosingFacts (e.g., unexported params) that have a reachable
	// post-creation literal-nil write or container nil-element / clear write.
	for s := ctx.funcScope; s != nil; s = s.parent {
		for v := range s.writes {
			if seenBareVars[v] || v == nil || isPackageScopeVar(v) || !isPtrOrMapType(v.Type()) || !isCapturedVarForLit(v, lit) {
				continue
			}
			seenBareVars[v] = true
			if canInheritVarInClosure(v, lit, ctx.activeLoops, ctx.funcScope) {
				continue
			}
			if hasExplicitNil, _ := classifyFailedClosureCaptureWrites(v, lit, ctx.activeLoops, ctx.funcScope); hasExplicitNil {
				id := ctx.paths.bareVar(v)
				pf := child[id]
				pf.localNilEvidence = true
				child[id] = pf
			}
		}
		for v := range s.containerNilWrites {
			if seenContainers[v] || v == nil || isPackageScopeVar(v) || !isContainerType(v.Type()) || !isCapturedVarForLit(v, lit) {
				continue
			}
			seenContainers[v] = true
			if canInheritContainerInClosure(v, lit, ctx.activeLoops, ctx.funcScope) {
				continue
			}
			if hasPostCreationContainerNilWrite(v, lit, ctx.activeLoops, ctx.funcScope) {
				id := ctx.paths.bareVar(v)
				pf := child[id]
				pf.elemsOverflowWrittenNil = true
				child[id] = pf
			}
		}
	}
	seedPkgNilEvidenceVars(ctx, child)
	seedDirectFuncLitParamFacts(ctx, lit, callArgs, enclosingFacts, child, false)
	seedNamedResultNilEvidence(ctx, lit.Type, child)
	return child
}

func seedNamedResultNilEvidence(ctx *fileGuardCtx, fnType *ast.FuncType, facts map[pathID]ptrFacts) {
	namedResults, _ := collectNamedResultVars(ctx.pkg.TypesInfo, fnType)
	for nr := range namedResults {
		if isPtrOrMapType(nr.Type()) {
			facts[ctx.paths.bareVar(nr)] = ptrFacts{localNilEvidence: true, knownNil: true}
		}
	}
}

func canInheritVarInClosure(
	v *types.Var,
	lit *ast.FuncLit,
	activeLoops map[ast.Node]bool,
	scope *funcScopeInfo,
) bool {
	if scope == nil || v == nil || lit == nil {
		return false
	}
	// Policy [R-CLOSURE]: direct synchronous IIFEs execute inline at their
	// call site and inherit all active call-site facts.
	if _, isDirectSyncIIFE := scope.syncIIFEs[lit]; isDirectSyncIIFE {
		return true
	}
	isDirectSyncStored := scope.syncStoredLits[lit]
	isDirectDeferOnly := scope.deferOnlyLits[lit]
	curLit := lit
	var prevLit *ast.FuncLit
	allAncestorsSingleShot := true
	for s := scope; s != nil; s = s.parent {
		if s.addrTaken[v] {
			return false
		}
		if prevLit != nil {
			_, isSyncIIFE := s.syncIIFEs[prevLit]
			allAncestorsSingleShot = allAncestorsSingleShot && isSyncIIFE && !s.isLitReachableFromSelf(v, prevLit)
		}
		if !s.go122LoopVar {
			if loopNode, ok := s.loopHeaderDefVars[v]; ok {
				if rs, isRange := loopNode.(*ast.RangeStmt); isRange && s.isRangeLoopReachableFromLit(v, curLit, rs, activeLoops) {
					return false
				}
			}
		}
		for _, w := range s.writes[v] {
			if w.inClosure {
				if prevLit != nil && w.ownerLit == prevLit && allAncestorsSingleShot {
					continue
				}
				// Policy §4 invariant 2: a defer-only closure write does NOT
				// disqualify a non-escaping synchronously invoked stored closure
				// in the same scope, and same-defer self-writes to a named result
				// do not disqualify that defer's entry state.
				if s == scope && w.ownerLit != nil {
					if isDirectSyncStored && s.deferOnlyLits[w.ownerLit] {
						continue
					}
					if isDirectDeferOnly && w.ownerLit == lit && !s.hasResultReturn {
						if _, isNR := s.namedResults[v]; isNR {
							continue
						}
					}
				}
				return false
			}
			if s.isWriteReachableFromLit(v, curLit, w, activeLoops) {
				return false
			}
		}
		if s.lit == nil || !isCapturedVarForLit(v, s.lit) {
			break
		}
		prevLit = s.lit
		curLit = s.lit
	}
	return true
}

func blockExitsEarly(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil {
		return false
	}
	return stmtListExitsEarly(info, body.List)
}

func isTerminatingCall(info *types.Info, expr ast.Expr) bool {
	if isPanicCall(info, expr) {
		return true
	}
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	switch fn.Pkg().Path() {
	case "os":
		return fn.Name() == "Exit"
	case "runtime":
		return fn.Name() == "Goexit"
	case "log":
		return logExitFuncs[fn.Name()]
	case "testing":
		return testingExitMethods[fn.Name()]
	default:
		return false
	}
}
