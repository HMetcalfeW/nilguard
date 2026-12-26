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

	"golang.org/x/tools/go/packages"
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
)

// ptrFacts records dominating safety facts (must-facts), local nil-evidence
// (may-fact), and accumulated dereference depth tracked for a pointer or map
// path within a function body.
type ptrFacts struct {
	nonNilOrigin     string
	fromErrVar       *types.Var
	fromAsTypeOk     *types.Var
	fromCommaOk      *types.Var
	errGuarded       bool
	errorsAsGuarded  bool
	nilGuarded       bool
	inheritedNonNil  bool
	dereferenced     bool
	localNilEvidence bool
	originExported   bool
	accumulatedDepth int
}

func isProvenNonNil(pf ptrFacts) bool {
	return pf.nonNilOrigin != "" ||
		pf.errGuarded ||
		pf.errorsAsGuarded ||
		pf.nilGuarded ||
		pf.inheritedNonNil ||
		pf.dereferenced
}

func joinDepthAndOrigin(a, b ptrFacts) (int, bool) {
	switch {
	case a.originExported && b.originExported:
		return min(a.accumulatedDepth, b.accumulatedDepth), true
	case a.originExported:
		return a.accumulatedDepth, true
	case b.originExported:
		return b.accumulatedDepth, true
	default:
		return min(a.accumulatedDepth, b.accumulatedDepth), false
	}
}

func joinFacts(a, b map[pathID]ptrFacts) map[pathID]ptrFacts {
	out := make(map[pathID]ptrFacts)
	for id, pa := range a {
		if joined := joinPtrFacts(pa, b[id]); joined != (ptrFacts{}) {
			out[id] = joined
		}
	}
	for id, pb := range b {
		if _, seen := a[id]; seen {
			continue
		}
		if joined := joinPtrFacts(ptrFacts{}, pb); joined != (ptrFacts{}) {
			out[id] = joined
		}
	}
	return out
}

func joinPtrFacts(a, b ptrFacts) ptrFacts {
	joinedDepth, joinedExported := joinDepthAndOrigin(a, b)
	aNonNil := isProvenNonNil(a)
	bNonNil := isProvenNonNil(b)
	if aNonNil && bNonNil {
		out := ptrFacts{
			dereferenced:     a.dereferenced && b.dereferenced,
			originExported:   joinedExported,
			accumulatedDepth: joinedDepth,
		}
		switch {
		case a.nonNilOrigin != "" && b.nonNilOrigin != "":
			if a.nonNilOrigin == b.nonNilOrigin {
				out.nonNilOrigin = a.nonNilOrigin
			} else {
				out.nonNilOrigin = "non-nil on all branches"
			}
		case a.errGuarded && b.errGuarded:
			out.errGuarded = true
		case a.errorsAsGuarded && b.errorsAsGuarded:
			out.errorsAsGuarded = true
		case a.inheritedNonNil && b.inheritedNonNil:
			out.inheritedNonNil = true
		case out.dereferenced:
			// Already proven by dereferenced on all paths.
		default:
			out.nilGuarded = true
		}
		return out
	}

	out := ptrFacts{
		originExported:   joinedExported,
		accumulatedDepth: joinedDepth,
	}
	if a.fromErrVar != nil && (b.fromErrVar == a.fromErrVar || bNonNil) {
		out.fromErrVar = a.fromErrVar
	} else if b.fromErrVar != nil && aNonNil {
		out.fromErrVar = b.fromErrVar
	}

	if a.fromAsTypeOk != nil && (b.fromAsTypeOk == a.fromAsTypeOk || bNonNil) {
		out.fromAsTypeOk = a.fromAsTypeOk
	} else if b.fromAsTypeOk != nil && aNonNil {
		out.fromAsTypeOk = b.fromAsTypeOk
	}

	aNoNilEv := aNonNil || !a.localNilEvidence
	bNoNilEv := bNonNil || !b.localNilEvidence
	if a.fromCommaOk != nil && (b.fromCommaOk == a.fromCommaOk || bNoNilEv) {
		out.fromCommaOk = a.fromCommaOk
	} else if b.fromCommaOk != nil && aNoNilEv {
		out.fromCommaOk = b.fromCommaOk
	}

	out.localNilEvidence = (!aNonNil && a.localNilEvidence) || (!bNonNil && b.localNilEvidence)
	return out
}

func seedExportedParamOrigins(ctx *fileGuardCtx, fn *ast.FuncDecl, facts map[pathID]ptrFacts) {
	if fn == nil || fn.Name == nil || !ast.IsExported(fn.Name.Name) {
		return
	}
	info := ctx.pkg.TypesInfo
	seedFieldList := func(fl *ast.FieldList) {
		if fl == nil {
			return
		}
		for _, field := range fl.List {
			for _, name := range field.Names {
				if name == nil || name.Name == "_" {
					continue
				}
				if v, ok := info.ObjectOf(name).(*types.Var); ok && v.Type() != nil {
					facts[ctx.paths.bareVar(v)] = ptrFacts{originExported: true}
				}
			}
		}
	}
	seedFieldList(fn.Recv)
	if fn.Type != nil {
		seedFieldList(fn.Type.Params)
	}
}

func pathOriginExported(ctx *fileGuardCtx, gp guardPath, facts map[pathID]ptrFacts) bool {
	if gp.root == nil {
		return false
	}
	for _, pref := range gp.prefixPaths() {
		if pref.depth > maxTrackedPathDepth {
			break
		}
		if facts[ctx.paths.intern(pref)].originExported {
			return true
		}
	}
	return false
}

// effectivePathDepth computes the accumulated pointer/map hop depth of gp,
// incorporating accumulatedDepth stored on gp's root or any tracked prefix.
func effectivePathDepth(ctx *fileGuardCtx, gp guardPath, facts map[pathID]ptrFacts) int {
	if gp.root == nil {
		return gp.depth
	}
	best := gp.depth
	for _, pref := range gp.prefixPaths() {
		if pref.depth > maxTrackedPathDepth {
			break
		}
		if d := facts[ctx.paths.intern(pref)].accumulatedDepth; d > 0 {
			eff := d + (gp.depth - pref.depth)
			if eff > best {
				best = eff
			}
		}
	}
	return best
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
				if !ok {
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
	if facts[ctx.paths.intern(base)].localNilEvidence || facts[ctx.paths.intern(target)].localNilEvidence {
		return ""
	}
	return "trusted type (*net/http.Request).URL"
}

func isPathGuaranteedSafe(ctx *fileGuardCtx, gp guardPath, facts map[pathID]ptrFacts) bool {
	pf := facts[ctx.paths.intern(gp)]
	if isProvenNonNil(pf) {
		return true
	}
	if !pf.localNilEvidence && !gp.isMapLookup() && trustedTypeReason(gp.typ, ctx.trustedTypes) != "" {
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

func classifyGuardIneligibility(
	ctx *fileGuardCtx,
	target guardPath,
	facts map[pathID]ptrFacts,
	trailing []ast.Stmt,
	postUses []guardUseLoc,
) string {
	info := ctx.pkg.TypesInfo
	pf := facts[ctx.paths.intern(target)]
	if !pf.localNilEvidence && !target.isMapLookup() {
		if reason := trustedTypeReason(target.typ, ctx.trustedTypes); reason != "" {
			return reason
		}
	}
	if !isProvenNonNil(pf) {
		if reason := trustedPathReason(ctx, target, facts); reason != "" {
			return reason
		}
	}
	if target.depth == 0 {
		if origin, ok := ctx.pkgNonNilVars[target.root]; ok {
			return "non-nil package var initialized with " + origin
		}
	}
	if pf.nonNilOrigin != "" {
		return "non-nil origin: " + pf.nonNilOrigin
	}
	if pf.errGuarded {
		return "pointer from error-checked (T, error) call"
	}
	if pf.errorsAsGuarded {
		return "errors.As/errors.AsType target on true branch"
	}
	if pf.inheritedNonNil {
		return "inherited non-nil from enclosing scope"
	}
	if pf.nilGuarded {
		return "already guarded by dominating nil check"
	}
	if pf.dereferenced {
		return "already dereferenced before guard"
	}
	if masked := firstMaskingOuterPrefix(ctx, target, facts, postUses); masked != "" {
		return "outer pointer prefix " + masked + " is unguarded"
	}
	if !ctx.disableNoLint && isGuardSuppressedByNoLint(ctx, postUses) {
		return "suppressed by nolint"
	}
	return postGuardIneligibleReason(info, trailing, target, postUses)
}

// firstMaskingOuterPrefix reports an unguarded outer pointer prefix masking
// target only when ZERO unmasked, non-suppressed post-guard uses of target
// remain after accounting for intervening prefix dereferences and guards.
func firstMaskingOuterPrefix(
	ctx *fileGuardCtx,
	target guardPath,
	facts map[pathID]ptrFacts,
	postUses []guardUseLoc,
) string {
	prefixes := target.strictPointerPrefixes()
	if len(prefixes) == 0 {
		return ""
	}
	firstUnsafe := ""
	for _, pref := range prefixes {
		if !isPathGuaranteedSafe(ctx, pref, facts) {
			firstUnsafe = pref.display
			break
		}
	}
	if firstUnsafe == "" {
		return ""
	}
	for _, u := range postUses {
		if u.masked {
			continue
		}
		if !ctx.disableNoLint && ctx.noLint != nil && ctx.noLint.hasLine(u.pos) {
			continue
		}
		return ""
	}
	return firstUnsafe
}

func isGuardSuppressedByNoLint(ctx *fileGuardCtx, postUses []guardUseLoc) bool {
	if ctx.funcSuppressed {
		return true
	}
	if len(postUses) == 0 || ctx.noLint == nil {
		return false
	}
	for _, u := range postUses {
		if !ctx.noLint.hasLine(u.pos) {
			return false
		}
	}
	return true
}

func postGuardIneligibleReason(info *types.Info, trailing []ast.Stmt, target guardPath, postUses []guardUseLoc) string {
	for _, stmt := range trailing {
		if isDominatingEarlyNilGuard(info, stmt, target) {
			return "redundant before subsequent nil check"
		}
		if origin, reassigned := stmtReassignsPath(info, stmt, target); reassigned {
			if origin != "" {
				return "reassigned to " + origin + " before dereference"
			}
			return "reassigned before dereference"
		}
		if len(postUses) > 0 && stmtHasUnprotectedUse(info, stmt, target) {
			return ""
		}
	}
	return "subsequent dereference independently nil-guarded"
}

func isDominatingEarlyNilGuard(info *types.Info, stmt ast.Stmt, target guardPath) bool {
	ifStmt, ok := stmt.(*ast.IfStmt)
	if !ok || ifStmt.Init != nil || ifStmt.Else != nil {
		return false
	}
	return blockExitsEarly(info, ifStmt.Body) &&
		condImpliesPathNilState(info, ifStmt.Cond, target, false, true) &&
		!nodeHasUnprotectedUse(info, ifStmt.Cond, target)
}

// stmtReassignsPath reports whether stmt unconditionally reassigns target (or
// any prefix / index variable of target) without first dereferencing/writing
// target in RHS or non-target LHS expressions.
func stmtReassignsPath(info *types.Info, stmt ast.Stmt, target guardPath) (origin string, reassigned bool) {
	if inc, ok := stmt.(*ast.IncDecStmt); ok {
		if lhsInvalidatesPath(info, inc.X, target) {
			return "", true
		}
		return "", false
	}
	assign, ok := stmt.(*ast.AssignStmt)
	if !ok {
		return "", false
	}
	for _, rhs := range assign.Rhs {
		if nodeHasUnprotectedUse(info, rhs, target) {
			return "", false
		}
	}
	for _, lhs := range assign.Lhs {
		if target.isMap {
			if idx, isIdx := unwrapParens(lhs).(*ast.IndexExpr); isIdx && exprMatchesPath(info, idx.X, target) {
				return "", false
			}
		}
		if _, isID := unwrapParens(lhs).(*ast.Ident); !isID && !exprMatchesPath(info, lhs, target) {
			if nodeHasUnprotectedUse(info, lhs, target) {
				return "", false
			}
		}
	}
	isDirectAssign := assign.Tok == token.ASSIGN || assign.Tok == token.DEFINE
	for i, lhs := range assign.Lhs {
		if lhsInvalidatesPath(info, lhs, target) {
			if isDirectAssign && exprMatchesPath(info, lhs, target) && len(assign.Lhs) == len(assign.Rhs) {
				return guaranteedNonNilOrigin(info, assign.Rhs[i]), true
			}
			return "", true
		}
	}
	return "", false
}

func lhsInvalidatesPath(info *types.Info, lhs ast.Expr, target guardPath) bool {
	if exprMatchesPath(info, lhs, target) {
		return true
	}
	switch ul := unwrapParens(lhs).(type) {
	case *ast.Ident:
		if ul.Name != "_" {
			if v, ok := info.ObjectOf(ul).(*types.Var); ok {
				if v == target.root || target.usesIndexVar(v) {
					return true
				}
			}
		}
	case *ast.SelectorExpr:
		if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
			if fld, ok := sel.Obj().(*types.Var); ok && target.usesIndexField(fld) {
				if lp, st := decomposePath(info, ul); st == pathOK && isDirectValueStructPrefix(lp, len(lp.segs)) {
					if target.usesIndexVar(lp.root) {
						return true
					}
					for _, seg := range target.segs {
						if seg.kind == segIndexPath && seg.indexVar != nil && slices.Contains(seg.indexFields, fld) {
							if _, isStruct := seg.indexVar.Type().Underlying().(*types.Struct); !isStruct {
								return true
							}
						}
					}
					return false
				}
				return true
			}
		}
	}
	if lp, st := decomposePath(info, lhs); st == pathOK && target.hasPrefix(lp) {
		return true
	}
	return false
}

type postUseCollector struct {
	ctx      *fileGuardCtx
	target   guardPath
	prefixes []guardPath
	out      []guardUseLoc
}

// collectPostGuardUses collects the frontier of unprotected dereferences or
// nil-map writes of target across trailing statements, tracking outer-prefix
// safety across intervening dereferences and guards and stopping after the
// first unconditional unmasked propagating dereference.
func collectPostGuardUses(
	ctx *fileGuardCtx,
	trailing []ast.Stmt,
	target guardPath,
	facts map[pathID]ptrFacts,
) []guardUseLoc {
	prefixes := target.strictPointerPrefixes()
	prefixSafe := make([]bool, len(prefixes))
	for i, pref := range prefixes {
		prefixSafe[i] = isPathGuaranteedSafe(ctx, pref, facts)
	}
	c := &postUseCollector{
		ctx:      ctx,
		target:   target,
		prefixes: prefixes,
	}
	c.collectStmtList(trailing, true, prefixSafe)
	return c.out
}

func firstUnsafePrefixIdx(safe []bool) int {
	for i, ok := range safe {
		if !ok {
			return i
		}
	}
	return -1
}

func (c *postUseCollector) tryAdvancePrefix(path guardPath, prefixSafe []bool) bool {
	unsafeIdx := firstUnsafePrefixIdx(prefixSafe)
	if unsafeIdx < 0 {
		return false
	}
	if c.prefixes[unsafeIdx].equal(path) {
		prefixSafe[unsafeIdx] = true
		return true
	}
	return false
}

func (c *postUseCollector) applyPrefixCondNonNil(info *types.Info, cond ast.Expr, condTrue bool, prefixSafe []bool) {
	for i, pref := range c.prefixes {
		if !prefixSafe[i] && condImpliesPathNilState(info, cond, pref, condTrue, true) {
			prefixSafe[i] = true
		}
	}
}

func (c *postUseCollector) invalidateMutatedPrefixes(info *types.Info, node ast.Node, prefixSafe []bool) {
	if node == nil || len(c.prefixes) == 0 {
		return
	}
	for i, pref := range c.prefixes {
		if prefixSafe[i] && nodeMayMutatePath(info, c.ctx.funcScope, node, pref) {
			prefixSafe[i] = false
		}
	}
}

func (c *postUseCollector) collectStmtList(stmts []ast.Stmt, dominates bool, prefixSafe []bool) bool {
	info := c.ctx.pkg.TypesInfo
	for _, stmt := range stmts {
		if isDominatingEarlyNilGuard(info, stmt, c.target) {
			return true
		}
		if _, reassigned := stmtReassignsPath(info, stmt, c.target); reassigned {
			return true
		}
		if c.collectStmt(stmt, dominates, prefixSafe) {
			return true
		}
	}
	return false
}

func (c *postUseCollector) collectStmt(stmt ast.Stmt, dominates bool, prefixSafe []bool) bool {
	if stmt == nil {
		return false
	}
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return c.collectStmtList(s.List, dominates, prefixSafe)
	case *ast.IfStmt, *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt, *ast.LabeledStmt:
		return c.collectControlFlowStmt(s, dominates, prefixSafe)
	default:
		return c.collectSimpleStmt(s, dominates, prefixSafe)
	}
}

func (c *postUseCollector) collectControlFlowStmt(stmt ast.Stmt, dominates bool, prefixSafe []bool) bool {
	info := c.ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.IfStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, prefixSafe) {
			return true
		}
		if c.collectExpr(s.Cond, true, dominates, prefixSafe) {
			return true
		}
		thenSafe := slices.Clone(prefixSafe)
		c.applyPrefixCondNonNil(info, s.Cond, true, thenSafe)
		thenStopped := false
		if !condImpliesPathNilState(info, s.Cond, c.target, true, true) && s.Body != nil {
			thenStopped = c.collectStmtList(s.Body.List, false, thenSafe)
		}
		elseSafe := slices.Clone(prefixSafe)
		c.applyPrefixCondNonNil(info, s.Cond, false, elseSafe)
		elseStopped := false
		if !condImpliesPathNilState(info, s.Cond, c.target, false, true) && s.Else != nil {
			elseStopped = c.collectStmt(s.Else, false, elseSafe)
		}
		thenExits := blockExitsEarly(info, s.Body)
		elseExits := s.Else != nil && stmtExitsEarly(info, s.Else)
		if !thenExits {
			c.invalidateMutatedPrefixes(info, s.Body, thenSafe)
		}
		if !elseExits {
			c.invalidateMutatedPrefixes(info, s.Else, elseSafe)
		}
		switch {
		case thenExits && !elseExits:
			copy(prefixSafe, elseSafe)
		case elseExits && !thenExits:
			copy(prefixSafe, thenSafe)
		case !thenExits && !elseExits:
			for i := range prefixSafe {
				prefixSafe[i] = thenSafe[i] && elseSafe[i]
			}
		}
		return s.Else != nil && thenStopped && elseStopped

	case *ast.ForStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, prefixSafe) {
			return true
		}
		if c.collectExpr(s.Cond, true, dominates, prefixSafe) {
			return true
		}
		if !condImpliesPathNilState(info, s.Cond, c.target, true, true) {
			bodySafe := slices.Clone(prefixSafe)
			c.applyPrefixCondNonNil(info, s.Cond, true, bodySafe)
			if s.Body != nil {
				c.collectStmtList(s.Body.List, false, bodySafe)
			}
			if s.Post != nil {
				c.collectStmt(s.Post, false, bodySafe)
			}
		}
		c.invalidateMutatedPrefixes(info, s.Body, prefixSafe)
		c.invalidateMutatedPrefixes(info, s.Post, prefixSafe)
		return false

	case *ast.RangeStmt:
		if !isUnevaluatedRangeExpr(info, s) {
			if c.collectExpr(s.X, true, dominates, prefixSafe) {
				return true
			}
			if !c.target.isMap && isPanickingArrayRange(info, s, c.target) {
				if c.recordTargetUse(s.Pos(), s.X.Pos(), true, true, dominates, prefixSafe) {
					return true
				}
			} else if gp, st := resolveGuardPath(info, s.X); st == pathOK && !gp.isMap && isPanickingArrayRange(info, s, gp) {
				if !c.ctx.isPosNoLintSuppressed(s.Pos()) && !c.ctx.isPosNoLintSuppressed(s.X.Pos()) {
					c.tryAdvancePrefix(gp, prefixSafe)
				}
			}
		}
		bodySafe := slices.Clone(prefixSafe)
		if c.collectExpr(s.Key, true, false, bodySafe) {
			return true
		}
		if s.Body != nil {
			c.collectStmtList(s.Body.List, false, bodySafe)
		}
		c.invalidateMutatedPrefixes(info, s, prefixSafe)
		return false

	case *ast.SwitchStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, prefixSafe) {
			return true
		}
		if c.collectExpr(s.Tag, true, dominates, prefixSafe) {
			return true
		}
		if s.Body != nil {
			c.collectSwitchClauses(s.Tag, s.Body.List, prefixSafe)
			if switchGuaranteesNonNilAfter(info, s, c.target) {
				return true
			}
			c.invalidateMutatedPrefixes(info, s.Body, prefixSafe)
		}
		return false

	case *ast.TypeSwitchStmt:
		if s.Init != nil && c.collectStmt(s.Init, dominates, prefixSafe) {
			return true
		}
		if s.Assign != nil && c.collectStmt(s.Assign, dominates, prefixSafe) {
			return true
		}
		if s.Body != nil {
			for _, item := range s.Body.List {
				if cc, ok := item.(*ast.CaseClause); ok {
					c.collectStmtList(cc.Body, false, slices.Clone(prefixSafe))
				}
			}
			c.invalidateMutatedPrefixes(info, s.Body, prefixSafe)
		}
		return false

	case *ast.SelectStmt:
		if s.Body != nil {
			for _, item := range s.Body.List {
				if cc, ok := item.(*ast.CommClause); ok {
					commSafe := slices.Clone(prefixSafe)
					if cc.Comm != nil {
						c.collectStmt(cc.Comm, false, commSafe)
					}
					c.collectStmtList(cc.Body, false, commSafe)
				}
			}
			c.invalidateMutatedPrefixes(info, s.Body, prefixSafe)
		}
		return false

	case *ast.LabeledStmt:
		labelDominates := dominates && c.ctx.funcScope != nil && !c.ctx.funcScope.hasGoto
		return c.collectStmt(s.Stmt, labelDominates, prefixSafe)
	}
	return false
}

func (c *postUseCollector) collectSwitchClauses(tag ast.Expr, stmts []ast.Stmt, basePrefixSafe []bool) {
	info := c.ctx.pkg.TypesInfo
	allNonDefaultNonNil := switchNonDefaultImpliesNonNil(info, tag, stmts, c.target)
	allNonDefaultPrefixSafe := slices.Clone(basePrefixSafe)
	for _, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok || len(cc.List) == 0 {
			continue
		}
		for _, expr := range cc.List {
			c.applyPrefixCondNonNil(info, switchCaseCondExpr(tag, expr), false, allNonDefaultPrefixSafe)
		}
	}

	remainingNonNil := false
	remainingPrefixSafe := slices.Clone(basePrefixSafe)
	prevFallsThrough := false
	prevBodyNonNil := false
	var prevPrefixSafe []bool

	for _, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}

		var entryNonNil bool
		var casePrefixSafe []bool
		if len(cc.List) == 0 {
			entryNonNil = allNonDefaultNonNil
			casePrefixSafe = slices.Clone(allNonDefaultPrefixSafe)
		} else {
			caseExprNonNil := remainingNonNil
			casePrefixSafe = slices.Clone(remainingPrefixSafe)
			allMatchNonNil := true
			for _, expr := range cc.List {
				if !caseExprNonNil {
					c.collectExpr(expr, false, false, casePrefixSafe)
				}
				cond := switchCaseCondExpr(tag, expr)
				if !condImpliesPathNilState(info, cond, c.target, true, true) {
					allMatchNonNil = false
				}
				if condImpliesPathNilState(info, cond, c.target, false, true) {
					caseExprNonNil = true
				}
				c.applyPrefixCondNonNil(info, cond, false, remainingPrefixSafe)
			}
			if len(cc.List) == 1 {
				c.applyPrefixCondNonNil(info, switchCaseCondExpr(tag, cc.List[0]), true, casePrefixSafe)
			}
			entryNonNil = remainingNonNil || allMatchNonNil
			remainingNonNil = caseExprNonNil
		}

		bodyNonNil := entryNonNil
		if prevFallsThrough {
			bodyNonNil = entryNonNil && prevBodyNonNil
			for i := range casePrefixSafe {
				casePrefixSafe[i] = casePrefixSafe[i] && prevPrefixSafe[i]
			}
		}

		bodyStopped := false
		if !bodyNonNil {
			bodyStopped = c.collectStmtList(cc.Body, false, casePrefixSafe)
		} else {
			c.invalidateMutatedPrefixes(info, &ast.BlockStmt{List: cc.Body}, casePrefixSafe)
		}

		if !stmtListExitsEarly(info, cc.Body) && caseClauseEndsWithFallthrough(cc.Body) {
			prevFallsThrough = true
			prevBodyNonNil = (bodyNonNil && !nodeMayMutatePath(info, c.ctx.funcScope, &ast.BlockStmt{List: cc.Body}, c.target)) || bodyStopped
			prevPrefixSafe = casePrefixSafe
		} else {
			prevFallsThrough = false
			prevBodyNonNil = false
			prevPrefixSafe = nil
		}
	}
}

func (c *postUseCollector) collectSimpleStmt(stmt ast.Stmt, dominates bool, prefixSafe []bool) bool {
	info := c.ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		for _, rhs := range s.Rhs {
			if c.collectExpr(rhs, true, dominates, prefixSafe) {
				return true
			}
		}
		for _, lhs := range s.Lhs {
			if c.target.isMap {
				if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok && exprMatchesPath(info, idx.X, c.target) {
					if c.recordTargetUse(idx.Pos(), token.NoPos, true, true, dominates, prefixSafe) {
						return true
					}
					if c.collectExpr(idx.Index, true, dominates, prefixSafe) {
						return true
					}
					continue
				}
			}
			if c.collectExpr(lhs, true, dominates, prefixSafe) {
				return true
			}
			if lhsInvalidatesPath(info, lhs, c.target) {
				return true
			}
		}
		return false

	case *ast.IncDecStmt:
		if c.target.isMap {
			if idx, ok := unwrapParens(s.X).(*ast.IndexExpr); ok && exprMatchesPath(info, idx.X, c.target) {
				if c.recordTargetUse(idx.Pos(), token.NoPos, true, true, dominates, prefixSafe) {
					return true
				}
				return c.collectExpr(idx.Index, true, dominates, prefixSafe)
			}
		}
		if c.collectExpr(s.X, true, dominates, prefixSafe) {
			return true
		}
		return lhsInvalidatesPath(info, s.X, c.target)

	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return false
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for _, val := range vs.Values {
				if c.collectExpr(val, true, dominates, prefixSafe) {
					return true
				}
			}
		}
		return false

	case *ast.ExprStmt:
		return c.collectExpr(s.X, true, dominates, prefixSafe)

	case *ast.ReturnStmt:
		for _, r := range s.Results {
			if c.collectExpr(r, true, dominates, prefixSafe) {
				return true
			}
		}
		return false

	case *ast.SendStmt:
		if c.collectExpr(s.Chan, true, dominates, prefixSafe) {
			return true
		}
		return c.collectExpr(s.Value, true, dominates, prefixSafe)

	case *ast.DeferStmt:
		return c.collectExpr(s.Call, true, dominates, prefixSafe)

	case *ast.GoStmt:
		return c.collectExpr(s.Call, true, dominates, prefixSafe)

	default:
		return false
	}
}

func (c *postUseCollector) collectExpr(expr ast.Expr, localUncond, dominates bool, prefixSafe []bool) bool {
	if expr == nil {
		return false
	}
	if c.target.isMap && firstUnsafePrefixIdx(prefixSafe) < 0 {
		return false
	}
	info := c.ctx.pkg.TypesInfo
	stopped := false
	calledSels := make(map[*ast.SelectorExpr]bool)

	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || stopped {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				return false
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				if c.collectExpr(x.X, localUncond, dominates, prefixSafe) {
					stopped = true
					return false
				}
				if !condImpliesPathNilState(info, x.X, c.target, x.Op == token.LAND, true) {
					ySafe := slices.Clone(prefixSafe)
					c.applyPrefixCondNonNil(info, x.X, x.Op == token.LAND, ySafe)
					c.collectExpr(x.Y, true, false, ySafe)
				}
				return false
			}
		case *ast.SelectorExpr:
			events := selectorDerefs(info, x, calledSels[x])
			if !c.target.isMap {
				for _, ev := range events {
					if ev.path.equal(c.target) {
						if c.recordTargetUse(x.Pos(), token.NoPos, ev.panicking, localUncond, dominates, prefixSafe) {
							stopped = true
						}
						return false
					}
				}
			}
			if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
				for _, ev := range events {
					if !ev.panicking {
						continue
					}
					if c.tryAdvancePrefix(ev.path, prefixSafe) {
						break
					}
				}
			}
		case *ast.StarExpr:
			if !c.target.isMap && exprMatchesPath(info, x.X, c.target) {
				if c.recordTargetUse(x.Pos(), token.NoPos, true, localUncond, dominates, prefixSafe) {
					stopped = true
				}
				return false
			}
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && !gp.isMap {
				if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					c.tryAdvancePrefix(gp, prefixSafe)
				}
			}
		case *ast.IndexExpr:
			if !c.target.isMap && isArrayPointer(c.target.typ) && exprMatchesPath(info, x.X, c.target) {
				if c.recordTargetUse(x.Pos(), token.NoPos, true, localUncond, dominates, prefixSafe) {
					stopped = true
				}
				if !stopped {
					if c.collectExpr(x.Index, localUncond, dominates, prefixSafe) {
						stopped = true
					}
				}
				return false
			}
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && isArrayPointer(gp.typ) {
				if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					c.tryAdvancePrefix(gp, prefixSafe)
				}
			}
		case *ast.SliceExpr:
			if !c.target.isMap && isArrayPointer(c.target.typ) && exprMatchesPath(info, x.X, c.target) {
				if c.recordTargetUse(x.Pos(), token.NoPos, true, localUncond, dominates, prefixSafe) {
					stopped = true
				}
				for _, bound := range []ast.Expr{x.Low, x.High, x.Max} {
					if !stopped && c.collectExpr(bound, localUncond, dominates, prefixSafe) {
						stopped = true
					}
				}
				return false
			}
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && isArrayPointer(gp.typ) {
				if localUncond && !c.ctx.isPosNoLintSuppressed(x.Pos()) {
					c.tryAdvancePrefix(gp, prefixSafe)
				}
			}
		}
		return true
	})

	return stopped
}

func (c *postUseCollector) recordTargetUse(
	pos token.Pos,
	altPos token.Pos,
	panicking bool,
	localUncond bool,
	dominates bool,
	prefixSafe []bool,
) bool {
	unsafeIdx := firstUnsafePrefixIdx(prefixSafe)
	masked := unsafeIdx >= 0
	posn := c.ctx.tf.Position(pos)
	altCol := 0
	if altPos.IsValid() {
		altPosn := c.ctx.tf.Position(altPos)
		if altPosn.Line == posn.Line && altPosn.Column != posn.Column {
			altCol = altPosn.Column
		}
	}
	c.out = append(c.out, guardUseLoc{
		pos:           pos,
		line:          posn.Line,
		col:           posn.Column,
		altCol:        altCol,
		panicking:     panicking,
		unconditional: dominates && localUncond,
		masked:        masked,
	})
	if masked {
		if localUncond && !c.ctx.isPosNoLintSuppressed(pos) {
			prefixSafe[unsafeIdx] = true
		}
		return false
	}
	if !localUncond || !panicking {
		return false
	}
	// Suppressed panicking derefs do not propagate non-nil in either mode.
	if c.ctx.isPosNoLintSuppressed(pos) {
		return false
	}
	return true
}

func stmtHasUnprotectedUse(info *types.Info, stmt ast.Stmt, target guardPath) bool {
	return nodeHasUnprotectedUse(info, stmt, target)
}

func nodeHasUnprotectedUse(info *types.Info, node ast.Node, target guardPath) bool {
	if node == nil {
		return false
	}
	found := false
	calledSels := make(map[*ast.SelectorExpr]bool)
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
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
		case *ast.ForStmt:
			if nodeHasUnprotectedUse(info, x.Init, target) {
				found = true
				return false
			}
			if _, reassigned := stmtReassignsPath(info, x.Init, target); reassigned {
				return false
			}
			if nodeHasUnprotectedUse(info, x.Cond, target) {
				found = true
				return false
			}
			if !condImpliesPathNilState(info, x.Cond, target, true, true) {
				if (x.Body != nil && stmtListHasUnprotectedUse(info, x.Body.List, target)) ||
					nodeHasUnprotectedUse(info, x.Post, target) {
					found = true
				}
			}
			return false
		case *ast.SwitchStmt:
			if nodeHasUnprotectedUse(info, x.Init, target) {
				found = true
				return false
			}
			if _, reassigned := stmtReassignsPath(info, x.Init, target); reassigned {
				return false
			}
			if nodeHasUnprotectedUse(info, x.Tag, target) {
				found = true
				return false
			}
			if x.Body != nil && switchClausesHaveUnprotectedUse(info, x.Tag, x.Body.List, target) {
				found = true
			}
			return false
		case *ast.RangeStmt:
			if isUnevaluatedRangeExpr(info, x) {
				if nodeHasUnprotectedUse(info, x.Key, target) ||
					(x.Body != nil && stmtListHasUnprotectedUse(info, x.Body.List, target)) {
					found = true
				}
				return false
			}
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				if nodeHasUnprotectedUse(info, x.X, target) {
					found = true
					return false
				}
				if !condImpliesPathNilState(info, x.X, target, x.Op == token.LAND, true) &&
					nodeHasUnprotectedUse(info, x.Y, target) {
					found = true
				}
				return false
			}
		case *ast.IfStmt:
			if nodeHasUnprotectedUse(info, x.Init, target) ||
				nodeHasUnprotectedUse(info, x.Cond, target) {
				found = true
				return false
			}
			if !condImpliesPathNilState(info, x.Cond, target, true, true) &&
				x.Body != nil && stmtListHasUnprotectedUse(info, x.Body.List, target) {
				found = true
				return false
			}
			if !condImpliesPathNilState(info, x.Cond, target, false, true) &&
				nodeHasUnprotectedUse(info, x.Else, target) {
				found = true
			}
			return false
		case *ast.BlockStmt:
			if stmtListHasUnprotectedUse(info, x.List, target) {
				found = true
			}
			return false
		}
		if isUseOfPath(info, n, target, calledSels) {
			found = true
			return false
		}
		return true
	})
	return found
}

func stmtListHasUnprotectedUse(info *types.Info, stmts []ast.Stmt, target guardPath) bool {
	for _, stmt := range stmts {
		if isDominatingEarlyNilGuard(info, stmt, target) {
			return false
		}
		if _, reassigned := stmtReassignsPath(info, stmt, target); reassigned {
			return false
		}
		if nodeHasUnprotectedUse(info, stmt, target) {
			return true
		}
		if sw, ok := stmt.(*ast.SwitchStmt); ok && switchGuaranteesNonNilAfter(info, sw, target) {
			return false
		}
	}
	return false
}

func switchNonDefaultImpliesNonNil(info *types.Info, tag ast.Expr, stmts []ast.Stmt, target guardPath) bool {
	for _, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok || len(cc.List) == 0 {
			continue
		}
		for _, expr := range cc.List {
			if condImpliesPathNilState(info, switchCaseCondExpr(tag, expr), target, false, true) {
				return true
			}
		}
	}
	return false
}

func switchClausesHaveUnprotectedUse(info *types.Info, tag ast.Expr, stmts []ast.Stmt, target guardPath) bool {
	allNonDefaultNonNil := switchNonDefaultImpliesNonNil(info, tag, stmts, target)
	remainingNonNil := false
	prevFallsThrough := false
	prevBodyNonNil := false

	for _, item := range stmts {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}

		var entryNonNil bool
		if len(cc.List) == 0 {
			entryNonNil = allNonDefaultNonNil
		} else {
			caseExprNonNil := remainingNonNil
			allMatchNonNil := true
			for _, expr := range cc.List {
				if !caseExprNonNil && nodeHasUnprotectedUse(info, expr, target) {
					return true
				}
				cond := switchCaseCondExpr(tag, expr)
				if !condImpliesPathNilState(info, cond, target, true, true) {
					allMatchNonNil = false
				}
				if condImpliesPathNilState(info, cond, target, false, true) {
					caseExprNonNil = true
				}
			}
			entryNonNil = remainingNonNil || allMatchNonNil
			remainingNonNil = caseExprNonNil
		}

		bodyNonNil := entryNonNil
		if prevFallsThrough {
			bodyNonNil = entryNonNil && prevBodyNonNil
		}
		if !bodyNonNil && stmtListHasUnprotectedUse(info, cc.Body, target) {
			return true
		}

		if !stmtListExitsEarly(info, cc.Body) && caseClauseEndsWithFallthrough(cc.Body) {
			prevFallsThrough = true
			prevBodyNonNil = (bodyNonNil && !nodeMayMutatePath(info, nil, &ast.BlockStmt{List: cc.Body}, target)) ||
				stmtListStopsTarget(info, cc.Body, target)
		} else {
			prevFallsThrough = false
			prevBodyNonNil = false
		}
	}
	return false
}

func switchGuaranteesNonNilAfter(info *types.Info, s *ast.SwitchStmt, target guardPath) bool {
	if s == nil || s.Body == nil || hasSwitchBreak(s.Body) {
		return false
	}
	allNonDefaultNonNil := switchNonDefaultImpliesNonNil(info, s.Tag, s.Body.List, target)
	remainingNonNil := false
	hasDefault := false
	prevFallsThrough := false
	prevBodyNonNil := false

	for _, item := range s.Body.List {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			continue
		}
		var entryNonNil bool
		if len(cc.List) == 0 {
			hasDefault = true
			entryNonNil = allNonDefaultNonNil
		} else {
			caseExprNonNil := remainingNonNil
			allMatchNonNil := true
			for _, expr := range cc.List {
				cond := switchCaseCondExpr(s.Tag, expr)
				if !condImpliesPathNilState(info, cond, target, true, true) {
					allMatchNonNil = false
				}
				if condImpliesPathNilState(info, cond, target, false, true) {
					caseExprNonNil = true
				}
			}
			entryNonNil = remainingNonNil || allMatchNonNil
			remainingNonNil = caseExprNonNil
		}

		bodyNonNil := entryNonNil
		if prevFallsThrough {
			bodyNonNil = entryNonNil && prevBodyNonNil
		}
		exits := stmtListExitsEarly(info, cc.Body)
		if !exits && caseClauseEndsWithFallthrough(cc.Body) {
			prevFallsThrough = true
			prevBodyNonNil = bodyNonNil && !nodeMayMutatePath(info, nil, &ast.BlockStmt{List: cc.Body}, target)
			continue
		}
		prevFallsThrough = false
		prevBodyNonNil = false
		if exits {
			continue
		}
		if !bodyNonNil || nodeMayMutatePath(info, nil, &ast.BlockStmt{List: cc.Body}, target) {
			return false
		}
	}
	return hasDefault || allNonDefaultNonNil
}

func stmtListStopsTarget(info *types.Info, stmts []ast.Stmt, target guardPath) bool {
	for _, stmt := range stmts {
		if isDominatingEarlyNilGuard(info, stmt, target) {
			return true
		}
		if _, reassigned := stmtReassignsPath(info, stmt, target); reassigned {
			return true
		}
	}
	return false
}

func stmtListExitsEarly(info *types.Info, stmts []ast.Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	return stmtExitsEarly(info, stmts[len(stmts)-1])
}

func stmtExitsEarly(info *types.Info, stmt ast.Stmt) bool {
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		return blockExitsEarly(info, s)
	case *ast.ReturnStmt:
		return true
	case *ast.BranchStmt:
		return s.Tok == token.BREAK || s.Tok == token.CONTINUE || s.Tok == token.GOTO
	case *ast.ExprStmt:
		return isTerminatingCall(info, s.X)
	case *ast.IfStmt:
		return s.Else != nil && blockExitsEarly(info, s.Body) && stmtExitsEarly(info, s.Else)
	}
	return false
}

func nodeMayMutatePath(info *types.Info, scope *funcScopeInfo, node ast.Node, target guardPath) bool {
	if node == nil {
		return false
	}
	return inspectInvalidatingNodes(info, scope, node, token.NoPos, target)
}

// --- Closure scope analysis (Finding 3a) ---

type varWrite struct {
	pos         token.Pos // End() of writing statement (or header end for RangeStmt)
	inClosure   bool
	loops       map[ast.Node]bool
	forPostLoop *ast.ForStmt // non-nil for Go 1.22+ ForStmt.Post write to ForStmt.Init-defined loop var
}

type funcScopeInfo struct {
	parent                       *funcScopeInfo
	namedResults                 map[*types.Var]int
	totalResultSlots             int
	hasResultReturn              bool
	namedResultExplicitNilReturn map[*types.Var]bool
	writes                       map[*types.Var][]varWrite
	addrTaken                    map[*types.Var]bool
	loopDefVars                  map[*types.Var]ast.Node
	syncIIFEs                    map[*ast.FuncLit]token.Pos
	hasGoto                      bool
	go122LoopVar                 bool
}

type scopeWalkState struct {
	loops        []ast.Node
	inClosure    bool
	forPostLoop  *ast.ForStmt
	forPostDefs  map[*types.Var]bool
	nonSyncCalls map[*ast.CallExpr]bool
}

func collectFuncScopeInfo(
	info *types.Info,
	file *ast.File,
	fnType *ast.FuncType,
	body *ast.BlockStmt,
	parent *funcScopeInfo,
) *funcScopeInfo {
	go122 := true
	if file != nil && info != nil && info.FileVersions != nil {
		if ver := info.FileVersions[file]; ver != "" && version.Compare(ver, "go1.22") < 0 {
			go122 = false
		}
	}
	namedResults, totalSlots := collectNamedResultVars(info, fnType)
	scope := &funcScopeInfo{
		parent:                       parent,
		namedResults:                 namedResults,
		totalResultSlots:             totalSlots,
		namedResultExplicitNilReturn: make(map[*types.Var]bool),
		writes:                       make(map[*types.Var][]varWrite),
		addrTaken:                    make(map[*types.Var]bool),
		loopDefVars:                  make(map[*types.Var]ast.Node),
		syncIIFEs:                    make(map[*ast.FuncLit]token.Pos),
		go122LoopVar:                 go122,
	}
	if body == nil {
		return scope
	}
	walkFuncScopeNode(info, scope, body, scopeWalkState{
		nonSyncCalls: make(map[*ast.CallExpr]bool),
	})
	return scope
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
			walkFuncScopeNode(info, scope, x.Body, scopeWalkState{
				loops:        st.loops,
				inClosure:    true,
				nonSyncCalls: st.nonSyncCalls,
			})
			return false
		case *ast.DeferStmt:
			if x.Call != nil {
				st.nonSyncCalls[x.Call] = true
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
				if lit, ok := unwrapParens(x.Fun).(*ast.FuncLit); ok {
					scope.syncIIFEs[lit] = x.End()
				}
			}
			if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
				walkFuncScopeNode(info, scope, x.Fun, st)
				walkFuncScopeNode(info, scope, x.Args[0], st)
				if targetVar := matchErrorsAsTarget(info, x); targetVar != nil {
					recordScopeWrite(scope, targetVar, x.End(), st.inClosure, st.loops, nil)
				}
				return false
			}
		case *ast.ForStmt:
			var initDefs map[*types.Var]bool
			if x.Init != nil {
				walkFuncScopeNode(info, scope, x.Init, scopeWalkState{
					loops:        st.loops,
					inClosure:    st.inClosure,
					nonSyncCalls: st.nonSyncCalls,
				})
				initDefs = collectForInitLoopDefs(info, x.Init)
				if !scope.go122LoopVar {
					for v := range initDefs {
						scope.loopDefVars[v] = x
					}
				}
			}
			nextLoops := append(slices.Clone(st.loops), x)
			loopSt := scopeWalkState{
				loops:        nextLoops,
				inClosure:    st.inClosure,
				nonSyncCalls: st.nonSyncCalls,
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
				nonSyncCalls: st.nonSyncCalls,
			})
			nextLoops := append(slices.Clone(st.loops), x)
			headerEnd := x.Pos()
			if x.X != nil {
				headerEnd = x.X.End()
			}
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(target).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.Uses[id].(*types.Var); ok {
						recordScopeWrite(scope, v, headerEnd, st.inClosure, nextLoops, nil)
					} else if !scope.go122LoopVar {
						if v, ok := info.Defs[id].(*types.Var); ok {
							scope.loopDefVars[v] = x
						}
					}
				}
			}
			walkFuncScopeNode(info, scope, x.Body, scopeWalkState{
				loops:        nextLoops,
				inClosure:    st.inClosure,
				nonSyncCalls: st.nonSyncCalls,
			})
			return false
		case *ast.BranchStmt:
			if !st.inClosure && x.Tok == token.GOTO {
				scope.hasGoto = true
			}
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if id, ok := unwrapParens(lhs).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.Uses[id].(*types.Var); ok {
						var postLoop *ast.ForStmt
						if !st.inClosure && st.forPostLoop != nil && st.forPostDefs[v] {
							postLoop = st.forPostLoop
						}
						recordScopeWrite(scope, v, x.End(), st.inClosure, st.loops, postLoop)
					}
				}
			}
		case *ast.IncDecStmt:
			if id, ok := unwrapParens(x.X).(*ast.Ident); ok && id.Name != "_" {
				if v, ok := info.Uses[id].(*types.Var); ok {
					var postLoop *ast.ForStmt
					if !st.inClosure && st.forPostLoop != nil && st.forPostDefs[v] {
						postLoop = st.forPostLoop
					}
					recordScopeWrite(scope, v, x.End(), st.inClosure, st.loops, postLoop)
				}
			}
		case *ast.ReturnStmt:
			if !st.inClosure && len(x.Results) > 0 {
				scope.hasResultReturn = true
				for nr, slot := range scope.namedResults {
					recordScopeWrite(scope, nr, x.End(), false, st.loops, nil)
					if len(x.Results) == scope.totalResultSlots && slot >= 0 && slot < len(x.Results) {
						if isExplicitNilExpr(info, x.Results[slot]) {
							scope.namedResultExplicitNilReturn[nr] = true
						}
					}
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id, ok := unwrapParens(x.X).(*ast.Ident); ok {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						scope.addrTaken[v] = true
					}
				} else if gp, st := decomposePath(info, x.X); st == pathOK && gp.root != nil && isDirectValueStructPrefix(gp, len(gp.segs)) {
					// Taking &cfg.Field on a value-struct local exposes cfg's stack
					// memory to aliasing without marking pointer roots address-taken.
					scope.addrTaken[gp.root] = true
				}
			}
		case *ast.SelectorExpr:
			if gp, ok := exprImplicitlyTakesAddr(info, x); ok && gp.root != nil {
				if len(gp.segs) == 0 || isDirectValueStructPrefix(gp, len(gp.segs)) {
					scope.addrTaken[gp.root] = true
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
	pos token.Pos,
	inClosure bool,
	loops []ast.Node,
	forPostLoop *ast.ForStmt,
) {
	var loopSet map[ast.Node]bool
	if len(loops) > 0 {
		loopSet = make(map[ast.Node]bool, len(loops))
		for _, l := range loops {
			loopSet[l] = true
		}
	}
	scope.writes[v] = append(scope.writes[v], varWrite{
		pos:         pos,
		inClosure:   inClosure,
		loops:       loopSet,
		forPostLoop: forPostLoop,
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
	if !ctx.deferEnclosingScope.hasResultReturn {
		return false
	}
	return !ctx.deferEnclosingScope.namedResultExplicitNilReturn[target.root]
}

// seedClosureFacts computes the initial fact map for a nested FuncLit from its
// enclosing facts, inheriting non-nil and active companion links for bare local
// variables satisfying all three closure-inheritance invariants, and carrying
// local nil-evidence into child closures.
func seedClosureFacts(
	ctx *fileGuardCtx,
	lit *ast.FuncLit,
	enclosingFacts map[pathID]ptrFacts,
) map[pathID]ptrFacts {
	child := make(map[pathID]ptrFacts)
	for id, pf := range enclosingFacts {
		gp := ctx.paths.get(id)
		if gp.root == nil || isPackageScopeVar(gp.root) {
			continue
		}
		canInheritTarget := gp.depth == 0 && canInheritVarInClosure(gp.root, lit, ctx.activeLoops, ctx.funcScope)
		if isProvenNonNil(pf) {
			if canInheritTarget {
				child[id] = ptrFacts{
					inheritedNonNil:  true,
					originExported:   pf.originExported,
					accumulatedDepth: pf.accumulatedDepth,
				}
			}
			continue
		}
		var childPF ptrFacts
		if pf.localNilEvidence {
			childPF.localNilEvidence = true
		}
		if canInheritTarget {
			childPF.originExported = pf.originExported
			childPF.accumulatedDepth = pf.accumulatedDepth
			if pf.fromErrVar != nil && !isPackageScopeVar(pf.fromErrVar) &&
				canInheritVarInClosure(pf.fromErrVar, lit, ctx.activeLoops, ctx.funcScope) {
				childPF.fromErrVar = pf.fromErrVar
			}
			if pf.fromAsTypeOk != nil && !isPackageScopeVar(pf.fromAsTypeOk) &&
				canInheritVarInClosure(pf.fromAsTypeOk, lit, ctx.activeLoops, ctx.funcScope) {
				childPF.fromAsTypeOk = pf.fromAsTypeOk
			}
			if pf.fromCommaOk != nil && !isPackageScopeVar(pf.fromCommaOk) &&
				canInheritVarInClosure(pf.fromCommaOk, lit, ctx.activeLoops, ctx.funcScope) {
				childPF.fromCommaOk = pf.fromCommaOk
			}
		}
		if childPF != (ptrFacts{}) {
			child[id] = childPF
		}
	}
	seedNamedResultNilEvidence(ctx, lit.Type, child)
	return child
}

func seedNamedResultNilEvidence(ctx *fileGuardCtx, fnType *ast.FuncType, facts map[pathID]ptrFacts) {
	namedResults, _ := collectNamedResultVars(ctx.pkg.TypesInfo, fnType)
	for nr := range namedResults {
		if isPtrOrMapType(nr.Type()) {
			facts[ctx.paths.bareVar(nr)] = ptrFacts{localNilEvidence: true}
		}
	}
}

func canInheritVarInClosure(
	v *types.Var,
	lit *ast.FuncLit,
	activeLoops map[ast.Node]bool,
	scope *funcScopeInfo,
) bool {
	for s := scope; s != nil; s = s.parent {
		if s.addrTaken[v] {
			return false
		}
		_, isDirectSyncIIFE := s.syncIIFEs[lit]
		if s != scope {
			isDirectSyncIIFE = false
		}
		if !isDirectSyncIIFE {
			if loopNode, ok := s.loopDefVars[v]; ok && activeLoops[loopNode] {
				return false
			}
		}
		for _, w := range s.writes[v] {
			if w.inClosure || s.hasGoto {
				return false
			}
			if isDirectSyncIIFE {
				continue
			}
			if w.forPostLoop != nil &&
				w.forPostLoop.Body != nil &&
				lit.Pos() >= w.forPostLoop.Body.Pos() &&
				lit.Pos() < w.forPostLoop.Body.End() {
				continue
			}
			if w.pos > lit.Pos() {
				return false
			}
			for l := range w.loops {
				if activeLoops[l] {
					return false
				}
			}
		}
	}
	return true
}

// --- Fact updates & invalidation ---

func updateFactsForSimpleStmt(ctx *fileGuardCtx, facts map[pathID]ptrFacts, stmt ast.Stmt) {
	if stmt == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	switch s := stmt.(type) {
	case *ast.AssignStmt:
		for _, rhs := range s.Rhs {
			scanExprFuncLits(ctx, rhs, facts)
			recordUnconditionalDerefs(ctx, facts, rhs)
		}
		for i, rhs := range s.Rhs {
			escaping := false
			if len(s.Lhs) == len(s.Rhs) {
				escaping = isEscapingAssignLHS(s.Lhs[i])
			}
			invalidateAddrTakenVars(ctx, facts, rhs, escaping)
		}
		for _, lhs := range s.Lhs {
			if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
				if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
					recordUnconditionalDerefs(ctx, facts, idx.X)
					invalidateAddrTakenVars(ctx, facts, idx.X, false)
					recordUnconditionalDerefs(ctx, facts, idx.Index)
					invalidateAddrTakenVars(ctx, facts, idx.Index, false)
					markPathDereferenced(ctx, facts, mapPath, idx.Pos())
					continue
				}
			}
			if _, isID := unwrapParens(lhs).(*ast.Ident); !isID {
				recordUnconditionalDerefs(ctx, facts, lhs)
			}
		}
		applyAssignFacts(ctx, facts, s.Lhs, s.Rhs, s.Tok)

	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			if len(vs.Values) == 0 {
				for _, name := range vs.Names {
					if v, ok := isPtrOrMapVar(info, name); ok {
						facts[ctx.paths.bareVar(v)] = ptrFacts{localNilEvidence: true}
					} else if v, ok := info.ObjectOf(name).(*types.Var); ok && v.Type() != nil {
						if st, isStruct := v.Type().Underlying().(*types.Struct); isStruct {
							markZeroStructFieldsNilEvidence(ctx, facts, bareVarPath(v), st)
						}
					}
				}
				continue
			}
			for _, val := range vs.Values {
				scanExprFuncLits(ctx, val, facts)
				recordUnconditionalDerefs(ctx, facts, val)
				invalidateAddrTakenVars(ctx, facts, val, false)
			}
			lhs := make([]ast.Expr, len(vs.Names))
			for i, name := range vs.Names {
				lhs[i] = name
			}
			applyAssignFacts(ctx, facts, lhs, vs.Values, token.DEFINE)
		}

	case *ast.ExprStmt:
		scanExprFuncLits(ctx, s.X, facts)
		recordUnconditionalDerefs(ctx, facts, s.X)
		invalidateAddrTakenVars(ctx, facts, s.X, false)
		invalidateMapMutationCall(ctx, facts, s.X)

	case *ast.ReturnStmt:
		for _, r := range s.Results {
			scanExprFuncLits(ctx, r, facts)
			recordUnconditionalDerefs(ctx, facts, r)
			invalidateAddrTakenVars(ctx, facts, r, true)
		}

	case *ast.SendStmt:
		scanExprFuncLits(ctx, s.Chan, facts)
		scanExprFuncLits(ctx, s.Value, facts)
		recordUnconditionalDerefs(ctx, facts, s.Chan)
		recordUnconditionalDerefs(ctx, facts, s.Value)
		invalidateAddrTakenVars(ctx, facts, s.Chan, false)
		invalidateAddrTakenVars(ctx, facts, s.Value, true)

	case *ast.IncDecStmt:
		if idx, ok := unwrapParens(s.X).(*ast.IndexExpr); ok {
			if mapPath, st := resolveGuardPath(info, idx.X); st == pathOK && mapPath.isMap {
				recordUnconditionalDerefs(ctx, facts, idx.X)
				invalidateAddrTakenVars(ctx, facts, idx.X, false)
				recordUnconditionalDerefs(ctx, facts, idx.Index)
				invalidateAddrTakenVars(ctx, facts, idx.Index, false)
				markPathDereferenced(ctx, facts, mapPath, idx.Pos())
				return
			}
		}
		recordUnconditionalDerefs(ctx, facts, s.X)
		switch ux := unwrapParens(s.X).(type) {
		case *ast.Ident:
			if ux.Name != "_" {
				if v, ok := info.ObjectOf(ux).(*types.Var); ok {
					invalidateVarAndDerivedPaths(ctx, facts, v)
				}
			}
		case *ast.SelectorExpr:
			if sel, ok := info.Selections[ux]; ok && sel.Kind() == types.FieldVal {
				invalidateFieldAliases(ctx, facts, ux, nil, false, false)
			}
		}

	case *ast.DeferStmt:
		scanDeferCallFuncLits(ctx, s.Call, facts)
		recordUnconditionalDerefs(ctx, facts, s.Call)
		invalidateAddrTakenVars(ctx, facts, s.Call, false)

	case *ast.GoStmt:
		scanExprFuncLits(ctx, s.Call, facts)
		recordUnconditionalDerefs(ctx, facts, s.Call)
		invalidateAddrTakenVars(ctx, facts, s.Call, false)
	}
}

func isEscapingAssignLHS(lhs ast.Expr) bool {
	switch unwrapParens(lhs).(type) {
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
		return true
	default:
		return false
	}
}

func applyAssignFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs, rhs []ast.Expr, tok token.Token) {
	info := ctx.pkg.TypesInfo

	if len(lhs) >= 2 && len(rhs) == 1 {
		rhs0 := unwrapParens(rhs[0])
		var preCommaOkFact ptrFacts
		if len(lhs) == 2 && isMapLookupExpr(info, rhs0) {
			preCommaOkFact = evalAssignRHSFact(ctx, facts, rhs0)
		}
		for _, l := range lhs {
			invalidateAssignLHS(ctx, facts, l, nil, false, false)
		}
		if call, isCall := rhs0.(*ast.CallExpr); isCall {
			if len(lhs) == 2 && isErrorsAsTypeCall(info, call) {
				applyErrorsAsTypeFacts(ctx, facts, lhs)
				return
			}
			applyMultiReturnCallFacts(ctx, facts, lhs, call)
			return
		}
		if len(lhs) == 2 && (isMapLookupExpr(info, rhs0) || isTypeAssertExpr(rhs0)) {
			applyCommaOkFacts(ctx, facts, lhs, preCommaOkFact)
		}
		return
	}

	if len(lhs) != len(rhs) {
		for _, l := range lhs {
			invalidateAssignLHS(ctx, facts, l, nil, false, false)
		}
		return
	}

	// Snapshot RHS facts before invalidating LHS so copies and parallel swaps
	// (e.g., `v := u`, `u = u`, `a, b = b, a`) observe pre-assignment facts.
	isDirectAssign := tok == token.ASSIGN || tok == token.DEFINE
	rhsSnapshots := make([]ptrFacts, len(rhs))
	var preAssignFacts map[pathID]ptrFacts
	if isDirectAssign {
		for i, r := range rhs {
			rhsSnapshots[i] = evalAssignRHSFact(ctx, facts, r)
			if preAssignFacts == nil {
				if extractStructCompositeLit(info, r) != nil {
					preAssignFacts = maps.Clone(facts)
				} else if _, hasCopySrc := copySourceBasePath(info, r); hasCopySrc {
					preAssignFacts = maps.Clone(facts)
				}
			}
		}
	}

	for i, l := range lhs {
		if !isDirectAssign {
			// Compound assignments (+=, -=, etc.) mutate index variables or
			// selector-chain key fields and invalidate paths that depend on them.
			invalidateAssignLHS(ctx, facts, l, nil, false, false)
			continue
		}
		rhsNonNil := isProvenNonNil(rhsSnapshots[i])
		rhsExplicitNil := isExplicitNilExpr(info, rhs[i])
		invalidateAssignLHS(ctx, facts, l, rhs[i], rhsNonNil, rhsExplicitNil)

		if targetPath, st := resolveGuardPath(info, l); st == pathOK {
			id := ctx.paths.intern(targetPath)
			if rhsSnapshots[i] != (ptrFacts{}) {
				facts[id] = rhsSnapshots[i]
			} else {
				delete(facts, id)
			}
		}
		if lit := extractStructCompositeLit(info, rhs[i]); lit != nil {
			if basePath, ok := structAssignTargetPath(info, l); ok {
				propagateStructLitFields(ctx, facts, preAssignFacts, basePath, lit)
			}
		} else if st := newStructElemType(info, rhs[i]); st != nil {
			if basePath, ok := structAssignTargetPath(info, l); ok {
				markZeroStructFieldsNilEvidence(ctx, facts, basePath, st)
			}
		} else if srcBase, hasSrc := copySourceBasePath(info, rhs[i]); hasSrc {
			if dstBase, hasDst := structAssignTargetPath(info, l); hasDst {
				if !isPtrOrMapType(dstBase.typ) {
					srcDepth := min(effectivePathDepth(ctx, srcBase, preAssignFacts), maxTrackedPathDepth+1)
					srcExported := pathOriginExported(ctx, srcBase, preAssignFacts)
					if srcDepth > 0 || srcExported {
						facts[ctx.paths.intern(dstBase)] = ptrFacts{
							originExported:   srcExported,
							accumulatedDepth: srcDepth,
						}
					}
				}
				rebaseSubPathFacts(ctx, facts, preAssignFacts, dstBase, srcBase)
			}
		}
	}
}

func evalAssignRHSFact(ctx *fileGuardCtx, facts map[pathID]ptrFacts, rhs ast.Expr) ptrFacts {
	info := ctx.pkg.TypesInfo
	if reason := guaranteedNonNilOrigin(info, rhs); reason != "" {
		return ptrFacts{nonNilOrigin: reason}
	}
	if isExplicitNilExpr(info, rhs) {
		return ptrFacts{localNilEvidence: true}
	}
	srcPath, st := resolveGuardPath(info, rhs)
	if st != pathOK {
		var dst ptrFacts
		if st == pathTooDeep {
			dst.accumulatedDepth = maxTrackedPathDepth + 1
			if deepPath, dSt := decomposePath(info, rhs); dSt == pathOK {
				dst.originExported = pathOriginExported(ctx, deepPath, facts)
			}
		}
		if isMapLookupExpr(info, rhs) {
			dst.localNilEvidence = true
		}
		return dst
	}
	effDepth := min(effectivePathDepth(ctx, srcPath, facts), maxTrackedPathDepth+1)
	srcExported := pathOriginExported(ctx, srcPath, facts)
	if srcPath.depth == 0 {
		if origin, ok := ctx.pkgNonNilVars[srcPath.root]; ok {
			return ptrFacts{nonNilOrigin: origin, originExported: srcExported, accumulatedDepth: effDepth}
		}
	}
	srcPF := facts[ctx.paths.intern(srcPath)]
	dst := copyDirectPtrFact(srcPF)
	dst.originExported = srcExported
	dst.accumulatedDepth = effDepth
	if srcPath.isMapLookup() && !isProvenNonNil(dst) {
		dst.localNilEvidence = true
	}
	return dst
}

func copyDirectPtrFact(srcPF ptrFacts) ptrFacts {
	var dst ptrFacts
	switch {
	case srcPF.nonNilOrigin != "":
		dst.nonNilOrigin = srcPF.nonNilOrigin
	case srcPF.errGuarded:
		dst.errGuarded = true
	case srcPF.errorsAsGuarded:
		dst.errorsAsGuarded = true
	case srcPF.inheritedNonNil:
		dst.inheritedNonNil = true
	case srcPF.nilGuarded:
		dst.nilGuarded = true
	case srcPF.dereferenced:
		dst.dereferenced = true
	}
	dst.localNilEvidence = srcPF.localNilEvidence
	dst.originExported = srcPF.originExported
	return dst
}

func copySourceBasePath(info *types.Info, rhs ast.Expr) (guardPath, bool) {
	rhs = unwrapParens(rhs)
	switch e := rhs.(type) {
	case *ast.StarExpr:
		bp, st := decomposePath(info, e.X)
		return bp, st == pathOK && isPointerType(bp.typ)
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			bp, st := decomposePath(info, e.X)
			return bp, st == pathOK
		}
		return guardPath{}, false
	default:
		bp, st := decomposePath(info, rhs)
		return bp, st == pathOK
	}
}

func rebaseSubPathFacts(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preAssignFacts map[pathID]ptrFacts,
	dstBase guardPath,
	srcBase guardPath,
) {
	for id, srcPF := range preAssignFacts {
		gp := ctx.paths.get(id)
		if !gp.hasStrictPrefix(srcBase) {
			continue
		}
		rebased, ok := dstBase.appendSuffix(gp, len(srcBase.segs))
		if !ok {
			continue
		}
		copied := copyDirectPtrFact(srcPF)
		copied.accumulatedDepth = srcPF.accumulatedDepth
		if copied != (ptrFacts{}) {
			facts[ctx.paths.intern(rebased)] = copied
		}
	}
}

func isMapLookupExpr(info *types.Info, expr ast.Expr) bool {
	idx, ok := unwrapParens(expr).(*ast.IndexExpr)
	return ok && isMapType(info.TypeOf(idx.X))
}

func isTypeAssertExpr(expr ast.Expr) bool {
	_, ok := unwrapParens(expr).(*ast.TypeAssertExpr)
	return ok
}

func applyCommaOkFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs []ast.Expr, preFact ptrFacts) {
	info := ctx.pkg.TypesInfo
	targetPath, st := resolveGuardPath(info, lhs[0])
	if st != pathOK {
		return
	}
	if isProvenNonNil(preFact) {
		facts[ctx.paths.intern(targetPath)] = preFact
		return
	}
	pf := ptrFacts{localNilEvidence: true}
	if okID, ok := unwrapParens(lhs[1]).(*ast.Ident); ok && okID.Name != "_" {
		if okVar, ok := info.ObjectOf(okID).(*types.Var); ok {
			pf.fromCommaOk = okVar
		}
	}
	facts[ctx.paths.intern(targetPath)] = pf
}

func extractStructCompositeLit(info *types.Info, expr ast.Expr) *ast.CompositeLit {
	expr = unwrapParens(expr)
	if u, ok := expr.(*ast.UnaryExpr); ok && u.Op == token.AND {
		expr = unwrapParens(u.X)
	}
	lit, ok := expr.(*ast.CompositeLit)
	if !ok {
		return nil
	}
	t := info.TypeOf(lit)
	if t == nil {
		return nil
	}
	if _, isStruct := t.Underlying().(*types.Struct); !isStruct {
		return nil
	}
	return lit
}

func newStructElemType(info *types.Info, expr ast.Expr) *types.Struct {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || !isBuiltinNewCall(info, call) {
		return nil
	}
	ptr, ok := info.TypeOf(call).Underlying().(*types.Pointer)
	if !ok {
		return nil
	}
	st, _ := ptr.Elem().Underlying().(*types.Struct)
	return st
}

func structAssignTargetPath(info *types.Info, lhs ast.Expr) (guardPath, bool) {
	lhs = unwrapParens(lhs)
	if star, ok := lhs.(*ast.StarExpr); ok {
		bp, st := decomposePath(info, star.X)
		return bp, st == pathOK && isPointerType(bp.typ)
	}
	bp, st := decomposePath(info, lhs)
	return bp, st == pathOK
}

func propagateStructLitFields(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	preAssignFacts map[pathID]ptrFacts,
	basePath guardPath,
	lit *ast.CompositeLit,
) {
	info := ctx.pkg.TypesInfo
	st, ok := info.TypeOf(lit).Underlying().(*types.Struct)
	if !ok {
		return
	}
	provided := make(map[*types.Var]ast.Expr, len(lit.Elts))
	for i, elt := range lit.Elts {
		if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
			if keyID, isID := unwrapParens(kv.Key).(*ast.Ident); isID {
				if fld, isVar := info.ObjectOf(keyID).(*types.Var); isVar {
					provided[fld] = kv.Value
				}
			}
		} else if i < st.NumFields() {
			provided[st.Field(i)] = elt
		}
	}

	for i := range st.NumFields() {
		fld := st.Field(i)
		fieldPath := basePath.appendField(fld)
		if fieldPath.depth > maxTrackedPathDepth {
			continue
		}
		valExpr, isProvided := provided[fld]
		if !isProvided {
			if isPtrOrMapType(fld.Type()) {
				facts[ctx.paths.intern(fieldPath)] = ptrFacts{localNilEvidence: true}
			} else if subSt, isStruct := fld.Type().Underlying().(*types.Struct); isStruct {
				markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
			}
			continue
		}
		if isPtrOrMapType(fld.Type()) {
			rhsFact := evalAssignRHSFact(ctx, preAssignFacts, valExpr)
			id := ctx.paths.intern(fieldPath)
			if rhsFact != (ptrFacts{}) {
				facts[id] = rhsFact
			} else {
				delete(facts, id)
			}
		}
		if innerLit := extractStructCompositeLit(info, valExpr); innerLit != nil {
			propagateStructLitFields(ctx, facts, preAssignFacts, fieldPath, innerLit)
		} else if subSt := newStructElemType(info, valExpr); subSt != nil {
			markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
		}
	}
}

func markZeroStructFieldsNilEvidence(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	basePath guardPath,
	st *types.Struct,
) {
	for i := range st.NumFields() {
		fld := st.Field(i)
		fieldPath := basePath.appendField(fld)
		if fieldPath.depth > maxTrackedPathDepth {
			continue
		}
		if isPtrOrMapType(fld.Type()) {
			facts[ctx.paths.intern(fieldPath)] = ptrFacts{localNilEvidence: true}
		} else if subSt, isStruct := fld.Type().Underlying().(*types.Struct); isStruct {
			markZeroStructFieldsNilEvidence(ctx, facts, fieldPath, subSt)
		}
	}
}

func invalidateAssignLHS(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	lhs ast.Expr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	rhsExplicitNil bool,
) {
	info := ctx.pkg.TypesInfo
	lhs = unwrapParens(lhs)

	switch l := lhs.(type) {
	case *ast.Ident:
		if l.Name == "_" {
			return
		}
		if v, ok := info.ObjectOf(l).(*types.Var); ok {
			invalidateVarAndDerivedPaths(ctx, facts, v)
		}

	case *ast.SelectorExpr:
		if sel, ok := info.Selections[l]; ok && sel.Kind() == types.FieldVal {
			invalidateFieldAliases(ctx, facts, l, rhsExpr, rhsNonNil, rhsExplicitNil)
		}
		if lp, st := decomposePath(info, l); st == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
		}

	case *ast.IndexExpr:
		if base, st := decomposePath(info, l.X); st == pathOK {
			writtenKey, hasConstKey := constantIndexKey(info, l.Index)
			invalidateIndexedSiblings(ctx, facts, base, writtenKey, hasConstKey, rhsNonNil, rhsExplicitNil)
		}
		if lp, st := decomposePath(info, l); st == pathOK {
			invalidateSubPaths(ctx, facts, lp, false)
		}

	case *ast.StarExpr:
		invalidateStarWritePaths(ctx, facts, l, rhsExplicitNil)
	}
}

func invalidateVarAndDerivedPaths(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	for id := range facts {
		gp := ctx.paths.get(id)
		if gp.root == v || gp.usesIndexVar(v) {
			delete(facts, id)
		}
	}
	clearPendingVarLinks(facts, v)
}

// isVarAddrTaken reports whether v is address-taken in scope or any enclosing
// function scope.
func isVarAddrTaken(scope *funcScopeInfo, v *types.Var) bool {
	for s := scope; s != nil; s = s.parent {
		if s.addrTaken[v] {
			return true
		}
	}
	return false
}

// isDirectValueStructPrefix reports whether p[0:segCount] traverses only
// non-pointer value-struct fields rooted at a non-pointer struct variable.
func isDirectValueStructPrefix(p guardPath, segCount int) bool {
	if p.root == nil || p.root.Type() == nil {
		return false
	}
	if _, isStruct := p.root.Type().Underlying().(*types.Struct); !isStruct {
		return false
	}
	for i := 0; i < segCount && i < len(p.segs); i++ {
		if p.segs[i].kind != segField {
			return false
		}
		if i < segCount-1 {
			if _, isStruct := p.segTypes[i].Underlying().(*types.Struct); !isStruct {
				return false
			}
		}
	}
	return true
}

func isNonAliasingValueStructPath(scope *funcScopeInfo, p guardPath, segCount int) bool {
	if p.root == nil || isPackageScopeVar(p.root) || isVarAddrTaken(scope, p.root) {
		return false
	}
	return isDirectValueStructPrefix(p, segCount)
}

// fieldWriteMayInvalidatePath is the shared Policy §4 aliasing and
// guaranteed-non-nil RHS predicate used by both forward fact invalidation and
// post-guard invalidation checks.
func fieldWriteMayInvalidatePath(
	info *types.Info,
	scope *funcScopeInfo,
	lhsSel *ast.SelectorExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if lhsSel == nil || target.root == nil {
		return false
	}
	sel, ok := info.Selections[lhsSel]
	if !ok || sel.Kind() != types.FieldVal {
		return false
	}
	fld, ok := sel.Obj().(*types.Var)
	if !ok {
		return false
	}
	lhsPath, lhsSt := decomposePath(info, lhsSel)
	lhsOK := lhsSt == pathOK

	if target.usesIndexField(fld) {
		if !lhsOK || !isNonAliasingValueStructPath(scope, lhsPath, len(lhsPath.segs)) {
			if !indexKeyFieldPathIsNonAliasing(scope, target, fld, lhsPath, lhsOK) {
				return true
			}
		} else {
			// lhs is a non-aliasing value-struct local; only invalidates if target's
			// index key shares the exact same root variable.
			if target.usesIndexVar(lhsPath.root) {
				return true
			}
		}
	}

	hasPrefixMatch := false
	hasFinalMatch := false
	firstMatchIdx := -1
	for i, seg := range target.segs {
		if seg.kind == segField && seg.field == fld {
			if firstMatchIdx < 0 {
				firstMatchIdx = i
			}
			if i == len(target.segs)-1 {
				hasFinalMatch = true
			} else {
				hasPrefixMatch = true
			}
		}
	}
	if !hasPrefixMatch && !hasFinalMatch {
		return false
	}

	// Policy §4 guaranteed-non-nil RHS exemption: writing a guaranteed non-nil
	// value to field F cannot nullify a path whose final segment is F (though it
	// still invalidates deeper sub-paths under F).
	if !hasPrefixMatch && (rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")) {
		return false
	}

	// Direct write to target or a prefix of target always invalidates (unless
	// exempted above by a guaranteed non-nil RHS on the exact target).
	if lhsOK && target.hasPrefix(lhsPath) {
		return true
	}

	// Policy §4 struct-value non-aliasing exemption: distinct non-address-taken
	// value-struct locals cannot alias each other or heap pointers.
	if lhsOK && isNonAliasingValueStructPath(scope, lhsPath, len(lhsPath.segs)) {
		return false
	}
	if firstMatchIdx >= 0 && isNonAliasingValueStructPath(scope, target, firstMatchIdx+1) {
		return false
	}
	return true
}

func indexKeyFieldPathIsNonAliasing(
	scope *funcScopeInfo,
	target guardPath,
	fld *types.Var,
	lhsPath guardPath,
	lhsOK bool,
) bool {
	for _, seg := range target.segs {
		if seg.kind != segIndexPath || seg.indexVar == nil {
			continue
		}
		if !slices.Contains(seg.indexFields, fld) {
			continue
		}
		if lhsOK && lhsPath.root == seg.indexVar {
			return false
		}
		if isPackageScopeVar(seg.indexVar) || isVarAddrTaken(scope, seg.indexVar) {
			return false
		}
		if _, isStruct := seg.indexVar.Type().Underlying().(*types.Struct); !isStruct {
			return false
		}
		for i, f := range seg.indexFields {
			if f == fld {
				break
			}
			if _, isStruct := f.Type().Underlying().(*types.Struct); !isStruct {
				return false
			}
			_ = i
		}
	}
	return true
}

func invalidateFieldAliases(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	lhsSel *ast.SelectorExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	rhsExplicitNil bool,
) {
	info := ctx.pkg.TypesInfo
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if !fieldWriteMayInvalidatePath(info, ctx.funcScope, lhsSel, rhsExpr, rhsNonNil, gp) {
			continue
		}
		if rhsExplicitNil {
			facts[id] = ptrFacts{localNilEvidence: true}
		} else if pf.localNilEvidence {
			facts[id] = ptrFacts{localNilEvidence: true}
		} else {
			delete(facts, id)
		}
	}
}

func constantIndexKey(info *types.Info, idxExpr ast.Expr) (string, bool) {
	idxExpr = unwrapParens(idxExpr)
	if tv, ok := info.Types[idxExpr]; ok && tv.Value != nil {
		return formatConstantKey(tv.Value), true
	}
	return "", false
}

func invalidateIndexedSiblings(
	ctx *fileGuardCtx,
	facts map[pathID]ptrFacts,
	container guardPath,
	writtenConstKey string,
	hasConstKey bool,
	rhsNonNil bool,
	rhsExplicitNil bool,
) {
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if !gp.hasStrictPrefix(container) {
			continue
		}
		nextSeg := gp.segs[len(container.segs)]
		if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
			continue
		}
		if hasConstKey && nextSeg.kind == segIndexConst && nextSeg.indexKey != writtenConstKey {
			continue
		}
		isElementLevel := len(gp.segs) == len(container.segs)+1
		if isElementLevel && rhsNonNil {
			continue
		}
		if rhsExplicitNil || pf.localNilEvidence {
			facts[id] = ptrFacts{localNilEvidence: true}
		} else {
			delete(facts, id)
		}
	}
}

func invalidateSubPaths(ctx *fileGuardCtx, facts map[pathID]ptrFacts, prefix guardPath, includeSelf bool) {
	for id := range facts {
		gp := ctx.paths.get(id)
		if includeSelf && gp.equal(prefix) {
			delete(facts, id)
		} else if gp.hasStrictPrefix(prefix) {
			delete(facts, id)
		}
	}
}

func invalidateStarWritePaths(ctx *fileGuardCtx, facts map[pathID]ptrFacts, star *ast.StarExpr, rhsExplicitNil bool) {
	info := ctx.pkg.TypesInfo
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if !starWriteMayInvalidatePath(info, ctx.funcScope, star, gp) {
			continue
		}
		if rhsExplicitNil || pf.localNilEvidence {
			facts[id] = ptrFacts{localNilEvidence: true}
		} else {
			delete(facts, id)
		}
	}
}

func starWriteMayInvalidatePath(info *types.Info, scope *funcScopeInfo, star *ast.StarExpr, target guardPath) bool {
	if star == nil || target.root == nil {
		return false
	}
	writtenType := info.TypeOf(star)
	if writtenType == nil {
		if xt := info.TypeOf(star.X); xt != nil {
			if ptr, ok := xt.Underlying().(*types.Pointer); ok {
				writtenType = ptr.Elem()
			}
		}
	}
	if writtenType == nil {
		return true
	}
	writtenType = types.Unalias(writtenType)

	// Bare variable target: only address-taken or package-scoped vars of
	// identical type can be overwritten through *q = v.
	if len(target.segs) == 0 {
		if !isPackageScopeVar(target.root) && !isVarAddrTaken(scope, target.root) {
			return false
		}
		return types.Identical(types.Unalias(target.root.Type()), writtenType)
	}

	for _, seg := range target.segs {
		switch seg.kind {
		case segIndexVar:
			if seg.indexVar != nil &&
				(isPackageScopeVar(seg.indexVar) || isVarAddrTaken(scope, seg.indexVar)) &&
				typeContainsType(writtenType, seg.indexVar.Type(), nil) {
				return true
			}
		case segIndexPath:
			if seg.indexVar != nil && starWriteMayInvalidatePath(info, scope, star, buildFieldGuardPath(seg.indexVar, seg.indexFields)) {
				return true
			}
		}
	}

	rootType := types.Unalias(target.root.Type())
	rootAliased := isPackageScopeVar(target.root) || isVarAddrTaken(scope, target.root)
	if ptr, isPtr := rootType.Underlying().(*types.Pointer); isPtr {
		if rootAliased && typeContainsType(writtenType, rootType, nil) {
			return true
		}
		if typeContainsType(writtenType, ptr.Elem(), nil) {
			return true
		}
	} else if rootAliased && typeContainsType(writtenType, rootType, nil) {
		return true
	}

	crossedIndirection := isPointerType(rootType) || isSliceOrMapType(rootType)
	for i, segType := range target.segTypes {
		segT := types.Unalias(segType)
		if crossedIndirection || rootAliased {
			if typeContainsType(writtenType, segT, nil) {
				return true
			}
		}
		if ptr, isPtr := segT.Underlying().(*types.Pointer); isPtr {
			if i < len(target.segTypes)-1 && typeContainsType(writtenType, ptr.Elem(), nil) {
				return true
			}
			crossedIndirection = true
		} else if isSliceOrMapType(segT) {
			crossedIndirection = true
		}
	}
	return false
}

func buildFieldGuardPath(root *types.Var, fields []*types.Var) guardPath {
	p := bareVarPath(root)
	for _, fld := range fields {
		p = p.appendField(fld)
	}
	return p
}

func isSliceOrMapType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Slice, *types.Map:
		return true
	default:
		return false
	}
}

func typeContainsType(container, needle types.Type, seen map[types.Type]bool) bool {
	if container == nil || needle == nil {
		return false
	}
	c := types.Unalias(container)
	n := types.Unalias(needle)
	if types.Identical(c, n) {
		return true
	}
	if seen == nil {
		seen = make(map[types.Type]bool)
	}
	if seen[c] {
		return false
	}
	seen[c] = true
	switch u := c.Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			if typeContainsType(u.Field(i).Type(), n, seen) {
				return true
			}
		}
	case *types.Array:
		return typeContainsType(u.Elem(), n, seen)
	}
	return false
}

func invalidateMapMutationCall(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) == 0 {
		return
	}
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || (id.Name != "delete" && id.Name != "clear") {
		return
	}
	if _, isBuiltin := ctx.pkg.TypesInfo.ObjectOf(id).(*types.Builtin); !isBuiltin {
		return
	}
	if mapPath, st := resolveGuardPath(ctx.pkg.TypesInfo, call.Args[0]); st == pathOK && mapPath.isMap {
		var writtenKey string
		var hasConstKey bool
		if id.Name == "delete" && len(call.Args) >= 2 {
			writtenKey, hasConstKey = constantIndexKey(ctx.pkg.TypesInfo, call.Args[1])
		}
		invalidateIndexedSiblings(ctx, facts, mapPath, writtenKey, hasConstKey, false, true)
	}
}

func applyErrorsAsTypeFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs []ast.Expr) {
	info := ctx.pkg.TypesInfo
	ptrVar, ok := isPointerVar(info, unwrapParens(lhs[0]))
	if !ok {
		return
	}
	pf := ptrFacts{localNilEvidence: true}
	if okID, ok := unwrapParens(lhs[1]).(*ast.Ident); ok && okID.Name != "_" {
		if okVar, ok := info.ObjectOf(okID).(*types.Var); ok {
			pf.fromAsTypeOk = okVar
		}
	}
	facts[ctx.paths.bareVar(ptrVar)] = pf
}

func applyMultiReturnCallFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, lhs []ast.Expr, call *ast.CallExpr) {
	info := ctx.pkg.TypesInfo
	lastID, ok := unwrapParens(lhs[len(lhs)-1]).(*ast.Ident)
	if !ok {
		return
	}
	if lastID.Name == "_" {
		if !callReturnsTrailingError(info, call, len(lhs)) {
			return
		}
		for _, l := range lhs[:len(lhs)-1] {
			if gp, st := resolveGuardPath(info, l); st == pathOK {
				facts[ctx.paths.intern(gp)] = ptrFacts{localNilEvidence: true}
			}
		}
		return
	}
	errVar, ok := info.ObjectOf(lastID).(*types.Var)
	if !ok || !isErrorType(errVar.Type()) {
		return
	}
	for _, l := range lhs[:len(lhs)-1] {
		if gp, st := resolveGuardPath(info, l); st == pathOK {
			facts[ctx.paths.intern(gp)] = ptrFacts{fromErrVar: errVar, localNilEvidence: true}
		}
	}
}

func callReturnsTrailingError(info *types.Info, call *ast.CallExpr, arity int) bool {
	tuple, ok := info.TypeOf(call).(*types.Tuple)
	if !ok || tuple.Len() != arity || tuple.Len() < 2 {
		return false
	}
	return isErrorType(tuple.At(tuple.Len() - 1).Type())
}

// invalidateMayMutatedVar handles a conditional or loop-body mutation of v:
// must-facts (safety guarantees) are cleared on v and paths derived from v,
// while localNilEvidence is preserved.
func invalidateMayMutatedVar(ctx *fileGuardCtx, facts map[pathID]ptrFacts, v *types.Var) {
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if gp.root != v && !gp.usesIndexVar(v) {
			continue
		}
		if pf.localNilEvidence {
			facts[id] = ptrFacts{localNilEvidence: true}
		} else {
			delete(facts, id)
		}
	}
	clearPendingVarLinks(facts, v)
}

func clearPendingVarLinks(facts map[pathID]ptrFacts, v *types.Var) {
	for id, pf := range facts {
		changed := false
		if pf.fromErrVar == v {
			pf.fromErrVar = nil
			changed = true
		}
		if pf.fromAsTypeOk == v {
			pf.fromAsTypeOk = nil
			changed = true
		}
		if pf.fromCommaOk == v {
			pf.fromCommaOk = nil
			changed = true
		}
		if changed {
			if pf == (ptrFacts{}) {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
}

func invalidateMutatedVars(ctx *fileGuardCtx, facts map[pathID]ptrFacts, node ast.Node) {
	if node == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	ast.Inspect(node, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for i, l := range x.Lhs {
				var rhsExpr ast.Expr
				if len(x.Lhs) == len(x.Rhs) && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) {
					rhsExpr = x.Rhs[i]
				}
				rhsNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
				rhsNil := rhsExpr != nil && isExplicitNilExpr(info, rhsExpr)
				switch ul := unwrapParens(l).(type) {
				case *ast.Ident:
					if ul.Name != "_" {
						if v, ok := info.ObjectOf(ul).(*types.Var); ok {
							invalidateMayMutatedVar(ctx, facts, v)
						}
					}
				case *ast.SelectorExpr:
					if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
						invalidateFieldAliases(ctx, facts, ul, rhsExpr, rhsNonNil, rhsNil)
					}
					if lp, st := decomposePath(info, ul); st == pathOK {
						invalidateSubPaths(ctx, facts, lp, false)
					}
				case *ast.IndexExpr:
					if base, st := decomposePath(info, ul.X); st == pathOK {
						writtenKey, hasConstKey := constantIndexKey(info, ul.Index)
						invalidateIndexedSiblings(ctx, facts, base, writtenKey, hasConstKey, rhsNonNil, rhsNil)
					}
				case *ast.StarExpr:
					invalidateStarWritePaths(ctx, facts, ul, rhsNil)
				}
			}
			recordBranchNilEvidence(ctx, facts, x)
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.ObjectOf(id).(*types.Var); ok {
						invalidateMayMutatedVar(ctx, facts, v)
					}
				}
			}
		case *ast.IncDecStmt:
			switch ux := unwrapParens(x.X).(type) {
			case *ast.Ident:
				if ux.Name != "_" {
					if v, ok := info.ObjectOf(ux).(*types.Var); ok {
						invalidateMayMutatedVar(ctx, facts, v)
					}
				}
			case *ast.SelectorExpr:
				if sel, ok := info.Selections[ux]; ok && sel.Kind() == types.FieldVal {
					invalidateFieldAliases(ctx, facts, ux, nil, false, false)
				}
			}
		case *ast.CallExpr:
			invalidateMapMutationCall(ctx, facts, x)
			if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
				invalidateMutatedVars(ctx, facts, x.Fun)
				invalidateMutatedVars(ctx, facts, x.Args[0])
				if targetVar := matchErrorsAsTarget(info, x); targetVar != nil {
					invalidateMayMutatedVar(ctx, facts, targetVar)
				}
				return false
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if gp, st := decomposePath(info, x.X); st == pathOK {
					invalidateMayMutatedPath(ctx, facts, gp)
				}
			}
		case *ast.SelectorExpr:
			if gp, ok := exprImplicitlyTakesAddr(info, x); ok {
				invalidateMayMutatedPath(ctx, facts, gp)
			}
		}
		return true
	})
}

func invalidateMayMutatedPath(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if !gp.hasPrefix(target) && !gp.usesIndexKeyPrefix(target) {
			continue
		}
		if pf.localNilEvidence {
			facts[id] = ptrFacts{localNilEvidence: true}
		} else {
			delete(facts, id)
		}
	}
	if target.depth == 0 {
		clearPendingVarLinks(facts, target.root)
	}
}

func recordBranchNilEvidence(ctx *fileGuardCtx, facts map[pathID]ptrFacts, assign *ast.AssignStmt) {
	info := ctx.pkg.TypesInfo
	if len(assign.Lhs) == len(assign.Rhs) {
		for i, l := range assign.Lhs {
			r := assign.Rhs[i]
			if gp, st := resolveGuardPath(info, l); st == pathOK {
				if isExplicitNilExpr(info, r) || isMapLookupExpr(info, r) {
					id := ctx.paths.intern(gp)
					pf := facts[id]
					pf.localNilEvidence = true
					facts[id] = pf
				}
			}
		}
		return
	}
	if len(assign.Lhs) >= 2 && len(assign.Rhs) == 1 {
		rhs0 := unwrapParens(assign.Rhs[0])
		if len(assign.Lhs) == 2 && (isMapLookupExpr(info, rhs0) || isTypeAssertExpr(rhs0)) {
			if gp, st := resolveGuardPath(info, assign.Lhs[0]); st == pathOK {
				id := ctx.paths.intern(gp)
				pf := facts[id]
				pf.localNilEvidence = true
				facts[id] = pf
			}
			return
		}
		call, ok := rhs0.(*ast.CallExpr)
		if !ok || !callReturnsTrailingError(info, call, len(assign.Lhs)) {
			return
		}
		if lastID, ok := unwrapParens(assign.Lhs[len(assign.Lhs)-1]).(*ast.Ident); ok && lastID.Name == "_" {
			for _, l := range assign.Lhs[:len(assign.Lhs)-1] {
				if gp, st := resolveGuardPath(info, l); st == pathOK {
					id := ctx.paths.intern(gp)
					pf := facts[id]
					pf.localNilEvidence = true
					facts[id] = pf
				}
			}
		}
	}
}

type closureWriteSummary struct {
	hasExplicitNil bool
	hasUnknown     bool
	hasNonNil      bool
}

func isCapturedVarForLit(v *types.Var, lit *ast.FuncLit) bool {
	if v == nil || lit == nil {
		return false
	}
	return v.Pos() < lit.Pos() || v.Pos() >= lit.End()
}

// applyClosureWritesToEnclosingFacts updates enclosingFacts to reflect writes
// inside lit to variables and paths captured from enclosing scopes (Policy §3):
//   - literal-nil write (`u = nil`): clears non-nil facts & sets localNilEvidence=true;
//   - non-guaranteed, non-literal-nil write (`req = loadReq()`): clears non-nil
//     facts & downgrades prior zero-value localNilEvidence to unknown;
//   - guaranteed non-nil writes only (`u = &User{}`): preserves non-nil facts
//     and downgrades prior zero-value localNilEvidence to unknown.
func applyClosureWritesToEnclosingFacts(ctx *fileGuardCtx, lit *ast.FuncLit, enclosingFacts map[pathID]ptrFacts) {
	if lit == nil || lit.Body == nil || enclosingFacts == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	writes := make(map[pathID]closureWriteSummary)

	recordWrite := func(gp guardPath, explicitNil, guaranteedNonNil bool) {
		if !isCapturedVarForLit(gp.root, lit) {
			return
		}
		id := ctx.paths.intern(gp)
		cur := writes[id]
		switch {
		case explicitNil:
			cur.hasExplicitNil = true
		case guaranteedNonNil:
			cur.hasNonNil = true
		default:
			cur.hasUnknown = true
		}
		writes[id] = cur
	}

	ast.Inspect(lit.Body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			invalidateMapMutationCall(ctx, enclosingFacts, x)
			if len(x.Args) == 2 && isErrorsAsTargetAddr(info, x, x.Args[1]) {
				if targetVar := matchErrorsAsTarget(info, x); isCapturedVarForLit(targetVar, lit) {
					recordWrite(bareVarPath(targetVar), false, false)
				}
				return false
			}
		case *ast.AssignStmt:
			for i, l := range x.Lhs {
				var rhsExpr ast.Expr
				if len(x.Lhs) == len(x.Rhs) && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) {
					rhsExpr = x.Rhs[i]
				}
				rhsNonNil := rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != ""
				rhsNil := rhsExpr != nil && isExplicitNilExpr(info, rhsExpr)
				if gp, st := resolveGuardPath(info, l); st == pathOK && isCapturedVarForLit(gp.root, lit) {
					recordWrite(gp, rhsNil, rhsNonNil)
				}
				switch ul := unwrapParens(l).(type) {
				case *ast.Ident:
					if ul.Name != "_" {
						if v, ok := info.Uses[ul].(*types.Var); ok && isCapturedVarForLit(v, lit) {
							if !isPtrOrMapType(v.Type()) {
								invalidateVarAndDerivedPaths(ctx, enclosingFacts, v)
							}
						}
					}
				case *ast.SelectorExpr:
					if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
						invalidateFieldAliases(ctx, enclosingFacts, ul, rhsExpr, rhsNonNil, rhsNil)
					}
				case *ast.IndexExpr:
					if base, st := decomposePath(info, ul.X); st == pathOK && isCapturedVarForLit(base.root, lit) {
						writtenKey, hasConstKey := constantIndexKey(info, ul.Index)
						invalidateIndexedSiblings(ctx, enclosingFacts, base, writtenKey, hasConstKey, rhsNonNil, rhsNil)
					}
				case *ast.StarExpr:
					invalidateStarWritePaths(ctx, enclosingFacts, ul, rhsNil)
				}
			}
		case *ast.IncDecStmt:
			if id, ok := unwrapParens(x.X).(*ast.Ident); ok && id.Name != "_" {
				if v, ok := info.Uses[id].(*types.Var); ok && isCapturedVarForLit(v, lit) {
					invalidateVarAndDerivedPaths(ctx, enclosingFacts, v)
				}
			} else if sel, ok := unwrapParens(x.X).(*ast.SelectorExpr); ok {
				if selection, ok := info.Selections[sel]; ok && selection.Kind() == types.FieldVal {
					invalidateFieldAliases(ctx, enclosingFacts, sel, nil, false, false)
				}
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{x.Key, x.Value} {
				if id, ok := unwrapParens(l).(*ast.Ident); ok && id.Name != "_" {
					if v, ok := info.Uses[id].(*types.Var); ok && isCapturedVarForLit(v, lit) {
						if isPtrOrMapType(v.Type()) {
							recordWrite(bareVarPath(v), false, false)
						} else {
							invalidateVarAndDerivedPaths(ctx, enclosingFacts, v)
						}
					}
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if gp, st := decomposePath(info, x.X); st == pathOK && isCapturedVarForLit(gp.root, lit) {
					downgradePathToUnknown(ctx, enclosingFacts, gp)
				}
			}
		case *ast.SelectorExpr:
			if gp, ok := exprImplicitlyTakesAddr(info, x); ok && isCapturedVarForLit(gp.root, lit) {
				downgradePathToUnknown(ctx, enclosingFacts, gp)
			}
		}
		return true
	})

	for id, w := range writes {
		gp := ctx.paths.get(id)
		pf := enclosingFacts[id]
		switch {
		case w.hasExplicitNil:
			if len(gp.segs) == 0 {
				invalidateVarAndDerivedPaths(ctx, enclosingFacts, gp.root)
			} else {
				invalidateSubPaths(ctx, enclosingFacts, gp, false)
			}
			enclosingFacts[id] = ptrFacts{localNilEvidence: true}
		case w.hasUnknown:
			if len(gp.segs) == 0 {
				invalidateVarAndDerivedPaths(ctx, enclosingFacts, gp.root)
			} else {
				invalidateSubPaths(ctx, enclosingFacts, gp, true)
			}
		case w.hasNonNil:
			if !isProvenNonNil(pf) && pf.localNilEvidence {
				pf.localNilEvidence = false
				if pf == (ptrFacts{}) {
					delete(enclosingFacts, id)
				} else {
					enclosingFacts[id] = pf
				}
			}
		}
	}
}

// exprImplicitlyTakesAddr reports whether expr is a pointer-receiver method
// selector (`x.M` or `x.M()`) that implicitly takes the address of an
// addressable non-pointer value path (for example `(&cfg).Load()` or
// `reset := m.Reset`), returning that path.
func exprImplicitlyTakesAddr(info *types.Info, expr ast.Expr) (guardPath, bool) {
	sel, ok := unwrapParens(expr).(*ast.SelectorExpr)
	if !ok {
		return guardPath{}, false
	}
	selection, ok := info.Selections[sel]
	if !ok || selection.Kind() != types.MethodVal {
		return guardPath{}, false
	}
	fn, ok := selection.Obj().(*types.Func)
	if !ok {
		return guardPath{}, false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil || !isPointerType(sig.Recv().Type()) {
		return guardPath{}, false
	}
	base, status := decomposePath(info, sel.X)
	if status != pathOK {
		return guardPath{}, false
	}
	curPath := base
	curType := selection.Recv()
	indices := selection.Index()
	for _, idx := range indices[:len(indices)-1] {
		if ptr, isPtr := curType.Underlying().(*types.Pointer); isPtr {
			curType = ptr.Elem()
		}
		st, isStruct := curType.Underlying().(*types.Struct)
		if !isStruct || idx < 0 || idx >= st.NumFields() {
			return guardPath{}, false
		}
		fld := st.Field(idx)
		curPath = curPath.appendField(fld)
		curType = fld.Type()
	}
	if isPointerType(curType) {
		return guardPath{}, false
	}
	if !isPointerType(selection.Recv()) {
		if tv, hasTV := info.Types[sel.X]; hasTV && !tv.Addressable() {
			return guardPath{}, false
		}
	}
	return curPath, true
}

// isErrorsAsTargetAddr reports whether arg is the exempted `&target` second
// argument of a stdlib `errors.As(err, &target)` call (Policy §3).
func isErrorsAsTargetAddr(info *types.Info, call *ast.CallExpr, arg ast.Expr) bool {
	if call == nil || len(call.Args) != 2 || arg == nil {
		return false
	}
	if unwrapParens(arg) != unwrapParens(call.Args[1]) {
		return false
	}
	return matchErrorsAsTarget(info, call) != nil
}

// invalidateAddrTakenVars clears must-facts whenever &x or an implicit
// (&x).M / x.M pointer-receiver selector appears in expr and, when &x escapes
// into a call, composite literal, field/element assignment, channel send, or
// implicit method receiver (docs/policy.md §3 Indirect Write / Nil-Evidence
// Downgrade), also clears localNilEvidence so trusted-types can apply again.
// Exempts `&target` in `errors.As(err, &target)`.
func invalidateAddrTakenVars(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr, escaping bool) {
	if expr == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	switch e := unwrapParens(expr).(type) {
	case *ast.FuncLit:
		return
	case *ast.CallExpr:
		invalidateAddrTakenVars(ctx, facts, e.Fun, false)
		for _, arg := range e.Args {
			if isErrorsAsTargetAddr(info, e, arg) {
				continue
			}
			invalidateAddrTakenVars(ctx, facts, arg, true)
			if gp, st := resolveGuardPath(info, arg); st == pathOK && !gp.isMap {
				downgradeSubPathNilEvidence(ctx, facts, gp)
			}
		}
	case *ast.CompositeLit:
		for _, elt := range e.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				invalidateAddrTakenVars(ctx, facts, kv.Key, false)
				invalidateAddrTakenVars(ctx, facts, kv.Value, true)
				if gp, st := resolveGuardPath(info, kv.Value); st == pathOK && !gp.isMap {
					downgradeSubPathNilEvidence(ctx, facts, gp)
				}
			} else {
				invalidateAddrTakenVars(ctx, facts, elt, true)
				if gp, st := resolveGuardPath(info, elt); st == pathOK && !gp.isMap {
					downgradeSubPathNilEvidence(ctx, facts, gp)
				}
			}
		}
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			if gp, st := decomposePath(info, e.X); st == pathOK {
				if escaping {
					downgradePathToUnknown(ctx, facts, gp)
				} else {
					invalidateMayMutatedPath(ctx, facts, gp)
				}
				if idx, isIdx := unwrapParens(e.X).(*ast.IndexExpr); isIdx {
					invalidateAddrTakenVars(ctx, facts, idx.Index, false)
				}
				return
			}
			// Recurse into non-path operands such as &reqHolder{ptr: &req}.
			invalidateAddrTakenVars(ctx, facts, e.X, false)
			return
		}
		invalidateAddrTakenVars(ctx, facts, e.X, false)
	case *ast.BinaryExpr:
		invalidateAddrTakenVars(ctx, facts, e.X, false)
		invalidateAddrTakenVars(ctx, facts, e.Y, false)
	case *ast.SelectorExpr:
		if gp, ok := exprImplicitlyTakesAddr(info, e); ok {
			downgradePathToUnknown(ctx, facts, gp)
		}
		invalidateAddrTakenVars(ctx, facts, e.X, false)
	case *ast.IndexExpr:
		invalidateAddrTakenVars(ctx, facts, e.X, false)
		invalidateAddrTakenVars(ctx, facts, e.Index, false)
	case *ast.IndexListExpr:
		invalidateAddrTakenVars(ctx, facts, e.X, false)
		for _, idx := range e.Indices {
			invalidateAddrTakenVars(ctx, facts, idx, false)
		}
	case *ast.SliceExpr:
		invalidateAddrTakenVars(ctx, facts, e.X, false)
		invalidateAddrTakenVars(ctx, facts, e.Low, false)
		invalidateAddrTakenVars(ctx, facts, e.High, false)
		invalidateAddrTakenVars(ctx, facts, e.Max, false)
	case *ast.StarExpr:
		invalidateAddrTakenVars(ctx, facts, e.X, false)
	case *ast.TypeAssertExpr:
		invalidateAddrTakenVars(ctx, facts, e.X, false)
	case *ast.KeyValueExpr:
		invalidateAddrTakenVars(ctx, facts, e.Key, false)
		invalidateAddrTakenVars(ctx, facts, e.Value, escaping)
	}
}

func downgradePathToUnknown(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	for id := range facts {
		gp := ctx.paths.get(id)
		if gp.hasPrefix(target) || gp.usesIndexKeyPrefix(target) {
			delete(facts, id)
		}
	}
	if target.depth == 0 {
		clearPendingVarLinks(facts, target.root)
	}
}

func downgradeSubPathNilEvidence(ctx *fileGuardCtx, facts map[pathID]ptrFacts, target guardPath) {
	for id, pf := range facts {
		gp := ctx.paths.get(id)
		if gp.hasStrictPrefix(target) && pf.localNilEvidence {
			pf.localNilEvidence = false
			if pf == (ptrFacts{}) {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
}

func markPathDereferenced(ctx *fileGuardCtx, facts map[pathID]ptrFacts, gp guardPath, pos token.Pos) {
	if gp.root == nil || gp.depth > maxTrackedPathDepth {
		return
	}
	if ctx.isPosNoLintSuppressed(pos) {
		return
	}
	id := ctx.paths.intern(gp)
	pf := facts[id]
	pf.dereferenced = true
	facts[id] = pf
}

// recordUnconditionalDerefs marks pointer paths unconditionally dereferenced by
// a panicking operation in expr. Direct pointer-receiver method calls and
// method values do NOT set dereferenced=true (Gate 4: no non-nil propagation),
// while value-receiver methods and promoted outer pointer hops DO.
func recordUnconditionalDerefs(ctx *fileGuardCtx, facts map[pathID]ptrFacts, expr ast.Expr) {
	if expr == nil {
		return
	}
	info := ctx.pkg.TypesInfo
	calledSels := make(map[*ast.SelectorExpr]bool)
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
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				recordUnconditionalDerefs(ctx, facts, x.X)
				return false
			}
		case *ast.SelectorExpr:
			for _, ev := range selectorDerefs(info, x, calledSels[x]) {
				if ev.panicking {
					markPathDereferenced(ctx, facts, ev.path, x.Pos())
				}
			}
		case *ast.StarExpr:
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && !gp.isMap {
				markPathDereferenced(ctx, facts, gp, x.Pos())
			}
		case *ast.IndexExpr:
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && isArrayPointer(gp.typ) {
				markPathDereferenced(ctx, facts, gp, x.Pos())
			}
		case *ast.SliceExpr:
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && isArrayPointer(gp.typ) {
				markPathDereferenced(ctx, facts, gp, x.Pos())
			}
		}
		return true
	})
}

func applyCondTrueFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, cond ast.Expr) {
	applyCondFacts(ctx, facts, cond, true)
}

func applyCondFalseFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, cond ast.Expr) {
	applyCondFacts(ctx, facts, cond, false)
}

func applyCondFacts(ctx *fileGuardCtx, facts map[pathID]ptrFacts, cond ast.Expr, condTrue bool) {
	info := ctx.pkg.TypesInfo
	for _, gp := range collectCondImpliedPaths(info, cond, condTrue, true) {
		id := ctx.paths.intern(gp)
		pf := facts[id]
		pf.nilGuarded = true
		pf.localNilEvidence = false
		facts[id] = pf
	}
	for _, gp := range collectCondImpliedPaths(info, cond, condTrue, false) {
		id := ctx.paths.intern(gp)
		facts[id] = ptrFacts{
			localNilEvidence: true,
			originExported:   facts[id].originExported,
			accumulatedDepth: facts[id].accumulatedDepth,
		}
	}
	for _, ptrVar := range collectCondImpliedErrorsAsTargets(info, cond, condTrue) {
		id := ctx.paths.bareVar(ptrVar)
		pf := facts[id]
		pf.errorsAsGuarded = true
		pf.localNilEvidence = false
		facts[id] = pf
	}
	for id, pf := range facts {
		changed := false
		if pf.fromErrVar != nil && condImpliesVarNilState(info, cond, pf.fromErrVar, condTrue, false) {
			pf.errGuarded = true
			pf.fromErrVar = nil
			pf.localNilEvidence = false
			changed = true
		}
		if pf.fromAsTypeOk != nil && condImpliesBoolVar(info, cond, pf.fromAsTypeOk, condTrue) {
			pf.errorsAsGuarded = true
			pf.fromAsTypeOk = nil
			pf.localNilEvidence = false
			changed = true
		}
		if pf.fromCommaOk != nil && condImpliesBoolVar(info, cond, pf.fromCommaOk, condTrue) {
			pf.fromCommaOk = nil
			pf.localNilEvidence = false
			changed = true
		}
		if changed {
			if pf == (ptrFacts{}) {
				delete(facts, id)
			} else {
				facts[id] = pf
			}
		}
	}
}

func collectCondImpliedPaths(info *types.Info, expr ast.Expr, condTrue, wantNonNil bool) []guardPath {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondImpliedPaths(info, e.X, !condTrue, wantNonNil)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondImpliedPaths(info, e.X, condTrue, wantNonNil)
			right := collectCondImpliedPaths(info, e.Y, condTrue, wantNonNil)
			return append(left, right...)
		}
		wantOp := token.EQL
		if condTrue == wantNonNil {
			wantOp = token.NEQ
		}
		if gp, ok := matchPathNilComparison(info, e, wantOp); ok {
			return []guardPath{gp}
		}
	}
	return nil
}

func collectCondImpliedErrorsAsTargets(info *types.Info, expr ast.Expr, condTrue bool) []*types.Var {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return collectCondImpliedErrorsAsTargets(info, e.X, !condTrue)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			left := collectCondImpliedErrorsAsTargets(info, e.X, condTrue)
			right := collectCondImpliedErrorsAsTargets(info, e.Y, condTrue)
			return append(left, right...)
		}
	case *ast.CallExpr:
		if condTrue {
			if target := matchErrorsAsTarget(info, e); target != nil {
				return []*types.Var{target}
			}
		}
	}
	return nil
}

func matchErrorsAsTarget(info *types.Info, call *ast.CallExpr) *types.Var {
	if call == nil || len(call.Args) != 2 {
		return nil
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "errors" || fn.Name() != "As" {
		return nil
	}
	u, ok := unwrapParens(call.Args[1]).(*ast.UnaryExpr)
	if !ok || u.Op != token.AND {
		return nil
	}
	ptrVar, ok := isPointerVar(info, unwrapParens(u.X))
	if !ok {
		return nil
	}
	return ptrVar
}

func isErrorsAsTypeCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	fn := calledFunc(info, call.Fun)
	return fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "errors" && fn.Name() == "AsType"
}

func condImpliesBoolVar(info *types.Info, expr ast.Expr, target *types.Var, condTrue bool) bool {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		return condTrue && info.ObjectOf(e) == target
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return condImpliesBoolVar(info, e.X, target, !condTrue)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			return condImpliesBoolVar(info, e.X, target, condTrue) ||
				condImpliesBoolVar(info, e.Y, target, condTrue)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			return condImpliesBoolVar(info, e.X, target, condTrue) &&
				condImpliesBoolVar(info, e.Y, target, condTrue)
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			wantBool := condTrue == (e.Op == token.EQL)
			if identIsVar(info, unwrapParens(e.X), target) {
				if val, ok := boolConstValue(info, e.Y); ok {
					return val == wantBool
				}
			}
			if identIsVar(info, unwrapParens(e.Y), target) {
				if val, ok := boolConstValue(info, e.X); ok {
					return val == wantBool
				}
			}
		}
	}
	return false
}

func boolConstValue(info *types.Info, expr ast.Expr) (bool, bool) {
	if info == nil {
		return false, false
	}
	if tv, ok := info.Types[unwrapParens(expr)]; ok && tv.Value != nil && tv.Value.Kind() == constant.Bool {
		return constant.BoolVal(tv.Value), true
	}
	return false, false
}

// condImpliesVarNilState reports whether expr evaluating to condTrue guarantees
// target variable is non-nil (wantNonNil=true) or nil (wantNonNil=false).
func condImpliesVarNilState(info *types.Info, expr ast.Expr, target *types.Var, condTrue, wantNonNil bool) bool {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return condImpliesVarNilState(info, e.X, target, !condTrue, wantNonNil)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			return condImpliesVarNilState(info, e.X, target, condTrue, wantNonNil) ||
				condImpliesVarNilState(info, e.Y, target, condTrue, wantNonNil)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			return condImpliesVarNilState(info, e.X, target, condTrue, wantNonNil) &&
				condImpliesVarNilState(info, e.Y, target, condTrue, wantNonNil)
		}
		wantOp := token.EQL
		if condTrue == wantNonNil {
			wantOp = token.NEQ
		}
		return matchVarNilComparison(info, e, wantOp, target)
	}
	return false
}

// condImpliesPathNilState reports whether expr evaluating to condTrue
// guarantees target path is non-nil (wantNonNil=true) or nil (wantNonNil=false).
func condImpliesPathNilState(info *types.Info, expr ast.Expr, target guardPath, condTrue, wantNonNil bool) bool {
	expr = unwrapParens(expr)
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return condImpliesPathNilState(info, e.X, target, !condTrue, wantNonNil)
		}
	case *ast.BinaryExpr:
		if (condTrue && e.Op == token.LAND) || (!condTrue && e.Op == token.LOR) {
			return condImpliesPathNilState(info, e.X, target, condTrue, wantNonNil) ||
				condImpliesPathNilState(info, e.Y, target, condTrue, wantNonNil)
		}
		if (condTrue && e.Op == token.LOR) || (!condTrue && e.Op == token.LAND) {
			return condImpliesPathNilState(info, e.X, target, condTrue, wantNonNil) &&
				condImpliesPathNilState(info, e.Y, target, condTrue, wantNonNil)
		}
		wantOp := token.EQL
		if condTrue == wantNonNil {
			wantOp = token.NEQ
		}
		gp, ok := matchPathNilComparison(info, e, wantOp)
		return ok && gp.equal(target)
	}
	return false
}

func matchPathNilComparison(info *types.Info, bin *ast.BinaryExpr, wantOp token.Token) (guardPath, bool) {
	if bin.Op != wantOp {
		return guardPath{}, false
	}
	other := otherSideOfNil(info, bin)
	if other == nil {
		return guardPath{}, false
	}
	gp, st := resolveGuardPath(info, other)
	return gp, st == pathOK
}

func matchVarNilComparison(info *types.Info, bin *ast.BinaryExpr, wantOp token.Token, target *types.Var) bool {
	if bin.Op != wantOp {
		return false
	}
	return (isNilExpr(info, bin.Y) && identIsVar(info, unwrapParens(bin.X), target)) ||
		(isNilExpr(info, bin.X) && identIsVar(info, unwrapParens(bin.Y), target))
}

func isExplicitNilExpr(info *types.Info, expr ast.Expr) bool {
	expr = unwrapParens(expr)
	if isNilExpr(info, expr) {
		return true
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return false
	}
	if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
		return isNilExpr(info, call.Args[0])
	}
	return false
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
	case *ast.CompositeLit:
		if isMapType(info.TypeOf(e)) {
			return "map literal"
		}
	case *ast.CallExpr:
		if isBuiltinNewCall(info, e) {
			return "new(...) allocation"
		}
		if isBuiltinMakeMapCall(info, e) {
			return "make(map...) allocation"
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

func isBuiltinMakeMapCall(info *types.Info, call *ast.CallExpr) bool {
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || id.Name != "make" {
		return false
	}
	builtin, ok := info.ObjectOf(id).(*types.Builtin)
	return ok && builtin.Name() == "make" && isMapType(info.TypeOf(call))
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
		return isTerminatingCall(info, last.X)
	}
	return false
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

// isUnevaluatedRangeExpr reports whether rs.X is not evaluated at runtime
// according to the Go spec: rs.Value == nil and rs.X has array or
// pointer-to-array type with no function calls or channel receives.
func isUnevaluatedRangeExpr(info *types.Info, rs *ast.RangeStmt) bool {
	if rs == nil || rs.X == nil || rs.Value != nil {
		return false
	}
	t := info.TypeOf(rs.X)
	if t == nil {
		return false
	}
	if _, isArr := t.Underlying().(*types.Array); !isArr {
		if _, isArrPtr := arrayPointerElem(t); !isArrPtr {
			return false
		}
	}
	return !exprHasCallOrReceive(rs.X)
}

func isPanickingArrayRange(info *types.Info, rs *ast.RangeStmt, target guardPath) bool {
	arr, ok := arrayPointerElem(target.typ)
	if !ok || arr.Len() == 0 || rs.Value == nil || isBlankIdent(rs.Value) {
		return false
	}
	return exprMatchesPath(info, rs.X, target)
}

func exprHasCallOrReceive(expr ast.Expr) bool {
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			found = true
			return false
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

func hasNonPanickingUse(info *types.Info, trailing []ast.Stmt, target guardPath) bool {
	for _, stmt := range trailing {
		if stmtHasNonPanickingUse(info, stmt, target) {
			return true
		}
	}
	return false
}

func stmtHasNonPanickingUse(info *types.Info, stmt ast.Stmt, target guardPath) bool {
	if target.isMap {
		return stmtHasNonPanickingMapUse(info, stmt, target)
	}
	found := false
	calledSels := make(map[*ast.SelectorExpr]bool)
	ast.Inspect(stmt, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if isUnsafeCompileTimeCall(info, x) || isNonPanickingLenCapCall(info, x) {
				if nodeMentionsPath(info, x, target) {
					found = true
				}
				return false
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
		case *ast.SelectorExpr:
			if !calledSels[x] && isPointerReceiverMethodValueOnPath(info, x, target) {
				found = true
				return false
			}
		case *ast.RangeStmt:
			if isUnevaluatedRangeExpr(info, x) && nodeMentionsPath(info, x.X, target) {
				found = true
				return false
			}
			if isArrayPointer(target.typ) && exprMatchesPath(info, x.X, target) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func stmtHasNonPanickingMapUse(info *types.Info, stmt ast.Stmt, target guardPath) bool {
	found := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.IndexExpr:
			if exprMatchesPath(info, x.X, target) {
				found = true
				return false
			}
		case *ast.RangeStmt:
			if exprMatchesPath(info, x.X, target) {
				found = true
				return false
			}
		case *ast.CallExpr:
			if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok && len(x.Args) > 0 {
				if b, isBuiltin := info.ObjectOf(id).(*types.Builtin); isBuiltin {
					switch b.Name() {
					case "len", "delete", "clear":
						if exprMatchesPath(info, x.Args[0], target) {
							found = true
							return false
						}
					}
				}
			}
		}
		return true
	})
	return found
}

func nodeMentionsPath(info *types.Info, node ast.Node, target guardPath) bool {
	found := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if expr, ok := n.(ast.Expr); ok && exprMatchesPath(info, expr, target) {
			found = true
			return false
		}
		return true
	})
	return found
}

// hasClosureOnlyUse reports whether target is dereferenced/written inside a
// nested FuncLit anywhere in trailing statements.
func hasClosureOnlyUse(info *types.Info, trailing []ast.Stmt, target guardPath) bool {
	found := false
	for _, stmt := range trailing {
		ast.Inspect(stmt, func(n ast.Node) bool {
			if n == nil || found {
				return false
			}
			lit, ok := n.(*ast.FuncLit)
			if !ok || lit.Body == nil {
				return true
			}
			if stmtHasUse(info, lit.Body, target) {
				found = true
				return false
			}
			return true
		})
		if found {
			return true
		}
	}
	return false
}

// hasPostGuardInvalidation reports whether trailing contains a write,
// address-taking (explicit &x or implicit (&x).M / x.M), map mutation,
// package-var call before the last post-guard use, or a loop back-edge write
// inside any loop enclosing a post-guard use that can invalidate target's guard
// (explaining an expected baseline NG004).
func hasPostGuardInvalidation(
	info *types.Info,
	scope *funcScopeInfo,
	trailing []ast.Stmt,
	target guardPath,
	postUses []guardUseLoc,
) bool {
	if len(postUses) == 0 {
		return false
	}
	var maxUsePos token.Pos
	for _, u := range postUses {
		if u.pos > maxUsePos {
			maxUsePos = u.pos
		}
	}
	for _, stmt := range trailing {
		if stmt == nil || (maxUsePos.IsValid() && stmt.Pos() >= maxUsePos) {
			break
		}
		if inspectInvalidatingNodes(info, scope, stmt, maxUsePos, target) {
			return true
		}
		if loopBackEdgeInvalidatesTarget(info, scope, stmt, target, postUses) {
			return true
		}
	}
	return false
}

func loopBackEdgeInvalidatesTarget(
	info *types.Info,
	scope *funcScopeInfo,
	stmt ast.Stmt,
	target guardPath,
	postUses []guardUseLoc,
) bool {
	found := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch loop := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt:
			if forLoopEnclosesAnyUse(loop, postUses) {
				if inspectInvalidatingNodes(info, scope, loop.Cond, token.NoPos, target) ||
					inspectInvalidatingNodes(info, scope, loop.Body, token.NoPos, target) ||
					inspectInvalidatingNodes(info, scope, loop.Post, token.NoPos, target) {
					found = true
					return false
				}
			}
		case *ast.RangeStmt:
			if loop.Body != nil && nodeEnclosesAnyUse(loop.Body, postUses) {
				for _, l := range []ast.Expr{loop.Key, loop.Value} {
					if l != nil && assignLHSMayInvalidateTarget(info, scope, l, nil, target) {
						found = true
						return false
					}
				}
				if inspectInvalidatingNodes(info, scope, loop.Body, token.NoPos, target) {
					found = true
					return false
				}
			}
		}
		return true
	})
	return found
}

func forLoopEnclosesAnyUse(loop *ast.ForStmt, postUses []guardUseLoc) bool {
	for _, u := range postUses {
		if !u.pos.IsValid() || u.pos < loop.Pos() || u.pos >= loop.End() {
			continue
		}
		if loop.Init != nil && u.pos >= loop.Init.Pos() && u.pos < loop.Init.End() {
			continue
		}
		return true
	}
	return false
}

func nodeEnclosesAnyUse(node ast.Node, postUses []guardUseLoc) bool {
	if node == nil {
		return false
	}
	for _, u := range postUses {
		if u.pos.IsValid() && u.pos >= node.Pos() && u.pos < node.End() {
			return true
		}
	}
	return false
}

func inspectInvalidatingNodes(
	info *types.Info,
	scope *funcScopeInfo,
	root ast.Node,
	maxPos token.Pos,
	target guardPath,
) bool {
	if root == nil {
		return false
	}
	found := false
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if maxPos.IsValid() && n.Pos().IsValid() && n.Pos() >= maxPos {
			return false
		}
		if call, ok := n.(*ast.CallExpr); ok && len(call.Args) == 2 && isErrorsAsTargetAddr(info, call, call.Args[1]) {
			if isPackageScopeVar(target.root) {
				found = true
				return false
			}
			if inspectInvalidatingNodes(info, scope, call.Fun, maxPos, target) ||
				inspectInvalidatingNodes(info, scope, call.Args[0], maxPos, target) {
				found = true
			}
			return false
		}
		// An AssignStmt or IncDecStmt writes its LHS only after evaluating RHS
		// (at End()); if maxPos lies inside the statement (e.g. `n = n.Next`),
		// the LHS write occurs after the use rather than invalidating before it.
		switch n.(type) {
		case *ast.AssignStmt, *ast.IncDecStmt:
			if maxPos.IsValid() && n.End().IsValid() && n.End() > maxPos {
				return true
			}
		}
		if nodeMayInvalidateTarget(info, scope, n, target) {
			found = true
			return false
		}
		return true
	})
	return found
}

func nodeMayInvalidateTarget(info *types.Info, scope *funcScopeInfo, n ast.Node, target guardPath) bool {
	switch x := n.(type) {
	case *ast.AssignStmt:
		for i, l := range x.Lhs {
			var rhsExpr ast.Expr
			if len(x.Lhs) == len(x.Rhs) && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) {
				rhsExpr = x.Rhs[i]
			}
			if assignLHSMayInvalidateTarget(info, scope, l, rhsExpr, target) {
				return true
			}
		}
	case *ast.IncDecStmt:
		return assignLHSMayInvalidateTarget(info, scope, x.X, nil, target)
	case *ast.RangeStmt:
		for _, l := range []ast.Expr{x.Key, x.Value} {
			if l != nil && assignLHSMayInvalidateTarget(info, scope, l, nil, target) {
				return true
			}
		}
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			if gp, st := decomposePath(info, x.X); st == pathOK {
				return target.hasPrefix(gp) || target.usesIndexKeyPrefix(gp)
			}
		}
	case *ast.SelectorExpr:
		if gp, ok := exprImplicitlyTakesAddr(info, x); ok {
			return target.hasPrefix(gp) || target.usesIndexKeyPrefix(gp)
		}
	case *ast.CallExpr:
		if isPackageScopeVar(target.root) {
			return true
		}
		return mapMutationCallMayInvalidateTarget(info, x, target)
	}
	return false
}

func assignLHSMayInvalidateTarget(
	info *types.Info,
	scope *funcScopeInfo,
	lhs ast.Expr,
	rhsExpr ast.Expr,
	target guardPath,
) bool {
	switch ul := unwrapParens(lhs).(type) {
	case *ast.SelectorExpr:
		if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
			return fieldWriteMayInvalidatePath(info, scope, ul, rhsExpr, false, target)
		}
	case *ast.IndexExpr:
		if lhsInvalidatesPath(info, lhs, target) {
			return true
		}
		if base, st := decomposePath(info, ul.X); st == pathOK && target.hasStrictPrefix(base) {
			nextSeg := target.segs[len(base.segs)]
			if nextSeg.kind == segIndexConst || nextSeg.kind == segIndexVar || nextSeg.kind == segIndexPath {
				writtenKey, hasConstKey := constantIndexKey(info, ul.Index)
				if !hasConstKey || nextSeg.kind != segIndexConst || nextSeg.indexKey == writtenKey {
					return true
				}
			}
		}
		return false
	case *ast.StarExpr:
		return starWriteMayInvalidatePath(info, scope, ul, target)
	}
	return lhsInvalidatesPath(info, lhs, target)
}

func mapMutationCallMayInvalidateTarget(info *types.Info, call *ast.CallExpr, target guardPath) bool {
	if len(call.Args) == 0 {
		return false
	}
	id, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || (id.Name != "delete" && id.Name != "clear") {
		return false
	}
	if _, isBuiltin := info.ObjectOf(id).(*types.Builtin); !isBuiltin {
		return false
	}
	mapPath, st := resolveGuardPath(info, call.Args[0])
	if st != pathOK || !mapPath.isMap || !target.hasStrictPrefix(mapPath) {
		return false
	}
	nextSeg := target.segs[len(mapPath.segs)]
	if id.Name == "delete" && len(call.Args) >= 2 && nextSeg.kind == segIndexConst {
		if writtenKey, hasConstKey := constantIndexKey(info, call.Args[1]); hasConstKey && nextSeg.indexKey != writtenKey {
			return false
		}
	}
	return true
}

// classifyUnsupportedGuard categorizes out-of-scope nil-equality guards so
// RecallReport transparently reports skipped guards alongside recall metrics.
func classifyUnsupportedGuard(ctx *fileGuardCtx, stmt *ast.IfStmt, facts map[pathID]ptrFacts) string {
	info := ctx.pkg.TypesInfo
	if stmt == nil || !condHasNilEql(info, stmt.Cond) {
		return ""
	}
	if !blockExitsEarly(info, stmt.Body) {
		return ""
	}
	if stmt.Init != nil {
		return "init-statement"
	}
	if stmt.Else != nil {
		return "if-else"
	}
	bin, ok := unwrapParens(stmt.Cond).(*ast.BinaryExpr)
	if !ok {
		return ""
	}
	if bin.Op == token.LOR || bin.Op == token.LAND {
		return "compound-condition"
	}
	if bin.Op != token.EQL {
		return ""
	}
	lhs := otherSideOfNil(info, bin)
	if lhs == nil {
		return ""
	}
	gp, status := resolveGuardPath(info, lhs)
	switch status {
	case pathOK:
		if len(gp.segs) > 0 && effectivePathDepth(ctx, gp, facts) > maxTrackedPathDepth {
			return "path-too-deep"
		}
		if guardExitKind(info, stmt.Body) == "" {
			return "non-return-exit"
		}
		return ""
	case pathTooDeep:
		return "path-too-deep"
	case pathNonStable:
		return "non-stable-path"
	default:
		return ""
	}
}

func condHasNilEql(info *types.Info, expr ast.Expr) bool {
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if bin, ok := n.(*ast.BinaryExpr); ok && bin.Op == token.EQL {
			other := otherSideOfNil(info, bin)
			if other != nil && isPtrOrMapType(info.TypeOf(other)) {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func otherSideOfNil(info *types.Info, bin *ast.BinaryExpr) ast.Expr {
	if isNilExpr(info, bin.Y) {
		return unwrapParens(bin.X)
	}
	if isNilExpr(info, bin.X) {
		return unwrapParens(bin.Y)
	}
	return nil
}
