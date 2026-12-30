package corpus

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/cfg"
)

// IneligibleGuard records a standalone nil guard excluded from recall scoring
// because nilguard is not expected to report a diagnostic when it is deleted
// (for example, trusted types, non-nil origins, or redundant guards).
type IneligibleGuard struct {
	Site   GuardSite
	Reason string
}

const (
	unsupportedUntrackedControlFlow           = "untracked-control-flow"
	unsupportedNonInheritableClosureOnlyDeref = "non-inheritable-closure-only-deref"
	unsupportedUnclassifiedUse                = "unclassified-use"
	unsupportedSyncIIFECallerUse              = "sync-iife-caller-use"
	unsupportedTypeParameterGuard             = "type-parameter-guard"
	ineligiblePassOnly                        = "pass-only"
	ineligibleNoSubsequentUse                 = "no-subsequent-use"
	ineligibleInfeasibleBranch                = "infeasible-branch"
)

func classifyPreGuardIneligibility(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	target guardPath,
	facts map[pathID]ptrFacts,
) string {
	pf := facts[ctx.paths.intern(target)]
	if !pathHasLocalNilEvidence(ctx, target, facts) && !target.isMapLookup() {
		if reason := trustedTypeReason(target.typ, ctx.trustedTypes); reason != "" {
			if !hasOtherQualifyingNilCheckInFunc(ctx, guardStmt, target, facts) {
				return reason
			}
		}
	}
	if !isProvenNonNil(pf) {
		if reason := trustedPathReason(ctx, target, facts); reason != "" {
			if !hasOtherQualifyingNilCheckInFunc(ctx, guardStmt, target, facts) {
				return reason
			}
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
	if !pf.knownNil {
		if cHard, cSoft := containerAllElemsStateForIndexPath(ctx, target, facts); cHard || cSoft {
			return "all-non-nil container element"
		}
	}
	if !ctx.disableNoLint && ctx.funcSuppressed {
		return "suppressed by nolint"
	}
	return ""
}

type funcQualifyingNilCheck struct {
	block   *cfg.Block
	nodeIdx int
	path    guardPath
}

// hasOtherQualifyingNilCheckInFunc reports whether the innermost enclosing
// function body contains another qualifying nil check on target (or a live
// must-equal alias) — excluding guardStmt itself and nested FuncLit bodies —
// related to guardStmt as a non-invalidated prior (a), post-use (b), or
// disjoint sibling-branch (c) check with no dominating write separating them
// (Policy §3 trusted-types override & §5 [R-CHECK]).
func hasOtherQualifyingNilCheckInFunc(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	target guardPath,
	facts map[pathID]ptrFacts,
) bool {
	if ctx == nil || guardStmt == nil || ctx.funcScope == nil || ctx.funcScope.body == nil {
		return false
	}
	sc := ctx.funcScope.ensureCFG()
	if sc == nil || sc.graph == nil || len(sc.graph.Blocks) == 0 {
		return false
	}
	info := ctx.pkg.TypesInfo
	matchPaths := eqAliasPaths(ctx, target, facts)
	if len(matchPaths) == 0 {
		return false
	}

	switchNilCaseTags := collectSwitchNilCaseTags(info, ctx.funcScope.body)
	var guardBlock *cfg.Block
	guardNodeIdx := -1
	var otherChecks []funcQualifyingNilCheck

	for _, b := range sc.graph.Blocks {
		if b == nil || !b.Live {
			continue
		}
		for idx, node := range b.Nodes {
			if node == nil {
				continue
			}
			if guardBlock == nil && node == guardStmt.Cond {
				guardBlock = b
				guardNodeIdx = idx
				continue
			}
			if expr, ok := node.(ast.Expr); ok && !nodeInsideStmt(node, guardStmt) {
				if tagExpr := switchNilCaseTags[expr]; tagExpr != nil {
					if tp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, tagExpr)); st == pathOK {
						if matched, ok := matchingGuardPath(tp, matchPaths); ok {
							otherChecks = append(otherChecks, funcQualifyingNilCheck{
								block:   b,
								nodeIdx: idx,
								path:    matched,
							})
						}
					}
				}
			}
			for _, matched := range collectQualifyingNilChecksInNode(info, node, guardStmt, matchPaths) {
				otherChecks = append(otherChecks, funcQualifyingNilCheck{
					block:   b,
					nodeIdx: idx,
					path:    matched,
				})
			}
		}
	}
	if guardBlock == nil || len(otherChecks) == 0 {
		return false
	}

	entry := sc.graph.Blocks[0]
	for _, oc := range otherChecks {
		// (b) Post-use check: write-free path from guard fallthrough to oc.
		if len(guardBlock.Succs) >= 2 && guardBlock.Succs[1] != nil && guardBlock.Succs[1].Live {
			if cfgCanReachWriteFree(info, ctx.funcScope, guardBlock.Succs[1], -1, oc.block, oc.nodeIdx, nil, target, oc.path) {
				return true
			}
		}
		// (a) Prior non-invalidated check (excluding loop-carried back-edges
		// reachable only after passing through guardStmt).
		if oc.block == guardBlock {
			if oc.nodeIdx < guardNodeIdx && !cfgBlockRangeHasWrite(info, ctx.funcScope, guardBlock, oc.nodeIdx+1, guardNodeIdx, target, oc.path) {
				return true
			}
		} else if cfgBlockReachableAvoiding(entry, oc.block, guardBlock) {
			if cfgCanReachWriteFree(info, ctx.funcScope, oc.block, oc.nodeIdx, guardBlock, guardNodeIdx, nil, target, oc.path) {
				return true
			}
		}
		// (c) Disjoint sibling-branch check: a live branch split with distinct
		// successors reaching guardStmt and oc write-free.
		for _, split := range sc.graph.Blocks {
			if split == nil || !split.Live || len(split.Succs) < 2 || split == guardBlock || split == oc.block {
				continue
			}
			for i, succA := range split.Succs {
				if succA == nil || !succA.Live {
					continue
				}
				if !cfgCanReachWriteFree(info, ctx.funcScope, succA, -1, guardBlock, guardNodeIdx, oc.block, target, oc.path) {
					continue
				}
				for j, succB := range split.Succs {
					if i == j || succB == nil || !succB.Live || succB == succA {
						continue
					}
					if cfgCanReachWriteFree(info, ctx.funcScope, succB, -1, oc.block, oc.nodeIdx, guardBlock, target, oc.path) {
						return true
					}
				}
			}
		}
	}
	return false
}

func collectSwitchNilCaseTags(info *types.Info, body *ast.BlockStmt) map[ast.Expr]ast.Expr {
	if body == nil {
		return nil
	}
	var out map[ast.Expr]ast.Expr
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.SwitchStmt:
			if x.Tag != nil && x.Body != nil {
				for _, item := range x.Body.List {
					cc, ok := item.(*ast.CaseClause)
					if !ok {
						continue
					}
					for _, cond := range cc.List {
						if isExplicitNilExpr(info, cond) {
							if out == nil {
								out = make(map[ast.Expr]ast.Expr)
							}
							out[cond] = x.Tag
						}
					}
				}
			}
		}
		return true
	})
	return out
}

func nodeInsideStmt(n ast.Node, stmt ast.Stmt) bool {
	if n == nil || stmt == nil || !n.Pos().IsValid() || !stmt.Pos().IsValid() || !stmt.End().IsValid() {
		return false
	}
	return n.Pos() >= stmt.Pos() && n.Pos() < stmt.End()
}

func matchingGuardPath(candidate guardPath, targets []guardPath) (guardPath, bool) {
	for _, t := range targets {
		if candidate.equal(t) {
			return t, true
		}
	}
	return guardPath{}, false
}

func collectQualifyingNilChecksInNode(
	info *types.Info,
	node ast.Node,
	excludeStmt ast.Stmt,
	matchPaths []guardPath,
) []guardPath {
	if node == nil {
		return nil
	}
	var bareExprStmtCall *ast.CallExpr
	if es, ok := node.(*ast.ExprStmt); ok {
		if call, ok := unwrapParens(es.X).(*ast.CallExpr); ok {
			bareExprStmtCall = call
		}
	}
	var out []guardPath
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || nodeInsideStmt(n, excludeStmt) {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.BinaryExpr:
			if x.Op == token.EQL || x.Op == token.NEQ {
				if other := otherSideOfExplicitNil(info, x); other != nil {
					if gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, other)); st == pathOK {
						if matched, ok := matchingGuardPath(gp, matchPaths); ok && !containsGuardPath(out, matched) {
							out = append(out, matched)
						}
					}
				}
			}
		case *ast.CallExpr:
			isBareStmt := x == bareExprStmtCall
			if gp, ok := matchTestifyNilCheckTarget(info, x, isBareStmt); ok {
				if matched, ok := matchingGuardPath(gp, matchPaths); ok && !containsGuardPath(out, matched) {
					out = append(out, matched)
				}
			}
		}
		return true
	})
	return out
}

func matchTestifyNilCheckTarget(info *types.Info, call *ast.CallExpr, isBareExprStmt bool) (guardPath, bool) {
	if info == nil || call == nil {
		return guardPath{}, false
	}
	fn := calledFunc(info, call.Fun)
	if fn == nil || fn.Pkg() == nil {
		return guardPath{}, false
	}
	pkgPath := fn.Pkg().Path()
	isRequire := pkgPath == "github.com/stretchr/testify/require" || strings.HasSuffix(pkgPath, "/stretchr/testify/require")
	isAssert := pkgPath == "github.com/stretchr/testify/assert" || strings.HasSuffix(pkgPath, "/stretchr/testify/assert")
	if !isRequire && (!isAssert || isBareExprStmt) {
		return guardPath{}, false
	}
	name := fn.Name()
	if !strings.HasPrefix(name, "NotNil") && !strings.HasPrefix(name, "Nil") {
		return guardPath{}, false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok {
		return guardPath{}, false
	}
	argIdx := 1
	if sig.Recv() != nil {
		argIdx = 0
	}
	if argIdx >= len(call.Args) {
		return guardPath{}, false
	}
	gp, st := resolveGuardPath(info, unwrapTransparentPtrConv(info, call.Args[argIdx]))
	return gp, st == pathOK
}

func cfgBlockReachableAvoiding(start, dst, avoid *cfg.Block) bool {
	if start == nil || dst == nil || start == avoid {
		return false
	}
	if start == dst {
		return true
	}
	visited := map[*cfg.Block]bool{start: true}
	queue := []*cfg.Block{start}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, succ := range cur.Succs {
			if succ == nil || !succ.Live || succ == avoid || visited[succ] {
				continue
			}
			if succ == dst {
				return true
			}
			visited[succ] = true
			queue = append(queue, succ)
		}
	}
	return false
}

func cfgCanReachWriteFree(
	info *types.Info,
	scope *funcScopeInfo,
	startBlock *cfg.Block,
	startAfterIdx int,
	dstBlock *cfg.Block,
	dstBeforeIdx int,
	avoidBlock *cfg.Block,
	target guardPath,
	chkPath guardPath,
) bool {
	if startBlock == nil || dstBlock == nil || !startBlock.Live || startBlock == avoidBlock {
		return false
	}
	rangeStart := startAfterIdx + 1
	if startAfterIdx < 0 {
		rangeStart = -1
	}
	if startBlock == dstBlock && startAfterIdx < dstBeforeIdx {
		if !cfgBlockRangeHasWrite(info, scope, startBlock, rangeStart, dstBeforeIdx, target, chkPath) {
			return true
		}
	}
	if cfgBlockRangeHasWrite(info, scope, startBlock, rangeStart, len(startBlock.Nodes), target, chkPath) {
		return false
	}
	visited := make(map[*cfg.Block]bool)
	queue := make([]*cfg.Block, 0, len(startBlock.Succs))
	for _, succ := range startBlock.Succs {
		if succ == nil || !succ.Live || succ == avoidBlock || visited[succ] {
			continue
		}
		visited[succ] = true
		queue = append(queue, succ)
	}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		if cur == dstBlock {
			if !cfgBlockRangeHasWrite(info, scope, cur, -1, dstBeforeIdx, target, chkPath) {
				return true
			}
		}
		if cfgBlockRangeHasWrite(info, scope, cur, -1, len(cur.Nodes), target, chkPath) {
			continue
		}
		for _, succ := range cur.Succs {
			if succ == nil || !succ.Live || succ == avoidBlock || visited[succ] {
				continue
			}
			visited[succ] = true
			queue = append(queue, succ)
		}
	}
	return false
}

// cfgBlockRangeHasWrite reports whether executing b from startIdx (or block
// entry when startIdx < 0) up to endIdx (exclusive) performs an invalidating
// write to target or chkPath.
func cfgBlockRangeHasWrite(
	info *types.Info,
	scope *funcScopeInfo,
	b *cfg.Block,
	startIdx int,
	endIdx int,
	target guardPath,
	chkPath guardPath,
) bool {
	if b == nil {
		return false
	}
	checkBoth := !chkPath.equal(target)
	if startIdx < 0 {
		if b.Kind == cfg.KindRangeLoop {
			if rs, ok := b.Stmt.(*ast.RangeStmt); ok {
				for _, l := range []ast.Expr{rs.Key, rs.Value} {
					if l == nil {
						continue
					}
					if lhsInvalidatesPath(info, l, target) || (checkBoth && lhsInvalidatesPath(info, l, chkPath)) {
						return true
					}
				}
			}
		}
		startIdx = 0
	}
	if endIdx > len(b.Nodes) {
		endIdx = len(b.Nodes)
	}
	for i := startIdx; i < endIdx; i++ {
		if cfgNodeWritesPath(info, scope, b.Nodes[i], target) {
			return true
		}
		if checkBoth && cfgNodeWritesPath(info, scope, b.Nodes[i], chkPath) {
			return true
		}
	}
	return false
}

func cfgNodeWritesPath(info *types.Info, scope *funcScopeInfo, node ast.Node, target guardPath) bool {
	if node == nil {
		return false
	}
	written := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || written {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.AssignStmt:
			isDirect := (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) && len(x.Lhs) == len(x.Rhs)
			for i, lhs := range x.Lhs {
				var rhsExpr ast.Expr
				if isDirect {
					rhsExpr = x.Rhs[i]
					if selfPath, ok := isDirectSelfAppend(info, lhs, rhsExpr); ok && target.hasStrictPrefix(selfPath) {
						continue
					}
				}
				if lhsInvalidatesPath(info, lhs, target) ||
					assignLHSMayInvalidateTarget(info, scope, lhs, rhsExpr, false, target) {
					written = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if lhsInvalidatesPath(info, x.X, target) ||
				assignLHSMayInvalidateTarget(info, scope, x.X, nil, false, target) {
				written = true
				return false
			}
		case *ast.CallExpr:
			if mapMutationCallMayInvalidateTarget(info, x, target) {
				written = true
				return false
			}
			if targetVar := matchErrorsAsTarget(info, x); targetVar != nil {
				if target.root == targetVar || target.usesIndexVar(targetVar) {
					written = true
					return false
				}
			}
			if gp, ok := exprImplicitlyTakesAddr(info, x.Fun); ok {
				if target.hasPrefix(gp) || target.usesIndexKeyPrefix(gp) {
					written = true
					return false
				}
			}
			for _, arg := range x.Args {
				if isErrorsAsTargetAddr(info, x, arg) {
					continue
				}
				if u, ok := unwrapParens(arg).(*ast.UnaryExpr); ok && u.Op == token.AND {
					if gp, st := decomposePath(info, u.X); st == pathOK {
						if target.hasPrefix(gp) || target.usesIndexKeyPrefix(gp) {
							written = true
							return false
						}
					}
				}
			}
		}
		return true
	})
	return written
}

func classifyPostGuardIneligibility(
	ctx *fileGuardCtx,
	target guardPath,
	initialAliases []guardPath,
	facts map[pathID]ptrFacts,
	trailing []ast.Stmt,
	postRes postUseResult,
	hasDirect bool,
	hasClosure bool,
) string {
	info := ctx.pkg.TypesInfo
	if !hasDirect && hasClosure && len(postRes.postUses) == 0 && !postRes.sawInheritableClosureUse {
		if postRes.sawUntrackedControlFlow {
			return unsupportedUntrackedControlFlow
		}
		if reason := postGuardDominatedReason(info, trailing, initialAliases); reason != "" {
			return reason
		}
		if postRes.sawGuardedUse {
			return "subsequent dereference independently nil-guarded"
		}
		if postRes.sawReassignedBeforeUse {
			return "reassigned before dereference"
		}
		if postRes.sawUnguardedSiblingUse {
			return "non-dominating branch guard: sibling path reaches use unguarded"
		}
		if stmtListHasNonPanickingUseAliasesWithNilSafe(info, trailing, initialAliases, ctx.pkgNilSafeMethods) {
			return "only used in non-panicking operation"
		}
		return unsupportedNonInheritableClosureOnlyDeref
	}
	if len(postRes.postUses) > 0 || !postRes.sawUntrackedControlFlow {
		if masked := firstMaskingOuterPrefix(ctx, target, facts, postRes.postUses); masked != "" {
			return "outer pointer prefix " + masked + " is unguarded"
		}
	}
	if !ctx.disableNoLint && isGuardSuppressedByNoLint(ctx, postRes.postUses) {
		return "suppressed by nolint"
	}
	if reason := postGuardIneligibleReason(info, trailing, initialAliases, postRes); reason != "" {
		if reason == unsupportedUnclassifiedUse && stmtListHasNonPanickingUseAliasesWithNilSafe(info, trailing, initialAliases, ctx.pkgNilSafeMethods) {
			return "only used in non-panicking operation"
		}
		return reason
	}
	return ""
}

// firstMaskingOuterPrefix reports an unguarded outer pointer prefix masking
// target (or every post-guard use via a must-equal copy alias) only when ZERO
// unmasked, non-suppressed post-guard uses remain after accounting for
// intervening prefix dereferences and guards.
func firstMaskingOuterPrefix(
	ctx *fileGuardCtx,
	target guardPath,
	facts map[pathID]ptrFacts,
	postUses []guardUseLoc,
) string {
	prefixes := target.strictPointerPrefixes()
	firstUnsafe := ""
	for _, pref := range prefixes {
		if !isPathGuaranteedSafe(ctx, pref, facts) {
			firstUnsafe = pref.display
			break
		}
	}
	if firstUnsafe == "" {
		// Even when target itself has no unsafe prefixes (for example, bare
		// local `u` linked via must-equal copy alias to `r.cfg`), check if
		// every non-suppressed post-use is masked by an unguarded outer prefix.
		if len(postUses) == 0 {
			return ""
		}
		aliasMaskedBy := ""
		for _, u := range postUses {
			if !ctx.disableNoLint && (u.funcSuppressed || (ctx.noLint != nil && ctx.noLint.hasLine(u.pos))) {
				continue
			}
			if !u.masked {
				return ""
			}
			if aliasMaskedBy == "" {
				aliasMaskedBy = u.maskedBy
			}
		}
		return aliasMaskedBy
	}
	for _, u := range postUses {
		if u.masked {
			continue
		}
		if !ctx.disableNoLint && (u.funcSuppressed || (ctx.noLint != nil && ctx.noLint.hasLine(u.pos))) {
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
	if len(postUses) == 0 {
		return false
	}
	sawSuppressed := false
	for _, u := range postUses {
		if u.suppressed || u.funcSuppressed || (ctx.noLint != nil && ctx.noLint.hasLine(u.pos)) {
			sawSuppressed = true
			continue
		}
		if u.invalidated || u.masked {
			continue
		}
		return false
	}
	return sawSuppressed
}

func postGuardIneligibleReason(info *types.Info, trailing []ast.Stmt, initialAliases []guardPath, postRes postUseResult) string {
	if len(postRes.postUses) > 0 {
		return ""
	}
	if postRes.sawUntrackedControlFlow {
		return unsupportedUntrackedControlFlow
	}
	if reason := postGuardDominatedReason(info, trailing, initialAliases); reason != "" {
		return reason
	}
	if postRes.sawGuardedUse {
		return "subsequent dereference independently nil-guarded"
	}
	if postRes.sawReassignedBeforeUse {
		return "reassigned before dereference"
	}
	if postRes.sawUnguardedSiblingUse {
		return "non-dominating branch guard: sibling path reaches use unguarded"
	}
	return unsupportedUnclassifiedUse
}

func stmtHasGotoOrLabel(stmt ast.Stmt) bool {
	found := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.LabeledStmt:
			found = true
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

func postGuardDominatedReason(info *types.Info, trailing []ast.Stmt, initialAliases []guardPath) string {
	aliases := slices.Clone(initialAliases)
	var lastReassignReason string
	sawGuard := false
	for _, stmt := range trailing {
		if stmtHasGotoOrLabel(stmt) {
			return ""
		}
		if allPathsGuardedByStmt(info, stmt, aliases) {
			return "redundant before subsequent nil check"
		}
		if reason, allReassigned := stmtReassignsAllPaths(info, stmt, aliases); allReassigned {
			return reason
		}
		if stmtHasUseAliases(info, stmt, aliases, nil) || stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{stmt}, aliases) {
			return ""
		}
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			var derived []guardPath
			if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs) {
				derived = deriveCopyAliasesForAssign(info, s.Lhs, s.Rhs, aliases)
			}
			aliases = filterUnreassignedPaths(info, s.Lhs, s.Rhs, s.Tok, aliases, &lastReassignReason)
			aliases = appendUniquePaths(aliases, derived)
		case *ast.DeclStmt:
			aliases = addDeclCopyAliases(info, s, aliases)
		case *ast.IncDecStmt:
			aliases = filterUnreassignedPaths(info, []ast.Expr{s.X}, nil, token.INC, aliases, &lastReassignReason)
		case *ast.IfStmt:
			before := len(aliases)
			aliases = filterUnguardedPaths(info, s, aliases)
			if len(aliases) < before {
				sawGuard = true
			}
		}
		if len(aliases) == 0 {
			if lastReassignReason != "" {
				return lastReassignReason
			}
			if sawGuard {
				return "redundant before subsequent nil check"
			}
			break
		}
	}
	return ""
}

func containsGuardPath(paths []guardPath, target guardPath) bool {
	for _, p := range paths {
		if p.equal(target) {
			return true
		}
	}
	return false
}

func appendUniquePaths(base, extra []guardPath) []guardPath {
	for _, p := range extra {
		if !containsGuardPath(base, p) {
			base = append(base, p)
		}
	}
	return base
}

func allPathsGuardedByStmt(info *types.Info, stmt ast.Stmt, paths []guardPath) bool {
	if len(paths) == 0 {
		return false
	}
	for _, p := range paths {
		if !isDominatingEarlyNilGuard(info, stmt, p) {
			return false
		}
	}
	return true
}

func stmtReassignsAllPaths(info *types.Info, stmt ast.Stmt, paths []guardPath) (string, bool) {
	if len(paths) == 0 {
		return "", false
	}
	var origin string
	for _, p := range paths {
		orig, reassigned := stmtReassignsPath(info, stmt, p)
		if !reassigned {
			return "", false
		}
		if orig != "" && origin == "" {
			origin = orig
		}
	}
	if origin != "" {
		return "reassigned to " + origin + " before dereference", true
	}
	return "reassigned before dereference", true
}

func filterUnreassignedPaths(
	info *types.Info,
	lhs, rhs []ast.Expr,
	tok token.Token,
	paths []guardPath,
	lastReason *string,
) []guardPath {
	isDirect := (tok == token.ASSIGN || tok == token.DEFINE) && len(lhs) == len(rhs)
	out := make([]guardPath, 0, len(paths))
	for _, p := range paths {
		reassigned := false
		var origin string
		for i, l := range lhs {
			if isDirect {
				if selfPath, ok := isDirectSelfAppend(info, l, rhs[i]); ok && p.hasStrictPrefix(selfPath) {
					continue
				}
			}
			if lhsInvalidatesPath(info, l, p) {
				reassigned = true
				if isDirect && exprMatchesPath(info, l, p) {
					origin = guaranteedNonNilOrigin(info, rhs[i])
				}
				break
			}
		}
		if reassigned {
			if origin != "" {
				*lastReason = "reassigned to " + origin + " before dereference"
			} else {
				*lastReason = "reassigned before dereference"
			}
			continue
		}
		out = append(out, p)
	}
	return out
}

func filterUnguardedPaths(info *types.Info, stmt *ast.IfStmt, paths []guardPath) []guardPath {
	out := make([]guardPath, 0, len(paths))
	for _, p := range paths {
		if isDominatingEarlyNilGuard(info, stmt, p) {
			continue
		}
		out = append(out, p)
	}
	return out
}

// deriveCopyAliasesForAssign finds direct or prefix-rebased copy paths (such as
// `u := req.User`, `r := req`, `cfg := *in`, `p := &cfg`) created by a direct
// assignment from any path in active.
func deriveCopyAliasesForAssign(info *types.Info, lhs, rhs []ast.Expr, active []guardPath) []guardPath {
	var added []guardPath
	if len(lhs) == 2 && len(rhs) == 1 && isMapLookupExpr(info, rhs[0]) {
		if isBlankIdent(unwrapParens(lhs[0])) {
			return nil
		}
		elemPath, ok := resolveCommaOkMapElemPath(info, rhs[0])
		if !ok {
			return nil
		}
		if lhsInvalidatesPath(info, lhs[0], elemPath) || lhsInvalidatesPath(info, lhs[1], elemPath) {
			return nil
		}
		if dst, st := resolveGuardPath(info, lhs[0]); st == pathOK && dst.isMap == elemPath.isMap {
			for _, ap := range active {
				if ap.equal(elemPath) && !containsGuardPath(active, dst) && !containsGuardPath(added, dst) {
					added = append(added, dst)
				}
			}
		}
		return added
	}
	if len(lhs) != len(rhs) {
		return nil
	}
	for i, l := range lhs {
		if isBlankIdent(unwrapParens(l)) {
			continue
		}
		r := unwrapTransparentPtrConv(info, rhs[i])
		for _, ap := range active {
			if exprMatchesPath(info, r, ap) {
				if dst, st := resolveGuardPath(info, l); st == pathOK && !containsGuardPath(active, dst) && !containsGuardPath(added, dst) {
					added = append(added, dst)
				}
				continue
			}
			if srcBase, hasSrc := copySourceBasePath(info, r); hasSrc && ap.hasStrictPrefix(srcBase) {
				if dstBase, hasDst := structAssignTargetPath(info, l); hasDst {
					if rebased, ok := dstBase.appendSuffix(ap, len(srcBase.segs)); ok && isPtrOrMapType(rebased.typ) {
						if !containsGuardPath(active, rebased) && !containsGuardPath(added, rebased) {
							added = append(added, rebased)
						}
					}
				}
			}
		}
	}
	return added
}

func addDeclCopyAliases(info *types.Info, decl *ast.DeclStmt, active []guardPath) []guardPath {
	gd, ok := decl.Decl.(*ast.GenDecl)
	if !ok || gd.Tok != token.VAR {
		return active
	}
	for _, spec := range gd.Specs {
		vs, ok := spec.(*ast.ValueSpec)
		if !ok || len(vs.Names) != len(vs.Values) {
			continue
		}
		lhs := make([]ast.Expr, len(vs.Names))
		for i, name := range vs.Names {
			lhs[i] = name
		}
		active = appendUniquePaths(active, deriveCopyAliasesForAssign(info, lhs, vs.Values, active))
	}
	return active
}

func isDominatingEarlyNilGuard(info *types.Info, stmt ast.Stmt, target guardPath) bool {
	ifStmt, ok := stmt.(*ast.IfStmt)
	if !ok || ifStmt.Init != nil || ifStmt.Else != nil {
		return false
	}
	return blockExitsEarlyWithoutGoto(info, ifStmt.Body) &&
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
		if isDirectAssign && len(assign.Lhs) == len(assign.Rhs) {
			if selfPath, ok := isDirectSelfAppend(info, lhs, assign.Rhs[i]); ok && target.hasStrictPrefix(selfPath) {
				continue
			}
		}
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

func stmtListHasNonPanickingUseAliasesWithNilSafe(info *types.Info, stmts []ast.Stmt, aliases []guardPath, nilSafeMethods map[*types.Func]bool) bool {
	cur := slices.Clone(aliases)
	for _, stmt := range stmts {
		for _, p := range cur {
			if stmtHasNonPanickingUseWithNilSafe(info, stmt, p, nilSafeMethods) {
				return true
			}
		}
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && (len(s.Lhs) == len(s.Rhs) || (len(s.Lhs) == 2 && len(s.Rhs) == 1)) {
				cur = appendUniquePaths(cur, deriveCopyAliasesForAssign(info, s.Lhs, s.Rhs, cur))
			}
		case *ast.DeclStmt:
			cur = addDeclCopyAliases(info, s, cur)
		case *ast.BlockStmt:
			if stmtListHasNonPanickingUseAliasesWithNilSafe(info, s.List, cur, nilSafeMethods) {
				return true
			}
		case *ast.IfStmt:
			if s.Body != nil && stmtListHasNonPanickingUseAliasesWithNilSafe(info, s.Body.List, cur, nilSafeMethods) {
				return true
			}
			if s.Else != nil && stmtListHasNonPanickingUseAliasesWithNilSafe(info, []ast.Stmt{s.Else}, cur, nilSafeMethods) {
				return true
			}
		}
	}
	return false
}

func stmtHasNonPanickingUseWithNilSafe(info *types.Info, stmt ast.Stmt, target guardPath, nilSafeMethods map[*types.Func]bool) bool {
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
			if calledSels[x] && isNilSafeMethodCallOnPath(info, x, target, nilSafeMethods) {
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

// stmtListHasClosureOnlyUseAliases reports whether any alias (or a copy/alias
// of it, including parameters bound by direct FuncLit invocations) is
// dereferenced/written inside a nested FuncLit anywhere in stmts.
func stmtListHasClosureOnlyUseAliases(info *types.Info, stmts []ast.Stmt, aliases []guardPath) bool {
	cur := slices.Clone(aliases)
	for _, stmt := range stmts {
		found := false
		nonSyncCalls := make(map[*ast.CallExpr]bool)
		ast.Inspect(stmt, func(n ast.Node) bool {
			if n == nil || found {
				return false
			}
			switch x := n.(type) {
			case *ast.GoStmt:
				if x.Call != nil {
					nonSyncCalls[x.Call] = true
				}
			case *ast.DeferStmt:
				if x.Call != nil {
					nonSyncCalls[x.Call] = true
				}
			case *ast.CallExpr:
				if lit, ok := unwrapParens(x.Fun).(*ast.FuncLit); ok && lit.Body != nil {
					litAliases := slices.Clone(cur)
					allowSubPaths := !nonSyncCalls[x]
					for _, pb := range matchDirectFuncLitParamArgs(info, lit.Type, x.Args) {
						arg := unwrapTransparentPtrConv(info, pb.arg)
						paramPath := bareVarPath(pb.param)
						for _, ap := range cur {
							if exprMatchesPath(info, arg, ap) && isPtrOrMapType(paramPath.typ) {
								if !containsGuardPath(litAliases, paramPath) {
									litAliases = append(litAliases, paramPath)
								}
								continue
							}
							if allowSubPaths {
								if srcBase, hasSrc := copySourceBasePath(info, arg); hasSrc && ap.hasStrictPrefix(srcBase) {
									if rebased, ok := paramPath.appendSuffix(ap, len(srcBase.segs)); ok && isPtrOrMapType(rebased.typ) && !containsGuardPath(litAliases, rebased) {
										litAliases = append(litAliases, rebased)
									}
								}
							}
						}
					}
					if stmtListHasUseAliases(info, lit.Body.List, litAliases, nil) ||
						stmtListHasClosureOnlyUseAliases(info, lit.Body.List, litAliases) {
						found = true
						return false
					}
					for _, arg := range x.Args {
						if stmtListHasClosureOnlyUseAliases(info, []ast.Stmt{&ast.ExprStmt{X: arg}}, cur) {
							found = true
							return false
						}
					}
					return false
				}
			case *ast.FuncLit:
				if x.Body == nil {
					return false
				}
				if stmtListHasUseAliases(info, x.Body.List, cur, nil) ||
					stmtListHasClosureOnlyUseAliases(info, x.Body.List, cur) {
					found = true
					return false
				}
				return false
			}
			return true
		})
		if found {
			return true
		}
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			if (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && (len(s.Lhs) == len(s.Rhs) || (len(s.Lhs) == 2 && len(s.Rhs) == 1)) {
				cur = appendUniquePaths(cur, deriveCopyAliasesForAssign(info, s.Lhs, s.Rhs, cur))
			}
		case *ast.DeclStmt:
			cur = addDeclCopyAliases(info, s, cur)
		}
	}
	return false
}

func assignLHSMayInvalidateTarget(
	info *types.Info,
	scope *funcScopeInfo,
	lhs ast.Expr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	return assignLHSMayInvalidateTargetWithEq(info, scope, nil, eqPartition{}, nil, lhs, rhsExpr, rhsNonNil, target)
}

func assignLHSMayInvalidateTargetWithEq(
	info *types.Info,
	scope *funcScopeInfo,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhs ast.Expr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if selfPath, ok := isDirectSelfAppend(info, lhs, rhsExpr); ok {
		if target.hasStrictPrefix(selfPath) {
			return false
		}
		switch ul := unwrapParens(lhs).(type) {
		case *ast.SelectorExpr:
			if sel, hasSel := info.Selections[ul]; hasSel && sel.Kind() == types.FieldVal {
				if fld, isVar := sel.Obj().(*types.Var); isVar {
					if len(target.segs) > 0 && target.segs[len(target.segs)-1].kind == segField && target.segs[len(target.segs)-1].field == fld {
						return fieldWriteMayInvalidatePath(info, scope, ul, nil, false, target)
					}
					return false
				}
			}
		case *ast.IndexExpr:
			if isSliceType(target.typ) {
				return indexWriteMayInvalidatePathWithEq(info, paths, preEq, sliceBases, ul, nil, false, target)
			}
			return false
		}
		return target.equal(selfPath)
	}
	rhsIsNonNil := rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")
	switch ul := unwrapParens(lhs).(type) {
	case *ast.SelectorExpr:
		if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
			if fieldWriteMayInvalidatePath(info, scope, ul, rhsExpr, rhsNonNil, target) {
				return true
			}
		}
		if lp, st := decomposePath(info, ul); st == pathOK && isArrayType(lp.typ) && len(sliceBases) > 0 {
			_, mayAlias := expandSliceStorageAliases(paths, preEq, sliceBases, lp, false)
			if pathInvalidatedByIndexedContainerAliases(target, mayAlias, "", false) {
				return true
			}
		}
		return false
	case *ast.IndexExpr:
		if indexWriteMayInvalidatePathWithEq(info, paths, preEq, sliceBases, ul, rhsExpr, rhsNonNil, target) {
			return true
		}
		if lhsInvalidatesPath(info, lhs, target) {
			if rhsIsNonNil && exprMatchesPath(info, lhs, target) {
				return false
			}
			return true
		}
		return false
	case *ast.StarExpr:
		return starWriteMayInvalidatePath(info, scope, ul, rhsExpr, rhsNonNil, target)
	default:
		if lp, st := decomposePath(info, ul); st == pathOK && isArrayType(lp.typ) && len(sliceBases) > 0 {
			_, mayAlias := expandSliceStorageAliases(paths, preEq, sliceBases, lp, false)
			if pathInvalidatedByIndexedContainerAliases(target, mayAlias, "", false) {
				return true
			}
		}
	}
	return lhsInvalidatesPath(info, lhs, target)
}

func indexWriteMayInvalidatePathWithEq(
	info *types.Info,
	paths *pathTable,
	preEq eqPartition,
	sliceBases map[pathID][]pathID,
	lhsIdx *ast.IndexExpr,
	rhsExpr ast.Expr,
	rhsNonNil bool,
	target guardPath,
) bool {
	if lhsIdx == nil || target.root == nil {
		return false
	}
	if indexWriteMayInvalidatePath(info, lhsIdx, rhsExpr, rhsNonNil, target) {
		return true
	}
	if paths == nil {
		return false
	}
	baseExpr, isInlineSlice := unwrapSliceBaseExpr(info, lhsIdx.X)
	container, st := decomposePath(info, baseExpr)
	if st != pathOK {
		return false
	}
	writtenKey, hasConstKey := constantIndexKey(info, lhsIdx.Index)
	rhsIsNonNil := rhsNonNil || (rhsExpr != nil && guaranteedNonNilOrigin(info, rhsExpr) != "")
	exact, mayAlias := expandSliceStorageAliases(paths, preEq, sliceBases, container, isInlineSlice)
	checkList := func(list []guardPath, useConstKey bool) bool {
		for _, c := range list {
			if !target.hasStrictPrefix(c) {
				continue
			}
			nextSeg := target.segs[len(c.segs)]
			if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
				continue
			}
			if useConstKey && hasConstKey && nextSeg.kind == segIndexConst && nextSeg.indexKey != writtenKey {
				continue
			}
			isElementLevel := len(target.segs) == len(c.segs)+1
			if isElementLevel && rhsIsNonNil {
				continue
			}
			return true
		}
		return false
	}
	if checkList(exact, !isInlineSlice) {
		return true
	}
	return checkList(mayAlias, !isInlineSlice && isMapType(container.typ))
}

// sliceAppendOrCopyAffectedContainers returns the slice/array containers whose
// elements may be overwritten by a builtin `copy(dst, src)` or non-fresh
// `append(alias, elems...)` call:
//   - For `copy`, both exact and mayAlias containers of dst are affected.
//   - For `append`, only mayAlias derived-backing parents/siblings are affected
//     (and fresh/full-cap/0-extra-arg appends affect nothing).
func sliceAppendOrCopyAffectedContainers(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	call *ast.CallExpr,
) (op string, container guardPath, affected []guardPath, ok bool) {
	op, container, ok = resolveSliceAppendOrCopyCall(info, call)
	if !ok {
		return "", guardPath{}, nil, false
	}
	_, isInlineSlice := unwrapSliceBaseExpr(info, call.Args[0])
	exact, mayAlias := expandSliceStorageAliases(paths, eq, sliceBases, container, isInlineSlice)
	if op == "append" {
		if len(call.Args) < 2 || isFreshOrFullCapAppendArg0(info, call.Args[0]) {
			return op, container, nil, true
		}
		return op, container, mayAlias, true
	}
	return op, container, append(exact, mayAlias...), true
}

// pathAffectedBySliceContainerWrite reports whether target is an element or
// deeper sub-path of any container in containers, and whether it is strictly
// at element level (as opposed to a deeper sub-path like `items[0].Profile`).
func pathAffectedBySliceContainerWrite(target guardPath, containers []guardPath) (matched, isElementLevel bool) {
	for _, c := range containers {
		if !target.hasStrictPrefix(c) {
			continue
		}
		nextSeg := target.segs[len(c.segs)]
		if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
			continue
		}
		if len(target.segs) == len(c.segs)+1 {
			return true, true
		}
		return true, false
	}
	return false, false
}

// mapMutationCallMayInvalidateTarget reports whether a builtin `delete(m, k)`,
// `clear(m)`, or Go 1.21+ `clear(slice)` call may invalidate target (strictly
// indexed elements and deeper paths under the cleared/deleted container, never
// the container header itself).
func mapMutationCallMayInvalidateTarget(info *types.Info, call *ast.CallExpr, target guardPath) bool {
	return mapMutationCallMayInvalidateTargetWithEq(info, nil, eqPartition{}, nil, call, target)
}

func mapMutationCallMayInvalidateTargetWithEq(
	info *types.Info,
	paths *pathTable,
	eq eqPartition,
	sliceBases map[pathID][]pathID,
	call *ast.CallExpr,
	target guardPath,
) bool {
	op, container, ok := resolveContainerMutationCall(info, call)
	if !ok {
		return false
	}
	_, isInlineSlice := unwrapSliceBaseExpr(info, call.Args[0])
	exact, mayAlias := expandSliceStorageAliases(paths, eq, sliceBases, container, isInlineSlice)
	checkList := func(list []guardPath, useConstKey bool) bool {
		for _, c := range list {
			if !target.hasStrictPrefix(c) {
				continue
			}
			nextSeg := target.segs[len(c.segs)]
			if nextSeg.kind != segIndexConst && nextSeg.kind != segIndexVar && nextSeg.kind != segIndexPath {
				continue
			}
			if useConstKey && op == "delete" && len(call.Args) >= 2 && nextSeg.kind == segIndexConst {
				if writtenKey, hasConstKey := constantIndexKey(info, call.Args[1]); hasConstKey && nextSeg.indexKey != writtenKey {
					continue
				}
			}
			return true
		}
		return false
	}
	return checkList(exact, true) || checkList(mayAlias, isMapType(container.typ))
}

func nodeMentionsPathOrPrefixExcluding(info *types.Info, node ast.Node, target guardPath, exclude ast.Node) bool {
	if node == nil || target.root == nil {
		return false
	}
	found := false
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if exclude != nil && n == exclude {
			return false
		}
		expr, ok := n.(ast.Expr)
		if !ok {
			return true
		}
		if id, isIdent := expr.(*ast.Ident); isIdent && info.Defs[id] != nil {
			return true
		}
		if gp, st := decomposePath(info, expr); st == pathOK && target.hasPrefix(gp) {
			found = true
			return false
		}
		return true
	})
	return found
}

func isVarDeclaredInsideNode(v *types.Var, node ast.Node) bool {
	if v == nil || node == nil || !v.Pos().IsValid() || !node.Pos().IsValid() || !node.End().IsValid() {
		return false
	}
	return v.Pos() >= node.Pos() && v.Pos() < node.End()
}

func pathSurvivesLoopBackEdge(p guardPath, loopBody *ast.BlockStmt) bool {
	if loopBody == nil {
		return true
	}
	if isVarDeclaredInsideNode(p.root, loopBody) {
		return false
	}
	for _, seg := range p.segs {
		if (seg.kind == segIndexVar || seg.kind == segIndexPath) && isVarDeclaredInsideNode(seg.indexVar, loopBody) {
			return false
		}
	}
	return true
}

func isRegularNonBuiltinCall(info *types.Info, call *ast.CallExpr) bool {
	if call == nil {
		return false
	}
	if tv, ok := info.Types[call.Fun]; ok && tv.IsType() {
		return false
	}
	if _, isBuiltin := resolveBuiltinCallName(info, call); isBuiltin {
		return false
	}
	return true
}

func classifyNodeMentionsExcluding(
	info *types.Info,
	node ast.Node,
	aliases []guardPath,
	exclude ast.Node,
) (sawPassOnly, sawOther bool) {
	if node == nil || len(aliases) == 0 {
		return false, false
	}
	var walk func(n ast.Node)
	walk = func(n ast.Node) {
		if n == nil || sawOther {
			return
		}
		if exclude != nil && n == exclude {
			return
		}
		if call, isCall := n.(*ast.CallExpr); isCall && isRegularNonBuiltinCall(info, call) {
			walk(call.Fun)
			for _, arg := range call.Args {
				if sawOther {
					return
				}
				uarg := unwrapParens(arg)
				if gp, st := decomposePath(info, uarg); st == pathOK {
					matchedExact := false
					for _, target := range aliases {
						if target.equal(gp) {
							matchedExact = true
							break
						}
					}
					if matchedExact {
						sawPassOnly = true
						continue
					}
				}
				walk(arg)
			}
			return
		}
		if expr, ok := n.(ast.Expr); ok {
			if id, isIdent := expr.(*ast.Ident); isIdent && info.Defs[id] != nil {
				return
			}
			if gp, st := decomposePath(info, expr); st == pathOK {
				for _, target := range aliases {
					if target.hasPrefix(gp) {
						sawOther = true
						return
					}
				}
			}
		}
		ast.Inspect(n, func(child ast.Node) bool {
			if child == nil || sawOther {
				return false
			}
			if child == n {
				return true
			}
			walk(child)
			return false
		})
	}
	walk(node)
	return sawPassOnly, sawOther
}

func classifyStmtListMentionsExcluding(
	info *types.Info,
	stmts []ast.Stmt,
	aliases []guardPath,
	exclude ast.Node,
) (sawPassOnly, sawOther bool) {
	for _, stmt := range stmts {
		p, o := classifyNodeMentionsExcluding(info, stmt, aliases, exclude)
		if p {
			sawPassOnly = true
		}
		if o {
			return sawPassOnly, true
		}
	}
	return sawPassOnly, false
}

func classifyLoopBackEdgeMentionsExcluding(
	info *types.Info,
	loop ast.Node,
	aliases []guardPath,
	exclude ast.Node,
) (sawPassOnly, sawOther bool) {
	checkNode := func(n ast.Node) {
		if n == nil || sawOther {
			return
		}
		p, o := classifyNodeMentionsExcluding(info, n, aliases, exclude)
		if p {
			sawPassOnly = true
		}
		if o {
			sawOther = true
		}
	}
	switch s := loop.(type) {
	case *ast.ForStmt:
		checkNode(s.Cond)
		checkNode(s.Post)
		checkNode(s.Body)
	case *ast.RangeStmt:
		checkNode(s.Key)
		checkNode(s.Value)
		checkNode(s.Body)
	}
	return sawPassOnly, sawOther
}

func stmtListMentionsAnyPathOrPrefixExcluding(info *types.Info, stmts []ast.Stmt, aliases []guardPath, exclude ast.Node) bool {
	for _, stmt := range stmts {
		for _, target := range aliases {
			if nodeMentionsPathOrPrefixExcluding(info, stmt, target, exclude) {
				return true
			}
		}
	}
	return false
}

func collectLabelSuffixChains(body *ast.BlockStmt) map[string][][]ast.Stmt {
	chains := make(map[string][][]ast.Stmt)
	var walkList func(list []ast.Stmt, outer [][]ast.Stmt)
	walkList = func(list []ast.Stmt, outer [][]ast.Stmt) {
		for i, stmt := range list {
			cur := stmt
			for {
				ls, ok := cur.(*ast.LabeledStmt)
				if !ok {
					break
				}
				if ls.Label != nil && ls.Label.Name != "" {
					chain := make([][]ast.Stmt, 0, 1+len(outer))
					chain = append(chain, list[i:])
					chain = append(chain, outer...)
					chains[ls.Label.Name] = chain
				}
				cur = ls.Stmt
			}
			nextOuter := outer
			if i+1 < len(list) {
				nextOuter = make([][]ast.Stmt, 0, 1+len(outer))
				nextOuter = append(nextOuter, list[i+1:])
				nextOuter = append(nextOuter, outer...)
			}
			walkBlock := func(b *ast.BlockStmt) {
				if b != nil {
					walkList(b.List, nextOuter)
				}
			}
			walkClauses := func(b *ast.BlockStmt) {
				if b == nil {
					return
				}
				for _, item := range b.List {
					switch cc := item.(type) {
					case *ast.CaseClause:
						walkList(cc.Body, nextOuter)
					case *ast.CommClause:
						walkList(cc.Body, nextOuter)
					}
				}
			}
			switch s := cur.(type) {
			case *ast.BlockStmt:
				walkBlock(s)
			case *ast.IfStmt:
				walkBlock(s.Body)
				if s.Else != nil {
					if eb, ok := s.Else.(*ast.BlockStmt); ok {
						walkBlock(eb)
					} else {
						walkList([]ast.Stmt{s.Else}, nextOuter)
					}
				}
			case *ast.ForStmt:
				walkBlock(s.Body)
			case *ast.RangeStmt:
				walkBlock(s.Body)
			case *ast.SwitchStmt:
				walkClauses(s.Body)
			case *ast.TypeSwitchStmt:
				walkClauses(s.Body)
			case *ast.SelectStmt:
				walkClauses(s.Body)
			}
		}
	}
	if body != nil {
		walkList(body.List, nil)
	}
	return chains
}

func gotoTargetsMentionAnyPath(ctx *fileGuardCtx, guardStmt *ast.IfStmt, startLabels []string, aliases []guardPath) bool {
	if ctx == nil || ctx.funcScope == nil || ctx.funcScope.body == nil || len(startLabels) == 0 || len(aliases) == 0 {
		return false
	}
	info := ctx.pkg.TypesInfo
	labelChains := collectLabelSuffixChains(ctx.funcScope.body)
	visited := make(map[string]bool, len(startLabels))
	queue := make([]string, 0, len(startLabels))
	enqueue := func(lbl string) {
		if lbl != "" && !visited[lbl] {
			visited[lbl] = true
			queue = append(queue, lbl)
		}
	}
	for _, lbl := range startLabels {
		enqueue(lbl)
	}
	for len(queue) > 0 {
		lbl := queue[0]
		queue = queue[1:]
		for _, suffix := range labelChains[lbl] {
			if stmtListMentionsAnyPathOrPrefixExcluding(info, suffix, aliases, guardStmt) {
				return true
			}
			for _, nextLbl := range collectEscapingBranchTargetsExcluding(suffix, guardStmt).gotos {
				enqueue(nextLbl)
			}
			if stmtListExitsEarly(info, suffix) {
				break
			}
		}
	}
	return false
}

func classifyReachableUnsupportedUse(
	ctx *fileGuardCtx,
	guardStmt *ast.IfStmt,
	trailing []ast.Stmt,
	initialAliases []guardPath,
) string {
	return classifyReachableUnsupportedUseOnFrames(ctx, ctx.enclosingFrames, guardStmt, trailing, initialAliases)
}

func classifyReachableUnsupportedUseOnFrames(
	ctx *fileGuardCtx,
	frames []enclosingFrame,
	guardStmt *ast.IfStmt,
	trailing []ast.Stmt,
	initialAliases []guardPath,
) string {
	info := ctx.pkg.TypesInfo
	aliases := collectTrailingDerivedAliases(info, trailing, initialAliases)
	sawPassOnly, sawOther := classifyStmtListMentionsExcluding(info, trailing, aliases, nil)

	var gotos []string
	addGotos := func(labels []string) {
		for _, lbl := range labels {
			if lbl != "" && !slices.Contains(gotos, lbl) {
				gotos = append(gotos, lbl)
			}
		}
	}

	type probeTask struct {
		frameIdx int
		isBreak  bool
		isCont   bool
	}
	var queue []probeTask
	visited := make(map[probeTask]bool)
	enqueue := func(t probeTask) {
		if t.frameIdx < 0 || t.frameIdx >= len(frames) || visited[t] {
			return
		}
		visited[t] = true
		queue = append(queue, t)
	}

	enqueueBranches := func(brs escapingBranchTargets, originIdx int) {
		addGotos(brs.gotos)
		if len(frames) == 0 {
			return
		}
		for _, lbl := range brs.breaks {
			if idx := resolveEnclosingBreakFrame(frames, originIdx, lbl); idx >= 0 {
				enqueue(probeTask{frameIdx: idx, isBreak: true})
			}
		}
		for _, lbl := range brs.continues {
			if idx := resolveEnclosingContinueFrame(frames, originIdx, lbl); idx >= 0 {
				enqueue(probeTask{frameIdx: idx, isCont: true})
			}
		}
	}

	enqueueBranches(collectEscapingBranchTargets(trailing), len(frames)-1)
	if len(frames) > 0 && !stmtListExitsEarly(info, trailing) {
		enqueue(probeTask{frameIdx: len(frames) - 1})
	}

	scanStmtsWithAliases := func(stmts []ast.Stmt, originIdx int, exclude ast.Node, scanAliases []guardPath) {
		if len(scanAliases) > 0 {
			aliases = collectTrailingDerivedAliases(info, stmts, aliases)
			if !sawOther {
				p, o := classifyStmtListMentionsExcluding(info, stmts, scanAliases, exclude)
				if p {
					sawPassOnly = true
				}
				if o {
					sawOther = true
				}
			}
		}
		enqueueBranches(collectEscapingBranchTargetsExcluding(stmts, exclude), originIdx)
	}

	for len(queue) > 0 {
		task := queue[0]
		queue = queue[1:]
		f := frames[task.frameIdx]
		if task.isBreak {
			enqueue(probeTask{frameIdx: task.frameIdx - 1})
			continue
		}
		if task.isCont || f.kind == frameLoop {
			var loopBody *ast.BlockStmt
			switch s := f.loopNode.(type) {
			case *ast.ForStmt:
				loopBody = s.Body
			case *ast.RangeStmt:
				loopBody = s.Body
			}
			var survivingAliases []guardPath
			for _, a := range aliases {
				if pathSurvivesLoopBackEdge(a, loopBody) {
					survivingAliases = append(survivingAliases, a)
				}
			}
			if len(survivingAliases) > 0 && !sawOther {
				p, o := classifyLoopBackEdgeMentionsExcluding(info, f.loopNode, survivingAliases, guardStmt)
				if p {
					sawPassOnly = true
				}
				if o {
					sawOther = true
				}
			}
			if loopBody != nil {
				scanStmtsWithAliases(loopBody.List, task.frameIdx, guardStmt, survivingAliases)
			}
			canExitLoop := true
			if fs, ok := f.loopNode.(*ast.ForStmt); ok {
				if fs.Cond == nil {
					canExitLoop = false
				} else if val, isConst := boolConstValue(info, fs.Cond); isConst && val {
					canExitLoop = false
				}
			}
			if canExitLoop {
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
			}
			continue
		}
		switch f.kind {
		case frameTrailing:
			aliases = collectTrailingDerivedAliases(info, f.stmts, aliases)
			scanStmtsWithAliases(f.stmts, task.frameIdx-1, nil, aliases)
			if !stmtListExitsEarly(info, f.stmts) {
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
			}
		case frameIfBranch, frameSwitchCase, frameSelectCase:
			enqueue(probeTask{frameIdx: task.frameIdx - 1})
		case frameFallthrough:
			for idx := f.caseIdx; idx < len(f.caseClauses); idx++ {
				cc, ok := f.caseClauses[idx].(*ast.CaseClause)
				if !ok {
					break
				}
				aliases = collectTrailingDerivedAliases(info, cc.Body, aliases)
				scanStmtsWithAliases(cc.Body, task.frameIdx-1, nil, aliases)
				if stmtListExitsEarly(info, cc.Body) {
					break
				}
				if caseClauseEndsWithFallthrough(cc.Body) && idx+1 < len(f.caseClauses) {
					continue
				}
				enqueue(probeTask{frameIdx: task.frameIdx - 1})
				break
			}
		}
	}

	if len(gotos) > 0 && gotoTargetsMentionAnyPath(ctx, guardStmt, gotos, aliases) {
		return unsupportedUntrackedControlFlow
	}
	if sawOther {
		return "untracked-subsequent-use"
	}
	if sawPassOnly {
		return ineligiblePassOnly
	}
	return ""
}

func stmtListCanReturnToCaller(info *types.Info, stmts []ast.Stmt) bool {
	if !stmtListExitsEarly(info, stmts) {
		return true
	}
	foundReturn := false
	for _, st := range stmts {
		ast.Inspect(st, func(n ast.Node) bool {
			if n == nil || foundReturn {
				return false
			}
			if _, isLit := n.(*ast.FuncLit); isLit {
				return false
			}
			if _, isRet := n.(*ast.ReturnStmt); isRet {
				foundReturn = true
				return false
			}
			return true
		})
		if foundReturn {
			return true
		}
	}
	return false
}

func hasSyncIIFECallerUse(ctx *fileGuardCtx, trailing []ast.Stmt, initialAliases []guardPath) bool {
	if len(ctx.syncIIFECallers) == 0 || len(initialAliases) == 0 {
		return false
	}
	info := ctx.pkg.TypesInfo
	if !stmtListCanReturnToCaller(info, trailing) {
		return false
	}
	callerAliases := slices.Clone(initialAliases)
	for i := len(ctx.syncIIFECallers) - 1; i >= 0; i-- {
		caller := ctx.syncIIFECallers[i]
		paramBindings := matchDirectFuncLitParamArgs(info, caller.lit.Type, caller.callArgs)
		var nextAliases []guardPath
		for _, a := range callerAliases {
			if isGuardPathCapturedForLit(a, caller.lit) {
				nextAliases = appendUniquePaths(nextAliases, []guardPath{a})
				continue
			}
			for _, pb := range paramBindings {
				paramPath := bareVarPath(pb.param)
				arg := unwrapTransparentPtrConv(info, pb.arg)
				if a.equal(paramPath) {
					if gp, st := resolveGuardPath(info, arg); st == pathOK {
						nextAliases = appendUniquePaths(nextAliases, []guardPath{gp})
					}
					continue
				}
				if a.hasStrictPrefix(paramPath) {
					if srcBase, hasSrc := copySourceBasePath(info, arg); hasSrc {
						if rebased, ok := srcBase.appendSuffix(a, 0); ok && isPtrOrMapType(rebased.typ) {
							nextAliases = appendUniquePaths(nextAliases, []guardPath{rebased})
						}
					}
				}
			}
		}
		if len(nextAliases) == 0 {
			return false
		}
		if len(caller.frames) > 0 && classifyReachableUnsupportedUseOnFrames(ctx, caller.frames, nil, nil, nextAliases) != "" {
			return true
		}
		callerAliases = nextAliases
	}
	return false
}

// classifyUnsupportedGuard categorizes out-of-scope nil-equality guards so
// RecallReport transparently reports skipped guards alongside recall metrics.
// Catch-all invariant: any early-exiting nil-comparison guard (`x == nil` /
// `nil == x`) not admitted by inspectGuardIf that has a subsequent reference
// to x (or any live must-equal copy alias of x, including across reachable
// enclosing continuations or goto targets, or a complex nil-comparison
// condition) is ALWAYS classified under an explicit Unsupported reason rather
// than silently dropped.
func classifyUnsupportedGuard(
	ctx *fileGuardCtx,
	stmt *ast.IfStmt,
	trailing []ast.Stmt,
	facts map[pathID]ptrFacts,
) string {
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
		return "complex-condition"
	}
	if bin.Op == token.LOR || bin.Op == token.LAND {
		return "compound-condition"
	}
	if bin.Op != token.EQL {
		return "complex-condition"
	}
	lhs := otherSideOfNil(info, bin)
	if lhs == nil {
		return "complex-condition"
	}
	gp, status := resolveGuardPath(info, lhs)
	switch status {
	case pathOK:
		if guardExitKind(info, stmt.Body) == "" {
			return "non-return-exit"
		}
		aliases := eqAliasPaths(ctx, gp, facts)
		if reason := classifyReachableUnsupportedUse(ctx, stmt, trailing, aliases); reason != "" && reason != ineligiblePassOnly {
			return reason
		}
		if len(ctx.syncIIFECallers) > 0 && hasSyncIIFECallerUse(ctx, trailing, aliases) {
			return unsupportedSyncIIFECallerUse
		}
		return ""
	case pathTooDeep:
		return "path-too-deep"
	case pathNonStable:
		return "non-stable-path"
	case pathNotPtrOrMap:
		if isPtrOrMapTypeParam(info.TypeOf(lhs)) {
			return unsupportedTypeParameterGuard
		}
		return "complex-condition"
	default:
		return "complex-condition"
	}
}

func isPtrOrMapTypeParam(t types.Type) bool {
	if t == nil {
		return false
	}
	tp, ok := types.Unalias(t).(*types.TypeParam)
	return ok && constraintMatchesType(tp.Constraint(), isPtrOrMapType)
}

func condHasNilEql(info *types.Info, expr ast.Expr) bool {
	found := false
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil || found {
			return false
		}
		if bin, ok := n.(*ast.BinaryExpr); ok && bin.Op == token.EQL {
			other := otherSideOfNil(info, bin)
			if other != nil {
				ot := info.TypeOf(other)
				if isPtrOrMapType(ot) || isPtrOrMapTypeParam(ot) {
					found = true
					return false
				}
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
