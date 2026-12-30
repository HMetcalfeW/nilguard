package analyzer

import (
	"go/ast"
	"go/token"

	"golang.org/x/tools/go/cfg"
)

// isTrustedCanonPath reports whether canonical path p is exempted by
// f.trusted (*net/http.Request, (*net/http.Request).URL, *testing.{T,B,F,M,PB},
// or user-configured TrustedTypes) when no local nil-evidence applies.
func (f *funcFlow) isTrustedCanonPath(p canonPath) bool {
	if f == nil || f.trusted == nil || p.typ == nil {
		return false
	}
	if f.trusted.IsTrustedType(p.typ) {
		return true
	}
	// Built-in (*net/http.Request).URL exemption on decomposed canonical paths
	// (e.g. r.URL.Path, req.URL.Query()). Value net/http.Request is NOT trusted.
	if fld := p.lastField(); fld != nil && fld.Name() == "URL" {
		if fld.Pkg() != nil && stripVendor(fld.Pkg().Path()) == "net/http" && isPointerToNamedType(p.typ, "net/url", "URL") {
			if parent, ok := p.parentPath(); ok && isPointerToNamedType(parent.typ, "net/http", "Request") {
				return true
			}
		}
	}
	return false
}

// isTrustedExpr reports whether non-stable expression expr is exempted by
// f.trusted (e.g. getReq().URL or custom TrustedTypes call results) when no
// local nil-evidence applies. Note: map lookups m[expr] carry inherent
// map-lookup local nil-evidence which always overrides trusted-types.
func (f *funcFlow) isTrustedExpr(expr ast.Expr) bool {
	if f == nil || f.trusted == nil || expr == nil || f.info == nil {
		return false
	}
	e := unwrapParen(expr)
	if idx, isIdx := e.(*ast.IndexExpr); isIdx && isMapType(f.info.TypeOf(idx.X)) {
		return false
	}
	if f.trusted.IsTrustedType(f.info.TypeOf(e)) {
		return true
	}
	if sel, isSel := e.(*ast.SelectorExpr); isSel {
		if f.trusted.IsTrustedField(f.info.Selections[sel]) {
			return true
		}
	}
	return false
}

// classifyPathNilCheck resolves the active [R-CHECK] CheckKind and check line K
// for pid at usePos using [R-CHECK]'s deterministic priority:
//
//	post-use kind (b) > prior kind (a) > sibling-branch kind (c) > none.
func (f *funcFlow) classifyPathNilCheck(pid pathID, usePos token.Pos, ps pathPolicyState, state *flowState, ec *evalCtx) (CheckKind, int) {
	var postLine int
	var sibLine int

	checkTarget := func(targetPID pathID) {
		if !f.hasNilCheck.has(targetPID) || ec == nil || ec.curBlock == nil {
			return
		}
		bLine, cLine := f.findSameValueNilCheckLines(ec.curBlock, ec.curNodeIdx, usePos, targetPID, ec.phase1a)
		if bLine > 0 {
			postLine = minPosLine(postLine, bLine)
		}
		if cLine > 0 {
			sibLine = minPosLine(sibLine, cLine)
		}
	}

	checkTarget(pid)
	f.forEachEffectivePathAlias(*state, pid, func(other pathID, mask linkDemoteMask) {
		if mask.isUndemoted() {
			checkTarget(other)
		}
	})

	if postLine > 0 {
		return CheckPostUse, postLine
	}
	if ps.hasPriorCheck() || state.priorNilCheck.has(pid) || state.transferredPriorCheck.has(pid) {
		line := ps.checkLine
		if line <= 0 {
			line = f.findAnyCheckLineForPath(f.paths.pathOf(pid))
		}
		return CheckDominatingInvalidated, line
	}
	if sibLine > 0 {
		return CheckBranchLocal, sibLine
	}
	return CheckNone, 0
}

// findSameValueNilCheckLines returns (postUseLine, siblingBranchLine) for any
// reachable same-value nil check on pid from (curBlock, curNodeIdx, usePos).
func (f *funcFlow) findSameValueNilCheckLines(curBlock *cfg.Block, curNodeIdx int, usePos token.Pos, pid pathID, feas *phase1aFeasibility) (int, int) {
	if curBlock == nil {
		return 0, 0
	}
	p := f.paths.pathOf(pid)
	if p.root == nil {
		return 0, 0
	}

	// 1. Forward search from usePos -> kind (b) CheckPostUse.
	if pos := f.nodeNilCheckPosAfter(curBlock, curNodeIdx, usePos, p); pos.IsValid() {
		return f.lineOf(pos), 0
	}
	curWrites := curNodeIdx >= 0 && f.nodeWritesPath(curBlock, curNodeIdx, p)
	if curNodeIdx < 0 {
		curWrites = f.blockEntryWritesPath(curBlock, p)
	}
	if !curWrites {
		written := false
		for i := curNodeIdx + 1; i < len(curBlock.Nodes); i++ {
			if pos := f.nodeNilCheckPos(curBlock, i, p); pos.IsValid() {
				return f.lineOf(pos), 0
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
			if pos := f.forwardSearchNilCheckPos(seeds, p, nil, feas); pos.IsValid() {
				return f.lineOf(pos), 0
			}
		}
	}

	// 2. Disjoint sibling-branch search -> kind (c) CheckBranchLocal.
	if f.blockEntryWritesPath(curBlock, p) {
		return 0, 0
	}
	if curNodeIdx > 0 {
		for i := range curNodeIdx {
			if f.nodeWritesPath(curBlock, i, p) {
				return 0, 0
			}
		}
	}
	seeds := f.collectSiblingForwardSeeds(curBlock, pid, p, feas)
	if pos := f.forwardSearchNilCheckPos(seeds, p, curBlock, feas); pos.IsValid() {
		return 0, f.lineOf(pos)
	}
	return 0, 0
}

func (f *funcFlow) forwardSearchNilCheckPos(seeds []*cfg.Block, p canonPath, skip *cfg.Block, feas *phase1aFeasibility) token.Pos {
	if len(seeds) == 0 {
		return token.NoPos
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
	bestPos := token.NoPos
	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		if f.blockEntryWritesPath(blk, p) {
			continue
		}
		written := false
		for i := range blk.Nodes {
			if pos := f.nodeNilCheckPos(blk, i, p); pos.IsValid() {
				bestPos = minPos(bestPos, pos)
				written = true
				break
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
	return bestPos
}

func (f *funcFlow) nodeNilCheckPos(blk *cfg.Block, nodeIdx int, target canonPath) token.Pos {
	if !f.nodeHasNilCheck(blk, nodeIdx, target) {
		return token.NoPos
	}
	return f.extractNilCheckPosInNode(blk.Nodes[nodeIdx], token.NoPos, target)
}

func (f *funcFlow) nodeNilCheckPosAfter(blk *cfg.Block, nodeIdx int, usePos token.Pos, target canonPath) token.Pos {
	if nodeIdx < 0 || nodeIdx >= len(blk.Nodes) || !f.nodeHasNilCheckAfter(blk, nodeIdx, usePos, target) {
		return token.NoPos
	}
	return f.extractNilCheckPosInNode(blk.Nodes[nodeIdx], usePos, target)
}

func (f *funcFlow) extractNilCheckPosInNode(node ast.Node, afterPos token.Pos, target canonPath) token.Pos {
	if node == nil {
		return token.NoPos
	}
	best := token.NoPos
	ast.Inspect(node, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		switch x := n.(type) {
		case *ast.BinaryExpr:
			if (x.Op == token.EQL || x.Op == token.NEQ) && (!afterPos.IsValid() || x.Pos() > afterPos) {
				if p, st := resolveNilComparePath(f.info, x.X); st == pathOK && p.equal(target) && isNilForCompareType(f.info, p.typ, x.Y) {
					best = minPos(best, x.Pos())
				} else if p, st := resolveNilComparePath(f.info, x.Y); st == pathOK && p.equal(target) && isNilForCompareType(f.info, p.typ, x.X) {
					best = minPos(best, x.Pos())
				}
			}
		case *ast.CallExpr:
			if !afterPos.IsValid() || x.Pos() > afterPos {
				kind, arg := classifyTestifyCall(f.info, x)
				if kind >= testifyRequireNotNil && kind <= testifyRequireNil && arg != nil {
					if p, st := resolveNilComparePath(f.info, arg); st == pathOK && p.equal(target) {
						best = minPos(best, x.Pos())
					}
				}
			}
		}
		return true
	})
	if !best.IsValid() {
		return node.Pos()
	}
	return best
}

func (f *funcFlow) findAnyCheckLineForPath(target canonPath) int {
	if f == nil || f.funcDecl == nil && f.funcType == nil || target.root == nil {
		return 0
	}
	var root ast.Node
	if f.funcDecl != nil && f.funcDecl.Body != nil {
		root = f.funcDecl.Body
	}
	if root == nil {
		return 0
	}
	pos := f.extractNilCheckPosInNode(root, token.NoPos, target)
	return f.lineOf(pos)
}

// findPrecedingBareAssert inspects statements preceding curNodeIdx in curBlock
// (and dominating single-predecessor blocks without intervening writes) for a
// bare statement-level testify `assert.*` call targeting pid (or its companion),
// selecting [R-MSG] Tier 12's bare-assert sub-templates.
func (f *funcFlow) findPrecedingBareAssert(pid pathID, p canonPath, state flowState, ec *evalCtx) (Tier12SubKind, string, int) {
	if ec == nil || ec.curBlock == nil || p.root == nil {
		return Tier12SubPlain, "", 0
	}
	matchAssertCall := func(call *ast.CallExpr) (Tier12SubKind, string, int) {
		kind, arg := classifyTestifyCall(f.info, call)
		if kind < testifyAssertNotNil || kind > testifyAssertFalse || arg == nil {
			return Tier12SubPlain, "", 0
		}
		fn, _ := calleeFunc(f.info, call)
		methodName := "NotNil"
		if fn != nil {
			methodName = fn.Name()
		}
		line := f.lineOf(call.Pos())
		switch kind {
		case testifyAssertNotNil:
			if ap, st := resolveNilComparePath(f.info, arg); st == pathOK && ap.equal(p) {
				return Tier12SubBareAssertNonNil, methodName, line
			}
		case testifyAssertNil:
			if ap, st := resolveNilComparePath(f.info, arg); st == pathOK && ap.equal(p) {
				return Tier12SubBareAssertNil, methodName, line
			}
			// assert.Nil(t, err) unlocking companion-linked target pid!
			if id := baseIdentOf(arg); id != nil {
				if errObj := f.info.ObjectOf(id); errObj != nil && state.errLinks[errObj].has(pid) {
					return Tier12SubBareAssertNonNil, methodName, line
				}
			}
		case testifyAssertNoError:
			if id := baseIdentOf(arg); id != nil {
				if errObj := f.info.ObjectOf(id); errObj != nil && state.errLinks[errObj].has(pid) {
					return Tier12SubBareAssertNonNil, methodName, line
				}
			}
		case testifyAssertTrue, testifyAssertFalse:
			if bin, isBin := unwrapParen(arg).(*ast.BinaryExpr); isBin && (bin.Op == token.EQL || bin.Op == token.NEQ) {
				var side ast.Expr
				isEq := bin.Op == token.EQL
				if ap, st := resolveNilComparePath(f.info, bin.X); st == pathOK && ap.equal(p) && isNilForCompareType(f.info, ap.typ, bin.Y) {
					side = bin.X
				} else if ap, st := resolveNilComparePath(f.info, bin.Y); st == pathOK && ap.equal(p) && isNilForCompareType(f.info, ap.typ, bin.X) {
					side = bin.Y
				}
				if side != nil {
					assertsNil := (kind == testifyAssertTrue && isEq) || (kind == testifyAssertFalse && !isEq)
					if assertsNil {
						return Tier12SubBareAssertNil, methodName, line
					}
					return Tier12SubBareAssertNonNil, methodName, line
				}
			}
		}
		return Tier12SubPlain, "", 0
	}

	maxIdx := ec.curNodeIdx
	if maxIdx < 0 || maxIdx > len(ec.curBlock.Nodes) {
		maxIdx = len(ec.curBlock.Nodes)
	}
	for i := maxIdx - 1; i >= 0; i-- {
		if f.nodeWritesPath(ec.curBlock, i, p) {
			return Tier12SubPlain, "", 0
		}
		if call := bareTestifyAssertCall(f.info, ec.curBlock.Nodes[i]); call != nil {
			if sub, name, line := matchAssertCall(call); sub != Tier12SubPlain {
				return sub, name, line
			}
		}
	}
	return Tier12SubPlain, "", 0
}

func (f *funcFlow) buildReachingDefCandidates(ps pathPolicyState, p canonPath) []ReachingDefCandidate {
	toks := ps.slot.Unguarded.Tokens()
	out := make([]ReachingDefCandidate, 0, len(toks)+1)
	for _, tok := range toks {
		pos := tok.AssignPos
		if !pos.IsValid() {
			pos = ps.defPos
		}
		if !pos.IsValid() && p.root != nil {
			if isPackageGlobalVar(p.root) {
				pos = f.funcDeclPos()
			} else {
				pos = p.root.Pos()
			}
		}
		line := f.lineOf(pos)
		if line > 0 {
			out = append(out, ReachingDefCandidate{
				Origin:         tok.Kind,
				Pos:            pos,
				Line:           line,
				IsUnprovenEdge: true,
			})
		}
	}
	if ps.defPos.IsValid() {
		if line := f.lineOf(ps.defPos); line > 0 {
			out = append(out, ReachingDefCandidate{
				Pos:            ps.defPos,
				Line:           line,
				IsUnprovenEdge: true,
			})
		}
	}
	return out
}

// buildAndFormatPathDiagnostic constructs a 4-part [R-MSG] DiagFormatRequest
// and formats the final (category, message) pair via FormatDiagnostic.
func (f *funcFlow) buildAndFormatPathDiagnostic(
	pid pathID,
	p canonPath,
	display string,
	pos token.Pos,
	ps pathPolicyState,
	ck CheckKind,
	checkLine int,
	isMapWrite bool,
	state flowState,
	ec *evalCtx,
) (string, string) {
	if display == "" {
		display = p.display
	}
	op := DerefPointer
	if isMapWrite {
		op = DerefMapWrite
	} else if p.isSliceOrArrayIndex() {
		op = DerefSliceIndex
	}

	tier := ps.tier
	t5Sub := ps.tier5Sub
	// Tier 5 proven-nil carve-out: if target is currently knownNil on ALL
	// reaching paths with a direct prior check, unhedged Tier 5 proven-nil wins
	// over Tier 4 ([R-MSG] Tier 4/5 overlap rule).
	if state.knownNil.has(pid) && ck == CheckDominatingInvalidated && !ps.isCheckInvalidated() {
		if tier == TierAuto || tier >= Tier4MayAlias {
			tier = Tier5BranchOrFallThrough
			t5Sub = Tier5SubProvenNil
		}
	}
	if tier == Tier5BranchOrFallThrough && t5Sub == Tier5SubProvenNil && !state.knownNil.has(pid) {
		t5Sub = Tier5SubNilFallThrough
	}

	var t12Sub Tier12SubKind
	var assertName string
	var assertLine int
	if ck == CheckNone && tier == TierAuto {
		t12Sub, assertName, assertLine = f.findPrecedingBareAssert(pid, p, state, ec)
	}

	origins := ps.slot.Unguarded.MsgCandidates()
	if len(origins) == 0 && !ps.slot.Retained.IsEmpty() {
		origins = ReseedUnguardedOrigins(ps.slot.Retained).MsgCandidates()
	}

	var preCap []MsgOriginCandidate
	if !ps.preCaptureRetained.IsEmpty() {
		preCap = ps.preCaptureRetained.MsgCandidates()
	}

	rds := f.buildReachingDefCandidates(ps, p)
	var pathFromLine int
	if tier == Tier8BranchMerge && ps.writeLine > 0 && len(rds) == 0 {
		pathFromLine = ps.writeLine
	}

	req := DiagFormatRequest{
		Target:                   display,
		Op:                       op,
		IsExportedFunc:           f.isExportedFunc || f.inlinedInExportedFunc,
		Strict:                   f.cfg.Strict,
		PathDepth:                p.depth,
		IsCompoundPath:           p.depth > 0,
		IsRangeRead:              ps.isRangeRead,
		CheckKind:                ck,
		CheckLine:                checkLine,
		Tier:                     tier,
		Origins:                  origins,
		PreCaptureOrigins:        preCap,
		FieldAssignedBeforeAlias: ps.fieldAssignedBeforeAlias,
		Tier1Sub:                 ps.tier1Sub,
		Tier1CopyReason:          ps.tier1Reason,
		SourceExpr:               ps.sourceExpr,
		SourceLine:               ps.sourceLine,
		IsPointerIndirection:     ps.isPtrIndirection,
		Tier3Sub:                 ps.tier3Sub,
		Container:                ps.containerDisp,
		CompanionName:            ps.companionName,
		CarriedCheckLine:         ps.carriedCheckLine,
		IsCarriedEnclosingCheck:  ps.isCarriedEnclosingCheck,
		CarriedFallThroughCond:   ps.carriedFallThroughCond,
		Tier4Select:              ps.tier4Sel,
		WriteLine:                ps.writeLine,
		Tier5Sub:                 t5Sub,
		Tier6Sub:                 ps.tier6Sub,
		PrefixBase:               ps.prefixBase,
		PathFromLine:             pathFromLine,
		ReachingDefs:             rds,
		Tier12Sub:                t12Sub,
		AssertName:               assertName,
		AssertLine:               assertLine,
	}
	return FormatDiagnostic(req)
}

// buildAndFormatNonStableDiagnostic formats a 4-part [R-MSG] diagnostic for a
// direct non-stable expression dereference or map write per [R-PATH].
func (f *funcFlow) buildAndFormatNonStableDiagnostic(
	expr ast.Expr,
	entry nonStableEntry,
	isPathCat, isMapWrite, hasLitNil, isCovered, hasCheck, elemContainerNilEv, elemContainerExported bool,
	contFact containerFact,
	contDisp string,
	checkLine, nsWriteLine int,
) (string, string) {
	op := DerefPointer
	if isMapWrite {
		op = DerefMapWrite
	} else if idx, isIdx := unwrapParen(expr).(*ast.IndexExpr); isIdx && !isMapType(f.info.TypeOf(idx.X)) {
		op = DerefSliceIndex
	}

	depth := 0
	if isPathCat {
		depth = 1
	}

	ck := CheckNone
	if hasCheck {
		ck = CheckDominatingInvalidated
		if checkLine <= 0 {
			checkLine = f.lineOf(expr.Pos())
		}
	}

	var origins []MsgOriginCandidate
	tier := TierAuto
	var t1Sub Tier1SubKind
	var t3Sub Tier3SubKind
	var t4Sel Tier4Selector
	var writeLine int

	switch {
	case hasLitNil:
		origins = []MsgOriginCandidate{{
			Kind:                OriginExplicitNilAssign,
			Class:               OriginClassLocalNilEvidence,
			HasLocalNilEvidence: true,
			Pos:                 expr.Pos(),
		}}
		if hasCheck {
			tier = Tier1Untracked
			if entry.isMapLookup {
				t1Sub = Tier1DirectUncoveredMapOtherCheck
			} else if entry.isCall {
				t1Sub = Tier1DirectCheckedCall
			} else {
				t1Sub = Tier1DirectCheckedExpr
			}
		}

	case entry.isMapLookup:
		origins = []MsgOriginCandidate{{
			Kind:                OriginNonStableMapLookup,
			Class:               OriginClassLocalNilEvidence,
			HasLocalNilEvidence: true,
			Pos:                 expr.Pos(),
		}}
		if isCovered {
			tier = Tier1Untracked
			t1Sub = Tier1DirectCoveredMapCheckOrOk
			if !hasCheck {
				t1Sub = Tier1DirectCoveredMapProvenWrite
				ck = CheckNone
			}
		} else if hasCheck {
			tier = Tier1Untracked
			t1Sub = Tier1DirectUncoveredMapOtherCheck
			ck = CheckNone
		}

	case elemContainerNilEv || elemContainerExported:
		var slot SlotState
		if contFact.hasPolicy() {
			slot = contFact.policy.EffectiveSlotState()
		} else {
			slot = makeSlotFromToken(OriginToken{
				Kind:       OriginZeroValueLocal,
				Depth:      ExportedDepthInf,
				LocalNilEv: true,
				AssignPos:  expr.Pos(),
			}, false)
		}
		origins = slot.Unguarded.MsgCandidates()
		if isCovered || hasCheck {
			tier = Tier1Untracked
			t1Sub = Tier1DirectCheckedExpr
			if isCovered && !hasCheck {
				t1Sub = Tier1DirectWrittenExprProven
			}
		} else {
			var tmpPS pathPolicyState
			f.applyContainerImprecisionToPath(&tmpPS, contFact, contDisp, -1, false)
			tier = tmpPS.tier
			t3Sub = tmpPS.tier3Sub
			t4Sel = tmpPS.tier4Sel
			writeLine = tmpPS.writeLine
		}

	default:
		var kind OriginKind
		isPtrIndir := false
		switch unwrapParen(expr).(type) {
		case *ast.StarExpr:
			kind = OriginPointerIndirection
			isPtrIndir = true
		case *ast.TypeAssertExpr:
			kind = OriginTypeAssertion
		case *ast.UnaryExpr:
			kind = OriginChannelReceive
		case *ast.CallExpr:
			kind = OriginCallResult
		case *ast.SelectorExpr:
			kind = OriginStructField
		case *ast.IndexExpr:
			kind = OriginElementOfSliceArray
		default:
			kind = OriginLocalVar
		}
		origins = []MsgOriginCandidate{{
			Kind:  kind,
			Class: kind.ReportabilityClass(),
			Pos:   expr.Pos(),
		}}
		if hasCheck || isCovered {
			tier = Tier1Untracked
			if entry.isCall {
				t1Sub = Tier1DirectCheckedCall
			} else {
				t1Sub = Tier1DirectCheckedExpr
			}
			if isCovered && !hasCheck {
				t1Sub = Tier1DirectWrittenExprProven
			}
		} else if contFact.hasPolicy() || contFact.branchMergeLine > 0 {
			var tmpPS pathPolicyState
			f.applyContainerImprecisionToPath(&tmpPS, contFact, contDisp, -1, false)
			tier = tmpPS.tier
			t3Sub = tmpPS.tier3Sub
			t4Sel = tmpPS.tier4Sel
			writeLine = tmpPS.writeLine
		}
		_ = isPtrIndir
	}

	sourceLine := checkLine
	if isCovered && !hasCheck && nsWriteLine > 0 {
		sourceLine = nsWriteLine
	}
	if sourceLine <= 0 {
		sourceLine = f.lineOf(expr.Pos())
	}
	if writeLine == 0 && isCovered && !hasCheck && nsWriteLine > 0 {
		writeLine = nsWriteLine
	}

	req := DiagFormatRequest{
		Target:               entry.display,
		Op:                   op,
		IsExportedFunc:       f.isExportedFunc || f.inlinedInExportedFunc,
		Strict:               f.cfg.Strict,
		PathDepth:            depth,
		IsCompoundPath:       isPathCat,
		CheckKind:            ck,
		CheckLine:            checkLine,
		Tier:                 tier,
		Origins:              origins,
		Tier1Sub:             t1Sub,
		SourceExpr:           entry.display,
		SourceLine:           sourceLine,
		IsPointerIndirection: isStarExpr(expr),
		Tier3Sub:             t3Sub,
		Container:            contDisp,
		Tier4Select:          t4Sel,
		WriteLine:            writeLine,
		PathFromLine:         contFact.branchMergeLine,
	}
	return FormatDiagnostic(req)
}

func isStarExpr(expr ast.Expr) bool {
	_, ok := unwrapParen(expr).(*ast.StarExpr)
	return ok
}
