package analyzer

import (
	"cmp"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

func compareHolderKey(a, b holderKey) int {
	var posA, posB token.Pos
	var nameA, nameB string
	if a.root != nil {
		posA, nameA = a.root.Pos(), a.root.Name()
	}
	if b.root != nil {
		posB, nameB = b.root.Pos(), b.root.Name()
	}
	if c := cmp.Compare(posA, posB); c != 0 {
		return c
	}
	if c := cmp.Compare(nameA, nameB); c != 0 {
		return c
	}
	return cmp.Compare(a.fields, b.fields)
}

type taintFixpointConfig struct {
	state             flowState
	hasState          bool
	inheritedWrites   closureWriteMap
	ignoreReturns     bool
	includeWriteAddrs bool
	localDefs         map[types.Object]bool
	localToOuter      map[holderKey]map[holderKey]bool
	retDepth          int
	writeDepth        int
}

type taintFixpointResult struct {
	out             holderTaint
	matchWrites     closureWriteMap
	localStarWrites bitSet
}

type taintWriteEntry struct {
	target          holderKey
	expandedTargets []holderKey
	wt              writeTaint
}

type taintFixpoint struct {
	f               *funcFlow
	cfg             taintFixpointConfig
	isLocalMode     bool
	hasAliases      bool
	separatePool    bool
	out             holderTaint
	pool            closureWriteMap
	activeRetRefs   bitSet
	visitedRefs     bitSet
	visitedRetRefs  bitSet
	localStarWrites bitSet
	refWork         []pathID
	retRefWork      []pathID
}

// resolveTaintFixpoint computes the monotone least fixpoint of closure taint
// across refs, retRefs, optional live holder state/aliases, and accumulated
// write pools. All three closure-taint resolvers (resolveSelfWrittenTaint,
// expandTaint, and resolveLocalHolderTaintWithWrites) share this engine.
func (f *funcFlow) resolveTaintFixpoint(initial holderTaint, cfg taintFixpointConfig) taintFixpointResult {
	fp := taintFixpoint{
		f:            f,
		cfg:          cfg,
		isLocalMode:  cfg.localDefs != nil,
		hasAliases:   cfg.hasState && len(cfg.state.holderAliases) > 0,
		separatePool: len(cfg.inheritedWrites) > 0,
	}
	if fp.separatePool {
		fp.pool = cloneWriteMap(cfg.inheritedWrites)
	}
	fp.absorb(initial)
	fp.run()

	matchWrites := fp.out.writes
	if fp.separatePool {
		matchWrites = fp.pool
	}
	return taintFixpointResult{
		out:             fp.out,
		matchWrites:     matchWrites,
		localStarWrites: fp.localStarWrites,
	}
}

func (fp *taintFixpoint) addRef(id pathID) {
	key, ok := fp.f.refKeys.keyOf(id)
	if !ok || key.isZero() {
		return
	}
	if fp.isLocalMode && !fp.cfg.localDefs[key.root] {
		fp.out.refs.set(id)
		return
	}
	if !fp.isLocalMode {
		fp.out.refs.set(id)
	}
	if fp.cfg.hasState && !fp.visitedRefs.has(id) {
		fp.visitedRefs.set(id)
		fp.refWork = append(fp.refWork, id)
	}
}

func (fp *taintFixpoint) addRetRef(id pathID, recordInOut bool) {
	key, ok := fp.f.refKeys.keyOf(id)
	if !ok || key.isZero() {
		return
	}
	if fp.isLocalMode && !fp.cfg.localDefs[key.root] {
		fp.out.retRefs.set(id)
		fp.activeRetRefs.set(id)
		return
	}
	if !fp.isLocalMode && recordInOut {
		fp.out.retRefs.set(id)
	}
	fp.activeRetRefs.set(id)
	if fp.cfg.hasState && !fp.visitedRetRefs.has(id) {
		fp.visitedRetRefs.set(id)
		fp.retRefWork = append(fp.retRefWork, id)
	}
}

func (fp *taintFixpoint) addStarWrite(id pathID) {
	if !fp.isLocalMode {
		fp.out.starWrites.set(id)
		return
	}
	if fp.f.starKeys == nil {
		return
	}
	sk, ok := fp.f.starKeys.keyOf(id)
	if !ok || sk.ref.isZero() {
		return
	}
	if !fp.cfg.localDefs[sk.ref.root] {
		fp.out.starWrites.set(id)
		return
	}
	fp.localStarWrites.set(id)
}

func (fp *taintFixpoint) absorb(src holderTaint) {
	fp.out.mut.union(src.mut)
	fp.out.errorsAsWrites.union(src.errorsAsWrites)
	fp.out.nonNilWrites.union(src.nonNilWrites)
	src.refs.forEach(fp.addRef)
	src.retRefs.forEach(func(id pathID) {
		fp.addRetRef(id, true)
	})
	src.starWrites.forEach(fp.addStarWrite)
	if len(src.writes) > 0 {
		if fp.isLocalMode && fp.cfg.writeDepth <= 0 {
			var cMut, cEA, cNNW, cRefs, cRetRefs, cStarWrites bitSet
			collapseWritesInto(&cMut, &cEA, &cNNW, &cRefs, &cRetRefs, &cStarWrites, src.writes)
			fp.out.mut.union(cMut)
			fp.out.errorsAsWrites.union(cEA)
			fp.out.nonNilWrites.union(cNNW)
			cRefs.forEach(fp.addRef)
			cRetRefs.forEach(func(id pathID) {
				fp.addRetRef(id, true)
			})
			cStarWrites.forEach(fp.addStarWrite)
		} else {
			unionWriteMap(&fp.out.writes, src.writes)
			if fp.separatePool {
				unionWriteMap(&fp.pool, src.writes)
			}
		}
	}
	if !fp.cfg.ignoreReturns && src.returns != nil && !src.returns.isEmpty() {
		if fp.isLocalMode && fp.cfg.retDepth <= 0 {
			flat := flattenReturnsIntoDirect(holderTaint{returns: src.returns})
			fp.absorb(flat)
		} else {
			unionHolderTaintPtr(&fp.out.returns, src.returns)
		}
	}
}

func (fp *taintFixpoint) drainStateWork() {
	for len(fp.refWork) > 0 || len(fp.retRefWork) > 0 {
		for len(fp.refWork) > 0 {
			id := fp.refWork[len(fp.refWork)-1]
			fp.refWork = fp.refWork[:len(fp.refWork)-1]
			fp.resolveStateRef(id, false)
		}
		for len(fp.retRefWork) > 0 {
			id := fp.retRefWork[len(fp.retRefWork)-1]
			fp.retRefWork = fp.retRefWork[:len(fp.retRefWork)-1]
			fp.resolveStateRef(id, true)
		}
	}
}

func (fp *taintFixpoint) resolveStateRef(id pathID, isRet bool) {
	key, ok := fp.f.refKeys.keyOf(id)
	if !ok || key.isZero() {
		return
	}
	if !isRet {
		var keyAddrs bitSet
		fp.f.collectMethodValAliasedAddrHolders(fp.cfg.state, key, &keyAddrs)
		fp.out.mut.union(fp.f.withoutUnknownAddr(keyAddrs))
	}
	recordOuter := func(k holderKey) {
		oid := fp.f.refKeys.internKey(k)
		if isRet {
			fp.out.retRefs.set(oid)
			fp.activeRetRefs.set(oid)
		} else {
			fp.out.refs.set(oid)
		}
	}
	var keyTaint holderTaint
	for _, target := range fp.f.expandAliasedReadTargets(key, fp.cfg.state) {
		if fp.isLocalMode && !fp.cfg.localDefs[target.root] {
			recordOuter(target)
			continue
		}
		fp.cfg.state.collectOverlappingHolderTaint(target, &keyTaint)
		if fp.isLocalMode {
			forEachReverseOuterKey(fp.cfg.localToOuter, target, recordOuter)
		}
	}
	if isRet {
		if keyTaint.returns != nil && !keyTaint.returns.isEmpty() {
			fp.absorb(*keyTaint.returns)
		}
		keyTaint.refs.forEach(func(rid pathID) {
			fp.addRetRef(rid, false)
		})
	} else {
		fp.absorb(keyTaint)
	}
}

func (fp *taintFixpoint) snapshotWriteEntries(activePool closureWriteMap) []taintWriteEntry {
	entries := make([]taintWriteEntry, 0, len(activePool))
	for target, wt := range activePool {
		if target.isZero() || wt.isEmpty() {
			continue
		}
		var expanded []holderKey
		if fp.hasAliases {
			expanded = fp.f.expandAliasedTargets(target, fp.cfg.state)
		}
		entries = append(entries, taintWriteEntry{
			target:          target,
			expandedTargets: expanded,
			wt:              wt,
		})
	}
	slices.SortFunc(entries, func(a, b taintWriteEntry) int {
		return compareHolderKey(a.target, b.target)
	})
	return entries
}

func (fp *taintFixpoint) run() {
	entryOverlaps := func(key holderKey, readTargets []holderKey, e taintWriteEntry) bool {
		if fp.hasAliases {
			return holderKeyListsOverlap(readTargets, e.expandedTargets)
		}
		return key.overlaps(e.target)
	}
	entryPrefix := func(key holderKey, readTargets []holderKey, e taintWriteEntry) bool {
		if fp.hasAliases {
			return holderKeyListHasPrefix(readTargets, e.expandedTargets)
		}
		return key.isPrefixOf(e.target)
	}

	for {
		if fp.cfg.hasState {
			fp.drainStateWork()
		}
		activePool := fp.out.writes
		if fp.separatePool {
			activePool = fp.pool
		}
		if len(activePool) == 0 {
			break
		}
		entries := fp.snapshotWriteEntries(activePool)
		if len(entries) == 0 {
			break
		}

		prevOut := fp.out.clone()
		prevActiveRetRefs := fp.activeRetRefs.clone()
		var prevLocalStarWrites bitSet
		if fp.isLocalMode {
			prevLocalStarWrites = fp.localStarWrites.clone()
		}

		curRefs := fp.out.refs.clone()
		if fp.isLocalMode {
			curRefs.union(fp.visitedRefs)
		}
		curRetRefs := fp.activeRetRefs.clone()

		curRefs.forEach(func(id pathID) {
			key, ok := fp.f.refKeys.keyOf(id)
			if !ok || key.isZero() {
				return
			}
			var readTargets []holderKey
			if fp.hasAliases {
				readTargets = fp.f.expandAliasedReadTargets(key, fp.cfg.state)
			}
			for _, e := range entries {
				if !entryOverlaps(key, readTargets, e) {
					continue
				}
				fp.absorb(e.wt.holderTaint)
				if fp.cfg.includeWriteAddrs && !e.wt.addrs.isEmpty() && entryPrefix(key, readTargets, e) {
					fp.out.mut.union(fp.f.withoutUnknownAddr(e.wt.addrs))
				}
			}
		})

		curRetRefs.forEach(func(id pathID) {
			key, ok := fp.f.refKeys.keyOf(id)
			if !ok || key.isZero() {
				return
			}
			var readTargets []holderKey
			if fp.hasAliases {
				readTargets = fp.f.expandAliasedReadTargets(key, fp.cfg.state)
			}
			for _, e := range entries {
				if !entryOverlaps(key, readTargets, e) {
					continue
				}
				if e.wt.returns != nil && !e.wt.returns.isEmpty() {
					fp.absorb(*e.wt.returns)
				}
				e.wt.refs.forEach(func(rid pathID) {
					fp.addRetRef(rid, false)
				})
			}
		})

		changed := len(fp.refWork) > 0 || len(fp.retRefWork) > 0 ||
			!fp.out.equal(prevOut) ||
			!fp.activeRetRefs.equal(prevActiveRetRefs) ||
			(fp.isLocalMode && !fp.localStarWrites.equal(prevLocalStarWrites))
		if !changed {
			break
		}
	}
}

func (f *funcFlow) resolveSelfWrittenTaint(t holderTaint, written closureWriteMap, ignoreReturns bool) holderTaint {
	if (t.refs.isEmpty() && t.retRefs.isEmpty()) || (len(written) == 0 && len(t.writes) == 0) {
		return t
	}
	return f.resolveTaintFixpoint(t, taintFixpointConfig{
		inheritedWrites: written,
		ignoreReturns:   ignoreReturns,
	}).out
}

func (f *funcFlow) killIndirectWrite(lhs, rhs ast.Expr, state *flowState, ec *evalCtx, killed map[types.Object]bool) {
	f.killIndirectWriteWithAddrState(lhs, rhs, *state, nil, state, ec, killed)
}

func (f *funcFlow) typeHasAddrTakenOverlap(t, elemType types.Type, ancestorAddrTaken bool, seen map[*types.Struct]bool) bool {
	if t == nil || elemType == nil {
		return false
	}
	if ancestorAddrTaken && sameUnderlyingType(t, elemType) {
		return true
	}
	u := types.Unalias(t).Underlying()
	switch x := u.(type) {
	case *types.Array:
		return f.typeHasAddrTakenOverlap(x.Elem(), elemType, ancestorAddrTaken, seen)
	case *types.Struct:
		if seen[x] {
			return false
		}
		if seen == nil {
			seen = make(map[*types.Struct]bool)
		}
		seen[x] = true
		for i := range x.NumFields() {
			fld := x.Field(i)
			fldAddr := ancestorAddrTaken || (f.cMeta != nil && f.cMeta.addrTakenFields[fld])
			if f.typeHasAddrTakenOverlap(fld.Type(), elemType, fldAddr, seen) {
				return true
			}
		}
	}
	return false
}

// pathIndexKeyMayAliasIndirectWrite reports whether an indirect pointer write
// `*p = ...` of element type elemType may mutate an index/map-key variable or
// value subfield referenced by op (e.g. `pk := &k.ID; *pk = 1` or `pk := &k; *pk = K{...}`
// invalidating `m[k]`, or `pi := &i; *pi = 1` invalidating `m[i]`/`xs[i]`).
func (f *funcFlow) pathIndexKeyMayAliasIndirectWrite(op canonPath, elemType types.Type) bool {
	if elemType == nil || op.root == nil {
		return false
	}
	for _, seg := range op.segs {
		if seg.indexVar == nil {
			continue
		}
		rootAddrTaken := isPackageGlobalVar(seg.indexVar) || f.addrTakenSet[seg.indexVar] || f.addrTakenAnySet[seg.indexVar]
		rootElemAddr := f.cMeta != nil && (f.cMeta.elemAddrTakenRoot[seg.indexVar] || f.cMeta.elementAliased[seg.indexVar])
		switch seg.kind {
		case pathSegVarIdx:
			if !rootAddrTaken && !rootElemAddr {
				continue
			}
			if f.typeHasAddrTakenOverlap(seg.indexVar.Type(), elemType, true, nil) {
				return true
			}
		case pathSegSelKey:
			hasPtrHop := isPointerType(seg.indexVar.Type())
			addrTaken := rootAddrTaken
			if addrTaken && sameUnderlyingType(seg.indexVar.Type(), elemType) {
				return true
			}
			for i, sf := range seg.indexFields {
				if sf == nil {
					continue
				}
				if (hasPtrHop || rootAddrTaken || rootElemAddr) && f.cMeta != nil && f.cMeta.addrTakenFields[sf] {
					addrTaken = true
				}
				isLast := i == len(seg.indexFields)-1
				if isLast {
					if (hasPtrHop || addrTaken || rootElemAddr) && f.typeHasAddrTakenOverlap(sf.Type(), elemType, true, nil) {
						return true
					}
				} else if (hasPtrHop || addrTaken) && sameUnderlyingType(sf.Type(), elemType) {
					return true
				}
				if isPtrOrMapType(sf.Type()) || isSliceType(sf.Type()) {
					hasPtrHop = true
				}
			}
		}
	}
	return false
}

func (f *funcFlow) killIndirectIndexKeyWrite(elemType types.Type, state *flowState, ec *evalCtx) {
	if elemType == nil || state == nil || !state.reachable {
		return
	}
	if f.paths != nil && len(f.paths.byIndexVar) > 0 {
		var affected bitSet
		for _, pids := range f.paths.byIndexVar {
			for _, pid := range pids {
				if !affected.has(pid) && f.pathIndexKeyMayAliasIndirectWrite(f.paths.pathOf(pid), elemType) {
					affected.set(pid)
				}
			}
		}
		if !affected.isEmpty() {
			f.mayAliasInvalidatePathsFull(state, affected, ec)
		}
	}
	if f.containers != nil && (len(state.containers) > 0 || len(state.sliceAliases) > 0) {
		for cidIdx, cp := range f.containers.paths {
			if f.pathIndexKeyMayAliasIndirectWrite(cp, elemType) {
				f.clearContainerAllElems(state, pathID(cidIdx))
			}
		}
	}
}

func structHasField(st *types.Struct, fld *types.Var) bool {
	if st == nil || fld == nil {
		return false
	}
	for i := range st.NumFields() {
		if st.Field(i) == fld {
			return true
		}
	}
	return false
}

func (f *funcFlow) pathMayAliasIndirectFieldWrite(cand canonPath, elemType types.Type) bool {
	if f == nil || f.cMeta == nil || len(f.cMeta.addrTakenFields) == 0 || elemType == nil || cand.root == nil {
		return false
	}
	for i, seg := range cand.segs {
		if seg.kind != pathSegField || seg.field == nil {
			continue
		}
		if !f.cMeta.addrTakenFields[seg.field] || !sameUnderlyingType(seg.field.Type(), elemType) {
			continue
		}
		if i == 0 && f.isUnescapedFreshLocalPtr(cand.root) {
			continue
		}
		if isPackageGlobalVar(cand.root) || cand.hasPointerHopBeforeSeg(i) || f.addrTakenSet[cand.root] || f.addrTakenAnySet[cand.root] {
			return true
		}
	}
	return false
}

func (f *funcFlow) pathMayAliasIndirectStructWrite(cand canonPath, elemType types.Type) bool {
	if f == nil || elemType == nil || cand.root == nil {
		return false
	}
	stType, isStruct := types.Unalias(elemType).Underlying().(*types.Struct)
	if !isStruct {
		return false
	}
	for i, seg := range cand.segs {
		if seg.kind != pathSegField || seg.field == nil || !structHasField(stType, seg.field) {
			continue
		}
		if i == 0 && f.isUnescapedFreshLocalPtr(cand.root) {
			continue
		}
		if isPackageGlobalVar(cand.root) || cand.hasPointerHopBeforeSeg(i) || f.addrTakenSet[cand.root] || f.addrTakenAnySet[cand.root] {
			return true
		}
	}
	return false
}

func (f *funcFlow) containerHasElemAddrTaken(cp canonPath) bool {
	if f == nil || f.cMeta == nil || len(f.cMeta.elemAddrTakenRoot) == 0 || cp.root == nil {
		return false
	}
	if f.cMeta.elemAddrTakenRoot[cp.root] {
		return true
	}
	if f.containers != nil {
		if cid, okC := f.containers.lookup(cp); okC {
			for otherIdx, otherP := range f.containers.paths {
				if otherCID := pathID(otherIdx); otherCID != cid && f.cMeta.elemAddrTakenRoot[otherP.root] && f.derivedBacking(cid, otherCID) {
					return true
				}
			}
		}
	}
	return false
}

func (f *funcFlow) pathMayAliasIndirectElemWrite(cand canonPath, elemType types.Type) bool {
	if f == nil || f.cMeta == nil || len(f.cMeta.elemAddrTakenRoot) == 0 || elemType == nil || cand.root == nil {
		return false
	}
	for k := 1; k <= len(cand.segs); k++ {
		if cand.segs[k-1].kind == pathSegField || cand.segs[k-1].isMapIndex {
			continue
		}
		parent := cand.prefixAt(k - 1)
		if containerFamily(parent.typ) == 1 && sameUnderlyingType(containerElemType(parent.typ), elemType) && f.containerHasElemAddrTaken(parent) {
			return true
		}
	}
	return false
}

// killIndirectFieldAndElemWrites invalidates tracked paths and containers whose
// field, enclosing struct, or slice/array element may be overwritten by an
// indirect pointer write `*p = ...` of type elemType (e.g. `p := &a.Items; *p = []*T{nil}`).
func (f *funcFlow) killIndirectFieldAndElemWrites(elemType types.Type, guaranteedNonNil, includeWholeStruct bool, state *flowState, ec *evalCtx) {
	if elemType == nil || state == nil || !state.reachable {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	hasFieldMatch := f.cMeta != nil && len(f.cMeta.addrTakenFields) > 0
	var stType *types.Struct
	if includeWholeStruct {
		stType, _ = types.Unalias(elemType).Underlying().(*types.Struct)
	}
	hasElemMatch := f.cMeta != nil && len(f.cMeta.elemAddrTakenRoot) > 0
	if !hasFieldMatch && stType == nil && !hasElemMatch {
		return
	}
	if f.paths != nil {
		var direct, full bitSet
		for i := range f.paths.len() {
			pid := pathID(i)
			cand := f.paths.pathOf(pid)
			if cand.root == nil {
				continue
			}
			matchedDirect := false
			matchedFull := false
			if hasFieldMatch {
				for segIdx, seg := range cand.segs {
					if seg.kind != pathSegField || seg.field == nil {
						continue
					}
					if !f.cMeta.addrTakenFields[seg.field] || !sameUnderlyingType(seg.field.Type(), elemType) {
						continue
					}
					if segIdx == 0 && f.isUnescapedFreshLocalPtr(cand.root) {
						continue
					}
					if isPackageGlobalVar(cand.root) || cand.hasPointerHopBeforeSeg(segIdx) || f.addrTakenSet[cand.root] || f.addrTakenAnySet[cand.root] {
						if segIdx == len(cand.segs)-1 {
							matchedDirect = true
						} else {
							matchedFull = true
						}
					}
				}
			}
			if !matchedFull && stType != nil && f.pathMayAliasIndirectStructWrite(cand, elemType) {
				matchedFull = true
			}
			if !matchedFull && hasElemMatch && f.pathMayAliasIndirectElemWrite(cand, elemType) {
				if !cand.isBare() && cand.isSliceOrArrayIndex() && sameUnderlyingType(cand.typ, elemType) {
					matchedDirect = true
				} else {
					matchedFull = true
				}
			}
			if matchedFull {
				full.set(pid)
			} else if matchedDirect {
				if guaranteedNonNil {
					direct.set(pid)
				} else {
					full.set(pid)
				}
			}
		}
		if !direct.isEmpty() {
			if !hardOnly {
				state.demoteEscapedProven(direct, false)
			} else {
				state.nonNil.andNot(direct)
				state.policyTrusted.andNot(direct)
			}
			direct.forEach(func(pid pathID) {
				state.clearKnownNilOnPossibleNonNilWrite(pid)
				state.removeAliases(singleBit(pid))
			})
		}
		if !full.isEmpty() {
			f.mayAliasInvalidatePathsFull(state, full, ec)
		}
	}
	if f.containers != nil && (len(state.containers) > 0 || len(state.sliceAliases) > 0) {
		for cidIdx, cp := range f.containers.paths {
			if cp.root == nil {
				continue
			}
			if (hasFieldMatch && f.pathMayAliasIndirectFieldWrite(cp, elemType)) ||
				(stType != nil && f.pathMayAliasIndirectStructWrite(cp, elemType)) {
				f.clearContainerAllElems(state, pathID(cidIdx))
				continue
			}
			if hasElemMatch && containerFamily(cp.typ) == 1 && sameUnderlyingType(containerElemType(cp.typ), elemType) && f.containerHasElemAddrTaken(cp) {
				if guaranteedNonNil {
					f.demoteContainer(state, pathID(cidIdx), hardOnly, true)
				} else {
					f.clearContainerAllElems(state, pathID(cidIdx))
				}
			}
		}
	}
}

func (f *funcFlow) killIndirectWriteWithAddrState(lhs, rhs ast.Expr, addrState flowState, rhsMutated map[types.Object]bool, state *flowState, ec *evalCtx, killed map[types.Object]bool) {
	star, ok := unwrapParen(lhs).(*ast.StarExpr)
	if !ok {
		return
	}
	elemType := f.info.TypeOf(star)
	if elemType == nil {
		return
	}
	rhsHardNonNil := rhs != nil && f.isGuaranteedNonNilExpr(rhs)
	f.killIndirectIndexKeyWrite(elemType, state, ec)
	f.killIndirectFieldAndElemWrites(elemType, rhsHardNonNil, false, state, ec)
	if len(f.addrTakenObjs) == 0 {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	rhsSoftNonNil := false
	if !rhsHardNonNil && rhs != nil && addrState.reachable {
		if srcID := unwrapPtrIdentForCopy(f.info, rhs); srcID != nil {
			if srcObj := f.info.ObjectOf(srcID); srcObj != nil && !rhsMutated[srcObj] {
				if srcPID, ok := f.paths.lookupVar(srcObj); ok {
					if addrState.isHardProvenNonNil(srcPID) {
						rhsHardNonNil = true
					} else if !hardOnly && addrState.nonNil.has(srcPID) {
						rhsSoftNonNil = true
					}
				}
			}
		}
	}
	var rhsTaint holderTaint
	var rhsAddrs bitSet
	if f.canHoldClosure(elemType) && rhs != nil {
		rhsTaint = f.exprTaint(rhs, addrState)
	}
	if f.canHoldAddr(elemType) {
		if rhs != nil {
			rhsAddrs = f.exprAddrHolders(rhs, addrState)
		} else {
			rhsAddrs.set(f.unknownAddrID())
		}
	}
	killOne := func(obj types.Object) {
		if obj == nil || obj == unknownAddrVar || !sameUnderlyingType(obj.Type(), elemType) {
			return
		}
		if !rhsTaint.isEmpty() && f.canHoldClosure(obj.Type()) {
			state.addHolderTaint(holderKey{root: obj}, rhsTaint)
		}
		if !rhsAddrs.isEmpty() && f.canHoldAddr(obj.Type()) {
			state.addAddrHolders(holderKey{root: obj}, rhsAddrs)
		}
		if isPointerType(obj.Type()) && (rhsHardNonNil || rhsSoftNonNil) {
			// Assigning a non-nil pointer (e.g. *pp = &S{} or *pp = q where q is
			// hard-proven or policy-trusted non-nil in addrState) cannot turn a
			// non-nil pointer into nil, but it can turn a previously nil pointer
			// into non-nil: clear knownNil and stale links without setting nonNil,
			// plus any companion errLinks keyed by obj. When the RHS is only
			// policy-trusted (rhsSoftNonNil in Phase 1b), demote hardProvenNonNil
			// (and proven links) on obj to policyTrusted while preserving
			// policyTrusted and postReportNonNil.
			if ec != nil && ec.recordedMut != nil {
				ec.recordedMut[obj] = true
			}
			if killed != nil {
				killed[obj] = true
			}
			if pid, ok := f.paths.lookupVar(obj); ok {
				state.clearKnownNilOnPossibleNonNilWrite(pid)
				if rhsSoftNonNil {
					var target bitSet
					target.set(pid)
					state.demoteEscapedProven(target, false)
				}
				if (ec == nil || !ec.hardOnly) && !state.nonNil.has(pid) {
					f.onMayAliasInvalidatePolicy(state, singleBit(pid), nil, star, star.Pos(), ec)
				}
			}
			delete(state.errLinks, obj)
			delete(state.defaultErrLinks, obj)
			return
		}
		f.killVar(state, obj, ec)
		f.onIndirectDowngradeObj(state, obj, rhs, star, star.Pos(), ec)
		if killed != nil {
			killed[obj] = true
		}
	}
	if !addrState.reachable || exprHasDirectUnsafePointer(f.info, star.X) {
		for _, obj := range f.addrTakenObjs {
			killOne(obj)
		}
		return
	}
	held := f.exprAddrHolders(star.X, addrState)
	if f.hasUnknownAddr(held) {
		for _, obj := range f.addrTakenObjs {
			killOne(obj)
		}
		return
	}
	held.forEach(func(id pathID) {
		killOne(f.mutVars.objOf(id))
	})
}

func selectionHasPtrRecv(sel *types.Selection) bool {
	if sel == nil {
		return false
	}
	fn, ok := sel.Obj().(*types.Func)
	if !ok {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	return ok && sig.Recv() != nil && isPointerType(sig.Recv().Type())
}

// implicitPtrRecvAddrObj reports the addressable non-pointer tracked variable
// whose address Go implicitly takes when evaluating a pointer-receiver method
// value or call (e.g. `ok.Set()`, `fn := ok.Set`, `errs.Reset()`).
func (f *funcFlow) implicitPtrRecvAddrObj(expr ast.Expr) types.Object {
	if f == nil || f.info == nil || expr == nil {
		return nil
	}
	selExpr, ok := unwrapParen(expr).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	sel := f.info.Selections[selExpr]
	if sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 || !selectionHasPtrRecv(sel) {
		return nil
	}
	id := baseIdentOf(selExpr.X)
	if id == nil || id.Name == "_" {
		return nil
	}
	v, ok := f.info.ObjectOf(id).(*types.Var)
	if !ok || isPointerType(v.Type()) || (!isFlowTrackedMutObj(v) && !isUnderlyingStructType(v.Type())) {
		return nil
	}
	if selectionDerefsEmbeddedPtr(sel) {
		return nil
	}
	return v
}

// callAddrInputVisitor decomposes the receiver and argument inputs of a real
// call that can mutate variables via explicit or implicit addresses. Returning
// false from any callback stops visiting early.
type callAddrInputVisitor struct {
	onImplicitPtrRecv func(obj types.Object) bool
	onErrorsAsTarget  func(targetID *ast.Ident) bool
	onMethodRecv      func(recvExpr ast.Expr, key holderKey, recvType types.Type, idxExprs []ast.Expr, hasPath, isPtrRecv bool) bool
	onArg             func(arg ast.Expr) bool
}

// visitCallAddrInputs visits the method-value receiver (including implicit
// pointer-receiver address-taking), errors.As target argument, and remaining
// call arguments of call in one authoritative place.
func (f *funcFlow) visitCallAddrInputs(call *ast.CallExpr, v callAddrInputVisitor) bool {
	if call == nil {
		return true
	}
	if selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[selExpr]; sel != nil && sel.Kind() == types.MethodVal {
			if obj := f.implicitPtrRecvAddrObj(selExpr); obj != nil && v.onImplicitPtrRecv != nil {
				if !v.onImplicitPtrRecv(obj) {
					return false
				}
			}
			if v.onMethodRecv != nil {
				key, recvType, idxExprs, hasPath := f.methodValReceiverPath(selExpr)
				if !v.onMethodRecv(selExpr.X, key, recvType, idxExprs, hasPath, selectionHasPtrRecv(sel)) {
					return false
				}
			} else if v.onArg != nil {
				if !v.onArg(selExpr.X) {
					return false
				}
			}
		}
	}
	errorsAsAddr, errorsAsTargetID := errorsAsAddrAndTarget(f.info, call)
	for _, arg := range call.Args {
		if errorsAsAddr != nil && unwrapParen(arg) == errorsAsAddr {
			if errorsAsTargetID != nil && v.onErrorsAsTarget != nil {
				if !v.onErrorsAsTarget(errorsAsTargetID) {
					return false
				}
			}
			continue
		}
		if v.onArg != nil && !v.onArg(arg) {
			return false
		}
	}
	return true
}

// callMutationVisitor receives every variable, held-address set, and
// type-fallback target that a real call may mutate via its receiver or
// arguments. Returning false from any callback stops visiting early.
type callMutationVisitor struct {
	state            *flowState
	onDirectObj      func(obj types.Object) bool
	onErrorsAsTarget func(targetID *ast.Ident) bool
	onHeldSet        func(held bitSet) bool
	onFallbackType   func(t types.Type) bool
}

// visitCallMutationTargets visits all address-mediated mutation targets of a
// real call (direct &x args, implicit pointer-receiver &x, receiver/arg
// addr-holders, and addrTakenObjs type-fallback) through one shared path.
func (f *funcFlow) visitCallMutationTargets(call *ast.CallExpr, v callMutationVisitor) bool {
	hasState := v.state != nil && v.state.reachable
	emitDirect := func(expr ast.Expr) bool {
		if v.onDirectObj == nil {
			return true
		}
		stopped := false
		f.walkExprDirectAddrs(expr, func(obj types.Object) {
			if !stopped && !v.onDirectObj(obj) {
				stopped = true
			}
		})
		return !stopped
	}
	emitHeldAndFallback := func(held bitSet, t types.Type) bool {
		if !held.isEmpty() && v.onHeldSet != nil {
			if !v.onHeldSet(held) {
				return false
			}
		}
		if len(f.addrTakenObjs) > 0 && v.onFallbackType != nil {
			if !hasState || f.hasUnknownAddr(held) || isDirectUnsafePointer(t) {
				if !v.onFallbackType(t) {
					return false
				}
			}
		}
		return true
	}
	handleExpr := func(expr ast.Expr) bool {
		if !emitDirect(expr) {
			return false
		}
		var held bitSet
		if hasState {
			held = f.exprAddrHolders(expr, *v.state)
		}
		return emitHeldAndFallback(held, f.info.TypeOf(expr))
	}

	return f.visitCallAddrInputs(call, callAddrInputVisitor{
		onImplicitPtrRecv: v.onDirectObj,
		onErrorsAsTarget:  v.onErrorsAsTarget,
		onMethodRecv: func(recvExpr ast.Expr, key holderKey, recvType types.Type, idxExprs []ast.Expr, hasPath, _ bool) bool {
			if !hasPath {
				return handleExpr(recvExpr)
			}
			if !emitDirect(recvExpr) {
				return false
			}
			if f.canHoldAddr(recvType) {
				var held bitSet
				if hasState {
					f.collectAliasedAddrHolders(*v.state, key, &held)
				}
				if !emitHeldAndFallback(held, recvType) {
					return false
				}
			}
			for _, idx := range idxExprs {
				var held bitSet
				if hasState {
					held = f.exprAddrHolders(idx, *v.state)
				}
				if !emitHeldAndFallback(held, f.info.TypeOf(idx)) {
					return false
				}
			}
			return true
		},
		onArg: handleExpr,
	})
}

func (f *funcFlow) walkExprDirectAddrs(expr ast.Expr, fn func(types.Object)) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			// Nested real calls already ran their own killCallAddrEffects when
			// evaluated; stop descending if the nested call's result type cannot
			// forward an address to the outer call (matching exprAddrHolders).
			if isRealCall(f.info, x) {
				if resType := f.info.TypeOf(x); resType != nil && !f.canHoldAddr(resType) {
					return false
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if id := baseIdentOf(x.X); id != nil {
					if obj := f.info.ObjectOf(id); obj != nil {
						fn(obj)
					}
				}
			}
		case *ast.SelectorExpr:
			if obj := f.implicitPtrRecvAddrObj(x); obj != nil {
				fn(obj)
			}
		}
		return true
	})
}

func (f *funcFlow) killCallAddrEffects(call *ast.CallExpr, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	curPkg := f.curPkg()
	hardOnly := ec != nil && ec.hardOnly
	killObj := func(obj types.Object) bool {
		f.killVar(state, obj, ec)
		f.onIndirectDowngradeObj(state, obj, nil, call, call.Pos(), ec)
		if !hardOnly {
			if bp, okV := obj.(*types.Var); okV && isContainerType(bp.Type()) {
				cp := bareVarPath(bp)
				if cid, okC := f.containers.lookup(cp); okC {
					cf := f.getContainerFact(*state, cid).clone()
					cf.knownZeroInit = false
					pol := f.effectiveContainerPolicy(cid, *state).Clone()
					ApplyOpaqueTargetTriggerC(&pol, ContainerImprecisionMutatingCall, call.Pos(), f.lineOf(call.Pos()), cp.display)
					cf.setPolicy(pol)
					state.setContainerFact(cid, cf)
				}
			}
		}
		if recorded != nil {
			recorded[obj] = true
		}
		return true
	}
	f.visitCallMutationTargets(call, callMutationVisitor{
		state:       state,
		onDirectObj: killObj,
		onErrorsAsTarget: func(targetID *ast.Ident) bool {
			obj := f.info.ObjectOf(targetID)
			if obj == nil {
				return true
			}
			if ec != nil && ec.recordedMut != nil {
				ec.recordedMut[obj] = true
			}
			if recorded != nil {
				recorded[obj] = true
			}
			if pid, ok := f.paths.lookupVar(obj); ok {
				f.demoteErrorsAsTarget(state, pid, ec)
			}
			return true
		},
		onHeldSet: func(held bitSet) bool {
			f.killMutatedSet(held, state, ec, recorded, false)
			return true
		},
		onFallbackType: func(t types.Type) bool {
			if t == nil {
				return true
			}
			for _, obj := range f.addrTakenObjs {
				if typeMayContainPtrTo(t, obj.Type(), curPkg) {
					killObj(obj)
				}
			}
			return true
		},
	})
	f.widenCallMutableAddrHolders(call, state)
}

// widenCallMutableAddrHolders unions unknownAddrVar into any local address
// holder (and its aliases) that call can mutate via address-of (&pp, &box) or
// a mutable address-capable container/receiver (chan **S, []**S, map[K]**S,
// *Box, any), preserving monotone fallback in killIndirectWrite.
func (f *funcFlow) widenCallMutableAddrHolders(call *ast.CallExpr, state *flowState) {
	if call == nil || len(f.addrTakenObjs) == 0 {
		return
	}
	var unk bitSet
	unk.set(f.unknownAddrID())
	widenKey := func(key holderKey) {
		for _, k := range f.expandAliasedReadTargets(key, *state) {
			state.addAddrHolders(k, unk)
		}
	}
	var widenExpr func(expr ast.Expr)
	widenExpr = func(expr ast.Expr) {
		if expr == nil {
			return
		}
		ast.Inspect(expr, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return f.inCgoFile && isCgoSynthesizedFuncLit(x)
			case *ast.CallExpr:
				if isUnsafeNoEvalCall(f.info, x) {
					return false
				}
				if isRealCall(f.info, x) {
					if resType := f.info.TypeOf(x); resType != nil && !f.hasMutableAddrContainer(resType) {
						return false
					}
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
					if key, _, idxExprs, ok := f.holderPathOf(x.X); ok {
						if f.canHoldAddr(f.info.TypeOf(x.X)) {
							widenKey(key)
						}
						for _, idx := range idxExprs {
							widenExpr(idx)
						}
						return false
					}
				}
			case *ast.SelectorExpr:
				if key, _, idxExprs, ok := f.holderPathOf(x); ok {
					if f.hasMutableAddrContainer(f.info.TypeOf(x)) {
						widenKey(key)
					}
					for _, idx := range idxExprs {
						widenExpr(idx)
					}
					return false
				}
			case *ast.Ident:
				if key, _, _, ok := f.holderPathOf(x); ok && f.hasMutableAddrContainer(f.info.TypeOf(x)) {
					widenKey(key)
				}
			}
			return true
		})
	}

	f.visitCallAddrInputs(call, callAddrInputVisitor{
		onMethodRecv: func(recvExpr ast.Expr, key holderKey, recvType types.Type, _ []ast.Expr, hasPath, isPtrRecv bool) bool {
			if !hasPath {
				widenExpr(recvExpr)
				return true
			}
			if f.hasMutableAddrContainer(recvType) || (isPtrRecv && f.canHoldAddr(recvType)) {
				widenKey(key)
			}
			return true
		},
		onArg: func(arg ast.Expr) bool {
			widenExpr(arg)
			return true
		},
	})
}

func (f *funcFlow) callCanMutateAnyTargetViaAddr(call *ast.CallExpr, targets map[types.Object]bool) bool {
	curPkg := f.curPkg()
	found := false
	f.visitCallMutationTargets(call, callMutationVisitor{
		state: &f.mayFlowTaint,
		onDirectObj: func(obj types.Object) bool {
			if targets[obj] {
				found = true
				return false
			}
			return true
		},
		onErrorsAsTarget: func(targetID *ast.Ident) bool {
			if obj := f.info.ObjectOf(targetID); obj != nil && targets[obj] {
				found = true
				return false
			}
			return true
		},
		onHeldSet: func(held bitSet) bool {
			for obj := range targets {
				if id, ok := f.mutVars.lookupVar(obj); ok && held.has(id) {
					found = true
					return false
				}
			}
			return true
		},
		onFallbackType: func(t types.Type) bool {
			for obj := range targets {
				if f.addrTakenSet[obj] && typeMayContainPtrTo(t, obj.Type(), curPkg) {
					found = true
					return false
				}
			}
			return true
		},
	})
	return found
}

func (f *funcFlow) applyInvokedTaint(taint holderTaint, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	if taint.isEmpty() {
		return
	}
	expanded := f.expandInvokedTaint(taint, *state)
	f.killMutatedSet(expanded.mut, state, ec, recorded, true)
	f.demoteErrorsAsSet(expanded.errorsAsWrites, state, ec, recorded)
	f.clearKnownNilSet(expanded.nonNilWrites, state, ec, recorded)
	f.applyExpandedWrites(expanded.writes, state)
}

func (f *funcFlow) applyInvokedWritesOnly(taint holderTaint, state *flowState) {
	if taint.isEmpty() {
		return
	}
	expanded := f.expandTaint(taint, *state)
	f.applyExpandedWrites(expanded.writes, state)
}

func (f *funcFlow) applyExpandedWrites(writes closureWriteMap, state *flowState) {
	if len(writes) == 0 {
		return
	}
	// Expand each per-write RHS against a fixed snapshot so map iteration order
	// does not introduce nondeterminism across targets.
	type resolvedWrite struct {
		target holderKey
		taint  holderTaint
		addrs  bitSet
	}
	resolved := make([]resolvedWrite, 0, len(writes))
	for target, wt := range writes {
		if target.isZero() || wt.isEmpty() {
			continue
		}
		var ct holderTaint
		if wt.hasClosureTaint() {
			ct = f.expandTaint(wt.holderTaint, *state)
		}
		addrs := wt.addrs.clone()
		wt.addrRefs.forEach(func(id pathID) {
			if key, ok := f.refKeys.keyOf(id); ok {
				f.collectAliasedAddrHolders(*state, key, &addrs)
			}
		})
		resolved = append(resolved, resolvedWrite{
			target: target,
			taint:  ct,
			addrs:  addrs,
		})
	}
	for _, rw := range resolved {
		targets := f.expandAliasedTargets(rw.target, *state)
		for _, t := range targets {
			if !rw.taint.isEmpty() {
				state.addHolderTaint(t, rw.taint)
			}
			if !rw.addrs.isEmpty() {
				state.addAddrHolders(t, rw.addrs)
			}
		}
	}
}

func (f *funcFlow) demoteErrorsAsSet(bs bitSet, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	if bs.isEmpty() {
		return
	}
	_, fallbackPos := activeSiteNode(ec)
	bs.forEach(func(id pathID) {
		writePos := f.closureWritePos(id, fallbackPos)
		obj := f.mutVars.objOf(id)
		if obj == nil {
			p := f.mutVars.pathOf(id)
			if p.root == nil {
				return
			}
			f.applyClosureCompoundMut(p, writePos, state, ec, false, true, false)
			return
		}
		if ec != nil && ec.recordedMut != nil {
			ec.recordedMut[obj] = true
		}
		if recorded != nil {
			recorded[obj] = true
		}
		if pid, ok := f.paths.lookupVar(obj); ok {
			f.demoteErrorsAsTarget(state, pid, ec)
		}
		delete(state.errLinks, obj)
		delete(state.defaultErrLinks, obj)
	})
}

func (f *funcFlow) clearKnownNilSet(bs bitSet, state *flowState, ec *evalCtx, recorded map[types.Object]bool) {
	if bs.isEmpty() {
		return
	}
	_, fallbackPos := activeSiteNode(ec)
	bs.forEach(func(id pathID) {
		writePos := f.closureWritePos(id, fallbackPos)
		obj := f.mutVars.objOf(id)
		if obj == nil {
			p := f.mutVars.pathOf(id)
			if p.root == nil {
				return
			}
			f.applyClosureCompoundMut(p, writePos, state, ec, true, false, false)
			return
		}
		if ec != nil && ec.recordedMut != nil {
			ec.recordedMut[obj] = true
		}
		if recorded != nil {
			recorded[obj] = true
		}
		if pid, ok := f.paths.lookupVar(obj); ok {
			state.clearKnownNilOnPossibleNonNilWrite(pid)
			state.removeAliases(singleBit(pid))
			f.onClosureWritePathsPolicy(state, singleBit(pid), false, false, true, false, "", writePos, ec)
			p := f.paths.pathOf(pid)
			if p.root != nil {
				if subs := f.paths.strictSubPaths(p); !subs.isEmpty() {
					f.onClosureWritePathsPolicy(state, subs, false, false, false, false, "", writePos, ec)
					f.killPaths(state, subs, ec)
				}
			}
		}
		delete(state.errLinks, obj)
		delete(state.defaultErrLinks, obj)
	})
}

func (f *funcFlow) killMutatedSet(mut bitSet, state *flowState, ec *evalCtx, recorded map[types.Object]bool, isClosure bool) {
	if mut.isEmpty() {
		return
	}
	siteNode, fallbackPos := activeSiteNode(ec)
	var litNilContainers map[pathID]bool
	var litNilObjs map[types.Object]bool
	var litNilPaths map[string]bool
	mut.forEach(func(id pathID) {
		if f.mutVars.objOf(id) != nil {
			return
		}
		p := f.mutVars.pathOf(id)
		if p.root != nil && len(p.segs) > 0 {
			last := p.segs[len(p.segs)-1]
			if last.kind == pathSegConstIdx && last.indexKey == "*litnil" {
				if len(p.segs) == 1 {
					if litNilObjs == nil {
						litNilObjs = make(map[types.Object]bool)
					}
					litNilObjs[p.root] = true
				} else if parent, ok := p.parentPath(); ok {
					if cid, okC := f.containers.lookup(parent); okC {
						if litNilContainers == nil {
							litNilContainers = make(map[pathID]bool)
						}
						litNilContainers[cid] = true
					}
					if litNilPaths == nil {
						litNilPaths = make(map[string]bool)
					}
					litNilPaths[parent.canonDisplay] = true
				}
			}
		}
	})
	mut.forEach(func(id pathID) {
		writePos := f.closureWritePos(id, fallbackPos)
		obj := f.mutVars.objOf(id)
		if obj == unknownAddrVar {
			return
		}
		if obj == nil {
			p := f.mutVars.pathOf(id)
			if p.root == nil || len(p.segs) == 0 {
				return
			}
			last := p.segs[len(p.segs)-1]
			if last.kind == pathSegConstIdx && last.indexKey == "*litnil" {
				return
			}
			hasLitNil := litNilPaths[p.canonDisplay]
			if !hasLitNil && len(litNilContainers) > 0 {
				if parent, ok := p.parentPath(); ok {
					if cid, okC := f.containers.lookup(parent); okC && litNilContainers[cid] {
						hasLitNil = true
					}
				}
			}
			f.applyClosureCompoundMut(p, writePos, state, ec, false, false, hasLitNil)
			return
		}
		f.killVar(state, obj, ec)
		if isClosure {
			f.onClosureWritePathsPolicy(state, f.paths.pathsDependingOnVar(obj), litNilObjs[obj], false, false, false, "", writePos, ec)
		} else {
			f.onIndirectDowngradeObj(state, obj, nil, siteNode, fallbackPos, ec)
		}
		if bp, okV := obj.(*types.Var); okV && isContainerType(bp.Type()) {
			cp := bareVarPath(bp)
			if cid, okC := f.containers.lookup(cp); okC {
				f.clearContainerAllElems(state, cid)
				if isClosure {
					f.applyClosureContainerTriggerE(state, cid, cp.display, -1, false, false, false, litNilObjs[obj], writePos, ec)
				} else if ec == nil || !ec.hardOnly {
					cf := f.getContainerFact(*state, cid).clone()
					cf.knownZeroInit = false
					pol := f.effectiveContainerPolicy(cid, *state).Clone()
					ApplyOpaqueTargetTriggerC(&pol, ContainerImprecisionMutatingCall, fallbackPos, f.lineOf(fallbackPos), cp.display)
					cf.setPolicy(pol)
					state.setContainerFact(cid, cf)
				}
			}
		}
		if recorded != nil {
			recorded[obj] = true
		}
	})
}

// applyClosureCompoundMut applies [R-COPY] Trigger (e) & [R-CLOSURE] weak
// updates for a compound-path or container-element write inside an invoked,
// `go`-launched, or registered-and-triggered non-IIFE closure.
func (f *funcFlow) applyClosureCompoundMut(p canonPath, writePos token.Pos, state *flowState, ec *evalCtx, guaranteedNonNil, isErrorsAs, isLitNil bool) {
	if !state.reachable || p.root == nil || len(p.segs) == 0 {
		return
	}
	hardOnly := ec != nil && ec.hardOnly
	last := p.segs[len(p.segs)-1]

	weakUpdatePaths := func(affected bitSet, preserveNonNil, isContainerScope, isMapDelete bool, containerDisp string) {
		if affected.isEmpty() {
			return
		}
		f.onClosureWritePathsPolicy(state, affected, isLitNil, isMapDelete, preserveNonNil, isContainerScope, containerDisp, writePos, ec)
		if preserveNonNil {
			if !hardOnly {
				state.demoteEscapedProven(affected, false)
			} else {
				state.nonNil.andNot(affected)
				state.policyTrusted.andNot(affected)
				state.defaultOnlyTrusted.andNot(affected)
			}
			affected.forEach(func(pid pathID) {
				state.clearKnownNilOnPossibleNonNilWrite(pid)
				state.removeAliases(singleBit(pid))
				tp := f.paths.pathOf(pid)
				if tp.root != nil {
					if subs := f.paths.strictSubPaths(tp); !subs.isEmpty() {
						f.onClosureWritePathsPolicy(state, subs, false, false, false, false, "", writePos, ec)
						f.killPaths(state, subs, ec)
					}
				}
			})
			return
		}
		f.clearMayAliasInvalidatedPaths(state, affected, ec)
	}
	invalidateDescendantPaths := func(desc bitSet, isContainerScope bool, containerDisp string) {
		if desc.isEmpty() {
			return
		}
		f.onClosureWritePathsPolicy(state, desc, false, false, false, isContainerScope, containerDisp, writePos, ec)
		f.clearMayAliasInvalidatedPaths(state, desc, ec)
	}

	// 0. `*indirect:<type>` sentinel from an indirect `*p = ...` write inside a closure.
	if last.kind == pathSegConstIdx && strings.HasPrefix(last.indexKey, "*indirect:") {
		f.killIndirectIndexKeyWrite(p.typ, state, ec)
		f.killIndirectFieldAndElemWrites(p.typ, guaranteedNonNil, true, state, ec)
		return
	}

	// 0b. Synthetic pointer-based struct-field write (`<unknownAddr>.<fld>`)
	// through a closure-local alias or closure parameter (`c := a; c.Items = ...`,
	// `p := &k; p.ID++`, `func(c *T) { c.Items = ... }`).
	if p.root == unknownAddrVar && last.kind == pathSegField && last.field != nil {
		fld := last.field
		var fieldAliases bitSet
		f.paths.pathsWithField(fld).forEach(func(pid pathID) {
			cand := f.paths.pathOf(pid)
			if cand.root == nil {
				return
			}
			if f.pathIndexKeyMayAliasFieldWrite(cand, fld, p, false, false) {
				fieldAliases.set(pid)
				return
			}
			if !f.fieldWriteMayAliasTarget(p, fld, cand) {
				return
			}
			if guaranteedNonNil && !isErrorsAs && cand.lastField() == fld {
				weakUpdatePaths(singleBit(pid), true, false, false, "")
			} else {
				fieldAliases.set(pid)
			}
		})
		weakUpdatePaths(fieldAliases, false, false, false, "")
		if len(state.containers) > 0 || len(state.sliceAliases) > 0 {
			for cidIdx, cp := range f.containers.paths {
				if cp.root == nil {
					continue
				}
				if f.pathIndexKeyMayAliasFieldWrite(cp, fld, p, false, false) ||
					f.fieldWriteMayAliasTarget(p, fld, cp) {
					cid := pathID(cidIdx)
					f.clearContainerAllElems(state, cid)
					f.applyClosureContainerTriggerE(state, cid, cp.display, -1, false, false, false, isLitNil, writePos, ec)
				}
			}
		}
		return
	}

	// 0c. Synthetic container element write / delete / clear / copy through a
	// closure-local/param slice/map alias or dereferenced container pointer
	// (`s := k.A[:]; s[0]++`, `(*p)[0] = nil`, `s := xs; s[0] = nil`).
	if p.root == unknownAddrVar && last.kind == pathSegConstIdx &&
		(strings.HasPrefix(last.indexKey, "*elem:") || strings.HasPrefix(last.indexKey, "*elem-del:")) {
		delOnly := strings.HasPrefix(last.indexKey, "*elem-del:")
		contType := p.typ
		if f.containers != nil {
			for cidIdx, cp := range f.containers.paths {
				if !f.derefContainerMayAlias(contType, cp) {
					continue
				}
				cid := pathID(cidIdx)
				if cp.isMap {
					if !delOnly {
						fact := f.getContainerFact(*state, cid).clone()
						preAll := fact.allElemsHard || fact.allElemsSoft
						fact.allElemsHard = false
						fact.allElemsKnownNil = false
						if guaranteedNonNil && !hardOnly {
							fact.allElemsSoft = preAll
						} else {
							fact.allElemsSoft = false
						}
						fact.normalize()
						state.setContainerFact(cid, fact)
						f.applyClosureContainerTriggerE(state, cid, cp.display, -1, false, false, guaranteedNonNil, isLitNil, writePos, ec)
					}
					var direct, descendants bitSet
					f.paths.pathsInContainer(cp).forEach(func(pid pathID) {
						ep := f.paths.pathOf(pid)
						if len(ep.segs) == len(cp.segs)+1 {
							direct.set(pid)
						} else {
							descendants.set(pid)
						}
					})
					if delOnly {
						weakUpdatePaths(direct, false, true, true, cp.display)
					} else {
						weakUpdatePaths(direct, guaranteedNonNil, true, false, cp.display)
					}
					invalidateDescendantPaths(descendants, true, cp.display)
					f.invalidateNestedContainersInScope(state, cp, "", false, canonPath{})
					continue
				}
				fact := f.getContainerFact(*state, cid).clone()
				preAll := fact.allElemsHard || fact.allElemsSoft
				fact.allElemsHard = false
				fact.allElemsKnownNil = false
				if guaranteedNonNil && !hardOnly {
					fact.softInitConst.union(fact.initConst)
					fact.allElemsSoft = preAll
				} else {
					fact.allElemsSoft = false
					fact.softInitConst = bitSet{}
				}
				fact.initConst = bitSet{}
				if isLitNil {
					fact.knownZeroInit = true
				}
				fact.normalize()
				state.setContainerFact(cid, fact)
				f.applyClosureContainerTriggerE(state, cid, cp.display, -1, false, true, guaranteedNonNil, isLitNil, writePos, ec)
				var direct, descendants bitSet
				f.paths.pathsInContainer(cp).forEach(func(pid pathID) {
					ep := f.paths.pathOf(pid)
					if len(ep.segs) == len(cp.segs)+1 {
						direct.set(pid)
					} else {
						descendants.set(pid)
					}
				})
				weakUpdatePaths(direct, guaranteedNonNil, true, false, cp.display)
				invalidateDescendantPaths(descendants, true, cp.display)
				f.invalidateNestedContainersInScope(state, cp, "", false, canonPath{})
				f.invalidateIndexKeysForArrayContainer(state, cp, ec)
			}
		}
		return
	}

	// 1. `*deref` sentinel (`*s.ptr = ...`, `s.ptr.Reset()`, `load(s.ptr)`).
	if last.kind == pathSegConstIdx && last.indexKey == "*deref" {
		baseP := p.prefixAt(len(p.segs) - 1)
		killDerefBase := func(bp canonPath) {
			subs := f.paths.strictSubPaths(bp)
			f.onClosureWritePathsPolicy(state, subs, false, false, false, false, "", writePos, ec)
			f.killPaths(state, subs, ec)
			var keyDeps bitSet
			for _, pid := range f.paths.byIndexVar[bp.root] {
				if f.paths.pathOf(pid).usesStrictIndexKeyPrefix(bp) {
					keyDeps.set(pid)
				}
			}
			if !keyDeps.isEmpty() {
				f.onClosureWritePathsPolicy(state, keyDeps, false, false, false, false, "", writePos, ec)
				f.mayAliasInvalidatePathsFull(state, keyDeps, ec)
			}
			for cidIdx, cp := range f.containers.paths {
				if cp.hasStrictPrefix(bp) || cp.usesStrictIndexKeyPrefix(bp) {
					cid := pathID(cidIdx)
					f.clearContainerAllElems(state, cid)
					f.applyClosureContainerTriggerE(state, cid, cp.display, -1, false, false, false, false, writePos, ec)
				}
			}
		}
		killDerefBase(baseP)
		if basePID, okB := f.paths.lookupPath(baseP); okB && len(state.aliases) > 0 {
			var aliasBases []canonPath
			state.forEachAlias(basePID, func(otherPID pathID, _ linkDemoteMask) {
				aliasBases = append(aliasBases, f.paths.pathOf(otherPID))
			})
			for _, ab := range aliasBases {
				killDerefBase(ab)
			}
		}
		if isPointerType(baseP.typ) {
			f.killIndirectIndexKeyWrite(derefType(baseP.typ), state, ec)
		}
		return
	}

	// 2. `*del:<constKey>` sentinel (`delete(m, k)`, `clear(m)`): preserves map allElems* while killing per-key m[k].
	if last.kind == pathSegConstIdx && last.isMapIndex && len(last.indexKey) >= 5 && last.indexKey[:5] == "*del:" {
		mapP := p.prefixAt(len(p.segs) - 1)
		constKey := last.indexKey[5:]
		invalidateMapSpecific := func(mp canonPath, isDerived bool) {
			f.invalidateNestedContainersInScope(state, mp, constKey, constKey != "", canonPath{})
			if constKey == "" {
				weakUpdatePaths(f.paths.pathsInContainer(mp), false, true, true, mp.display)
				return
			}
			var affected bitSet
			f.paths.pathsInContainer(mp).forEach(func(pid pathID) {
				ep := f.paths.pathOf(pid)
				tSeg := ep.segs[len(mp.segs)]
				if tSeg.kind != pathSegConstIdx || tSeg.indexKey == constKey {
					affected.set(pid)
				}
			})
			weakUpdatePaths(affected, false, isDerived, true, mp.display)
		}
		invalidateMapSpecific(mapP, false)
		if mPID, okM := f.paths.lookupPath(mapP); okM && len(state.aliases) > 0 {
			forEachAliasInMap(state.aliases, mPID, func(otherPID pathID, mask linkDemoteMask) {
				invalidateMapSpecific(f.paths.pathOf(otherPID), !mask.isUndemoted())
			})
		}
		if f.cMeta != nil {
			if cid, okC := f.containers.lookup(mapP); okC {
				for otherIdx, otherP := range f.containers.paths {
					otherCID := pathID(otherIdx)
					if otherCID == cid || !otherP.isMap {
						continue
					}
					if f.derivedBacking(cid, otherCID) {
						invalidateMapSpecific(otherP, true)
					} else if f.speculativeExternalAlias(cid, otherCID) {
						var affected bitSet
						f.paths.pathsInContainer(otherP).forEach(func(pid pathID) {
							ep := f.paths.pathOf(pid)
							tSeg := ep.segs[len(otherP.segs)]
							if constKey == "" || tSeg.kind != pathSegConstIdx || tSeg.indexKey == constKey {
								affected.set(pid)
							}
						})
						if !affected.isEmpty() {
							state.demoteEscapedProven(affected, hardOnly)
							affected.forEach(func(pid pathID) {
								state.clearKnownNilForNonTargetingCall(pid, hardOnly)
							})
						}
					}
				}
			}
		}
		return
	}

	// 3. Slice/array element write (`xs[c] = rhs` or wildcard `xs[*]`).
	if !last.isMapIndex && (last.kind == pathSegConstIdx || last.kind == pathSegVarIdx || last.kind == pathSegSelKey) {
		if contP, okP := p.parentPath(); okP {
			cIdx, isConst := p.lastConstIndex()
			constKey := ""
			if isConst {
				constKey = last.indexKey
			}
			updateSliceContainer := func(targetCID pathID, disp string, exactConst, isDerived bool) {
				fact := f.getContainerFact(*state, targetCID).clone()
				preAll := fact.allElemsHard || fact.allElemsSoft
				fact.allElemsHard = false
				fact.allElemsKnownNil = false
				if exactConst {
					if guaranteedNonNil && !hardOnly {
						fact.softInitConst.union(fact.initConst)
						fact.allElemsSoft = preAll
					} else {
						fact.allElemsSoft = false
						if cIdx < 64 {
							fact.softInitConst.clear(pathID(cIdx))
						}
					}
					if cIdx < 64 {
						fact.initConst.clear(pathID(cIdx))
					}
				} else {
					if guaranteedNonNil && !hardOnly {
						fact.softInitConst.union(fact.initConst)
						fact.allElemsSoft = preAll
					} else {
						fact.allElemsSoft = false
						fact.softInitConst = bitSet{}
					}
					fact.initConst = bitSet{}
				}
				if isLitNil {
					fact.knownZeroInit = true
				}
				fact.normalize()
				state.setContainerFact(targetCID, fact)
				f.applyClosureContainerTriggerE(state, targetCID, disp, cIdx, exactConst, isDerived, guaranteedNonNil, isLitNil, writePos, ec)
			}

			invalidateContainerElems := func(cp canonPath, exactConst bool) {
				var exactDirect, broadDirect, exactDesc, broadDesc bitSet
				f.paths.pathsInContainer(cp).forEach(func(pid pathID) {
					ep := f.paths.pathOf(pid)
					tSeg := ep.segs[len(cp.segs)]
					isDirect := len(ep.segs) == len(cp.segs)+1
					if exactConst {
						if tSeg.kind == pathSegConstIdx && tSeg.indexKey == constKey {
							if isDirect {
								exactDirect.set(pid)
							} else {
								exactDesc.set(pid)
							}
						} else if tSeg.kind != pathSegConstIdx {
							if isDirect {
								broadDirect.set(pid)
							} else {
								broadDesc.set(pid)
							}
						}
					} else {
						if isDirect {
							broadDirect.set(pid)
						} else {
							broadDesc.set(pid)
						}
					}
				})
				weakUpdatePaths(exactDirect, guaranteedNonNil, false, false, cp.display)
				weakUpdatePaths(broadDirect, guaranteedNonNil, true, false, cp.display)
				invalidateDescendantPaths(exactDesc, false, cp.display)
				invalidateDescendantPaths(broadDesc, true, cp.display)
				f.invalidateNestedContainersInScope(state, cp, constKey, exactConst && constKey != "", canonPath{})
				f.invalidateIndexKeysForArrayContainer(state, cp, ec)
			}

			cid, hasCID := f.containers.lookup(contP)
			if hasCID {
				updateSliceContainer(cid, contP.display, isConst, false)
			}
			invalidateContainerElems(contP, isConst)

			var visited bitSet
			if hasCID {
				visited.set(cid)
				if len(state.sliceAliases) > 0 {
					forEachAliasInMap(state.sliceAliases, cid, func(otherCID pathID, mask linkDemoteMask) {
						visited.set(otherCID)
						exact := isConst && mask.isUndemoted()
						otherP := f.containers.pathOf(otherCID)
						updateSliceContainer(otherCID, otherP.display, exact, !mask.isUndemoted())
						invalidateContainerElems(otherP, exact)
					})
				}
				if f.cMeta != nil {
					for otherIdx, otherP := range f.containers.paths {
						otherCID := pathID(otherIdx)
						if visited.has(otherCID) {
							continue
						}
						if f.derivedBacking(cid, otherCID) {
							updateSliceContainer(otherCID, otherP.display, false, true)
							invalidateContainerElems(otherP, false)
						} else if f.speculativeExternalAlias(cid, otherCID) {
							f.demoteContainer(state, otherCID, hardOnly, true)
							elems := f.paths.pathsInContainer(otherP)
							if !elems.isEmpty() {
								state.demoteEscapedProven(elems, hardOnly)
								elems.forEach(func(pid pathID) {
									state.clearKnownNilForNonTargetingCall(pid, hardOnly)
								})
							}
						}
					}
				}
			}
			return
		}
	}

	// 4. Map element write (`m[k] = rhs` or wildcard `m[*]`).
	if last.isMapIndex {
		if mapP, okP := p.parentPath(); okP {
			constKey := ""
			if last.kind == pathSegConstIdx {
				constKey = last.indexKey
			}
			updateMapContainer := func(targetCID pathID, disp string) {
				fact := f.getContainerFact(*state, targetCID).clone()
				preAll := fact.allElemsHard || fact.allElemsSoft
				fact.allElemsHard = false
				fact.allElemsKnownNil = false
				if guaranteedNonNil && !hardOnly {
					fact.allElemsSoft = preAll
				} else {
					fact.allElemsSoft = false
				}
				fact.normalize()
				state.setContainerFact(targetCID, fact)
				f.applyClosureContainerTriggerE(state, targetCID, disp, -1, false, false, guaranteedNonNil, isLitNil, writePos, ec)
			}
			invalidateMapElems := func(mp canonPath) {
				var direct, descendants bitSet
				f.paths.pathsInContainer(mp).forEach(func(pid pathID) {
					ep := f.paths.pathOf(pid)
					tSeg := ep.segs[len(mp.segs)]
					if constKey == "" || tSeg.kind != pathSegConstIdx || tSeg.indexKey == constKey {
						if len(ep.segs) == len(mp.segs)+1 {
							direct.set(pid)
						} else {
							descendants.set(pid)
						}
					}
				})
				weakUpdatePaths(direct, guaranteedNonNil, true, false, mp.display)
				invalidateDescendantPaths(descendants, true, mp.display)
				f.invalidateNestedContainersInScope(state, mp, constKey, constKey != "", canonPath{})
			}

			cid, hasCID := f.containers.lookup(mapP)
			if hasCID {
				updateMapContainer(cid, mapP.display)
			}
			invalidateMapElems(mapP)

			var visited bitSet
			if hasCID {
				visited.set(cid)
			}
			if mPID, okM := f.paths.lookupPath(mapP); okM && len(state.aliases) > 0 {
				forEachAliasInMap(state.aliases, mPID, func(otherPID pathID, _ linkDemoteMask) {
					otherMap := f.paths.pathOf(otherPID)
					if otherCID, okOC := f.containers.lookup(otherMap); okOC {
						visited.set(otherCID)
						updateMapContainer(otherCID, otherMap.display)
					}
					invalidateMapElems(otherMap)
				})
			}
			if hasCID && f.cMeta != nil {
				for otherIdx, otherP := range f.containers.paths {
					otherCID := pathID(otherIdx)
					if visited.has(otherCID) || !otherP.isMap {
						continue
					}
					if f.derivedBacking(cid, otherCID) {
						updateMapContainer(otherCID, otherP.display)
						invalidateMapElems(otherP)
					} else if f.speculativeExternalAlias(cid, otherCID) {
						f.demoteContainer(state, otherCID, hardOnly, true)
						var affected bitSet
						f.paths.pathsInContainer(otherP).forEach(func(pid pathID) {
							ep := f.paths.pathOf(pid)
							tSeg := ep.segs[len(otherP.segs)]
							if constKey == "" || tSeg.kind != pathSegConstIdx || tSeg.indexKey == constKey {
								affected.set(pid)
							}
						})
						if !affected.isEmpty() {
							state.demoteEscapedProven(affected, hardOnly)
							affected.forEach(func(pid pathID) {
								state.clearKnownNilForNonTargetingCall(pid, hardOnly)
							})
						}
					}
				}
			}
			return
		}
	}

	// 5. General compound struct-field path write (`s.conn = rhs`, `box.Ptr = rhs`, `boxes[*].Ptr = rhs`, `errors.As(err, &s.target)`).
	var directMatching, keyMatching bitSet
	for i := range f.paths.len() {
		pid := pathID(i)
		cand := f.paths.pathOf(pid)
		if cand.root == nil {
			continue
		}
		if pathMatchesWithWildcardPrefix(p, cand) {
			directMatching.set(pid)
		} else if cand.usesIndexKeyPrefix(p) {
			// Changing a map/slice key field (even to a guaranteed non-nil value
			// like `k.P = new(int)` or via `errors.As`) changes the key itself
			// and MUST always fully invalidate the indexed path.
			keyMatching.set(pid)
		}
	}
	if !keyMatching.isEmpty() {
		f.mayAliasInvalidatePathsFull(state, keyMatching, ec)
	}
	if isErrorsAs {
		directMatching.forEach(func(pid pathID) {
			cand := f.paths.pathOf(pid)
			if len(cand.segs) == len(p.segs) {
				f.demoteErrorsAsTarget(state, pid, ec)
			} else {
				f.killPaths(state, singleBit(pid), ec)
			}
		})
	} else {
		var exactMatches, subMatches bitSet
		directMatching.forEach(func(pid pathID) {
			cand := f.paths.pathOf(pid)
			if len(cand.segs) == len(p.segs) {
				exactMatches.set(pid)
			} else {
				subMatches.set(pid)
			}
		})
		weakUpdatePaths(exactMatches, guaranteedNonNil, false, false, "")
		weakUpdatePaths(subMatches, false, false, false, "")
	}
	// Reset any containers nested under or keyed by p (`s.items = ...`, `k.P = ...`).
	for cidIdx, cp := range f.containers.paths {
		if pathMatchesWithWildcardPrefix(p, cp) || cp.usesIndexKeyPrefix(p) {
			cid := pathID(cidIdx)
			f.clearContainerAllElems(state, cid)
			f.applyClosureContainerTriggerE(state, cid, cp.display, -1, false, false, false, isLitNil, writePos, ec)
		}
	}
	// Propagate across live pointer/map/slice prefix aliases and field-aliasing candidates.
	invalidateRebased := func(rebased canonPath) {
		var exact, subs bitSet
		f.paths.pathsDependingOnPrefix(rebased).forEach(func(pid pathID) {
			if f.paths.pathOf(pid).equal(rebased) {
				exact.set(pid)
			} else {
				subs.set(pid)
			}
		})
		weakUpdatePaths(exact, guaranteedNonNil && !isErrorsAs, false, false, "")
		weakUpdatePaths(subs, false, false, false, "")
		for cidIdx, cp := range f.containers.paths {
			if cp.hasPrefix(rebased) || cp.usesIndexKeyPrefix(rebased) {
				cid := pathID(cidIdx)
				f.clearContainerAllElems(state, cid)
				f.applyClosureContainerTriggerE(state, cid, cp.display, -1, false, false, false, isLitNil, writePos, ec)
			}
		}
	}
	for _, pref := range p.strictTrackedPrefixes() {
		if !pref.isPtr && !pref.isMap {
			continue
		}
		if prefPID, ok := f.paths.lookupPath(pref); ok && len(state.aliases) > 0 {
			startSeg := len(pref.segs)
			var aliasBases []canonPath
			state.forEachAlias(prefPID, func(aliasBasePID pathID, _ linkDemoteMask) {
				aliasBases = append(aliasBases, f.paths.pathOf(aliasBasePID))
			})
			for _, aliasBase := range aliasBases {
				if rebased, okR := aliasBase.appendSuffix(p, startSeg); okR {
					invalidateRebased(rebased)
				}
			}
		}
	}
	if len(state.sliceAliases) > 0 {
		for k := range len(p.segs) {
			if p.segs[k].kind == pathSegField || p.segs[k].isMapIndex {
				continue
			}
			pref := p.prefixAt(k)
			if !isSliceType(pref.typ) {
				continue
			}
			prefCID, okC := f.containers.lookup(pref)
			if !okC {
				continue
			}
			var aliasSlices []canonPath
			forEachAliasInMap(state.sliceAliases, prefCID, func(otherCID pathID, _ linkDemoteMask) {
				aliasSlices = append(aliasSlices, f.containers.pathOf(otherCID))
			})
			for _, aliasSlice := range aliasSlices {
				if rebased, okR := aliasSlice.appendSuffix(p, k); okR {
					invalidateRebased(rebased)
				}
			}
		}
	}
	if fld := p.lastField(); fld != nil {
		writtenNoPtrHop := !p.hasPointerHopBeforeLastSeg() && !isPackageGlobalVar(p.root)
		writtenNonAliasingVal := writtenNoPtrHop && !f.hasAddrTakenValuePrefix(p)
		var fieldAliases bitSet
		f.paths.pathsWithField(fld).forEach(func(pid pathID) {
			cand := f.paths.pathOf(pid)
			if cand.root == nil || directMatching.has(pid) || keyMatching.has(pid) {
				return
			}
			if f.pathIndexKeyMayAliasFieldWrite(cand, fld, p, writtenNoPtrHop, writtenNonAliasingVal) {
				fieldAliases.set(pid)
				return
			}
			if !f.fieldWriteMayAliasTarget(p, fld, cand) {
				return
			}
			if guaranteedNonNil && !isErrorsAs && cand.lastField() == fld {
				weakUpdatePaths(singleBit(pid), true, false, false, "")
			} else {
				fieldAliases.set(pid)
			}
		})
		weakUpdatePaths(fieldAliases, false, false, false, "")

		if len(state.containers) > 0 || len(state.sliceAliases) > 0 {
			for cidIdx, cp := range f.containers.paths {
				if cp.root == nil || pathMatchesWithWildcardPrefix(p, cp) || cp.usesIndexKeyPrefix(p) {
					continue
				}
				if f.pathIndexKeyMayAliasFieldWrite(cp, fld, p, writtenNoPtrHop, writtenNonAliasingVal) ||
					f.fieldWriteMayAliasTarget(p, fld, cp) {
					cid := pathID(cidIdx)
					f.clearContainerAllElems(state, cid)
					f.applyClosureContainerTriggerE(state, cid, cp.display, -1, false, false, false, isLitNil, writePos, ec)
				}
			}
		}
	}
}

func (f *funcFlow) isRangeOverFunc(rs *ast.RangeStmt) bool {
	if rs == nil || rs.X == nil {
		return false
	}
	return typeMayBeFunc(f.info.TypeOf(rs.X))
}

// typeMayBeFunc reports whether t is a function type or a generic type
// parameter whose constraint type set includes a function type.
func typeMayBeFunc(t types.Type) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if tp, isTP := t.(*types.TypeParam); isTP {
		return typeParamMatchesAnyTerm(tp, typeMayBeFunc)
	}
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

func (f *funcFlow) isRangeOverChan(rs *ast.RangeStmt) bool {
	if rs == nil || rs.X == nil {
		return false
	}
	return typeMayBeChan(f.info.TypeOf(rs.X))
}

// typeMayBeChan reports whether t is a channel type or a generic type
// parameter whose constraint type set includes a channel type.
func typeMayBeChan(t types.Type) bool {
	return typeMayBeChanVisited(t, nil)
}

func typeMayBeChanVisited(t types.Type, visited map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if visited[t] {
		return false
	}
	switch u := t.(type) {
	case *types.Chan:
		return true
	case *types.Named:
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[u] = true
		return typeMayBeChanVisited(u.Underlying(), visited)
	case *types.TypeParam:
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[u] = true
		return typeMayBeChanVisited(u.Constraint(), visited)
	case *types.Interface:
		if visited == nil {
			visited = make(map[types.Type]bool)
		}
		visited[u] = true
		for i := range u.NumEmbeddeds() {
			if typeMayBeChanVisited(u.EmbeddedType(i), visited) {
				return true
			}
		}
		return false
	case *types.Union:
		for i := range u.Len() {
			if typeMayBeChanVisited(u.Term(i).Type(), visited) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func (f *funcFlow) isMethodCallFun(fun ast.Expr) bool {
	selExpr, ok := unwrapCallTarget(fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	sel := f.info.Selections[selExpr]
	return sel != nil && (sel.Kind() == types.MethodVal || sel.Kind() == types.MethodExpr)
}

func (f *funcFlow) callTaint(call *ast.CallExpr, state flowState) holderTaint {
	taint := f.exprTaint(call.Fun, state)
	if f.isMethodCallFun(call.Fun) {
		taint = flattenReturnsIntoDirect(taint)
		taint.retRefs.union(taint.refs)
	}
	for _, arg := range call.Args {
		argTaint := f.exprTaint(arg, state)
		argTaint = flattenReturnsIntoDirect(argTaint)
		argTaint.retRefs.union(argTaint.refs)
		taint.union(argTaint)
	}
	return taint
}

func (f *funcFlow) exprTaint(expr ast.Expr, state flowState) holderTaint {
	var taint holderTaint
	if expr == nil {
		return taint
	}
	f.collectExprTaint(expr, state, &taint)
	return taint
}

func (f *funcFlow) collectExprTaint(expr ast.Expr, state flowState, out *holderTaint) {
	if expr == nil {
		return
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if sub, ok := n.(ast.Expr); ok {
			if tv, hasType := f.info.Types[sub]; hasType && tv.IsValue() && tv.Type != nil && !f.canHoldClosure(tv.Type) {
				return false
			}
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				return true
			}
			out.mut.union(f.closureMutates[x])
			out.errorsAsWrites.union(f.closureErrorsAsWrites[x])
			out.nonNilWrites.union(f.closureNonNilWrites[x])
			out.refs.union(f.closureRefs[x])
			out.retRefs.union(f.closureRetRefs[x])
			out.starWrites.union(f.closureStarWrites[x])
			unionWriteMap(&out.writes, f.closureWrites[x])
			if ret, ok := f.closureReturns[x]; ok {
				r := ret
				unionHolderTaintPtr(&out.returns, &r)
			}
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
				for _, arg := range x.Args {
					f.collectExprTaint(arg, state, out)
				}
				return false
			}
			var callOut holderTaint
			f.walkCallReturnParts(x,
				func(funExpr ast.Expr) {
					var funTaint holderTaint
					f.collectExprTaint(funExpr, state, &funTaint)
					expandedFun := f.expandTaint(funTaint, state)
					if expandedFun.returns != nil {
						callOut.union(*expandedFun.returns)
					}
				},
				func(valExpr ast.Expr) {
					f.collectExprTaint(valExpr, state, &callOut)
				},
			)
			// Snapshot any currently bound mutations returned by a call
			// (e.g. fn := makeGetter() returning a currently bound reset)
			// while retaining refs for deferred bindings.
			expanded := f.expandTaint(callOut, state)
			out.union(expanded)
			return false
		case *ast.SelectorExpr:
			if key, recvType, idxExprs, ok := f.methodValReceiverPath(x); ok {
				if obj := f.implicitPtrRecvAddrObj(x); obj != nil {
					out.mut.set(f.mutVars.internVar(obj))
				}
				if f.canHoldClosure(recvType) {
					f.collectAliasedHolderTaint(state, key, out)
				}
				if f.canHoldAddr(recvType) {
					var held bitSet
					f.collectAliasedAddrHolders(state, key, &held)
					out.mut.union(f.withoutUnknownAddr(held))
				}
				for _, idx := range idxExprs {
					f.collectExprTaint(idx, state, out)
				}
				return false
			}
			if key, _, idxExprs, ok := f.holderPathOf(x); ok {
				f.collectAliasedHolderTaint(state, key, out)
				var held bitSet
				f.collectMethodValAliasedAddrHolders(state, key, &held)
				out.mut.union(f.withoutUnknownAddr(held))
				for _, idx := range idxExprs {
					f.collectExprTaint(idx, state, out)
				}
				return false
			}
		case *ast.Ident:
			if v, ok := f.info.ObjectOf(x).(*types.Var); ok {
				k := holderKey{root: v}
				f.collectAliasedHolderTaint(state, k, out)
				var held bitSet
				f.collectMethodValAliasedAddrHolders(state, k, &held)
				out.mut.union(f.withoutUnknownAddr(held))
			}
		}
		return true
	})
}

func (f *funcFlow) expandInvokedTaint(taint holderTaint, state flowState) holderTaint {
	out := f.expandTaint(taint, state)
	if !out.starWrites.isEmpty() {
		out = out.clone()
		f.resolveStarWrites(out.starWrites, state, out.writes, &out.mut, &out.nonNilWrites)
		out.errorsAsWrites.andNot(out.mut)
		out.nonNilWrites.andNot(out.errorsAsWrites)
	}
	return out
}

func (f *funcFlow) resolveStarWrites(
	starWrites bitSet,
	state flowState,
	writes closureWriteMap,
	mut, nonNilWrites *bitSet,
) {
	if starWrites.isEmpty() || len(f.addrTakenObjs) == 0 || f.starKeys == nil {
		return
	}
	starWrites.forEach(func(id pathID) {
		sk, ok := f.starKeys.keyOf(id)
		if !ok || sk.ref.isZero() || sk.elemType == nil {
			return
		}
		var addrs bitSet
		if state.reachable {
			f.collectAliasedAddrHolders(state, sk.ref, &addrs)
		}
		if len(writes) > 0 {
			readTargets := f.expandAliasedReadTargets(sk.ref, state)
			for wTarget, wt := range writes {
				if (wt.addrs.isEmpty() && wt.addrRefs.isEmpty()) || !holderKeyListsOverlap(readTargets, f.expandAliasedTargets(wTarget, state)) {
					continue
				}
				addrs.union(wt.addrs)
				if state.reachable && !wt.addrRefs.isEmpty() {
					wt.addrRefs.forEach(func(aid pathID) {
						if ak, ok := f.refKeys.keyOf(aid); ok {
							f.collectAliasedAddrHolders(state, ak, &addrs)
						}
					})
				}
			}
		}
		if !state.reachable || f.hasUnknownAddr(addrs) {
			for _, obj := range f.addrTakenObjs {
				f.recordStarWriteObj(obj, sk.elemType, sk.guaranteedNonNil, nil, mut, nonNilWrites)
			}
			return
		}
		addrs.forEach(func(mid pathID) {
			f.recordStarWriteObj(f.mutVars.objOf(mid), sk.elemType, sk.guaranteedNonNil, nil, mut, nonNilWrites)
		})
	})
	nonNilWrites.andNot(*mut)
}

func (f *funcFlow) expandTaint(taint holderTaint, state flowState) holderTaint {
	if taint.refs.isEmpty() && taint.retRefs.isEmpty() {
		return taint
	}
	out := f.resolveTaintFixpoint(taint, taintFixpointConfig{
		state:             state,
		hasState:          true,
		includeWriteAddrs: true,
	}).out
	if len(out.writes) > 0 && out.returns != nil {
		resolvedRet := f.resolveSelfWrittenTaint(*out.returns, out.writes, false)
		out.returns = &resolvedRet
	}
	return capHolderTaint(out, maxReturnTaintDepth, maxWriteTaintDepth)
}

// walkCallReturnParts classifies the subexpressions of call whose closure taint
// can flow into call's return value: visitVal receives direct value-carrying
// sources (method receiver when methodReturnInheritsReceiver holds, plus all
// non-receiver call arguments), while visitFun receives a non-method call's
// function expression so only its returnTaint flows to the call's result.
func (f *funcFlow) walkCallReturnParts(call *ast.CallExpr, visitFun, visitVal func(ast.Expr)) {
	if selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[selExpr]; sel != nil {
			switch sel.Kind() {
			case types.MethodVal:
				if f.methodReturnInheritsReceiver(f.info.TypeOf(call)) {
					visitVal(selExpr.X)
				}
				for _, arg := range call.Args {
					visitVal(arg)
				}
				return
			case types.MethodExpr:
				if len(call.Args) > 0 && f.methodReturnInheritsReceiver(f.info.TypeOf(call)) {
					visitVal(call.Args[0])
				}
				for i := 1; i < len(call.Args); i++ {
					visitVal(call.Args[i])
				}
				return
			}
		}
	}
	visitFun(call.Fun)
	for _, arg := range call.Args {
		visitVal(arg)
	}
}

func typeSwitchExpr(sw *ast.TypeSwitchStmt) ast.Expr {
	if sw == nil {
		return nil
	}
	switch a := sw.Assign.(type) {
	case *ast.AssignStmt:
		if len(a.Rhs) == 1 {
			if ta, ok := unwrapParen(a.Rhs[0]).(*ast.TypeAssertExpr); ok {
				return ta.X
			}
		}
	case *ast.ExprStmt:
		if ta, ok := unwrapParen(a.X).(*ast.TypeAssertExpr); ok {
			return ta.X
		}
	}
	return nil
}

// computeFlowInsensitiveHolders computes the flow-insensitive union of
// address-taken variables, address-holder aliases, struct-holder pointer
// aliases, and closure-holder kill summaries across body (inheriting
// parentKills) for both call-specific mutation queries and propagation into
// nested FuncLits.
func (f *funcFlow) computeFlowInsensitiveHolders(body *ast.BlockStmt, parentKills *enclosingKillSummary) (flowState, *enclosingKillSummary) {
	hasParent := parentKills != nil && parentKills.hasHolderEffect()
	hasLocal := f.hasHolderAddr ||
		len(f.addrTakenObjs) > 0 ||
		len(f.closureMutates) > 0 ||
		len(f.closureErrorsAsWrites) > 0 ||
		len(f.closureNonNilWrites) > 0 ||
		len(f.closureRefs) > 0 ||
		len(f.closureRetRefs) > 0 ||
		len(f.closureStarWrites) > 0 ||
		len(f.closureWrites) > 0 ||
		len(f.closureReturns) > 0 ||
		len(f.closureReturnAddrs) > 0 ||
		len(f.closureReturnAddrRefs) > 0
	if !hasParent && !hasLocal {
		if len(f.addrTakenAnySet) > 0 || len(f.recoverVars) > 0 || len(f.nonRecoverVars) > 0 || len(f.unsafeFuncVars) > 0 || len(f.mutatedOrAddrTakenObjs) > 0 {
			return flowState{}, &enclosingKillSummary{
				addrTakenAny:           cloneObjBoolMap(f.addrTakenAnySet),
				recoverVars:            cloneObjBoolMap(f.recoverVars),
				nonRecoverVars:         cloneObjBoolMap(f.nonRecoverVars),
				unsafeFuncVars:         cloneObjBoolMap(f.unsafeFuncVars),
				mutatedOrAddrTakenObjs: cloneObjBoolMap(f.mutatedOrAddrTakenObjs),
			}
		}
		return flowState{}, nil
	}

	st := flowState{reachable: true}
	if parentKills != nil {
		f.seedEnclosingKills(parentKills, &st, false)
	}
	f.seedExternalAddrHolders(parentKills, &st)

	var assigns []*ast.AssignStmt
	var specs []*ast.ValueSpec
	var ranges []*ast.RangeStmt
	var sends []*ast.SendStmt
	var typeSwitches []*ast.TypeSwitchStmt
	var calls []*ast.CallExpr
	var copyCalls []*ast.CallExpr
	deferredCalls := make(map[*ast.CallExpr]bool)
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return f.inCgoFile && isCgoSynthesizedFuncLit(x)
		case *ast.DeferStmt:
			if x.Call != nil {
				deferredCalls[x.Call] = true
			}
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN || x.Tok == token.DEFINE {
				assigns = append(assigns, x)
			}
		case *ast.ValueSpec:
			if len(x.Values) > 0 {
				specs = append(specs, x)
			}
		case *ast.RangeStmt:
			ranges = append(ranges, x)
		case *ast.SendStmt:
			sends = append(sends, x)
		case *ast.TypeSwitchStmt:
			typeSwitches = append(typeSwitches, x)
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if !deferredCalls[x] {
				if isRealCall(f.info, x) {
					calls = append(calls, x)
				} else if isBuiltinCall(f.info, x, "copy") && len(x.Args) == 2 {
					copyCalls = append(copyCalls, x)
				}
			}
		}
		return true
	})

	for {
		prev := st.clone()
		for _, a := range assigns {
			f.transferEnclosingAssign(a.Lhs, a.Rhs, &st)
		}
		for _, spec := range specs {
			lhs := make([]ast.Expr, len(spec.Names))
			for i, name := range spec.Names {
				lhs[i] = name
			}
			f.transferEnclosingAssign(lhs, spec.Values, &st)
		}
		for _, rs := range ranges {
			if srcTaint := f.exprTaint(rs.X, st); !srcTaint.isEmpty() {
				f.propagateHolderTaint(rs.Key, srcTaint, &st)
				f.propagateHolderTaint(rs.Value, srcTaint, &st)
			}
			var srcAddrs bitSet
			if f.isRangeOverFunc(rs) {
				if len(f.addrTakenObjs) > 0 {
					srcAddrs.set(f.unknownAddrID())
				}
			} else {
				srcAddrs = f.exprAddrHolders(rs.X, st)
			}
			if !srcAddrs.isEmpty() {
				f.propagateAddrHolders(rs.Key, srcAddrs, &st)
				f.propagateAddrHolders(rs.Value, srcAddrs, &st)
			}
		}
		for _, s := range sends {
			f.propagateSendTaint(s, &st)
		}
		for _, c := range copyCalls {
			f.propagateCopyTaint(c, &st)
		}
		for _, ts := range typeSwitches {
			swExpr := typeSwitchExpr(ts)
			if swExpr == nil || ts.Body == nil {
				continue
			}
			srcTaint := f.exprTaint(swExpr, st)
			srcAddrs := f.exprAddrHolders(swExpr, st)
			srcAliases := f.exprHolderAliases(swExpr, st)
			if srcTaint.isEmpty() && srcAddrs.isEmpty() && srcAliases.isEmpty() {
				continue
			}
			for _, stmt := range ts.Body.List {
				cc, ok := stmt.(*ast.CaseClause)
				if !ok {
					continue
				}
				implObj := f.info.Implicits[cc]
				if implObj == nil {
					continue
				}
				if !srcTaint.isEmpty() && f.canHoldClosure(implObj.Type()) {
					st.addHolderTaint(holderKey{root: implObj}, srcTaint)
				}
				if !srcAddrs.isEmpty() && f.canHoldAddr(implObj.Type()) {
					st.addAddrHolders(holderKey{root: implObj}, srcAddrs)
				}
				if !srcAliases.isEmpty() {
					st.addHolderAliases(holderKey{root: implObj}, srcAliases)
				}
			}
		}
		for i := len(calls) - 1; i >= 0; i-- {
			f.taintMethodReceiver(calls[i], &st)
			f.widenCallMutableAddrHolders(calls[i], &st)
		}
		for _, call := range calls {
			f.applyInvokedWritesOnly(f.callTaint(call, st), &st)
		}
		if st.equal(prev) {
			break
		}
	}

	var exactAddrLocals map[types.Object]bool
	if len(f.addrTakenObjs) > 0 {
		exactAddrLocals = make(map[types.Object]bool)
		for obj := range f.localDefs {
			if f.canHoldAddr(obj.Type()) {
				exactAddrLocals[obj] = true
			}
		}
		if parentKills != nil {
			for obj := range parentKills.exactAddrLocals {
				exactAddrLocals[obj] = true
			}
		}
	}

	summary := &enclosingKillSummary{
		mutVars:                f.mutVars,
		refKeys:                f.refKeys,
		starKeys:               f.starKeys,
		addrTakenObjs:          slices.Clone(f.addrTakenObjs),
		addrTakenAny:           cloneObjBoolMap(f.addrTakenAnySet),
		exactAddrLocals:        exactAddrLocals,
		holderState:            st.holderState,
		recoverVars:            cloneObjBoolMap(f.recoverVars),
		nonRecoverVars:         cloneObjBoolMap(f.nonRecoverVars),
		unsafeFuncVars:         cloneObjBoolMap(f.unsafeFuncVars),
		mutatedOrAddrTakenObjs: cloneObjBoolMap(f.mutatedOrAddrTakenObjs),
	}
	if !summary.hasEffect() {
		return st, nil
	}
	return st, summary
}

func (f *funcFlow) seedExternalAddrHolders(enclosing *enclosingKillSummary, state *flowState) {
	if len(f.addrTakenObjs) == 0 {
		return
	}
	var unk bitSet
	unk.set(f.unknownAddrID())
	for obj := range f.usedVars {
		if f.localDefs[obj] {
			continue
		}
		if enclosing != nil && enclosing.exactAddrLocals[obj] {
			continue
		}
		if !f.canHoldAddr(obj.Type()) {
			continue
		}
		state.addAddrHolders(holderKey{root: obj}, unk)
	}
}

func (f *funcFlow) transferEnclosingAssign(lhs, rhs []ast.Expr, st *flowState) {
	if len(lhs) == len(rhs) {
		for i := range lhs {
			snap := f.snapshotExprHolders(rhs[i], *st, nil)
			f.mergeHolderSubtree(lhs[i], snap, st)
			f.linkRefHolderAlias(lhs[i], rhs[i], nil, st)
		}
		return
	}
	if len(lhs) >= 2 && len(rhs) == 1 {
		snap := f.snapshotExprHolders(rhs[0], *st, nil)
		if len(lhs) == 2 {
			if _, isTA := unwrapParen(rhs[0]).(*ast.TypeAssertExpr); isTA {
				f.mergeHolderSubtree(lhs[0], snap, st)
				f.linkRefHolderAlias(lhs[0], rhs[0], nil, st)
				return
			}
		}
		taint := snap.flatTaint()
		addrs := snap.flatAddrs()
		for _, l := range lhs {
			f.propagateHolderTaint(l, taint, st)
			f.propagateAddrHolders(l, addrs, st)
		}
	}
}

func (f *funcFlow) seedEnclosingKills(src *enclosingKillSummary, dst *flowState, filterUsed bool) {
	if src == nil {
		return
	}
	var allowedRoots map[types.Object]bool
	if filterUsed {
		var childStarKeys []starWriteKey
		if f.starKeys != nil {
			childStarKeys = f.starKeys.keys
		}
		allowedRoots = collectReachableEnclosingRoots(src, f.usedVars, f.refKeys.keys, childStarKeys)
		if len(allowedRoots) == 0 {
			return
		}
	}
	var keep func(holderKey) bool
	if filterUsed {
		keep = func(k holderKey) bool { return allowedRoots[k.root] }
	}
	dst.holderState = dst.union(src.remap(src.holderTables(), f.holderTables(), keep))
}

func collectReachableEnclosingRoots(src *enclosingKillSummary, usedVars map[types.Object]bool, childRefKeys []holderKey, childStarKeys []starWriteKey) map[types.Object]bool {
	roots := make(map[types.Object]bool)
	var work []types.Object
	enqueueRoot := func(obj types.Object) {
		if obj != nil && !roots[obj] {
			roots[obj] = true
			work = append(work, obj)
		}
	}
	for obj := range usedVars {
		enqueueRoot(obj)
	}
	for _, k := range childRefKeys {
		enqueueRoot(k.root)
	}
	for _, sk := range childStarKeys {
		enqueueRoot(sk.ref.root)
	}
	enqueueRefBits := func(bs bitSet) {
		bs.forEach(func(id pathID) {
			if k, ok := src.refKeys.keyOf(id); ok {
				enqueueRoot(k.root)
			}
		})
	}
	enqueueStarBits := func(bs bitSet) {
		if src.starKeys == nil {
			return
		}
		bs.forEach(func(id pathID) {
			if sk, ok := src.starKeys.keyOf(id); ok {
				enqueueRoot(sk.ref.root)
			}
		})
	}
	var enqueueWriteMap func(wm closureWriteMap)
	var enqueueHolderTaint func(ht holderTaint)
	enqueueWriteMap = func(wm closureWriteMap) {
		for target, wt := range wm {
			enqueueRoot(target.root)
			enqueueRefBits(wt.refs)
			enqueueRefBits(wt.retRefs)
			enqueueStarBits(wt.starWrites)
			enqueueRefBits(wt.addrRefs)
			enqueueWriteMap(wt.writes)
			if wt.returns != nil {
				enqueueHolderTaint(*wt.returns)
			}
		}
	}
	enqueueHolderTaint = func(ht holderTaint) {
		enqueueRefBits(ht.refs)
		enqueueRefBits(ht.retRefs)
		enqueueStarBits(ht.starWrites)
		enqueueWriteMap(ht.writes)
		if ht.returns != nil {
			enqueueHolderTaint(*ht.returns)
		}
	}

	for len(work) > 0 {
		root := work[len(work)-1]
		work = work[:len(work)-1]
		for k, bs := range src.holderRefs {
			if k.root == root {
				enqueueRefBits(bs)
			}
		}
		for k, bs := range src.holderRetRefs {
			if k.root == root {
				enqueueRefBits(bs)
			}
		}
		for k, bs := range src.holderStarWrites {
			if k.root == root {
				enqueueStarBits(bs)
			}
		}
		for k, wm := range src.holderWrites {
			if k.root == root {
				enqueueWriteMap(wm)
			}
		}
		for k, ret := range src.holderReturns {
			if k.root == root {
				enqueueHolderTaint(ret)
			}
		}
		for k, bs := range src.holderAliases {
			if k.root == root {
				enqueueRefBits(bs)
			}
		}
	}
	return roots
}
