package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

func relativeSuffixOrRoot(srcKey, k holderKey) string {
	if srcKey.isPrefixOf(k) {
		return srcKey.relativeSuffix(k)
	}
	return ""
}

func forEachHolderPrefix(cur holderKey, fn func(prefix holderKey, rel string)) {
	if cur.root == nil {
		return
	}
	fn(holderKey{root: cur.root}, cur.fields)
	if cur.fields == "" {
		return
	}
	for i := 0; i < len(cur.fields); i++ {
		if cur.fields[i] == '.' {
			fn(holderKey{root: cur.root, fields: cur.fields[:i]}, cur.fields[i+1:])
		}
	}
	fn(cur, "")
}

func groupHolderKeysByRoot(m map[holderKey]bitSet) map[types.Object][]holderKey {
	byRoot := make(map[types.Object][]holderKey, len(m))
	for k := range m {
		byRoot[k.root] = append(byRoot[k.root], k)
	}
	return byRoot
}

func (f *funcFlow) expandAliasedTargets(key holderKey, state flowState) []holderKey {
	if key.isZero() {
		return nil
	}
	key = capHolderKey(key)
	if len(state.holderAliases) == 0 {
		return []holderKey{key}
	}
	out := []holderKey{key}
	seen := map[holderKey]bool{key: true}
	for i := 0; i < len(out); i++ {
		cur := out[i]
		forEachHolderPrefix(cur, func(prefix holderKey, rel string) {
			aliasTargets, ok := state.holderAliases[prefix]
			if !ok {
				return
			}
			aliasTargets.forEach(func(refID pathID) {
				baseKey, ok := f.refKeys.keyOf(refID)
				if !ok || baseKey.isZero() {
					return
				}
				expanded := baseKey.join(rel)
				if !seen[expanded] {
					seen[expanded] = true
					out = append(out, expanded)
				}
			})
		})
	}
	return out
}

// expandAliasedReadTargets expands key for holder reads and call-arg/receiver
// queries by following BOTH prefix aliases (aliasKey.isPrefixOf(cur)) and
// descendant aliases (cur.isPrefixOf(aliasKey), e.g. querying `h` reaches `srv`
// via `h.srv -> srv`). Write targets continue to use prefix-only
// expandAliasedTargets so sibling field writes never corrupt unrelated aliases.
func (f *funcFlow) expandAliasedReadTargets(key holderKey, state flowState) []holderKey {
	if key.isZero() {
		return nil
	}
	key = capHolderKey(key)
	if len(state.holderAliases) == 0 {
		return []holderKey{key}
	}
	var byRoot map[types.Object][]holderKey
	if len(state.holderAliases) > 8 {
		byRoot = groupHolderKeysByRoot(state.holderAliases)
	}
	out := []holderKey{key}
	seen := map[holderKey]bool{key: true}
	visitTargets := func(aliasTargets bitSet, rel string) {
		aliasTargets.forEach(func(refID pathID) {
			baseKey, ok := f.refKeys.keyOf(refID)
			if !ok || baseKey.isZero() {
				return
			}
			expanded := baseKey.join(rel)
			if !seen[expanded] {
				seen[expanded] = true
				out = append(out, expanded)
			}
		})
	}
	for i := 0; i < len(out); i++ {
		cur := out[i]
		if byRoot != nil {
			for _, aliasKey := range byRoot[cur.root] {
				switch {
				case aliasKey.isPrefixOf(cur):
					visitTargets(state.holderAliases[aliasKey], aliasKey.relativeSuffix(cur))
				case cur.isPrefixOf(aliasKey):
					visitTargets(state.holderAliases[aliasKey], "")
				}
			}
			continue
		}
		for aliasKey, aliasTargets := range state.holderAliases {
			switch {
			case aliasKey.isPrefixOf(cur):
				visitTargets(aliasTargets, aliasKey.relativeSuffix(cur))
			case cur.isPrefixOf(aliasKey):
				visitTargets(aliasTargets, "")
			}
		}
	}
	return out
}

func (f *funcFlow) collectAliasedHolderTaint(state flowState, query holderKey, out *holderTaint) {
	if !state.hasClosureTaint() {
		return
	}
	for _, q := range f.expandAliasedReadTargets(query, state) {
		state.collectOverlappingHolderTaint(q, out)
	}
}

func (f *funcFlow) collectAliasedAddrHolders(state flowState, query holderKey, out *bitSet) {
	if len(state.addrHolders) == 0 {
		return
	}
	for _, q := range f.expandAliasedReadTargets(query, state) {
		state.collectOverlappingAddrHolders(q, out)
	}
}

func isRefHolderType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Chan, *types.Map, *types.Slice, *types.Interface:
		return true
	default:
		return false
	}
}

// peelRefAliasExpr strips parentheses, single-argument type conversions whose
// target type can hold a closure or tracked address, and type assertions whose
// asserted type can hold a closure or tracked address, so reference-holder
// alias tracking sees through wrappers like Resetter(srv), (*ResetServer)(x),
// and x.(*ResetServer).
func (f *funcFlow) peelRefAliasExpr(expr ast.Expr) ast.Expr {
	cur := expr
	for cur != nil {
		cur = unwrapParen(cur)
		switch e := cur.(type) {
		case *ast.CallExpr:
			if len(e.Args) != 1 {
				return cur
			}
			tv, ok := f.info.Types[e.Fun]
			if !ok || !tv.IsType() || (!f.canHoldClosure(tv.Type) && !f.canHoldAddr(tv.Type)) {
				return cur
			}
			argType := f.info.TypeOf(e.Args[0])
			if argType != nil && !f.canHoldClosure(argType) && !f.canHoldAddr(argType) {
				return cur
			}
			cur = e.Args[0]
		case *ast.TypeAssertExpr:
			if e.Type == nil {
				return cur
			}
			tv, ok := f.info.Types[e.Type]
			if !ok || (!f.canHoldClosure(tv.Type) && !f.canHoldAddr(tv.Type)) {
				return cur
			}
			cur = e.X
		case *ast.SliceExpr:
			tv, ok := f.info.Types[e]
			if !ok || (!f.canHoldClosure(tv.Type) && !f.canHoldAddr(tv.Type)) {
				return cur
			}
			cur = e.X
		default:
			return cur
		}
	}
	return cur
}

func (f *funcFlow) prescanRefHolderCopy(lhs, rhs []ast.Expr) {
	for i := range lhs {
		if _, _, _, dstOK := f.holderPathOf(lhs[i]); !dstOK {
			continue
		}
		src := f.peelRefAliasExpr(rhs[i])
		if _, isMethodVal := f.methodValAliasTarget(src); isMethodVal {
			f.hasHolderAddr = true
			return
		}
		if _, srcExact, idxExprs, srcOK := f.holderPathOf(src); !srcOK || !srcExact || len(idxExprs) > 0 {
			continue
		}
		srcType := f.info.TypeOf(src)
		if isRefHolderType(srcType) && (f.canHoldClosure(srcType) || f.canHoldAddr(srcType)) {
			f.hasHolderAddr = true
			return
		}
	}
}

func collectHolderSubtree(state flowState, q holderKey, wantTaint, wantAddrs bool, snap *holderSubtree) {
	collectHolderSubtreeAt(state, q, "", false, wantTaint, wantAddrs, snap)
}

func joinHolderSuffix(base, rel string) string {
	if base == "" {
		return rel
	}
	if rel == "" {
		return base
	}
	return base + "." + rel
}

func collectHolderSubtreeAt(state flowState, q holderKey, baseSuffix string, flatten, wantTaint, wantAddrs bool, snap *holderSubtree) {
	suffixFor := func(k holderKey) string {
		if flatten {
			return baseSuffix
		}
		return joinHolderSuffix(baseSuffix, relativeSuffixOrRoot(q, k))
	}
	if wantTaint {
		for k, bs := range state.holderMutates {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{mut: bs})
			}
		}
		for k, bs := range state.holderErrorsAsWrites {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{errorsAsWrites: bs})
			}
		}
		for k, bs := range state.holderNonNilWrites {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{nonNilWrites: bs})
			}
		}
		for k, rs := range state.holderRefs {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{refs: rs})
			}
		}
		for k, rs := range state.holderRetRefs {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{retRefs: rs})
			}
		}
		for k, sw := range state.holderStarWrites {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{starWrites: sw})
			}
		}
		for k, ws := range state.holderWrites {
			if k.overlaps(q) {
				snap.addTaint(suffixFor(k), holderTaint{writes: ws})
			}
		}
		for k, ret := range state.holderReturns {
			if k.overlaps(q) {
				r := ret
				snap.addTaint(suffixFor(k), holderTaint{returns: &r})
			}
		}
	}
	if wantAddrs {
		for k, bs := range state.addrHolders {
			if k.overlaps(q) {
				snap.addAddrs(suffixFor(k), bs)
			}
		}
	}
}

func (f *funcFlow) clearHolderSubtree(state *flowState, prefix holderKey) {
	if prefix.isZero() {
		return
	}
	f.materializeAndDetachIncomingAliases(state, []holderKey{prefix})
	state.deleteHolderSubtree(prefix)
	state.deleteAddrSubtree(prefix)
	state.deleteHolderAliasSubtree(prefix)
}

// materializeAndDetachIncomingAliases prepares state for strongly overwriting
// every holder subtree in prefixes: for every non-overwritten alias key `a`
// pointing to an overwritten target `t` (prefix.isPrefixOf(t)), it copies `t`'s
// current taint and address holders from overwritten targets onto `a`,
// preserves surviving outgoing aliases and sibling alias links (preserving
// exact sub-paths capped at maxHolderKeyDepth), then drops the stale `a -> t`
// edge.
func (f *funcFlow) materializeAndDetachIncomingAliases(state *flowState, prefixes []holderKey) {
	if len(state.holderAliases) == 0 || len(prefixes) == 0 {
		return
	}
	isCleared := func(k holderKey) bool {
		for _, p := range prefixes {
			if p.isPrefixOf(k) {
				return true
			}
		}
		return false
	}

	type incomingEdge struct {
		aliasKey  holderKey
		targetKey holderKey
		targetID  pathID
	}
	var edges []incomingEdge
	siblingsByTarget := make(map[holderKey][]holderKey)

	for aliasKey, targets := range state.holderAliases {
		if isCleared(aliasKey) {
			continue
		}
		targets.forEach(func(refID pathID) {
			targetKey, ok := f.refKeys.keyOf(refID)
			if !ok || targetKey.isZero() || !isCleared(targetKey) {
				return
			}
			edges = append(edges, incomingEdge{
				aliasKey:  aliasKey,
				targetKey: targetKey,
				targetID:  refID,
			})
			siblingsByTarget[targetKey] = append(siblingsByTarget[targetKey], aliasKey)
		})
	}
	if len(edges) == 0 {
		return
	}

	type materializedAdd struct {
		dst   holderKey
		taint holderTaint
		addrs bitSet
		alias bitSet
	}
	var adds []materializedAdd

	hasTaint := state.hasClosureTaint()
	hasAddrs := len(state.addrHolders) > 0
	expandedCache := make(map[holderKey][]holderKey)
	expandCached := func(k holderKey) []holderKey {
		if res, ok := expandedCache[k]; ok {
			return res
		}
		res := f.expandAliasedTargets(k, *state)
		expandedCache[k] = res
		return res
	}
	aliasesByRoot := groupHolderKeysByRoot(state.holderAliases)

	for _, e := range edges {
		var snap holderSubtree
		for _, q := range expandCached(e.targetKey) {
			if !isCleared(q) {
				if q != e.aliasKey {
					var bs bitSet
					bs.set(f.refKeys.internKey(q))
					snap.addAliases("", bs)
				}
				continue
			}
			if hasTaint || hasAddrs {
				collectHolderSubtree(*state, q, hasTaint, hasAddrs, &snap)
			}
		}

		for _, k := range aliasesByRoot[e.targetKey.root] {
			if !e.targetKey.isPrefixOf(k) {
				continue
			}
			bs := state.holderAliases[k]
			rel := e.targetKey.relativeSuffix(k)
			dst := e.aliasKey.join(rel)
			var kept bitSet
			bs.forEach(func(refID pathID) {
				refKey, ok := f.refKeys.keyOf(refID)
				if !ok || refKey.isZero() {
					return
				}
				if !isCleared(refKey) {
					if refKey != dst {
						kept.set(refID)
					}
					return
				}
				if e.targetKey.isPrefixOf(refKey) {
					remapped := e.aliasKey.join(e.targetKey.relativeSuffix(refKey))
					if remapped != dst {
						kept.set(f.refKeys.internKey(remapped))
					}
					return
				}
				for _, tr := range expandCached(refKey) {
					if !isCleared(tr) {
						if tr != dst {
							kept.set(f.refKeys.internKey(tr))
						}
						continue
					}
					if hasTaint {
						var trTaint holderTaint
						state.collectOverlappingHolderTaint(tr, &trTaint)
						snap.addTaint(rel, trTaint)
					}
					if hasAddrs {
						var trAddrs bitSet
						state.collectOverlappingAddrHolders(tr, &trAddrs)
						snap.addAddrs(rel, trAddrs)
					}
				}
			})
			snap.addAliases(rel, kept)
		}

		for _, sib := range siblingsByTarget[e.targetKey] {
			if sib == e.aliasKey {
				continue
			}
			var bs bitSet
			bs.set(f.refKeys.internKey(sib))
			snap.addAliases("", bs)
		}

		for suffix, taint := range snap.taints {
			adds = append(adds, materializedAdd{dst: e.aliasKey.join(suffix), taint: taint})
		}
		for suffix, addrs := range snap.addrs {
			adds = append(adds, materializedAdd{dst: e.aliasKey.join(suffix), addrs: addrs})
		}
		for suffix, aliases := range snap.aliases {
			adds = append(adds, materializedAdd{dst: e.aliasKey.join(suffix), alias: aliases})
		}
	}

	for _, e := range edges {
		bs, ok := state.holderAliases[e.aliasKey]
		if !ok {
			continue
		}
		bs.clear(e.targetID)
		if bs.isEmpty() {
			delete(state.holderAliases, e.aliasKey)
		} else {
			state.holderAliases[e.aliasKey] = bs
		}
	}

	for _, add := range adds {
		if !add.taint.isEmpty() {
			state.addHolderTaint(add.dst, add.taint)
		}
		if !add.addrs.isEmpty() {
			state.addAddrHolders(add.dst, add.addrs)
		}
		if !add.alias.isEmpty() {
			state.addHolderAliases(add.dst, add.alias)
		}
	}
}

// linkRefHolderAlias records a may-alias edge (dst -> src) when assigning a
// reference container (pointer, channel, map, or slice) capable of holding a
// closure or tracked address between two exact holder paths. Because both
// holder reads and writes expand aliases via expandAliasedTargets, mutations
// through dst propagate to src and mutations through src are observed via dst
// without preserving stale field taint when src's fields are later overwritten.
func (f *funcFlow) linkRefHolderAlias(lhs, rhs ast.Expr, clearedPrefixes []holderKey, out *flowState) {
	if lhs == nil || rhs == nil {
		return
	}
	dstKey, _, _, dstOK := f.holderPathOf(lhs)
	if !dstOK {
		return
	}
	dstKey = capHolderKey(dstKey)
	if dstType := f.lhsTargetType(lhs); dstType != nil && !f.canHoldClosure(dstType) && !f.canHoldAddr(dstType) {
		return
	}
	src := f.peelRefAliasExpr(rhs)
	if recvKey, ok := f.methodValAliasTarget(src); ok {
		if dstKey == recvKey || isKeyCleared(recvKey, clearedPrefixes) {
			return
		}
		var dstToRecv bitSet
		dstToRecv.set(f.refKeys.internKey(recvKey))
		out.addHolderAliases(dstKey, dstToRecv)
		return
	}
	srcKey, srcExact, idxExprs, srcOK := f.holderPathOf(src)
	if !srcOK || !srcExact || len(idxExprs) > 0 {
		return
	}
	srcKey = capHolderKey(srcKey)
	if dstKey == srcKey {
		return
	}
	if isKeyCleared(srcKey, clearedPrefixes) {
		return
	}
	srcType := f.info.TypeOf(src)
	if !isRefHolderType(srcType) || (!f.canHoldClosure(srcType) && !f.canHoldAddr(srcType)) {
		return
	}
	var dstToSrc bitSet
	dstToSrc.set(f.refKeys.internKey(srcKey))
	out.addHolderAliases(dstKey, dstToSrc)
}

// methodValAliasTarget reports whether expr is a bound method value (e.g.
// b.Clear or srv.Reset) whose receiver is a tracked reference/pointer closure-
// or address-holder at an exact selector path, returning the receiver key so
// the method value observes subsequent receiver mutations until rebind.
func (f *funcFlow) methodValAliasTarget(expr ast.Expr) (holderKey, bool) {
	selExpr, ok := unwrapParen(expr).(*ast.SelectorExpr)
	if !ok {
		return holderKey{}, false
	}
	sel := f.info.Selections[selExpr]
	if sel == nil || sel.Kind() != types.MethodVal {
		return holderKey{}, false
	}
	baseKey, baseExact, idxExprs, hasBase := f.holderPathOf(selExpr.X)
	if !hasBase || !baseExact || len(idxExprs) > 0 {
		return holderKey{}, false
	}
	promotedNames, effRecvType := promotedReceiverSelection(sel)
	if len(promotedNames) > 0 {
		baseKey = baseKey.join(strings.Join(promotedNames, "."))
	}
	if !f.canHoldClosure(effRecvType) && !f.canHoldAddr(effRecvType) {
		return holderKey{}, false
	}
	isPtrRecv := isRefHolderType(effRecvType)
	if !isPtrRecv {
		if fn, ok := sel.Obj().(*types.Func); ok {
			if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil {
				isPtrRecv = isPointerType(sig.Recv().Type())
			}
		}
	}
	if !isPtrRecv {
		return holderKey{}, false
	}
	return capHolderKey(baseKey), true
}

func isKeyCleared(key holderKey, clearedPrefixes []holderKey) bool {
	for _, p := range clearedPrefixes {
		if p.isPrefixOf(key) {
			return true
		}
	}
	return false
}

func (f *funcFlow) filterClearedAliases(aliases bitSet, clearedPrefixes []holderKey) bitSet {
	if aliases.isEmpty() || len(clearedPrefixes) == 0 {
		return aliases
	}
	var out bitSet
	aliases.forEach(func(id pathID) {
		if k, ok := f.refKeys.keyOf(id); ok && !isKeyCleared(k, clearedPrefixes) {
			out.set(id)
		}
	})
	return out
}

// collectCompositeLitSubtree records per-field (for structs) or container-level
// (for slices/arrays/maps) holder taints, address holders, and ref-holder
// aliases for keyed and positional composite literals (including &T{...}).
func (f *funcFlow) collectCompositeLitSubtree(
	expr ast.Expr,
	prefix string,
	flatten bool,
	state flowState,
	clearedPrefixes []holderKey,
	snap *holderSubtree,
) bool {
	cur := f.peelRefAliasExpr(expr)
	if u, ok := cur.(*ast.UnaryExpr); ok && u.Op == token.AND {
		if inner, isLit := unwrapParen(u.X).(*ast.CompositeLit); isLit {
			cur = inner
		}
	}
	lit, ok := cur.(*ast.CompositeLit)
	if !ok {
		return false
	}
	litType := f.info.TypeOf(lit)
	if litType == nil {
		return false
	}
	if _, isTP := litType.(*types.TypeParam); isTP {
		return false
	}
	underlying := types.Unalias(litType).Underlying()

	addElemAt := func(elem ast.Expr, suffix string, elemFlatten bool) {
		if elem == nil {
			return
		}
		unwrapped := f.peelRefAliasExpr(elem)
		if f.collectCompositeLitSubtree(unwrapped, suffix, elemFlatten, state, clearedPrefixes, snap) {
			return
		}
		if srcKey, srcExact, idxExprs, hasPath := f.holderPathOf(unwrapped); hasPath && len(idxExprs) == 0 {
			elemType := f.info.TypeOf(unwrapped)
			wantTaint := (elemType == nil || f.canHoldClosure(elemType)) && state.hasClosureTaint()
			wantAddrs := (elemType == nil || f.canHoldAddr(elemType)) && len(state.addrHolders) > 0
			var aliasesByRoot map[types.Object][]holderKey
			if len(state.holderAliases) > 8 {
				aliasesByRoot = groupHolderKeysByRoot(state.holderAliases)
			}
			for _, q := range f.expandAliasedTargets(srcKey, state) {
				if wantTaint || wantAddrs {
					collectHolderSubtreeAt(state, q, suffix, elemFlatten, wantTaint, wantAddrs, snap)
				}
				if aliasesByRoot != nil {
					for _, k := range aliasesByRoot[q.root] {
						if k.overlaps(q) {
							if filtered := f.filterClearedAliases(state.holderAliases[k], clearedPrefixes); !filtered.isEmpty() {
								dstSuffix := suffix
								if !elemFlatten {
									dstSuffix = joinHolderSuffix(suffix, relativeSuffixOrRoot(q, k))
								}
								snap.addAliases(dstSuffix, filtered)
							}
						}
					}
				} else {
					for k, bs := range state.holderAliases {
						if k.overlaps(q) {
							if filtered := f.filterClearedAliases(bs, clearedPrefixes); !filtered.isEmpty() {
								dstSuffix := suffix
								if !elemFlatten {
									dstSuffix = joinHolderSuffix(suffix, relativeSuffixOrRoot(q, k))
								}
								snap.addAliases(dstSuffix, filtered)
							}
						}
					}
				}
			}
			if srcExact && isRefHolderType(elemType) && (wantTaint || wantAddrs) {
				cappedSrc := capHolderKey(srcKey)
				if !isKeyCleared(cappedSrc, clearedPrefixes) {
					var aliasSet bitSet
					aliasSet.set(f.refKeys.internKey(cappedSrc))
					snap.addAliases(suffix, aliasSet)
				}
			}
			return
		}
		snap.addTaint(suffix, f.exprTaint(unwrapped, state))
		snap.addAddrs(suffix, f.exprAddrHolders(unwrapped, state))
		snap.addAliases(suffix, f.filterClearedAliases(f.exprHolderAliases(unwrapped, state), clearedPrefixes))
	}

	switch u := underlying.(type) {
	case *types.Struct:
		for i, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				if fid, ok := kv.Key.(*ast.Ident); ok {
					dstSuffix := prefix
					if !flatten {
						dstSuffix = joinHolderSuffix(prefix, fid.Name)
					}
					addElemAt(kv.Value, dstSuffix, flatten)
				}
				continue
			}
			if i < u.NumFields() {
				dstSuffix := prefix
				if !flatten {
					dstSuffix = joinHolderSuffix(prefix, u.Field(i).Name())
				}
				addElemAt(elt, dstSuffix, flatten)
			}
		}
		return true
	case *types.Slice, *types.Array:
		for _, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				addElemAt(kv.Value, prefix, true)
			} else {
				addElemAt(elt, prefix, true)
			}
		}
		return true
	case *types.Map:
		for _, elt := range lit.Elts {
			if kv, isKV := elt.(*ast.KeyValueExpr); isKV {
				addElemAt(kv.Key, prefix, true)
				addElemAt(kv.Value, prefix, true)
			}
		}
		return true
	default:
		return false
	}
}

func (f *funcFlow) exprHolderAliases(expr ast.Expr, state flowState) bitSet {
	var out bitSet
	if expr == nil {
		return out
	}
	cur := f.peelRefAliasExpr(expr)
	switch e := cur.(type) {
	case *ast.UnaryExpr:
		if e.Op == token.AND && !f.errorsAsAddrExprs[e] {
			if key, _, _, ok := f.holderPathOf(e.X); ok {
				t := f.info.TypeOf(e.X)
				if f.canHoldClosure(t) || f.canHoldAddr(t) {
					out.set(f.refKeys.internKey(key))
				}
			}
		}
	case *ast.Ident, *ast.SelectorExpr:
		if recvKey, ok := f.methodValAliasTarget(cur); ok {
			out.set(f.refKeys.internKey(recvKey))
			return out
		}
		if key, _, idxExprs, ok := f.holderPathOf(cur); ok && len(idxExprs) == 0 {
			state.collectOverlappingHolderAliases(key, &out)
		}
	}
	return out
}

func (f *funcFlow) snapshotExprHolders(expr ast.Expr, state flowState, clearedPrefixes []holderKey) holderSubtree {
	var snap holderSubtree
	if expr == nil {
		return snap
	}
	peeled := f.peelRefAliasExpr(expr)
	if f.collectCompositeLitSubtree(peeled, "", false, state, clearedPrefixes, &snap) {
		return snap
	}
	if srcKey, _, idxExprs, ok := f.holderPathOf(peeled); ok && len(idxExprs) == 0 {
		valType := f.info.TypeOf(peeled)
		wantTaint := (valType == nil || f.canHoldClosure(valType)) && state.hasClosureTaint()
		wantAddrs := (valType == nil || f.canHoldAddr(valType)) && len(state.addrHolders) > 0
		var aliasesByRoot map[types.Object][]holderKey
		if len(state.holderAliases) > 8 {
			aliasesByRoot = groupHolderKeysByRoot(state.holderAliases)
		}
		for _, q := range f.expandAliasedTargets(srcKey, state) {
			if wantTaint || wantAddrs {
				collectHolderSubtreeAt(state, q, "", false, wantTaint, wantAddrs, &snap)
			}
			if aliasesByRoot != nil {
				for _, k := range aliasesByRoot[q.root] {
					if k.overlaps(q) {
						if filtered := f.filterClearedAliases(state.holderAliases[k], clearedPrefixes); !filtered.isEmpty() {
							snap.addAliases(relativeSuffixOrRoot(q, k), filtered)
						}
					}
				}
			} else {
				for k, bs := range state.holderAliases {
					if k.overlaps(q) {
						if filtered := f.filterClearedAliases(bs, clearedPrefixes); !filtered.isEmpty() {
							snap.addAliases(relativeSuffixOrRoot(q, k), filtered)
						}
					}
				}
			}
		}
		return snap
	}
	snap.addTaint("", f.exprTaint(expr, state))
	snap.addAddrs("", f.exprAddrHolders(expr, state))
	snap.addAliases("", f.filterClearedAliases(f.exprHolderAliases(expr, state), clearedPrefixes))
	return snap
}

func (f *funcFlow) applyHolderSubtree(lhs ast.Expr, snap holderSubtree, out *flowState) {
	f.writeHolderSubtree(lhs, snap, out, true)
}

func (f *funcFlow) mergeHolderSubtree(lhs ast.Expr, snap holderSubtree, out *flowState) {
	f.writeHolderSubtree(lhs, snap, out, false)
}

func (f *funcFlow) writeHolderSubtree(lhs ast.Expr, snap holderSubtree, out *flowState, clearExact bool) {
	dstKey, exact, _, ok := f.holderPathOf(lhs)
	if !ok {
		return
	}
	if clearExact && exact {
		f.clearHolderSubtree(out, dstKey)
	}
	if len(snap.taints) == 0 && len(snap.addrs) == 0 && len(snap.aliases) == 0 {
		return
	}
	lhsType := f.lhsTargetType(lhs)
	aliasedBases := f.expandAliasedTargets(dstKey, *out)
	if len(snap.taints) > 0 && f.canHoldClosure(lhsType) {
		for suffix, taint := range snap.taints {
			if taint.isEmpty() {
				continue
			}
			for _, base := range aliasedBases {
				target := base
				if exact {
					target = base.join(suffix)
				}
				out.addHolderTaint(target, taint)
			}
		}
	}
	if len(snap.addrs) > 0 && f.canHoldAddr(lhsType) {
		for suffix, addrs := range snap.addrs {
			if addrs.isEmpty() {
				continue
			}
			for _, base := range aliasedBases {
				target := base
				if exact {
					target = base.join(suffix)
				}
				out.addAddrHolders(target, addrs)
			}
		}
	}
	if len(snap.aliases) > 0 {
		for suffix, aliases := range snap.aliases {
			if aliases.isEmpty() {
				continue
			}
			target := dstKey
			if exact {
				target = dstKey.join(suffix)
			}
			out.addHolderAliases(target, aliases)
		}
	}
}

func (f *funcFlow) propagateSendTaint(s *ast.SendStmt, state *flowState) {
	if s == nil {
		return
	}
	if taint := f.exprTaint(s.Value, *state); !taint.isEmpty() {
		f.propagateHolderTaint(s.Chan, taint, state)
	}
	if addrs := f.exprAddrHolders(s.Value, *state); !addrs.isEmpty() {
		f.propagateAddrHolders(s.Chan, addrs, state)
	}
}

func (f *funcFlow) propagateCopyTaint(call *ast.CallExpr, state *flowState) {
	if call == nil || len(call.Args) != 2 || !isBuiltinCall(f.info, call, "copy") {
		return
	}
	if taint := f.exprTaint(call.Args[1], *state); !taint.isEmpty() {
		f.propagateHolderTaint(call.Args[0], taint, state)
	}
	if addrs := f.exprAddrHolders(call.Args[1], *state); !addrs.isEmpty() {
		f.propagateAddrHolders(call.Args[0], addrs, state)
	}
}

func (f *funcFlow) propagateHolderTaint(target ast.Expr, taint holderTaint, state *flowState) {
	if target == nil || taint.isEmpty() || !f.canHoldClosure(f.lhsTargetType(target)) {
		return
	}
	if key, _, _, ok := f.holderPathOf(target); ok {
		for _, k := range f.expandAliasedTargets(key, *state) {
			state.addHolderTaint(k, taint)
		}
	}
}

func (f *funcFlow) propagateAddrHolders(target ast.Expr, held bitSet, state *flowState) {
	if target == nil || held.isEmpty() || !f.canHoldAddr(f.lhsTargetType(target)) {
		return
	}
	if key, _, _, ok := f.holderPathOf(target); ok {
		for _, k := range f.expandAliasedTargets(key, *state) {
			state.addAddrHolders(k, held)
		}
	}
}

func (f *funcFlow) isOpaqueUnsafePtrConv(targetType types.Type, args []ast.Expr) bool {
	return len(args) == 1 &&
		isDirectUnsafePointer(targetType) &&
		len(f.addrTakenObjs) > 0 &&
		!isNilExpr(f.info, args[0]) &&
		!f.canHoldAddr(f.info.TypeOf(args[0]))
}

func (f *funcFlow) isUnknownAddrBuiltin(call *ast.CallExpr) bool {
	return (isBuiltinCall(f.info, call, "recover") || isUnsafeAddrBuiltin(f.info, call)) &&
		len(f.addrTakenObjs) > 0 &&
		f.canHoldAddr(f.info.TypeOf(call))
}

func (f *funcFlow) directAddrTrackedVar(u *ast.UnaryExpr) *types.Var {
	if u == nil || u.Op != token.AND || f.errorsAsAddrExprs[u] {
		return nil
	}
	id := baseIdentOf(u.X)
	if id == nil || id.Name == "_" {
		return nil
	}
	v, ok := f.info.ObjectOf(id).(*types.Var)
	if !ok || !isFlowTrackedMutObj(v) {
		return nil
	}
	return v
}

func (f *funcFlow) exprAddrHolders(expr ast.Expr, state flowState) bitSet {
	var out bitSet
	if expr == nil {
		return out
	}
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if sub, ok := n.(ast.Expr); ok {
			if tv, hasType := f.info.Types[sub]; hasType && tv.IsValue() && tv.Type != nil && !f.canHoldAddr(tv.Type) {
				return false
			}
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			if f.inCgoFile && isCgoSynthesizedFuncLit(x) {
				return true
			}
			out.union(f.closureReturnAddrs[x])
			f.closureReturnAddrRefs[x].forEach(func(id pathID) {
				if key, ok := f.refKeys.keyOf(id); ok {
					f.collectAliasedAddrHolders(state, key, &out)
				}
			})
			return false
		case *ast.CallExpr:
			if isUnsafeNoEvalCall(f.info, x) {
				return false
			}
			if tv, ok := f.info.Types[x.Fun]; ok && tv.IsType() {
				if f.isOpaqueUnsafePtrConv(tv.Type, x.Args) {
					out.set(f.unknownAddrID())
				}
				for _, arg := range x.Args {
					out.union(f.exprAddrHolders(arg, state))
				}
				return false
			}
			if !isRealCall(f.info, x) {
				if isBuiltinCall(f.info, x, "append") {
					for _, arg := range x.Args {
						out.union(f.exprAddrHolders(arg, state))
					}
				} else if f.isUnknownAddrBuiltin(x) {
					out.set(f.unknownAddrID())
				}
				return false
			}
			if lit, ok := unwrapParen(x.Fun).(*ast.FuncLit); ok && (!f.inCgoFile || !isCgoSynthesizedFuncLit(lit)) {
				out.union(f.closureReturnAddrs[lit])
				f.closureReturnAddrRefs[lit].forEach(func(id pathID) {
					if key, ok := f.refKeys.keyOf(id); ok {
						f.collectAliasedAddrHolders(state, key, &out)
					}
				})
				for _, arg := range x.Args {
					out.union(f.exprAddrHolders(arg, state))
				}
				return false
			}
			errorsAsAddr, _ := errorsAsAddrAndTarget(f.info, x)
			out.union(f.exprAddrHolders(x.Fun, state))
			for _, arg := range x.Args {
				if errorsAsAddr != nil && unwrapParen(arg) == errorsAsAddr {
					continue
				}
				out.union(f.exprAddrHolders(arg, state))
			}
			if len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
				out.set(f.unknownAddrID())
			}
			return false
		case *ast.StarExpr:
			if len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
				out.set(f.unknownAddrID())
			}
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				out.union(f.exprAddrHolders(x.X, state))
				return false
			}
			if x.Op == token.AND && !f.errorsAsAddrExprs[x] {
				if v := f.directAddrTrackedVar(x); v != nil {
					out.set(f.mutVars.internVar(v))
				} else if star, isStar := unwrapParen(x.X).(*ast.StarExpr); isStar {
					out.union(f.exprAddrHolders(star.X, state))
					return false
				}
			}
		case *ast.IndexExpr:
			if isContainerIndexExpr(f.info, x) {
				if tv, ok := f.info.Types[x]; ok && tv.IsValue() && tv.Type != nil && f.canHoldAddr(tv.Type) {
					out.union(f.exprAddrHolders(x.X, state))
					return false
				}
			}
		case *ast.SelectorExpr:
			if key, recvType, idxExprs, ok := f.methodValReceiverPath(x); ok {
				if f.canHoldAddr(recvType) {
					f.collectAliasedAddrHolders(state, key, &out)
				}
				for _, idx := range idxExprs {
					out.union(f.exprAddrHolders(idx, state))
				}
				return false
			}
			if key, _, idxExprs, ok := f.holderPathOf(x); ok {
				f.collectAliasedAddrHolders(state, key, &out)
				if isPackageGlobalVar(key.root) && len(f.addrTakenObjs) > 0 && f.canHoldAddr(f.info.TypeOf(x)) {
					out.set(f.unknownAddrID())
				}
				for _, idx := range idxExprs {
					out.union(f.exprAddrHolders(idx, state))
				}
				return false
			}
		case *ast.Ident:
			if v, ok := f.info.ObjectOf(x).(*types.Var); ok {
				f.collectAliasedAddrHolders(state, holderKey{root: v}, &out)
				if isPackageGlobalVar(v) && len(f.addrTakenObjs) > 0 && f.canHoldAddr(v.Type()) {
					out.set(f.unknownAddrID())
				}
			}
		}
		return true
	})
	return out
}

func (f *funcFlow) methodCallReceiverPath(call *ast.CallExpr) (holderKey, types.Type, []ast.Expr, bool) {
	selExpr, ok := unwrapCallTarget(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return holderKey{}, nil, nil, false
	}
	sel := f.info.Selections[selExpr]
	if sel == nil {
		return holderKey{}, nil, nil, false
	}
	switch sel.Kind() {
	case types.MethodVal:
		key, recvType, _, hasPath := f.methodValReceiverPath(selExpr)
		if !hasPath {
			return holderKey{}, nil, nil, false
		}
		return key, recvType, call.Args, true
	case types.MethodExpr:
		if len(call.Args) < 1 {
			return holderKey{}, nil, nil, false
		}
		baseKey, _, _, hasBase := f.holderPathOf(call.Args[0])
		if !hasBase {
			return holderKey{}, nil, nil, false
		}
		promotedNames, effRecvType := promotedReceiverSelection(sel)
		if len(promotedNames) > 0 {
			baseKey = baseKey.join(strings.Join(promotedNames, "."))
		} else if argType := f.info.TypeOf(call.Args[0]); argType != nil {
			effRecvType = argType
		}
		return baseKey, effRecvType, call.Args[1:], true
	default:
		return holderKey{}, nil, nil, false
	}
}

// taintMethodReceiver unions the closure and address-holder taint of arguments
// into the receiver's selector path in state, checking the receiver expression's
// own type rather than the root struct type.
func (f *funcFlow) taintMethodReceiver(call *ast.CallExpr, state *flowState) {
	recvKey, recvType, args, ok := f.methodCallReceiverPath(call)
	if !ok || len(args) == 0 {
		return
	}

	var argTaint holderTaint
	var argAddrs bitSet
	for _, arg := range args {
		argTaint.union(f.exprTaint(arg, *state))
		argAddrs.union(f.exprAddrHolders(arg, *state))
	}
	if argTaint.isEmpty() && argAddrs.isEmpty() {
		return
	}
	targets := f.expandAliasedTargets(recvKey, *state)
	if !argTaint.isEmpty() && f.canHoldClosure(recvType) {
		for _, t := range targets {
			state.addHolderTaint(t, argTaint)
		}
	}
	if !argAddrs.isEmpty() && f.canHoldAddr(recvType) {
		for _, t := range targets {
			state.addAddrHolders(t, argAddrs)
		}
	}
}

func (f *funcFlow) unknownAddrID() pathID {
	return f.mutVars.internVar(unknownAddrVar)
}

func (f *funcFlow) hasUnknownAddr(bs bitSet) bool {
	id, ok := f.mutVars.lookupVar(unknownAddrVar)
	return ok && bs.has(id)
}

func (f *funcFlow) withoutUnknownAddr(bs bitSet) bitSet {
	if bs.isEmpty() {
		return bs
	}
	if id, ok := f.mutVars.lookupVar(unknownAddrVar); ok && bs.has(id) {
		out := bs.clone()
		out.clear(id)
		return out
	}
	return bs
}

// collectMethodValAliasedAddrHolders collects addrHolders stored directly at
// or beneath query (e.g. materialized onto a bound method value when its
// receiver was rebound) plus overlapping addrHolders on any alias target
// reachable from query, without walking upward to an enclosing struct root.
func (f *funcFlow) collectMethodValAliasedAddrHolders(state flowState, query holderKey, out *bitSet) {
	if query.isZero() || len(state.addrHolders) == 0 {
		return
	}
	for k, bs := range state.addrHolders {
		if query.isPrefixOf(k) {
			out.union(bs)
		}
	}
	if len(state.holderAliases) == 0 {
		return
	}
	for _, target := range f.expandAliasedReadTargets(query, state) {
		if target == query {
			continue
		}
		state.collectOverlappingAddrHolders(target, out)
	}
}

func isContainerIndexExpr(info *types.Info, x *ast.IndexExpr) bool {
	if info == nil || x == nil {
		return false
	}
	baseType := info.TypeOf(x.X)
	if baseType == nil {
		return false
	}
	if _, isTP := types.Unalias(baseType).(*types.TypeParam); isTP {
		return true
	}
	switch baseType.Underlying().(type) {
	case *types.Slice, *types.Array, *types.Map:
		return true
	case *types.Pointer:
		ptr := baseType.Underlying().(*types.Pointer)
		_, isArr := ptr.Elem().Underlying().(*types.Array)
		return isArr
	default:
		return false
	}
}

// methodReturnInheritsReceiver reports whether a method call's return type can
// carry closure taint inherited from its receiver (including builder-to-product
// returns such as (*Builder).Build() *Server across same or different packages,
// while excluding primitive scalars, plain error, non-closure-holding structs,
// and *http.Response values returned from HTTP client requests).
func (f *funcFlow) methodReturnInheritsReceiver(retType types.Type) bool {
	if retType == nil {
		return false
	}
	checkOne := func(t types.Type) bool {
		if t == nil {
			return false
		}
		if pkg, name := namedTypePkgAndName(t); pkg == "net/http" && name == "Response" {
			return false
		}
		return f.canHoldClosure(t)
	}
	if tuple, ok := retType.(*types.Tuple); ok {
		for i := range tuple.Len() {
			if checkOne(tuple.At(i).Type()) {
				return true
			}
		}
		return false
	}
	return checkOne(retType)
}

func (f *funcFlow) lhsTargetType(l ast.Expr) types.Type {
	if l == nil {
		return nil
	}
	if id := baseIdentOf(l); id != nil {
		if obj := f.info.ObjectOf(id); obj != nil {
			return obj.Type()
		}
		return nil
	}
	return f.info.TypeOf(l)
}

// holderPathOf extracts a selector-path holderKey from expr by peeling
// parentheses, dereferences, field selections, and index operations.
// exact is true when expr denotes a direct variable or field chain with no
// intervening index or bare dereference (safe for strong-update clearing).
func (f *funcFlow) holderPathOf(expr ast.Expr) (key holderKey, exact bool, indexExprs []ast.Expr, ok bool) {
	if expr == nil {
		return holderKey{}, false, nil, false
	}
	var revSegs []string
	exact = true
	cur := expr
	outer := true
	for {
		cur = unwrapParen(cur)
		switch e := cur.(type) {
		case *ast.Ident:
			if e.Name == "_" {
				return holderKey{}, false, nil, false
			}
			v, isVar := f.info.ObjectOf(e).(*types.Var)
			if !isVar {
				return holderKey{}, false, nil, false
			}
			if len(revSegs) > maxHolderKeyDepth {
				exact = false
			}
			return makeHolderKey(v, revSegs), exact, indexExprs, true

		case *ast.SelectorExpr:
			sel := f.info.Selections[e]
			if sel == nil {
				if v, isVar := f.info.ObjectOf(e.Sel).(*types.Var); isVar {
					if len(revSegs) > maxHolderKeyDepth {
						exact = false
					}
					return makeHolderKey(v, revSegs), exact, indexExprs, true
				}
				return holderKey{}, false, nil, false
			}
			if sel.Kind() != types.FieldVal {
				return holderKey{}, false, nil, false
			}
			names := fieldNamesForSelection(sel, e.Sel.Name)
			for i := len(names) - 1; i >= 0; i-- {
				revSegs = append(revSegs, names[i])
			}
			cur = e.X
			outer = false

		case *ast.StarExpr:
			if outer {
				exact = false
			}
			cur = e.X
			outer = false

		case *ast.IndexExpr:
			revSegs = revSegs[:0]
			exact = false
			indexExprs = append(indexExprs, e.Index)
			cur = e.X
			outer = false

		case *ast.SliceExpr:
			revSegs = revSegs[:0]
			exact = false
			cur = e.X
			outer = false

		default:
			return holderKey{}, false, nil, false
		}
	}
}

func (f *funcFlow) methodValReceiverPath(selExpr *ast.SelectorExpr) (holderKey, types.Type, []ast.Expr, bool) {
	sel := f.info.Selections[selExpr]
	if sel == nil || sel.Kind() != types.MethodVal {
		return holderKey{}, nil, nil, false
	}
	baseKey, _, idxExprs, hasBase := f.holderPathOf(selExpr.X)
	if !hasBase {
		return holderKey{}, nil, nil, false
	}
	promotedNames, effRecvType := promotedReceiverSelection(sel)
	if len(promotedNames) > 0 {
		baseKey = baseKey.join(strings.Join(promotedNames, "."))
	}
	return baseKey, effRecvType, idxExprs, true
}

func makeHolderKey(root types.Object, revSegs []string) holderKey {
	if len(revSegs) == 0 {
		return holderKey{root: root}
	}
	if len(revSegs) == 1 {
		return capHolderKey(holderKey{root: root, fields: revSegs[0]})
	}
	slices.Reverse(revSegs)
	if len(revSegs) > maxHolderKeyDepth {
		revSegs = revSegs[:maxHolderKeyDepth]
	}
	return capHolderKey(holderKey{root: root, fields: strings.Join(revSegs, ".")})
}

func fieldNamesForSelection(sel *types.Selection, fallback string) []string {
	idx := sel.Index()
	if len(idx) == 0 {
		return []string{fallback}
	}
	names, _ := walkStructSelection(sel.Recv(), idx)
	if len(names) == len(idx) {
		return names
	}
	return []string{fallback}
}

func promotedReceiverSelection(sel *types.Selection) ([]string, types.Type) {
	idx := sel.Index()
	if len(idx) <= 1 {
		return nil, sel.Recv()
	}
	names, t := walkStructSelection(sel.Recv(), idx[:len(idx)-1])
	if len(names) == len(idx)-1 && t != nil {
		return names, t
	}
	return nil, sel.Recv()
}

func walkStructSelection(t types.Type, indices []int) ([]string, types.Type) {
	names := make([]string, 0, len(indices))
	for _, i := range indices {
		t = derefType(t)
		if t == nil {
			return nil, nil
		}
		if _, isTP := t.(*types.TypeParam); isTP {
			return nil, nil
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok || i < 0 || i >= st.NumFields() {
			return nil, nil
		}
		field := st.Field(i)
		names = append(names, field.Name())
		t = field.Type()
	}
	return names, t
}
