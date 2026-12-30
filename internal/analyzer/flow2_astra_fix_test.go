package analyzer

import (
	"go/token"
	"go/types"
	"testing"
)

// TestAstraBug1MayAliasContainerAndDescendantInvalidation verifies that
// possible alias writes invalidate strict descendants, nested containers, and
// must-equal aliases even when the RHS is guaranteed non-nil.
func TestAstraBug1MayAliasContainerAndDescendantInvalidation(t *testing.T) {
	files := map[string]string{
		"astra1/astra1.go": `package astra1

type T struct {
	X int
	P *T
}

type S struct {
	Items []*T
}

func rowsOverwriteContainer(i int) {
	rows := [][]*T{{&T{}}}
	rows[i] = []*T{nil}
	_ = rows[0][0].X // want "path \"rows\\[0\\]\\[0\\]\" is used in this function but never nil-checked"
}

func elemOverwriteStrictDescendant(i int) {
	xs := []*T{&T{}}
	xs[0].P = &T{}
	_ = xs[0].P.X // safe before alias write
	xs[i] = &T{}
	_ = xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func elemOverwriteCheckedDescendant(xs []*T, i int) {
	if xs[0] != nil && xs[0].P != nil {
		xs[i] = &T{}
		_ = xs[0].P.X // want "path \"xs\\[0\\].P\" has a nil check that may not cover this use"
	}
}

func mapRowsOverwriteContainer(i int) {
	rows := []map[int]*T{nil}
	rows[0] = map[int]*T{0: &T{}}
	_ = rows[0][0].X // safe before alias write
	rows[i] = map[int]*T{0: nil}
	_ = rows[0][0].X // want "path \"rows\\[0\\]\\[0\\]\" is used in this function but never nil-checked"
}

func structNestedContainerOverwrite(i int) {
	xs := []*S{&S{}}
	xs[0].Items = []*T{&T{}}
	_ = xs[0].Items[0].X // safe before alias write
	xs[i] = &S{}
	_ = xs[0].Items[0].X // want "path \"xs\\[0\\].Items\\[0\\]\" is used in this function but never nil-checked"
}

func aliasBrokenByPossibleNonNilWrite(xs []*T, i int) {
	p := xs[0]
	xs[i] = &T{}
	if xs[0] != nil {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func mapElemOverwriteStrictDescendant(k int) {
	m := map[int]*T{0: &T{}}
	m[0].P = &T{}
	_ = m[0].P.X // safe before alias write
	m[k] = &T{}
	_ = m[0].P.X // want "path \"m\\[0\\].P\" is used in this function but never nil-checked"
}

func undemotedMapAliasOverwriteDescendant(k int) {
	m1 := map[int]*T{0: &T{}}
	m2 := m1
	m1[0] = &T{}
	m2[0].P = &T{}
	_ = m2[0].P.X // safe before alias write
	m1[k] = &T{}
	_ = m2[0].P.X // want "path \"m2\\[0\\].P\" is used in this function but never nil-checked"
}

func fieldAliasOverwriteContainer(a, b *S) {
	if a == nil || b == nil {
		return
	}
	b.Items = []*T{&T{}}
	_ = b.Items[0].X // safe before alias write
	a.Items = []*T{nil}
	_ = b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func copyOverwriteNestedContainer(other [][]*T) {
	rows := [][]*T{{&T{}}}
	_ = rows[0][0].X // safe before copy
	copy(rows, other)
	_ = rows[0][0].X // want "path \"rows\\[0\\]\\[0\\]\" is used in this function but never nil-checked"
}

func clearOverwriteNestedContainer() {
	rows := [][]*T{{&T{}}}
	_ = rows[0][0].X // safe before clear
	clear(rows)
	_ = rows[0][0].X // want "path \"rows\\[0\\]\\[0\\]\" is used in this function but never nil-checked"
}

func demotedPtrAliasOverwriteDescendant(cond bool) {
	p1 := &T{P: &T{P: &T{}}}
	p2 := p1
	if cond {
		p2 = &T{P: &T{P: &T{}}}
	}
	_ = p2.P.P.X // safe before alias write
	p1.P = &T{}
	_ = p2.P.P.X // want "path \"p2.P.P\" is used in this function but never nil-checked"
}

func speculativeExternalAliasNestedContainer(a, b [][]*T, m1, m2 map[int][]*T, i int, q *T) {
	if len(b) > 0 && len(a) > 0 {
		b[0] = []*T{&T{}}
		a[i] = []*T{nil}
		// Demotion-only: Phase 1a must not treat b[0][0] as hard-proven non-nil.
		if b[0][0] == nil {
			_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
		}
	}
	if m1 != nil && m2 != nil {
		m2[0] = []*T{&T{}}
		m1[i] = []*T{nil}
		delete(m1, 1)
		_ = m2[0][0].X
	}
}

func safeControls(i int) {
	xs := []*T{&T{}, &T{}}
	xs[i] = &T{}
	_ = xs[0].X

	ys := []*T{&T{}, &T{}}
	ys[0].P = &T{}
	ys[1] = &T{}
	_ = ys[0].P.X

	rows := [][]*T{{&T{}}, {&T{}}}
	rows[1] = []*T{nil}
	_ = rows[0][0].X

	xs[i] = &T{P: &T{}}
	_ = xs[i].P.X
}
`,
	}
	runFlowPackageBothModes(t, files, "astra1")
}

// TestAstraBug2MultiAssignClobberedTarget verifies that multi-assignments
// never establish post-assignment facts for compound LHS targets whose base,
// strict prefix, or index/key was mutated by another slot in the same statement.
func TestAstraBug2MultiAssignClobberedTarget(t *testing.T) {
	files := map[string]string{
		"astra2/astra2.go": `package astra2

type T struct {
	X    int
	Next *T
}

type Key struct {
	ID int
}

type S struct {
	P *T
}

func getNextPair() (int, *T)       { return 1, nil }
func getTriple() (int, *T, error)  { return 1, &T{}, nil }

func clobberedSliceIndex() {
	xs := []*T{nil, nil}
	i := 0
	i, xs[i] = 1, &T{}
	_ = xs[i].X // want "path \"xs\\[i\\]\" is used in this function but never nil-checked"
}

func clobberedStructMapKey() {
	k := Key{ID: 1}
	m := map[Key]*T{}
	k.ID, m[k] = 2, &T{}
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func clobberedStringMapKey() {
	k := "a"
	m := map[string]*T{}
	k, m[k] = "b", &T{}
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func clobberedBasePointer() {
	p := &T{}
	p, p.Next = &T{}, &T{}
	_ = p.Next.X // want "path \"p.Next\" is used in this function but never nil-checked"
}

func clobberedMultiReturnPair() {
	xs := []*T{&T{}}
	i := 0
	i, xs[i] = getNextPair()
	_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
	_ = xs[i].X // want "path \"xs\\[i\\]\" is used in this function but never nil-checked"
}

func clobberedMultiReturnErrLink() {
	xs := []*T{nil, nil}
	i := 0
	var err error
	i, xs[i], err = getTriple()
	if err == nil {
		_ = xs[i].X // want "path \"xs\\[i\\]\" is used in this function but never nil-checked"
	}
}

func clobberedMapOkKey(m2 map[int]*T) {
	m := map[bool]*T{}
	b := false
	m[b], b = m2[0]
	if b {
		_ = m[b].X // want "path \"m\\[b\\]\" is used in this function but never nil-checked"
	}
}

func clobberedStarBase() {
	p := &S{}
	p, *p = &S{}, S{P: &T{}}
	_ = p.P.X // want "path \"p.P\" is used in this function but never nil-checked"
}

func clobberedAliasTarget() {
	p1 := &T{}
	p2 := p1
	p2, p1.Next = &T{}, &T{}
	_ = p2.Next.X // want "path \"p2.Next\" is used in this function but never nil-checked"
}

func clobberedMayAliasElemPrefix(i int) {
	xs := []*T{{Next: &T{}}}
	xs[i], xs[0].Next = &T{}, &T{}
	_ = xs[0].Next.X // want "path \"xs\\[0\\].Next\" is used in this function but never nil-checked"
}

func clobberedIndirectStarIndex() {
	xs := []*T{nil, nil}
	i := 0
	pi := &i
	*pi, xs[i] = 1, &T{}
	_ = xs[i].X // want "path \"xs\\[i\\]\" is used in this function but never nil-checked"
}

func clobberedFieldAliasingIndexAndPrefix(p1, p2 *T, r1, r2 *Key) {
	if p1 == nil || p2 == nil || r1 == nil || r2 == nil {
		return
	}
	m := map[int]*T{}
	r1.ID, m[r2.ID] = 2, &T{}
	_ = m[r2.ID].X // want "path \"m\\[r2.ID\\]\" is used in this function but never nil-checked"

	p1.Next = &T{}
	p2.Next = &T{}
	p1.Next, p2.Next.Next = &T{}, &T{}
	_ = p2.Next.Next.X // want "path \"p2.Next.Next\" is used in this function but never nil-checked"
}

func clobberedNonStableOtherIndex(i int) {
	xs := []*T{&T{}}
	xs[0].Next = &T{}
	xs[i+1], xs[0].Next = &T{}, &T{}
	_ = xs[0].Next.X // want "path \"xs\\[0\\].Next\" is used in this function but never nil-checked"
}

func clobberedNestedMatrixRow() {
	rows := [][]*T{{&T{}}, {nil}}
	i := 0
	i, rows[i][0] = 1, nil
	_ = rows[0][0].X // want "path \"rows\\[0\\]\\[0\\]\" is used in this function but never nil-checked"
}

func clobberedNonStableLHS() {
	xs := []*T{nil, nil, nil}
	i := 0
	i, xs[i+1] = 1, &T{}
	_ = xs[i+1].X // want "path \"xs\\[i\\+1\\]\" is used in this function but never nil-checked"
}

func clobberedStarWithStarOther(a, b *S) {
	if a == nil || b == nil {
		return
	}
	*a, *b = S{}, S{P: &T{}}
	_ = b.P.X // want "path \"b.P\" is used in this function but never nil-checked"
}

type Box struct {
	Items []*T
}

func clobberedSelfAppend() {
	b := &Box{Items: []*T{&T{}}}
	b, b.Items = &Box{}, append(b.Items, &T{})
	_ = b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func multiAssignNonClobberedCompound(i int) {
	xs := []*T{&T{}}
	_, xs[i] = getNextPair()
	_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"

	ys := []*T{&T{}}
	_, ys[i+1] = getNextPair()
	_ = ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func safeControls() {
	xs := []*T{nil, nil}
	i := 0
	i, xs[0] = 1, &T{}
	_ = i
	_ = xs[0].X

	xs[0], xs[1] = &T{}, &T{}
	_ = xs[0].X
	_ = xs[1].X

	var p *T
	p, p = nil, &T{}
	_ = p.X
}
`,
	}
	runFlowPackageBothModes(t, files, "astra2")
}

// TestAstraBug3StructAndArrayMapKeyMutation verifies that mutating a field or
// array element of a value map key invalidates existing map-entry proofs.
func TestAstraBug3StructAndArrayMapKeyMutation(t *testing.T) {
	files := map[string]string{
		"astra3/astra3.go": `package astra3

type T struct{ X int }
type Key struct{ ID int }
type NestedKey struct{ Sub Key }
type ArrKey struct{ Arr [2]int }
type Holder struct{ Key Key }
type PtrHolder struct{ Key *Key }
type Inner struct{ V int }
type PtrKey struct{ P *Inner }
type Req struct{ ID int }

func structKeyFieldMutated() {
	k := Key{ID: 1}
	m := map[Key]*T{}
	m[k] = &T{}
	k.ID = 2
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func nestedStructKeyFieldMutated() {
	k := NestedKey{Sub: Key{ID: 1}}
	m := map[NestedKey]*T{}
	m[k] = &T{}
	k.Sub.ID = 2
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func arrayKeyElemMutated() {
	k := [2]int{1, 2}
	m := map[[2]int]*T{}
	m[k] = &T{}
	k[0] = 3
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func structArrayKeyElemMutated() {
	k := ArrKey{Arr: [2]int{1, 2}}
	m := map[ArrKey]*T{}
	m[k] = &T{}
	k.Arr[0] = 3
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func selectorStructKeyFieldMutated() {
	s := Holder{Key: Key{ID: 1}}
	m := map[Key]*T{}
	m[s.Key] = &T{}
	s.Key.ID = 2
	_ = m[s.Key].X // want "path \"m\\[s.Key\\]\" is used in this function but never nil-checked"
}

func addrTakenStructKeyMutatedViaPtr() {
	k := Key{ID: 1}
	pk := &k
	m := map[Key]*T{}
	m[k] = &T{}
	pk.ID = 2
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func aliasedPtrSelectorKeyMutated(r1, r2 *Req) {
	if r1 == nil || r2 == nil {
		return
	}
	m := map[int]*T{}
	m[r1.ID] = &T{}
	r2.ID = 2
	_ = m[r1.ID].X // want "path \"m\\[r1.ID\\]\" is used in this function but never nil-checked"
}

func structWithPtrFieldReassigned() {
	k := PtrKey{P: &Inner{}}
	m := map[PtrKey]*T{}
	m[k] = &T{}
	k.P = &Inner{}
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func selectorStructKeyAddrTakenMutated() {
	s := Holder{Key: Key{ID: 1}}
	pk := &s.Key
	m := map[Key]*T{}
	m[s.Key] = &T{}
	pk.ID = 2
	_ = m[s.Key].X // want "path \"m\\[s.Key\\]\" is used in this function but never nil-checked"
}

func safeControls() {
	// Mutating a field behind a pointer selector key does not change the key address.
	ph := PtrHolder{Key: &Key{ID: 1}}
	mph := map[*Key]*T{}
	mph[ph.Key] = &T{}
	ph.Key.ID = 2
	_ = mph[ph.Key].X

	// Mutating a field behind a pointer key does not change the pointer address.
	kp := &Key{ID: 1}
	mp := map[*Key]*T{}
	mp[kp] = &T{}
	kp.ID = 2
	_ = mp[kp].X

	// Mutating a pointee inside a struct key does not change the pointer value stored in the key.
	pk := PtrKey{P: &Inner{}}
	mpk := map[PtrKey]*T{}
	mpk[pk] = &T{}
	pk.P.V = 2
	_ = mpk[pk].X

	// Mutating an unrelated distinct local struct variable does not invalidate m[k1].
	k1, k2 := Key{ID: 1}, Key{ID: 2}
	mk := map[Key]*T{}
	mk[k1] = &T{}
	k2.ID = 9
	_ = mk[k1].X
}
`,
	}
	runFlowPackageBothModes(t, files, "astra3")
}

// TestAstraBug4DynamicLiteralSiblingEffects verifies that side effects inside
// composite literal keys/values or sibling RHS expressions cannot retroactively
// establish non-nil facts on earlier literal elements or container copies.
func TestAstraBug4DynamicLiteralSiblingEffects(t *testing.T) {
	files := map[string]string{
		"astra4/astra4.go": `package astra4

type T struct {
	X int
	P *T
	Q *T
}

func compute() int { return 42 }

func dynamicMapKeyRetroactiveNonNil() {
	var p *T
	m := map[int]*T{
		0:                                   p,
		func() int { p = &T{}; return 1 }(): {},
	}
	_ = m[0].X // want "path \"m\\[0\\]\" is used in this function but never nil-checked"
}

func dynamicMapKeyRangeAllElems() {
	var p *T
	m := map[int]*T{
		0:                                   p,
		func() int { p = &T{}; return 1 }(): {},
	}
	for _, v := range m {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

func sliceLitRetroactiveNonNil() {
	var p *T
	xs := []*T{p, func() *T { p = &T{}; return &T{} }()}
	_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}

func structLitRetroactiveNonNil() {
	var p *T
	s := &T{P: p, Q: func() *T { p = &T{}; return &T{} }()}
	_ = s.P.X // want "path \"s.P\" is used in this function but never nil-checked"
}

func inlineRangeDynamicMapLit() {
	var p *T
	for _, v := range map[int]*T{
		0:                                   p,
		func() int { p = &T{}; return 1 }(): {},
	} {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

func inlineRangeDynamicSliceLit() {
	var p *T
	for _, v := range []*T{p, func() *T { p = &T{}; return &T{} }()} {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

func appendRetroactiveNonNil() {
	var p *T
	xs := append([]*T{}, p, func() *T { p = &T{}; return &T{} }())
	_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}

func transientNilInsideLit() {
	p := &T{}
	xs := []*T{p, func() *T { p = nil; p = &T{}; return &T{} }()}
	_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}

func multiAssignContainerCopyRetroactiveNonNil() {
	xs := []*T{nil}
	s, _ := xs, func() int { xs = []*T{&T{}}; return 1 }()
	_ = s[0].X // want "path \"s\\[0\\]\" is used in this function but never nil-checked"
}

func safeControls() {
	p := &T{}
	m := map[int]*T{0: p, 1: &T{X: compute()}}
	_ = m[0].X
	_ = m[1].X

	xs := []*T{p, &T{X: compute()}}
	for _, v := range xs {
		_ = v.X
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "astra4")
}

// TestAstraBug5NonConstantUnsafeSizeofArrayEval verifies that non-constant
// generic unsafe.Sizeof / Alignof / Offsetof calls inside array len / cap /
// range force evaluation of the enclosing array expression (catching nil
// dereferences in sibling operands), while concrete constant unsafe calls and
// direct unsafe.Sizeof arguments remain unevaluated.
func TestAstraBug5NonConstantUnsafeSizeofArrayEval(t *testing.T) {
	files := map[string]string{
		"astra5/astra5.go": `package astra5

import "unsafe"

type T struct{ X int }

type GenericS[A any] struct {
	A A
	B int
}

func lenGenericSizeof[A any](p *T, a A) {
	_ = len([1]int{p.X + int(unsafe.Sizeof(a))}) // want "pointer \"p\" is used in this function but never nil-checked"
}

func capGenericAlignof[A any](p *T, a A) {
	_ = cap([1]int{p.X + int(unsafe.Alignof(a))}) // want "pointer \"p\" is used in this function but never nil-checked"
}

func lenGenericOffsetof[A any](p *T, s GenericS[A]) {
	_ = len([1]int{p.X + int(unsafe.Offsetof(s.B))}) // want "pointer \"p\" is used in this function but never nil-checked"
}

func rangeGenericSizeof[A any](p *T, a A) {
	for range [1]int{p.X + int(unsafe.Sizeof(a))} { // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func rangePtrGenericSizeof[A any](p *T, a A) {
	for range &[1]int{p.X + int(unsafe.Sizeof(a))} { // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

func safeConcreteSizeof(p *T, x int) {
	_ = len([1]int{p.X + int(unsafe.Sizeof(x))})
	_ = cap([1]int{p.X + int(unsafe.Alignof(x))})
	for range [1]int{p.X + int(unsafe.Sizeof(x))} {
	}
}

func safeDirectGenericSizeofArg[A any](p *GenericS[A]) {
	_ = unsafe.Sizeof(p.A)
	_ = len([1]int{int(unsafe.Sizeof(p.A))})
}
`,
	}
	runFlowPackageBothModes(t, files, "astra5")
}

// TestOSFileClosureExemptionWindowsLayout verifies that os.File and *os.File
// return false from typeCanHoldClosure even when os.File contains internal
// closure/interface fields (as on Windows).
func TestOSFileClosureExemptionWindowsLayout(t *testing.T) {
	osPkg := types.NewPackage("os", "os")
	fnSig := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	winFileStruct := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, osPkg, "cb", fnSig, false),
		types.NewField(token.NoPos, osPkg, "dirinfo", types.Universe.Lookup("any").Type(), false),
	}, nil)
	fileObj := types.NewTypeName(token.NoPos, osPkg, "File", nil)
	fileNamed := types.NewNamed(fileObj, winFileStruct, nil)
	filePtr := types.NewPointer(fileNamed)
	embedded := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, nil, "File", filePtr, true),
	}, nil)

	if typeCanHoldClosure(fileNamed) {
		t.Error("typeCanHoldClosure(os.File) = true, want false")
	}
	if typeCanHoldClosure(filePtr) {
		t.Error("typeCanHoldClosure(*os.File) = true, want false")
	}
	if typeCanHoldClosure(embedded) {
		t.Error("typeCanHoldClosure(struct{*os.File}) = true, want false")
	}
}

func TestAstraHelperEdgeCases(t *testing.T) {
	// Nil / empty edge cases on new helpers.
	if exprContainsCallOrRecv(nil, nil) {
		t.Error("exprContainsCallOrRecv(nil, nil) = true, want false")
	}
	if typeContainsValueStructField(nil, nil, nil) {
		t.Error("typeContainsValueStructField(nil, nil, nil) = true, want false")
	}
	collectValueStructFields(nil, func(*types.Var) { t.Error("unexpected visit") }, nil)

	// Recursive struct value/pointer cycle guard in collectValueStructFields & typeContainsValueStructField.
	pkg := types.NewPackage("cycle", "cycle")
	namedObj := types.NewTypeName(token.NoPos, pkg, "Node", nil)
	named := types.NewNamed(namedObj, nil, nil)
	fID := types.NewField(token.NoPos, pkg, "ID", types.Typ[types.Int], false)
	fNext := types.NewField(token.NoPos, pkg, "Next", types.NewPointer(named), false)
	st := types.NewStruct([]*types.Var{fID, fNext}, nil)
	named.SetUnderlying(st)
	arrOfNode := types.NewArray(named, 2)

	var visited []*types.Var
	collectValueStructFields(arrOfNode, func(v *types.Var) { visited = append(visited, v) }, nil)
	if len(visited) != 2 {
		t.Fatalf("collectValueStructFields([2]Node) visited %d fields, want 2", len(visited))
	}
	if !typeContainsValueStructField(arrOfNode, fID, nil) {
		t.Error("typeContainsValueStructField([2]Node, ID) = false, want true")
	}
	otherFld := types.NewField(token.NoPos, pkg, "Other", types.Typ[types.Int], false)
	if typeContainsValueStructField(arrOfNode, otherFld, nil) {
		t.Error("typeContainsValueStructField([2]Node, Other) = true, want false")
	}

	// isValueSubpathFrom with startSeg >= len(segs) and usesIndexKeyPrefix with empty target.
	var emptyPath canonPath
	if !emptyPath.isValueSubpathFrom(0, nil) {
		t.Error("emptyPath.isValueSubpathFrom(0, nil) = false, want true")
	}
	if emptyPath.usesIndexKeyPrefix(emptyPath) {
		t.Error("emptyPath.usesIndexKeyPrefix(emptyPath) = true, want false")
	}

	// isGuaranteedNonNilLitElem / isKnownNilLitElem nil & blockAllStatePaths guards.
	ff := &funcFlow{}
	if ff.isGuaranteedNonNilLitElem(nil, flowState{}, true, nil, false) {
		t.Error("isGuaranteedNonNilLitElem(nil) = true, want false")
	}
	if ff.isKnownNilLitElem(nil, flowState{}, nil, false) {
		t.Error("isKnownNilLitElem(nil) = true, want false")
	}
	if ff.lhsSlotClobbered(nil, 0, flowState{}) {
		t.Error("lhsSlotClobbered(nil, 0) = true, want false")
	}
	if ff.starLHSTargetClobbered(nil, 0, emptyPath, flowState{}) {
		t.Error("starLHSTargetClobbered(nil, 0, empty) = true, want false")
	}
	if ff.targetClobberedByOtherLHS(nil, 0, emptyPath, flowState{}) {
		t.Error("targetClobberedByOtherLHS(nil, 0, empty) = true, want false")
	}
	if ff.otherLHSWrittenObjs(nil, 0) != nil {
		t.Error("otherLHSWrittenObjs(nil, 0) != nil, want nil")
	}
	if ff.extractLHSElemWrite(nil); false {
		t.Error("unreachable")
	}
	if ff.otherLHSMutatesContainerBacking(multiAssignScope{}, emptyPath, flowState{}, false) {
		t.Error("otherLHSMutatesContainerBacking(empty) = true, want false")
	}
	if ff.elemWriteMayMutateIndexKey(emptyPath, emptyPath) {
		t.Error("elemWriteMayMutateIndexKey(empty) = true, want false")
	}
	if ff.typeHasAddrTakenOverlap(nil, nil, false, nil) {
		t.Error("typeHasAddrTakenOverlap(nil) = true, want false")
	}
	if ff.typeHasAddrTakenOverlap(arrOfNode, types.Typ[types.Int], true, nil) != true {
		t.Error("typeHasAddrTakenOverlap([2]Node, int, true) = false, want true")
	}
	if ff.typeHasAddrTakenOverlap(arrOfNode, types.Typ[types.String], true, nil) {
		t.Error("typeHasAddrTakenOverlap([2]Node, string, true) = true, want false")
	}
	if ff.pathIndexKeyMayAliasIndirectWrite(emptyPath, nil) {
		t.Error("pathIndexKeyMayAliasIndirectWrite(empty) = true, want false")
	}
	if exprHasSideEffectCallOrRecv(nil, nil) {
		t.Error("exprHasSideEffectCallOrRecv(nil, nil) = true, want false")
	}
	if isPureBuiltinCall(nil, nil) {
		t.Error("isPureBuiltinCall(nil, nil) = true, want false")
	}
	if valueAddrTakenRoot(nil, nil) != nil {
		t.Error("valueAddrTakenRoot(nil, nil) != nil, want nil")
	}
	if collectNonFreshAppendCalls(nil, nil) != nil {
		t.Error("collectNonFreshAppendCalls(nil, nil) != nil, want nil")
	}
	if isMutatingBuiltinCall(nil, nil) {
		t.Error("isMutatingBuiltinCall(nil, nil) = true, want false")
	}
	if _, _, _, _, ok := extractDerefContainerElemWriteWithIndex(nil, nil); ok {
		t.Error("extractDerefContainerElemWriteWithIndex(nil, nil) = true, want false")
	}
	if isFreshLocalPtrAlloc(nil, nil) {
		t.Error("isFreshLocalPtrAlloc(nil, nil) = true, want false")
	}
	if ff.isUnescapedFreshLocalPtr(nil) || ff.canPreserveDistinctConstIdxForDeref(nil, emptyPath) {
		t.Error("fresh/deref precision helpers on nil = true, want false")
	}
	if _, _, _, ok := extractDerefContainerBase(nil, nil); ok {
		t.Error("extractDerefContainerBase(nil, nil) = true, want false")
	}
	if _, _, _, ok := extractDerefContainerElemWrite(nil, nil); ok {
		t.Error("extractDerefContainerElemWrite(nil, nil) = true, want false")
	}
	if structHasField(nil, nil) {
		t.Error("structHasField(nil, nil) = true, want false")
	}
	if isFreshLocalAllocExpr(nil, nil) {
		t.Error("isFreshLocalAllocExpr(nil, nil) = true, want false")
	}
	if emptyPath.hasPointerHopBeforeSeg(-1) || emptyPath.hasPointerHopBeforeLastSeg() {
		t.Error("emptyPath pointer hop helpers = true, want false")
	}
	if compatibleContainerTypes(nil, nil) {
		t.Error("compatibleContainerTypes(nil, nil) = true, want false")
	}
	if ff.derefContainerMayAlias(nil, emptyPath) {
		t.Error("derefContainerMayAlias(nil, empty) = true, want false")
	}
	if ff.targetPathClobberedByOtherRHSAppend(multiAssignScope{}, emptyPath, flowState{}) {
		t.Error("targetPathClobberedByOtherRHSAppend(empty) = true, want false")
	}
	if ff.pathMayAliasIndirectFieldWrite(emptyPath, nil) || ff.pathMayAliasIndirectStructWrite(emptyPath, nil) ||
		ff.pathMayAliasIndirectElemWrite(emptyPath, nil) || ff.containerHasElemAddrTaken(emptyPath) {
		t.Error("indirect alias helpers on empty path = true, want false")
	}
	ff.killIndirectIndexKeyWrite(nil, nil, nil)
	ff.killIndirectFieldAndElemWrites(nil, false, false, nil, nil)
	ff.applyDerefContainerElemWrite(nil, nil, false, nil, flowState{}, nil, nil)
	ff.invalidateIndexKeysForArrayContainer(nil, emptyPath, nil)
}

// TestAstraRound2Finding1AliasedMultiAssignTargets verifies that multi-assignments
// detect clobbered compound targets across slice aliases, subslices, map aliases,
// struct pointer aliases, speculative external aliases, and rebound alias prefixes.
func TestAstraRound2Finding1AliasedMultiAssignTargets(t *testing.T) {
	files := map[string]string{
		"astrar2f1/astrar2f1.go": `package astrar2f1

type T struct {
	X int
	P *T
}

type Sub struct {
	P *T
}

type Outer struct {
	Sub *Sub
}

type Holder struct {
	B *T
}

type ArrKey struct {
	Arr [2]int
}

func sliceAliasClobber() {
	xs := []*T{{P: &T{}}}
	ys := xs
	ys[0], xs[0].P = &T{}, &T{}
	_ = xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func sliceAliasClobberReverse() {
	xs := []*T{{P: &T{}}}
	ys := xs
	xs[0].P, ys[0] = &T{}, &T{}
	_ = xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func subsliceOffsetClobber() {
	xs := []*T{{P: &T{}}, {P: &T{}}}
	ys := xs[1:]
	ys[0], xs[1].P = &T{}, &T{}
	_ = xs[1].P.X // want "path \"xs\\[1\\].P\" is used in this function but never nil-checked"
}

func mapAliasClobber() {
	m1 := map[string]*T{"a": {P: &T{}}}
	m2 := m1
	m2["a"], m1["a"].P = &T{}, &T{}
	_ = m1["a"].P.X // want "path \"m1\\[\\\\\"a\\\\\"\\].P\" is used in this function but never nil-checked"
}

func structPtrAliasSubClobber() {
	a := &Outer{Sub: &Sub{P: &T{}}}
	b := a
	b.Sub, a.Sub.P = &Sub{}, &T{}
	_ = a.Sub.P.X // want "path \"a.Sub.P\" is used in this function but never nil-checked"
}

func reboundFieldAliasNotSeeded() {
	a := &T{}
	s := &Holder{B: a}
	s.B, a.P = &T{}, &T{}
	_ = s.B.P.X // want "path \"s.B.P\" is used in this function but never nil-checked"
}

func reboundSliceElemAliasNotSeeded() {
	xs := []*T{{}}
	a := xs[0]
	xs[0], a.P = &T{}, &T{}
	_ = xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func starTargetClobberedBySliceAlias() {
	xs := []*Sub{{P: &T{}}}
	ys := xs
	ys[0], *xs[0] = &Sub{}, Sub{P: &T{}}
	_ = xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func speculativeExternalSliceAliasClobber(xs, ys []*T) {
	if len(xs) > 1 && len(ys) > 0 && xs[1] != nil {
		ys[0], xs[1].P = &T{}, &T{}
		_ = xs[1].P.X // want "path \"xs\\[1\\].P\" is used in this function but never nil-checked"
	}
}

func sliceAliasMutatingArrayMapKey() {
	var k ArrKey
	s := k.Arr[:]
	m := map[ArrKey]*T{}
	s[0], m[k] = 1, &T{}
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func safeControls() {
	xs := []*T{{P: &T{}}, {P: &T{}}}
	ys := xs
	ys[0], xs[1].P = &T{}, &T{}
	_ = xs[1].P.X

	m1 := map[string]*T{"a": {P: &T{}}, "b": {P: &T{}}}
	m2 := m1
	m2["a"], m1["b"].P = &T{}, &T{}
	_ = m1["b"].P.X

	a := []*T{{P: &T{}}}
	b := []*T{{P: &T{}}}
	b[0], a[0].P = &T{}, &T{}
	_ = a[0].P.X
}
`,
	}
	runFlowPackageBothModes(t, files, "astrar2f1")
}

// TestAstraRound2Finding2StaleContainerCopyInMultiAssign verifies that
// multi-assignments do not copy stale container or subpath non-nil facts when
// another LHS slot mutates the source container's backing storage or shared struct.
func TestAstraRound2Finding2StaleContainerCopyInMultiAssign(t *testing.T) {
	files := map[string]string{
		"astrar2f2/astrar2f2.go": `package astrar2f2

type T struct {
	X int
	P *T
}

type Box struct {
	Items []*T
}

func elemNilBeforeCopy() {
	xs := []*T{{}}
	var ys []*T
	xs[0], ys = nil, xs
	_ = ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func copyBeforeElemNil() {
	xs := []*T{{}}
	var ys []*T
	ys, xs[0] = xs, nil
	_ = ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func elemNilBeforeReslice() {
	xs := []*T{{}}
	var ys []*T
	xs[0], ys = nil, xs[:]
	_ = ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func aliasElemNilBeforeCopy() {
	xs := []*T{{}}
	zs := xs
	var ys []*T
	zs[0], ys = nil, xs
	_ = ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func mapElemNilBeforeCopy() {
	m := map[int]*T{0: &T{}}
	var m2 map[int]*T
	m[0], m2 = nil, m
	_ = m2[0].X // want "path \"m2\\[0\\]\" is used in this function but never nil-checked"
}

func mapElemNilBeforeCopyRange() {
	m := map[int]*T{0: &T{}}
	var m2 map[int]*T
	m[0], m2 = nil, m
	for _, v := range m2 {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

func mapCopyBeforeElemNilRange() {
	m := map[int]*T{0: &T{}}
	var m2 map[int]*T
	m2, m[0] = m, nil
	for _, v := range m2 {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

func arrayElemNilBeforeAddrCopy() {
	arr := [1]*T{&T{}}
	var p *[1]*T
	arr[0], p = nil, &arr
	_ = p[0].X // want "path \"p\\[0\\]\" is used in this function but never nil-checked"
}

func arrayElemNilBeforeSliceCopy() {
	arr := [1]*T{&T{}}
	var ys []*T
	arr[0], ys = nil, arr[:]
	_ = ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func structFieldNilBeforePtrCopy() {
	a := &T{P: &T{}}
	var b *T
	a.P, b = nil, a
	_ = b.P.X // want "path \"b.P\" is used in this function but never nil-checked"
}

func elemNilBeforeAppendCopy() {
	xs := make([]*T, 1, 2)
	xs[0] = &T{}
	var ys []*T
	xs[0], ys = nil, append(xs, &T{})
	_ = ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func elemNilBeforeStructLitField() {
	xs := []*T{{}}
	var b *Box
	xs[0], b = nil, &Box{Items: xs}
	_ = b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func siblingNonFreshAppendClobbersCopy() {
	xs := []*T{{}}
	var zs, ys []*T
	zs, ys = append(xs[:0], nil), xs
	_ = zs
	_ = ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func safeControls() {
	// Value array is copied before arr[0] = nil executes.
	arr := [1]*T{&T{}}
	var arr2 [1]*T
	arr[0], arr2 = nil, arr
	_ = arr2[0].X

	// Reassigning slice header xs does not mutate backing storage copied to ys.
	xs := []*T{{}}
	var ys []*T
	xs, ys = nil, xs
	_ = ys[0].X
}
`,
	}
	runFlowPackageBothModes(t, files, "astrar2f2")
}

// TestAstraRound2Finding3MapKeyInvalidation verifies complete map-key
// invalidation across IncDecStmt, indirect pointer writes, closures (including
// guaranteed non-nil field writes), and clear/copy/subslice writes on embedded arrays.
func TestAstraRound2Finding3MapKeyInvalidation(t *testing.T) {
	files := map[string]string{
		"astrar2f3/astrar2f3.go": `package astrar2f3

type T struct{ X int }
type K struct{ ID int }
type Sub struct{ ID int }
type Outer struct{ Sub Sub }
type Holder struct{ Key K }
type PtrK struct{ P *int }
type Inner struct{ V int }
type PtrInnerK struct{ P *Inner }
type ArrK struct{ Arr [2]int }
type Req struct{ ID int }

func incDecStructField() {
	var k K
	m := map[K]*T{}
	m[k] = &T{}
	k.ID++
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func incDecStructFieldViaPtr() {
	var k K
	pk := &k
	m := map[K]*T{}
	m[k] = &T{}
	pk.ID++
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func incDecIndirectFieldPtr() {
	var k K
	m := map[K]*T{}
	m[k] = &T{}
	pk := &k.ID
	(*pk)++
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func addAssignIndirectAndAliasedMapKey() {
	var k1 K
	m1 := map[K]*T{}
	m1[k1] = &T{}
	pk1 := &k1.ID
	*pk1 += 1
	_ = m1[k1].X // want "path \"m1\\[k1\\]\" is used in this function but never nil-checked"

	var k2 K
	pk2 := &k2
	m2 := map[K]*T{}
	m2[k2] = &T{}
	pk2.ID += 1
	_ = m2[k2].X // want "path \"m2\\[k2\\]\" is used in this function but never nil-checked"

	var k3 ArrK
	m3 := map[ArrK]*T{}
	m3[k3] = &T{}
	s := k3.Arr[:]
	s[0] += 1
	_ = m3[k3].X // want "path \"m3\\[k3\\]\" is used in this function but never nil-checked"
}

func incDecAliasedPtrSelectorKey(r1, r2 *Req) {
	if r1 == nil || r2 == nil {
		return
	}
	m := map[int]*T{}
	m[r1.ID] = &T{}
	r2.ID++
	_ = m[r1.ID].X // want "path \"m\\[r1.ID\\]\" is used in this function but never nil-checked"
}

func incDecIndirectScalarKey() {
	i := 0
	pi := &i
	m := map[int]*T{}
	m[i] = &T{}
	(*pi)++
	_ = m[i].X // want "path \"m\\[i\\]\" is used in this function but never nil-checked"
}

func incDecArrayKeySubsliceAndNonStable(i int) {
	var k1 ArrK
	m1 := map[ArrK]*T{}
	m1[k1] = &T{}
	s := k1.Arr[:]
	s[0]++
	_ = m1[k1].X // want "path \"m1\\[k1\\]\" is used in this function but never nil-checked"

	var k2 ArrK
	m2 := map[ArrK]*T{}
	m2[k2] = &T{}
	k2.Arr[i+1]++
	_ = m2[k2].X // want "path \"m2\\[k2\\]\" is used in this function but never nil-checked"
}

func indirectFieldWrite() {
	var k K
	m := map[K]*T{}
	m[k] = &T{}
	pk := &k.ID
	*pk = 1
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func indirectWholeStructWrite() {
	var k K
	m := map[K]*T{}
	m[k] = &T{}
	pk := &k
	*pk = K{ID: 1}
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func indirectNestedStructFieldWrite() {
	var k Outer
	m := map[Outer]*T{}
	m[k] = &T{}
	ps := &k.Sub
	ps.ID = 2
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func indirectSelectorKeyFieldWrite() {
	var h Holder
	m := map[K]*T{}
	m[h.Key] = &T{}
	pk := &h.Key.ID
	*pk = 1
	_ = m[h.Key].X // want "path \"m\\[h.Key\\]\" is used in this function but never nil-checked"
}

func indirectArrayElemWrite() {
	var k ArrK
	m := map[ArrK]*T{}
	m[k] = &T{}
	p := &k.Arr[0]
	*p = 1
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func closureStructKeyNonNilPtrFieldWrite() {
	var k PtrK
	m := map[PtrK]*T{}
	m[k] = &T{}
	change := func() { k.P = new(int) }
	change()
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func closureStructKeyIncDecAndArray() {
	var k1 K
	m1 := map[K]*T{}
	m1[k1] = &T{}
	c1 := func() { k1.ID++ }
	c1()
	_ = m1[k1].X // want "path \"m1\\[k1\\]\" is used in this function but never nil-checked"

	var k2 ArrK
	m2 := map[ArrK]*T{}
	m2[k2] = &T{}
	c2 := func() { k2.Arr[0] = 1 }
	c2()
	_ = m2[k2].X // want "path \"m2\\[k2\\]\" is used in this function but never nil-checked"

	var k3 ArrK
	m3 := map[ArrK]*T{}
	m3[k3] = &T{}
	c3 := func() { clear(k3.Arr[:]) }
	c3()
	_ = m3[k3].X // want "path \"m3\\[k3\\]\" is used in this function but never nil-checked"
}

func closureIndirectFieldPtrWrite() {
	var k1 K
	m1 := map[K]*T{}
	m1[k1] = &T{}
	pk := &k1.ID
	c1 := func() { *pk = 1 }
	c1()
	_ = m1[k1].X // want "path \"m1\\[k1\\]\" is used in this function but never nil-checked"

	var k2 K
	m2 := map[K]*T{}
	m2[k2] = &T{}
	c2 := func() { p := &k2.ID; *p = 1 }
	c2()
	_ = m2[k2].X // want "path \"m2\\[k2\\]\" is used in this function but never nil-checked"
}

func clearEmbeddedArrayField() {
	var k ArrK
	k.Arr[0] = 1
	m := map[ArrK]*T{}
	m[k] = &T{}
	clear(k.Arr[:])
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func copyEmbeddedArrayField(src []int) {
	var k ArrK
	k.Arr[0] = 1
	m := map[ArrK]*T{}
	m[k] = &T{}
	copy(k.Arr[:], src)
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func subsliceMutateEmbeddedArrayField(src []int) {
	var k1 ArrK
	k1.Arr[0] = 1
	m1 := map[ArrK]*T{}
	m1[k1] = &T{}
	s1 := k1.Arr[:]
	clear(s1)
	_ = m1[k1].X // want "path \"m1\\[k1\\]\" is used in this function but never nil-checked"

	var k2 ArrK
	k2.Arr[0] = 1
	m2 := map[ArrK]*T{}
	m2[k2] = &T{}
	s2 := k2.Arr[:]
	copy(s2, src)
	_ = m2[k2].X // want "path \"m2\\[k2\\]\" is used in this function but never nil-checked"

	var k3 ArrK
	k3.Arr[0] = 1
	m3 := map[ArrK]*T{}
	m3[k3] = &T{}
	s3 := k3.Arr[:]
	s3[0] = 2
	_ = m3[k3].X // want "path \"m3\\[k3\\]\" is used in this function but never nil-checked"
}

func nonStableIndexWriteEmbeddedArrayField(i int) {
	var k ArrK
	m := map[ArrK]*T{}
	m[k] = &T{}
	k.Arr[i+1] = 2
	_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func safeControls() {
	// Writing through an unrelated *int pointer must not invalidate un-addr-taken k.
	var k K
	m := map[K]*T{}
	m[k] = &T{}
	x := 0
	px := &x
	*px = 1
	_ = m[k].X

	// Writing through a pointer to a pointee field does not change the pointer value stored in key.
	pk := PtrInnerK{P: &Inner{}}
	mp := map[PtrInnerK]*T{}
	mp[pk] = &T{}
	pv := &pk.P.V
	*pv = 2
	_ = mp[pk].X
}
`,
	}
	runFlowPackageBothModes(t, files, "astrar2f3")
}

// TestAstraRound2Finding4ClosureAliasedContainerField verifies that a closure
// replacing a struct slice/map field (or whole struct) invalidates container
// facts on aliased structs and same-type pointer parameters.
func TestAstraRound2Finding4ClosureAliasedContainerField(t *testing.T) {
	files := map[string]string{
		"astrar2f4/astrar2f4.go": `package astrar2f4

type T struct {
	X     int
	Items []*T
	M     map[int]*T
}

type Sub struct {
	Items []*T
}

type Outer struct {
	Sub *Sub
}

func aliasSliceFieldReplacedInClosure() {
	a := &T{Items: []*T{{}}}
	b := a
	reset := func() { a.Items = []*T{nil} }
	reset()
	_ = b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func paramAliasSliceFieldReplacedInClosure(a, b *T) {
	if a == nil || b == nil {
		return
	}
	b.Items = []*T{{}}
	reset := func() { a.Items = []*T{nil} }
	reset()
	_ = b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func nestedAliasSliceFieldReplacedInClosure() {
	a := &Outer{Sub: &Sub{Items: []*T{{}}}}
	b := a
	reset := func() {
		if a.Sub != nil {
			a.Sub.Items = []*T{nil}
		}
	}
	reset()
	_ = b.Sub.Items[0].X // want "path \"b.Sub.Items\\[0\\]\" is used in this function but never nil-checked"
}

func aliasParentSubReplacedInClosure() {
	a := &Outer{Sub: &Sub{Items: []*T{{}}}}
	b := a
	reset := func() { a.Sub = &Sub{Items: []*T{nil}} }
	reset()
	_ = b.Sub.Items[0].X // want "path \"b.Sub.Items\\[0\\]\" is used in this function but never nil-checked"
}

func aliasMapFieldReplacedInClosure() {
	a := &T{M: map[int]*T{0: &T{}}}
	b := a
	reset := func() { a.M = map[int]*T{0: nil} }
	reset()
	_ = b.M[0].X // want "path \"b.M\\[0\\]\" is used in this function but never nil-checked"
}

func aliasMapFieldReplacedInClosureRange() {
	a := &T{M: map[int]*T{0: &T{}}}
	b := a
	reset := func() { a.M = map[int]*T{0: nil} }
	reset()
	for _, v := range b.M {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

func aliasWholeStructReplacedInClosure() {
	a := &T{Items: []*T{{}}}
	b := a
	reset := func() { *a = T{Items: []*T{nil}} }
	reset()
	_ = b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func safeControls() {
	// Distinct un-addr-taken local value structs never alias.
	a := T{Items: []*T{{}}}
	b := T{Items: []*T{{}}}
	reset := func() { a.Items = []*T{nil} }
	reset()
	_ = b.Items[0].X
}
`,
	}
	runFlowPackageBothModes(t, files, "astrar2f4")
}

// TestAstraRound2Finding5UninvokedFuncLitInInlineRange verifies that uninvoked
// function literals inside inline slice/map/append literals do not trigger
// false positives, while invoked IIFEs with side effects are still caught.
func TestAstraRound2Finding5UninvokedFuncLitInInlineRange(t *testing.T) {
	files := map[string]string{
		"astrar2f5/astrar2f5.go": `package astrar2f5

type Task struct {
	X  int
	Fn func()
}

func safeUninvokedFuncLitInlineRange() {
	for _, t := range []*Task{{X: 1, Fn: func() {}}} {
		_ = t.X
	}

	p := &Task{X: 1}
	for _, t := range []*Task{p, {X: 2, Fn: func() {}}} {
		_ = t.X
	}

	for _, t := range map[int]*Task{0: p, 1: {X: 2, Fn: func() {}}} {
		_ = t.X
	}

	for _, t := range append([]*Task{}, p, &Task{X: 2, Fn: func() {}}) {
		_ = t.X
	}

	for _, fn := range []func(){func() {}} {
		_ = fn
	}

	xs := []*Task{p, {X: 2, Fn: func() {}}}
	_ = xs[0].X
	_ = xs[1].X
}

func invokedIIFEInInlineRangeStillCaught() {
	var p *Task
	for _, t := range []*Task{p, func() *Task { p = &Task{}; return &Task{} }()} {
		_ = t.X // want "pointer \"t\" is used in this function but never nil-checked"
	}
}

func invokedIIFEInInlineAppendStillCaught() {
	var p *Task
	for _, t := range append([]*Task{}, p, func() *Task { p = &Task{}; return &Task{} }()) {
		_ = t.X // want "pointer \"t\" is used in this function but never nil-checked"
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "astrar2f5")
}

// TestAstraRound3Benchmark47 verifies 100% pass (0 missed panics, 0 false
// positives) across all 47 executable benchmark cases from Codex Astra's
// examples.go in both default and strict modes.
func TestAstraRound3Benchmark47(t *testing.T) {
	files := map[string]string{
		"examples/examples.go": `package examples

type T struct {
	X     int
	Items []*T
	P     *T
	Fn    func()
}

type Key struct {
	ID int
	A  [1]int
}

type Double struct {
	First, Second Key
}

type M map[int]*T
type S []*T

func baselineTarget() int {
	xs := []*T{{P: &T{}}}
	ys := xs
	ys[0], xs[0].P = &T{}, &T{}
	return xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func baselineCopy() int {
	xs := []*T{{}}
	var ys []*T
	xs[0], ys = nil, xs
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func baselineKey() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	k.ID++
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func baselineIndirect() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	p := &k.ID
	*p = 1
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func baselineClosureKey() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	f := func() { k.ID++ }
	f()
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func baselineClear() int {
	k := Key{A: [1]int{1}}
	m := map[Key]*T{}
	m[k] = &T{}
	clear(k.A[:])
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func baselineClosure() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() { a.Items = []*T{nil} }
	f()
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func safeBaselineRange() int {
	p := &T{}
	for _, v := range []*T{p, {Fn: func() {}}} {
		return v.X
	}
	return 0
}

func safeRangeNew() int {
	p := &T{}
	for _, v := range []*T{p, new(T)} {
		return v.X
	}
	return 0
}

func safeRangeNewAppend() int {
	p := &T{}
	for _, v := range append([]*T{}, p, new(T)) {
		return v.X
	}
	return 0
}

func safeRangeNewMap() int {
	p := &T{}
	for _, v := range map[int]*T{1: p, 2: new(T)} {
		return v.X
	}
	return 0
}

func safeRangeCallField() int {
	p := &T{}
	for _, v := range []*T{p, {Items: make([]*T, 1)}} {
		return v.X
	}
	return 0
}

func safeCopyDistinct() int {
	xs := []*T{{}, {}}
	var ys []*T
	xs[0], ys = nil, xs
	return ys[1].X
}

func safeCopyProven() int {
	xs := []*T{{}}
	var ys []*T
	xs[0], ys = &T{}, xs
	return ys[0].X
}

func safeCopyMap() int {
	xs := map[int]*T{0: {}, 1: {}}
	var ys map[int]*T
	xs[0], ys = nil, xs
	return ys[1].X
}

func safeCopyOffset() int {
	xs := []*T{{}, {}}
	var ys []*T
	xs[0], ys = nil, xs[1:]
	return ys[0].X
}

func safeCopyRange() int {
	xs := []*T{{}}
	var ys []*T
	xs[0], ys = &T{}, xs
	for _, v := range ys {
		return v.X
	}
	return 0
}

func safeCopySliceHeader() int {
	xs := []*T{{}}
	var ys []*T
	xs, ys = nil, xs
	return ys[0].X
}

func safeCopyArray() int {
	xs := [1]*T{{}}
	var ys [1]*T
	xs[0], ys = nil, xs
	return ys[0].X
}

func safeUnrelatedKey() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	k2 := Key{}
	p := &k2.ID
	*p = 1
	return m[k].X
}

func badKeyArrayPtr() int {
	k := [1]int{}
	p := &k
	m := map[[1]int]*T{}
	m[k] = &T{}
	p[0]++
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func badKeyArrayPtrClear() int {
	k := [1]int{1}
	p := &k
	m := map[[1]int]*T{}
	m[k] = &T{}
	clear(p[:])
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func badKeyFieldPtrClear() int {
	k := Key{A: [1]int{1}}
	p := &k.A
	m := map[Key]*T{}
	m[k] = &T{}
	clear(p[:])
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func badKeyFieldRepeat() int {
	k := Double{}
	p := &k.Second
	m := map[Double]*T{}
	m[k] = &T{}
	bump := &p.ID
	*bump = 1
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func badKeyArrayPtrClosure() int {
	k := [1]int{}
	p := &k
	m := map[[1]int]*T{}
	m[k] = &T{}
	f := func() { p[0]++ }
	f()
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func badKeyArrayCompound() int {
	k := [1]int{}
	m := map[[1]int]*T{}
	m[k] = &T{}
	k[0]++
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func badKeyNestedArray() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	f := func() {
		s := k.A[:]
		s[0]++
	}
	f()
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func badKeyClosureLocal() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	f := func() {
		p := &k
		p.ID++
	}
	f()
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}

func badClosureFieldLocal() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() {
		c := a
		c.Items = []*T{nil}
	}
	f()
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func badClosureFieldStar() int {
	a := &T{Items: []*T{{}}}
	b := a
	p := &a.Items
	f := func() { *p = []*T{nil} }
	f()
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func badClosureLocalStar() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() {
		p := &a.Items
		*p = []*T{nil}
	}
	f()
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func badClosureFieldParam() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func(c *T) {
		if c != nil {
			c.Items = []*T{nil}
		}
	}
	f(a)
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func badClosureArrayAlias() int {
	a := []T{{}}
	a[0].Items = []*T{{}}
	b := a
	f := func() { a[0].Items = []*T{nil} }
	f()
	return b[0].Items[0].X // want "path \"b\\[0\\].Items\\[0\\]\" is used in this function but never nil-checked"
}

func badAliasPtrElem() int {
	xs := []*T{{P: &T{}}}
	ys := &xs[0]
	*ys, xs[0].P = &T{}, &T{}
	return xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func badAliasReslice() int {
	xs := []*T{{P: &T{}}}
	xs[:][0], xs[0].P = &T{}, &T{}
	return xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func badAliasMapConv() int {
	xs := map[int]*T{0: {P: &T{}}}
	M(xs)[0], xs[0].P = &T{}, &T{}
	return xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func badAliasFieldPtr() int {
	xs := []*T{{P: &T{}}}
	ys := &xs
	(*ys)[0], xs[0].P = &T{}, &T{}
	return xs[0].P.X // want "path \"xs\\[0\\].P\" is used in this function but never nil-checked"
}

func badCopyDeref() int {
	xs := []*T{{}}
	p := &xs
	var ys []*T
	(*p)[0], ys = nil, xs
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func badCopyAppendSibling() int {
	xs := []*T{{}}
	var ys, zs []*T
	zs, ys = append(xs[:0], nil), xs
	_ = zs
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func badCopyAppendSiblingPath() int {
	xs := []*T{{P: &T{}}}
	var ys, zs []*T
	zs, ys = append(xs[:0], &T{}), xs
	_ = zs
	return ys[0].P.X // want "path \"ys\\[0\\].P\" is used in this function but never nil-checked"
}

func badCopyAppendWrapped() int {
	xs := []*T{{}}
	var ys, zs []*T
	zs, ys = S(append(xs[:0], nil)), xs
	_ = zs
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func badCopyAppendReordered() int {
	xs := []*T{{}}
	var ys, zs []*T
	ys, zs = xs, append(xs[:0], nil)
	_ = zs
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func badCopyPtrSubpath() int {
	xs := []*T{{P: &T{}}}
	var ys []*T
	xs[0].P, ys = nil, xs
	return ys[0].P.X // want "path \"ys\\[0\\].P\" is used in this function but never nil-checked"
}

func badCopyStructField() int {
	a := T{Items: []*T{{}}}
	var b T
	a.Items[0], b = nil, a
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func badCopyStructHeader() int {
	a := &T{Items: []*T{{}}}
	var b *T
	a.Items, b = []*T{nil}, a
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func badCopyStructAlias() int {
	a := &T{Items: []*T{{}}}
	alias := a
	var b *T
	alias.Items[0], b = nil, a
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}

func badCopyPtrArray() int {
	xs := [1]*T{{}}
	p := &xs
	var ys *[1]*T
	p[0], ys = nil, &xs
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}
`,
	}
	runFlowPackageBothModes(t, files, "examples")
}

// TestAstraRound3Generalizations verifies natural generalizations and negative
// controls for all Round 3 fixes (deref container writes, wrapped/nested
// appends, closure-local/param mutations, indirect writes, map-key aliasing,
// multi-assign partial container updates, and pure builtins in inline ranges).
func TestAstraRound3Generalizations(t *testing.T) {
	files := map[string]string{
		"astrar3gen/astrar3gen.go": `package astrar3gen

import "unsafe"

type T struct {
	X     int
	Items []*T
	P     *T
}

type Key struct {
	ID int
	A  [2]int
}

func (k *Key) Bump() {
	if k != nil {
		k.ID++
	}
}

type Holder struct {
	Key Key
}

type M map[int]*T
type S []*T

func takePtr(p **T) {}
func mutateInt() int { return 1 }

func derefContainerSingleAndReordered() int {
	xs := []*T{{}}
	p := &xs
	(*p)[0] = nil
	_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"

	xs2 := []*T{{}}
	p2 := &xs2
	var ys2 []*T
	ys2, (*p2)[0] = xs2, nil
	_ = ys2[0].X // want "path \"ys2\\[0\\]\" is used in this function but never nil-checked"

	m := map[int]*T{0: {P: &T{}}}
	pm := &m
	(*pm)[0], m[0].P = &T{}, &T{} // nolint:nilguard
	_ = m[0].P.X                  // want "path \"m\\[0\\].P\" is used in this function but never nil-checked"

	m2 := map[int]*T{0: {}}
	pm2 := &m2
	M(*pm2)[0] = nil // nolint:nilguard
	_ = m2[0].X      // want "path \"m2\\[0\\]\" is used in this function but never nil-checked"

	xs3 := []*T{{P: &T{}}}
	p3 := &xs3
	S(*p3)[:][0], xs3[0].P = &T{}, &T{}
	_ = xs3[0].P.X // want "path \"xs3\\[0\\].P\" is used in this function but never nil-checked"

	k := [1]int{}
	pk := &k
	mk := map[[1]int]*T{}
	mk[k] = &T{}
	(*pk)[0]++
	return mk[k].X // want "path \"mk\\[k\\]\" is used in this function but never nil-checked"
}

func wrappedNestedAndDerefAppendMultiAssign() int {
	xs1 := []*T{{}}
	var ys1, zs1 []*T
	zs1, ys1 = append(append(xs1[:0], nil), &T{}), xs1
	_ = zs1
	_ = ys1[0].X // want "path \"ys1\\[0\\]\" is used in this function but never nil-checked"

	xs2 := []*T{{}}
	var ys2, zs2 []*T
	zs2, ys2 = S(append(xs2[:0], nil))[:1], xs2
	_ = zs2
	_ = ys2[0].X // want "path \"ys2\\[0\\]\" is used in this function but never nil-checked"

	xs3 := []*T{{}}
	p3 := &xs3
	var ys3, zs3 []*T
	zs3, ys3 = append((*p3)[:0], nil), xs3
	_ = zs3
	_ = ys3[0].X // want "path \"ys3\\[0\\]\" is used in this function but never nil-checked"

	xs4 := []*T{{}}
	xs4[0], xs4 = nil, append(xs4, &T{})
	return xs4[0].X // want "path \"xs4\\[0\\]\" is used in this function but never nil-checked"
}

func closureLocalStructElemAndDerefWrites(src []int, list []*T, anyVal any, i int) int {
	a1 := &T{Items: []*T{{}}}
	b1 := a1
	f1 := func() {
		c := a1
		*c = T{Items: []*T{nil}}
	}
	f1()
	_ = b1.Items[0].X // want "path \"b1.Items\\[0\\]\" is used in this function but never nil-checked"

	xs1 := []*T{{}}
	p1 := &xs1[0]
	f2 := func() { *p1 = nil }
	f2()
	_ = xs1[0].X // want "path \"xs1\\[0\\]\" is used in this function but never nil-checked"

	xs2 := []*T{{}}
	f3 := func() {
		s := xs2
		takePtr(&s[0])
	}
	f3()
	_ = xs2[0].X // want "path \"xs2\\[0\\]\" is used in this function but never nil-checked"

	m1 := map[int]*T{0: {}}
	f4 := func() {
		m2 := m1
		m2[0] = nil
	}
	f4()
	_ = m1[0].X // want "path \"m1\\[0\\]\" is used in this function but never nil-checked"

	m2 := map[int]*T{0: {}}
	f5 := func() {
		m3 := m2
		delete(m3, 0)
	}
	f5()
	_ = m2[0].X // want "path \"m2\\[0\\]\" is used in this function but never nil-checked"

	m3 := map[int]*T{0: {}}
	f6 := func() {
		m4 := m3
		clear(m4)
	}
	f6()
	_ = m3[0].X // want "path \"m3\\[0\\]\" is used in this function but never nil-checked"

	k1 := Key{A: [2]int{1, 2}}
	mk1 := map[Key]*T{}
	mk1[k1] = &T{}
	f7 := func() {
		s := k1.A[:]
		clear(s)
	}
	f7()
	_ = mk1[k1].X // want "path \"mk1\\[k1\\]\" is used in this function but never nil-checked"

	k2 := Key{A: [2]int{1, 2}}
	mk2 := map[Key]*T{}
	mk2[k2] = &T{}
	f8 := func() {
		s := k2.A[:]
		copy(s, src)
	}
	f8()
	_ = mk2[k2].X // want "path \"mk2\\[k2\\]\" is used in this function but never nil-checked"

	xs3 := []*T{{}}
	f9 := func() {
		s := xs3
		_ = append(s[:0], nil)
	}
	f9()
	_ = xs3[0].X // want "path \"xs3\\[0\\]\" is used in this function but never nil-checked"

	xs4 := []*T{{}}
	p4 := &xs4
	f10 := func() { (*p4)[0] = nil }
	f10()
	_ = xs4[0].X // want "path \"xs4\\[0\\]\" is used in this function but never nil-checked"

	xs5 := []*T{{P: &T{}}}
	p5 := &xs5
	f11 := func() {
		(*p5)[0].P = nil // nolint:nilguard
	}
	f11()
	_ = xs5[0].P.X // want "path \"xs5\\[0\\].P\" is used in this function but never nil-checked"

	m4 := map[int]*T{0: {}}
	pm4 := &m4
	f12 := func() {
		(*pm4)[0] = nil // nolint:nilguard
	}
	f12()
	_ = m4[0].X // want "path \"m4\\[0\\]\" is used in this function but never nil-checked"

	xs6 := []*T{{}}
	p6 := &xs6
	f13 := func() { clear(*p6) }
	f13()
	_ = xs6[0].X // want "path \"xs6\\[0\\]\" is used in this function but never nil-checked"

	xs7 := []*T{{}}
	p7 := &xs7
	f14 := func() { copy(*p7, []*T{nil}) }
	f14()
	_ = xs7[0].X // want "path \"xs7\\[0\\]\" is used in this function but never nil-checked"

	m5 := map[int]*T{0: {}}
	pm5 := &m5
	f15 := func() { delete(*pm5, 0) }
	f15()
	_ = m5[0].X // want "path \"m5\\[0\\]\" is used in this function but never nil-checked"

	xs8 := []*T{{}}
	p8 := &xs8
	f16 := func() { _ = append((*p8)[:0], nil) }
	f16()
	_ = xs8[0].X // want "path \"xs8\\[0\\]\" is used in this function but never nil-checked"

	a2 := &T{Items: []*T{{}}}
	b2 := a2
	f17 := func() {
		var c = a2
		c.Items = []*T{nil}
	}
	f17()
	_ = b2.Items[0].X // want "path \"b2.Items\\[0\\]\" is used in this function but never nil-checked"

	a3 := &T{Items: []*T{{}}}
	b3 := a3
	f18 := func() {
		for _, c := range list {
			if c != nil {
				c.Items = []*T{nil}
			}
		}
	}
	f18()
	_ = b3.Items[0].X // want "path \"b3.Items\\[0\\]\" is used in this function but never nil-checked"

	a4 := &T{Items: []*T{{}}}
	b4 := a4
	f19 := func() {
		switch c := anyVal.(type) {
		case *T:
			if c != nil {
				c.Items = []*T{nil}
			}
		}
	}
	f19()
	_ = b4.Items[0].X // want "path \"b4.Items\\[0\\]\" is used in this function but never nil-checked"

	a5 := &T{Items: []*T{{}}}
	b5 := a5
	pItems := &a5.Items
	*pItems = []*T{nil}
	_ = b5.Items[0].X // want "path \"b5.Items\\[0\\]\" is used in this function but never nil-checked"

	a6 := &T{P: &T{P: &T{}}}
	b6 := a6
	pP := &a6.P
	f20 := func() { *pP = &T{} }
	f20()
	_ = b6.P.P.X // want "path \"b6.P.P\" is used in this function but never nil-checked"

	arr := []T{{Items: []*T{{}}}}
	arrAlias := arr
	f21 := func() {
		s := arr
		s[i+1].Items = []*T{nil}
	}
	f21()
	return arrAlias[0].Items[0].X // want "path \"arrAlias\\[0\\].Items\\[0\\]\" is used in this function but never nil-checked"
}

func multiAssignHeaderAliasesAndOffsets() int {
	xs := []*T{{}, {}}
	ys := xs
	var zs []*T
	ys[0], zs = nil, xs
	_ = zs[1].X

	m1 := map[int]*T{0: {}, 1: {}}
	m2 := m1
	var m3 map[int]*T
	m2[0], m3 = nil, m1
	_ = m3[1].X

	xs2 := []*T{{}, {}}
	var ys2 []*T
	xs2[1], ys2 = nil, xs2[1:]
	_ = ys2[0].X // want "path \"ys2\\[0\\]\" is used in this function but never nil-checked"

	arr := [1]*T{{}}
	var pa *[1]*T
	arr, pa = [1]*T{nil}, &arr
	_ = pa[0].X // want "path \"pa\\[0\\]\" is used in this function but never nil-checked"

	xs3 := []*T{{}}
	p3 := &xs3
	var ys3 []*T
	*p3, ys3 = []*T{nil}, xs3
	return ys3[0].X // want "path \"ys3\\[0\\]\" is used in this function but never nil-checked"
}

func mapKeyMethodAndNonStableAddr(i int) int {
	k1 := Key{}
	m1 := map[Key]*T{}
	m1[k1] = &T{}
	k1.Bump()
	_ = m1[k1].X // want "path \"m1\\[k1\\]\" is used in this function but never nil-checked"

	h1 := Holder{}
	mh1 := map[Key]*T{}
	mh1[h1.Key] = &T{}
	h1.Key.Bump()
	_ = mh1[h1.Key].X // want "path \"mh1\\[h1.Key\\]\" is used in this function but never nil-checked"

	k2 := Key{}
	m2 := map[Key]*T{}
	m2[k2] = &T{}
	pa := &k2.A[i+1]
	*pa = 1
	return m2[k2].X // want "path \"m2\\[k2\\]\" is used in this function but never nil-checked"
}

func pureAndImpureBuiltinsInInlineRange(ch chan int) int {
	p := &T{}
	for _, v := range []*T{p, {X: min(1, 2) + int(unsafe.Sizeof(p)) + len([]int{1})}} {
		_ = v.X
	}
	for _, v := range []*T{p, {Items: append([]*T{}, p)}} {
		_ = v.X
	}

	var q1 *T
	for _, v := range []*T{q1, {Items: make([]*T, func() int { q1 = &T{}; return 1 }())}} {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}

	var q2 *T
	for _, v := range []*T{q2, {X: <-ch + mutateInt()}} {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
	return 0
}

func safeControls() int {
	// Unescaped fresh local slice untouched by (*p)[0] = nil on unrelated slice.
	xs := []*T{{}}
	other := []*T{{}}
	pOther := &other
	(*pOther)[0] = nil
	_ = xs[0].X

	// Unrelated selector key stays safe when another Holder's key field is addr-taken.
	h1 := Holder{}
	mh := map[Key]*T{}
	mh[h1.Key] = &T{}
	h2 := Holder{}
	ph2 := &h2.Key.ID
	*ph2 = 1
	_ = mh[h1.Key].X

	// Fresh closure-local allocations do not invalidate outer pointers, slices, or map keys.
	a := &T{Items: []*T{{}}}
	valA := T{Items: []*T{{}}}
	k := Key{}
	mk := map[Key]*T{}
	mk[k] = &T{}
	f := func() {
		localPtr := &T{}
		localPtr.Items = []*T{nil}
		localVal := T{}
		localVal.Items = []*T{nil}
		localSlice := []*T{{}}
		localSlice[0] = nil
		localMap := map[int]*T{0: {}}
		localMap[0] = nil
		localKey := &Key{}
		localKey.ID++
		localNew := new(T)
		localNew.Items = []*T{nil}
	}
	f()
	return a.Items[0].X + valA.Items[0].X + xs[0].X + mk[k].X
}
`,
	}
	runFlowPackageBothModes(t, files, "astrar3gen")
}

// TestAstraRound4Probe39 verifies all 39 executable probe cases from Astra
// Round 4 (wrapped/nested/deref append & builtin clear/copy/delete, pointer-to-
// slice distinct constant indices & safe multi-assign copy precision, and
// closure fresh-local / alias / param / nested / indirect mutations).
func TestAstraRound4Probe39(t *testing.T) {
	files := map[string]string{
		"astrar4/astrar4.go": `package astrar4

type T struct {
	X     int
	Items []*T
	P     *T
}
type Key struct{ ID int }
type S []*T

func badDirectWrapped() int {
	xs := []*T{{}}
	_ = S(append(xs[:0], nil))
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badStarWrapped() int {
	xs := []*T{{}}
	p := &xs
	_ = S(append((*p)[:0], nil))
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badStarWrappedSibling() int {
	xs := []*T{{}}
	p := &xs
	var ys []*T
	_, ys = S(append((*p)[:0], nil)), xs
	_ = ys
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badStarWrappedCopy() int {
	xs := []*T{{}}
	p := &xs
	var ys []*T
	_, ys = S(append((*p)[:0], nil)), xs
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}
func badStarClear() int {
	xs := []*T{{}}
	p := &xs
	clear(*p)
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badStarCopy() int {
	xs := []*T{{}}
	p := &xs
	copy(*p, []*T{nil})
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badStarMap() int {
	m := map[int]*T{0: {}}
	p := &m
	delete(*p, 0)
	return m[0].X // want "path \"m\\[0\\]\" is used in this function but never nil-checked"
}
func badStarWrappedElement() int {
	xs := []*T{{}}
	zs := [][]*T{{}}
	p := &zs
	(*p)[0] = S(append(xs[:0], nil))
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badWrappedNested() int {
	xs := []*T{{}}
	_ = append([]*T{}, S(append(xs[:0], nil))...)
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badClosureDeref() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func(c *[]*T) {
		if c != nil {
			*c = []*T{nil}
		}
	}
	f(&a.Items)
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}
func badClosureParam() int {
	xs := []*T{{}}
	f := func(s []*T) { s[0] = nil }
	f(xs)
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badClosureAddr() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() {
		c := a
		p := &c.Items
		*p = []*T{nil}
	}
	f()
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}
func badClosureNested() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() {
		c := a
		h := func() { c.Items = []*T{nil} }
		h()
	}
	f()
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}
func safeClosureOther() int {
	a := &T{Items: []*T{{}}}
	b := &T{}
	f := func() {
		c := b
		c.Items = []*T{nil}
	}
	f()
	return a.Items[0].X
}
func safeClosureParam() int {
	a := &T{Items: []*T{{}}}
	f := func(c *T) {
		if c != nil {
			c.Items = []*T{nil}
		}
	}
	f(&T{})
	return a.Items[0].X
}
func safeClosureLocal() int {
	a := &T{Items: []*T{{}}}
	f := func() {
		c := &T{}
		c.Items = nil
	}
	f()
	return a.Items[0].X
}
func safeClosureLocalCopy() int {
	a := &T{Items: []*T{{}}}
	f := func() {
		c := &T{}
		d := c
		d.Items = []*T{nil}
	}
	f()
	return a.Items[0].X
}
func safeStarDistinct() int {
	xs := []*T{{}, {}}
	p := &xs
	var ys []*T
	(*p)[0], ys = nil, xs
	return ys[1].X
}
func safeStarDistinctAfter() int {
	xs := []*T{{}, {}}
	p := &xs
	(*p)[0] = nil
	return xs[1].X
}
func safeTwoKeys() int {
	k, k2 := Key{}, Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	p := &k2.ID
	*p = 1
	return m[k].X
}
func safeTwoKeysClosure() int {
	k, k2 := Key{}, Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	f := func() {
		p := &k2.ID
		*p = 1
	}
	f()
	return m[k].X
}
func safeCopyPartial() int {
	xs := []*T{{}, {}}
	var ys []*T
	xs[:][0], ys = nil, xs
	return ys[1].X
}
func badIndirectWhole() int {
	xs := []*T{{}}
	p := &xs[0]
	*p = nil
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badNestedElement() int {
	a := []T{{Items: []*T{{}}}}
	p := &a[0]
	f := func() { *p = T{Items: []*T{nil}} }
	f()
	return a[0].Items[0].X // want "path \"a\\[0\\].Items\\[0\\]\" is used in this function but never nil-checked"
}
func badClosureKey() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	f := func() {
		p := &k.ID
		*p = 1
	}
	f()
	return m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
}
func safeCopyDirect() int {
	xs := []*T{{}, {}}
	var ys []*T
	xs[0], ys = nil, xs
	return ys[1].X
}
func badWrappedAsArgument() int {
	xs := []*T{{}}
	var ys []*T
	_, ys = len(S(append(xs[:0], nil))), xs
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}
func badWrappedIndirectLHS() int {
	xs := []*T{{}}
	var output []*T
	p := &output
	*p = S(append(xs[:0], nil))
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func safeCopyKnownNonNil() int {
	xs := []*T{nil}
	var ys []*T
	xs[0], ys = &T{}, xs
	return ys[0].X
}
func safeCopyKnownNonNilMap() int {
	xs := map[int]*T{0: nil}
	var ys map[int]*T
	xs[0], ys = &T{}, xs
	return ys[0].X
}
func safeFreshLocalAlias() int {
	a := &T{Items: []*T{{}}}
	f := func() {
		c := &T{}
		d := &c.Items
		*d = []*T{nil}
	}
	f()
	return a.Items[0].X
}
func safeFreshLocalPointer() int {
	a := &T{Items: []*T{{}}}
	f := func() {
		c := &T{}
		*c = T{}
	}
	f()
	return a.Items[0].X
}
func safeFreshLocalParam() int {
	a := &T{Items: []*T{{}}}
	f := func() {
		t := T{}
		c := &t
		c.Items = []*T{nil}
	}
	f()
	return a.Items[0].X
}
func badClosureLocalAddr() int {
	a := &T{Items: []*T{{}}}
	f := func() {
		c := &a.Items
		(*c)[0] = nil
	}
	f()
	return a.Items[0].X // want "path \"a.Items\\[0\\]\" is used in this function but never nil-checked"
}
func badCopyAppendDeref() int {
	xs := []*T{{}}
	p := &xs
	ys := xs
	_ = S(append((*p)[:0], nil))
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}
func badWrappedNewCall() int {
	xs := []*T{{}}
	p := &xs
	_ = len(S(append((*p)[:0], nil)))
	return xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
}
func badClosureLocalChain() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() {
		c := a
		d := c
		d.Items = []*T{nil}
	}
	f()
	return b.Items[0].X // want "path \"b.Items\\[0\\]\" is used in this function but never nil-checked"
}
func safeCopyOtherAddr() int {
	xs := []*T{{}, {}}
	other := []*T{{}}
	p := &other
	var ys []*T
	(*p)[0], ys = nil, xs
	return ys[1].X
}
func safeCopyOtherUD() int {
	xs := []*T{{}, {}}
	p := &xs
	var ys []*T
	ys, (*p)[0] = xs, nil
	return ys[1].X
}
`,
	}
	runFlowPackageBothModes(t, files, "astrar4")
}

// TestAstraRound4Generalizations verifies adversarial generalizations and
// soundness/precision boundaries for Round 4 fixes (shifted deref slices,
// external calls on slice pointers, embedded pointer structs, nested closures,
// dereferenced field writes, expression-level non-fresh appends in conditions/
// loops/phased eval, map clear(*p)/delete(*p, k), and multi-assign ordering).
func TestAstraRound4Generalizations(t *testing.T) {
	files := map[string]string{
		"astrar4gen/astrar4gen.go": `package astrar4gen

type T struct {
	X     int
	Items []*T
	P     *T
}
type Inner struct {
	Items []*T
}
type Outer struct {
	*Inner
}
type Key struct{ ID int }
type S []*T

func shiftSlice(p *[]*T) {
	if p != nil && len(*p) > 0 {
		*p = (*p)[1:]
	}
}
func nop() int { return 0 }

func badStarShiftedSlice() int {
	xs := []*T{{}, {}}
	sub := xs[1:]
	p := &sub
	(*p)[0] = nil
	return xs[1].X // want "path \"xs\\[1\\]\" is used in this function but never nil-checked"
}

func badStarShiftedMultiAssign() int {
	xs := []*T{{}, {}}
	sub := xs[1:]
	p := &sub
	var ys []*T
	(*p)[0], ys = nil, xs
	return ys[1].X // want "path \"ys\\[1\\]\" is used in this function but never nil-checked"
}

func badStarShiftedResliceLHS() int {
	xs := []*T{{}, {}}
	p := &xs
	var ys []*T
	(*p)[1:][0], ys = nil, xs
	return ys[1].X // want "path \"ys\\[1\\]\" is used in this function but never nil-checked"
}

func badStarEscapedPtrShift() int {
	xs := []*T{{}, {}}
	p := &xs
	shiftSlice(p)
	(*p)[0] = nil
	return xs[1].X // want "path \"xs\\[1\\]\" is used in this function but never nil-checked"
}

func badStarMayAliasMustNotProveNonNil() int {
	xs := []*T{nil}
	other := []*T{nil}
	p := &other
	var ys []*T
	(*p)[0], ys = &T{}, xs
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func badStarClearMap() int {
	m := map[int]*T{0: {}}
	p := &m
	clear(*p)
	return m[0].X // want "path \"m\\[0\\]\" is used in this function but never nil-checked"
}

func safeStarDeleteDistinctMapKey() int {
	m := map[int]*T{0: {}, 1: {}}
	p := &m
	delete(*p, 0)
	return m[1].X
}

func badCopyStarAlias() int {
	xs := []*T{{}}
	p := &xs
	ys := xs
	copy(*p, []*T{nil})
	return ys[0].X // want "path \"ys\\[0\\]\" is used in this function but never nil-checked"
}

func badAppendInIfCondAndPhased() int {
	xs := []*T{{}}
	if len(S(append(xs[:0], nil))) > 0 {
		_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
	}
	xs2 := []*T{{}}
	_ = nop() + len(S(append(xs2[:0], nil)))
	return xs2[0].X // want "path \"xs2\\[0\\]\" is used in this function but never nil-checked"
}

func badAppendInLoop() int {
	xs := []*T{{}}
	for range 2 {
		_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"
		_ = len(S(append(xs[:0], nil)))
	}
	return 0
}

func safeAppendDerivedNewSlice() int {
	xs := []*T{{}}
	ys := append(xs, nil)
	return ys[0].X
}

func safeCopyKnownNonNilReversed() int {
	xs := []*T{nil}
	var ys []*T
	ys, xs[0] = xs, &T{}
	_ = ys[0].X

	m := map[int]*T{0: nil}
	var m2 map[int]*T
	m2, m[0] = m, &T{}
	return m2[0].X
}

func badEmbeddedPtrFieldAlias() int {
	in := &Inner{Items: []*T{{}}}
	a := &Outer{Inner: in}
	f := func() {
		c := in
		c.Items = []*T{nil}
	}
	f()
	return a.Items[0].X // want "path \"a.Items\\[0\\]\" is used in this function but never nil-checked"
}

func badClosureNestedVariants() int {
	xs := []*T{{}}
	f1 := func() {
		s := xs
		h := func() { s[0] = nil }
		h()
	}
	f1()
	_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"

	a2 := &T{Items: []*T{{}}}
	b2 := a2
	f2 := func() {
		c := a2
		h := func() { *c = T{Items: []*T{nil}} }
		h()
	}
	f2()
	_ = b2.Items[0].X // want "path \"b2.Items\\[0\\]\" is used in this function but never nil-checked"

	a3 := &T{Items: []*T{{}}}
	b3 := a3
	f3 := func() {
		c := &T{}
		h := func() { c = a3 }
		h()
		if c != nil {
			c.Items = []*T{nil}
		}
	}
	f3()
	_ = b3.Items[0].X // want "path \"b3.Items\\[0\\]\" is used in this function but never nil-checked"

	a4 := &T{Items: []*T{{}}}
	b4 := a4
	f4 := func() func() {
		c := a4
		return func() { c.Items = []*T{nil} }
	}
	g4 := f4()
	g4()
	_ = b4.Items[0].X // want "path \"b4.Items\\[0\\]\" is used in this function but never nil-checked"

	a5 := &T{Items: []*T{{}}}
	f5 := func() {
		c := &a5
		(*c).Items = []*T{nil} // nolint:nilguard
	}
	f5()
	_ = a5.Items[0].X // want "path \"a5.Items\\[0\\]\" is used in this function but never nil-checked"

	a6 := &T{Items: []*T{{}}}
	p6 := &a6
	(*p6).Items = []*T{nil} // nolint:nilguard
	return a6.Items[0].X    // want "path \"a6.Items\\[0\\]\" is used in this function but never nil-checked"
}

func safeClosureNestedFreshAndDerefFresh() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() {
		c := &T{}
		h := func() { c.Items = []*T{nil} }
		h()
	}
	f()
	return b.Items[0].X
}
`,
	}
	runFlowPackageBothModes(t, files, "astrar4gen")
}
