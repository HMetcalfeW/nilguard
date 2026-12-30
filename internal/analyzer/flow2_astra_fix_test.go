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
	if exprContainsFuncLit(nil) {
		t.Error("exprContainsFuncLit(nil) = true, want false")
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
	if ff.lhsSlotClobbered(nil, 0) {
		t.Error("lhsSlotClobbered(nil, 0) = true, want false")
	}
	if ff.starLHSTargetClobbered(nil, 0, emptyPath) {
		t.Error("starLHSTargetClobbered(nil, 0, empty) = true, want false")
	}
	if ff.targetClobberedByOtherLHS(nil, 0, emptyPath) {
		t.Error("targetClobberedByOtherLHS(nil, 0, empty) = true, want false")
	}
	if ff.otherLHSWrittenObjs(nil, 0) != nil {
		t.Error("otherLHSWrittenObjs(nil, 0) != nil, want nil")
	}
}
