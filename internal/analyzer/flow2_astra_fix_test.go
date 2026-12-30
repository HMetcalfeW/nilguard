package analyzer

import (
	"go/token"
	"go/types"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"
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
	_ = rows[0][0].X // want "possibly unguarded use of path \"rows\\[0\\]\\[0\\]\" \\(element of slice/array\\): \"rows\\[0\\]\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 14\\); re-check for nil before dereferencing"
}

func elemOverwriteStrictDescendant(i int) {
	xs := []*T{&T{}}
	xs[0].P = &T{}
	_ = xs[0].P.X // safe before alias write
	xs[i] = &T{}
	_ = xs[0].P.X // want "possibly unguarded use of path \"xs\\[0\\]\\.P\" \\(field assigned before aliasing write\\): \"xs\\[0\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 22\\); re-check for nil before dereferencing"
}

func elemOverwriteCheckedDescendant(xs []*T, i int) {
	if xs[0] != nil && xs[0].P != nil {
		xs[i] = &T{}
		_ = xs[0].P.X // want "possibly unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): prior nil check on \"xs\\[0\\]\\.P\" may not cover this use \\(possible aliasing write at line 28\\); re-check for nil before dereferencing"
	}
}

func mapRowsOverwriteContainer(i int) {
	rows := []map[int]*T{nil}
	rows[0] = map[int]*T{0: &T{}}
	_ = rows[0][0].X // safe before alias write
	rows[i] = map[int]*T{0: nil}
	_ = rows[0][0].X // want "possibly unguarded use of path \"rows\\[0\\]\\[0\\]\" \\(map lookup\\): \"rows\\[0\\]\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 37\\); re-check for nil before dereferencing"
}

func structNestedContainerOverwrite(i int) {
	xs := []*S{&S{}}
	xs[0].Items = []*T{&T{}}
	_ = xs[0].Items[0].X // safe before alias write
	xs[i] = &S{}
	_ = xs[0].Items[0].X // want "possibly unguarded use of path \"xs\\[0\\]\\.Items\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\\.Items\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 45\\); re-check for nil before dereferencing"
}

func aliasBrokenByPossibleNonNilWrite(xs []*T, i int) {
	p := xs[0]
	xs[i] = &T{}
	if xs[0] != nil {
		_ = p.X // want "unguarded use of pointer \"p\" \\(element of slice/array\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func mapElemOverwriteStrictDescendant(k int) {
	m := map[int]*T{0: &T{}}
	m[0].P = &T{}
	_ = m[0].P.X // safe before alias write
	m[k] = &T{}
	_ = m[0].P.X // want "possibly unguarded use of path \"m\\[0\\]\\.P\" \\(field assigned before aliasing write\\): \"m\\[0\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 61\\); re-check for nil before dereferencing"
}

func undemotedMapAliasOverwriteDescendant(k int) {
	m1 := map[int]*T{0: &T{}}
	m2 := m1
	m1[0] = &T{}
	m2[0].P = &T{}
	_ = m2[0].P.X // safe before alias write
	m1[k] = &T{}
	_ = m2[0].P.X // want "possibly unguarded use of path \"m2\\[0\\]\\.P\" \\(field assigned before aliasing write\\): \"m2\\[0\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 71\\); re-check for nil before dereferencing"
}

func fieldAliasOverwriteContainer(a, b *S) {
	if a == nil || b == nil {
		return
	}
	b.Items = []*T{&T{}}
	_ = b.Items[0].X // safe before alias write
	a.Items = []*T{nil}
	_ = b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 81\\); re-check for nil before dereferencing"
}

func copyOverwriteNestedContainer(other [][]*T) {
	rows := [][]*T{{&T{}}}
	_ = rows[0][0].X // safe before copy
	copy(rows, other)
	_ = rows[0][0].X // want "possibly unguarded use of path \"rows\\[0\\]\\[0\\]\" \\(element of slice/array\\): \"rows\\[0\\]\\[0\\]\" may be nil before dereference \\(possible mutating call at line 88\\); re-check for nil before dereferencing"
}

func clearOverwriteNestedContainer() {
	rows := [][]*T{{&T{}}}
	_ = rows[0][0].X // safe before clear
	clear(rows)
	_ = rows[0][0].X // want "unguarded use of path \"rows\\[0\\]\\[0\\]\" \\(explicit nil\\): no nil check on \"rows\\[0\\]\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func demotedPtrAliasOverwriteDescendant(cond bool) {
	p1 := &T{P: &T{P: &T{}}}
	p2 := p1
	if cond {
		p2 = &T{P: &T{P: &T{}}}
	}
	_ = p2.P.P.X // safe before alias write
	p1.P = &T{}
	_ = p2.P.P.X // want "possibly unguarded use of path \"p2\\.P\\.P\" \\(field assigned before aliasing write\\): \"p2\\.P\\.P\" may be nil before dereference \\(possible aliasing write at line 106\\); re-check for nil before dereferencing"
}

func speculativeExternalAliasNestedContainer(a, b [][]*T, m1, m2 map[int][]*T, i int, q *T) {
	if len(b) > 0 && len(a) > 0 {
		b[0] = []*T{&T{}}
		a[i] = []*T{nil}
		// Demotion-only: Phase 1a must not treat b[0][0] as hard-proven non-nil.
		if b[0][0] == nil {
			_ = q.X // want "unguarded use of pointer \"q\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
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
	_ = xs[i].X // want "possibly unguarded use of path \"xs\\[i\\]\" \\(element of slice/array\\): \"xs\\[i\\]\" may be nil before dereference \\(possible aliasing write at line 22\\); re-check for nil before dereferencing"
}

func clobberedStructMapKey() {
	k := Key{ID: 1}
	m := map[Key]*T{}
	k.ID, m[k] = 2, &T{}
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 29\\); re-check for nil before dereferencing"
}

func clobberedStringMapKey() {
	k := "a"
	m := map[string]*T{}
	k, m[k] = "b", &T{}
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 36\\); re-check for nil before dereferencing"
}

func clobberedBasePointer() {
	p := &T{}
	p, p.Next = &T{}, &T{}
	_ = p.Next.X // want "unguarded use of path \"p\\.Next\" \\(struct field\\): no nil check on \"p\\.Next\" dominates this use; check for nil before dereferencing"
}

func clobberedMultiReturnPair() {
	xs := []*T{&T{}}
	i := 0
	i, xs[i] = getNextPair()
	_ = xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 49\\); re-check for nil before dereferencing"
	_ = xs[i].X // want "possibly unguarded use of path \"xs\\[i\\]\" \\(element of slice/array\\): \"xs\\[i\\]\" may be nil before dereference \\(possible aliasing write at line 49\\); re-check for nil before dereferencing"
}

func clobberedMultiReturnErrLink() {
	xs := []*T{nil, nil}
	i := 0
	var err error
	i, xs[i], err = getTriple()
	if err == nil {
		_ = xs[i].X // want "possibly unguarded use of path \"xs\\[i\\]\" \\(element of slice/array\\): \"xs\\[i\\]\" may be nil before dereference \\(possible aliasing write at line 58\\); re-check for nil before dereferencing"
	}
}

func clobberedMapOkKey(m2 map[int]*T) {
	m := map[bool]*T{}
	b := false
	m[b], b = m2[0]
	if b {
		_ = m[b].X // want "possibly unguarded use of path \"m\\[b\\]\" \\(map lookup\\): \"m\\[b\\]\" may be nil before dereference \\(possible aliasing write at line 67\\); re-check for nil before dereferencing"
	}
}

func clobberedStarBase() {
	p := &S{}
	p, *p = &S{}, S{P: &T{}}
	_ = p.P.X // want "unguarded use of path \"p\\.P\" \\(struct field\\): no nil check on \"p\\.P\" dominates this use; check for nil before dereferencing"
}

func clobberedAliasTarget() {
	p1 := &T{}
	p2 := p1
	p2, p1.Next = &T{}, &T{}
	_ = p2.Next.X // want "possibly unguarded use of path \"p2\\.Next\" \\(struct field\\): \"p2\\.Next\" may be nil before dereference \\(possible aliasing write at line 82\\); re-check for nil before dereferencing"
}

func clobberedMayAliasElemPrefix(i int) {
	xs := []*T{{Next: &T{}}}
	xs[i], xs[0].Next = &T{}, &T{}
	_ = xs[0].Next.X // want "possibly unguarded use of path \"xs\\[0\\]\\.Next\" \\(struct field\\): \"xs\\[0\\]\\.Next\" may be nil before dereference \\(possible aliasing write at line 88\\); re-check for nil before dereferencing"
}

func clobberedIndirectStarIndex() {
	xs := []*T{nil, nil}
	i := 0
	pi := &i
	*pi, xs[i] = 1, &T{}
	_ = xs[i].X // want "possibly unguarded use of path \"xs\\[i\\]\" \\(element of slice/array\\): \"xs\\[i\\]\" may be nil before dereference \\(possible aliasing write at line 96\\); re-check for nil before dereferencing"
}

func clobberedFieldAliasingIndexAndPrefix(p1, p2 *T, r1, r2 *Key) {
	if p1 == nil || p2 == nil || r1 == nil || r2 == nil {
		return
	}
	m := map[int]*T{}
	r1.ID, m[r2.ID] = 2, &T{}
	_ = m[r2.ID].X // want "possibly unguarded use of path \"m\\[r2\\.ID\\]\" \\(map lookup\\): \"m\\[r2\\.ID\\]\" may be nil before dereference \\(possible aliasing write at line 105\\); re-check for nil before dereferencing"

	p1.Next = &T{}
	p2.Next = &T{}
	p1.Next, p2.Next.Next = &T{}, &T{}
	_ = p2.Next.Next.X // want "possibly unguarded use of path \"p2\\.Next\\.Next\" \\(struct field\\): \"p2\\.Next\\.Next\" may be nil before dereference \\(possible aliasing write at line 110\\); re-check for nil before dereferencing"
}

func clobberedNonStableOtherIndex(i int) {
	xs := []*T{&T{}}
	xs[0].Next = &T{}
	xs[i+1], xs[0].Next = &T{}, &T{}
	_ = xs[0].Next.X // want "possibly unguarded use of path \"xs\\[0\\]\\.Next\" \\(field assigned before aliasing write\\): \"xs\\[0\\]\\.Next\" may be nil before dereference \\(possible aliasing write at line 117\\); re-check for nil before dereferencing"
}

func clobberedNestedMatrixRow() {
	rows := [][]*T{{&T{}}, {nil}}
	i := 0
	i, rows[i][0] = 1, nil
	_ = rows[0][0].X // want "possibly unguarded use of path \"rows\\[0\\]\\[0\\]\" \\(element of slice/array\\): \"rows\\[0\\]\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 124\\); re-check for nil before dereferencing"
}

func clobberedNonStableLHS() {
	xs := []*T{nil, nil, nil}
	i := 0
	i, xs[i+1] = 1, &T{}
	_ = xs[i+1].X // want "unguarded use of path \"xs\\[i\\+1\\]\" \\(explicit nil\\): no nil check on \"xs\\[i\\+1\\]\" dominates this use; check for nil before dereferencing"
}

func clobberedStarWithStarOther(a, b *S) {
	if a == nil || b == nil {
		return
	}
	*a, *b = S{}, S{P: &T{}}
	_ = b.P.X // want "possibly unguarded use of path \"b\\.P\" \\(struct field\\): \"b\\.P\" may be nil before dereference \\(possible aliasing write at line 139\\); re-check for nil before dereferencing"
}

type Box struct {
	Items []*T
}

func clobberedSelfAppend() {
	b := &Box{Items: []*T{&T{}}}
	b, b.Items = &Box{}, append(b.Items, &T{})
	_ = b.Items[0].X // want "unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): no nil check on \"b\\.Items\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func multiAssignNonClobberedCompound(i int) {
	xs := []*T{&T{}}
	_, xs[i] = getNextPair()
	_ = xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 155\\); re-check for nil before dereferencing"

	ys := []*T{&T{}}
	_, ys[i+1] = getNextPair()
	_ = ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(element of slice/array\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 159\\); re-check for nil before dereferencing"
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
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 17\\); re-check for nil before dereferencing"
}

func nestedStructKeyFieldMutated() {
	k := NestedKey{Sub: Key{ID: 1}}
	m := map[NestedKey]*T{}
	m[k] = &T{}
	k.Sub.ID = 2
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 25\\); re-check for nil before dereferencing"
}

func arrayKeyElemMutated() {
	k := [2]int{1, 2}
	m := map[[2]int]*T{}
	m[k] = &T{}
	k[0] = 3
	_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func structArrayKeyElemMutated() {
	k := ArrKey{Arr: [2]int{1, 2}}
	m := map[ArrKey]*T{}
	m[k] = &T{}
	k.Arr[0] = 3
	_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func selectorStructKeyFieldMutated() {
	s := Holder{Key: Key{ID: 1}}
	m := map[Key]*T{}
	m[s.Key] = &T{}
	s.Key.ID = 2
	_ = m[s.Key].X // want "possibly unguarded use of path \"m\\[s\\.Key\\]\" \\(map lookup\\): \"m\\[s\\.Key\\]\" may be nil before dereference \\(possible aliasing write at line 49\\); re-check for nil before dereferencing"
}

func addrTakenStructKeyMutatedViaPtr() {
	k := Key{ID: 1}
	pk := &k
	m := map[Key]*T{}
	m[k] = &T{}
	pk.ID = 2
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 58\\); re-check for nil before dereferencing"
}

func aliasedPtrSelectorKeyMutated(r1, r2 *Req) {
	if r1 == nil || r2 == nil {
		return
	}
	m := map[int]*T{}
	m[r1.ID] = &T{}
	r2.ID = 2
	_ = m[r1.ID].X // want "possibly unguarded use of path \"m\\[r1\\.ID\\]\" \\(map lookup\\): \"m\\[r1\\.ID\\]\" may be nil before dereference \\(possible aliasing write at line 68\\); re-check for nil before dereferencing"
}

func structWithPtrFieldReassigned() {
	k := PtrKey{P: &Inner{}}
	m := map[PtrKey]*T{}
	m[k] = &T{}
	k.P = &Inner{}
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 76\\); re-check for nil before dereferencing"
}

func selectorStructKeyAddrTakenMutated() {
	s := Holder{Key: Key{ID: 1}}
	pk := &s.Key
	m := map[Key]*T{}
	m[s.Key] = &T{}
	pk.ID = 2
	_ = m[s.Key].X // want "possibly unguarded use of path \"m\\[s\\.Key\\]\" \\(map lookup\\): \"m\\[s\\.Key\\]\" may be nil before dereference \\(possible aliasing write at line 85\\); re-check for nil before dereferencing"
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
	_ = m[0].X // want "unguarded use of path \"m\\[0\\]\" \\(map lookup\\): no nil check on \"m\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func dynamicMapKeyRangeAllElems() {
	var p *T
	m := map[int]*T{
		0:                                   p,
		func() int { p = &T{}; return 1 }(): {},
	}
	for _, v := range m {
		_ = v.X // want "unguarded use of pointer \"v\" \\(local variable\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func sliceLitRetroactiveNonNil() {
	var p *T
	xs := []*T{p, func() *T { p = &T{}; return &T{} }()}
	_ = xs[0].X // want "unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): no nil check on \"xs\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func structLitRetroactiveNonNil() {
	var p *T
	s := &T{P: p, Q: func() *T { p = &T{}; return &T{} }()}
	_ = s.P.X // want "unguarded use of path \"s\\.P\" \\(local variable\\): no nil check on \"s\\.P\" dominates this use; check for nil before dereferencing"
}

func inlineRangeDynamicMapLit() {
	var p *T
	for _, v := range map[int]*T{
		0:                                   p,
		func() int { p = &T{}; return 1 }(): {},
	} {
		_ = v.X // want "unguarded use of pointer \"v\" \\(range element\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func inlineRangeDynamicSliceLit() {
	var p *T
	for _, v := range []*T{p, func() *T { p = &T{}; return &T{} }()} {
		_ = v.X // want "unguarded use of pointer \"v\" \\(range element\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func appendRetroactiveNonNil() {
	var p *T
	xs := append([]*T{}, p, func() *T { p = &T{}; return &T{} }())
	_ = xs[0].X // want "unguarded use of path \"xs\\[0\\]\" \\(local variable\\): no nil check on \"xs\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func transientNilInsideLit() {
	p := &T{}
	xs := []*T{p, func() *T { p = nil; p = &T{}; return &T{} }()}
	_ = xs[0].X // want "unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): no nil check on \"xs\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func multiAssignContainerCopyRetroactiveNonNil() {
	xs := []*T{nil}
	s, _ := xs, func() int { xs = []*T{&T{}}; return 1 }()
	_ = s[0].X // want "unguarded use of path \"s\\[0\\]\" \\(element of slice/array\\): no nil check on \"s\\[0\\]\" dominates this use; check for nil before dereferencing"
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
	_ = len([1]int{p.X + int(unsafe.Sizeof(a))}) // want "unguarded use of pointer \"p\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
}

func capGenericAlignof[A any](p *T, a A) {
	_ = cap([1]int{p.X + int(unsafe.Alignof(a))}) // want "unguarded use of pointer \"p\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
}

func lenGenericOffsetof[A any](p *T, s GenericS[A]) {
	_ = len([1]int{p.X + int(unsafe.Offsetof(s.B))}) // want "unguarded use of pointer \"p\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
}

func rangeGenericSizeof[A any](p *T, a A) {
	for range [1]int{p.X + int(unsafe.Sizeof(a))} { // want "unguarded use of pointer \"p\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func rangePtrGenericSizeof[A any](p *T, a A) {
	for range &[1]int{p.X + int(unsafe.Sizeof(a))} { // want "unguarded use of pointer \"p\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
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
	_ = xs[0].P.X // want "unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): no nil check on \"xs\\[0\\]\\.P\" dominates this use; check for nil before dereferencing"
}

func sliceAliasClobberReverse() {
	xs := []*T{{P: &T{}}}
	ys := xs
	xs[0].P, ys[0] = &T{}, &T{}
	_ = xs[0].P.X // want "unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): no nil check on \"xs\\[0\\]\\.P\" dominates this use; check for nil before dereferencing"
}

func subsliceOffsetClobber() {
	xs := []*T{{P: &T{}}, {P: &T{}}}
	ys := xs[1:]
	ys[0], xs[1].P = &T{}, &T{}
	_ = xs[1].P.X // want "possibly unguarded use of path \"xs\\[1\\]\\.P\" \\(struct field\\): \"xs\\[1\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 41\\); re-check for nil before dereferencing"
}

func mapAliasClobber() {
	m1 := map[string]*T{"a": {P: &T{}}}
	m2 := m1
	m2["a"], m1["a"].P = &T{}, &T{}
	_ = m1["a"].P.X // want "unguarded use of path \"m1\\[\\\\\"a\\\\\"\\]\\.P\" \\(struct field\\): no nil check on \"m1\\[\\\\\"a\\\\\"\\]\\.P\" dominates this use; check for nil before dereferencing"
}

func structPtrAliasSubClobber() {
	a := &Outer{Sub: &Sub{P: &T{}}}
	b := a
	b.Sub, a.Sub.P = &Sub{}, &T{}
	_ = a.Sub.P.X // want "possibly unguarded use of path \"a\\.Sub\\.P\" \\(struct field\\): \"a\\.Sub\\.P\" may be nil before dereference \\(possible aliasing write at line 55\\); re-check for nil before dereferencing"
}

func reboundFieldAliasNotSeeded() {
	a := &T{}
	s := &Holder{B: a}
	s.B, a.P = &T{}, &T{}
	_ = s.B.P.X // want "possibly unguarded use of path \"s\\.B\\.P\" \\(struct field\\): \"s\\.B\\.P\" may be nil before dereference \\(possible aliasing write at line 62\\); re-check for nil before dereferencing"
}

func reboundSliceElemAliasNotSeeded() {
	xs := []*T{{}}
	a := xs[0]
	xs[0], a.P = &T{}, &T{}
	_ = xs[0].P.X // want "possibly unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): \"xs\\[0\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 69\\); re-check for nil before dereferencing"
}

func starTargetClobberedBySliceAlias() {
	xs := []*Sub{{P: &T{}}}
	ys := xs
	ys[0], *xs[0] = &Sub{}, Sub{P: &T{}}
	_ = xs[0].P.X // want "unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): no nil check on \"xs\\[0\\]\\.P\" dominates this use; check for nil before dereferencing"
}

func speculativeExternalSliceAliasClobber(xs, ys []*T) {
	if len(xs) > 1 && len(ys) > 0 && xs[1] != nil {
		ys[0], xs[1].P = &T{}, &T{}
		_ = xs[1].P.X // want "unguarded use of path \"xs\\[1\\]\\.P\" \\(struct field\\): no nil check on \"xs\\[1\\]\\.P\" dominates this use; check for nil before dereferencing"
	}
}

func sliceAliasMutatingArrayMapKey() {
	var k ArrKey
	s := k.Arr[:]
	m := map[ArrKey]*T{}
	s[0], m[k] = 1, &T{}
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 91\\); re-check for nil before dereferencing"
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
	_ = ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 15\\); re-check for nil before dereferencing"
}

func copyBeforeElemNil() {
	xs := []*T{{}}
	var ys []*T
	ys, xs[0] = xs, nil
	_ = ys[0].X // want "unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): no nil check on \"ys\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func elemNilBeforeReslice() {
	xs := []*T{{}}
	var ys []*T
	xs[0], ys = nil, xs[:]
	_ = ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 29\\); re-check for nil before dereferencing"
}

func aliasElemNilBeforeCopy() {
	xs := []*T{{}}
	zs := xs
	var ys []*T
	zs[0], ys = nil, xs
	_ = ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 37\\); re-check for nil before dereferencing"
}

func mapElemNilBeforeCopy() {
	m := map[int]*T{0: &T{}}
	var m2 map[int]*T
	m[0], m2 = nil, m
	_ = m2[0].X // want "possibly unguarded use of path \"m2\\[0\\]\" \\(explicit nil\\): \"m2\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 44\\); re-check for nil before dereferencing"
}

func mapElemNilBeforeCopyRange() {
	m := map[int]*T{0: &T{}}
	var m2 map[int]*T
	m[0], m2 = nil, m
	for _, v := range m2 {
		_ = v.X // want "unguarded use of pointer \"v\" \\(range element\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func mapCopyBeforeElemNilRange() {
	m := map[int]*T{0: &T{}}
	var m2 map[int]*T
	m2, m[0] = m, nil
	for _, v := range m2 {
		_ = v.X // want "possibly unguarded use of pointer \"v\" \\(explicit nil\\): \"v\" may be nil before dereference \\(possible aliasing write at line 60\\); re-check for nil before dereferencing"
	}
}

func arrayElemNilBeforeAddrCopy() {
	arr := [1]*T{&T{}}
	var p *[1]*T
	arr[0], p = nil, &arr
	_ = p[0].X // want "possibly unguarded use of path \"p\\[0\\]\" \\(explicit nil\\): \"p\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 69\\); re-check for nil before dereferencing"
}

func arrayElemNilBeforeSliceCopy() {
	arr := [1]*T{&T{}}
	var ys []*T
	arr[0], ys = nil, arr[:]
	_ = ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 76\\); re-check for nil before dereferencing"
}

func structFieldNilBeforePtrCopy() {
	a := &T{P: &T{}}
	var b *T
	a.P, b = nil, a
	_ = b.P.X // want "possibly unguarded use of path \"b\\.P\" \\(explicit nil\\): \"b\\.P\" may be nil before dereference \\(possible aliasing write at line 83\\); re-check for nil before dereferencing"
}

func elemNilBeforeAppendCopy() {
	xs := make([]*T, 1, 2)
	xs[0] = &T{}
	var ys []*T
	xs[0], ys = nil, append(xs, &T{})
	_ = ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 91\\); re-check for nil before dereferencing"
}

func elemNilBeforeStructLitField() {
	xs := []*T{{}}
	var b *Box
	xs[0], b = nil, &Box{Items: xs}
	_ = b.Items[0].X // want "unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): no nil check on \"b\\.Items\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func siblingNonFreshAppendClobbersCopy() {
	xs := []*T{{}}
	var zs, ys []*T
	zs, ys = append(xs[:0], nil), xs
	_ = zs
	_ = ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible mutating call at line 105\\); re-check for nil before dereferencing"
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
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 18\\); re-check for nil before dereferencing"
}

func incDecStructFieldViaPtr() {
	var k K
	pk := &k
	m := map[K]*T{}
	m[k] = &T{}
	pk.ID++
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 27\\); re-check for nil before dereferencing"
}

func incDecIndirectFieldPtr() {
	var k K
	m := map[K]*T{}
	m[k] = &T{}
	pk := &k.ID
	(*pk)++
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 36\\); re-check for nil before dereferencing"
}

func addAssignIndirectAndAliasedMapKey() {
	var k1 K
	m1 := map[K]*T{}
	m1[k1] = &T{}
	pk1 := &k1.ID
	*pk1 += 1
	_ = m1[k1].X // want "possibly unguarded use of path \"m1\\[k1\\]\" \\(map lookup\\): \"m1\\[k1\\]\" may be nil before dereference \\(possible aliasing write at line 45\\); re-check for nil before dereferencing"

	var k2 K
	pk2 := &k2
	m2 := map[K]*T{}
	m2[k2] = &T{}
	pk2.ID += 1
	_ = m2[k2].X // want "possibly unguarded use of path \"m2\\[k2\\]\" \\(map lookup\\): \"m2\\[k2\\]\" may be nil before dereference \\(possible aliasing write at line 52\\); re-check for nil before dereferencing"

	var k3 ArrK
	m3 := map[ArrK]*T{}
	m3[k3] = &T{}
	s := k3.Arr[:]
	s[0] += 1
	_ = m3[k3].X // want "unguarded use of path \"m3\\[k3\\]\" \\(map lookup\\): no nil check on \"m3\\[k3\\]\" dominates this use; check for nil before dereferencing"
}

func incDecAliasedPtrSelectorKey(r1, r2 *Req) {
	if r1 == nil || r2 == nil {
		return
	}
	m := map[int]*T{}
	m[r1.ID] = &T{}
	r2.ID++
	_ = m[r1.ID].X // want "possibly unguarded use of path \"m\\[r1\\.ID\\]\" \\(map lookup\\): \"m\\[r1\\.ID\\]\" may be nil before dereference \\(possible aliasing write at line 69\\); re-check for nil before dereferencing"
}

func incDecIndirectScalarKey() {
	i := 0
	pi := &i
	m := map[int]*T{}
	m[i] = &T{}
	(*pi)++
	_ = m[i].X // want "possibly unguarded use of path \"m\\[i\\]\" \\(map lookup\\): \"m\\[i\\]\" may be nil before dereference \\(possible aliasing write at line 78\\); re-check for nil before dereferencing"
}

func incDecArrayKeySubsliceAndNonStable(i int) {
	var k1 ArrK
	m1 := map[ArrK]*T{}
	m1[k1] = &T{}
	s := k1.Arr[:]
	s[0]++
	_ = m1[k1].X // want "unguarded use of path \"m1\\[k1\\]\" \\(map lookup\\): no nil check on \"m1\\[k1\\]\" dominates this use; check for nil before dereferencing"

	var k2 ArrK
	m2 := map[ArrK]*T{}
	m2[k2] = &T{}
	k2.Arr[i+1]++
	_ = m2[k2].X // want "unguarded use of path \"m2\\[k2\\]\" \\(map lookup\\): no nil check on \"m2\\[k2\\]\" dominates this use; check for nil before dereferencing"
}

func indirectFieldWrite() {
	var k K
	m := map[K]*T{}
	m[k] = &T{}
	pk := &k.ID
	*pk = 1
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 102\\); re-check for nil before dereferencing"
}

func indirectWholeStructWrite() {
	var k K
	m := map[K]*T{}
	m[k] = &T{}
	pk := &k
	*pk = K{ID: 1}
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 111\\); re-check for nil before dereferencing"
}

func indirectNestedStructFieldWrite() {
	var k Outer
	m := map[Outer]*T{}
	m[k] = &T{}
	ps := &k.Sub
	ps.ID = 2
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 120\\); re-check for nil before dereferencing"
}

func indirectSelectorKeyFieldWrite() {
	var h Holder
	m := map[K]*T{}
	m[h.Key] = &T{}
	pk := &h.Key.ID
	*pk = 1
	_ = m[h.Key].X // want "possibly unguarded use of path \"m\\[h\\.Key\\]\" \\(map lookup\\): \"m\\[h\\.Key\\]\" may be nil before dereference \\(possible aliasing write at line 129\\); re-check for nil before dereferencing"
}

func indirectArrayElemWrite() {
	var k ArrK
	m := map[ArrK]*T{}
	m[k] = &T{}
	p := &k.Arr[0]
	*p = 1
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 138\\); re-check for nil before dereferencing"
}

func closureStructKeyNonNilPtrFieldWrite() {
	var k PtrK
	m := map[PtrK]*T{}
	m[k] = &T{}
	change := func() { k.P = new(int) }
	change()
	_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible mutating call at line 147\\); re-check for nil before dereferencing"
}

func closureStructKeyIncDecAndArray() {
	var k1 K
	m1 := map[K]*T{}
	m1[k1] = &T{}
	c1 := func() { k1.ID++ }
	c1()
	_ = m1[k1].X // want "possibly unguarded use of path \"m1\\[k1\\]\" \\(map lookup\\): \"m1\\[k1\\]\" may be nil before dereference \\(possible mutating call at line 156\\); re-check for nil before dereferencing"

	var k2 ArrK
	m2 := map[ArrK]*T{}
	m2[k2] = &T{}
	c2 := func() { k2.Arr[0] = 1 }
	c2()
	_ = m2[k2].X // want "unguarded use of path \"m2\\[k2\\]\" \\(map lookup\\): no nil check on \"m2\\[k2\\]\" dominates this use; check for nil before dereferencing"

	var k3 ArrK
	m3 := map[ArrK]*T{}
	m3[k3] = &T{}
	c3 := func() { clear(k3.Arr[:]) }
	c3()
	_ = m3[k3].X // want "unguarded use of path \"m3\\[k3\\]\" \\(map lookup\\): no nil check on \"m3\\[k3\\]\" dominates this use; check for nil before dereferencing"
}

func closureIndirectFieldPtrWrite() {
	var k1 K
	m1 := map[K]*T{}
	m1[k1] = &T{}
	pk := &k1.ID
	c1 := func() { *pk = 1 }
	c1()
	_ = m1[k1].X // want "possibly unguarded use of path \"m1\\[k1\\]\" \\(map lookup\\): \"m1\\[k1\\]\" may be nil before dereference \\(possible mutating call at line 180\\); re-check for nil before dereferencing"

	var k2 K
	m2 := map[K]*T{}
	m2[k2] = &T{}
	c2 := func() { p := &k2.ID; *p = 1 }
	c2()
	_ = m2[k2].X // want "possibly unguarded use of path \"m2\\[k2\\]\" \\(map lookup\\): \"m2\\[k2\\]\" may be nil before dereference \\(possible mutating call at line 187\\); re-check for nil before dereferencing"
}

func clearEmbeddedArrayField() {
	var k ArrK
	k.Arr[0] = 1
	m := map[ArrK]*T{}
	m[k] = &T{}
	clear(k.Arr[:])
	_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func copyEmbeddedArrayField(src []int) {
	var k ArrK
	k.Arr[0] = 1
	m := map[ArrK]*T{}
	m[k] = &T{}
	copy(k.Arr[:], src)
	_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func subsliceMutateEmbeddedArrayField(src []int) {
	var k1 ArrK
	k1.Arr[0] = 1
	m1 := map[ArrK]*T{}
	m1[k1] = &T{}
	s1 := k1.Arr[:]
	clear(s1)
	_ = m1[k1].X // want "unguarded use of path \"m1\\[k1\\]\" \\(map lookup\\): no nil check on \"m1\\[k1\\]\" dominates this use; check for nil before dereferencing"

	var k2 ArrK
	k2.Arr[0] = 1
	m2 := map[ArrK]*T{}
	m2[k2] = &T{}
	s2 := k2.Arr[:]
	copy(s2, src)
	_ = m2[k2].X // want "unguarded use of path \"m2\\[k2\\]\" \\(map lookup\\): no nil check on \"m2\\[k2\\]\" dominates this use; check for nil before dereferencing"

	var k3 ArrK
	k3.Arr[0] = 1
	m3 := map[ArrK]*T{}
	m3[k3] = &T{}
	s3 := k3.Arr[:]
	s3[0] = 2
	_ = m3[k3].X // want "unguarded use of path \"m3\\[k3\\]\" \\(map lookup\\): no nil check on \"m3\\[k3\\]\" dominates this use; check for nil before dereferencing"
}

func nonStableIndexWriteEmbeddedArrayField(i int) {
	var k ArrK
	m := map[ArrK]*T{}
	m[k] = &T{}
	k.Arr[i+1] = 2
	_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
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
	_ = b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be modified by closure at line 20; re-check for nil before dereferencing"
}

func paramAliasSliceFieldReplacedInClosure(a, b *T) {
	if a == nil || b == nil {
		return
	}
	b.Items = []*T{{}}
	reset := func() { a.Items = []*T{nil} }
	reset()
	_ = b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be modified by closure at line 30; re-check for nil before dereferencing"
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
	_ = b.Sub.Items[0].X // want "possibly unguarded use of path \"b\\.Sub\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Sub\\.Items\\[0\\]\" may be modified by closure at line 40; re-check for nil before dereferencing"
}

func aliasParentSubReplacedInClosure() {
	a := &Outer{Sub: &Sub{Items: []*T{{}}}}
	b := a
	reset := func() { a.Sub = &Sub{Items: []*T{nil}} }
	reset()
	_ = b.Sub.Items[0].X // want "possibly unguarded use of path \"b\\.Sub\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Sub\\.Items\\[0\\]\" may be modified by closure at line 50; re-check for nil before dereferencing"
}

func aliasMapFieldReplacedInClosure() {
	a := &T{M: map[int]*T{0: &T{}}}
	b := a
	reset := func() { a.M = map[int]*T{0: nil} }
	reset()
	_ = b.M[0].X // want "possibly unguarded use of path \"b\\.M\\[0\\]\" \\(map lookup\\): \"b\\.M\\[0\\]\" may be modified by closure at line 58; re-check for nil before dereferencing"
}

func aliasMapFieldReplacedInClosureRange() {
	a := &T{M: map[int]*T{0: &T{}}}
	b := a
	reset := func() { a.M = map[int]*T{0: nil} }
	reset()
	for _, v := range b.M {
		_ = v.X // want "possibly unguarded use of pointer \"v\" \\(call result\\): \"v\" may be nil \\(elements of \"b\\.M\" may be written by closure at line 66\\); check for nil before dereferencing"
	}
}

func aliasWholeStructReplacedInClosure() {
	a := &T{Items: []*T{{}}}
	b := a
	reset := func() { *a = T{Items: []*T{nil}} }
	reset()
	_ = b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be modified by closure at line 76; re-check for nil before dereferencing"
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
		_ = t.X // want "unguarded use of pointer \"t\" \\(range element\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func invokedIIFEInInlineAppendStillCaught() {
	var p *Task
	for _, t := range append([]*Task{}, p, func() *Task { p = &Task{}; return &Task{} }()) {
		_ = t.X // want "unguarded use of pointer \"t\" \\(range element\\): no nil check dominates this use; check for nil before dereferencing"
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
	return xs[0].P.X // want "unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): no nil check on \"xs\\[0\\]\\.P\" dominates this use; check for nil before dereferencing"
}

func baselineCopy() int {
	xs := []*T{{}}
	var ys []*T
	xs[0], ys = nil, xs
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 32\\); re-check for nil before dereferencing"
}

func baselineKey() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	k.ID++
	return m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 40\\); re-check for nil before dereferencing"
}

func baselineIndirect() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	p := &k.ID
	*p = 1
	return m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 49\\); re-check for nil before dereferencing"
}

func baselineClosureKey() int {
	k := Key{}
	m := map[Key]*T{}
	m[k] = &T{}
	f := func() { k.ID++ }
	f()
	return m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible mutating call at line 58\\); re-check for nil before dereferencing"
}

func baselineClear() int {
	k := Key{A: [1]int{1}}
	m := map[Key]*T{}
	m[k] = &T{}
	clear(k.A[:])
	return m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func baselineClosure() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() { a.Items = []*T{nil} }
	f()
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be modified by closure at line 73; re-check for nil before dereferencing"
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
	return m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func badKeyArrayPtrClear() int {
	k := [1]int{1}
	p := &k
	m := map[[1]int]*T{}
	m[k] = &T{}
	clear(p[:])
	return m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func badKeyFieldPtrClear() int {
	k := Key{A: [1]int{1}}
	p := &k.A
	m := map[Key]*T{}
	m[k] = &T{}
	clear(p[:])
	return m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func badKeyFieldRepeat() int {
	k := Double{}
	p := &k.Second
	m := map[Double]*T{}
	m[k] = &T{}
	bump := &p.ID
	*bump = 1
	return m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible aliasing write at line 213\\); re-check for nil before dereferencing"
}

func badKeyArrayPtrClosure() int {
	k := [1]int{}
	p := &k
	m := map[[1]int]*T{}
	m[k] = &T{}
	f := func() { p[0]++ }
	f()
	return m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func badKeyArrayCompound() int {
	k := [1]int{}
	m := map[[1]int]*T{}
	m[k] = &T{}
	k[0]++
	return m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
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
	return m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\): no nil check on \"m\\[k\\]\" dominates this use; check for nil before dereferencing"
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
	return m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be modified by closure at line 255; re-check for nil before dereferencing"
}

func badClosureFieldLocal() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() {
		c := a
		c.Items = []*T{nil}
	}
	f()
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be modified by closure at line 266; re-check for nil before dereferencing"
}

func badClosureFieldStar() int {
	a := &T{Items: []*T{{}}}
	b := a
	p := &a.Items
	f := func() { *p = []*T{nil} }
	f()
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be nil before dereference \\(possible mutating call at line 275\\); re-check for nil before dereferencing"
}

func badClosureLocalStar() int {
	a := &T{Items: []*T{{}}}
	b := a
	f := func() {
		p := &a.Items
		*p = []*T{nil}
	}
	f()
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be nil before dereference \\(possible mutating call at line 286\\); re-check for nil before dereferencing"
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
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be modified by closure at line 298; re-check for nil before dereferencing"
}

func badClosureArrayAlias() int {
	a := []T{{}}
	a[0].Items = []*T{{}}
	b := a
	f := func() { a[0].Items = []*T{nil} }
	f()
	return b[0].Items[0].X // want "possibly unguarded use of path \"b\\[0\\]\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\[0\\]\\.Items\\[0\\]\" may be modified by closure at line 306; re-check for nil before dereferencing"
}

func badAliasPtrElem() int {
	xs := []*T{{P: &T{}}}
	ys := &xs[0]
	*ys, xs[0].P = &T{}, &T{}
	return xs[0].P.X // want "possibly unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): \"xs\\[0\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 314\\); re-check for nil before dereferencing"
}

func badAliasReslice() int {
	xs := []*T{{P: &T{}}}
	xs[:][0], xs[0].P = &T{}, &T{}
	return xs[0].P.X // want "unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): no nil check on \"xs\\[0\\]\\.P\" dominates this use; check for nil before dereferencing"
}

func badAliasMapConv() int {
	xs := map[int]*T{0: {P: &T{}}}
	M(xs)[0], xs[0].P = &T{}, &T{}
	return xs[0].P.X // want "unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): no nil check on \"xs\\[0\\]\\.P\" dominates this use; check for nil before dereferencing"
}

func badAliasFieldPtr() int {
	xs := []*T{{P: &T{}}}
	ys := &xs
	(*ys)[0], xs[0].P = &T{}, &T{}
	return xs[0].P.X // want "possibly unguarded use of path \"xs\\[0\\]\\.P\" \\(struct field\\): \"xs\\[0\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 333\\); re-check for nil before dereferencing"
}

func badCopyDeref() int {
	xs := []*T{{}}
	p := &xs
	var ys []*T
	(*p)[0], ys = nil, xs
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 341\\); re-check for nil before dereferencing"
}

func badCopyAppendSibling() int {
	xs := []*T{{}}
	var ys, zs []*T
	zs, ys = append(xs[:0], nil), xs
	_ = zs
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible mutating call at line 348\\); re-check for nil before dereferencing"
}

func badCopyAppendSiblingPath() int {
	xs := []*T{{P: &T{}}}
	var ys, zs []*T
	zs, ys = append(xs[:0], &T{}), xs
	_ = zs
	return ys[0].P.X // want "unguarded use of path \"ys\\[0\\]\\.P\" \\(struct field\\): no nil check on \"ys\\[0\\]\\.P\" dominates this use; check for nil before dereferencing"
}

func badCopyAppendWrapped() int {
	xs := []*T{{}}
	var ys, zs []*T
	zs, ys = S(append(xs[:0], nil)), xs
	_ = zs
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible mutating call at line 364\\); re-check for nil before dereferencing"
}

func badCopyAppendReordered() int {
	xs := []*T{{}}
	var ys, zs []*T
	ys, zs = xs, append(xs[:0], nil)
	_ = zs
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible mutating call at line 372\\); re-check for nil before dereferencing"
}

func badCopyPtrSubpath() int {
	xs := []*T{{P: &T{}}}
	var ys []*T
	xs[0].P, ys = nil, xs
	return ys[0].P.X // want "possibly unguarded use of path \"ys\\[0\\]\\.P\" \\(explicit nil\\): \"ys\\[0\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 380\\); re-check for nil before dereferencing"
}

func badCopyStructField() int {
	a := T{Items: []*T{{}}}
	var b T
	a.Items[0], b = nil, a
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(explicit nil\\): \"b\\.Items\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 387\\); re-check for nil before dereferencing"
}

func badCopyStructHeader() int {
	a := &T{Items: []*T{{}}}
	var b *T
	a.Items, b = []*T{nil}, a
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 394\\); re-check for nil before dereferencing"
}

func badCopyStructAlias() int {
	a := &T{Items: []*T{{}}}
	alias := a
	var b *T
	alias.Items[0], b = nil, a
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(explicit nil\\): \"b\\.Items\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 402\\); re-check for nil before dereferencing"
}

func badCopyPtrArray() int {
	xs := [1]*T{{}}
	p := &xs
	var ys *[1]*T
	p[0], ys = nil, &xs
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 410\\); re-check for nil before dereferencing"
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
	_ = xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(explicit nil\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 35\\); re-check for nil before dereferencing"

	xs2 := []*T{{}}
	p2 := &xs2
	var ys2 []*T
	ys2, (*p2)[0] = xs2, nil
	_ = ys2[0].X // want "possibly unguarded use of path \"ys2\\[0\\]\" \\(explicit nil\\): \"ys2\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 41\\); re-check for nil before dereferencing"

	m := map[int]*T{0: {P: &T{}}}
	pm := &m
	(*pm)[0], m[0].P = &T{}, &T{} // nolint:nilguard
	_ = m[0].P.X                  // want "possibly unguarded use of path \"m\\[0\\]\\.P\" \\(struct field\\): \"m\\[0\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 46\\); re-check for nil before dereferencing"

	m2 := map[int]*T{0: {}}
	pm2 := &m2
	M(*pm2)[0] = nil // nolint:nilguard
	_ = m2[0].X      // want "possibly unguarded use of path \"m2\\[0\\]\" \\(explicit nil\\): \"m2\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 51\\); re-check for nil before dereferencing"

	xs3 := []*T{{P: &T{}}}
	p3 := &xs3
	S(*p3)[:][0], xs3[0].P = &T{}, &T{}
	_ = xs3[0].P.X // want "possibly unguarded use of path \"xs3\\[0\\]\\.P\" \\(struct field\\): \"xs3\\[0\\]\\.P\" may be nil before dereference \\(possible aliasing write at line 56\\); re-check for nil before dereferencing"

	k := [1]int{}
	pk := &k
	mk := map[[1]int]*T{}
	mk[k] = &T{}
	(*pk)[0]++
	return mk[k].X // want "unguarded use of path \"mk\\[k\\]\" \\(map lookup\\): no nil check on \"mk\\[k\\]\" dominates this use; check for nil before dereferencing"
}

func wrappedNestedAndDerefAppendMultiAssign() int {
	xs1 := []*T{{}}
	var ys1, zs1 []*T
	zs1, ys1 = append(append(xs1[:0], nil), &T{}), xs1
	_ = zs1
	_ = ys1[0].X // want "possibly unguarded use of path \"ys1\\[0\\]\" \\(explicit nil\\): \"ys1\\[0\\]\" may be nil before dereference \\(possible mutating call at line 70\\); re-check for nil before dereferencing"

	xs2 := []*T{{}}
	var ys2, zs2 []*T
	zs2, ys2 = S(append(xs2[:0], nil))[:1], xs2
	_ = zs2
	_ = ys2[0].X // want "possibly unguarded use of path \"ys2\\[0\\]\" \\(explicit nil\\): \"ys2\\[0\\]\" may be nil before dereference \\(possible mutating call at line 76\\); re-check for nil before dereferencing"

	xs3 := []*T{{}}
	p3 := &xs3
	var ys3, zs3 []*T
	zs3, ys3 = append((*p3)[:0], nil), xs3
	_ = zs3
	_ = ys3[0].X // want "possibly unguarded use of path \"ys3\\[0\\]\" \\(explicit nil\\): \"ys3\\[0\\]\" may be nil before dereference \\(possible mutating call at line 83\\); re-check for nil before dereferencing"

	xs4 := []*T{{}}
	xs4[0], xs4 = nil, append(xs4, &T{})
	return xs4[0].X // want "possibly unguarded use of path \"xs4\\[0\\]\" \\(explicit nil\\): \"xs4\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 88\\); re-check for nil before dereferencing"
}

func closureLocalStructElemAndDerefWrites(src []int, list []*T, anyVal any, i int) int {
	a1 := &T{Items: []*T{{}}}
	b1 := a1
	f1 := func() {
		c := a1
		*c = T{Items: []*T{nil}}
	}
	f1()
	_ = b1.Items[0].X // want "possibly unguarded use of path \"b1\\.Items\\[0\\]\" \\(element of slice/array\\): \"b1\\.Items\\[0\\]\" may be nil before dereference \\(possible mutating call at line 99\\); re-check for nil before dereferencing"

	xs1 := []*T{{}}
	p1 := &xs1[0]
	f2 := func() { *p1 = nil }
	f2()
	_ = xs1[0].X // want "possibly unguarded use of path \"xs1\\[0\\]\" \\(element of slice/array\\): \"xs1\\[0\\]\" may be nil before dereference \\(possible mutating call at line 105\\); re-check for nil before dereferencing"

	xs2 := []*T{{}}
	f3 := func() {
		s := xs2
		takePtr(&s[0])
	}
	f3()
	_ = xs2[0].X // want "possibly unguarded use of path \"xs2\\[0\\]\" \\(call result\\): \"xs2\\[0\\]\" may be nil \\(elements of \"xs2\" may be written by closure at line 113\\); check for nil before dereferencing"

	m1 := map[int]*T{0: {}}
	f4 := func() {
		m2 := m1
		m2[0] = nil
	}
	f4()
	_ = m1[0].X // want "possibly unguarded use of path \"m1\\[0\\]\" \\(map lookup\\): \"m1\\[0\\]\" may be nil \\(elements of \"m1\" may be written by closure at line 121\\); check for nil before dereferencing"

	m2 := map[int]*T{0: {}}
	f5 := func() {
		m3 := m2
		delete(m3, 0)
	}
	f5()
	_ = m2[0].X // want "possibly unguarded use of path \"m2\\[0\\]\" \\(map lookup\\): \"m2\\[0\\]\" may be nil \\(elements of \"m2\" may be written by closure at line 129\\); check for nil before dereferencing"

	m3 := map[int]*T{0: {}}
	f6 := func() {
		m4 := m3
		clear(m4)
	}
	f6()
	_ = m3[0].X // want "possibly unguarded use of path \"m3\\[0\\]\" \\(map lookup\\): \"m3\\[0\\]\" may be nil \\(elements of \"m3\" may be written by closure at line 137\\); check for nil before dereferencing"

	k1 := Key{A: [2]int{1, 2}}
	mk1 := map[Key]*T{}
	mk1[k1] = &T{}
	f7 := func() {
		s := k1.A[:]
		clear(s)
	}
	f7()
	_ = mk1[k1].X // want "unguarded use of path \"mk1\\[k1\\]\" \\(map lookup\\): no nil check on \"mk1\\[k1\\]\" dominates this use; check for nil before dereferencing"

	k2 := Key{A: [2]int{1, 2}}
	mk2 := map[Key]*T{}
	mk2[k2] = &T{}
	f8 := func() {
		s := k2.A[:]
		copy(s, src)
	}
	f8()
	_ = mk2[k2].X // want "unguarded use of path \"mk2\\[k2\\]\" \\(map lookup\\): no nil check on \"mk2\\[k2\\]\" dominates this use; check for nil before dereferencing"

	xs3 := []*T{{}}
	f9 := func() {
		s := xs3
		_ = append(s[:0], nil)
	}
	f9()
	_ = xs3[0].X // want "possibly unguarded use of path \"xs3\\[0\\]\" \\(call result\\): \"xs3\\[0\\]\" may be nil \\(elements of \"xs3\" may be written by closure at line 165\\); check for nil before dereferencing"

	xs4 := []*T{{}}
	p4 := &xs4
	f10 := func() { (*p4)[0] = nil }
	f10()
	_ = xs4[0].X // want "possibly unguarded use of path \"xs4\\[0\\]\" \\(call result\\): \"xs4\\[0\\]\" may be nil \\(elements of \"xs4\" may be written by closure at line 171\\); check for nil before dereferencing"

	xs5 := []*T{{P: &T{}}}
	p5 := &xs5
	f11 := func() {
		(*p5)[0].P = nil // nolint:nilguard
	}
	f11()
	_ = xs5[0].P.X // want "possibly unguarded use of path \"xs5\\[0\\]\\.P\" \\(struct field\\): \"xs5\\[0\\]\\.P\" may be modified by closure at line 179; re-check for nil before dereferencing"

	m4 := map[int]*T{0: {}}
	pm4 := &m4
	f12 := func() {
		(*pm4)[0] = nil // nolint:nilguard
	}
	f12()
	_ = m4[0].X // want "possibly unguarded use of path \"m4\\[0\\]\" \\(map lookup\\): \"m4\\[0\\]\" may be nil \\(elements of \"m4\" may be written by closure at line 187\\); check for nil before dereferencing"

	xs6 := []*T{{}}
	p6 := &xs6
	f13 := func() { clear(*p6) }
	f13()
	_ = xs6[0].X // want "possibly unguarded use of path \"xs6\\[0\\]\" \\(call result\\): \"xs6\\[0\\]\" may be nil \\(elements of \"xs6\" may be written by closure at line 193\\); check for nil before dereferencing"

	xs7 := []*T{{}}
	p7 := &xs7
	f14 := func() { copy(*p7, []*T{nil}) }
	f14()
	_ = xs7[0].X // want "possibly unguarded use of path \"xs7\\[0\\]\" \\(call result\\): \"xs7\\[0\\]\" may be nil \\(elements of \"xs7\" may be written by closure at line 199\\); check for nil before dereferencing"

	m5 := map[int]*T{0: {}}
	pm5 := &m5
	f15 := func() { delete(*pm5, 0) }
	f15()
	_ = m5[0].X // want "possibly unguarded use of path \"m5\\[0\\]\" \\(map lookup\\): \"m5\\[0\\]\" may be nil \\(elements of \"m5\" may be written by closure at line 205\\); check for nil before dereferencing"

	xs8 := []*T{{}}
	p8 := &xs8
	f16 := func() { _ = append((*p8)[:0], nil) }
	f16()
	_ = xs8[0].X // want "possibly unguarded use of path \"xs8\\[0\\]\" \\(call result\\): \"xs8\\[0\\]\" may be nil \\(elements of \"xs8\" may be written by closure at line 211\\); check for nil before dereferencing"

	a2 := &T{Items: []*T{{}}}
	b2 := a2
	f17 := func() {
		var c = a2
		c.Items = []*T{nil}
	}
	f17()
	_ = b2.Items[0].X // want "possibly unguarded use of path \"b2\\.Items\\[0\\]\" \\(element of slice/array\\): \"b2\\.Items\\[0\\]\" may be modified by closure at line 220; re-check for nil before dereferencing"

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
	_ = b3.Items[0].X // want "possibly unguarded use of path \"b3\\.Items\\[0\\]\" \\(element of slice/array\\): \"b3\\.Items\\[0\\]\" may be modified by closure at line 232; re-check for nil before dereferencing"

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
	_ = b4.Items[0].X // want "possibly unguarded use of path \"b4\\.Items\\[0\\]\" \\(element of slice/array\\): \"b4\\.Items\\[0\\]\" may be modified by closure at line 245; re-check for nil before dereferencing"

	a5 := &T{Items: []*T{{}}}
	b5 := a5
	pItems := &a5.Items
	*pItems = []*T{nil}
	_ = b5.Items[0].X // want "possibly unguarded use of path \"b5\\.Items\\[0\\]\" \\(element of slice/array\\): \"b5\\.Items\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 251\\); re-check for nil before dereferencing"

	a6 := &T{P: &T{P: &T{}}}
	b6 := a6
	pP := &a6.P
	f20 := func() { *pP = &T{} }
	f20()
	_ = b6.P.P.X // want "possibly unguarded use of path \"b6\\.P\\.P\" \\(struct field\\): \"b6\\.P\\.P\" may be nil before dereference \\(possible mutating call at line 258\\); re-check for nil before dereferencing"

	arr := []T{{Items: []*T{{}}}}
	arrAlias := arr
	f21 := func() {
		s := arr
		s[i+1].Items = []*T{nil}
	}
	f21()
	return arrAlias[0].Items[0].X // want "possibly unguarded use of path \"arrAlias\\[0\\]\\.Items\\[0\\]\" \\(element of slice/array\\): \"arrAlias\\[0\\]\\.Items\\[0\\]\" may be modified by closure at line 267; re-check for nil before dereferencing"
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
	_ = ys2[0].X // want "possibly unguarded use of path \"ys2\\[0\\]\" \\(explicit nil\\): \"ys2\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 286\\); re-check for nil before dereferencing"

	arr := [1]*T{{}}
	var pa *[1]*T
	arr, pa = [1]*T{nil}, &arr
	_ = pa[0].X // want "unguarded use of path \"pa\\[0\\]\" \\(element of slice/array\\): no nil check on \"pa\\[0\\]\" dominates this use; check for nil before dereferencing"

	xs3 := []*T{{}}
	p3 := &xs3
	var ys3 []*T
	*p3, ys3 = []*T{nil}, xs3
	return ys3[0].X // want "unguarded use of path \"ys3\\[0\\]\" \\(element of slice/array\\): no nil check on \"ys3\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func mapKeyMethodAndNonStableAddr(i int) int {
	k1 := Key{}
	m1 := map[Key]*T{}
	m1[k1] = &T{}
	k1.Bump()
	_ = m1[k1].X // want "possibly unguarded use of path \"m1\\[k1\\]\" \\(map lookup\\): \"m1\\[k1\\]\" may be modified by closure at line 305; re-check for nil before dereferencing"

	h1 := Holder{}
	mh1 := map[Key]*T{}
	mh1[h1.Key] = &T{}
	h1.Key.Bump()
	_ = mh1[h1.Key].X // want "possibly unguarded use of path \"mh1\\[h1\\.Key\\]\" \\(map lookup\\): \"mh1\\[h1\\.Key\\]\" may be nil before dereference \\(possible mutating call at line 311\\); re-check for nil before dereferencing"

	k2 := Key{}
	m2 := map[Key]*T{}
	m2[k2] = &T{}
	pa := &k2.A[i+1]
	*pa = 1
	return m2[k2].X // want "possibly unguarded use of path \"m2\\[k2\\]\" \\(map lookup\\): \"m2\\[k2\\]\" may be nil before dereference \\(possible aliasing write at line 318\\); re-check for nil before dereferencing"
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
		_ = v.X // want "unguarded use of pointer \"v\" \\(range element\\): no nil check dominates this use; check for nil before dereferencing"
	}

	var q2 *T
	for _, v := range []*T{q2, {X: <-ch + mutateInt()}} {
		_ = v.X // want "unguarded use of pointer \"v\" \\(range element\\): no nil check dominates this use; check for nil before dereferencing"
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
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 13\\); re-check for nil before dereferencing"
}
func badStarWrapped() int {
	xs := []*T{{}}
	p := &xs
	_ = S(append((*p)[:0], nil))
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 19\\); re-check for nil before dereferencing"
}
func badStarWrappedSibling() int {
	xs := []*T{{}}
	p := &xs
	var ys []*T
	_, ys = S(append((*p)[:0], nil)), xs
	_ = ys
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 26\\); re-check for nil before dereferencing"
}
func badStarWrappedCopy() int {
	xs := []*T{{}}
	p := &xs
	var ys []*T
	_, ys = S(append((*p)[:0], nil)), xs
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible mutating call at line 34\\); re-check for nil before dereferencing"
}
func badStarClear() int {
	xs := []*T{{}}
	p := &xs
	clear(*p)
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible mutating call at line 40\\); re-check for nil before dereferencing"
}
func badStarCopy() int {
	xs := []*T{{}}
	p := &xs
	copy(*p, []*T{nil})
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(explicit nil\\): \"xs\\[0\\]\" may be nil before dereference \\(possible mutating call at line 46\\); re-check for nil before dereferencing"
}
func badStarMap() int {
	m := map[int]*T{0: {}}
	p := &m
	delete(*p, 0)
	return m[0].X // want "possibly unguarded use of path \"m\\[0\\]\" \\(map lookup\\): \"m\\[0\\]\" may be nil before dereference \\(possible mutating call at line 52\\); re-check for nil before dereferencing"
}
func badStarWrappedElement() int {
	xs := []*T{{}}
	zs := [][]*T{{}}
	p := &zs
	(*p)[0] = S(append(xs[:0], nil))
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 59\\); re-check for nil before dereferencing"
}
func badWrappedNested() int {
	xs := []*T{{}}
	_ = append([]*T{}, S(append(xs[:0], nil))...)
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 64\\); re-check for nil before dereferencing"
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
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be nil before dereference \\(possible mutating call at line 75\\); re-check for nil before dereferencing"
}
func badClosureParam() int {
	xs := []*T{{}}
	f := func(s []*T) { s[0] = nil }
	f(xs)
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(call result\\): \"xs\\[0\\]\" may be nil \\(elements of \"xs\" may be written by closure at line 81\\); check for nil before dereferencing"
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
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be nil before dereference \\(possible mutating call at line 92\\); re-check for nil before dereferencing"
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
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be modified by closure at line 103; re-check for nil before dereferencing"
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
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 186\\); re-check for nil before dereferencing"
}
func badNestedElement() int {
	a := []T{{Items: []*T{{}}}}
	p := &a[0]
	f := func() { *p = T{Items: []*T{nil}} }
	f()
	return a[0].Items[0].X // want "possibly unguarded use of path \"a\\[0\\]\\.Items\\[0\\]\" \\(element of slice/array\\): \"a\\[0\\]\\.Items\\[0\\]\" may be modified by closure at line 192; re-check for nil before dereferencing"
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
	return m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(map lookup\\): \"m\\[k\\]\" may be nil before dereference \\(possible mutating call at line 204\\); re-check for nil before dereferencing"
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
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible mutating call at line 216\\); re-check for nil before dereferencing"
}
func badWrappedIndirectLHS() int {
	xs := []*T{{}}
	var output []*T
	p := &output
	*p = S(append(xs[:0], nil))
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 223\\); re-check for nil before dereferencing"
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
	return a.Items[0].X // want "possibly unguarded use of path \"a\\.Items\\[0\\]\" \\(call result\\): \"a\\.Items\\[0\\]\" may be nil \\(elements of \"a\\.Items\" may be written by closure at line 273\\); check for nil before dereferencing"
}
func badCopyAppendDeref() int {
	xs := []*T{{}}
	p := &xs
	ys := xs
	_ = S(append((*p)[:0], nil))
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(element of slice/array\\): \"ys\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 280\\); re-check for nil before dereferencing"
}
func badWrappedNewCall() int {
	xs := []*T{{}}
	p := &xs
	_ = len(S(append((*p)[:0], nil)))
	return xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 286\\); re-check for nil before dereferencing"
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
	return b.Items[0].X // want "possibly unguarded use of path \"b\\.Items\\[0\\]\" \\(element of slice/array\\): \"b\\.Items\\[0\\]\" may be modified by closure at line 297; re-check for nil before dereferencing"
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
	return xs[1].X // want "possibly unguarded use of path \"xs\\[1\\]\" \\(explicit nil\\): \"xs\\[1\\]\" may be nil before dereference \\(possible aliasing write at line 28\\); re-check for nil before dereferencing"
}

func badStarShiftedMultiAssign() int {
	xs := []*T{{}, {}}
	sub := xs[1:]
	p := &sub
	var ys []*T
	(*p)[0], ys = nil, xs
	return ys[1].X // want "possibly unguarded use of path \"ys\\[1\\]\" \\(explicit nil\\): \"ys\\[1\\]\" may be nil before dereference \\(possible aliasing write at line 37\\); re-check for nil before dereferencing"
}

func badStarShiftedResliceLHS() int {
	xs := []*T{{}, {}}
	p := &xs
	var ys []*T
	(*p)[1:][0], ys = nil, xs
	return ys[1].X // want "possibly unguarded use of path \"ys\\[1\\]\" \\(explicit nil\\): \"ys\\[1\\]\" may be nil before dereference \\(possible aliasing write at line 45\\); re-check for nil before dereferencing"
}

func badStarEscapedPtrShift() int {
	xs := []*T{{}, {}}
	p := &xs
	shiftSlice(p)
	(*p)[0] = nil
	return xs[1].X // want "possibly unguarded use of path \"xs\\[1\\]\" \\(explicit nil\\): \"xs\\[1\\]\" may be nil before dereference \\(possible aliasing write at line 53\\); re-check for nil before dereferencing"
}

func badStarMayAliasMustNotProveNonNil() int {
	xs := []*T{nil}
	other := []*T{nil}
	p := &other
	var ys []*T
	(*p)[0], ys = &T{}, xs
	return ys[0].X // want "unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): no nil check on \"ys\\[0\\]\" dominates this use; check for nil before dereferencing"
}

func badStarClearMap() int {
	m := map[int]*T{0: {}}
	p := &m
	clear(*p)
	return m[0].X // want "possibly unguarded use of path \"m\\[0\\]\" \\(map lookup\\): \"m\\[0\\]\" may be nil before dereference \\(possible mutating call at line 69\\); re-check for nil before dereferencing"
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
	return ys[0].X // want "possibly unguarded use of path \"ys\\[0\\]\" \\(explicit nil\\): \"ys\\[0\\]\" may be nil before dereference \\(possible mutating call at line 84\\); re-check for nil before dereferencing"
}

func badAppendInIfCondAndPhased() int {
	xs := []*T{{}}
	if len(S(append(xs[:0], nil))) > 0 {
		_ = xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 90\\); re-check for nil before dereferencing"
	}
	xs2 := []*T{{}}
	_ = nop() + len(S(append(xs2[:0], nil)))
	return xs2[0].X // want "possibly unguarded use of path \"xs2\\[0\\]\" \\(element of slice/array\\): \"xs2\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 94\\); re-check for nil before dereferencing"
}

func badAppendInLoop() int {
	xs := []*T{{}}
	for range 2 {
		_ = xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 102\\); re-check for nil before dereferencing"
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
	return a.Items[0].X // want "possibly unguarded use of path \"a\\.Items\\[0\\]\" \\(element of slice/array\\): \"a\\.Items\\[0\\]\" may be modified by closure at line 132; re-check for nil before dereferencing"
}

func badClosureNestedVariants() int {
	xs := []*T{{}}
	f1 := func() {
		s := xs
		h := func() { s[0] = nil }
		h()
	}
	f1()
	_ = xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(call result\\): \"xs\\[0\\]\" may be nil \\(elements of \"xs\" may be written by closure at line 143\\); check for nil before dereferencing"

	a2 := &T{Items: []*T{{}}}
	b2 := a2
	f2 := func() {
		c := a2
		h := func() { *c = T{Items: []*T{nil}} }
		h()
	}
	f2()
	_ = b2.Items[0].X // want "possibly unguarded use of path \"b2\\.Items\\[0\\]\" \\(element of slice/array\\): \"b2\\.Items\\[0\\]\" may be nil before dereference \\(possible mutating call at line 153\\); re-check for nil before dereferencing"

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
	_ = b3.Items[0].X // want "possibly unguarded use of path \"b3\\.Items\\[0\\]\" \\(element of slice/array\\): \"b3\\.Items\\[0\\]\" may be modified by closure at line 166; re-check for nil before dereferencing"

	a4 := &T{Items: []*T{{}}}
	b4 := a4
	f4 := func() func() {
		c := a4
		return func() { c.Items = []*T{nil} }
	}
	g4 := f4()
	g4()
	_ = b4.Items[0].X // want "possibly unguarded use of path \"b4\\.Items\\[0\\]\" \\(element of slice/array\\): \"b4\\.Items\\[0\\]\" may be modified by closure at line 176; re-check for nil before dereferencing"

	a5 := &T{Items: []*T{{}}}
	f5 := func() {
		c := &a5
		(*c).Items = []*T{nil} // nolint:nilguard
	}
	f5()
	_ = a5.Items[0].X // want "possibly unguarded use of path \"a5\\.Items\\[0\\]\" \\(element of slice/array\\): \"a5\\.Items\\[0\\]\" may be modified by closure at line 184; re-check for nil before dereferencing"

	a6 := &T{Items: []*T{{}}}
	p6 := &a6
	(*p6).Items = []*T{nil} // nolint:nilguard
	return a6.Items[0].X    // want "possibly unguarded use of path \"a6\\.Items\\[0\\]\" \\(element of slice/array\\): \"a6\\.Items\\[0\\]\" may be nil before dereference \\(possible aliasing write at line 189\\); re-check for nil before dereferencing"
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

// TestAstraPR18OriginPolicyFixes verifies fixes for Codex Astra findings 2, 4,
// 6, 7, 9, and 10 on PR #18 (findings 1, 3, 5, 8 are covered in pkg_summary_test.go).
func TestAstraPR18OriginPolicyFixes(t *testing.T) {
	t.Run("Finding2_MultiReturnClobberedAndOverlappingLHS", func(t *testing.T) {
		files := map[string]string{
			"multiclub/p.go": `package multiclub

type S struct {
	X    int
	Next *S
}

type Inner struct {
	P *S
}

type Outer struct {
	A, B   Inner
	PA, PB *Inner
}

func nextPair() (int, *S)         { return 1, &S{X: 1} }
func pairFirstNonNil() (*S, *S)   { return &S{X: 1}, nil }
func pairSecondNonNil() (*S, *S)  { return nil, &S{X: 2} }
func pairBothNonNil() (*S, *S)    { return &S{X: 1}, &S{X: 2} }
func pairPtrPrefix() (*S, *S)     { return &S{X: 1}, nil }
func pairSlicePrefix() (*S, []*S) { return &S{X: 1}, nil }

func TestMultiReturnClobber(xs, extA, extB []*S, i, j int, a, b *S, o *Outer) {
	// Repro 1: i, xs[i] = nextPair() writes old xs[i], NOT new xs[i].
	i, xs[i] = nextPair()
	_ = xs[i].X // want "unguarded use of path \"xs\\[i\\]\""

	// Repro 2: p, p = pairFirstNonNil() overwrites slot 0 with nullable slot 1.
	var p *S
	p, p = pairFirstNonNil()
	_ = p.X // want "unguarded use of pointer \"p\""

	// Duplicate parallel assignment p, p = &S{}, nil.
	var pPar *S
	pPar, pPar = &S{X: 1}, nil
	_ = pPar.X // want "unguarded use of pointer \"pPar\" \\(explicit nil\\)"

	// Overlapping constant index xs[0], xs[0] = pairFirstNonNil().
	xs[0], xs[0] = pairFirstNonNil()
	_ = xs[0].X // want "unguarded use of path \"xs\\[0\\]\""

	// May-alias variable indices xs[i], xs[j] = pairFirstNonNil().
	xs[i], xs[j] = pairFirstNonNil()
	_ = xs[i].X // want "unguarded use of path \"xs\\[i\\]\""

	// Prefix clobber: a.Next, a = pairPtrPrefix().
	if a != nil {
		a.Next, a = pairPtrPrefix()
		if a != nil {
			_ = a.Next.X // want "unguarded use of path \"a\\.Next\""
		}
	}

	// Container prefix clobber: xs[0], xs = pairSlicePrefix().
	xs[0], xs = pairSlicePrefix()
	_ = xs[0].X // want "unguarded use of path \"xs\\[0\\]\""

	// Indirect *pp overwrite of address-taken p: p, *pp = pairFirstNonNil().
	var pAddr *S
	pp := &pAddr
	pAddr, *pp = pairFirstNonNil()
	_ = pAddr.X // want "unguarded use of pointer \"pAddr\""

	// May-alias field overwrite: a.Next, b.Next = pairFirstNonNil().
	if a != nil && b != nil {
		a.Next, b.Next = pairFirstNonNil()
		_ = a.Next.X // want "unguarded use of path \"a\\.Next\""
	}

	// Shared backing storage: slice alias ys := xs -> xs[0], ys[0] = pairFirstNonNil().
	s1 := []*S{nil}
	s2 := s1
	s1[0], s2[0] = pairFirstNonNil()
	_ = s1[0].X // want "unguarded use of path \"s1\\[0\\]\""

	// Shared backing storage: full reslice ys := xs[:] -> xs[0], ys[0] = pairFirstNonNil().
	r1 := []*S{nil}
	r2 := r1[:]
	r1[0], r2[0] = pairFirstNonNil()
	_ = r1[0].X // want "unguarded use of path \"r1\\[0\\]\""

	// Shared backing storage: offset-shifted reslice ys := xs[1:] -> xs[1], ys[0] = pairFirstNonNil().
	sh1 := []*S{nil, nil}
	sh2 := sh1[1:]
	sh1[1], sh2[0] = pairFirstNonNil()
	_ = sh1[1].X // want "unguarded use of path \"sh1\\[1\\]\""

	// Shared backing storage: inline subslice later LHS -> xs[1], xs[1:][0] = pairFirstNonNil().
	sh3 := []*S{nil, nil}
	sh3[1], sh3[1:][0] = pairFirstNonNil()
	_ = sh3[1].X // want "unguarded use of path \"sh3\\[1\\]\""

	// Shared backing storage: map alias m2 := m1 -> m1[0], m2[0] = pairFirstNonNil().
	m1 := map[int]*S{}
	m2 := m1
	m1[0], m2[0] = pairFirstNonNil()
	_ = m1[0].X // want "unguarded use of path \"m1\\[0\\]\""

	// Speculative external slice alias: extA[1], extB[0] = pairFirstNonNil().
	extA[1], extB[0] = pairFirstNonNil()
	_ = extA[1].X // want "unguarded use of path \"extA\\[1\\]\""

	// Pointer fields t.PA.P, t.PB.P CAN alias -> conservatively invalidated.
	var tPtr Outer
	tPtr.PA = &Inner{}
	tPtr.PB = &Inner{}
	tPtr.PA.P, tPtr.PB.P = pairFirstNonNil()
	_ = tPtr.PA.P.X // want "possibly unguarded use of path \"tPtr\\.PA\\.P\""

	// Positive controls: last slot non-nil, disjoint value fields, distinct
	// constant indices on exact same header alias, or independent local containers.
	var pOK *S
	pOK, pOK = pairSecondNonNil()
	_ = pOK.X

	xs[0], xs[1] = pairBothNonNil()
	_ = xs[0].X
	_ = xs[1].X

	// Distinct value fields t.A.P and t.B.P cannot alias (Item 3).
	var tVal Outer
	tVal.A.P, tVal.B.P = pairFirstNonNil()
	_ = tVal.A.P.X

	var tSeq Outer
	tSeq.A.P = &S{X: 1}
	tSeq.B.P = nil
	_ = tSeq.A.P.X

	if o != nil {
		o.A.P, o.B.P = pairFirstNonNil()
		_ = o.A.P.X
	}

	// Distinct constant indices on exact same header alias & distinct map keys.
	d1 := []*S{nil, nil}
	d2 := d1
	d1[0], d2[1] = pairFirstNonNil()
	_ = d1[0].X

	dm1 := map[int]*S{}
	dm2 := dm1
	dm1[0], dm2[1] = pairFirstNonNil()
	_ = dm1[0].X

	ind1 := []*S{nil}
	ind2 := []*S{nil}
	ind1[0], ind2[0] = pairFirstNonNil()
	_ = ind1[0].X
}
`,
		}
		runFlowPackageBothModes(t, files, "multiclub")
	})

	t.Run("Finding4_DefaultSubsetOfStrictAndCategories", func(t *testing.T) {
		files := map[string]string{
			"subsetstrict/p.go": `package subsetstrict

type Inner struct{ X int }
type S struct {
	X    int
	Next *S
	M    map[string]*Inner
}
type Holder struct{ M map[int]*Inner }
type EmbedOuter struct{ *Inner }

var GlobalHolder = &Holder{}

func maybeS() *S    { return nil }
func getBox() *S    { return nil }
func mutateS(_ **S) {}

// Repro 1: postReportNonNil on unexported param must propagate to q := p identically in default and strict.
func postReportPropagates(p *S) {
	_ = p.X // want "unguarded use of pointer \"p\""
	q := p
	_ = q.X
	if q == nil {
		return
	}
}

// Repro 2a: selector chain on unexported param with post-use check on field.
func selectorChainPostUse(p *S) {
	_ = p.Next.X // want "unguarded use of pointer \"p\""
	if p.Next == nil {
		return
	}
}

// Repro 2b: selector chain on unexported param with map lookup suffix.
func selectorChainMapSuffix(p *S, k string) {
	_ = p.M[k].X // want "unguarded use of pointer \"p\""
}

// Repro 2c: embedded pointer selector chain with post-use check on embedded step.
func embeddedSelectorChain(e *EmbedOuter) {
	_ = e.X // want "unguarded use of pointer \"e\""
	if e.Inner == nil {
		return
	}
}

// Repro 2d: non-stable call chain followed by map write.
func nonStableChainMapWrite() {
	getBox().M["k"] = &Inner{} // want "unguarded use of pointer \"getBox\\(\\)\""
}

// Separate statements: once p is postReportNonNil, BOTH modes report NG004 on p.Next.
func separateStmtPostUse(p *S) {
	_ = p.X      // want "unguarded use of pointer \"p\""
	_ = p.Next.X // want "unguarded use of path \"p\\.Next\".*occurs after this use"
	if p.Next == nil {
		return
	}
}

// Exported param with invalidated prior check via mutating call must report NG004 in BOTH modes.
func ExportedInvalidatedCheck(p *S) {
	if p == nil {
		return
	}
	mutateS(&p)
	_ = p.X // want "possibly unguarded use of pointer \"p\" \\(exported parameter\\): prior nil check"
}

// Exported param overwritten by default-trusted call after check: NG004 in strict, silent in default (subset).
func ExportedOverwrittenByCall(p *S) {
	if p == nil {
		return
	}
	p = maybeS()
	_ = p.X // want "unguarded use of pointer \"p\" \\(call result\\): prior nil check"
}

// Item 4: Default-only trusted outer pointer followed by map lookup/write on the same chain
// must NOT emit NG002/NG003 in default when -strict emits NG001 on the outer pointer.
func commaOkMapChain(holders map[int]*Holder) {
	if p, ok := holders[0]; ok {
		_ = p.M[1].X // want "unguarded use of pointer \"p\""
	}
}

func commaOkMapViaLitContainerChain(holders map[int]*Holder) {
	if p, ok := holders[0]; ok {
		m := map[int]*Holder{0: p}
		if q, ok2 := m[0]; ok2 {
			_ = q.M[1].X // want "unguarded use of pointer \"q\""
		}
	}
}

func commaOkMapWriteChain(holders map[int]*Holder) {
	if p, ok := holders[0]; ok {
		p.M[1] = &Inner{} // want "unguarded use of pointer \"p\""
	}
}

func commaOkSeparateStmts(holders map[int]*Holder) {
	if p, ok := holders[0]; ok {
		_ = p.M      // want "unguarded use of pointer \"p\""
		_ = p.M[1].X // want "unguarded use of path \"p\\.M\\[1\\]\""
	}
}

func commaOkNegatedBoolChain(holders map[int]*Holder) {
	p, ok := holders[0]
	notOk := !ok
	if !notOk {
		_ = p.M[1].X // want "unguarded use of pointer \"p\""
	}
}

func commaOkTypeAssertChain(x any) {
	if p, ok := x.(*Holder); ok {
		_ = p.M[1].X // want "unguarded use of pointer \"p\""
	}
}

func typeSwitchChain(x any) {
	switch p := x.(type) {
	case *Holder:
		_ = p.M[1].X // want "unguarded use of pointer \"p\""
	}
}

func exportedPkgVarChain() {
	_ = GlobalHolder.M[1].X // want "unguarded use of pointer \"GlobalHolder\""
}

func rangeMapKeyChain(holders map[int]*Holder) {
	for k := range holders {
		p := holders[k]
		_ = p.M[1].X // want "unguarded use of pointer \"p\""
	}
	for k := range holders {
		_ = holders[k].M[1].X // want "unguarded use of path \"holders\\[k\\]\""
	}
}

func commaOkFieldMapVariants(p *Holder) {
	if v, ok := p.M[1]; ok { // want "unguarded use of pointer \"p\""
		_ = v
		_ = p.M[1].X // want "unguarded use of path \"p\\.M\\[1\\]\""
	}
}

func commaOkFieldMapBlank(p *Holder) {
	if _, ok := p.M[1]; ok { // want "unguarded use of pointer \"p\""
		_ = p.M[1].X // want "unguarded use of path \"p\\.M\\[1\\]\""
	}
}

func commaOkFieldMapAndNotNil(p *Holder) {
	if v, ok := p.M[1]; ok && v != nil { // want "unguarded use of pointer \"p\""
		_ = p.M[1].X
	}
}
`,
		}
		dir := writeTestFiles(t, files)
		res := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), "subsetstrict")
		assertWantCategories(t, res[0], files)
		defSnaps := assertDefaultSubsetOfStrict(t, res[0].Pass, res[0].Diagnostics)
		// Default mode should report ONLY separateStmtPostUse's p.Next (NG004),
		// ExportedInvalidatedCheck's p (NG004), and commaOkSeparateStmts's p.M[1] (NG002).
		if len(defSnaps) != 3 {
			t.Fatalf("default mode reported %d diagnostics, want 3: %+v", len(defSnaps), defSnaps)
		}
		var ng004, ng002 int
		for _, s := range defSnaps {
			switch s.category {
			case CategoryIncompleteGuard:
				ng004++
			case CategoryUnguardedPath:
				ng002++
			default:
				t.Errorf("unexpected default diag category %+v", s)
			}
		}
		if ng004 != 2 || ng002 != 1 {
			t.Errorf("default categories: got %d NG004 and %d NG002, want 2 NG004 and 1 NG002: %+v", ng004, ng002, defSnaps)
		}
	})

	t.Run("DefaultOnlyTrustedTransferParity", func(t *testing.T) {
		files := map[string]string{
			"dotparity/p.go": `package dotparity

import "errors"

type Inner struct{ X int }
type Holder struct{ M map[int]*Inner }
type ErrHolder struct {
	M map[int]*Inner
	H *Holder
}

func (e *ErrHolder) Error() string { return "err" }

type Wrap struct{ H *Holder }

// 1a. Failed errors.As(err, &p) direct branch restores defaultOnlyTrusted after comma-ok.
func errorsAsFailedRestoreCommaOk(holders map[int]*ErrHolder, err error) {
	p, ok := holders[0]
	if !ok {
		return
	}
	if !errors.As(err, &p) {
		_ = p.M[1].X // want "unguarded use of pointer \"p\""
	}
}

// 1b. Failed errors.As(err, &p) via stored bool restores defaultOnlyTrusted after comma-ok.
func errorsAsStoredBoolRestoreCommaOk(holders map[int]*ErrHolder, err error) {
	p, ok := holders[0]
	if !ok {
		return
	}
	matched := errors.As(err, &p)
	if !matched {
		_ = p.M[1].X // want "unguarded use of pointer \"p\""
	}
}

// 1c. Failed errors.As(err, &p) restores defaultOnlyTrusted on strict sub-path p.H.
func errorsAsSubPathRestoreCommaOk(holders map[int]*Holder, err error) {
	p := &ErrHolder{}
	h, ok := holders[0]
	if !ok {
		return
	}
	p.H = h
	matched := errors.As(err, &p)
	if !matched {
		p.H.M[1] = &Inner{} // want "unguarded use of path \"p\\.H\""
	}
}

// 2. Keyed map range (for k, v := range m) preserves defaultOnlyTrusted on v.
func rangeKeyedMapValueChain(holders map[int]*Holder) {
	for k, v := range holders {
		_ = k
		_ = v.M[1].X // want "unguarded use of pointer \"v\""
	}
	for k, v := range holders {
		_ = k
		v.M[1] = &Inner{} // want "unguarded use of pointer \"v\""
	}
}

// 3a. Deferred read of named result unconditionally returned from comma-ok preserves defaultOnlyTrusted.
func deferNamedResultUncondCommaOk(holders map[int]*Holder) (p *Holder) {
	defer func() {
		_ = p.M[1].X // want "unguarded use of pointer \"p\""
	}()
	v, ok := holders[0]
	if !ok {
		return &Holder{}
	}
	return v
}

// 3b. Deferred read of named result unlocked under err == nil preserves defaultOnlyTrusted.
func deferNamedResultErrNilCommaOk(holders map[int]*Holder) (p *Holder, err error) {
	defer func() {
		if err == nil {
			_ = p.M[1].X // want "unguarded use of pointer \"p\""
		}
	}()
	v, ok := holders[0]
	if !ok {
		return nil, errors.New("miss")
	}
	return v, nil
}

// 3c. Deferred read of named result unlocked under err != nil preserves defaultOnlyTrusted.
func deferNamedResultErrNotNilCommaOk(holders map[int]*Holder) (p *Holder, err error) {
	defer func() {
		if err != nil {
			_ = p.M[1].X // want "unguarded use of pointer \"p\""
		}
	}()
	v, ok := holders[0]
	if !ok {
		return nil, nil
	}
	return v, errors.New("fail")
}

// 4. Multi-assign linked sub-path sync preserves defaultOnlyTrusted.
func multiAssignSyncedSubPathCommaOk(holders map[int]*Holder) {
	if v, ok := holders[0]; ok {
		a := &Wrap{}
		var b *Wrap
		b, a.H = a, v
		b.H.M[1] = &Inner{} // want "unguarded use of path \"b\\.H\""
	}
}
`,
		}
		dir := writeTestFiles(t, files)
		res := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), "dotparity")
		assertWantCategories(t, res[0], files)
		defSnaps := assertDefaultSubsetOfStrict(t, res[0].Pass, res[0].Diagnostics)
		if len(defSnaps) != 0 {
			t.Fatalf("default mode reported %d diagnostics on unexported default-only transfer parity cases, want 0: %+v", len(defSnaps), defSnaps)
		}
	})

	t.Run("Finding6_HttpRequestValueNotTrusted", func(t *testing.T) {
		files := map[string]string{
			"httpval/p.go": `package httpval

import "net/http"

type WrapVal struct{ http.Request }
type WrapPtr struct{ *http.Request }
type ReqPtrAlias = *http.Request
type ReqValAlias = http.Request

func ExportedValueReq(r http.Request) {
	_ = r.URL.Host // want "unguarded use of path \"r\\.URL\" \\(field of exported parameter \"r\"\\)"
}

func ExportedValueReqAlias(r ReqValAlias) {
	_ = r.URL.Host // want "unguarded use of path \"r\\.URL\" \\(field of exported parameter \"r\"\\)"
}

func ExportedEmbeddedValueReq(w WrapVal) {
	_ = w.URL.Host // want "unguarded use of path \"w\\.URL\" \\(field of exported parameter \"w\"\\)"
}

// Positive controls: *http.Request, alias, and embedded *http.Request stay trusted.
func ExportedPtrReq(r *http.Request, a ReqPtrAlias, w WrapPtr) {
	_ = r.URL.Host
	_ = a.URL.Host
	_ = w.URL.Host
}
`,
		}
		dir := writeTestFiles(t, files)
		for _, strict := range []bool{false, true} {
			mode := "default"
			if strict {
				mode = "strict"
			}
			t.Run(mode, func(t *testing.T) {
				res := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "httpval")
				if len(res[0].Diagnostics) != 3 {
					t.Fatalf("%s: got %d diagnostics, want 3: %+v", mode, len(res[0].Diagnostics), res[0].Diagnostics)
				}
			})
		}

		// Unexported value http.Request: silent in default, flagged in strict.
		unexpFiles := map[string]string{
			"httpvalunexp/p.go": `package httpvalunexp

import "net/http"

func unexportedValueReq(r http.Request) {
	_ = r.URL.Host // want "unguarded use of path \"r\\.URL\""
}
`,
		}
		dirU := writeTestFiles(t, unexpFiles)
		strictRes := analysistest.Run(t, dirU, NewAnalyzer(Config{Strict: true}), "httpvalunexp")
		defSnaps := assertDefaultSubsetOfStrict(t, strictRes[0].Pass, strictRes[0].Diagnostics)
		if len(defSnaps) != 0 {
			t.Fatalf("default unexportedValueReq: got %d diagnostics, want 0: %+v", len(defSnaps), defSnaps)
		}
	})

	t.Run("Finding7_SortedFuncComparatorSideEffects", func(t *testing.T) {
		files := map[string]string{
			"sortedcmp/p.go": `package sortedcmp

import (
	"cmp"
	"maps"
	"slices"
	"strings"
)

type S struct{ X int }
type MapHolder struct{ M map[int]int }

var savedMapPtr *map[int]int

func saveMapPtr(mp *map[int]int) { savedMapPtr = mp }

func makeCmp() func(int, int) int { return cmp.Compare[int] }

func reset(mp *map[string]*S) func(string, string) int {
	if mp != nil {
		*mp = nil
	}
	return strings.Compare
}

func ResetParamMap(m map[string]*S) {
	for _, k := range slices.SortedFunc(maps.Keys(m), reset(&m)) {
		m[k] = &S{X: 1} // want "possibly unguarded write to map \"m\""
	}
}

func ResetInitializedLocal() {
	m := map[string]*S{"a": {X: 1}}
	for _, k := range slices.SortedFunc(maps.Keys(m), reset(&m)) {
		m[k] = &S{X: 2} // want "possibly unguarded write to map \"m\""
	}
}

func ResetViaIIFEComparator(m map[string]*S) {
	for _, k := range slices.SortedFunc(maps.Keys(m), func() func(string, string) int {
		m = nil
		return strings.Compare
	}()) {
		m[k] = &S{X: 3} // want "unguarded write to map \"m\" \\(explicit nil\\)"
	}
}

func ResetEscapedFieldWithFactory(h *MapHolder) {
	if h == nil {
		return
	}
	for _, k := range slices.SortedFunc(maps.Keys(h.M), makeCmp()) {
		h.M[k] = 3 // want "unguarded write to map \"h\\.M\""
	}
}

func ResetAddrTakenLocalWithFactory() {
	m := map[int]int{1: 2}
	saveMapPtr(&m)
	for _, k := range slices.SortedFunc(maps.Keys(m), makeCmp()) {
		m[k] = 3 // want "possibly unguarded write to map \"m\""
	}
}

// Positive controls (Item 6): pure comparator factory cannot mutate unescaped local/param map header.
func SafeLocalPureCmpFactory() {
	m := map[int]int{1: 2}
	for _, k := range slices.SortedFunc(maps.Keys(m), makeCmp()) {
		m[k] = 3
	}
}

func SafeParamPureCmpFactory(m map[int]int) {
	for _, k := range slices.SortedFunc(maps.Keys(m), makeCmp()) {
		m[k] = 3
	}
}

func SafeLocalPtrMapPureCmpFactory() {
	m := map[int]*S{1: {X: 1}}
	for _, k := range slices.SortedFunc(maps.Keys(m), makeCmp()) {
		m[k] = &S{X: 2}
	}
}
`,
		}
		runFlowPackageBothModes(t, files, "sortedcmp")
		// Verify ResetParamMap, ResetViaIIFEComparator, and ResetEscapedFieldWithFactory
		// also report in default mode, while pure comparator factory controls stay 0 in both modes!
		dir := writeTestFiles(t, files)
		res := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), "sortedcmp")
		defSnaps := assertDefaultSubsetOfStrict(t, res[0].Pass, res[0].Diagnostics)
		if len(defSnaps) != 3 {
			t.Fatalf("default sortedcmp: got %d diagnostics, want 3 (ResetParamMap + ResetViaIIFEComparator + ResetEscapedFieldWithFactory): %+v", len(defSnaps), defSnaps)
		}
	})

	t.Run("Finding9_DirectNonStableExportedContainerOrigin", func(t *testing.T) {
		bothFiles := map[string]string{
			"nonstableexp/p.go": `package nonstableexp

import "net/http"

type S struct{ X int }
type Req struct{ Items []*S }

func DirectSliceIndex(xs []*S, i int) {
	_ = xs[i+1].X // want "unguarded use of path \"xs\\[i\\+1\\]\" \\(element of exported slice parameter \"xs\"\\)"
}

func DirectArrayIndex(arr [4]*S, i int) {
	_ = arr[i+1].X // want "unguarded use of path \"arr\\[i\\+1\\]\" \\(element of exported array parameter \"arr\"\\)"
}

func DirectFieldSliceIndex(req *Req, i int) {
	if req == nil {
		return
	}
	_ = req.Items[i+1].X // want "unguarded use of path \"req\\.Items\\[i\\+1\\]\" \\(element of field of exported parameter \"req\"\\)"
}

func DirectResliceIndex(xs []*S, i int) {
	_ = xs[:2][i+1].X // want "unguarded use of path \"xs\\[:2\\]\\[i\\+1\\]\" \\(element of exported slice parameter \"xs\"\\)"
}

func DirectArrayPtrIndex(a *[2]*S, i int) {
	if a == nil {
		return
	}
	_ = a[i+1].X // want "unguarded use of path \"a\\[i\\+1\\]\" \\(element of exported array parameter \"a\"\\)"
}

func DirectArrayPtrCopy(a *[2]*S, i int) {
	if a == nil {
		return
	}
	e := a[i+1]
	_ = e.X // want "unguarded use of pointer \"e\" \\(element of exported array parameter \"a\"\\)"
}

func DirectArrayPtrConstIndex(a *[2]*S) {
	if a == nil {
		return
	}
	_ = a[0].X // want "unguarded use of path \"a\\[0\\]\" \\(element of exported array parameter \"a\"\\)"
}

// Trusted element type remains exempt in both modes.
func DirectTrustedSliceIndex(reqs []*http.Request, i int) {
	_ = reqs[i+1].Method
}
`,
		}
		dir := writeTestFiles(t, bothFiles)
		for _, strict := range []bool{false, true} {
			mode := "default"
			if strict {
				mode = "strict"
			}
			t.Run("exported/"+mode, func(t *testing.T) {
				res := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "nonstableexp")
				if len(res[0].Diagnostics) != 7 {
					t.Fatalf("%s: got %d diagnostics, want 7: %+v", mode, len(res[0].Diagnostics), res[0].Diagnostics)
				}
			})
		}

		// Unexported direct non-stable slice index: silent in default, flagged in strict.
		unexpFiles := map[string]string{
			"nonstableunexp/p.go": `package nonstableunexp

type S struct{ X int }

func unexportedDirectSliceIndex(xs []*S, i int) {
	_ = xs[i+1].X // want "unguarded use of path \"xs\\[i\\+1\\]\" \\(element of slice/array\\)"
}
`,
		}
		dirU := writeTestFiles(t, unexpFiles)
		strictRes := analysistest.Run(t, dirU, NewAnalyzer(Config{Strict: true}), "nonstableunexp")
		defSnaps := assertDefaultSubsetOfStrict(t, strictRes[0].Pass, strictRes[0].Diagnostics)
		if len(defSnaps) != 0 {
			t.Fatalf("default unexportedDirectSliceIndex: got %d diagnostics, want 0: %+v", len(defSnaps), defSnaps)
		}
	})

	t.Run("Finding10_NonStableEvidenceLineAndWording", func(t *testing.T) {
		files := map[string]string{
			"nonstablepos/p.go": `package nonstablepos

import "log"

type S struct{ X int }
type D4 struct{ E *S }
type D3 struct{ D *D4 }
type D2 struct{ C *D3 }
type D1 struct{ B *D2 }

func TestNonStableCitedLines(m map[int]*S, xs []*S, a *D1, pCheck *S, i int) {
	if m == nil || a == nil || a.B == nil || a.B.C == nil || a.B.C.D == nil {
		return
	}

	// 1. Direct map write on line 17, deref on line 18 -> must cite prior write at line 17.
	m[i+1] = &S{X: 1}
	_ = m[i+1].X // want "possibly unguarded use of non-stable map lookup \"m\\[i\\+1\\]\"; prior write at line 17 may not refer to the same entry"

	// 2. Map check on line 21, deref on line 24 -> must cite prior check at line 21.
	if m[i+2] == nil {
		log.Print("nil")
	}
	_ = m[i+2].X // want "possibly unguarded use of path \"m\\[i\\+2\\]\" \\(non-stable map lookup\\): prior check at line 21 does not guard this non-stable map lookup"

	// 3. Map write on line 27, copy on line 28, deref on line 29 -> must cite prior write at line 27 (NOT prior check / line 28).
	m[i+3] = &S{X: 2}
	vWrite := m[i+3]
	_ = vWrite.X // want "possibly unguarded use of pointer \"vWrite\" copied from non-stable map lookup \"m\\[i\\+3\\]\"; prior write at line 27 may not refer to the same entry"

	// 4. Map check on line 32, copy on line 33, deref on line 34 -> must cite prior check at line 32 (NOT line 33).
	if m[i+4] != nil {
		vCheck := m[i+4]
		_ = vCheck.X // want "possibly unguarded use of pointer \"vCheck\" copied from non-stable map lookup \"m\\[i\\+4\\]\"; prior check at line 32 may not guard this lookup"
	}

	// 5. Depth->3 check on line 38, copy on line 39, deref on line 40 -> must cite checked at line 38 (NOT line 39).
	if a.B.C.D.E != nil {
		vDeep := a.B.C.D.E
		_ = vDeep.X // want "possibly unguarded use of pointer \"vDeep\" copied from untracked depth->3 path \"a\\.B\\.C\\.D\\.E\"; nilguard does not track guards on paths deeper than depth 3 \\(checked at line 38\\)"
	}

	// 6. Non-stable slice write on line 44, direct deref on line 45 -> must cite prior write at line 44.
	xs[i+1] = &S{X: 3}
	_ = xs[i+1].X // want "possibly unguarded use of non-stable expression \"xs\\[i\\+1\\]\": prior write at line 44 may not refer to the same element"

	// 7. Non-stable slice write on line 48, copy on line 49, deref on line 50 -> must cite prior write at line 48.
	xs[i+2] = &S{X: 4}
	vSlice := xs[i+2]
	_ = vSlice.X // want "possibly unguarded use of pointer \"vSlice\" copied from non-stable expression \"xs\\[i\\+2\\]\"; prior write at line 48 may not refer to the same element"

	// 8. Proven non-nil local assigned to non-stable map entry on line 54 -> must cite prior write at line 54 (Item 5).
	vLocal := &S{X: 5}
	m[i+5] = vLocal
	_ = m[i+5].X // want "possibly unguarded use of non-stable map lookup \"m\\[i\\+5\\]\"; prior write at line 54 may not refer to the same entry"

	// 9. Proven non-nil local copied via non-stable map lookup on line 58 -> must cite prior write at line 58.
	m[i+6] = vLocal
	vCopied := m[i+6]
	_ = vCopied.X // want "possibly unguarded use of pointer \"vCopied\" copied from non-stable map lookup \"m\\[i\\+6\\]\"; prior write at line 58 may not refer to the same entry"

	// 10. Nil-checked param assigned to non-stable map entry on line 64 -> must cite prior write at line 64.
	if pCheck != nil {
		m[i+7] = pCheck
		_ = m[i+7].X // want "possibly unguarded use of non-stable map lookup \"m\\[i\\+7\\]\"; prior write at line 64 may not refer to the same entry"
	}

	// 11. Proven non-nil local assigned to non-stable slice entry on line 69 -> must cite prior write at line 69.
	xs[i+3] = vLocal
	_ = xs[i+3].X // want "possibly unguarded use of non-stable expression \"xs\\[i\\+3\\]\": prior write at line 69 may not refer to the same element"
}
`,
		}
		runFlowPackageBothModes(t, files, "nonstablepos")
	})
}
