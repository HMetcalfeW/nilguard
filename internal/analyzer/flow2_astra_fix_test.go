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
