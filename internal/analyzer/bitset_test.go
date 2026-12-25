package analyzer

import (
	"go/token"
	"go/types"
	"testing"
)

func TestPathTable(t *testing.T) {
	tbl := newPathTable()
	v1 := types.NewVar(token.NoPos, nil, "p", types.NewPointer(types.Typ[types.Int]))
	v2 := types.NewVar(token.NoPos, nil, "q", types.NewPointer(types.Typ[types.Int]))

	t.Run("intern and lookup root vars", func(t *testing.T) {
		if _, ok := tbl.lookupVar(v1); ok {
			t.Fatal("expected uninterned var lookup to fail")
		}
		id1 := tbl.internVar(v1)
		id1Again := tbl.internVar(v1)
		id2 := tbl.internVar(v2)

		if id1 != 0 || id1Again != 0 || id2 != 1 {
			t.Fatalf("unexpected ids: %d, %d, %d", id1, id1Again, id2)
		}
		gotID, ok := tbl.lookupVar(v2)
		if !ok || gotID != id2 {
			t.Fatalf("lookupVar(v2) = (%d, %v), want (%d, true)", gotID, ok, id2)
		}
		if tbl.objOf(id1) != v1 || tbl.objOf(id2) != v2 {
			t.Fatalf("objOf mismatch: got (%v, %v)", tbl.objOf(id1), tbl.objOf(id2))
		}
		if tbl.objOf(99) != nil {
			t.Fatalf("objOf(99) = %v, want nil", tbl.objOf(99))
		}
	})
}

func TestBitSetInlineAndOverflow(t *testing.T) {
	tests := []struct {
		name string
		ids  []pathID
	}{
		{name: "inline only", ids: []pathID{0, 1, 31, 63}},
		{name: "overflow single word", ids: []pathID{64, 65, 127}},
		{name: "mixed inline and multi-word overflow", ids: []pathID{0, 5, 63, 64, 128, 200}},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			var bs bitSet
			if !bs.isEmpty() {
				t.Fatal("zero bitSet should be empty")
			}
			for _, id := range tc.ids {
				bs.set(id)
			}
			if bs.isEmpty() {
				t.Fatal("populated bitSet should not be empty")
			}
			for _, id := range tc.ids {
				if !bs.has(id) {
					t.Errorf("expected bitSet to have %d", id)
				}
			}
			var gotIDs []pathID
			bs.forEach(func(id pathID) {
				gotIDs = append(gotIDs, id)
			})
			if len(gotIDs) != len(tc.ids) {
				t.Fatalf("forEach yielded %v, want %v", gotIDs, tc.ids)
			}
			for i, id := range tc.ids {
				if gotIDs[i] != id {
					t.Errorf("forEach[%d] = %d, want %d", i, gotIDs[i], id)
				}
			}
			if bs.has(999) {
				t.Error("expected bitSet not to have 999")
			}

			cloned := bs.clone()
			if !cloned.equal(bs) {
				t.Fatal("clone should equal original")
			}
			// Mutating clone must not affect original.
			cloned.clear(tc.ids[len(tc.ids)-1])
			if cloned.equal(bs) {
				t.Fatal("mutated clone should differ from original")
			}
			if !bs.has(tc.ids[len(tc.ids)-1]) {
				t.Fatal("mutating clone leaked into original")
			}

			// Clear all bits and verify canonical empty equality.
			for _, id := range tc.ids {
				bs.clear(id)
			}
			bs.clear(500) // clearing beyond allocated hi is a safe no-op
			if !bs.isEmpty() || !bs.equal(bitSet{}) {
				t.Fatalf("cleared bitSet should be canonically empty: %+v", bs)
			}
		})
	}
}

func TestBitSetSetOperations(t *testing.T) {
	var a, b bitSet
	a.set(1)
	a.set(64)
	a.set(130)

	b.set(1)
	b.set(70)
	b.set(130)
	b.set(250)

	t.Run("union", func(t *testing.T) {
		u := a.clone()
		u.union(b)
		for _, id := range []pathID{1, 64, 70, 130, 250} {
			if !u.has(id) {
				t.Errorf("union missing %d", id)
			}
		}
		// Union with inline-only RHS.
		var c bitSet
		c.set(2)
		u.union(c)
		if !u.has(2) {
			t.Error("union missing inline bit 2")
		}
	})

	t.Run("intersect", func(t *testing.T) {
		inter := a.clone()
		inter.intersect(b)
		var want bitSet
		want.set(1)
		want.set(130)
		if !inter.equal(want) {
			t.Errorf("intersect = %+v, want %+v", inter, want)
		}

		// Intersect with inline-only RHS trims hi cleanly.
		var inlineOnly bitSet
		inlineOnly.set(1)
		inter.intersect(inlineOnly)
		if !inter.equal(inlineOnly) {
			t.Errorf("intersect with inlineOnly = %+v, want %+v", inter, inlineOnly)
		}
	})

	t.Run("andNot", func(t *testing.T) {
		diff := a.clone()
		diff.andNot(b)
		var want bitSet
		want.set(64)
		if !diff.equal(want) {
			t.Errorf("andNot = %+v, want %+v", diff, want)
		}

		// Subtracting the remaining overflow bit trims hi to canonical empty.
		diff.andNot(want)
		if !diff.isEmpty() || !diff.equal(bitSet{}) {
			t.Errorf("andNot all bits should be empty, got %+v", diff)
		}
	})
}
