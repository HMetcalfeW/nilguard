package analyzer

import (
	"go/token"
	"go/types"
	"slices"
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
		if tbl.len() != 2 {
			t.Fatalf("len() = %d, want 2", tbl.len())
		}
		gotID, ok := tbl.lookupVar(v2)
		if !ok || gotID != id2 {
			t.Fatalf("lookupVar(v2) = (%d, %v), want (%d, true)", gotID, ok, id2)
		}
		if gotKey := tbl.key(id1); gotKey != rootPathKey(v1) {
			t.Fatalf("key(id1) = %+v, want %+v", gotKey, rootPathKey(v1))
		}
		if got := tbl.idsForRoot(v1); !slices.Equal(got, []pathID{id1}) {
			t.Fatalf("idsForRoot(v1) = %v, want [%d]", got, id1)
		}
	})

	t.Run("intern compound pathKey extensibility", func(t *testing.T) {
		f := types.NewField(token.NoPos, nil, "Next", types.NewPointer(types.Typ[types.Int]), false)
		compound := pathKey{
			root:  v1,
			depth: 1,
		}
		compound.segs[0] = pathSeg{kind: segField, obj: f, name: "Next"}

		cid := tbl.intern(compound)
		if got, ok := tbl.lookup(compound); !ok || got != cid {
			t.Fatalf("lookup(compound) = (%d, %v), want (%d, true)", got, ok, cid)
		}
		rootIDs := tbl.idsForRoot(v1)
		if len(rootIDs) != 2 || rootIDs[1] != cid {
			t.Fatalf("idsForRoot(v1) = %v, want 2 entries ending with %d", rootIDs, cid)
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
			if bs.has(999) {
				t.Error("expected bitSet not to have 999")
			}

			var collected []pathID
			bs.forEach(func(id pathID) {
				collected = append(collected, id)
			})
			if !slices.Equal(collected, tc.ids) {
				t.Errorf("forEach() = %v, want %v", collected, tc.ids)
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
		var got []pathID
		inter.forEach(func(id pathID) { got = append(got, id) })
		if !slices.Equal(got, []pathID{1, 130}) {
			t.Errorf("intersect = %v, want [1 130]", got)
		}

		// Intersect with inline-only RHS trims hi cleanly.
		var inlineOnly bitSet
		inlineOnly.set(1)
		inter.intersect(inlineOnly)
		if !inter.equal(inlineOnly) {
			t.Errorf("intersect with inlineOnly = %+v, want %+v", inter, inlineOnly)
		}
	})
}
