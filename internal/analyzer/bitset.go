package analyzer

import (
	"go/types"
	"math/bits"
	"slices"
)

// pathID is a dense integer identifier for an interned tracked pointer
// variable within a single function body.
type pathID uint32

// pathTable interns tracked variables within a function to dense pathIDs
// (0..N-1) and maps IDs back to their *types.Object.
type pathTable struct {
	byObj map[types.Object]pathID
	objs  []types.Object
}

func newPathTable() *pathTable {
	return &pathTable{
		byObj: make(map[types.Object]pathID),
	}
}

// internVar interns a root variable object and returns its pathID.
func (t *pathTable) internVar(obj types.Object) pathID {
	if id, ok := t.byObj[obj]; ok {
		return id
	}
	id := pathID(len(t.objs))
	t.objs = append(t.objs, obj)
	t.byObj[obj] = id
	return id
}

// lookupVar returns the pathID for a root variable object if interned.
func (t *pathTable) lookupVar(obj types.Object) (pathID, bool) {
	id, ok := t.byObj[obj]
	return id, ok
}

// objOf returns the types.Object for an interned pathID, or nil if out of range.
func (t *pathTable) objOf(id pathID) types.Object {
	if int(id) >= len(t.objs) {
		return nil
	}
	return t.objs[id]
}

// bitSet is a compact set of pathIDs using an inline uint64 fast path for
// IDs 0..63 and a lazily allocated overflow slice for IDs >= 64.
// Trailing zero words in hi are always trimmed so equal and isEmpty are exact.
type bitSet struct {
	lo uint64
	hi []uint64
}

func (b *bitSet) set(id pathID) {
	if id < 64 {
		b.lo |= 1 << id
		return
	}
	word := int(id/64) - 1
	if word >= len(b.hi) {
		grown := make([]uint64, word+1)
		copy(grown, b.hi)
		b.hi = grown
	}
	b.hi[word] |= 1 << (id % 64)
}

func (b *bitSet) clear(id pathID) {
	if id < 64 {
		b.lo &^= 1 << id
		return
	}
	word := int(id/64) - 1
	if word >= len(b.hi) {
		return
	}
	b.hi[word] &^= 1 << (id % 64)
	b.trim()
}

func (b bitSet) has(id pathID) bool {
	if id < 64 {
		return b.lo&(1<<id) != 0
	}
	word := int(id/64) - 1
	return word < len(b.hi) && b.hi[word]&(1<<(id%64)) != 0
}

func (b bitSet) isEmpty() bool {
	return b.lo == 0 && len(b.hi) == 0
}

func (b bitSet) clone() bitSet {
	if len(b.hi) == 0 {
		return bitSet{lo: b.lo}
	}
	hi := make([]uint64, len(b.hi))
	copy(hi, b.hi)
	return bitSet{lo: b.lo, hi: hi}
}

func (b *bitSet) union(other bitSet) {
	b.lo |= other.lo
	if len(other.hi) == 0 {
		return
	}
	if len(other.hi) > len(b.hi) {
		grown := make([]uint64, len(other.hi))
		copy(grown, b.hi)
		b.hi = grown
	}
	for i, w := range other.hi {
		b.hi[i] |= w
	}
	b.trim()
}

func (b *bitSet) intersect(other bitSet) {
	b.lo &= other.lo
	n := min(len(b.hi), len(other.hi))
	if n == 0 {
		b.hi = nil
		return
	}
	for i := range n {
		b.hi[i] &= other.hi[i]
	}
	b.hi = b.hi[:n]
	b.trim()
}

func (b *bitSet) andNot(other bitSet) {
	b.lo &^= other.lo
	n := min(len(b.hi), len(other.hi))
	for i := range n {
		b.hi[i] &^= other.hi[i]
	}
	b.trim()
}

func (b bitSet) equal(other bitSet) bool {
	return b.lo == other.lo && slices.Equal(b.hi, other.hi)
}

func (b bitSet) intersects(other bitSet) bool {
	if b.lo&other.lo != 0 {
		return true
	}
	n := min(len(b.hi), len(other.hi))
	for i := range n {
		if b.hi[i]&other.hi[i] != 0 {
			return true
		}
	}
	return false
}

func (b bitSet) forEach(fn func(pathID)) {
	for w := b.lo; w != 0; {
		tz := bits.TrailingZeros64(w)
		fn(pathID(tz))
		w &= w - 1
	}
	for i, w := range b.hi {
		base := pathID((i + 1) * 64)
		for w != 0 {
			tz := bits.TrailingZeros64(w)
			fn(base + pathID(tz))
			w &= w - 1
		}
	}
}

func (b *bitSet) trim() {
	n := len(b.hi)
	for n > 0 && b.hi[n-1] == 0 {
		n--
	}
	if n == 0 {
		b.hi = nil
		return
	}
	b.hi = b.hi[:n]
}
