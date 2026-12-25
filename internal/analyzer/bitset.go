package analyzer

import (
	"go/types"
	"math/bits"
	"slices"
)

// pathID is a dense integer identifier for an interned tracked pointer path
// within a single function body.
type pathID uint32

// pathSegKind identifies the kind of access step in a compound path.
// flow-1 tracks only root identifiers (depth == 0); flow-2 extends pathKey
// with field and index segments up to maxPathDepth without rewriting the
// fixpoint engine.
type pathSegKind uint8

const (
	segField pathSegKind = iota + 1
	segIndexConst
	segIndexVar
)

const maxPathDepth = 3

// pathSeg represents a single field or index step following a root object.
// obj holds the struct field *types.Var for segField or the index variable
// *types.Var for segIndexVar; name holds the field or constant-index label.
type pathSeg struct {
	kind pathSegKind
	obj  *types.Var
	name string
}

// pathKey uniquely identifies a tracked variable or compound path.
// All fields are comparable so pathKey can serve directly as a map key.
type pathKey struct {
	root  types.Object
	segs  [maxPathDepth]pathSeg
	depth uint8
}

// rootPathKey constructs the pathKey for a single variable root.
func rootPathKey(obj types.Object) pathKey {
	return pathKey{root: obj}
}

// pathTable interns tracked paths within a function to dense pathIDs (0..N-1).
type pathTable struct {
	byKey  map[pathKey]pathID
	keys   []pathKey
	byRoot map[types.Object][]pathID
}

func newPathTable() *pathTable {
	return &pathTable{
		byKey:  make(map[pathKey]pathID),
		byRoot: make(map[types.Object][]pathID),
	}
}

// intern returns the dense pathID for key, creating a new ID if unseen.
func (t *pathTable) intern(key pathKey) pathID {
	if id, ok := t.byKey[key]; ok {
		return id
	}
	id := pathID(len(t.keys))
	t.byKey[key] = id
	t.keys = append(t.keys, key)
	t.byRoot[key.root] = append(t.byRoot[key.root], id)
	return id
}

// internVar interns a root variable object and returns its pathID.
func (t *pathTable) internVar(obj types.Object) pathID {
	return t.intern(rootPathKey(obj))
}

// lookup returns the pathID for key if already interned.
func (t *pathTable) lookup(key pathKey) (pathID, bool) {
	id, ok := t.byKey[key]
	return id, ok
}

// lookupVar returns the pathID for a root variable object if interned.
func (t *pathTable) lookupVar(obj types.Object) (pathID, bool) {
	return t.lookup(rootPathKey(obj))
}

// key returns the pathKey associated with id.
func (t *pathTable) key(id pathID) pathKey {
	return t.keys[id]
}

// idsForRoot returns all interned pathIDs rooted at obj.
func (t *pathTable) idsForRoot(obj types.Object) []pathID {
	return t.byRoot[obj]
}

// len returns the number of interned paths.
func (t *pathTable) len() int {
	return len(t.keys)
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

func (b bitSet) equal(other bitSet) bool {
	return b.lo == other.lo && slices.Equal(b.hi, other.hi)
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
