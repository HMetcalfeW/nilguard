package arrayguards

import "unsafe"

type Item struct {
	V int
}

type Holder struct {
	Arr   [4]int
	Slice []int
}

// --- Panicking dereferences (must be returned by FindGuards) ---

func ArrayIndex(p *[4]int) int {
	if p == nil {
		return 0
	}
	return p[0]
}

func ArraySlice(p *[4]int) []int {
	if p == nil {
		return nil
	}
	return p[1:3]
}

func ArrayRangeValue(p *[4]int) int {
	if p == nil {
		return 0
	}
	sum := 0
	for _, v := range p {
		sum += v
	}
	return sum
}

func UnsafeSizeofPlusRealDeref(it *Item) (uintptr, int) {
	if it == nil {
		return 0, 0
	}
	sz := unsafe.Sizeof(*it)
	return sz, it.V
}

func RangeDerefWithBodyDeref(p *[4]int) int {
	if p == nil {
		return 0
	}
	sum := 0
	for i := range *p {
		sum += p[i]
	}
	return sum
}

func RangeDerefTwoVars(p *[4]int) int {
	if p == nil {
		return 0
	}
	sum := 0
	for _, v := range *p {
		sum += v
	}
	return sum
}

func RangeFieldSliceIndexOnly(h *Holder) int {
	if h == nil {
		return 0
	}
	sum := 0
	for i := range h.Slice {
		sum += i
	}
	return sum
}

// --- Non-panicking operations (must NOT be returned by FindGuards; classified Ineligible) ---

func ArrayRangeIndexOnly(p *[4]int) int {
	if p == nil {
		return 0
	}
	sum := 0
	for i := range p {
		sum += i
	}
	return sum
}

func ArrayRangeBlankValue(p *[4]int) int {
	if p == nil {
		return 0
	}
	count := 0
	for _, _ = range p {
		count++
	}
	return count
}

func ArrayRangeZeroLen(p *[0]int) int {
	if p == nil {
		return 0
	}
	sum := 0
	for _, v := range p {
		sum += v
	}
	return sum
}

func RangeDerefIndexOnly(p *[4]int) int {
	if p == nil {
		return 0
	}
	sum := 0
	for i := range *p {
		sum += i
	}
	return sum
}

func RangeFieldArrIndexOnly(h *Holder) int {
	if h == nil {
		return 0
	}
	sum := 0
	for i := range h.Arr {
		sum += i
	}
	return sum
}

func ArrayLenOnly(p *[4]int) int {
	if p == nil {
		return 0
	}
	return len(p)
}

func ArrayCapOnly(p *[4]int) int {
	if p == nil {
		return 0
	}
	return cap(p)
}

func ArrayLenDerefOnly(p *[4]int) int {
	if p == nil {
		return 0
	}
	return len(*p)
}

func UnsafeSizeofOnly(p *[4]int) uintptr {
	if p == nil {
		return 0
	}
	return unsafe.Sizeof(*p)
}

func UnsafeAlignofOnly(it *Item) uintptr {
	if it == nil {
		return 0
	}
	return unsafe.Alignof(it.V)
}

func UnsafeOffsetofOnly(it *Item) uintptr {
	if it == nil {
		return 0
	}
	return unsafe.Offsetof(it.V)
}

func UnsafeSizeofIndexOnly(p *[4]int) uintptr {
	if p == nil {
		return 0
	}
	return unsafe.Sizeof(p[0])
}
