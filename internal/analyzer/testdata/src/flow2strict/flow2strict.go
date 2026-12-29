package flow2strict

type Item struct {
	N int
	X int
}

type Box struct {
	Ptr *Item
}

type Req struct {
	ID string
}

type Config struct {
	Host string
}

func getPtr() *Item { return &Item{} }
func getBox() Box   { return Box{} }
func fnKey() string { return "k" }

// Exported allocating package vars: default-trusted in default mode, reported in -strict.
var (
	ExportedCfg = &Config{Host: "h"}
	ExportedMap = make(map[string]int)
)

func f2StrictCases(
	m map[string]*Item,
	mb map[string]Box,
	req *Req,
	items []*Item,
	boxes []Box,
	pp **Item,
	k string,
	i int,
) {
	// Comma-ok map lookup on map[K]*T: default trusts v on ok==true, -strict requires nil check.
	if v, ok := m[k]; ok {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}
	if _, ok := m[k]; ok {
		_ = m[k].X // want "unguarded use of (path|non-stable map lookup) \"m\\[k\\]\""
	}
	if req != nil {
		if _, ok := m[req.ID]; ok {
			_ = m[req.ID].X // want "unguarded use of (path|non-stable map lookup) \"m\\[req\\.ID\\]\""
		}
	}

	// Map range key presence: default trusts m[k], -strict requires nil check.
	for rk := range m {
		m[rk].N++ // want "unguarded use of (path|non-stable map lookup) \"m\\[rk\\]\""
	}

	// Non-map non-stable expressions & covered non-stable maps.
	_ = getPtr().X   // want "unguarded use of (pointer|non-stable expression) \"getPtr\\(\\)\""
	_ = items[i+1].X // want "unguarded use of path \"items\\[i\\+1\\]\""
	if pp != nil {
		_ = (*pp).X // want "unguarded use of (pointer|non-stable expression) \"\\*pp\""
	}
	_ = mb[fnKey()].Ptr.X // want "unguarded use of (path|non-stable map lookup) \"mb\\[fnKey\\(\\)\\]\\.Ptr\""
	_ = boxes[i+1].Ptr.X  // want "unguarded use of (path|non-stable map lookup) \"boxes\\[i\\+1\\]\\.Ptr\""
	_ = getBox().Ptr.X    // want "unguarded use of (path|non-stable map lookup) \"getBox\\(\\)\\.Ptr\""

	if m[fnKey()] != nil {
		_ = m[fnKey()].X // want "unguarded (use of (pointer|path)|write to map) \"m\\[fnKey\\(\\)\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if m != nil {
		m[fnKey()] = &Item{}
		_ = m[fnKey()].X // want "unguarded use of (path|non-stable map lookup) \"m\\[fnKey\\(\\)\\]\""
	}

	// Defer closure inheriting comma-ok companion link.
	v2, ok2 := m[k]
	defer func() {
		if ok2 {
			_ = v2.X // want "unguarded use of (pointer|non-stable expression) \"v2\""
		}
	}()

	// Exported allocating package vars.
	_ = ExportedCfg.Host // want "unguarded use of (pointer|non-stable expression) \"ExportedCfg\""
	ExportedMap[k] = 1   // want "unguarded write to map \"ExportedMap\""
}
