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
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
	if _, ok := m[k]; ok {
		_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
	}
	if req != nil {
		if _, ok := m[req.ID]; ok {
			_ = m[req.ID].X // want "path \"m\\[req\\.ID\\]\" is used in this function but never nil-checked"
		}
	}

	// Map range key presence: default trusts m[k], -strict requires nil check.
	for rk := range m {
		m[rk].N++ // want "path \"m\\[rk\\]\" is used in this function but never nil-checked"
	}

	// Non-map non-stable expressions & covered non-stable maps.
	_ = getPtr().X   // want "pointer \"getPtr\\(\\)\" is used in this function but never nil-checked"
	_ = items[i+1].X // want "pointer \"items\\[i\\+1\\]\" is used in this function but never nil-checked"
	if pp != nil {
		_ = (*pp).X // want "pointer \"\\*pp\" is used in this function but never nil-checked"
	}
	_ = mb[fnKey()].Ptr.X // want "path \"mb\\[fnKey\\(\\)\\]\\.Ptr\" is used in this function but never nil-checked"
	_ = boxes[i+1].Ptr.X  // want "path \"boxes\\[i\\+1\\]\\.Ptr\" is used in this function but never nil-checked"
	_ = getBox().Ptr.X    // want "path \"getBox\\(\\)\\.Ptr\" is used in this function but never nil-checked"

	if m[fnKey()] != nil {
		_ = m[fnKey()].X // want "path \"m\\[fnKey\\(\\)\\]\" has a nil check that may not cover this use"
	}
	if m != nil {
		m[fnKey()] = &Item{}
		_ = m[fnKey()].X // want "path \"m\\[fnKey\\(\\)\\]\" is used in this function but never nil-checked"
	}

	// Defer closure inheriting comma-ok companion link.
	v2, ok2 := m[k]
	defer func() {
		if ok2 {
			_ = v2.X // want "pointer \"v2\" is used in this function but never nil-checked"
		}
	}()

	// Exported allocating package vars.
	_ = ExportedCfg.Host // want "pointer \"ExportedCfg\" is used in this function but never nil-checked"
	ExportedMap[k] = 1   // want "map \"ExportedMap\" is written to in this function without a nil check"
}
