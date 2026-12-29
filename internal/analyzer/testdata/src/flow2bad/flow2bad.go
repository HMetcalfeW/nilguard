package flow2bad

import (
	"errors"
	"log"
	"sync"
)

type Inner struct{ X int }
type User struct{ Name string }
type Base struct{ User *User }
type Req struct {
	Base
	ID      string
	Headers map[string]string
}
type DB struct{ Host string }
type Config struct {
	DB    *DB
	Items []*Item
}
type Item struct {
	Name string
	X    int
}
type Node struct {
	val  int
	next *Node
}
type List struct{ cur *Node }
type Srv struct {
	mu    sync.Mutex
	conn  *Conn
	items []*Item
	m     map[string]*Item
}
type Conn struct {
	X  int
	fd int
}
type Box struct{ Ptr *Item }
type Outer struct{ *Inner }
type ValOuter struct{ *Inner }
type ArrBox struct{ Arr *[2]int }
type TreeNode struct {
	ParentID string
	Name     string
}
type WrapErr struct {
	Inner *Inner
}
type MySlice []*Item

func (s *Srv) refresh()       {}
func (s *Srv) reset()         {}
func (i *Inner) InnerMethod() {}
func (i Inner) ValMethod()    {}
func (c *Conn) Close()        {}

func fnKey() string        { return "k" }
func dial() (*Conn, error) { return &Conn{}, nil }
func otherErr() error      { return nil }
func die()                 {}
func mutate(_ **Item)      {}
func advance(_ *int)       {}
func (r *Req) rotate()     {}
func fill(_ []*Item)       {}
func (s *Srv) load()       {}
func initGlobals()         {}
func trackErr(_ *error)    {}

// F2-23 package variables.
var (
	ExportedCfg = &Config{}
	badPkgCfg   = &Config{}
	gPkg        *Item
)

func clobberBadPkg() {
	badPkgCfg = nil
}

// --- F2-01, F2-02, F2-03: Chain dedup, compound paths, loops, promoted fields ---

func f201ChainDedupUnguardedReq(req *Req) {
	_ = req.User.Name // want "pointer \"req\" is used in this function but never nil-checked"
}

func f201ChainDedupAndDepth(req *Req, items []*Item, l *List, c bool) {
	if req != nil {
		_ = req.User.Name // want "path \"req\\.User\" is used in this function but never nil-checked"
	}
	if l != nil {
		for {
			_ = l.cur.val // want "path \"l\\.cur\" is used in this function but never nil-checked"
			l.cur = l.cur.next
			if l.cur == nil {
				return
			}
		}
	}
	for i := range items {
		_ = items[i].X // want "path \"items\\[i\\]\" has a nil check that may not cover this use"
		if items[i] == nil {
			continue
		}
	}
	for i := range items {
		if c {
			if items[i] == nil {
				continue
			}
		}
		_ = items[i].X // want "path \"items\\[i\\]\" has a nil check that may not cover this use"
	}
}

// --- F2-04 & F2-14: Non-stable literal-nil writes, map lookups, map writes ---

func f204NonStableBad(pp **Item, boxes []Box, m map[string]*Item, mm map[string]map[string]int, i, n int) {
	if pp != nil {
		*pp = nil
		_ = (*pp).X // want "pointer \"\\*pp\" is used in this function but never nil-checked"
	}
	boxes[i+1].Ptr = nil
	_ = boxes[i+1].Ptr.X // want "path \"boxes\\[i\\+1\\]\\.Ptr\" is used in this function but never nil-checked"

	xs := make([]*Item, n)
	_ = xs[i+1].X // want "path \"xs\\[i\\+1\\]\" is used in this function but never nil-checked"

	_ = m[fnKey()].X     // want "path \"m\\[fnKey\\(\\)\\]\" is used in this function but never nil-checked"
	mm[fnKey()]["a"] = 1 // want "map \"mm\\[fnKey\\(\\)\\]\" is written to in this function without a nil check"
}

// --- F2-07: Copy aliases, storage writes, errors.As pre-break, post-report dedup ---

func f207AliasesBad(p *Item, req, otherReq *Req, in *Config, items []*Item, err error) {
	// Struct value copy does not alias field storage.
	var cfg Config
	c2 := cfg
	c2.DB = &DB{}
	_ = cfg.DB.Host // want "path \"cfg\\.DB\" is used in this function but never nil-checked"

	// Shallow-copied slice header shares backing storage.
	if in != nil && in.Items[0] != nil {
		cp := *in
		cp.Items[0] = nil
		_ = in.Items[0].X // want "path \"in\\.Items\\[0\\]\" has a nil check that may not cover this use"
	}

	// Live pointer nil write invalidates partner.
	if req != nil && req.User != nil {
		r := req
		r.User = nil
		_ = req.User.Name // want "path \"req\\.User\" has a nil check that may not cover this use"
	}

	// Live slice-header nil write invalidates partner.
	if items[0] != nil {
		ys := items
		ys[0] = nil
		_ = items[0].X // want "path \"items\\[0\\]\" has a nil check that may not cover this use"
	}

	// Write-broken alias does not propagate guard (separate req2 so req.User check above doesn't turn it into NG004).
	if otherReq != nil {
		req2 := otherReq
		r := req2
		r = req
		if r != nil && r.User != nil {
			_ = req2.User.Name // want "path \"req2\\.User\" is used in this function but never nil-checked"
		}
	}

	// Alias-aware knownNil & fall-through.
	q1 := p
	if q1 == nil {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
	q2 := p
	if q2 == nil {
		die()
	}
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"

	// errors.As pre-break: old copy is NOT guarded by errors.As(err, &t).
	type myErr struct{ X int }
	var t *myErr
	old := t
	if errors.As(err, &t) {
		_ = old.X // want "pointer \"old\" is used in this function but never nil-checked"
	}

	// Post-report dedup propagates across live copy alias (1 report total).
	var unguarded *Item
	alias := unguarded
	_ = alias.X // want "pointer \"alias\" is used in this function but never nil-checked"
	_ = unguarded.Name
}

// --- F2-08 & F2-09: Composite literal nil/omitted fields & map clear/nil ---

func f208And209LiteralsBad(other *Item, k string) {
	cfg := &Config{}
	_ = cfg.DB.Host // want "path \"cfg\\.DB\" is used in this function but never nil-checked"

	x := &Config{DB: &DB{}}
	if x.DB != nil {
		*x = Config{}
		_ = x.DB.Host // want "path \"x\\.DB\" has a nil check that may not cover this use"
	}

	for _, v := range []*Item{{}, nil} {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}

	m1 := map[string]*Item{"a": {}, "b": nil}
	_ = m1["b"].X       // want "path \"m1\\[\\\\\"b\\\\\"\\]\" is used in this function but never nil-checked"
	_ = m1["missing"].X // want "path \"m1\\[\\\\\"missing\\\\\"\\]\" is used in this function but never nil-checked"

	m2 := make(map[string]*Item)
	m2["a"] = nil
	for _, v := range m2 {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}

	m3 := map[string]*Item{"a": {}}
	clear(m3)
	_ = m3["a"].X // want "path \"m3\\[\\\\\"a\\\\\"\\]\" is used in this function but never nil-checked"

	// Omitted map-literal key does NOT prune != nil branch.
	m4 := map[string]*Item{k: {}}
	if m4["a"] != nil {
		_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
	}
}

// --- F2-10: Prefix reassignment ---

func f210PrefixReassignBad(n, other *Node) {
	if n == nil || n.next == nil {
		return
	}
	n = other
	if n != nil {
		_ = n.next.val // want "path \"n\\.next\" has a nil check that may not cover this use"
	}
	n = &Node{}
	_ = n.next.val // want "path \"n\\.next\" has a nil check that may not cover this use"
}

// --- F2-11, F2-12, F2-13: Self-keyed, map/slice/array range invalidation, key/index shift ---

func f211SelfKeyedBad(nodes map[string]*TreeNode, tn *TreeNode) {
	if nodes != nil && tn != nil {
		var ok bool
		tn, ok = nodes[tn.ParentID]
		if ok && tn != nil {
			_ = nodes[tn.ParentID].Name // want "path \"nodes\\[tn\\.ParentID\\]\" is used in this function but never nil-checked"
		}
	}
}

func f212ChannelAndIterRangeBad(ch <-chan *Item, seq func(func(*Item) bool)) {
	for v := range ch {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
	for v := range seq {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

func f211To213RangeAndKeysBad(
	m map[string]*Item,
	fm map[float64]*Item,
	a, b *Req,
	items, otherItems []*Item,
	arr [2]*Item,
	s *Srv,
	other *Item,
	ch <-chan int,
	seq func(func(int) bool),
	i int,
) {

	// Map-range delete, float keys, back-edge reassignment.
	for k := range m {
		delete(m, k)
		_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
	}
	for fk := range fm {
		_ = fm[fk].X // want "path \"fm\\[fk\\]\" is used in this function but never nil-checked"
	}
	for k, v := range m {
		if v == nil {
			continue
		}
		_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
		m = nil
	}
	if a != nil && b != nil {
		for k := range a.Headers {
			a.Headers[k] = "x" // want "map \"a\\.Headers\" is written to in this function without a nil check"
			b.Headers = nil
		}
	}

	// Slice & value-array range back-edge mutation.
	for idx, v := range items {
		if v == nil {
			continue
		}
		_ = items[idx].X // want "path \"items\\[idx\\]\" is used in this function but never nil-checked"
		items = otherItems
	}
	for idx, v := range arr {
		if v == nil {
			continue
		}
		_ = arr[idx].X // want "path \"arr\\[idx\\]\" is used in this function but never nil-checked"
		arr[1] = nil
	}

	// Back-edge demotion inside slice range & channel/iterator range demotion.
	if s != nil {
		for idx, v := range s.items {
			if v == nil {
				continue
			}
			if s.items[idx] == nil {
				_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
			}
			s.refresh()
		}
		if s.conn == nil {
			for range seq {
			}
			if s.conn != nil {
				_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
			}
		}
		if s.conn == nil {
			for range ch {
			}
			if s.conn != nil {
				_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
			}
		}
	}

	// Stable selector-chain key & index variable invalidation.
	if a != nil && m[a.ID] != nil {
		a.ID = "next"
		_ = m[a.ID].X // want "path \"m\\[a\\.ID\\]\" has a nil check that may not cover this use"
	}
	if items[i] != nil {
		i++
		_ = items[i].X // want "path \"items\\[i\\]\" has a nil check that may not cover this use"
	}
}

// --- F2-15, F2-16, F2-17: Field aliasing, container invalidation, errors.As sub-path kill ---

func f215FieldAliasAssignOnlyBad(cur, prev *Node) {
	if cur != nil && prev != nil {
		cur.next = &Node{}
		prev.next = nil
		_ = cur.next.val // want "path \"cur\\.next\" is used in this function but never nil-checked"
	}
}

func f215To217InvalidationBad(
	a, b, q *Node,
	items []*Item,
	grid [][]*Item,
	m, m2, otherMap map[string]*Item,
	s *Srv,
	req *Req,
	we *WrapErr,
	other *Item,
	p *Item,
	i int,
	k string,
	c bool,
	err error,
) {
	// Field aliasing.
	if a != nil && b != nil && a.next != nil {
		b.next = q
		_ = a.next.val // want "path \"a\\.next\" has a nil check that may not cover this use"
	}

	// Non-must-equal derivedBacking slice alias invalidates distinct constant index.
	if items[1] != nil {
		ys := items[1:]
		ys[0] = nil
		_ = items[1].X // want "path \"items\\[1\\]\" has a nil check that may not cover this use"
	}
	if items[1] != nil {
		ys := items[1:]
		ys[0] = nil
		if items[1] == nil {
			_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
		}
	}

	// make([]*Item, 1) + append bug.
	xsBug := make([]*Item, 1)
	xsBug = append(xsBug, &Item{})
	for _, v := range xsBug {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}

	// Derived backing nil write, grid[i], range row, &arr, MySlice, (*[2]*Item)(s), clear(slice), reslice shift.
	xsLit := []*Item{{}, {}}
	ysLit := xsLit[:1]
	ysLit[0] = nil
	for _, v := range xsLit {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
	if grid[0][0] != nil {
		grid[i][0] = nil
		_ = grid[0][0].X // want "path \"grid\\[0\\]\\[0\\]\" has a nil check that may not cover this use"
	}
	if grid[0][0] != nil {
		for _, row := range grid {
			row[0] = nil
		}
		_ = grid[0][0].X // want "path \"grid\\[0\\]\\[0\\]\" has a nil check that may not cover this use"
	}
	arr := [2]*Item{{}, {}}
	ap := &arr
	ap[0] = nil
	for _, v := range arr {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
	if items[0] != nil {
		MySlice(items)[0] = nil
		_ = items[0].X // want "path \"items\\[0\\]\" has a nil check that may not cover this use"
	}
	if items[0] != nil {
		arrP := (*[2]*Item)(items)
		arrP[0] = nil
		_ = items[0].X // want "path \"items\\[0\\]\" has a nil check that may not cover this use"
	}
	xsClear := []*Item{{}}
	clear(xsClear)
	for _, v := range xsClear {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
	if items[0] != nil {
		items = items[1:]
		_ = items[0].X // want "path \"items\\[0\\]\" has a nil check that may not cover this use"
	}

	// Row-4a & Row-4b & NonTargetingOps non-pruning controls.
	xsFill := []*Item{{}}
	fill(xsFill)
	if xsFill[0] == nil {
		_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
	}
	if s != nil {
		s.items = []*Item{}
		s.load()
		s.items = append(s.items, &Item{})
		if s.items[0] == nil {
			_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
		}
		s.items = []*Item{{}}
		s.mu.Lock()
		if s.items[0] == nil {
			_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
		}
	}

	// Map derivedBacking delete & speculativeExternalAlias non-pruning & demoted map link delete.
	if m[k] != nil {
		ma := m
		if c {
			ma = otherMap
		}
		delete(ma, k)
		_ = m[k].X // want "path \"m\\[k\\]\" has a nil check that may not cover this use"
	}
	if m[k] != nil {
		delete(m2, k)
		if m[k] == nil {
			_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
		}
	}
	if s != nil && s.m[k] != nil {
		sm := s.m
		s.mu.Lock()
		delete(sm, k)
		_ = s.m[k].X // want "path \"s\\.m\\[k\\]\" has a nil check that may not cover this use"
	}

	// Address-taken &items[0], opaque key/index mutation, Phase-0 syntactic &p, c.mu.Lock() knownNil kill, errors.As sub-path kill, go mutate(&p).
	if items[0] != nil {
		mutate(&items[0])
		_ = items[0].X // want "path \"items\\[0\\]\" has a nil check that may not cover this use"
	}
	if items[i] != nil {
		advance(&i)
		_ = items[i].X // want "path \"items\\[i\\]\" has a nil check that may not cover this use"
	}
	if req != nil && m[req.ID] != nil {
		req.rotate()
		_ = m[req.ID].X // want "path \"m\\[req\\.ID\\]\" has a nil check that may not cover this use"
	}
	if p != nil {
		log.Print()
		if p == nil {
			_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
		}
		mutate(&p)
	}
	if s != nil && s.conn == nil {
		s.mu.Lock()
		if s.conn != nil {
			_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
		}
	}
	if s != nil && s.conn != nil {
		s.reset()
		if s.conn == nil {
			log.Print()
		}
		_ = s.conn.X // want "path \"s\\.conn\" has a nil check that may not cover this use"
	}
	if we != nil && we.Inner != nil {
		errors.As(err, &we)
		_ = we.Inner.X // want "path \"we\\.Inner\" has a nil check that may not cover this use"
	}
	if p != nil {
		go mutate(&p)
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

// --- F2-18 & F2-19: Promoted fields/methods & panicking array/pointer ops ---

func f218And219Bad(o, o2, o3 *Outer, vo ValOuter, ip *Inner, arrPtr *[2]int, ab *ArrBox) {
	_ = o.X // want "pointer \"o\" is used in this function but never nil-checked"
	if o2 != nil {
		o2.InnerMethod() // want "path \"o2\\.Inner\" is used in this function but never nil-checked"
		_ = o2.Inner.X   // want "path \"o2\\.Inner\" is used in this function but never nil-checked"
	}
	_ = vo.X         // want "path \"vo\\.Inner\" is used in this function but never nil-checked"
	_ = ip.ValMethod // want "pointer \"ip\" is used in this function but never nil-checked"

	_ = &o3.X     // want "pointer \"o3\" is used in this function but never nil-checked"
	_ = arrPtr[0] // want "pointer \"arrPtr\" is used in this function but never nil-checked"
	if ab != nil {
		for _, _ = range *ab.Arr { // want "path \"ab\\.Arr\" is used in this function but never nil-checked"
		}
	}
}

// --- F2-20, F2-21, F2-22: Non-IIFE closure failures & named-result defer bugs ---

func f220And222ClosuresBad(req *Req, m map[string]*Item, k string, n int) {
	// Post-creation literal-nil write disqualifies inheritance.
	c := &Conn{}
	go func() {
		_ = c.X // want "pointer \"c\" is used in this function but never nil-checked"
	}()
	c = nil

	// Compound path capture is never inherited into non-IIFE closure (carries outer guard -> NG004).
	if req != nil && req.User != nil {
		go func() {
			_ = req.User.Name // want "path \"req\\.User\" has a nil check that may not cover this use"
		}()
	}

	// Captured unpopulated slice & post-mutated all-non-nil slice.
	xs1 := make([]*Item, n)
	go func() {
		for _, v := range xs1 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	xs2 := []*Item{{}}
	go func() {
		for _, v := range xs2 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	xs2[0] = nil

	// Lost bare-local companion link (err reassigned after closure creation).
	res, err := dial()
	show := func() {
		if err == nil {
			_ = res.X // want "pointer \"res\" is used in this function but never nil-checked"
		}
	}
	show()
	err = otherErr()
	_ = err

	// Dropped compound copy-alias inside non-IIFE closure (separate req2 so req.User check above doesn't turn it into NG004).
	if req != nil {
		req2 := &Req{}
		u := req2.User
		go func() {
			if u == nil {
				return
			}
			_ = req2.User.Name // want "path \"req2\\.User\" is used in this function but never nil-checked"
		}()
	}

	// Lost ok presence link on m[k] in non-IIFE closure.
	if _, ok := m[k]; ok {
		go func() {
			_ = m[k].X // want "path \"m\\[k\\]\" is used in this function but never nil-checked"
		}()
	}
}

func f221NamedDeferReturnNilNil() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	return nil, nil
}

func f221NamedDeferUnstableErr() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	trackErr(&err)
	return dial()
}

func f221NamedDeferSelfWriteErr() (c *Conn, err error) {
	defer func() {
		err = nil
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	return dial()
}

func f221NamedDeferWrongBranch() (c *Conn, err error) {
	defer func() {
		if err != nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	return dial()
}

// --- F2-23: Nil-map writes (NG003/NG004) & pkg var non-pruning ---

func f223NilMapWritesAndPkgVarsBad(m1, m2, m3 map[string]int, s *Srv, other *Item, k string, c bool) {
	m1[k] = 1  // want "map \"m1\" is written to in this function without a nil check"
	m2[k] += 1 // want "map \"m2\" is written to in this function without a nil check"
	m3[k]++    // want "map \"m3\" is written to in this function without a nil check"

	if s != nil {
		s.m[k] = &Item{} // want "map \"s\\.m\" is written to in this function without a nil check"
	}

	var mChecked map[string]int
	if c && mChecked != nil {
		mChecked["a"] = 1
	}
	mChecked["b"] = 2 // want "map \"mChecked\" has a nil check that may not cover this write"

	// Exported pkg var is NEVER hardProvenNonNil (if ExportedCfg == nil is NOT pruned).
	if ExportedCfg == nil {
		log.Print()
		_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
	}
	_ = ExportedCfg.DB // want "pointer \"ExportedCfg\" has a nil check that may not cover this use"

	// Unexported pkg var written nil elsewhere in pkg is NOT guaranteed non-nil.
	_ = badPkgCfg.DB // want "pointer \"badPkgCfg\" is used in this function but never nil-checked"

	// initGlobals() kills knownNil on pkg var gPkg so tail is NOT pruned.
	gPkg = nil
	initGlobals()
	if gPkg == nil {
		return
	}
	_ = gPkg.X
	_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
}
