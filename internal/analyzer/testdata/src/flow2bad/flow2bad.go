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
	_ = req.User.Name // want "unguarded use of (pointer|non-stable expression) \"req\""
}

func f201ChainDedupAndDepth(req *Req, items []*Item, l *List, c bool) {
	if req != nil {
		_ = req.User.Name // want "unguarded use of (path|non-stable map lookup) \"req\\.User\""
	}
	if l != nil {
		for {
			_ = l.cur.val // want "unguarded use of (path|non-stable map lookup) \"l\\.cur\""
			l.cur = l.cur.next
			if l.cur == nil {
				return
			}
		}
	}
	for i := range items {
		_ = items[i].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[i\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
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
		_ = items[i].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[i\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

// --- F2-04 & F2-14: Non-stable literal-nil writes, map lookups, map writes ---

func f204NonStableBad(pp **Item, boxes []Box, m map[string]*Item, mm map[string]map[string]int, i, n int) {
	if pp != nil {
		*pp = nil
		_ = (*pp).X // want "unguarded use of (pointer|non-stable expression) \"\\*pp\""
	}
	boxes[i+1].Ptr = nil
	_ = boxes[i+1].Ptr.X // want "unguarded use of (path|non-stable map lookup) \"boxes\\[i\\+1\\]\\.Ptr\""

	xs := make([]*Item, n)
	_ = xs[i+1].X // want "unguarded use of (path|non-stable map lookup) \"xs\\[i\\+1\\]\""

	_ = m[fnKey()].X     // want "unguarded use of (path|non-stable map lookup) \"m\\[fnKey\\(\\)\\]\""
	mm[fnKey()]["a"] = 1 // want "unguarded write to map \"mm\\[fnKey\\(\\)\\]\""
}

// --- F2-07: Copy aliases, storage writes, errors.As pre-break, post-report dedup ---

func f207AliasesBad(p *Item, req, otherReq *Req, in *Config, items []*Item, err error) {
	// Struct value copy does not alias field storage.
	var cfg Config
	c2 := cfg
	c2.DB = &DB{}
	_ = cfg.DB.Host // want "unguarded use of (path|non-stable map lookup) \"cfg\\.DB\""

	// Shallow-copied slice header shares backing storage.
	if in != nil && in.Items[0] != nil {
		cp := *in
		cp.Items[0] = nil
		_ = in.Items[0].X // want "unguarded (use of (pointer|path)|write to map) \"in\\.Items\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Live pointer nil write invalidates partner.
	if req != nil && req.User != nil {
		r := req
		r.User = nil
		_ = req.User.Name // want "unguarded (use of (pointer|path)|write to map) \"req\\.User\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Live slice-header nil write invalidates partner.
	if items[0] != nil {
		ys := items
		ys[0] = nil
		_ = items[0].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Write-broken alias does not propagate guard (separate req2 so req.User check above doesn't turn it into NG004).
	if otherReq != nil {
		req2 := otherReq
		r := req2
		r = req
		if r != nil && r.User != nil {
			_ = req2.User.Name // want "unguarded use of (path|non-stable map lookup) \"req2\\.User\""
		}
	}

	// Alias-aware knownNil & fall-through.
	q1 := p
	if q1 == nil {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	q2 := p
	if q2 == nil {
		die()
	}
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// errors.As pre-break: old copy is NOT guarded by errors.As(err, &t).
	type myErr struct{ X int }
	var t *myErr
	old := t
	if errors.As(err, &t) {
		_ = old.X // want "unguarded use of (pointer|non-stable expression) \"old\""
	}

	// Post-report dedup propagates across live copy alias (1 report total).
	var unguarded *Item
	alias := unguarded
	_ = alias.X // want "unguarded use of (pointer|non-stable expression) \"alias\""
	_ = unguarded.Name
}

// --- F2-08 & F2-09: Composite literal nil/omitted fields & map clear/nil ---

func f208And209LiteralsBad(other *Item, k string) {
	cfg := &Config{}
	_ = cfg.DB.Host // want "unguarded use of (path|non-stable map lookup) \"cfg\\.DB\""

	x := &Config{DB: &DB{}}
	if x.DB != nil {
		*x = Config{}
		_ = x.DB.Host // want "unguarded (use of (pointer|path)|write to map) \"x\\.DB\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	for _, v := range []*Item{{}, nil} {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}

	m1 := map[string]*Item{"a": {}, "b": nil}
	_ = m1["b"].X       // want "unguarded use of (path|non-stable map lookup) \"m1\\[\\\\\"b\\\\\"\\]\""
	_ = m1["missing"].X // want "unguarded use of (path|non-stable map lookup) \"m1\\[\\\\\"missing\\\\\"\\]\""

	m2 := make(map[string]*Item)
	m2["a"] = nil
	for _, v := range m2 {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}

	m3 := map[string]*Item{"a": {}}
	clear(m3)
	_ = m3["a"].X // want "unguarded use of (path|non-stable map lookup) \"m3\\[\\\\\"a\\\\\"\\]\""

	// Omitted map-literal key does NOT prune != nil branch.
	m4 := map[string]*Item{k: {}}
	if m4["a"] != nil {
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}
}

// --- F2-10: Prefix reassignment ---

func f210PrefixReassignBad(n, other *Node) {
	if n == nil || n.next == nil {
		return
	}
	n = other
	if n != nil {
		_ = n.next.val // want "unguarded (use of (pointer|path)|write to map) \"n\\.next\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	n = &Node{}
	_ = n.next.val // want "unguarded (use of (pointer|path)|write to map) \"n\\.next\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- F2-11, F2-12, F2-13: Self-keyed, map/slice/array range invalidation, key/index shift ---

func f211SelfKeyedBad(nodes map[string]*TreeNode, tn *TreeNode) {
	if nodes != nil && tn != nil {
		var ok bool
		tn, ok = nodes[tn.ParentID]
		if ok && tn != nil {
			_ = nodes[tn.ParentID].Name // want "unguarded use of (path|non-stable map lookup) \"nodes\\[tn\\.ParentID\\]\""
		}
	}
}

func f212ChannelAndIterRangeBad(ch <-chan *Item, seq func(func(*Item) bool)) {
	for v := range ch {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}
	for v := range seq {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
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
		_ = m[k].X // want "unguarded use of (path|non-stable map lookup) \"m\\[k\\]\""
	}
	for fk := range fm {
		_ = fm[fk].X // want "unguarded use of (path|non-stable map lookup) \"fm\\[fk\\]\""
	}
	for k, v := range m {
		if v == nil {
			continue
		}
		_ = m[k].X // want "unguarded use of (path|non-stable map lookup) \"m\\[k\\]\""
		m = nil
	}
	if a != nil && b != nil {
		for k := range a.Headers {
			a.Headers[k] = "x" // want "unguarded write to map \"a\\.Headers\""
			b.Headers = nil
		}
	}

	// Slice & value-array range back-edge mutation.
	for idx, v := range items {
		if v == nil {
			continue
		}
		_ = items[idx].X // want "unguarded use of (path|non-stable map lookup) \"items\\[idx\\]\""
		items = otherItems
	}
	for idx, v := range arr {
		if v == nil {
			continue
		}
		_ = arr[idx].X // want "unguarded use of (path|non-stable map lookup) \"arr\\[idx\\]\""
		arr[1] = nil
	}

	// Back-edge demotion inside slice range & channel/iterator range demotion.
	if s != nil {
		for idx, v := range s.items {
			if v == nil {
				continue
			}
			if s.items[idx] == nil {
				_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
			}
			s.refresh()
		}
		if s.conn == nil {
			for range seq {
			}
			if s.conn != nil {
				_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
			}
		}
		if s.conn == nil {
			for range ch {
			}
			if s.conn != nil {
				_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
			}
		}
	}

	// Stable selector-chain key & index variable invalidation.
	if a != nil && m[a.ID] != nil {
		a.ID = "next"
		_ = m[a.ID].X // want "unguarded (use of (pointer|path)|write to map) \"m\\[a\\.ID\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if items[i] != nil {
		i++
		_ = items[i].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[i\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

// --- F2-15, F2-16, F2-17: Field aliasing, container invalidation, errors.As sub-path kill ---

func f215FieldAliasAssignOnlyBad(cur, prev *Node) {
	if cur != nil && prev != nil {
		cur.next = &Node{}
		prev.next = nil
		_ = cur.next.val // want "unguarded use of (path|non-stable map lookup) \"cur\\.next\""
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
		_ = a.next.val // want "unguarded (use of (pointer|path)|write to map) \"a\\.next\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Non-must-equal derivedBacking slice alias invalidates distinct constant index.
	if items[1] != nil {
		ys := items[1:]
		ys[0] = nil
		_ = items[1].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[1\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if items[1] != nil {
		ys := items[1:]
		ys[0] = nil
		if items[1] == nil {
			_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
		}
	}

	// make([]*Item, 1) + append bug.
	xsBug := make([]*Item, 1)
	xsBug = append(xsBug, &Item{})
	for _, v := range xsBug {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}

	// Derived backing nil write, grid[i], range row, &arr, MySlice, (*[2]*Item)(s), clear(slice), reslice shift.
	xsLit := []*Item{{}, {}}
	ysLit := xsLit[:1]
	ysLit[0] = nil
	for _, v := range xsLit {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}
	if grid[0][0] != nil {
		grid[i][0] = nil
		_ = grid[0][0].X // want "unguarded (use of (pointer|path)|write to map) \"grid\\[0\\]\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if grid[0][0] != nil {
		for _, row := range grid {
			row[0] = nil
		}
		_ = grid[0][0].X // want "unguarded (use of (pointer|path)|write to map) \"grid\\[0\\]\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	arr := [2]*Item{{}, {}}
	ap := &arr
	ap[0] = nil
	for _, v := range arr {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}
	if items[0] != nil {
		MySlice(items)[0] = nil
		_ = items[0].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if items[0] != nil {
		arrP := (*[2]*Item)(items)
		arrP[0] = nil
		_ = items[0].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	xsClear := []*Item{{}}
	clear(xsClear)
	for _, v := range xsClear {
		_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
	}
	if items[0] != nil {
		items = items[1:]
		_ = items[0].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Row-4a & Row-4b & NonTargetingOps non-pruning controls.
	xsFill := []*Item{{}}
	fill(xsFill)
	if xsFill[0] == nil {
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}
	if s != nil {
		s.items = []*Item{}
		s.load()
		s.items = append(s.items, &Item{})
		if s.items[0] == nil {
			_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
		}
		s.items = []*Item{{}}
		s.mu.Lock()
		if s.items[0] == nil {
			_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
		}
	}

	// Map derivedBacking delete & speculativeExternalAlias non-pruning & demoted map link delete.
	if m[k] != nil {
		ma := m
		if c {
			ma = otherMap
		}
		delete(ma, k)
		_ = m[k].X // want "unguarded (use of (pointer|path)|write to map) \"m\\[k\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if m[k] != nil {
		delete(m2, k)
		if m[k] == nil {
			_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
		}
	}
	if s != nil && s.m[k] != nil {
		sm := s.m
		s.mu.Lock()
		delete(sm, k)
		_ = s.m[k].X // want "unguarded (use of (pointer|path)|write to map) \"s\\.m\\[k\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Address-taken &items[0], opaque key/index mutation, Phase-0 syntactic &p, c.mu.Lock() knownNil kill, errors.As sub-path kill, go mutate(&p).
	if items[0] != nil {
		mutate(&items[0])
		_ = items[0].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[0\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if items[i] != nil {
		advance(&i)
		_ = items[i].X // want "unguarded (use of (pointer|path)|write to map) \"items\\[i\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if req != nil && m[req.ID] != nil {
		req.rotate()
		_ = m[req.ID].X // want "unguarded (use of (pointer|path)|write to map) \"m\\[req\\.ID\\]\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if p != nil {
		log.Print()
		if p == nil {
			_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
		}
		mutate(&p)
	}
	if s != nil && s.conn == nil {
		s.mu.Lock()
		if s.conn != nil {
			_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
		}
	}
	if s != nil && s.conn != nil {
		s.reset()
		if s.conn == nil {
			log.Print()
		}
		_ = s.conn.X // want "unguarded (use of (pointer|path)|write to map) \"s\\.conn\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if we != nil && we.Inner != nil {
		errors.As(err, &we)
		_ = we.Inner.X // want "unguarded (use of (pointer|path)|write to map) \"we\\.Inner\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
	if p != nil {
		go mutate(&p)
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}
}

// --- F2-18 & F2-19: Promoted fields/methods & panicking array/pointer ops ---

func f218And219Bad(o, o2, o3 *Outer, vo ValOuter, ip *Inner, arrPtr *[2]int, ab *ArrBox) {
	_ = o.X // want "unguarded use of (pointer|non-stable expression) \"o\""
	if o2 != nil {
		o2.InnerMethod() // want "unguarded use of (path|non-stable map lookup) \"o2\\.Inner\""
		_ = o2.Inner.X   // want "unguarded use of (path|non-stable map lookup) \"o2\\.Inner\""
	}
	_ = vo.X         // want "unguarded use of (path|non-stable map lookup) \"vo\\.Inner\""
	_ = ip.ValMethod // want "unguarded use of (pointer|non-stable expression) \"ip\""

	_ = &o3.X     // want "unguarded use of (pointer|non-stable expression) \"o3\""
	_ = arrPtr[0] // want "unguarded use of (pointer|non-stable expression) \"arrPtr\""
	if ab != nil {
		for _, _ = range *ab.Arr { // want "unguarded use of (path|non-stable map lookup) \"ab\\.Arr\""
		}
	}
}

// --- F2-20, F2-21, F2-22: Non-IIFE closure failures & named-result defer bugs ---

func f220And222ClosuresBad(req, req2 *Req, m map[string]*Item, k string, n int) {
	// Post-creation literal-nil write disqualifies inheritance.
	c := &Conn{}
	go func() {
		_ = c.X // want "unguarded use of (pointer|non-stable expression) \"c\""
	}()
	c = nil

	// Compound path capture is never inherited into non-IIFE closure (carries outer guard -> NG004).
	if req != nil && req.User != nil {
		go func() {
			_ = req.User.Name // want "unguarded (use of (pointer|path)|write to map) \"req\\.User\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
		}()
	}

	// Captured unpopulated slice & post-mutated all-non-nil slice.
	xs1 := make([]*Item, n)
	go func() {
		for _, v := range xs1 {
			_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
		}
	}()
	xs2 := []*Item{{}}
	go func() {
		for _, v := range xs2 {
			_ = v.X // want "unguarded use of (pointer|non-stable expression) \"v\""
		}
	}()
	xs2[0] = nil

	// Lost bare-local companion link (err reassigned after closure creation).
	res, err := dial()
	show := func() {
		if err == nil {
			_ = res.X // want "unguarded use of (pointer|non-stable expression) \"res\""
		}
	}
	show()
	err = otherErr()
	_ = err

	// Dropped compound copy-alias inside non-IIFE closure (separate req2 so req.User check above doesn't turn it into NG004).
	if req2 != nil {
		u := req2.User
		go func() {
			if u == nil {
				return
			}
			_ = req2.User.Name // want "unguarded use of (path|non-stable map lookup) \"req2\\.User\""
		}()
	}

	// Lost ok presence link on m[k] in non-IIFE closure.
	if _, ok := m[k]; ok {
		go func() {
			_ = m[k].X // want "unguarded use of (path|non-stable map lookup) \"m\\[k\\]\""
		}()
	}
}

func f221NamedDeferReturnNilNil() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "unguarded use of (pointer|non-stable expression) \"c\""
		}
	}()
	return nil, nil
}

func f221NamedDeferUnstableErr() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "unguarded use of (pointer|non-stable expression) \"c\""
		}
	}()
	trackErr(&err)
	return dial()
}

func f221NamedDeferSelfWriteErr() (c *Conn, err error) {
	defer func() {
		err = nil
		if err == nil {
			_ = c.fd // want "unguarded use of (pointer|non-stable expression) \"c\""
		}
	}()
	return dial()
}

func f221NamedDeferWrongBranch() (c *Conn, err error) {
	defer func() {
		if err != nil {
			_ = c.fd // want "unguarded use of (pointer|non-stable expression) \"c\""
		}
	}()
	return dial()
}

// --- F2-23: Nil-map writes (NG003/NG004) & pkg var non-pruning ---

func f223NilMapWritesAndPkgVarsBad(m1, m2, m3 map[string]int, s *Srv, other *Item, k string, c bool) {
	m1[k] = 1  // want "unguarded write to map \"m1\""
	m2[k] += 1 // want "unguarded write to map \"m2\""
	m3[k]++    // want "unguarded write to map \"m3\""

	if s != nil {
		s.m[k] = &Item{} // want "unguarded write to map \"s\\.m\""
	}

	var mChecked map[string]int
	if c && mChecked != nil {
		mChecked["a"] = 1
	}
	mChecked["b"] = 2 // want "unguarded (use of (pointer|path)|write to map) \"mChecked\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Exported pkg var is NEVER hardProvenNonNil (if ExportedCfg == nil is NOT pruned).
	if ExportedCfg == nil {
		log.Print()
		_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
	}
	_ = ExportedCfg.DB // want "unguarded (use of (pointer|path)|write to map) \"ExportedCfg\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Unexported pkg var written nil elsewhere in pkg is NOT guaranteed non-nil.
	_ = badPkgCfg.DB // want "unguarded use of (pointer|non-stable expression) \"badPkgCfg\""

	// initGlobals() kills knownNil on pkg var gPkg so tail is NOT pruned.
	gPkg = nil
	initGlobals()
	if gPkg == nil {
		return
	}
	_ = gPkg.X
	_ = other.X // want "unguarded use of (pointer|non-stable expression) \"other\""
}
