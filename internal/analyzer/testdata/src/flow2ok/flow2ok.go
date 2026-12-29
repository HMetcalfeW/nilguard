package flow2ok

import (
	"errors"
	"fmt"
	"io"
	"log"
	"sync"
	"unsafe"
)

type Inner struct {
	X int
	V int
}

type User struct {
	Name    string
	Profile *Profile
}

type Profile struct {
	Addr *Addr
}

type Addr struct {
	City string
}

type Base struct {
	User *User
	Meta Meta
}

type Meta struct {
	Items []*Item
}

type Item struct {
	Name string
	X    int
}

type Req struct {
	Base
	ID      string
	Headers map[string]string
	Items   []*Item
}

type Pod struct {
	Spec PodSpec
}

type PodSpec struct {
	Containers []Container
}

type Container struct {
	SecurityContext *SecurityContext
}

type SecurityContext struct {
	X int
}

type LevelE struct{ F int }
type LevelD struct {
	X int
	E *LevelE
}
type LevelC struct {
	X          int
	D          *LevelD
	Containers []Container
}
type LevelB struct {
	C *LevelC
}
type LevelA struct {
	B *LevelB
}

type DB struct{ Host string }
type Config struct {
	DB    *DB
	Items []*Item
}
type Srv struct {
	mu    sync.Mutex
	conn  *Conn
	items []*Item
}
type Conn struct {
	X  int
	fd int
}

func (c *Conn) Close()        {}
func (c *Conn) Dial() error   { return nil }
func (c *Conn) Ping() error   { return nil }
func (s *Srv) Handle()        {}
func (i *Inner) InnerMethod() {}

type Outer struct {
	*Inner
}
type ValOuter struct {
	Inner
}

type Node struct {
	val  int
	next *Node
}

type Box struct {
	Ptr *Item
}

type Holder struct {
	Items []*Item
}

type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

type SPtr *Item
type UItem struct {
	Name string
	X    int
}

type Elem struct {
	N int
	X int
}

type MySlice []*Item

func dial() (*Conn, error)  { return &Conn{}, nil }
func lookupItem() *Item     { return nil }
func fillSlice(_ []*Item)   {}
func mutateArr(_ *[2]*Item) {}
func maybeErr() error       { return nil }

// F2-23: unexported guaranteed non-nil package vars (hardProvenNonNil & immune to NonTargetingOps).
var (
	defaultCfg   = &Config{DB: &DB{}}
	defaultMap   = make(map[string]int)
	defaultLit   = map[string]int{"a": 1}
	defaultNew   = new(Item)
	errLocalSent = errors.New("local sentinel")
)

func init() {
	defaultCfg = &Config{DB: &DB{Host: "localhost"}}
}

// --- F2-01 & F2-02: Compound paths depth 1..3 and depth > 3 ---

func f201GuardedCompoundPaths(req *Req, pod *Pod, a *LevelA, grid [][]*Item, m map[string]Box, i, j int, k string) {
	if req != nil && req.User != nil {
		_ = req.User.Name
	}
	if req != nil && req.Base.Meta.Items[i] != nil {
		_ = req.Base.Meta.Items[i].Name
	}
	if pod != nil && pod.Spec.Containers[i].SecurityContext != nil {
		_ = pod.Spec.Containers[i].SecurityContext.X
	}
	if a != nil && a.B != nil && a.B.C != nil {
		_ = a.B.C.X
		if a.B.C.D != nil {
			_ = a.B.C.D.X
			// Depth > 3 untracked: a.B.C.D.E (depth 4)
			_ = a.B.C.D.E.F
		}
		// Depth > 3 untracked: a.B.C.Containers[i].SecurityContext (depth 4)
		_ = a.B.C.Containers[i].SecurityContext.X
	}
	if grid[i][j] != nil {
		_ = grid[i][j].X
	}
	if m[k].Ptr != nil {
		_ = m[k].Ptr.X
	}
}

// --- F2-03: Promoted field canonicalization via Selection.Index() ---

func f203PromotedFields(req *Req) {
	if req == nil {
		return
	}
	if req.Base.User != nil {
		_ = req.User.Name
	}
	if req.User != nil {
		_ = req.Base.User.Name
	}
}

// --- F2-07: Copy fact transfer, conversions, and must-equal aliases ---

func f207CopyAndMustEqualAliases(p *Item, req *Req, items []*Item, in *Config) {
	if p != nil {
		q1 := (*UItem)(p)
		_ = q1.X
		q2 := SPtr(p)
		_ = q2.X
	}
	q3 := (*UItem)(p)
	if q3 != nil {
		_ = p.X
	}
	q4 := p
	if q4 != nil {
		_ = p.X
	}
	ys := items
	if ys[0] != nil {
		_ = items[0].X
	}
	if req != nil {
		u := req.User
		if u != nil {
			_ = req.User.Name
		}
		r := req
		if r.User != nil {
			_ = req.User.Name
		}
		r.User = &User{}
		_ = req.User.Name
	}
	if req != nil {
		r := req
		if r.User == nil {
			r.User = &User{}
		}
		_ = req.User.Name
	}
	if in != nil && in.DB != nil {
		cfg := *in
		_ = cfg.DB.Host
	}
}

// --- F2-08: Composite literal and whole-struct init ---

func f208CompositeLiteralInit(x *Config) {
	cfg := &Config{DB: &DB{Host: "db"}}
	_ = cfg.DB.Host

	if x != nil {
		*x = Config{DB: &DB{Host: "db2"}}
		_ = x.DB.Host
	}
}

// --- F2-09: Container literals, empty maps, and clear(map) ---

func f209ContainerLiteralsAndMaps(c bool, other map[string]*Item) {
	m1 := map[string]*Item{"a": {Name: "ok"}}
	_ = m1["a"].Name

	xs := []*Item{{Name: "ok"}, nil}
	_ = xs[0].Name

	arr := [2]*Item{{Name: "ok"}, nil}
	_ = arr[0].Name

	for _, v := range []*Item{{Name: "a"}} {
		_ = v.Name
	}
	for _, v := range [2]*Item{{Name: "a"}, {Name: "b"}} {
		_ = v.Name
	}
	for _, v := range map[string]*Item{"a": {Name: "a"}} {
		_ = v.Name
	}

	m2 := make(map[string]*Item)
	m2["a"] = &Item{}
	for _, v := range m2 {
		_ = v.X
	}
	m3 := make(map[string]*Item, 4)
	m3["a"] = &Item{}
	for _, v := range m3 {
		_ = v.X
	}
	m4 := map[string]*Item{}
	m4["a"] = &Item{}
	for _, v := range m4 {
		_ = v.X
	}
	var mNil map[string]*Item
	for _, v := range mNil {
		_ = v.X
	}
	for _, v := range map[string]*Item(nil) {
		_ = v.X
	}

	m5 := map[string]*Item{"a": {}}
	clear(m5)
	m5["b"] = &Item{}
	for _, v := range m5 {
		_ = v.X
	}
	m6 := map[string]*Item{"a": nil}
	clear(m6)
	m6["b"] = &Item{}
	for _, v := range m6 {
		_ = v.X
	}
	m7 := map[string]*Item{"a": {}}
	m7Alias := m7
	if c {
		m7Alias = other
	}
	clear(m7Alias)
	for _, v := range m7 {
		_ = v.X
	}
}

// --- F2-10: Safe prefix reassignment ---

func f210PrefixReassignSafe(n, o *Node) {
	if n == nil || n.next == nil {
		return
	}
	n = &Node{next: &Node{}}
	_ = n.next.val

	if o != nil && o.next != nil {
		n = o
		_ = n.next.val
	}
	if n.next != nil && n.next.next != nil {
		n = n.next
		_ = n.val
		_ = n.next.val
	}
}

// --- F2-11 & F2-12: Map keys, comma-ok, and range must-equal aliases ---

func f211And212MapAndRangeSafe(m map[string]*Elem, req *Req, k string, items []*Item, p *[2]*Item, arr [2]*Item) {
	if req != nil && m != nil {
		m[req.ID] = &Elem{}
		m[req.ID].N = 1
		if m[req.ID] == nil {
			m[req.ID] = &Elem{}
		}
		m[req.ID].N++
	}
	if m[k] != nil {
		v := m[k]
		_ = v.X
	}
	if m != nil {
		m[k] = &Elem{}
		v := m[k]
		_ = v.X
	}
	if v, ok := m[k]; ok && v != nil {
		_ = m[k].X
	}
	for mk, mv := range m {
		if mv == nil {
			continue
		}
		_ = m[mk].X
	}
	for i, v := range items {
		if v == nil {
			continue
		}
		_ = items[i].Name
		items[i] = nil
	}
	if p != nil {
		for i, v := range p {
			if v == nil {
				continue
			}
			_ = p[i].Name
		}
	}
	for i, v := range arr {
		if v == nil {
			continue
		}
		_ = arr[i].Name
	}
}

// --- F2-15: Field-aliasing non-invalidation ---

func f215FieldAliasingSafe(a, b, q *Node) {
	if a == nil || b == nil || a.next == nil {
		return
	}
	b.next = &Node{}
	_ = a.next.val

	if q != nil {
		b.next = q
		_ = a.next.val
	}

	good := Config{DB: &DB{}}
	bad := good
	bad.DB = nil
	_ = good.DB.Host
}

// --- F2-16: Container state, distinct constants, Row-4a, complete init, safe reslice, append ---

func f216ContainerSafe(items []*Item, a, b []*Item, grid [][]*Item, m map[string]*Elem, s *Srv, other *Item, k, k2 string, i int, c bool) {
	if len(items) > 1 && items[1] != nil {
		items[0] = nil
		_ = items[1].X
	}
	if m["b"] != nil {
		delete(m, "a")
		m["a"] = nil
		_ = m["b"].X
	}
	if m != nil && m[k] != nil {
		m[k2] = &Elem{}
		_ = m[k].X
	}

	// Row-4a optimistic retention across fillSlice(xs).
	xs1 := []*Item{{}}
	fillSlice(xs1)
	_ = xs1[0].X
	_ = xs1[i].X
	for _, v := range xs1 {
		_ = v.X
	}
	xs2 := append([]*Item(nil), &Item{}, nil)
	fillSlice(xs2)
	_ = xs2[0].X

	// Complete hard constant-length init (including N=17 and address-taken value array).
	xs3 := make([]*Item, 2)
	xs3[0] = &Item{}
	xs3[1] = &Item{}
	for _, v := range xs3 {
		_ = v.X
	}
	_ = xs3[i].X

	var a17 [17]*Item
	a17[0] = &Item{}
	a17[1] = &Item{}
	a17[2] = &Item{}
	a17[3] = &Item{}
	a17[4] = &Item{}
	a17[5] = &Item{}
	a17[6] = &Item{}
	a17[7] = &Item{}
	a17[8] = &Item{}
	a17[9] = &Item{}
	a17[10] = &Item{}
	a17[11] = &Item{}
	a17[12] = &Item{}
	a17[13] = &Item{}
	a17[14] = &Item{}
	a17[15] = &Item{}
	a17[16] = &Item{}
	for _, v := range a17 {
		_ = v.X
	}

	var arr2 [2]*Item
	mutateArr(&arr2)
	arr2[0] = &Item{}
	arr2[1] = &Item{}
	for _, v := range arr2 {
		_ = v.X
	}

	// Complete soft constant-length init.
	c0, err0 := dial()
	if err0 != nil {
		return
	}
	c1, err1 := dial()
	if err1 != nil {
		return
	}
	conns2 := make([]*Conn, 2)
	conns2[0] = c0
	conns2[1] = c1
	for _, v := range conns2 {
		_ = v.X
	}
	_ = conns2[i].X

	// Unrelated fresh slice, directed co-source non-aliasing, partition idiom, copy non-aliasing.
	fresh := []*Item{{}}
	items[0] = nil
	for _, v := range fresh {
		_ = v.X
	}
	if a[0] != nil {
		cur := a
		if c {
			cur = b
		}
		_ = cur
		b[0] = nil
		_ = a[0].X
	}
	var good, bad []*Item
	for _, x := range items {
		if x != nil {
			good = append(good, x)
		} else {
			bad = append(bad, x)
		}
	}
	_ = bad
	for _, v := range good {
		_ = v.X
	}
	f1 := []*Item{{}}
	f2 := []*Item{{}}
	copy(f1, f2)
	f2[0] = nil
	for _, v := range f1 {
		_ = v.X
	}

	// Distinct constant outer grid slot and independent value-array range copy.
	if grid[0][0] != nil {
		grid[1][0] = nil
		_ = grid[0][0].X
	}
	arrGrid := [2][2]*Item{{&Item{}, &Item{}}, {&Item{}, &Item{}}}
	for _, row := range arrGrid {
		row[0] = nil
	}
	_ = arrGrid[0][0].X

	// Go 1.20+ [2]*Item(s) independent storage.
	src2 := []*Item{{}, {}}
	convArr := [2]*Item(src2)
	_ = convArr[0].X
	convArr[0] = nil
	_ = src2[0].X
	convArr[0] = &Item{}
	for _, v := range convArr {
		_ = v.X
	}

	// Direct self-append preserves existing [0, len) guards.
	if len(items) > 0 && items[0] != nil {
		items = append(items, &Item{})
		_ = items[0].Name
	}

	// Constant-length append slot 0 preserved across conditional append and NonTargetingOps.
	ap1 := append([]*Item(nil), &Item{}, nil)
	if c {
		ap1 = append(ap1, &Item{})
	}
	_ = ap1[0].X

	if s != nil {
		s.items = append([]*Item(nil), &Item{}, nil)
		s.mu.Lock()
		_ = s.items[0].X
		s.items = []*Item{{}}
		s.mu.Lock()
		_ = s.items[i].X
		for _, v := range s.items {
			_ = v.X
		}
	}

	// Shifted constant-bound safe reslice and classic in-place filter idiom.
	xs4 := make([]*Item, 4)
	xs4[0] = &Item{}
	xs4[1] = &Item{}
	for _, v := range xs4[:2] {
		_ = v.X
	}
	kept := items[:0]
	for _, x := range items {
		if x != nil {
			kept = append(kept, x)
		}
	}
	for _, v := range kept {
		_ = v.X
	}
	kept2 := append(items[:0], &Item{})
	_ = kept2[0].X
	for _, v := range kept2 {
		_ = v.X
	}

	// Non-componentwise loop join: entry hard + back-edge soft -> allElemsSoft.
	var loopConns []*Conn
	for range items {
		cn, err := dial()
		if err != nil {
			return
		}
		loopConns = append(loopConns, cn)
	}
	for _, cn := range loopConns {
		_ = cn.X
	}

	// Phase-0 unescaped local container pruning across NonTargetingOps.
	loc := []*Item{{}}
	log.Print()
	if loc[0] == nil {
		_ = other.X
	}
	out := []*Item{{}}
	out = out[:1]
	log.Print()
	if out[0] == nil {
		_ = other.X
	}
	lm := map[string]*Item{"a": {}}
	lm["a"] = &Item{}
	delete(lm, "b")
	log.Print()
	if lm["a"] == nil {
		_ = other.X
	}

	// Direct container copies & struct shallow-copied container field.
	h1 := Holder{Items: []*Item{{}}}
	h2 := h1
	for _, v := range h2.Items {
		_ = v.X
	}
}

// --- F2-17: Distinct constant &xs[0], NonTargetingOps, errors.As restore ---

func f217AddrNonTargetingAndErrorsAsRestore(xs []*Item, s *Srv, err error) {
	if len(xs) > 1 && xs[0] != nil && xs[1] != nil {
		p0 := &xs[0]
		_ = p0
		_ = xs[1].X
	}
	if s != nil && s.conn != nil {
		s.mu.Lock()
		_ = s.conn.X
	}
	// errors.As(err, &t): whenFalse restores t.Inner!
	type wrapErr struct {
		Inner *Inner
	}
	we1 := &wrapErr{Inner: &Inner{}}
	if !errors.As(err, &we1) {
		_ = we1.Inner.X
	}
	we2 := &wrapErr{Inner: &Inner{}}
	ok := errors.As(err, &we2)
	if !ok {
		_ = we2.Inner.X
	}
}

// --- F2-18 & F2-19: Method values & unevaluated array/pointer ops ---

func f218And219MethodValuesAndUnevaluated(s *Srv, o *Outer, vo ValOuter, arrPtr *[3]int, emptyPtr *[0]int, b *Box) {
	f1 := s.Handle
	_ = f1
	if o != nil {
		f2 := o.InnerMethod
		_ = f2
	}
	f3 := vo.InnerMethod
	_ = f3

	_ = len(arrPtr)
	_ = cap(arrPtr)
	_ = len(*arrPtr)
	_ = cap(*arrPtr)
	for i := range arrPtr {
		_ = i
	}
	for i, _ := range arrPtr {
		_ = i
	}
	for i, v := range emptyPtr {
		_, _ = i, v
	}
	_ = unsafe.Sizeof(*b)
}

// --- F2-20: Non-IIFE closure inheritance ---

func f220ClosureInheritanceSafe(p *Item, items []*Item, c *Srv) {
	// Direct go/defer argument inheritance (incl. post-defer mutation).
	if p != nil {
		go func(q *Item) {
			_ = q.X
		}(p)
		mut := p
		defer func(q *Item) {
			_ = q.X
		}(mut)
		mut = nil
		_ = mut
	}

	// Pre-creation IIFE write + non-IIFE read-only local.
	p2 := p
	if p2 == nil {
		func() { p2 = &Item{} }()
	}
	go func() {
		_ = p2.X
	}()

	// Bare-local must-equal alias inherited into non-IIFE closure.
	if p != nil {
		q := p
		go func() {
			if q != nil {
				_ = p.X
			}
		}()
	}

	// Field address-taking (c.mu.Lock()) does not address-take bare local c.
	if c != nil {
		c.mu.Lock()
		go func() {
			_ = c.items
		}()
	}

	// Companion (res, err) inherited into defer closure.
	res, err := dial()
	defer func() {
		if err == nil {
			_ = res.X
		}
	}()

	// Go 1.22+ loop-header := and loop-body locals.
	for _, v := range items {
		if v == nil {
			continue
		}
		go func() {
			_ = v.X
		}()
	}
	for idx := range items {
		u := items[idx]
		if u == nil {
			continue
		}
		go func() {
			_ = u.X
		}()
	}

	// Read-only captured all-non-nil slice.
	ro := []*Item{{}}
	go func() {
		for _, v := range ro {
			_ = v.X
		}
	}()

	// Exact constant-index closure write preserves untouched sibling slot.
	xs := []*Item{{}, {}}
	go func() {
		xs[0] = lookupItem()
	}()
	_ = xs[1].X
}

// --- F2-21: Named-result defer 3-step (valState, errState) ---

func f221NamedDeferAllHard() (c *Conn, err error) {
	c = &Conn{}
	defer func() {
		if err != nil {
			c.Close()
			c = nil
		}
	}()
	err = c.Dial()
	return c, err
}

func f221NamedDeferEarlyNakedReturn(skip bool) (c *Conn, err error) {
	defer func() {
		if err != nil {
			c.Close()
		}
	}()
	if skip {
		return
	}
	c = &Conn{}
	err = maybeErr()
	return
}

func f221NamedDeferErrNilSentinels(mode int) (c *Conn, err error) {
	defer func() {
		if err == nil {
			err = c.Ping()
		}
	}()
	switch mode {
	case 1:
		return nil, errLocalSent
	case 2:
		return nil, io.EOF
	case 3:
		return nil, errors.New("boom")
	case 4:
		return nil, fmt.Errorf("wrap: %w", io.EOF)
	case 5:
		return nil, errors.Join(nil, io.EOF)
	case 6:
		return nil, &MyErr{Msg: "m"}
	case 7:
		return nil, new(MyErr)
	case 8:
		c, err = dial()
		if err != nil {
			return nil, err
		}
		return c, nil
	default:
		return dial()
	}
}

func f221NamedDeferStoredCleanup() (c *Conn, err error) {
	cleanup := func() {
		if err == nil {
			_ = c.fd
		}
	}
	defer cleanup()
	return dial()
}

// --- F2-22a: Same-function defer does not disqualify sync stored closure ---

func f222SyncStoredClosureExemptFromDefer() {
	c := &Conn{}
	defer func() {
		c = nil
	}()
	g := func() {
		_ = c.X
	}
	g()
}

// --- F2-23: Unexported pkg vars & all 4 map-base non-nil proofs ---

func f223PkgVarsAndMapBaseProofs(m1, m2, m3, m4, m5, mNil map[string]string, mp map[string]*Item, other *Item, k string) {
	// Unexported guaranteed non-nil pkg vars (immune to NonTargetingOps).
	_ = defaultCfg.DB
	defaultMap["x"] = 1
	defaultLit["y"] = 2
	_ = defaultNew.X
	log.Print()
	if defaultCfg == nil {
		_ = other.X
	}

	// Safe non-panicking map ops on nil maps.
	_ = mNil[k]
	_, _ = mNil[k]
	_ = len(mNil)
	delete(mNil, k)
	clear(mNil)
	for range mNil {
	}

	// Proof 1: make / composite literal.
	mk := make(map[string]int)
	mk[k] = 1
	ml := map[string]int{}
	ml[k] = 1

	// Proof 2: explicit nil guard.
	if m1 != nil {
		m1[k] = "v"
	}

	// Proof 3: non-zero length proofs (all 4 forms).
	if len(m2) > 0 {
		m2[k] = "v"
	}
	if len(m3) != 0 {
		m3[k] = "v"
	}
	if len(m4) >= 1 {
		m4[k] = "v"
	}
	if 0 < len(m5) {
		m5[k] = "v"
	}

	// Proof 4: for range m, ok == true, and m[k] != nil.
	for rk := range m1 {
		m1[rk] = "trimmed"
	}
	if _, ok := m1[k]; ok {
		m1[k] = "updated"
	}
	if mp[k] != nil {
		mp[k] = &Item{}
	}
}
