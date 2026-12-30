package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
)

func TestIsStdlibNonNilFunc(t *testing.T) {
	makeFn := func(pkgPath, name string, withRecv bool) *types.Func {
		pkg := types.NewPackage(pkgPath, "p")
		var recv *types.Var
		if withRecv {
			recv = types.NewVar(token.NoPos, pkg, "r", types.NewPointer(types.Typ[types.Int]))
		}
		sig := types.NewSignatureType(recv, nil, nil, nil, nil, false)
		return types.NewFunc(token.NoPos, pkg, name, sig)
	}

	positive := [][2]string{
		{"log/slog", "Default"},
		{"log", "Default"},
		{"net/http", "NewServeMux"},
		{"bytes", "NewBuffer"},
		{"bytes", "NewBufferString"},
		{"bytes", "NewReader"},
		{"strings", "NewReader"},
		{"strings", "NewReplacer"},
		{"sync", "NewCond"},
		{"regexp", "MustCompile"},
		{"regexp", "MustCompilePOSIX"},
		{"context", "Background"},
		{"context", "TODO"},
		{"errors", "New"},
		{"fmt", "Errorf"},
		{"time", "NewTimer"},
		{"time", "NewTicker"},
		{"bufio", "NewReader"},
		{"bufio", "NewReaderSize"},
		{"bufio", "NewWriter"},
		{"bufio", "NewWriterSize"},
		{"bufio", "NewScanner"},
		{"flag", "NewFlagSet"},
		{"encoding/json", "NewEncoder"},
		{"encoding/json", "NewDecoder"},
		{"example.com/app/vendor/log/slog", "Default"},
	}
	for _, tc := range positive {
		t.Run("pos/"+tc[0]+"."+tc[1], func(t *testing.T) {
			fn := makeFn(tc[0], tc[1], false)
			if !IsStdlibNonNilFunc(fn) {
				t.Errorf("IsStdlibNonNilFunc(%s.%s) = false, want true", tc[0], tc[1])
			}
		})
	}

	negative := []struct {
		name string
		fn   *types.Func
	}{
		{"nil_func", nil},
		{"nil_pkg", types.NewFunc(token.NoPos, nil, "Default", types.NewSignatureType(nil, nil, nil, nil, nil, false))},
		{"method_recv", makeFn("log/slog", "Default", true)},
		{"http_new_request", makeFn("net/http", "NewRequest", false)},
		{"regexp_compile", makeFn("regexp", "Compile", false)},
		{"slog_new", makeFn("log/slog", "New", false)},
		{"bytes_equal", makeFn("bytes", "Equal", false)},
		{"unknown_pkg", makeFn("example.com/custom", "Default", false)},
	}
	for _, tc := range negative {
		t.Run("neg/"+tc.name, func(t *testing.T) {
			if IsStdlibNonNilFunc(tc.fn) {
				t.Errorf("IsStdlibNonNilFunc(%s) = true, want false", tc.name)
			}
		})
	}
}

func TestPkgSummaryEdgeCases(t *testing.T) {
	var nilSum *pkgSummary
	if nilSum.isNilSafeReceiver(nil) {
		t.Error("nil pkgSummary.isNilSafeReceiver = true, want false")
	}
	if nilSum.hasNonNilReturn(nil, 0) {
		t.Error("nil pkgSummary.hasNonNilReturn = true, want false")
	}
	empty := buildPkgSummary(nil)
	if empty == nil || len(empty.nilSafeReceivers) != 0 || len(empty.nonNilReturnPos) != 0 {
		t.Fatalf("buildPkgSummary(nil) = %+v, want empty summary", empty)
	}
	emptyPass := buildPkgSummary(&analysis.Pass{Files: []*ast.File{nil}})
	if emptyPass == nil || len(emptyPass.nilSafeReceivers) != 0 {
		t.Fatalf("buildPkgSummary(nil TypesInfo) = %+v, want empty summary", emptyPass)
	}
	pkg := types.NewPackage("p", "p")
	fn := types.NewFunc(token.NoPos, pkg, "F", types.NewSignatureType(nil, nil, nil, nil, nil, false))
	empty.nonNilReturnPos[fn] = 1
	if empty.hasNonNilReturn(fn, -1) || empty.hasNonNilReturn(fn, 64) {
		t.Error("hasNonNilReturn accepted out-of-range position")
	}
	if !empty.hasNonNilReturn(fn, 0) {
		t.Error("hasNonNilReturn(fn, 0) = false, want true")
	}
	if isGuaranteedNonNilExprWithSummary(nil, nil, empty) {
		t.Error("isGuaranteedNonNilExprWithSummary(nil, nil, empty) = true, want false")
	}
	if isProvablyNonNilErrExprWithSummary(nil, nil, nil, empty) {
		t.Error("isProvablyNonNilErrExprWithSummary(nil, nil, nil, empty) = true, want false")
	}
	var nilFlow *funcFlow
	if nilFlow.isGuaranteedNonNilExpr(nil) || nilFlow.isGuaranteedNonNilMultiReturnSlot(nil, 0) ||
		nilFlow.isProvablyNonNilErrExpr(nil) || nilFlow.isNilSafeDirectMethodCall(nil, true) {
		t.Error("nil *funcFlow summary helpers must return false")
	}
}

func TestPkgSummaryNilSafeReceivers(t *testing.T) {
	files := map[string]string{
		"nilsafe/nilsafe.go": `package nilsafe

import "log"

type nameList struct {
	names map[string]bool
}

func (l *nameList) has(name string) bool {
	return l != nil && l.names[name]
}

func (l *nameList) isEmpty() bool {
	return l == nil || len(l.names) == 0
}

func (l *nameList) hasOrFallback(name string, fallback bool) bool {
	return (l != nil && l.names[name]) || fallback
}

func (l *nameList) hasWithArg(arg *Arg) bool {
	if l == nil {
		return false
	}
	if arg == nil {
		return false
	}
	return l.names[arg.Name]
}

type Arg struct{ Name string }

type Allocation struct {
	Name  string
	Empty bool
}

func (a *Allocation) Clone() *Allocation {
	if a == nil {
		return nil
	}
	return &Allocation{Name: a.Name}
}

func (a *Allocation) CloneNonEmpty() *Allocation {
	if a == nil || a.Empty {
		return nil
	}
	return &Allocation{Name: a.Name}
}

func (a *Allocation) CloneNegated() *Allocation {
	if !(a != nil && !a.Empty) {
		return nil
	}
	return &Allocation{Name: a.Name}
}

func (a *Allocation) CloneNestedReturn(flag bool) *Allocation {
	if a == nil {
		if flag {
			return nil
		} else {
			return &Allocation{}
		}
	}
	return &Allocation{Name: a.Name}
}

func (a *Allocation) Touch() {
	if a != nil {
		a.Name = "touched"
	}
}

func (a *Allocation) TouchElseReturn() {
	if a != nil {
		a.Name = "touched"
	} else {
		return
	}
	_ = a.Name
}

func (a *Allocation) LeadingCheck(prefix string) string {
	if prefix == "" {
		return ""
	}
	if a == nil {
		return ""
	}
	return prefix + a.Name
}

func (a *Allocation) TouchAndReturnSelf() *Allocation {
	if a != nil {
		a.Name = "ok"
	}
	return a
}

func (a *Allocation) InitSafeGuard(flag bool) int {
	if x := 1; a == nil {
		_ = x
		_ = a
		return 0
	}
	return len(a.Name)
}

func (a *Allocation) RightDisjGuard(flag bool) int {
	if flag || a == nil {
		return 0
	}
	return len(a.Name)
}

func (a *Allocation) RightConjGuard(flag bool) {
	if flag && a != nil {
		a.Name = "ok"
	}
}

func (a *Allocation) NegatedReturn() bool {
	return !(a == nil || a.Empty)
}

func (a *Allocation) DoubleNegatedReturn() bool {
	return !!(a != nil && !a.Empty)
}

func (a *Allocation) SafeAfterGuard(flag bool) int {
	if a == nil {
		return 0
	}
	if flag {
		goto done
	}
	_ = a.Name
done:
	return len(a.Name)
}

func (a *Allocation) SafeElseReturnGoto(flag bool) int {
	if a != nil {
		if flag {
			goto done
		}
		_ = a.Name
	} else {
		return 0
	}
done:
	return len(a.Name)
}

type Editor struct{ Val int }

func (e *Editor) toEval() int {
	if e == nil {
		return 0
	}
	return e.Val
}

type Node struct {
	Editor *Editor
}

type GenericBox[T any] struct {
	ok  bool
	val T
}

func (b *GenericBox[T]) Has() bool {
	return b != nil && b.ok
}

type OuterEmbed struct {
	*nameList
}

// Negative (non-nil-safe) methods.
type Bad struct{ X int }

func (b *Bad) Empty()     {}
func (b *Bad) Self() *Bad { return b }
func (b *Bad) PanicOnNil() {
	if b == nil {
		panic("nil")
	}
	_ = b.X
}
func (b *Bad) LogNoReturn() {
	if b == nil {
		log.Print("nil")
	}
}

//nolint:nilguard
func (b *Bad) DerefBeforeReturn() {
	if b == nil {
		_ = b.X
		return
	}
}

//nolint:nilguard
func (b *Bad) DeferBeforeCheck() {
	defer func() { _ = b.X }()
	if b == nil {
		return
	}
}

//nolint:nilguard
func (b *Bad) TrailingDeref() {
	if b != nil {
		b.X = 1
	}
	_ = b.X
}

//nolint:nilguard
func (b *Bad) ElseDeref() {
	if b != nil {
		b.X = 1
	} else {
		_ = b.X
	}
}

//nolint:nilguard
func (b *Bad) InitDeref() {
	if x := b.X; b == nil {
		_ = x
		return
	}
}

//nolint:nilguard
func (b *Bad) WrongOrderAnd() bool {
	return b.X > 0 && b != nil
}

//nolint:nilguard
func (b *Bad) WrongOpOr() bool {
	return b != nil || b.X > 0
}
func (b *Bad) ShadowedRecv() {
	{
		b := &Bad{}
		if b == nil {
			return
		}
		_ = b.X
	}
}

//nolint:nilguard
func (b *Bad) GotoBypass(skip bool) int {
	if skip {
		goto use
	}
	if b == nil {
		return 0
	}
use:
	return b.X
}

//nolint:nilguard
func (b *Bad) GotoInsideGuard(flag bool) int {
	if b == nil {
		if flag {
			goto use
		}
		return 0
	}
use:
	return b.X
}

//nolint:nilguard
func (b *Bad) GotoPastNotNil(flag bool) int {
	if flag {
		goto use
	}
	if b != nil {
		return b.X
	}
	return 0
use:
	return b.X
}

//nolint:nilguard
func (b *Bad) GotoInElseReturn(flag bool) int {
	if b != nil {
		return b.X
	} else {
		if flag {
			goto use
		}
		return 0
	}
use:
	return b.X
}

func getList() *nameList { return nil }

func PositiveNilSafeCalls(
	l *nameList,
	a *Allocation,
	n *Node,
	gb *GenericBox[int],
	arg *Arg,
) {
	_ = l.has("k")
	_ = l.isEmpty()
	_ = l.hasOrFallback("k", true)
	_ = getList().has("k")
	_ = a.Clone()
	_ = a.CloneNonEmpty()
	_ = a.CloneNegated()
	_ = a.CloneNestedReturn(true)
	a.Touch()
	a.TouchElseReturn()
	_ = a.LeadingCheck("p")
	_ = a.TouchAndReturnSelf()
	_ = a.InitSafeGuard(true)
	_ = a.RightDisjGuard(false)
	a.RightConjGuard(true)
	_ = a.NegatedReturn()
	_ = a.DoubleNegatedReturn()
	_ = a.SafeAfterGuard(true)
	_ = a.SafeElseReturnGoto(true)
	_ = gb.Has()

	if n != nil {
		_ = n.Editor.toEval()
	}
	if arg != nil {
		_ = l.hasWithArg(arg)
	}
}

func NegativeNilSafeCases(
	l *nameList,
	n *Node,
	outer *OuterEmbed,
	arg *Arg,
	b *Bad,
) {
	// Calling nil-safe method must NOT prove l != nil or mark postReportNonNil!
	_ = l.has("k")
	_ = l.names["k"] // want "unguarded use of pointer \"l\""

	// Arguments to nil-safe method must still be checked!
	_ = l.hasWithArg(&Arg{Name: arg.Name}) // want "unguarded use of pointer \"arg\""

	// Unchecked outer pointer on n.Editor.toEval() must still flag n!
	_ = n.Editor.toEval() // want "unguarded use of pointer \"n\""

	// Promoted method through embedded pointer dereferences outer -> must still flag outer!
	_ = outer.has("k") // want "unguarded use of pointer \"outer\""

	// Explicit dereference (*l).has("k") panics before calling has -> must still flag l!
	var l2 *nameList
	_ = (*l2).has("k") // want "unguarded use of pointer \"l2\""

	// Non-nil-safe methods must still flag receiver b!
	b.Empty() // want "unguarded use of pointer \"b\""
	var b2 *Bad
	_ = b2.Self() // want "unguarded use of pointer \"b2\""
	var b3 *Bad
	b3.PanicOnNil() // want "unguarded use of pointer \"b3\""
	var b4 *Bad
	b4.LogNoReturn() // want "unguarded use of pointer \"b4\""
	var b5 *Bad
	b5.ShadowedRecv() // want "unguarded use of pointer \"b5\""
	var b6 *Bad
	b6.DerefBeforeReturn() // want "unguarded use of pointer \"b6\""
	var b7 *Bad
	b7.DeferBeforeCheck() // want "unguarded use of pointer \"b7\""
	var b8 *Bad
	b8.TrailingDeref() // want "unguarded use of pointer \"b8\""
	var b9 *Bad
	b9.ElseDeref() // want "unguarded use of pointer \"b9\""
	var b10 *Bad
	b10.InitDeref() // want "unguarded use of pointer \"b10\""
	var b11 *Bad
	_ = b11.WrongOrderAnd() // want "unguarded use of pointer \"b11\""
	var b12 *Bad
	_ = b12.WrongOpOr() // want "unguarded use of pointer \"b12\""
	var b13 *Bad
	_ = b13.GotoBypass(true) // want "unguarded use of pointer \"b13\""
	var b14 *Bad
	_ = b14.GotoInsideGuard(true) // want "unguarded use of pointer \"b14\""
	var b15 *Bad
	_ = b15.GotoPastNotNil(true) // want "unguarded use of pointer \"b15\""
	var b16 *Bad
	_ = b16.GotoInElseReturn(true) // want "unguarded use of pointer \"b16\""
}
`,
	}

	dir := writeTestFiles(t, files)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run(mode, func(t *testing.T) {
			analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "nilsafe")
		})
	}
}

func TestPkgSummaryNonNilReturnsAndStdlibGetters(t *testing.T) {
	files := map[string]string{
		"nonnilret/nonnilret.go": `package nonnilret

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"flag"
	"log"
	"log/slog"
	"net/http"
	"regexp"
	"strings"
	"sync"
	"time"
)

type Catalog struct {
	Name string
}

func (c *Catalog) init() {
	if c != nil {
		c.Name = "init"
	}
}

func NewCatalog() *Catalog {
	c := &Catalog{}
	c.init()
	return c
}

func NewCatalogWrapper() *Catalog {
	return NewCatalog()
}

func NewCatalogReassigned(cond bool) *Catalog {
	c := &Catalog{Name: "a"}
	if cond {
		c = &Catalog{Name: "b"}
	}
	return c
}

func NewCatalogPanicBranch(ok bool) *Catalog {
	if !ok {
		panic("not ok")
	}
	return new(Catalog)
}

func NewCatalogMap() map[string]*Catalog {
	m := make(map[string]*Catalog)
	return m
}

type callRecord struct {
	ID string
}

func newCallRecord(ctx context.Context) (context.Context, *callRecord) {
	rec := &callRecord{ID: "1"}
	return ctx, rec
}

func wrapCallRecord(ctx context.Context) (context.Context, *callRecord) {
	return newCallRecord(ctx)
}

func newCallRecordViaLocal(ctx context.Context) (context.Context, *callRecord) {
	c, r := newCallRecord(ctx)
	return c, r
}

type Box[T any] struct{ Val T }

func NewBox[T any](v T) *Box[T] {
	return &Box[T]{Val: v}
}

var pkgDefaultCat = NewCatalog()

// Negative controls (MUST NOT be marked guaranteed non-nil).
func clearCat(c **Catalog) {
	if c != nil {
		*c = nil
	}
}

func maybeCatalog(cond bool) *Catalog {
	if cond {
		return &Catalog{}
	}
	return nil
}

func zeroInitLocal(cond bool) *Catalog {
	var c *Catalog
	if cond {
		c = &Catalog{}
	}
	return c
}

func addrTakenLocal() *Catalog {
	c := &Catalog{}
	clearCat(&c)
	return c
}

func closureMutLocal() *Catalog {
	c := &Catalog{}
	fn := func() { c = nil }
	fn()
	return c
}

func cycleA() *Catalog { return cycleB() }
func cycleB() *Catalog { return cycleA() }

func panicOnly() *Catalog {
	panic("todo")
}

type NamedCat *Catalog

func NewNamedCatalog() NamedCat {
	return NamedCat(NewCatalog())
}

func fromMapLookup(m map[string]*Catalog) *Catalog {
	c, _ := m["k"]
	return c
}

func fromRange(xs []*Catalog) *Catalog {
	for _, c := range xs {
		return c
	}
	return &Catalog{}
}

func fromTypeSwitch(x any) *Catalog {
	switch c := x.(type) {
	case *Catalog:
		return c
	}
	return &Catalog{}
}

func openErrPair() (*Catalog, error) {
	return &Catalog{}, nil
}

func PositiveNonNilConstructors(
	nextCat *Catalog,
	logger *slog.Logger,
	rec *callRecord,
	ctx context.Context,
	mu *sync.Mutex,
	cond bool,
) {
	if nextCat == nil {
		nextCat = NewCatalog()
	}
	_ = nextCat.Name

	cat2 := NewCatalogWrapper()
	_ = cat2.Name

	cat3 := NewCatalogReassigned(cond)
	_ = cat3.Name

	cat4 := NewCatalogPanicBranch(cond)
	_ = cat4.Name

	m := NewCatalogMap()
	m["a"] = cat2
	NewCatalogMap()["b"] = cat2

	_ = pkgDefaultCat.Name

	if logger == nil {
		logger = slog.Default()
	}
	logger.Info("ready")

	_ = log.Default().Flags()
	_ = http.NewServeMux()
	_ = bytes.NewBuffer(nil).Len()
	_ = bytes.NewBufferString("hi").Len()
	_ = bytes.NewReader(nil).Len()
	_ = strings.NewReader("hi").Len()
	_ = strings.NewReplacer("a", "b").Replace("a")
	if mu != nil {
		_ = sync.NewCond(mu).L
	}
	_ = regexp.MustCompile("a").String()
	_ = regexp.MustCompilePOSIX("a").String()
	_ = time.NewTimer(time.Second).C
	_ = time.NewTicker(time.Second).C
	_ = bufio.NewReader(strings.NewReader("a")).Buffered()
	_ = bufio.NewReaderSize(strings.NewReader("a"), 16).Buffered()
	_ = bufio.NewWriter(bytes.NewBuffer(nil)).Buffered()
	_ = bufio.NewWriterSize(bytes.NewBuffer(nil), 16).Buffered()
	_ = bufio.NewScanner(strings.NewReader("a")).Err()
	_ = flag.NewFlagSet("f", flag.ContinueOnError).Name()
	_ = json.NewEncoder(bytes.NewBuffer(nil)).Encode(1)
	_ = json.NewDecoder(strings.NewReader("{}")).Buffered()

	if rec == nil {
		_, rec = newCallRecord(ctx)
	}
	_ = rec.ID

	_, rec2 := wrapCallRecord(ctx)
	_ = rec2.ID

	_, rec3 := newCallRecordViaLocal(ctx)
	_ = rec3.ID

	b := NewBox[int](42)
	_ = b.Val

	nc := NewNamedCatalog()
	_ = (*Catalog)(nc).Name
}

func NegativeNonNilConstructors(cat, c1, c2, c3, c4, c5, c7, c8, c9 *Catalog, m map[string]*Catalog, xs []*Catalog, x any, cond bool) {
	if cat == nil {
		cat = maybeCatalog(cond)
	}
	_ = cat.Name // want "possibly unguarded use of pointer \"cat\""

	if c1 == nil {
		c1 = zeroInitLocal(cond)
	}
	_ = c1.Name // want "possibly unguarded use of pointer \"c1\""

	if c2 == nil {
		c2 = addrTakenLocal()
	}
	_ = c2.Name // want "possibly unguarded use of pointer \"c2\""

	if c3 == nil {
		c3 = closureMutLocal()
	}
	_ = c3.Name // want "possibly unguarded use of pointer \"c3\""

	if c4 == nil {
		c4 = cycleA()
	}
	_ = c4.Name // want "possibly unguarded use of pointer \"c4\""

	if c5 == nil {
		c5 = panicOnly()
	}
	_ = c5.Name // want "possibly unguarded use of pointer \"c5\""

	if c7 == nil {
		c7 = fromMapLookup(m)
	}
	_ = c7.Name // want "possibly unguarded use of pointer \"c7\""

	if c8 == nil {
		c8 = fromRange(xs)
	}
	_ = c8.Name // want "possibly unguarded use of pointer \"c8\""

	if c9 == nil {
		c9 = fromTypeSwitch(x)
	}
	_ = c9.Name // want "possibly unguarded use of pointer \"c9\""

	// Multi-return error-returning function must STILL enforce err checks!
	c6, _ := openErrPair()
	_ = c6.Name // want "unguarded use of pointer \"c6\" \\(result of error-returning call\\)"
}
`,
	}

	dir := writeTestFiles(t, files)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run(mode, func(t *testing.T) {
			analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "nonnilret")
		})
	}
}

func TestPkgSummaryDeferRecoverPtrRecvAndErrorsJoin(t *testing.T) {
	files := map[string]string{
		"summaryedge/edge.go": `package summaryedge

import (
	"context"
	"errors"
	"sync"
	"time"
)

type S struct{ X int }

func openPair() (*S, error)            { return &S{}, nil }
func swallowPanic()                    { _ = recover() }
func overwriteCancel(c *context.CancelFunc) {
	if c != nil {
		*c = func() { _ = recover() }
	}
}

// Finding 1: deferred named-result mutation and recovered panics MUST NOT be summarized non-nil.
func deferredClearNamedPtr() (p *S) {
	defer func() { p = nil }()
	return &S{}
}

func deferredClearNamedErr() (err error) {
	defer func() { err = nil }()
	return errors.New("boom")
}

func deferredRecoverNamedPtr() (p *S) {
	defer func() { _ = recover() }()
	panic("boom")
	return &S{}
}

func deferredRecoverUnnamedPtr() *S {
	defer func() { _ = recover() }()
	panic("boom")
	return &S{}
}

func deferredHelperRecover() *S {
	defer swallowPanic()
	panic("boom")
	return &S{}
}

func deferredCustomCancelFuncRecover() *S {
	var cancel context.CancelFunc = func() { _ = recover() }
	defer cancel()
	panic("boom")
	return &S{}
}

func deferredParamCancelFunc(cancel context.CancelFunc) *S {
	defer cancel()
	panic("boom")
	return &S{}
}

func deferredReassignedCancelFunc(ctx context.Context) *S {
	_, cancel := context.WithCancel(ctx)
	cancel = func() { _ = recover() }
	defer cancel()
	panic("boom")
	return &S{}
}

func deferredAddrTakenCancelFunc(ctx context.Context) *S {
	_, cancel := context.WithCancel(ctx)
	overwriteCancel(&cancel)
	defer cancel()
	panic("boom")
	return &S{}
}

func deferredClosureMutCancelFunc(ctx context.Context) *S {
	_, cancel := context.WithCancel(ctx)
	func() { cancel = func() { _ = recover() } }()
	defer cancel()
	panic("boom")
	return &S{}
}

// Positive controls: unnamed result with non-recovering stdlib defer,
// genuine context.WithCancel/WithTimeout defer, and named result without defer.
func safeMutexDefer() *S {
	var mu sync.Mutex
	mu.Lock()
	defer mu.Unlock()
	return &S{}
}

func safeContextCancelDefer(ctx context.Context) *S {
	_, cancel := context.WithCancel(ctx)
	defer cancel()
	return &S{}
}

func safeContextTimeoutDefer(ctx context.Context) *S {
	_, cancel := context.WithTimeout(ctx, time.Second)
	defer cancel()
	return &S{}
}

func namedNoDefer() (p *S) {
	return &S{}
}

// Finding 5: implicit address-taking by pointer-receiver calls on non-pointer locals.
type DropMap map[int]int

func (m *DropMap) Drop() {
	if m != nil {
		*m = nil
	}
}

func makeDroppedMap() DropMap {
	m := DropMap{}
	m.Drop()
	return m
}

func makeDroppedMapMethodVal() DropMap {
	m := DropMap{}
	fn := m.Drop
	fn()
	return m
}

// Finding 3: errors.Join with variadic ellipsis MUST NOT be accepted as guaranteed non-nil.
func wrapJoinEllipsis() error {
	return errors.Join([]error{nil}...)
}

func wrapJoinSlice(errs []error) error {
	return errors.Join(errs...)
}

// Positive control: non-variadic errors.Join with at least one provably non-nil arg.
func wrapJoinLiteral() error {
	return errors.Join(nil, errors.New("guaranteed"))
}

func CheckSummarySoundness(p1, p2, p3, p4, p5, p6, p7, p8, p9 *S, m1, m2 DropMap, errs []error, ctx context.Context, cancel context.CancelFunc) {
	// Positive controls remain summarized non-nil.
	var ok1 *S
	if ok1 == nil {
		ok1 = safeMutexDefer()
	}
	_ = ok1.X

	var ok2 *S
	if ok2 == nil {
		ok2 = namedNoDefer()
	}
	_ = ok2.X

	var ok3 *S
	if ok3 == nil {
		ok3 = safeContextCancelDefer(ctx)
	}
	_ = ok3.X

	var ok4 *S
	if ok4 == nil {
		ok4 = safeContextTimeoutDefer(ctx)
	}
	_ = ok4.X

	if r, err := openPair(); true {
		if err != nil {
			err = wrapJoinLiteral()
		}
		if err == nil {
			_ = r.X
		}
	}

	// Finding 1 negative controls: MUST report in BOTH default and strict modes.
	if p1 == nil {
		p1 = deferredClearNamedPtr()
	}
	_ = p1.X // want "possibly unguarded use of pointer \"p1\""

	if p2 == nil {
		p2 = deferredRecoverNamedPtr()
	}
	_ = p2.X // want "possibly unguarded use of pointer \"p2\""

	if p3 == nil {
		p3 = deferredRecoverUnnamedPtr()
	}
	_ = p3.X // want "possibly unguarded use of pointer \"p3\""

	if p4 == nil {
		p4 = deferredHelperRecover()
	}
	_ = p4.X // want "possibly unguarded use of pointer \"p4\""

	if p5 == nil {
		p5 = deferredCustomCancelFuncRecover()
	}
	_ = p5.X // want "possibly unguarded use of pointer \"p5\""

	if p6 == nil {
		p6 = deferredParamCancelFunc(cancel)
	}
	_ = p6.X // want "possibly unguarded use of pointer \"p6\""

	if p7 == nil {
		p7 = deferredReassignedCancelFunc(ctx)
	}
	_ = p7.X // want "possibly unguarded use of pointer \"p7\""

	if p8 == nil {
		p8 = deferredAddrTakenCancelFunc(ctx)
	}
	_ = p8.X // want "possibly unguarded use of pointer \"p8\""

	if p9 == nil {
		p9 = deferredClosureMutCancelFunc(ctx)
	}
	_ = p9.X // want "possibly unguarded use of pointer \"p9\""

	if r, err := openPair(); true {
		if err != nil {
			err = deferredClearNamedErr()
		}
		if err == nil {
			_ = r.X // want "unguarded use of pointer \"r\""
		}
	}

	// Finding 5 negative controls: DropMap mutated via pointer-receiver call/method value.
	if m1 == nil {
		m1 = makeDroppedMap()
	}
	m1[1] = 2 // want "possibly unguarded write to map \"m1\""

	if m2 == nil {
		m2 = makeDroppedMapMethodVal()
	}
	m2[1] = 2 // want "possibly unguarded write to map \"m2\""

	// Finding 3 negative controls: errors.Join with ... ellipsis (direct and via wrappers).
	if r, err := openPair(); true {
		if err != nil {
			err = errors.Join([]error{nil}...)
		}
		if err == nil {
			_ = r.X // want "unguarded use of pointer \"r\""
		}
	}

	if r, err := openPair(); true {
		if err != nil {
			err = wrapJoinEllipsis()
		}
		if err == nil {
			_ = r.X // want "unguarded use of pointer \"r\""
		}
	}

	if r, err := openPair(); true {
		if err != nil {
			err = wrapJoinSlice(errs)
		}
		if err == nil {
			_ = r.X // want "unguarded use of pointer \"r\""
		}
	}
}
`,
	}

	dir := writeTestFiles(t, files)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run(mode, func(t *testing.T) {
			res := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: strict}), "summaryedge")
			if strict {
				assertDefaultSubsetOfStrict(t, res[0].Pass, res[0].Diagnostics)
			}
		})
	}
}
