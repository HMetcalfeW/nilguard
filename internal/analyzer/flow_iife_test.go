package analyzer

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
)

func TestAdoptIIFEExitStateDropsAllLocalDefs(t *testing.T) {
	pkg := types.NewPackage("example.com/iifetest", "iifetest")
	intTyp := types.Typ[types.Int]
	newVar := func(name string) *types.Var {
		return types.NewVar(token.NoPos, pkg, name, intTyp)
	}

	outerP := newVar("p")
	outerQ := newVar("q")
	outerReset := newVar("reset")
	outerRun := newVar("run")
	outerH := newVar("h")
	outerH2 := newVar("h2")
	outerBox := newVar("outerBox")
	outerExt := newVar("ext")

	localInner := newVar("inner")
	localFactory := newVar("factory")
	localSrv1 := newVar("srv1")
	localSrv2 := newVar("srv2")
	localBox := newVar("localBox")
	localSelf := newVar("self")
	localPP := newVar("localPP")

	localDefs := map[types.Object]bool{
		localInner:   true,
		localFactory: true,
		localSrv1:    true,
		localSrv2:    true,
		localBox:     true,
		localSelf:    true,
		localPP:      true,
	}

	parent := &funcFlow{
		paths:                 newPathTable(),
		mutVars:               newPathTable(),
		refKeys:               newHolderKeyTable(),
		closureMutates:        make(map[*ast.FuncLit]bitSet),
		closureErrorsAsWrites: make(map[*ast.FuncLit]bitSet),
		closureNonNilWrites:   make(map[*ast.FuncLit]bitSet),
	}
	sub := &funcFlow{
		paths:                 newPathTable(),
		mutVars:               newPathTable(),
		refKeys:               newHolderKeyTable(),
		closureMutates:        make(map[*ast.FuncLit]bitSet),
		closureErrorsAsWrites: make(map[*ast.FuncLit]bitSet),
		closureNonNilWrites:   make(map[*ast.FuncLit]bitSet),
	}

	pID := sub.mutVars.internVar(outerP)
	qID := sub.mutVars.internVar(outerQ)
	var pSet, qSet bitSet
	pSet.set(pID)
	qSet.set(qID)

	exit := flowState{reachable: true}
	var extRef bitSet
	extRef.set(sub.refKeys.internKey(holderKey{root: outerExt}))
	exit.addHolderTaint(holderKey{root: localInner}, holderTaint{mut: pSet, refs: extRef})

	var innerRef bitSet
	innerRef.set(sub.refKeys.internKey(holderKey{root: localInner}))
	exit.addHolderTaint(holderKey{root: localFactory}, holderTaint{
		returns: &holderTaint{refs: innerRef},
	})

	var factoryRef, localPPRef bitSet
	factoryRef.set(sub.refKeys.internKey(holderKey{root: localFactory}))
	localPPRef.set(sub.refKeys.internKey(holderKey{root: localPP}))
	exit.addAddrHolders(holderKey{root: localPP}, qSet)

	var outerBoxAlias bitSet
	outerBoxAlias.set(sub.refKeys.internKey(holderKey{root: outerBox}))
	exit.addHolderAliases(holderKey{root: localBox}, outerBoxAlias)

	var selfRef bitSet
	selfRef.set(sub.refKeys.internKey(holderKey{root: localSelf}))
	writes := closureWriteMap{
		{root: localBox, fields: "cb"}: {
			holderTaint: holderTaint{refs: innerRef},
			addrRefs:    localPPRef,
		},
		{root: localSelf}: {
			holderTaint: holderTaint{mut: qSet},
		},
	}
	var resetRefs bitSet
	resetRefs.union(innerRef)
	resetRefs.union(selfRef)
	exit.addHolderTaint(holderKey{root: outerReset}, holderTaint{
		refs:   resetRefs,
		writes: writes,
	})
	exit.addHolderTaint(holderKey{root: outerRun}, holderTaint{
		retRefs: factoryRef,
	})

	var srv1Ref, srv2Ref bitSet
	srv1Ref.set(sub.refKeys.internKey(holderKey{root: localSrv1}))
	srv2Ref.set(sub.refKeys.internKey(holderKey{root: localSrv2}))
	exit.addHolderAliases(holderKey{root: localSrv2}, srv1Ref)
	exit.addHolderAliases(holderKey{root: outerH, fields: "srv"}, srv2Ref)
	exit.addHolderAliases(holderKey{root: outerH2, fields: "srv"}, srv1Ref)
	exit.addHolderTaint(holderKey{root: localSrv1}, holderTaint{mut: pSet})
	exit.addAddrHolders(holderKey{root: localSrv1}, qSet)

	state := flowState{reachable: true}
	parent.adoptIIFEExitState(exit, sub, localDefs, nil, &state, nil, nil, nil)

	for i := range parent.refKeys.keys {
		if k, ok := parent.refKeys.keyOf(pathID(i)); ok && localDefs[k.root] {
			t.Fatalf("localDefs key %v leaked into parent.refKeys", k)
		}
	}
	checkNoLocalKeys := func(name string, m map[holderKey]bitSet) {
		for k := range m {
			if localDefs[k.root] {
				t.Fatalf("localDefs key %v leaked into %s", k, name)
			}
		}
	}
	checkNoLocalKeys("holderMutates", state.holderMutates)
	checkNoLocalKeys("holderErrorsAsWrites", state.holderErrorsAsWrites)
	checkNoLocalKeys("holderNonNilWrites", state.holderNonNilWrites)
	checkNoLocalKeys("holderRefs", state.holderRefs)
	checkNoLocalKeys("holderRetRefs", state.holderRetRefs)
	checkNoLocalKeys("addrHolders", state.addrHolders)
	checkNoLocalKeys("holderAliases", state.holderAliases)
	for k, wm := range state.holderWrites {
		if localDefs[k.root] {
			t.Fatalf("localDefs key %v leaked into holderWrites", k)
		}
		for wk := range wm {
			if localDefs[wk.root] {
				t.Fatalf("localDefs write target %v leaked into holderWrites[%v]", wk, k)
			}
		}
	}
	for k := range state.holderReturns {
		if localDefs[k.root] {
			t.Fatalf("localDefs key %v leaked into holderReturns", k)
		}
	}

	parentPID, ok := parent.mutVars.lookupVar(outerP)
	if !ok {
		t.Fatalf("outerP missing from parent.mutVars")
	}
	parentQID, ok := parent.mutVars.lookupVar(outerQ)
	if !ok {
		t.Fatalf("outerQ missing from parent.mutVars")
	}
	if !state.holderMutates[holderKey{root: outerReset}].has(parentPID) ||
		!state.holderMutates[holderKey{root: outerReset}].has(parentQID) {
		t.Fatalf("outerReset missing materialized p/q mutations: %v", state.holderMutates[holderKey{root: outerReset}])
	}
	extID, ok := parent.refKeys.byKey[holderKey{root: outerExt}]
	if !ok || !state.holderRefs[holderKey{root: outerReset}].has(extID) {
		t.Fatalf("outerReset missing surviving outerExt ref")
	}
	if !state.holderMutates[holderKey{root: outerRun}].has(parentPID) {
		t.Fatalf("outerRun missing materialized retRef mutation on p")
	}
	cbWrite := state.holderWrites[holderKey{root: outerReset}][holderKey{root: outerBox, fields: "cb"}]
	if !cbWrite.mut.has(parentPID) || !cbWrite.addrs.has(parentQID) {
		t.Fatalf("outerReset write to outerBox.cb missing materialized mut/addrs: %+v", cbWrite)
	}
	if !state.holderMutates[holderKey{root: outerH, fields: "srv"}].has(parentPID) ||
		!state.addrHolders[holderKey{root: outerH, fields: "srv"}].has(parentQID) {
		t.Fatalf("h.srv missing materialized taint/addrs from srv2->srv1")
	}
	h2SrvID, ok := parent.refKeys.byKey[holderKey{root: outerH2, fields: "srv"}]
	if !ok || !state.holderAliases[holderKey{root: outerH, fields: "srv"}].has(h2SrvID) {
		t.Fatalf("h.srv missing sibling alias to h2.srv")
	}

	stateNoLocals := flowState{reachable: true}
	parent.adoptIIFEExitState(exit, sub, nil, nil, &stateNoLocals, nil, nil, nil)
	if !stateNoLocals.holderMutates[holderKey{root: localSrv1}].has(parentPID) {
		t.Fatalf("empty localDefs fast path failed to remap holderMutates")
	}
}

func TestIIFERecoverLoopExitInterleaveAndPerf(t *testing.T) {
	files := map[string]string{
		"iiferecover/iiferecover.go": `package iiferecover

import (
	"log"
	"os"
	"runtime"
	"sync"
	"testing"
)

type S struct {
	X    int
	Next *S
}

type ResetServer struct {
	fn func()
}

func (s *ResetServer) OnReset(fn func()) {
	if s != nil {
		s.fn = fn
	}
}

func (s *ResetServer) Reset() {
	if s != nil && s.fn != nil {
		s.fn()
	}
}

type AppValue struct {
	srv ResetServer
}

type AppPtr struct {
	srv *ResetServer
}

func next() *S               { return nil }
func risky()                 {}
func riskyMsg() string       { return "err" }
func resetInt(_ **S) int     { return 0 }
func useTwo(_, _ int)        {}
func usePtrVal(_ **S, _ int) {}
func catchPanic()            { _ = recover() }

// 1. Recoverable vs unrecoverable terminators inside IIFEs.
func iifeTerminatorPrecision(t *testing.T, p1, p2, p3, p4 *S, bad bool) {
	var mu sync.Mutex
	// Unrecoverable terminators with explicit recover defer stay unreachable.
	if p1 == nil {
		func() {
			defer func() { _ = recover() }()
			os.Exit(1)
		}()
	}
	_ = p1.X

	if p2 == nil {
		func() {
			defer func() { _ = recover() }()
			log.Fatal("nil")
		}()
	}
	_ = p2.X

	if p3 == nil {
		func() {
			defer func() { _ = recover() }()
			runtime.Goexit()
		}()
	}
	_ = p3.X

	// Method defer (mu.Unlock) cannot recover explicit panic.
	var ok1 *S
	func() {
		defer mu.Unlock()
		if bad {
			panic("x")
		}
		ok1 = &S{}
	}()
	_ = ok1.X

	// log.Panic and (*log.Logger).Panic ARE recoverable when a recover defer is active.
	var r1, r2, r3 *S
	logger := log.Default()
	func() {
		defer func() { _ = recover() }()
		if bad {
			log.Panic("boom")
		}
		r1 = &S{}
	}()
	_ = r1.X // want "pointer \"r1\" is used in this function but never nil-checked"

	func() {
		defer catchPanic()
		if bad && logger != nil {
			logger.Panic("boom")
		}
		r2 = &S{}
	}()
	_ = r2.X // want "pointer \"r2\" is used in this function but never nil-checked"

	// Argument to t.Fatal that calls a panicking helper CAN panic before t.Fatal runs.
	func() {
		defer func() { _ = recover() }()
		if bad {
			t.Fatal(riskyMsg())
		}
		r3 = &S{}
	}()
	_ = r3.X // want "pointer \"r3\" is used in this function but never nil-checked"

	// Recover defer registered AFTER a risky call does not catch earlier panics.
	var ok2 *S
	func() {
		risky()
		defer func() { _ = recover() }()
		ok2 = &S{}
	}()
	_ = ok2.X

	// Short-circuit guarded deref and non-panicking builtins after recover defer stay clean.
	var ok3 *S
	func() {
		defer func() { _ = recover() }()
		_ = len("abc")
		if p4 != nil && p4.X > 0 {
			ok3 = &S{}
			return
		}
		ok3 = &S{}
	}()
	_ = ok3.X

	// Panicking call mutating a non-nil pointer before panicking invalidates non-nil.
	live := &S{}
	func() {
		defer func() { _ = recover() }()
		_ = resetInt(&live)
		live = &S{}
	}()
	_ = live.X // want "pointer \"live\" is used in this function but never nil-checked"

	// Panicking inner IIFE mutating a non-nil pointer before panicking invalidates non-nil.
	live2 := &S{}
	func() {
		defer func() { _ = recover() }()
		func() {
			live2 = nil
			panic("inner")
		}()
		live2 = &S{}
	}()
	_ = live2.X // want "pointer \"live2\" is used in this function but never nil-checked"
}

// 2. Loop-exit restores masked priorNilCheck (NG004) even for parameter roots & for/nested loops.
func loopExitPriorNilCheckVariants(p1, p2, p3 *S, items []*S, n int) {
	for _, it := range items {
		p1 = it
		if p1 == nil {
			log.Print("nil")
		}
	}
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	for i := 0; i < n; i++ {
		p2 = next()
		if p2 == nil {
			log.Print("nil")
		}
	}
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Nested loop: inner loop exit gets NG004, while outer back-edge still masks top-of-loop deref (NG001).
	for range items {
		_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"
		for _, it := range items {
			p3 = it
			if p3 == nil {
				log.Print("nil")
			}
		}
		_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"
	}
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"
}

// 3. Interleaved side effects across ValueSpec, binary ops, LHS/RHS, defer args, and no double-execution.
func interleavedSideEffectVariants(p1, p2, p3, p4, p5, p6, p7 *S, arr []int) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil || p7 == nil {
		return
	}
	var _, v1 = resetInt(&p1), p1.X // want "pointer \"p1\" has a nil check that may not cover this use"
	_ = v1

	_ = resetInt(&p2) + p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	if resetInt(&p3) == p3.X { // want "pointer \"p3\" has a nil check that may not cover this use"
		_ = 1
	}

	if len(arr) > 0 {
		arr[resetInt(&p4)] = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"
	}

	p5.X = resetInt(&p5) // want "pointer \"p5\" has a nil check that may not cover this use"

	defer useTwo(resetInt(&p6), p6.X) // want "pointer \"p6\" has a nil check that may not cover this use"

	// Direct &p7 in defer does not run until return, so p7.X is clean.
	defer usePtrVal(&p7, p7.X)

	// Swapping IIFE inside call arg must NOT double-execute (running once makes
	// swapB non-nil; running twice would swap it back to nil).
	swapA := &S{}
	var swapB *S
	useTwo(func() int {
		swapA, swapB = swapB, swapA
		return 0
	}(), p7.X)
	_ = swapB.X
}

// 4. Reference-container holder aliases (pointer, map, slice, chan, IIFE param, enclosing closure).
func refContainerAliasVariants(p1, p2, p3, p4, p5, p6, p7 *S, outerSrv *ResetServer) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil || p7 == nil {
		return
	}
	// Map alias.
	m := make(map[string]func())
	mAlias := m
	mAlias["k"] = func() { p1 = nil }
	p1 = &S{}
	m["k"]()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Slice alias.
	sl := make([]func(), 1)
	slAlias := sl
	slAlias[0] = func() { p2 = nil }
	p2 = &S{}
	sl[0]()
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Channel alias.
	ch := make(chan func(), 1)
	chAlias := ch
	chAlias <- func() { p3 = nil }
	p3 = &S{}
	(<-ch)()
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// Direct IIFE parameter alias.
	srv4 := &ResetServer{}
	func(a *ResetServer) {
		if a != nil {
			a.OnReset(func() { p4 = nil })
		}
	}(srv4)
	p4 = &S{}
	srv4.Reset()
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	// Pointer field alias.
	app := AppPtr{srv: &ResetServer{}}
	fAlias := app.srv
	if fAlias != nil {
		fAlias.OnReset(func() { p5 = nil })
	}
	p5 = &S{}
	app.srv.Reset()
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	// Reverse direction: register on srv, invoke via alias.
	srv7 := &ResetServer{}
	alias7 := srv7
	srv7.OnReset(func() { p7 = nil })
	p7 = &S{}
	alias7.Reset()
	_ = p7.X // want "pointer \"p7\" has a nil check that may not cover this use"

	// Plain struct value copy does NOT alias.
	var v1 AppValue
	v2 := v1
	v2.srv.OnReset(func() { p6 = nil })
	p6 = &S{}
	v1.srv.Reset()
	_ = p6.X

	// Enclosing ref-holder copy without outer closures propagates into nested FuncLit.
	outerAlias := outerSrv
	runNested := func(local *S) {
		if local == nil || outerAlias == nil || outerSrv == nil {
			return
		}
		outerAlias.OnReset(func() { local = nil })
		outerSrv.Reset()
		_ = local.X // want "pointer \"local\" has a nil check that may not cover this use"
	}
	_ = runNested
}

// 5. Large switch-in-loop function exercises precomputed blockWrittenVars fast path.
func largeSwitchInLoop(items []int, p1, p2, p3, p4 *S) {
	for _, x := range items {
		switch x {
		case 0:
			p1 = next()
			if p1 == nil {
				continue
			}
		case 1:
			p2 = next()
			continue
		case 2:
			p3 = next()
			continue
		case 3:
			p4 = next()
			continue
		case 4:
			continue
		case 5:
			continue
		case 6:
			continue
		case 7:
			continue
		case 8:
			continue
		case 9:
			continue
		}
		if p1 != nil {
			_ = p1.X
		}
	}
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
}
`,
	}
	runFlowPackageBothModes(t, files, "iiferecover")
}

func TestIIFEPanicRecoveryAndAddrHolderAliases(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func New(_ TestingT) *Assertions            { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any)     {}
func False(_ TestingT, _ bool, _ ...any)    {}
func NotNil(_ TestingT, _ any, _ ...any)    {}
func Nil(_ TestingT, _ any, _ ...any)       {}
func (*Assertions) True(_ bool, _ ...any)   {}
func (*Assertions) False(_ bool, _ ...any)  {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func New(_ TestingT) *Assertions                   { return &Assertions{} }
func True(_ TestingT, _ bool, _ ...any) bool       { return true }
func False(_ TestingT, _ bool, _ ...any) bool      { return true }
func NotNil(_ TestingT, _ any, _ ...any) bool      { return true }
func Nil(_ TestingT, _ any, _ ...any) bool         { return true }
func Equal(_ TestingT, _, _ any, _ ...any) bool    { return true }
func (*Assertions) True(_ bool, _ ...any) bool     { return true }
func (*Assertions) False(_ bool, _ ...any) bool    { return true }
func (*Assertions) NotNil(_ any, _ ...any) bool    { return true }
func (*Assertions) Nil(_ any, _ ...any) bool       { return true }
`,
		"iifepanic/iifepanic.go": `package iifepanic

import (
	"compress/gzip"
	"io"
	"log"
	"os"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X int }

type PanicHandler struct{}

func (h *PanicHandler) handlePanic() { _ = recover() }

type DB struct{ Host string }

type Cfg struct {
	DB  *DB
	Ptr *int
}

type EmbeddedPtr struct {
	*DB
}

type Srv struct {
	fn func()
}

func (s *Srv) OnReset(fn func()) {
	if s != nil {
		s.fn = fn
	}
}

func (s *Srv) Reset() {
	if s != nil && s.fn != nil {
		s.fn()
	}
}

type Other struct{}

func (o *Other) Ping() {}

type Holder struct {
	srv   *Srv
	other *Other
}

func (h *Holder) Reset() {
	if h != nil && h.srv != nil {
		h.srv.Reset()
	}
}

type SingleHolder struct {
	srv *Srv
}

func keep(_ **S)                 {}
func get() **S                   { return nil }
func runAll(_ *SingleHolder)     {}
func runSlice(_ []*Srv)          {}
func runMap(_ map[string]*Srv)   {}
func runArr(_ [1]*Srv)           {}
func resetInt(_ **S) int         { return 0 }
func passthrough(pp **S) **S     { return pp }
func useTwo(_, _ int)            {}
func usePtrInt(_ **S, _ int)     {}
func openFile() (*os.File, error) { return nil, nil }

// --- deferCallMayRecover allows user methods, keeps stdlib methods non-recovering ---

func deferUserMethodMayRecover(t *testing.T, s *PanicHandler, bad bool, gz *gzip.Writer, body io.ReadCloser) {
	// User method defer recovers conditional panic -> p may remain nil.
	var p1 *S
	func() {
		if s != nil {
			defer s.handlePanic()
		}
		if bad {
			panic("x")
		}
		p1 = &S{}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	// User method defer recovers unconditional panic -> continuation stays reachable.
	var p2 *S
	func() {
		if s != nil {
			defer s.handlePanic()
		}
		panic("x")
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	// Concrete non-recovering stdlib defers stay clean (os.File.Close, sync.Mutex.Unlock, gzip.Writer.Close).
	var mu sync.Mutex
	var ok1 *S
	func() {
		f, err := openFile()
		if err != nil {
			t.Fatal(err)
		}
		defer f.Close()
		ok1 = &S{}
	}()
	_ = ok1.X

	var ok2 *S
	func() {
		defer mu.Unlock()
		if bad {
			log.Fatal("fatal")
		}
		ok2 = &S{}
	}()
	_ = ok2.X

	var ok3 *S
	func() {
		if gz != nil {
			defer gz.Close()
		}
		if bad {
			panic("unrecovered")
		}
		ok3 = &S{}
	}()
	_ = ok3.X

	// Stdlib interface method defer (io.ReadCloser.Close) may dispatch to a
	// recovering concrete implementation, so pre-panic state is conservatively met.
	var badBody *S
	func() {
		if body != nil {
			defer body.Close()
		}
		if bad {
			panic("may recover via interface closer")
		}
		badBody = &S{}
	}()
	_ = badBody.X // want "pointer \"badBody\" is used in this function but never nil-checked"
}

// --- explicit recover defer meets pre-node state for all runtime panic ops ---

type IfaceKey struct {
	K any
}

type SignedInt interface {
	~int | ~int64
}

type UnsignedInt interface {
	~uint | ~uint64
}

type FloatNum interface {
	~float32 | ~float64
}

type ConcreteCmp interface {
	~int | ~string
}

type AnyMap interface {
	~map[any]int
}

func explicitRecoverGenericDivAndShift[T SignedInt, U UnsignedInt, F FloatNum, C comparable, CC ConcreteCmp, M AnyMap](
	a, b T,
	u U,
	f1, f2 F,
	c1, c2 C,
	cc1, cc2 CC,
	gm M,
	gk any,
) {
	// Generic integer division / remainder.
	var p1 *S
	func() {
		defer func() { _ = recover() }()
		_ = a / b
		p1 = &S{}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	var p2 *S
	func() {
		defer func() { _ = recover() }()
		v := a
		v %= b
		p2 = &S{}
		_ = v
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	// Generic signed shift count.
	var p3 *S
	func() {
		defer func() { _ = recover() }()
		_ = a << b
		p3 = &S{}
	}()
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

	// Generic comparable equality (may be instantiated with interface type).
	var p4 *S
	func() {
		defer func() { _ = recover() }()
		_ = c1 == c2
		p4 = &S{}
	}()
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

	// Generic map delete with interface key type.
	var p5 *S
	func() {
		defer func() { _ = recover() }()
		delete(gm, gk)
		p5 = &S{}
	}()
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"

	// Clean controls: generic float div, constant divisor, unsigned shift, concrete comparable union.
	var ok *S
	func() {
		defer func() { _ = recover() }()
		_ = f1 / f2
		_ = a / 2
		_ = a << u
		_ = a << 4
		_ = cc1 == cc2
		ok = &S{}
	}()
	_ = ok.X
}

func explicitRecoverRuntimePanicsAndControls(
	xs []int,
	arr [3]int,
	arrPtr *[3]int,
	str string,
	i, a, b int,
	u uint,
	u64 uint64,
	f1, f2 float64,
	x, y any,
	ik1, ik2 IfaceKey,
	m map[string]int,
	ma map[any]int,
	mik map[IfaceKey]int,
	k string,
	ch chan int,
	cfg *Cfg,
	ep *EmbeddedPtr,
	r io.Reader,
) {
	// 1. Slice indexing.
	var p1 *S
	func() {
		defer func() { _ = recover() }()
		n := xs[i]
		p1 = &S{X: n}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	// 2. Single-value type assertion.
	var p2 *S
	func() {
		defer func() { _ = recover() }()
		n := x.(int)
		p2 = &S{X: n}
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	// 3. Integer division / remainder by non-constant divisor.
	var p3 *S
	func() {
		defer func() { _ = recover() }()
		n := a / b
		p3 = &S{X: n}
	}()
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

	var p3b *S
	func() {
		defer func() { _ = recover() }()
		n := a
		n /= b
		p3b = &S{X: n}
	}()
	_ = p3b.X // want "pointer \"p3b\" is used in this function but never nil-checked"

	// 4. Map write (assign and inc/dec).
	var p4 *S
	func() {
		defer func() { _ = recover() }()
		m[k] = 1 // want "map \"m\" is written to in this function without a nil check"
		p4 = &S{}
	}()
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

	var p4b *S
	func() {
		defer func() { _ = recover() }()
		m[k]++ // want "map \"m\" is written to in this function without a nil check"
		p4b = &S{}
	}()
	_ = p4b.X // want "pointer \"p4b\" is used in this function but never nil-checked"

	// 5. Channel send.
	var p5 *S
	func() {
		defer func() { _ = recover() }()
		ch <- 1
		p5 = &S{}
	}()
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"

	// 6. Compound pointer deref (cfg.DB.Host, *cfg.Ptr, embedded ptr).
	var p6 *S
	func() {
		defer func() { _ = recover() }()
		if cfg != nil {
			_ = cfg.DB.Host // want "path \"cfg\\.DB\" is used in this function but never nil-checked"
		}
		p6 = &S{}
	}()
	_ = p6.X // want "pointer \"p6\" is used in this function but never nil-checked"

	var p6b *S
	func() {
		defer func() { _ = recover() }()
		if cfg != nil {
			_ = *cfg.Ptr // want "path \"cfg\\.Ptr\" is used in this function but never nil-checked"
		}
		p6b = &S{}
	}()
	_ = p6b.X // want "pointer \"p6b\" is used in this function but never nil-checked"

	var p6c *S
	func() {
		defer func() { _ = recover() }()
		if ep != nil {
			_ = ep.Host // want "path \"ep\\.DB\" is used in this function but never nil-checked"
		}
		p6c = &S{}
	}()
	_ = p6c.X // want "pointer \"p6c\" is used in this function but never nil-checked"

	// 7. Slice expression, string/array/array-ptr index, close, non-const make, slice-to-array conv, interface method val.
	var p7 *S
	func() {
		defer func() { _ = recover() }()
		_ = xs[a:b]
		p7 = &S{}
	}()
	_ = p7.X // want "pointer \"p7\" is used in this function but never nil-checked"

	var p8 *S
	func() {
		defer func() { _ = recover() }()
		_ = str[i]
		p8 = &S{}
	}()
	_ = p8.X // want "pointer \"p8\" is used in this function but never nil-checked"

	var p9 *S
	func() {
		defer func() { _ = recover() }()
		_ = arr[i]
		p9 = &S{}
	}()
	_ = p9.X // want "pointer \"p9\" is used in this function but never nil-checked"

	var p10 *S
	func() {
		defer func() { _ = recover() }()
		_ = arrPtr[0] // want "pointer \"arrPtr\" is used in this function but never nil-checked"
		p10 = &S{}
	}()
	_ = p10.X // want "pointer \"p10\" is used in this function but never nil-checked"

	var p11 *S
	func() {
		defer func() { _ = recover() }()
		close(ch)
		p11 = &S{}
	}()
	_ = p11.X // want "pointer \"p11\" is used in this function but never nil-checked"

	var p12 *S
	func() {
		defer func() { _ = recover() }()
		_ = make([]int, i)
		p12 = &S{}
	}()
	_ = p12.X // want "pointer \"p12\" is used in this function but never nil-checked"

	var p13 *S
	func() {
		defer func() { _ = recover() }()
		_ = [2]int(xs)
		p13 = &S{}
	}()
	_ = p13.X // want "pointer \"p13\" is used in this function but never nil-checked"

	var p14 *S
	func() {
		defer func() { _ = recover() }()
		_ = r.Read
		p14 = &S{}
	}()
	_ = p14.X // want "pointer \"p14\" is used in this function but never nil-checked"

	var p15 *S
	func() {
		defer func() { _ = recover() }()
		select {
		case ch <- 1:
		}
		p15 = &S{}
	}()
	_ = p15.X // want "pointer \"p15\" is used in this function but never nil-checked"

	var p16 *S
	func() {
		defer func() { _ = recover() }()
		for _, m[k] = range xs { // want "map \"m\" is written to in this function without a nil check"
		}
		p16 = &S{}
	}()
	_ = p16.X // want "pointer \"p16\" is used in this function but never nil-checked"

	// 8. Signed shift count (<<, >>, <<=, >>=).
	var p17 *S
	func() {
		defer func() { _ = recover() }()
		_ = a << b
		p17 = &S{}
	}()
	_ = p17.X // want "pointer \"p17\" is used in this function but never nil-checked"

	var p18 *S
	func() {
		defer func() { _ = recover() }()
		v := a
		v >>= b
		p18 = &S{}
		_ = v
	}()
	_ = p18.X // want "pointer \"p18\" is used in this function but never nil-checked"

	// 9. Interface equality / inequality, struct-with-interface equality, and switch tag/case comparison.
	var p19 *S
	func() {
		defer func() { _ = recover() }()
		_ = x == y
		p19 = &S{}
	}()
	_ = p19.X // want "pointer \"p19\" is used in this function but never nil-checked"

	var p20 *S
	func() {
		defer func() { _ = recover() }()
		_ = ik1 != ik2
		p20 = &S{}
	}()
	_ = p20.X // want "pointer \"p20\" is used in this function but never nil-checked"

	var p21 *S
	func() {
		defer func() { _ = recover() }()
		switch x {
		case y:
		}
		p21 = &S{}
	}()
	_ = p21.X // want "pointer \"p21\" is used in this function but never nil-checked"

	// 10. Map index read & delete with interface-containing key type (hash of unhashable type).
	var p22 *S
	func() {
		defer func() { _ = recover() }()
		_ = ma[x]
		p22 = &S{}
	}()
	_ = p22.X // want "pointer \"p22\" is used in this function but never nil-checked"

	var p23 *S
	func() {
		defer func() { _ = recover() }()
		_ = mik[ik1]
		p23 = &S{}
	}()
	_ = p23.X // want "pointer \"p23\" is used in this function but never nil-checked"

	var p24 *S
	func() {
		defer func() { _ = recover() }()
		_ = ma[[]int{1}]
		p24 = &S{}
	}()
	_ = p24.X // want "pointer \"p24\" is used in this function but never nil-checked"

	var p25 *S
	func() {
		defer func() { _ = recover() }()
		delete(ma, x)
		p25 = &S{}
	}()
	_ = p25.X // want "pointer \"p25\" is used in this function but never nil-checked"

	// Clean controls: comma-ok type assert, type switch, concrete-key map read/delete,
	// nil/concrete-expr interface-key map read, constant div/rem, float div, unsigned &
	// constant shifts, concrete & nil equality/switch, copy, constant non-neg make,
	// constant array index, pure assign.
	var ok1 *S
	func() {
		defer func() { _ = recover() }()
		v, ok := x.(int)
		_ = v
		_ = ok
		switch x.(type) {
		case int:
		}
		mv := m[k]
		_ = mv
		delete(m, k)
		_ = ma[nil]
		_ = ma["literal"]
		d1 := a / 2
		d2 := a % 2
		d3 := f1 / f2
		_ = d1 + d2
		_ = d3
		s1 := a << u
		s2 := a >> u64
		s3 := 1 << 4
		s4 := a
		s4 <<= u
		s4 >>= 2
		_ = s1 + s2 + s3 + s4
		_ = a == b
		_ = k != "other"
		_ = cfg == nil
		_ = x == nil
		_ = x != nil
		_ = x == any(nil)
		_ = x == 42
		switch x {
		case nil:
		case "ok":
		}
		dst := make([]int, 0, 4)
		_ = copy(dst, xs)
		_ = make(map[string]int)
		_ = make(chan int, 1)
		_ = arr[0]
		ok1 = &S{}
	}()
	_ = ok1.X
}

// --- monotone killIndirectWrite with explicit unknownAddrHolder ---

func monotoneKillIndirectWriteVariants(a, b, a2, b2, a3, b3 *S, paramPP **S, c bool) {
	// Case: merge {&a} with get() -> {&a, unknown} -> *pp = nil kills b too.
	keep(&b)
	if a == nil || b == nil {
		return
	}
	pp := &a
	if c {
		pp = get()
	}
	if pp != nil {
		*pp = nil
	}
	_ = b.X // want "pointer \"b\" has a nil check that may not cover this use"

	// Parameter pp merged with {&a2} also triggers fallback and kills b2.
	keep(&b2)
	if a2 == nil || b2 == nil {
		return
	}
	if c {
		paramPP = &a2
	}
	if paramPP != nil {
		*paramPP = nil
	}
	_ = b2.X // want "pointer \"b2\" has a nil check that may not cover this use"

	// Negative control: pp only holds &a3, so *pp = nil does NOT kill b3.
	keep(&b3)
	if a3 == nil || b3 == nil {
		return
	}
	pp3 := &a3
	*pp3 = nil
	_ = b3.X
}

// --- descendant alias reads + composite-literal per-field & container aliases ---

func descendantAliasReadsAndCompositeLiterals(p1, p2, p3, p4, p5, p6, p7 *S, srv1, srv2, srv3, srv4, srv5, srv6, srv7 *Srv, other *Other) {
	if p1 == nil || p2 == nil || p3 == nil || p4 == nil || p5 == nil || p6 == nil || p7 == nil ||
		srv1 == nil || srv2 == nil || srv3 == nil || srv4 == nil || srv5 == nil || srv6 == nil || srv7 == nil || other == nil {
		return
	}

	// 1. Field assign then root method call h.Reset().
	h1 := &Holder{}
	h1.srv = srv1
	srv1.OnReset(func() { p1 = nil })
	p1 = &S{}
	h1.Reset()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// 2. Keyed pointer-to-struct composite literal.
	h2 := &Holder{srv: srv2}
	srv2.OnReset(func() { p2 = nil })
	p2 = &S{}
	h2.Reset()
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// 3. Positional struct composite literal passed to runAll(&h).
	h3 := SingleHolder{srv3}
	srv3.OnReset(func() { p3 = nil })
	p3 = &S{}
	runAll(&h3)
	_ = p3.X // want "pointer \"p3\" has a nil check that may not cover this use"

	// 4. Slice composite literal passed to runSlice(hs).
	hs4 := []*Srv{srv4}
	srv4.OnReset(func() { p4 = nil })
	p4 = &S{}
	runSlice(hs4)
	_ = p4.X // want "pointer \"p4\" has a nil check that may not cover this use"

	// 5. Map and array composite literals.
	hm5 := map[string]*Srv{"a": srv5}
	srv5.OnReset(func() { p5 = nil })
	p5 = &S{}
	runMap(hm5)
	_ = p5.X // want "pointer \"p5\" has a nil check that may not cover this use"

	ha6 := [1]*Srv{srv6}
	srv6.OnReset(func() { p6 = nil })
	p6 = &S{}
	runArr(ha6)
	_ = p6.X // want "pointer \"p6\" has a nil check that may not cover this use"

	// 6. Negative control: sibling field h.other.Ping() stays clean.
	h7 := &Holder{srv: srv7, other: other}
	srv7.OnReset(func() { p7 = nil })
	p7 = &S{}
	h7.other.Ping()
	_ = p7.X
}

// --- walkExprDirectAddrs stops at nested calls whose result cannot hold addresses ---

func idInt(v int) int { return v }

func nestedCallDirectAddrNoDuplicate(p, q, r *S) {
	if p == nil || q == nil || r == nil {
		return
	}
	// resetInt returns int (cannot hold addr) and idInt(p.X) is sequenced after
	// resetInt(&p) -> reports ONCE (F1-19), NOT twice!
	useTwo(resetInt(&p), idInt(p.X)) // want "pointer \"p\" has a nil check that may not cover this use"
	_ = p.X

	// Positive control: passthrough returns **S -> outer call still kills q!
	usePtrInt(passthrough(&q), idInt(q.X)) // want "pointer \"q\" has a nil check that may not cover this use"
	_ = q.X                                // want "pointer \"q\" has a nil check that may not cover this use"

	// Unsequenced plain deref r.X can run before resetInt(&r), so r.X cannot
	// resurrect r for the follow-up statement.
	useTwo(resetInt(&r), r.X) // want "pointer \"r\" has a nil check that may not cover this use"
	_ = r.X                   // want "pointer \"r\" has a nil check that may not cover this use"
}

// --- bare statement-level assert.* excluded from qualifying nil checks (NG001) ---

func bareAssertExcludedFromNilChecks(t *testing.T, p1, p2, p3, p4, p5, p6, p7, p8, p9 *S) {
	// Bare package assert.True / assert.False / assert.Equal -> NG001.
	assert.True(t, p1 != nil)
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	assert.False(t, p2 == nil)
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"

	assert.Equal(t, true, p3 != nil)
	_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"

	// Bare (*assert.Assertions) methods -> NG001.
	a := assert.New(t)
	a.True(p4 != nil)
	_ = p4.X // want "pointer \"p4\" is used in this function but never nil-checked"

	// Post-use bare assert.True / assert.False -> NG001 (not NG004).
	_ = p5.X // want "pointer \"p5\" is used in this function but never nil-checked"
	assert.True(t, p5 != nil)

	// Bare assert.True with short-circuit: inner p6.X is safe, subsequent use is NG001.
	assert.True(t, p6 != nil && p6.X > 0)
	_ = p6.X // want "pointer \"p6\" is used in this function but never nil-checked"

	// Bare assert.True with unguarded deref before nil compare in same stmt -> NG001.
	assert.True(t, p7.X > 0 && p7 != nil) // want "pointer \"p7\" is used in this function but never nil-checked"

	// Conditional if assert.True(...) and require.True(...) STILL qualify as nil checks!
	_ = p8.X // want "pointer \"p8\" has a nil check that may not cover this use"
	if assert.True(t, p8 != nil) {
		_ = p8.X
	}

	_ = p9.X // want "pointer \"p9\" has a nil check that may not cover this use"
	require.True(t, p9 != nil)
}
`,
	}
	runFlowPackageBothModes(t, files, "iifepanic")
}

func TestF118RecoveringAndNonRecoveringIIFEGuard(t *testing.T) {
	files := map[string]string{
		"f118guard/f118guard.go": `package f118guard

import "sync"

type S struct {
	X int
}

func recoveringGuard(p *S) {
	func() {
		defer func() { _ = recover() }()
		if p == nil {
			panic("nil p")
		}
	}()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func nonRecoveringCounterpart(p *S) {
	var mu sync.Mutex
	func() {
		mu.Lock()
		defer mu.Unlock()
		if p == nil {
			panic("nil p")
		}
	}()
	_ = p.X
}
`,
	}
	runFlowPackageBothModes(t, files, "f118guard")
}

func TestNestedIIFERecordedMutPropagation(t *testing.T) {
	files := map[string]string{
		"nestediifemut/nestediifemut.go": `package nestediifemut

type S struct {
	X int
	Y int
}

func twoLevelNestedIIFEStoredClosureKillsOkLink(p *S, b bool) {
	reset := func() { p = nil }
	ok, _ := p != nil && b, func() int { func() { reset() }(); return 0 }()
	if ok {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func threeLevelNestedIIFEStoredClosureKillsOkLink(p *S, b bool) {
	reset := func() { p = nil }
	ok, _ := p != nil && b, func() int { func() { func() { reset() }() }(); return 0 }()
	if ok {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func nestedIIFEDeferStoredClosureKillsOkLink(p *S, b bool) {
	reset := func() { p = nil }
	ok, _ := p != nil && b, func() int {
		defer func() {
			func() { reset() }()
		}()
		return 0
	}()
	if ok {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func nestedIIFEPhase1TransientKillThenReinit(p1, p2 *S) {
	if p1 != nil {
		reset1 := func() { p1 = nil }
		_ = p1.X + func() int { func() { reset1() }(); return 0 }() + func() int { p1 = &S{}; return 0 }() // want "pointer \"p1\" has a nil check that may not cover this use"
		_ = p1.Y
	}
	if p2 != nil {
		reset2 := func() { p2 = nil }
		_ = p2.X + func() int { func() { func() { reset2() }() }(); return 0 }() + func() int { p2 = &S{}; return 0 }() // want "pointer \"p2\" has a nil check that may not cover this use"
		_ = p2.Y
	}
}

func nestedIIFENonNilWriteClosureKillsTrueNilLink(p, q *S, b bool) {
	set := func() { p = &S{} }
	ok, _ := p == nil && b, func() int { func() { set() }(); return 0 }()
	if ok {
		if q != p {
			_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
		}
	}
}

func nestedIIFEUnrelatedMutationPositiveControl(p *S, b bool) {
	ok, _ := p != nil && b, func() int {
		func() {
			var tmp *S
			tmp = nil
			_ = tmp
		}()
		return 0
	}()
	if ok {
		_ = p.X
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "nestediifemut")
}

func TestIIFESiblingArgMutationIsolation(t *testing.T) {
	files := map[string]string{
		"iifesibarg/iifesibarg.go": `package iifesibarg

type S struct {
	X int
}

func pureInt() int { return 1 }

func siblingArgInitDoesNotProveParam(q *S) {
	var p *S
	func(a *S, _ int) { p = a }(q, func() int { q = &S{}; return 0 }())
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	_ = q.X
}

func siblingArgInitReversedOrderDoesNotProveParam(q *S) {
	var p *S
	func(_ int, a *S) { p = a }(func() int { q = &S{}; return 0 }(), q)
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	_ = q.X
}

func siblingArgTransientKillThenReinitDoesNotProveParam() {
	q := &S{}
	var p *S
	func(a *S, _, _ int) { p = a }(
		q,
		func() int { q = nil; return 0 }(),
		func() int { q = &S{}; return 0 }(),
	)
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	_ = q.X
}

func siblingArgNilAssignDoesNotProveParamKnownNil(r *S) {
	q := &S{}
	var ok bool
	func(a *S, _ int) { ok = r != a }(q, func() int { q = nil; return 0 }())
	if ok {
		_ = r.X // want "pointer \"r\" is used in this function but never nil-checked"
	}
}

func deferredIIFESiblingArgInitDoesNotProveParam(q *S) {
	var p *S
	func() {
		defer func(a *S, _ int) { p = a }(q, func() int { q = &S{}; return 0 }())
	}()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	_ = q.X
}

func guardedParamWithPureAndAtomicSiblingPositiveControls() {
	q1 := &S{}
	var p1 *S
	func(a *S, _ int) { p1 = a }(q1, pureInt())
	_ = p1.X

	q2 := &S{}
	var p2 *S
	func(a *S, _ int) { p2 = a }(q2, func() int { q2 = nil; q2 = &S{}; return 0 }())
	_ = p2.X
}
`,
	}
	runFlowPackageBothModes(t, files, "iifesibarg")
}

func TestNestedIIFEUnrecoveredPanicPropagation(t *testing.T) {
	files := map[string]string{
		"example.com/crash/crash.go": `package crash

func Handle() {}
`,
		"example.com/other/other.go": `package other

func Flush() {}
`,
		"nestediifepanic/nestediifepanic.go": `package nestediifepanic

import (
	"sync"

	"example.com/crash"
	"example.com/other"
)

type T struct {
	X int
}

func nestedIIFEGuardPanicMayRecover(p *T) {
	func() {
		defer crash.Handle()
		func() {
			if p == nil {
				panic("nil p")
			}
		}()
	}()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func nestedIIFEAlwaysPanicMayRecover(p *T) {
	func() {
		defer crash.Handle()
		func() {
			panic("boom")
		}()
	}()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func nestedIIFEThreeLevelGuardAndAlwaysPanic(p1, p2 *T) {
	func() {
		defer crash.Handle()
		func() {
			func() {
				if p1 == nil {
					panic("nil p1")
				}
			}()
		}()
	}()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	func() {
		defer crash.Handle()
		func() {
			func() {
				panic("deep boom")
			}()
		}()
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
}

func nestedIIFEMutationBeforePanicAndInnerDeferUnwind(p1, p2, p3 *T) {
	live := &T{}
	func() {
		defer crash.Handle()
		func() {
			live = nil
			panic("boom")
		}()
	}()
	_ = live.X // want "pointer \"live\" is used in this function but never nil-checked"

	// Inner deferred IIFE panics on normal return -> outer defer crash.Handle() catches it.
	func() {
		defer crash.Handle()
		func() {
			defer func() {
				if p1 == nil {
					panic("nil p1 in defer")
				}
			}()
		}()
	}()
	_ = p1.X // want "pointer \"p1\" has a nil check that may not cover this use"

	// Inner non-recovering defer runs on unwind and clears pointer before outer catches.
	live2 := &T{}
	func() {
		defer crash.Handle()
		func() {
			defer func() {
				live2 = nil
			}()
			panic("boom")
		}()
	}()
	_ = live2.X // want "pointer \"live2\" is used in this function but never nil-checked"

	// Inner non-recovering defer re-panics during unwind -> outer still catches reachable state.
	func() {
		defer crash.Handle()
		func() {
			defer func() {
				if p2 == nil {
					panic("re-panic")
				}
			}()
			panic("first")
		}()
	}()
	_ = p2.X // want "pointer \"p2\" has a nil check that may not cover this use"

	// Outer defer registered AFTER panicking nested IIFE cannot recover it (continuation unreachable).
	func() {
		func() {
			panic("before defer")
		}()
		defer crash.Handle()
	}()
	_ = p3.X
}

func nestedIIFEGuardPanicNonRecoveringDeferClean(p *T) {
	var mu sync.Mutex
	func() {
		defer mu.Unlock()
		func() {
			if p == nil {
				panic("nil p")
			}
		}()
	}()
	_ = p.X
}

func nestedIIFEMayRecoverDeferStillPropagatesUnrecoveredPanic(p, other1, other2, other3 *T, c bool) {
	// Inner opaque defer (other.Flush) may not recover -> outer crash.Handle catches panic
	// before q = &T{} runs; q.X must report and if q == nil must NOT be pruned.
	var q1 *T
	func() {
		defer crash.Handle()
		func() {
			defer other.Flush()
			if p == nil {
				panic("x")
			}
		}()
		q1 = &T{}
	}()
	if q1 == nil {
		_ = other1.X // want "pointer \"other1\" is used in this function but never nil-checked"
	}
	_ = q1.X // want "pointer \"q1\" has a nil check that may not cover this use"

	// Direct unguarded use of q1b without nil check -> NG001.
	var q1b *T
	func() {
		defer crash.Handle()
		func() {
			defer other.Flush()
			if p == nil {
				panic("x")
			}
		}()
		q1b = &T{}
	}()
	_ = q1b.X // want "pointer \"q1b\" is used in this function but never nil-checked"

	// Conditional inner explicit recover defer may not be registered -> outer catches panic.
	var q2 *T
	func() {
		defer crash.Handle()
		func() {
			if c {
				defer func() { _ = recover() }()
			}
			if p == nil {
				panic("x")
			}
		}()
		q2 = &T{}
	}()
	if q2 == nil {
		_ = other2.X // want "pointer \"other2\" is used in this function but never nil-checked"
	}
	_ = q2.X // want "pointer \"q2\" has a nil check that may not cover this use"

	var q2b *T
	func() {
		defer crash.Handle()
		func() {
			if c {
				defer func() { _ = recover() }()
			}
			if p == nil {
				panic("x")
			}
		}()
		q2b = &T{}
	}()
	_ = q2b.X // want "pointer \"q2b\" is used in this function but never nil-checked"

	// Inner recovering defer that re-panics -> outer catches panic before q3 = &T{} runs.
	var q3 *T
	func() {
		defer crash.Handle()
		func() {
			defer func() {
				if r := recover(); r != nil {
					panic(r)
				}
			}()
			if p == nil {
				panic("x")
			}
		}()
		q3 = &T{}
	}()
	if q3 == nil {
		_ = other3.X // want "pointer \"other3\" is used in this function but never nil-checked"
	}
	_ = q3.X // want "pointer \"q3\" has a nil check that may not cover this use"
}
`,
	}
	runFlowPackageBothModes(t, files, "nestediifepanic")
}

func TestDirectIIFELoopMasking(t *testing.T) {
	files := map[string]string{
		"iifeloop/iifeloop.go": `package iifeloop

type S struct {
	X int
}

func next() *S { return nil }

func directIIFELoopMasking(p *S) {
	func() {
		for {
			_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
			p = next()
			if p == nil {
				return
			}
		}
	}()
}

func directIIFELoopRecoverableDerefMasksPriorCheck(p *S) {
	func() {
		defer func() { _ = recover() }()
		for {
			_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
			p = next()
			if p == nil {
				continue
			}
		}
	}()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func directIIFELoopEarlyReturnRestoresPriorCheck(p *S, cond bool) {
	func() {
		for {
			if cond {
				return
			}
			p = next()
			if p == nil {
				panic("nil")
			}
		}
	}()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func directIIFELoopBreakRestoresPriorCheck(p *S, cond bool) {
	func() {
		for {
			if cond {
				break
			}
			p = next()
			if p == nil {
				panic("nil")
			}
		}
	}()
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func directIIFEPreLoopCheckStaysNG004(p *S) {
	func() {
		if p == nil {
			_ = 1
		}
		for {
			_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
			p = next()
			if p == nil {
				return
			}
		}
	}()
}
`,
	}
	runFlowPackageBothModes(t, files, "iifeloop")
}

func BenchmarkFlowNestedIIFEAndClosures(b *testing.B) {
	const src = `package benchpkg

import (
	"context"
	"errors"
	"sync"
)

type Node struct {
	Val  int
	Next *Node
}

type Handler struct {
	mu    sync.Mutex
	hooks []func()
	onEnd func()
}

func (h *Handler) Add(fn func()) {
	if h != nil {
		h.hooks = append(h.hooks, fn)
	}
}

func (h *Handler) Run() {
	if h == nil {
		return
	}
	for _, fn := range h.hooks {
		if fn != nil {
			fn()
		}
	}
	if h.onEnd != nil {
		h.onEnd()
	}
}

type BenchErr struct{ Msg string }

func (e *BenchErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func fetchNode(_ int) (*Node, error) { return &Node{Val: 1}, nil }
func maybeMutate(_ **Node)           {}

func nestedIIFEDepth4(parent context.Context, err error, cond bool) int {
	var a, b, c, d *Node
	cleanup := func() {}
	func() {
		ctx, cancel := context.WithCancel(parent)
		_ = ctx
		defer cancel()
		defer cleanup()
		if err != nil {
			panic(err)
		}
		a = &Node{Val: 1}
		func(x *Node) {
			defer func() {
				if b == nil {
					b = &Node{Val: 2}
				}
			}()
			c = x
			func() {
				if !cond {
					c = &Node{Val: 3}
				}
				func() {
					d = &Node{Val: 4}
					if d.Val > 0 {
						b = d
					}
				}()
			}()
		}(a)
	}()
	return a.Val + b.Val + c.Val + d.Val
}

func closureHeavyWorkflow(items []int, err error, cond bool) int {
	var p, q, r *Node
	h := &Handler{}
	alias := h
	var target *BenchErr
	match := func() bool { return errors.As(err, &target) }
	resetQ := func() { q = nil }
	setR := func() { r = &Node{Val: 7} }
	h.Add(resetQ)
	h.onEnd = setR

	total := 0
	for _, x := range items {
		n, ferr := fetchNode(x)
		if ferr != nil {
			continue
		}
		p = n
		q = &Node{Val: x}
		if cond {
			alias.Run()
		}
		if match() && target != nil {
			total += len(target.Msg)
		}
		if p != nil && q != nil && r != nil {
			total += p.Val + q.Val + r.Val
		}
	}
	if p != nil {
		pp := &p
		maybeMutate(pp)
		if p != nil {
			total += p.Val
		}
	}
	return total
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "bench.go", src, parser.ParseComments)
	if err != nil {
		b.Fatalf("parse bench src: %v", err)
	}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	pkg, err := (&types.Config{Importer: importer.Default()}).Check("benchpkg", fset, []*ast.File{file}, info)
	if err != nil {
		b.Fatalf("typecheck bench src: %v", err)
	}
	insp := inspector.New([]*ast.File{file})
	var firstDiags []analysis.Diagnostic
	a := NewAnalyzer(DefaultConfig())
	runOnce := func(collect bool) int {
		count := 0
		pass := &analysis.Pass{
			Analyzer:  a,
			Fset:      fset,
			Files:     []*ast.File{file},
			Pkg:       pkg,
			TypesInfo: info,
			ResultOf: map[*analysis.Analyzer]any{
				inspect.Analyzer: insp,
			},
			Report: func(d analysis.Diagnostic) {
				count++
				if collect {
					firstDiags = append(firstDiags, d)
				}
			},
		}
		if _, err := a.Run(pass); err != nil {
			b.Fatalf("Run: %v", err)
		}
		return count
	}
	if got := runOnce(true); got != 0 {
		b.Fatalf("expected 0 diagnostics on benchmark fixture, got %d: %+v", got, firstDiags)
	}
	b.ReportAllocs()
	b.ResetTimer()
	for range b.N {
		_ = runOnce(false)
	}
}
