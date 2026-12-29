package analyzer

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
)

func TestDeferAddrAndSideEffects(t *testing.T) {
	src := `package defereffects

type Conn struct{ ID int }

func (c *Conn) Do() error {
	if c == nil {
		return nil
	}
	return nil
}

func closeConn(_ **Conn) {}
func resetConn(c **Conn) **Conn {
	if c != nil {
		*c = nil
	}
	return c
}

func deferDirectAddrSafe(conn *Conn) error {
	if conn == nil {
		return nil
	}
	defer closeConn(&conn)
	return conn.Do()
}

func deferDirectConvertedAddrSafe(conn *Conn) error {
	if conn == nil {
		return nil
	}
	defer closeConn((**Conn)(&conn))
	return conn.Do()
}

func deferNestedCallAddrKillsImmediately(conn *Conn) error {
	if conn == nil {
		return nil
	}
	defer closeConn(resetConn(&conn))
	return conn.Do() // want "unguarded (use of (pointer|path)|write to map) \"conn\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}
`
	dir := writeTestFiles(t, map[string]string{"defereffects/defer.go": src})
	results := analysistest.Run(t, dir, NewAnalyzer(Config{Strict: true}), "defereffects")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 1 {
		t.Fatalf("got %d diagnostics (%+v), want 1", len(diags), diags)
	}
	if diags[0].Category != CategoryIncompleteGuard {
		t.Errorf("category = %q, want %q", diags[0].Category, CategoryIncompleteGuard)
	}
}

func TestSequencedLogicalIIFEChecksAndDeferRecovery(t *testing.T) {
	files := map[string]string{
		"seqlogical/seqlogical.go": `package seqlogical

import (
	"context"
	"errors"
	"log"
	"sync"
	"time"
)

type S struct{ X int }
type Config struct{ X int }

type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func getPtr() *S          { return &S{} }
func resetInt(_ **S) int  { return 0 }
func useBoolInt(_ bool, _ int) {}
func useIntBool(_ int, _ bool) {}
func useTwoInt(_ int, _ int)   {}
func keepFnAddr(_ *func())     {}
func pkgSafeCleanup()          {}

var globalCleanup = func() {}

// --- Go spec left-to-right sequencing of &&/|| ---

func sequencedLogicalSafe(p *S, flag, b bool) (bool, int) {
	if p == nil {
		return false, 0
	}
	useBoolInt(p.X > 0 && flag, resetInt(&p))

	p = &S{X: 1}
	useBoolInt(p.X > 0 || flag, resetInt(&p))

	p = &S{X: 1}
	ok1, _ := p.X > 0 && flag, resetInt(&p)
	_ = ok1

	p = &S{X: 1}
	ok2, _ := !(p.X > 0 && flag), resetInt(&p)
	_ = ok2

	p = &S{X: 1}
	ok3, _ := (p.X > 0 && flag) == b, resetInt(&p)
	_ = ok3

	p = &S{X: 1}
	if flag {
		return p.X > 0 || flag, resetInt(&p)
	}
	return p.X > 0 && flag, resetInt(&p)
}

func sequencedLogicalNegativeControls(p *S, flag bool) (int, bool) {
	if p == nil {
		return 0, false
	}
	// Unsequenced plain deref still observes sibling kill -> NG004.
	useTwoInt(p.X, resetInt(&p)) // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Call sequenced BEFORE && kills p before p.X -> NG004.
	p = &S{X: 1}
	useIntBool(resetInt(&p), p.X > 0 && flag) // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	// Assignment call BEFORE && -> NG004.
	p = &S{X: 1}
	_, ok1 := resetInt(&p), p.X > 0 && flag // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	_ = ok1

	// Bool link from && must still be cleared if sibling RHS mutates p -> NG004.
	p = getPtr()
	ok2, _ := p != nil && flag, resetInt(&p)
	if ok2 {
		_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
	}

	// Return call BEFORE && -> NG004.
	p = &S{X: 1}
	return resetInt(&p), p.X > 0 && flag // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

// --- IIFE exit adopts priorNilCheck ---

func iifePriorNilCheckLog(p *S) {
	func() {
		if p == nil {
			log.Print("nil")
		}
	}()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func iifePriorNilCheckReturnAndReassign(p *S) {
	func() {
		if p == nil {
			return
		}
	}()
	p = getPtr()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func iifePriorNilCheckPanicAndReassign(p *S) {
	func() {
		if p == nil {
			panic("x")
		}
	}()
	p = getPtr()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func iifePriorNilCheckNestedAndDefer(p, q *S) {
	func() {
		func() {
			if p == nil {
				log.Print("nil")
			}
		}()
	}()
	_ = p.X // want "unguarded (use of (pointer|path)|write to map) \"p\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"

	func() {
		defer func() {
			if q == nil {
				log.Print("nil")
			}
		}()
	}()
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func iifePriorNilCheckOuterLoop(xs []int) {
	var p *S
	for range xs {
		p = getPtr()
		_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
		p = getPtr()
		func() {
			if p == nil {
				log.Print("nil")
			}
		}()
	}

	var q *S
	for range xs {
		q = getPtr()
		func() {
			if q == nil {
				log.Print("nil")
			}
		}()
	}
	_ = q.X // want "unguarded (use of (pointer|path)|write to map) \"q\".*(may not cover|does not cover|does not prevent fall-through|was invalidated|occurs after|is on another branch|is nil on this branch|outer nil guard|non-stable map lookup may not refer to the same entry)"
}

func iifePanicGuardSafe(p *S) {
	func() {
		if p == nil {
			panic("x")
		}
	}()
	_ = p.X
}

// --- Closure errors.As non-nil writes ---

func closureErrorsAsStoredAndGo(err error, q1, q2, q3 *MyErr) {
	var t1 *MyErr
	match1 := func() bool { return errors.As(err, &t1) }
	match1()
	if q1 != t1 {
		_ = q1.Msg // want "unguarded use of (pointer|non-stable expression) \"q1\""
	}

	var t2 *MyErr
	go func() { _ = errors.As(err, &t2) }()
	if q2 != t2 {
		_ = q2.Msg // want "unguarded use of (pointer|non-stable expression) \"q2\""
	}

	var t3 *MyErr
	outer3 := func() bool {
		inner3 := func() bool { return errors.As(err, &t3) }
		return inner3()
	}
	outer3()
	if q3 != t3 {
		_ = q3.Msg // want "unguarded use of (pointer|non-stable expression) \"q3\""
	}

	// Positive controls: nonNil proof on t must NOT be killed by closure errors.As.
	tOk1 := &MyErr{Msg: "ok"}
	matchOk1 := func() bool { return errors.As(err, &tOk1) }
	matchOk1()
	_ = tOk1.Msg

	tOk2 := &MyErr{Msg: "ok"}
	go func() { _ = errors.As(err, &tOk2) }()
	_ = tOk2.Msg
}

// --- deferCallMayRecover on context.CancelFunc & visible non-recovering func vars ---

func deferNonRecoveringSafe(parent context.Context, paramCancel context.CancelFunc, err error) {
	var cfg1 *Config
	func() {
		ctx, cancel := context.WithCancel(parent)
		_ = ctx
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg1 = &Config{}
	}()
	_ = cfg1.X

	var cfg2 *Config
	func() {
		ctx, cancel := context.WithTimeout(parent, time.Second)
		_ = ctx
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg2 = &Config{}
	}()
	_ = cfg2.X

	var cfg3 *Config
	func() {
		ctx, cancel := context.WithDeadline(parent, time.Now())
		_ = ctx
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg3 = &Config{}
	}()
	_ = cfg3.X

	var cfg4 *Config
	func() {
		ctx, cancel := context.WithCancelCause(parent)
		_ = ctx
		defer cancel(nil)
		if err != nil {
			panic(err)
		}
		cfg4 = &Config{}
	}()
	_ = cfg4.X

	var cfg5 *Config
	func() {
		var cancel func()
		_, cancel = context.WithCancel(parent)
		defer cancel()
		if err != nil {
			panic(err)
		}
		cfg5 = &Config{}
	}()
	_ = cfg5.X

	var cfg6 *Config
	func() {
		defer paramCancel()
		if err != nil {
			panic(err)
		}
		cfg6 = &Config{}
	}()
	_ = cfg6.X

	var cfg7 *Config
	func() {
		cleanup := func() { log.Print("done") }
		defer cleanup()
		if err != nil {
			panic(err)
		}
		cfg7 = &Config{}
	}()
	_ = cfg7.X

	var cfg8 *Config
	outerCleanup := func() { log.Print("done") }
	aliasCleanup := outerCleanup
	func() {
		defer aliasCleanup()
		if err != nil {
			panic(err)
		}
		cfg8 = &Config{}
	}()
	_ = cfg8.X

	var cfg9 *Config
	var mu sync.Mutex
	func() {
		mu.Lock()
		unlock := mu.Unlock
		safePkg := pkgSafeCleanup
		defer unlock()
		defer safePkg()
		if err != nil {
			panic(err)
		}
		cfg9 = &Config{}
	}()
	_ = cfg9.X
}

func deferRecoveringAndUnknownControls(fn func(), cond bool, err error) {
	var cfg1 *Config
	func() {
		recoverFn := func() { _ = recover() }
		defer recoverFn()
		if err != nil {
			panic(err)
		}
		cfg1 = &Config{}
	}()
	_ = cfg1.X // want "unguarded use of (pointer|non-stable expression) \"cfg1\""

	var cfg2 *Config
	func() {
		defer fn()
		if err != nil {
			panic(err)
		}
		cfg2 = &Config{}
	}()
	_ = cfg2.X // want "unguarded use of (pointer|non-stable expression) \"cfg2\""

	var cfg3 *Config
	func() {
		defer globalCleanup()
		if err != nil {
			panic(err)
		}
		cfg3 = &Config{}
	}()
	_ = cfg3.X // want "unguarded use of (pointer|non-stable expression) \"cfg3\""

	var cfg4 *Config
	func() {
		cleanup := func() { log.Print("done") }
		keepFnAddr(&cleanup)
		defer cleanup()
		if err != nil {
			panic(err)
		}
		cfg4 = &Config{}
	}()
	_ = cfg4.X // want "unguarded use of (pointer|non-stable expression) \"cfg4\""

	var cfg5 *Config
	func() {
		cleanup := func() { log.Print("done") }
		if cond {
			cleanup = fn
		}
		defer cleanup()
		if err != nil {
			panic(err)
		}
		cfg5 = &Config{}
	}()
	_ = cfg5.X // want "unguarded use of (pointer|non-stable expression) \"cfg5\""

	var cfg6 *Config
	outerFn := func() { log.Print("done") }
	swap := func() { outerFn = func() { _ = recover() } }
	swap()
	func() {
		defer outerFn()
		if err != nil {
			panic(err)
		}
		cfg6 = &Config{}
	}()
	_ = cfg6.X // want "unguarded use of (pointer|non-stable expression) \"cfg6\""

	var cfg7 *Config
	func() {
		var c context.CancelFunc = func() { _ = recover() }
		defer c()
		if err != nil {
			panic(err)
		}
		cfg7 = &Config{}
	}()
	_ = cfg7.X // want "unguarded use of (pointer|non-stable expression) \"cfg7\""

	var cfg8 *Config
	func() {
		var c context.CancelFunc = fn
		defer c()
		if err != nil {
			panic(err)
		}
		cfg8 = &Config{}
	}()
	_ = cfg8.X // want "unguarded use of (pointer|non-stable expression) \"cfg8\""

	var cfg9 *Config
	func() {
		defer context.CancelFunc(fn)()
		if err != nil {
			panic(err)
		}
		cfg9 = &Config{}
	}()
	_ = cfg9.X // want "unguarded use of (pointer|non-stable expression) \"cfg9\""
}
`,
	}
	runFlowPackageBothModes(t, files, "seqlogical")
}

func TestStdlibInterfaceVsConcreteDeferRecovery(t *testing.T) {
	files := map[string]string{
		"ifacedefer/ifacedefer.go": `package ifacedefer

import (
	"io"
	"os"
	"sync"
)

type S struct{ X int }

func stdlibInterfaceDeferMayRecover(c io.Closer, f *os.File, mu *sync.Mutex, bad bool) {
	// Stdlib interface method defer may dynamically call recover().
	var p1 *S
	func() {
		if c != nil {
			defer c.Close()
		}
		if bad {
			panic("boom")
		}
		p1 = &S{}
	}()
	_ = p1.X // want "unguarded use of (pointer|non-stable expression) \"p1\""

	// Interface method expression defer may also dynamically call recover().
	var p2 *S
	func() {
		if c != nil {
			defer io.Closer.Close(c)
		}
		if bad {
			panic("boom")
		}
		p2 = &S{}
	}()
	_ = p2.X // want "unguarded use of (pointer|non-stable expression) \"p2\""

	// Local closure variable holding an interface method value may recover().
	var p3 *S
	if c != nil {
		closeFn := c.Close
		func() {
			defer closeFn()
			if bad {
				panic("boom")
			}
			p3 = &S{}
		}()
	}
	_ = p3.X // want "unguarded use of (pointer|non-stable expression) \"p3\""

	// Concrete stdlib methods (*os.File.Close, (*sync.Mutex).Unlock) never recover().
	var ok1 *S
	func() {
		if f != nil {
			defer f.Close()
		}
		if bad {
			panic("unrecovered")
		}
		ok1 = &S{}
	}()
	_ = ok1.X

	var ok2 *S
	func() {
		if mu != nil {
			defer mu.Unlock()
		}
		if bad {
			panic("unrecovered")
		}
		ok2 = &S{}
	}()
	_ = ok2.X
}
`,
	}
	runFlowPackageBothModes(t, files, "ifacedefer")
}

func TestDeferRecoverClassificationUnit(t *testing.T) {
	src := `package defercls

import (
	"context"
	"io"
	"os"
	"sync"
)

func samePkgCleanup() {}
func samePkgRecover() { _ = recover() }

func sample(c io.Closer, f *os.File, mu *sync.Mutex, cancel context.CancelFunc) {
	defer f.Close()
	defer mu.Unlock()
	defer c.Close()
	defer io.Closer.Close(c)
	defer func() { _ = recover() }()
	defer func() { _ = 1 }()
	defer samePkgCleanup()
	defer samePkgRecover()
	defer cancel()
	defer recover()
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "defercls.go", src, 0)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	pkg, err := (&types.Config{Importer: importer.Default()}).Check("defercls", fset, []*ast.File{file}, info)
	if err != nil {
		t.Fatalf("typecheck: %v", err)
	}

	var calls []*ast.CallExpr
	ast.Inspect(file, func(n ast.Node) bool {
		if ds, ok := n.(*ast.DeferStmt); ok && ds.Call != nil {
			calls = append(calls, ds.Call)
		}
		return true
	})

	flow := &funcFlow{
		pass: &analysis.Pass{
			Fset:      fset,
			Files:     []*ast.File{file},
			Pkg:       pkg,
			TypesInfo: info,
		},
		info:       info,
		typeCaches: newFlowTypeCaches(),
	}

	tests := []struct {
		name           string
		wantMayRecover bool
		wantExplicit   bool
	}{
		{name: "os.File.Close", wantMayRecover: false, wantExplicit: false},
		{name: "sync.Mutex.Unlock", wantMayRecover: false, wantExplicit: false},
		{name: "io.Closer.Close", wantMayRecover: true, wantExplicit: false},
		{name: "io.Closer.Close method expr", wantMayRecover: true, wantExplicit: false},
		{name: "inline recovering FuncLit", wantMayRecover: true, wantExplicit: true},
		{name: "inline non-recovering FuncLit", wantMayRecover: false, wantExplicit: false},
		{name: "same-package non-recovering func", wantMayRecover: false, wantExplicit: false},
		{name: "same-package recovering func", wantMayRecover: true, wantExplicit: true},
		{name: "context.CancelFunc", wantMayRecover: false, wantExplicit: false},
		{name: "direct defer recover builtin", wantMayRecover: false, wantExplicit: false},
	}
	if len(calls) != len(tests) {
		t.Fatalf("found %d defer calls, want %d", len(calls), len(tests))
	}
	for i, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := flow.deferCallMayRecover(calls[i]); got != tc.wantMayRecover {
				t.Errorf("deferCallMayRecover = %v, want %v", got, tc.wantMayRecover)
			}
			if got := flow.deferHasExplicitRecover(calls[i]); got != tc.wantExplicit {
				t.Errorf("deferHasExplicitRecover = %v, want %v", got, tc.wantExplicit)
			}
		})
	}
}
