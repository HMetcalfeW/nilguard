package analyzer

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
	"golang.org/x/tools/go/cfg"
)

// TestItem1NamedResultDeferCreationStateIsolation verifies that named results
// in deferred closures never inherit creation-site non-nil proofs, companion
// links, copy-aliases, or container facts, and that result-bearing returns
// count as post-creation writes for non-defer closures capturing named-result
// containers.
func TestItem1NamedResultDeferCreationStateIsolation(t *testing.T) {
	files := map[string]string{
		"item1/item1.go": `package item1

import "io"

type Conn struct{ fd int }
type Item struct{ X int }

func dial() (*Conn, error) { return &Conn{}, nil }

func Open(fail bool) (c *Conn, err error) {
	c = &Conn{}
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	if fail {
		return nil, nil
	}
	return c, nil
}

func OpenCompanionLeak(fail bool) (c *Conn, err error) {
	c, err = dial()
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	if fail {
		return nil, nil
	}
	return c, err
}

func OpenAliasLeak(fail bool) (c *Conn, err error) {
	local := &Conn{}
	c = local
	defer func() {
		_ = local.fd
		_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
	}()
	if fail {
		return nil, nil
	}
	return c, nil
}

func NamedSliceDeferLeak(fail bool) (xs []*Item, err error) {
	xs = []*Item{{}}
	defer func() {
		for _, v := range xs {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	if fail {
		return []*Item{nil}, nil
	}
	return xs, nil
}

func NamedSliceGoPostReturnWrite(fail bool) (xs []*Item) {
	xs = []*Item{{}}
	go func() {
		for _, v := range xs {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	if fail {
		return []*Item{nil}
	}
	return xs
}

func OpenSafeControl(fail bool) (c *Conn, err error) {
	c = &Conn{}
	defer func() {
		if err == nil {
			_ = c.fd
		}
	}()
	if fail {
		return nil, io.EOF
	}
	return c, nil
}
`,
	}
	runFlowPackageBothModes(t, files, "item1")
}

// TestItem2RDefer3StepEvaluationSoundness verifies [R-DEFER] 3-step soundness:
//   - solveErrVarStatus / updateErrStatusBlockNode invalidations (&e, errors.As,
//     range, select, conditional IIFE writes),
//   - isClosedProvablyNonNilErrExpr on nillable slice/map conversions
//     (MultiErr(nil)), locally mutated imported sentinels, and context-only
//     Canceled / DeadlineExceeded,
//   - companion-linked `conn, dErr := dial(); return conn, dErr`, and
//   - non-escaping sync stored closure exemptions vs nested escaping closures.
func TestItem2RDefer3StepEvaluationSoundness(t *testing.T) {
	t.Run("err_var_mutations_and_type_conversions", func(t *testing.T) {
		files := map[string]string{
			"otherpkg/sentinels.go": `package otherpkg

import "errors"

var (
	ErrMutated   = errors.New("mutated")
	ErrAddrTaken = errors.New("addr")
	ErrClean     = errors.New("clean")
	Canceled     = errors.New("not context")
	DeadlineExceeded = errors.New("not context deadline")
)
`,
			"item2/item2.go": `package item2

import (
	"context"
	"errors"
	"io"

	"otherpkg"
)

type Conn struct{ fd int }

func dial() (*Conn, error) { return &Conn{}, nil }
func clearErr(_ *error)    {}
func anyErr() error        { return nil }

type MultiErr []error

func (m MultiErr) Error() string { return "multi" }

type MapErr map[string]string

func (m MapErr) Error() string { return "map" }

type StrErr string

func (s StrErr) Error() string { return string(s) }

type MyPtrErr struct{ Msg string }

func (e *MyPtrErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func mutateImportedSentinels() {
	otherpkg.ErrMutated = nil
	_ = &otherpkg.ErrAddrTaken
}

func ErrMutatedByAddrCall() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	e := errors.New("boom")
	clearErr(&e)
	return nil, e
}

func ErrMutatedByErrorsAs() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	var e error = io.EOF
	_ = errors.As(anyErr(), &e)
	return nil, e
}

func ErrMutatedByRange(errs []error) (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	e := io.EOF
	for _, e = range errs {
	}
	return nil, e
}

func ErrMutatedBySelect(ch <-chan error) (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	e := io.EOF
	select {
	case e = <-ch:
	default:
	}
	return nil, e
}

func ErrMutatedByConditionalIIFE(cond bool) (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	e := io.EOF
	func() {
		if cond {
			e = nil
		}
	}()
	return nil, e
}

func ErrSetByUnconditionalIIFEBranches(cond bool) (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd
		}
	}()
	var e error
	func() {
		if cond {
			e = io.EOF
		} else {
			e = errors.New("other")
		}
	}()
	return nil, e
}

func MultiErrNilSliceResult() (c *Conn, err MultiErr) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	return nil, MultiErr(nil)
}

func MultiErrNilInInterfaceResult() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	return nil, MultiErr(nil)
}

func MapErrNilResult() (c *Conn, err MapErr) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	return nil, MapErr(nil)
}

func ValidConvertedErrors(mode int) (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd
		}
	}()
	switch mode {
	case 0:
		return nil, StrErr("value err")
	case 1:
		return nil, MultiErr([]error{io.EOF})
	case 2:
		return nil, MapErr(make(map[string]string))
	case 3:
		return nil, context.Canceled
	case 4:
		return nil, context.DeadlineExceeded
	default:
		return nil, otherpkg.ErrClean
	}
}

func DisqualifiedImportedSentinels(mode int) (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	switch mode {
	case 0:
		return nil, otherpkg.ErrMutated
	case 1:
		return nil, otherpkg.ErrAddrTaken
	case 2:
		return nil, otherpkg.Canceled
	default:
		return nil, otherpkg.DeadlineExceeded
	}
}

func CompanionLinkedPairReturn() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd
		}
	}()
	conn, dErr := dial()
	return conn, dErr
}

func CompanionLinkedPairSameNamedErr() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd
		}
	}()
	conn, err := dial()
	return conn, err
}

func CompanionLinkedWrongBranch() (c *Conn, err error) {
	defer func() {
		if err != nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	conn, dErr := dial()
	return conn, dErr
}

func SyncStoredClosureExempt() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd
		}
	}()
	step := func() {
		c = &Conn{}
		err = io.EOF
	}
	step()
	return dial()
}

func NestedEscapingGoInIIFEDisqualifiesErr() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	func() {
		go func() {
			err = anyErr()
		}()
	}()
	return dial()
}

func NestedEscapingGoInSyncStoredDisqualifiesConn() (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd // want "pointer \"c\" is used in this function but never nil-checked"
		}
	}()
	helper := func() {
		go func() {
			c = nil
		}()
	}
	helper()
	return dial()
}
`,
		}
		runFlowPackageBothModes(t, files, "item2")
	})
}

// TestItem3PkgVarsCompoundWritesAndCallTargetsPkgPaths unit-tests
// buildPkgVarIndex, (*funcFlow).callTargetsPkgPaths, and
// (*funcFlow).callTargetsPkgObj across direct calls, compound field/index/clear/
// delete writes, and callback arguments such as once.Do(initG).
func TestItem3PkgVarsCompoundWritesAndCallTargetsPkgPaths(t *testing.T) {
	src := `package pkgtarget

import "sync"

type Conn struct{ X int }
type Server struct {
	mu   sync.Mutex
	conn *Conn
}

var (
	g      *Server
	gAlloc = &Server{conn: &Conn{}}
	gSlice []*Conn
	gMap   map[string]*Conn
	once   sync.Once
)

type Helper struct{}

func (Helper) methodInit() {
	g = &Server{}
}

func resetG() {
	g = nil
}

func initG() {
	g = &Server{conn: &Conn{}}
}

func resetConnField() {
	gAlloc.conn = nil
}

func resetSliceElem() {
	gSlice[0] = nil
}

func clearGlobalMap() {
	clear(gMap)
}

func deleteGlobalMapKey() {
	delete(gMap, "k")
}

func exerciseCalls(h Helper) {
	resetG()
	resetConnField()
	resetSliceElem()
	clearGlobalMap()
	deleteGlobalMapKey()
	once.Do(initG)
	once.Do(resetConnField)
	once.Do(h.methodInit)
}
`
	fset := token.NewFileSet()
	af, err := parser.ParseFile(fset, "pkgtarget.go", src, 0)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	files := []*ast.File{af}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	conf := types.Config{Importer: importer.Default()}
	pkg, err := conf.Check("pkgtarget", fset, files, info)
	if err != nil {
		t.Fatalf("type-check: %v", err)
	}
	pass := &analysis.Pass{
		Fset:      fset,
		Files:     files,
		Pkg:       pkg,
		TypesInfo: info,
		ResultOf: map[*analysis.Analyzer]any{
			inspect.Analyzer: inspector.New(files),
		},
	}

	idx := buildPkgVarIndex(pass)
	gObj := pkg.Scope().Lookup("g")
	gAllocObj := pkg.Scope().Lookup("gAlloc")
	gSliceObj := pkg.Scope().Lookup("gSlice")
	gMapObj := pkg.Scope().Lookup("gMap")
	if gObj == nil || gAllocObj == nil || gSliceObj == nil || gMapObj == nil {
		t.Fatal("missing expected package-scope objects")
	}
	// Compound field mutation `gAlloc.conn = nil` must NOT disqualify bare `gAlloc` from guaranteedNonNil.
	if !idx.isGuaranteedNonNilPkgVar(gAllocObj) {
		t.Fatal("gAlloc should remain guaranteedNonNil when only gAlloc.conn is mutated")
	}

	tc := newFlowTypeCaches()
	tc.pkgVars = idx
	ff := newFuncFlow(pass, info, DefaultConfig(), nil, nil, false, tc)

	var calls []*ast.CallExpr
	for _, decl := range af.Decls {
		fd, ok := decl.(*ast.FuncDecl)
		if !ok || fd.Name.Name != "exerciseCalls" {
			continue
		}
		for _, stmt := range fd.Body.List {
			if es, ok := stmt.(*ast.ExprStmt); ok {
				if call, ok := es.X.(*ast.CallExpr); ok {
					calls = append(calls, call)
				}
			}
		}
	}
	if len(calls) != 8 {
		t.Fatalf("got %d calls in exerciseCalls, want 8", len(calls))
	}

	displaysOf := func(ps []canonPath) []string {
		out := make([]string, len(ps))
		for i, p := range ps {
			out[i] = p.canonDisplay
		}
		return out
	}

	tests := []struct {
		name        string
		call        *ast.CallExpr
		wantPaths   []string
		wantTargets map[types.Object]bool
	}{
		{
			name:        "direct_resetG",
			call:        calls[0],
			wantPaths:   []string{"g"},
			wantTargets: map[types.Object]bool{gObj: true, gAllocObj: false},
		},
		{
			name:        "compound_field_gAlloc_conn",
			call:        calls[1],
			wantPaths:   []string{"gAlloc.conn"},
			wantTargets: map[types.Object]bool{gObj: false, gAllocObj: false},
		},
		{
			name:        "compound_index_gSlice_0",
			call:        calls[2],
			wantPaths:   []string{"gSlice[0]"},
			wantTargets: map[types.Object]bool{gSliceObj: false},
		},
		{
			name:        "builtin_clear_gMap",
			call:        calls[3],
			wantPaths:   []string{"gMap"},
			wantTargets: map[types.Object]bool{gMapObj: false},
		},
		{
			name:        "builtin_delete_gMap_key",
			call:        calls[4],
			wantPaths:   []string{`gMap[string:"k"]`},
			wantTargets: map[types.Object]bool{gMapObj: false},
		},
		{
			name:        "callback_once_Do_initG",
			call:        calls[5],
			wantPaths:   []string{"g"},
			wantTargets: map[types.Object]bool{gObj: true, gAllocObj: false},
		},
		{
			name:        "callback_once_Do_resetConnField",
			call:        calls[6],
			wantPaths:   []string{"gAlloc.conn"},
			wantTargets: map[types.Object]bool{gObj: false, gAllocObj: false},
		},
		{
			name:        "callback_method_value",
			call:        calls[7],
			wantPaths:   []string{"g"},
			wantTargets: map[types.Object]bool{gObj: true},
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got := displaysOf(ff.callTargetsPkgPaths(tt.call))
			if !slices.Equal(got, tt.wantPaths) {
				t.Errorf("callTargetsPkgPaths() = %v, want %v", got, tt.wantPaths)
			}
			for obj, want := range tt.wantTargets {
				if gotObj := ff.callTargetsPkgObj(tt.call, obj); gotObj != want {
					t.Errorf("callTargetsPkgObj(%s) = %v, want %v", obj.Name(), gotObj, want)
				}
			}
		})
	}

	// Nil-receiver / nil-call defensive checks.
	var nilFF *funcFlow
	if nilFF.callTargetsPkgPaths(calls[0]) != nil || nilFF.callTargetsPkgObj(calls[0], gObj) {
		t.Fatal("nil *funcFlow should return nil/false")
	}
	if ff.callTargetsPkgPaths(nil) != nil || ff.callTargetsPkgObj(nil, gObj) || ff.callTargetsPkgObj(calls[0], nil) {
		t.Fatal("nil call or root should return nil/false")
	}
}

// TestItem4ContainerMutationAndPostCreationWriteChecks verifies container
// inheritance disqualification on elemAddrTakenRoot / elementAliased, post-
// creation IIFE & shared-backing append & method-receiver mutations, cross-
// closure real-call mutations, `go fill(xs)`, synchronous GoStmt/DeferStmt arg
// writes, and Gate-2 nil-safety guards in closures.go.
func TestItem4ContainerMutationAndPostCreationWriteChecks(t *testing.T) {
	files := map[string]string{
		"item4/item4.go": `package item4

type Item struct{ X int }

type Items []*Item

func (s Items) Reset() {
	if len(s) > 0 {
		s[0] = nil
	}
}

func fill(_ []*Item)        {}
func run(fn func(), _ int)  { fn() }

func ElemAddrTakenDisqualifiesContainer() {
	xs := []*Item{{}}
	ptr := &xs[0]
	go func() {
		for _, v := range xs {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	*ptr = nil
}

func ElementAliasedArraySliceDisqualifiesContainer() {
	arr := [1]*Item{{}}
	sl := arr[:]
	go func() {
		for _, v := range arr {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	sl[0] = nil
}

func PostCreationSyncIIFEMutatesContainer() {
	xs := []*Item{{}}
	go func() {
		for _, v := range xs {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	func() {
		xs[0] = nil
	}()
}

func PostCreationSharedBackingAppendMutatesContainer() {
	xs1 := []*Item{{}}
	go func() {
		for _, v := range xs1 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	_ = append(xs1[:0], nil)

	xs2 := []*Item{{}}
	sub := xs2[:0]
	go func() {
		for _, v := range xs2 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	_ = append(sub, nil)
}

func MethodReceiverAndCrossClosureCallMutatesContainer() {
	xs1 := Items{{}}
	go func() {
		for _, v := range xs1 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	xs1.Reset()

	xs2 := Items{{}}
	go func() {
		for _, v := range xs2 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	go func() {
		xs2.Reset()
	}()

	xs3 := []*Item{{}}
	go func() {
		for _, v := range xs3 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	go func() {
		fill(xs3)
	}()
}

func GoFillBeforeAndAfterClosureCreation() {
	xs1 := []*Item{{}}
	go fill(xs1)
	fn := func() {
		for _, v := range xs1 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}
	fn()

	xs2 := []*Item{{}}
	go func() {
		for _, v := range xs2 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	go fill(xs2)
}

func GoStmtAndDeferStmtSynchronousArgMutations() {
	p1 := &Item{}
	go run(func() {
		_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"
	}, func() int {
		p1 = nil
		return 0
	}())

	p2 := &Item{}
	go func(_ int) {
		_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
	}(func() int {
		p2 = nil
		return 0
	}())

	p3 := &Item{}
	defer func(_ int) {
		_ = p3.X // want "pointer \"p3\" is used in this function but never nil-checked"
	}(func() int {
		p3 = nil
		return 0
	}())

	pSafe := &Item{}
	go run(func() {
		_ = pSafe.X
	}, 42)
}
`,
	}
	runFlowPackageBothModes(t, files, "item4")

	t.Run("gate2_nil_safety_guards", func(t *testing.T) {
		pkg := types.NewPackage("example.com/gate2", "gate2")
		fnObj := types.NewFunc(token.NoPos, pkg, "NotAVar", types.NewSignatureType(nil, nil, nil, nil, nil, false))
		vItem := types.NewVar(token.NoPos, pkg, "xs", types.NewSlice(types.NewPointer(types.Typ[types.Int])))

		ff := &funcFlow{
			info:         &types.Info{},
			containers:   newContainerTable(),
			syncIIFELits: make(map[*ast.FuncLit]bool),
		}
		cid := ff.containers.intern(bareVarPath(vItem))

		// 1. hasReachablePostCreationWrite with non-*types.Var types.Object must not panic.
		sites := []closureCreationSite{{blk: &cfg.Block{}, nodeIdx: 0}}
		if ff.hasReachablePostCreationWrite(sites, fnObj, false, nil, false, false, nil) {
			t.Fatal("expected false for non-*types.Var object")
		}

		// 2. anyNonIIFEClosureMutatesContainer with nil Body FuncLit must not panic.
		bodylessLit := &ast.FuncLit{Type: &ast.FuncType{}}
		selfLit := &ast.FuncLit{Type: &ast.FuncType{}}
		nonIIFE := map[*ast.FuncLit]bool{bodylessLit: true}
		if ff.anyNonIIFEClosureMutatesContainer(nil, nonIIFE, selfLit, nil, false, nil, cid) {
			t.Fatal("expected false for bodyless FuncLit")
		}

		// 3. updateErrStatusBlockNode with nil-Body syncIIFELit must not panic.
		ff.syncIIFELits[bodylessLit] = true
		blk := &cfg.Block{
			Nodes: []ast.Node{
				&ast.ExprStmt{X: &ast.CallExpr{Fun: bodylessLit}},
			},
		}
		cur := map[types.Object]errVarStatus{}
		ff.updateErrStatusBlockNode(blk, 0, cur, nil)
	})
}

// TestItem5NonInlinedDeferCallsAtIIFEExit verifies that IIFE exit defer
// evaluation handles conditional/loop deferred FuncLits and non-FuncLit
// deferred builtins (clear, delete, copy, append) and real calls (s.Reset(),
// mutate(&s.conn)).
func TestItem5NonInlinedDeferCallsAtIIFEExit(t *testing.T) {
	files := map[string]string{
		"item5/item5.go": `package item5

type Item struct{ X int }

type Srv struct {
	conn *Item
}

func (s *Srv) Reset()       {}
func mutate(_ **Item)       {}

func DeferClearSliceInIIFE(cond bool) {
	xs1 := []*Item{{}}
	func() {
		defer clear(xs1)
	}()
	_ = xs1[0].X // want "path \"xs1\\[0\\]\" is used in this function but never nil-checked"

	xs2 := []*Item{{}}
	func() {
		if cond {
			defer clear(xs2)
		}
	}()
	_ = xs2[0].X // want "path \"xs2\\[0\\]\" is used in this function but never nil-checked"
}

func ConditionalAndLoopDeferFuncLitInIIFE(cond bool, n int) {
	xs1 := []*Item{{}}
	func() {
		if cond {
			defer func() {
				xs1[0] = nil
			}()
		}
	}()
	_ = xs1[0].X // want "path \"xs1\\[0\\]\" is used in this function but never nil-checked"

	xs2 := []*Item{{}}
	func() {
		for i := 0; i < n; i++ {
			defer func() {
				xs2[0] = nil
			}()
		}
	}()
	_ = xs2[0].X // want "path \"xs2\\[0\\]\" is used in this function but never nil-checked"

	// Multi-execution loop defer dependency: 1st execution keeps q non-nil, 2nd sets q = nil.
	p := &Item{}
	q := &Item{}
	func() {
		for i := 0; i < 2; i++ {
			defer func() {
				q = p
				p = nil
			}()
		}
	}()
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

func DeferDeleteCopyAppendAndRealCallsInIIFE(nilSrc []*Item, cond bool) {
	m1 := map[string]*Item{"a": {}}
	func() {
		defer delete(m1, "a")
	}()
	_ = m1["a"].X // want "path \"m1\\[\\\\\"a\\\\\"\\]\" is used in this function but never nil-checked"

	m2 := map[string]*Item{"a": {}}
	func() {
		if cond {
			defer delete(m2, "a")
		}
	}()
	_ = m2["a"].X // want "path \"m2\\[\\\\\"a\\\\\"\\]\" is used in this function but never nil-checked"

	xsCopy := []*Item{{}}
	func() {
		defer copy(xsCopy, nilSrc)
	}()
	_ = xsCopy[0].X // want "path \"xsCopy\\[0\\]\" is used in this function but never nil-checked"

	xsAppend := []*Item{{}}
	func() {
		defer func() {
			_ = append(xsAppend[:0], nil)
		}()
	}()
	_ = xsAppend[0].X // want "path \"xsAppend\\[0\\]\" is used in this function but never nil-checked"

	s1 := &Srv{conn: &Item{}}
	func() {
		defer s1.Reset()
	}()
	// In -strict mode Row 4b on s1.Reset() clears hard proof; in both modes &s2.conn kills s2.conn.
	_ = s1

	s2 := &Srv{conn: &Item{}}
	func() {
		defer mutate(&s2.conn)
	}()
	_ = s2.conn.X // want "path \"s2\\.conn\" is used in this function but never nil-checked"

	// Conditional clear(map) must NOT falsely establish allElemsHard on the !cond path,
	// whereas unconditional clear(map) DOES reset map elements to empty-init.
	mCondClear := map[string]*Item{"a": nil}
	func() {
		if cond {
			defer clear(mCondClear)
		}
	}()
	for _, v := range mCondClear {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}

	mUncondClear := map[string]*Item{"a": nil}
	func() {
		defer clear(mUncondClear)
	}()
	for _, v := range mUncondClear {
		_ = v.X
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "item5")
}

// TestItem6DirectClosureAndIIFEArgContainerElementProofs verifies that direct
// `go`, `defer`, and synchronous IIFE argument binding preserves container
// element non-nil and zero-init proofs for both stable (`xs[i]`, `xs[0]`) and
// non-stable (`xs[i+1]`, `([]*Item{{}})[i+1]`) slice/array index expressions.
func TestItem6DirectClosureAndIIFEArgContainerElementProofs(t *testing.T) {
	bothModesFiles := map[string]string{
		"item6/item6.go": `package item6

type Item struct{ X int }

func DirectArgContainerElementProofs(i, n int, unguarded *Item) {
	xs := []*Item{{}, {}}
	go func(q *Item) {
		_ = q.X
	}(xs[i])
	defer func(q *Item) {
		_ = q.X
	}(xs[i])
	func(q *Item) {
		_ = q.X
	}(xs[i])

	// Non-stable index expressions on proven all-non-nil slices and arrays.
	go func(q *Item) {
		_ = q.X
	}(xs[i+1])
	defer func(q *Item) {
		_ = q.X
	}(xs[i+1])
	func(q *Item) {
		_ = q.X
	}(xs[i+1])
	go func(q *Item) {
		_ = q.X
	}(([]*Item{{}})[i+1])

	arr := [2]*Item{{}, {}}
	go func(q *Item) {
		_ = q.X
	}(arr[i])
	func(q *Item) {
		_ = q.X
	}(arr[i+1])

	// Constant-index proofs vs nil slot vs variable index on partial container.
	partial := []*Item{{}, nil}
	go func(q *Item) {
		_ = q.X
	}(partial[0])
	func(q *Item) {
		_ = q.X
	}(partial[0])

	go func(q *Item) {
		_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
	}(partial[1])
	go func(q *Item) {
		_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
	}(partial[i])

	// Zero-initialized slice propagates knownNil (prunes != nil branch and flags direct use).
	zeros := make([]*Item, n)
	go func(q *Item) {
		_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
	}(zeros[i])
	func(q *Item) {
		if q != nil {
			_ = unguarded.X
		}
	}(zeros[i])
	go func(q *Item) {
		if q != nil {
			_ = unguarded.X
		}
	}(zeros[i+1])
}
`,
	}
	runFlowPackageBothModes(t, bothModesFiles, "item6")

	// Soft container proof (`fill(xs)`): proves q policyTrustedNonNil (so `_ = q.X`
	// is clean), without hard-pruning `if q == nil` (unlike allElemsHard).
	t.Run("soft_vs_hard_container_elem_arg", func(t *testing.T) {
		softFiles := map[string]string{
			"item6soft/item6soft.go": `package item6soft

type Item struct{ X int }

func fill(_ []*Item) {}

func SoftVsHardElemArg(i int, unguarded1, unguarded2, unguarded3 *Item) {
	hardXS := []*Item{{}, {}}
	go func(q *Item) {
		if q == nil {
			_ = unguarded1.X
		}
	}(hardXS[i])

	xs := []*Item{{}, {}}
	fill(xs)
	go func(q *Item) {
		_ = q.X
		if q == nil {
			_ = unguarded2.X // want "pointer \"unguarded2\" is used in this function but never nil-checked"
		}
	}(xs[i])
	func(q *Item) {
		_ = q.X
		if q == nil {
			_ = unguarded3.X // want "pointer \"unguarded3\" is used in this function but never nil-checked"
		}
	}(xs[i+1])
}
`,
		}
		runFlowPackageBothModes(t, softFiles, "item6soft")
	})
}

// TestItem7TypeParamAliasesInFlowPanic verifies that types.Unalias is applied
// before every *types.TypeParam assertion in flow_panic.go so Go 1.22+ type
// aliases over type parameters (`type S = T`) accurately model runtime panics
// inside recover()-guarded IIFEs and never confuse TypeParam constraints with
// runtime interface types.
func TestItem7TypeParamAliasesInFlowPanic(t *testing.T) {
	files := map[string]string{
		"item7/item7.go": `package item7

type Item struct{ X int }

func GenericSliceAliasInRecoverIIFE[T ~[]int](s T) {
	var p *Item
	func() {
		defer func() { _ = recover() }()
		type S = T
		var x S = s
		_ = x[0]
		p = &Item{}
	}()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func GenericMapAliasWriteInRecoverIIFE[T ~map[any]int](m T, key any) {
	if m == nil {
		return
	}
	var p *Item
	func() {
		defer func() { _ = recover() }()
		type M = T
		var x M = m
		x[key] = 1
		p = &Item{}
	}()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func GenericSliceToArrayConvAliasInRecoverIIFE[TS ~[]int, TA ~[2]int](s TS) {
	var p *Item
	func() {
		defer func() { _ = recover() }()
		type S = TS
		type A = TA
		var x S = s
		_ = A(x)
		p = &Item{}
	}()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}
`,
	}
	runFlowPackageBothModes(t, files, "item7")

	t.Run("unit_type_alias_wrapping_typeparam", func(t *testing.T) {
		pkg := types.NewPackage("example.com/tpalias", "tpalias")
		tpObj := types.NewTypeName(token.NoPos, pkg, "T", nil)
		tp := types.NewTypeParam(tpObj, types.Universe.Lookup("any").Type())
		aliasObj := types.NewTypeName(token.NoPos, pkg, "AliasT", nil)
		aliasT := types.NewAlias(aliasObj, tp)

		// An alias of a TypeParam constrained by `any` is NOT a runtime interface type.
		if isInterfaceType(aliasT) {
			t.Fatal("isInterfaceType(type AliasT = T) returned true, want false")
		}
	})
}

// TestItemEdgeBranchesAndCoverage exercises additional edge branches across
// pkgvars.go, closures.go, flow_iife.go, and flow_panic.go (outer backing-alias
// defers in IIFEs, parameterized conditional/multi-site IIFE defers,
// hasLaterRecover in IIFE defers, variadic shared-backing append, ValueSpec
// error propagation, unstable compound pkg-var writes, and generic map-literal
// recover panics).
func TestItemEdgeBranchesAndCoverage(t *testing.T) {
	files := map[string]string{
		"edges/edges.go": `package edges

import (
	"errors"
	"io"
)

type Item struct{ X int }
type Conn struct{ fd int }
type MyPtrErr struct{ Msg string }

func (e *MyPtrErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

type ValGlobal struct{ N int }

func (v *ValGlobal) Mutate() {
	if v != nil {
		v.N++
	}
}

var (
	gSlice   []*Item
	gVal     ValGlobal
	gPtrErr  *MyPtrErr
)

func mutatePkgGlobalsEdge(i int, src []*Item, err error) {
	gSlice[i+1] = nil
	gSlice[:1][0] = nil
	copy(gSlice, src)
	_ = &gSlice[0]
	gVal.Mutate()
	_ = errors.As(err, &gPtrErr)
}

func mutateSlicePtr(_ *[]*Item) {}
func mutateElemPtr(_ **Item)    {}

func EdgeClosureAndIIFEBranches(cond bool, ch <-chan int, i int, key any) {
	// Outer backing alias cleared inside IIFE defer.
	xs := []*Item{{}}
	ys := xs[:1]
	func() {
		defer clear(ys)
	}()
	_ = xs[0].X // want "path \"xs\\[0\\]\" is used in this function but never nil-checked"

	// Parameterized conditional defer and multi-site select defer in IIFE.
	p1 := &Item{}
	out1 := &Item{}
	func() {
		if cond {
			defer func(q *Item) {
				out1 = q
			}(p1)
		}
	}()
	_ = out1.X

	out1Nil := &Item{}
	func() {
		if cond {
			defer func(q *Item) {
				out1Nil = q
			}(nil)
		}
	}()
	_ = out1Nil.X // want "pointer \"out1Nil\" is used in this function but never nil-checked"

	var out2 *Item
	func() {
		select {
		case <-ch:
			defer func(q *Item) { out2 = q }(nil)
		default:
			defer func(q *Item) { out2 = q }(&Item{})
		}
	}()
	_ = out2.X // want "pointer \"out2\" is used in this function but never nil-checked"

	// IIFE defer panic recovered by earlier-registered recover defer (hasLaterRecover).
	pRec := &Item{}
	func() {
		defer func() { _ = recover() }()
		defer func() {
			pRec = nil
			panic("inner defer panic")
		}()
	}()
	_ = pRec.X // want "pointer \"pRec\" is used in this function but never nil-checked"

	// Variadic shared-backing append with nil literal element & &xs / &xs[0] calls.
	vxs1 := []*Item{{}}
	go func() {
		for _, v := range vxs1 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	_ = append(vxs1[:0], []*Item{nil}...)

	vxs2 := []*Item{{}}
	go func() {
		for _, v := range vxs2 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()
	mutateSlicePtr(&vxs2)

	vxs3 := []*Item{{}}
	defer clear(vxs3)
	go func() {
		for _, v := range vxs3 {
			_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
		}
	}()

	// Non-stable inline partial array composite literal argument.
	go func(q *Item) {
		_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
	}(([2]*Item{{}})[i+1])

	_ = key
}

func GenericMapLitAndPtrArrayConvRecover[TM ~map[any]int, TS ~[]int, TPA ~*[2]int](key any, s TS) {
	var p1 *Item
	func() {
		defer func() { _ = recover() }()
		type M = TM
		_ = M{key: 1}
		p1 = &Item{}
	}()
	_ = p1.X // want "pointer \"p1\" is used in this function but never nil-checked"

	var p2 *Item
	func() {
		defer func() { _ = recover() }()
		type S = TS
		type PA = TPA
		var x S = s
		_ = PA(x)
		p2 = &Item{}
	}()
	_ = p2.X // want "pointer \"p2\" is used in this function but never nil-checked"
}

type MultiErr []error

func (m MultiErr) Error() string { return "m" }

func EdgeValueSpecAndConcreteErrBranch(cond bool, me MultiErr) (c *Conn, err error) {
	defer func() {
		if err == nil {
			_ = c.fd
		}
	}()
	var e1 error = io.EOF
	var e2 error = e1
	if cond {
		return nil, e2
	}
	if me != nil {
		return nil, StrErrLocal("ok")
	}
	c = &Conn{}
	return c, nil
}

type StrErrLocal string

func (s StrErrLocal) Error() string { return string(s) }
`,
	}
	runFlowPackageBothModes(t, files, "edges")
}

// TestPkgVarTargetingCallsInFlowAndCheckInvalidation verifies end-to-end Row 4b
// container/path/alias/postReportNonNil invalidation and [R-CHECK] kinds (b)/(c)
// check-breaking for direct same-package callees and callback arguments
// (e.g. once.Do(resetG), once.Do(initG)) targeting package-level variables.
func TestPkgVarTargetingCallsInFlowAndCheckInvalidation(t *testing.T) {
	t.Run("container_reset_and_check_invalidation", func(t *testing.T) {
		files := map[string]string{
			"pkgflow/pkgflow.go": `package pkgflow

import "sync"

type Item struct{ X int }

type Server struct {
	tag  int
	conn *Item
}

var (
	g          []*Item
	gUntouched []*Item
	gSlice     []*Item
	gMap       map[string]*Item
	gPtr       *Item
	gPtr2      *Item
	gPtr3      *Item
	gPtr4      *Item
	gPtr5      *Item
	gAlloc     = &Server{tag: 1, conn: &Item{}}
	gReinit    = &Server{tag: 1, conn: &Item{}}
	once       sync.Once
)

func resetG() {
	g = make([]*Item, 2)
}

func initG() {
	gPtr = &Item{}
}

func initGBool() bool {
	gPtr2 = &Item{}
	return true
}

func initG3() {
	gPtr3 = &Item{}
}

func initG5() {
	gPtr5 = &Item{}
}

func resetConnField() {
	gAlloc.conn = nil
}

func reinitAlloc() {
	gReinit = &Server{tag: 2}
}

func resetSliceElem() {
	gSlice[0] = nil
}

func clearGlobalMap() {
	clear(gMap)
}

func deleteGlobalMapKey() {
	delete(gMap, "k")
}

func unrelatedCall() {}
func useInt(_ int) bool { return true }

func DirectResetGClearsContainerAllElems() {
	g = []*Item{{}, {}}
	resetG()
	_ = g[0].X // want "path \"g\\[0\\]\" is used in this function but never nil-checked"
}

func CallbackOnceDoResetGClearsContainerAllElems() {
	g = []*Item{{}, {}}
	once.Do(resetG)
	_ = g[0].X // want "path \"g\\[0\\]\" is used in this function but never nil-checked"
}

func UntouchedGlobalContainerAcrossUnrelatedCallNegativeControl() {
	gUntouched = []*Item{{}, {}}
	unrelatedCall()
	_ = gUntouched[0].X
}

func InterveningInitGBreaksForwardCheckEmitsNG001() {
	_ = gPtr.X // want "pointer \"gPtr\" is used in this function but never nil-checked"
	initG()
	if gPtr == nil {
		return
	}
}

func InterveningOnceDoInitGBreaksForwardCheckEmitsNG001() {
	_ = gPtr.X // want "pointer \"gPtr\" is used in this function but never nil-checked"
	once.Do(initG)
	if gPtr == nil {
		return
	}
}

func InterveningInitGBoolBreaksSameExprCheckEmitsNG001() {
	if useInt(gPtr2.X) && initGBool() && gPtr2 != nil { // want "pointer \"gPtr2\" is used in this function but never nil-checked"
		unrelatedCall()
	}
}

func PostReportNonNilClearedOnTargetedPkgCallVsPreservedOnUnrelated() {
	_ = gPtr3.X // want "pointer \"gPtr3\" is used in this function but never nil-checked"
	initG3()
	_ = gPtr3.X // want "pointer \"gPtr3\" is used in this function but never nil-checked"

	_ = gPtr4.X // want "pointer \"gPtr4\" is used in this function but never nil-checked"
	unrelatedCall()
	_ = gPtr4.X
}

func AliasDemotedWithLinkTOnTargetedPkgCall(other *Item) {
	gPtr5 = &Item{}
	alias := gPtr5
	initG5()
	_ = alias.X
	if gPtr5 == nil {
		_ = other.X // want "pointer \"other\" is used in this function but never nil-checked"
	}
}

func GuaranteedNonNilRootPreservedWhileCompoundFieldAndReinitSubpathsTargeted(other *Item) {
	_ = gAlloc.tag
	_ = gAlloc.conn.X // want "path \"gAlloc\\.conn\" is used in this function but never nil-checked"
	resetConnField()
	if gAlloc.conn == nil {
		return
	}

	aliasReinit := gReinit
	reinitAlloc()
	_ = gReinit.tag
	_ = aliasReinit.tag
	if gReinit == nil {
		_ = other.X
	}
}

func CompoundSliceElemAndMapGlobalTargeting(i int, k string) {
	gSlice = []*Item{{}, {}}
	sub := gSlice[:]
	resetSliceElem()
	_ = gSlice[0].X // want "path \"gSlice\\[0\\]\" is used in this function but never nil-checked"
	_ = sub[0].X    // want "path \"sub\\[0\\]\" is used in this function but never nil-checked"

	_ = gSlice[i].X // want "path \"gSlice\\[i\\]\" is used in this function but never nil-checked"
	resetSliceElem()
	if gSlice[i] == nil {
		return
	}

	gMap = map[string]*Item{"k": {}}
	mAlias := gMap
	clearGlobalMap()
	for _, v := range mAlias {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}

	gMap = map[string]*Item{"k": {}}
	mAlias2 := gMap
	deleteGlobalMapKey()
	_ = gMap["k"].X    // want "path \"gMap\\[\\\\\"k\\\\\"\\]\" is used in this function but never nil-checked"
	_ = mAlias2["k"].X // want "path \"mAlias2\\[\\\\\"k\\\\\"\\]\" is used in this function but never nil-checked"

	_ = gMap[k].X // want "path \"gMap\\[k\\]\" is used in this function but never nil-checked"
	deleteGlobalMapKey()
	if gMap[k] == nil {
		return
	}
}
`,
		}
		runFlowPackageBothModes(t, files, "pkgflow")
	})
}
