package analyzer

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

const (
	testifyRequirePkg = "github.com/stretchr/testify/require"
	testifyAssertPkg  = "github.com/stretchr/testify/assert"
)

// testifyGuardKind classifies testify require/assert nil and error guards.
type testifyGuardKind uint8

const (
	testifyGuardNone testifyGuardKind = iota
	testifyRequireNotNil
	testifyRequireNil
	testifyRequireNoError
	testifyRequireTrue
	testifyRequireFalse
	testifyAssertNotNil
	testifyAssertNil
	testifyAssertNoError
	testifyAssertTrue
	testifyAssertFalse
)

// mayReturn reports whether call may return normally to the following
// statement. go/cfg consults mayReturn only for calls directly beneath an
// *ast.ExprStmt.
//
// Importantly, require.NotNil* and require.NoError* return normally when the
// assertion succeeds, so mayReturn MUST return true for them; they are handled
// via post-call fact refinement instead.
func mayReturn(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return true
	}
	if isBuiltinCall(info, call, "panic") {
		return false
	}

	fn, sel := calleeFunc(info, call)
	if fn == nil || fn.Pkg() == nil {
		return true
	}

	pkgPath := stripVendor(fn.Pkg().Path())
	name := fn.Name()
	sig, _ := fn.Type().(*types.Signature)
	hasRecv := sig != nil && sig.Recv() != nil

	switch pkgPath {
	case "os":
		return hasRecv || name != "Exit"
	case "runtime":
		return hasRecv || name != "Goexit"
	case "log":
		if !isLogTerminatorName(name) {
			return true
		}
		if !hasRecv {
			return false
		}
		return !hasNamedType(sig.Recv().Type(), "log", "Logger")
	case "testing":
		if !hasRecv || !isTestingTerminatorName(name) {
			return true
		}
		if isTestingReceiverType(sig.Recv().Type()) {
			return false
		}
		if sel != nil && isTestingReceiverType(sel.Recv()) {
			return false
		}
		return true
	default:
		return true
	}
}

func isLogTerminatorName(name string) bool {
	switch name {
	case "Fatal", "Fatalf", "Fatalln", "Panic", "Panicf", "Panicln":
		return true
	default:
		return false
	}
}

// isRecoverablePanicCall reports whether call terminates via a Go panic that
// can be caught by a deferred recover(): builtin panic, log.Panic*, or
// (*log.Logger).Panic*. Process- or goroutine-terminating calls (os.Exit,
// log.Fatal*, runtime.Goexit, testing.TB.Fatal*/FailNow/Skip*) return false.
func isRecoverablePanicCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	if isBuiltinCall(info, call, "panic") {
		return true
	}
	fn, _ := calleeFunc(info, call)
	if fn == nil || fn.Pkg() == nil || stripVendor(fn.Pkg().Path()) != "log" {
		return false
	}
	switch fn.Name() {
	case "Panic", "Panicf", "Panicln":
	default:
		return false
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig == nil || sig.Recv() == nil {
		return true
	}
	return hasNamedType(sig.Recv().Type(), "log", "Logger")
}

// isUnrecoverableTerminatorCall reports whether call terminates the process or
// goroutine without a recoverable Go panic (os.Exit, log.Fatal*,
// (*log.Logger).Fatal*, runtime.Goexit, testing.TB.Fatal*/FailNow/Skip*, or
// testify require.* assertions which call t.FailNow).
func isUnrecoverableTerminatorCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	if !mayReturn(info, call) {
		return !isRecoverablePanicCall(info, call)
	}
	kind, _ := classifyTestifyCall(info, call)
	return kind >= testifyRequireNotNil && kind <= testifyRequireFalse
}

func isTestingTerminatorName(name string) bool {
	switch name {
	case "Fatal", "Fatalf", "FailNow", "Skip", "Skipf", "SkipNow":
		return true
	default:
		return false
	}
}

func isTestingReceiverType(t types.Type) bool {
	pkg, name := namedTypePkgAndName(t)
	if pkg != "testing" {
		return false
	}
	switch name {
	case "T", "B", "F", "TB", "common":
		return true
	default:
		return false
	}
}

// isTestingPointerType reports whether t is *testing.T, *testing.B, or *testing.F.
func isTestingPointerType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := t.(*types.TypeParam); isTP {
		return false
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	pkg, name := namedTypePkgAndName(ptr.Elem())
	if pkg != "testing" {
		return false
	}
	switch name {
	case "T", "B", "F":
		return true
	default:
		return false
	}
}

// classifyTestifyCall recognizes github.com/stretchr/testify/require and
// github.com/stretchr/testify/assert NotNil/NotNilf/NoError/NoErrorf/True/
// Truef/False/Falsef calls, both as package functions and as (*Assertions)
// methods, returning the guard kind and the checked target expression.
func classifyTestifyCall(info *types.Info, call *ast.CallExpr) (testifyGuardKind, ast.Expr) {
	if info == nil || call == nil {
		return testifyGuardNone, nil
	}
	fn, sel := calleeFunc(info, call)
	if fn == nil || fn.Pkg() == nil {
		return testifyGuardNone, nil
	}

	pkgPath := stripVendor(fn.Pkg().Path())
	isRequire := pkgPath == testifyRequirePkg
	isAssert := pkgPath == testifyAssertPkg
	if !isRequire && !isAssert {
		return testifyGuardNone, nil
	}

	sig, _ := fn.Type().(*types.Signature)
	hasRecv := sig != nil && sig.Recv() != nil
	argIdx := 1
	if hasRecv {
		if !hasNamedType(sig.Recv().Type(), pkgPath, "Assertions") {
			return testifyGuardNone, nil
		}
		if sel != nil && sel.Kind() == types.MethodVal {
			// Method call (req.NotNil(p)): checked target is Args[0].
			// Method expression ((*Assertions).NotNil(req, p)): target is Args[1].
			argIdx = 0
		}
	}
	if len(call.Args) <= argIdx {
		return testifyGuardNone, nil
	}

	kind := matchTestifyMethodKind(isRequire, fn.Name())
	if kind == testifyGuardNone {
		return testifyGuardNone, nil
	}
	return kind, call.Args[argIdx]
}

func matchTestifyMethodKind(isRequire bool, name string) testifyGuardKind {
	switch name {
	case "NotNil", "NotNilf":
		if isRequire {
			return testifyRequireNotNil
		}
		return testifyAssertNotNil
	case "Nil", "Nilf":
		if isRequire {
			return testifyRequireNil
		}
		return testifyAssertNil
	case "NoError", "NoErrorf":
		if isRequire {
			return testifyRequireNoError
		}
		return testifyAssertNoError
	case "True", "Truef":
		if isRequire {
			return testifyRequireTrue
		}
		return testifyAssertTrue
	case "False", "Falsef":
		if isRequire {
			return testifyRequireFalse
		}
		return testifyAssertFalse
	default:
		return testifyGuardNone
	}
}

// isTestifyNewCall reports whether call invokes require.New or assert.New,
// which always allocate and return a non-nil *Assertions pointer.
func isTestifyNewCall(info *types.Info, call *ast.CallExpr) bool {
	fn, _ := calleeFunc(info, call)
	return isPkgFunc(fn, testifyRequirePkg, "New") || isPkgFunc(fn, testifyAssertPkg, "New")
}

// isTestifyAssertCall reports whether call invokes any function or
// (*Assertions) method from github.com/stretchr/testify/assert.
func isTestifyAssertCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	fn, _ := calleeFunc(info, call)
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	if stripVendor(fn.Pkg().Path()) != testifyAssertPkg {
		return false
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig != nil && sig.Recv() != nil {
		return hasNamedType(sig.Recv().Type(), testifyAssertPkg, "Assertions")
	}
	return true
}

// bareTestifyAssertCall returns the call expression if n is a bare
// statement-level testify assert.* call (*ast.ExprStmt), or nil otherwise.
func bareTestifyAssertCall(info *types.Info, n ast.Node) *ast.CallExpr {
	es, ok := n.(*ast.ExprStmt)
	if !ok {
		return nil
	}
	call, ok := unwrapParen(es.X).(*ast.CallExpr)
	if !ok || !isTestifyAssertCall(info, call) {
		return nil
	}
	return call
}

// errorsAsTarget checks whether call is errors.As(err, &target) where target
// is a pointer variable identifier, and returns that identifier.
func errorsAsTarget(info *types.Info, call *ast.CallExpr) *ast.Ident {
	_, id := errorsAsAddrAndTarget(info, call)
	return id
}

// errorsAsAddrAndTarget checks whether call is errors.As(err, &target) where
// target is a pointer variable identifier, returning both the address-of
// UnaryExpr and the target identifier.
func errorsAsAddrAndTarget(info *types.Info, call *ast.CallExpr) (*ast.UnaryExpr, *ast.Ident) {
	if info == nil || call == nil || len(call.Args) != 2 {
		return nil, nil
	}
	fn, _ := calleeFunc(info, call)
	if !isPkgFunc(fn, "errors", "As") {
		return nil, nil
	}
	u, ok := unwrapParen(call.Args[1]).(*ast.UnaryExpr)
	if !ok || u.Op != token.AND {
		return nil, nil
	}
	id := baseIdentOf(u.X)
	if id == nil || !isPointerIdent(info, id) {
		return nil, nil
	}
	return u, id
}

// isErrorsAsTypeCall reports whether call invokes stdlib errors.AsType[E](err).
func isErrorsAsTypeCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	fn, _ := calleeFunc(info, call)
	return isPkgFunc(fn, "errors", "AsType")
}

// isUnsafeNoEvalCall reports whether call is unsafe.Sizeof, unsafe.Alignof, or
// unsafe.Offsetof (including dot-imported forms), whose arguments are evaluated
// at compile time without dereferencing pointers at runtime.
func isUnsafeNoEvalCall(info *types.Info, call *ast.CallExpr) bool {
	if info == nil || call == nil {
		return false
	}
	var ident *ast.Ident
	switch fn := unwrapParen(call.Fun).(type) {
	case *ast.SelectorExpr:
		ident = fn.Sel
	case *ast.Ident:
		ident = fn
	default:
		return false
	}
	b, ok := info.Uses[ident].(*types.Builtin)
	if !ok {
		return false
	}
	switch b.Name() {
	case "Sizeof", "Alignof", "Offsetof":
		return true
	default:
		return false
	}
}

// isBuiltinCall reports whether call invokes the predeclared builtin with name.
func isBuiltinCall(info *types.Info, call *ast.CallExpr, name string) bool {
	if info == nil || call == nil {
		return false
	}
	id := baseIdentOf(call.Fun)
	if id == nil {
		return false
	}
	b, ok := info.Uses[id].(*types.Builtin)
	return ok && b.Name() == name
}

// calleeFunc resolves the *types.Func called by call, along with the
// *types.Selection when call is a method call. Generic instantiations
// (IndexExpr / IndexListExpr) and parentheses are unwrapped cleanly.
func calleeFunc(info *types.Info, call *ast.CallExpr) (*types.Func, *types.Selection) {
	if info == nil || call == nil {
		return nil, nil
	}
	fun := unwrapCallTarget(call.Fun)
	switch e := fun.(type) {
	case *ast.Ident:
		fn, _ := info.Uses[e].(*types.Func)
		return fn, nil
	case *ast.SelectorExpr:
		if sel := info.Selections[e]; sel != nil {
			fn, _ := sel.Obj().(*types.Func)
			return fn, sel
		}
		fn, _ := info.Uses[e.Sel].(*types.Func)
		return fn, nil
	default:
		return nil, nil
	}
}

func unwrapCallTarget(e ast.Expr) ast.Expr {
	for {
		switch x := e.(type) {
		case *ast.ParenExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.IndexListExpr:
			e = x.X
		default:
			return e
		}
	}
}

func isPkgFunc(fn *types.Func, pkgPath, name string) bool {
	if fn == nil || fn.Pkg() == nil || fn.Name() != name {
		return false
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig != nil && sig.Recv() != nil {
		return false
	}
	return stripVendor(fn.Pkg().Path()) == pkgPath
}

func hasNamedType(t types.Type, pkgPath, typeName string) bool {
	pkg, name := namedTypePkgAndName(t)
	return pkg == pkgPath && name == typeName
}

func namedTypePkgAndName(t types.Type) (string, string) {
	if t == nil {
		return "", ""
	}
	if ptr, ok := t.(*types.Pointer); ok {
		t = ptr.Elem()
	}
	if alias, ok := t.(*types.Alias); ok {
		t = types.Unalias(alias)
		if ptr, ok := t.(*types.Pointer); ok {
			t = ptr.Elem()
		}
	}
	named, ok := t.(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return "", ""
	}
	return stripVendor(named.Obj().Pkg().Path()), named.Obj().Name()
}

func stripVendor(pkgPath string) string {
	if _, after, ok := strings.Cut(pkgPath, "/vendor/"); ok {
		return after
	}
	return strings.TrimPrefix(pkgPath, "vendor/")
}
