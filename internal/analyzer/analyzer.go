package analyzer

import (
	"cmp"
	"flag"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"unicode"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
)

// Analyzer is the default nilguard analysis pass entrypoint.
var Analyzer = NewAnalyzer(DefaultConfig())

// NewAnalyzer returns a fresh *analysis.Analyzer initialized from cfg with its
// own isolated CLI flag bindings.
func NewAnalyzer(cfg Config) *analysis.Analyzer {
	runCfg := Config{
		ExcludeTests:     cfg.ExcludeTests,
		IncludeGenerated: cfg.IncludeGenerated,
		Strict:           cfg.Strict,
		DisableNoLint:    cfg.DisableNoLint,
		TrustedTypes:     normalizeTrustedTypes(cfg.TrustedTypes),
	}

	a := &analysis.Analyzer{
		Name: "nilguard",
		Doc:  "flags pointers used in a function without any nil check in that function",
		URL:  DocURL,
		Requires: []*analysis.Analyzer{
			inspect.Analyzer,
		},
		Run: func(pass *analysis.Pass) (any, error) {
			return run(pass, runCfg)
		},
	}

	bindFlags(&a.Flags, &runCfg)
	return a
}

type trustedTypesFlag struct {
	target *[]string
}

func (f *trustedTypesFlag) String() string {
	if f == nil || f.target == nil {
		return ""
	}
	return strings.Join(*f.target, ",")
}

func (f *trustedTypesFlag) Set(s string) error {
	parsed, err := parseTrustedTypes(s)
	if err != nil {
		return err
	}
	*f.target = parsed
	return nil
}

func normalizeTrustedTypes(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := make([]string, len(in))
	for i, t := range in {
		out[i] = strings.TrimSpace(t)
	}
	return out
}

func bindFlags(fs *flag.FlagSet, cfg *Config) {
	fs.BoolVar(&cfg.ExcludeTests, "exclude-tests", cfg.ExcludeTests, "exclude _test.go files from analysis")
	fs.BoolVar(&cfg.IncludeGenerated, "include-generated", cfg.IncludeGenerated, "analyze generated files")
	fs.BoolVar(&cfg.Strict, "strict", cfg.Strict, "reserved for upcoming v0.2.0 flow/policy passes (parsed only; currently no effect)")
	fs.BoolVar(&cfg.DisableNoLint, "disable-nolint", cfg.DisableNoLint, "disable built-in //nolint:nilguard suppression")
	fs.Var(&trustedTypesFlag{target: &cfg.TrustedTypes}, "trusted-types", "reserved for upcoming v0.2.0 flow/policy passes: comma-separated *pkg/path.Type entries (parsed and validated only; currently no effect)")
}

// ValidateTrustedType reports an error if entry is not a valid *pkg/path.Type
// pointer type specification (after trimming outer whitespace).
func ValidateTrustedType(entry string) error {
	trimmed := strings.TrimSpace(entry)
	if trimmed == "" {
		return fmt.Errorf("must not be empty or whitespace")
	}
	if strings.Contains(trimmed, ",") || strings.ContainsFunc(trimmed, unicode.IsSpace) {
		return fmt.Errorf("%q must be a single *pkg/path.Type entry without commas or whitespace", entry)
	}
	if !strings.HasPrefix(trimmed, "*") {
		return fmt.Errorf("%q must use *pkg/path.Type pointer notation", entry)
	}
	rest := trimmed[1:]
	dot := strings.LastIndexByte(rest, '.')
	if dot <= 0 || dot == len(rest)-1 {
		return fmt.Errorf("%q must match *pkg/path.Type", entry)
	}
	pkgPath := rest[:dot]
	typeName := rest[dot+1:]
	if strings.HasPrefix(pkgPath, ".") || strings.HasSuffix(pkgPath, ".") ||
		strings.HasPrefix(pkgPath, "/") || strings.HasSuffix(pkgPath, "/") ||
		strings.Contains(pkgPath, "//") || strings.Contains(pkgPath, "*") {
		return fmt.Errorf("%q has invalid package path %q", entry, pkgPath)
	}
	if !token.IsIdentifier(typeName) || typeName == "_" {
		return fmt.Errorf("%q has invalid type name %q", entry, typeName)
	}
	return nil
}

func parseTrustedTypes(s string) ([]string, error) {
	if s == "" {
		return nil, nil
	}
	parts := strings.Split(s, ",")
	out := make([]string, 0, len(parts))
	for _, part := range parts {
		trimmed := strings.TrimSpace(part)
		if err := ValidateTrustedType(trimmed); err != nil {
			return nil, fmt.Errorf("trusted-types: invalid entry in %q: %w", s, err)
		}
		out = append(out, trimmed)
	}
	return out, nil
}

// run retrieves the precomputed inspector, analyzes each function body in the
// package, and emits all resulting diagnostics in deterministic sorted order.
func run(pass *analysis.Pass, cfg Config) (any, error) {
	ins := pass.ResultOf[inspect.Analyzer].(*inspector.Inspector)

	noLint := buildNoLintIndex(pass)
	generatedFiles := buildGeneratedFileIndex(pass)
	fileIndex := buildFileIndex(pass)

	nodeFilter := []ast.Node{
		(*ast.FuncDecl)(nil),
		(*ast.FuncLit)(nil),
	}

	var pending []pendingDiagnostic
	ins.Nodes(nodeFilter, func(n ast.Node, push bool) bool {
		if !push {
			return false
		}
		if cfg.ExcludeTests && isTestFile(pass.Fset, n.Pos()) {
			return false
		}
		if !cfg.IncludeGenerated && isGeneratedFile(pass.Fset, generatedFiles, n.Pos()) {
			return false
		}
		inCgoFile := isCgoFile(pass.Fset, generatedFiles, n.Pos())
		if fl, ok := n.(*ast.FuncLit); ok && inCgoFile && isCgoSynthesizedFuncLit(fl) {
			// Synthesized cmd/cgo IIFEs are walked as part of their enclosing
			// function; keep descending so user-written closures in call args
			// are still visited independently.
			return true
		}
		if !cfg.DisableNoLint && noLint.hasFunc(pass.Fset, n) {
			return false
		}

		body := funcBody(n)
		if body == nil {
			return false
		}
		pending = append(pending, checkFunc(pass, body, noLint, cfg.DisableNoLint, fileIndex, inCgoFile)...)
		return true
	})

	sortDiagnostics(pending)
	for _, d := range pending {
		pass.Report(analysis.Diagnostic{
			Pos:      d.pos,
			Category: d.category,
			Message:  d.message,
		})
	}

	return nil, nil
}

func funcBody(n ast.Node) *ast.BlockStmt {
	switch fn := n.(type) {
	case *ast.FuncDecl:
		return fn.Body
	case *ast.FuncLit:
		return fn.Body
	default:
		return nil
	}
}

func sortDiagnostics(diags []pendingDiagnostic) {
	slices.SortFunc(diags, func(a, b pendingDiagnostic) int {
		if c := cmp.Compare(a.file, b.file); c != 0 {
			return c
		}
		if c := cmp.Compare(a.line, b.line); c != 0 {
			return c
		}
		if c := cmp.Compare(a.col, b.col); c != 0 {
			return c
		}
		if c := cmp.Compare(a.category, b.category); c != 0 {
			return c
		}
		if c := cmp.Compare(a.message, b.message); c != 0 {
			return c
		}
		return cmp.Compare(a.pos, b.pos)
	})
}

type funcTracker struct {
	fset          *token.FileSet
	info          *types.Info
	noLint        *noLintIndex
	disableNoLint bool
	inCgoFile     bool
	ptrs          map[types.Object]*pointerUseInfo
}

func (t *funcTracker) ensurePtr(obj types.Object) *pointerUseInfo {
	info, ok := t.ptrs[obj]
	if !ok {
		info = &pointerUseInfo{}
		t.ptrs[obj] = info
	}
	return info
}

func (t *funcTracker) recordUse(id *ast.Ident, pos token.Pos) {
	if !isPointerIdent(t.info, id) {
		return
	}
	if t.inCgoFile && isCgoSyntheticIdent(id.Name) {
		return
	}
	if !t.disableNoLint && t.noLint.hasLine(t.fset, pos) {
		return
	}
	obj := t.info.ObjectOf(id)
	if obj == nil {
		return
	}
	info := t.ensurePtr(obj)
	if t.disableNoLint && t.noLint.hasPluginNoLintLine(t.fset, pos) {
		key := positionKey(t.fset, pos)
		for _, prev := range info.annotatedUses {
			if positionKey(t.fset, prev) == key {
				return
			}
		}
		info.annotatedUses = append(info.annotatedUses, pos)
		return
	}
	if info.firstPos == 0 {
		info.firstPos = pos
	}
}

func (t *funcTracker) markChecked(id *ast.Ident) {
	if !isPointerIdent(t.info, id) {
		return
	}
	t.markCheckedByObj(t.info.ObjectOf(id))
}

func (t *funcTracker) markCheckedByObj(obj types.Object) {
	if obj == nil {
		return
	}
	t.ensurePtr(obj).hasCheck = true
}

func (t *funcTracker) inspectNode(n ast.Node) bool {
	switch x := n.(type) {
	case *ast.FuncLit:
		if t.inCgoFile && isCgoSynthesizedFuncLit(x) {
			return true
		}
		// Nested function literals are analyzed independently by run().
		return false

	case *ast.StarExpr:
		if id := baseIdentOf(x.X); id != nil {
			t.recordUse(id, x.Pos())
		}

	case *ast.SelectorExpr:
		if id := baseIdentOf(x.X); id != nil {
			t.recordUse(id, x.Pos())
		}

	case *ast.IfStmt:
		t.handleIfStmt(x)

	case *ast.AssignStmt:
		t.handleTypeAssertAssign(x)

	case *ast.TypeSwitchStmt:
		t.handleTypeSwitch(x)
	}

	return true
}

func (t *funcTracker) handleIfStmt(x *ast.IfStmt) {
	neqIdents, eqlIdents := collectNilChecks(t.info, x.Cond)
	for _, id := range neqIdents {
		t.markChecked(id)
	}
	if exitsEarly(x.Body) {
		for _, id := range eqlIdents {
			t.markChecked(id)
		}
	}
}

func (t *funcTracker) handleTypeAssertAssign(x *ast.AssignStmt) {
	if len(x.Lhs) != 2 || len(x.Rhs) != 1 {
		return
	}
	if _, ok := x.Rhs[0].(*ast.TypeAssertExpr); !ok {
		return
	}
	resultID, ok := x.Lhs[0].(*ast.Ident)
	if !ok {
		return
	}
	obj := t.info.ObjectOf(resultID)
	if obj == nil || obj.Type() == nil {
		return
	}
	if _, isPtr := obj.Type().Underlying().(*types.Pointer); isPtr {
		t.markCheckedByObj(obj)
	}
}

func (t *funcTracker) handleTypeSwitch(x *ast.TypeSwitchStmt) {
	assign, ok := x.Assign.(*ast.AssignStmt)
	if !ok || len(assign.Lhs) != 1 {
		return
	}
	if _, ok := assign.Lhs[0].(*ast.Ident); !ok {
		return
	}
	for _, stmt := range x.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		if implObj := t.info.Implicits[cc]; implObj != nil {
			t.markCheckedByObj(implObj)
		}
	}
}

// checkFunc performs per-function analysis for a single function body and
// returns unsuppressed pending diagnostics.
func checkFunc(pass *analysis.Pass, body *ast.BlockStmt, noLint *noLintIndex, disableNoLint bool, fileIndex map[string]bool, inCgoFile bool) []pendingDiagnostic {
	tracker := &funcTracker{
		fset:          pass.Fset,
		info:          pass.TypesInfo,
		noLint:        noLint,
		disableNoLint: disableNoLint,
		inCgoFile:     inCgoFile,
		ptrs:          make(map[types.Object]*pointerUseInfo),
	}

	ast.Inspect(body, tracker.inspectNode)

	var diags []pendingDiagnostic
	for obj, info := range tracker.ptrs {
		if info.hasCheck {
			continue
		}
		for _, pos := range info.annotatedUses {
			diags = appendPointerDiagnostic(diags, pass.Fset, fileIndex, obj, pos)
		}
		if info.firstPos != 0 {
			diags = appendPointerDiagnostic(diags, pass.Fset, fileIndex, obj, info.firstPos)
		}
	}
	return diags
}

func appendPointerDiagnostic(diags []pendingDiagnostic, fset *token.FileSet, fileIndex map[string]bool, obj types.Object, pos token.Pos) []pendingDiagnostic {
	if !isFileInPackage(fset, fileIndex, pos) {
		return diags
	}
	posn := fset.Position(pos)
	return append(diags, pendingDiagnostic{
		file:     posn.Filename,
		line:     posn.Line,
		col:      posn.Column,
		pos:      pos,
		category: CategoryUnguardedPointer,
		message:  fmt.Sprintf("pointer %q is used in this function but never nil-checked", obj.Name()),
	})
}
