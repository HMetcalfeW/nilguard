package analyzer_test

import (
	"go/ast"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"github.com/HMetcalfeW/nilguard/internal/analyzer"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
	"golang.org/x/tools/go/packages"
)

func writeWiringFiles(t *testing.T, files map[string]string) string {
	t.Helper()
	dir, cleanup, err := analysistest.WriteFiles(files)
	if err != nil {
		t.Fatalf("WriteFiles: %v", err)
	}
	t.Cleanup(cleanup)
	return dir
}

func runAnalyzerOnDir(t *testing.T, dir string, cfg nilguard.Config, pkg string) []*analysistest.Result {
	t.Helper()
	a, err := nilguard.NewAnalyzer(cfg)
	if err != nil {
		t.Fatalf("NewAnalyzer(%+v): %v", cfg, err)
	}
	return analysistest.Run(t, dir, a, pkg)
}

func runAnalyzerCollectRaw(t *testing.T, res *analysistest.Result, cfg nilguard.Config) []analysis.Diagnostic {
	t.Helper()
	a, err := nilguard.NewAnalyzer(cfg)
	if err != nil {
		t.Fatalf("NewAnalyzer(%+v): %v", cfg, err)
	}
	var diags []analysis.Diagnostic
	pass := &analysis.Pass{
		Analyzer:  a,
		Fset:      res.Pass.Fset,
		Files:     res.Pass.Files,
		Pkg:       res.Pass.Pkg,
		TypesInfo: res.Pass.TypesInfo,
		ResultOf:  res.Pass.ResultOf,
		Report: func(d analysis.Diagnostic) {
			diags = append(diags, d)
		},
	}
	if _, err := a.Run(pass); err != nil {
		t.Fatalf("Analyzer.Run(%+v): %v", cfg, err)
	}
	return diags
}

func TestPolicyWiringPOL01ExportedBoundaries(t *testing.T) {
	bothModesSrc := map[string]string{
		"pol01/pol01.go": `package pol01

type Profile struct {
	Bio string
}

type User struct {
	Name    string
	Profile *Profile
}

type EmbeddedHolder struct {
	*User
}

type Req struct {
	User    *User
	Items   []*User
	Headers map[string]string
	EmbeddedHolder
}

type unexportedSvc struct {
	db *User
}

func ExportedParam(u *User) {
	_ = u.Name // want "unguarded use of pointer \"u\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}

func ExportedMapWrite(m map[string]string) {
	m["k"] = "v" // want "unguarded write to map \"m\" \\(exported parameter\\): \"m\" may be nil on this path; initialize with make or return an error"
}

func ExportedDepth1FieldsAndElements(req *Req, items []*User, arr [2]*User, i int) {
	if req == nil {
		return
	}
	_ = req.User.Name      // want "unguarded use of path \"req\\.User\" \\(field of exported parameter \"req\"\\): no nil check on \"req\\.User\" dominates this use; return an error or validate at the caller"
	_ = req.Name           // want "unguarded use of path \"req\\.EmbeddedHolder\\.User\" \\(field of exported parameter \"req\"\\): no nil check on \"req\\.EmbeddedHolder\\.User\" dominates this use; return an error or validate at the caller"
	req.Headers["a"] = "b" // want "unguarded write to map \"req\\.Headers\" \\(field of exported parameter \"req\"\\): \"req\\.Headers\" may be nil on this path; initialize with make or return an error"
	_ = req.Items[i].Name  // want "unguarded use of path \"req\\.Items\\[i\\]\" \\(element of field of exported parameter \"req\"\\): no nil check on \"req\\.Items\\[i\\]\" dominates this use; return an error or validate at the caller"
	_ = items[i].Name      // want "unguarded use of path \"items\\[i\\]\" \\(element of exported slice parameter \"items\"\\): no nil check on \"items\\[i\\]\" dominates this use; return an error or validate at the caller"
	_ = arr[0].Name        // want "unguarded use of path \"arr\\[0\\]\" \\(element of exported array parameter \"arr\"\\): no nil check on \"arr\\[0\\]\" dominates this use; return an error or validate at the caller"
}

func ExportedDepth1CopiedLocal(req *Req) {
	if req == nil {
		return
	}
	u := req.User
	_ = u.Name // want "unguarded use of pointer \"u\" \\(field of exported parameter \"req\"\\): no nil check dominates this use; return an error or validate at the caller"
}

func (s *unexportedSvc) ExportedMethodOnUnexportedRecv(u *User) {
	_ = u.Name // want "unguarded use of pointer \"u\" \\(exported parameter\\): no nil check dominates this use; return an error or validate at the caller"
}
`,
	}

	dir := writeWiringFiles(t, bothModesSrc)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run("both/"+mode, func(t *testing.T) {
			res := runAnalyzerOnDir(t, dir, nilguard.Config{Strict: strict}, "pol01")
			if len(res[0].Diagnostics) != 10 {
				t.Fatalf("%s: got %d diagnostics, want 10", mode, len(res[0].Diagnostics))
			}
		})
	}

	// Depth 2+ from exported parameter is trusted in default mode and flagged in -strict.
	depth2Src := map[string]string{
		"pol01d2/d2.go": `package pol01d2

type Profile struct{ Bio string }
type User struct{ Profile *Profile }
type Req struct{ User *User }

func Depth2TrustedInDefault(req *Req) {
	if req == nil || req.User == nil {
		return
	}
	_ = req.User.Profile.Bio // want "unguarded use of path \"req\\.User\\.Profile\" \\(struct field\\): no nil check on \"req\\.User\\.Profile\" dominates this use; check for nil before dereferencing"
}
`,
	}
	dirD2 := writeWiringFiles(t, depth2Src)
	strictRes := runAnalyzerOnDir(t, dirD2, nilguard.Config{Strict: true}, "pol01d2")
	if len(strictRes[0].Diagnostics) != 1 {
		t.Fatalf("strict depth-2: got %d diagnostics, want 1", len(strictRes[0].Diagnostics))
	}
	if defaultDiags := runAnalyzerCollectRaw(t, strictRes[0], nilguard.DefaultConfig()); len(defaultDiags) != 0 {
		t.Fatalf("default depth-2: got %d diagnostics, want 0: %+v", len(defaultDiags), defaultDiags)
	}
}

func TestPolicyWiringPOL02AndPOL03DefaultTrustedVsStrict(t *testing.T) {
	src := map[string]string{
		"pol0203/p.go": `package pol0203

type S struct{ X int }
type Box struct{ Ptr *S }
type Svc struct{ db *S }

var ExportedGlobal = &S{X: 1}
var uninitGlobal *S

func singleCall() *S         { return nil }
func pairCall() (*S, bool)   { return nil, true }

func unexportedHelper(p *S, m map[string]*S, x any, ch <-chan *S, k string) {
	_ = p.X // want "unguarded use of pointer \"p\" \\(unexported parameter\\)"

	fn := func(q *S) {
		_ = q.X // want "unguarded use of pointer \"q\" \\(closure parameter\\)"
	}
	_ = fn

	_ = ExportedGlobal.X // want "unguarded use of pointer \"ExportedGlobal\" \\(package variable\\)"
	_ = uninitGlobal.X   // want "unguarded use of pointer \"uninitGlobal\" \\(package variable\\)"

	if v, ok := m[k]; ok {
		_ = v.X // want "unguarded use of pointer \"v\" \\(map lookup\\)"
	}
	if v, ok := x.(*S); ok {
		_ = v.X // want "unguarded use of pointer \"v\" \\(type assertion result\\)"
	}
	vSingle := x.(*S)
	_ = vSingle.X // want "unguarded use of pointer \"vSingle\" \\(type assertion result\\)"

	switch vt := x.(type) {
	case *S:
		_ = vt.X // want "unguarded use of pointer \"vt\" \\(type assertion result\\)"
	}

	c1 := <-ch
	_ = c1.X // want "unguarded use of pointer \"c1\" \\(channel receive\\)"
	for c2 := range ch {
		_ = c2.X // want "unguarded use of pointer \"c2\" \\(channel receive\\)"
	}

	if vp, ok := pairCall(); ok {
		_ = vp.X // want "unguarded use of pointer \"vp\" \\(call result\\)"
	}
	vs := singleCall()
	_ = vs.X // want "unguarded use of pointer \"vs\" \\(call result\\)"
}

func (s *Svc) RunRecv() {
	_ = s.db.X // want "unguarded use of pointer \"s\" \\(method receiver\\)"
}

func (s *Svc) RunField() {
	if s != nil {
		_ = s.db.X // want "unguarded use of path \"s\\.db\" \\(struct field\\)"
	}
}

func ValueStructBoxes(boxes []Box) {
	_ = boxes[0].Ptr.X // want "unguarded use of path \"boxes\\[0\\]\\.Ptr\" \\(struct field\\)"
}
`,
	}

	dir := writeWiringFiles(t, src)
	strictRes := runAnalyzerOnDir(t, dir, nilguard.Config{Strict: true}, "pol0203")
	if len(strictRes[0].Diagnostics) != 15 {
		t.Fatalf("strict POL-02/03: got %d diagnostics, want 15", len(strictRes[0].Diagnostics))
	}
	if defaultDiags := runAnalyzerCollectRaw(t, strictRes[0], nilguard.DefaultConfig()); len(defaultDiags) != 0 {
		t.Fatalf("default POL-02/03: got %d diagnostics, want 0: %+v", len(defaultDiags), defaultDiags)
	}
}

func TestPolicyWiringPOL04UniversalLocalNilEvidence(t *testing.T) {
	src := map[string]string{
		"mainpkg/main.go": `package main

import "log"

type S struct{ X int }
type Cfg struct{ DB *S }

func open() (*S, error)    { return &S{}, nil }
func getSingle() *S        { return &S{} }

func namedResult() (out *S) {
	_ = out.X // want "unguarded use of pointer \"out\" \\(named result\\)"
	return
}

func checkInjectedOnUnexported(p *S) {
	if p == nil {
		log.Print("nil")
	}
	_ = p.X // want "possibly unguarded use of pointer \"p\" \\(unexported parameter\\): nil check at line 17 may not cover this use \\(branch may fall through\\)"
}

func main() {
	var z *S
	_ = z.X // want "unguarded use of pointer \"z\" \\(zero-initialized local\\)"

	q := getSingle()
	q = nil
	_ = q.X // want "unguarded use of pointer \"q\" \\(explicit nil\\)"

	cfg := &Cfg{}
	_ = cfg.DB.X // want "unguarded use of path \"cfg\\.DB\" \\(struct field\\)"

	ncfg := new(Cfg)
	_ = ncfg.DB.X // want "unguarded use of path \"ncfg\\.DB\" \\(struct field\\)"

	xs := make([]*S, 2)
	_ = xs[0].X // want "unguarded use of path \"xs\\[0\\]\" \\(zero-initialized local\\)"

	var arr [2]*S
	_ = arr[1].X // want "unguarded use of path \"arr\\[1\\]\" \\(zero-initialized local\\)"

	clr := []*S{{X: 1}}
	clear(clr)
	_ = clr[0].X // want "unguarded use of path \"clr\\[0\\]\" \\(explicit nil\\)"

	m := map[string]*S{"a": {X: 1}}
	delete(m, "a")
	_ = m["a"].X // want "unguarded use of path \"m\\[\\\\\"a\\\\\"\\]\" \\(map lookup\\)"
	_ = m["b"].X // want "unguarded use of path \"m\\[\\\\\"b\\\\\"\\]\" \\(map lookup\\)"

	var x any = (*S)(nil)
	ta, _ := x.(*S)
	_ = ta.X // want "unguarded use of pointer \"ta\" \\(type assertion result\\)"

	r1, _ := open()
	_ = r1.X // want "unguarded use of pointer \"r1\" \\(result of error-returning call\\)"

	r2, err := open()
	if err != nil {
		_ = r2.X // want "unguarded use of pointer \"r2\" \\(result of error-returning call\\): \"r2\" is dereferenced on the \"err != nil\" path"
		return
	}
	_ = r2.X
}
`,
	}

	dir := writeWiringFiles(t, src)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run(mode, func(t *testing.T) {
			res := runAnalyzerOnDir(t, dir, nilguard.Config{Strict: strict}, "mainpkg")
			if len(res[0].Diagnostics) != 14 {
				t.Fatalf("%s: got %d diagnostics, want 14", mode, len(res[0].Diagnostics))
			}
		})
	}
}

func TestPolicyWiringPOL05AndPOL06TrustedTypesAndConstructors(t *testing.T) {
	src := map[string]string{
		"myctx/ctx.go": `package myctx
type Ctx struct{ TraceID string }
`,
		"k8s.io/utils/ptr/ptr.go": `package ptr
func To[T any](v T) *T { return &v }
`,
		"pol0506/handler.go": `package pol0506

import (
	"log"
	"myctx"
	"net/http"
	"testing"

	"k8s.io/utils/ptr"
)

func ServeTrusted(w http.ResponseWriter, r *http.Request, t *testing.T, ctx *myctx.Ctx) {
	_ = w
	_ = r.Method
	_ = r.URL.Path
	t.Helper()
	_ = ctx.TraceID

	n := ptr.To(42)
	_ = *n
}

func LocalNilEvidenceOverridesTrustedTypes(r *http.Request) {
	req, _ := http.NewRequest("GET", "https://example.com", nil)
	_ = req.Method // want "unguarded use of pointer \"req\" \\(result of error-returning call\\)"

	var zeroReq *http.Request
	_ = zeroReq.URL // want "unguarded use of pointer \"zeroReq\" \\(zero-initialized local\\)"

	var nilT *testing.T = nil
	nilT.Helper() // want "unguarded use of pointer \"nilT\" \\(explicit nil\\)"

	if r == nil {
		log.Print("missing request")
	}
	_ = r.Method // want "possibly unguarded use of pointer \"r\" \\(exported parameter\\): nil check at line 33 may not cover this use \\(branch may fall through\\)"
}
`,
	}

	dir := writeWiringFiles(t, src)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run(mode, func(t *testing.T) {
			res := runAnalyzerOnDir(t, dir, nilguard.Config{
				Strict:       strict,
				TrustedTypes: []string{"*myctx.Ctx"},
			}, "pol0506")
			if len(res[0].Diagnostics) != 4 {
				t.Fatalf("%s: got %d diagnostics, want 4", mode, len(res[0].Diagnostics))
			}
		})
	}
}

func TestPolicyWiringPOL07DowngradesAndPOL08Diagnostics(t *testing.T) {
	downgradedSrc := map[string]string{
		"pol07/d.go": `package pol07

type S struct{ X int }
type Cfg struct{ DB *S }

func initPtr(_ **S)       {}
func loadCfg(_ *Cfg)      {}
func fillSlice(_ []*S)    {}
func getSingle() *S       { return nil }

func downgradedInDefaultOnly(src []*S, n int) {
	var u *S
	initPtr(&u)
	_ = u.X // want "possibly unguarded use of pointer \"u\" \\(local variable\\): \"u\" may be nil before dereference \\(possible mutating call at line 13\\)"

	var cfg Cfg
	loadCfg(&cfg)
	_ = cfg.DB.X // want "possibly unguarded use of path \"cfg\\.DB\" \\(struct field\\): \"cfg\\.DB\" may be nil before dereference \\(possible mutating call at line 17\\)"

	xs := make([]*S, 2)
	fillSlice(xs)
	_ = xs[0].X // want "possibly unguarded use of path \"xs\\[0\\]\" \\(element of slice/array\\): \"xs\\[0\\]\" may be nil before dereference \\(possible mutating call at line 21\\)"

	dst := make([]*S, 2)
	copy(dst, src)
	_ = dst[0].X // want "possibly unguarded use of path \"dst\\[0\\]\" \\(element of slice/array\\): \"dst\\[0\\]\" may be nil before dereference \\(possible mutating call at line 25\\)"

	pop := make([]*S, n)
	for i := range pop {
		pop[i] = getSingle()
	}
	_ = pop[0].X // want "possibly unguarded use of path \"pop\\[0\\]\" \\(element of slice/array\\): \"pop\\[0\\]\" may be nil \\(elements of \"pop\" may be modified at line 30\\)"

	ov := make([]*S, 2)
	ov[0] = getSingle()
	ov[1] = getSingle()
	_ = ov[0].X // want "unguarded use of path \"ov\\[0\\]\" \\(call result\\)"
}
`,
	}

	dirD := writeWiringFiles(t, downgradedSrc)
	strictRes := runAnalyzerOnDir(t, dirD, nilguard.Config{Strict: true}, "pol07")
	if len(strictRes[0].Diagnostics) != 6 {
		t.Fatalf("strict POL-07: got %d diagnostics, want 6", len(strictRes[0].Diagnostics))
	}
	if defaultDiags := runAnalyzerCollectRaw(t, strictRes[0], nilguard.DefaultConfig()); len(defaultDiags) != 0 {
		t.Fatalf("default POL-07 downgraded: got %d diagnostics, want 0: %+v", len(defaultDiags), defaultDiags)
	}

	// Preserved boundary + partial overwrite + POL-08 check-kind tie-breaking (b) > (a) > (c) in BOTH modes!
	bothSrc := map[string]string{
		"pol08/msg.go": `package pol08

type S struct{ X int }

func initPtr(_ **S) {}

func PreservedAndTieBreak(c, p *S, src []*S, cond bool) {
	initPtr(&c)
	_ = c.X // want "possibly unguarded use of pointer \"c\" \\(exported parameter\\): \"c\" may be nil before dereference \\(possible mutating call at line 8\\); re-check for nil before dereferencing"

	xs := make([]*S, 2)
	initPtr(&xs[0])
	_ = xs[1].X // want "unguarded use of path \"xs\\[1\\]\" \\(zero-initialized local\\): no nil check on \"xs\\[1\\]\" dominates this use; check for nil before dereferencing"

	part := make([]*S, 2)
	copy(part[:1], src)
	_ = part[1].X // want "possibly unguarded use of path \"part\\[1\\]\" \\(zero-initialized local\\): \"part\\[1\\]\" may be nil before dereference \\(possible mutating call at line 16\\); re-check for nil before dereferencing"

	// (b) post-use beats (c) sibling-branch, and never says "prior"!
	if cond {
		if p != nil {
			_ = p.X
		}
	} else {
		_ = p.X // want "unguarded use of pointer \"p\" \\(exported parameter\\): nil check at line 26 occurs after this use; move the nil check before the dereference"
		if p == nil {
			return
		}
	}
}
`,
	}
	dirB := writeWiringFiles(t, bothSrc)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run("both/"+mode, func(t *testing.T) {
			res := runAnalyzerOnDir(t, dirB, nilguard.Config{Strict: strict}, "pol08")
			if len(res[0].Diagnostics) != 4 {
				t.Fatalf("%s POL-08: got %d diagnostics, want 4", mode, len(res[0].Diagnostics))
			}
			for _, d := range res[0].Diagnostics {
				if strings.Contains(d.Message, "occurs after") && strings.Contains(d.Message, "prior") {
					t.Errorf("post-use check kind (b) must never contain 'prior': %q", d.Message)
				}
			}
		})
	}
}

func TestSelfScanGate2(t *testing.T) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("runtime.Caller failed")
	}
	repoRoot := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))

	pkgs, err := packages.Load(&packages.Config{
		Dir: repoRoot,
		Mode: packages.NeedName |
			packages.NeedFiles |
			packages.NeedCompiledGoFiles |
			packages.NeedImports |
			packages.NeedDeps |
			packages.NeedTypes |
			packages.NeedTypesSizes |
			packages.NeedSyntax |
			packages.NeedTypesInfo,
	}, "./...")
	if err != nil {
		t.Fatalf("packages.Load: %v", err)
	}
	if len(pkgs) == 0 {
		t.Fatal("packages.Load returned 0 packages")
	}

	a, err := nilguard.NewAnalyzer(nilguard.DefaultConfig())
	if err != nil {
		t.Fatalf("NewAnalyzer: %v", err)
	}

	var findings []string
	for _, p := range pkgs {
		if len(p.Errors) > 0 {
			t.Fatalf("package %s had load/type errors: %v", p.ID, p.Errors)
		}
		if len(p.Syntax) == 0 || p.Types == nil || p.TypesInfo == nil {
			continue
		}
		// Skip synthetic testmain packages generated by go/packages.
		if strings.HasSuffix(p.ID, ".test") {
			continue
		}
		pass := &analysis.Pass{
			Analyzer:  a,
			Fset:      p.Fset,
			Files:     p.Syntax,
			Pkg:       p.Types,
			TypesInfo: p.TypesInfo,
			ResultOf: map[*analysis.Analyzer]any{
				inspect.Analyzer: inspector.New(p.Syntax),
			},
			Report: func(d analysis.Diagnostic) {
				pos := p.Fset.Position(d.Pos)
				findings = append(findings, pos.String()+": ["+d.Category+"] "+d.Message)
			},
		}
		// Ensure ast.File list has valid syntax trees.
		var validFiles []*ast.File
		for _, f := range p.Syntax {
			if f != nil {
				validFiles = append(validFiles, f)
			}
		}
		if len(validFiles) == 0 {
			continue
		}
		if _, err := a.Run(pass); err != nil {
			t.Fatalf("self-scan failed on %s: %v", p.ID, err)
		}
	}
	if len(findings) > 0 {
		t.Fatalf("Gate-2 self-scan reported %d finding(s) on nilguard itself:\n%s",
			len(findings), strings.Join(findings, "\n"))
	}
}

func TestIsInternalPackagePath(t *testing.T) {
	tests := []struct {
		path string
		want bool
	}{
		{"internal", true},
		{"internal/pool", true},
		{"foo/internal", true},
		{"foo/internal/bar", true},
		{"github.com/org/repo/internal/pool", true},
		{"foo/internal/bar_test", true},
		{"", false},
		{"foo", false},
		{"foo/pkg/bar", false},
		{"foo/myinternal/bar", false},
		{"foo/internalize", false},
		{"foo/internal_test", false},
		{"corp.internal/vendor/k8s.io/utils/ptr", false},
	}
	for _, tc := range tests {
		t.Run(tc.path, func(t *testing.T) {
			if got := analyzer.IsInternalPackagePath(tc.path); got != tc.want {
				t.Errorf("IsInternalPackagePath(%q) = %v, want %v", tc.path, got, tc.want)
			}
		})
	}
}

func TestPolicyWiringInternalPackageBoundary(t *testing.T) {
	// Exported functions in internal/ packages are package-internal, NOT public API
	// boundaries: silent in default mode (unless local nil-evidence applies),
	// still checked in -strict mode.
	internalSrc := map[string]string{
		"foo/internal/bar/bar.go": `package bar

import "log"

type User struct{ Name string }
type Req struct {
	User    *User
	Items   []*User
	Headers map[string]string
}

func open() (*User, error) { return &User{}, nil }

func ExportedInInternal(u *User, req *Req, items []*User, m map[string]string) {
	_ = u.Name // want "unguarded use of pointer \"u\" \\(unexported parameter\\)"
	m["k"] = "v" // want "unguarded write to map \"m\" \\(unexported parameter\\)"
	if req != nil {
		_ = req.User.Name      // want "unguarded use of path \"req\\.User\" \\(struct field\\)"
		req.Headers["a"] = "b" // want "unguarded write to map \"req\\.Headers\" \\(struct field\\)"
		_ = req.Items[0].Name  // want "unguarded use of path \"req\\.Items\\[0\\]\" \\(element of slice/array\\)"
	}
	_ = items[0].Name // want "unguarded use of path \"items\\[0\\]\" \\(element of slice/array\\)"
}

func LocalNilEvidenceStillFiresInInternal(u *User) {
	var z *User
	_ = z.Name // want "unguarded use of pointer \"z\" \\(zero-initialized local\\)"

	r, _ := open()
	_ = r.Name // want "unguarded use of pointer \"r\" \\(result of error-returning call\\)"

	if u == nil {
		log.Print("nil")
	}
	_ = u.Name // want "possibly unguarded use of pointer \"u\" \\(unexported parameter\\)"
}
`,
	}

	dirInt := writeWiringFiles(t, internalSrc)
	strictRes := runAnalyzerOnDir(t, dirInt, nilguard.Config{Strict: true}, "foo/internal/bar")
	if len(strictRes[0].Diagnostics) != 9 {
		t.Fatalf("strict foo/internal/bar: got %d diagnostics, want 9", len(strictRes[0].Diagnostics))
	}
	defaultDiags := runAnalyzerCollectRaw(t, strictRes[0], nilguard.DefaultConfig())
	if len(defaultDiags) != 3 {
		t.Fatalf("default foo/internal/bar: got %d diagnostics, want 3 (local nil-evidence only): %+v", len(defaultDiags), defaultDiags)
	}

	// Contrast: non-internal public package foo/pkg/bar MUST flag exported params in BOTH modes.
	publicSrc := map[string]string{
		"foo/pkg/bar/bar.go": `package bar

type User struct{ Name string }

func ExportedInPublic(u *User) {
	_ = u.Name // want "unguarded use of pointer \"u\" \\(exported parameter\\)"
}
`,
	}
	dirPub := writeWiringFiles(t, publicSrc)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run("public/"+mode, func(t *testing.T) {
			res := runAnalyzerOnDir(t, dirPub, nilguard.Config{Strict: strict}, "foo/pkg/bar")
			if len(res[0].Diagnostics) != 1 {
				t.Fatalf("public %s: got %d diagnostics, want 1", mode, len(res[0].Diagnostics))
			}
		})
	}
}

func TestPolicyWiringErrorWrappingPreservesCompanionLinks(t *testing.T) {
	src := map[string]string{
		"errwrap/errwrap.go": `package errwrap

import (
	"errors"
	"fmt"
	"io"
)

type Client struct{ Addr string }
type Upstream struct{ Client *Client }

type connectError struct {
	err   error
	trace string
}

func (e connectError) Error() string { return e.trace }

type ptrConnectError struct {
	err   error
	trace string
}

func (e *ptrConnectError) Error() string {
	if e == nil {
		return ""
	}
	return e.trace
}

func connectHTTP() (*Upstream, error) { return &Upstream{}, nil }
func connectSSE() (*Upstream, error)  { return &Upstream{}, nil }
func maybeWrap(_ error) error         { return nil }
func wrapConnect(err error, trace string) error {
	return connectError{err: err, trace: trace}
}

// Exact mcp-hub/internal/pool/upstream.go:117-127 pattern.
func ConnectWithStructLitWrap(trace string) (*Upstream, error) {
	var u *Upstream
	var err error
	if u, err = connectHTTP(); err != nil {
		err = connectError{err: err, trace: trace}
	}
	if err != nil {
		return nil, err
	}
	_ = u.Client
	return u, nil
}

func ConnectWithVariousNonNilWrappers(mode, trace string) (*Upstream, error) {
	if u, err := connectHTTP(); true {
		if err != nil {
			err = &ptrConnectError{err: err, trace: trace}
		}
		if err != nil {
			return nil, err
		}
		_ = u.Client
	}

	if u, err := connectHTTP(); true {
		if err != nil {
			err = fmt.Errorf("connect %s: %w", trace, err)
		}
		if err != nil {
			return nil, err
		}
		_ = u.Client
	}

	if u, err := connectHTTP(); true {
		if err != nil {
			err = errors.New("connect failed")
		}
		if err != nil {
			return nil, err
		}
		_ = u.Client
	}

	if u, err := connectHTTP(); true {
		if err != nil {
			err = errors.Join(err, errors.New("extra"))
		}
		if err != nil {
			return nil, err
		}
		_ = u.Client
	}

	if u, err := connectHTTP(); true {
		if err != nil {
			err = io.EOF
		}
		if err != nil {
			return nil, err
		}
		_ = u.Client
	}

	if u, err := connectHTTP(); true {
		if err != nil {
			err = wrapConnect(err, trace)
		}
		if err != nil {
			return nil, err
		}
		_ = u.Client
	}

	var u *Upstream
	var err error
	switch mode {
	case "http":
		if u, err = connectHTTP(); err != nil {
			err = connectError{err: err, trace: trace}
		}
	case "sse":
		if u, err = connectSSE(); err != nil {
			err = connectError{err: err, trace: trace}
		}
	default:
		return nil, errors.New("unknown")
	}
	if err != nil {
		return nil, err
	}
	_ = u.Client
	return u, nil
}

// Negative controls: MUST still report in both default and -strict modes.
func BadMissingSecondCheck(trace string) *Upstream {
	var u *Upstream
	var err error
	if u, err = connectHTTP(); err != nil {
		err = connectError{err: err, trace: trace}
	}
	_ = u.Client // want "possibly unguarded use of pointer \"u\" \\(result of error-returning call\\)"
	return u
}

func BadAssignNilErr() (*Upstream, error) {
	u, err := connectHTTP()
	if err != nil {
		err = nil
	}
	if err != nil {
		return nil, err
	}
	_ = u.Client // want "unguarded use of pointer \"u\" \\(result of error-returning call\\)"
	return u, nil
}

func BadMaybeNilWrapper() (*Upstream, error) {
	u, err := connectHTTP()
	if err != nil {
		err = maybeWrap(err)
	}
	if err != nil {
		return nil, err
	}
	_ = u.Client // want "unguarded use of pointer \"u\" \\(result of error-returning call\\)"
	return u, nil
}

func BadDerefInsideErrBranch(trace string) (*Upstream, error) {
	u, err := connectHTTP()
	if err != nil {
		err = connectError{err: err, trace: trace}
		_ = u.Client // want "unguarded use of pointer \"u\" \\(result of error-returning call\\)"
		return nil, err
	}
	_ = u.Client
	return u, nil
}

func BadParallelNilU(trace string) (*Upstream, error) {
	u, err := connectHTTP()
	if err != nil {
		u, err = nil, connectError{err: err, trace: trace}
	}
	if err != nil {
		return nil, err
	}
	_ = u.Client // want "possibly unguarded use of pointer \"u\" \\(explicit nil\\)"
	return u, nil
}
`,
	}

	dir := writeWiringFiles(t, src)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run(mode, func(t *testing.T) {
			res := runAnalyzerOnDir(t, dir, nilguard.Config{Strict: strict}, "errwrap")
			if len(res[0].Diagnostics) != 5 {
				t.Fatalf("%s errwrap: got %d diagnostics, want 5: %+v", mode, len(res[0].Diagnostics), res[0].Diagnostics)
			}
		})
	}
}

func TestPolicyWiringPackageMainBoundary(t *testing.T) {
	// Exported functions in package main cannot be imported by external packages,
	// so they are not public library API boundaries: silent in default mode
	// (unless local nil-evidence applies), still checked in -strict mode.
	mainSrc := map[string]string{
		"cmd/app/main.go": `package main

import "log"

type User struct{ Name string }
type Req struct {
	User    *User
	Items   []*User
	Headers map[string]string
}

func open() (*User, error) { return &User{}, nil }

func ExportedInMain(u *User, req *Req, items []*User, m map[string]string) {
	_ = u.Name   // want "unguarded use of pointer \"u\" \\(unexported parameter\\)"
	m["k"] = "v" // want "unguarded write to map \"m\" \\(unexported parameter\\)"
	if req != nil {
		_ = req.User.Name      // want "unguarded use of path \"req\\.User\" \\(struct field\\)"
		req.Headers["a"] = "b" // want "unguarded write to map \"req\\.Headers\" \\(struct field\\)"
		_ = req.Items[0].Name  // want "unguarded use of path \"req\\.Items\\[0\\]\" \\(element of slice/array\\)"
	}
	_ = items[0].Name // want "unguarded use of path \"items\\[0\\]\" \\(element of slice/array\\)"
}

func LocalNilEvidenceStillFiresInMain(u *User) {
	var z *User
	_ = z.Name // want "unguarded use of pointer \"z\" \\(zero-initialized local\\)"

	r, _ := open()
	_ = r.Name // want "unguarded use of pointer \"r\" \\(result of error-returning call\\)"

	if u == nil {
		log.Print("nil")
	}
	_ = u.Name // want "possibly unguarded use of pointer \"u\" \\(unexported parameter\\)"
}

func main() {}
`,
	}

	dirMain := writeWiringFiles(t, mainSrc)
	strictRes := runAnalyzerOnDir(t, dirMain, nilguard.Config{Strict: true}, "cmd/app")
	if len(strictRes[0].Diagnostics) != 9 {
		t.Fatalf("strict cmd/app: got %d diagnostics, want 9", len(strictRes[0].Diagnostics))
	}
	defaultDiags := runAnalyzerCollectRaw(t, strictRes[0], nilguard.DefaultConfig())
	if len(defaultDiags) != 3 {
		t.Fatalf("default cmd/app: got %d diagnostics, want 3 (local nil-evidence only): %+v", len(defaultDiags), defaultDiags)
	}

	// Contrast: importable public package pub MUST flag exported params in BOTH modes.
	pubSrc := map[string]string{
		"pub/pub.go": `package pub

type User struct{ Name string }

func ExportedInPub(u *User) {
	_ = u.Name // want "unguarded use of pointer \"u\" \\(exported parameter\\)"
}
`,
	}
	dirPub := writeWiringFiles(t, pubSrc)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run("pub/"+mode, func(t *testing.T) {
			res := runAnalyzerOnDir(t, dirPub, nilguard.Config{Strict: strict}, "pub")
			if len(res[0].Diagnostics) != 1 {
				t.Fatalf("pub %s: got %d diagnostics, want 1", mode, len(res[0].Diagnostics))
			}
		})
	}
}

func TestPolicyWiringRangeMapKeysIdioms(t *testing.T) {
	// Positive cases: stdlib map-key range idioms prove m != nil in both modes and
	// mark m[k] policy-trusted non-nil in default mode (still reported in -strict).
	okSrc := map[string]string{
		"mapkeysok/ok.go": `package mapkeysok

import (
	"maps"
	"slices"
	"strings"
)

type S struct{ X int }
type State struct {
	Retries map[string]map[string]*S
}

func SortedKeysDirect(m map[string]*S) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
	}
}

func SortedKeysCopyVar(m map[string]*S) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		v := m[k]
		_ = v.X // want "unguarded use of pointer \"v\" \\(map lookup\\)"
	}
}

func SortedFuncKeys(m map[string]*S) {
	for _, k := range slices.SortedFunc(maps.Keys(m), strings.Compare) {
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
	}
}

func CollectKeys(m map[string]*S) {
	for _, k := range slices.Collect(maps.Keys(m)) {
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
	}
}

func MapsKeysIter(m map[string]*S) {
	for k := range maps.Keys(m) {
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
	}
}

func NestedSortedKeys(st *State) {
	if st == nil {
		return
	}
	for _, name := range slices.Sorted(maps.Keys(st.Retries)) {
		for _, ver := range slices.Sorted(maps.Keys(st.Retries[name])) {
			r := st.Retries[name][ver]
			_ = r.X // want "unguarded use of pointer \"r\" \\(map lookup\\)"
		}
	}
}

func SnapshotDeleteCurrentKeyAfterRead(m map[string]*S) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
		delete(m, k)
	}
}

func MapWriteProvenNonNil(m1, m2, m3 map[string]*S) {
	for _, k := range slices.Sorted(maps.Keys(m1)) {
		m1[k] = &S{X: 1}
	}
	for k := range maps.Keys(m2) {
		m2[k] = &S{X: 1}
	}
	for range slices.Sorted(maps.Keys(m3)) {
		m3["a"] = &S{X: 1}
	}
}

func KnownNilMapUnreachableBody() {
	var nilMap map[string]*S
	for _, k := range slices.Sorted(maps.Keys(nilMap)) {
		_ = nilMap[k].X
	}
}
`,
	}

	dirOK := writeWiringFiles(t, okSrc)
	strictOK := runAnalyzerOnDir(t, dirOK, nilguard.Config{Strict: true}, "mapkeysok")
	if len(strictOK[0].Diagnostics) != 7 {
		t.Fatalf("strict mapkeysok: got %d diagnostics, want 7: %+v", len(strictOK[0].Diagnostics), strictOK[0].Diagnostics)
	}
	if defaultDiags := runAnalyzerCollectRaw(t, strictOK[0], nilguard.DefaultConfig()); len(defaultDiags) != 0 {
		t.Fatalf("default mapkeysok: got %d diagnostics, want 0: %+v", len(defaultDiags), defaultDiags)
	}

	// Negative controls: mutations, non-loop keys, snapshot deletes/clears,
	// mutating comparators, and non-stdlib helpers MUST STILL REPORT in BOTH modes.
	badSrc := map[string]string{
		"mapkeysbad/bad.go": `package mapkeysbad

import (
	"maps"
	"slices"
	"strings"
)

type S struct{ X int }

func fakeKeys(m map[string]*S) []string {
	var out []string
	for k := range m {
		out = append(out, k)
	}
	return out
}

func SortedKeysWriteNil(m map[string]*S) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		m[k] = nil
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(explicit nil\\)"
	}
}

func SortedKeysOtherKey(m map[string]*S, other string) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		_ = k
		_ = m[other].X // want "unguarded use of path \"m\\[other\\]\" \\(map lookup\\)"
	}
}

func MapsKeysWriteNil(m map[string]*S) {
	for k := range maps.Keys(m) {
		m[k] = nil
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(explicit nil\\)"
	}
}

func MapsKeysOtherKey(m map[string]*S, other string) {
	for k := range maps.Keys(m) {
		_ = k
		_ = m[other].X // want "unguarded use of path \"m\\[other\\]\" \\(map lookup\\)"
	}
}

func SortedKeysDeleteBeforeRead(m map[string]*S) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		delete(m, k)
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
	}
}

func SortedKeysDeleteOtherKey(m map[string]*S, other string) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
		delete(m, other)
	}
}

func SortedKeysClearMap(m map[string]*S) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
		clear(m)
	}
}

func SortedKeysReassignMap(m map[string]*S) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		m = nil
		m[k] = &S{X: 1} // want "unguarded write to map \"m\" \\(explicit nil\\)"
	}
}

func SortedFuncMutatingCmp(m map[string]*S) {
	if m == nil {
		return
	}
	for _, k := range slices.SortedFunc(maps.Keys(m), func(a, b string) int {
		m[a] = nil
		return strings.Compare(a, b)
	}) {
		_ = m[k].X // want "possibly unguarded use of path \"m\\[k\\]\" \\(explicit nil\\)"
	}
}

func SortedFuncNillingCmp(m map[string]*S) {
	for _, k := range slices.SortedFunc(maps.Keys(m), func(a, b string) int {
		m = nil
		return strings.Compare(a, b)
	}) {
		m[k] = &S{X: 1} // want "possibly unguarded write to map \"m\" \\(explicit nil\\)"
	}
}

func SortedKeysReassignKeyThenDelete(m map[string]*S, other string) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
		k = other
		delete(m, k)
	}
}

func NonStdlibKeysHelper(m map[string]*S) {
	for _, k := range fakeKeys(m) {
		_ = m[k].X // want "unguarded use of path \"m\\[k\\]\" \\(map lookup\\)"
	}
}
`,
	}

	dirBad := writeWiringFiles(t, badSrc)
	for _, strict := range []bool{false, true} {
		mode := "default"
		if strict {
			mode = "strict"
		}
		t.Run("bad/"+mode, func(t *testing.T) {
			res := runAnalyzerOnDir(t, dirBad, nilguard.Config{Strict: strict}, "mapkeysbad")
			if len(res[0].Diagnostics) != 12 {
				t.Fatalf("bad %s: got %d diagnostics, want 12: %+v", mode, len(res[0].Diagnostics), res[0].Diagnostics)
			}
		})
	}
}
