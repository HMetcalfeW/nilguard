package corpus

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis"
)

// newTestFlowAnalyzer returns a compact flow-aware *analysis.Analyzer modeling
// v0.2.0 Gate 4 semantics (NG001 bare pointers with non-propagating pointer-
// receiver calls, NG002 depth-1..3 stable paths, NG003 nil-map writes, and
// NG004 invalidated guards) for end-to-end recall harness testing.
func newTestFlowAnalyzer(cfg nilguard.Config) (*analysis.Analyzer, error) {
	if err := cfg.Validate(); err != nil {
		return nil, err
	}
	return &analysis.Analyzer{
		Name: "nilguard_test_flow",
		Doc:  "test flow-aware analyzer for Gate 4 harness verification",
		Run: func(pass *analysis.Pass) (any, error) {
			runTestFlowPass(pass, cfg)
			return nil, nil
		},
	}, nil
}

func runTestFlowPass(pass *analysis.Pass, cfg nilguard.Config) {
	for _, f := range pass.Files {
		if f == nil || (!cfg.IncludeGenerated && ast.IsGenerated(f)) {
			continue
		}
		tf := pass.Fset.File(f.Pos())
		if tf == nil {
			continue
		}
		noLint := buildFileNoLintTracker(tf, f)
		for _, decl := range f.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Body == nil {
				continue
			}
			if !cfg.DisableNoLint && noLint.hasFunc(fn) {
				continue
			}
			pt := newPathTable()
			checked := make(map[pathID]bool)
			hadGuard := make(map[pathID]bool)
			walkTestFlowStmts(pass, tf, noLint, cfg, pt, fn.Body.List, checked, hadGuard)
		}
	}
}

func walkTestFlowFuncLits(
	pass *analysis.Pass,
	tf *token.File,
	noLint *fileNoLintTracker,
	cfg nilguard.Config,
	node ast.Node,
) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		lit, ok := n.(*ast.FuncLit)
		if !ok || lit.Body == nil {
			return true
		}
		if !cfg.DisableNoLint && noLint.hasFunc(lit) {
			return false
		}
		pt := newPathTable()
		checked := make(map[pathID]bool)
		hadGuard := make(map[pathID]bool)
		walkTestFlowStmts(pass, tf, noLint, cfg, pt, lit.Body.List, checked, hadGuard)
		return false
	})
}

func intersectTestFlowChecked(a, b map[pathID]bool) map[pathID]bool {
	out := make(map[pathID]bool)
	for id, ok := range a {
		if ok && b[id] {
			out[id] = true
		}
	}
	return out
}

func applyTestFlowCondChecked(info *types.Info, pt *pathTable, cond ast.Expr, condTrue bool, checked map[pathID]bool) {
	for _, gp := range collectCondImpliedPaths(info, cond, condTrue, true) {
		checked[pt.intern(gp)] = true
	}
	for _, gp := range collectCondImpliedPaths(info, cond, condTrue, false) {
		delete(checked, pt.intern(gp))
	}
}

func walkTestFlowStmts(
	pass *analysis.Pass,
	tf *token.File,
	noLint *fileNoLintTracker,
	cfg nilguard.Config,
	pt *pathTable,
	stmts []ast.Stmt,
	checked map[pathID]bool,
	hadGuard map[pathID]bool,
) bool {
	info := pass.TypesInfo
	exited := false
	for _, stmt := range stmts {
		switch s := stmt.(type) {
		case *ast.IfStmt:
			if s.Init != nil {
				walkTestFlowStmts(pass, tf, noLint, cfg, pt, []ast.Stmt{s.Init}, checked, hadGuard)
			}
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.Cond, checked, hadGuard)
			if gp, _, ok := matchGuardIf(info, s); ok {
				if s.Body != nil {
					thenChecked := maps.Clone(checked)
					applyTestFlowCondChecked(info, pt, s.Cond, true, thenChecked)
					walkTestFlowStmts(pass, tf, noLint, cfg, pt, s.Body.List, thenChecked, hadGuard)
				}
				id := pt.intern(gp)
				checked[id] = true
				hadGuard[id] = true
				continue
			}
			thenChecked := maps.Clone(checked)
			applyTestFlowCondChecked(info, pt, s.Cond, true, thenChecked)
			thenExits := false
			if s.Body != nil {
				thenExits = walkTestFlowStmts(pass, tf, noLint, cfg, pt, s.Body.List, thenChecked, hadGuard)
			}
			elseChecked := maps.Clone(checked)
			applyTestFlowCondChecked(info, pt, s.Cond, false, elseChecked)
			elseExits := false
			if s.Else != nil {
				switch e := s.Else.(type) {
				case *ast.BlockStmt:
					elseExits = walkTestFlowStmts(pass, tf, noLint, cfg, pt, e.List, elseChecked, hadGuard)
				case *ast.IfStmt:
					elseExits = walkTestFlowStmts(pass, tf, noLint, cfg, pt, []ast.Stmt{e}, elseChecked, hadGuard)
				}
			}
			switch {
			case thenExits && elseExits:
				exited = true
			case thenExits:
				clear(checked)
				maps.Copy(checked, elseChecked)
			case elseExits:
				clear(checked)
				maps.Copy(checked, thenChecked)
			default:
				merged := intersectTestFlowChecked(thenChecked, elseChecked)
				clear(checked)
				maps.Copy(checked, merged)
			}

		case *ast.AssignStmt:
			for _, rhs := range s.Rhs {
				walkTestFlowFuncLits(pass, tf, noLint, cfg, rhs)
				checkTestFlowExpr(pass, tf, noLint, cfg, pt, rhs, checked, hadGuard)
			}
			for i, lhs := range s.Lhs {
				if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
					if mp, st := resolveGuardPath(info, idx.X); st == pathOK && mp.isMap {
						reportTestFlowUse(pass, tf, noLint, cfg, pt, mp, idx.Pos(), true, checked, hadGuard)
						continue
					}
				}
				checkTestFlowExpr(pass, tf, noLint, cfg, pt, lhs, checked, hadGuard)
				invalidateTestFlowLHS(info, pt, lhs, checked)
				if gp, st := resolveGuardPath(info, lhs); st == pathOK {
					id := pt.intern(gp)
					if len(s.Lhs) == len(s.Rhs) && guaranteedNonNilOrigin(info, s.Rhs[i]) != "" {
						checked[id] = true
					} else {
						delete(checked, id)
					}
				}
			}

		case *ast.IncDecStmt:
			if idx, ok := unwrapParens(s.X).(*ast.IndexExpr); ok {
				if mp, st := resolveGuardPath(info, idx.X); st == pathOK && mp.isMap {
					reportTestFlowUse(pass, tf, noLint, cfg, pt, mp, idx.Pos(), true, checked, hadGuard)
					continue
				}
			}
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.X, checked, hadGuard)
			invalidateTestFlowLHS(info, pt, s.X, checked)

		case *ast.ExprStmt:
			walkTestFlowFuncLits(pass, tf, noLint, cfg, s.X)
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.X, checked, hadGuard)
			invalidateTestFlowAddrTaken(info, pt, s.X, checked)
			if isTerminatingCall(info, s.X) {
				exited = true
			}

		case *ast.ReturnStmt:
			for _, r := range s.Results {
				walkTestFlowFuncLits(pass, tf, noLint, cfg, r)
				checkTestFlowExpr(pass, tf, noLint, cfg, pt, r, checked, hadGuard)
			}
			exited = true
		}
	}
	return exited
}

func invalidateTestFlowLHS(info *types.Info, pt *pathTable, lhs ast.Expr, checked map[pathID]bool) {
	switch ul := unwrapParens(lhs).(type) {
	case *ast.Ident:
		if v, ok := info.ObjectOf(ul).(*types.Var); ok {
			for id := range checked {
				gp := pt.get(id)
				if gp.root == v || gp.usesIndexVar(v) {
					delete(checked, id)
				}
			}
		}
	case *ast.SelectorExpr:
		if sel, ok := info.Selections[ul]; ok && sel.Kind() == types.FieldVal {
			if fld, ok := sel.Obj().(*types.Var); ok {
				for id := range checked {
					if pt.get(id).usesIndexField(fld) {
						delete(checked, id)
					}
				}
			}
		}
	}
}

func invalidateTestFlowAddrTaken(info *types.Info, pt *pathTable, expr ast.Expr, checked map[pathID]bool) {
	ast.Inspect(expr, func(n ast.Node) bool {
		if u, ok := n.(*ast.UnaryExpr); ok && u.Op == token.AND {
			if gp, st := resolveGuardPath(info, u.X); st == pathOK {
				delete(checked, pt.intern(gp))
			}
		}
		return true
	})
}

func checkTestFlowExpr(
	pass *analysis.Pass,
	tf *token.File,
	noLint *fileNoLintTracker,
	cfg nilguard.Config,
	pt *pathTable,
	expr ast.Expr,
	checked map[pathID]bool,
	hadGuard map[pathID]bool,
) {
	if expr == nil {
		return
	}
	info := pass.TypesInfo
	calledSels := make(map[*ast.SelectorExpr]bool)
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
		case *ast.SelectorExpr:
			for _, ev := range selectorDerefs(info, x, calledSels[x]) {
				reportTestFlowUse(pass, tf, noLint, cfg, pt, ev.path, x.Pos(), ev.panicking, checked, hadGuard)
			}
		case *ast.StarExpr:
			if gp, st := resolveGuardPath(info, x.X); st == pathOK && !gp.isMap {
				reportTestFlowUse(pass, tf, noLint, cfg, pt, gp, x.Pos(), true, checked, hadGuard)
			}
		}
		return true
	})
}

func reportTestFlowUse(
	pass *analysis.Pass,
	tf *token.File,
	noLint *fileNoLintTracker,
	cfg nilguard.Config,
	pt *pathTable,
	gp guardPath,
	pos token.Pos,
	panicking bool,
	checked map[pathID]bool,
	hadGuard map[pathID]bool,
) {
	id := pt.intern(gp)
	if checked[id] {
		return
	}
	// Left-to-right chain deduplication: skip if any strict pointer prefix is unguarded.
	for _, pref := range gp.strictPointerPrefixes() {
		if !checked[pt.intern(pref)] {
			return
		}
	}
	if !cfg.DisableNoLint && noLint != nil && noLint.hasLine(pos) {
		return
	}
	cat := nilguard.CategoryUnguardedPointer
	if hadGuard[id] {
		cat = nilguard.CategoryIncompleteGuard
	} else if gp.isMap {
		cat = nilguard.CategoryNilMapWrite
	} else if gp.depth > 0 {
		cat = nilguard.CategoryUnguardedPath
	}
	targetName := gp.canonDisplay
	if targetName == "" {
		targetName = gp.display
	}
	pass.Report(analysis.Diagnostic{
		Pos:      pos,
		Category: cat,
		Message:  fmt.Sprintf("unguarded use of %q (strict=%t)", targetName, cfg.Strict),
	})
	pluginNoLint := cfg.DisableNoLint && noLint != nil && noLint.hasPluginLine(pos)
	if panicking && !pluginNoLint {
		checked[id] = true
	}
}

func TestRunGuardDeletionFlowAndGate4(t *testing.T) {
	t.Run("Finding 1: direct pointer-receiver call before guard stays eligible and is detected", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/ptrrecv\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "server.go"), `package ptrrecv

type Server struct{ Name string }

func (s *Server) Handle()    {}
func (s Server) ValueHandle() {}

type Outer struct {
	*Server
	Label string
}

func DirectPtrMethodBeforeGuard(s *Server) string {
	s.Handle()
	if s == nil {
		return ""
	}
	return s.Name
}

func ValueMethodBeforeGuard(s *Server) string {
	s.ValueHandle()
	if s == nil {
		return ""
	}
	return s.Name
}

func PromotedMethodBeforeGuard(o *Outer) string {
	o.Handle()
	if o == nil {
		return ""
	}
	return o.Label
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(ptrrecv): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("ptrrecv report = %+v, want Total=1 Detected=1 Missed=0 Errors=0 Recall=1.0", rep)
		}
		if rep.Ineligible != 2 {
			t.Fatalf("ptrrecv Ineligible = %d, want 2; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "already dereferenced before guard" {
				t.Errorf("unexpected ineligible reason for %+v: %q", ig.Site, ig.Reason)
			}
		}
	})

	t.Run("Finding 2: guards whose post-guard uses are already reported in baseline become ineligible", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/baselinereported\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package baselinereported

type User struct {
	Name  string
	Other string
}

func decode(dst **User) { _ = dst }

func AddrTakenBeforeUse(u *User) string {
	if u == nil {
		return ""
	}
	decode(&u)
	return u.Name
}

func AddrTakenWithSequentialPropagation(u *User) string {
	if u == nil {
		return ""
	}
	decode(&u)
	_ = u.Name
	return u.Other
}

func BranchReassignBeforeUse(cond bool, u, alt *User) string {
	if u == nil {
		return ""
	}
	if cond {
		u = alt
	}
	return u.Name
}

func PartialBaselineBranchStaysEligible(cond bool, u *User) string {
	if u == nil {
		return ""
	}
	if cond {
		decode(&u)
		return u.Name
	}
	return u.Other
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(baselinereported): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("baselinereported report = %+v, want Total=1 Detected=1 Missed=0 Errors=0 Recall=1.0", rep)
		}
		if rep.Ineligible != 3 {
			t.Fatalf("baselinereported Ineligible = %d, want 3; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "already reported in baseline" {
				t.Errorf("unexpected ineligible reason for %+v: %q", ig.Site, ig.Reason)
			}
		}
	})

	t.Run("Finding 4: end-to-end Gate 4 detection on bare pointers, depth 1..3 paths, promoted paths, and map writes", func(t *testing.T) {
		dir := filepath.Join("testdata", "path_map_guards")
		sites, err := FindGuards(dir)
		if err != nil {
			t.Fatalf("FindGuards(path_map_guards): %v", err)
		}
		// BarePointerGuard(u), Depth1ValueRootPathGuard(w.User),
		// Depth1PointerRootPathGuard(req, req.User), Depth1PromotedPathGuard(req, req.User),
		// Depth1IndexPathGuard(items[i]), Depth2PathGuard(a, a.B, a.B.C),
		// Depth3PathGuard(a, a.B, a.B.C, a.B.C.D), MapAssignGuard(m),
		// MapCompoundAssignGuard(m), MapIncDecGuard(m), MapFieldPathGuard(req, req.Headers),
		// MapStringLiteralKeyGuard(m["k"]), MapSelectorKeyGuard(m[req.ID]),
		// MapSelectorKeyMutationInvalidates(second m[req.ID]).
		if len(sites) != 22 {
			t.Fatalf("FindGuards(path_map_guards) len=%d, want 22; got=%+v", len(sites), sites)
		}

		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(path_map_guards): %v", err)
		}
		if rep.TotalGuards != 22 || rep.Detected != 22 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("path_map_guards report = Total:%d Detected:%d Missed:%d Errors:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.RecallRate, rep.Results)
		}

		seenCats := make(map[string]int)
		for _, res := range rep.Results {
			for _, d := range res.Diagnostics {
				seenCats[d.Category]++
			}
		}
		for _, cat := range []string{
			nilguard.CategoryUnguardedPointer,
			nilguard.CategoryUnguardedPath,
			nilguard.CategoryNilMapWrite,
		} {
			if seenCats[cat] == 0 {
				t.Errorf("expected diagnostics in category %s, got counts %v", cat, seenCats)
			}
		}

		if rep.Ineligible != 7 {
			t.Fatalf("path_map_guards Ineligible=%d, want 7; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		var reasons strings.Builder
		for _, ig := range rep.IneligibleGuards {
			reasons.WriteString(ig.Reason + "\n")
		}
		for _, wantSub := range []string{
			"only used in non-panicking operation",
			"make(map...) allocation",
			"map literal",
			"already dereferenced before guard",
			"outer pointer prefix s is unguarded",
			"reassigned before dereference",
		} {
			if !strings.Contains(reasons.String(), wantSub) {
				t.Errorf("path_map_guards IneligibleGuards missing %q:\n%s", wantSub, reasons.String())
			}
		}

		if rep.Unsupported != 2 || rep.UnsupportedByReason["path-too-deep"] != 1 || rep.UnsupportedByReason["non-stable-path"] != 1 {
			t.Errorf("path_map_guards Unsupported=%d (%v), want 2 (path-too-deep=1, non-stable-path=1)",
				rep.Unsupported, rep.UnsupportedByReason)
		}
	})

	t.Run("Finding 8: RunGuardDeletionPackages enforces Strict: true even when caller passes DefaultConfig", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/strictcheck\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package strictcheck

type User struct{ Name string }

func Check(u *User) string {
	if u == nil {
		return ""
	}
	return u.Name
}
`)
		var observedCfg nilguard.Config
		factory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			observedCfg = cfg
			return newTestFlowAnalyzer(cfg)
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.DefaultConfig(), factory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(DefaultConfig): %v", err)
		}
		if !observedCfg.Strict {
			t.Errorf("analyzer received Strict=false, want Strict=true")
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Errors != 0 {
			t.Fatalf("report = %+v, want Total=1 Detected=1 Errors=0", rep)
		}
		if len(rep.Results[0].Diagnostics) == 0 || !strings.Contains(rep.Results[0].Diagnostics[0].Message, "strict=true") {
			t.Errorf("diagnostics = %+v, want strict=true in message", rep.Results[0].Diagnostics)
		}
	})
}

func TestRunGuardDeletionConditionOnlyMutation(t *testing.T) {
	t.Run("err and fmt.Errorf used only in guard body compile cleanly and detect guard deletion", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/condonly\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package condonly

import "fmt"

type User struct{ Name string }

func fetch() (*User, error) { return &User{Name: "a"}, nil }

func LoadUser() (string, error) {
	u, err := fetch()
	if u == nil {
		return "", fmt.Errorf("%w", err)
	}
	return u.Name, nil
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(condonly): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("condonly report = %+v, want Total=1 Detected=1 Missed=0 Errors=0 Recall=1.0", rep)
		}
	})

	t.Run("multi-line guard condition mutates cleanly preserving line numbers", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/multiline\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package multiline

type User struct{ Name string }

func IndentedMultiLine(u *User) string {
	if u ==
		nil {
		return ""
	}
	return u.Name
}

func UnindentedMultiLine(u *User) string {
	if u ==
nil {
		return ""
	}
	return u.Name
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(multiline): %v", err)
		}
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("multiline report = %+v, want Total=2 Detected=2 Errors=0 Recall=1.0", rep)
		}
		if rep.Results[0].Diagnostics[0].Line != 10 {
			t.Errorf("IndentedMultiLine diagnostic line = %d, want 10", rep.Results[0].Diagnostics[0].Line)
		}
		if rep.Results[1].Diagnostics[0].Line != 18 {
			t.Errorf("UnindentedMultiLine diagnostic line = %d, want 18", rep.Results[1].Diagnostics[0].Line)
		}
	})

	t.Run("replaceCondWithFalse preserves byte length and line count on single and multi-line inputs", func(t *testing.T) {
		src := []byte("if u == nil {\n\treturn\n}\n")
		got := string(replaceCondWithFalse(src, 3, 11))
		want := "if false    {\n\treturn\n}\n"
		if got != want {
			t.Errorf("replaceCondWithFalse(single-line) = %q, want %q", got, want)
		}

		multiIndented := []byte("if u ==\n     nil {\n\treturn\n}\n")
		gotMulti := string(replaceCondWithFalse(multiIndented, 3, 16))
		wantMulti := "if     \nfalse    {\n\treturn\n}\n"
		if gotMulti != wantMulti {
			t.Errorf("replaceCondWithFalse(multi-line indented) = %q, want %q", gotMulti, wantMulti)
		}

		empty := string(replaceCondWithFalse(src, 5, 5))
		if empty != string(src) {
			t.Errorf("replaceCondWithFalse(empty range) mutated source: %q", empty)
		}
	})

	t.Run("evaluateGuardDeletion records compile error when overlay fails to load", func(t *testing.T) {
		tmp := t.TempDir()
		filePath := filepath.Join(tmp, "sample.go")
		src := []byte("package broken\n\ntype U struct{ X int }\n\nfunc F(u *U) int {\n\tif u == nil {\n\t\treturn 0\n\t}\n\treturn u.X\n}\n")
		writeTestFile(t, filePath, string(src))

		a, err := nilguard.NewAnalyzer(nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("NewAnalyzer: %v", err)
		}
		// Corrupting bytes outside the condition simulates an uncompilable overlay.
		target := guardTarget{
			site:      GuardSite{File: "sample.go", Line: 6, Pointer: "u", Kind: "return"},
			absFile:   filePath,
			baseFile:  "sample.go",
			pkgDir:    tmp,
			condStart: 0,
			condEnd:   7,
		}
		res := evaluateGuardDeletion(target, src, Report{}, nilguard.Config{Strict: true}, a)
		if res.Err == nil {
			t.Fatalf("evaluateGuardDeletion(broken overlay) Err = nil, want compile error")
		}
	})
}

func TestRunGuardDeletionConfigFlags(t *testing.T) {
	t.Run("Finding 8: IncludeGenerated toggles scanning generated files", func(t *testing.T) {
		dir := filepath.Join("testdata", "guards")

		withoutGen, _, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true, IncludeGenerated: false})
		if err != nil {
			t.Fatalf("findGuardTargets(IncludeGenerated=false): %v", err)
		}
		for _, gt := range withoutGen {
			if gt.site.File == "gen.go" {
				t.Errorf("found gen.go guard when IncludeGenerated=false: %+v", gt.site)
			}
		}

		withGen, _, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true, IncludeGenerated: true})
		if err != nil {
			t.Fatalf("findGuardTargets(IncludeGenerated=true): %v", err)
		}
		foundGen := false
		for _, gt := range withGen {
			if gt.site.File == "gen.go" {
				foundGen = true
				break
			}
		}
		if !foundGen {
			t.Fatalf("expected gen.go guard when IncludeGenerated=true")
		}

		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/genonly\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "gen.go"), `// Code generated by mock. DO NOT EDIT.

package genonly

type User struct{ Name string }

func GeneratedGuard(u *User) string {
	if u == nil {
		return ""
	}
	return u.Name
}
`)
		skippedRep, err := RunGuardDeletion(tmp, nilguard.Config{IncludeGenerated: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(genonly, IncludeGenerated=false): %v", err)
		}
		if skippedRep.TotalGuards != 0 || skippedRep.Ineligible != 0 {
			t.Errorf("IncludeGenerated=false report = %+v, want 0 guards", skippedRep)
		}

		includedRep, err := RunGuardDeletion(tmp, nilguard.Config{IncludeGenerated: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(genonly, IncludeGenerated=true): %v", err)
		}
		if includedRep.TotalGuards != 1 || includedRep.Detected != 1 || includedRep.Errors != 0 {
			t.Errorf("IncludeGenerated=true report = %+v, want Total=1 Detected=1 Errors=0", includedRep)
		}
	})

	t.Run("Finding 8: standalone line-1, FuncLit header, and partial nolint suppression", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nolintmodes\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package nolintmodes

type User struct {
	Name  string
	Other string
}

func StandalonePrevLine(u *User) string {
	if u == nil {
		return ""
	}
	//nolint:nilguard // caller guarantees non-nil
	return u.Name
}

func PartialSuppressedStaysEligible(u *User) string {
	if u == nil {
		return ""
	}
	_ = u.Name //nolint:nilguard // only first use suppressed
	return u.Other
}

func FuncLitHeaderSuppressed() func(*User) string {
	//nolint:nilguard // entire closure suppressed
	return func(u *User) string {
		if u == nil {
			return ""
		}
		return u.Name
	}
}
`)
		standaloneRep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(DisableNoLint=false): %v", err)
		}
		// PartialSuppressedStaysEligible remains eligible (1), while StandalonePrevLine
		// and FuncLitHeaderSuppressed are ineligible ("suppressed by nolint").
		if standaloneRep.TotalGuards != 1 || standaloneRep.Detected != 1 || standaloneRep.Ineligible != 2 {
			t.Fatalf("DisableNoLint=false report = %+v, want Total=1 Detected=1 Ineligible=2", standaloneRep)
		}
		for _, ig := range standaloneRep.IneligibleGuards {
			if ig.Reason != "suppressed by nolint" {
				t.Errorf("unexpected ineligible reason for %+v: %q", ig.Site, ig.Reason)
			}
		}

		pluginRep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(DisableNoLint=true): %v", err)
		}
		if pluginRep.TotalGuards != 3 || pluginRep.Detected != 3 || pluginRep.Ineligible != 0 {
			t.Fatalf("DisableNoLint=true report = %+v, want Total=3 Detected=3 Ineligible=0", pluginRep)
		}
	})
}

func TestRunGuardDeletionClosureAndRangeEdgeCases(t *testing.T) {
	t.Run("Go 1.22+ per-iteration range loop var inherits non-nil while closure-mutated var does not", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureloop\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closureloop

type User struct{ Name string }

func LoopInheritSafe(users []*User) {
	for _, u := range users {
		if u != nil {
			go func() {
				if u == nil {
					return
				}
				_ = u.Name
			}()
		}
	}
}

func ClosureWritesVarDisqualifies(u *User) string {
	if u != nil {
		mut := func() { u = nil }
		fn := func() string {
			if u == nil {
				return ""
			}
			return u.Name
		}
		mut()
		return fn()
	}
	return ""
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(closureloop): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Ineligible != 1 {
			t.Fatalf("closureloop report = %+v, want Total=1 Detected=1 Ineligible=1", rep)
		}
		if rep.IneligibleGuards[0].Reason != "inherited non-nil from enclosing scope" {
			t.Errorf("IneligibleGuards[0].Reason = %q, want inherited non-nil from enclosing scope", rep.IneligibleGuards[0].Reason)
		}
	})

	t.Run("index variable mutation invalidates guarded index path", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/idxmut\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package idxmut

type User struct{ Name string }

func GuardAfterIndexInc(items []*User, i int) string {
	if items[i] == nil {
		return ""
	}
	i++
	if items[i] == nil {
		return ""
	}
	return items[i].Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(idxmut): %v", err)
		}
		// First guard is invalidated by `i++` before any deref (ineligible);
		// second guard is NOT marked redundant because `i++` cleared items[i]'s guard fact.
		if len(targets) != 1 || targets[0].site.Line != 10 {
			t.Fatalf("targets = %+v, want single eligible guard at line 10", targets)
		}
		if len(ineligible) != 1 || ineligible[0].Site.Line != 6 {
			t.Fatalf("ineligible = %+v, want single ineligible guard at line 6", ineligible)
		}
	})
}

func TestPackagesEnvOverridesPollutedGoVars(t *testing.T) {
	t.Run("buildPackagesEnv strips polluted GOFLAGS, GOWORK, GOPROXY, GOSUMDB, GO111MODULE", func(t *testing.T) {
		base := []string{
			"PATH=/usr/bin:/bin",
			"HOME=/tmp/home",
			"GOFLAGS=-mod=mod -tags=integration",
			"GOWORK=/tmp/custom.work",
			"GOPROXY=https://proxy.golang.org,direct",
			"GOSUMDB=sum.golang.org",
			"GO111MODULE=off",
		}

		withMod := buildPackagesEnv(base, true)
		wantWithMod := []string{
			"PATH=/usr/bin:/bin",
			"HOME=/tmp/home",
			"GOPROXY=off",
			"GOSUMDB=off",
			"GOFLAGS=-mod=readonly",
			"GOWORK=off",
		}
		if !slices.Equal(withMod, wantWithMod) {
			t.Errorf("buildPackagesEnv(hasMod=true) = %v, want %v", withMod, wantWithMod)
		}

		withoutMod := buildPackagesEnv(base, false)
		wantWithoutMod := append(slices.Clone(wantWithMod), "GO111MODULE=off")
		if !slices.Equal(withoutMod, wantWithoutMod) {
			t.Errorf("buildPackagesEnv(hasMod=false) = %v, want %v", withoutMod, wantWithoutMod)
		}
	})

	t.Run("packagesEnv overrides process environment via t.Setenv", func(t *testing.T) {
		t.Setenv("GOFLAGS", "-mod=mod -tags=bogus")
		t.Setenv("GOWORK", "/nonexistent/go.work")
		t.Setenv("GOPROXY", "https://example.invalid")
		t.Setenv("GOSUMDB", "example.invalid")

		env := packagesEnv(true)
		var goflags, gowork, goproxy, gosumdb []string
		for _, kv := range env {
			k, v, ok := strings.Cut(kv, "=")
			if !ok {
				continue
			}
			switch k {
			case "GOFLAGS":
				goflags = append(goflags, v)
			case "GOWORK":
				gowork = append(gowork, v)
			case "GOPROXY":
				goproxy = append(goproxy, v)
			case "GOSUMDB":
				gosumdb = append(gosumdb, v)
			}
		}
		if !slices.Equal(goflags, []string{"-mod=readonly"}) {
			t.Errorf("GOFLAGS entries = %v, want [-mod=readonly]", goflags)
		}
		if !slices.Equal(gowork, []string{"off"}) {
			t.Errorf("GOWORK entries = %v, want [off]", gowork)
		}
		if !slices.Equal(goproxy, []string{"off"}) {
			t.Errorf("GOPROXY entries = %v, want [off]", goproxy)
		}
		if !slices.Equal(gosumdb, []string{"off"}) {
			t.Errorf("GOSUMDB entries = %v, want [off]", gosumdb)
		}

		// Verify AnalyzeDir still loads cleanly despite polluted ambient GOFLAGS/GOWORK.
		rep, err := AnalyzeDir(filepath.Join("testdata", "clean"), nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(clean) failed with polluted GOFLAGS/GOWORK: %v", err)
		}
		if rep.Files != 1 {
			t.Errorf("Files = %d, want 1", rep.Files)
		}
	})
}

func TestAllPostUsesReportedInBaseline(t *testing.T) {
	target := guardTarget{
		site:          GuardSite{File: "sub/server.go", Line: 10, Pointer: "s.db", Kind: "return"},
		matchTargets:  []string{"s.db"},
		prefixTargets: []string{"s"},
		baseFile:      "server.go",
		postUses: []guardUseLoc{
			{line: 14, col: 2},
		},
	}

	t.Run("matches baseline diagnostic on exact target", func(t *testing.T) {
		baseline := Report{
			Findings: []Finding{
				{File: "server.go", Line: 14, Col: 2, Category: nilguard.CategoryIncompleteGuard, Message: `unguarded use of "s.db"`},
			},
		}
		if !allPostUsesReportedInBaseline(baseline, target) {
			t.Errorf("expected true when exact target is reported in baseline")
		}
	})

	t.Run("matches baseline diagnostic on strict outer prefix (chain dedup masking)", func(t *testing.T) {
		baseline := Report{
			Findings: []Finding{
				{File: "server.go", Line: 14, Col: 2, Category: nilguard.CategoryUnguardedPointer, Message: `unguarded use of "s"`},
			},
		}
		if !allPostUsesReportedInBaseline(baseline, target) {
			t.Errorf("expected true when outer prefix s masks s.db in baseline")
		}
	})

	t.Run("does not match baseline diagnostic on strictly deeper path", func(t *testing.T) {
		outerTarget := guardTarget{
			site:         GuardSite{File: "sub/server.go", Line: 10, Pointer: "req", Kind: "return"},
			matchTargets: []string{"req"},
			baseFile:     "server.go",
			postUses:     []guardUseLoc{{line: 14, col: 2}},
		}
		baseline := Report{
			Findings: []Finding{
				{File: "server.go", Line: 14, Col: 2, Category: nilguard.CategoryUnguardedPath, Message: `unguarded use of "req.User"`},
			},
		}
		if allPostUsesReportedInBaseline(baseline, outerTarget) {
			t.Errorf("expected false when baseline only reports deeper path req.User")
		}
	})

	t.Run("matches alternate column on same line for range statements", func(t *testing.T) {
		rangeTarget := guardTarget{
			site:         GuardSite{File: "a.go", Line: 5, Pointer: "p", Kind: "return"},
			matchTargets: []string{"p"},
			baseFile:     "a.go",
			postUses:     []guardUseLoc{{line: 8, col: 2, altCol: 18}},
		}
		baseline := Report{
			Findings: []Finding{
				{File: "a.go", Line: 8, Col: 18, Category: nilguard.CategoryIncompleteGuard, Message: `unguarded use of "p"`},
			},
		}
		if !allPostUsesReportedInBaseline(baseline, rangeTarget) {
			t.Errorf("expected true when baseline matches altCol")
		}
	})
}

func TestGuardEligibilityPathAliasingAndPostGuardShapes(t *testing.T) {
	t.Run("field-aliasing, slice/map invalidation, promoted method value, and post-guard control flow", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/aliasing\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package aliasing

type User struct {
	Name string
	V    int
}

type Box struct {
	User *User
}

type Srv struct{ Name string }

func (s *Srv) Handle() {}

type ValueOuter struct {
	*Srv
}

func register(fn func()) { _ = fn }
func useName(s string)   { _ = s }

func FieldAliasingNilInvalidates(a, b *Box) string {
	if a == nil {
		return ""
	}
	if a.User == nil {
		return ""
	}
	b.User = nil
	if a.User == nil {
		return ""
	}
	return a.User.Name
}

func FieldAliasingNonNilPreserves(a, b *Box) string {
	if a == nil {
		return ""
	}
	if a.User == nil {
		return ""
	}
	b.User = &User{Name: "safe"}
	if a.User == nil {
		return ""
	}
	return a.User.Name
}

func MapDeleteInvalidatesMapPath(m map[string]*User, k string) string {
	if m[k] == nil {
		return ""
	}
	delete(m, k)
	if m[k] == nil {
		return ""
	}
	return m[k].Name
}

func SliceElemNilInvalidates(items []*User, i, j int) string {
	if items[i] == nil {
		return ""
	}
	items[j] = nil
	if items[i] == nil {
		return ""
	}
	return items[i].Name
}

func PromotedPtrMethodValueNonPanicking(o ValueOuter) {
	if o.Srv == nil {
		return
	}
	register(o.Handle)
}

func PostGuardSwitch(u *User, kind int) {
	if u == nil {
		return
	}
	switch kind {
	case 1:
		defer useName(u.Name)
	default:
		go useName(u.Name)
	}
}

func PostGuardTypeSwitch(u *User, v any, ch chan string) {
	if u == nil {
		return
	}
	switch v.(type) {
	case int:
		ch <- u.Name
	}
}

func PostGuardSelect(u *User, ch chan string) {
	if u == nil {
		return
	}
	select {
	case ch <- u.Name:
	default:
	}
}

func PostGuardForAndDecl(u *User, n int) {
	if u == nil {
		return
	}
	for i := 0; i < n; i++ {
		var name = u.Name
		_ = name
	}
}

func PostGuardIfElseBothStop(u *User, flag bool) string {
	if u == nil {
		return ""
	}
	if flag {
		return u.Name
	} else {
		return u.Name
	}
}

func PostGuardLabeledAndRangeMap(m map[string]int, u *User) int {
	if u == nil {
		return 0
	}
lbl:
	for k := range m {
		if k == u.Name {
			break lbl
		}
	}
	return u.V
}

func IneligibleMapRangeOnly(m map[string]int) int {
	if m == nil {
		return 0
	}
	n := 0
	for range m {
		n++
	}
	return n
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(aliasing): %v", err)
		}

		// Verify FieldAliasingNilInvalidates keeps second `if a.User == nil` eligible,
		// FieldAliasingNonNilPreserves marks second `if a.User == nil` ineligible,
		// MapDeleteInvalidatesMapPath & SliceElemNilInvalidates keep second guards eligible,
		// PromotedPtrMethodValueNonPanicking & IneligibleMapRangeOnly are ineligible.
		var eligiblePtrs []string
		for _, gt := range targets {
			eligiblePtrs = append(eligiblePtrs, fmt.Sprintf("%s@%d", gt.site.Pointer, gt.site.Line))
		}
		if len(targets) < 6 {
			t.Fatalf("expected >= 6 eligible guards, got %d: %v (ineligible=%+v)", len(targets), eligiblePtrs, ineligible)
		}

		foundNonNilPreserved := false
		foundNonPanicking := 0
		for _, ig := range ineligible {
			if ig.Site.Pointer == "a.User" && ig.Reason == "already guarded by dominating nil check" {
				foundNonNilPreserved = true
			}
			if ig.Reason == "only used in non-panicking operation" {
				foundNonPanicking++
			}
		}
		if !foundNonNilPreserved {
			t.Errorf("expected FieldAliasingNonNilPreserves second guard to be ineligible (already guarded); ineligible=%+v", ineligible)
		}
		if foundNonPanicking < 2 {
			t.Errorf("expected >= 2 non-panicking ineligible guards (promoted method value + map range), got %d; ineligible=%+v", foundNonPanicking, ineligible)
		}
	})

	t.Run("Go 1.21 loop-var semantics disqualify closure inheritance in for and range loops", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/go121loop\n\ngo 1.21\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package go121loop

type User struct{ Name string }

func RangeLoopGo121(users []*User) {
	for _, u := range users {
		if u != nil {
			go func() {
				if u == nil {
					return
				}
				_ = u.Name
			}()
		}
	}
}

func ForInitLoopGo121(users []*User) {
	for i := 0; i < len(users); i++ {
		if u := users[i]; u != nil {
			go func() {
				if u == nil {
					return
				}
				_ = u.Name
			}()
		}
	}
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(go121loop): %v", err)
		}
		// Under go 1.21, range var `u` is NOT inherited into the goroutine closure (stays eligible),
		// while block-scoped `if u := users[i]` is fresh per iteration (inherited -> ineligible).
		if len(targets) != 1 || targets[0].site.Line != 9 {
			t.Fatalf("targets = %+v, want single eligible guard at line 9", targets)
		}
		if len(ineligible) != 1 || ineligible[0].Reason != "inherited non-nil from enclosing scope" {
			t.Fatalf("ineligible = %+v, want single inherited ineligible guard", ineligible)
		}
	})

	t.Run("ignoredPathAffectsGoBuild inspects ignored directories containing Go vs non-Go files", func(t *testing.T) {
		tmp := t.TempDir()
		goSub := filepath.Join(tmp, "gen_pkg")
		binSub := filepath.Join(tmp, "bin_out")
		if err := os.MkdirAll(goSub, 0o755); err != nil {
			t.Fatalf("mkdir gen_pkg: %v", err)
		}
		if err := os.MkdirAll(binSub, 0o755); err != nil {
			t.Fatalf("mkdir bin_out: %v", err)
		}
		writeTestFile(t, filepath.Join(goSub, "extra.go"), "package gen\n")
		writeTestFile(t, filepath.Join(binSub, "app"), "binary")

		dirty, err := ignoredPathAffectsGoBuild(tmp, "gen_pkg/")
		if err != nil || !dirty {
			t.Errorf("ignoredPathAffectsGoBuild(gen_pkg/) = (%v, %v), want (true, nil)", dirty, err)
		}
		clean, err := ignoredPathAffectsGoBuild(tmp, "bin_out/")
		if err != nil || clean {
			t.Errorf("ignoredPathAffectsGoBuild(bin_out/) = (%v, %v), want (false, nil)", clean, err)
		}
	})

	t.Run("struct pointer passed to call downgrades sub-field local nil-evidence", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/subdowngrade\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package subdowngrade

import "net/http"

type Holder struct {
	Req *http.Request
}

func populate(h *Holder) { _ = h }

func SubFieldDowngraded(h *Holder) string {
	if h == nil {
		return ""
	}
	h.Req = nil
	populate(h)
	if h.Req == nil {
		return ""
	}
	return h.Req.URL.Path
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(subdowngrade): %v", err)
		}
		if len(targets) != 1 || targets[0].site.Pointer != "h" {
			t.Fatalf("targets = %+v, want only outer guard on h", targets)
		}
		if len(ineligible) != 1 || ineligible[0].Site.Pointer != "h.Req" || !strings.Contains(ineligible[0].Reason, "trusted type *net/http.Request") {
			t.Fatalf("ineligible = %+v, want h.Req trusted type *net/http.Request", ineligible)
		}
	})
}

func TestExtractDiagnosticTarget(t *testing.T) {
	tests := []struct {
		name string
		msg  string
		want string
	}{
		{name: "bare pointer", msg: `pointer "req" is used in this function`, want: "req"},
		{name: "field path", msg: `pointer path "req.User" is dereferenced`, want: "req.User"},
		{name: "percent-q string map key", msg: `pointer "m[\"k\"]" is dereferenced`, want: `m["k"]`},
		{name: "percent-q string map key with field", msg: `unguarded use of "m[\"k\"].X" (strict=true)`, want: `m["k"].X`},
		{name: "percent-q escaped inner quote", msg: `pointer "m[\"a\\\"b\"]" is dereferenced`, want: `m["a\"b"]`},
		{name: "percent-q bracket inside key", msg: `pointer "m[\"a[b\"]" is dereferenced`, want: `m["a[b"]`},
		{name: "percent-q empty string key", msg: `pointer "m[\"\"]" is dereferenced`, want: `m[""]`},
		{name: "plain quoted string map key", msg: `pointer "m["k"]" is dereferenced`, want: `m["k"]`},
		{name: "plain quoted string map key with field", msg: `pointer "m["k"].X" is dereferenced`, want: `m["k"].X`},
		{name: "plain quoted bracket inside key", msg: `pointer "m["a]b"].X" is dereferenced`, want: `m["a]b"].X`},
		{name: "plain quoted escaped inner quote", msg: `pointer "m["a\"b"]" is dereferenced`, want: `m["a\"b"]`},
		{name: "plain quoted empty string key", msg: `pointer "m[""]" is dereferenced`, want: `m[""]`},
		{name: "plain quoted multi-index path", msg: `pointer "a["k1"]["k2"].Field" is dereferenced`, want: `a["k1"]["k2"].Field`},
		{name: "raw string key", msg: "pointer \"m[`k`]\" is dereferenced", want: "m[`k`]"},
		{name: "no quotes", msg: "unguarded pointer dereference", want: ""},
		{name: "empty quotes", msg: `pointer "" is empty`, want: ""},
		{name: "unterminated quote", msg: `pointer "req`, want: ""},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := extractDiagnosticTarget(tc.msg); got != tc.want {
				t.Errorf("extractDiagnosticTarget(%q) = %q, want %q", tc.msg, got, tc.want)
			}
		})
	}
}

func TestNestedGuardAndCFGBranchMerges(t *testing.T) {
	t.Run("Finding 2: nested guard inside guard body is found, eligible, and detected", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nestedguard\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package nestedguard

import "net/http"

type Config struct{ X int }
type DB struct{}

func (db *DB) Load() *Config { return &Config{X: 1} }

func NestedInEligibleGuard(c *Config, db *DB) *Config {
	if c == nil {
		if db == nil {
			return nil
		}
		c = db.Load()
		return c
	}
	_ = c.X
	return c
}

func NestedInIneligibleOuterGuard(r *http.Request, db *DB) *Config {
	if r == nil {
		if db == nil {
			return nil
		}
		return db.Load()
	}
	_ = r.Method
	return nil
}

func NestedUsesNilOuterPrefix(r *http.Request) string {
	if r == nil {
		if r.URL == nil {
			return ""
		}
		return r.URL.Path
	}
	return r.Method
}
`)
		// Both c and db in NestedInEligibleGuard, plus db in NestedInIneligibleOuterGuard = 3 eligible.
		// Outer r (trusted) in NestedInIneligibleOuterGuard, outer r (trusted) + inner r.URL (prefix r is nil)
		// in NestedUsesNilOuterPrefix = 3 ineligible.
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(nestedguard): %v", err)
		}
		if rep.TotalGuards != 3 || rep.Detected != 3 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("nestedguard report = Total:%d Detected:%d Missed:%d Errors:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.RecallRate, rep.Results)
		}
		if rep.Ineligible != 3 {
			t.Fatalf("nestedguard Ineligible=%d, want 3; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		foundOuterNilPrefix := false
		for _, ig := range rep.IneligibleGuards {
			if ig.Site.Pointer == "r.URL" && strings.Contains(ig.Reason, "outer pointer prefix r is unguarded") {
				foundOuterNilPrefix = true
			}
		}
		if !foundOuterNilPrefix {
			t.Errorf("expected inner r.URL inside `if r == nil` to be excluded as outer prefix r unguarded; got=%+v", rep.IneligibleGuards)
		}

		// Also confirm real nilguard analyzer detects the nested `db` guards too.
		realRep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nestedguard): %v", err)
		}
		if realRep.TotalGuards != 3 || realRep.Detected != 3 || realRep.Missed != 0 || realRep.Errors != 0 {
			t.Fatalf("RunGuardDeletion(nestedguard) = Total:%d Detected:%d Missed:%d Errors:%d; results=%+v",
				realRep.TotalGuards, realRep.Detected, realRep.Missed, realRep.Errors, realRep.Results)
		}
	})

	t.Run("Finding 3: CFG branch merge preserves defaulted non-nil prefix and joined err links", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/cfgmerge\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package cfgmerge

import "errors"

type Logger struct{ Level int }
type Options struct{ Logger *Logger }
type Resource struct{ X int }

func loadA() (*Resource, error) { return &Resource{X: 1}, nil }
func loadB() (*Resource, error) { return &Resource{X: 2}, nil }
func maybeRes() *Resource       { return nil }

func EligibleDefaultedOuterPrefix(opts *Options) int {
	if opts == nil {
		opts = &Options{}
	}
	if opts.Logger == nil {
		return 0
	}
	return opts.Logger.Level
}

func IneligibleMergedErrLink(c bool) (int, error) {
	var r *Resource
	var err error
	if c {
		r, err = loadA()
	} else {
		r, err = loadB()
	}
	if err != nil {
		return 0, err
	}
	if r == nil {
		return 0, errors.New("nil")
	}
	return r.X, nil
}

func IneligibleVacuousErrLinkJoin(c bool) (int, error) {
	var r *Resource
	var err error
	if c {
		r, err = loadA()
	} else {
		r = &Resource{X: 9}
	}
	if err != nil {
		return 0, err
	}
	if r == nil {
		return 0, errors.New("nil")
	}
	return r.X, nil
}

func EligiblePartialErrLinkJoin(c bool) (int, error) {
	var r *Resource
	var err error
	if c {
		r, err = loadA()
	} else {
		r = maybeRes()
	}
	if err != nil {
		return 0, err
	}
	if r == nil {
		return 0, errors.New("nil")
	}
	return r.X, nil
}

func IneligibleBothBranchesDeref(c bool, r *Resource) int {
	if c {
		_ = r.X
	} else {
		_ = r.X
	}
	if r == nil {
		return 0
	}
	return r.X
}

func IneligibleSwitchMergedErrLink(kind int) (int, error) {
	var r *Resource
	var err error
	switch kind {
	case 1:
		r, err = loadA()
	default:
		r, err = loadB()
	}
	if err != nil {
		return 0, err
	}
	if r == nil {
		return 0, errors.New("nil")
	}
	return r.X, nil
}

func EligibleSwitchMissingDefault(kind int) (int, error) {
	var r *Resource
	var err error
	switch kind {
	case 1:
		r, err = loadA()
	}
	if err != nil {
		return 0, err
	}
	if r == nil {
		return 0, errors.New("nil")
	}
	return r.X, nil
}

func IneligibleBothBranchesExitBeforeDeadGuard(c bool, r *Resource) int {
	if c {
		return 1
	} else {
		return 2
	}
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(cfgmerge): %v", err)
		}
		// Eligible: opts.Logger in EligibleDefaultedOuterPrefix, r in EligiblePartialErrLinkJoin,
		// r in EligibleSwitchMissingDefault = 3 eligible, all 3 detected!
		if rep.TotalGuards != 3 || rep.Detected != 3 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("cfgmerge report = Total:%d Detected:%d Missed:%d Errors:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.RecallRate, rep.Results)
		}
		if rep.Ineligible != 4 {
			t.Fatalf("cfgmerge Ineligible=%d, want 4; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		var errGuarded, derefed int
		for _, ig := range rep.IneligibleGuards {
			switch {
			case strings.Contains(ig.Reason, "error-checked (T, error) call"):
				errGuarded++
			case strings.Contains(ig.Reason, "already dereferenced before guard"):
				derefed++
			}
		}
		if errGuarded != 3 || derefed != 1 {
			t.Errorf("cfgmerge ineligible breakdown: errGuarded=%d derefed=%d, want 3 and 1; got=%+v",
				errGuarded, derefed, rep.IneligibleGuards)
		}
	})
}

func TestCompositeLitPropagationAndTrustedRequestURL(t *testing.T) {
	t.Run("Finding 5: composite-literal field propagation and default-trusted (*net/http.Request).URL", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/compliturl\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package compliturl

import (
	"net/http"
	"net/url"
)

type DB struct{ Name string }

type Config struct {
	DB *DB
	M  map[string]int
}

func IneligiblePtrCompositeLitField() string {
	cfg := &Config{DB: &DB{Name: "main"}}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func IneligibleValueCompositeLitField() string {
	cfg := Config{DB: &DB{Name: "val"}}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func IneligiblePositionalCompositeLitField() string {
	cfg := &Config{&DB{Name: "pos"}, make(map[string]int)}
	if cfg.DB == nil {
		return ""
	}
	if cfg.M == nil {
		return ""
	}
	cfg.M["k"] = 1
	return cfg.DB.Name
}

func IneligibleStarAssignCompositeLitField(cfg *Config) string {
	*cfg = Config{DB: &DB{Name: "star"}}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func EligibleOmittedCompositeLitField() string {
	cfg := &Config{}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func EligibleExplicitNilCompositeLitField() string {
	cfg := &Config{DB: nil}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func IneligibleTrustedHTTPRequestURL(r *http.Request) string {
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func IneligibleHTTPRequestWithExplicitNonNilURL() string {
	r := &http.Request{URL: &url.URL{Path: "/ok"}}
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func EligibleOmittedHTTPRequestURL() string {
	r := &http.Request{}
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func EligibleNewHTTPRequestURL() string {
	r := new(http.Request)
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func EligibleExplicitNilHTTPRequestURL(r *http.Request) string {
	r.URL = nil
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func EligibleDirectMapLookupHTTPRequest(m map[string]*http.Request, k string) string {
	if m[k] == nil {
		return ""
	}
	return m[k].Method
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(compliturl): %v", err)
		}
		// Eligible:
		// EligibleOmittedCompositeLitField (cfg.DB),
		// EligibleExplicitNilCompositeLitField (cfg.DB),
		// EligibleOmittedHTTPRequestURL (r.URL),
		// EligibleNewHTTPRequestURL (r.URL),
		// EligibleExplicitNilHTTPRequestURL (r.URL),
		// EligibleDirectMapLookupHTTPRequest (m[k]) = 6 eligible!
		// Note: EligibleExplicitNilHTTPRequestURL has outer prefix `r` (*http.Request) which is trusted,
		// while newTestFlowAnalyzer does not track trusted-types so it would mask `r.URL` unless `r` is checked;
		// verify eligibility & reasons directly plus flow detection on the non-param-prefix guards.
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets(compliturl): %v", err)
		}
		if len(targets) != 6 {
			t.Fatalf("compliturl eligible len=%d, want 6; targets=%+v (ineligible=%+v)", len(targets), targets, ineligible)
		}
		if len(ineligible) != 7 {
			t.Fatalf("compliturl ineligible len=%d, want 7; got=%+v", len(ineligible), ineligible)
		}
		var reasons strings.Builder
		for _, ig := range ineligible {
			reasons.WriteString(ig.Reason + "\n")
		}
		for _, wantSub := range []string{
			"non-nil origin: address-of expression",
			"non-nil origin: make(map...) allocation",
			"trusted type (*net/http.Request).URL",
		} {
			if !strings.Contains(reasons.String(), wantSub) {
				t.Errorf("compliturl ineligible reasons missing %q:\n%s", wantSub, reasons.String())
			}
		}
		// All 5 guards whose outer prefix is guaranteed non-nil or map are detected by newTestFlowAnalyzer.
		if rep.Detected < 5 || rep.Errors != 0 {
			t.Errorf("compliturl Detected=%d Errors=%d, want >=5 and 0; results=%+v", rep.Detected, rep.Errors, rep.Results)
		}
	})
}

func TestSelectorKeyAliasingAndNoLintPreGuardDeref(t *testing.T) {
	t.Run("Finding 6: selector-chain map key handles promoted fields, aliased writes, and root writes", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/selkey\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package selkey

type User struct{ Name string }
type Meta struct{ ID string }
type Req struct{ Meta }

func PromotedSelectorKeyMatch(m map[string]*User, req *Req) string {
	if req == nil {
		return ""
	}
	if m[req.ID] == nil {
		return ""
	}
	return m[req.Meta.ID].Name
}

func AliasedFieldWriteInvalidatesKey(m map[string]*User, req, other *Req) string {
	if req == nil {
		return ""
	}
	if other == nil {
		return ""
	}
	if m[req.ID] == nil {
		return ""
	}
	other.ID = "changed"
	if m[req.ID] == nil {
		return ""
	}
	return m[req.ID].Name
}

func RootReassignInvalidatesKey(m map[string]*User, req, other Req) string {
	if m[req.ID] == nil {
		return ""
	}
	req = other
	if m[req.ID] == nil {
		return ""
	}
	return m[req.ID].Name
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(selkey): %v", err)
		}
		// Eligible:
		// PromotedSelectorKeyMatch: req, m[req.ID] (2)
		// AliasedFieldWriteInvalidatesKey: req, other, second m[req.ID] (3; first m[req.ID] ineligible due to other.ID = "changed")
		// RootReassignInvalidatesKey: second m[req.ID] (1; first m[req.ID] ineligible due to req = other)
		// Total = 6 eligible, all 6 detected!
		if rep.TotalGuards != 6 || rep.Detected != 6 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("selkey report = Total:%d Detected:%d Missed:%d Errors:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.RecallRate, rep.Results)
		}
		if rep.Ineligible != 2 {
			t.Fatalf("selkey Ineligible=%d, want 2; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 7: nolint blocks markPathDereferenced in standalone and plugin modes", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nolintpre\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package nolintpre

type User struct {
	X int
	Y int
}

func StrictNoLintBeforeGuard(p *User) int {
	_ = p.X //nolint:nilguard
	if p == nil {
		return 0
	}
	return p.Y
}

func BareNoLintBeforeGuard(p *User) int {
	_ = p.X //nolint
	if p == nil {
		return 0
	}
	return p.Y
}

func AllNoLintBeforeGuard(p *User) int {
	_ = p.X //nolint:all
	if p == nil {
		return 0
	}
	return p.Y
}

func StandaloneBlockNoLintBeforeGuard(p *User) int {
	//nolint
	{
		_ = p.X
	}
	if p == nil {
		return 0
	}
	return p.Y
}
`)
		// Standalone mode (DisableNoLint=false): only StrictNoLintBeforeGuard stays eligible;
		// bare //nolint, //nolint:all, and standalone block //nolint are NOT strict directives,
		// so p is marked dereferenced before the guard (3 ineligible).
		standaloneRep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolintpre, standalone): %v", err)
		}
		if standaloneRep.TotalGuards != 1 || standaloneRep.Detected != 1 || standaloneRep.Missed != 0 || standaloneRep.Ineligible != 3 {
			t.Fatalf("standalone report = Total:%d Detected:%d Missed:%d Ineligible:%d; results=%+v; ineligible=%+v",
				standaloneRep.TotalGuards, standaloneRep.Detected, standaloneRep.Missed, standaloneRep.Ineligible,
				standaloneRep.Results, standaloneRep.IneligibleGuards)
		}
		for _, ig := range standaloneRep.IneligibleGuards {
			if ig.Reason != "already dereferenced before guard" {
				t.Errorf("standalone ineligible reason = %q, want already dereferenced before guard", ig.Reason)
			}
		}

		// Plugin mode (DisableNoLint=true): ALL 4 directives suppress pre-guard non-nil propagation,
		// so ALL 4 guards remain eligible and are detected by real nilguard!
		pluginRep, err := RunGuardDeletion(tmp, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolintpre, plugin): %v", err)
		}
		if pluginRep.TotalGuards != 4 || pluginRep.Detected != 4 || pluginRep.Missed != 0 || pluginRep.Ineligible != 0 || pluginRep.RecallRate != 1.0 {
			t.Fatalf("plugin report = Total:%d Detected:%d Missed:%d Ineligible:%d Recall:%.2f; results=%+v; ineligible=%+v",
				pluginRep.TotalGuards, pluginRep.Detected, pluginRep.Missed, pluginRep.Ineligible, pluginRep.RecallRate,
				pluginRep.Results, pluginRep.IneligibleGuards)
		}
	})

	t.Run("unit coverage for joinPtrFacts, plugin nolint grammar, and switch break/fallthrough", func(t *testing.T) {
		errVar := types.NewVar(token.NoPos, nil, "err", types.Universe.Lookup("error").Type())
		okVar := types.NewVar(token.NoPos, nil, "ok", types.Typ[types.Bool])

		// Same nonNilOrigin vs differing nonNilOrigin.
		jSame := joinPtrFacts(ptrFacts{nonNilOrigin: "a"}, ptrFacts{nonNilOrigin: "a"})
		if jSame.nonNilOrigin != "a" {
			t.Errorf("joinPtrFacts(same origin) = %+v", jSame)
		}
		jDiff := joinPtrFacts(ptrFacts{nonNilOrigin: "a"}, ptrFacts{nonNilOrigin: "b"})
		if jDiff.nonNilOrigin != "non-nil on all branches" {
			t.Errorf("joinPtrFacts(diff origin) = %+v", jDiff)
		}
		// Specific must-fact intersections.
		if !joinPtrFacts(ptrFacts{errGuarded: true}, ptrFacts{errGuarded: true}).errGuarded {
			t.Errorf("expected errGuarded intersection")
		}
		if !joinPtrFacts(ptrFacts{errorsAsGuarded: true}, ptrFacts{errorsAsGuarded: true}).errorsAsGuarded {
			t.Errorf("expected errorsAsGuarded intersection")
		}
		if !joinPtrFacts(ptrFacts{inheritedNonNil: true}, ptrFacts{inheritedNonNil: true}).inheritedNonNil {
			t.Errorf("expected inheritedNonNil intersection")
		}
		// Vacuous link join from both sides for err, errors.AsType ok, and comma-ok.
		if joinPtrFacts(ptrFacts{nilGuarded: true}, ptrFacts{fromErrVar: errVar, localNilEvidence: true}).fromErrVar != errVar {
			t.Errorf("expected vacuous fromErrVar join from right")
		}
		if joinPtrFacts(ptrFacts{fromAsTypeOk: okVar}, ptrFacts{nilGuarded: true}).fromAsTypeOk != okVar {
			t.Errorf("expected vacuous fromAsTypeOk join from left")
		}
		if joinPtrFacts(ptrFacts{nilGuarded: true}, ptrFacts{fromAsTypeOk: okVar}).fromAsTypeOk != okVar {
			t.Errorf("expected vacuous fromAsTypeOk join from right")
		}
		if joinPtrFacts(ptrFacts{fromCommaOk: okVar, localNilEvidence: true}, ptrFacts{}).fromCommaOk != okVar {
			t.Errorf("expected vacuous fromCommaOk join from left")
		}
		if joinPtrFacts(ptrFacts{}, ptrFacts{fromCommaOk: okVar, localNilEvidence: true}).fromCommaOk != okVar {
			t.Errorf("expected vacuous fromCommaOk join from right")
		}

		// Plugin-mode nolint parser cases.
		for _, tc := range []struct {
			text string
			want bool
		}{
			{"//nolint", true},
			{"// nolint // reason", true},
			{"//nolint:all", true},
			{"//nolint:errcheck, nilguard // reason", true},
			{"//nolint:errcheck, ALL", true},
			{"/// nolint:nilguard", true},
			{"//nolint:errcheck", false},
			{"//nolintx", false},
			{"/* nolint */", false},
		} {
			if got := isPluginNoLintNilguardComment(tc.text); got != tc.want {
				t.Errorf("isPluginNoLintNilguardComment(%q) = %v, want %v", tc.text, got, tc.want)
			}
		}

		// Switch break, fallthrough, type-switch break, bool comparison, &req.ID, ctx.Req.URL, and zero-value struct decl.
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/swcases\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package swcases

import "net/http"

type Res struct{ X int }
type Inner struct{ R *Res }
type Holder struct {
	Inner
	Req *http.Request
}
type Key struct{ ID string }

func mutateStr(s *string) { _ = s }

func SwitchWithBreak(kind int, r *Res) int {
	switch kind {
	case 1:
		if r == nil {
			break
		}
		r = &Res{X: 1}
	default:
		r = &Res{X: 2}
	}
	if r == nil {
		return 0
	}
	return r.X
}

func SwitchWithFallthrough(kind int, r *Res) int {
	switch kind {
	case 1:
		fallthrough
	default:
		r = &Res{X: 2}
	}
	if r == nil {
		return 0
	}
	return r.X
}

func TypeSwitchDefaultExits(v any, r *Res) int {
	switch v.(type) {
	case int:
		r = &Res{X: 1}
	default:
		return 0
	}
	if r == nil {
		return 0
	}
	return r.X
}

func TypeSwitchWithBreak(v any, r *Res) int {
	switch x := v.(type) {
	case int:
		_ = x
		if r == nil {
			break
		}
		r = &Res{X: 1}
	default:
		r = &Res{X: 2}
	}
	if r == nil {
		return 0
	}
	return r.X
}

func TrustedDepth2RequestURL(h *Holder) string {
	if h == nil {
		return ""
	}
	if h.Req.URL == nil {
		return ""
	}
	return h.Req.URL.Path
}

func ZeroValueStructDeclAndNestedOmit() int {
	var h Holder
	if h.R == nil {
		return 0
	}
	return h.R.X
}

func CommaOkExplicitBoolCompare(m map[string]*http.Request, k string) string {
	r, ok := m[k]
	if ok == false {
		return ""
	}
	if r == nil {
		return ""
	}
	return r.Method
}

func CommaOkExplicitTrueCompare(m map[string]*http.Request, k string) string {
	if r, ok := m[k]; true == ok {
		if r == nil {
			return ""
		}
		return r.Method
	}
	return ""
}

func AddrOfSelectorKeyFieldInvalidates(m map[string]*Res, key Key) int {
	if m[key.ID] == nil {
		return 0
	}
	mutateStr(&key.ID)
	if m[key.ID] == nil {
		return 0
	}
	return m[key.ID].X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(swcases): %v", err)
		}
		// Eligible: SwitchWithBreak (r), SwitchWithFallthrough (r), TypeSwitchWithBreak (r),
		// TrustedDepth2RequestURL (h), ZeroValueStructDeclAndNestedOmit (h.R),
		// AddrOfSelectorKeyFieldInvalidates (second m[key.ID], NOT redundant because &key.ID
		// invalidated the first guard!) -> 6 eligible, 5 ineligible
		// (TypeSwitchDefaultExits r, TrustedDepth2RequestURL h.Req.URL, CommaOkExplicitBoolCompare r,
		// CommaOkExplicitTrueCompare r, AddrOfSelectorKeyFieldInvalidates first m[key.ID]).
		if len(targets) != 6 || len(ineligible) != 5 {
			t.Fatalf("swcases targets=%d ineligible=%d, want 6 and 5; targets=%+v ineligible=%+v",
				len(targets), len(ineligible), targets, ineligible)
		}

		// Direct check for matchesGuardTarget fallback when diagTarget is empty.
		gt := guardTarget{
			site:         GuardSite{Pointer: `m["k"]`},
			matchTargets: []string{`m["k"]`},
		}
		if !matchesGuardTarget(`unguarded "m["k"]" here`, "", gt) {
			t.Errorf("expected matchesGuardTarget fallback to match raw quoted candidate")
		}
		if !matchesGuardTarget(`unguarded "m[\"k\"]" here`, "", gt) {
			t.Errorf("expected matchesGuardTarget fallback to match percent-q quoted candidate")
		}
		if matchesGuardTarget(`unguarded other here`, "", gt) {
			t.Errorf("expected matchesGuardTarget fallback to reject unrelated message")
		}
	})
}
