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

func walkTestFlowStmts(
	pass *analysis.Pass,
	tf *token.File,
	noLint *fileNoLintTracker,
	cfg nilguard.Config,
	pt *pathTable,
	stmts []ast.Stmt,
	checked map[pathID]bool,
	hadGuard map[pathID]bool,
) {
	info := pass.TypesInfo
	for _, stmt := range stmts {
		switch s := stmt.(type) {
		case *ast.IfStmt:
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.Cond, checked, hadGuard)
			if gp, _, ok := matchGuardIf(info, s); ok {
				id := pt.intern(gp)
				checked[id] = true
				hadGuard[id] = true
				continue
			}
			thenChecked := maps.Clone(checked)
			if s.Body != nil {
				walkTestFlowStmts(pass, tf, noLint, cfg, pt, s.Body.List, thenChecked, hadGuard)
			}
			if s.Else != nil {
				elseChecked := maps.Clone(checked)
				if blk, ok := s.Else.(*ast.BlockStmt); ok {
					walkTestFlowStmts(pass, tf, noLint, cfg, pt, blk.List, elseChecked, hadGuard)
				}
			}
			// Branch mutations kill guarded facts across merge when the branch can fall through.
			if !blockExitsEarly(info, s.Body) {
				invalidateTestFlowMutated(info, pt, s.Body, checked)
			}
			if elseBlk, ok := s.Else.(*ast.BlockStmt); ok && !blockExitsEarly(info, elseBlk) {
				invalidateTestFlowMutated(info, pt, s.Else, checked)
			}

		case *ast.AssignStmt:
			for _, rhs := range s.Rhs {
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

		case *ast.ExprStmt:
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.X, checked, hadGuard)
			invalidateTestFlowAddrTaken(info, pt, s.X, checked)

		case *ast.ReturnStmt:
			for _, r := range s.Results {
				checkTestFlowExpr(pass, tf, noLint, cfg, pt, r, checked, hadGuard)
			}
		}
	}
}

func invalidateTestFlowMutated(info *types.Info, pt *pathTable, node ast.Node, checked map[pathID]bool) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				if gp, st := resolveGuardPath(info, l); st == pathOK {
					delete(checked, pt.intern(gp))
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if gp, st := resolveGuardPath(info, x.X); st == pathOK {
					delete(checked, pt.intern(gp))
				}
			}
		}
		return true
	})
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
	if panicking {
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
		// MapCompoundAssignGuard(m), MapIncDecGuard(m), MapFieldPathGuard(req, req.Headers).
		if len(sites) != 19 {
			t.Fatalf("FindGuards(path_map_guards) len=%d, want 19; got=%+v", len(sites), sites)
		}

		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(path_map_guards): %v", err)
		}
		if rep.TotalGuards != 19 || rep.Detected != 19 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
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

		if rep.Ineligible != 6 {
			t.Fatalf("path_map_guards Ineligible=%d, want 6; got=%+v", rep.Ineligible, rep.IneligibleGuards)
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
