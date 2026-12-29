package corpus

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"go/version"
	"maps"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/cfg"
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

type testFlowState struct {
	pass        *analysis.Pass
	file        *ast.File
	tf          *token.File
	noLint      *fileNoLintTracker
	cfg         nilguard.Config
	pt          *pathTable
	scope       *funcScopeInfo
	activeLoops map[ast.Node]bool
	breakStack  []*testFlowBreakCollector
	boolLinks   map[*types.Var]*boolGuardLink
}

type testFlowBreakCollector struct {
	checked []map[pathID]bool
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
			st := &testFlowState{
				pass:        pass,
				file:        f,
				tf:          tf,
				noLint:      noLint,
				cfg:         cfg,
				pt:          newPathTable(),
				scope:       collectFuncScopeInfo(pass.TypesInfo, f, nil, fn.Type, fn.Body, nil),
				activeLoops: make(map[ast.Node]bool),
			}
			checked := make(map[pathID]bool)
			hadGuard := make(map[pathID]bool)
			walkTestFlowStmts(st, fn.Body.List, checked, hadGuard)
		}
	}
}

func walkTestFlowFuncLits(
	st *testFlowState,
	enclosingChecked map[pathID]bool,
	node ast.Node,
	applyWrites bool,
) {
	if node == nil {
		return
	}
	info := st.pass.TypesInfo
	ast.Inspect(node, func(n ast.Node) bool {
		lit, ok := n.(*ast.FuncLit)
		if !ok || lit.Body == nil {
			return true
		}
		if !st.cfg.DisableNoLint && st.noLint.hasFunc(lit) {
			return false
		}
		childPT := newPathTable()
		childChecked := make(map[pathID]bool)
		if st.pt != nil && enclosingChecked != nil {
			for id, ok := range enclosingChecked {
				if !ok {
					continue
				}
				gp := st.pt.get(id)
				if len(gp.segs) == 0 && gp.root != nil && !isPackageScopeVar(gp.root) &&
					canInheritVarInClosure(gp.root, lit, st.activeLoops, st.scope) {
					childChecked[childPT.bareVar(gp.root)] = true
				}
			}
		}
		childState := &testFlowState{
			pass:        st.pass,
			file:        st.file,
			tf:          st.tf,
			noLint:      st.noLint,
			cfg:         st.cfg,
			pt:          childPT,
			scope:       collectFuncScopeInfo(info, st.file, lit, lit.Type, lit.Body, st.scope),
			activeLoops: make(map[ast.Node]bool),
		}
		hadGuard := make(map[pathID]bool)
		walkTestFlowStmts(childState, lit.Body.List, childChecked, hadGuard)
		if applyWrites && st.pt != nil && enclosingChecked != nil {
			ast.Inspect(lit.Body, func(inner ast.Node) bool {
				switch s := inner.(type) {
				case *ast.AssignStmt:
					for i, lhs := range s.Lhs {
						if len(s.Lhs) == len(s.Rhs) && guaranteedNonNilOrigin(info, s.Rhs[i]) != "" {
							continue
						}
						invalidateTestFlowLHS(info, st.pt, lhs, enclosingChecked)
					}
				case *ast.IncDecStmt:
					invalidateTestFlowLHS(info, st.pt, s.X, enclosingChecked)
				}
				return true
			})
		}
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

func intersectTestFlowCheckedList(list []map[pathID]bool) map[pathID]bool {
	if len(list) == 0 {
		return make(map[pathID]bool)
	}
	merged := maps.Clone(list[0])
	for _, next := range list[1:] {
		merged = intersectTestFlowChecked(merged, next)
	}
	return merged
}

func applyTestFlowCondChecked(
	info *types.Info,
	pt *pathTable,
	cond ast.Expr,
	condTrue bool,
	checked map[pathID]bool,
	boolLinks map[*types.Var]*boolGuardLink,
) {
	for _, gp := range collectCondImpliedPaths(info, cond, condTrue, true, pt, boolLinks) {
		checked[pt.intern(gp)] = true
	}
	for _, gp := range collectCondImpliedPaths(info, cond, condTrue, false, pt, boolLinks) {
		delete(checked, pt.intern(gp))
	}
	for _, ptrVar := range collectCondImpliedErrorsAsTargets(info, cond, condTrue, boolLinks) {
		checked[pt.bareVar(ptrVar)] = true
	}
}

func walkTestFlowStmts(
	st *testFlowState,
	stmts []ast.Stmt,
	checked map[pathID]bool,
	hadGuard map[pathID]bool,
) bool {
	pass, tf, noLint, cfg, pt := st.pass, st.tf, st.noLint, st.cfg, st.pt
	info := pass.TypesInfo
	exited := false
	for _, stmt := range stmts {
		switch s := stmt.(type) {
		case *ast.BlockStmt:
			if walkTestFlowStmts(st, s.List, checked, hadGuard) {
				exited = true
			}

		case *ast.IfStmt:
			if s.Init != nil {
				walkTestFlowStmts(st, []ast.Stmt{s.Init}, checked, hadGuard)
			}
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.Cond, checked, hadGuard)
			if gp, _, ok := matchGuardIf(info, s); ok {
				if s.Body != nil {
					savedLinks := st.boolLinks
					st.boolLinks = maps.Clone(savedLinks)
					thenChecked := maps.Clone(checked)
					applyTestFlowCondChecked(info, pt, s.Cond, true, thenChecked, st.boolLinks)
					walkTestFlowStmts(st, s.Body.List, thenChecked, hadGuard)
					st.boolLinks = savedLinks
				}
				id := pt.intern(gp)
				checked[id] = true
				hadGuard[id] = true
				continue
			}
			baseLinks := st.boolLinks
			thenChecked := maps.Clone(checked)
			thenLinks := maps.Clone(baseLinks)
			applyTestFlowCondChecked(info, pt, s.Cond, true, thenChecked, thenLinks)
			thenExits := false
			if s.Body != nil {
				st.boolLinks = thenLinks
				thenExits = walkTestFlowStmts(st, s.Body.List, thenChecked, hadGuard)
				thenLinks = st.boolLinks
			}
			elseChecked := maps.Clone(checked)
			elseLinks := maps.Clone(baseLinks)
			applyTestFlowCondChecked(info, pt, s.Cond, false, elseChecked, elseLinks)
			elseExits := false
			if s.Else != nil {
				st.boolLinks = elseLinks
				switch e := s.Else.(type) {
				case *ast.BlockStmt:
					elseExits = walkTestFlowStmts(st, e.List, elseChecked, hadGuard)
				case *ast.IfStmt:
					elseExits = walkTestFlowStmts(st, []ast.Stmt{e}, elseChecked, hadGuard)
				}
				elseLinks = st.boolLinks
			}
			switch {
			case thenExits && elseExits:
				st.boolLinks = baseLinks
				exited = true
			case thenExits:
				clear(checked)
				maps.Copy(checked, elseChecked)
				st.boolLinks = elseLinks
			case elseExits:
				clear(checked)
				maps.Copy(checked, thenChecked)
				st.boolLinks = thenLinks
			default:
				merged := intersectTestFlowChecked(thenChecked, elseChecked)
				clear(checked)
				maps.Copy(checked, merged)
				st.boolLinks = intersectBoolNilLinks(pt, thenLinks, elseLinks)
			}

		case *ast.AssignStmt:
			for _, rhs := range s.Rhs {
				walkTestFlowFuncLits(st, checked, rhs, true)
				checkTestFlowExpr(pass, tf, noLint, cfg, pt, rhs, checked, hadGuard)
			}
			isDirect := (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) && len(s.Lhs) == len(s.Rhs)
			rhsChecked := make([]bool, len(s.Rhs))
			var preBoolLinks map[*types.Var]*boolGuardLink
			if isDirect {
				preBoolLinks = maps.Clone(st.boolLinks)
				for i, rhs := range s.Rhs {
					if guaranteedNonNilOrigin(info, rhs) != "" {
						rhsChecked[i] = true
					} else if gp, pst := resolveGuardPath(info, rhs); pst == pathOK && checked[pt.intern(gp)] {
						rhsChecked[i] = true
					}
				}
			}
			for i, lhs := range s.Lhs {
				if idx, ok := unwrapParens(lhs).(*ast.IndexExpr); ok {
					if mp, pst := resolveGuardPath(info, idx.X); pst == pathOK && mp.isMap {
						checkTestFlowExpr(pass, tf, noLint, cfg, pt, idx.X, checked, hadGuard)
						checkTestFlowExpr(pass, tf, noLint, cfg, pt, idx.Index, checked, hadGuard)
						reportTestFlowUse(pass, tf, noLint, cfg, pt, mp, idx.Pos(), true, checked, hadGuard)
						var rhsExpr ast.Expr
						if isDirect {
							rhsExpr = s.Rhs[i]
						}
						killBoolNilLinksForAssignLHS(info, st.scope, pt, lhs, rhsExpr, st.boolLinks)
						continue
					}
				}
				checkTestFlowExpr(pass, tf, noLint, cfg, pt, lhs, checked, hadGuard)
				invalidateTestFlowLHS(info, pt, lhs, checked)
				var rhsExpr ast.Expr
				if isDirect {
					rhsExpr = s.Rhs[i]
				}
				killBoolNilLinksForAssignLHS(info, st.scope, pt, lhs, rhsExpr, st.boolLinks)
				if gp, pst := resolveGuardPath(info, lhs); pst == pathOK {
					id := pt.intern(gp)
					if isDirect && rhsChecked[i] {
						checked[id] = true
					} else {
						delete(checked, id)
					}
				}
			}
			if isDirect {
				recordBoolNilLinksForDirectAssign(info, st.scope, pt, s.Lhs, s.Rhs, preBoolLinks, &st.boolLinks)
			}

		case *ast.DeclStmt:
			if gd, ok := s.Decl.(*ast.GenDecl); ok && gd.Tok == token.VAR {
				for _, spec := range gd.Specs {
					vs, ok := spec.(*ast.ValueSpec)
					if !ok {
						continue
					}
					for _, val := range vs.Values {
						walkTestFlowFuncLits(st, checked, val, true)
						checkTestFlowExpr(pass, tf, noLint, cfg, pt, val, checked, hadGuard)
					}
					if len(vs.Names) == len(vs.Values) && len(vs.Values) > 0 {
						preBoolLinks := maps.Clone(st.boolLinks)
						lhs := make([]ast.Expr, len(vs.Names))
						for i, name := range vs.Names {
							lhs[i] = name
							if guaranteedNonNilOrigin(info, vs.Values[i]) != "" {
								if gp, pst := resolveGuardPath(info, name); pst == pathOK {
									checked[pt.intern(gp)] = true
								}
							} else if srcGP, pst := resolveGuardPath(info, vs.Values[i]); pst == pathOK && checked[pt.intern(srcGP)] {
								if dstGP, dstSt := resolveGuardPath(info, name); dstSt == pathOK {
									checked[pt.intern(dstGP)] = true
								}
							}
						}
						recordBoolNilLinksForDirectAssign(info, st.scope, pt, lhs, vs.Values, preBoolLinks, &st.boolLinks)
					}
				}
			}

		case *ast.IncDecStmt:
			if idx, ok := unwrapParens(s.X).(*ast.IndexExpr); ok {
				if mp, pst := resolveGuardPath(info, idx.X); pst == pathOK && mp.isMap {
					checkTestFlowExpr(pass, tf, noLint, cfg, pt, idx.X, checked, hadGuard)
					checkTestFlowExpr(pass, tf, noLint, cfg, pt, idx.Index, checked, hadGuard)
					reportTestFlowUse(pass, tf, noLint, cfg, pt, mp, idx.Pos(), true, checked, hadGuard)
					killBoolNilLinksForAssignLHS(info, st.scope, pt, s.X, nil, st.boolLinks)
					continue
				}
			}
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.X, checked, hadGuard)
			invalidateTestFlowLHS(info, pt, s.X, checked)
			killBoolNilLinksForAssignLHS(info, st.scope, pt, s.X, nil, st.boolLinks)

		case *ast.ExprStmt:
			walkTestFlowFuncLits(st, checked, s.X, true)
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.X, checked, hadGuard)
			invalidateTestFlowAddrTaken(info, pt, s.X, checked, st.boolLinks)
			invalidateTestFlowContainerMutation(info, pt, s.X, checked, st.boolLinks)
			if isTerminatingCall(info, s.X) {
				exited = true
			}

		case *ast.GoStmt:
			walkTestFlowFuncLits(st, checked, s.Call, true)
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.Call, checked, hadGuard)

		case *ast.DeferStmt:
			walkTestFlowFuncLits(st, checked, s.Call, false)
			checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.Call, checked, hadGuard)

		case *ast.ReturnStmt:
			for _, r := range s.Results {
				walkTestFlowFuncLits(st, checked, r, false)
				checkTestFlowExpr(pass, tf, noLint, cfg, pt, r, checked, hadGuard)
			}
			exited = true

		case *ast.BranchStmt:
			if s.Tok == token.BREAK && len(st.breakStack) > 0 {
				top := st.breakStack[len(st.breakStack)-1]
				if top != nil {
					top.checked = append(top.checked, maps.Clone(checked))
				}
			}
			if s.Tok == token.BREAK || s.Tok == token.CONTINUE || s.Tok == token.GOTO {
				exited = true
			}

		case *ast.SwitchStmt:
			if s.Init != nil {
				walkTestFlowStmts(st, []ast.Stmt{s.Init}, checked, hadGuard)
			}
			if s.Tag != nil {
				checkTestFlowExpr(pass, tf, noLint, cfg, pt, s.Tag, checked, hadGuard)
			}
			if s.Body != nil {
				col := &testFlowBreakCollector{}
				st.breakStack = append(st.breakStack, col)
				remaining := maps.Clone(checked)
				caseEntries := make(map[int]map[pathID]bool, len(s.Body.List))
				for idx, item := range s.Body.List {
					cc, ok := item.(*ast.CaseClause)
					if !ok || len(cc.List) == 0 {
						continue
					}
					var matchEdges []map[pathID]bool
					for _, expr := range cc.List {
						walkTestFlowFuncLits(st, remaining, expr, true)
						checkTestFlowExpr(pass, tf, noLint, cfg, pt, expr, remaining, hadGuard)
						matchChecked := maps.Clone(remaining)
						cond := switchCaseCondExpr(s.Tag, expr)
						applyTestFlowCondChecked(info, pt, cond, true, matchChecked, st.boolLinks)
						matchEdges = append(matchEdges, matchChecked)
						applyTestFlowCondChecked(info, pt, cond, false, remaining, st.boolLinks)
					}
					caseEntries[idx] = intersectTestFlowCheckedList(matchEdges)
				}
				var surviving []map[pathID]bool
				hasDefault := false
				for idx, item := range s.Body.List {
					cc, ok := item.(*ast.CaseClause)
					if !ok {
						continue
					}
					var caseChecked map[pathID]bool
					if len(cc.List) == 0 {
						hasDefault = true
						caseChecked = maps.Clone(remaining)
					} else {
						caseChecked = maps.Clone(caseEntries[idx])
					}
					if !walkTestFlowStmts(st, cc.Body, caseChecked, hadGuard) {
						surviving = append(surviving, caseChecked)
					}
				}
				st.breakStack = st.breakStack[:len(st.breakStack)-1]
				surviving = append(surviving, col.checked...)
				if !hasDefault {
					surviving = append(surviving, remaining)
				}
				if len(surviving) == 0 {
					exited = true
				} else {
					merged := intersectTestFlowCheckedList(surviving)
					clear(checked)
					maps.Copy(checked, merged)
				}
			}

		case *ast.SelectStmt:
			if s.Body != nil {
				col := &testFlowBreakCollector{}
				st.breakStack = append(st.breakStack, col)
				var surviving []map[pathID]bool
				for _, item := range s.Body.List {
					cc, ok := item.(*ast.CommClause)
					if !ok {
						continue
					}
					commChecked := maps.Clone(checked)
					if cc.Comm != nil {
						walkTestFlowStmts(st, []ast.Stmt{cc.Comm}, commChecked, hadGuard)
					}
					if !walkTestFlowStmts(st, cc.Body, commChecked, hadGuard) {
						surviving = append(surviving, commChecked)
					}
				}
				st.breakStack = st.breakStack[:len(st.breakStack)-1]
				surviving = append(surviving, col.checked...)
				if len(surviving) == 0 {
					exited = true
				} else {
					merged := intersectTestFlowCheckedList(surviving)
					clear(checked)
					maps.Copy(checked, merged)
				}
			}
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

func invalidateTestFlowAddrTaken(
	info *types.Info,
	pt *pathTable,
	expr ast.Expr,
	checked map[pathID]bool,
	boolLinks map[*types.Var]*boolGuardLink,
) {
	ast.Inspect(expr, func(n ast.Node) bool {
		if u, ok := n.(*ast.UnaryExpr); ok && u.Op == token.AND {
			if gp, st := resolveGuardPath(info, u.X); st == pathOK {
				delete(checked, pt.intern(gp))
			}
			if gp, st := decomposePath(info, u.X); st == pathOK {
				killBoolNilLinksForAddrPath(pt, gp, boolLinks)
			}
		}
		return true
	})
}

func invalidateTestFlowContainerMutation(
	info *types.Info,
	pt *pathTable,
	expr ast.Expr,
	checked map[pathID]bool,
	boolLinks map[*types.Var]*boolGuardLink,
) {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return
	}
	for id := range checked {
		if mapMutationCallMayInvalidateTarget(info, call, pt.get(id)) {
			delete(checked, id)
		}
	}
	killBoolNilLinksForContainerMutation(info, pt, call, boolLinks)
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
	checkTestFlowExprWithCalled(pass, tf, noLint, cfg, pt, expr, checked, hadGuard, make(map[*ast.SelectorExpr]bool))
}

func checkTestFlowExprWithCalled(
	pass *analysis.Pass,
	tf *token.File,
	noLint *fileNoLintTracker,
	cfg nilguard.Config,
	pt *pathTable,
	expr ast.Expr,
	checked map[pathID]bool,
	hadGuard map[pathID]bool,
	calledSels map[*ast.SelectorExpr]bool,
) {
	if expr == nil {
		return
	}
	info := pass.TypesInfo
	ast.Inspect(expr, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				checkTestFlowExprWithCalled(pass, tf, noLint, cfg, pt, x.X, checked, hadGuard, calledSels)
				yChecked := maps.Clone(checked)
				applyTestFlowCondChecked(info, pt, x.X, x.Op == token.LAND, yChecked, nil)
				checkTestFlowExprWithCalled(pass, tf, noLint, cfg, pt, x.Y, yChecked, hadGuard, calledSels)
				merged := intersectTestFlowChecked(checked, yChecked)
				clear(checked)
				maps.Copy(checked, merged)
				return false
			}
		case *ast.CallExpr:
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				calledSels[sel] = true
			}
			checkTestFlowExprWithCalled(pass, tf, noLint, cfg, pt, x.Fun, checked, hadGuard, calledSels)
			for _, arg := range x.Args {
				checkTestFlowExprWithCalled(pass, tf, noLint, cfg, pt, arg, checked, hadGuard, calledSels)
				if !isErrorsAsTargetAddr(info, x, arg) {
					invalidateTestFlowAddrTaken(info, pt, arg, checked, nil)
				}
			}
			return false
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
func decodeErr(b []byte, dst **User) error {
	_ = b
	_ = dst
	return nil
}

func AddrTakenBeforeUse(u *User) string {
	if u == nil {
		return ""
	}
	decode(&u)
	return u.Name
}

func AddrTakenInShortCircuitAndBeforeUse(b []byte, u *User) string {
	if u == nil {
		return ""
	}
	if len(b) > 0 && decodeErr(b, &u) != nil {
		return ""
	}
	return u.Name
}

func AddrTakenInShortCircuitOrBeforeUse(ready bool, b []byte, u *User) string {
	if u == nil {
		return ""
	}
	if ready || decodeErr(b, &u) != nil {
		_ = ready
	}
	return u.Name
}

func ShortCircuitAndCleanControl(u *User) string {
	if u == nil {
		return ""
	}
	if u != nil && u.Name != "" {
		return ""
	}
	return u.Other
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
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("baselinereported report = %+v, want Total=2 Detected=2 Missed=0 BaselineConflicts=0 Errors=0 Recall=1.0", rep)
		}
		if rep.Ineligible != 5 {
			t.Fatalf("baselinereported Ineligible = %d, want 5; got=%+v", rep.Ineligible, rep.IneligibleGuards)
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
	t.Run("buildPackagesEnv strips polluted Go env vars and enforces hermetic offline settings", func(t *testing.T) {
		base := []string{
			"PATH=/usr/bin:/bin",
			"HOME=/tmp/home",
			"GOFLAGS=-mod=mod -tags=integration",
			"GOWORK=/tmp/custom.work",
			"GOPROXY=https://proxy.golang.org,direct",
			"GOSUMDB=sum.golang.org",
			"GO111MODULE=off",
			"GOPACKAGESDRIVER=/tmp/evil-driver",
			"GOENV=/tmp/custom-goenv",
			"GOTOOLCHAIN=auto",
			"GOPRIVATE=corp.example.com",
			"GONOPROXY=corp.example.com",
			"GONOSUMDB=corp.example.com",
			"GOOS=windows",
			"GOARCH=386",
			"CGO_ENABLED=1",
			"GOEXPERIMENT=rangefunc",
			"GOAMD64=v3",
			"GOARM=6",
			"GOARM64=v9.0",
			"GO386=softfloat",
			"GOMIPS=softfloat",
			"GOMIPS64=softfloat",
			"GOPPC64=power10",
			"GORISCV64=rva22u64",
			"GOWASM=satconv",
			"GOCACHEPROG=/tmp/evil-cacheprog",
			"GOFIPS140=v1.0.0",
		}

		withMod := buildPackagesEnv(base, true)
		wantWithMod := []string{
			"PATH=/usr/bin:/bin",
			"HOME=/tmp/home",
			"GOPROXY=off",
			"GOSUMDB=off",
			"GOFLAGS=-mod=readonly",
			"GOWORK=off",
			"GOPACKAGESDRIVER=off",
			"GOENV=off",
			"GOTOOLCHAIN=local",
			"GOPRIVATE=",
			"GONOPROXY=",
			"GONOSUMDB=",
			"GOOS=" + runtime.GOOS,
			"GOARCH=" + runtime.GOARCH,
			"CGO_ENABLED=0",
			"GOEXPERIMENT=",
			"GOAMD64=",
			"GOARM=",
			"GOARM64=",
			"GO386=",
			"GOMIPS=",
			"GOMIPS64=",
			"GOPPC64=",
			"GORISCV64=",
			"GOWASM=",
			"GOCACHEPROG=",
			"GOFIPS140=",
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
		t.Setenv("GOPACKAGESDRIVER", "/nonexistent/driver")
		t.Setenv("GOENV", "/nonexistent/goenv")
		t.Setenv("GOTOOLCHAIN", "auto")
		t.Setenv("GOPRIVATE", "corp.example.com")
		t.Setenv("GONOPROXY", "corp.example.com")
		t.Setenv("GONOSUMDB", "corp.example.com")
		t.Setenv("GOOS", "windows")
		t.Setenv("GOARCH", "386")
		t.Setenv("CGO_ENABLED", "1")
		t.Setenv("GOEXPERIMENT", "rangefunc")
		t.Setenv("GOAMD64", "v3")
		t.Setenv("GOARM", "6")
		t.Setenv("GOARM64", "v9.0")
		t.Setenv("GO386", "softfloat")
		t.Setenv("GOMIPS", "softfloat")
		t.Setenv("GOMIPS64", "softfloat")
		t.Setenv("GOPPC64", "power10")
		t.Setenv("GORISCV64", "rva22u64")
		t.Setenv("GOWASM", "satconv")
		t.Setenv("GOCACHEPROG", "/nonexistent/cacheprog")
		t.Setenv("GOFIPS140", "v1.0.0")

		env := packagesEnv(true)
		wantVals := map[string]string{
			"GOFLAGS":          "-mod=readonly",
			"GOWORK":           "off",
			"GOPROXY":          "off",
			"GOSUMDB":          "off",
			"GOPACKAGESDRIVER": "off",
			"GOENV":            "off",
			"GOTOOLCHAIN":      "local",
			"GOPRIVATE":        "",
			"GONOPROXY":        "",
			"GONOSUMDB":        "",
			"GOOS":             runtime.GOOS,
			"GOARCH":           runtime.GOARCH,
			"CGO_ENABLED":      "0",
			"GOEXPERIMENT":     "",
			"GOAMD64":          "",
			"GOARM":            "",
			"GOARM64":          "",
			"GO386":            "",
			"GOMIPS":           "",
			"GOMIPS64":         "",
			"GOPPC64":          "",
			"GORISCV64":        "",
			"GOWASM":           "",
			"GOCACHEPROG":      "",
			"GOFIPS140":        "",
		}
		gotVals := make(map[string][]string)
		for _, kv := range env {
			k, v, ok := strings.Cut(kv, "=")
			if !ok {
				continue
			}
			if _, tracked := wantVals[k]; tracked {
				gotVals[k] = append(gotVals[k], v)
			}
		}
		for k, want := range wantVals {
			if !slices.Equal(gotVals[k], []string{want}) {
				t.Errorf("%s entries = %v, want [%q]", k, gotVals[k], want)
			}
		}

		// Verify AnalyzeDir still loads cleanly despite polluted ambient Go env vars.
		rep, err := AnalyzeDir(filepath.Join("testdata", "clean"), nilguard.DefaultConfig())
		if err != nil {
			t.Fatalf("AnalyzeDir(clean) failed with polluted Go env vars: %v", err)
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
		// Eligible: SwitchWithBreak (r), TypeSwitchWithBreak (r),
		// TrustedDepth2RequestURL (h), ZeroValueStructDeclAndNestedOmit (h.R),
		// AddrOfSelectorKeyFieldInvalidates (second m[key.ID], NOT redundant because &key.ID
		// invalidated the first guard!) -> 5 eligible, 6 ineligible
		// (SwitchWithFallthrough r via joined fallthrough -> non-nil origin,
		// TypeSwitchDefaultExits r, TrustedDepth2RequestURL h.Req.URL, CommaOkExplicitBoolCompare r,
		// CommaOkExplicitTrueCompare r, AddrOfSelectorKeyFieldInvalidates first m[key.ID]).
		if len(targets) != 5 || len(ineligible) != 6 {
			t.Fatalf("swcases targets=%d ineligible=%d, want 5 and 6; targets=%+v ineligible=%+v",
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

func TestOuterPrefixMaskingCompoundAssignAndMapWritePrefix(t *testing.T) {
	t.Run("Finding 2: unguarded outer prefix masks guard only when no unmasked post-guard use remains", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/prefixmask\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package prefixmask

type DB struct{ Host string }

func (d *DB) Ping()  {}
func (d *DB) Close() {}

type Svc struct {
	db *DB
}

func EligibleTwoUsesUnmasksSecond(s *Svc) {
	if s.db == nil {
		return
	}
	s.db.Ping()
	s.db.Close()
}

func IneligibleSingleUseMasked(s *Svc) {
	if s.db == nil {
		return
	}
	s.db.Ping()
}

func IneligibleConditionalFirstUseStaysMasked(s *Svc, flag bool) {
	if s.db == nil {
		return
	}
	if flag {
		s.db.Ping()
	}
	s.db.Close()
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(prefixmask): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("prefixmask report = Total:%d Detected:%d Missed:%d Errors:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.RecallRate, rep.Results)
		}
		if rep.Ineligible != 2 {
			t.Fatalf("prefixmask Ineligible=%d, want 2; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if !strings.Contains(ig.Reason, "outer pointer prefix s is unguarded") {
				t.Errorf("unexpected ineligible reason: %+v", ig)
			}
		}
	})

	t.Run("Finding 3: compound assignments invalidate index vars and selector keys", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/compoundkey\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package compoundkey

type User struct{ Name string }
type KeyReq struct{ ID string }

func CompoundIndexVarInvalidates(items []*User, i int) string {
	if items[i] == nil {
		return ""
	}
	i += 1
	if items[i] == nil {
		return ""
	}
	return items[i].Name
}

func CompoundSelectorKeyInvalidates(m map[string]*User, req KeyReq) string {
	if m[req.ID] == nil {
		return ""
	}
	req.ID += "x"
	if m[req.ID] == nil {
		return ""
	}
	return m[req.ID].Name
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(compoundkey): %v", err)
		}
		// Both first guards are invalidated before deref (ineligible: reassigned before dereference);
		// both second guards stay eligible and are detected.
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Missed != 0 || rep.Errors != 0 || rep.Ineligible != 2 {
			t.Fatalf("compoundkey report = Total:%d Detected:%d Missed:%d Errors:%d Ineligible:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "reassigned before dereference" {
				t.Errorf("compoundkey ineligible reason = %q, want reassigned before dereference", ig.Reason)
			}
		}
	})

	t.Run("Finding 4: map writes record outer prefix dereferences on AssignStmt and IncDecStmt", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/mapwritepref\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package mapwritepref

type DB struct{}

func (d *DB) Ping() {}

type Svc struct {
	Name  string
	cache map[string]string
	n     map[string]int
	db    *DB
}

func IneligibleMapAssignDerefsPrefix(s *Svc, k, v string) string {
	s.cache[k] = v
	if s == nil {
		return ""
	}
	return s.Name
}

func IneligibleMapIncDecDerefsPrefix(s *Svc, k string) string {
	s.n[k]++
	if s == nil {
		return ""
	}
	return s.Name
}

func EligibleSubFieldGuardAfterMapWrite(s *Svc, k, v string) {
	s.cache[k] = v
	if s.db == nil {
		return
	}
	s.db.Ping()
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(mapwritepref): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.Errors != 0 || rep.Ineligible != 2 {
			t.Fatalf("mapwritepref report = Total:%d Detected:%d Missed:%d Errors:%d Ineligible:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "already dereferenced before guard" {
				t.Errorf("mapwritepref ineligible reason = %q, want already dereferenced before guard", ig.Reason)
			}
		}
	})
}

func TestAccumulatedDepthRebaseClosureLinksAndFlowRefinements(t *testing.T) {
	t.Run("Finding 5: accumulatedDepth tracks copy chains and caps at depth 3", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/accumdepth\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package accumdepth

type Owner struct{ Name string }
type Addr struct{ Owner *Owner }
type Profile struct{ Addr *Addr }
type User struct{ Profile *Profile }
type Req struct{ User *User }

type Node struct {
	Next *Node
	Val  int
}

func CopyExceedsDepth3(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User.Profile
	if u == nil {
		return ""
	}
	if u.Addr == nil {
		return ""
	}
	if u.Addr.Owner == nil {
		return ""
	}
	return u.Addr.Owner.Name
}

func SequentialNextChainExceedsDepth3(n *Node) int {
	if n == nil {
		return 0
	}
	n = n.Next
	if n == nil {
		return 0
	}
	n = n.Next
	if n == nil {
		return 0
	}
	n = n.Next
	if n == nil {
		return 0
	}
	if n.Next == nil {
		return 0
	}
	return n.Next.Val
}

func BareLocalFromDeepPathStaysEligible(req *Req) string {
	if req == nil || req.User == nil || req.User.Profile == nil || req.User.Profile.Addr == nil {
		return ""
	}
	owner := req.User.Profile.Addr.Owner
	if owner == nil {
		return ""
	}
	return owner.Name
}

func BranchMinDepthStaysInScope(flag bool, req *Req, fresh *Profile) string {
	if req == nil || req.User == nil {
		return ""
	}
	var u *Profile
	if flag {
		u = req.User.Profile
	} else {
		u = fresh
	}
	if u == nil {
		return ""
	}
	if u.Addr == nil {
		return ""
	}
	if u.Addr.Owner == nil {
		return ""
	}
	return u.Addr.Owner.Name
}
`)
		targets, _, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(accumdepth): %v", err)
		}
		// Per [R-PATH], copying into a bare local resets path depth to 0 (provenance
		// exportedDepth is separate from path depth and Gate 4 runs in -strict mode):
		// - CopyExceedsDepth3: u.Addr.Owner has path depth 2 <= 3 -> eligible.
		// - SequentialNextChainExceedsDepth3: n.Next has path depth 1 <= 3 -> eligible.
		// - BareLocalFromDeepPathStaysEligible: bare local `owner` has path depth 0 -> eligible.
		// - BranchMinDepthStaysInScope: u.Addr.Owner has path depth 2 <= 3 -> eligible.
		if unsupported["path-too-deep"] != 0 {
			t.Fatalf("accumdepth unsupported = %v, want path-too-deep=0", unsupported)
		}
		foundOwnerCount := 0
		foundBareOwner := false
		foundNext := false
		for _, gt := range targets {
			if gt.site.Pointer == "u.Addr.Owner" {
				foundOwnerCount++
			}
			if gt.site.Pointer == "owner" {
				foundBareOwner = true
			}
			if gt.site.Pointer == "n.Next" {
				foundNext = true
			}
		}
		if foundOwnerCount != 2 {
			t.Errorf("expected both u.Addr.Owner guards eligible (path depth 2 <= 3), got %d; targets=%+v", foundOwnerCount, targets)
		}
		if !foundNext {
			t.Errorf("expected SequentialNextChainExceedsDepth3 n.Next (path depth 1 <= 3) eligible; targets=%+v", targets)
		}
		if !foundBareOwner {
			t.Errorf("expected BareLocalFromDeepPathStaysEligible bare local `owner` to remain eligible; targets=%+v", targets)
		}

		// Verify bare local copied from depth-4 path is detected end-to-end.
		flowRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(accumdepth): %v", err)
		}
		detectedBareOwner := false
		for _, res := range flowRep.Results {
			if res.Site.Pointer == "owner" && res.Detected {
				detectedBareOwner = true
			}
		}
		if !detectedBareOwner {
			t.Errorf("expected BareLocalFromDeepPathStaysEligible `owner` guard to be detected; results=%+v", flowRep.Results)
		}
	})

	t.Run("Finding 6: struct/pointer copy rebases sub-path facts and closures inherit companion links", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/copyclosure\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package copyclosure

import "net/http"

type DB struct{ Name string }
type Config struct{ DB *DB }
type Res struct{ Name string }

func fetch() (*Res, error) { return &Res{Name: "ok"}, nil }

func IneligibleStructDerefCopyRebase(in *Config) string {
	if in == nil || in.DB == nil {
		return ""
	}
	cfg := *in
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func EligibleRebasedLocalNilEvidence() string {
	r := &http.Request{}
	r2 := r
	if r2.URL == nil {
		return ""
	}
	return r2.URL.Path
}

func IneligibleClosureInheritedErrLink() {
	res, err := fetch()
	defer func() {
		if err == nil {
			if res == nil {
				return
			}
			_ = res.Name
		}
	}()
}

func EligibleClosureMutatedErrCompanion() {
	res, err := fetch()
	defer func() {
		if err == nil {
			if res == nil {
				return
			}
			_ = res.Name
		}
	}()
	err = nil
}

func IneligibleClosureInheritedCommaOk(m map[string]*http.Request, k string) string {
	r, ok := m[k]
	fn := func() string {
		if ok {
			if r == nil {
				return ""
			}
			return r.Method
		}
		return ""
	}
	return fn()
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(copyclosure): %v", err)
		}
		// Eligible: r2.URL in EligibleRebasedLocalNilEvidence, res in EligibleClosureMutatedErrCompanion = 2.
		// Ineligible: cfg.DB (rebased nilGuarded), res (inherited err link), r (inherited comma-ok -> trusted) = 3.
		if len(targets) != 2 || len(ineligible) != 3 {
			t.Fatalf("copyclosure targets=%d ineligible=%d, want 2 and 3; targets=%+v; ineligible=%+v",
				len(targets), len(ineligible), targets, ineligible)
		}
		var reasons strings.Builder
		for _, ig := range ineligible {
			reasons.WriteString(ig.Reason + "\n")
		}
		for _, wantSub := range []string{
			"already guarded by dominating nil check",
			"error-checked (T, error) call",
			"trusted type *net/http.Request",
		} {
			if !strings.Contains(reasons.String(), wantSub) {
				t.Errorf("copyclosure ineligible reasons missing %q:\n%s", wantSub, reasons.String())
			}
		}
	})

	t.Run("Finding 7: non-goto labels, switch condition cases, and distinct constant indices/keys", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/flowrefine\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package flowrefine

type User struct{ Name string }

func fetch() (*User, error) { return &User{Name: "a"}, nil }

func IneligibleNonGotoLabelPreservesFact(u *User, xs []int) string {
	if u == nil {
		return ""
	}
outer:
	for _, x := range xs {
		if x < 0 {
			break outer
		}
		if u == nil {
			return ""
		}
		return u.Name
	}
	return u.Name
}

func IneligibleTaglessSwitchErrGuard() (string, error) {
	res, err := fetch()
	switch {
	case err != nil:
		return "", err
	}
	if res == nil {
		return "", nil
	}
	return res.Name, nil
}

func IneligibleTaglessSwitchDefaultErrGuard() (string, error) {
	res, err := fetch()
	switch {
	case err != nil:
		return "", err
	default:
		if res == nil {
			return "", nil
		}
		return res.Name, nil
	}
}

func IneligibleTaggedSwitchNilCase(u *User) string {
	switch u {
	case nil:
		return ""
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleDistinctConstSliceIndex(items []*User) string {
	if items[1] == nil {
		return ""
	}
	items[0] = nil
	if items[1] == nil {
		return ""
	}
	return items[1].Name
}

func IneligibleDistinctConstMapDelete(m map[string]*User) string {
	if m["b"] == nil {
		return ""
	}
	delete(m, "a")
	if m["b"] == nil {
		return ""
	}
	return m["b"].Name
}

func EligibleClearMapInvalidatesConstKey(m map[string]*User) string {
	if m["b"] == nil {
		return ""
	}
	clear(m)
	if m["b"] == nil {
		return ""
	}
	return m["b"].Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(flowrefine): %v", err)
		}
		// Ineligible guards at lines 16, 30, 42, 54, 65, 76 cover non-goto label
		// preservation, tagless/tagged switch err/nil guards, and distinct constant
		// slice-index / map-delete preservation. In IneligibleDistinctConstSliceIndex
		// and IneligibleDistinctConstMapDelete, the first guard is redundant before
		// the second, and the second is already guarded by the dominating first check.
		// EligibleClearMapInvalidatesConstKey keeps the second guard at line 87 eligible.
		ineligibleByLine := make(map[int]IneligibleGuard)
		for _, ig := range ineligible {
			ineligibleByLine[ig.Site.Line] = ig
		}
		for _, wantLine := range []int{16, 30, 42, 54, 65, 76} {
			if _, ok := ineligibleByLine[wantLine]; !ok {
				t.Errorf("expected guard at line %d to be ineligible; targets=%+v; ineligible=%+v", wantLine, targets, ineligible)
			}
		}
		foundClearSecond := false
		for _, gt := range targets {
			if gt.site.Line == 87 && gt.site.Pointer == `m["b"]` {
				foundClearSecond = true
			}
		}
		if !foundClearSecond {
			t.Errorf("expected EligibleClearMapInvalidatesConstKey second guard at line 87 to remain eligible; targets=%+v", targets)
		}
	})
}

func TestBaselineConflictAndFastRetypecheck(t *testing.T) {
	t.Run("Finding 8: faulty analyzer reporting cleanly guarded use records BaselineConflict instead of shrinking denominator", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/baselineconflict\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package baselineconflict

type User struct{ Name string }

func decode(dst **User) { _ = dst }

func CleanlyGuarded(u *User) string {
	if u == nil {
		return ""
	}
	return u.Name
}

func InvalidatedBeforeUse(u *User) string {
	if u == nil {
		return ""
	}
	decode(&u)
	return u.Name
}
`)
		// Faulty analyzer unconditionally reports every SelectorExpr dereference,
		// even when properly guarded.
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_nilguard",
				Doc:  "reports every selector deref regardless of guards",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							sel, ok := n.(*ast.SelectorExpr)
							if !ok {
								return true
							}
							if id, ok := sel.X.(*ast.Ident); ok {
								pass.Report(analysis.Diagnostic{
									Pos:      sel.Pos(),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  fmt.Sprintf("pointer %q is unguarded", id.Name),
								})
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(faulty): %v", err)
		}
		// InvalidatedBeforeUse has decode(&u) -> expected baseline finding -> Ineligible ("already reported in baseline").
		// CleanlyGuarded has NO post-guard invalidation -> stays in TotalGuards with BaselineConflict=true!
		if rep.TotalGuards != 1 || rep.BaselineConflicts != 1 || rep.Ineligible != 1 || rep.Detected != 0 || rep.Missed != 1 || rep.RecallRate != 0 {
			t.Fatalf("faulty report = Total:%d BaselineConflicts:%d Ineligible:%d Detected:%d Missed:%d Recall:%.2f; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.BaselineConflicts, rep.Ineligible, rep.Detected, rep.Missed, rep.RecallRate, rep.Results, rep.IneligibleGuards)
		}
		if !rep.Results[0].BaselineConflict {
			t.Errorf("expected Results[0].BaselineConflict = true, got false")
		}
		if rep.IneligibleGuards[0].Reason != "already reported in baseline" {
			t.Errorf("IneligibleGuards[0].Reason = %q, want already reported in baseline", rep.IneligibleGuards[0].Reason)
		}
	})

	t.Run("Finding 11: in-memory retypecheck handles syntax/type errors and falls back when target or import missing", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/fastrecheck\n\ngo 1.25\n")
		fileA := filepath.Join(tmp, "a.go")
		fileB := filepath.Join(tmp, "b.go")
		writeTestFile(t, fileA, `package fastrecheck

import "fmt"

type User struct{ Name string }

func Greet(u *User) string {
	if u == nil {
		return ""
	}
	return fmt.Sprint(u.Name)
}
`)
		writeTestFile(t, fileB, `package fastrecheck

func Helper() string { return "ok" }
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil || len(targets) != 1 || targets[0].basePkg == nil {
			t.Fatalf("findGuardTargets(fastrecheck) targets=%+v err=%v", targets, err)
		}
		basePkg := targets[0].basePkg

		// Syntax error in mutated bytes returns parse error (not fallback).
		if _, err := retypecheckMutatedPackage(basePkg, targets[0].absFile, []byte("package fastrecheck\nfunc ("), nil); err == nil || !strings.Contains(err.Error(), "parse") {
			t.Errorf("retypecheckMutatedPackage(syntax err) = %v, want parse error", err)
		}

		// Type error in mutated bytes returns type-check error (not fallback).
		if _, err := retypecheckMutatedPackage(basePkg, targets[0].absFile, []byte("package fastrecheck\nfunc Bad() { _ = missingSym }\n"), nil); err == nil || !strings.Contains(err.Error(), "type-check") {
			t.Errorf("retypecheckMutatedPackage(type err) = %v, want type-check error", err)
		}

		// Missing target file triggers clean fallback sentinel.
		if _, err := retypecheckMutatedPackage(basePkg, filepath.Join(tmp, "other.go"), []byte("package fastrecheck\n"), nil); err != errFallbackPackagesLoad {
			t.Errorf("retypecheckMutatedPackage(missing target) = %v, want errFallbackPackagesLoad", err)
		}

		// Missing import in basePkg.Imports triggers clean fallback sentinel.
		if _, err := retypecheckMutatedPackage(basePkg, targets[0].absFile, []byte("package fastrecheck\nimport \"strings\"\nfunc F() string { return strings.ToUpper(\"a\") }\n"), nil); err != errFallbackPackagesLoad {
			t.Errorf("retypecheckMutatedPackage(missing import) = %v, want errFallbackPackagesLoad", err)
		}
	})
}

func TestLoopSwitchGuardsAndInterveningPrefixDerefs(t *testing.T) {
	t.Run("Finding 1: for-loop and switch conditions act as independent guards", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/loopswitch\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package loopswitch

type Node struct {
	Val  int
	Next *Node
}

type Point struct {
	X int
}

func IneligibleForCondGuardsBody(n *Node) int {
	if n == nil {
		return 0
	}
	total := 0
	for n != nil {
		total += n.Val
		n = n.Next
	}
	return total
}

func IneligibleForCompoundCondGuardsBody(n *Node) int {
	if n == nil {
		return 0
	}
	total := 0
	for n != nil && n.Val > 0 {
		total += n.Val
		n = n.Next
	}
	return total
}

func IneligibleTaglessSwitchCaseGuard(p *Point) int {
	if p == nil {
		return 0
	}
	switch {
	case p != nil:
		return p.X
	}
	return 0
}

func IneligibleTaggedSwitchNilCaseDefault(p *Point) int {
	if p == nil {
		return 0
	}
	switch p {
	case nil:
		return 0
	default:
		return p.X
	}
}

func IneligibleTaggedSwitchNilCaseProtectsAfter(p *Point) int {
	if p == nil {
		return 0
	}
	switch p {
	case nil:
		return 0
	}
	return p.X
}

func IneligibleMultiCaseAndCaseExprProtected(p, other *Point) int {
	if p == nil {
		return 0
	}
	switch p {
	case nil, other:
		return 0
	default:
		return p.X
	}
}

func IneligibleTaglessCaseExprProtectedByPriorCase(p *Point) int {
	if p == nil {
		return 0
	}
	switch {
	case p == nil:
		return 0
	case p.X > 0:
		return 1
	}
	return 0
}

func EligibleForLoopWithoutNilCond(n *Node) int {
	if n == nil {
		return 0
	}
	total := 0
	for i := 0; i < 3; i++ {
		total += n.Val
	}
	return total
}

func EligibleTaggedSwitchFallthroughToDefault(p *Point) int {
	if p == nil {
		return 0
	}
	switch p {
	case nil:
		fallthrough
	default:
		return p.X
	}
}

func EligibleTaglessSwitchUnrelatedCase(p *Point, flag bool) int {
	if p == nil {
		return 0
	}
	switch {
	case flag:
		return p.X
	}
	return 0
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(loopswitch): %v", err)
		}
		if len(targets) != 3 {
			t.Fatalf("loopswitch eligible len=%d, want 3; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		if len(ineligible) != 7 {
			t.Fatalf("loopswitch ineligible len=%d, want 7; ineligible=%+v", len(ineligible), ineligible)
		}
		for _, ig := range ineligible {
			if ig.Reason != "subsequent dereference independently nil-guarded" {
				t.Errorf("unexpected ineligible reason for %+v: %q", ig.Site, ig.Reason)
			}
		}
	})

	t.Run("Finding 2: intervening unconditional dereference of outer prefix unmasks target", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/prefixunmask\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package prefixunmask

import "sync"

type DB struct {
	Host string
	Name string
}

func (d *DB) Ping() {}

type Svc struct {
	mu      sync.Mutex
	db      *DB
	headers map[string]string
}

func (s *Svc) Log() {}

func EligibleInterveningFieldDeref(s *Svc) {
	if s.db == nil {
		return
	}
	s.mu.Lock()
	s.db.Ping()
}

func EligibleTwoFieldUsesUnmasksSecond(s *Svc) string {
	if s.db == nil {
		return ""
	}
	_ = s.db.Host
	return s.db.Name
}

func EligibleInterveningDerefForMapField(s *Svc) {
	if s.headers == nil {
		return
	}
	s.mu.Lock()
	s.headers["k"] = "v"
}

func EligibleInterveningPrefixGuardAndBranches(s *Svc, flag bool) {
	if s.db == nil {
		return
	}
	if flag {
		s.mu.Lock()
	} else {
		s.mu.Lock()
	}
	s.db.Ping()
}

func EligibleInterveningPrefixNilGuard(s *Svc) {
	if s.db == nil {
		return
	}
	if s == nil {
		return
	}
	s.db.Ping()
}

func IneligibleInterveningPtrMethodDoesNotUnmask(s *Svc) {
	if s.db == nil {
		return
	}
	s.Log()
	s.db.Ping()
}

func IneligibleInterveningNoLintDoesNotUnmask(s *Svc) {
	if s.db == nil {
		return
	}
	s.mu.Lock() //nolint:nilguard
	s.db.Ping()
}

func IneligibleConditionalInterveningDoesNotUnmask(s *Svc, flag bool) {
	if s.db == nil {
		return
	}
	if flag {
		s.mu.Lock()
	}
	s.db.Ping()
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(prefixunmask): %v", err)
		}
		// Eligible: EligibleInterveningFieldDeref (s.db), EligibleTwoFieldUsesUnmasksSecond (s.db),
		// EligibleInterveningDerefForMapField (s.headers), EligibleInterveningPrefixGuardAndBranches (s.db),
		// EligibleInterveningPrefixNilGuard (s.db); `if s == nil` in EligibleInterveningPrefixNilGuard is
		// ineligible because `s.db == nil` already dereferenced `s` before `if s == nil`!
		if rep.TotalGuards != 5 || rep.Detected != 5 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 {
			t.Fatalf("prefixunmask report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Results, rep.IneligibleGuards)
		}
		if rep.Ineligible != 4 {
			t.Fatalf("prefixunmask Ineligible=%d, want 4; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		maskedCount := 0
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason == "outer pointer prefix s is unguarded" {
				maskedCount++
			}
		}
		if maskedCount != 3 {
			t.Errorf("prefixunmask masked count = %d, want 3; ineligible=%+v", maskedCount, rep.IneligibleGuards)
		}
	})
}

func TestImplicitAddrTakenClosureOrderLoopBackEdgeAndSinglePropagation(t *testing.T) {
	t.Run("Finding 4: implicit (&x).M() calls, method values, and errors.As exemption", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/addrhelpers\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package addrhelpers

import "errors"

type DB struct{ X int }

type Config struct{ DB *DB }

func (c *Config) Load() { c.DB = nil }

type MyMap map[string]int

func (m *MyMap) Reset() { *m = nil }

type MyErr struct{ Msg string }

func (e *MyErr) Error() string { return e.Msg }

var pkgMap = make(MyMap)
var pkgErr = &MyErr{Msg: "pkg-init"}

func resetPkgMap() { pkgMap.Reset() }

func checkPkgErr(err error) bool { return errors.As(err, &pkgErr) }

func IneligiblePkgErrExemptFromErrorsAs(err error) string {
	_ = checkPkgErr(err)
	if pkgErr == nil {
		return ""
	}
	return pkgErr.Msg
}

func PostGuardImplicitAddrInvalidates(cfg Config) int {
	if cfg.DB == nil {
		return 0
	}
	cfg.Load()
	return cfg.DB.X
}

func ImplicitAddrClearsPriorGuard(cfg Config) int {
	if cfg.DB == nil {
		return 0
	}
	cfg.Load()
	if cfg.DB == nil {
		return 0
	}
	return cfg.DB.X
}

func ImplicitMethodCallBlocksClosureInherit() {
	m := make(MyMap)
	m.Reset()
	fn := func() {
		if m == nil {
			return
		}
		m["k"] = 1
	}
	fn()
}

func ImplicitMethodValueBlocksClosureInherit() {
	m := make(MyMap)
	reset := m.Reset
	fn := func() {
		if m == nil {
			return
		}
		m["k"] = 1
	}
	reset()
	fn()
}

func PkgVarPrunedByImplicitAddr() {
	resetPkgMap()
	if pkgMap == nil {
		return
	}
	pkgMap["k"] = 1
}

func ErrorsAsExemptFromAddrTakenAllowsClosureInherit(err error) {
	var t *MyErr
	if !errors.As(err, &t) {
		return
	}
	go func() {
		if t == nil {
			return
		}
		_ = t.Msg
	}()
}

func ErrorsAsAfterClosureStillBlocksInherit(err error) {
	t := &MyErr{Msg: "init"}
	fn := func() {
		if t == nil {
			return
		}
		_ = t.Msg
	}
	_ = errors.As(err, &t)
	fn()
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(addrhelpers): %v", err)
		}
		// Eligible:
		// - PostGuardImplicitAddrInvalidates (cfg.DB, hasPostInvalidation=true!)
		// - ImplicitAddrClearsPriorGuard (first cfg.DB hasPostInvalidation=true, second cfg.DB eligible!)
		//   Wait: in ImplicitAddrClearsPriorGuard, first cfg.DB is followed by `if cfg.DB == nil` before deref,
		//   so first cfg.DB is ineligible ("redundant before subsequent nil check") and second cfg.DB is eligible!
		// - ImplicitMethodCallBlocksClosureInherit (m)
		// - ImplicitMethodValueBlocksClosureInherit (m)
		// - PkgVarPrunedByImplicitAddr (pkgMap)
		// - ErrorsAsAfterClosureStillBlocksInherit (t)
		// Total eligible = 6.
		// Ineligible:
		// - ImplicitAddrClearsPriorGuard first cfg.DB ("redundant before subsequent nil check")
		// - ErrorsAsExemptFromAddrTakenAllowsClosureInherit inner t ("inherited non-nil from enclosing scope")
		if len(targets) != 6 {
			t.Fatalf("addrhelpers targets len=%d, want 6; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		foundPostGuardCfgDB := false
		for _, gt := range targets {
			if gt.site.Pointer == "cfg.DB" && gt.allPostUsesInvalidated() {
				foundPostGuardCfgDB = true
			}
		}
		if !foundPostGuardCfgDB {
			t.Errorf("expected PostGuardImplicitAddrInvalidates cfg.DB with allPostUsesInvalidated=true in targets; got=%+v", targets)
		}

		foundErrorsAsInherit := false
		foundPkgErrNonNil := false
		for _, ig := range ineligible {
			if ig.Site.Pointer == "t" && ig.Reason == "inherited non-nil from enclosing scope" {
				foundErrorsAsInherit = true
			}
			if ig.Site.Pointer == "pkgErr" && strings.Contains(ig.Reason, "non-nil package var") {
				foundPkgErrNonNil = true
			}
		}
		if !foundErrorsAsInherit {
			t.Errorf("expected ErrorsAsExemptFromAddrTakenAllowsClosureInherit inner t to be ineligible via closure inheritance; got=%+v", ineligible)
		}
		if !foundPkgErrNonNil {
			t.Errorf("expected pkgErr passed to errors.As to remain non-nil package var; got=%+v", ineligible)
		}

		// Verify cfg.Load() baseline NG004 becomes Ineligible ("already reported in baseline"), NOT BaselineConflict!
		cfgDBOnlyDir := t.TempDir()
		writeTestFile(t, filepath.Join(cfgDBOnlyDir, "go.mod"), "module example.com/cfgload\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(cfgDBOnlyDir, "sample.go"), `package cfgload

type DB struct{ X int }
type Config struct{ DB *DB }
func (c *Config) Load() { c.DB = nil }

func Use(cfg Config) int {
	if cfg.DB == nil {
		return 0
	}
	cfg.Load()
	return cfg.DB.X
}
`)
		baselineReporter := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "mock_cfgload",
				Doc:  "reports baseline NG004 at line 12 col 9 for cfg.DB",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(12) + 8, // `cfg.DB.X` at col 9 (`\treturn ` = 8 bytes)
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "cfg.DB" guard invalidated by implicit address-take`,
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(cfgDBOnlyDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, baselineReporter)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(cfgload): %v", err)
		}
		if rep.TotalGuards != 0 || rep.BaselineConflicts != 0 || rep.Ineligible != 1 {
			t.Fatalf("cfgload report = Total:%d Conflicts:%d Ineligible:%d; ineligible=%+v",
				rep.TotalGuards, rep.BaselineConflicts, rep.Ineligible, rep.IneligibleGuards)
		}
		if rep.IneligibleGuards[0].Reason != "already reported in baseline" {
			t.Errorf("cfgload ineligible reason = %q, want already reported in baseline", rep.IneligibleGuards[0].Reason)
		}
	})

	t.Run("Finding 5: closure write ordering uses statement End() and preserves sync IIFE inheritance", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureend\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closureend

type S struct{ X int }

func wrap(fn func()) *S {
	fn()
	return nil
}

func EligibleAssignEndAfterClosure() {
	srv := &S{X: 1}
	srv = wrap(func() {
		if srv == nil {
			return
		}
		_ = srv.X
	})
	_ = srv
}

func IneligibleSyncIIFENotBlockedByLaterWrite(s *S) {
	if s == nil {
		return
	}
	func() {
		if s == nil {
			return
		}
		_ = s.X
	}()
	s = nil
	_ = s
}

func EligibleDeferBlockedByLaterWrite(s *S) {
	if s == nil {
		return
	}
	defer func() {
		if s == nil {
			return
		}
		_ = s.X
	}()
	s = nil
	_ = s
}

func EligibleGoBlockedByLaterWrite(s *S) {
	if s == nil {
		return
	}
	go func() {
		if s == nil {
			return
		}
		_ = s.X
	}()
	s = nil
	_ = s
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(closureend): %v", err)
		}
		// Eligible:
		// - EligibleAssignEndAfterClosure inner srv (line 13)
		// - EligibleDeferBlockedByLaterWrite inner s (line 40)
		// - EligibleGoBlockedByLaterWrite inner s (line 54)
		// Ineligible:
		// - IneligibleSyncIIFENotBlockedByLaterWrite outer s (line 22, "subsequent dereference independently nil-guarded")
		// - IneligibleSyncIIFENotBlockedByLaterWrite inner s (line 26, "inherited non-nil from enclosing scope")
		// Unsupported:
		// - Outer `if s == nil` in EligibleDeferBlockedByLaterWrite (line 36) and EligibleGoBlockedByLaterWrite (line 50)
		//   fail closure inheritance due to later `s = nil` -> non-inheritable-closure-only-deref (2).
		if len(targets) != 3 {
			t.Fatalf("closureend targets len=%d, want 3; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		if len(ineligible) != 2 ||
			ineligible[0].Reason != "subsequent dereference independently nil-guarded" ||
			ineligible[1].Reason != "inherited non-nil from enclosing scope" {
			t.Fatalf("closureend ineligible = %+v, want outer independently nil-guarded + inner inherited non-nil", ineligible)
		}
		if unsupported["non-inheritable-closure-only-deref"] != 2 {
			t.Fatalf("closureend unsupported = %v, want non-inheritable-closure-only-deref=2", unsupported)
		}
	})

	t.Run("Findings 6 & 7: loop back-edge invalidation and single propagating post-guard use", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/backedge\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package backedge

import "errors"

type Node struct {
	Val  int
	Next *Node
}

type User struct {
	Name  string
	Other string
}

type Box struct{ User *User }

type MyErr struct{ Msg string }

func (e *MyErr) Error() string { return e.Msg }

func decode(dst **User) { _ = dst }

func LoopBackEdgeInvalidates(n *Node, k int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for i := 0; i < k; i++ {
		sum += n.Val
		n = n.Next
	}
	return sum
}

func PostLoopWriteDoesNotInvalidateLoopUse(n *Node, k int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for i := 0; i < k; i++ {
		sum += n.Val
	}
	n = n.Next
	return sum
}

func SameExprPropagatingDerefs(u *User) string {
	if u == nil {
		return ""
	}
	decode(&u)
	return u.Name + u.Other
}

func RangeLoopBackEdgeInvalidates(n, next *Node, xs []int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for _, x := range xs {
		sum += n.Val + x
		n = next
	}
	return sum
}

func PostGuardMapDeleteFieldAliasAndSliceInvalidations(
	m map[string]*User,
	a, b *Box,
	items []*User,
	i, j int,
	t *MyErr,
	err error,
) string {
	if a == nil || b == nil {
		return ""
	}
	if m["a"] == nil {
		return ""
	}
	delete(m, "a")
	_ = m["a"].Name

	if a.User == nil {
		return ""
	}
	b.User = nil
	_ = a.User.Name

	if items[i] == nil {
		return ""
	}
	items[j] = nil
	_ = items[i].Name

	if t == nil {
		return ""
	}
	_ = errors.As(err, &t)
	return t.Msg
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(backedge): %v", err)
		}
		if len(targets) != 8 {
			t.Fatalf("backedge targets len=%d, want 8; got=%+v", len(targets), targets)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		if !byLine[24].allPostUsesInvalidated() {
			t.Errorf("LoopBackEdgeInvalidates (line 24) allPostUsesInvalidated=false, want true")
		}
		if byLine[36].allPostUsesInvalidated() {
			t.Errorf("PostLoopWriteDoesNotInvalidateLoopUse (line 36) allPostUsesInvalidated=true, want false")
		}
		if !byLine[48].allPostUsesInvalidated() || len(byLine[48].postUses) != 1 {
			t.Errorf("SameExprPropagatingDerefs (line 48) allPostUsesInvalidated=%v postUses=%+v, want true and len 1",
				byLine[48].allPostUsesInvalidated(), byLine[48].postUses)
		}
		if !byLine[56].allPostUsesInvalidated() {
			t.Errorf("RangeLoopBackEdgeInvalidates (line 56) allPostUsesInvalidated=false, want true")
		}
		if !byLine[78].allPostUsesInvalidated() {
			t.Errorf("map delete m[\"a\"] (line 78) allPostUsesInvalidated=false, want true")
		}
		if !byLine[84].allPostUsesInvalidated() {
			t.Errorf("aliased field b.User=nil (line 84) allPostUsesInvalidated=false, want true")
		}
		if !byLine[90].allPostUsesInvalidated() {
			t.Errorf("slice elem items[j]=nil (line 90) allPostUsesInvalidated=false, want true")
		}
		if byLine[96].allPostUsesInvalidated() {
			t.Errorf("exempted errors.As(err, &t) (line 96) allPostUsesInvalidated=true, want false")
		}

		// End-to-end check on isolated package: when baseline reports NG004 at loop back-edge
		// and first propagating expr use ONLY, both become Ineligible ("already reported in baseline")
		// with BaselineConflicts == 0!
		e2eDir := t.TempDir()
		writeTestFile(t, filepath.Join(e2eDir, "go.mod"), "module example.com/backedgee2e\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(e2eDir, "sample.go"), `package backedgee2e

type Node struct {
	Val  int
	Next *Node
}

type User struct {
	Name  string
	Other string
}

func decode(dst **User) { _ = dst }

func LoopBackEdgeInvalidates(n *Node, k int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for i := 0; i < k; i++ {
		sum += n.Val
		n = n.Next
	}
	return sum
}

func PostLoopWriteDoesNotInvalidateLoopUse(n *Node, k int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for i := 0; i < k; i++ {
		sum += n.Val
	}
	n = n.Next
	return sum
}

func SameExprPropagatingDerefs(u *User) string {
	if u == nil {
		return ""
	}
	decode(&u)
	return u.Name + u.Other
}
`)
		mockFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "mock_backedge",
				Doc:  "reports baseline NG004 at loop back-edge and first propagating expr use",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 21: `\t\tsum += n.Val` -> col 10 (offset 9)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(21) + 9,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "n" guard invalidated on loop back-edge`,
						})
						// Line 44: `\treturn u.Name + u.Other` -> u.Name at col 9 (offset 8); u.Other suppressed by Policy §5!
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(44) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" guard invalidated by decode(&u)`,
						})
						// Line 28 deleted -> line 33 `\t\tsum += n.Val` (col 10) newly exposed!
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok || tf.Line(ifStmt.Pos()) != 28 {
								return true
							}
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(33) + 9,
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `pointer "n" is unguarded`,
								})
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(e2eDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, mockFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(backedgee2e): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.BaselineConflicts != 0 || rep.Ineligible != 2 || rep.Errors != 0 {
			t.Fatalf("backedgee2e report = Total:%d Detected:%d Conflicts:%d Ineligible:%d Errors:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.BaselineConflicts, rep.Ineligible, rep.Errors, rep.Results, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "already reported in baseline" {
				t.Errorf("backedgee2e ineligible reason = %q, want already reported in baseline", ig.Reason)
			}
		}
	})
}

func TestIndependentHandWrittenOracleRecall(t *testing.T) {
	// Finding 8: completely independent hand-written oracle with ZERO shared
	// calls into guard_paths.go, selectorDerefs, or matchGuardIf.
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/oracle\n\ngo 1.25\n")
	writeTestFile(t, filepath.Join(tmp, "oracle.go"), `package oracle

type User struct{ Name string }
type Req struct{ User *User }
type Node struct {
	Val  int
	Next *Node
}

func BarePtr(u *User) string {
	if u == nil {
		return ""
	}
	return u.Name
}

func NestedPath(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	return req.User.Name
}

func StringKeyMap(m map[string]*User) string {
	if m["k"] == nil {
		return ""
	}
	return m["k"].Name
}

func NilMapWrite(m map[string]int) {
	if m == nil {
		return
	}
	m["k"] = 1
}

func LoopGuarded(n *Node) int {
	if n == nil {
		return 0
	}
	total := 0
	for n != nil {
		total += n.Val
		n = n.Next
	}
	return total
}

func LoopInvalidated(n *Node, k int) int {
	if n == nil {
		return 0
	}
	sum := 0
	for i := 0; i < k; i++ {
		sum += n.Val
		n = n.Next
	}
	return sum
}

type LevelC struct{ Name string }
type LevelB struct{ C *LevelC }
type LevelA struct{ B *LevelB }
type Config struct{ DB *User }

func UnrelatedStarWriteKeepsPrefix(a *LevelA, n *int) string {
	if a == nil {
		return ""
	}
	if a.B == nil {
		return ""
	}
	*n = 1
	if a.B.C == nil {
		return ""
	}
	return a.B.C.Name
}

func ClosureWriteNilReopensGuard() string {
	u := &User{Name: "init"}
	func() { u = nil }()
	if u == nil {
		return ""
	}
	return u.Name
}

func NonAliasingStructCopy(good Config) string {
	if good.DB == nil {
		return ""
	}
	bad := good
	bad.DB = nil
	return good.DB.Name
}

func AliasedGuaranteedNonNilWrite(a, b *Req) string {
	if a == nil || b == nil {
		return ""
	}
	if a.User == nil {
		return ""
	}
	b.User = &User{Name: "safe"}
	return a.User.Name
}

func CopyMediatedDeref(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	return u.Name
}

func StoredClosureReset(u *User) string {
	reset := func() { u = nil }
	u = &User{Name: "init"}
	reset()
	if u == nil {
		return ""
	}
	return u.Name
}

func LinkedListTailGuard(n *Node) int {
	if n == nil {
		return 0
	}
	for {
		_ = n.Val
		n = n.Next
		if n == nil {
			return 1
		}
	}
}

func GuardUseAfterEnclosingBlock(cond bool, u *User) string {
	if cond {
		if u == nil {
			return ""
		}
	}
	return u.Name
}
`)

	type oracleRule struct {
		guardLine int // 0 means always emitted (baseline + mutated)
		diagLine  int
		diagCol   int // 1-based byte column on diagLine
		category  string
		message   string
	}
	rules := []oracleRule{
		// BarePtr: guard at line 11, deref `u.Name` at line 14 col 9.
		{guardLine: 11, diagLine: 14, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded deref of "u"`},
		// NestedPath: guard `req` at line 18 (deref `req.User` at line 21 col 5),
		// guard `req.User` at line 21 (deref `req.User.Name` at line 24 col 9).
		{guardLine: 18, diagLine: 21, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded deref of "req"`},
		{guardLine: 21, diagLine: 24, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded deref of "req.User"`},
		// StringKeyMap: guard `m["k"]` at line 28, deref `m["k"].Name` at line 31 col 9.
		{guardLine: 28, diagLine: 31, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded deref of "m[\"k\"]"`},
		// NilMapWrite: guard `m` at line 35, map write `m["k"] = 1` at line 38 col 2.
		{guardLine: 35, diagLine: 38, diagCol: 2, category: nilguard.CategoryNilMapWrite, message: `nil map write on "m"`},
		// LoopInvalidated: baseline NG004 always emitted at line 59 col 10 (`n.Val`).
		{guardLine: 0, diagLine: 59, diagCol: 10, category: nilguard.CategoryIncompleteGuard, message: `invalidated guard on "n"`},
		// UnrelatedStarWriteKeepsPrefix: `*n = 1` leaves `a` (71) and `a.B` (74) intact so `a.B.C` (78) stays eligible.
		{guardLine: 71, diagLine: 74, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded deref of "a"`},
		{guardLine: 74, diagLine: 78, diagCol: 5, category: nilguard.CategoryUnguardedPath, message: `unguarded deref of "a.B"`},
		{guardLine: 78, diagLine: 81, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded deref of "a.B.C"`},
		// ClosureWriteNilReopensGuard: closure write `u = nil` clears `&User{}` origin so guard at line 87 is eligible.
		{guardLine: 87, diagLine: 90, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded deref of "u"`},
		// NonAliasingStructCopy: `bad := good; bad.DB = nil` does not invalidate `good.DB` (line 94).
		{guardLine: 94, diagLine: 99, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded deref of "good.DB"`},
		// AliasedGuaranteedNonNilWrite: `b.User = &User{}` does not invalidate `a.User` (line 106).
		{guardLine: 106, diagLine: 110, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded deref of "a.User"`},
		// CopyMediatedDeref: `u := req.User; return u.Name` matches alias diagnostic on "u" when guard at 117 is deleted.
		{guardLine: 114, diagLine: 117, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded deref of "req"`},
		{guardLine: 117, diagLine: 121, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded deref of "u"`},
		// StoredClosureReset: `reset := func() { u = nil }; u = &User{}; reset()` invalidates `&User{}` at invocation (line 128).
		{guardLine: 128, diagLine: 131, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded deref of "u"`},
		// LinkedListTailGuard: pre-loop guard (line 135) and tail guard (line 141) both protect `_ = n.Val` (line 139 col 7).
		{guardLine: 135, diagLine: 139, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded deref of "n"`},
		{guardLine: 141, diagLine: 139, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded deref of "n"`},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "handwritten_oracle",
			Doc:  "independent hand-written diagnostic table oracle",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						ifStmt, ok := n.(*ast.IfStmt)
						if !ok {
							return true
						}
						if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
							mutatedLines[tf.Line(ifStmt.Pos())] = true
						}
						return true
					})
					for _, r := range rules {
						if r.guardLine == 0 || mutatedLines[r.guardLine] {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
								Category: r.category,
								Message:  r.message,
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(oracle): %v", err)
	}
	// Eligible & detected: BarePtr(u), NestedPath(req, req.User), StringKeyMap(m["k"]),
	// NilMapWrite(m), UnrelatedStarWriteKeepsPrefix(a, a.B, a.B.C),
	// ClosureWriteNilReopensGuard(u), NonAliasingStructCopy(good.DB),
	// AliasedGuaranteedNonNilWrite(a.User), CopyMediatedDeref(req, req.User),
	// StoredClosureReset(u), LinkedListTailGuard(pre-loop n, tail n) = 16.
	// Ineligible: LoopGuarded (independently guarded), LoopInvalidated (already reported in baseline),
	// GuardUseAfterEnclosingBlock (non-dominating branch guard: sibling path reaches use unguarded) = 3.
	// Unsupported: compound-condition = 1.
	if rep.TotalGuards != 16 || rep.Detected != 16 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("oracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v; ineligible=%+v; unsupported=%v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.Ineligible != 3 {
		t.Fatalf("oracle Ineligible=%d, want 3; got=%+v", rep.Ineligible, rep.IneligibleGuards)
	}
	if rep.Unsupported != 1 || rep.UnsupportedByReason["compound-condition"] != 1 {
		t.Fatalf("oracle Unsupported=%d (%v), want 1 (compound-condition=1)", rep.Unsupported, rep.UnsupportedByReason)
	}
	gotIneligible := map[int]string{}
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if gotIneligible[42] != "subsequent dereference independently nil-guarded" {
		t.Errorf("LoopGuarded (line 42) ineligible reason = %q, want independently nil-guarded", gotIneligible[42])
	}
	if gotIneligible[54] != "already reported in baseline" {
		t.Errorf("LoopInvalidated (line 54) ineligible reason = %q, want already reported in baseline", gotIneligible[54])
	}
	if gotIneligible[149] != "non-dominating branch guard: sibling path reaches use unguarded" {
		t.Errorf("GuardUseAfterEnclosingBlock (line 149) ineligible reason = %q, want non-dominating branch guard", gotIneligible[149])
	}
}

func TestRemainingPolicyGapsForPostDeferNamedResultAndFallthrough(t *testing.T) {
	t.Run("Finding 11a: Go 1.22+ 3-clause for-post write allows closure inheritance while pre-1.22 and outer var stay blocked", func(t *testing.T) {
		tmp125 := t.TempDir()
		writeTestFile(t, filepath.Join(tmp125, "go.mod"), "module example.com/forpost125\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp125, "sample.go"), `package forpost125

type Node struct {
	Val  int
	Next *Node
}

func IneligibleGo122ForInitPost(head *Node) {
	for p := head; p != nil; p = p.Next {
		go func() {
			if p == nil {
				return
			}
			_ = p.Val
		}()
	}
}

func EligibleOuterVarMutatedInForPost(head *Node) {
	p := head
	for ; p != nil; p = p.Next {
		go func() {
			if p == nil {
				return
			}
			_ = p.Val
		}()
	}
}

func EligibleGo122BodyMutatesLoopVar(head *Node) {
	for p := head; p != nil; p = p.Next {
		go func() {
			if p == nil {
				return
			}
			_ = p.Val
		}()
		p = nil
	}
}
`)
		targets125, ineligible125, _, err := findGuardTargets(tmp125, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(forpost125): %v", err)
		}
		if len(targets125) != 2 || len(ineligible125) != 1 {
			t.Fatalf("forpost125 targets=%d ineligible=%d, want 2 and 1; targets=%+v; ineligible=%+v",
				len(targets125), len(ineligible125), targets125, ineligible125)
		}
		if ineligible125[0].Reason != "inherited non-nil from enclosing scope" {
			t.Errorf("forpost125 ineligible reason = %q, want inherited non-nil from enclosing scope", ineligible125[0].Reason)
		}

		// Pre-1.22 module: same 3-clause loop shares p across iterations -> MUST stay eligible!
		tmp121 := t.TempDir()
		writeTestFile(t, filepath.Join(tmp121, "go.mod"), "module example.com/forpost121\n\ngo 1.21\n")
		writeTestFile(t, filepath.Join(tmp121, "sample.go"), `package forpost121

type Node struct {
	Val  int
	Next *Node
}

func EligibleGo121ForInitPost(head *Node) {
	for p := head; p != nil; p = p.Next {
		go func() {
			if p == nil {
				return
			}
			_ = p.Val
		}()
	}
}
`)
		targets121, ineligible121, _, err := findGuardTargets(tmp121, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(forpost121): %v", err)
		}
		if len(targets121) != 1 || len(ineligible121) != 0 {
			t.Fatalf("forpost121 targets=%d ineligible=%d, want 1 and 0; targets=%+v; ineligible=%+v",
				len(targets121), len(ineligible121), targets121, ineligible121)
		}
	})

	t.Run("Finding 11b: defer named-result exit slots classify non-trivial result returns as unsupported", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/defernr\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package defernr

type Conn struct{ ID int }

func (c *Conn) Close() {}

func openConn() (*Conn, error) { return &Conn{ID: 1}, nil }

func UnsupportedDeferNonNilReturn() (c *Conn, err error) {
	defer func() {
		if c == nil {
			return
		}
		c.Close()
	}()
	return &Conn{ID: 2}, nil
}

func UnsupportedDeferForwardedReturn() (c *Conn, err error) {
	defer func() {
		if err == nil {
			if c == nil {
				return
			}
			c.Close()
		}
	}()
	return openConn()
}

func EligibleDeferExplicitNilReturn() (c *Conn, err error) {
	c = &Conn{ID: 3}
	defer func() {
		if c == nil {
			return
		}
		c.Close()
	}()
	return nil, nil
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(defernr): %v", err)
		}
		if len(targets) != 0 {
			t.Fatalf("defernr targets = %+v, want empty (all result-bearing return defers are unsupported)", targets)
		}
		if len(ineligible) != 0 {
			t.Fatalf("defernr ineligible = %+v, want empty", ineligible)
		}
		if unsupported["defer-named-result"] != 3 {
			t.Fatalf("defernr unsupported = %v, want defer-named-result=3", unsupported)
		}
	})

	t.Run("Finding 11c: switch fallthrough joins previous clause exit facts into next clause", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/swfall\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package swfall

type User struct{ Name string }

func EligibleFallthroughInvalidatesBeforeDefault(kind int) string {
	u := &User{Name: "init"}
	switch kind {
	case 1:
		u = nil
		fallthrough
	default:
		if u == nil {
			return ""
		}
		return u.Name
	}
}

func IneligibleFallthroughPreservesNonNil(kind int) string {
	u := &User{Name: "init"}
	switch kind {
	case 1:
		u = &User{Name: "other"}
		fallthrough
	default:
		if u == nil {
			return ""
		}
		return u.Name
	}
}

func EligibleFallthroughFromNilCaseIntoDefault(u *User) string {
	switch u {
	case nil:
		fallthrough
	default:
		if u == nil {
			return ""
		}
		return u.Name
	}
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(swfall): %v", err)
		}
		if len(targets) != 2 {
			t.Fatalf("swfall targets len=%d, want 2; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		if len(ineligible) != 1 || !strings.Contains(ineligible[0].Reason, "non-nil origin") {
			t.Fatalf("swfall ineligible = %+v, want single non-nil origin", ineligible)
		}
	})
}

func TestTypeFilteredStarClosureWritesAliasingOriginJoinAndSelectorErrLink(t *testing.T) {
	t.Run("Finding 1: *q = v type-filters invalidation for unrelated vs matching pointer types", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/starfilter\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package starfilter

type C struct{ Name string }
type B struct{ C *C }
type A struct{ B *B }
type WrapA struct{ Inner A }

func UnrelatedIntPtrLeavesPrefixIntact(a *A, n *int) string {
	if a == nil {
		return ""
	}
	if a.B == nil {
		return ""
	}
	*n = 1
	if a.B.C == nil {
		return ""
	}
	return a.B.C.Name
}

func MatchingStructPtrInvalidatesPrefix(a, pA *A) string {
	if a == nil || pA == nil {
		return ""
	}
	if a.B == nil {
		return ""
	}
	*pA = A{}
	if a.B == nil {
		return ""
	}
	return a.B.C.Name
}

func MatchingOuterStructPtrInvalidatesNestedPrefix(a *A, w *WrapA) string {
	if a == nil || w == nil {
		return ""
	}
	if a.B == nil {
		return ""
	}
	*w = WrapA{}
	if a.B == nil {
		return ""
	}
	return a.B.C.Name
}

func MatchingBareAddrTakenVarInvalidated(u *C) string {
	q := &u
	if u == nil {
		return ""
	}
	*q = nil
	if u == nil {
		return ""
	}
	return u.Name
}

func UnrelatedStarWriteLeavesBareAddrTakenVar(u *C, n *int) string {
	_ = &u
	if u == nil {
		return ""
	}
	*n = 1
	if u == nil {
		return ""
	}
	return u.Name
}

type KeyStruct struct{ ID string }

func StarWriteMatchesIndexVarAndKeyPathAndSlice(
	items []*C,
	m map[string]*C,
	i int,
	key *KeyStruct,
	pKey *KeyStruct,
	pElem **C,
) string {
	if key == nil || pKey == nil || pElem == nil {
		return ""
	}
	pi := &i
	if items[i] == nil {
		return ""
	}
	*pi = 0
	if items[i] == nil {
		return ""
	}
	*pElem = nil
	if items[i] == nil {
		return ""
	}
	if m[key.ID] == nil {
		return ""
	}
	*pKey = KeyStruct{ID: "other"}
	if m[key.ID] == nil {
		return ""
	}
	return items[i].Name + m[key.ID].Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(starfilter): %v", err)
		}
		// UnrelatedIntPtrLeavesPrefixIntact: a, a.B, a.B.C ALL eligible (a.B NOT cleared by *n = 1)!
		// MatchingStructPtrInvalidatesPrefix: second `if a.B == nil` eligible (NOT redundant because *pA = A{} cleared first!).
		// MatchingOuterStructPtrInvalidatesNestedPrefix: second `if a.B == nil` eligible (*w = WrapA{} cleared first!).
		// MatchingBareAddrTakenVarInvalidated: second `if u == nil` eligible (*q = nil cleared first!).
		// UnrelatedStarWriteLeavesBareAddrTakenVar: second `if u == nil` INELIGIBLE (already guarded, *n = 1 didn't clear u!).
		// StarWriteMatchesIndexVarAndKeyPathAndSlice: *pi=0 clears items[i], *pElem=nil clears items[i], *pKey=KeyStruct{} clears m[key.ID]!
		eligibleKeys := make(map[string]bool)
		for _, gt := range targets {
			eligibleKeys[fmt.Sprintf("%s@%d", gt.site.Pointer, gt.site.Line)] = true
		}
		for _, want := range []string{"a@9", "a.B@12", "a.B.C@16", "a.B@30", "a.B@44", "u@56", "items[i]@96", "m[key.ID]@103"} {
			if !eligibleKeys[want] {
				t.Errorf("expected %s to be eligible; targets=%+v; ineligible=%+v", want, targets, ineligible)
			}
		}
		foundBareUnrelatedDominated := false
		for _, ig := range ineligible {
			if ig.Site.Pointer == "u" && ig.Site.Line == 68 && ig.Reason == "already guarded by dominating nil check" {
				foundBareUnrelatedDominated = true
			}
		}
		if !foundBareUnrelatedDominated {
			t.Errorf("expected UnrelatedStarWriteLeavesBareAddrTakenVar second u (line 68) to stay dominated after *n=1; ineligible=%+v", ineligible)
		}
		// Ensure *n = 1 in UnrelatedIntPtrLeavesPrefixIntact does NOT set per-use invalidated on a.B!
		for _, gt := range targets {
			if gt.site.Pointer == "a.B" && gt.site.Line == 12 && gt.allPostUsesInvalidated() {
				t.Errorf("UnrelatedIntPtrLeavesPrefixIntact a.B allPostUsesInvalidated=true, want false")
			}
		}
	})

	t.Run("Finding 2: closure writes update enclosing scope facts (explicit nil, unknown downgrade, guaranteed non-nil)", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureenclosing\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closureenclosing

import "net/http"

type User struct{ Name string }

func loadReq() *http.Request { return &http.Request{} }

func EligibleClosureWritesNil() string {
	u := &User{Name: "init"}
	func() { u = nil }()
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleClosureWritesUnknownDowngradesTrusted() string {
	var req *http.Request
	fill := func() { req = loadReq() }
	fill()
	if req == nil {
		return ""
	}
	return req.URL.Path
}

func IneligibleClosureWritesGuaranteedNonNilPreservesNonNil() string {
	u := &User{Name: "init"}
	func() { u = &User{Name: "updated"} }()
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleClosureWritesNonNilDowngradesZeroTrusted() string {
	var req *http.Request
	func() { req = &http.Request{} }()
	if req == nil {
		return ""
	}
	return req.URL.Path
}

type Holder struct{ U *User }

func (h *Holder) Reload() { h.U = nil }

func EligibleClosureFieldIndexAndAddrMutations(items []*User, i int, h Holder, pH *Holder) string {
	if items[i] == nil {
		return ""
	}
	func() {
		i++
		items[0] = nil
		h.Reload()
		*pH = Holder{}
	}()
	if items[i] == nil {
		return ""
	}
	if h.U == nil {
		return ""
	}
	return items[i].Name + h.U.Name
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closureenclosing): %v", err)
		}
		// Eligible:
		// - EligibleClosureWritesNil (u)
		// - EligibleClosureFieldIndexAndAddrMutations (second items[i], h.U)
		// (First items[i] is followed by second items[i] before deref -> redundant before subsequent nil check.)
		// Ineligible:
		// - IneligibleClosureWritesUnknownDowngradesTrusted (req -> trusted type *net/http.Request)
		// - IneligibleClosureWritesGuaranteedNonNilPreservesNonNil (u -> non-nil origin)
		// - IneligibleClosureWritesNonNilDowngradesZeroTrusted (req -> trusted type *net/http.Request)
		// - EligibleClosureFieldIndexAndAddrMutations first items[i] (redundant before subsequent nil check)
		if rep.TotalGuards != 3 || rep.Detected != 3 || rep.Missed != 0 || rep.Errors != 0 {
			t.Fatalf("closureenclosing report = Total:%d Detected:%d Missed:%d Errors:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Results, rep.IneligibleGuards)
		}
		if rep.Ineligible != 4 {
			t.Fatalf("closureenclosing Ineligible=%d, want 4; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		trustedCount, nonNilCount := 0, 0
		for _, ig := range rep.IneligibleGuards {
			switch {
			case strings.Contains(ig.Reason, "trusted type *net/http.Request"):
				trustedCount++
			case strings.Contains(ig.Reason, "non-nil origin"):
				nonNilCount++
			}
		}
		if trustedCount != 2 || nonNilCount != 1 {
			t.Errorf("closureenclosing ineligible breakdown: trusted=%d nonNil=%d, want 2 and 1; got=%+v",
				trustedCount, nonNilCount, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 3: Policy §4 non-aliasing struct copy and guaranteed non-nil aliased write trigger BaselineConflicts on faulty baseline", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/aliasconflict\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package aliasconflict

type DB struct{ Host string }
type Config struct{ DB *DB }
type Profile struct{ Name string }
type User struct {
	Name    string
	Profile *Profile
}
type Box struct{ User *User }

func NonAliasingStructCopyGuard(good Config) string {
	if good.DB == nil {
		return ""
	}
	bad := good
	bad.DB = nil
	return good.DB.Host
}

func GuaranteedNonNilAliasedWriteGuard(a, b *Box) string {
	if a == nil || b == nil {
		return ""
	}
	if a.User == nil {
		return ""
	}
	b.User = &User{Name: "safe"}
	return a.User.Name
}

func GuaranteedNonNilStillInvalidatesDeeperSubPath(a, b *Box) string {
	if a == nil || b == nil {
		return ""
	}
	if a.User == nil {
		return ""
	}
	if a.User.Profile == nil {
		return ""
	}
	b.User = &User{Name: "safe"}
	return a.User.Profile.Name
}

func NonAliasingStructCopyDoesNotClearPriorGuard(good Config) string {
	if good.DB == nil {
		return ""
	}
	bad := good
	bad.DB = nil
	if good.DB == nil {
		return ""
	}
	return good.DB.Host
}

type KeyVal struct{ ID string }

func NonAliasingStructCopyIndexKey(m map[string]*User, good KeyVal) string {
	if m[good.ID] == nil {
		return ""
	}
	bad := good
	bad.ID = "changed"
	if m[good.ID] == nil {
		return ""
	}
	return m[good.ID].Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(aliasconflict): %v", err)
		}
		// Check NonAliasingStructCopyDoesNotClearPriorGuard (line 52) and
		// NonAliasingStructCopyIndexKey (line 66): second guards MUST stay dominated!
		foundSecondGoodIneligible := false
		foundSecondKeyIneligible := false
		for _, ig := range ineligible {
			if ig.Site.Line == 52 && ig.Reason == "already guarded by dominating nil check" {
				foundSecondGoodIneligible = true
			}
			if ig.Site.Line == 66 && ig.Reason == "already guarded by dominating nil check" {
				foundSecondKeyIneligible = true
			}
		}
		if !foundSecondGoodIneligible {
			t.Errorf("expected second good.DB guard (line 52) to stay dominated after bad.DB=nil; ineligible=%+v", ineligible)
		}
		if !foundSecondKeyIneligible {
			t.Errorf("expected second m[good.ID] guard (line 66) to stay dominated after bad.ID=\"changed\"; ineligible=%+v", ineligible)
		}

		// Verify per-use invalidated flags:
		// - line 13 (`good.DB`): false (`bad.DB = nil` does NOT alias `good.DB`!)
		// - line 25 (`a.User`): false (`b.User = &User{}` is guaranteed non-nil at final segment!)
		// - line 39 (`a.User.Profile`): true (`b.User = &User{}` invalidates deeper sub-path `a.User.Profile`!)
		byLine := make(map[int]guardTarget)
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		if byLine[13].allPostUsesInvalidated() {
			t.Errorf("NonAliasingStructCopyGuard (line 13) allPostUsesInvalidated=true, want false")
		}
		if byLine[25].allPostUsesInvalidated() {
			t.Errorf("GuaranteedNonNilAliasedWriteGuard (line 25) allPostUsesInvalidated=true, want false")
		}
		if !byLine[39].allPostUsesInvalidated() {
			t.Errorf("GuaranteedNonNilStillInvalidatesDeeperSubPath (line 39) allPostUsesInvalidated=false, want true")
		}

		// Faulty baseline analyzer reporting all three uses:
		// - line 18 (`good.DB.Host`) & line 29 (`a.User.Name`) MUST become BaselineConflicts (2)!
		// - line 43 (`a.User.Profile.Name`) legitimately has post-guard invalidation -> Ineligible ("already reported in baseline")!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_alias",
				Doc:  "reports baseline diagnostics on good.DB, a.User, and a.User.Profile",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 18: `\treturn good.DB.Host` -> col 9 (offset 8)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(18) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "good.DB" unguarded`,
						})
						// Line 29: `\treturn a.User.Name` -> col 9 (offset 8)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(29) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "a.User" unguarded`,
						})
						// Line 43: `\treturn a.User.Profile.Name` -> col 9 (offset 8)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(43) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "a.User.Profile" invalidated`,
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(aliasconflict): %v", err)
		}
		if rep.BaselineConflicts != 2 {
			t.Fatalf("aliasconflict BaselineConflicts = %d, want 2 (good.DB + a.User); results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		foundDeeperBaselineIneligible := false
		for _, ig := range rep.IneligibleGuards {
			if ig.Site.Line == 39 && ig.Reason == "already reported in baseline" {
				foundDeeperBaselineIneligible = true
			}
		}
		if !foundDeeperBaselineIneligible {
			t.Errorf("expected a.User.Profile (line 39) to be classified already reported in baseline; ineligible=%+v", rep.IneligibleGuards)
		}
	})

	t.Run("Finding 5: pairwise (originExported, accumulatedDepth) join preserves exported depth across default-trusted join", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/originjoin\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package originjoin

type Owner struct{ Name string }
type Addr struct{ Owner *Owner }
type Profile struct{ Addr *Addr }
type User struct{ Profile *Profile }
type Req struct{ User *User }

func lookupProfile() *Profile { return &Profile{} }

func ExportedMixedJoinKeepsExportedDepth(c bool, req *Req) string {
	if req == nil || req.User == nil {
		return ""
	}
	p := req.User.Profile
	if c {
		p = lookupProfile()
	}
	if p == nil {
		return ""
	}
	if p.Addr == nil {
		return ""
	}
	if p.Addr.Owner == nil {
		return ""
	}
	return p.Addr.Owner.Name
}

func ExportedBothExportedTakesMinDepth(c bool, req *Req, fresh *Profile) string {
	if req == nil || req.User == nil {
		return ""
	}
	p := req.User.Profile
	if c {
		p = fresh
	}
	if p == nil {
		return ""
	}
	if p.Addr == nil {
		return ""
	}
	if p.Addr.Owner == nil {
		return ""
	}
	return p.Addr.Owner.Name
}
`)
		targets, _, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(originjoin): %v", err)
		}
		// Per [R-PATH], copying into bare local `p` resets path depth to 0 in -strict mode,
		// so p.Addr (depth 1) and p.Addr.Owner (depth 2) both remain eligible regardless of
		// provenance exportedDepth joins.
		if unsupported["path-too-deep"] != 0 {
			t.Fatalf("originjoin unsupported = %v, want path-too-deep=0", unsupported)
		}
		eligibleLines := make(map[int]string)
		for _, gt := range targets {
			eligibleLines[gt.site.Line] = gt.site.Pointer
		}
		if eligibleLines[22] != "p.Addr" {
			t.Errorf("expected ExportedMixedJoinKeepsExportedDepth p.Addr (line 22) eligible; targets=%+v", targets)
		}
		if eligibleLines[25] != "p.Addr.Owner" {
			t.Errorf("expected ExportedMixedJoinKeepsExportedDepth p.Addr.Owner (line 25) eligible; targets=%+v", targets)
		}
		if eligibleLines[45] != "p.Addr.Owner" {
			t.Errorf("expected ExportedBothExportedTakesMinDepth p.Addr.Owner (line 45) eligible; targets=%+v", targets)
		}
	})

	t.Run("Finding 6: applyMultiReturnCallFacts links trackable selector paths to err", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/selerrlink\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package selerrlink

import "net/http"

type DB struct{}

func (d *DB) Ping() {}

type Svc struct {
	db  *DB
	req *http.Request
}

func openDB() (*DB, error)         { return &DB{}, nil }
func loadReq() (*http.Request, error) { return &http.Request{}, nil }

func IneligibleSelectorErrChecked(s *Svc) error {
	if s == nil {
		return nil
	}
	var err error
	s.db, err = openDB()
	if err != nil {
		return err
	}
	if s.db == nil {
		return nil
	}
	s.db.Ping()
	return nil
}

func EligibleSelectorDiscardedErr(s *Svc) string {
	if s == nil {
		return ""
	}
	s.req, _ = loadReq()
	if s.req == nil {
		return ""
	}
	return s.req.Method
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(selerrlink): %v", err)
		}
		// Eligible: IneligibleSelectorErrChecked outer `s`, EligibleSelectorDiscardedErr outer `s` & `s.req` (3).
		// Ineligible: IneligibleSelectorErrChecked `s.db` ("pointer from error-checked (T, error) call") (1).
		if len(targets) != 3 {
			t.Fatalf("selerrlink targets len=%d, want 3; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		if len(ineligible) != 1 || ineligible[0].Site.Pointer != "s.db" || ineligible[0].Reason != "pointer from error-checked (T, error) call" {
			t.Fatalf("selerrlink ineligible = %+v, want s.db error-checked (T, error) call", ineligible)
		}
	})
}

func TestCopyMediatedPerUseInvalidationClosuresUnifiedRHSAndLoopExitFacts(t *testing.T) {
	t.Run("Finding 1: copy-mediated derefs stay eligible and zero guards are silently dropped", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/copymediated\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package copymediated

type DB struct{ Host string }
type Config struct{ DB *DB }
type User struct{ Name string }
type Req struct{ User *User }
type Box struct{ U *User }

func (u *User) Handle() {}
func sink(fn func())    { _ = fn }
func passUser(u *User) string {
	_ = u
	return ""
}

func EligibleDirectFieldCopy(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	return u.Name
}

func EligiblePrefixStructPtrCopy(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	r := req
	return r.User.Name
}

func EligibleDerefStructCopy(in *Config) string {
	if in == nil {
		return ""
	}
	if in.DB == nil {
		return ""
	}
	cfg := *in
	return cfg.DB.Host
}

type DeepC struct{ Name string }
type DeepB struct{ C *DeepC }
type DeepA struct{ B *DeepB }

func EligibleVarDeclAndDepth2PrefixCopy(req *Req, a *DeepA) string {
	if req == nil || a == nil || a.B == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	var u = req.User
	if a.B.C == nil {
		return ""
	}
	x := a
	return u.Name + x.B.C.Name
}

func EligibleCopySurvivesOriginalReassign(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	req.User = nil
	return u.Name
}

func IneligibleCopyReassignedBeforeUse(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	u = &User{Name: "fresh"}
	return u.Name
}

func IneligibleCopyIndependentlyGuarded(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleCopyNonPanickingMethodVal(req *Req) {
	if req == nil {
		return
	}
	if req.User == nil {
		return
	}
	u := req.User
	sink(u.Handle)
}

func EligibleCopyClosureInheritable(req *Req) func() string {
	if req == nil {
		return nil
	}
	if req.User == nil {
		return nil
	}
	u := req.User
	return func() string {
		return u.Name
	}
}

func UnsupportedDirectPathClosureOnly(req *Req) func() string {
	if req == nil {
		return nil
	}
	if req.User == nil {
		return nil
	}
	return func() string {
		return req.User.Name
	}
}

func UnsupportedIndirectSubsequentUse(u *User) string {
	if u == nil {
		return ""
	}
	b := Box{U: u}
	return b.U.Name
}

func UnsupportedPassOnly(u *User) string {
	if u == nil {
		return ""
	}
	return passUser(u)
}

func UnsupportedComplexCondition(u *User) string {
	if (u == nil) == true {
		return ""
	}
	return u.Name
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(copymediated): %v", err)
		}

		// Eligible:
		// - EligibleDirectFieldCopy: req (line 17), req.User (line 20)
		// - EligiblePrefixStructPtrCopy: req (line 28), req.User (line 31)
		// - EligibleDerefStructCopy: in (line 39), in.DB (line 42)
		// - EligibleCopySurvivesOriginalReassign: req (line 50), req.User (line 53)
		// - IneligibleCopyReassignedBeforeUse: req (line 62)
		// - IneligibleCopyIndependentlyGuarded: req (line 74), inner u (line 81)
		// - IneligibleCopyNonPanickingMethodVal: req (line 88)
		// - UnsupportedCopyClosureOnly: req (line 99)
		// Total = 13 eligible guards.
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		for _, tc := range []struct {
			line      int
			ptr       string
			wantMatch string
		}{
			{20, "req.User", "u"},
			{31, "req.User", "r.User"},
			{42, "in.DB", "cfg.DB"},
			{57, "req.User", "u"},
			{61, "a.B.C", "x.B.C"},
			{72, "req.User", "u"},
			{121, "req.User", "u"},
		} {
			gt, ok := byLine[tc.line]
			if !ok || gt.site.Pointer != tc.ptr {
				t.Fatalf("expected eligible guard %s@%d; targets=%+v; ineligible=%+v; unsupported=%v",
					tc.ptr, tc.line, targets, ineligible, unsupported)
			}
			if !gt.matchesDiagTarget(tc.wantMatch) {
				t.Errorf("guard %s@%d matchTargets=%v missing alias %q", tc.ptr, tc.line, gt.matchTargets, tc.wantMatch)
			}
		}

		// End-to-end deletion detection on the direct copy fixture via newTestFlowAnalyzer.
		copyDir := t.TempDir()
		writeTestFile(t, filepath.Join(copyDir, "go.mod"), "module example.com/copye2e\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(copyDir, "sample.go"), `package copye2e

type User struct{ Name string }
type Req struct{ User *User }

func DirectCopy(req *Req) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	u := req.User
	return u.Name
}
`)
		rep, err := runGuardDeletionPackages(copyDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(copye2e): %v", err)
		}
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 {
			t.Fatalf("copye2e report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Results)
		}

		// Ineligible copy cases:
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[84] == "" {
			t.Errorf("expected IneligibleCopyReassignedBeforeUse req.User (line 84) ineligible; got=%+v", ineligible)
		}
		if ineligByLine[96] != "subsequent dereference independently nil-guarded" {
			t.Errorf("IneligibleCopyIndependentlyGuarded req.User (line 96) reason = %q, want independently nil-guarded", ineligByLine[96])
		}
		if ineligByLine[110] != "only used in non-panicking operation" {
			t.Errorf("IneligibleCopyNonPanickingMethodVal req.User (line 110) reason = %q, want non-panicking operation", ineligByLine[110])
		}
		if ineligByLine[151] != "pass-only" {
			t.Errorf("UnsupportedPassOnly u (line 151) reason = %q, want pass-only", ineligByLine[151])
		}

		// Catch-all invariant: none of the unsupported patterns were silently dropped.
		if unsupported["non-inheritable-closure-only-deref"] != 1 {
			t.Errorf("unsupported[non-inheritable-closure-only-deref] = %d, want 1 (all=%v)", unsupported["non-inheritable-closure-only-deref"], unsupported)
		}
		if unsupported["untracked-subsequent-use"] != 1 {
			t.Errorf("unsupported[untracked-subsequent-use] = %d, want 1 (all=%v)", unsupported["untracked-subsequent-use"], unsupported)
		}
		if unsupported["complex-condition"] != 1 {
			t.Errorf("unsupported[complex-condition] = %d, want 1 (all=%v)", unsupported["complex-condition"], unsupported)
		}
	})

	t.Run("Finding 2: per-use branch-aware invalidation and package-var field call rule trigger BaselineConflicts", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/peruseinv\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package peruseinv

type User struct {
	Name  string
	Other string
}
type DB struct{ Host string }
type Config struct{ DB *DB }

var pkgCfg Config
var pkgUser *User

func decode(dst **User) { _ = dst }
func unrelatedCall()    {}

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

func PkgFieldWithUnrelatedCall() string {
	if pkgCfg.DB == nil {
		return ""
	}
	unrelatedCall()
	return pkgCfg.DB.Host
}

func BarePkgVarWithCall() string {
	if pkgUser == nil {
		return ""
	}
	unrelatedCall()
	return pkgUser.Name
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(peruseinv): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// PartialBaselineBranchStaysEligible (line 17): u.Name (line 22) invalidated=true, u.Other (line 24) invalidated=false!
		partial := byLine[17]
		if len(partial.postUses) != 2 {
			t.Fatalf("PartialBaselineBranchStaysEligible postUses = %+v, want 2", partial.postUses)
		}
		if !partial.postUses[0].invalidated || partial.postUses[1].invalidated {
			t.Errorf("PartialBaselineBranchStaysEligible postUses invalidated = [%v, %v], want [true, false]",
				partial.postUses[0].invalidated, partial.postUses[1].invalidated)
		}
		// PkgFieldWithUnrelatedCall (line 28): pkgCfg.DB.Host has invalidated=false!
		if byLine[28].allPostUsesInvalidated() {
			t.Errorf("PkgFieldWithUnrelatedCall (line 28) invalidated=true, want false (unrelated call does not invalidate field facts)")
		}
		// BarePkgVarWithCall (line 36): bare pkgUser ALSO has invalidated=false
		// (Policy §4: arbitrary unrelated calls do not invalidate bare package vars).
		if byLine[36].allPostUsesInvalidated() {
			t.Errorf("BarePkgVarWithCall (line 36) invalidated=true, want false")
		}

		// Faulty analyzer reports BOTH branches of PartialBaselineBranchStaysEligible,
		// PLUS PkgFieldWithUnrelatedCall, PLUS BarePkgVarWithCall in baseline:
		// ALL THREE MUST trigger BaselineConflicts (3) with Ineligible == 0!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_peruse",
				Doc:  "falsely reports clean branch and package-var uses in baseline",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(22) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" invalidated in cond branch`,
						})
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(24) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" falsely reported after returning branch`,
						})
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(32) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "pkgCfg.DB" falsely invalidated by unrelated call`,
						})
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(40) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "pkgUser" falsely invalidated by unrelated call`,
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(peruseinv): %v", err)
		}
		if rep.TotalGuards != 3 || rep.BaselineConflicts != 3 || rep.Ineligible != 0 {
			t.Fatalf("peruseinv report = Total:%d Conflicts:%d Ineligible:%d, want Total:3 Conflicts:3 Ineligible:0; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.BaselineConflicts, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
		for _, res := range rep.Results {
			if !res.BaselineConflict {
				t.Errorf("expected BaselineConflict=true for %+v", res.Site)
			}
		}
	})

	t.Run("Finding 3: stored-closure write summaries apply at invocation, not creation, and defer does not invalidate body", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/storedclosure\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package storedclosure

type User struct{ X int }

func run(fn func()) { fn() }

func EligibleResetInvokedAfterInit(u *User) int {
	reset := func() { u = nil }
	u = &User{X: 1}
	reset()
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleCopiedClosureInvoked(u *User) int {
	reset := func() { u = nil }
	f2 := reset
	u = &User{X: 1}
	f2()
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleStoredClosurePassedToCall(u *User) int {
	reset := func() { u = nil }
	u = &User{X: 1}
	run(reset)
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleBranchJoinedClosure(cond bool, u *User) int {
	var f func()
	if cond {
		f = func() { u = nil }
	} else {
		f = func() {}
	}
	u = &User{X: 1}
	f()
	if u == nil {
		return 0
	}
	return u.X
}

func IneligibleUninvokedStoredClosure() int {
	u := &User{X: 1}
	f := func() { u = nil }
	_ = f
	if u == nil {
		return 0
	}
	return u.X
}

func IneligibleReassignedStoredClosure() int {
	u := &User{X: 1}
	f := func() { u = nil }
	f = func() {}
	f()
	if u == nil {
		return 0
	}
	return u.X
}

func IneligibleDeferredStoredClosure() int {
	u := &User{X: 1}
	reset := func() { u = nil }
	defer reset()
	if u == nil {
		return 0
	}
	return u.X
}

func PostGuardStoredClosureInvalidates(u *User) int {
	reset := func() { u = nil }
	if u == nil {
		return 0
	}
	reset()
	return u.X
}

func PostGuardDeferredClosureDoesNotInvalidate(u *User) int {
	reset := func() { u = nil }
	if u == nil {
		return 0
	}
	defer reset()
	return u.X
}

func PostGuardUninvokedClosureDoesNotInvalidate(u *User) int {
	if u == nil {
		return 0
	}
	f := func() { u = nil }
	_ = f
	return u.X
}

func PostGuardGoClosureInvalidates(u *User) int {
	reset := func() { u = nil }
	if u == nil {
		return 0
	}
	go reset()
	return u.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(storedclosure): %v", err)
		}
		// Eligible targets: 4 pre-guard invoked/passed/joined + 4 post-guard = 8.
		// Ineligible: IneligibleUninvokedStoredClosure, IneligibleReassignedStoredClosure, IneligibleDeferredStoredClosure = 3.
		if len(targets) != 8 || len(ineligible) != 3 {
			t.Fatalf("storedclosure targets=%d ineligible=%d, want 8 and 3; targets=%+v; ineligible=%+v",
				len(targets), len(ineligible), targets, ineligible)
		}
		for _, ig := range ineligible {
			if !strings.Contains(ig.Reason, "non-nil origin") {
				t.Errorf("unexpected ineligible reason for %+v: %q", ig.Site, ig.Reason)
			}
		}

		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// PostGuardStoredClosureInvalidates (line 86): invalidated=true!
		if !byLine[86].allPostUsesInvalidated() {
			t.Errorf("PostGuardStoredClosureInvalidates (line 86) invalidated=false, want true")
		}
		// PostGuardDeferredClosureDoesNotInvalidate (line 95): invalidated=false!
		if byLine[95].allPostUsesInvalidated() {
			t.Errorf("PostGuardDeferredClosureDoesNotInvalidate (line 95) invalidated=true, want false")
		}
		// PostGuardUninvokedClosureDoesNotInvalidate (line 103): invalidated=false!
		if byLine[103].allPostUsesInvalidated() {
			t.Errorf("PostGuardUninvokedClosureDoesNotInvalidate (line 103) invalidated=true, want false")
		}
		// PostGuardGoClosureInvalidates (line 113): invalidated=true!
		if !byLine[113].allPostUsesInvalidated() {
			t.Errorf("PostGuardGoClosureInvalidates (line 113) invalidated=false, want true")
		}

		// End-to-end check on isolated (a), (b), (c) fixtures from Finding 3:
		// (a) reset := func() { u = nil }; u = &User{}; reset(); if u == nil { return }; _ = u.X -> Eligible & Detected!
		// (b) reset := func() { u = nil }; if u == nil { return }; reset(); _ = u.X -> baseline NG004 becomes Ineligible ("already reported in baseline"), NOT BaselineConflict!
		// (c) u := &User{}; f := func() { u = nil }; _ = f; if u == nil { return }; _ = u.X -> Ineligible ("non-nil origin")!
		e2eDir := t.TempDir()
		writeTestFile(t, filepath.Join(e2eDir, "go.mod"), "module example.com/closuree2e\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(e2eDir, "sample.go"), `package closuree2e

type User struct{ X int }

func CaseA(u *User) int {
	reset := func() { u = nil }
	u = &User{X: 1}
	reset()
	if u == nil {
		return 0
	}
	return u.X
}

func CaseB(u *User) int {
	reset := func() { u = nil }
	if u == nil {
		return 0
	}
	reset()
	return u.X
}

func CaseC() int {
	u := &User{X: 1}
	f := func() { u = nil }
	_ = f
	if u == nil {
		return 0
	}
	return u.X
}
`)
		mockFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "mock_stored_closure",
				Doc:  "reports CaseB baseline NG004 and CaseA on guard deletion",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// CaseB line 21: `\treturn u.X` -> col 9 (offset 8) always reported in baseline.
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(21) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" guard invalidated by reset()`,
						})
						// CaseA line 9 deleted -> line 12 `\treturn u.X` (col 9) exposed.
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok || tf.Line(ifStmt.Pos()) != 9 {
								return true
							}
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(12) + 8,
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `pointer "u" is unguarded`,
								})
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(e2eDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, mockFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closuree2e): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Ineligible != 2 || rep.Errors != 0 {
			t.Fatalf("closuree2e report = Total:%d Detected:%d Missed:%d Conflicts:%d Ineligible:%d Errors:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Ineligible, rep.Errors, rep.Results, rep.IneligibleGuards)
		}
		reasons := map[int]string{}
		for _, ig := range rep.IneligibleGuards {
			reasons[ig.Site.Line] = ig.Reason
		}
		if reasons[17] != "already reported in baseline" {
			t.Errorf("CaseB (line 17) reason = %q, want already reported in baseline", reasons[17])
		}
		if !strings.Contains(reasons[28], "non-nil origin") {
			t.Errorf("CaseC (line 28) reason = %q, want non-nil origin", reasons[28])
		}
	})

	t.Run("Finding 4: unified guaranteed-non-nil RHS for field/index/star writes and separated &u addrAliases", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/unifiedrhs\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package unifiedrhs

type Inner struct{ V int }
type User struct {
	X     int
	Inner *Inner
}

func decode(dst **User) { _ = dst }

func IneligibleStarWriteGuaranteedNonNil(u *User) int {
	q := &u
	if u == nil {
		return 0
	}
	*q = &User{X: 1}
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleStarWriteGuaranteedNonNilInvalidatesDeeper(u *User) int {
	q := &u
	if u == nil {
		return 0
	}
	if u.Inner == nil {
		return 0
	}
	*q = &User{X: 1}
	if u.Inner == nil {
		return 0
	}
	return u.Inner.V
}

func IndexWriteGuaranteedNonNilPreservesSameLevel(items []*User, i, j int) int {
	if items[i] == nil {
		return 0
	}
	items[j] = &User{X: 1}
	return items[i].X
}

func IndexWriteGuaranteedNonNilInvalidatesDeeper(items []*User, i, j int) int {
	if items[i] == nil {
		return 0
	}
	if items[i].Inner == nil {
		return 0
	}
	items[j] = &User{X: 1}
	return items[i].Inner.V
}

func IneligibleUnusedAddrTakenDoesNotClearGuard(u *User) int {
	if u == nil {
		return 0
	}
	q := &u
	_ = q
	if u == nil {
		return 0
	}
	return u.X
}

func EligibleAddrAliasPassedToCallClearsGuard(u *User) int {
	if u == nil {
		return 0
	}
	q := &u
	decode(q)
	if u == nil {
		return 0
	}
	return u.X
}

func DeferAddrTakenDoesNotInvalidate(u *User) int {
	if u == nil {
		return 0
	}
	defer decode(&u)
	return u.X
}

func BranchJoinedAddrAliasAndLoopCall(cond bool, n int, u, v *User) int {
	if u == nil || v == nil {
		return 0
	}
	var q **User
	if cond {
		q = &u
	} else {
		q = &v
	}
	decode(q)
	for i := 0; i < n; i++ {
		decode(&u)
	}
	if u == nil {
		return 0
	}
	if v == nil {
		return 0
	}
	return u.X + v.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(unifiedrhs): %v", err)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		// IneligibleStarWriteGuaranteedNonNil 2nd guard (line 17): dominated!
		if ineligByLine[17] != "already guarded by dominating nil check" {
			t.Errorf("IneligibleStarWriteGuaranteedNonNil 2nd guard (line 17) = %q, want dominating nil check (all=%+v)", ineligByLine[17], ineligible)
		}
		// IneligibleUnusedAddrTakenDoesNotClearGuard 2nd guard (line 63): dominated!
		if ineligByLine[63] != "already guarded by dominating nil check" {
			t.Errorf("IneligibleUnusedAddrTakenDoesNotClearGuard 2nd guard (line 63) = %q, want dominating nil check (all=%+v)", ineligByLine[63], ineligible)
		}

		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// EligibleStarWriteGuaranteedNonNilInvalidatesDeeper 2nd u.Inner guard (line 32): Eligible!
		if _, ok := byLine[32]; !ok {
			t.Errorf("expected EligibleStarWriteGuaranteedNonNilInvalidatesDeeper 2nd u.Inner (line 32) eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// EligibleAddrAliasPassedToCallClearsGuard 2nd guard (line 75): Eligible!
		if _, ok := byLine[75]; !ok {
			t.Errorf("expected EligibleAddrAliasPassedToCallClearsGuard 2nd u (line 75) eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// IndexWriteGuaranteedNonNilPreservesSameLevel (line 39): invalidated=false!
		if byLine[39].allPostUsesInvalidated() {
			t.Errorf("IndexWriteGuaranteedNonNilPreservesSameLevel (line 39) invalidated=true, want false")
		}
		// IndexWriteGuaranteedNonNilInvalidatesDeeper (line 50): invalidated=true!
		if !byLine[50].allPostUsesInvalidated() {
			t.Errorf("IndexWriteGuaranteedNonNilInvalidatesDeeper (line 50) invalidated=false, want true")
		}
		// DeferAddrTakenDoesNotInvalidate (line 82): invalidated=false!
		if byLine[82].allPostUsesInvalidated() {
			t.Errorf("DeferAddrTakenDoesNotInvalidate (line 82) invalidated=true, want false")
		}
		// BranchJoinedAddrAliasAndLoopCall: both u (line 103) and v (line 106) eligible after decode(q) & loop decode(&u)!
		if _, ok := byLine[103]; !ok {
			t.Errorf("expected BranchJoinedAddrAliasAndLoopCall u (line 103) eligible; targets=%+v", targets)
		}
		if _, ok := byLine[106]; !ok {
			t.Errorf("expected BranchJoinedAddrAliasAndLoopCall v (line 106) eligible; targets=%+v", targets)
		}

		// Faulty baseline analyzer reporting IndexWriteGuaranteedNonNilPreservesSameLevel (line 43)
		// AND IndexWriteGuaranteedNonNilInvalidatesDeeper (line 54):
		// - line 39 (`items[i]`) MUST record BaselineConflict (invalidated=false)!
		// - line 50 (`items[i].Inner`) becomes Ineligible ("already reported in baseline")!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_index_rhs",
				Doc:  "reports both items[i].X and items[i].Inner.V in baseline",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(43) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "items[i]" falsely invalidated`,
						})
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(54) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "items[i].Inner" invalidated`,
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(unifiedrhs): %v", err)
		}
		if rep.BaselineConflicts != 1 {
			t.Fatalf("unifiedrhs BaselineConflicts = %d, want 1; results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		foundDeeperIneligible := false
		for _, ig := range rep.IneligibleGuards {
			if ig.Site.Line == 50 && ig.Reason == "already reported in baseline" {
				foundDeeperIneligible = true
			}
		}
		if !foundDeeperIneligible {
			t.Errorf("expected items[i].Inner (line 50) already reported in baseline; ineligible=%+v", rep.IneligibleGuards)
		}
	})

	t.Run("Finding 5: loop-exit facts for cond-false edge and break edges", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/loopexit\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package loopexit

type User struct{ X int }
type Conn struct{ X int }

func next() *User          { return &User{X: 1} }
func dial() (*Conn, error) { return &Conn{X: 1}, nil }

func IneligibleForCondFalseNonNil(u *User) int {
	for u == nil {
		u = next()
	}
	if u == nil {
		return 0
	}
	return u.X
}

func IneligibleInfiniteForErrBreakNonNil() int {
	var c *Conn
	var err error
	for {
		c, err = dial()
		if err == nil {
			break
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}

func EligibleBreakExitsWithNil(n int, c *Conn) int {
	for i := 0; i < n; i++ {
		if c == nil {
			break
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}

func EligibleSecondBreakExitsUnchecked(abort bool) int {
	var c *Conn
	var err error
	for {
		c, err = dial()
		if err == nil {
			break
		}
		if abort {
			break
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}

func IneligibleLabeledBreakFromSwitch(kind int) int {
	var c *Conn
outer:
	for {
		switch kind {
		case 1:
			c = &Conn{X: 1}
			break outer
		default:
			break
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}

func EligibleInnerLoopBreakDoesNotLeakToOuter(c *Conn) int {
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			if c != nil {
				break
			}
		}
	}
	if c == nil {
		return 0
	}
	return c.X
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(loopexit): %v", err)
		}
		// Eligible:
		// - EligibleBreakExitsWithNil (line 40)
		// - EligibleSecondBreakExitsUnchecked (line 58)
		// - EligibleInnerLoopBreakDoesNotLeakToOuter (line 90)
		// Ineligible:
		// - IneligibleForCondFalseNonNil (line 13: already guarded by dominating nil check)
		// - IneligibleInfiniteForErrBreakNonNil (line 28: pointer from error-checked (T, error) call)
		// - IneligibleLabeledBreakFromSwitch (line 76: non-nil origin)
		// Unsupported:
		// - `if c == nil { break }` inside EligibleBreakExitsWithNil (non-return-exit: 1)
		if len(targets) != 3 {
			t.Fatalf("loopexit targets len=%d, want 3; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		gotLines := []int{targets[0].site.Line, targets[1].site.Line, targets[2].site.Line}
		wantLines := []int{40, 58, 90}
		if !slices.Equal(gotLines, wantLines) {
			t.Errorf("loopexit eligible lines = %v, want %v", gotLines, wantLines)
		}
		if len(ineligible) != 3 {
			t.Fatalf("loopexit ineligible len=%d, want 3; got=%+v", len(ineligible), ineligible)
		}
		ineligByLine := map[int]string{}
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[13] != "already guarded by dominating nil check" {
			t.Errorf("IneligibleForCondFalseNonNil (line 13) reason = %q, want dominating nil check", ineligByLine[13])
		}
		if ineligByLine[28] != "pointer from error-checked (T, error) call" {
			t.Errorf("IneligibleInfiniteForErrBreakNonNil (line 28) reason = %q, want error-checked (T, error) call", ineligByLine[28])
		}
		if !strings.Contains(ineligByLine[76], "non-nil origin") {
			t.Errorf("IneligibleLabeledBreakFromSwitch (line 76) reason = %q, want non-nil origin", ineligByLine[76])
		}
		if unsupported["non-return-exit"] != 1 {
			t.Errorf("loopexit unsupported = %v, want non-return-exit=1", unsupported)
		}
	})

	t.Run("edge cases: nested closure/defer/channel/loop-body bindings, post-guard branch joins, and goto fallback", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/edgecov\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package edgecov

type User struct{ X int }
type Req struct{ User *User }
type Holder struct {
	Ptr **User
	CB  func()
}
type Cfg struct{ U *User }

func (c *Cfg) Reload() { c.U = nil }

func decode(dst **User)      { _ = dst }
func logVal(v int)           { _ = v }
func run(fn func())          { fn() }
func next() *User            { return &User{X: 1} }
func sinkPtr(fn func())      { _ = fn }

func PostGuardClosureDeferAndNonNil(u, v *User, cond bool, ch chan<- **User, fch chan<- func(), h *Holder, users []*User) int {
	if h == nil || u == nil || v == nil {
		return 0
	}
	if u == nil {
		return 0
	}
	return u.X
}

func PostGuardBranchJoinedClosuresAndAddrs(cond bool, u, v *User, ch chan<- **User, h *Holder, items []*User, i int) int {
	if h == nil {
		return 0
	}
	if u == nil {
		return 0
	}
	var f func()
	var q **User
	if cond {
		f = func() {
			defer func() { u = nil }()
		}
		q = &u
	} else {
		f = func() { u = &User{X: 2} }
		q = &v
	}
	f()
	decode(q)
	ch <- &u
	_ = Holder{Ptr: &u}
	h.Ptr = &u
	_ = items[i]
	return u.X
}

func PostGuardClosureNonNilOnlyPreservesGuard(u *User) int {
	if u == nil {
		return 0
	}
	keep := func() { u = &User{X: 3} }
	keep()
	return u.X
}

func PostGuardNestedDeferArgCallInvalidates(u *User) int {
	reset := func() int {
		u = nil
		return 1
	}
	if u == nil {
		return 0
	}
	defer logVal(reset())
	return u.X
}

func PreGuardChannelAndSelectorClosureAndMethodVal(fch chan<- func(), h *Holder, cfg Cfg) int {
	if h == nil {
		return 0
	}
	u := &User{X: 1}
	reset := func() { u = nil }
	fch <- reset
	if u == nil {
		return 0
	}
	v := &User{X: 2}
	h.CB = func() { v = nil }
	h.CB()
	if v == nil {
		return 0
	}
	if cfg.U == nil {
		return 0
	}
	rel := cfg.Reload
	rel()
	if cfg.U == nil {
		return 0
	}
	return u.X + v.X + cfg.U.X
}

func LoopBodyVarDeclClosureAndAddr(n int, ch chan<- **User, h *Holder) int {
	if h == nil {
		return 0
	}
	u := &User{X: 1}
	v := &User{X: 2}
	w := &User{X: 3}
	for i := 0; i < n; i++ {
		var r = func() { u = nil }
		r2 := r
		r2()
		var q = &v
		q2 := q
		decode(q2)
		run(func() { w = nil })
		ch <- &w
		_ = Holder{Ptr: &w}
		h.Ptr = &w
		defer logVal(func() int { return 0 }())
	}
	if u == nil {
		return 0
	}
	if v == nil {
		return 0
	}
	if w == nil {
		return 0
	}
	return u.X + v.X + w.X
}

func PostGuardLoopWithIncDecAndRange(u *User, items []*User, i int, users []*User) int {
	if items[i] == nil {
		return 0
	}
	for k := 0; k < 2; k++ {
		_ = items[i].X
		i++
	}
	if u == nil {
		return 0
	}
	for _, u = range users {
		_ = u.X
	}
	return 0
}

func GotoLoopConservativeFallback(u *User, flag bool) int {
	if flag {
		goto after
	}
	for u == nil {
		u = next()
	}
after:
	_ = flag
	if u == nil {
		return 0
	}
	return u.X
}

func CopyAllReassignedAndAllGuarded(req *Req) int {
	if req == nil {
		return 0
	}
	if req.User == nil {
		return 0
	}
	u := req.User
	u = &User{X: 1}
	req.User = &User{X: 2}
	_ = u.X + req.User.X
	return 0
}

func CopyBothGuarded(req *Req) int {
	if req == nil {
		return 0
	}
	if req.User == nil {
		return 0
	}
	var u = req.User
	if u == nil {
		return 0
	}
	if req.User == nil {
		return 0
	}
	return u.X + req.User.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(edgecov): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// PostGuardBranchJoinedClosuresAndAddrs u (line 33): invalidated=true!
		if !byLine[33].allPostUsesInvalidated() {
			t.Errorf("PostGuardBranchJoinedClosuresAndAddrs (line 33) invalidated=false, want true")
		}
		// PostGuardClosureNonNilOnlyPreservesGuard u (line 57): invalidated=false!
		if byLine[57].allPostUsesInvalidated() {
			t.Errorf("PostGuardClosureNonNilOnlyPreservesGuard (line 57) invalidated=true, want false")
		}
		// PostGuardNestedDeferArgCallInvalidates u (line 70): invalidated=true!
		if !byLine[70].allPostUsesInvalidated() {
			t.Errorf("PostGuardNestedDeferArgCallInvalidates (line 70) invalidated=false, want true")
		}
		// PreGuardChannelAndSelectorClosureAndMethodVal: u (84), v (90), 2nd cfg.U (98) ALL eligible!
		for _, line := range []int{84, 90, 98} {
			if _, ok := byLine[line]; !ok {
				t.Errorf("expected PreGuardChannelAndSelectorClosureAndMethodVal guard at line %d eligible; targets=%+v; ineligible=%+v", line, targets, ineligible)
			}
		}
		// LoopBodyVarDeclClosureAndAddr: u (124), v (127), w (130) ALL eligible!
		for _, line := range []int{124, 127, 130} {
			if _, ok := byLine[line]; !ok {
				t.Errorf("expected LoopBodyVarDeclClosureAndAddr guard at line %d eligible; targets=%+v; ineligible=%+v", line, targets, ineligible)
			}
		}
		// PostGuardLoopWithIncDecAndRange: items[i] (137) and u (144) invalidated=true!
		if !byLine[137].allPostUsesInvalidated() || !byLine[144].allPostUsesInvalidated() {
			t.Errorf("PostGuardLoopWithIncDecAndRange invalidated=[%v,%v], want [true,true]",
				byLine[137].allPostUsesInvalidated(), byLine[144].allPostUsesInvalidated())
		}
		// GotoLoopConservativeFallback (line 162): stays eligible because goto disables loop-exit non-nil fact!
		if _, ok := byLine[162]; !ok {
			t.Errorf("expected GotoLoopConservativeFallback guard at line 162 eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// CopyAllReassignedAndAllGuarded (line 172): Ineligible ("reassigned to address-of expression")!
		// CopyBothGuarded (line 186): Ineligible ("redundant before subsequent nil check")!
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if !strings.Contains(ineligByLine[172], "reassigned to address-of expression") {
			t.Errorf("CopyAllReassignedAndAllGuarded (line 172) reason = %q, want reassigned to address-of expression", ineligByLine[172])
		}
		if ineligByLine[186] != "redundant before subsequent nil check" {
			t.Errorf("CopyBothGuarded (line 186) reason = %q, want redundant before subsequent nil check", ineligByLine[186])
		}
	})
}

func TestTailGuardsCompoundExitsErrorsAsSubPathsSyncIIFEsAndOriginRules(t *testing.T) {
	t.Run("Finding 1: loop tail guards, uses after enclosing blocks, and flow-sensitive back-edge invalidation", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/tailguards\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package tailguards

import "errors"

type Node struct {
	Val  int
	Next *Node
}

type User struct{ X int }
type Req struct{ User *User }
type ErrInner struct{ Code int }
type MyErr struct{ Inner *ErrInner }

func (e *MyErr) Error() string { return "err" }

func LinkedListIdiom(n *Node) int {
	if n == nil {
		return 0
	}
	for {
		_ = n.Val
		n = n.Next
		if n == nil {
			return 1
		}
	}
}

func LinkedListContinueBeforeTailGuard(n *Node, skip bool) int {
	if n == nil {
		return 0
	}
	for {
		_ = n.Val
		n = n.Next
		if skip {
			continue
		}
		if n == nil {
			return 1
		}
	}
}

func RangeLoopWithTailGuard(items []int, n *Node) int {
	if n == nil {
		return 0
	}
	for range items {
		_ = n.Val
		n = n.Next
		if n == nil {
			return 1
		}
	}
	return 0
}

func LoopRestoredNonNilAndSwitchGuard(n *Node, kind int) int {
	if n == nil {
		return 0
	}
	for {
		_ = n.Val
		n = n.Next
		switch {
		case n == nil:
			return 1
		default:
			if kind == 0 {
				n = &Node{Val: 2}
			}
		}
	}
}

func LabeledContinueInvalidatesBackEdge(n *Node, skip bool) int {
	if n == nil {
		return 0
	}
outer:
	for {
		_ = n.Val
		n = n.Next
		for i := 0; i < 1; i++ {
			if skip {
				continue outer
			}
		}
		if n == nil {
			return 1
		}
	}
}

func UseAfterEnclosingBlock(cond bool, u *User) int {
	if cond {
		if u == nil {
			return 0
		}
	}
	return u.X
}

func FallthroughUseAfterBlock(kind int, u *User) int {
	switch kind {
	case 1:
		if u == nil {
			return 0
		}
		fallthrough
	case 2:
		return u.X
	}
	return 0
}

func UnreachableOuterUseNotUnsupported(a, b bool, u *User) int {
	if a {
		if b {
			if u == nil {
				return 0
			}
		}
		return 0
	}
	return u.X
}

func LoopPrefixErrorsAsAndSwitchVariants(req *Req, t *MyErr, err error, v any, kind int, flag bool) int {
	if req == nil {
		return 0
	}
	if req.User == nil {
		return 0
	}
	for ; flag; req = (&Req{User: &User{X: 1}}) {
		_ = req.User.X
		req = nil
		if req == nil {
			break
		}
		{
			switch kind {
			case 1, 2:
				fallthrough
			case 3:
				break
			}
		}
		switch v.(type) {
		case int:
			if req.User == nil {
				return 1
			}
		default:
			return 2
		}
	}
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	for i := 0; i < 2; i++ {
		_ = t.Inner.Code
		if errors.As(err, &t) {
			_ = 1
		}
	}
	return 0
}

func LoopWithGotoConservative(n *Node, items []int) int {
	if false {
		goto end
	}
	if n == nil {
		return 0
	}
	for {
		_ = n.Val
		n = n.Next
		if n == nil {
			return 1
		}
	}
end:
	for range items {
		_ = items
	}
	return 0
}

func InLoopInnerIfUseAndTailCond(n *Node, cond bool) int {
	for n.Val > 0 {
		if cond {
			if n == nil {
				return 0
			}
		}
		n = n.Next
		if n == nil {
			return 1
		}
	}
	return 0
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(tailguards): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// Pre-loop guards:
		// - LinkedListIdiom (line 18): invalidated=false (tail guard exits before back-edge!)
		// - LinkedListContinueBeforeTailGuard (line 31): invalidated=true (continue skips tail guard!)
		// - RangeLoopWithTailGuard (line 47): invalidated=false
		// - LoopRestoredNonNilAndSwitchGuard (line 61): invalidated=false (tagless switch case n==nil returns!)
		// - LabeledContinueInvalidatesBackEdge (line 79): invalidated=true (labeled continue skips tail guard!)
		// - LoopPrefixErrorsAsAndSwitchVariants t.Inner (line 164): invalidated=true (errors.As in loop body!)
		// - LoopWithGotoConservative (line 180): invalidated=true (goto fallback!)
		if byLine[18].allPostUsesInvalidated() {
			t.Errorf("LinkedListIdiom (line 18) invalidated=true, want false")
		}
		if !byLine[31].allPostUsesInvalidated() {
			t.Errorf("LinkedListContinueBeforeTailGuard (line 31) invalidated=false, want true")
		}
		if byLine[47].allPostUsesInvalidated() {
			t.Errorf("RangeLoopWithTailGuard (line 47) invalidated=true, want false")
		}
		if byLine[61].allPostUsesInvalidated() {
			t.Errorf("LoopRestoredNonNilAndSwitchGuard (line 61) invalidated=true, want false")
		}
		if !byLine[79].allPostUsesInvalidated() {
			t.Errorf("LabeledContinueInvalidatesBackEdge (line 79) invalidated=false, want true")
		}
		if !byLine[164].allPostUsesInvalidated() {
			t.Errorf("LoopPrefixErrorsAsAndSwitchVariants t.Inner (line 164) invalidated=false, want true")
		}
		if !byLine[180].allPostUsesInvalidated() {
			t.Errorf("LoopWithGotoConservative (line 180) invalidated=false, want true")
		}
		// Enclosing-block and loop-back-edge guards are evaluated instead of dropped as Unsupported:
		// - Eligible tail guards: lines 24 (LinkedListIdiom), 53 (RangeLoopWithTailGuard), 186 (LoopWithGotoConservative)
		// - Ineligible non-dominating/reassigned/pre-deref: lines 40, 91, 99, 109, 154, 200, 205
		// - UnreachableOuterUseNotUnsupported (line 122) MUST NOT be counted!
		for _, tailLine := range []int{24, 53, 186} {
			if _, ok := byLine[tailLine]; !ok {
				t.Errorf("expected tail guard at line %d to be Eligible", tailLine)
			}
		}

		// Faulty baseline reporting `_ = n.Val` in LinkedListIdiom (line 22) MUST trigger BaselineConflicts == 2
		// (both pre-loop guard at line 18 and tail guard at line 24)!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_tailguard",
				Doc:  "falsely reports clean linked-list deref in baseline",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 22: `\t\t_ = n.Val` -> offset 6
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(22) + 6,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "n" falsely invalidated in linked list`,
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(tailguards): %v", err)
		}
		if rep.BaselineConflicts != 2 {
			t.Fatalf("tailguards BaselineConflicts = %d, want 2; results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 2: unified recursive blockExitsEarly handles compound guard bodies and exiting branches", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/compoundexit\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package compoundexit

type User struct {
	A    string
	B    string
	Name string
}

func CompoundIfElseGuardBody(v bool, u *User) int {
	if u == nil {
		if v {
			return 1
		} else {
			return 2
		}
	}
	return len(u.Name)
}

func CompoundNestedBlockAndSwitchGuardBody(kind int, u *User) int {
	if u == nil {
		switch kind {
		case 1:
			return 1
		case 2:
			fallthrough
		default:
			panic("nil")
		}
	}
	return len(u.Name)
}

func CompoundTypeSwitchAndBlockGuardBody(v any, u *User) int {
	if u == nil {
		{
			switch v.(type) {
			case int:
				return 1
			default:
				return 2
			}
		}
	}
	return len(u.Name)
}

func CompoundMixedContinueIsNonReturnExit(v bool, users []*User) int {
	total := 0
	for _, u := range users {
		if u == nil {
			if v {
				return total
			} else {
				continue
			}
		}
		total += len(u.Name)
	}
	return total
}

func CompoundExitingBranchKeepsCleanAfter(c, x bool, u, alt *User) string {
	if u == nil {
		return ""
	}
	if c {
		u = alt
		if x {
			return u.A
		} else {
			return u.B
		}
	}
	return u.Name
}

func CompoundExitingSwitchBranchKeepsCleanAfter(c bool, kind int, u, alt *User) string {
	if u == nil {
		return ""
	}
	if c {
		u = alt
		switch kind {
		case 1:
			return u.A
		default:
			return u.B
		}
	}
	return u.Name
}
`)
		targets, _, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(compoundexit): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// Compound guard bodies at lines 10, 21, 35 MUST all be admitted as eligible!
		for _, line := range []int{10, 21, 35} {
			if _, ok := byLine[line]; !ok {
				t.Errorf("expected compound guard at line %d to be eligible; targets=%+v; unsupported=%v", line, targets, unsupported)
			}
		}
		// Mixed return/continue guard at line 51 -> non-return-exit!
		if unsupported["non-return-exit"] != 1 {
			t.Errorf("unsupported[non-return-exit] = %d, want 1 (all=%v)", unsupported["non-return-exit"], unsupported)
		}
		// CompoundExitingBranchKeepsCleanAfter (line 64) and CompoundExitingSwitchBranchKeepsCleanAfter (line 79):
		// `u.Name` after the exiting `if c` branch MUST have invalidated=false!
		if byLine[64].allPostUsesInvalidated() {
			t.Errorf("CompoundExitingBranchKeepsCleanAfter (line 64) invalidated=true, want false")
		}
		if byLine[79].allPostUsesInvalidated() {
			t.Errorf("CompoundExitingSwitchBranchKeepsCleanAfter (line 79) invalidated=true, want false")
		}

		// End-to-end recall with test flow analyzer: all 5 eligible guards detected!
		flowRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(compoundexit, flow): %v", err)
		}
		if flowRep.TotalGuards != 5 || flowRep.Detected != 5 || flowRep.Missed != 0 || flowRep.Errors != 0 {
			t.Fatalf("compoundexit flow report = Total:%d Detected:%d Missed:%d Errors:%d; results=%+v",
				flowRep.TotalGuards, flowRep.Detected, flowRep.Missed, flowRep.Errors, flowRep.Results)
		}

		// Faulty baseline reporting `u.Name` after the compound-exiting `if c` branches
		// (lines 75 and 91) MUST produce BaselineConflicts == 2!
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_compoundexit",
				Doc:  "falsely reports clean derefs after compound-exiting branches",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 75: `\treturn u.Name` -> offset 8
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(75) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" falsely invalidated after if/else exit`,
						})
						// Line 91: `\treturn u.Name` -> offset 8
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(91) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "u" falsely invalidated after switch exit`,
						})
					}
					return nil, nil
				},
			}, nil
		}
		conflictRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(compoundexit, faulty): %v", err)
		}
		if conflictRep.BaselineConflicts != 2 {
			t.Fatalf("compoundexit BaselineConflicts = %d, want 2; results=%+v; ineligible=%+v",
				conflictRep.BaselineConflicts, conflictRep.Results, conflictRep.IneligibleGuards)
		}
	})

	t.Run("Finding 3: errors.As(err, &t) kills strict sub-paths t.* on true branch and unchecked calls, preserves on false", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/errorsassub\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package errorsassub

import "errors"

type I struct{ X int }
type E struct {
	Msg   string
	Inner *I
}

func (e *E) Error() string { return e.Msg }

func PostGuardErrorsAsTrueInvalidatesSubPath(err error, t *E) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if errors.As(err, &t) {
		return t.Inner.X
	}
	return 0
}

func PostGuardErrorsAsFalsePreservesSubPath(err error, t *E) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if !errors.As(err, &t) {
		return t.Inner.X
	}
	return 0
}

func ForwardErrorsAsTrueKillsSubPathOrigin(err error) int {
	t := &E{Inner: &I{X: 1}}
	if errors.As(err, &t) {
		if t.Inner == nil {
			return 0
		}
		return t.Inner.X
	}
	return 0
}

func ForwardErrorsAsFalsePreservesSubPathOrigin(err error) int {
	t := &E{Inner: &I{X: 1}}
	if !errors.As(err, &t) {
		if t.Inner == nil {
			return 0
		}
		return t.Inner.X
	}
	return 0
}

func UncheckedErrorsAsKillsSubPathKeepsBare(err error) int {
	t := &E{Inner: &I{X: 1}}
	_ = errors.As(err, &t)
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	return t.Inner.X
}

func ShortCircuitAndSwitchErrorsAs(err error, t *E, flag bool) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if flag && errors.As(err, &t) == true {
		return t.Inner.X
	}
	switch {
	case !errors.As(err, &t):
		return t.Inner.X
	}
	return 0
}

func ShortCircuitFallthroughInvalidates(err error, t *E, flag bool) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if flag && errors.As(err, &t) && t.Inner.X > 0 {
		return 1
	}
	return t.Inner.X
}

func ShortCircuitFallthroughInvalidatesNoDeref(err error, t *E, flag, other bool) int {
	if t == nil {
		return 0
	}
	if t.Inner == nil {
		return 0
	}
	if flag && errors.As(err, &t) && other {
		return 1
	}
	return t.Inner.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(errorsassub): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		// (a) PostGuardErrorsAsTrueInvalidatesSubPath (line 17): t.Inner invalidated=true!
		if !byLine[17].allPostUsesInvalidated() {
			t.Errorf("PostGuardErrorsAsTrueInvalidatesSubPath (line 17) invalidated=false, want true")
		}
		// (a-false) PostGuardErrorsAsFalsePreservesSubPath (line 30): t.Inner invalidated=false!
		if byLine[30].allPostUsesInvalidated() {
			t.Errorf("PostGuardErrorsAsFalsePreservesSubPath (line 30) invalidated=true, want false")
		}
		// (b) ForwardErrorsAsTrueKillsSubPathOrigin (line 42): t.Inner is ELIGIBLE!
		if _, ok := byLine[42]; !ok {
			t.Errorf("ForwardErrorsAsTrueKillsSubPathOrigin (line 42) expected eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// (c) ForwardErrorsAsFalsePreservesSubPathOrigin (line 53): t.Inner is INELIGIBLE (non-nil origin)!
		if !strings.Contains(ineligByLine[53], "non-nil origin") {
			t.Errorf("ForwardErrorsAsFalsePreservesSubPathOrigin (line 53) reason = %q, want non-nil origin", ineligByLine[53])
		}
		// (d) UncheckedErrorsAsKillsSubPathKeepsBare: bare t (line 64) INELIGIBLE, t.Inner (line 67) ELIGIBLE!
		if !strings.Contains(ineligByLine[64], "non-nil origin") {
			t.Errorf("UncheckedErrorsAsKillsSubPathKeepsBare bare t (line 64) reason = %q, want non-nil origin", ineligByLine[64])
		}
		if _, ok := byLine[67]; !ok {
			t.Errorf("UncheckedErrorsAsKillsSubPathKeepsBare t.Inner (line 67) expected eligible; targets=%+v; ineligible=%+v", targets, ineligible)
		}
		// (e) ShortCircuitAndSwitchErrorsAs (line 77): first use (line 81, true branch of flag && errors.As==true)
		// invalidated=true; fallthrough preserves t.Inner so second use (line 85, on !errors.As case) invalidated=false!
		sc := byLine[77]
		if len(sc.postUses) != 2 || !sc.postUses[0].invalidated || sc.postUses[1].invalidated {
			t.Errorf("ShortCircuitAndSwitchErrorsAs (line 77) postUses = %+v, want [invalidated=true, invalidated=false]", sc.postUses)
		}
		// (f) ShortCircuitFallthroughInvalidates (line 94): `errors.As && t.Inner.X > 0` invalidates t.Inner
		// at line 97 (invalidated=true), while panicking deref `t.Inner.X` propagates t.Inner non-nil onto
		// the fallthrough path at line 100 (invalidated=false per Policy §5).
		sf := byLine[94]
		if len(sf.postUses) != 2 || !sf.postUses[0].invalidated || sf.postUses[1].invalidated {
			t.Errorf("ShortCircuitFallthroughInvalidates (line 94) postUses = %+v, want [invalidated=true, invalidated=false]", sf.postUses)
		}
		// (f2) ShortCircuitFallthroughInvalidatesNoDeref (line 107): `errors.As && other` does NOT deref t.Inner,
		// so fallthrough line 113 MUST be invalidated=true!
		sf2 := byLine[107]
		if len(sf2.postUses) != 1 || !sf2.postUses[0].invalidated {
			t.Errorf("ShortCircuitFallthroughInvalidatesNoDeref (line 107) postUses = %+v, want [invalidated=true]", sf2.postUses)
		}

		// End-to-end: baseline reporting both line 21 (true branch, invalidated=true) AND line 34 (false branch, invalidated=false):
		// - line 17 -> Ineligible ("already reported in baseline")
		// - line 30 -> BaselineConflict == 1!
		// - line 42 & line 67 -> Detected when mutated!
		baselineFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "errorsas_subpath_checker",
				Doc:  "reports baseline on true and false branches + detects deleted guards at lines 42 and 67",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 21: `\t\treturn t.Inner.X` -> offset 9
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(21) + 9,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "t.Inner" invalidated by errors.As`,
						})
						// Line 34: `\t\treturn t.Inner.X` -> offset 9
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(34) + 9,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer path "t.Inner" falsely reported on !errors.As branch`,
						})
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok {
								return true
							}
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								switch tf.Line(ifStmt.Pos()) {
								case 42:
									pass.Report(analysis.Diagnostic{
										Pos:      tf.LineStart(45) + 9,
										Category: nilguard.CategoryUnguardedPath,
										Message:  `unguarded deref of "t.Inner"`,
									})
								case 67:
									pass.Report(analysis.Diagnostic{
										Pos:      tf.LineStart(70) + 8,
										Category: nilguard.CategoryUnguardedPath,
										Message:  `unguarded deref of "t.Inner"`,
									})
								}
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, baselineFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(errorsassub): %v", err)
		}
		if rep.BaselineConflicts != 1 {
			t.Errorf("errorsassub BaselineConflicts = %d, want 1; results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		foundLine17Baseline := false
		for _, ig := range rep.IneligibleGuards {
			if ig.Site.Line == 17 && ig.Reason == "already reported in baseline" {
				foundLine17Baseline = true
			}
		}
		if !foundLine17Baseline {
			t.Errorf("expected line 17 to be Ineligible (already reported in baseline); ineligible=%+v", rep.IneligibleGuards)
		}
		detectedLines := map[int]bool{}
		for _, res := range rep.Results {
			if res.Detected {
				detectedLines[res.Site.Line] = true
			}
		}
		if !detectedLines[42] || !detectedLines[67] {
			t.Errorf("expected lines 42 and 67 to be detected; detected=%v; results=%+v", detectedLines, rep.Results)
		}
	})

	t.Run("Finding 4: direct synchronous IIFEs adopt joined exit state while stored and go closures keep may-write summaries", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/synciife\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package synciife

type User struct{ Name string }

func IneligibleSyncIIFESetsNonNil() string {
	var u *User
	func() {
		u = &User{Name: "ok"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleSyncIIFENilThenNonNil() string {
	var u *User
	func() {
		u = nil
		u = &User{Name: "ok"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleSyncIIFEConditionalAssign(c bool) string {
	var u *User
	func() {
		if c {
			u = &User{Name: "maybe"}
		}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleSyncIIFEEarlyReturn(c bool) string {
	var u *User
	func() {
		if c {
			return
		}
		u = &User{Name: "late"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleSyncIIFEDeferClears() string {
	var u *User
	func() {
		defer func() { u = nil }()
		u = &User{Name: "cleared"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleGoClosureKeepsMayWriteSummary() string {
	var u *User
	go func() {
		u = &User{Name: "async"}
	}()
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleStoredClosureKeepsMayWriteSummary() string {
	var u *User
	init := func() {
		u = &User{Name: "stored"}
	}
	init()
	if u == nil {
		return ""
	}
	return u.Name
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(synciife): %v", err)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, line := range []int{10, 22} {
			if !strings.Contains(ineligByLine[line], "non-nil origin") {
				t.Errorf("expected sync IIFE guard at line %d to be ineligible (non-nil origin), got %q; targets=%+v",
					line, ineligByLine[line], targets)
			}
		}
		eligLines := make(map[int]bool, len(targets))
		for _, gt := range targets {
			eligLines[gt.site.Line] = true
		}
		for _, line := range []int{35, 49, 61, 72, 84} {
			if !eligLines[line] {
				t.Errorf("expected guard at line %d to remain eligible; targets=%+v; ineligible=%+v", line, targets, ineligible)
			}
		}
		if len(targets) != 5 || len(ineligible) != 2 {
			t.Fatalf("synciife counts = eligible:%d ineligible:%d, want 5 and 2; targets=%+v; ineligible=%+v",
				len(targets), len(ineligible), targets, ineligible)
		}
	})

	t.Run("Finding 5: map-lookup copies reset to (default-trusted, 0) and receivers are not seeded exported", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/maprecv\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package maprecv

type Leaf struct{ X int }
type D struct{ Leaf *Leaf }
type C struct{ D *D }
type B struct {
	C *C
	M map[string]*C
}
type A struct{ B *B }
type Srv struct {
	A *A
	M map[string]*B
}

func lookupB() *B { return &B{} }

func ExportedMapLookupResetsDepth(s *Srv, k string) int {
	if s == nil {
		return 0
	}
	n := s.M[k]
	if n == nil {
		return 0
	}
	if n.C == nil {
		return 0
	}
	if n.C.D == nil {
		return 0
	}
	return n.C.D.Leaf.X
}

func ExportedDeepMapLookupResetsDepth(s *Srv, k string) int {
	if s == nil || s.A == nil || s.A.B == nil {
		return 0
	}
	c := s.A.B.M[k]
	if c == nil {
		return 0
	}
	if c.D == nil {
		return 0
	}
	if c.D.Leaf == nil {
		return 0
	}
	return c.D.Leaf.X
}

func (s *Srv) ExportedMethodRecvNotExported(c bool) int {
	if s == nil || s.A == nil {
		return 0
	}
	p := s.A.B
	if c {
		p = lookupB()
	}
	if p == nil {
		return 0
	}
	if p.C == nil {
		return 0
	}
	if p.C.D == nil {
		return 0
	}
	return p.C.D.Leaf.X
}

func ExportedParamStillKeepsExportedDepth(c bool, s *Srv) int {
	if s == nil || s.A == nil {
		return 0
	}
	p := s.A.B
	if c {
		p = lookupB()
	}
	if p == nil {
		return 0
	}
	if p.C == nil {
		return 0
	}
	if p.C.D == nil {
		return 0
	}
	return p.C.D.Leaf.X
}
`)
		targets, _, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(maprecv): %v", err)
		}
		eligByLine := make(map[int]string, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt.site.Pointer
		}
		// ExportedMapLookupResetsDepth: n.C.D (line 29) stays eligible (depth 0+2=2)!
		if eligByLine[29] != "n.C.D" {
			t.Errorf("expected ExportedMapLookupResetsDepth n.C.D (line 29) eligible; targets=%+v; unsupported=%v", targets, unsupported)
		}
		// ExportedDeepMapLookupResetsDepth: c.D.Leaf (line 46) stays eligible (depth 0+2=2)!
		if eligByLine[46] != "c.D.Leaf" {
			t.Errorf("expected ExportedDeepMapLookupResetsDepth c.D.Leaf (line 46) eligible; targets=%+v; unsupported=%v", targets, unsupported)
		}
		// ExportedMethodRecvNotExported: receiver s is default-trusted -> min(2, 0)=0 -> p.C.D (line 66) stays eligible!
		if eligByLine[66] != "p.C.D" {
			t.Errorf("expected ExportedMethodRecvNotExported p.C.D (line 66) eligible; targets=%+v; unsupported=%v", targets, unsupported)
		}
		// ExportedParamStillKeepsExportedDepth: per [R-PATH], bare local copy `p` resets path depth
		// to 0 in -strict mode, so p.C.D (path depth 2 <= 3) stays eligible!
		if eligByLine[86] != "p.C.D" {
			t.Errorf("expected ExportedParamStillKeepsExportedDepth p.C.D (line 86) eligible; targets=%+v; unsupported=%v", targets, unsupported)
		}
		if unsupported["path-too-deep"] != 0 {
			t.Errorf("unsupported[path-too-deep] = %d, want 0 (all=%v)", unsupported["path-too-deep"], unsupported)
		}
	})

	t.Run("Finding 6: forward facts and postUseCollector agree bare package vars are not invalidated by unrelated calls", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/pkgvarcall\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package pkgvarcall

type User struct{ X int }

var pkgU *User

func f()            {}
func mut(p **User)  { *p = nil }

func BarePkgVarUnrelatedCall() int {
	if pkgU == nil {
		return 0
	}
	f()
	return pkgU.X
}

func BarePkgVarDominatedAfterUnrelatedCall() int {
	if pkgU == nil {
		return 0
	}
	f()
	if pkgU == nil {
		return 0
	}
	return pkgU.X
}

func BarePkgVarAddrTakenInvalidated() int {
	if pkgU == nil {
		return 0
	}
	mut(&pkgU)
	return pkgU.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(pkgvarcall): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		if byLine[11].allPostUsesInvalidated() {
			t.Errorf("BarePkgVarUnrelatedCall (line 11) invalidated=true, want false")
		}
		if !byLine[30].allPostUsesInvalidated() {
			t.Errorf("BarePkgVarAddrTakenInvalidated (line 30) invalidated=false, want true")
		}
		foundSecondDominated := false
		for _, ig := range ineligible {
			if ig.Site.Line == 23 && ig.Reason == "already guarded by dominating nil check" {
				foundSecondDominated = true
			}
		}
		if !foundSecondDominated {
			t.Errorf("expected second pkgU guard (line 23) after unrelated call to be dominated; ineligible=%+v", ineligible)
		}

		// Faulty baseline reporting both line 15 (unrelated call -> conflict!) and line 34 (&pkgU -> legitimate baseline!):
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_pkgvar",
				Doc:  "reports baseline on bare pkgU after unrelated call and after &pkgU",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						// Line 15: `\treturn pkgU.X` -> offset 8
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(15) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "pkgU" falsely invalidated by f()`,
						})
						// Line 34: `\treturn pkgU.X` -> offset 8
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(34) + 8,
							Category: nilguard.CategoryIncompleteGuard,
							Message:  `pointer "pkgU" invalidated by mut(&pkgU)`,
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(pkgvarcall): %v", err)
		}
		if rep.BaselineConflicts != 1 {
			t.Fatalf("pkgvarcall BaselineConflicts = %d, want 1; results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		foundAddrBaseline := false
		for _, ig := range rep.IneligibleGuards {
			if ig.Site.Line == 30 && ig.Reason == "already reported in baseline" {
				foundAddrBaseline = true
			}
		}
		if !foundAddrBaseline {
			t.Errorf("expected line 30 (&pkgU) to be Ineligible (already reported in baseline); ineligible=%+v", rep.IneligibleGuards)
		}
	})
}

func TestClosureAdmissionSelectBreaksFlowRHSAndPolicyAlignment(t *testing.T) {
	t.Run("Finding 1: inheritable closure-capture outer guards are admitted and detected", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureadmit\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closureadmit

type User struct{ X int }
type Req struct{ User *User }

func EligibleGoClosure(p *User) {
	if p == nil {
		return
	}
	go func() {
		_ = p.X
	}()
}

func EligibleDeferClosure(p *User) {
	if p == nil {
		return
	}
	defer func() {
		_ = p.X
	}()
}

func EligibleStoredClosure(p *User) func() int {
	if p == nil {
		return nil
	}
	return func() int {
		return p.X
	}
}

func EligibleSyncIIFE(p *User) {
	if p == nil {
		return
	}
	func() {
		_ = p.X
		p = nil
	}()
}

func EligibleCopyMediatedGoClosure(req *Req) {
	if req == nil {
		return
	}
	if req.User == nil {
		return
	}
	u := req.User
	go func() {
		_ = u.X
	}()
}

func UnsupportedCompoundPathClosure(req *Req) func() int {
	if req == nil {
		return nil
	}
	if req.User == nil {
		return nil
	}
	return func() int {
		return req.User.X
	}
}

func UnsupportedMutatedClosure(p *User) func() int {
	if p == nil {
		return nil
	}
	fn := func() int {
		return p.X
	}
	p = nil
	return fn
}

func UnsupportedAddrTakenClosure(p *User) func() int {
	if p == nil {
		return nil
	}
	_ = &p
	return func() int {
		return p.X
	}
}

func IneligibleClosureIndependentlyGuarded(p *User) {
	if p == nil {
		return
	}
	go func() {
		if p == nil {
			return
		}
		_ = p.X
	}()
}
`)
		// End-to-end with flow-aware analyzer (newTestFlowAnalyzer).
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closureadmit, flow): %v", err)
		}
		// Eligible: EligibleGoClosure(p), EligibleDeferClosure(p), EligibleStoredClosure(p),
		// EligibleSyncIIFE(p), EligibleCopyMediatedGoClosure(req, req.User),
		// UnsupportedCompoundPathClosure(req) = 7.
		//Wait: check UnsupportedCompoundPathClosure(req): `req.User` is in `if req.User == nil` -> direct use of `req` -> Eligible!
		if rep.TotalGuards != 7 || rep.Detected != 7 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("closureadmit flow report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v; ineligible=%+v; unsupported=%v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
		}
		if rep.UnsupportedByReason["non-inheritable-closure-only-deref"] != 3 {
			t.Errorf("closureadmit unsupported[non-inheritable-closure-only-deref] = %d, want 3 (all=%v)",
				rep.UnsupportedByReason["non-inheritable-closure-only-deref"], rep.UnsupportedByReason)
		}
		if rep.Ineligible != 2 {
			t.Errorf("closureadmit Ineligible = %d, want 2 (outer independently guarded + inner inherited non-nil); got=%+v",
				rep.Ineligible, rep.IneligibleGuards)
		}

		// Independent hand-written oracle verifying go/defer/stored/IIFE/copy closure matching.
		type rule struct {
			guardLine int
			diagLine  int
			diagCol   int
			target    string
		}
		rules := []rule{
			{guardLine: 7, diagLine: 11, diagCol: 7, target: "p"},
			{guardLine: 16, diagLine: 20, diagCol: 7, target: "p"},
			{guardLine: 25, diagLine: 29, diagCol: 10, target: "p"},
			{guardLine: 34, diagLine: 38, diagCol: 7, target: "p"},
			{guardLine: 44, diagLine: 47, diagCol: 5, target: "req"},
			{guardLine: 47, diagLine: 52, diagCol: 7, target: "u"},
			{guardLine: 57, diagLine: 60, diagCol: 5, target: "req"},
		}
		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "closure_oracle",
				Doc:  "independent closure-capture oracle",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutated := make(map[int]bool)
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
									mutated[tf.Line(ifStmt.Pos())] = true
								}
							}
							return true
						})
						for _, r := range rules {
							if mutated[r.guardLine] {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  fmt.Sprintf("unguarded deref of %q", r.target),
								})
							}
						}
					}
					return nil, nil
				},
			}, nil
		}
		oracleRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closureadmit, oracle): %v", err)
		}
		if oracleRep.TotalGuards != 7 || oracleRep.Detected != 7 || oracleRep.Missed != 0 || oracleRep.BaselineConflicts != 0 || oracleRep.Errors != 0 {
			t.Fatalf("closureadmit oracle = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v",
				oracleRep.TotalGuards, oracleRep.Detected, oracleRep.Missed, oracleRep.BaselineConflicts, oracleRep.Errors, oracleRep.Results)
		}

		// Closure-level //nolint:nilguard suppression respected when DisableNoLint == false.
		nlDir := t.TempDir()
		writeTestFile(t, filepath.Join(nlDir, "go.mod"), "module example.com/closurenl\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(nlDir, "sample.go"), `package closurenl

type User struct{ X int }

func SuppressedClosureUse(p *User) {
	if p == nil {
		return
	}
	go func() {
		_ = p.X //nolint:nilguard
	}()
}
`)
		nlOffRep, err := runGuardDeletionPackages(nlDir, []string{"./..."}, nilguard.Config{DisableNoLint: false}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closurenl, DisableNoLint=false): %v", err)
		}
		if nlOffRep.TotalGuards != 0 || nlOffRep.Ineligible != 1 || nlOffRep.IneligibleGuards[0].Reason != "suppressed by nolint" {
			t.Fatalf("closurenl DisableNoLint=false = %+v, want Total=0 Ineligible=1 (suppressed by nolint)", nlOffRep)
		}
		nlOnRep, err := runGuardDeletionPackages(nlDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(closurenl, DisableNoLint=true): %v", err)
		}
		if nlOnRep.TotalGuards != 1 || nlOnRep.Detected != 1 || nlOnRep.Missed != 0 {
			t.Fatalf("closurenl DisableNoLint=true = %+v, want Total=1 Detected=1", nlOnRep)
		}
	})

	t.Run("Finding 2: select CommClause break handling and goto untracked-control-flow invariant", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/selectbreak\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package selectbreak

type User struct{ X int }

func next() *User { return &User{X: 1} }

func SelectBreakReassignNonNil(a, b <-chan struct{}, done bool, u *User) int {
	if u == nil {
		return 0
	}
	select {
	case <-a:
		if done {
			break
		}
		u = &User{}
	case <-b:
		u = &User{}
	}
	return u.X
}

func SelectBreakReassignUnknown(a, b <-chan struct{}, done bool, u *User) int {
	if u == nil {
		return 0
	}
	select {
	case <-a:
		if done {
			break
		}
		u = next()
	case <-b:
		u = next()
	}
	return u.X
}

func GotoPastReturn(cond bool, u *User) int {
	if u == nil {
		return 0
	}
	if cond {
		goto use
	}
	return 0
use:
	return u.X
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(selectbreak): %v", err)
		}
		if len(targets) != 2 {
			t.Fatalf("selectbreak targets len=%d, want 2; targets=%+v; ineligible=%+v; unsupported=%v", len(targets), targets, ineligible, unsupported)
		}
		if len(ineligible) != 0 {
			t.Fatalf("selectbreak ineligible = %+v, want empty (goto-past-return must be Unsupported, not Ineligible)", ineligible)
		}
		if unsupported["untracked-control-flow"] != 1 {
			t.Fatalf("selectbreak unsupported = %v, want untracked-control-flow=1", unsupported)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		// SelectBreakReassignNonNil (line 8): postUse at line 20 must have invalidated == false.
		if gt := byLine[8]; len(gt.postUses) != 1 || gt.postUses[0].invalidated {
			t.Errorf("SelectBreakReassignNonNil postUses = %+v, want 1 clean (invalidated=false) use", gt.postUses)
		}
		// SelectBreakReassignUnknown (line 24): postUse at line 36 must have invalidated == true.
		if gt := byLine[24]; len(gt.postUses) != 1 || !gt.postUses[0].invalidated {
			t.Errorf("SelectBreakReassignUnknown postUses = %+v, want 1 invalidated=true use", gt.postUses)
		}

		// End-to-end with flow-aware analyzer:
		// - SelectBreakReassignNonNil is Eligible & Detected (0 conflicts);
		// - SelectBreakReassignUnknown is already reported in baseline (invalidated=true -> Ineligible, 0 conflicts!).
		flowRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(selectbreak, flow): %v", err)
		}
		if flowRep.TotalGuards != 1 || flowRep.Detected != 1 || flowRep.Missed != 0 || flowRep.BaselineConflicts != 0 || flowRep.Errors != 0 {
			t.Fatalf("selectbreak flow report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v; ineligible=%+v",
				flowRep.TotalGuards, flowRep.Detected, flowRep.Missed, flowRep.BaselineConflicts, flowRep.Errors, flowRep.Results, flowRep.IneligibleGuards)
		}
		if flowRep.Ineligible != 1 || flowRep.IneligibleGuards[0].Reason != "already reported in baseline" {
			t.Errorf("selectbreak flow ineligible = %+v, want SelectBreakReassignUnknown already reported in baseline", flowRep.IneligibleGuards)
		}

		// Unit check: hasSwitchBreak handles *ast.CommClause (unlabeled break, nested loop break, labeled break).
		selWithBreak := &ast.BlockStmt{
			List: []ast.Stmt{
				&ast.CommClause{Body: []ast.Stmt{&ast.BranchStmt{Tok: token.BREAK}}},
			},
		}
		if !hasSwitchBreak(selWithBreak) {
			t.Errorf("hasSwitchBreak(select with unlabeled break) = false, want true")
		}
		selNestedLoopBreak := &ast.BlockStmt{
			List: []ast.Stmt{
				&ast.CommClause{Body: []ast.Stmt{
					&ast.ForStmt{Body: &ast.BlockStmt{List: []ast.Stmt{&ast.BranchStmt{Tok: token.BREAK}}}},
				}},
			},
		}
		if hasSwitchBreak(selNestedLoopBreak) {
			t.Errorf("hasSwitchBreak(select with nested loop unlabeled break) = true, want false")
		}
		selLabeledInnerBreak := &ast.BlockStmt{
			List: []ast.Stmt{
				&ast.CommClause{Body: []ast.Stmt{
					&ast.ForStmt{Body: &ast.BlockStmt{List: []ast.Stmt{&ast.BranchStmt{Tok: token.BREAK, Label: &ast.Ident{Name: "outer"}}}}},
				}},
			},
		}
		if !hasSwitchBreak(selLabeledInnerBreak) {
			t.Errorf("hasSwitchBreak(select with labeled break inside loop) = false, want true")
		}
	})

	t.Run("Finding 3: flow-proven RHS non-nil preserves clean state and flags BaselineConflict on faulty baseline", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/flowrhs\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package flowrhs

type Node struct {
	Val  int
	Next *Node
}

type User struct{ Name string }

func ForNextNonNil(n *Node) int {
	if n == nil {
		return 0
	}
	for n.Next != nil {
		n = n.Next
	}
	return n.Val
}

func IfAltNonNil(u, alt *User) string {
	if u == nil {
		return ""
	}
	if alt != nil {
		u = alt
	}
	return u.Name
}

func ForOtherNonNil(n, other *Node) int {
	if n == nil {
		return 0
	}
	for other != nil {
		_ = n.Val
		n = other
		other = other.Next
	}
	return n.Val
}

func ControlUnprovenAlt(flag bool, u, alt *User) string {
	if u == nil {
		return ""
	}
	if flag {
		u = alt
	}
	return u.Name
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(flowrhs): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		for _, tc := range []struct {
			name            string
			line            int
			wantInvalidated bool
		}{
			{"ForNextNonNil", 11, false},
			{"IfAltNonNil", 21, false},
			{"ForOtherNonNil", 31, false},
			{"ControlUnprovenAlt", 43, true},
		} {
			gt, ok := byLine[tc.line]
			if !ok || len(gt.postUses) == 0 {
				t.Fatalf("%s (line %d) missing target/postUses; targets=%+v", tc.name, tc.line, targets)
			}
			for _, u := range gt.postUses {
				if u.invalidated != tc.wantInvalidated {
					t.Errorf("%s (line %d) postUse %+v invalidated=%v, want %v", tc.name, tc.line, u, u.invalidated, tc.wantInvalidated)
				}
			}
		}

		// Faulty baseline reporting every post-use triggers BaselineConflict for all 3 flow-proven cases
		// and NOT for ControlUnprovenAlt.
		reportLines := map[int]string{
			14: "n", // for n.Next != nil
			27: "u", // return u.Name (IfAltNonNil)
			35: "n", // _ = n.Val (ForOtherNonNil)
			39: "n", // return n.Val (ForOtherNonNil)
			49: "u", // return u.Name (ControlUnprovenAlt)
		}
		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_flowrhs",
				Doc:  "reports false baseline findings on flow-proven non-nil reassignments",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						ast.Inspect(f, func(n ast.Node) bool {
							sel, ok := n.(*ast.SelectorExpr)
							if !ok {
								return true
							}
							line := tf.Line(sel.Pos())
							if tgt, want := reportLines[line]; want {
								if id, isID := sel.X.(*ast.Ident); isID && id.Name == tgt {
									pass.Report(analysis.Diagnostic{
										Pos:      sel.Pos(),
										Category: nilguard.CategoryIncompleteGuard,
										Message:  fmt.Sprintf("falsely invalidated %q", tgt),
									})
								}
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(flowrhs, faulty): %v", err)
		}
		if rep.BaselineConflicts != 3 {
			t.Fatalf("flowrhs BaselineConflicts = %d, want 3 (ForNextNonNil, IfAltNonNil, ForOtherNonNil); results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		if rep.Ineligible != 1 || rep.IneligibleGuards[0].Site.Line != 43 || rep.IneligibleGuards[0].Reason != "already reported in baseline" {
			t.Errorf("flowrhs IneligibleGuards = %+v, want ControlUnprovenAlt (line 43) already reported in baseline", rep.IneligibleGuards)
		}
	})

	t.Run("Finding 4: loopBackEdgeSim handles SelectStmt CommClause and continue merges", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/loopselect\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package loopselect

type Node struct {
	Val  int
	Next *Node
}

func SelectContinueInvalidatesBackEdge(a <-chan struct{}, n *Node) {
	if n == nil {
		return
	}
	for {
		_ = n.Val
		select {
		case <-a:
			n = n.Next
			continue
		default:
		}
		n = n.Next
		if n == nil {
			return
		}
	}
}

func SwitchBreakAndContinueInvalidatesBackEdge(kind int, done bool, n *Node) {
	if n == nil {
		return
	}
	for {
		_ = n.Val
		switch kind {
		case 1:
			n = n.Next
			continue
		case 2:
			if done {
				break
			}
			n = &Node{}
		}
		n = n.Next
		if n == nil {
			return
		}
	}
}

func SelectContinueGuardedStaysClean(a <-chan struct{}, n *Node) {
	if n == nil {
		return
	}
	for {
		_ = n.Val
		select {
		case <-a:
			n = n.Next
			if n == nil {
				return
			}
			continue
		default:
		}
		n = n.Next
		if n == nil {
			return
		}
	}
}
`)
		targets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(loopselect): %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		for _, tc := range []struct {
			name            string
			line            int
			wantInvalidated bool
		}{
			{"SelectContinueInvalidatesBackEdge", 9, true},
			{"SwitchBreakAndContinueInvalidatesBackEdge", 28, true},
			{"SelectContinueGuardedStaysClean", 51, false},
		} {
			gt, ok := byLine[tc.line]
			if !ok || len(gt.postUses) != 1 {
				t.Fatalf("%s (line %d) missing target/postUse; targets=%+v", tc.name, tc.line, targets)
			}
			if gt.postUses[0].invalidated != tc.wantInvalidated {
				t.Errorf("%s (line %d) invalidated=%v, want %v", tc.name, tc.line, gt.postUses[0].invalidated, tc.wantInvalidated)
			}
		}

		// Baseline reporting `_ = n.Val` on all 3 loops:
		// - first 2 are legitimately invalidated -> Ineligible (0 BaselineConflicts);
		// - third is clean -> BaselineConflict == 1!
		baselineFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "loopselect_baseline",
				Doc:  "reports n.Val on all three loop fixtures",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							if sel, ok := n.(*ast.SelectorExpr); ok && sel.Sel.Name == "Val" {
								pass.Report(analysis.Diagnostic{
									Pos:      sel.Pos(),
									Category: nilguard.CategoryIncompleteGuard,
									Message:  `pointer "n" invalidated across loop back-edge`,
								})
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, baselineFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(loopselect, baseline): %v", err)
		}
		// Baseline reporting `_ = n.Val` on all 3 loops:
		// - first 2 pre-loop guards are legitimately invalidated -> Ineligible (already reported in baseline),
		//   and their tail guards (lines 21, 44) are non-dominating (bypassed by unguarded continue) -> Ineligible = 4;
		// - third (SelectContinueGuardedStaysClean) has 3 clean dominating guards (lines 51, 59, 66) -> BaselineConflicts == 3!
		if rep.BaselineConflicts != 3 {
			t.Fatalf("loopselect BaselineConflicts = %d, want 3 (all 3 clean guards in SelectContinueGuardedStaysClean); results=%+v; ineligible=%+v",
				rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		if rep.Ineligible != 4 {
			t.Errorf("loopselect Ineligible = %d, want 4 (2 invalidated pre-loop + 2 non-dominating tail guards); got=%+v",
				rep.Ineligible, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 5: closure entry state (sync IIFE, defer vs sync stored, defer named results)", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closurepolicy\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package closurepolicy

import "errors"

type Conn struct{ X int }

func (c *Conn) Close() {}
func register(fn func()) { _ = fn }

// (a) Sync IIFE writing captured p enters with call-site non-nil fact.
func SyncIIFESelfWrite(p *Conn) {
	if p == nil {
		return
	}
	func() {
		if p == nil { // line 16: Ineligible (inherited non-nil from enclosing scope)
			return
		}
		_ = p.X
		p = nil
		if p == nil { // line 21: Eligible (after self-write p = nil)
			return
		}
		_ = p.X
	}()
}

// (b) Defer closure write does NOT disqualify non-escaping sync stored closure,
//     but DOES disqualify go, escaping stored, and sibling defer closures.
func DeferWriteExemptsSyncStored() {
	c := &Conn{X: 1}
	defer func() { c = nil }()
	g := func() {
		if c == nil { // line 34: Ineligible (inherited non-nil)
			return
		}
		_ = c.X
	}
	g()
}

func StoredDeferWriteExemptsSyncStored() {
	c := &Conn{X: 1}
	cleanup := func() { c = nil }
	defer cleanup()
	g := func() {
		if c == nil { // line 47: Ineligible (inherited non-nil)
			return
		}
		_ = c.X
	}
	g()
}

func DeferWriteDisqualifiesGo() {
	c := &Conn{X: 1}
	defer func() { c = nil }()
	go func() {
		if c == nil { // line 59: Eligible
			return
		}
		_ = c.X
	}()
}

func DeferWriteDisqualifiesEscapingStored() {
	c := &Conn{X: 1}
	defer func() { c = nil }()
	g := func() {
		if c == nil { // line 70: Eligible
			return
		}
		_ = c.X
	}
	register(g)
}

func DeferWriteDisqualifiesSiblingDefer() {
	c := &Conn{X: 1}
	defer func() { c = nil }()
	defer func() {
		if c == nil { // line 82: Eligible
			return
		}
		_ = c.X
	}()
}

func GoWriteDisqualifiesSyncStored() {
	c := &Conn{X: 1}
	go func() { c = nil }()
	g := func() {
		if c == nil { // line 93: Eligible
			return
		}
		_ = c.X
	}
	g()
}

// (c) Inline defer named result with return nil, err under err == nil -> Unsupported.
func InlineDeferNamedResultErrBranch(bad bool) (c *Conn, err error) {
	c = &Conn{X: 1}
	defer func() {
		if err == nil {
			if c == nil { // line 106: Unsupported[defer-named-result]
				return
			}
			c.Close()
		}
	}()
	if bad {
		return nil, errors.New("bad")
	}
	return c, nil
}

// (d) Stored defer cleanup() (and aliased defer) on named result -> Unsupported;
//     naked-return-only stored defer stays Ineligible (inherited non-nil).
func StoredDeferNamedResult() (c *Conn, err error) {
	c = &Conn{X: 1}
	cleanup := func() {
		if c == nil { // line 123: Unsupported[defer-named-result]
			return
		}
		c.Close()
	}
	defer cleanup()
	return c, nil
}

func AliasedStoredDeferNamedResult() (c *Conn, err error) {
	c = &Conn{X: 1}
	cleanup := func() {
		if c == nil { // line 135: Unsupported[defer-named-result]
			return
		}
		c.Close()
	}
	alias := cleanup
	defer alias()
	return nil, nil
}

func StoredDeferNamedResultNakedReturnOnly() (c *Conn) {
	c = &Conn{X: 1}
	cleanup := func() {
		if c == nil { // line 148: Ineligible (inherited non-nil, no result-bearing return)
			return
		}
		c.Close()
	}
	defer cleanup()
	return
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(closurepolicy): %v", err)
		}
		targetLines := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetLines[gt.site.Line] = true
		}
		for _, wantLine := range []int{21, 59, 70, 82, 93} {
			if !targetLines[wantLine] {
				t.Errorf("expected guard at line %d to be Eligible; targets=%+v; ineligible=%+v; unsupported=%v",
					wantLine, targets, ineligible, unsupported)
			}
		}
		if len(targets) != 5 {
			t.Fatalf("closurepolicy targets len=%d, want 5; targets=%+v", len(targets), targets)
		}

		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, wantLine := range []int{16, 34, 47, 148} {
			if ineligByLine[wantLine] != "inherited non-nil from enclosing scope" {
				t.Errorf("guard at line %d ineligible reason = %q, want inherited non-nil from enclosing scope (all=%+v)",
					wantLine, ineligByLine[wantLine], ineligible)
			}
		}
		if ineligByLine[12] != "subsequent dereference independently nil-guarded" {
			t.Errorf("outer guard at line 12 ineligible reason = %q, want independently nil-guarded (all=%+v)",
				ineligByLine[12], ineligible)
		}
		if unsupported["defer-named-result"] != 3 {
			t.Errorf("closurepolicy unsupported[defer-named-result] = %d, want 3 (all=%v)",
				unsupported["defer-named-result"], unsupported)
		}
	})

	t.Run("Finding 6: tagless switch threads case-expression dereferences sequentially into remaining", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/switchcaseprop\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package switchcaseprop

type Box struct {
	X int
	Y int
	Z int
}

func decode(dst **Box) { _ = dst }

func PostGuardSwitchCaseProp(p *Box) int {
	if p == nil {
		return 0
	}
	decode(&p)
	switch {
	case p.X > 0:
		return 1
	case p.Y > 0:
		return 2
	}
	return 0
}

func ForwardSwitchCaseProp(p *Box) int {
	switch {
	case p.X > 0:
		return 1
	case p.Y > 0:
		if p == nil {
			return 0
		}
		return p.Z
	default:
		if p == nil {
			return 0
		}
		return p.Z
	}
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(switchcaseprop): %v", err)
		}
		if len(targets) != 1 || targets[0].site.Line != 12 {
			t.Fatalf("switchcaseprop targets = %+v, want single target at line 12", targets)
		}
		if len(targets[0].postUses) != 1 || targets[0].postUses[0].line != 17 || !targets[0].postUses[0].invalidated {
			t.Errorf("PostGuardSwitchCaseProp postUses = %+v, want single invalidated use at line 17 (p.X only, not p.Y)", targets[0].postUses)
		}
		if len(ineligible) != 2 {
			t.Fatalf("ForwardSwitchCaseProp ineligible = %+v, want 2 guards already dereferenced before guard", ineligible)
		}
		for _, ig := range ineligible {
			if ig.Reason != "already dereferenced before guard" {
				t.Errorf("ForwardSwitchCaseProp ineligible %+v reason = %q, want already dereferenced before guard", ig.Site, ig.Reason)
			}
		}

		// End-to-end with flow-aware analyzer: baseline reports p.X (propagating p non-nil to p.Y),
		// so PostGuardSwitchCaseProp is cleanly Ineligible ("already reported in baseline") with 0 Missed & 0 Conflicts!
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(switchcaseprop, flow): %v", err)
		}
		if rep.TotalGuards != 0 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.Ineligible != 3 {
			t.Fatalf("switchcaseprop flow report = Total:%d Missed:%d Conflicts:%d Errors:%d Ineligible:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 7: enclosing function //nolint:nilguard is preserved inside nested closures", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/encnolint\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package encnolint

type S struct{ X int }

//nolint:nilguard
func SuppressedOuterWithClosure(p *S) func() int {
	return func() int {
		if p == nil {
			return 0
		}
		return p.X
	}
}
`)
		offRep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(encnolint, DisableNoLint=false): %v", err)
		}
		if offRep.TotalGuards != 0 || offRep.Ineligible != 1 || offRep.IneligibleGuards[0].Reason != "suppressed by nolint" {
			t.Fatalf("encnolint DisableNoLint=false = %+v, want Total=0 Ineligible=1 (suppressed by nolint)", offRep)
		}

		onRep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion(encnolint, DisableNoLint=true): %v", err)
		}
		if onRep.TotalGuards != 1 || onRep.Detected != 1 || onRep.Missed != 0 || onRep.Errors != 0 {
			t.Fatalf("encnolint DisableNoLint=true = %+v, want Total=1 Detected=1", onRep)
		}
	})

	t.Run("Finding 8: newStructElemType requires tv.IsType() and handles Go 1.26 new(expr)", func(t *testing.T) {
		t.Run("unit check on newStructElemType with type arg vs value arg", func(t *testing.T) {
			structType := types.NewStruct(nil, nil)
			ptrType := types.NewPointer(structType)
			newIdent := &ast.Ident{Name: "new"}
			argExpr := &ast.Ident{Name: "Config"}
			call := &ast.CallExpr{Fun: newIdent, Args: []ast.Expr{argExpr}}
			newBuiltin := types.Universe.Lookup("new")

			typeArgInfo := &types.Info{
				Uses: map[*ast.Ident]types.Object{newIdent: newBuiltin},
				Types: map[ast.Expr]types.TypeAndValue{
					call:    {Type: ptrType},
					argExpr: types.TypeAndValue{Type: structType}, // Type only -> IsType() == false until mode is typexpr
				},
			}
			// Without IsType (value/zero mode), newStructElemType must return nil!
			if got := newStructElemType(typeArgInfo, call); got != nil {
				t.Errorf("newStructElemType(value arg) = %v, want nil", got)
			}
			if !isBuiltinNewExprCall(typeArgInfo, call) {
				t.Errorf("isBuiltinNewExprCall(value arg) = false, want true")
			}

			// Verify real go/types parsing sets tv.IsType() == true for new(T).
			tmp := t.TempDir()
			writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/newtype\n\ngo 1.25\n")
			writeTestFile(t, filepath.Join(tmp, "sample.go"), `package newtype

type DB struct{ Host string }
type Config struct{ DB *DB }

func ZeroNew() string {
	cfg := new(Config)
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Host
}
`)
			targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
			if err != nil {
				t.Fatalf("findGuardTargets(newtype): %v", err)
			}
			if len(targets) != 1 || targets[0].site.Pointer != "cfg.DB" || len(ineligible) != 0 {
				t.Fatalf("newtype targets=%+v ineligible=%+v, want 1 eligible guard on cfg.DB", targets, ineligible)
			}
		})

		t.Run("end-to-end Go 1.26 new(expr) struct composite literal and copy propagation", func(t *testing.T) {
			if version.Compare(runtime.Version(), "go1.26") < 0 {
				t.Skipf("new(expr) requires Go 1.26+ (running %s)", runtime.Version())
			}
			tmp := t.TempDir()
			writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/newexpr126\n\ngo 1.26\n")
			writeTestFile(t, filepath.Join(tmp, "sample.go"), `package newexpr126

type DB struct{ Host string }
type Config struct {
	DB  *DB
	Alt *DB
}

func IneligibleNewExprLitField() string {
	cfg := new(Config{DB: &DB{Host: "ok"}})
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Host
}

func EligibleNewExprOmittedField() string {
	cfg := new(Config{DB: &DB{Host: "ok"}})
	if cfg.Alt == nil {
		return ""
	}
	return cfg.Alt.Host
}

func EligibleZeroNewType() string {
	cfg := new(Config)
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Host
}

func IneligibleNewExprStructCopy() string {
	orig := Config{DB: &DB{Host: "ok"}}
	cfg := new(orig)
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Host
}
`)
			targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
			if err != nil {
				t.Fatalf("findGuardTargets(newexpr126): %v", err)
			}
			if len(targets) != 2 {
				t.Fatalf("newexpr126 targets len=%d, want 2; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
			}
			if len(ineligible) != 2 {
				t.Fatalf("newexpr126 ineligible len=%d, want 2; got=%+v", len(ineligible), ineligible)
			}
			for _, ig := range ineligible {
				if !strings.Contains(ig.Reason, "non-nil origin") {
					t.Errorf("newexpr126 ineligible %+v reason = %q, want non-nil origin", ig.Site, ig.Reason)
				}
			}
		})
	})
}

func TestDepthFallbackAndClosurePropagation(t *testing.T) {
	t.Run("Finding 1: depth-4+ copy falls back to (default-trusted, 0) so depth 1..3 extensions stay eligible", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/deepfallback\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package deepfallback

type TooDeep struct{ Name string }
type Extra struct{ TooDeep *TooDeep }
type Leaf struct{ Extra *Extra }
type Sub struct{ Leaf *Leaf }
type Owner struct {
	Name string
	Sub  *Sub
}
type D struct{ Owner *Owner }
type C struct{ D *D }
type B struct{ C *C }
type Root struct{ B *B }

func DeepCopySubExtensionsEligible(root *Root) string {
	if root == nil || root.B == nil || root.B.C == nil || root.B.C.D == nil {
		return ""
	}
	owner := root.B.C.D.Owner
	if owner == nil {
		return ""
	}
	if owner.Sub == nil {
		return ""
	}
	if owner.Sub.Leaf == nil {
		return ""
	}
	if owner.Sub.Leaf.Extra == nil {
		return ""
	}
	if owner.Sub.Leaf.Extra.TooDeep == nil {
		return ""
	}
	return owner.Sub.Leaf.Extra.TooDeep.Name
}

func DeepCopyReassignVarAndParallel(root, alt *Root) string {
	if root == nil || root.B == nil || root.B.C == nil || root.B.C.D == nil || alt == nil {
		return ""
	}
	var v1 = root.B.C.D.Owner
	if v1 == nil {
		return ""
	}
	if v1.Sub == nil {
		return ""
	}
	_ = v1.Sub.Leaf

	var v2 *Owner
	v2 = root.B.C.D.Owner
	if v2 == nil {
		return ""
	}
	if v2.Sub == nil {
		return ""
	}
	_ = v2.Sub.Leaf

	v3, shallow := root.B.C.D.Owner, alt.B
	if v3 == nil {
		return ""
	}
	if v3.Sub == nil {
		return ""
	}
	_ = v3.Sub.Leaf

	if shallow == nil {
		return ""
	}
	if shallow.C == nil {
		return ""
	}
	if shallow.C.D == nil {
		return ""
	}
	// shallow has accumulated depth 1; shallow.C.D.Owner is 1+3=4 -> path-too-deep.
	if shallow.C.D.Owner == nil {
		return ""
	}
	return shallow.C.D.Owner.Name
}

func AccumulatedDepth4CopyResetsToZero(root *Root) string {
	if root == nil || root.B == nil {
		return ""
	}
	mid := root.B.C // depth 2
	if mid == nil || mid.D == nil {
		return ""
	}
	// mid.D.Owner has accumulated depth 2+2=4 -> owner falls back to (default-trusted, 0).
	owner := mid.D.Owner
	if owner == nil {
		return ""
	}
	if owner.Sub == nil {
		return ""
	}
	_ = owner.Sub.Leaf
	return owner.Name
}

func ValueStructCopyFromDepth4ResetsToZero(root *Root) *Leaf {
	if root == nil || root.B == nil || root.B.C == nil || root.B.C.D == nil || root.B.C.D.Owner == nil {
		return nil
	}
	val := *root.B.C.D.Owner
	if val.Sub == nil {
		return nil
	}
	return val.Sub.Leaf
}

func Depth3CopyStillAccumulates(root *Root) string {
	if root == nil || root.B == nil || root.B.C == nil {
		return ""
	}
	d := root.B.C.D // depth 3
	if d == nil {
		return ""
	}
	// d.Owner has accumulated depth 3+1=4 -> path-too-deep.
	if d.Owner == nil {
		return ""
	}
	return d.Owner.Name
}
`)
		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(deepfallback): %v", err)
		}
		// path-too-deep:
		//   1. DeepCopySubExtensionsEligible: owner.Sub.Leaf.Extra.TooDeep (path depth 4 from owner)
		// Per [R-PATH], copying into a bare local resets path depth to 0, so shallow.C.D.Owner
		// (path depth 3) and d.Owner (path depth 1) stay eligible in -strict mode.
		if unsupported["path-too-deep"] != 1 {
			t.Fatalf("deepfallback unsupported = %v, want path-too-deep=1; targets=%+v; ineligible=%+v",
				unsupported, targets, ineligible)
		}

		wantPointers := map[string]int{
			"owner":                2, // DeepCopySubExtensionsEligible + AccumulatedDepth4CopyResetsToZero
			"owner.Sub":            2, // DeepCopySubExtensionsEligible + AccumulatedDepth4CopyResetsToZero
			"owner.Sub.Leaf":       1,
			"owner.Sub.Leaf.Extra": 1,
			"v1":                   1,
			"v1.Sub":               1,
			"v2":                   1,
			"v2.Sub":               1,
			"v3":                   1,
			"v3.Sub":               1,
			"shallow":              1,
			"shallow.C":            1,
			"shallow.C.D":          1,
			"shallow.C.D.Owner":    1,
			"val.Sub":              1,
			"d":                    1,
			"d.Owner":              1,
		}
		gotPointers := make(map[string]int)
		for _, gt := range targets {
			gotPointers[gt.site.Pointer]++
		}
		for ptr, wantCount := range wantPointers {
			if gotPointers[ptr] != wantCount {
				t.Errorf("deepfallback eligible count for %q = %d, want %d; all=%v", ptr, gotPointers[ptr], wantCount, gotPointers)
			}
		}
		if len(targets) != 19 {
			t.Fatalf("deepfallback targets len = %d, want 19; got=%+v", len(targets), targets)
		}

		// End-to-end oracle verification with flow-aware strict analyzer.
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(deepfallback): %v", err)
		}
		if rep.TotalGuards != 19 || rep.Detected != 19 || rep.Missed != 0 || rep.Errors != 0 || rep.BaselineConflicts != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("deepfallback oracle report = Total:%d Detected:%d Missed:%d Errors:%d Conflicts:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.BaselineConflicts, rep.RecallRate, rep.Results)
		}
	})

	t.Run("Finding 2: clear(slice) invalidates slice elements in forward, post-guard, loop, and generic paths", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/clearslice\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package clearslice

type Item struct{ X int }

// (a) Second guard after clear(items) MUST be Eligible and Detected.
func ClearSliceReopensGuard(items []*Item, i int) int {
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

// (b) Single guard invalidated by clear(items) before deref: postUse is invalidated,
//     so end-to-end baseline reporting classifies it Ineligible with 0 BaselineConflicts.
func ClearSliceInvalidatesBeforeUse(items []*Item) int {
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}

// (c) []map[string]*Item: clear(ms) invalidates both ms[0] and ms[0]["k"],
//     whereas clear(ms[0]) preserves ms[0] header itself.
func ClearSliceOfMapsReopensMapGuard(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms)
	if ms[0] == nil {
		return
	}
	ms[0]["k"] = &Item{X: 1}
}

func ClearSliceOfMapsInvalidatesBeforeWrite(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms)
	ms[0]["k"] = &Item{X: 1}
}

func ClearSliceOfMapsReopensNestedElemGuard(ms []map[string]*Item) int {
	if ms[0]["k"] == nil {
		return 0
	}
	clear(ms)
	if ms[0]["k"] == nil {
		return 0
	}
	return ms[0]["k"].X
}

func ClearInnerMapPreservesSliceElemHeader(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms[0])
	ms[0]["k"] = &Item{X: 1}
}

// (d) Generic ~[]*Item constraint with builtin clear(items).
func ClearGenericSliceReopensGuard[S ~[]*Item](items S, i int) int {
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ClearGenericSliceInvalidatesBeforeUse[S ~[]*Item](items S) int {
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}

// (e) Loop back-edge invalidation via clear(items).
func ClearSliceInLoopInvalidatesBackEdge(items []*Item, n int) int {
	if items[0] == nil {
		return 0
	}
	sum := 0
	for i := 0; i < n; i++ {
		sum += items[0].X
		clear(items)
	}
	return sum
}

// (f) Shadowed clear := func([]*Item){} MUST NOT invalidate items[...].
func ShadowedClearDoesNotReopenGuard(items []*Item, i int) int {
	clear := func([]*Item) {}
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ShadowedClearDoesNotInvalidateBeforeUse(items []*Item) int {
	clear := func([]*Item) {}
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(clearslice): %v", err)
		}

		targetsByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetsByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		// Reopened guards + preserved guards that must stay clean (invalidated == false).
		for _, tc := range []struct {
			name string
			line int
			ptr  string
		}{
			{"ClearSliceReopensGuard second", 11, "items[i]"},
			{"ClearSliceOfMapsReopensMapGuard second", 34, "ms[0]"},
			{"ClearSliceOfMapsReopensNestedElemGuard second", 53, `ms[0]["k"]`},
			{"ClearInnerMapPreservesSliceElemHeader", 60, "ms[0]"},
			{"ClearGenericSliceReopensGuard second", 73, "items[i]"},
			{"ShadowedClearDoesNotInvalidateBeforeUse", 115, "items[0]"},
		} {
			gt, ok := targetsByLine[tc.line]
			if !ok {
				t.Errorf("%s (line %d) missing from targets; targets=%+v; ineligible=%+v", tc.name, tc.line, targets, ineligible)
				continue
			}
			if gt.site.Pointer != tc.ptr {
				t.Errorf("%s (line %d) pointer = %q, want %q", tc.name, tc.line, gt.site.Pointer, tc.ptr)
			}
			if gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) allPostUsesInvalidated = true, want false; postUses=%+v", tc.name, tc.line, gt.postUses)
			}
		}

		// Invalidated-before-use guards must have allPostUsesInvalidated() == true.
		for _, tc := range []struct {
			name string
			line int
		}{
			{"ClearSliceInvalidatesBeforeUse", 20},
			{"ClearSliceOfMapsInvalidatesBeforeWrite", 41},
			{"ClearGenericSliceInvalidatesBeforeUse", 80},
			{"ClearSliceInLoopInvalidatesBackEdge", 89},
		} {
			gt, ok := targetsByLine[tc.line]
			if !ok {
				t.Errorf("%s (line %d) missing from targets; targets=%+v; ineligible=%+v", tc.name, tc.line, targets, ineligible)
				continue
			}
			if !gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) allPostUsesInvalidated = false, want true; postUses=%+v", tc.name, tc.line, gt.postUses)
			}
		}

		// ShadowedClearDoesNotReopenGuard second guard MUST remain Ineligible ("already guarded").
		if got := ineligByLine[107]; got != "already guarded by dominating nil check" {
			t.Errorf("ShadowedClearDoesNotReopenGuard second guard (line 107) reason = %q, want already guarded by dominating nil check (all=%+v)", got, ineligible)
		}

		// End-to-end oracle test with flow-aware analyzer (excluding loop case from baseline check
		// since newTestFlowAnalyzer does not unroll ForStmt bodies).
		tmpE2E := t.TempDir()
		writeTestFile(t, filepath.Join(tmpE2E, "go.mod"), "module example.com/clearslicee2e\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmpE2E, "sample.go"), `package clearslicee2e

type Item struct{ X int }

func ClearSliceReopensGuard(items []*Item, i int) int {
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ClearSliceInvalidatesBeforeUse(items []*Item) int {
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}

func ClearSliceOfMapsReopensMapGuard(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms)
	if ms[0] == nil {
		return
	}
	ms[0]["k"] = &Item{X: 1}
}

func ClearSliceOfMapsInvalidatesBeforeWrite(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms)
	ms[0]["k"] = &Item{X: 1}
}

func ClearInnerMapPreservesSliceElemHeader(ms []map[string]*Item) {
	if ms[0] == nil {
		return
	}
	clear(ms[0])
	ms[0]["k"] = &Item{X: 1}
}

func ClearGenericSliceReopensGuard[S ~[]*Item](items S, i int) int {
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ClearGenericSliceInvalidatesBeforeUse[S ~[]*Item](items S) int {
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}

func ShadowedClearDoesNotReopenGuard(items []*Item, i int) int {
	clear := func([]*Item) {}
	if items[i] == nil {
		return 0
	}
	clear(items)
	if items[i] == nil {
		return 0
	}
	return items[i].X
}

func ShadowedClearDoesNotInvalidateBeforeUse(items []*Item) int {
	clear := func([]*Item) {}
	if items[0] == nil {
		return 0
	}
	clear(items)
	return items[0].X
}
`)
		rep, err := runGuardDeletionPackages(tmpE2E, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(clearslicee2e): %v", err)
		}
		// 5 eligible guards:
		//   1. ClearSliceReopensGuard second (line 10)
		//   2. ClearSliceOfMapsReopensMapGuard second (line 29)
		//   3. ClearInnerMapPreservesSliceElemHeader (line 44)
		//   4. ClearGenericSliceReopensGuard second (line 56)
		//   5. ShadowedClearDoesNotInvalidateBeforeUse (line 84)
		// All 3 invalidated-before-use guards (ClearSliceInvalidatesBeforeUse,
		// ClearSliceOfMapsInvalidatesBeforeWrite, ClearGenericSliceInvalidatesBeforeUse)
		// must become Ineligible ("already reported in baseline") with 0 BaselineConflicts!
		if rep.TotalGuards != 5 || rep.Detected != 5 || rep.Missed != 0 || rep.Errors != 0 || rep.BaselineConflicts != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("clearslicee2e oracle report = Total:%d Detected:%d Missed:%d Errors:%d Conflicts:%d Recall:%.2f; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.BaselineConflicts, rep.RecallRate, rep.Results, rep.IneligibleGuards)
		}
		baselineIneligCount := 0
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason == "already reported in baseline" {
				baselineIneligCount++
			}
		}
		if baselineIneligCount != 3 {
			t.Errorf("clearslicee2e baseline-ineligible count = %d, want 3; ineligible=%+v", baselineIneligCount, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 3: scanFuncDecl does not leak funcSuppressed to subsequent package-level var closures", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nolintleak\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package nolintleak

type User struct{ ID int }

//nolint:nilguard
func SuppressedFunc(p *User) int {
	if p == nil {
		return 0
	}
	return p.ID
}

var h = func(p *User) int {
	if p == nil {
		return 0
	}
	return p.ID
}

//nolint:nilguard
var suppressedH = func(p *User) int {
	if p == nil {
		return 0
	}
	return p.ID
}

var h2 = func(p *User) int {
	if p == nil {
		return 0
	}
	return p.ID
}
`)
		rep, err := RunGuardDeletion(tmp, nilguard.Config{Strict: true, DisableNoLint: false})
		if err != nil {
			t.Fatalf("RunGuardDeletion(nolintleak, DisableNoLint=false): %v", err)
		}
		// h (line 14) and h2 (line 29) MUST NOT be suppressed; SuppressedFunc (line 7)
		// and suppressedH (line 22) MUST remain Ineligible ("suppressed by nolint").
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Missed != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("nolintleak DisableNoLint=false report = Total:%d Detected:%d Missed:%d Errors:%d Ineligible:%d; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
		if rep.Ineligible != 2 {
			t.Fatalf("nolintleak Ineligible = %d, want 2; got=%+v", rep.Ineligible, rep.IneligibleGuards)
		}
		for _, ig := range rep.IneligibleGuards {
			if ig.Reason != "suppressed by nolint" {
				t.Errorf("nolintleak ineligible %+v reason = %q, want suppressed by nolint", ig.Site, ig.Reason)
			}
		}
		gotLines := []int{rep.Results[0].Site.Line, rep.Results[1].Site.Line}
		if !slices.Equal(gotLines, []int{14, 29}) {
			t.Errorf("nolintleak eligible lines = %v, want [14 29]", gotLines)
		}
	})

	t.Run("Finding 4: bool-stored nil comparisons guard paths and invalidate on bool/target mutation", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/boolnil\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package boolnil

type User struct{ X int }

func other() bool   { return true }
func next() *User   { return &User{X: 1} }
func mutateB(*bool) {}

func IneligibleValidNotNil(p *User) int {
	valid := p != nil
	if !valid {
		return 0
	}
	if p == nil { // line 14: Ineligible (already guarded)
		return 0
	}
	return p.X
}

func IneligibleIsNil(p *User) int {
	isNil := p == nil
	if isNil {
		return 0
	}
	if p == nil { // line 25: Ineligible (already guarded)
		return 0
	}
	return p.X
}

func IneligibleVarTypedNilNegatedAndBoolConsts(p *User) int {
	var valid = !(p == (*User)(nil))
	if valid == false {
		return 0
	}
	if p == nil { // line 36: Ineligible (already guarded)
		return 0
	}
	return p.X
}

func IneligibleBoolConstNeqTrueAndTrueBranch(p *User) int {
	valid := (p != nil)
	if valid != true {
		return 0
	}
	if valid == true {
		if p == nil { // line 48: Ineligible (already guarded)
			return 0
		}
		return p.X
	}
	return 0
}

func IneligibleExactJoinMatch(c bool, p *User) int {
	var valid bool
	if c {
		valid = p != nil
	} else {
		valid = !(p == nil)
	}
	if !valid {
		return 0
	}
	if p == nil { // line 66: Ineligible (exact match preserved across join)
		return 0
	}
	return p.X
}

func IneligibleRedundantBeforeBoolGuard(p *User) int {
	if p == nil { // line 73: Ineligible (subsequent deref independently guarded by !valid)
		return 0
	}
	valid := p != nil
	if !valid {
		return 0
	}
	return p.X
}

func EligibleBoolOverwritten(p *User) int {
	valid := p != nil
	valid = other()
	if !valid {
		return 0
	}
	if p == nil { // line 89: Eligible (bool overwritten)
		return 0
	}
	return p.X
}

func EligibleTargetOverwritten(p *User) int {
	valid := p != nil
	p = next()
	if !valid {
		return 0
	}
	if p == nil { // line 101: Eligible (target overwritten)
		return 0
	}
	return p.X
}

func EligibleJoinMismatchDropsLink(c bool, p, q *User) int {
	var valid bool
	if c {
		valid = p != nil
	} else {
		valid = q != nil
	}
	if !valid {
		return 0
	}
	if p == nil { // line 117: Eligible (join mismatch drops link)
		return 0
	}
	return p.X
}

func EligibleJoinPolarityMismatchDropsLink(c bool, p *User) int {
	var valid bool
	if c {
		valid = p != nil
	} else {
		valid = p == nil
	}
	if !valid {
		return 0
	}
	if p == nil { // line 133: Eligible (polarity mismatch drops link)
		return 0
	}
	return p.X
}

func EligibleParallelAssignTargetOverwritten(p *User) int {
	var valid bool
	p, valid = next(), p != nil
	if !valid {
		return 0
	}
	if p == nil { // line 145: Eligible (p overwritten in same parallel assign)
		return 0
	}
	return p.X
}

func EligibleClearSliceInvalidatesBoolLink(items []*User, i int) int {
	valid := items[i] != nil
	clear(items)
	if !valid {
		return 0
	}
	if items[i] == nil { // line 157: Eligible (clear(items) invalidated link)
		return 0
	}
	return items[i].X
}

func EligibleAddrTakenBoolMutated(p *User) int {
	valid := p != nil
	mutateB(&valid)
	if !valid {
		return 0
	}
	if p == nil { // line 169: Eligible (mutateB(&valid) invalidated link)
		return 0
	}
	return p.X
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(boolnil): %v", err)
		}

		gotEligibleLines := make([]int, 0, len(targets))
		for _, gt := range targets {
			gotEligibleLines = append(gotEligibleLines, gt.site.Line)
		}
		wantEligibleLines := []int{89, 101, 117, 133, 145, 157, 169}
		if !slices.Equal(gotEligibleLines, wantEligibleLines) {
			t.Fatalf("boolnil eligible lines = %v, want %v; targets=%+v; ineligible=%+v",
				gotEligibleLines, wantEligibleLines, targets, ineligible)
		}

		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, line := range []int{14, 25, 36, 48, 66} {
			if got := ineligByLine[line]; got != "already guarded by dominating nil check" {
				t.Errorf("boolnil line %d ineligible reason = %q, want already guarded by dominating nil check (all=%+v)",
					line, got, ineligible)
			}
		}
		if got := ineligByLine[73]; got != "subsequent dereference independently nil-guarded" {
			t.Errorf("boolnil line 73 ineligible reason = %q, want subsequent dereference independently nil-guarded (all=%+v)",
				got, ineligible)
		}

		// End-to-end oracle test with flow-aware analyzer.
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(boolnil): %v", err)
		}
		if rep.TotalGuards != 7 || rep.Detected != 7 || rep.Missed != 0 || rep.Errors != 0 || rep.BaselineConflicts != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("boolnil oracle report = Total:%d Detected:%d Missed:%d Errors:%d Conflicts:%d Recall:%.2f; results=%+v; ineligible=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.BaselineConflicts, rep.RecallRate, rep.Results, rep.IneligibleGuards)
		}
	})

	t.Run("Finding 2 & 4 edge cases: generic delete, bool-link copy/closure/star/aliased-nonnil/errors.As/loop", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/booledges\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package booledges

import "errors"

type Inner struct{ V int }
type Box struct{ U *Inner }
type MyErr struct{ Inner *Inner }

func (e *MyErr) Error() string { return "err" }

type Node struct {
	Val  int
	Next *Node
}

func mutateB(*bool) {}

func DeleteGenericMapReopensGuard[M ~map[string]*Inner](m M, k string) int {
	if m[k] == nil {
		return 0
	}
	delete(m, k)
	if m[k] == nil { // Eligible
		return 0
	}
	return m[k].V
}

func BoolCopyNegationAndConstLHS(p *Inner) int {
	v1 := (p == nil) == false
	v2 := !v1
	if false != v2 {
		return 0
	}
	if p == nil { // Ineligible (already guarded via copied/negated bool)
		return 0
	}
	return p.V
}

func ClosureInheritsBoolNilLink(p *Inner) func() int {
	valid := p != nil
	return func() int {
		if !valid {
			return 0
		}
		if p == nil { // Ineligible (inherited companion bool link)
			return 0
		}
		return p.V
	}
}

func IndirectStarWriteToBoolInvalidates(p *Inner) int {
	valid := p != nil
	bp := &valid
	*bp = false
	if !valid {
		return 0
	}
	if p == nil { // Eligible (*bp = false invalidated valid)
		return 0
	}
	return p.V
}

func AliasedNonNilFieldWriteClearsBoolLink(a, b *Box) int {
	if a == nil || b == nil {
		return 0
	}
	valid := a.U != nil
	b.U = &Inner{V: 1}
	if !valid {
		return 0
	}
	if a.U == nil { // Eligible (aliased write cleared companion bool link)
		return 0
	}
	return a.U.V
}

func AliasedNonNilSliceWriteClearsBoolLink(items []*Inner, i, j int) int {
	valid := items[i] != nil
	items[j] = &Inner{V: 1}
	if !valid {
		return 0
	}
	if items[i] == nil { // Eligible (aliased slice write cleared companion bool link)
		return 0
	}
	return items[i].V
}

func AliasedNonNilStarWriteClearsBoolLink(p *Inner) int {
	q := &p
	valid := p != nil
	*q = &Inner{V: 1}
	if !valid {
		return 0
	}
	if p == nil { // Eligible (*q = &Inner{} cleared companion bool link)
		return 0
	}
	return p.V
}

func PostGuardBoolInvalidatedByAddrAndErrorsAs(p *Inner, t *MyErr, err error) int {
	if p == nil { // Eligible: post-guard valid is invalidated by mutateB(&valid)
		return 0
	}
	valid := p != nil
	mutateB(&valid)
	if !valid {
		return 0
	}
	_ = p.V

	if t == nil {
		return 0
	}
	if t.Inner == nil { // Eligible: post-guard okInner is invalidated by errors.As(err, &t)
		return 0
	}
	okInner := t.Inner != nil
	_ = errors.As(err, &t)
	if !okInner {
		return 0
	}
	return t.Inner.V
}

func LoopBackEdgeGuardedByBool(n *Node) int {
	if n == nil { // Eligible and clean (invalidated=false because !ok guards back-edge)
		return 0
	}
	sum := 0
	for {
		sum += n.Val
		n = n.Next
		var ok = n != nil
		if !ok {
			return sum
		}
	}
}
`)
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(booledges): %v", err)
		}

		byPtr := make(map[string]int)
		for _, gt := range targets {
			byPtr[gt.site.Pointer]++
		}
		if len(targets) != 9 {
			t.Fatalf("booledges targets len = %d, want 9; targets=%+v; ineligible=%+v", len(targets), targets, ineligible)
		}
		// Verify LoopBackEdgeGuardedByBool (n) is NOT marked invalidated.
		for _, gt := range targets {
			if gt.site.Pointer == "n" && gt.allPostUsesInvalidated() {
				t.Errorf("LoopBackEdgeGuardedByBool n unexpectedly invalidated; postUses=%+v", gt.postUses)
			}
		}
		// Verify BoolCopyNegationAndConstLHS and ClosureInheritsBoolNilLink are Ineligible ("already guarded").
		guardedCount := 0
		for _, ig := range ineligible {
			if ig.Reason == "already guarded by dominating nil check" {
				guardedCount++
			}
		}
		if guardedCount != 2 {
			t.Errorf("booledges already-guarded ineligible count = %d, want 2; ineligible=%+v", guardedCount, ineligible)
		}
	})
}

func TestIndependentOracleMapProofsClosureAndChainDedup(t *testing.T) {
	// Completely independent hand-written oracle with ZERO shared calls into
	// matchGuardIf, selectorDerefs, canInheritVarInClosure,
	// collectCondImpliedPaths, or guaranteedNonNilOrigin.
	// Covers F2-07, F2-20, F2-23, §5 chain dedup, and [R-CLOSURE]/[R-DOWNGRADE].
	t.Run("Go 1.25 independent hand-written oracle for map proofs, closures, and chain dedup", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/mapclosureoracle\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package mapclosureoracle`,               // 1
			``,                                       // 2
			`import (`,                               // 3
			`	"net/http"`,                            // 4
			`	"strings"`,                             // 5
			`)`,                                      // 6
			``,                                       // 7
			`type User struct{ X int; Name string }`, // 8
			`type Req struct{ User *User }`,          // 9
			`type Node struct{ Val int; Next *Node }`,        // 10
			`type Client struct{ Name string }`,              // 11
			`func (c *Client) Do() {}`,                       // 12
			`type Cfg struct{ Name string; Client *Client }`, // 13
			`type Root struct{ Cfg *Cfg }`,                   // 14
			`type DB struct{ Host string; Port string }`,     // 15
			`func (d *DB) Ping() {}`,                         // 16
			`type Svc struct{ DB *DB }`,                      // 17
			``,                                               // 18
			`func loadUser() *User         { return &User{X: 1, Name: "u"} }`, // 19
			`func norm(u *User) *User      { return u }`,                      // 20
			`func newReq() *http.Request   { return &http.Request{} }`,        // 21
			`func sink(u *User)            { _ = u }`,                         // 22
			``, // 23
			`// --- Finding 1: map base m non-nil on for range m & ok == true ---`, // 24
			`func F1RangeMapBodyIneligible(m map[string]string) {`,                 // 25
			`	if m == nil {`,                // 26: Ineligible (for range m proves m != nil)
			`		return`,                      // 27
			`	}`,                            // 28
			`	for k, v := range m {`,        // 29
			`		m[k] = strings.TrimSpace(v)`, // 30
			`	}`,                            // 31
			`}`,                             // 32
			``,                              // 33
			`func F1CommaOkDirectIneligible(m map[string]string, k, v string) {`, // 34
			`	if m == nil {`,          // 35: Ineligible (ok == true proves m != nil)
			`		return`,                // 36
			`	}`,                      // 37
			`	if _, ok := m[k]; ok {`, // 38
			`		m[k] = v`,              // 39
			`	}`,                      // 40
			`}`,                       // 41
			``,                        // 42
			`func F1CommaOkCompanionIneligible(m map[string]string, k, v string) {`, // 43
			`	if m == nil {`, // 44: Ineligible (companion ok == true)
			`		return`,       // 45
			`	}`,             // 46
			`	_, ok := m[k]`, // 47
			`	if ok {`,       // 48
			`		m[k] = v`,     // 49
			`	}`,             // 50
			`}`,              // 51
			``,               // 52
			`func F1RangeBodyInnerGuardIneligible(m map[string]string) {`, // 53
			`	for k, v := range m {`, // 54
			`		if m == nil {`,        // 55: Ineligible (map range body entry)
			`			return`,              // 56
			`		}`,                    // 57
			`		m[k] = v`,             // 58
			`	}`,                     // 59
			`}`,                      // 60
			``,                       // 61
			`func F1CommaOkInnerGuardIneligible(m map[string]string, k, v string) {`, // 62
			`	if _, ok := m[k]; ok {`, // 63
			`		if m == nil {`,         // 64: Ineligible (already guarded by ok == true)
			`			return`,               // 65
			`		}`,                     // 66
			`		m[k] = v`,              // 67
			`	}`,                      // 68
			`}`,                       // 69
			``,                        // 70
			`func F1PostLoopWriteEligible(m map[string]string) {`, // 71
			`	if m == nil {`,      // 72: Eligible (loop runs 0 times if nil)
			`		return`,            // 73
			`	}`,                  // 74
			`	for k := range m {`, // 75
			`		_ = k`,             // 76
			`	}`,                  // 77
			`	m["new"] = "v"`,     // 78 col 2: NG003 on "m"
			`}`,                   // 79
			``,                    // 80
			`func F1NotOkWriteEligible(m map[string]string, k, v string) {`, // 81
			`	if m == nil {`,           // 82: Eligible (!ok does not prove m != nil)
			`		return`,                 // 83
			`	}`,                       // 84
			`	if _, ok := m[k]; !ok {`, // 85
			`		m[k] = v`,               // 86 col 3: NG003 on "m"
			`	}`,                       // 87
			`}`,                        // 88
			``,                         // 89
			`func F1RangeReassignedInBodyEligible(m map[string]string) {`, // 90
			`	for k := range m {`, // 91
			`		if m == nil {`,     // 92: Eligible (m = nil on back-edge)
			`			return`,           // 93
			`		}`,                 // 94
			`		m[k] = "v"`,        // 95 col 3: NG003 on "m"
			`		m = nil`,           // 96
			`	}`,                  // 97
			`}`,                   // 98
			``,                    // 99
			`func F1RangeReassignedPostLoopBaselineIneligible(m map[string]string) {`, // 100
			`	if m == nil {`,      // 101: Ineligible (already reported in baseline)
			`		return`,            // 102
			`	}`,                  // 103
			`	for k := range m {`, // 104
			`		if k == "x" {`,     // 105
			`			m = nil`,          // 106
			`		}`,                 // 107
			`	}`,                  // 108
			`	m["after"] = "v"`,   // 109 col 2: always reported in baseline
			`}`,                   // 110
			``,                    // 111
			`// --- Finding 2: must-equal copy-alias partition [R-COPY] (F2-07) ---`, // 112
			`func F2CopyAliasBareEligible(p *User) int {`,                            // 113
			`	q := p`,        // 114
			`	if q == nil {`, // 115: Eligible (protects p via q == p)
			`		return 0`,     // 116
			`	}`,             // 117
			`	return p.X`,    // 118 col 9: NG001 on "p"
			`}`,              // 119
			``,               // 120
			`func F2CopyAliasFieldEligible(req *Req) string {`, // 121
			`	if req == nil {`,      // 122: Eligible (deref req.User at 125 col 7)
			`		return ""`,           // 123
			`	}`,                    // 124
			`	u := req.User`,        // 125
			`	if u == nil {`,        // 126: Eligible (protects req.User via u == req.User)
			`		return ""`,           // 127
			`	}`,                    // 128
			`	return req.User.Name`, // 129 col 9: NG002 on "req.User"
			`}`,                     // 130
			``,                      // 131
			`func F2CopyAliasDuplicateIneligible(req *Req) string {`, // 132
			`	if req == nil {`,      // 133: Eligible (deref req.User at 136 col 7)
			`		return ""`,           // 134
			`	}`,                    // 135
			`	u := req.User`,        // 136
			`	if u == nil {`,        // 137: Ineligible (req.User guarded at 140)
			`		return ""`,           // 138
			`	}`,                    // 139
			`	if req.User == nil {`, // 140: Ineligible (already guarded via u == req.User)
			`		return ""`,           // 141
			`	}`,                    // 142
			`	return req.User.Name`, // 143
			`}`,                     // 144
			``,                      // 145
			`func F2CopyAliasBrokenByWrite(req *Req) string {`, // 146
			`	if req == nil {`,       // 147: Eligible (deref req.User at 150 col 7)
			`		return ""`,            // 148
			`	}`,                     // 149
			`	u := req.User`,         // 150
			`	req.User = loadUser()`, // 151
			`	if u == nil {`,         // 152: unused after write broke u == req.User
			`		return ""`,            // 153
			`	}`,                     // 154
			`	if req.User == nil {`,  // 155: Eligible (u == req.User broken by 151)
			`		return ""`,            // 156
			`	}`,                     // 157
			`	return req.User.Name`,  // 158 col 9: NG002 on "req.User"
			`}`,                      // 159
			``,                       // 160
			`func F2CopyAliasBrokenByMayAliasNonNil(a, b *Node) int {`, // 161
			`	if a == nil || b == nil {`,                               // 162: Unsupported[compound-condition]
			`		return 0`,                                               // 163
			`	}`,                                                       // 164
			`	u := a.Next`,                                             // 165
			`	b.Next = &Node{Val: 1}`,                                  // 166
			`	if u == nil {`,                                           // 167: unused after may-alias write broke u == a.Next
			`		return 0`,                                               // 168
			`	}`,                                                       // 169
			`	if a.Next == nil {`,                                      // 170: Eligible (b.Next = &Node{} broke u == a.Next)
			`		return 0`,                                               // 171
			`	}`,                                                       // 172
			`	return a.Next.Val`,                                       // 173 col 9: NG002 on "a.Next"
			`}`,                                                        // 174
			``,                                                         // 175
			`func F2SelfPrefixOverwrite(n *Node) int {`, // 176
			`	if n == nil {`,      // 177: Eligible (deref n.Next at 180 col 6)
			`		return 0`,          // 178
			`	}`,                  // 179
			`	n = n.Next`,         // 180
			`	if n == nil {`,      // 181: Eligible (deref n.Next at 184 col 5)
			`		return 0`,          // 182
			`	}`,                  // 183
			`	if n.Next == nil {`, // 184: Eligible (n != post-assign n.Next!)
			`		return 0`,          // 185
			`	}`,                  // 186
			`	return n.Next.Val`,  // 187 col 9: NG002 on "n.Next"
			`}`,                   // 188
			``,                    // 189
			`func F2ClosureKeepsBareLocalEqLinks(p *User) {`, // 190
			`	q := p`,         // 191
			`	go func() {`,    // 192
			`		if q == nil {`, // 193: Ineligible (deref p.X guarded by line 196 via q==p)
			`			return`,       // 194
			`		}`,             // 195
			`		if p == nil {`, // 196: Ineligible (already guarded by q == nil via q==p)
			`			return`,       // 197
			`		}`,             // 198
			`		_ = p.X`,       // 199
			`	}()`,            // 200
			`}`,               // 201
			``,                // 202
			`func F2CopyAliasPassOnlyIneligible(p *User) {`, // 203
			`	q := p`,        // 204
			`	if q == nil {`, // 205: Ineligible (pass-only)
			`		return`,       // 206
			`	}`,             // 207
			`	sink(p)`,       // 208
			`}`,              // 209
			``,               // 210
			`// --- Finding 3: innermost-first chain deduplication (§5) ---`, // 211
			`func F3OuterUnguardedMasksClientIneligible(r *Root) {`,          // 212
			`	_ = r.Cfg.Name`,           // 213 col 6: baseline NG001 on "r" (only r propagated!)
			`	if r.Cfg.Client == nil {`, // 214: Ineligible (outer prefix r.Cfg is unguarded)
			`		return`,                  // 215
			`	}`,                        // 216
			`	r.Cfg.Client.Do()`,        // 217 col 2: baseline NG002 on "r.Cfg"
			`}`,                         // 218
			``,                          // 219
			`func F3OuterUnguardedKeepsInnerEligible(s *Svc) {`, // 220
			`	_ = s.DB.Host`,    // 221 col 6: baseline NG001 on "s" (s.DB NOT propagated!)
			`	if s.DB == nil {`, // 222: Eligible (s.DB not deref-propagated!)
			`		return`,          // 223
			`	}`,                // 224
			`	s.DB.Ping()`,      // 225 col 2: NG002 on "s.DB" when guard 222 deleted
			`}`,                 // 226
			``,                  // 227
			`func F3TwoStmtsProveBothIneligible(s *Svc) {`, // 228
			`	_ = s.DB.Host`,    // 229 col 6: baseline NG001 on "s"
			`	_ = s.DB.Port`,    // 230 col 6: baseline NG002 on "s.DB" (propagates s.DB!)
			`	if s.DB == nil {`, // 231: Ineligible (already dereferenced before guard)
			`		return`,          // 232
			`	}`,                // 233
			`	s.DB.Ping()`,      // 234
			`}`,                 // 235
			``,                  // 236
			`// --- Finding 4: loop-body-declared & Go 1.22+ header loop vars (F2-20) ---`, // 237
			`func F4LoopBodyLocalReassignedEligible(xs []*User) {`,                         // 238
			`	for i := range xs {`, // 239
			`		u := xs[i]`,         // 240
			`		u = norm(u)`,        // 241
			`		if u == nil {`,      // 242: Eligible (body-declared local fresh per iter)
			`			return`,            // 243
			`		}`,                  // 244
			`		go func() {`,        // 245
			`			_ = u.X`,           // 246 col 8: NG001 on "u" when guard 242 deleted
			`		}()`,                // 247
			`	}`,                   // 248
			`}`,                    // 249
			``,                     // 250
			`func F4LoopBodyLocalInnerRedundantIneligible(xs []*User) {`, // 251
			`	for i := range xs {`, // 252
			`		u := xs[i]`,         // 253
			`		u = norm(u)`,        // 254
			`		if u == nil {`,      // 255: Ineligible (inner guard at 259 covers u.X)
			`			return`,            // 256
			`		}`,                  // 257
			`		go func() {`,        // 258
			`			if u == nil {`,     // 259: Ineligible (inherited non-nil from enclosing)
			`				return`,           // 260
			`			}`,                 // 261
			`			_ = u.X`,           // 262
			`		}()`,                // 263
			`	}`,                   // 264
			`}`,                    // 265
			``,                     // 266
			`func F4Go122HeaderVarReassignedEligible(xs []*User) {`, // 267
			`	for _, u := range xs {`,                               // 268
			`		u = norm(u)`,                                         // 269
			`		if u == nil {`,                                       // 270: Eligible (Go 1.22+ header := var fresh per iter)
			`			return`,                                             // 271
			`		}`,                                                   // 272
			`		go func() {`,                                         // 273
			`			_ = u.X`,                                            // 274 col 8: NG001 on "u" when guard 270 deleted
			`		}()`,                                                 // 275
			`	}`,                                                    // 276
			`}`,                                                     // 277
			``,                                                      // 278
			`func F4WriteAfterClosureUnsupported(xs []*User) {`, // 279
			`	for i := range xs {`,                              // 280
			`		u := xs[i]`,                                      // 281
			`		if u == nil {`,                                   // 282: Unsupported[non-inheritable-closure-only-deref]
			`			return`,                                         // 283
			`		}`,                                               // 284
			`		go func() {`,                                     // 285
			`			_ = u.X`,                                        // 286
			`		}()`,                                             // 287
			`		u = norm(u)`,                                     // 288
			`	}`,                                                // 289
			`}`,                                                 // 290
			``,                                                  // 291
			`func F4OuterVarInLoopUnsupported(xs []*User) {`, // 292
			`	var u *User`,         // 293
			`	for i := range xs {`, // 294
			`		u = xs[i]`,          // 295
			`		if u == nil {`,      // 296: Unsupported[non-inheritable-closure-only-deref]
			`			return`,            // 297
			`		}`,                  // 298
			`		go func() {`,        // 299
			`			_ = u.X`,           // 300
			`		}()`,                // 301
			`	}`,                   // 302
			`}`,                    // 303
			``,                     // 304
			`// --- Finding 5: closure entry nil-evidence when inheritance fails ---`, // 305
			`func F5TrustedDowngradedIneligible() {`,                                  // 306
			`	var req *http.Request`,                                                  // 307
			`	h := func() {`,                                                          // 308
			`		if req == nil {`,                                                       // 309: Ineligible (trusted type *net/http.Request)
			`			return`,                                                               // 310
			`		}`,                                                                     // 311
			`		_ = req.Method`,                                                        // 312
			`	}`,                                                                      // 313
			`	req = newReq()`,                                                         // 314
			`	h()`,                                                                    // 315
			`}`,                                                                       // 316
			``,                                                                        // 317
			`func F5TrustedPostNilWriteEligible() {`,                                  // 318
			`	req := &http.Request{}`,                                                 // 319
			`	h := func() {`,                                                          // 320
			`		if req == nil {`,                                                       // 321: Eligible (req = nil injects local nil-evidence)
			`			return`,                                                               // 322
			`		}`,                                                                     // 323
			`		_ = req.Method`,                                                        // 324 col 7: NG001 on "req"
			`	}`,                                                                      // 325
			`	req = nil`,                                                              // 326
			`	h()`,                                                                    // 327
			`}`,                                                                       // 328
			``,                                                                        // 329
			`func f5UnexportedParamPostNilEligible(req *http.Request) {`, // 330
			`	h := func() {`,    // 331
			`		if req == nil {`, // 332: Eligible (req = nil injects local nil-evidence)
			`			return`,         // 333
			`		}`,               // 334
			`		_ = req.Method`,  // 335 col 7: NG001 on "req"
			`	}`,                // 336
			`	req = nil`,        // 337
			`	h()`,              // 338
			`}`,                 // 339
			``,                  // 340
			`func F5TrustedIIFEBeforeNilIneligible() {`, // 341
			`	req := &http.Request{}`,                   // 342
			`	func() {`,                                 // 343
			`		if req == nil {`,                         // 344: Ineligible (trusted type, IIFE runs before req = nil)
			`			return`,                                 // 345
			`		}`,                                       // 346
			`		_ = req.Method`,                          // 347
			`	}()`,                                      // 348
			`	req = nil`,                                // 349
			`}`,                                         // 350
			``,                                          // 351
			`func F5UntrustedIIFEBeforeNilIneligible() {`, // 352
			`	u := &User{X: 1}`,                           // 353
			`	func() {`,                                   // 354
			`		if u == nil {`,                             // 355: Ineligible (inherited non-nil in sync IIFE)
			`			return`,                                   // 356
			`		}`,                                         // 357
			`		_ = u.X`,                                   // 358
			`	}()`,                                        // 359
			`	u = nil`,                                    // 360
			`}`,                                           // 361
			``,                                            // 362
			`func F5UntrustedDowngradedStillStrictEligible() {`, // 363
			`	var u *User`,    // 364
			`	h := func() {`,  // 365
			`		if u == nil {`, // 366: Eligible in -strict (unknown non-trusted type)
			`			return`,       // 367
			`		}`,             // 368
			`		_ = u.X`,       // 369 col 7: NG001 on "u"
			`	}`,              // 370
			`	u = loadUser()`, // 371
			`	h()`,            // 372
			`}`,               // 373
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "mapclosureoracle.go"), src)

		type oracleRule struct {
			guardLine int // 0 means always emitted (baseline + mutated)
			diagLine  int
			diagCol   int
			category  string
			message   string
		}
		rules := []oracleRule{
			// Finding 1:
			{guardLine: 72, diagLine: 78, diagCol: 2, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m"`},
			{guardLine: 82, diagLine: 86, diagCol: 3, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m"`},
			{guardLine: 92, diagLine: 95, diagCol: 3, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m"`},
			{guardLine: 0, diagLine: 109, diagCol: 2, category: nilguard.CategoryIncompleteGuard, message: `invalidated write to map "m"`},
			// Finding 2:
			{guardLine: 115, diagLine: 118, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
			{guardLine: 122, diagLine: 125, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 126, diagLine: 129, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "req.User"`},
			{guardLine: 133, diagLine: 136, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 147, diagLine: 150, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 155, diagLine: 158, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "req.User"`},
			{guardLine: 170, diagLine: 173, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "a.Next"`},
			{guardLine: 177, diagLine: 180, diagCol: 6, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "n"`},
			{guardLine: 181, diagLine: 184, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "n"`},
			{guardLine: 184, diagLine: 187, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "n.Next"`},
			// Finding 3:
			{guardLine: 0, diagLine: 213, diagCol: 6, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
			{guardLine: 0, diagLine: 217, diagCol: 2, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "r.Cfg"`},
			{guardLine: 0, diagLine: 221, diagCol: 6, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
			{guardLine: 222, diagLine: 225, diagCol: 2, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "s.DB"`},
			{guardLine: 0, diagLine: 229, diagCol: 6, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
			{guardLine: 0, diagLine: 230, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "s.DB"`},
			// Finding 4:
			{guardLine: 242, diagLine: 246, diagCol: 8, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "u"`},
			{guardLine: 270, diagLine: 274, diagCol: 8, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "u"`},
			// Finding 5:
			{guardLine: 321, diagLine: 324, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 332, diagLine: 335, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 366, diagLine: 369, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "u"`},
		}

		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "map_closure_handwritten_oracle",
				Doc:  "independent hand-written policy oracle for Findings 1-5",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutatedLines := make(map[int]bool)
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok {
								return true
							}
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
							return true
						})
						for _, r := range rules {
							if r.guardLine == 0 || mutatedLines[r.guardLine] {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
									Category: r.category,
									Message:  r.message,
								})
							}
						}
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(mapclosureoracle): %v", err)
		}

		wantEligibleLines := []int{
			72, 82, 92, // Finding 1
			115, 122, 126, 133, 147, 155, 170, 177, 181, 184, // Finding 2
			222,      // Finding 3
			242, 270, // Finding 4
			321, 332, 366, // Finding 5
		}
		gotEligibleLines := make([]int, 0, len(rep.Results))
		for _, res := range rep.Results {
			gotEligibleLines = append(gotEligibleLines, res.Site.Line)
		}
		if !slices.Equal(gotEligibleLines, wantEligibleLines) {
			t.Fatalf("mapclosureoracle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
				gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
		}
		if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
			rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("mapclosureoracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
		}

		wantIneligible := map[int]string{
			26:  "subsequent dereference independently nil-guarded",
			35:  "subsequent dereference independently nil-guarded",
			44:  "subsequent dereference independently nil-guarded",
			55:  "non-nil origin: map range body entry",
			64:  "already guarded by dominating nil check",
			101: "already reported in baseline",
			137: "subsequent dereference independently nil-guarded",
			140: "already guarded by dominating nil check",
			152: ineligibleNoSubsequentUse,
			167: ineligibleNoSubsequentUse,
			193: "subsequent dereference independently nil-guarded",
			196: "already guarded by dominating nil check",
			205: "pass-only",
			214: "outer pointer prefix r.Cfg is unguarded",
			231: "already dereferenced before guard",
			255: "subsequent dereference independently nil-guarded",
			259: "inherited non-nil from enclosing scope",
			309: "trusted type *net/http.Request",
			344: "trusted type *net/http.Request",
			355: "inherited non-nil from enclosing scope",
		}
		gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
		for _, ig := range rep.IneligibleGuards {
			gotIneligible[ig.Site.Line] = ig.Reason
		}
		if len(gotIneligible) != len(wantIneligible) {
			t.Fatalf("mapclosureoracle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
		}
		for line, wantReason := range wantIneligible {
			if got := gotIneligible[line]; got != wantReason {
				t.Errorf("mapclosureoracle Ineligible line %d reason = %q, want %q", line, got, wantReason)
			}
		}

		wantUnsupported := map[string]int{
			"compound-condition":                 1, // line 162
			"non-inheritable-closure-only-deref": 2, // lines 282, 296
		}
		if rep.Unsupported != 3 {
			t.Fatalf("mapclosureoracle Unsupported = %d, want 3; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
		}
		for reason, wantCount := range wantUnsupported {
			if got := rep.UnsupportedByReason[reason]; got != wantCount {
				t.Errorf("mapclosureoracle UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
			}
		}
	})

	t.Run("Go 1.21 independent oracle: body-declared local stays inheritable while header := loop var does not", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/mapclosurego121\n\ngo 1.21\n")
		src := strings.Join([]string{
			`package mapclosurego121`,               // 1
			``,                                      // 2
			`type User struct{ X int }`,             // 3
			`func norm(u *User) *User { return u }`, // 4
			``,                                      // 5
			`func BodyDeclaredFreshInGo121(xs []*User) {`, // 6
			`	for i := range xs {`,                        // 7
			`		u := xs[i]`,                                // 8
			`		u = norm(u)`,                               // 9
			`		if u == nil {`,                             // 10: Eligible (body-declared local is fresh in EVERY Go version)
			`			return`,                                   // 11
			`		}`,                                         // 12
			`		go func() {`,                               // 13
			`			_ = u.X`,                                  // 14 col 8: NG001 on "u"
			`		}()`,                                       // 15
			`	}`,                                          // 16
			`}`,                                           // 17
			``,                                            // 18
			`func HeaderVarNotFreshInGo121(xs []*User) {`, // 19
			`	for _, u := range xs {`,                     // 20
			`		u = norm(u)`,                               // 21
			`		if u == nil {`,                             // 22: Unsupported[non-inheritable-closure-only-deref] in Go 1.21
			`			return`,                                   // 23
			`		}`,                                         // 24
			`		go func() {`,                               // 25
			`			_ = u.X`,                                  // 26
			`		}()`,                                       // 27
			`	}`,                                          // 28
			`}`,                                           // 29
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "go121.go"), src)

		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "map_closure_go121_oracle",
				Doc:  "independent Go 1.21 loop-var closure oracle",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutated10 := false
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok && tf.Line(ifStmt.Pos()) == 10 {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
									mutated10 = true
								}
							}
							return true
						})
						if mutated10 {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(14) + token.Pos(7),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  `unguarded use of pointer "u"`,
							})
						}
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(mapclosurego121): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 {
			t.Fatalf("mapclosurego121 report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v; ineligible=%+v; unsupported=%v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
		}
		if rep.Results[0].Site.Line != 10 {
			t.Errorf("mapclosurego121 eligible line = %d, want 10", rep.Results[0].Site.Line)
		}
		if rep.Unsupported != 1 || rep.UnsupportedByReason["non-inheritable-closure-only-deref"] != 1 {
			t.Errorf("mapclosurego121 Unsupported = %d (%v), want 1 (non-inheritable-closure-only-deref=1)", rep.Unsupported, rep.UnsupportedByReason)
		}
	})
}

func TestMapProofsClosureAndEnclosingUseEdgeCases(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/mapclosureedges\n\ngo 1.25\n")
	edgesSrc := strings.Join([]string{
		`package mapclosureedges`,    // 1
		``,                           // 2
		`import (`,                   // 3
		`	"errors"`,                  // 4
		`	"net/http"`,                // 5
		`)`,                          // 6
		``,                           // 7
		`type User struct{ X int }`,  // 8
		`type Box struct{ U *User }`, // 9
		`type Node struct {`,         // 10
		`	Val  int`,                  // 11
		`	Next *Node`,                // 12
		`}`,                          // 13
		`type MyErr struct {`,        // 14
		`	Code int`,                  // 15
		`	Sub  *User`,                // 16
		`}`,                          // 17
		``,                           // 18
		`func (e *MyErr) Error() string { return "err" }`, // 19
		``,                           // 20
		`type Req struct {`,          // 21
		`	Headers map[string]string`, // 22
		`}`,                          // 23
		``,                           // 24
		`func newReq() *http.Request { return &http.Request{} }`, // 25
		`func loadUser() *User       { return &User{X: 1} }`,     // 26
		`func sink(u *User)          { _ = u }`,                  // 27
		`func mutateBox(bp **Box)    { _ = bp }`,                 // 28
		``,                                                       // 25
		`func ParallelSwapPreservesSwappedEq(a, b *User) int {`,  // 26
		`	x := a`,           // 27
		`	y := b`,           // 28
		`	a, b = b, a`,      // 29
		`	if a == nil {`,    // 30: Ineligible (y guarded at 33)
		`		return 0`,        // 31
		`	}`,                // 32
		`	if y == nil {`,    // 33: Ineligible (a == y after swap!)
		`		return 0`,        // 34
		`	}`,                // 35
		`	if x == nil {`,    // 36: Eligible (a != x after swap!)
		`		return 0`,        // 37
		`	}`,                // 38
		`	return y.X + x.X`, // 39
		`}`,                 // 40
		``,                  // 41
		`func ParallelSwapSingleGuard(a, b *User) int {`, // 42
		`	y := b`,        // 43
		`	a, b = b, a`,   // 44
		`	if a == nil {`, // 45: Eligible (protects y via a == y!)
		`		return 0`,     // 46
		`	}`,             // 47
		`	return y.X`,    // 48
		`}`,              // 49
		``,               // 50
		`func JoinEqIntersection(c bool, a, b *User) int {`, // 51
		`	var q *User`,            // 52
		`	if c {`,                 // 53
		`		q = a`,                 // 54
		`	} else {`,               // 55
		`		q = b`,                 // 56
		`	}`,                      // 57
		`	if q == nil {`,          // 58
		`		return 0`,              // 59
		`	}`,                      // 60
		`	if a == nil {`,          // 61: Eligible (join dropped q == a)
		`		return 0`,              // 62
		`	}`,                      // 63
		`	var r *User`,            // 64
		`	if c {`,                 // 65
		`		r = b`,                 // 66
		`	} else {`,               // 67
		`		r = b`,                 // 68
		`	}`,                      // 69
		`	if r == nil {`,          // 70
		`		return 0`,              // 71
		`	}`,                      // 72
		`	if b == nil {`,          // 73: Ineligible (join kept r == b)
		`		return 0`,              // 74
		`	}`,                      // 75
		`	return a.X + b.X + q.X`, // 76
		`}`,                       // 77
		``,                        // 78
		`func ErrorsAsBreaksEq(t *MyErr, err error) int {`, // 79
		`	q := t`,                  // 80
		`	if errors.As(err, &t) {`, // 81
		`		if q == nil {`,          // 82: Eligible (errors.As broke q == t)
		`			return 0`,              // 83
		`		}`,                      // 84
		`		return q.Code + t.Code`, // 85
		`	}`,                       // 86
		`	return 0`,                // 87
		`}`,                        // 88
		``,                         // 89
		`func ClearAndDeleteBreakEq(m map[string]*User, k string) int {`, // 90
		`	u := m[k]`,                       // 91
		`	delete(m, k)`,                    // 92
		`	if u == nil {`,                   // 93
		`		return 0`,                       // 94
		`	}`,                               // 95
		`	if m[k] == nil {`,                // 96: Eligible (delete broke u == m[k])
		`		return 0`,                       // 97
		`	}`,                               // 98
		`	sum := m[k].X`,                   // 99
		`	v := m[k]`,                       // 100
		`	clear(m)`,                        // 101
		`	if v == nil {`,                   // 102
		`		return 0`,                       // 103
		`	}`,                               // 104
		`	if m[k] == nil {`,                // 105: Eligible (clear broke v == m[k])
		`		return 0`,                       // 106
		`	}`,                               // 107
		`	return sum + m[k].X + u.X + v.X`, // 108
		`}`,                                // 109
		``,                                 // 110
		`func PostGuardCopyGuardedIneligible(p *User) int {`, // 111
		`	if p == nil {`, // 112: Ineligible (q := p; if q == nil guards p too!)
		`		return 0`,     // 113
		`	}`,             // 114
		`	q := p`,        // 115
		`	if q == nil {`, // 116: Ineligible (p already guarded q)
		`		return 0`,     // 117
		`	}`,             // 118
		`	return p.X`,    // 119
		`}`,              // 120
		``,               // 121
		`func LoopBackEdgeCopyGuard(n *Node) int {`, // 122
		`	if n == nil {`,    // 123: Eligible, invalidated=false
		`		return 0`,        // 124
		`	}`,                // 125
		`	sum := 0`,         // 126
		`	for {`,            // 127
		`		sum += n.Val`,    // 128
		`		n = n.Next`,      // 129
		`		cur := n`,        // 130
		`		if cur == nil {`, // 131
		`			return sum`,     // 132
		`		}`,               // 133
		`	}`,                // 134
		`}`,                 // 135
		``,                  // 136
		`func MapWriteUnguardedOuterPrefixKeepsMapEligible(req *Req) {`, // 137
		`	req.Headers["a"] = "1"`,  // 138
		`	if req.Headers == nil {`, // 139: Eligible (line 138 only proved req!)
		`		return`,                 // 140
		`	}`,                       // 141
		`	req.Headers["b"] = "2"`,  // 142
		`}`,                        // 143
		``,                         // 144
		`func CommaOkNonStableAndMakeNotInvalidated(m map[string]string, fn func() string) {`, // 145
		`	if m == nil {`,                 // 146: Ineligible (ok == true proves m != nil even for fn())
		`		return`,                       // 147
		`	}`,                             // 148
		`	if _, ok := m[fn()]; ok {`,     // 149
		`		m["x"] = "1"`,                 // 150
		`	}`,                             // 151
		`	m2 := make(map[string]string)`, // 152
		`	if _, ok := m2["k"]; !ok {`,    // 153
		`		if m2 == nil {`,               // 154: Ineligible (!ok does not overwrite make())
		`			return`,                      // 155
		`		}`,                            // 156
		`		m2["k"] = "v"`,                // 157
		`	}`,                             // 158
		`}`,                              // 159
		``,                               // 160
		`func ClosureNilEvidenceMatrix(cond bool) {`, // 161
		`	req1 := &http.Request{}`,                   // 162
		`	h1 := func() {`,                            // 163
		`		if req1 == nil {`,                         // 164: Eligible (nil branch injects localNilEvidence)
		`			return`,                                  // 165
		`		}`,                                        // 166
		`		_ = req1.Method`,                          // 167
		`	}`,                                         // 168
		`	if cond {`,                                 // 169
		`		req1 = newReq()`,                          // 170
		`	} else {`,                                  // 171
		`		req1 = nil`,                               // 172
		`	}`,                                         // 173
		`	h1()`,                                      // 174
		`	var req2 *http.Request`,                    // 175
		`	h2 := func() {`,                            // 176
		`		if req2 == nil {`,                         // 177: Eligible (no post-creation write, retains localNilEvidence)
		`			return`,                                  // 178
		`		}`,                                        // 179
		`		_ = req2.Method`,                          // 180
		`	}`,                                         // 181
		`	h2()`,                                      // 182
		`	var req3 *http.Request`,                    // 183
		`	defer func() {`,                            // 184
		`		if req3 == nil {`,                         // 185: Ineligible (downgraded trusted type by req3 = newReq())
		`			return`,                                  // 186
		`		}`,                                        // 187
		`		_ = req3.Method`,                          // 188
		`	}()`,                                       // 189
		`	req3 = newReq()`,                           // 190
		`}`,                                          // 191
		``,                                           // 192
		`func EnclosingBlockUseViaEqAlias(cond bool, p *User) int {`, // 193
		`	q := p`,         // 194
		`	if cond {`,      // 195
		`		if q == nil {`, // 196: Ineligible (non-dominating branch guard)
		`			return 0`,     // 197
		`		}`,             // 198
		`	}`,              // 199
		`	return p.X`,     // 200
		`}`,               // 201
		``,                // 202
		`func NonPanickingUseViaEqAlias(m map[string]int) int {`, // 207
		`	m2 := m`,        // 208
		`	if m2 == nil {`, // 209: Ineligible (only used in non-panicking op len(m))
		`		return 0`,      // 210
		`	}`,              // 211
		`	return len(m)`,  // 212
		`}`,               // 213
		``,                // 214
		`func ErrorsAsBreaksSubPathEq(t *MyErr, err error) int {`, // 215
		`	if t == nil {`,           // 216
		`		return 0`,               // 217
		`	}`,                       // 218
		`	u := t.Sub`,              // 219
		`	if u == nil {`,           // 220: Eligible (errors.As breaks u == t.Sub!)
		`		return 0`,               // 221
		`	}`,                       // 222
		`	if errors.As(err, &t) {`, // 223
		`		if t.Sub == nil {`,      // 224: Eligible (u == t.Sub was killed by errors.As)
		`			return 0`,              // 225
		`		}`,                      // 226
		`		return t.Sub.X + u.X`,   // 227
		`	}`,                       // 228
		`	return u.X`,              // 229
		`}`,                        // 230
		``,                         // 231
		`func AddrTakenBreaksEqPostGuard(b *Box) int {`, // 232
		`	if b == nil {`,      // 233
		`		return 0`,          // 234
		`	}`,                  // 235
		`	u := b.U`,           // 236
		`	if u == nil {`,      // 237: Eligible (protects u.X; mutateBox breaks u == b.U)
		`		return 0`,          // 238
		`	}`,                  // 239
		`	mutateBox(&b)`,      // 240
		`	if b == nil {`,      // 241
		`		return 0`,          // 242
		`	}`,                  // 243
		`	if b.U == nil {`,    // 244: Eligible (mutateBox(&b) broke u == b.U)
		`		return 0`,          // 245
		`	}`,                  // 246
		`	return b.U.X + u.X`, // 247
		`}`,                   // 248
		``,                    // 249
		`func JoinOneSidedBoolPredBothDirections(c bool, m1, m2 map[string]string) {`, // 250
		`	var ok1 bool`,                  // 251
		`	if c {`,                        // 252
		`		m1 = make(map[string]string)`, // 253
		`		ok1 = true`,                   // 254
		`	} else {`,                      // 255
		`		_, ok1 = m1["k"]`,             // 256
		`	}`,                             // 257
		`	if ok1 {`,                      // 258
		`		if m1 == nil {`,               // 259: Ineligible (m1 proven non-nil across join when ok1)
		`			return`,                      // 260
		`		}`,                            // 261
		`		m1["k"] = "1"`,                // 262
		`	}`,                             // 263
		`	var ok2 bool`,                  // 264
		`	if c {`,                        // 265
		`		_, ok2 = m2["k"]`,             // 266
		`	} else {`,                      // 267
		`		m2 = make(map[string]string)`, // 268
		`		ok2 = true`,                   // 269
		`	}`,                             // 270
		`	if ok2 {`,                      // 271
		`		if m2 == nil {`,               // 272: Ineligible (m2 proven non-nil across join when ok2)
		`			return`,                      // 273
		`		}`,                            // 274
		`		m2["k"] = "2"`,                // 275
		`	}`,                             // 276
		`}`,                              // 277
		``,                               // 278
		`func ParallelAssignInvalidatesOtherLHS(a, b, c *User, box, other *Box) int {`, // 279
		`	if box == nil || other == nil {`,                                             // 280
		`		return 0`,                                                                   // 281
		`	}`,                                                                           // 282
		`	a, a = b, c`,                                                                 // 283: a overwritten at slot 1 -> a != b, a == c
		`	if a == nil {`,                                                               // 284
		`		return 0`,                                                                   // 285
		`	}`,                                                                           // 286
		`	if b == nil {`,                                                               // 287: Eligible (a != b because later LHS overwrote a)
		`		return 0`,                                                                   // 288
		`	}`,                                                                           // 289
		`	box.U, box = c, other`,                                                       // 290: box overwritten -> box.U != c
		`	if box.U == nil {`,                                                           // 291: Eligible (box overwritten at slot 1!)
		`		return 0`,                                                                   // 292
		`	}`,                                                                           // 293
		`	return a.X + b.X + box.U.X`,                                                  // 294
		`}`,                                                                            // 295
		`type RecMap map[string]RecMap`,                                                // 296
		`func MapCommaOkOverwritesOwnBase(m RecMap) {`, // 297
		`	var ok bool`,    // 298
		`	m, ok = m["k"]`, // 299: lhs[0]=m overwrote m, so ok does NOT prove new m != nil!
		`	if ok {`,        // 300
		`		if m == nil {`, // 301: Eligible (ok did NOT prove overwritten m != nil)
		`			return`,       // 302
		`		}`,             // 303
		`		m["x"] = nil`,  // 304
		`	}`,              // 305
		`}`,               // 306
		``,                // 307
		`func LabeledBreakInPostGuardLoop(p *User, flag bool) int {`, // 308
		`	if p == nil {`,            // 309: Eligible (break out of outer loop still reaches p.X)
		`		return 0`,                // 310
		`	}`,                        // 311
		`outer:`,                    // 312
		`	for i := 0; i < 2; i++ {`, // 313
		`		switch {`,                // 314
		`		case flag:`,              // 315
		`			if i == 0 {`,            // 316
		`				break outer`,           // 317
		`			}`,                      // 318
		`		default:`,                // 319
		`			return 0`,               // 320
		`		}`,                       // 321
		`	}`,                        // 322
		`	return p.X`,               // 323
		`}`,                         // 324
		``,                          // 325
		`var _ = []any{loadUser, sink, Box{}, mutateBox}`, // 326
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "edges.go"), edgesSrc)

	targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
	if err != nil {
		t.Fatalf("findGuardTargets(mapclosureedges): %v", err)
	}

	eligibleByLine := make(map[int]guardTarget, len(targets))
	for _, gt := range targets {
		eligibleByLine[gt.site.Line] = gt
	}
	ineligByLine := make(map[int]string, len(ineligible))
	for _, ig := range ineligible {
		ineligByLine[ig.Site.Line] = ig.Reason
	}

	// ParallelSwapPreservesSwappedEq & ParallelSwapSingleGuard:
	if ineligByLine[34] != "subsequent dereference independently nil-guarded" {
		t.Errorf("ParallelSwap a@34 reason = %q, want independently nil-guarded", ineligByLine[34])
	}
	if ineligByLine[37] != "already guarded by dominating nil check" {
		t.Errorf("ParallelSwap y@37 reason = %q, want already guarded by dominating nil check", ineligByLine[37])
	}
	if _, ok := eligibleByLine[40]; !ok {
		t.Errorf("ParallelSwap x@40 expected Eligible; ineligible=%q", ineligByLine[40])
	}
	if _, ok := eligibleByLine[49]; !ok {
		t.Errorf("ParallelSwapSingleGuard a@49 expected Eligible; ineligible=%q", ineligByLine[49])
	}

	// JoinEqIntersection:
	if _, ok := eligibleByLine[65]; !ok {
		t.Errorf("JoinEqIntersection a@65 expected Eligible; ineligible=%q", ineligByLine[65])
	}
	if ineligByLine[77] != "already guarded by dominating nil check" {
		t.Errorf("JoinEqIntersection b@77 reason = %q, want already guarded by dominating nil check", ineligByLine[77])
	}

	// ErrorsAsBreaksEq:
	if _, ok := eligibleByLine[86]; !ok {
		t.Errorf("ErrorsAsBreaksEq q@86 expected Eligible; ineligible=%q", ineligByLine[86])
	}

	// ClearAndDeleteBreakEq:
	if _, ok := eligibleByLine[100]; !ok {
		t.Errorf("ClearAndDeleteBreakEq m[k]@100 expected Eligible; ineligible=%q", ineligByLine[100])
	}
	if _, ok := eligibleByLine[109]; !ok {
		t.Errorf("ClearAndDeleteBreakEq m[k]@109 expected Eligible; ineligible=%q", ineligByLine[109])
	}

	// PostGuardCopyGuardedIneligible:
	if ineligByLine[116] != "subsequent dereference independently nil-guarded" {
		t.Errorf("PostGuardCopyGuarded p@116 reason = %q, want independently nil-guarded", ineligByLine[116])
	}
	if ineligByLine[120] != "already guarded by dominating nil check" {
		t.Errorf("PostGuardCopyGuarded q@120 reason = %q, want already guarded", ineligByLine[120])
	}

	// LoopBackEdgeCopyGuard:
	gtLoop, ok := eligibleByLine[127]
	if !ok {
		t.Errorf("LoopBackEdgeCopyGuard n@127 expected Eligible; ineligible=%q", ineligByLine[127])
	} else if gtLoop.allPostUsesInvalidated() {
		t.Errorf("LoopBackEdgeCopyGuard n@127 unexpectedly invalidated; postUses=%+v", gtLoop.postUses)
	}

	// MapWriteUnguardedOuterPrefixKeepsMapEligible:
	if _, ok := eligibleByLine[143]; !ok {
		t.Errorf("MapWriteUnguardedOuterPrefix req.Headers@143 expected Eligible; ineligible=%q", ineligByLine[143])
	}

	// CommaOkNonStableAndMakeNotInvalidated:
	if ineligByLine[150] != "subsequent dereference independently nil-guarded" {
		t.Errorf("CommaOkNonStable m@150 reason = %q, want independently nil-guarded", ineligByLine[150])
	}
	if ineligByLine[158] != "non-nil origin: make(map...) allocation" {
		t.Errorf("CommaOkMakeNotInvalidated m2@158 reason = %q, want non-nil origin: make(map...) allocation", ineligByLine[158])
	}

	// ClosureNilEvidenceMatrix:
	if _, ok := eligibleByLine[168]; !ok {
		t.Errorf("ClosureNilEvidenceMatrix req1@168 expected Eligible; ineligible=%q", ineligByLine[168])
	}
	if _, ok := eligibleByLine[181]; !ok {
		t.Errorf("ClosureNilEvidenceMatrix req2@181 expected Eligible; ineligible=%q", ineligByLine[181])
	}
	if ineligByLine[189] != "trusted type *net/http.Request" {
		t.Errorf("ClosureNilEvidenceMatrix req3@189 reason = %q, want trusted type *net/http.Request", ineligByLine[189])
	}

	// EnclosingBlockUseViaEqAlias & NonPanickingUseViaEqAlias:
	if ineligByLine[200] != "non-dominating branch guard: sibling path reaches use unguarded" {
		t.Errorf("EnclosingBlockUseViaEqAlias q@200 reason = %q, want non-dominating branch guard", ineligByLine[200])
	}
	if ineligByLine[209] != "only used in non-panicking operation" {
		t.Errorf("NonPanickingUseViaEqAlias m2@209 reason = %q, want only used in non-panicking operation", ineligByLine[209])
	}

	// ErrorsAsBreaksSubPathEq:
	if _, ok := eligibleByLine[220]; !ok {
		t.Errorf("ErrorsAsBreaksSubPathEq u@220 expected Eligible; ineligible=%q", ineligByLine[220])
	}
	if _, ok := eligibleByLine[224]; !ok {
		t.Errorf("ErrorsAsBreaksSubPathEq t.Sub@224 expected Eligible; ineligible=%q", ineligByLine[224])
	}

	// AddrTakenBreaksEqPostGuard:
	if _, ok := eligibleByLine[237]; !ok {
		t.Errorf("AddrTakenBreaksEqPostGuard u@237 expected Eligible; ineligible=%q", ineligByLine[237])
	}
	if _, ok := eligibleByLine[244]; !ok {
		t.Errorf("AddrTakenBreaksEqPostGuard b.U@244 expected Eligible; ineligible=%q", ineligByLine[244])
	}

	// JoinOneSidedBoolPredBothDirections:
	if ineligByLine[259] != "already guarded by dominating nil check" {
		t.Errorf("JoinOneSidedBoolPred m1@259 reason = %q, want already guarded by dominating nil check", ineligByLine[259])
	}
	if ineligByLine[272] != "already guarded by dominating nil check" {
		t.Errorf("JoinOneSidedBoolPred m2@272 reason = %q, want already guarded by dominating nil check", ineligByLine[272])
	}

	// ParallelAssignInvalidatesOtherLHS:
	if _, ok := eligibleByLine[287]; !ok {
		t.Errorf("ParallelAssignInvalidatesOtherLHS b@287 expected Eligible; ineligible=%q", ineligByLine[287])
	}
	if _, ok := eligibleByLine[291]; !ok {
		t.Errorf("ParallelAssignInvalidatesOtherLHS box.U@291 expected Eligible; ineligible=%q", ineligByLine[291])
	}

	// MapCommaOkOverwritesOwnBase:
	if _, ok := eligibleByLine[301]; !ok {
		t.Errorf("MapCommaOkOverwritesOwnBase m@301 expected Eligible; ineligible=%q", ineligByLine[301])
	}

	// LabeledBreakInPostGuardLoop:
	if _, ok := eligibleByLine[309]; !ok {
		t.Errorf("LabeledBreakInPostGuardLoop p@309 expected Eligible; ineligible=%q", ineligByLine[309])
	}
}

func TestClosureCFGReachabilityAndLoopControlFlow(t *testing.T) {
	t.Run("Finding 1: CFG reachability for post-creation closure writes", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f1cfg\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f1cfg`,             // 1
			``,                          // 2
			`import "net/http"`,         // 3
			``,                          // 4
			`type User struct{ X int }`, // 5
			`func normalize(u *User) *User { return u }`,               // 6
			`func normReq(r *http.Request) *http.Request { return r }`, // 7
			``, // 8
			// 1a: Early-return branch -> outer Eligible, redundant inner Ineligible.
			`func EarlyReturnUnreachableWrite(p *User, async bool) {`, // 9
			`	if p == nil {`,    // 10: Eligible
			`		return`,          // 11
			`	}`,                // 12
			`	if async {`,       // 13
			`		go func() {`,     // 14
			`			_ = p.X`,        // 15
			`		}()`,             // 16
			`		return`,          // 17
			`	}`,                // 18
			`	p = normalize(p)`, // 19
			`	_ = p`,            // 20
			`}`,                 // 21
			``,                  // 22
			`func EarlyReturnRedundantInnerGuard(p *User, async bool) {`, // 23
			`	if p == nil {`,    // 24: Ineligible (inner independently guards)
			`		return`,          // 25
			`	}`,                // 26
			`	if async {`,       // 27
			`		go func() {`,     // 28
			`			if p == nil {`,  // 29: Ineligible (inherited non-nil from enclosing scope)
			`				return`,        // 30
			`			}`,              // 31
			`			_ = p.X`,        // 32
			`		}()`,             // 33
			`		return`,          // 34
			`	}`,                // 35
			`	p = normalize(p)`, // 36
			`	_ = p`,            // 37
			`}`,                 // 38
			``,                  // 39
			// 1b: Mutually exclusive if/else -> outer Eligible, redundant inner Ineligible.
			`func IfElseMutuallyExclusiveWrite(p *User, async bool) {`, // 40
			`	if p == nil {`,     // 41: Eligible
			`		return`,           // 42
			`	}`,                 // 43
			`	if async {`,        // 44
			`		go func() {`,      // 45
			`			_ = p.X`,         // 46
			`		}()`,              // 47
			`	} else {`,          // 48
			`		p = normalize(p)`, // 49
			`		_ = p`,            // 50
			`	}`,                 // 51
			`}`,                  // 52
			``,                   // 53
			// 1c: Same-branch post-write negative control -> Unsupported[non-inheritable-closure-only-deref].
			`func SameBranchPostWrite(p *User, async bool) {`, // 54
			`	if p == nil {`,     // 55: Unsupported[non-inheritable-closure-only-deref]
			`		return`,           // 56
			`	}`,                 // 57
			`	if async {`,        // 58
			`		go func() {`,      // 59
			`			_ = p.X`,         // 60
			`		}()`,              // 61
			`		p = normalize(p)`, // 62
			`		_ = p`,            // 63
			`	}`,                 // 64
			`}`,                  // 65
			``,                   // 66
			// 1d: Loop-body local with early-continue and else write inside loop -> Eligible.
			`func LoopBodyLocalContinueAndElse(xs []*User, async bool) {`, // 67
			`	for i := range xs {`, // 68
			`		u := xs[i]`,         // 69
			`		if u == nil {`,      // 70: Eligible
			`			return`,            // 71
			`		}`,                  // 72
			`		if async {`,         // 73
			`			go func() {`,       // 74
			`				_ = u.X`,          // 75
			`			}()`,               // 76
			`			continue`,          // 77
			`		}`,                  // 78
			`		u = normalize(u)`,   // 79
			`		_ = u`,              // 80
			`	}`,                   // 81
			`}`,                    // 82
			``,                     // 83
			// 1e: Loop-body local with post-creation write in SAME iteration -> Unsupported.
			`func LoopBodyLocalSameIterPostWrite(xs []*User, async bool) {`, // 84
			`	for i := range xs {`, // 85
			`		u := xs[i]`,         // 86
			`		if u == nil {`,      // 87: Unsupported[non-inheritable-closure-only-deref]
			`			return`,            // 88
			`		}`,                  // 89
			`		if async {`,         // 90
			`			go func() {`,       // 91
			`				_ = u.X`,          // 92
			`			}()`,               // 93
			`			u = normalize(u)`,  // 94
			`			_ = u`,             // 95
			`		}`,                  // 96
			`	}`,                   // 97
			`}`,                    // 98
			``,                     // 99
			// 1f: Nested closures (local in outerLit + enclosing var in outer func + sync IIFE outerLit).
			`func NestedClosureCFG(p *User, async bool) {`, // 100
			`	outer := func(local *User) {`,                // 101
			`		if local == nil {`,                          // 102: Eligible (local to outerLit, unreachable write)
			`			return`,                                    // 103
			`		}`,                                          // 104
			`		if async {`,                                 // 105
			`			go func() {`,                               // 106
			`				_ = local.X`,                              // 107
			`			}()`,                                       // 108
			`			return`,                                    // 109
			`		}`,                                          // 110
			`		local = normalize(local)`,                   // 111
			`		_ = local`,                                  // 112
			`	}`,                                           // 113
			`	outer(p)`,                                    // 114
			`	if p == nil {`,                               // 115: Eligible (sync IIFE outerLit has unreachable write from innerLit)
			`		return`,                                     // 116
			`	}`,                                           // 117
			`	func() {`,                                    // 118
			`		if async {`,                                 // 119
			`			go func() {`,                               // 120
			`				_ = p.X`,                                  // 121
			`			}()`,                                       // 122
			`			return`,                                    // 123
			`		}`,                                          // 124
			`		p = normalize(p)`,                           // 125
			`		_ = p`,                                      // 126
			`	}()`,                                         // 127
			`}`,                                            // 128
			``,                                             // 129
			// 1g: Disjoint select case & range early return vs reachable range back-edge.
			`func SelectDisjointCaseAndRangeReturn(ch1, ch2 <-chan *User, xs []*User, p *User, async bool) {`, // 130
			`	if p == nil {`,         // 131: Eligible (select case 2 cannot reach case 1 write)
			`		return`,               // 132
			`	}`,                     // 133
			`	select {`,              // 134
			`	case p = <-ch1:`,       // 135
			`		_ = p`,                // 136
			`	case <-ch2:`,           // 137
			`		go func() {`,          // 138
			`			_ = p.X`,             // 139
			`		}()`,                  // 140
			`	}`,                     // 141
			`	var r *User`,           // 142
			`	for _, r = range xs {`, // 143
			`		if r == nil {`,        // 144: Eligible (returns immediately after go func, never loops back!)
			`			return`,              // 145
			`		}`,                    // 146
			`		if async {`,           // 147
			`			go func() {`,         // 148
			`				_ = r.X`,            // 149
			`			}()`,                 // 150
			`			return`,              // 151
			`		}`,                    // 152
			`	}`,                     // 153
			`}`,                      // 154
			``,                       // 155
			// 1h: classifyFailedClosureCaptureWrites CFG reachability: unreachable explicit nil does NOT inject localNilEvidence.
			`func FailedCaptureCFGReachability(req *http.Request, async bool) {`, // 156
			`	if async {`,          // 157
			`		h := func() {`,      // 158
			`			if req == nil {`,   // 159: Ineligible (trusted type: unreachable req=nil did NOT inject localNilEvidence)
			`				return`,           // 160
			`			}`,                 // 161
			`			_ = req.Method`,    // 162
			`		}`,                  // 163
			`		req = normReq(req)`, // 164: non-nil write -> fails inheritance without explicit nil
			`		h()`,                // 165
			`		return`,             // 166
			`	}`,                   // 167
			`	req = nil`,           // 168: UNREACHABLE from h!
			`	_ = req`,             // 169
			`}`,                    // 170
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f1cfg.go"), src)

		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f1cfg): %v", err)
		}
		eligLines := make([]int, 0, len(targets))
		for _, gt := range targets {
			eligLines = append(eligLines, gt.site.Line)
		}
		wantElig := []int{10, 41, 70, 102, 115, 131, 144}
		if !slices.Equal(eligLines, wantElig) {
			t.Fatalf("f1cfg eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v", eligLines, wantElig, ineligible, unsupported)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[24] != "subsequent dereference independently nil-guarded" {
			t.Errorf("line 24 reason = %q, want independently nil-guarded", ineligByLine[24])
		}
		if ineligByLine[29] != "inherited non-nil from enclosing scope" {
			t.Errorf("line 29 reason = %q, want inherited non-nil from enclosing scope", ineligByLine[29])
		}
		if ineligByLine[159] != "trusted type *net/http.Request" {
			t.Errorf("line 159 reason = %q, want trusted type *net/http.Request", ineligByLine[159])
		}
		if unsupported["non-inheritable-closure-only-deref"] != 2 {
			t.Errorf("f1cfg unsupported[non-inheritable-closure-only-deref] = %d, want 2 (all=%v)",
				unsupported["non-inheritable-closure-only-deref"], unsupported)
		}
	})

	t.Run("Finding 2: preserve caller unmutated eqAliases across applySyncIIFEFacts", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f2iife\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f2iife`,                  // 1
			``,                                // 2
			`import "errors"`,                 // 3
			``,                                // 4
			`type User struct{ X int }`,       // 5
			`type MyErr struct{ Msg string }`, // 6
			`func (e *MyErr) Error() string { return e.Msg }`, // 7
			`func load() *User { return &User{X: 1} }`,        // 8
			`func logPrint() {}`,                              // 9
			`func mutatePtr(pp **User) { _ = pp }`,            // 10
			``,                                                // 11
			`func PreservesUntouchedEqSingleGuard(p *User) int {`, // 12
			`	q := p`,        // 13
			`	func() {`,      // 14
			`		logPrint()`,   // 15
			`	}()`,           // 16
			`	if q == nil {`, // 17: Eligible (q == p preserved across IIFE!)
			`		return 0`,     // 18
			`	}`,             // 19
			`	return p.X`,    // 20
			`}`,              // 21
			``,               // 22
			`func PreservesUntouchedEqRedundantSecondGuard(p *User) int {`, // 23
			`	q := p`,        // 24
			`	func() {`,      // 25
			`		logPrint()`,   // 26
			`	}()`,           // 27
			`	if q == nil {`, // 28: Ineligible (independently guarded by line 31)
			`		return 0`,     // 29
			`	}`,             // 30
			`	if p == nil {`, // 31: Ineligible (already guarded by dominating nil check via q == p!)
			`		return 0`,     // 32
			`	}`,             // 33
			`	return p.X`,    // 34
			`}`,              // 35
			``,               // 36
			`func MutatedInIIFEBreaksEq(p *User) int {`, // 37
			`	q := p`,        // 38
			`	func() {`,      // 39
			`		p = load()`,   // 40
			`	}()`,           // 41
			`	if q == nil {`, // 42: not a guard for p (only q unused -> ignored)
			`		return 0`,     // 43
			`	}`,             // 44
			`	if p == nil {`, // 45: Eligible (q == p broken by p = load()!)
			`		return 0`,     // 46
			`	}`,             // 47
			`	return p.X`,    // 48
			`}`,              // 49
			``,               // 50
			`func MutatedByDeferAndAddrAndDeleteInIIFE(p *User, m map[string]*User, k string, t *MyErr, err error) int {`, // 51
			`	q := p`,                         // 52
			`	func() {`,                       // 53
			`		defer func() { p = load() }()`, // 54
			`	}()`,                            // 55
			`	if q == nil {`,                  // 56
			`		return 0`,                      // 57
			`	}`,                              // 58
			`	if p == nil {`,                  // 59: Eligible (defer inside IIFE broke q == p)
			`		return 0`,                      // 60
			`	}`,                              // 61
			`	p2 := p`,                        // 62
			`	func() {`,                       // 63
			`		mutatePtr(&p2)`,                // 64
			`	}()`,                            // 65
			`	if p2 == nil {`,                 // 66: Eligible (mutatePtr(&p2) broke p2 == p and p2 non-nil)
			`		return 0`,                      // 67
			`	}`,                              // 68
			`	u := m[k]`,                      // 69
			`	func() {`,                       // 70
			`		delete(m, k)`,                  // 71
			`	}()`,                            // 72
			`	if u == nil {`,                  // 73
			`		return 0`,                      // 74
			`	}`,                              // 75
			`	if m[k] == nil {`,               // 76: Eligible (delete(m, k) broke u == m[k])
			`		return 0`,                      // 77
			`	}`,                              // 78
			`	t2 := t`,                        // 79
			`	func() {`,                       // 80
			`		_ = errors.As(err, &t)`,        // 81
			`	}()`,                            // 82
			`	if t2 == nil {`,                 // 83
			`		return 0`,                      // 84
			`	}`,                              // 85
			`	if t == nil {`,                  // 86: Eligible (errors.As broke t2 == t)
			`		return 0`,                      // 87
			`	}`,                              // 88
			`	return p.X + p2.X + m[k].X + u.X + len(t.Msg) + len(t2.Msg)`, // 89
			`}`, // 90
			``,  // 91
			`func ThreeWayPartialMutationPreservesUntouchedPair(p *User) int {`, // 92
			`	q := p`,                                // 93
			`	r := p`,                                // 94
			`	func() {`,                              // 95
			`		r = load()`,                           // 96: breaks r, preserves q == p!
			`	}()`,                                   // 97
			`	if q == nil {`,                         // 98: Ineligible (line 101 guards p)
			`		return 0`,                             // 99
			`	}`,                                     // 100
			`	if p == nil {`,                         // 101: Ineligible (q == p survived!)
			`		return 0`,                             // 102
			`	}`,                                     // 103
			`	if r == nil {`,                         // 104: Eligible (r was broken)
			`		return 0`,                             // 105
			`	}`,                                     // 106
			`	return p.X + r.X`,                      // 107
			`}`,                                      // 108
			``,                                       // 109
			`type Holder struct {`,                   // 110
			`	U   *User`,                             // 111
			`	Ptr **User`,                            // 112
			`	Fn  func()`,                            // 113
			`}`,                                      // 114
			`func (h *Holder) Reset() { h.U = nil }`, // 115
			`func callFn(fn func()) { fn() }`,        // 116
			`func sinkAny(v any) { _ = v }`,          // 117
			``,                                       // 118
			`func IIFEKillEqPartitionEdgeBranches(xs []*User, i int, h Holder, ch chan **User, p1, p2, p3, p4, p5, p5b, p6 *User) int {`, // 119
			`	e0 := xs[i]`,                      // 120
			`	func() { i++ }()`,                 // 121: IncDecStmt invalidates index var i -> breaks e0 == xs[i]
			`	if e0 == nil { return 0 }`,        // 122
			`	if xs[i] == nil {`,                // 123: Eligible
			`		return 0`,                        // 124
			`	}`,                                // 125
			`	q1 := p1`,                         // 126
			`	func() {`,                         // 127
			`		for _, p1 = range xs {}`,         // 128: RangeStmt invalidates p1 -> breaks q1 == p1
			`	}()`,                              // 129
			`	if q1 == nil { return 0 }`,        // 130
			`	if p1 == nil {`,                   // 131: Eligible
			`		return 0`,                        // 132
			`	}`,                                // 133
			`	u0 := h.U`,                        // 134
			`	func() {`,                         // 135
			`		h.Reset()`,                       // 136: implicit &h pointer-receiver call -> breaks u0 == h.U
			`	}()`,                              // 137
			`	if u0 == nil { return 0 }`,        // 138
			`	if h.U == nil {`,                  // 139: Eligible
			`		return 0`,                        // 140
			`	}`,                                // 141
			`	q2 := p2`,                         // 142
			`	fn := func() { p2 = load() }`,     // 143
			`	func() {`,                         // 144
			`		fn()`,                            // 145: stored closure call breaks q2 == p2
			`	}()`,                              // 146
			`	if q2 == nil { return 0 }`,        // 147
			`	if p2 == nil {`,                   // 148: Eligible
			`		return 0`,                        // 149
			`	}`,                                // 150
			`	q3 := p3`,                         // 151
			`	box := &Holder{}`,                 // 152
			`	func() {`,                         // 153
			`		box.Fn = func() { p3 = load() }`, // 154: escaping AssignStmt RHS closure breaks q3 == p3
			`	}()`,                              // 155
			`	if q3 == nil { return 0 }`,        // 156
			`	if p3 == nil {`,                   // 157: Eligible
			`		return 0`,                        // 158
			`	}`,                                // 159
			`	q4 := p4`,                         // 160
			`	func() {`,                         // 161
			`		sinkAny(Holder{Ptr: &p4})`,       // 162: direct call receiving CompositeLit with &p4 breaks q4 == p4
			`	}()`,                              // 163
			`	if q4 == nil { return 0 }`,        // 164
			`	if p4 == nil {`,                   // 165: Eligible
			`		return 0`,                        // 166
			`	}`,                                // 167
			`	q5 := p5`,                         // 168
			`	func() {`,                         // 169
			`		ch <- &p5`,                       // 170: escape-by-storage alone preserves q5 == p5
			`	}()`,                              // 171
			`	if q5 == nil { return 0 }`,        // 172
			`	if p5 == nil {`,                   // 173: Ineligible (already guarded via preserved q5 == p5!)
			`		return 0`,                        // 174
			`	}`,                                // 175
			`	q5b := p5b`,                       // 176
			`	func() {`,                         // 177
			`		ch <- &p5b`,                      // 178: SendStmt records p5b on ch
			`		sinkAny(ch)`,                     // 179: subsequent call using ch breaks q5b == p5b
			`	}()`,                              // 180
			`	if q5b == nil { return 0 }`,       // 181
			`	if p5b == nil {`,                  // 182: Eligible
			`		return 0`,                        // 183
			`	}`,                                // 184
			`	q6 := p6`,                         // 185
			`	_ = func() **User {`,              // 186
			`		return &p6`,                      // 187: ReturnStmt escaping &p6 breaks q6 == p6
			`	}()`,                              // 188
			`	if q6 == nil { return 0 }`,        // 189
			`	if p6 == nil {`,                   // 190: Eligible
			`		return 0`,                        // 191
			`	}`,                                // 192
			`	return xs[i].X + p1.X + h.U.X + p2.X + p3.X + p4.X + p5.X + p5b.X + p6.X`, // 193
			`}`, // 194
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f2iife.go"), src)

		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f2iife): %v", err)
		}
		eligByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, line := range []int{17, 45, 59, 66, 76, 86, 104, 123, 131, 139, 148, 157, 165, 182, 190} {
			if !eligByLine[line] {
				t.Errorf("f2iife line %d expected Eligible; ineligible=%q", line, ineligByLine[line])
			}
		}
		if ineligByLine[173] != "already guarded by dominating nil check" {
			t.Errorf("f2iife line 173 reason = %q, want already guarded by dominating nil check", ineligByLine[173])
		}
		if ineligByLine[28] != "subsequent dereference independently nil-guarded" {
			t.Errorf("f2iife line 28 reason = %q, want independently nil-guarded", ineligByLine[28])
		}
		if ineligByLine[31] != "already guarded by dominating nil check" {
			t.Errorf("f2iife line 31 reason = %q, want already guarded by dominating nil check", ineligByLine[31])
		}
		if ineligByLine[101] != "already guarded by dominating nil check" {
			t.Errorf("f2iife line 101 reason = %q, want already guarded by dominating nil check", ineligByLine[101])
		}
	})

	t.Run("Finding 3: full whenTrue/whenFalse bool-stored guards (&&, ||, err==nil, errors.As)", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f3bools\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f3bools`,     // 1
			``,                    // 2
			`import "errors"`,     // 3
			``,                    // 4
			`type User struct {`,  // 5
			`	X      int`,         // 6
			`	Ready  bool`,        // 7
			`	Closed bool`,        // 8
			`}`,                   // 9
			`type MyErr struct {`, // 10
			`	Msg string`,         // 11
			`	Sub *User`,          // 12
			`}`,                   // 13
			`func (e *MyErr) Error() string { return e.Msg }`,            // 14
			`func loadUser() *User { return &User{X: 1} }`,               // 15
			`func loadPair() (*User, error) { return &User{X: 1}, nil }`, // 16
			`func loadMyErr() *MyErr { return &MyErr{Msg: "e"} }`,        // 17
			``, // 18
			// Form 1: ok := p != nil && p.Ready
			`func CompoundAndPositive(p *User) int {`, // 19
			`	ok := p != nil && p.Ready`,              // 20
			`	if !ok {`,                               // 21
			`		return 0`,                              // 22
			`	}`,                                      // 23
			`	if p == nil {`,                          // 24: Ineligible (already guarded by dominating nil check)
			`		return 0`,                              // 25
			`	}`,                                      // 26
			`	return p.X`,                             // 27
			`}`,                                       // 28
			``,                                        // 29
			`func CompoundAndPostGuardAndNegatives(p, q, r *User, flag bool) int {`, // 30
			`	if p == nil {`,              // 31: Ineligible (independently guarded by ok)
			`		return 0`,                  // 32
			`	}`,                          // 33
			`	ok := p != nil && p.Ready`,  // 34
			`	if !ok {`,                   // 35
			`		return 0`,                  // 36
			`	}`,                          // 37
			`	okQ := q != nil && q.Ready`, // 38
			`	okQ = flag`,                 // 39: overwrites bool -> invalidates link!
			`	if !okQ {`,                  // 40
			`		return 0`,                  // 41
			`	}`,                          // 42
			`	if q == nil {`,              // 43: Eligible (okQ was overwritten)
			`		return 0`,                  // 44
			`	}`,                          // 45
			`	okR := r != nil && r.Ready`, // 46
			`	r = loadUser()`,             // 47: overwrites target -> invalidates link!
			`	if !okR {`,                  // 48
			`		return 0`,                  // 49
			`	}`,                          // 50
			`	if r == nil {`,              // 51: Eligible (r was overwritten)
			`		return 0`,                  // 52
			`	}`,                          // 53
			`	return p.X + q.X + r.X // U:dead-then-uses`, // 54
			`}`, // 55
			``,  // 56
			// Form 2: bad := p == nil || p.Closed
			`func CompoundOrPositiveAndNegatives(p, q, r *User, flag bool) int {`, // 57
			`	bad := p == nil || p.Closed`,                                        // 58
			`	if bad {`,                                                           // 59
			`		return 0`,                                                          // 60
			`	}`,                                                                  // 61
			`	if p == nil {`,                                                      // 62: Ineligible (already guarded by dominating nil check)
			`		return 0`,                                                          // 63
			`	}`,                                                                  // 64
			`	badQ := q == nil || q.Closed`,                                       // 65
			`	badQ = flag`,                                                        // 66
			`	if badQ {`,                                                          // 67
			`		return 0`,                                                          // 68
			`	}`,                                                                  // 69
			`	if q == nil {`,                                                      // 70: Eligible (badQ overwritten)
			`		return 0`,                                                          // 71
			`	}`,                                                                  // 72
			`	badR := r == nil || r.Closed`,                                       // 73
			`	r = loadUser()`,                                                     // 74
			`	if badR {`,                                                          // 75
			`		return 0`,                                                          // 76
			`	}`,                                                                  // 77
			`	if r == nil {`,                                                      // 78: Eligible (r overwritten)
			`		return 0`,                                                          // 79
			`	}`,                                                                  // 80
			`	return p.X + q.X + r.X // U:dead-then-uses`, // 81
			`}`, // 82
			``,  // 83
			// Form 3: ok := err == nil (positive forward, post-guard, loop back-edge, and negatives)
			`func ErrNilBoolPositiveAndNegatives(flag bool, otherErr error) int {`, // 84
			`	val, err := loadPair()`,   // 85
			`	ok := err == nil`,         // 86
			`	if !ok {`,                 // 87
			`		return 0`,                // 88
			`	}`,                        // 89
			`	if val == nil {`,          // 90: Ineligible (pointer from error-checked (T, error) call)
			`		return 0`,                // 91
			`	}`,                        // 92
			`	val2, err2 := loadPair()`, // 93
			`	if val2 == nil {`,         // 94: Ineligible (independently guarded by ok2)
			`		return 0`,                // 95
			`	}`,                        // 96
			`	ok2 := err2 == nil`,       // 97
			`	if !ok2 {`,                // 98
			`		return 0`,                // 99
			`	}`,                        // 100
			`	val3, err3 := loadPair()`, // 101
			`	ok3 := err3 == nil`,       // 102
			`	ok3 = flag`,               // 103: bool overwritten!
			`	if !ok3 {`,                // 104
			`		return 0`,                // 105
			`	}`,                        // 106
			`	if val3 == nil {`,         // 107: Eligible (ok3 overwritten)
			`		return 0`,                // 108
			`	}`,                        // 109
			`	val4, err4 := loadPair()`, // 110
			`	ok4 := err4 == nil`,       // 111
			`	err4 = otherErr`,          // 112: err overwritten!
			`	if !ok4 {`,                // 113
			`		return 0`,                // 114
			`	}`,                        // 115
			`	if val4 == nil {`,         // 116: Eligible (err4 overwritten)
			`		return 0`,                // 117
			`	}`,                        // 118
			`	return val.X + val2.X + val3.X + val4.X`, // 119
			`}`, // 120
			``,  // 121
			`func ErrNilBoolLoopBackEdge(p *User) int {`, // 122
			`	if p == nil {`,        // 123: Eligible, invalidated=false
			`		return 0`,            // 124
			`	}`,                    // 125
			`	sum := 0`,             // 126
			`	for {`,                // 127
			`		sum += p.X`,          // 128
			`		var err error`,       // 129
			`		p, err = loadPair()`, // 130
			`		ok := err == nil`,    // 131
			`		if !ok {`,            // 132
			`			return sum`,         // 133
			`		}`,                   // 134
			`	}`,                    // 135
			`}`,                     // 136
			``,                      // 137
			// Form 4: ok := errors.As(err, &t) (positive, negated one-sided, kills t.* & eqAliases, negatives)
			`func ErrorsAsBoolPositiveAndNegatives(err error, flag bool, t0 *MyErr) int {`, // 138
			`	var t *MyErr`,                        // 139
			`	ok := errors.As(err, &t)`,            // 140
			`	if !ok {`,                            // 141
			`		return 0`,                           // 142
			`	}`,                                   // 143
			`	if t == nil {`,                       // 144: Ineligible (errors.As/errors.AsType target on true branch)
			`		return 0`,                           // 145
			`	}`,                                   // 146
			`	var tNeg *MyErr`,                     // 147
			`	notOk := !errors.As(err, &tNeg)`,     // 148
			`	if notOk {`,                          // 149
			`		if tNeg == nil {`,                   // 150: Eligible (errors.As is false when notOk is true!)
			`			return 0`,                          // 151
			`		}`,                                  // 152
			`		return len(tNeg.Msg)`,               // 153
			`	}`,                                   // 154
			`	if tNeg == nil {`,                    // 155: Ineligible (notOk is false -> errors.As was true!)
			`		return 0`,                           // 156
			`	}`,                                   // 157
			`	var tOverBool *MyErr`,                // 158
			`	okB := errors.As(err, &tOverBool)`,   // 159
			`	okB = flag`,                          // 160
			`	if !okB {`,                           // 161
			`		return 0`,                           // 162
			`	}`,                                   // 163
			`	if tOverBool == nil {`,               // 164: Eligible (okB overwritten)
			`		return 0`,                           // 165
			`	}`,                                   // 166
			`	var tOverTarget *MyErr`,              // 167
			`	okT := errors.As(err, &tOverTarget)`, // 168
			`	tOverTarget = loadMyErr()`,           // 169
			`	if !okT {`,                           // 170
			`		return 0`,                           // 171
			`	}`,                                   // 172
			`	if tOverTarget == nil {`,             // 173: Eligible (tOverTarget overwritten)
			`		return 0`,                           // 174
			`	}`,                                   // 175
			`	q0 := t0`,                            // 176
			`	ok0 := errors.As(err, &t0)`,          // 177
			`	if !ok0 {`,                           // 178
			`		return 0`,                           // 179
			`	}`,                                   // 180
			`	if q0 == nil {`,                      // 181: Eligible (errors.As broke q0 == t0)
			`		return 0`,                           // 182
			`	}`,                                   // 183
			`	if t0.Sub == nil {`,                  // 184: Eligible (t0.Sub killed)
			`		return 0`,                           // 185
			`	}`,                                   // 186
			`	return len(t.Msg) + len(tNeg.Msg) + len(tOverBool.Msg) + len(tOverTarget.Msg) + len(q0.Msg) + t0.Sub.X`, // 187
			`}`, // 188
			``,  // 189
			// CFG join intersection of compound bool links.
			`func BoolLinkJoinIntersection(c bool, p, q, r *User) int {`, // 190
			`	var ok bool`,                      // 191
			`	if c {`,                           // 192
			`		ok = p != nil && q != nil`,       // 193
			`	} else {`,                         // 194
			`		ok = p != nil && r != nil`,       // 195
			`	}`,                                // 196
			`	if !ok {`,                         // 197
			`		return 0`,                        // 198
			`	}`,                                // 199
			`	if p == nil {`,                    // 200: Ineligible (p survived join intersection!)
			`		return 0`,                        // 201
			`	}`,                                // 202
			`	if q == nil {`,                    // 203: Eligible (q dropped at join)
			`		return 0`,                        // 204
			`	}`,                                // 205
			`	return p.X + q.X`,                 // 206
			`}`,                                 // 207
			``,                                  // 208
			`type Wrap struct{ U *User }`,       // 209
			`func touchU(pp **User) { _ = pp }`, // 210
			``,                                  // 211
			`func PendingLinkClearAndJoinedErrLinksAndAddrBoolLink(c bool, w *Wrap, xs []*User, i int, p *User) int {`, // 212
			`	if w == nil {`,            // 213
			`		return 0`,                // 214
			`	}`,                        // 215
			`	var err error`,            // 216
			`	w.U, err = loadPair()`,    // 217: pending fromErrVar on w.U
			`	w.U = &User{X: 1}`,        // 218: non-nil field write clears pending link!
			`	if err == nil {`,          // 219
			`		_ = w.U.X`,               // 220
			`	}`,                        // 221
			`	xs[i], err = loadPair()`,  // 222: pending fromErrVar on xs[i]
			`	xs[i] = &User{X: 2}`,      // 223: non-nil index write clears pending link!
			`	if err == nil {`,          // 224
			`		_ = xs[i].X`,             // 225
			`	}`,                        // 226
			`	pp := &p`,                 // 227
			`	*pp = &User{X: 3}`,        // 228: non-nil star write
			`	var v *User`,              // 229
			`	var e2 error`,             // 230
			`	if v == nil {`,            // 231: Eligible (not guarded on all branches)
			`		return 0`,                // 232
			`	}`,                        // 233
			`	if c {`,                   // 234
			`		v, e2 = loadPair()`,      // 235
			`	} else {`,                 // 236
			`		v = &User{X: 4}`,         // 237: vacuous non-nil branch for joinErrLinks!
			`	}`,                        // 238
			`	okE := e2 == nil`,         // 239
			`	if !okE {`,                // 240
			`		return 0`,                // 241
			`	}`,                        // 242
			`	okW := w.U != nil`,        // 243
			`	touchU(&w.U)`,             // 244: addr-taken &w.U kills okW boolLink!
			`	if !okW {`,                // 245
			`		return 0`,                // 246
			`	}`,                        // 247
			`	if w.U == nil {`,          // 248: Eligible (okW & w.U invalidated by touchU(&w.U)!)
			`		return 0`,                // 249
			`	}`,                        // 250
			`	return w.U.X + v.X + p.X`, // 251
			`}`,                         // 252
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f3bools.go"), src)

		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f3bools): %v", err)
		}
		eligByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		wantInelig := map[int]string{
			24:  "already guarded by dominating nil check",
			31:  "subsequent dereference independently nil-guarded",
			62:  "already guarded by dominating nil check",
			90:  "pointer from error-checked (T, error) call",
			94:  "subsequent dereference independently nil-guarded",
			144: "errors.As/errors.AsType target on true branch",
			155: "errors.As/errors.AsType target on true branch",
			200: "already guarded by dominating nil check",
		}
		for line, want := range wantInelig {
			if got := ineligByLine[line]; got != want {
				t.Errorf("f3bools line %d ineligible reason = %q, want %q", line, got, want)
			}
		}
		for _, line := range []int{43, 51, 70, 78, 107, 116, 123, 150, 164, 173, 181, 184, 203, 248} {
			if _, ok := eligByLine[line]; !ok {
				t.Errorf("f3bools line %d expected Eligible; ineligible=%q", line, ineligByLine[line])
			}
		}
		if gt, ok := eligByLine[123]; ok && gt.allPostUsesInvalidated() {
			t.Errorf("ErrNilBoolLoopBackEdge line 123 unexpectedly invalidated; postUses=%+v", gt.postUses)
		}
	})

	t.Run("Finding 4: continue into ForStmt.Post and honest Unsupported[unclassified-use]", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f4post\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f4post`,                           // 1
			``,                                         // 2
			`type Iter struct{ Pos int }`,              // 3
			`func (it *Iter) Advance() { it.Pos++ }`,   // 4
			`func more() bool { return true }`,         // 5
			`func skip() bool { return true }`,         // 6
			`func loadIter() *Iter { return &Iter{} }`, // 7
			`func noop() {}`,                           // 8
			``,                                         // 9
			`func ContinueIntoForPostEligible(it *Iter) {`, // 10
			`	if it == nil {`,               // 11: Eligible!
			`		return`,                      // 12
			`	}`,                            // 13
			`	for ; more(); it.Advance() {`, // 14
			`		if skip() {`,                 // 15
			`			continue`,                   // 16
			`		}`,                           // 17
			`		return`,                      // 18
			`	}`,                            // 19
			`}`,                             // 20
			``,                              // 21
			`func LabeledContinueIntoForPostEligible(it *Iter) {`, // 22
			`	if it == nil {`,               // 23: Eligible!
			`		return`,                      // 24
			`	}`,                            // 25
			`outer:`,                        // 26
			`	for ; more(); it.Advance() {`, // 27
			`		for i := 0; i < 3; i++ {`,    // 28
			`			if skip() {`,                // 29
			`				continue outer`,            // 30
			`			}`,                          // 31
			`			return`,                     // 32
			`		}`,                           // 33
			`		return`,                      // 34
			`	}`,                            // 35
			`}`,                             // 36
			``,                              // 37
			`func GuardedContinueIntoForPostIneligible(it *Iter) {`, // 38
			`	if it == nil {`,               // 39: Ineligible (independently nil-guarded before continue!)
			`		return`,                      // 40
			`	}`,                            // 41
			`	for ; more(); it.Advance() {`, // 42
			`		if skip() {`,                 // 43
			`			if it == nil {`,             // 44: Ineligible (already guarded)
			`				return`,                    // 45
			`			}`,                          // 46
			`			continue`,                   // 47
			`		}`,                           // 48
			`		return`,                      // 49
			`	}`,                            // 50
			`}`,                             // 51
			``,                              // 52
			`func ReassignedContinueIntoForPostIneligible(it *Iter) {`, // 53
			`	if it == nil {`,               // 54: Ineligible (reassigned before dereference)
			`		return`,                      // 55
			`	}`,                            // 56
			`	for ; more(); it.Advance() {`, // 57
			`		if skip() {`,                 // 58
			`			it = loadIter()`,            // 59
			`			continue`,                   // 60
			`		}`,                           // 61
			`		return`,                      // 62
			`	}`,                            // 63
			`}`,                             // 64
			``,                              // 65
			`func UnreachableForPostIsUnclassified(it *Iter) {`, // 66
			`	if it == nil {`,               // 67: Unsupported[unclassified-use] (Post is unreachable, NOT guarded!)
			`		return`,                      // 68
			`	}`,                            // 69
			`	for ; more(); it.Advance() {`, // 70
			`		return`,                      // 71
			`	}`,                            // 72
			`}`,                             // 73
			``,                              // 74
			`func UnreachableAfterIfElseReturnIsUnclassified(it *Iter, flag bool) {`, // 75
			`	if it == nil {`, // 76: Unsupported[unclassified-use]
			`		return`,        // 77
			`	}`,              // 78
			`	if it != nil {`, // 79: guard on empty body (no use!) must NOT mask dead code!
			`		noop()`,        // 80
			`	}`,              // 81
			`	if flag {`,      // 82
			`		return`,        // 83
			`	} else {`,       // 84
			`		return`,        // 85
			`	}`,              // 86
			`	it.Advance()`,   // 87: unreachable dead code
			`}`,               // 88
			``,                // 89
			`func GuardedFallthroughToForPostIneligible(it *Iter) {`, // 90
			`	if it == nil {`,               // 91: Ineligible (independently nil-guarded before ForStmt.Post!)
			`		return`,                      // 92
			`	}`,                            // 93
			`	for ; more(); it.Advance() {`, // 94
			`		if it == nil {`,              // 95: Ineligible (already guarded by dominating nil check)
			`			return`,                     // 96
			`		}`,                           // 97
			`	}`,                            // 98
			`}`,                             // 99
			``,                              // 100
			`func ReassignedBeforeBreakPropagatesOut(it *Iter, flag bool) {`, // 101
			`	if it == nil {`,   // 102: Ineligible (reassigned before dereference via switch break!)
			`		return`,          // 103
			`	}`,                // 104
			`	switch {`,         // 105
			`	case flag:`,       // 106
			`		it = loadIter()`, // 107
			`		break`,           // 108: break in rest after reassign!
			`	default:`,         // 109
			`		return`,          // 110
			`	}`,                // 111
			`	it.Advance()`,     // 112
			`}`,                 // 113
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f4post.go"), src)

		targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f4post): %v", err)
		}
		eligLines := make([]int, 0, len(targets))
		for _, gt := range targets {
			eligLines = append(eligLines, gt.site.Line)
		}
		wantElig := []int{11, 23}
		if !slices.Equal(eligLines, wantElig) {
			t.Fatalf("f4post eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v", eligLines, wantElig, ineligible, unsupported)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[39] != "subsequent dereference independently nil-guarded" {
			t.Errorf("f4post line 39 reason = %q, want independently nil-guarded", ineligByLine[39])
		}
		if ineligByLine[91] != "subsequent dereference independently nil-guarded" {
			t.Errorf("f4post line 91 reason = %q, want independently nil-guarded", ineligByLine[91])
		}
		if ineligByLine[102] != "reassigned before dereference" {
			t.Errorf("f4post line 102 reason = %q, want reassigned before dereference", ineligByLine[102])
		}
		if ineligByLine[44] != "already guarded by dominating nil check" {
			t.Errorf("f4post line 44 reason = %q, want already guarded by dominating nil check", ineligByLine[44])
		}
		if ineligByLine[95] != "already guarded by dominating nil check" {
			t.Errorf("f4post line 95 reason = %q, want already guarded by dominating nil check", ineligByLine[95])
		}
		if ineligByLine[54] != "reassigned before dereference" {
			t.Errorf("f4post line 54 reason = %q, want reassigned before dereference", ineligByLine[54])
		}
		if unsupported[unsupportedUnclassifiedUse] != 2 {
			t.Errorf("f4post unsupported[unclassified-use] = %d, want 2 (all=%v)",
				unsupported[unsupportedUnclassifiedUse], unsupported)
		}
	})

	t.Run("Finding 5: preserve bare non-nil across loops when all loop writes are guaranteed non-nil", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/f5loop\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package f5loop`,                     // 1
			``,                                   // 2
			`type Sub struct{ Y int }`,           // 3
			`type T struct {`,                    // 4
			`	X   int`,                           // 5
			`	Sub *Sub`,                          // 6
			`}`,                                  // 7
			`func load() *T { return &T{X: 1} }`, // 8
			`func mutateT(pp **T) { _ = pp }`,    // 9
			``,                                   // 10
			`func AllGuaranteedNonNilLoopWritesIneligible(n int, cond bool, xs []int) int {`, // 11
			`	u := &T{X: 1}`,            // 12
			`	sum := 0`,                 // 13
			`	for i := 0; i < n; i++ {`, // 14
			`		u = &T{X: i}`,            // 15
			`		if u == nil {`,           // 16: Ineligible (non-nil origin)
			`			return 0`,               // 17
			`		}`,                       // 18
			`		sum += u.X`,              // 19
			`	}`,                        // 20
			`	v := &T{X: 2}`,            // 21
			`	for i := 0; i < n; i++ {`, // 22
			`		if v == nil {`,           // 23: Ineligible (loop head preserved bare non-nil!)
			`			return 0`,               // 24
			`		}`,                       // 25
			`		sum += v.X`,              // 26
			`		if cond {`,               // 27
			`			v = &T{X: i}`,           // 28
			`		} else {`,                // 29
			`			v = v`,                  // 30: self-preserving!
			`		}`,                       // 31
			`	}`,                        // 32
			`	if v == nil {`,            // 33: Ineligible (preserved after loop!)
			`		return 0`,                // 34
			`	}`,                        // 35
			`	w := &T{X: 3}`,            // 36
			`	for range xs {`,           // 37
			`		if w == nil {`,           // 38: Ineligible (range loop preserves bare non-nil!)
			`			return 0`,               // 39
			`		}`,                       // 40
			`		sum += w.X`,              // 41
			`		w = new(T)`,              // 42
			`	}`,                        // 43
			`	return sum + v.X`,         // 44
			`}`,                         // 45
			``,                          // 46
			`func NegativeControlsLoopNonNil(n int, p *T) int {`, // 47
			`	u := &T{X: 1}`,             // 48
			`	sum := 0`,                  // 49
			`	for i := 0; i < n; i++ {`,  // 50
			`		u = load()`,               // 51: unproven write!
			`		if u == nil {`,            // 52: Eligible
			`			return 0`,                // 53
			`		}`,                        // 54
			`		sum += u.X`,               // 55
			`	}`,                         // 56
			`	u2 := &T{X: 1}`,            // 57
			`	for i := 0; i < n; i++ {`,  // 58
			`		if u2 == nil {`,           // 59: Eligible (back-edge write u2 = load() invalidates loop head!)
			`			return 0`,                // 60
			`		}`,                        // 61
			`		sum += u2.X`,              // 62
			`		u2 = load()`,              // 63
			`	}`,                         // 64
			`	u3 := &T{Sub: &Sub{Y: 1}}`, // 65
			`	for i := 0; i < n; i++ {`,  // 66
			`		if u3.Sub == nil {`,       // 67: Eligible (deeper u3.Sub MUST still be killed!)
			`			return 0`,                // 68
			`		}`,                        // 69
			`		sum += u3.Sub.Y`,          // 70
			`		u3 = &T{}`,                // 71
			`	}`,                         // 72
			`	u4 := &T{X: 1}`,            // 73
			`	pp := &u4`,                 // 74: address-taken!
			`	for i := 0; i < n; i++ {`,  // 75
			`		if u4 == nil {`,           // 76: Eligible (address-taken!)
			`			return 0`,                // 77
			`		}`,                        // 78
			`		sum += u4.X`,              // 79
			`		u4 = &T{}`,                // 80
			`		mutateT(pp)`,              // 81
			`	}`,                         // 82
			`	var u5 *T`,                 // 83: NOT proven non-nil on entry!
			`	for i := 0; i < n; i++ {`,  // 84
			`		if u5 == nil {`,           // 85: Eligible
			`			return 0`,                // 86
			`		}`,                        // 87
			`		sum += u5.X`,              // 88
			`		u5 = &T{}`,                // 89
			`	}`,                         // 90
			`	q := p`,                    // 91: eqAlias q == p must still be broken by p = &T{}!
			`	if p == nil {`,             // 92: guards both p and q at entry? No, guard AFTER loop!
			`		return 0`,                 // 93
			`	}`,                         // 94
			`	for i := 0; i < n; i++ {`,  // 95
			`		p = &T{X: i}`,             // 96: breaks q == p, preserves p non-nil!
			`		if p == nil {`,            // 97: Ineligible!
			`			return 0`,                // 98
			`		}`,                        // 99
			`		sum += p.X`,               // 100
			`	}`,                         // 101
			`	return sum + q.X`,          // 102
			`}`,                          // 103
			``,                           // 104
			`func LoopBreaksEqAndBoolLink(p *T, n int) int {`, // 105
			`	q := p`,                          // 106
			`	ok := p == nil`,                  // 107
			`	if p == nil {`,                   // 108: proves p (and q) non-nil
			`		return 0`,                       // 109
			`	}`,                               // 110
			`	p2 := load()`,                    // 111
			`	q2 := p2`,                        // 112: q2 == p2 (neither proven non-nil yet)
			`	for i := 0; i < n; i++ {`,        // 113
			`		p2 = &T{X: i}`,                  // 114: breaks q2 == p2
			`		_ = p2.X`,                       // 115
			`	}`,                               // 116
			`	if p2 == nil {`,                  // 117: Eligible (p2 not proven non-nil on entry)
			`		return 0`,                       // 118
			`	}`,                               // 119
			`	if q2 == nil {`,                  // 120: Eligible (q2 == p2 was broken in loop!)
			`		return 0`,                       // 121
			`	}`,                               // 122
			`	for i := 0; i < n; i++ {`,        // 123
			`		p = &T{X: i}`,                   // 124: kills ok boolLink referencing p!
			`	}`,                               // 125
			`	if !ok {`,                        // 126
			`		return p.X + q.X + p2.X + q2.X`, // 127
			`	}`,                               // 128
			`	return p.X + q.X + p2.X + q2.X`,  // 129
			`}`,                                // 130
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "f5loop.go"), src)

		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets(f5loop): %v", err)
		}
		eligByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, line := range []int{16, 23, 33, 38, 97} {
			if ineligByLine[line] == "" {
				t.Errorf("f5loop line %d expected Ineligible; elig=%v", line, eligByLine[line])
			}
		}
		for _, line := range []int{52, 59, 67, 76, 85, 117, 120} {
			if !eligByLine[line] {
				t.Errorf("f5loop line %d expected Eligible; ineligible=%q", line, ineligByLine[line])
			}
		}
	})
}

func TestIndependentOracleClosureCFGAndLoopControlFlow(t *testing.T) {
	// Completely independent hand-written diagnostic-table oracle with ZERO
	// shared calls into guard_eligibility.go, verifying closure CFG reachability,
	// compound bool links, loop control flow, and IIFE alias preservation end-to-end.
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/cfglooporacle\n\ngo 1.25\n")
	src := strings.Join([]string{
		`package cfglooporacle`,                  // 1
		``,                                       // 2
		`import "errors"`,                        // 3
		``,                                       // 4
		`type User struct {`,                     // 5
		`	X      int`,                            // 6
		`	Ready  bool`,                           // 7
		`	Closed bool`,                           // 8
		`}`,                                      // 9
		`type Iter struct{ Pos int }`,            // 10
		`func (it *Iter) Advance() { it.Pos++ }`, // 11
		`type MyErr struct{ Msg string }`,        // 12
		`func (e *MyErr) Error() string { return e.Msg }`, // 13
		``, // 14
		`func normalize(u *User) *User { return u }`,                 // 15
		`func load() *User { return &User{X: 1} }`,                   // 16
		`func loadPair() (*User, error) { return &User{X: 1}, nil }`, // 17
		`func loadMyErr() *MyErr { return &MyErr{Msg: "e"} }`,        // 18
		`func more() bool { return true }`,                           // 19
		`func skip() bool { return true }`,                           // 20
		`func logPrint() {}`,                                         // 21
		``,                                                           // 22
		// --- Finding 1: CFG reachability for post-creation writes ---
		`func F1EarlyReturn(p *User, async bool) {`, // 23
		`	if p == nil {`,                       // 24: Eligible & Detected
		`		return`,                             // 25
		`	}`,                                   // 26
		`	if async {`,                          // 27
		`		go func() {`,                        // 28
		`			_ = p.X`,                           // 29 col 8: NG001 "p"
		`		}()`,                                // 30
		`		return`,                             // 31
		`	}`,                                   // 32
		`	p = normalize(p)`,                    // 33
		`	_ = p`,                               // 34
		`}`,                                    // 35
		``,                                     // 36
		`func F1IfElse(p *User, async bool) {`, // 37
		`	if p == nil {`,                       // 38: Eligible & Detected
		`		return`,                             // 39
		`	}`,                                   // 40
		`	if async {`,                          // 41
		`		go func() {`,                        // 42
		`			_ = p.X`,                           // 43 col 8: NG001 "p"
		`		}()`,                                // 44
		`	} else {`,                            // 45
		`		p = normalize(p)`,                   // 46
		`		_ = p`,                              // 47
		`	}`,                                   // 48
		`}`,                                    // 49
		``,                                     // 50
		`func F1SameBranchNeg(p *User, async bool) {`, // 51
		`	if p == nil {`,     // 52: Unsupported[non-inheritable-closure-only-deref]
		`		return`,           // 53
		`	}`,                 // 54
		`	if async {`,        // 55
		`		go func() {`,      // 56
		`			_ = p.X`,         // 57
		`		}()`,              // 58
		`		p = normalize(p)`, // 59
		`		_ = p`,            // 60
		`	}`,                 // 61
		`}`,                  // 62
		``,                   // 63
		// --- Finding 2: Preserve unmutated eqAliases across applySyncIIFEFacts ---
		`func F2SyncIIFEPreservesEq(p *User) int {`, // 64
		`	q := p`,        // 65
		`	func() {`,      // 66
		`		logPrint()`,   // 67
		`	}()`,           // 68
		`	if q == nil {`, // 69: Eligible & Detected
		`		return 0`,     // 70
		`	}`,             // 71
		`	return p.X`,    // 72 col 9: NG001 "p"
		`}`,              // 73
		``,               // 74
		`func F2SyncIIFERedundantSecond(p *User) int {`, // 75
		`	q := p`,        // 76
		`	func() {`,      // 77
		`		logPrint()`,   // 78
		`	}()`,           // 79
		`	if q == nil {`, // 80: Ineligible (independently guarded by line 83)
		`		return 0`,     // 81
		`	}`,             // 82
		`	if p == nil {`, // 83: Ineligible (already guarded by dominating nil check via q == p)
		`		return 0`,     // 84
		`	}`,             // 85
		`	return p.X`,    // 86
		`}`,              // 87
		``,               // 88
		`func F2SyncIIFEWriteBreaksEq(p *User) int {`, // 89
		`	q := p`,        // 90
		`	func() {`,      // 91
		`		p = load()`,   // 92
		`	}()`,           // 93
		`	if q == nil {`, // 94: unused q
		`		return 0`,     // 95
		`	}`,             // 96
		`	if p == nil {`, // 97: Eligible & Detected (q == p was broken!)
		`		return 0`,     // 98
		`	}`,             // 99
		`	return p.X`,    // 100 col 9: NG001 "p"
		`}`,              // 101
		``,               // 102
		// --- Finding 3: Full whenTrue/whenFalse bool-stored guards ---
		`func F3BoolStoredGuards(p, q *User, err error, flag bool) int {`, // 103
		`	okAnd := p != nil && p.Ready`,                                   // 104
		`	if !okAnd {`,                                                    // 105
		`		return 0`,                                                      // 106
		`	}`,                                                              // 107
		`	if p == nil {`,                                                  // 108: Ineligible (already guarded)
		`		return 0`,                                                      // 109
		`	}`,                                                              // 110
		`	badOr := q == nil || q.Closed`,                                  // 111
		`	if badOr {`,                                                     // 112
		`		return 0`,                                                      // 113
		`	}`,                                                              // 114
		`	if q == nil {`,                                                  // 115: Ineligible (already guarded)
		`		return 0`,                                                      // 116
		`	}`,                                                              // 117
		`	val, err1 := loadPair()`,                                        // 118
		`	okErr := err1 == nil`,                                           // 119
		`	if !okErr {`,                                                    // 120
		`		return 0`,                                                      // 121
		`	}`,                                                              // 122
		`	if val == nil {`,                                                // 123: Ineligible (error-checked)
		`		return 0`,                                                      // 124
		`	}`,                                                              // 125
		`	var t *MyErr`,                                                   // 126
		`	okAs := errors.As(err, &t)`,                                     // 127
		`	if !okAs {`,                                                     // 128
		`		return 0`,                                                      // 129
		`	}`,                                                              // 130
		`	if t == nil {`,                                                  // 131: Ineligible (errors.As true branch)
		`		return 0`,                                                      // 132
		`	}`,                                                              // 133
		`	var tNeg *MyErr`,                                                // 134
		`	okAsNeg := errors.As(err, &tNeg)`,                               // 135
		`	tNeg = loadMyErr()`,                                             // 136: overwrites tNeg!
		`	if !okAsNeg {`,                                                  // 137
		`		return 0`,                                                      // 138
		`	}`,                                                              // 139
		`	if tNeg == nil {`,                                               // 140: Eligible & Detected
		`		return 0`,                                                      // 141
		`	}`,                                                              // 142
		`	valNeg, errNeg := loadPair()`,                                   // 143
		`	okErrNeg := errNeg == nil`,                                      // 144
		`	okErrNeg = flag`,                                                // 145: overwrites okErrNeg!
		`	if !okErrNeg {`,                                                 // 146
		`		return 0`,                                                      // 147
		`	}`,                                                              // 148
		`	if valNeg == nil {`,                                             // 149: Eligible & Detected
		`		return 0`,                                                      // 150
		`	}`,                                                              // 151
		`	return p.X + q.X + val.X + len(t.Msg) + len(tNeg.Msg) + valNeg.X`, // 152 (tNeg@46, valNeg@58)
		`}`, // 153
		``,  // 154
		// --- Finding 4: Continue into ForStmt.Post + unclassified-use ---
		`func F4ContinueIntoForPost(it *Iter) {`, // 155
		`	if it == nil {`,                        // 156: Eligible & Detected
		`		return`,                               // 157
		`	}`,                                     // 158
		`	for ; more(); it.Advance() {`,          // 159 col 16: NG001 "it"
		`		if skip() {`,                          // 160
		`			continue`,                            // 161
		`		}`,                                    // 162
		`		return`,                               // 163
		`	}`,                                     // 164
		`}`,                                      // 165
		``,                                       // 166
		`func F4UnreachablePostUnclassified(it *Iter) {`, // 167
		`	if it == nil {`,               // 168: Unsupported[unclassified-use]
		`		return`,                      // 169
		`	}`,                            // 170
		`	for ; more(); it.Advance() {`, // 171
		`		return`,                      // 172
		`	}`,                            // 173
		`}`,                             // 174
		``,                              // 175
		// --- Finding 5: Preserve bare non-nil across loops ---
		`func F5LoopGuaranteedNonNil(n int) int {`, // 176
		`	u := &User{X: 1}`,                        // 177
		`	sum := 0`,                                // 178
		`	for i := 0; i < n; i++ {`,                // 179
		`		if u == nil {`,                          // 180: Ineligible (non-nil preserved across loop!)
		`			return 0`,                              // 181
		`		}`,                                      // 182
		`		sum += u.X`,                             // 183
		`		u = &User{X: i}`,                        // 184
		`	}`,                                       // 185
		`	return sum`,                              // 186
		`}`,                                        // 187
		``,                                         // 188
		`func F5LoopUnprovenWriteNeg(n int) int {`, // 189
		`	u := &User{X: 1}`,                        // 190
		`	sum := 0`,                                // 191
		`	for i := 0; i < n; i++ {`,                // 192
		`		u = load()`,                             // 193
		`		if u == nil {`,                          // 194: Eligible & Detected
		`			return 0`,                              // 195
		`		}`,                                      // 196
		`		sum += u.X`,                             // 197 col 10: NG001 "u"
		`	}`,                                       // 198
		`	return sum`,                              // 199
		`}`,                                        // 200
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "cfglooporacle.go"), src)

	type oracleRule struct {
		guardLine int
		diagLine  int
		diagCol   int
		category  string
		message   string
	}
	rules := []oracleRule{
		{guardLine: 24, diagLine: 29, diagCol: 8, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
		{guardLine: 38, diagLine: 43, diagCol: 8, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
		{guardLine: 69, diagLine: 72, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
		{guardLine: 97, diagLine: 100, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
		{guardLine: 140, diagLine: 152, diagCol: 46, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "tNeg"`},
		{guardLine: 149, diagLine: 152, diagCol: 58, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "valNeg"`},
		{guardLine: 156, diagLine: 159, diagCol: 16, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "it"`},
		{guardLine: 194, diagLine: 197, diagCol: 10, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "u"`},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "cfg_loop_handwritten_oracle",
			Doc:  "independent hand-written oracle for closure CFG reachability and loop control flow",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						ifStmt, ok := n.(*ast.IfStmt)
						if !ok {
							return true
						}
						if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
							mutatedLines[tf.Line(ifStmt.Pos())] = true
						}
						return true
					})
					for _, r := range rules {
						if mutatedLines[r.guardLine] {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
								Category: r.category,
								Message:  r.message,
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(cfglooporacle): %v", err)
	}

	wantEligibleLines := []int{24, 38, 69, 97, 140, 149, 156, 194}
	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("cfglooporacle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
		rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("cfglooporacle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		80:  "subsequent dereference independently nil-guarded",
		83:  "already guarded by dominating nil check",
		94:  ineligibleNoSubsequentUse,
		108: "already guarded by dominating nil check",
		115: "already guarded by dominating nil check",
		123: "pointer from error-checked (T, error) call",
		131: "errors.As/errors.AsType target on true branch",
		180: "non-nil origin: address-of expression (&...)",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("cfglooporacle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("cfglooporacle Ineligible line %d reason = %q, want %q", line, got, wantReason)
		}
	}

	wantUnsupported := map[string]int{
		unsupportedNonInheritableClosureOnlyDeref: 1, // line 52
		unsupportedUnclassifiedUse:                1, // line 168
	}
	if rep.Unsupported != 2 {
		t.Fatalf("cfglooporacle Unsupported = %d, want 2; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
	}
	for reason, wantCount := range wantUnsupported {
		if got := rep.UnsupportedByReason[reason]; got != wantCount {
			t.Errorf("cfglooporacle UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
		}
	}
}

func TestBoolLinkAndCFGReachabilityHelperEdgeCases(t *testing.T) {
	// Fast direct unit tests for helper algebra and CFG reachability edge cases.
	pkg := types.NewPackage("example.com/helper", "helper")
	intT := types.Typ[types.Int]
	ptrT := types.NewPointer(intT)
	errT := types.Universe.Lookup("error").Type()
	vP := types.NewVar(token.NoPos, pkg, "p", ptrT)
	vQ := types.NewVar(token.NoPos, pkg, "q", ptrT)
	vErr1 := types.NewVar(token.NoPos, pkg, "err1", errT)
	vErr2 := types.NewVar(token.NoPos, pkg, "err2", errT)
	vB1 := types.NewVar(token.NoPos, pkg, "b1", types.Typ[types.Bool])
	vB2 := types.NewVar(token.NoPos, pkg, "b2", types.Typ[types.Bool])
	vIdx := types.NewVar(token.NoPos, pkg, "idx", intT)
	fldU := types.NewField(token.NoPos, pkg, "U", ptrT, false)

	pt := newPathTable()
	idP := pt.bareVar(vP)
	idQ := pt.bareVar(vQ)
	gpPU := guardPath{root: vP, segs: []pathSeg{{kind: segField, field: fldU}}}
	idPU := pt.intern(gpPU)
	gpPIdx := guardPath{root: vP, segs: []pathSeg{{kind: segIndexVar, indexVar: vIdx}}}
	idPIdx := pt.intern(gpPIdx)

	// boolGuardLink algebra: branch, swapped, unionVars, intersectVars, intersect/join/filter.
	var nilLink *boolGuardLink
	if !nilLink.branch(true).isEmpty() || nilLink.swapped() != nil {
		t.Fatal("nil boolGuardLink should return empty branch and nil swap")
	}
	linkA := newBoolGuardLink(pt,
		boolBranchFacts{nonNil: []pathID{idP, idPU}, errNil: []*types.Var{vErr1, vErr2}, errorsAs: []*types.Var{vQ}},
		boolBranchFacts{knownNil: []pathID{idP}},
	)
	linkB := newBoolGuardLink(pt,
		boolBranchFacts{nonNil: []pathID{idP}, errNil: []*types.Var{vErr2}, errorsAs: []*types.Var{vQ}},
		boolBranchFacts{knownNil: []pathID{idQ}},
	)
	if !slices.Equal(linkA.branch(false).knownNil, []pathID{idP}) {
		t.Fatalf("branch(false) = %v, want [%d]", linkA.branch(false).knownNil, idP)
	}
	if sw := linkA.swapped(); sw == nil || !slices.Equal(sw.whenFalse.errNil, []*types.Var{vErr1, vErr2}) {
		t.Fatalf("swapped() unexpected: %+v", sw)
	}
	if inter := intersectTwoBoolGuardLinks(pt, linkA, linkB); inter == nil ||
		!slices.Equal(inter.whenTrue.nonNil, []pathID{idP}) ||
		!slices.Equal(inter.whenTrue.errNil, []*types.Var{vErr2}) ||
		!slices.Equal(inter.whenTrue.errorsAs, []*types.Var{vQ}) {
		t.Fatalf("intersectTwoBoolGuardLinks = %+v", inter)
	}
	if intersectTwoBoolGuardLinks(pt, nilLink, linkA) != nil {
		t.Fatal("intersect with nil should be nil")
	}
	if joined := joinBoolNilLinkMaps(pt,
		map[*types.Var]*boolGuardLink{vB1: linkA},
		map[*types.Var]*boolGuardLink{vB2: linkB},
		map[pathID]bool{idP: true},
		map[pathID]bool{idPU: true},
	); joined == nil || joined[vB1] == nil || joined[vB2] == nil {
		t.Fatalf("joinBoolNilLinkMaps vacuous preservation failed: %+v", joined)
	}
	if filt := filterBoolGuardLink(pt, linkA,
		func(id pathID) bool { return id == idP },
		func(v *types.Var) bool { return v == vErr1 || v == vQ },
	); filt == nil || !slices.Equal(filt.whenTrue.nonNil, []pathID{idP}) ||
		!slices.Equal(filt.whenTrue.errNil, []*types.Var{vErr1}) ||
		!slices.Equal(filt.whenTrue.errorsAs, []*types.Var{vQ}) {
		t.Fatalf("filterBoolGuardLink = %+v", filt)
	}
	if filterBoolGuardLink(pt, nilLink, func(pathID) bool { return true }, func(*types.Var) bool { return true }) != nil {
		t.Fatal("filterBoolGuardLink(nil) should be nil")
	}

	// clearAllPendingLinksOnFact (both delete-empty and keep-non-empty).
	facts := map[pathID]ptrFacts{
		idP: {fromErrVar: vErr1, boolLink: linkA},
		idQ: {fromErrVar: vErr1, nilGuarded: true},
	}
	clearAllPendingLinksOnFact(facts, idP, facts[idP])
	if _, exists := facts[idP]; exists {
		t.Fatal("clearAllPendingLinksOnFact should delete empty fact")
	}
	clearAllPendingLinksOnFact(facts, idQ, facts[idQ])
	if pf, exists := facts[idQ]; !exists || pf.fromErrVar != nil || !pf.nilGuarded {
		t.Fatalf("clearAllPendingLinksOnFact should preserve nilGuarded: %+v", pf)
	}

	// joinErrLinks & joinAliasStopReasons.
	el := joinErrLinks(
		map[pathID]*types.Var{idP: vErr1, idQ: vErr2},
		map[pathID]*types.Var{idP: vErr1, idPU: vErr2},
		map[pathID]bool{idPU: true},
		map[pathID]bool{idQ: true},
	)
	if el[idP] != vErr1 || el[idQ] != vErr2 || el[idPU] != vErr2 {
		t.Fatalf("joinErrLinks = %v", el)
	}
	if joinAliasStopReasons(aliasStoppedByGuard, aliasStoppedByReassign) != aliasStoppedByGuard ||
		joinAliasStopReasons(aliasStoppedByExit, aliasStoppedByReassign) != aliasStoppedByReassign ||
		joinAliasStopReasons(aliasStoppedByExit, aliasStoppedByUse) != aliasStoppedByUse ||
		joinAliasStopReasons(aliasStoppedByExit, aliasNotStopped) != aliasStoppedByExit {
		t.Fatal("joinAliasStopReasons unexpected precedence")
	}

	// killBoolNilLinksForAddrPath / StrictSubPaths / Var & killErrLinksForAddrPath / StrictSubPaths.
	linkIdx := newBoolGuardLink(pt, boolBranchFacts{nonNil: []pathID{idPIdx}}, boolBranchFacts{})
	bmap := map[*types.Var]*boolGuardLink{vB1: linkA, vB2: linkIdx}
	killBoolNilLinksForAddrPath(pt, bareVarPath(vB1), bmap)
	if _, exists := bmap[vB1]; exists {
		t.Fatal("killBoolNilLinksForAddrPath should remove bool var itself")
	}
	killBoolNilLinksForAddrPath(pt, bareVarPath(vIdx), bmap)
	if _, exists := bmap[vB2]; exists {
		t.Fatal("killBoolNilLinksForAddrPath should remove link using index key prefix")
	}
	bmap = map[*types.Var]*boolGuardLink{vB1: linkA, vB2: linkIdx}
	killBoolNilLinksForAddrPath(pt, bareVarPath(vErr1), bmap)
	if _, exists := bmap[vB1]; exists {
		t.Fatal("killBoolNilLinksForAddrPath should remove link referencing err var")
	}
	killBoolNilLinksForStrictSubPaths(pt, vP, bmap)
	if _, exists := bmap[vB2]; exists {
		t.Fatal("killBoolNilLinksForStrictSubPaths should remove link referencing p[idx]")
	}
	bmap = map[*types.Var]*boolGuardLink{vB1: linkA, vB2: linkIdx}
	killBoolNilLinksForVar(pt, vB1, bmap)
	killBoolNilLinksForVar(pt, vP, bmap)
	if len(bmap) != 0 {
		t.Fatalf("killBoolNilLinksForVar left %v", bmap)
	}

	emap := map[pathID]*types.Var{idP: vErr1, idPU: vErr2, idPIdx: vErr2}
	killErrLinksForAddrPath(pt, bareVarPath(vErr1), emap)
	if _, exists := emap[idP]; exists {
		t.Fatal("killErrLinksForAddrPath should kill entry matching err var")
	}
	killErrLinksForStrictSubPaths(pt, vP, emap)
	if len(emap) != 0 {
		t.Fatalf("killErrLinksForStrictSubPaths left %v", emap)
	}

	// CFG reachability helpers: all 4 loop back-edge shapes & defensive fallbacks.
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "cfgtest.go", `package p
func f(xs []int, cond bool) {
	for i := 0; i < 3; i++ { _ = i }
	for cond { _ = cond }
	for { break }
	for range xs { _ = xs }
	_ = func() { _ = cond }
}
`, 0)
	if err != nil {
		t.Fatalf("ParseFile: %v", err)
	}
	fn := file.Decls[0].(*ast.FuncDecl)
	forPost := fn.Body.List[0].(*ast.ForStmt)
	forCond := fn.Body.List[1].(*ast.ForStmt)
	forBare := fn.Body.List[2].(*ast.ForStmt)
	rangeSt := fn.Body.List[3].(*ast.RangeStmt)
	lit := fn.Body.List[4].(*ast.AssignStmt).Rhs[0].(*ast.FuncLit)

	vForPost := types.NewVar(forPost.Body.Lbrace+1, pkg, "fp", ptrT)
	vForCond := types.NewVar(forCond.Body.Lbrace+1, pkg, "fc", ptrT)
	vForBare := types.NewVar(forBare.Body.Lbrace+1, pkg, "fb", ptrT)
	vRange := types.NewVar(rangeSt.Body.Lbrace+1, pkg, "fr", ptrT)
	scope := &funcScopeInfo{
		body:         fn.Body,
		go122LoopVar: true,
	}
	if isFreshLoopBackEdgeTarget(nil, vP, scope) {
		t.Fatal("nil block should not be fresh loop back-edge target")
	}
	if !isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindRangeLoop, Stmt: rangeSt}, vRange, scope) ||
		!isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindForPost, Stmt: forPost}, vForPost, scope) ||
		!isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindForLoop, Stmt: forCond}, vForCond, scope) ||
		!isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindForBody, Stmt: forBare}, vForBare, scope) ||
		isFreshLoopBackEdgeTarget(&cfg.Block{Kind: cfg.KindForLoop, Stmt: forPost}, vForPost, scope) {
		t.Fatal("isFreshLoopBackEdgeTarget mismatch across loop shapes")
	}
	if scope.isLitReachableFromSelf(vP, lit) {
		t.Fatal("straight-line lit should not be reachable from self")
	}
	if scope.isRangeLoopReachableFromLit(vP, lit, rangeSt, nil) {
		t.Fatal("prior rangeSt should not be reachable from later lit")
	}
	// Defensive fallback when scope has no CFG (body == nil).
	noCFG := &funcScopeInfo{hasGoto: false}
	if !noCFG.isLitReachableFromSelf(vP, lit) {
		t.Fatal("nil CFG should conservatively return true for isLitReachableFromSelf")
	}
	if !noCFG.isRangeLoopReachableFromLit(vP, lit, rangeSt, map[ast.Node]bool{rangeSt: true}) {
		t.Fatal("nil CFG should fall back to activeLoops for isRangeLoopReachableFromLit")
	}
	if noCFG.isWriteReachableFromLit(vP, lit, varWrite{pos: forPost.Pos(), forPostLoop: forPost}, nil) {
		t.Fatal("fallback should return false for prior write outside active loops")
	}
	if !noCFG.isWriteReachableFromLit(vP, lit, varWrite{pos: lit.Pos() + 1}, nil) {
		t.Fatal("fallback should return true for later lexical write")
	}
	if !noCFG.isWriteReachableFromLit(vP, lit, varWrite{pos: forPost.Pos(), loops: map[ast.Node]bool{forPost: true}}, map[ast.Node]bool{forPost: true}) {
		t.Fatal("fallback should return true for active loop write of non-fresh var")
	}
}

// TestIndependentOracleSubPathAliasAndSwitchJoins is an independent hand-written
// oracle test (sharing zero helpers with guard_deletion.go, guard_eligibility.go,
// or guard_paths.go) covering sub-path alias writes, all 4 map-base proofs,
// package-var index rejection, switch/select joins, `p == q` equal-edge transfer,
// and `== true`/`== false` normalization.
func TestIndependentOracleSubPathAliasAndSwitchJoins(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/subpathjoinoracle\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package subpathjoinoracle`,         // 1
		``,                                  // 2
		`import "errors"`,                   // 3
		``,                                  // 4
		`type User struct{ Name string }`,   // 5
		`type Req struct{ User *User }`,     // 6
		`type DB struct{ Host string }`,     // 7
		`type Config struct{ DB *DB }`,      // 8
		`type Conn struct{ X int }`,         // 9
		``,                                  // 10
		`var (`,                             // 11
		`	pkgCur    int`,                    // 12
		`	pkgKey    string`,                 // 13
		`	errCancel = errors.New("cancel")`, // 14
		`	errNil    = errors.New("nil")`,    // 15
		`)`,                                 // 16
		``,                                  // 17
		`const pkgConstKey = "k"`,           // 18
		``,                                  // 19
		`func sink(*User)           {}`,     // 20
		`func nextKey() string      { return "k" }`,              // 21
		`func dial() (*Conn, error) { return &Conn{X: 1}, nil }`, // 22
		``, // 23
		// --- Finding 1: Must-equal sub-path propagation & pointer/map-base writes ---
		`func F1SubPathAliasGuard(req *Req) string {`, // 24
		`	if req == nil {`,      // 25: Eligible & Detected (line 29 col 5: r.User)
		`		return ""`,           // 26
		`	}`,                    // 27
		`	r := req`,             // 28
		`	if r.User == nil {`,   // 29: Eligible & Detected (line 32 col 9: req.User.Name)
		`		return ""`,           // 30
		`	}`,                    // 31
		`	return req.User.Name`, // 32
		`}`,                     // 33
		``,                      // 34
		`func F1SubPathAliasRedundant(req *Req) {`, // 35
		`	if req == nil {`,                         // 36: Eligible & Detected (line 40 col 5: r.User)
		`		return`,                                 // 37
		`	}`,                                       // 38
		`	r := req`,                                // 39
		`	if r.User == nil {`,                      // 40: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                                 // 41
		`	}`,                                       // 42
		`	if req.User == nil {`,                    // 43: Ineligible (already guarded by dominating nil check)
		`		return`,                                 // 44
		`	}`,                                       // 45
		`	_ = req.User.Name`,                       // 46
		`}`,                                        // 47
		``,                                         // 48
		`func F1PtrBaseWriteNonNil(req *Req) {`,    // 49
		`	if req == nil {`,                         // 50: Eligible & Detected (line 54 col 2: r.User = ...)
		`		return`,                                 // 51
		`	}`,                                       // 52
		`	r := req`,                                // 53
		`	r.User = &User{}`,                        // 54
		`	if req.User == nil {`,                    // 55: Ineligible (non-nil origin via pointer alias write)
		`		return`,                                 // 56
		`	}`,                                       // 57
		`	_ = req.User.Name`,                       // 58
		`}`,                                        // 59
		``,                                         // 60
		`func F1StructValueCopyWrite(cfg Config) {`, // 61
		`	c2 := cfg`,          // 62
		`	c2.DB = &DB{}`,      // 63
		`	if cfg.DB == nil {`, // 64: Eligible & Detected (line 67 col 6: cfg.DB.Host)
		`		return`,            // 65
		`	}`,                  // 66
		`	_ = cfg.DB.Host`,    // 67
		`}`,                   // 68
		``,                    // 69
		`func F1StructValueCopyRead(cfg Config) string {`, // 70
		`	c2 := cfg`,          // 71
		`	if c2.DB == nil {`,  // 72: Eligible & Detected (line 75 col 9: cfg.DB.Host)
		`		return ""`,         // 73
		`	}`,                  // 74
		`	return cfg.DB.Host`, // 75
		`}`,                   // 76
		``,                    // 77
		`func F1PtrBaseWriteNilInvalidates(req *Req) {`, // 78
		`	if req == nil {`,      // 79: Eligible & Detected (line 82 col 5: req.User)
		`		return`,              // 80
		`	}`,                    // 81
		`	if req.User == nil {`, // 82: Ineligible (reassigned before dereference via r.User = nil)
		`		return`,              // 83
		`	}`,                    // 84
		`	r := req`,             // 85
		`	r.User = nil`,         // 86
		`	if req.User == nil {`, // 87: Eligible & Detected (line 90 col 6: req.User.Name)
		`		return`,              // 88
		`	}`,                    // 89
		`	_ = req.User.Name`,    // 90
		`}`,                     // 91
		``,                      // 92
		`func F1MapBaseWriteNonNil(m map[string]*User, k string) {`, // 93
		`	if m == nil {`,    // 94: Eligible & Detected (line 98 col 2: m2[k] = ...)
		`		return`,          // 95
		`	}`,                // 96
		`	m2 := m`,          // 97
		`	m2[k] = &User{}`,  // 98
		`	if m[k] == nil {`, // 99: Ineligible (non-nil origin via map alias write)
		`		return`,          // 100
		`	}`,                // 101
		`	_ = m[k].Name`,    // 102
		`}`,                 // 103
		``,                  // 104
		`func F1SubPathAliasPassOnly(req *Req) {`, // 105
		`	if req == nil {`,                        // 106: Eligible & Detected (line 110 col 5: r.User)
		`		return`,                                // 107
		`	}`,                                      // 108
		`	r := req`,                               // 109
		`	if r.User == nil {`,                     // 110: Ineligible (pass-only)
		`		return`,                                // 111
		`	}`,                                      // 112
		`	sink(req.User)`,                         // 113
		`}`,                                       // 114
		``,                                        // 115
		// --- Finding 2: All 4 [R-JOIN] map-base proofs (m[key] != nil & non-zero len(m)) ---
		`func F2MapLenZeroPost(m map[string]int, k string) {`, // 116
		`	if m == nil {`,    // 117: Ineligible (subsequent deref independently nil-guarded)
		`		return`,          // 118
		`	}`,                // 119
		`	if len(m) == 0 {`, // 120
		`		return`,          // 121
		`	}`,                // 122
		`	m[k] = 1`,         // 123
		`}`,                 // 124
		``,                  // 125
		`func F2MapElemNotNilPost(m map[string]*User, k string) {`, // 126
		`	if m == nil {`,    // 127: Ineligible (subsequent deref independently nil-guarded)
		`		return`,          // 128
		`	}`,                // 129
		`	if m[k] != nil {`, // 130
		`		m[k] = &User{}`,  // 131
		`	}`,                // 132
		`}`,                 // 133
		``,                  // 134
		`func F2MapElemNonStableKeyPost(m map[string]*User) {`, // 135
		`	if m == nil {`,            // 136: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                  // 137
		`	}`,                        // 138
		`	if m[nextKey()] != nil {`, // 139
		`		m["a"] = &User{}`,        // 140
		`	}`,                        // 141
		`}`,                         // 142
		``,                          // 143
		`func F2BoolStoredLenAndElem(m map[string]*User) {`, // 144
		`	hasEntries := len(m) > 0`,                         // 145
		`	if !hasEntries {`,                                 // 146
		`		return`,                                          // 147
		`	}`,                                                // 148
		`	if m == nil {`,                                    // 149: Ineligible (already guarded by dominating nil check)
		`		return`,                                          // 150
		`	}`,                                                // 151
		`	m["a"] = &User{}`,                                 // 152
		`}`,                                                 // 153
		``,                                                  // 154
		`func F2ShadowedLenNeg(m map[string]int, k string) {`, // 155
		`	len := func(map[string]int) int { return 1 }`,       // 156
		`	if len(m) > 0 {`, // 157
		`		if m == nil {`,  // 158: Eligible & Detected (line 161 col 3: m[k] = 1)
		`			return`,        // 159
		`		}`,              // 160
		`		m[k] = 1`,       // 161
		`	}`,               // 162
		`}`,                // 163
		``,                 // 164
		// --- Finding 3: Reject package-scope index vars ---
		`func F3PkgScopeIndex(items []*User, m map[string]*User) {`, // 165
		`	if items[pkgCur] == nil {`,                                // 166: Unsupported[non-stable-path]
		`		return`,                                                  // 167
		`	}`,                                                        // 168
		`	_ = items[pkgCur].Name`,                                   // 169
		`	if m == nil {`,                                            // 170: Ineligible (only used in non-panicking operation)
		`		return`,                                                  // 171
		`	}`,                                                        // 172
		`	if m[pkgKey] == nil {`,                                    // 173: Unsupported[non-stable-path]
		`		return`,                                                  // 174
		`	}`,                                                        // 175
		`	_ = m[pkgKey].Name`,                                       // 176
		`	if m[pkgConstKey] == nil {`,                               // 177: Eligible & Detected (line 180 col 6: m[pkgConstKey].Name)
		`		return`,                                                  // 178
		`	}`,                                                        // 179
		`	_ = m[pkgConstKey].Name`,                                  // 180
		`}`,                                                         // 181
		``,                                                          // 182
		// --- Finding 4: Forward select/switch/type switch exit & break-edge joins ---
		`func F4SelectErrLink(ctxDone <-chan struct{}) error {`, // 183
		`	var c *Conn`,       // 184
		`	var err error`,     // 185
		`	select {`,          // 186
		`	case <-ctxDone:`,   // 187
		`		return errCancel`, // 188
		`	default:`,          // 189
		`		c, err = dial()`,  // 190
		`	}`,                 // 191
		`	if err != nil {`,   // 192
		`		return err`,       // 193
		`	}`,                 // 194
		`	if c == nil {`,     // 195: Ineligible (pointer from error-checked (T, error) call)
		`		return errNil`,    // 196
		`	}`,                 // 197
		`	_ = c.X`,           // 198
		`	return nil`,        // 199
		`}`,                  // 200
		``,                   // 201
		`func F4SwitchBreakErrLink(n int, flag bool) error {`, // 202
		`	var c *Conn`,      // 203
		`	var err error`,    // 204
		`	switch n {`,       // 205
		`	case 1:`,          // 206
		`		c, err = dial()`, // 207
		`		if flag {`,       // 208
		`			break`,          // 209
		`		}`,               // 210
		`	default:`,         // 211
		`		c, err = dial()`, // 212
		`		break`,           // 213
		`	}`,                // 214
		`	if err != nil {`,  // 215
		`		return err`,      // 216
		`	}`,                // 217
		`	if c == nil {`,    // 218: Ineligible (pointer from error-checked (T, error) call)
		`		return errNil`,   // 219
		`	}`,                // 220
		`	_ = c.X`,          // 221
		`	return nil`,       // 222
		`}`,                 // 223
		``,                  // 224
		`func F4TypeSwitchBreakErrLink(v any, flag bool) error {`, // 225
		`	var c *Conn`,       // 226
		`	var err error`,     // 227
		`	switch v.(type) {`, // 228
		`	case int:`,         // 229
		`		c, err = dial()`,  // 230
		`		if flag {`,        // 231
		`			break`,           // 232
		`		}`,                // 233
		`	default:`,          // 234
		`		c, err = dial()`,  // 235
		`		break`,            // 236
		`	}`,                 // 237
		`	if err != nil {`,   // 238
		`		return err`,       // 239
		`	}`,                 // 240
		`	if c == nil {`,     // 241: Ineligible (pointer from error-checked (T, error) call)
		`		return errNil`,    // 242
		`	}`,                 // 243
		`	_ = c.X`,           // 244
		`	return nil`,        // 245
		`}`,                  // 246
		``,                   // 247
		// --- Finding 5 (PR #7 Sync): p == q equal-edge & == true/== false ---
		`func F5CommaOkEqFalse(m map[string]int, k string) {`, // 248
		`	_, ok := m[k]`,                        // 249
		`	if ok == false {`,                     // 250
		`		return`,                              // 251
		`	}`,                                    // 252
		`	if m == nil {`,                        // 253: Ineligible (already guarded by dominating nil check)
		`		return`,                              // 254
		`	}`,                                    // 255
		`	m[k] = 1`,                             // 256
		`}`,                                     // 257
		``,                                      // 258
		`func F5PtrEqForward(p, q *User) {`,     // 259
		`	if q == nil || p != q {`,              // 260
		`		return`,                              // 261
		`	}`,                                    // 262
		`	if p == nil {`,                        // 263: Ineligible (already guarded by dominating nil check)
		`		return`,                              // 264
		`	}`,                                    // 265
		`	_ = p.Name`,                           // 266
		`}`,                                     // 267
		``,                                      // 268
		`func F5PtrEqPost(p, q *User) {`,        // 269
		`	if p == nil {`,                        // 270: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                              // 271
		`	}`,                                    // 272
		`	if q == nil || p != q {`,              // 273
		`		return`,                              // 274
		`	}`,                                    // 275
		`	_ = p.Name`,                           // 276
		`}`,                                     // 277
		``,                                      // 278
		`func F5PtrEqUnprovenNeg(p, q *User) {`, // 279
		`	if p == nil {`,                        // 280: Eligible & Detected (line 284 col 7: p.Name)
		`		return`,                              // 281
		`	}`,                                    // 282
		`	if p == q {`,                          // 283
		`		_ = p.Name`,                          // 284
		`	}`,                                    // 285
		`}`,                                     // 286
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "subpathjoinoracle.go"), src)

	type oracleRule struct {
		guardLine int
		diagLine  int
		diagCol   int
		category  string
		message   string
	}
	rules := []oracleRule{
		{guardLine: 25, diagLine: 29, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
		{guardLine: 29, diagLine: 32, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "req.User"`},
		{guardLine: 36, diagLine: 40, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
		{guardLine: 50, diagLine: 54, diagCol: 2, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
		{guardLine: 64, diagLine: 67, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.DB"`},
		{guardLine: 72, diagLine: 75, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.DB"`},
		{guardLine: 79, diagLine: 82, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
		{guardLine: 87, diagLine: 90, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "req.User"`},
		{guardLine: 94, diagLine: 98, diagCol: 2, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m2"`},
		{guardLine: 106, diagLine: 110, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
		{guardLine: 158, diagLine: 161, diagCol: 3, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m"`},
		{guardLine: 177, diagLine: 180, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "m[pkgConstKey]"`},
		{guardLine: 280, diagLine: 284, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "subpath_join_handwritten_oracle",
			Doc:  "independent hand-written oracle for sub-path alias writes, map proofs, and switch/select joins",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						ifStmt, ok := n.(*ast.IfStmt)
						if !ok {
							return true
						}
						if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
							mutatedLines[tf.Line(ifStmt.Pos())] = true
						}
						return true
					})
					for _, r := range rules {
						if mutatedLines[r.guardLine] {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
								Category: r.category,
								Message:  r.message,
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(subpathjoinoracle): %v", err)
	}

	wantEligibleLines := []int{25, 29, 36, 50, 64, 72, 79, 87, 94, 106, 158, 177, 280}
	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("subpathjoinoracle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
		rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("subpathjoinoracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		40:  "subsequent dereference independently nil-guarded",
		43:  "already guarded by dominating nil check",
		55:  "non-nil origin: address-of expression (&...)",
		82:  "redundant before subsequent nil check",
		99:  "non-nil origin: address-of expression (&...)",
		117: "redundant before subsequent nil check",
		127: "subsequent dereference independently nil-guarded",
		136: "subsequent dereference independently nil-guarded",
		149: "already guarded by dominating nil check",
		170: "only used in non-panicking operation",
		195: "pointer from error-checked (T, error) call",
		218: "pointer from error-checked (T, error) call",
		241: "pointer from error-checked (T, error) call",
		110: "pass-only",
		253: "already guarded by dominating nil check",
		263: "already guarded by dominating nil check",
		270: "redundant before subsequent nil check",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("subpathjoinoracle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("subpathjoinoracle Ineligible line %d reason = %q, want %q", line, got, wantReason)
		}
	}

	wantUnsupported := map[string]int{
		"non-stable-path":    2, // lines 166, 173
		"compound-condition": 2, // lines 260, 273
	}
	if rep.Unsupported != 4 {
		t.Fatalf("subpathjoinoracle Unsupported = %d, want 4; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
	}
	for reason, wantCount := range wantUnsupported {
		if got := rep.UnsupportedByReason[reason]; got != wantCount {
			t.Errorf("subpathjoinoracle UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
		}
	}
}

func TestSubPathAliasAndSwitchJoinEdgeCases(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/subpathjoinedges\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package subpathjoinedges`,          // 1
		``,                                  // 2
		`import "errors"`,                   // 3
		``,                                  // 4
		`type Profile struct{ Bio string }`, // 5
		`type User struct{ Name string; Profile *Profile }`,          // 6
		`type Req struct{ User *User }`,                              // 7
		`type Config struct{ User *User; Inner struct{ DB *User } }`, // 8
		`type Conn struct{ X int }`,                                  // 9
		``,                                                           // 10
		`var (`,                                                      // 11
		`	sentinel  User`,                                            // 12
		`	errCancel = errors.New("cancel")`,                          // 13
		`	errNil    = errors.New("nil")`,                             // 14
		`)`,                                                          // 15
		``,                                                           // 16
		`func nextKey() string      { return "k" }`,              // 17
		`func dial() (*Conn, error) { return &Conn{X: 1}, nil }`, // 18
		`func mutate(u **User)      { *u = nil }`,                // 19
		`func loadUser() *User      { return nil }`,              // 20
		``, // 21
		// Star-alias write preserving struct literal field & zero invalidation
		`func StarAliasWriteLit() {`,     // 22
		`	req := &Req{User: loadUser()}`, // 23
		`	r := req`,                      // 24
		`	*r = Req{User: &User{}}`,       // 25
		`	if req.User == nil {`,          // 26: Ineligible (non-nil origin)
		`		return`,                       // 27
		`	}`,                             // 28
		`	_ = req.User.Name`,             // 29
		`}`,                              // 30
		``,                               // 31
		`func StarAliasWriteZero() {`,    // 32
		`	req := &Req{User: loadUser()}`, // 33
		`	if req.User == nil {`,          // 34: Ineligible (reassigned before dereference)
		`		return`,                       // 35
		`	}`,                             // 36
		`	r := req`,                      // 37
		`	*r = Req{}`,                    // 38
		`	if req.User == nil {`,          // 39: Eligible
		`		return`,                       // 40
		`	}`,                             // 41
		`	_ = req.User.Name`,             // 42
		`}`,                              // 43
		``,                               // 44
		// Map delete & clear through alias
		`func MapAliasDeleteAndClear(k string) {`, // 45
		`	m := make(map[string]*User)`,            // 46
		`	if m[k] == nil {`,                       // 47: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                                // 48
		`	}`,                                      // 49
		`	m2 := m`,                                // 50
		`	delete(m2, k)`,                          // 51
		`	if m[k] == nil {`,                       // 52: Eligible
		`		return`,                                // 53
		`	}`,                                      // 54
		`	_ = m[k].Name`,                          // 55
		`	clear(m2)`,                              // 56
		`	if m[k] == nil {`,                       // 57: Eligible
		`		return`,                                // 58
		`	}`,                                      // 59
		`	_ = m[k].Name`,                          // 60
		`}`,                                       // 61
		``,                                        // 61
		// Address-of sub-path alias write invalidation & pre-deref sub-path alias
		`func AddrOfAliasFieldInvalidates() {`, // 62
		`	req := &Req{User: loadUser()}`,       // 63
		`	if req.User == nil {`,                // 64: Ineligible (subsequent deref independently nil-guarded)
		`		return`,                             // 65
		`	}`,                                   // 66
		`	r := req`,                            // 67
		`	mutate(&r.User)`,                     // 68
		`	if req.User == nil {`,                // 69: Eligible
		`		return`,                             // 70
		`	}`,                                   // 71
		`	_ = req.User.Name`,                   // 72
		`}`,                                    // 73
		``,                                     // 74
		`func PreDerefSubPathAlias() {`,        // 75
		`	req := &Req{User: loadUser()}`,       // 76
		`	r := req`,                            // 77
		`	_ = r.User.Name`,                     // 78
		`	if req.User == nil {`,                // 79: Ineligible (already dereferenced before guard)
		`		return`,                             // 80
		`	}`,                                   // 81
		`	_ = req.User.Name`,                   // 82
		`}`,                                    // 83
		``,                                     // 84
		// Struct value copy with pointer field: writing c2.User.Profile DOES propagate!
		`func StructValCopyPtrFieldWrite(cfg Config) {`, // 85
		`	if cfg.User == nil {`,                         // 86: Eligible
		`		return`,                                      // 87
		`	}`,                                            // 88
		`	c2 := cfg`,                                    // 89
		`	c2.User.Profile = &Profile{}`,                 // 90
		`	if cfg.User.Profile == nil {`,                 // 91: Ineligible (non-nil origin)
		`		return`,                                      // 92
		`	}`,                                            // 93
		`	_ = cfg.User.Profile.Bio`,                     // 94
		`}`,                                             // 95
		``,                                              // 96
		// All len(m) relational ops & operand orders + negative controls
		`func MapLenAllForms(m1, m2, m3, m4, m5, m6, m7, m8, m9 map[string]int, k string) {`, // 97
		`	if len(m1) != 0 {`, // 98
		`		if m1 == nil {`,   // 99: Ineligible
		`			return`,          // 100
		`		}`,                // 101
		`		m1[k] = 1`,        // 102
		`	}`,                 // 103
		`	if 0 < len(m2) {`,  // 104
		`		if m2 == nil {`,   // 105: Ineligible
		`			return`,          // 106
		`		}`,                // 107
		`		m2[k] = 1`,        // 108
		`	}`,                 // 109
		`	if 1 <= len(m3) {`, // 110
		`		if m3 == nil {`,   // 111: Ineligible
		`			return`,          // 112
		`		}`,                // 113
		`		m3[k] = 1`,        // 114
		`	}`,                 // 115
		`	if len(m4) <= 0 {`, // 116
		`		return`,           // 117
		`	}`,                 // 118
		`	if m4 == nil {`,    // 119: Ineligible
		`		return`,           // 120
		`	}`,                 // 121
		`	m4[k] = 1`,         // 122
		`	if 1 > len(m5) {`,  // 123
		`		return`,           // 124
		`	}`,                 // 125
		`	if m5 == nil {`,    // 126: Ineligible
		`		return`,           // 127
		`	}`,                 // 128
		`	m5[k] = 1`,         // 129
		`	if len(m6) == 2 {`, // 130
		`		if m6 == nil {`,   // 131: Ineligible
		`			return`,          // 132
		`		}`,                // 133
		`		m6[k] = 1`,        // 134
		`	}`,                 // 135
		`	if len(m7) != 2 {`, // 136
		`		return`,           // 137
		`	}`,                 // 138
		`	if m7 == nil {`,    // 139: Ineligible
		`		return`,           // 140
		`	}`,                 // 141
		`	m7[k] = 1`,         // 142
		`	if len(m8) >= 0 {`, // 143: negative control (zero length allowed)
		`		if m8 == nil {`,   // 144: Eligible
		`			return`,          // 145
		`		}`,                // 146
		`		m8[k] = 1`,        // 147
		`	}`,                 // 148
		`	if 0 != len(m9) {`, // 149
		`		if m9 == nil {`,   // 150: Ineligible
		`			return`,          // 151
		`		}`,                // 152
		`		m9[k] = 1`,        // 153
		`	}`,                 // 154
		`}`,                  // 155
		``,                   // 156
		// Nested map m[k1][k2] != nil & bool-stored m[fn()] != nil & typed nil
		`func MapElemNestedAndBoolStored(mm map[string]map[string]*User, m map[string]*User) {`, // 157
		`	if mm[nextKey()][nextKey()] != (*User)(nil) {`,                                        // 158
		`		if mm == nil {`,              // 159: Ineligible
		`			return`,                     // 160
		`		}`,                           // 161
		`		mm["a"] = nil`,               // 162
		`	}`,                            // 163
		`	found := m[nextKey()] != nil`, // 164
		`	if found == false {`,          // 165
		`		return`,                      // 166
		`	}`,                            // 167
		`	if m == nil {`,                // 168: Ineligible
		`		return`,                      // 169
		`	}`,                            // 170
		`	m["a"] = &User{}`,             // 171
		`}`,                             // 172
		``,                              // 173
		// Select with break, switch with fallthrough, switch without default, nested loop break
		`func SelectAndSwitchEdgeCases(ctxDone <-chan struct{}, n int, flag bool, cIn *Conn) error {`, // 174
		`	var c1 *Conn`,              // 175
		`	var err1 error`,            // 176
		`	select {`,                  // 177
		`	case <-ctxDone:`,           // 178
		`		return errCancel`,         // 179
		`	default:`,                  // 180
		`		c1, err1 = dial()`,        // 181
		`		if flag {`,                // 182
		`			break`,                   // 183
		`		}`,                        // 184
		`	}`,                         // 185
		`	if err1 != nil {`,          // 186
		`		return err1`,              // 187
		`	}`,                         // 188
		`	if c1 == nil {`,            // 189: Ineligible (err-checked)
		`		return errNil`,            // 190
		`	}`,                         // 191
		`	_ = c1.X`,                  // 192
		`	var c2 *Conn`,              // 194
		`	switch {`,                  // 195
		`	case c2 == nil:`,           // 196
		`		c2 = &Conn{X: 1}`,         // 197
		`		fallthrough`,              // 198
		`	default:`,                  // 199
		`		for i := 0; i < 2; i++ {`, // 200
		`			if flag {`,               // 201
		`				break`,                  // 202 (breaks loop, not switch!)
		`			}`,                       // 203
		`		}`,                        // 204
		`		if c2 == nil {`,           // 205: Ineligible (already guarded by dominating nil check)
		`			return errNil`,           // 206
		`		}`,                        // 207
		`		_ = c2.X`,                 // 208
		`	}`,                         // 209
		`	if c2 == nil {`,            // 210: Ineligible (already guarded by dominating nil check)
		`		return errNil`,            // 211
		`	}`,                         // 212
		`	_ = c2.X`,                  // 213
		`	var err3 error`,            // 214
		`	switch n {`,                // 215
		`	case 1:`,                   // 216
		`		cIn, err3 = dial()`,       // 217
		`		break`,                    // 218
		`	}`,                         // 219 (no default -> cIn still unlinked!)
		`	if err3 != nil {`,          // 220
		`		return err3`,              // 221
		`	}`,                         // 222
		`	if cIn == nil {`,           // 223: Eligible
		`		return errNil`,            // 224
		`	}`,                         // 225
		`	_ = cIn.X`,                 // 226
		`	return nil`,                // 227
		`}`,                          // 228
		``,                           // 229
		// p == q prior fact, p == &sentinel, and true != ok post-guard
		`func PtrEqAndBoolConstExtras(p, q, r *User, m map[string]int, k string) {`, // 230
		`	if q == nil {`,       // 231
		`		return`,             // 232
		`	}`,                   // 233
		`	if p != q {`,         // 234
		`		return`,             // 235
		`	}`,                   // 236
		`	if p == nil {`,       // 237: Ineligible (already guarded by dominating nil check)
		`		return`,             // 238
		`	}`,                   // 239
		`	_ = p.Name`,          // 240
		`	if r == &sentinel {`, // 241
		`		if r == nil {`,      // 242: Ineligible (already guarded by dominating nil check)
		`			return`,            // 243
		`		}`,                  // 244
		`		_ = r.Name`,         // 245
		`	}`,                   // 246
		`	if m == nil {`,       // 247: Ineligible (subsequent deref independently nil-guarded)
		`		return`,             // 248
		`	}`,                   // 249
		`	_, ok := m[k]`,       // 250
		`	if true != ok {`,     // 251
		`		return`,             // 252
		`	}`,                   // 253
		`	m[k] = 1`,            // 254
		`}`,                    // 255
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "edges.go"), src)

	targets, inelig, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets: %v", err)
	}
	var gotEligible []int
	gotIneligible := make(map[int]string)
	for _, tg := range targets {
		gotEligible = append(gotEligible, tg.site.Line)
	}
	for _, ig := range inelig {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	slices.Sort(gotEligible)
	wantEligible := []int{39, 52, 57, 70, 87, 145, 223}
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("edges eligible lines = %v, want %v; ineligible=%+v", gotEligible, wantEligible, gotIneligible)
	}
	wantIneligibleReasons := map[int]string{
		26:  "non-nil origin: address-of expression (&...)",
		34:  "reassigned before dereference",
		47:  "subsequent dereference independently nil-guarded",
		65:  "subsequent dereference independently nil-guarded",
		80:  "already dereferenced before guard",
		92:  "non-nil origin: address-of expression (&...)",
		100: "already guarded by dominating nil check",
		106: "already guarded by dominating nil check",
		112: "already guarded by dominating nil check",
		120: "already guarded by dominating nil check",
		127: "already guarded by dominating nil check",
		132: "already guarded by dominating nil check",
		140: "already guarded by dominating nil check",
		151: "already guarded by dominating nil check",
		160: "already guarded by dominating nil check",
		169: "already guarded by dominating nil check",
		190: "pointer from error-checked (T, error) call",
		205: "non-nil origin: address-of expression (&...)",
		210: "non-nil origin: address-of expression (&...)",
		237: "already guarded by dominating nil check",
		242: "already guarded by dominating nil check",
		247: "subsequent dereference independently nil-guarded",
	}
	for line, want := range wantIneligibleReasons {
		if got := gotIneligible[line]; got != want {
			t.Errorf("edges Ineligible line %d = %q, want %q", line, got, want)
		}
	}

	// Direct unit tests for round-2 algebra helpers.
	pkg := types.NewPackage("example.com/r2helper", "r2helper")
	intT := types.Typ[types.Int]
	ptrIntT := types.NewPointer(intT)
	innerStruct := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, pkg, "P", ptrIntT, false),
	}, nil)
	outerStruct := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, pkg, "Inner", innerStruct, false),
		types.NewField(token.NoPos, pkg, "Ptr", types.NewPointer(innerStruct), false),
	}, nil)
	ptrOuterT := types.NewPointer(outerStruct)

	vR := types.NewVar(token.NoPos, pkg, "r", ptrOuterT)
	vReq := types.NewVar(token.NoPos, pkg, "req", ptrOuterT)
	vC1 := types.NewVar(token.NoPos, pkg, "c1", outerStruct)
	vC2 := types.NewVar(token.NoPos, pkg, "c2", outerStruct)
	fldInner := outerStruct.Field(0)
	fldPtr := outerStruct.Field(1)
	fldP := innerStruct.Field(0)

	pt := newPathTable()
	idR := pt.bareVar(vR)
	idReq := pt.bareVar(vReq)
	idC1 := pt.bareVar(vC1)
	idC2 := pt.bareVar(vC2)

	gpRInnerP := bareVarPath(vR).appendField(fldInner).appendField(fldP)
	gpC1InnerP := bareVarPath(vC1).appendField(fldInner).appendField(fldP)
	gpC1Ptr := bareVarPath(vC1).appendField(fldPtr)
	gpC1PtrP := bareVarPath(vC1).appendField(fldPtr).appendField(fldP)
	if !suffixCrossesPtrOrMap(gpRInnerP, 0) {
		t.Fatal("r.Inner.P crosses pointer root r")
	}
	if suffixCrossesPtrOrMap(gpC1InnerP, 0) {
		t.Fatal("c1.Inner.P does NOT cross pointer/map before final field P")
	}
	if !suffixCrossesPtrOrMap(gpC1PtrP, 0) {
		t.Fatal("c1.Ptr.P crosses pointer field Ptr")
	}

	var eq eqPartition
	linkEqPartitionGroup(&eq, []pathID{idR, idReq})
	linkEqPartitionGroup(&eq, []pathID{idC1, idC2})

	if targets := expandStorageWriteTargets(pt, eq, gpRInnerP); len(targets) != 2 {
		t.Fatalf("expandStorageWriteTargets(r.Inner.P) len = %d, want 2", len(targets))
	}
	if targets := expandStorageWriteTargets(pt, eq, gpC1InnerP); len(targets) != 1 {
		t.Fatalf("expandStorageWriteTargets(c1.Inner.P) len = %d, want 1 (value-struct copy excluded)", len(targets))
	}
	if targets := expandStorageWriteTargets(pt, eq, gpC1PtrP); len(targets) != 2 {
		t.Fatalf("expandStorageWriteTargets(c1.Ptr.P) len = %d, want 2 (crosses Ptr)", len(targets))
	}
	if expanded := expandEqPathsWithPrefixes(pt, eq, pt.intern(gpC1InnerP)); len(expanded) != 2 {
		t.Fatalf("expandEqPathsWithPrefixes(c1.Inner.P) len = %d, want 2 (unmodified struct read alias)", len(expanded))
	}
	recordValueStructDivergenceInPartition(pt, &eq, gpC1InnerP)
	if expanded := expandEqPathsWithPrefixes(pt, eq, pt.intern(gpC1InnerP)); len(expanded) != 1 {
		t.Fatalf("expandEqPathsWithPrefixes(c1.Inner.P) after divergence = %v, want only c1.Inner.P", expanded)
	}
	if expanded := expandEqPathsWithPrefixes(pt, eq, idC1); len(expanded) != 1 {
		t.Fatalf("expandEqPathsWithPrefixes(c1) after divergence = %v, want only c1 (whole struct diverged)", expanded)
	}
	if expanded := expandEqPathsWithPrefixes(pt, eq, pt.intern(gpC1Ptr)); len(expanded) != 2 {
		t.Fatalf("expandEqPathsWithPrefixes(c1.Ptr) after c1.Inner.P divergence = %v, want 2 (sibling preserved)", expanded)
	}
	if targets := expandStorageWriteTargets(pt, eq, gpC1PtrP); len(targets) != 2 {
		t.Fatalf("expandStorageWriteTargets(c1.Ptr.P) after c1.Inner.P divergence len = %d, want 2 (sibling Ptr preserved)", len(targets))
	}
	recordValueStructDivergenceInPartition(pt, &eq, gpC1Ptr)
	if targets := expandStorageWriteTargets(pt, eq, gpC1PtrP); len(targets) != 1 {
		t.Fatalf("expandStorageWriteTargets(c1.Ptr.P) after c1.Ptr divergence len = %d, want 1", len(targets))
	}

	facts := make(map[pathID]ptrFacts)
	linkEqGroup(facts, []pathID{idC1, idC2})
	recordValueStructDivergenceInFacts(pt, facts, gpC1InnerP)
	if expanded := expandFactsEqPathsWithPrefixes(pt, facts, pt.intern(gpC1InnerP)); len(expanded) != 1 {
		t.Fatalf("expandFactsEqPathsWithPrefixes(c1.Inner.P) after divergence = %v, want 1", expanded)
	}
	if expanded := expandFactsEqPathsWithPrefixes(pt, facts, idC1); len(expanded) != 1 {
		t.Fatalf("expandFactsEqPathsWithPrefixes(c1) after divergence = %v, want 1", expanded)
	}
	if expanded := expandFactsEqPathsWithPrefixes(pt, facts, pt.intern(gpC1Ptr)); len(expanded) != 2 {
		t.Fatalf("expandFactsEqPathsWithPrefixes(c1.Ptr) after c1.Inner.P divergence = %v, want 2 (sibling preserved)", expanded)
	}

	// pathInvalidatedByIndexedContainerAliases & expandContainerAliases.
	mapT := types.NewMap(types.Typ[types.String], ptrIntT)
	vM1 := types.NewVar(token.NoPos, pkg, "m1", mapT)
	vM2 := types.NewVar(token.NoPos, pkg, "m2", mapT)
	gpM1 := bareVarPath(vM1)
	gpM2 := bareVarPath(vM2)
	gpM1A := guardPath{
		root:     vM1,
		segs:     []pathSeg{{kind: segIndexConst, indexKey: `"a"`, isMapIndex: true}},
		segNames: []string{`["a"]`},
		segTypes: []types.Type{ptrIntT},
		typ:      ptrIntT,
		depth:    1,
		display:  `m1["a"]`,
	}
	var mapEq eqPartition
	linkEqPartitionGroup(&mapEq, []pathID{pt.bareVar(vM1), pt.bareVar(vM2)})
	containers := expandContainerAliases(pt, mapEq, gpM2)
	if len(containers) != 2 {
		t.Fatalf("expandContainerAliases(m2) len = %d, want 2", len(containers))
	}
	if pathInvalidatedByIndexedContainerAliases(gpM1, containers, `"a"`, true) {
		t.Fatal("map header m1 should not be invalidated by element write")
	}
	if pathInvalidatedByIndexedContainerAliases(gpM1A, containers, `"b"`, true) {
		t.Fatal("distinct const key \"b\" should not invalidate m1[\"a\"]")
	}
	if !pathInvalidatedByIndexedContainerAliases(gpM1A, containers, `"a"`, true) {
		t.Fatal("matching const key \"a\" should invalidate m1[\"a\"] via alias m2")
	}
	if !pathInvalidatedByIndexedContainerAliases(gpM1A, containers, "", false) {
		t.Fatal("dynamic key should invalidate m1[\"a\"] via alias m2")
	}

	// propagateEqualPairsIntoMap & propagateEqualPairsInBranchFacts (both directions).
	vA := types.NewVar(token.NoPos, pkg, "a", ptrIntT)
	vB := types.NewVar(token.NoPos, pkg, "b", ptrIntT)
	vC := types.NewVar(token.NoPos, pkg, "c", ptrIntT)
	gpA, gpB, gpC := bareVarPath(vA), bareVarPath(vB), bareVarPath(vC)
	nnMap := map[pathID]bool{pt.bareVar(vA): true}
	added := propagateEqualPairsIntoMap(pt, [][2]guardPath{{gpA, gpB}, {gpC, gpB}}, nnMap, nil, eqPartition{})
	if len(added) != 2 || !nnMap[pt.bareVar(vB)] || !nnMap[pt.bareVar(vC)] {
		t.Fatalf("propagateEqualPairsIntoMap = %v, map=%v", added, nnMap)
	}
	bf := boolBranchFacts{nonNil: []pathID{pt.bareVar(vA)}}
	propagateEqualPairsInBranchFacts(pt, [][2]guardPath{{gpA, gpB}, {gpC, gpB}}, &bf, nil, nil)
	if !slices.Contains(bf.nonNil, pt.bareVar(vB)) || !slices.Contains(bf.nonNil, pt.bareVar(vC)) {
		t.Fatalf("propagateEqualPairsInBranchFacts = %v", bf.nonNil)
	}

	// sortIneligibleGuards deterministic ordering across file, line, pointer, reason.
	igs := []IneligibleGuard{
		{Site: GuardSite{File: "b.go", Line: 10, Pointer: "p"}, Reason: "r2"},
		{Site: GuardSite{File: "a.go", Line: 20, Pointer: "q"}, Reason: "r1"},
		{Site: GuardSite{File: "a.go", Line: 10, Pointer: "q"}, Reason: "r2"},
		{Site: GuardSite{File: "a.go", Line: 10, Pointer: "p"}, Reason: "r2"},
		{Site: GuardSite{File: "a.go", Line: 10, Pointer: "p"}, Reason: "r1"},
	}
	sortIneligibleGuards(igs)
	if igs[0].Site.File != "a.go" || igs[0].Site.Line != 10 || igs[0].Site.Pointer != "p" || igs[0].Reason != "r1" ||
		igs[4].Site.File != "b.go" {
		t.Fatalf("sortIneligibleGuards unexpected order: %+v", igs)
	}
}

func TestDeepFlowAndLoopBackEdgeCoverage(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/deepflowloop\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package deepflowloop`,
		``,
		`import "errors"`,
		``,
		`type Profile struct{ Bio string }`,
		`type User struct{ Name string; Profile *Profile }`,
		`type Inner struct{ DB *User }`,
		`type Req struct{ User *User; Inner Inner }`,
		`type Box struct{ V any }`,
		`type Conn struct{ X int }`,
		``,
		`var (`,
		`	sentinel  User`,
		`	errCancel = errors.New("cancel")`,
		`	errNil    = errors.New("nil")`,
		`)`,
		``,
		`func nextKey() string      { return "k" }`,
		`func loadUser() *User      { return nil }`,
		`func dial() (*Conn, error) { return &Conn{X: 1}, nil }`,
		``,
		// 1. Bool-stored p == q, p == &sentinel, len(m) == 0, m[k] == nil, bool-const eq
		`func BoolStoredPtrEqAndMap(p, q, r *User, m1, m2 map[string]*User, k string) {`,
		`	ok1 := q != nil && p == q`,
		`	if !ok1 {`,
		`		return`,
		`	}`,
		`	if p == nil { // M:bool-p-inelig`,
		`		return`,
		`	}`,
		`	_ = p.Name`,
		`	ok2 := p == r`,
		`	if ok2 == false {`,
		`		return`,
		`	}`,
		`	if r == nil { // M:bool-r-inelig`,
		`		return`,
		`	}`,
		`	_ = r.Name`,
		`	empty := len(m1) == 0`,
		`	if empty == true {`,
		`		return`,
		`	}`,
		`	if m1 == nil { // M:bool-m1-inelig`,
		`		return`,
		`	}`,
		`	m1[k] = &User{}`,
		`	missing := m2[nextKey()] == nil`,
		`	if missing {`,
		`		return`,
		`	}`,
		`	if m2 == nil { // M:bool-m2-inelig`,
		`		return`,
		`	}`,
		`	m2[k] = &User{}`,
		`}`,
		``,
		// 2. Transitive & reverse-order p == q equal-edge fixpoint + post-guard
		`func TransitivePtrEqFixpoint(p, q, r *User) {`,
		`	if p == q && q == r && r != nil {`,
		`		if p == nil { // M:trans-p-inelig`,
		`			return`,
		`		}`,
		`		_ = p.Name`,
		`	}`,
		`	if p == nil { // M:trans-post-inelig`,
		`		return`,
		`	}`,
		`	if p != q || q != r || r == nil {`,
		`		return`,
		`	}`,
		`	_ = p.Name`,
		`}`,
		``,
		// 3. Positional & nested composite literals via *r in post-guard & loop back-edge
		`func StarCompositeLitPositionalAndNested(n int) {`,
		`	req := &Req{User: loadUser(), Inner: Inner{DB: loadUser()}}`,
		`	if req.User == nil { // M:star-pos-inelig`,
		`		return`,
		`	}`,
		`	r := req`,
		`	*r = Req{&User{}, Inner{&User{}}}`,
		`	_ = req.User.Name`,
		`	req2 := &Req{User: loadUser(), Inner: Inner{DB: loadUser()}}`,
		`	if req2.Inner.DB == nil { // M:star-nested-inelig`,
		`		return`,
		`	}`,
		`	r2 := req2`,
		`	*r2 = Req{User: &User{}, Inner: Inner{DB: &User{}}}`,
		`	_ = req2.Inner.DB.Name`,
		`	req3 := &Req{User: loadUser()}`,
		`	for i := 0; i < n; i++ {`,
		`		if req3.User == nil { // M:star-loop-zero-elig`,
		`			return`,
		`		}`,
		`		_ = req3.User.Name`,
		`		r3 := req3`,
		`		*r3 = Req{}`,
		`	}`,
		`	req4 := &Req{User: loadUser()}`,
		`	for i := 0; i < n; i++ {`,
		`		if req4.User == nil { // M:star-loop-nonnil-elig`,
		`			return`,
		`		}`,
		`		_ = req4.User.Name`,
		`		r4 := req4`,
		`		r4.User = &User{}`,
		`	}`,
		`}`,
		``,
		// 4. Map alias element writes: distinct const key, dynamic key, non-nil element, deeper sub-path
		`func MapAliasElementWrites(k, k2 string) {`,
		`	m := make(map[string]*User)`,
		`	if m["a"] == nil { // M:map-const-elig`,
		`		return`,
		`	}`,
		`	m2 := m`,
		`	m2["b"] = nil`,
		`	_ = m["a"].Name`,
		`	if m[k] == nil { // M:map-nonnil-inelig`,
		`		return`,
		`	}`,
		`	m2[k] = &User{}`,
		`	_ = m[k].Name`,
		`	if m[k].Profile == nil {`,
		`		return`,
		`	}`,
		`	m2[k] = &User{}`,
		`	if m[k].Profile == nil { // M:map-deep-elig`,
		`		return`,
		`	}`,
		`	_ = m[k].Profile.Bio`,
		`	if m[k] == nil {`,
		`		return`,
		`	}`,
		`	m2[k2] = nil`,
		`	if m[k] == nil { // M:map-dyn-elig`,
		`		return`,
		`	}`,
		`	_ = m[k].Name`,
		`}`,
		``,
		// 5. Loop back-edge with map alias delete/clear, len(m), m[fn()] != nil, p == q, struct copy
		`func LoopBackEdgeMapAliasAndStructCopy(n int, k string, cfg Req, q *User) {`,
		`	m := make(map[string]*User)`,
		`	for i := 0; i < n; i++ {`,
		`		if m[k] == nil {`,
		`			return`,
		`		}`,
		`		_ = m[k].Name`,
		`		m2 := m`,
		`		delete(m2, k)`,
		`	}`,
		`	for i := 0; i < n; i++ {`,
		`		if m[k] == nil {`,
		`			return`,
		`		}`,
		`		_ = m[k].Name`,
		`		m2 := m`,
		`		clear(m2)`,
		`	}`,
		`	var mNil map[string]*User`,
		`	for i := 0; i < n; i++ {`,
		`		if mNil == nil { // M:loop-len-inelig`,
		`			return`,
		`		}`,
		`		if len(mNil) == 0 {`,
		`			return`,
		`		}`,
		`		mNil[k] = &User{}`,
		`	}`,
		`	for i := 0; i < n; i++ {`,
		`		if cfg.User == nil { // M:loop-struct-elig`,
		`			return`,
		`		}`,
		`		_ = cfg.User.Name`,
		`		c2 := cfg`,
		`		c2.User = &User{}`,
		`	}`,
		`	p := loadUser()`,
		`	for i := 0; i < n; i++ {`,
		`		if p == nil { // M:loop-ptreq-inelig`,
		`			return`,
		`		}`,
		`		if q == nil || p != q {`,
		`			return`,
		`		}`,
		`		_ = p.Name`,
		`	}`,
		`}`,
		``,
		// 6. Goto + break in switch, type switch (with deref in Assign), and select + empty select + labeled break
		`func GotoBreakSwitchTypeSwitchSelect(n int, flag bool, b *Box, ch <-chan struct{}) error {`,
		`	var c *Conn`,
		`	var err error`,
		`	if flag {`,
		`		goto afterSwitch`,
		`	}`,
		`	switch n {`,
		`	case 1:`,
		`		c, err = dial()`,
		`		break`,
		`	default:`,
		`		c, err = dial()`,
		`	}`,
		`afterSwitch:`,
		`	if err != nil {`,
		`		return err`,
		`	}`,
		`	if c == nil { // M:goto-switch-elig`,
		`		return errNil`,
		`	}`,
		`	_ = c.X`,
		`	if flag {`,
		`		goto afterTypeSwitch`,
		`	}`,
		`	switch x := b.V.(type) {`,
		`	case int:`,
		`		_ = x`,
		`		c, err = dial()`,
		`		break`,
		`	default:`,
		`		c, err = dial()`,
		`	}`,
		`afterTypeSwitch:`,
		`	if flag {`,
		`		goto afterSelect`,
		`	}`,
		`	select {`,
		`	case <-ch:`,
		`		c, err = dial()`,
		`		break`,
		`	default:`,
		`		c, err = dial()`,
		`	}`,
		`afterSelect:`,
		`	if flag {`,
		`		select {}`,
		`	}`,
		`	return nil`,
		`}`,
		``,
		`func LabeledBreakSwitchNoGoto(n int) error {`,
		`	var c2 *Conn`,
		`	var err2 error`,
		`outer:`,
		`	switch n {`,
		`	case 1:`,
		`		for i := 0; i < 2; i++ {`,
		`			c2, err2 = dial()`,
		`			break outer`,
		`		}`,
		`		return errCancel`,
		`	default:`,
		`		c2, err2 = dial()`,
		`	}`,
		`	if err2 != nil {`,
		`		return err2`,
		`	}`,
		`	if c2 == nil { // M:labeled-break-inelig`,
		`		return errNil`,
		`	}`,
		`	_ = c2.X`,
		`	return nil`,
		`}`,
		``,
		// 7. Sync IIFE (eq kept on closure entry per [R-CLOSURE]) & stored closure writes (applyClosureWritesToEnclosingFactsVisited)
		`func SyncIIFEAndStoredClosureAliasWrites(k string, cfg Req) {`,
		`	req := &Req{User: loadUser()}`,
		`	r := req`,
		`	func() {`,
		`		r.User = &User{}`,
		`	}()`,
		`	if req.User == nil { // M:iife-eq-kept-inelig`,
		`		return`,
		`	}`,
		`	_ = req.User.Name`,
		`	reqDirect := &Req{User: loadUser()}`,
		`	func() {`,
		`		reqDirect.User = &User{}`,
		`	}()`,
		`	if reqDirect.User == nil { // M:iife-direct-inelig`,
		`		return`,
		`	}`,
		`	_ = reqDirect.User.Name`,
		`	m := make(map[string]*User)`,
		`	if m[k] == nil {`,
		`		return`,
		`	}`,
		`	m2 := m`,
		`	req2 := &Req{User: loadUser()}`,
		`	if req2.User == nil {`,
		`		return`,
		`	}`,
		`	r2 := req2`,
		`	c2 := cfg`,
		`	mut := func() {`,
		`		delete(m2, k)`,
		`		r2.User = nil`,
		`		c2.User = &User{}`,
		`		m2[k] = nil`,
		`		*r2 = Req{}`,
		`	}`,
		`	mut()`,
		`	if m[k] == nil { // M:closure-map-elig`,
		`		return`,
		`	}`,
		`	_ = m[k].Name`,
		`	if req2.User == nil { // M:closure-ptr-elig`,
		`		return`,
		`	}`,
		`	_ = req2.User.Name`,
		`	if cfg.User == nil { // M:closure-struct-elig`,
		`		return`,
		`	}`,
		`	_ = cfg.User.Name`,
		`}`,
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "deep.go"), src)

	targets, inelig, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(deep): %v", err)
	}
	if len(targets) == 0 {
		t.Fatal("expected eligible guard targets in deep.go")
	}
	ineligByLine := make(map[int]string, len(inelig))
	for _, ig := range inelig {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	eligLines := make(map[int]bool, len(targets))
	for _, tg := range targets {
		eligLines[tg.site.Line] = true
	}

	lines := strings.Split(src, "\n")
	lineOf := func(substr string) int {
		for i, l := range lines {
			if strings.Contains(l, substr) {
				return i + 1
			}
		}
		t.Fatalf("line containing %q not found", substr)
		return 0
	}
	mustIneligible := []string{
		"M:bool-p-inelig",
		"M:bool-r-inelig",
		"M:bool-m1-inelig",
		"M:bool-m2-inelig",
		"M:trans-p-inelig",
		"M:trans-post-inelig",
		"M:star-pos-inelig",
		"M:star-nested-inelig",
		"M:map-nonnil-inelig",
		"M:loop-len-inelig",
		"M:loop-ptreq-inelig",
		"M:labeled-break-inelig",
		"M:iife-eq-kept-inelig",
		"M:iife-direct-inelig",
	}
	for _, marker := range mustIneligible {
		ln := lineOf(marker)
		if _, ok := ineligByLine[ln]; !ok {
			t.Errorf("line %d (%s) expected Ineligible; elig=%v inelig=%v", ln, marker, eligLines[ln], ineligByLine)
		}
	}
	mustEligible := []string{
		"M:star-loop-zero-elig",
		"M:star-loop-nonnil-elig",
		"M:map-const-elig",
		"M:map-deep-elig",
		"M:map-dyn-elig",
		"M:loop-struct-elig",
		"M:goto-switch-elig",
		"M:closure-map-elig",
		"M:closure-ptr-elig",
		"M:closure-struct-elig",
	}
	for _, marker := range mustEligible {
		ln := lineOf(marker)
		if !eligLines[ln] {
			t.Errorf("line %d (%s) expected Eligible; ineligReason=%q", ln, marker, ineligByLine[ln])
		}
	}
}

// TestIndependentOracleEnclosingUseAndStructDivergence is an independent
// hand-written oracle test (sharing zero helpers with guard_deletion.go,
// guard_eligibility.go, or guard_paths.go) covering enclosing-block and
// loop-back-edge uses before trailing-only Ineligible and per-suffix
// divergence tracking on struct-value copies.
func TestIndependentOracleEnclosingUseAndStructDivergence(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/enclosingdivoracle\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package enclosingdivoracle`,               // 1
		``,                                         // 2
		`type S struct{ Name string }`,             // 3
		`func (s *S) Handle() {}`,                  // 4
		``,                                         // 5
		`type DB struct{ Host string }`,            // 6
		`type Logger struct{ Name string }`,        // 7
		`type Cache struct{ Key string }`,          // 8
		`type Profile struct{ Bio string }`,        // 9
		`type User struct{ Profile *Profile }`,     // 10
		`type Inner struct{ DB *DB; Log *Logger }`, // 11
		`type Config struct {`,                     // 12
		`	DB    *DB`,                               // 13
		`	Log   *Logger`,                           // 14
		`	Cache *Cache`,                            // 15
		`	User  *User`,                             // 16
		`	Inner Inner`,                             // 17
		`}`,                                        // 18
		``,                                         // 19
		`func register(func()) {}`,                 // 20
		`func loadDB() *DB     { return nil }`,     // 21
		``,                                         // 22
		// --- Finding 1: Enclosing-block & loop-back-edge uses before trailing-only Ineligible ---
		`func F1SwitchNonPanickingThenUse(k int, s *S) string {`, // 23
		`	switch k {`,          // 24
		`	case 1:`,             // 25
		`		if s == nil {`,      // 26: Eligible (enclosing continuation deref s.Name at line 33)
		`			return ""`,         // 27
		`		}`,                  // 28
		`		register(s.Handle)`, // 29
		`	default:`,            // 30
		`		return ""`,          // 31
		`	}`,                   // 32
		`	return s.Name`,       // 33
		`}`,                    // 34
		``,                     // 35
		`func F1BareBlockNonPanickingThenUse(s *S) string {`, // 36
		`	{`,                   // 37
		`		if s == nil {`,      // 38: Eligible (enclosing continuation deref s.Name at line 43)
		`			return ""`,         // 39
		`		}`,                  // 40
		`		register(s.Handle)`, // 41
		`	}`,                   // 42
		`	return s.Name`,       // 43
		`}`,                    // 44
		``,                     // 45
		`func F1LoopTailNonPanickingPtr(n *S, count int) {`, // 46
		`	for i := 0; i < count; i++ {`,                     // 47
		`		if i > 0 {`,                                      // 48
		`			_ = n.Name`,                                     // 49
		`		}`,                                               // 50
		`		if n == nil {`,                                   // 51: Ineligible (non-dominating branch guard via loop back-edge)
		`			return`,                                         // 52
		`		}`,                                               // 53
		`		register(n.Handle)`,                              // 54
		`	}`,                                                // 55
		`}`,                                                 // 56
		``,                                                  // 57
		`func F1LoopTailNonPanickingMap(m map[string]int, count int) {`, // 58
		`	for i := 0; i < count; i++ {`,                                 // 59
		`		if i > 0 {`,                                                  // 60
		`			m["k"] = 1`,                                                 // 61
		`		}`,                                                           // 62
		`		if m == nil {`,                                               // 63: Ineligible (non-dominating branch guard via loop back-edge)
		`			return`,                                                     // 64
		`		}`,                                                           // 65
		`		_ = len(m)`,                                                  // 66
		`	}`,                                                            // 67
		`}`,                                                             // 68
		``,                                                              // 69
		`func F1SwitchUncondReassignNeg(k int, s *S) string {`, // 70
		`	switch k {`,               // 71
		`	case 1:`,                  // 72
		`		if s == nil {`,           // 73: Ineligible (only used in non-panicking operation)
		`			return ""`,              // 74
		`		}`,                       // 75
		`		register(s.Handle)`,      // 76
		`		s = &S{Name: "default"}`, // 77
		`	default:`,                 // 78
		`		return ""`,               // 79
		`	}`,                        // 80
		`	return s.Name`,            // 81
		`}`,                         // 82
		``,                          // 83
		`func F1SwitchCondReguardThenUse(k int, flag bool, s *S) string {`, // 84
		`	switch k {`,      // 85
		`	case 1:`,         // 86
		`		if s == nil {`,  // 87: Eligible (enclosing continuation deref s.Name at line 98)
		`			return ""`,     // 88
		`		}`,              // 89
		`		if flag {`,      // 90
		`			if s != nil {`, // 91
		`				_ = s.Name`,   // 92
		`			}`,             // 93
		`		}`,              // 94
		`	default:`,        // 95
		`		return ""`,      // 96
		`	}`,               // 97
		`	return s.Name`,   // 98
		`}`,                // 99
		``,                 // 100
		// --- Finding 4: Per-suffix invalidation on struct-value copy links ---
		`func F4StructCopySiblingGuardEligible(cfg Config) string {`, // 101
		`	c2 := cfg`,           // 102
		`	c2.DB = &DB{}`,       // 103
		`	if c2.Log == nil {`,  // 104: Eligible & Detected (line 107 col 9: cfg.Log.Name)
		`		return ""`,          // 105
		`	}`,                   // 106
		`	return cfg.Log.Name`, // 107
		`}`,                    // 108
		``,                     // 109
		`func F4StructCopySiblingRedundant(cfg Config) string {`, // 110
		`	c2 := cfg`,           // 111
		`	c2.DB = &DB{}`,       // 112
		`	if c2.Log == nil {`,  // 113: Ineligible (subsequent dereference independently nil-guarded)
		`		return ""`,          // 114
		`	}`,                   // 115
		`	if cfg.Log == nil {`, // 116: Ineligible (already guarded by dominating nil check)
		`		return ""`,          // 117
		`	}`,                   // 118
		`	return cfg.Log.Name`, // 119
		`}`,                    // 120
		``,                     // 121
		`func F4StructCopyDivergedFieldNeg(cfg Config) string {`, // 122
		`	c2 := cfg`,          // 123
		`	c2.DB = &DB{}`,      // 124
		`	if c2.DB == nil {`,  // 125: NOT linked to cfg.DB (no use of c2.DB -> neither Eligible nor Ineligible)
		`		return ""`,         // 126
		`	}`,                  // 127
		`	return cfg.DB.Host`, // 128
		`}`,                   // 129
		``,                    // 130
		`func F4StructCopyDivergedFieldBothEligible(cfg Config) string {`, // 131
		`	c2 := cfg`,          // 132
		`	c2.DB = loadDB()`,   // 133
		`	if c2.DB == nil {`,  // 134: Eligible & Detected (line 137 col 6: c2.DB.Host)
		`		return ""`,         // 135
		`	}`,                  // 136
		`	_ = c2.DB.Host`,     // 137
		`	if cfg.DB == nil {`, // 138: Eligible & Detected (line 141 col 9: cfg.DB.Host)
		`		return ""`,         // 139
		`	}`,                  // 140
		`	return cfg.DB.Host`, // 141
		`}`,                   // 142
		``,                    // 143
		`func F4StructCopyNestedAndJoin(cfg Config, flag bool) string {`, // 144
		`	o2 := cfg`,                // 145
		`	o2.Inner.DB = &DB{}`,      // 146
		`	if o2.Inner.Log == nil {`, // 147: Eligible & Detected (line 150 col 6: cfg.Inner.Log.Name)
		`		return ""`,               // 148
		`	}`,                        // 149
		`	_ = cfg.Inner.Log.Name`,   // 150
		`	c2 := cfg`,                // 151
		`	if flag {`,                // 152
		`		c2.DB = &DB{}`,           // 153
		`	} else {`,                 // 154
		`		c2.Log = &Logger{}`,      // 155
		`	}`,                        // 156
		`	if c2.Cache == nil {`,     // 157: Eligible & Detected (line 160 col 9: cfg.Cache.Key)
		`		return ""`,               // 158
		`	}`,                        // 159
		`	return cfg.Cache.Key`,     // 160
		`}`,                         // 161
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "enclosingdivoracle.go"), src)

	type oracleRule struct {
		guardLine int
		diagLine  int
		diagCol   int
		category  string
		message   string
	}
	rules := []oracleRule{
		{guardLine: 26, diagLine: 33, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
		{guardLine: 38, diagLine: 43, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
		{guardLine: 87, diagLine: 98, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
		{guardLine: 104, diagLine: 107, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.Log"`},
		{guardLine: 134, diagLine: 137, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "c2.DB"`},
		{guardLine: 138, diagLine: 141, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.DB"`},
		{guardLine: 147, diagLine: 150, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.Inner.Log"`},
		{guardLine: 157, diagLine: 160, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of pointer field "cfg.Cache"`},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "enclosing_div_handwritten_oracle",
			Doc:  "independent hand-written oracle for enclosing-block uses and per-suffix struct divergence",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						ifStmt, ok := n.(*ast.IfStmt)
						if !ok {
							return true
						}
						if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
							mutatedLines[tf.Line(ifStmt.Pos())] = true
						}
						return true
					})
					for _, r := range rules {
						if mutatedLines[r.guardLine] {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
								Category: r.category,
								Message:  r.message,
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(enclosingdivoracle): %v", err)
	}

	wantEligibleLines := []int{26, 38, 87, 104, 134, 138, 147, 157}
	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("enclosingdivoracle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
		rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("enclosingdivoracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		51:  "non-dominating branch guard: sibling path reaches use unguarded",
		63:  "non-dominating branch guard: sibling path reaches use unguarded",
		73:  "reassigned to address-of expression (&...) before dereference",
		113: "subsequent dereference independently nil-guarded",
		116: "already guarded by dominating nil check",
		125: ineligibleNoSubsequentUse,
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("enclosingdivoracle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("enclosingdivoracle Ineligible line %d reason = %q, want %q", line, got, wantReason)
		}
	}

	if rep.Unsupported != 0 {
		t.Fatalf("enclosingdivoracle Unsupported = %d, want 0; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestEnclosingUseAndDivergenceAlgebraEdgeCases(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/divergenceedges\n\ngo 1.24\n")

	src := strings.Join([]string{
		`package divergenceedges`,
		``,
		`type S struct{ Name string }`,
		`func (s *S) Handle() {}`,
		`type DB struct{ Host string }`,
		`type Logger struct{ Name string }`,
		`type Profile struct{ Bio string }`,
		`type User struct{ Profile *Profile }`,
		`type Config struct {`,
		`	DB   *DB`,
		`	Log  *Logger`,
		`	User *User`,
		`	Arr  [2]*DB`,
		`}`,
		``,
		`func register(func()) {}`,
		`func loadDB() *DB     { return nil }`,
		`func nextIdx() int    { return 0 }`,
		``,
		// 1. Escaping break (unlabeled & labeled) and continue (unlabeled & labeled) after non-panicking use
		`func EscapingSwitchBreak(k int, flag bool, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // M:switch-break-unsup`,
		`			return ""`,
		`		}`,
		`		if flag {`,
		`			register(s.Handle)`,
		`			break`,
		`		}`,
		`		return ""`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func EscapingLabeledSwitchBreak(k int, s *S) string {`,
		`outerSwitch:`,
		`	switch k {`,
		`	case 1:`,
		`		for i := 0; i < 1; i++ {`,
		`			if s == nil { // M:labeled-break-unsup`,
		`				return ""`,
		`			}`,
		`			register(s.Handle)`,
		`			break outerSwitch`,
		`		}`,
		`		return ""`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func EscapingContinueAndLabeledContinue(flag bool, n1, n2 *S, count int) string {`,
		`	for i := 0; i < count; i++ {`,
		`		if i > 0 {`,
		`			_ = n1.Name`,
		`		}`,
		`		if flag {`,
		`			if n1 == nil { // M:continue-unsup`,
		`				return ""`,
		`			}`,
		`			register(n1.Handle)`,
		`			continue`,
		`		}`,
		`		return ""`,
		`	}`,
		`outerLoop:`,
		`	for i := 0; i < count; i++ {`,
		`		if i > 0 {`,
		`			_ = n2.Name`,
		`		}`,
		`		for j := 0; j < 1; j++ {`,
		`			if n2 == nil { // M:labeled-continue-unsup`,
		`				return ""`,
		`			}`,
		`			register(n2.Handle)`,
		`			continue outerLoop`,
		`		}`,
		`		return ""`,
		`	}`,
		`	return ""`,
		`}`,
		``,
		// 2. Conditional reassign vs branch-wise unconditional reassign, unconditional return, and pre-guard non-nil
		`func CondReassignThenEnclosingUse(k int, flag bool, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // M:cond-reassign-unsup`,
		`			return ""`,
		`		}`,
		`		if flag {`,
		`			s = &S{Name: "a"}`,
		`			_ = s.Name`,
		`		}`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func BranchUncondReassignNeg(k int, flag bool, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // M:branch-uncond-reassign-inelig`,
		`			return ""`,
		`		}`,
		`		if flag {`,
		`			s = &S{Name: "a"}`,
		`		} else {`,
		`			s = &S{Name: "b"}`,
		`		}`,
		`		register(s.Handle)`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func UncondReturnNeg(k int, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // M:uncond-return-inelig`,
		`			return ""`,
		`		}`,
		`		register(s.Handle)`,
		`		return ""`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		`func PreGuardNonNilNeg() string {`,
		`	known := &S{Name: "ok"}`,
		`	{`,
		`		if known == nil { // M:preguard-nonnil-inelig`,
		`			return ""`,
		`		}`,
		`		register(known.Handle)`,
		`	}`,
		`	return known.Name`,
		`}`,
		``,
		// 3. Copy chains (c3 := c2), diverged pointer-field write isolation, closure & sync IIFE & array field divergence
		`func StructCopyChainDivergence(cfg Config) string {`,
		`	c2 := cfg`,
		`	c2.DB = loadDB()`,
		`	c3 := c2`,
		`	if c3.Log == nil { // M:chain-sibling-elig`,
		`		return ""`,
		`	}`,
		`	_ = cfg.Log.Name`,
		`	if c3.DB == nil { // M:chain-c3-db-elig`,
		`		return ""`,
		`	}`,
		`	_ = c2.DB.Host`,
		`	if cfg.DB == nil { // M:chain-cfg-db-elig`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		`func StructCopyDivergedPtrWriteIsolated(cfg Config) string {`,
		`	if cfg.User == nil {`,
		`		return ""`,
		`	}`,
		`	c4 := cfg`,
		`	c4.User = &User{}`,
		`	c4.User.Profile = &Profile{}`,
		`	if cfg.User.Profile == nil { // M:diverged-ptr-write-elig`,
		`		return ""`,
		`	}`,
		`	return cfg.User.Profile.Bio`,
		`}`,
		``,
		`func StructCopyClosureIIFEAndArrayDivergence(cfg1, cfg2, cfg3 Config) string {`,
		`	c5 := cfg1`,
		`	mut := func() { c5.DB = &DB{} }`,
		`	mut()`,
		`	if c5.Log == nil { // M:closure-sibling-elig`,
		`		return ""`,
		`	}`,
		`	_ = cfg1.Log.Name`,
		``,
		`	c6 := cfg2`,
		`	func() { c6.DB = &DB{} }()`,
		`	if c6.Log == nil { // M:iife-sibling-elig`,
		`		return ""`,
		`	}`,
		`	_ = cfg2.Log.Name`,
		``,
		`	c7 := cfg3`,
		`	c7.Arr[nextIdx()] = &DB{}`,
		`	if c7.Log == nil { // M:arr-sibling-elig`,
		`		return ""`,
		`	}`,
		`	return cfg3.Log.Name`,
		`}`,
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "edges3.go"), src)

	targets, inelig, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(edges3): %v", err)
	}
	eligLines := make(map[int]bool, len(targets))
	for _, tg := range targets {
		eligLines[tg.site.Line] = true
	}
	ineligByLine := make(map[int]string, len(inelig))
	for _, ig := range inelig {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	lines := strings.Split(src, "\n")
	lineOf := func(substr string) int {
		for i, l := range lines {
			if strings.Contains(l, substr) {
				return i + 1
			}
		}
		t.Fatalf("line containing %q not found", substr)
		return 0
	}

	for _, marker := range []string{
		"M:switch-break-unsup",
		"M:labeled-break-unsup",
		"M:cond-reassign-unsup",
	} {
		ln := lineOf(marker)
		if !eligLines[ln] {
			t.Errorf("line %d (%s) expected Eligible; inelig=%q unsupported=%v", ln, marker, ineligByLine[ln], unsupported)
		}
	}
	if len(unsupported) != 0 {
		t.Errorf("edges3 unsupported = %v, want empty", unsupported)
	}

	for _, tc := range []struct {
		marker string
		want   string
	}{
		{"M:continue-unsup", "non-dominating branch guard: sibling path reaches use unguarded"},
		{"M:labeled-continue-unsup", "non-dominating branch guard: sibling path reaches use unguarded"},
		{"M:branch-uncond-reassign-inelig", "reassigned before dereference"},
		{"M:uncond-return-inelig", "only used in non-panicking operation"},
		{"M:preguard-nonnil-inelig", "non-nil origin: address-of expression (&...)"},
	} {
		ln := lineOf(tc.marker)
		if got := ineligByLine[ln]; got != tc.want {
			t.Errorf("line %d (%s) Ineligible reason = %q, want %q", ln, tc.marker, got, tc.want)
		}
	}

	for _, marker := range []string{
		"M:chain-sibling-elig",
		"M:chain-c3-db-elig",
		"M:chain-cfg-db-elig",
		"M:diverged-ptr-write-elig",
		"M:closure-sibling-elig",
		"M:iife-sibling-elig",
		"M:arr-sibling-elig",
	} {
		ln := lineOf(marker)
		if !eligLines[ln] {
			t.Errorf("line %d (%s) expected Eligible; inelig=%q", ln, marker, ineligByLine[ln])
		}
	}

	// Direct algebra unit tests for diverged suffix normalization, joins, and bridged merges.
	pkg := types.NewPackage("example.com/divalg", "divalg")
	intT := types.Typ[types.Int]
	ptrIntT := types.NewPointer(intT)
	innerSt := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, pkg, "DB", ptrIntT, false),
		types.NewField(token.NoPos, pkg, "Log", ptrIntT, false),
	}, nil)
	outerSt := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, pkg, "Inner", innerSt, false),
		types.NewField(token.NoPos, pkg, "Cache", ptrIntT, false),
	}, nil)
	segInner := pathSeg{kind: segField, field: outerSt.Field(0)}
	segCache := pathSeg{kind: segField, field: outerSt.Field(1)}
	segDB := pathSeg{kind: segField, field: innerSt.Field(0)}
	segLog := pathSeg{kind: segField, field: innerSt.Field(1)}

	// Prefix subsumption & deduplication in addDivergedSuffix.
	d := addDivergedSuffix(nil, []pathSeg{segInner, segDB})
	d = addDivergedSuffix(d, []pathSeg{segInner, segDB})
	if len(d) != 1 {
		t.Fatalf("duplicate suffix len = %d, want 1", len(d))
	}
	d = addDivergedSuffix(d, []pathSeg{segInner})
	if len(d) != 1 || len(d[0]) != 1 || !d[0][0].equal(segInner) {
		t.Fatalf("shorter prefix should subsume longer suffix, got %+v", d)
	}
	d = addDivergedSuffix(d, []pathSeg{segInner, segLog})
	if len(d) != 1 {
		t.Fatalf("already-covered longer suffix should be skipped, got %+v", d)
	}
	d = unionDivergedSuffixes(d, [][]pathSeg{{segCache}})
	if len(d) != 2 {
		t.Fatalf("unionDivergedSuffixes len = %d, want 2", len(d))
	}

	// intersectEqPartitions unions diverged suffixes on surviving pairs.
	pt := newPathTable()
	v1 := types.NewVar(token.NoPos, pkg, "c1", outerSt)
	v2 := types.NewVar(token.NoPos, pkg, "c2", outerSt)
	v3 := types.NewVar(token.NoPos, pkg, "c3", outerSt)
	id1, id2, id3 := pt.bareVar(v1), pt.bareVar(v2), pt.bareVar(v3)
	var eqA, eqB eqPartition
	linkEqPartitionGroup(&eqA, []pathID{id1, id2})
	eqA.divergeSuffix(id1, []pathSeg{segInner, segDB})
	linkEqPartitionGroup(&eqB, []pathID{id1, id2})
	eqB.divergeSuffix(id2, []pathSeg{segInner, segLog})
	joined := intersectEqPartitions(eqA, eqB)
	if !suffixOverlapsDiverged(joined.divergedSuffixes(id1, id2), []pathSeg{segInner, segDB}) ||
		!suffixOverlapsDiverged(joined.divergedSuffixes(id1, id2), []pathSeg{segInner, segLog}) ||
		suffixOverlapsDiverged(joined.divergedSuffixes(id1, id2), []pathSeg{segCache}) {
		t.Fatalf("intersectEqPartitions unexpected diverged suffixes: %+v", joined.divergedSuffixes(id1, id2))
	}

	// mergeEqPartitionIntoFacts bridges existing facts class {id2, id3} with saved {id1, id2} carrying divergence.
	facts := make(map[pathID]ptrFacts)
	linkEqGroup(facts, []pathID{id2, id3})
	mergeEqPartitionIntoFacts(facts, eqA)
	gp1DB := bareVarPath(v1).appendField(outerSt.Field(0)).appendField(innerSt.Field(0))
	gp1Cache := bareVarPath(v1).appendField(outerSt.Field(1))
	if exp := expandFactsEqPathsWithPrefixes(pt, facts, pt.intern(gp1DB)); len(exp) != 1 {
		t.Fatalf("bridged merge diverged c1.Inner.DB expanded to %v, want len 1", exp)
	}
	if exp := expandFactsEqPathsWithPrefixes(pt, facts, pt.intern(gp1Cache)); len(exp) != 3 {
		t.Fatalf("bridged merge sibling c1.Cache expanded to %v, want len 3", exp)
	}
}

// TestIndependentOracleClosureInheritanceConversionsAndBreaks is an independent
// hand-written oracle test (sharing zero helpers with guard_deletion.go,
// guard_eligibility.go, or guard_paths.go) covering:
//   - [R-CLOSURE] / F2-20 / F2-22 closure model (IIFE full inline
//     inheritance + kept eqAliases, non-IIFE inheritable bare-local eqAliases,
//     compound/non-inheritable pair drops, and direct FuncLit param seeding for
//     IIFE / go / defer).
//   - classifyUnsupportedGuard routing break edges through
//     classifyEscapingBreakGuardUse even with zero intervening uses.
//   - Transparent non-unsafe pointer conversions ((*U)(p), SPtr(p)),
//     non-transparent unsafe.Pointer conversions, and slice-to-array-pointer
//     conversions ((*[N]T)(s) with N>0 vs N==0 vs nil).
//   - cond() unequal-edge knownNil transfer (F1-01) and strict
//     predeclared true/false literal-only constant folding.
func TestIndependentOracleClosureInheritanceConversionsAndBreaks(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureconvoracle\n\ngo 1.24\n")

	srcLines := []string{
		`package closureconvoracle`,
		``,
		`import "unsafe"`,
		``,
		`type User struct {`,
		`	X    int`,
		`	Name string`,
		`}`,
		`type UserAlias struct {`,
		`	X    int`,
		`	Name string`,
		`}`,
		`type UserPtr *User`,
		`type DB struct{ Host string }`,
		`type Req struct{ User *User }`,
		`type Config struct{ DB *DB }`,
		``,
		`func loadUser() *User            { return nil }`,
		`func openUser() (*User, error)   { return nil, nil }`,
		`func sinkAny(any)                {}`,
		``,
		// --- Finding 1a: IIFE & non-IIFE bare-local eqAliases ---
		`func F1IIFESoleEqGuardEligible(p *User) {`,
		`	q := p`,
		`	func() {`,
		`		if q == nil { // G:iife-sole-eq`,
		`			return`,
		`		}`,
		`		_ = p.X // D:iife-sole-eq`,
		`	}()`,
		`}`,
		``,
		`func F1IIFERedundantEqGuardIneligible(p *User) {`,
		`	q := p`,
		`	func() {`,
		`		if q == nil { // I:iife-eq-first`,
		`			return`,
		`		}`,
		`		if p == nil { // I:iife-eq-second`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}()`,
		`}`,
		``,
		`func F1GoSoleBareLocalEqEligible(p *User) {`,
		`	q := p`,
		`	go func() {`,
		`		if q == nil { // G:go-sole-eq`,
		`			return`,
		`		}`,
		`		_ = p.X // D:go-sole-eq`,
		`	}()`,
		`}`,
		``,
		`func F1GoCompoundEqDroppedEligible(req *Req) {`,
		`	if req == nil { // G:go-compound-outer-req`,
		`		return`,
		`	}`,
		`	u := req.User // D:go-compound-outer-req`,
		`	go func() {`,
		`		if u == nil {`,
		`			return`,
		`		}`,
		`		if req.User == nil { // G:go-compound-eq-dropped`,
		`			return`,
		`		}`,
		`		_ = req.User.Name // D:go-compound-eq-dropped`,
		`	}()`,
		`}`,
		``,
		`func F1GoNonInheritableBareEqDroppedEligible(p *User) {`,
		`	q := p`,
		`	go func() {`,
		`		if q == nil {`,
		`			return`,
		`		}`,
		`		if p == nil { // G:go-noninheritable-eq-dropped`,
		`			return`,
		`		}`,
		`		_ = p.X // D:go-noninheritable-eq-dropped`,
		`	}()`,
		`	p = nil`,
		`}`,
		``,
		// --- Finding 1b: Direct IIFE full inline inheritance ---
		`func F1IIFECompoundAndMapAndErrInheritance(req *Req, m map[string]*User, k string) {`,
		`	if req == nil { // G:iife-req-outer`,
		`		return`,
		`	}`,
		`	if req.User == nil { // I:iife-req-user-outer`,
		`		return`,
		`	}`,
		`	func() {`,
		`		if req.User == nil { // I:iife-req-user-inner`,
		`			return`,
		`		}`,
		`		_ = req.User.Name`,
		`	}()`,
		`	cfg := &Config{DB: &DB{Host: "localhost"}}`,
		`	func() {`,
		`		if cfg.DB == nil { // I:iife-cfg-db-inner`,
		`			return`,
		`		}`,
		`		_ = cfg.DB.Host`,
		`	}()`,
		`	if m[k] != nil {`,
		`		func() {`,
		`			if m[k] == nil { // I:iife-map-lookup-inner`,
		`				return`,
		`			}`,
		`			_ = m[k].X`,
		`		}()`,
		`	}`,
		`	res, err := openUser()`,
		`	func() {`,
		`		if err != nil {`,
		`			return`,
		`		}`,
		`		if res == nil { // I:iife-err-link-inner`,
		`			return`,
		`		}`,
		`		_ = res.X`,
		`	}()`,
		`}`,
		``,
		`func F1IIFEOuterCompoundGuardEligible(req *Req) {`,
		`	if req == nil { // G:iife-outer-req`,
		`		return`,
		`	}`,
		`	if req.User == nil { // G:iife-outer-req-user`,
		`		return`,
		`	}`,
		`	func() {`,
		`		_ = req.User.Name // D:iife-outer-req-user`,
		`	}()`,
		`}`,
		``,
		// --- Finding 1c: Direct FuncLit parameter seeding (IIFE, go, defer) ---
		`func F1GoParamSeedOuterEligible(p *User) {`,
		`	if p == nil { // G:go-param-outer`,
		`		return`,
		`	}`,
		`	go func(q *User) {`,
		`		_ = q.X // D:go-param-outer`,
		`	}(p)`,
		`	p = nil`,
		`}`,
		``,
		`func F1GoParamSeedRedundantInnerIneligible(p *User) {`,
		`	if p == nil { // I:go-param-red-outer`,
		`		return`,
		`	}`,
		`	go func(q *User) {`,
		`		if q == nil { // I:go-param-red-inner`,
		`			return`,
		`		}`,
		`		_ = q.X`,
		`	}(p)`,
		`	p = nil`,
		`}`,
		``,
		`func F1DeferParamSeedOuterEligible(p *User) {`,
		`	if p == nil { // G:defer-param-outer`,
		`		return`,
		`	}`,
		`	defer func(q *User) {`,
		`		_ = q.X // D:defer-param-outer`,
		`	}(p)`,
		`	p = nil`,
		`}`,
		``,
		`func F1DeferParamSeedRedundantInnerIneligible(p *User) {`,
		`	if p == nil { // I:defer-param-red-outer`,
		`		return`,
		`	}`,
		`	defer func(q *User) {`,
		`		if q == nil { // I:defer-param-red-inner`,
		`			return`,
		`		}`,
		`		_ = q.X`,
		`	}(p)`,
		`	p = nil`,
		`}`,
		``,
		`func F1GoCompoundParamSeedEligible(req *Req) {`,
		`	if req == nil { // G:go-comp-param-req`,
		`		return`,
		`	}`,
		`	if req.User == nil { // G:go-comp-param-user`,
		`		return`,
		`	}`,
		`	go func(u *User) {`,
		`		_ = u.Name // D:go-comp-param-user`,
		`	}(req.User)`,
		`}`,
		``,
		`func F1GoCompoundParamSeedRedundantIneligible(req *Req) {`,
		`	if req == nil { // G:go-comp-red-req`,
		`		return`,
		`	}`,
		`	if req.User == nil { // I:go-comp-red-outer`,
		`		return`,
		`	}`,
		`	go func(u *User) {`,
		`		if u == nil { // I:go-comp-red-inner`,
		`			return`,
		`		}`,
		`		_ = u.Name`,
		`	}(req.User)`,
		`}`,
		``,
		`func F1IIFEParamSeedWriteBackIneligible() {`,
		`	req := &Req{User: loadUser()}`,
		`	func(r *Req) {`,
		`		r.User = &User{Name: "ok"}`,
		`	}(req)`,
		`	if req.User == nil { // I:iife-param-writeback`,
		`		return`,
		`	}`,
		`	_ = req.User.Name`,
		`}`,
		``,
		`func F1GoParamLinkedToInheritableArgEligible(p *User) {`,
		`	go func(q *User) {`,
		`		if q == nil { // G:go-param-eq-arg`,
		`			return`,
		`		}`,
		`		_ = p.X // D:go-param-eq-arg`,
		`	}(p)`,
		`}`,
		``,
		// --- Finding 2: Enclosing break edges with NO intervening use ---
		`func F2ForBreakNoInterveningUse(p *User) int {`,
		`	for {`,
		`		if p == nil { // G:for-break-after`,
		`			return 0`,
		`		}`,
		`		break`,
		`	}`,
		`	return p.X // D:for-break-after`,
		`}`,
		``,
		`func F2SwitchBreakNoInterveningUse(p *User, k int) int {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // G:switch-break-after`,
		`			return 0`,
		`		}`,
		`		break`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X // D:switch-break-after`,
		`}`,
		``,
		`func F2LabeledNestedBreakNoInterveningUse(p *User) int {`,
		`outer:`,
		`	for {`,
		`		for {`,
		`			if p == nil { // G:labeled-break-after`,
		`				return 0`,
		`			}`,
		`			break outer`,
		`		}`,
		`	}`,
		`	return p.X // D:labeled-break-after`,
		`}`,
		``,
		`func F2NestedLoopBreakBackEdgeNoInterveningUse(p *User, c bool) int {`,
		`	for c {`,
		`		if c {`,
		`			_ = p.X`,
		`		}`,
		`		for {`,
		`			if p == nil { // I:nested-break-backedge`,
		`				return 0`,
		`			}`,
		`			break`,
		`		}`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		`func F2SelectBreakNoInterveningUse(p *User, ch <-chan struct{}) int {`,
		`	select {`,
		`	case <-ch:`,
		`		if p == nil { // G:select-break-after`,
		`			return 0`,
		`		}`,
		`		break`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X // D:select-break-after`,
		`}`,
		``,
		// --- Finding 3: Pointer conversions & slice-to-array-pointer conversions ---
		`func F3PtrConvTransparentRedundantIneligible(p *User) {`,
		`	if p == nil { // I:ptrconv-outer`,
		`		return`,
		`	}`,
		`	q := (*UserAlias)(p)`,
		`	if q == nil { // I:ptrconv-inner`,
		`		return`,
		`	}`,
		`	_ = q.X`,
		`}`,
		``,
		`func F3NamedPtrConvTransparentRedundantIneligible(p *User) {`,
		`	if p == nil { // I:named-ptrconv-outer`,
		`		return`,
		`	}`,
		`	q := UserPtr(p)`,
		`	if q == nil { // I:named-ptrconv-inner`,
		`		return`,
		`	}`,
		`	_ = q.X`,
		`}`,
		``,
		`func F3PtrConvReverseAliasEligible(p *User) {`,
		`	q := (*UserAlias)(p)`,
		`	if q == nil { // G:ptrconv-rev-alias`,
		`		return`,
		`	}`,
		`	_ = p.X // D:ptrconv-rev-alias`,
		`}`,
		``,
		`func F3PtrConvForwardAliasEligible(p *User) {`,
		`	if p == nil { // G:ptrconv-fwd-alias`,
		`		return`,
		`	}`,
		`	q := (*UserAlias)(p)`,
		`	_ = q.X // D:ptrconv-fwd-alias`,
		`}`,
		``,
		`func F3PtrConvAddrOfOriginIneligible() {`,
		`	q := (*UserAlias)(&User{X: 7})`,
		`	if q == nil { // I:ptrconv-addrof`,
		`		return`,
		`	}`,
		`	_ = q.X`,
		`}`,
		``,
		`func F3UnsafePtrConvNotTransparentEligible(p *User) {`,
		`	if p == nil { // U:unsafe-outer-untracked`,
		`		return`,
		`	}`,
		`	q := (*UserAlias)(unsafe.Pointer(p))`,
		`	if q == nil { // G:unsafe-ptrconv-inner`,
		`		return`,
		`	}`,
		`	_ = q.X // D:unsafe-ptrconv-inner`,
		`}`,
		``,
		`func F3SliceToArrayPtrConversions(s []byte) {`,
		`	a4 := (*[4]byte)(s)`,
		`	if a4 == nil { // I:slice-arr4`,
		`		return`,
		`	}`,
		`	_ = a4[0]`,
		`	a0 := (*[0]byte)(s)`,
		`	if a0 == nil { // G:slice-arr0`,
		`		return`,
		`	}`,
		`	_ = *a0 // D:slice-arr0`,
		`	aNil := (*[4]byte)(nil)`,
		`	if aNil == nil { // G:slice-arrnil`,
		`		return`,
		`	}`,
		`	_ = aNil[0] // D:slice-arrnil`,
		`}`,
		``,
		// --- Finding 5: cond() unequal-edge knownNil transfer & literal-only bool consts ---
		`func F5UnequalKnownNilAndChainIneligible(p, q *User) {`,
		`	if q == nil && p != q {`,
		`		if p == nil { // I:unequal-and-chain`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`}`,
		``,
		`func F5UnequalKnownNilOrExitIneligible(p, q *User) {`,
		`	if q != nil || p == q {`,
		`		return`,
		`	}`,
		`	if p == nil { // I:unequal-or-exit`,
		`		return`,
		`	}`,
		`	_ = p.X`,
		`}`,
		``,
		`func F5UnequalKnownNilPriorBranchAndEqIneligible(p, q *User) {`,
		`	r := p`,
		`	if q == nil {`,
		`		if p != q {`,
		`			if r == nil { // I:unequal-prior-eq`,
		`				return`,
		`			}`,
		`			_ = r.X`,
		`		}`,
		`	}`,
		`}`,
		``,
		`func F5UnequalKnownNilZeroVarIneligible(p *User) {`,
		`	var q *User`,
		`	if p != q {`,
		`		if p == nil { // I:unequal-zero-var`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`}`,
		``,
		`func F5UnequalMergedKnownNilNegEligible(p, q *User, c bool) {`,
		`	if c {`,
		`		if q != nil {`,
		`			return`,
		`		}`,
		`	}`,
		`	if p != q {`,
		`		if p == nil { // G:unequal-merged-neg`,
		`			return`,
		`		}`,
		`		_ = p.X // D:unequal-merged-neg`,
		`	}`,
		`}`,
		``,
		`func F5NamedBoolConstNotFoldedEligible(p *User) {`,
		`	const debug = false`,
		`	if debug {`,
		`		return`,
		`	}`,
		`	if p == nil { // G:named-const-debug`,
		`		return`,
		`	}`,
		`	_ = p.X // D:named-const-debug`,
		`}`,
		``,
		`func F5NamedBoolConstForTrueNotFoldedEligible(p *User) {`,
		`	const enabled = true`,
		`	for enabled {`,
		`		p = &User{X: 1}`,
		`		break`,
		`	}`,
		`	if p == nil { // G:named-const-for`,
		`		return`,
		`	}`,
		`	_ = p.X // D:named-const-for`,
		`}`,
		``,
		`func F5NamedBoolConstLinkCompareNotFoldedEligible(p *User) {`,
		`	const enabled = true`,
		`	valid := p != nil`,
		`	if valid == enabled {`,
		`		if p == nil { // G:named-const-link`,
		`			return`,
		`		}`,
		`		_ = p.X // D:named-const-link`,
		`	}`,
		`}`,
		``,
		`func F5PredeclaredBoolLiteralFoldedIneligible(p *User) {`,
		`	valid := p != nil`,
		`	if valid == !false {`,
		`		if p == nil { // I:predeclared-lit-link`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`}`,
		``,
		`func init() { sinkAny(loadUser) }`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "closureconvoracle.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}
	colOf := func(line int, tokenStr string) int {
		idx := strings.Index(srcLines[line-1], tokenStr)
		if idx < 0 {
			t.Fatalf("token %q not found on line %d (%q)", tokenStr, line, srcLines[line-1])
		}
		return idx + 1
	}

	type oracleRule struct {
		guardMarker string
		diagMarker  string
		diagToken   string
		category    string
		message     string
	}
	ruleSpecs := []oracleRule{
		// Finding 1a:
		{"G:iife-sole-eq", "D:iife-sole-eq", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:go-sole-eq", "D:go-sole-eq", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:go-compound-outer-req", "D:go-compound-outer-req", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:go-compound-eq-dropped", "D:go-compound-eq-dropped", "req.User.Name", nilguard.CategoryUnguardedPath, `unguarded use of path "req.User"`},
		{"G:go-noninheritable-eq-dropped", "D:go-noninheritable-eq-dropped", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		// Finding 1b:
		{"G:iife-req-outer", "I:iife-req-user-outer", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:iife-outer-req", "G:iife-outer-req-user", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:iife-outer-req-user", "D:iife-outer-req-user", "req.User.Name", nilguard.CategoryUnguardedPath, `unguarded use of path "req.User"`},
		// Finding 1c:
		{"G:go-param-outer", "D:go-param-outer", "q.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "q"`},
		{"G:defer-param-outer", "D:defer-param-outer", "q.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "q"`},
		{"G:go-comp-param-req", "G:go-comp-param-user", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:go-comp-param-user", "D:go-comp-param-user", "u.Name", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "u"`},
		{"G:go-comp-red-req", "I:go-comp-red-outer", "req.User", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "req"`},
		{"G:go-param-eq-arg", "D:go-param-eq-arg", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		// Finding 2 (enclosing breaks into continuation):
		{"G:for-break-after", "D:for-break-after", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:switch-break-after", "D:switch-break-after", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:labeled-break-after", "D:labeled-break-after", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:select-break-after", "D:select-break-after", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		// Finding 3:
		{"G:ptrconv-rev-alias", "D:ptrconv-rev-alias", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:ptrconv-fwd-alias", "D:ptrconv-fwd-alias", "q.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "q"`},
		{"G:unsafe-ptrconv-inner", "D:unsafe-ptrconv-inner", "q.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "q"`},
		{"G:slice-arr0", "D:slice-arr0", "*a0", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "a0"`},
		{"G:slice-arrnil", "D:slice-arrnil", "aNil[0]", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "aNil"`},
		// Finding 5:
		{"G:unequal-merged-neg", "D:unequal-merged-neg", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:named-const-debug", "D:named-const-debug", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:named-const-for", "D:named-const-for", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
		{"G:named-const-link", "D:named-const-link", "p.X", nilguard.CategoryUnguardedPointer, `unguarded use of pointer "p"`},
	}

	type resolvedRule struct {
		guardLine int
		diagLine  int
		diagCol   int
		category  string
		message   string
	}
	rules := make([]resolvedRule, 0, len(ruleSpecs))
	wantEligibleLines := make([]int, 0, len(ruleSpecs))
	for _, spec := range ruleSpecs {
		gl := lineOf(spec.guardMarker)
		dl := lineOf(spec.diagMarker)
		dc := colOf(dl, spec.diagToken)
		rules = append(rules, resolvedRule{
			guardLine: gl,
			diagLine:  dl,
			diagCol:   dc,
			category:  spec.category,
			message:   spec.message,
		})
		wantEligibleLines = append(wantEligibleLines, gl)
	}
	slices.Sort(wantEligibleLines)

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "closure_conv_handwritten_oracle",
			Doc:  "independent hand-written policy oracle for closure inheritance, pointer conversions, break routing, and unequal-edge transfer",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						ifStmt, ok := n.(*ast.IfStmt)
						if !ok {
							return true
						}
						if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
							mutatedLines[tf.Line(ifStmt.Pos())] = true
						}
						return true
					})
					for _, r := range rules {
						if mutatedLines[r.guardLine] {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
								Category: r.category,
								Message:  r.message,
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(closureconvoracle): %v", err)
	}

	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("closureconvoracle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
		rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("closureconvoracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:iife-eq-first"):         "subsequent dereference independently nil-guarded",
		lineOf("I:iife-eq-second"):        "already guarded by dominating nil check",
		61:                                ineligibleNoSubsequentUse,
		74:                                ineligibleNoSubsequentUse,
		lineOf("I:iife-req-user-outer"):   "subsequent dereference independently nil-guarded",
		lineOf("I:iife-req-user-inner"):   "inherited non-nil from enclosing scope",
		lineOf("I:iife-cfg-db-inner"):     "inherited non-nil from enclosing scope",
		lineOf("I:iife-map-lookup-inner"): "inherited non-nil from enclosing scope",
		lineOf("I:iife-err-link-inner"):   "pointer from error-checked (T, error) call",
		lineOf("I:go-param-red-outer"):    "subsequent dereference independently nil-guarded",
		lineOf("I:go-param-red-inner"):    "already guarded by dominating nil check",
		lineOf("I:defer-param-red-outer"): "subsequent dereference independently nil-guarded",
		lineOf("I:defer-param-red-inner"): "already guarded by dominating nil check",
		lineOf("I:go-comp-red-outer"):     "subsequent dereference independently nil-guarded",
		lineOf("I:go-comp-red-inner"):     "already guarded by dominating nil check",
		lineOf("I:iife-param-writeback"):  "non-nil origin: address-of expression (&...)",
		lineOf("I:nested-break-backedge"): "non-dominating branch guard: sibling path reaches use unguarded",
		lineOf("I:ptrconv-outer"):         "subsequent dereference independently nil-guarded",
		lineOf("I:ptrconv-inner"):         "already guarded by dominating nil check",
		lineOf("I:named-ptrconv-outer"):   "subsequent dereference independently nil-guarded",
		lineOf("I:named-ptrconv-inner"):   "already guarded by dominating nil check",
		lineOf("I:ptrconv-addrof"):        "non-nil origin: address-of expression (&...)",
		lineOf("I:slice-arr4"):            "non-nil origin: slice-to-array-pointer conversion",
		lineOf("I:unequal-and-chain"):     "already guarded by dominating nil check",
		lineOf("I:unequal-or-exit"):       "already guarded by dominating nil check",
		lineOf("I:unequal-prior-eq"):      "already guarded by dominating nil check",
		lineOf("I:unequal-zero-var"):      "already guarded by dominating nil check",
		lineOf("I:predeclared-lit-link"):  "already guarded by dominating nil check",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("closureconvoracle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("closureconvoracle Ineligible line %d (%q) reason = %q, want %q", line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}

	wantUnsupported := map[string]int{
		"untracked-subsequent-use": 1, // U:unsafe-outer-untracked
	}
	if rep.Unsupported != 1 {
		t.Fatalf("closureconvoracle Unsupported = %d, want 1; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
	}
	for reason, wantCount := range wantUnsupported {
		if got := rep.UnsupportedByReason[reason]; got != wantCount {
			t.Errorf("closureconvoracle UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
		}
	}
}

func TestClosureParamSeedingAndConversionEdgeCases(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/closureconvedges\n\ngo 1.24\n")

	srcLines := []string{
		`package closureconvedges`,
		``,
		`type User struct {`,
		`	X    int`,
		`	Name string`,
		`}`,
		`type Inner struct{ User *User }`,
		`type Req struct {`,
		`	User  *User`,
		`	Inner *Inner`,
		`}`,
		``,
		`func openUser() (*User, error) { return nil, nil }`,
		``,
		// 1. Bool guard links with unequal-edge knownNil + equal-pair chains (propagateUnequalPairsInBranchFacts)
		`func BoolLinkUnequalChains(p, q, r *User) {`,
		`	ok1 := q == nil && p != q`,
		`	if ok1 {`,
		`		if p == nil { // I:blink-unequal-1`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	ok2 := q == r && q == nil && p != r`,
		`	if ok2 {`,
		`		if p == nil { // I:blink-unequal-2`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	ok3 := r == q && q == nil && r != p`,
		`	if ok3 {`,
		`		if p == nil { // I:blink-unequal-3`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	q2 := q`,
		`	if q2 == nil {`,
		`		if p != q {`,
		`			if p == nil { // I:knownnil-eq-alias`,
		`				return`,
		`			}`,
		`			_ = p.X`,
		`		}`,
		`	}`,
		`}`,
		``,
		// 2. Predeclared bool literal compound folding & shadowed true/false
		`func PredeclaredBoolLiteralOpsAndShadowing(p *User, cond bool) {`,
		`	valid := p != nil`,
		`	if valid == (true && !false) {`,
		`		if p == nil { // I:lit-and`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	if valid == (false || true) {`,
		`		if p == nil { // I:lit-or`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	if valid == (true == true) {`,
		`		if p == nil { // I:lit-eq`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	if valid == (true != false) {`,
		`		if p == nil { // I:lit-neq`,
		`			return`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	true := cond`,
		`	if true {`,
		`		return`,
		`	}`,
		`	if p == nil { // E:shadowed-true`,
		`		return`,
		`	}`,
		`	_ = p.X`,
		`}`,
		``,
		// 3. Direct FuncLit parameter seeding: bool links, closures, composite lits, new(T), value structs, map lookups, variadic/blank
		`func DirectFuncLitParamSeedingVariants(p, q *User, cfg Req, m map[string]*User, k string) {`,
		`	valid := p != nil`,
		`	go func(ok bool) {`,
		`		if ok {`,
		`			if p == nil { // I:go-bool-param-inheritable`,
		`				return`,
		`			}`,
		`			_ = p.X`,
		`		}`,
		`	}(valid)`,
		`	validQ := q != nil`,
		`	go func(ok bool) {`,
		`		if ok {`,
		`			if q == nil { // E:go-bool-param-noninheritable`,
		`				return`,
		`			}`,
		`			_ = q.X`,
		`		}`,
		`	}(validQ)`,
		`	q = nil`,
		`	target := &User{X: 1}`,
		`	mut := func() { target = nil }`,
		`	func(fn func()) {`,
		`		fn()`,
		`	}(mut)`,
		`	if target == nil { // E:iife-closure-param`,
		`		return`,
		`	}`,
		`	_ = target.X`,
		`	func(r *Req) {`,
		`		if r.User == nil { // I:iife-complit-param`,
		`			return`,
		`		}`,
		`		_ = r.User.Name`,
		`	}(&Req{User: &User{Name: "a"}})`,
		`	func(r *Req) {`,
		`		if r.User == nil { // E:iife-new-param`,
		`			return`,
		`		}`,
		`		_ = r.User.Name`,
		`	}(new(Req))`,
		`	if cfg.User != nil {`,
		`		func(c Req) {`,
		`			if c.User == nil { // I:iife-valstruct-param`,
		`				return`,
		`			}`,
		`			_ = c.User.Name`,
		`		}(cfg)`,
		`	}`,
		`	if m[k] != nil {`,
		`		func(u *User) {`,
		`			if u == nil { // I:iife-maplookup-param`,
		`				return`,
		`			}`,
		`			_ = u.Name`,
		`		}(m[k])`,
		`	}`,
		`	func(_ *User, xs ...*User) {`,
		`		_ = len(xs)`,
		`	}(p, p)`,
		`}`,
		``,
		// 4. Post-guard collector: IIFE sub-path param binding, stopped-alias param use, and non-IIFE closure links
		`func PostGuardClosureParamAndLinks(req *Req, p, q *User, c bool) {`,
		`	if req == nil {`,
		`		return`,
		`	}`,
		`	if req.Inner == nil {`,
		`		return`,
		`	}`,
		`	if req.Inner.User == nil { // E:iife-deep-subpath-param`,
		`		return`,
		`	}`,
		`	func(r *Req) {`,
		`		_ = r.Inner.User.Name`,
		`	}(req)`,
		`	if req.User == nil { // I:iife-stopped-subpath-param`,
		`		return`,
		`	}`,
		`	req.User = &User{Name: "fresh"}`,
		`	func(r *Req) {`,
		`		_ = r.User.Name`,
		`	}(req)`,
		`	if p == nil { // I:go-knownnil-link-guarded`,
		`		return`,
		`	}`,
		`	var z *User`,
		`	z2 := z`,
		`	if c {`,
		`		z2 = &User{}`,
		`		_ = z2`,
		`	}`,
		`	validQ := q != nil`,
		`	res, err := openUser()`,
		`	go func() {`,
		`		if z == nil && p != z {`,
		`			_ = p.X`,
		`		}`,
		`		if validQ {`,
		`			_ = q.X`,
		`		}`,
		`		if err == nil {`,
		`			_ = res.X`,
		`		}`,
		`	}()`,
		`}`,
		``,
		// 5. Switch at end of function with fallthrough and zero trailing statements after switch
		`func SwitchEndFallthroughNoContinuation(p *User, k int) {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // U:switch-end-fallthrough`,
		`			return`,
		`		}`,
		`		fallthrough`,
		`	case 2:`,
		`		_ = p.X`,
		`	}`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "closureconvedges.go"), src)

	targets, inelig, unsup, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(closureconvedges): %v", err)
	}

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	eligLines := make(map[int]bool, len(targets))
	for _, tg := range targets {
		eligLines[tg.site.Line] = true
	}
	ineligByLine := make(map[int]string, len(inelig))
	for _, ig := range inelig {
		ineligByLine[ig.Site.Line] = ig.Reason
	}

	for _, marker := range []string{
		"E:shadowed-true",
		"E:go-bool-param-noninheritable",
		"E:iife-closure-param",
		"E:iife-new-param",
		"E:iife-deep-subpath-param",
	} {
		ln := lineOf(marker)
		if !eligLines[ln] {
			t.Errorf("line %d (%s) expected Eligible; inelig=%q", ln, marker, ineligByLine[ln])
		}
	}

	for _, marker := range []string{
		"I:blink-unequal-1",
		"I:blink-unequal-2",
		"I:blink-unequal-3",
		"I:knownnil-eq-alias",
		"I:lit-and",
		"I:lit-or",
		"I:lit-eq",
		"I:lit-neq",
		"I:go-bool-param-inheritable",
		"I:iife-complit-param",
		"I:iife-valstruct-param",
		"I:iife-maplookup-param",
		"I:iife-stopped-subpath-param",
		"I:go-knownnil-link-guarded",
	} {
		ln := lineOf(marker)
		if _, ok := ineligByLine[ln]; !ok {
			t.Errorf("line %d (%s) expected Ineligible; elig=%v", ln, marker, eligLines[ln])
		}
	}

	if got := ineligByLine[lineOf("U:switch-end-fallthrough")]; got != "non-dominating branch guard: sibling path reaches use unguarded" {
		t.Errorf("switch-end fallthrough reason = %q, want non-dominating branch guard", got)
	}
	if len(unsup) != 0 {
		t.Errorf("expected no unsupported guards for switch-end fallthrough, got %v", unsup)
	}
}

func TestCompositeLitAndRangePropagationOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/complitrange\n\ngo 1.24\n")

	srcLines := []string{
		`package complitrange`,
		``,
		`import "net/http"`,
		``,
		`type T struct{ X int }`,
		`type DB struct{ Host string }`,
		`type Config struct {`,
		`	DB    *DB`,
		`	Map   map[string]*T`,
		`	Items []*T`,
		`}`,
		``,
		`func getVal() *T             { return nil }`,
		`func getReq() *http.Request  { return nil }`,
		`func mutatePtr(p **T)        { *p = nil }`,
		`func getSlice() []*T         { return nil }`,
		``,
		// 1. Constant-key map literal elements (elided {}, &T{}, explicit nil, missing key, nested)
		`func MapCompositeLitElements() {`,
		`	m := map[string]*T{"a": {}, "b": &T{}, "c": nil}`,
		`	if m["a"] == nil { // I:map-elided`,
		`		return`,
		`	}`,
		`	_ = m["a"].X`,
		`	if m["b"] == nil { // I:map-addr`,
		`		return`,
		`	}`,
		`	_ = m["b"].X`,
		`	if m["c"] == nil { // E:map-explicit-nil`,
		`		return`,
		`	}`,
		`	_ = m["c"].X`,
		`	if m["missing"] == nil { // E:map-missing-key`,
		`		return`,
		`	}`,
		`	_ = m["missing"].X`,
		`	nm := map[string]map[string]*T{"outer": {"inner": {}}}`,
		`	if nm["outer"]["inner"] == nil { // I:map-nested-elided`,
		`		return`,
		`	}`,
		`	_ = nm["outer"]["inner"].X`,
		`	mc := map[string]*Config{"a": {DB: &DB{}}}`,
		`	if mc["a"].DB == nil { // I:map-elided-struct-field`,
		`		return`,
		`	}`,
		`	_ = mc["a"].DB.Host`,
		`	cfg := &Config{Map: map[string]*T{"a": {}}, Items: []*T{{}}}`,
		`	if cfg.Map["a"] == nil { // I:struct-field-map-elided`,
		`		return`,
		`	}`,
		`	_ = cfg.Map["a"].X`,
		`	if cfg.Items[0] == nil { // I:struct-field-slice-elided`,
		`		return`,
		`	}`,
		`	_ = cfg.Items[0].X`,
		`}`,
		``,
		// 2. Constant-index slice & array literals (elided {}, explicit nil, keyed gap, omitted array index, R-COPY)
		`func SliceAndArrayCompositeLitElements() {`,
		`	xs := []*T{{}, nil}`,
		`	if xs[0] == nil { // I:slice-elided-0`,
		`		return`,
		`	}`,
		`	_ = xs[0].X`,
		`	if xs[1] == nil { // E:slice-nil-1`,
		`		return`,
		`	}`,
		`	_ = xs[1].X`,
		`	arr := [2]*T{&T{}, nil}`,
		`	if arr[0] == nil { // I:array-addr-0`,
		`		return`,
		`	}`,
		`	_ = arr[0].X`,
		`	if arr[1] == nil { // E:array-nil-1`,
		`		return`,
		`	}`,
		`	_ = arr[1].X`,
		`	sparse := []*T{1: {}}`,
		`	if sparse[1] == nil { // I:slice-keyed-1`,
		`		return`,
		`	}`,
		`	_ = sparse[1].X`,
		`	if sparse[0] == nil { // E:slice-keyed-gap-0`,
		`		return`,
		`	}`,
		`	_ = sparse[0].X`,
		`	partialArr := [2]*T{&T{}}`,
		`	if partialArr[0] == nil { // I:array-partial-0`,
		`		return`,
		`	}`,
		`	_ = partialArr[0].X`,
		`	if partialArr[1] == nil { // E:array-omitted-1`,
		`		return`,
		`	}`,
		`	_ = partialArr[1].X`,
		`	p := &T{}`,
		`	copied := []*T{p, getVal()}`,
		`	if copied[0] == nil { // I:slice-copy-nonnil`,
		`		return`,
		`	}`,
		`	_ = copied[0].X`,
		`	if copied[1] == nil { // E:slice-unproven-1`,
		`		return`,
		`	}`,
		`	_ = copied[1].X`,
		`	var zeroReqArr [2]*http.Request`,
		`	if zeroReqArr[0] == nil { // E:zero-trusted-array`,
		`		return`,
		`	}`,
		`	_ = zeroReqArr[0].Method`,
		`}`,
		``,
		// 3. All-non-nil composite-literal ranges (inline + local + CFG join)
		`func AllNonNilCompositeLitRanges(cond bool) {`,
		`	for _, v := range []*T{{}, {}} {`,
		`		if v == nil { // I:inline-slice-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, v := range [2]*T{&T{}, {}} {`,
		`		if v == nil { // I:inline-array-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, v := range map[string]*T{"a": {}, "b": &T{}} {`,
		`		if v == nil { // I:inline-map-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xs := []*T{{}, &T{}}`,
		`	for _, v := range xs {`,
		`		if v == nil { // I:local-slice-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	keyedFull := []*T{1: {}, 0: {}}`,
		`	for _, v := range keyedFull {`,
		`		if v == nil { // I:local-keyed-full-slice-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	arr := [2]*T{{}, &T{}}`,
		`	for _, v := range &arr {`,
		`		if v == nil { // I:local-array-ptr-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	m := map[string]*T{"a": {}}`,
		`	for _, v := range m {`,
		`		if v == nil { // I:local-map-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	var joined []*T`,
		`	if cond {`,
		`		joined = []*T{{}}`,
		`	} else {`,
		`		joined = []*T{&T{}}`,
		`	}`,
		`	for _, v := range joined {`,
		`		if v == nil { // I:joined-both-allnonnil`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, r := range []*http.Request{{}, getReq()} {`,
		`		if r == nil { // I:inline-trusted-unproven-range`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`}`,
		``,
		// 4. Negative controls: explicit nil, omitted array index, keyed slice gap, unproven elem, mutations
		`func RangeNegativeControls(cond bool) {`,
		`	for _, v := range []*T{{}, nil} {`,
		`		if v == nil { // E:range-explicit-nil`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, r := range []*http.Request{{}, nil} {`,
		`		if r == nil { // E:range-trusted-explicit-nil`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`	for _, r := range [2]*http.Request{{}} {`,
		`		if r == nil { // E:range-trusted-omitted-array`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`	for _, v := range [2]*T{&T{}} {`,
		`		if v == nil { // E:range-omitted-array`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, v := range []*T{1: {}} {`,
		`		if v == nil { // E:range-keyed-slice-gap`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, v := range []*T{{}, getVal()} {`,
		`		if v == nil { // E:range-unproven-elem`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsMut := []*T{{}, &T{}}`,
		`	xsMut[0] = nil`,
		`	for _, v := range xsMut {`,
		`		if v == nil { // E:range-mutated-elem`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsApp := []*T{{}, &T{}}`,
		`	xsApp = append(xsApp, nil)`,
		`	for _, v := range xsApp {`,
		`		if v == nil { // E:range-appended`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsCopy := []*T{{}, &T{}}`,
		`	copy(xsCopy, getSlice())`,
		`	for _, v := range xsCopy {`,
		`		if v == nil { // E:range-copied`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsClear := []*T{{}, &T{}}`,
		`	clear(xsClear)`,
		`	for _, v := range xsClear {`,
		`		if v == nil { // E:range-cleared`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	mAlias := map[string]*T{"a": {}}`,
		`	mAlias2 := mAlias`,
		`	mAlias2["b"] = nil`,
		`	for _, v := range mAlias {`,
		`		if v == nil { // E:range-map-alias-mutated`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsAddr := []*T{{}, &T{}}`,
		`	mutatePtr(&xsAddr[0])`,
		`	for _, v := range xsAddr {`,
		`		if v == nil { // E:range-addr-elem-mutated`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsInLoop := []*T{{}, &T{}}`,
		`	for _, v := range xsInLoop {`,
		`		xsInLoop[0] = nil`,
		`		if v == nil { // E:range-mutated-in-loop`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	var joinedBad []*T`,
		`	if cond {`,
		`		joinedBad = []*T{{}}`,
		`	} else {`,
		`		joinedBad = []*T{nil}`,
		`	}`,
		`	for _, v := range joinedBad {`,
		`		if v == nil { // E:range-joined-one-nil`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`}`,
		``,
		// 5. Post-use collector & loop back-edge integration
		`func PostUseAndLoopBackEdgeCompositeLit(p *T, m map[string]*T, xs []*T) {`,
		`	if p == nil { // I:post-range-eq-guarded`,
		`		return`,
		`	}`,
		`	ys := []*T{{}, &T{}}`,
		`	for _, v := range ys {`,
		`		if p == v {`,
		`			_ = p.X`,
		`		}`,
		`	}`,
		`	if m["a"] == nil { // I:post-map-lit-reassign`,
		`		return`,
		`	}`,
		`	m = map[string]*T{"a": {}}`,
		`	_ = m["a"].X`,
		`	if xs[0] == nil { // I:post-slice-lit-reassign`,
		`		return`,
		`	}`,
		`	xs = []*T{{}}`,
		`	_ = xs[0].X`,
		`}`,
		``,
		`func PostRangeReassignDirect(p *T) {`,
		`	if p == nil { // I:post-range-reassign-direct`,
		`		return`,
		`	}`,
		`	for _, p = range []*T{{}, {}} {`,
		`		_ = p.X`,
		`	}`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "complit.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int // lines after guardMarker line
		target      string
		category    string
	}
	rules := []oracleRule{
		{"E:map-explicit-nil", 3, `m["c"]`, nilguard.CategoryUnguardedPath},
		{"E:map-missing-key", 3, `m["missing"]`, nilguard.CategoryUnguardedPath},
		{"E:slice-nil-1", 3, "xs[1]", nilguard.CategoryUnguardedPath},
		{"E:array-nil-1", 3, "arr[1]", nilguard.CategoryUnguardedPath},
		{"E:slice-keyed-gap-0", 3, "sparse[0]", nilguard.CategoryUnguardedPath},
		{"E:array-omitted-1", 3, "partialArr[1]", nilguard.CategoryUnguardedPath},
		{"E:slice-unproven-1", 3, "copied[1]", nilguard.CategoryUnguardedPath},
		{"E:zero-trusted-array", 3, "zeroReqArr[0]", nilguard.CategoryUnguardedPath},
		{"E:range-explicit-nil", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-trusted-explicit-nil", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:range-trusted-omitted-array", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:range-omitted-array", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-keyed-slice-gap", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-unproven-elem", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-mutated-elem", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-appended", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-copied", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-cleared", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-map-alias-mutated", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-addr-elem-mutated", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-mutated-in-loop", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-joined-one-nil", 3, "v", nilguard.CategoryUnguardedPointer},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "complit_range_oracle",
			Doc:  "independent hand-written policy oracle for composite-lit and range propagation",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: r.category,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(complit): %v", err)
	}

	wantEligibleLines := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligibleLines = append(wantEligibleLines, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligibleLines)

	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	slices.Sort(gotEligibleLines)
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("complit eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("complit report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	ineligByLine := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	wantIneligibleMarkers := []string{
		"I:map-elided",
		"I:map-addr",
		"I:map-nested-elided",
		"I:map-elided-struct-field",
		"I:struct-field-map-elided",
		"I:struct-field-slice-elided",
		"I:slice-elided-0",
		"I:array-addr-0",
		"I:slice-keyed-1",
		"I:array-partial-0",
		"I:slice-copy-nonnil",
		"I:inline-slice-range",
		"I:inline-array-range",
		"I:inline-map-range",
		"I:local-slice-range",
		"I:local-keyed-full-slice-range",
		"I:local-array-ptr-range",
		"I:local-map-range",
		"I:joined-both-allnonnil",
		"I:inline-trusted-unproven-range",
		"I:post-range-eq-guarded",
		"I:post-map-lit-reassign",
		"I:post-slice-lit-reassign",
		"I:post-range-reassign-direct",
	}
	if len(ineligByLine) != len(wantIneligibleMarkers) {
		t.Fatalf("complit Ineligible len = %d, want %d; got=%+v", len(ineligByLine), len(wantIneligibleMarkers), rep.IneligibleGuards)
	}
	for _, m := range wantIneligibleMarkers {
		ln := lineOf(m)
		if _, ok := ineligByLine[ln]; !ok {
			t.Errorf("line %d (%s) expected Ineligible, not found in %+v", ln, m, ineligByLine)
		}
	}
	if got := ineligByLine[lineOf("I:inline-trusted-unproven-range")]; got != "trusted type *net/http.Request" {
		t.Errorf("I:inline-trusted-unproven-range reason = %q, want trusted type *net/http.Request", got)
	}
	if rep.Unsupported != 0 {
		t.Errorf("complit Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestTrustedTypeNilEvidenceOverridesOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/trustedoverrides\n\ngo 1.24\n")

	srcLines := []string{
		`package trustedoverrides`,
		``,
		`import "net/http"`,
		``,
		`var pkgReqInitNil *http.Request = nil`,
		`var pkgReqAssignedNil *http.Request`,
		`var pkgReqClean *http.Request`,
		``,
		`func resetPkgReq() {`,
		`	pkgReqAssignedNil = nil`,
		`}`,
		``,
		`func loadReq() *http.Request { return nil }`,
		``,
		// 1. Post-use (b) nil check overrides trusted type (*http.Request and (*http.Request).URL)
		`func PostUseTrustedOverride(r *http.Request) {`,
		`	if r == nil { // E:post-use-req`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	if r == nil { // I:post-use-req-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func PostUseTrustedURLOverride(r *http.Request) {`,
		`	if r.URL == nil { // E:post-use-url`,
		`		return`,
		`	}`,
		`	_ = r.URL.Path`,
		`	if r.URL == nil { // I:post-use-url-second`,
		`		return`,
		`	}`,
		`	_ = r.URL.Host`,
		`}`,
		``,
		// 2. Disjoint sibling-branch (c) nil check overrides trusted type (exact policy/review example)
		`func SiblingTrustedOverride(r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // E:sibling-first`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	if r == nil { // E:sibling-second`,
		`		return`,
		`	}`,
		`	_ = r.URL`,
		`}`,
		``,
		`func SwitchSiblingTrustedOverride(r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // E:switch-sibling`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	switch r {`,
		`	case nil:`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func UnbranchedPriorTrustedOverride(r *http.Request) {`,
		`	valid := r != nil`,
		`	_ = valid`,
		`	if r == nil { // E:prior-unbranched`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`}`,
		``,
		// 3. Package-level variable nil-evidence overrides trusted type (init nil, assigned nil, copy, closure)
		`func PkgVarInitNilOverride() {`,
		`	if pkgReqInitNil == nil { // E:pkg-init-nil`,
		`		return`,
		`	}`,
		`	_ = pkgReqInitNil.Method`,
		`}`,
		``,
		`func PkgVarAssignedNilOverride() {`,
		`	if pkgReqAssignedNil == nil { // E:pkg-assigned-nil`,
		`		return`,
		`	}`,
		`	_ = pkgReqAssignedNil.Method`,
		`}`,
		``,
		`func PkgVarCopiedNilOverride() {`,
		`	r := pkgReqAssignedNil`,
		`	if r == nil { // E:pkg-copied-nil`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`}`,
		``,
		`func PkgVarClosureNilOverride() {`,
		`	go func() {`,
		`		if pkgReqAssignedNil == nil { // E:pkg-closure-nil`,
		`			return`,
		`		}`,
		`		_ = pkgReqAssignedNil.Method`,
		`	}()`,
		`}`,
		``,
		// 4. Clean negative controls: NO other qualifying check / intervening write / shadowed var / nested closure
		`func CleanTrustedNoOtherCheck(r *http.Request) {`,
		`	if r == nil { // I:clean-trusted`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`}`,
		``,
		`func CleanPkgVarNoNilEvidence() {`,
		`	if pkgReqClean == nil { // I:clean-pkg-var`,
		`		return`,
		`	}`,
		`	_ = pkgReqClean.Method`,
		`}`,
		``,
		`func InterveningWriteBlocksPostUse(r *http.Request) {`,
		`	if r == nil { // I:write-blocks-post-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	r = loadReq()`,
		`	if r == nil { // I:write-blocks-post-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func InterveningWriteBlocksSibling(r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // I:write-blocks-sibling-first`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	r = loadReq()`,
		`	if r == nil { // I:write-blocks-sibling-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func ShadowedVarDoesNotMatchSibling(r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // I:shadowed-outer`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	{`,
		`		r := loadReq()`,
		`		if r == nil { // I:shadowed-inner`,
		`			return`,
		`		}`,
		`		_ = r.Host`,
		`	}`,
		`}`,
		``,
		`func NestedFuncLitCheckDoesNotOverrideOuter(r *http.Request) {`,
		`	if r == nil { // I:nested-lit-outer`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	_ = func() {`,
		`		if r == nil {`,
		`			return`,
		`		}`,
		`	}`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "trusted_overrides.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
		category    string
	}
	rules := []oracleRule{
		{"E:post-use-req", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:post-use-url", 3, "r.URL", nilguard.CategoryIncompleteGuard},
		{"E:sibling-first", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:sibling-second", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:switch-sibling", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:prior-unbranched", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:pkg-init-nil", 3, "pkgReqInitNil", nilguard.CategoryUnguardedPointer},
		{"E:pkg-assigned-nil", 3, "pkgReqAssignedNil", nilguard.CategoryUnguardedPointer},
		{"E:pkg-copied-nil", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:pkg-closure-nil", 3, "pkgReqAssignedNil", nilguard.CategoryUnguardedPointer},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "trusted_overrides_oracle",
			Doc:  "independent hand-written policy oracle for trusted-type local nil-evidence overrides",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: r.category,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(trusted_overrides): %v", err)
	}

	wantEligibleLines := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligibleLines = append(wantEligibleLines, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligibleLines)

	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	slices.Sort(gotEligibleLines)
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("trusted_overrides eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("trusted_overrides report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:post-use-req-second"):         "already guarded by dominating nil check",
		lineOf("I:post-use-url-second"):         "already guarded by dominating nil check",
		lineOf("I:clean-trusted"):               "trusted type *net/http.Request",
		lineOf("I:clean-pkg-var"):               "trusted type *net/http.Request",
		lineOf("I:write-blocks-post-first"):     "trusted type *net/http.Request",
		lineOf("I:write-blocks-post-second"):    "trusted type *net/http.Request",
		lineOf("I:write-blocks-sibling-first"):  "trusted type *net/http.Request",
		lineOf("I:write-blocks-sibling-second"): "trusted type *net/http.Request",
		lineOf("I:shadowed-outer"):              "trusted type *net/http.Request",
		lineOf("I:shadowed-inner"):              "trusted type *net/http.Request",
		lineOf("I:nested-lit-outer"):            "trusted type *net/http.Request",
		lineOf("I:nested-lit-outer") + 5:        ineligibleNoSubsequentUse,
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("trusted_overrides Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("trusted_overrides Ineligible line %d (%q) reason = %q, want %q",
				line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("trusted_overrides Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestCompositeLitPostUseAndInvalidationOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/complitpost\n\ngo 1.24\n")

	srcLines := []string{
		`package post`,
		``,
		`import "net/http"`,
		``,
		`type Item struct{ V int }`,
		`type Box struct{ Sub *Item }`,
		`type Holder struct{ Items []*Item }`,
		`type ReqBox struct{ Req *http.Request }`,
		`type ReqArrHolder struct {`,
		`	Arr    [2]*http.Request`,
		`	Nested [2][2]*http.Request`,
		`	Boxes  [2]ReqBox`,
		`}`,
		``,
		`func getItem() *Item { return nil }`,
		`func getBox() *Box { return nil }`,
		``,
		// 1. Forward-flow star-write invalidations of allElemsNonNil (slice elem, array, map)
		`func StarWriteElemInvalidatesSliceAllElems() {`,
		`	xs := []*Item{{}, {}}`,
		`	p := &xs[0]`,
		`	*p = nil`,
		`	for _, v := range xs {`,
		`		if v == nil { // E:star-slice-elem`,
		`			return`,
		`		}`,
		`		_ = v.V`,
		`	}`,
		`}`,
		``,
		`func StarWriteArrayInvalidatesAllElems() {`,
		`	arr := [2]*Item{{}, {}}`,
		`	ap := &arr`,
		`	*ap = [2]*Item{}`,
		`	for _, v := range arr {`,
		`		if v == nil { // E:star-array`,
		`			return`,
		`		}`,
		`		_ = v.V`,
		`	}`,
		`}`,
		``,
		`func StarWriteMapInvalidatesAllElems() {`,
		`	m := map[string]*Item{"a": {}}`,
		`	mp := &m`,
		`	*mp = nil`,
		`	for _, v := range m {`,
		`		if v == nil { // E:star-map`,
		`			return`,
		`		}`,
		`		_ = v.V`,
		`	}`,
		`}`,
		``,
		// 2. Zero-initialized struct containing fixed arrays of trusted pointers / structs / nested arrays
		`func ZeroStructArrayNilEvidenceOverridesTrusted() {`,
		`	h := ReqArrHolder{}`,
		`	if h.Arr[0] == nil { // E:zero-arr`,
		`		return`,
		`	}`,
		`	_ = h.Arr[0].Method`,
		`}`,
		``,
		`func ZeroStructNestedArrayNilEvidenceOverridesTrusted() {`,
		`	h := ReqArrHolder{}`,
		`	if h.Nested[0][1] == nil { // E:zero-nested-arr`,
		`		return`,
		`	}`,
		`	_ = h.Nested[0][1].Method`,
		`}`,
		``,
		`func ZeroStructArrayOfStructNilEvidenceOverridesTrusted() {`,
		`	h := ReqArrHolder{}`,
		`	if h.Boxes[0].Req == nil { // E:zero-arr-box`,
		`		return`,
		`	}`,
		`	_ = h.Boxes[0].Req.Method`,
		`}`,
		``,
		`func ParamStructArrayTrustedControl(h ReqArrHolder) {`,
		`	if h.Arr[0] == nil { // I:param-arr-trusted`,
		`		return`,
		`	}`,
		`	_ = h.Arr[0].Method`,
		`}`,
		``,
		// 3. Map & slice literals with new(Box), non-const map keys, empty & non-ptr literals
		`func MapNewBoxZeroFieldOverridesOrEligible() {`,
		`	m := map[string]*Box{"a": new(Box)}`,
		`	if m["a"].Sub == nil { // E:map-new-box-sub`,
		`		return`,
		`	}`,
		`	_ = m["a"].Sub.V`,
		`}`,
		``,
		`func SliceNewBoxZeroFieldEligible() {`,
		`	xs := []*Box{new(Box)}`,
		`	if xs[0].Sub == nil { // E:slice-new-box-sub`,
		`		return`,
		`	}`,
		`	_ = xs[0].Sub.V`,
		`}`,
		``,
		`func NonConstKeyMapRangeAllNonNil(k string) {`,
		`	m := map[string]*Item{k: {}}`,
		`	for _, v := range m {`,
		`		if v == nil { // I:dyn-key-map-range`,
		`			return`,
		`		}`,
		`		_ = v.V`,
		`	}`,
		`}`,
		``,
		`func EmptyAndNonPtrCompositeLits(v *Item) {`,
		`	if v == nil { // E:empty-lits-surviving`,
		`		return`,
		`	}`,
		`	for range []int{1, 2} {`,
		`		_ = v.V`,
		`	}`,
		`	for range map[string]*Item{} {`,
		`		_ = v.V`,
		`	}`,
		`	for range []*Item{} {`,
		`		_ = v.V`,
		`	}`,
		`	_ = v.V`,
		`}`,
		``,
		// 4. Post-use composite-literal re-initialization (compositeLitPathGuaranteedNonNil)
		`func PostUseMapReinitKillsUse(m map[string]*Item) {`,
		`	if m["a"] == nil { // I:post-map-reinit`,
		`		return`,
		`	}`,
		`	m = map[string]*Item{"a": {}}`,
		`	_ = m["a"].V`,
		`}`,
		``,
		`func PostUseMapNestedReinitKillsUse() {`,
		`	m := map[string]*Box{"a": {Sub: getItem()}}`,
		`	if m["a"].Sub == nil { // I:post-map-nested-reinit`,
		`		return`,
		`	}`,
		`	m = map[string]*Box{"a": {Sub: &Item{}}}`,
		`	_ = m["a"].Sub.V`,
		`}`,
		``,
		`func PostUseSliceReinitKillsUse(xs []*Item) {`,
		`	if xs[0] == nil { // I:post-slice-reinit`,
		`		return`,
		`	}`,
		`	xs = []*Item{{}}`,
		`	_ = xs[0].V`,
		`}`,
		``,
		`func PostUseSliceNestedReinitKillsUse() {`,
		`	xs := []*Box{{Sub: getItem()}}`,
		`	if xs[0].Sub == nil { // I:post-slice-nested-reinit`,
		`		return`,
		`	}`,
		`	xs = []*Box{{Sub: &Item{}}}`,
		`	_ = xs[0].Sub.V`,
		`}`,
		``,
		`func PostUseArrayReinitKillsUse(arr [2]*Item) {`,
		`	if arr[0] == nil { // I:post-arr-reinit`,
		`		return`,
		`	}`,
		`	arr = [2]*Item{{}, {}}`,
		`	_ = arr[0].V`,
		`}`,
		``,
		// 5. Post-use range over allElemsNonNil containers + post-use invalidations
		`func PostUseRangeOverAllNonNilContainers(v *Item, h *Holder) {`,
		`	p := &Item{}`,
		`	if v == nil { // E:post-range-invalidation`,
		`		return`,
		`	}`,
		`	m := map[string]*Item{"a": {}}`,
		`	for _, x := range m {`,
		`		_ = x.V`,
		`	}`,
		`	delete(m, "a")`,
		`	clear(m)`,
		`	xs := []*Item{{}, {}}`,
		`	xs[0] = nil`,
		`	clear(xs)`,
		`	xs2 := []*Item{{}, {}}`,
		`	xp := &xs2[0]`,
		`	*xp = nil`,
		`	h.Items = []*Item{{}, {}}`,
		`	h.Items[0] = nil`,
		`	arr := [2]*Item{{}, {}}`,
		`	for _, x := range &arr {`,
		`		_ = x.V`,
		`	}`,
		`	for _, x := range []*Item{{}, p} {`,
		`		_ = x.V`,
		`	}`,
		`	for _, x := range []*Item{{}, getItem()} {`,
		`		_ = x`,
		`	}`,
		`	_ = v.V`,
		`}`,
		``,
		`func PostUseMapFieldDeleteAndRange(v *Item, h *struct{ M map[string]*Item }) {`,
		`	if v == nil { // E:post-field-map-delete`,
		`		return`,
		`	}`,
		`	h.M = map[string]*Item{"a": {}}`,
		`	delete(h.M, "a")`,
		`	for _, x := range h.M {`,
		`		_ = x`,
		`	}`,
		`	_ = v.V`,
		`}`,
		``,
		`func PostUseBoxHelper() { _ = getBox() }`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "post_invalidation.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
	}
	rules := []oracleRule{
		{"E:star-slice-elem", 3, "v"},
		{"E:star-array", 3, "v"},
		{"E:star-map", 3, "v"},
		{"E:zero-arr", 3, "h.Arr[0]"},
		{"E:zero-nested-arr", 3, "h.Nested[0][1]"},
		{"E:zero-arr-box", 3, "h.Boxes[0].Req"},
		{"E:map-new-box-sub", 3, `m["a"].Sub`},
		{"E:slice-new-box-sub", 3, "xs[0].Sub"},
		{"E:empty-lits-surviving", 12, "v"},
		{"E:post-range-invalidation", 27, "v"},
		{"E:post-field-map-delete", 8, "v"},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "complit_post_oracle",
			Doc:  "independent oracle for composite-lit post-use and invalidation",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(post_invalidation): %v", err)
	}

	wantEligible := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligible = append(wantEligible, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligible)
	gotEligible := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligible = append(gotEligible, res.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("post_invalidation eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("post_invalidation report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate)
	}

	wantIneligible := map[int]string{
		lineOf("I:param-arr-trusted"):        "trusted type *net/http.Request",
		lineOf("I:dyn-key-map-range"):        "non-nil origin: all-non-nil composite literal range",
		lineOf("I:post-map-reinit"):          "reassigned before dereference",
		lineOf("I:post-map-nested-reinit"):   "reassigned before dereference",
		lineOf("I:post-slice-reinit"):        "reassigned before dereference",
		lineOf("I:post-slice-nested-reinit"): "reassigned before dereference",
		lineOf("I:post-arr-reinit"):          "reassigned before dereference",
	}
	if len(rep.IneligibleGuards) != len(wantIneligible) {
		t.Fatalf("post_invalidation Ineligible = %+v, want %v", rep.IneligibleGuards, wantIneligible)
	}
	for _, ig := range rep.IneligibleGuards {
		if want := wantIneligible[ig.Site.Line]; ig.Reason != want {
			t.Errorf("Ineligible line %d reason = %q, want %q", ig.Site.Line, ig.Reason, want)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("post_invalidation Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestTrustedTypeOverridesExtendedOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/trustedext\n\ngo 1.24\n")
	if err := os.MkdirAll(filepath.Join(tmp, "internal", "stretchr", "testify", "require"), 0o755); err != nil {
		t.Fatalf("mkdir require: %v", err)
	}
	if err := os.MkdirAll(filepath.Join(tmp, "internal", "stretchr", "testify", "assert"), 0o755); err != nil {
		t.Fatalf("mkdir assert: %v", err)
	}
	writeTestFile(t, filepath.Join(tmp, "internal", "stretchr", "testify", "require", "require.go"), `package require

type TestingT interface{}

type Assertions struct{ t TestingT }

func New(t TestingT) *Assertions { return &Assertions{t: t} }
func NotNil(t TestingT, obj any) {}
func (a *Assertions) NotNil(obj any) {}
`)
	writeTestFile(t, filepath.Join(tmp, "internal", "stretchr", "testify", "assert", "assert.go"), `package assert

type TestingT interface{}

func NotNil(t TestingT, obj any) bool { return obj != nil }
`)

	srcLines := []string{
		`package trustedext`,
		``,
		`import (`,
		`	"errors"`,
		`	"net/http"`,
		``,
		`	"example.com/trustedext/internal/stretchr/testify/assert"`,
		`	"example.com/trustedext/internal/stretchr/testify/require"`,
		`)`,
		``,
		`type ReqHolder struct{ Req *http.Request }`,
		``,
		`func (h *ReqHolder) Reset() { h.Req = nil }`,
		`func mutateReq(r **http.Request) { *r = nil }`,
		`func loadReq() *http.Request { return nil }`,
		``,
		// 1. testify require/assert qualifying nil checks override trusted type; bare assert does not
		`func RequireNotNilPostUseOverrides(t require.TestingT, r *http.Request) {`,
		`	if r == nil { // E:require-post`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	require.NotNil(t, r)`,
		`}`,
		``,
		`func RequireReceiverNotNilSiblingOverrides(t require.TestingT, r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // E:require-recv-sibling`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	req := require.New(t)`,
		`	req.NotNil(r)`,
		`}`,
		``,
		`func AssertCondPostUseOverrides(t assert.TestingT, r *http.Request) {`,
		`	if r == nil { // E:assert-cond-post`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	if assert.NotNil(t, r) {`,
		`		_ = r.Host`,
		`	}`,
		`}`,
		``,
		`func BareAssertDoesNotOverrideTrusted(t assert.TestingT, r *http.Request) {`,
		`	if r == nil { // I:bare-assert`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	assert.NotNil(t, r)`,
		`}`,
		``,
		// 2. Must-equal alias post-use check overrides; intervening write to alias blocks override
		`func AliasPostUseOverridesTrusted(r *http.Request) {`,
		`	alias := r`,
		`	if r == nil { // E:alias-post`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	if alias == nil { // I:alias-post-second`,
		`		return`,
		`	}`,
		`	_ = alias.Host`,
		`}`,
		``,
		`func AliasWriteBlocksPostUse(r *http.Request) {`,
		`	alias := r`,
		`	if r == nil { // I:alias-write-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	alias = loadReq()`,
		`	if alias == nil { // I:alias-write-second`,
		`		return`,
		`	}`,
		`	_ = alias.Host`,
		`}`,
		``,
		// 3. Intervening write blockers in cfgNodeWritesPath & cfgBlockRangeHasWrite
		`func ClearSliceBlocksPostUse(xs []*http.Request) {`,
		`	if xs[0] == nil { // I:clear-blocks-first`,
		`		return`,
		`	}`,
		`	_ = xs[0].Method`,
		`	clear(xs)`,
		`	if xs[0] == nil { // E:clear-sets-nil`,
		`		return`,
		`	}`,
		`	_ = xs[0].Host`,
		`}`,
		``,
		`func AddrArgCallBlocksPostUse(r *http.Request) {`,
		`	if r == nil { // I:addr-arg-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	mutateReq(&r)`,
		`	if r == nil { // I:addr-arg-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func MethodRecvBlocksPostUse(h ReqHolder) {`,
		`	if h.Req == nil { // I:method-recv-first`,
		`		return`,
		`	}`,
		`	_ = h.Req.Method`,
		`	h.Reset()`,
		`	if h.Req == nil { // I:method-recv-second`,
		`		return`,
		`	}`,
		`	_ = h.Req.Host`,
		`}`,
		``,
		`func IncDecIndexBlocksPostUse(xs []*http.Request, i int) {`,
		`	if xs[i] == nil { // I:incdec-first`,
		`		return`,
		`	}`,
		`	_ = xs[i].Method`,
		`	i++`,
		`	if xs[i] == nil { // I:incdec-second`,
		`		return`,
		`	}`,
		`	_ = xs[i].Host`,
		`}`,
		``,
		`func RangeLoopWriteBlocksPostUse(r *http.Request, reqs []*http.Request) {`,
		`	if r == nil { // I:range-write-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	for _, r = range reqs {`,
		`		if r == nil { // I:range-write-second`,
		`			return`,
		`		}`,
		`		_ = r.Host`,
		`	}`,
		`}`,
		``,
		`func ErrorsAsBlocksPostUse(err error, r *http.Request) {`,
		`	if r == nil { // I:errors-as-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	var target any`,
		`	_ = errors.As(err, &r)`,
		`	_ = target`,
		`	if r == nil { // I:errors-as-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "trusted_overrides_ext.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
		category    string
	}
	rules := []oracleRule{
		{"E:require-post", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:require-recv-sibling", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:assert-cond-post", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:alias-post", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:clear-sets-nil", 3, "xs[0]", nilguard.CategoryUnguardedPointer},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "trusted_ext_oracle",
			Doc:  "independent oracle for extended trusted-type overrides",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: r.category,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(trusted_overrides_ext): %v", err)
	}

	wantEligible := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligible = append(wantEligible, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligible)
	gotEligible := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligible = append(gotEligible, res.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("trusted_overrides_ext eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("trusted_overrides_ext report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate)
	}

	wantIneligible := map[int]string{
		lineOf("I:bare-assert"):        "trusted type *net/http.Request",
		lineOf("I:alias-post-second"):  "already guarded by dominating nil check",
		lineOf("I:alias-write-first"):  "trusted type *net/http.Request",
		lineOf("I:alias-write-second"): "trusted type *net/http.Request",
		lineOf("I:clear-blocks-first"): "trusted type *net/http.Request",
		lineOf("I:addr-arg-first"):     "trusted type *net/http.Request",
		lineOf("I:addr-arg-second"):    "trusted type *net/http.Request",
		lineOf("I:method-recv-first"):  "trusted type *net/http.Request",
		lineOf("I:method-recv-second"): "trusted type *net/http.Request",
		lineOf("I:incdec-first"):       "trusted type *net/http.Request",
		lineOf("I:incdec-second"):      "trusted type *net/http.Request",
		lineOf("I:range-write-first"):  "trusted type *net/http.Request",
		lineOf("I:range-write-second"): "trusted type *net/http.Request",
		lineOf("I:errors-as-first"):    "trusted type *net/http.Request",
		lineOf("I:errors-as-second"):   "trusted type *net/http.Request",
	}
	if len(rep.IneligibleGuards) != len(wantIneligible) {
		t.Fatalf("trusted_overrides_ext Ineligible len = %d, want %d; got=%+v",
			len(rep.IneligibleGuards), len(wantIneligible), rep.IneligibleGuards)
	}
	for _, ig := range rep.IneligibleGuards {
		if want := wantIneligible[ig.Site.Line]; ig.Reason != want {
			t.Errorf("Ineligible line %d (%q) reason = %q, want %q",
				ig.Site.Line, strings.TrimSpace(srcLines[ig.Site.Line-1]), ig.Reason, want)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("trusted_overrides_ext Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestPointerReceiverAddrAliasAndSubPathDowngradeOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/ptrrecvalias\n\ngo 1.24\n")

	srcLines := []string{
		`package ptrrecvalias`,
		``,
		`import "net/http"`,
		``,
		`type DB struct{ Host string }`,
		`type Config struct{ DB *DB }`,
		`func (c *Config) Reset() { c.DB = nil }`,
		``,
		`type Inner struct{ DB *DB }`,
		`func (in *Inner) Reset() { in.DB = nil }`,
		`type OuterVal struct{ Inner }`,
		``,
		`type Server struct{ Req *http.Request }`,
		`func (s *Server) init() { s.Req = newReq() }`,
		`func (s Server) readOnly() {}`,
		``,
		`type OuterPtr struct {`,
		`	*Server`,
		`	OtherReq *http.Request`,
		`}`,
		``,
		`func newReq() *http.Request { return nil }`,
		`func register(fn func())    { _ = fn }`,
		``,
		// 1. F2-17 forward invalidation via pointer-receiver call on local address alias (q := &cfg; q.Reset()).
		`func ForwardPtrRecvAddrAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:fwd-alias-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	q.Reset()`,
		`	if cfg.DB == nil { // E:fwd-alias-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		// 2. F2-17 post-guard invalidation: baseline reports cfg.DB.Host (invalidated by q.Reset()) ->
		// classified Ineligible (already reported in baseline), NOT BaselineConflict+Miss.
		`func PostGuardPtrRecvAddrAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:post-alias-baseline`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	q.Reset()`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		// 3. Method value form (fn := q.Reset; fn()) forward and post-guard invalidation,
		// plus negative control where method value is captured without calling or escaping.
		`func ForwardMethodValueAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:fwd-mv-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	fn := q.Reset`,
		`	fn()`,
		`	if cfg.DB == nil { // E:fwd-mv-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		`func PostGuardMethodValueAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:post-mv-baseline`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	fn := q.Reset`,
		`	fn()`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		`func UncalledMethodValueAliasDoesNotInvalidate(cfg Config) string {`,
		`	if cfg.DB == nil { // I:uncalled-mv-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	fn := q.Reset`,
		`	_ = fn`,
		`	if cfg.DB == nil { // I:uncalled-mv-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		`func EscapingMethodValueAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:escape-mv-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	register(q.Reset)`,
		`	if cfg.DB == nil { // E:escape-mv-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		// 4. Promoted pointer-receiver method through address alias (OuterVal embeds Inner by value).
		`func PromotedPtrRecvAliasInvalidates(outer OuterVal) string {`,
		`	if outer.DB == nil { // I:promoted-first`,
		`		return ""`,
		`	}`,
		`	q := &outer`,
		`	q.Reset()`,
		`	if outer.DB == nil { // E:promoted-second`,
		`		return ""`,
		`	}`,
		`	return outer.DB.Host`,
		`}`,
		``,
		`func PromotedPtrRecvPostGuardInvalidates(outer OuterVal) string {`,
		`	if outer.DB == nil { // I:promoted-post-baseline`,
		`		return ""`,
		`	}`,
		`	q := &outer`,
		`	q.Reset()`,
		`	return outer.DB.Host`,
		`}`,
		``,
		// 5. Loop-body invalidation via invalidateMutatedVars on pointer-receiver alias call.
		`func LoopBodyPtrRecvAliasInvalidates(cfg Config, n int) string {`,
		`	if cfg.DB == nil { // I:loop-outer`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	var host string`,
		`	for i := 0; i < n; i++ {`,
		`		if cfg.DB == nil { // E:loop-inner`,
		`			return ""`,
		`		}`,
		`		host = cfg.DB.Host`,
		`		q.Reset()`,
		`	}`,
		`	return host`,
		`}`,
		``,
		// 6. Closure capturing q and invoking q.Reset().
		`func ClosurePtrRecvAliasInvalidates(cfg Config) string {`,
		`	if cfg.DB == nil { // I:closure-alias-first`,
		`		return ""`,
		`	}`,
		`	q := &cfg`,
		`	run := func() { q.Reset() }`,
		`	run()`,
		`	if cfg.DB == nil { // E:closure-alias-second`,
		`		return ""`,
		`	}`,
		`	return cfg.DB.Host`,
		`}`,
		``,
		// 7. [R-DOWNGRADE] item 3: pointer-receiver s.init() downgrades sub-path nil-evidence
		// on trusted-type fields (direct call, method value, eq-alias, promoted pointer field,
		// closure, escaping method value), while value-receiver s.readOnly() does not.
		`func DirectPtrRecvDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	s.init()`,
		`	if s.Req == nil { // I:downgrade-direct`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func MethodValuePtrRecvDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	fn := s.init`,
		`	fn()`,
		`	if s.Req == nil { // I:downgrade-mv`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func EscapingMethodValueDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	register(s.init)`,
		`	if s.Req == nil { // I:downgrade-escape`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func EqAliasPtrRecvDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	alias := s`,
		`	alias.init()`,
		`	if s.Req == nil { // I:downgrade-eqalias`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func PromotedPtrRecvDowngradesOnlyReceiverSubPaths() string {`,
		`	o := &OuterPtr{Server: &Server{}}`,
		`	o.init()`,
		`	if o.Req == nil { // I:downgrade-promoted`,
		`		return ""`,
		`	}`,
		`	if o.OtherReq == nil { // E:sibling-field-kept`,
		`		return ""`,
		`	}`,
		`	return o.Req.Method + o.OtherReq.Method`,
		`}`,
		``,
		`func ClosurePtrRecvDowngradesSubPathNilEvidence() string {`,
		`	s := &Server{}`,
		`	run := func() { s.init() }`,
		`	run()`,
		`	if s.Req == nil { // I:downgrade-closure`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
		``,
		`func ValueRecvDoesNotDowngradeNilEvidence() string {`,
		`	s := Server{}`,
		`	s.readOnly()`,
		`	if s.Req == nil { // E:value-recv-control`,
		`		return ""`,
		`	}`,
		`	return s.Req.Method`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "ptrrecvalias.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	// First check findGuardTargets directly to confirm post-guard invalidation flags.
	rawTargets, _, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(ptrrecvalias): %v", err)
	}
	targetByLine := make(map[int]guardTarget, len(rawTargets))
	for _, tgt := range rawTargets {
		targetByLine[tgt.site.Line] = tgt
	}
	for _, m := range []string{"I:post-alias-baseline", "I:post-mv-baseline", "I:promoted-post-baseline"} {
		ln := lineOf(m)
		tgt, ok := targetByLine[ln]
		if !ok {
			t.Fatalf("expected post-guard target at line %d (%s) before baseline filtering", ln, m)
		}
		if !tgt.allPostUsesInvalidated() {
			t.Errorf("line %d (%s) allPostUsesInvalidated() = false, want true (postUses=%+v)", ln, m, tgt.postUses)
		}
	}

	// Independent oracle that reports baseline NG004 diagnostics on the three
	// invalidated post-guard derefs and reports NG002 diagnostics on each
	// eligible guard when mutated.
	type baselineDiag struct {
		guardMarker string
		diagOffset  int
		target      string
	}
	baselineDiags := []baselineDiag{
		{"I:post-alias-baseline", 5, "cfg.DB"},
		{"I:post-mv-baseline", 6, "cfg.DB"},
		{"I:promoted-post-baseline", 5, "outer.DB"},
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
		derefExpr   string
		category    string
	}
	rules := []oracleRule{
		{"E:fwd-alias-second", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:fwd-mv-second", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:escape-mv-second", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:promoted-second", 3, "outer.DB", "outer.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:loop-inner", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:closure-alias-second", 3, "cfg.DB", "cfg.DB.Host", nilguard.CategoryUnguardedPath},
		{"E:sibling-field-kept", 3, "o.OtherReq", "o.OtherReq.Method", nilguard.CategoryUnguardedPath},
		{"E:value-recv-control", 3, "s.Req", "s.Req.Method", nilguard.CategoryUnguardedPath},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "ptr_recv_alias_oracle",
			Doc:  "independent oracle for pointer-receiver address aliases and sub-path downgrade",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, bd := range baselineDiags {
						diagLine := lineOf(bd.guardMarker) + bd.diagOffset
						colOff := strings.Index(srcLines[diagLine-1], bd.target+".")
						if colOff < 0 {
							t.Fatalf("baseline deref %q not found on line %d", bd.target+".", diagLine)
						}
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
							Category: nilguard.CategoryIncompleteGuard,
							Message:  fmt.Sprintf("guard invalidated before use of %q", bd.target),
						})
					}
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.derefExpr)
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.derefExpr, diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: r.category,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(ptrrecvalias): %v", err)
	}

	wantEligible := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligible = append(wantEligible, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligible)
	gotEligible := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligible = append(gotEligible, res.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("ptrrecvalias eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("ptrrecvalias report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:fwd-alias-first"):        "subsequent dereference independently nil-guarded",
		lineOf("I:post-alias-baseline"):    "already reported in baseline",
		lineOf("I:fwd-mv-first"):           "subsequent dereference independently nil-guarded",
		lineOf("I:post-mv-baseline"):       "already reported in baseline",
		lineOf("I:uncalled-mv-first"):      "subsequent dereference independently nil-guarded",
		lineOf("I:uncalled-mv-second"):     "already guarded by dominating nil check",
		lineOf("I:escape-mv-first"):        "subsequent dereference independently nil-guarded",
		lineOf("I:promoted-first"):         "subsequent dereference independently nil-guarded",
		lineOf("I:promoted-post-baseline"): "already reported in baseline",
		lineOf("I:loop-outer"):             "subsequent dereference independently nil-guarded",
		lineOf("I:closure-alias-first"):    "subsequent dereference independently nil-guarded",
		lineOf("I:downgrade-direct"):       "trusted type *net/http.Request",
		lineOf("I:downgrade-mv"):           "trusted type *net/http.Request",
		lineOf("I:downgrade-escape"):       "trusted type *net/http.Request",
		lineOf("I:downgrade-eqalias"):      "trusted type *net/http.Request",
		lineOf("I:downgrade-promoted"):     "trusted type *net/http.Request",
		lineOf("I:downgrade-closure"):      "trusted type *net/http.Request",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("ptrrecvalias Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("ptrrecvalias Ineligible line %d (%q) reason = %q, want %q",
				line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("ptrrecvalias Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestMatchDeletionFindingsExactPostUseLocationNegativeOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/exactpostloc\n\ngo 1.24\n")

	srcLines := []string{
		`package exactpostloc`,
		``,
		`type Leaf struct{ G int }`,
		`type Node struct{ F *Leaf }`,
		`func (n *Node) Ping() {}`,
		``,
		`func StarDeref(p *int) int {`,
		`	if p == nil { // G:star`,
		`		return 0`,
		`	}`,
		`	_ = p`,
		`	return *p`,
		`}`,
		``,
		`func FieldDeref(p *Node) *Leaf {`,
		`	if p == nil { // G:field`,
		`		return nil`,
		`	}`,
		`	_ = p`,
		`	return p.F`,
		`}`,
		``,
		`func ChainFieldDeref(p *Node) int {`,
		`	if p == nil { // G:chain-root`,
		`		return 0`,
		`	}`,
		`	if p.F == nil { // G:chain-field`,
		`		return 0`,
		`	}`,
		`	_ = p.F`,
		`	return p.F.G`,
		`}`,
		``,
		`func MethodCallDeref(p *Node) {`,
		`	if p == nil { // G:method`,
		`		return`,
		`	}`,
		`	_ = p`,
		`	p.Ping()`,
		`}`,
		``,
		`func ArrayIndexDeref(a *[4]int) int {`,
		`	if a == nil { // G:arr-index`,
		`		return 0`,
		`	}`,
		`	_ = a`,
		`	return a[0]`,
		`}`,
		``,
		`func MapWriteDeref(m map[string]int) {`,
		`	if m == nil { // G:map-write`,
		`		return`,
		`	}`,
		`	_ = m`,
		`	m["k"] = 1`,
		`}`,
		``,
		`func ArrayRangeDeref(a *[4]int) int {`,
		`	if a == nil { // G:arr-range`,
		`		return 0`,
		`	}`,
		`	_ = a`,
		`	sum := 0`,
		`	for _, v := range a {`,
		`		sum += v`,
		`	}`,
		`	return sum`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "exactpostloc.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type useRule struct {
		guardMarker string
		wrongLine   int // non-deref `_ = <target>` line
		useLine     int
		useToken    string // exact token where diagnostic reports
		target      string
	}
	rules := []useRule{
		{"G:star", lineOf("G:star") + 3, lineOf("G:star") + 4, "*p", "p"},
		{"G:field", lineOf("G:field") + 3, lineOf("G:field") + 4, "p.F", "p"},
		{"G:chain-root", lineOf("G:chain-root") + 6, lineOf("G:chain-root") + 3, "p.F", "p"},
		{"G:chain-field", lineOf("G:chain-field") + 3, lineOf("G:chain-field") + 4, "p.F.G", "p.F"},
		{"G:method", lineOf("G:method") + 3, lineOf("G:method") + 4, "p.Ping()", "p"},
		{"G:arr-index", lineOf("G:arr-index") + 3, lineOf("G:arr-index") + 4, "a[0]", "a"},
		{"G:map-write", lineOf("G:map-write") + 3, lineOf("G:map-write") + 4, `m["k"]`, "m"},
		{"G:arr-range", lineOf("G:arr-range") + 3, lineOf("G:arr-range") + 5, "a {", "a"}, // exercises altCol on `range a`
	}

	makeOracle := func(mode string) func(nilguard.Config) (*analysis.Analyzer, error) {
		return func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "exact_post_loc_" + mode,
				Doc:  "oracle exercising exact postUse location matching",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutatedLines := make(map[int]bool)
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
									mutatedLines[tf.Line(ifStmt.Pos())] = true
								}
							}
							return true
						})
						for _, r := range rules {
							if !mutatedLines[lineOf(r.guardMarker)] {
								continue
							}
							var pos token.Pos
							switch mode {
							case "col1":
								pos = tf.LineStart(r.useLine)
							case "wrong_line":
								colOff := strings.Index(srcLines[r.wrongLine-1], r.target)
								pos = tf.LineStart(r.wrongLine) + token.Pos(colOff)
							case "exact":
								colOff := strings.Index(srcLines[r.useLine-1], r.useToken)
								if colOff < 0 {
									t.Fatalf("token %q not found on line %d (%q)", r.useToken, r.useLine, srcLines[r.useLine-1])
								}
								pos = tf.LineStart(r.useLine) + token.Pos(colOff)
							}
							pass.Report(analysis.Diagnostic{
								Pos:      pos,
								Category: nilguard.CategoryUnguardedPointer,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
					return nil, nil
				},
			}, nil
		}
	}

	t.Run("bogus col-1 diagnostics on deref lines do not count as detected", func(t *testing.T) {
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeOracle("col1"))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(col1): %v", err)
		}
		if rep.TotalGuards != len(rules) || rep.Detected != 0 || rep.Missed != len(rules) {
			t.Fatalf("col1 report = Total:%d Detected:%d Missed:%d, want Total:%d Detected:0 Missed:%d; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, len(rules), len(rules), rep.Results)
		}
	})

	t.Run("bogus diagnostics on non-deref post-guard lines do not count as detected", func(t *testing.T) {
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeOracle("wrong_line"))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(wrong_line): %v", err)
		}
		if rep.TotalGuards != len(rules) || rep.Detected != 0 || rep.Missed != len(rules) {
			t.Fatalf("wrong_line report = Total:%d Detected:%d Missed:%d, want Total:%d Detected:0 Missed:%d; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, len(rules), len(rules), rep.Results)
		}
	})

	t.Run("exact deref line/col and range altCol diagnostics achieve 100% recall", func(t *testing.T) {
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeOracle("exact"))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(exact): %v", err)
		}
		if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("exact report = Total:%d Detected:%d Missed:%d Recall:%.2f, want %d/%d; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.RecallRate, len(rules), len(rules), rep.Results)
		}
	})
}

func TestConditionlessForLoopPostBreakStatesOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/forloopbreak\n\ngo 1.24\n")

	srcLines := []string{
		`package forloopbreak`,
		``,
		`type Conn struct{ X int }`,
		``,
		`func dial() (*Conn, error) { return nil, nil }`,
		`func done() bool           { return false }`,
		`func doWork()              {}`,
		``,
		// 1. Condition-less retry loop reassigns c before every break -> outer guard Ineligible.
		`func RetryLoopReassignsBeforeBreak(c *Conn) int {`,
		`	if c == nil { // I:retry-reassign`,
		`		return 0`,
		`	}`,
		`	for {`,
		`		var err error`,
		`		c, err = dial()`,
		`		if err == nil {`,
		`			break`,
		`		}`,
		`	}`,
		`	return c.X`,
		`}`,
		``,
		// 2. Constant-true retry loop behaves identically to condition-less for {}.
		`func ConstTrueRetryLoopReassignsBeforeBreak(c *Conn) int {`,
		`	if c == nil { // I:const-true-retry`,
		`		return 0`,
		`	}`,
		`	for true {`,
		`		var err error`,
		`		c, err = dial()`,
		`		if err == nil {`,
		`			break`,
		`		}`,
		`	}`,
		`	return c.X`,
		`}`,
		``,
		// 3. Inner guard before every break: outer guard does NOT solely dominate c.X.
		`func InnerGuardBeforeBreak(c *Conn) int {`,
		`	if c == nil { // I:inner-guard-outer`,
		`		return 0`,
		`	}`,
		`	for {`,
		`		if c == nil { // I:inner-guard-inner`,
		`			return 0`,
		`		}`,
		`		if done() {`,
		`			break`,
		`		}`,
		`	}`,
		`	return c.X`,
		`}`,
		``,
		// 4. Infinite loop with no break targeting it -> post-loop return c.X is unreachable.
		`func UnreachablePostLoopNoBreak(c *Conn) int {`,
		`	if c == nil { // U:unreachable-post`,
		`		return 0`,
		`	}`,
		`	for {`,
		`		doWork()`,
		`	}`,
		`	return c.X`,
		`}`,
		``,
		// 5. Labeled `break outer` from nested loop/switch: every break stops c.
		`func LabeledBreakFromNestedSwitchAndLoop(c *Conn, mode int) int {`,
		`	if c == nil { // I:labeled-all-stopped`,
		`		return 0`,
		`	}`,
		`outer:`,
		`	for {`,
		`		switch mode {`,
		`		case 1:`,
		`			var err error`,
		`			c, err = dial()`,
		`			if err == nil {`,
		`				break outer`,
		`			}`,
		`		default:`,
		`			for i := 0; i < 3; i++ {`,
		`				if c == nil { // E:labeled-inner-guard`,
		`					return 0`,
		`				}`,
		`				if done() {`,
		`					break outer`,
		`				}`,
		`			}`,
		`		}`,
		`	}`,
		`	return c.X`,
		`}`,
		``,
		// 6. Positive control: labeled break where one break leaves c active (non-reassigned)
		// and another sets c = &Conn{} -> outer guard stays Eligible & Detected.
		`func LabeledBreakActivePathRemainsEligible(c *Conn, mode int) int {`,
		`	if c == nil { // E:labeled-active-break`,
		`		return 0`,
		`	}`,
		`outer:`,
		`	for {`,
		`		switch mode {`,
		`		case 1:`,
		`			c = &Conn{X: 1}`,
		`			break outer`,
		`		default:`,
		`			break outer`,
		`		}`,
		`	}`,
		`	return c.X`,
		`}`,
		``,
		// 7. Positive control: conditioned `for cond { ... }` may execute 0 times, so
		// pre-loop c reaches return c.X cleanly when cond is false.
		`func ConditionedForLoopSkipPathRemainsEligible(c *Conn, cond bool) int {`,
		`	if c == nil { // E:conditioned-skip`,
		`		return 0`,
		`	}`,
		`	for cond {`,
		`		c = &Conn{X: 1}`,
		`		if done() {`,
		`			break`,
		`		}`,
		`	}`,
		`	return c.X`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "forloopbreak.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
	}
	rules := []oracleRule{
		{"E:labeled-inner-guard", 9, "c"},
		{"E:labeled-active-break", 13, "c"},
		{"E:conditioned-skip", 9, "c"},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "conditionless_for_break_oracle",
			Doc:  "independent oracle for condition-less for-loop break-edge joins",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(forloopbreak): %v", err)
	}

	wantEligible := []int{lineOf("E:labeled-inner-guard"), lineOf("E:labeled-active-break"), lineOf("E:conditioned-skip")}
	gotEligible := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligible = append(gotEligible, res.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("forloopbreak eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligible) || rep.Detected != len(wantEligible) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("forloopbreak report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:retry-reassign"):      "reassigned before dereference",
		lineOf("I:const-true-retry"):    "reassigned before dereference",
		lineOf("I:inner-guard-outer"):   "subsequent dereference independently nil-guarded",
		lineOf("I:inner-guard-inner"):   "already guarded by dominating nil check",
		lineOf("I:labeled-all-stopped"): "subsequent dereference independently nil-guarded",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("forloopbreak Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("forloopbreak Ineligible line %d (%q) reason = %q, want %q",
				line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}
	wantUnsupported := map[string]int{
		unsupportedUnclassifiedUse: 1, // U:unreachable-post
	}
	if rep.Unsupported != 1 {
		t.Fatalf("forloopbreak Unsupported = %d (%v), want 1", rep.Unsupported, rep.UnsupportedByReason)
	}
	for reason, wantCount := range wantUnsupported {
		if got := rep.UnsupportedByReason[reason]; got != wantCount {
			t.Errorf("forloopbreak UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
		}
	}
}

func TestTestifyRequirePostCallRefinementOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/reqrefine\n\ngo 1.24\n")
	if err := os.MkdirAll(filepath.Join(tmp, "internal", "stretchr", "testify", "require"), 0o755); err != nil {
		t.Fatalf("mkdir require: %v", err)
	}
	if err := os.MkdirAll(filepath.Join(tmp, "internal", "stretchr", "testify", "assert"), 0o755); err != nil {
		t.Fatalf("mkdir assert: %v", err)
	}
	writeTestFile(t, filepath.Join(tmp, "internal", "stretchr", "testify", "require", "require.go"), `package require

type TestingT interface{}

type Assertions struct{ t TestingT }

func New(t TestingT) *Assertions { return &Assertions{t: t} }

func NotNil(t TestingT, obj any, msgAndArgs ...any) {}
func NotNilf(t TestingT, obj any, msg string, args ...any) {}
func Nil(t TestingT, obj any, msgAndArgs ...any) {}
func Nilf(t TestingT, obj any, msg string, args ...any) {}
func NoError(t TestingT, err error, msgAndArgs ...any) {}
func NoErrorf(t TestingT, err error, msg string, args ...any) {}
func True(t TestingT, val bool, msgAndArgs ...any) {}
func Truef(t TestingT, val bool, msg string, args ...any) {}
func False(t TestingT, val bool, msgAndArgs ...any) {}
func Falsef(t TestingT, val bool, msg string, args ...any) {}

func (a *Assertions) NotNil(obj any, msgAndArgs ...any) {}
func (a *Assertions) NotNilf(obj any, msg string, args ...any) {}
func (a *Assertions) Nil(obj any, msgAndArgs ...any) {}
func (a *Assertions) Nilf(obj any, msg string, args ...any) {}
func (a *Assertions) NoError(err error, msgAndArgs ...any) {}
func (a *Assertions) NoErrorf(err error, msg string, args ...any) {}
func (a *Assertions) True(val bool, msgAndArgs ...any) {}
func (a *Assertions) Truef(val bool, msg string, args ...any) {}
func (a *Assertions) False(val bool, msgAndArgs ...any) {}
func (a *Assertions) Falsef(val bool, msg string, args ...any) {}
`)
	writeTestFile(t, filepath.Join(tmp, "internal", "stretchr", "testify", "assert", "assert.go"), `package assert

type TestingT interface{}

func NotNil(t TestingT, obj any) bool { return obj != nil }
`)

	srcLines := []string{
		`package reqrefine`,
		``,
		`import (`,
		`	"net/http"`,
		``,
		`	"example.com/reqrefine/internal/stretchr/testify/assert"`,
		`	"example.com/reqrefine/internal/stretchr/testify/require"`,
		`)`,
		``,
		`type Item struct{ X int }`,
		``,
		`func loadPair() (*Item, error) { return nil, nil }`,
		`func loadItem() *Item          { return nil }`,
		``,
		// 1. Package-level require.NotNil / NotNilf (post-guard and forward).
		`func PostGuardRequireNotNil(t require.TestingT, p *Item) int {`,
		`	if p == nil { // I:post-req-notnil`,
		`		return 0`,
		`	}`,
		`	require.NotNil(t, p)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardRequireNotNilf(t require.TestingT, p *Item) int {`,
		`	require.NotNilf(t, p, "must exist")`,
		`	if p == nil { // I:fwd-req-notnilf`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 2. Receiver req.NotNil (post-guard and forward).
		`func PostGuardReceiverNotNil(t require.TestingT, p *Item) int {`,
		`	req := require.New(t)`,
		`	if p == nil { // I:post-recv-notnil`,
		`		return 0`,
		`	}`,
		`	req.NotNil(p)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardReceiverNotNil(t require.TestingT, p *Item) int {`,
		`	req := require.New(t)`,
		`	req.NotNilf(p, "must exist")`,
		`	if p == nil { // I:fwd-recv-notnil`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 3. require.NoError / NoErrorf / req.NoError / require.Nil(t, err) promote err-linked targets.
		`func ForwardRequireNoError(t require.TestingT) int {`,
		`	p, err := loadPair()`,
		`	require.NoError(t, err)`,
		`	if p == nil { // I:fwd-req-noerr`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		`func PostGuardRequireNoErrorf(t require.TestingT) int {`,
		`	p, err := loadPair()`,
		`	if p == nil { // I:post-req-noerr`,
		`		return 0`,
		`	}`,
		`	require.NoErrorf(t, err, "ok")`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardReceiverNoError(t require.TestingT) int {`,
		`	req := require.New(t)`,
		`	p, err := loadPair()`,
		`	req.NoError(err)`,
		`	if p == nil { // I:fwd-recv-noerr`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		`func PostGuardRequireNilErr(t require.TestingT) int {`,
		`	p, err := loadPair()`,
		`	if p == nil { // I:post-req-nilerr`,
		`		return 0`,
		`	}`,
		`	require.Nil(t, err)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardRequireNilErr(t require.TestingT) int {`,
		`	p, err := loadPair()`,
		`	require.Nilf(t, err, "no err")`,
		`	if p == nil { // I:fwd-req-nilerr`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 4. require.True / Truef / req.True and require.False / Falsef / req.False.
		`func PostGuardRequireTrue(t require.TestingT, p *Item) int {`,
		`	if p == nil { // I:post-req-true`,
		`		return 0`,
		`	}`,
		`	require.True(t, p != nil)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardReceiverTruef(t require.TestingT, p *Item) int {`,
		`	req := require.New(t)`,
		`	req.Truef(p != nil, "non-nil")`,
		`	if p == nil { // I:fwd-recv-true`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		`func PostGuardRequireFalse(t require.TestingT, p *Item) int {`,
		`	if p == nil { // I:post-req-false`,
		`		return 0`,
		`	}`,
		`	require.False(t, p == nil)`,
		`	return p.X`,
		`}`,
		``,
		`func ForwardReceiverFalsef(t require.TestingT, p *Item) int {`,
		`	req := require.New(t)`,
		`	req.Falsef(p == nil, "non-nil")`,
		`	if p == nil { // I:fwd-recv-false`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 5. require.Nil(t, p) clears prior non-nil proof and injects local nil-evidence on trusted types.
		`func RequireNilClearsNonNilOrigin(t require.TestingT) int {`,
		`	p := &Item{X: 1}`,
		`	require.Nil(t, p)`,
		`	if p == nil { // E:req-nil-clears-nonnil`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		`func RequireNilOverridesTrustedType(t require.TestingT, r *http.Request) string {`,
		`	req := require.New(t)`,
		`	req.Nil(r)`,
		`	if r == nil { // E:req-nil-trusted`,
		`		return ""`,
		`	}`,
		`	return r.Method`,
		`}`,
		``,
		// 6. Loop back-edge dirty refinement: p = loadItem(); require.NotNil(t, p) re-proves p non-nil before back-edge.
		`func LoopRequireNotNilRestoresNonNil(t require.TestingT, p *Item, n int) int {`,
		`	if p == nil { // E:loop-req-restores`,
		`		return 0`,
		`	}`,
		`	sum := 0`,
		`	for i := 0; i < n; i++ {`,
		`		sum += p.X`,
		`		p = loadItem()`,
		`		require.NotNil(t, p)`,
		`	}`,
		`	return sum + p.X`,
		`}`,
		``,
		// 7. Negative control: bare assert.NotNil does NOT terminate, so guard stays Eligible.
		`func BareAssertNotNilDoesNotGuard(t assert.TestingT, p *Item) int {`,
		`	if p == nil { // E:bare-assert-control`,
		`		return 0`,
		`	}`,
		`	assert.NotNil(t, p)`,
		`	return p.X`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "helper.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
	}
	rules := []oracleRule{
		{"E:req-nil-clears-nonnil", 3, "p"},
		{"E:req-nil-trusted", 3, "r"},
		{"E:loop-req-restores", 5, "p"},
		{"E:bare-assert-control", 4, "p"},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "testify_require_refinement_oracle",
			Doc:  "independent oracle for testify/require post-call refinements",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(reqrefine): %v", err)
	}

	wantEligible := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligible = append(wantEligible, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligible)
	gotEligible := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligible = append(gotEligible, res.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("reqrefine eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("reqrefine report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:post-req-notnil"):  "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-req-notnilf"):  "already guarded by dominating nil check",
		lineOf("I:post-recv-notnil"): "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-recv-notnil"):  "already guarded by dominating nil check",
		lineOf("I:fwd-req-noerr"):    "pointer from error-checked (T, error) call",
		lineOf("I:post-req-noerr"):   "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-recv-noerr"):   "pointer from error-checked (T, error) call",
		lineOf("I:post-req-nilerr"):  "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-req-nilerr"):   "pointer from error-checked (T, error) call",
		lineOf("I:post-req-true"):    "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-recv-true"):    "already guarded by dominating nil check",
		lineOf("I:post-req-false"):   "subsequent dereference independently nil-guarded",
		lineOf("I:fwd-recv-false"):   "already guarded by dominating nil check",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("reqrefine Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("reqrefine Ineligible line %d (%q) reason = %q, want %q",
				line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("reqrefine Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestEnclosingContinuationAndLoopBackEdgeOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/enclosingeval\n\ngo 1.24\n")

	srcLines := []string{
		`package enclosingeval`,
		``,
		`type S struct {`,
		`	X    int`,
		`	Name string`,
		`}`,
		`type Marshaler struct {`,
		`	Pool *S`,
		`}`,
		`func nextS() *S { return nil }`,
		``,
		// 1. Switch branch guard with exiting default -> continuation return s.Name is Eligible & Detected.
		`func SwitchCaseGuardToContinuation(k int, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // G:switch-cont`,
		`			return ""`,
		`		}`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name // D:switch-cont`,
		`}`,
		``,
		// 2. If-else guard where else exits early -> continuation return s.Name is Eligible & Detected.
		`func IfElseExitGuardToContinuation(c bool, s *S) string {`,
		`	if c {`,
		`		if s == nil { // G:ifelse-exit`,
		`			return ""`,
		`		}`,
		`	} else {`,
		`		return ""`,
		`	}`,
		`	return s.Name // D:ifelse-exit`,
		`}`,
		``,
		// 3. If-else guard where else assigns guaranteed non-nil -> continuation return s.Name is Eligible & Detected.
		`func IfElseReassignNonNilGuardToContinuation(c bool, s *S) string {`,
		`	if c {`,
		`		if s == nil { // G:ifelse-nonnil`,
		`			return ""`,
		`		}`,
		`	} else {`,
		`		s = &S{Name: "default"}`,
		`	}`,
		`	return s.Name // D:ifelse-nonnil`,
		`}`,
		``,
		// 4. Negative control: sibling implicit else falls through WITHOUT guarding s -> Ineligible!
		`func NonSoleSiblingFallthroughNegative(c bool, s *S) {`,
		`	if c {`,
		`		if s == nil { // I:sibling-fallthrough`,
		`			return`,
		`		}`,
		`	}`,
		`	_ = s.X`,
		`}`,
		``,
		// 5. Negative control: connect-go protocol_connect.go correlated-bool shape -> Ineligible!
		`func CorrelatedBoolSiblingFallthroughNegative(m *Marshaler, isTooBig bool) {`,
		`	if m == nil { // G:corr-outer-m`,
		`		return`,
		`	}`,
		`	if isTooBig && m.Pool == nil { // D:corr-outer-m`,
		`		return`,
		`	}`,
		`	if !isTooBig {`,
		`		if m.Pool == nil { // I:corr-sibling-fallthrough`,
		`			return`,
		`		}`,
		`	}`,
		`	_ = m.Pool.Name`,
		`}`,
		``,
		// 6. Negative control: earlier unguarded break inside same switch case -> Ineligible!
		`func SiblingBreakBeforeGuardNegative(k int, early bool, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if early {`,
		`			break`,
		`		}`,
		`		if s == nil { // I:sibling-break-before`,
		`			return ""`,
		`		}`,
		`	default:`,
		`		return ""`,
		`	}`,
		`	return s.Name`,
		`}`,
		``,
		// 7. Switch fallthrough: positive control (case s != nil direct entry safe) vs negative control (case 2 unguarded).
		`func SwitchFallthroughDirectEntrySafePositive(flag bool, s *S) string {`,
		`	switch {`,
		`	case flag:`,
		`		if s == nil { // G:fallthrough-safe`,
		`			return ""`,
		`		}`,
		`		fallthrough`,
		`	case s != nil:`,
		`		return s.Name // D:fallthrough-safe`,
		`	}`,
		`	return ""`,
		`}`,
		``,
		`func SwitchFallthroughDirectEntryUnguardedNegative(k int, s *S) string {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // I:fallthrough-unguarded`,
		`			return ""`,
		`		}`,
		`		fallthrough`,
		`	case 2:`,
		`		return s.Name`,
		`	}`,
		`	return ""`,
		`}`,
		``,
		// 8. Continuation closure deref records allowedLitSpans cleanly and is Eligible & Detected.
		`func SwitchGuardToContinuationClosure(k int, s *S) {`,
		`	switch k {`,
		`	case 1:`,
		`		if s == nil { // G:cont-closure`,
		`			return`,
		`		}`,
		`	default:`,
		`		return`,
		`	}`,
		`	func() {`,
		`		_ = s.Name // D:cont-closure`,
		`	}()`,
		`}`,
		``,
		// 9. Loop back-edge positive (with pre-loop guard) & negative (without pre-loop guard).
		`func LoopBackEdgeBothGuardsEligible(p *S) {`,
		`	if p == nil { // G:loop-pre`,
		`		return`,
		`	}`,
		`	for {`,
		`		_ = p.X // D:loop-both`,
		`		p = nextS()`,
		`		if p == nil { // G:loop-tail`,
		`			return`,
		`		}`,
		`	}`,
		`}`,
		``,
		`func LoopBackEdgeNoPreGuardNegative(p *S) {`,
		`	for {`,
		`		_ = p.X`,
		`		p = nextS()`,
		`		if p == nil { // I:loop-no-preguard`,
		`			return`,
		`		}`,
		`	}`,
		`}`,
		``,
		// 10. Conditioned loop tail guard protecting post-loop continuation deref (when pre-loop is guarded).
		`func ConditionedLoopGuardToPostLoopEligible(p *S, cond bool) int {`,
		`	if p == nil { // G:condloop-pre`,
		`		return 0`,
		`	}`,
		`	for cond {`,
		`		p = nextS()`,
		`		if p == nil { // G:condloop-inner`,
		`			return 0`,
		`		}`,
		`	}`,
		`	return p.X // D:condloop-both`,
		`}`,
		``,
		// 11. Loop header deref (`for p.X > 0`) guarded before loop vs unguarded before loop.
		`func LoopHeaderDerefWithPreGuardEligible(p *S) {`,
		`	if p == nil { // G:hdr-pre`,
		`		return`,
		`	}`,
		`	for p.X > 0 { // D:hdr-both`,
		`		p = nextS()`,
		`		if p == nil { // G:hdr-tail`,
		`			return`,
		`		}`,
		`	}`,
		`}`,
		``,
		// 12. Range-value guard overwritten on next iteration header -> Ineligible (reassigned before dereference).
		`func RangeHeaderReassignsValueNegative(items []*S, flag bool) {`,
		`	for _, v := range items {`,
		`		if flag {`,
		`			_ = v.X`,
		`		}`,
		`		if v == nil { // I:range-val-reassign`,
		`			return`,
		`		}`,
		`	}`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "enclosingeval.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}
	colOf := func(line int, tokenStr string) int {
		idx := strings.Index(srcLines[line-1], tokenStr)
		if idx < 0 {
			t.Fatalf("token %q not found on line %d (%q)", tokenStr, line, srcLines[line-1])
		}
		return idx + 1
	}

	type oracleRule struct {
		guardMarker string
		diagMarker  string
		diagToken   string
		target      string
	}
	ruleSpecs := []oracleRule{
		{"G:switch-cont", "D:switch-cont", "s.Name", "s"},
		{"G:ifelse-exit", "D:ifelse-exit", "s.Name", "s"},
		{"G:ifelse-nonnil", "D:ifelse-nonnil", "s.Name", "s"},
		{"G:corr-outer-m", "D:corr-outer-m", "m.Pool", "m"},
		{"G:fallthrough-safe", "D:fallthrough-safe", "s.Name", "s"},
		{"G:cont-closure", "D:cont-closure", "s.Name", "s"},
		{"G:loop-pre", "D:loop-both", "p.X", "p"},
		{"G:loop-tail", "D:loop-both", "p.X", "p"},
		{"G:condloop-pre", "D:condloop-both", "p.X", "p"},
		{"G:condloop-inner", "D:condloop-both", "p.X", "p"},
		{"G:hdr-pre", "D:hdr-both", "p.X", "p"},
		{"G:hdr-tail", "D:hdr-both", "p.X", "p"},
	}

	type resolvedRule struct {
		guardLine int
		diagLine  int
		diagCol   int
		target    string
	}
	rules := make([]resolvedRule, 0, len(ruleSpecs))
	wantEligible := make([]int, 0, len(ruleSpecs))
	for _, sp := range ruleSpecs {
		gl := lineOf(sp.guardMarker)
		dl := lineOf(sp.diagMarker)
		dc := colOf(dl, sp.diagToken)
		rules = append(rules, resolvedRule{
			guardLine: gl,
			diagLine:  dl,
			diagCol:   dc,
			target:    sp.target,
		})
		wantEligible = append(wantEligible, gl)
	}
	slices.Sort(wantEligible)

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "enclosing_and_backedge_oracle",
			Doc:  "independent oracle for enclosing continuations and loop back-edges",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						if mutatedLines[r.guardLine] {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  fmt.Sprintf("unguarded use of pointer %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(enclosingeval): %v", err)
	}

	gotEligible := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligible = append(gotEligible, res.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("enclosingeval eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(wantEligible) || rep.Detected != len(wantEligible) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("enclosingeval report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:sibling-fallthrough"):      "non-dominating branch guard: sibling path reaches use unguarded",
		lineOf("I:corr-sibling-fallthrough"): "non-dominating branch guard: sibling path reaches use unguarded",
		lineOf("I:sibling-break-before"):     "non-dominating branch guard: sibling path reaches use unguarded",
		lineOf("I:fallthrough-unguarded"):    "non-dominating branch guard: sibling path reaches use unguarded",
		lineOf("I:loop-no-preguard"):         "non-dominating branch guard: sibling path reaches use unguarded",
		lineOf("I:range-val-reassign"):       "reassigned before dereference",
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("enclosingeval Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("enclosingeval Ineligible line %d (%q) reason = %q, want %q",
				line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}
	if rep.Unsupported != 1 || rep.UnsupportedByReason["compound-condition"] != 1 {
		t.Errorf("enclosingeval Unsupported = %d (%v), want 1 (compound-condition=1)", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestGotoFailUntrackedControlFlowNotMaskedAsIneligible(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/gotofail\n\ngo 1.24\n")

	srcLines := []string{
		`package gotofail`,
		``,
		`type P struct {`,
		`	X int`,
		`	Y int`,
		`}`,
		``,
		// 1. Exact regression snippet: `if err != nil || p == nil { goto fail }` must NOT mask first guard as Ineligible.
		`func GotoFailCompoundNilCheck(p *P, err error) int {`,
		`	if p == nil { // U:goto-fail-compound`,
		`		return 0`,
		`	}`,
		`	if err != nil || p == nil {`,
		`		goto fail`,
		`	}`,
		`	return p.X`,
		`fail:`,
		`	return p.Y`,
		`}`,
		``,
		// 2. Direct nil check jumping to goto fail must also be Unsupported[untracked-control-flow], not Ineligible.
		`func GotoFailDirectNilCheck(p *P) int {`,
		`	if p == nil { // U:goto-fail-direct`,
		`		return 0`,
		`	}`,
		`	if p == nil {`,
		`		goto fail`,
		`	}`,
		`	return p.X`,
		`fail:`,
		`	return p.Y`,
		`}`,
		``,
		// 3. Goto before a subsequent returning nil check must still report Unsupported[untracked-control-flow].
		`func GotoBeforeSubsequentReturnGuard(p *P, cond bool) int {`,
		`	if p == nil { // U:goto-before-return`,
		`		return 0`,
		`	}`,
		`	if cond {`,
		`		goto fail`,
		`	}`,
		`	if p == nil { // I:second-return-guard`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`fail:`,
		`	return p.Y`,
		`}`,
		``,
		// 4. Closure-only post-use behind goto fail must report Unsupported[untracked-control-flow], not Ineligible.
		`func GotoFailClosureOnlyUse(p *P, err error) {`,
		`	if p == nil { // U:goto-fail-closure`,
		`		return`,
		`	}`,
		`	if err != nil || p == nil {`,
		`		goto fail`,
		`	}`,
		`	return`,
		`fail:`,
		`	go func() {`,
		`		_ = p.Y`,
		`	}()`,
		`	p = nil`,
		`}`,
		``,
		// 5. Positive control: non-goto returning nil check remains Ineligible ("redundant before subsequent nil check").
		`func NonGotoSubsequentReturnGuardRemainsIneligible(p *P, err error) int {`,
		`	if p == nil { // I:redundant-non-goto`,
		`		return 0`,
		`	}`,
		`	if err != nil || p == nil {`,
		`		return 1`,
		`	}`,
		`	return p.X`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "gotofail.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(gotofail): %v", err)
	}
	if len(targets) != 0 {
		t.Fatalf("gotofail targets = %+v, want empty", targets)
	}

	ineligByLine := make(map[int]string, len(ineligible))
	for _, ig := range ineligible {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	wantInelig := map[int]string{
		lineOf("I:second-return-guard"): "already guarded by dominating nil check",
		lineOf("I:redundant-non-goto"):  "redundant before subsequent nil check",
	}
	if len(ineligByLine) != len(wantInelig) {
		t.Fatalf("gotofail ineligible = %+v, want %v", ineligible, wantInelig)
	}
	for ln, want := range wantInelig {
		if got := ineligByLine[ln]; got != want {
			t.Errorf("gotofail line %d ineligible reason = %q, want %q", ln, got, want)
		}
	}

	// All 4 goto-fail guards (lines U:goto-fail-compound, U:goto-fail-direct, U:goto-before-return, U:goto-fail-closure)
	// must be classified as Unsupported[untracked-control-flow] (never masked as Ineligible).
	if got := unsupported[unsupportedUntrackedControlFlow]; got != 4 {
		t.Errorf("gotofail unsupported[untracked-control-flow] = %d, want 4 (all=%v)", got, unsupported)
	}
	// Plus the inner `if err != nil || p == nil { goto fail }` / `{ return 1 }` (3 compound-condition)
	// and `if p == nil { goto fail }` (1 non-return-exit).
	if got := unsupported["compound-condition"]; got != 3 {
		t.Errorf("gotofail unsupported[compound-condition] = %d, want 3 (all=%v)", got, unsupported)
	}
	if got := unsupported["non-return-exit"]; got != 1 {
		t.Errorf("gotofail unsupported[non-return-exit] = %d, want 1 (all=%v)", got, unsupported)
	}
}

func TestConvergingPostGuardEnclosingPathsOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/convergepaths\n\ngo 1.24\n")

	srcLines := []string{
		`package convergepaths`,
		``,
		`type S struct {`,
		`	X int`,
		`}`,
		`func lookup() *S { return nil }`,
		`func mutate(pp **S) { *pp = nil }`,
		``,
		// 1. Switch: reassign+break converges with clean fallthrough -> single invalidated postUse -> baseline Ineligible.
		`func SwitchReassignBreakConverge(k int, a bool, p *S) int {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // B:sw-reassign-break`,
		`			return 0`,
		`		}`,
		`		if a {`,
		`			p = lookup()`,
		`			break`,
		`		}`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X // U:sw-reassign-break`,
		`}`,
		``,
		// 2. Switch: mutate(&p)+break converges with clean fallthrough -> single invalidated postUse (no duplicate!) -> baseline Ineligible.
		`func SwitchMutateBreakConverge(k int, a bool, p *S) int {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // B:sw-mutate-break`,
		`			return 0`,
		`		}`,
		`		if a {`,
		`			mutate(&p)`,
		`			break`,
		`		}`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X // U:sw-mutate-break`,
		`}`,
		``,
		// 3. Select: reassign+break converges with clean fallthrough -> single invalidated postUse -> baseline Ineligible.
		`func SelectReassignBreakConverge(ch <-chan struct{}, a bool, p *S) int {`,
		`	select {`,
		`	case <-ch:`,
		`		if p == nil { // B:sel-reassign-break`,
		`			return 0`,
		`		}`,
		`		if a {`,
		`			p = lookup()`,
		`			break`,
		`		}`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X // U:sel-reassign-break`,
		`}`,
		``,
		// 4. Select: mutate(&p)+break converges with clean fallthrough -> single invalidated postUse -> baseline Ineligible.
		`func SelectMutateBreakConverge(ch <-chan struct{}, a bool, p *S) int {`,
		`	select {`,
		`	case <-ch:`,
		`		if p == nil { // B:sel-mutate-break`,
		`			return 0`,
		`		}`,
		`		if a {`,
		`			mutate(&p)`,
		`			break`,
		`		}`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X // U:sel-mutate-break`,
		`}`,
		``,
		// 5. Loop breaks: reassign+break converges with clean break -> single invalidated postUse -> baseline Ineligible.
		`func LoopBreakReassignConverge(a bool, p *S) int {`,
		`	for {`,
		`		if p == nil { // B:loop-reassign-break`,
		`			return 0`,
		`		}`,
		`		if a {`,
		`			p = lookup()`,
		`			break`,
		`		}`,
		`		break`,
		`	}`,
		`	return p.X // U:loop-reassign-break`,
		`}`,
		``,
		// 6. Loop breaks: mutate(&p)+break converges with clean break -> single invalidated postUse -> baseline Ineligible.
		`func LoopBreakMutateConverge(a bool, p *S) int {`,
		`	for {`,
		`		if p == nil { // B:loop-mutate-break`,
		`			return 0`,
		`		}`,
		`		if a {`,
		`			mutate(&p)`,
		`			break`,
		`		}`,
		`		break`,
		`	}`,
		`	return p.X // U:loop-mutate-break`,
		`}`,
		``,
		// 7. Loop back-edge: reassign+continue converges with clean fallthrough -> single invalidated postUse -> baseline Ineligible.
		`func LoopBackEdgeContinueReassignConverge(a bool, p *S) {`,
		`	if p == nil { // B:loop-cont-reassign-pre`,
		`		return`,
		`	}`,
		`	for {`,
		`		_ = p.X // U:loop-cont-reassign`,
		`		p = lookup()`,
		`		if p == nil { // B:loop-cont-reassign-tail`,
		`			return`,
		`		}`,
		`		if a {`,
		`			p = lookup()`,
		`			continue`,
		`		}`,
		`	}`,
		`}`,
		``,
		// 8. Loop back-edge: mutate(&p)+continue converges with clean fallthrough -> single invalidated postUse -> baseline Ineligible.
		`func LoopBackEdgeContinueMutateConverge(a bool, p *S) {`,
		`	if p == nil { // B:loop-cont-mutate-pre`,
		`		return`,
		`	}`,
		`	for {`,
		`		_ = p.X // U:loop-cont-mutate`,
		`		p = lookup()`,
		`		if p == nil { // B:loop-cont-mutate-tail`,
		`			return`,
		`		}`,
		`		if a {`,
		`			mutate(&p)`,
		`			continue`,
		`		}`,
		`	}`,
		`}`,
		``,
		// 9. Conditioned loop: normal loop exit converges with reassign+break at post-loop continuation -> single invalidated postUse.
		`func ConditionedLoopExitAndBreakReassignConverge(cond, a bool, p *S) int {`,
		`	if p == nil { // B:condloop-break-pre`,
		`		return 0`,
		`	}`,
		`	for cond {`,
		`		p = lookup()`,
		`		if p == nil { // B:condloop-break-tail`,
		`			return 0`,
		`		}`,
		`		if a {`,
		`			p = lookup()`,
		`			break`,
		`		}`,
		`	}`,
		`	return p.X // U:condloop-break`,
		`}`,
		``,
		// 10. Positive control: reassign to guaranteed non-nil `&S{}` + break converges with clean fallthrough -> Eligible & Detected!
		`func SwitchReassignNonNilBreakRemainsEligible(k int, a bool, p *S) int {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // G:sw-nonnil-break`,
		`			return 0`,
		`		}`,
		`		if a {`,
		`			p = &S{X: 1}`,
		`			break`,
		`		}`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X // D:sw-nonnil-break`,
		`}`,
		``,
		// 11. Control: stopped-by-guard escaping break where else exits -> Ineligible ("subsequent dereference independently nil-guarded").
		`func SwitchGuardedBreakIndependentlyGuarded(k int, p *S) int {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // I:sw-guarded-break`,
		`			return 0`,
		`		}`,
		`		if p != nil {`,
		`			break`,
		`		} else {`,
		`			return 0`,
		`		}`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "convergepaths.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}
	colOf := func(line int, tok string) int {
		idx := strings.Index(srcLines[line-1], tok)
		if idx < 0 {
			t.Fatalf("token %q not found on line %d (%q)", tok, line, srcLines[line-1])
		}
		return idx + 1
	}

	// Step 1: Inspect raw findGuardTargets to verify each converging guard records
	// EXACTLY ONE postUse at the continuation with the expected invalidated flag.
	targets, rawInelig, rawUnsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(convergepaths): %v", err)
	}
	if len(rawUnsupported) != 0 {
		t.Fatalf("convergepaths rawUnsupported = %v, want empty", rawUnsupported)
	}
	targetByLine := make(map[int]guardTarget, len(targets))
	for _, tgt := range targets {
		targetByLine[tgt.site.Line] = tgt
	}
	expectPostUse := []struct {
		guardMarker string
		useMarker   string
		wantInval   bool
	}{
		{"B:sw-reassign-break", "U:sw-reassign-break", true},
		{"B:sw-mutate-break", "U:sw-mutate-break", true},
		{"B:sel-reassign-break", "U:sel-reassign-break", true},
		{"B:sel-mutate-break", "U:sel-mutate-break", true},
		{"B:loop-reassign-break", "U:loop-reassign-break", true},
		{"B:loop-mutate-break", "U:loop-mutate-break", true},
		{"B:loop-cont-reassign-pre", "U:loop-cont-reassign", true},
		{"B:loop-cont-reassign-tail", "U:loop-cont-reassign", true},
		{"B:loop-cont-mutate-pre", "U:loop-cont-mutate", true},
		{"B:loop-cont-mutate-tail", "U:loop-cont-mutate", true},
		{"B:condloop-break-pre", "U:condloop-break", true},
		{"B:condloop-break-tail", "U:condloop-break", true},
		{"G:sw-nonnil-break", "D:sw-nonnil-break", false},
	}
	for _, tc := range expectPostUse {
		gl := lineOf(tc.guardMarker)
		ul := lineOf(tc.useMarker)
		tgt, ok := targetByLine[gl]
		if !ok {
			t.Fatalf("guard %s (line %d) missing from findGuardTargets (ineligible=%+v)", tc.guardMarker, gl, rawInelig)
		}
		if len(tgt.postUses) != 1 {
			t.Fatalf("guard %s (line %d) postUses len = %d (%+v), want 1 (must join converging paths without duplicates)",
				tc.guardMarker, gl, len(tgt.postUses), tgt.postUses)
		}
		if tgt.postUses[0].line != ul || tgt.postUses[0].invalidated != tc.wantInval {
			t.Errorf("guard %s (line %d) postUses[0] = (line=%d, invalidated=%v), want (line=%d, invalidated=%v)",
				tc.guardMarker, gl, tgt.postUses[0].line, tgt.postUses[0].invalidated, ul, tc.wantInval)
		}
	}

	// Step 2: Run full guard deletion with an independent -strict [R-JOIN] oracle
	// that reports every baseline-invalidated continuation deref AND reports the
	// positive control only when its guard is deleted.
	baselineUseMarkers := []string{
		"U:sw-reassign-break",
		"U:sw-mutate-break",
		"U:sel-reassign-break",
		"U:sel-mutate-break",
		"U:loop-reassign-break",
		"U:loop-mutate-break",
		"U:loop-cont-reassign",
		"U:loop-cont-mutate",
		"U:condloop-break",
	}
	posGuardLine := lineOf("G:sw-nonnil-break")
	posUseLine := lineOf("D:sw-nonnil-break")
	posUseCol := colOf(posUseLine, "p.X")

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "converging_enclosing_oracle",
			Doc:  "reports baseline [R-JOIN] invalidated continuation derefs and deleted non-nil control",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, um := range baselineUseMarkers {
						ul := lineOf(um)
						uc := colOf(ul, "p.X")
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(ul) + token.Pos(uc-1),
							Category: nilguard.CategoryUnguardedPointer,
							Message:  `unguarded use of pointer "p"`,
						})
					}
					if mutatedLines[posGuardLine] {
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(posUseLine) + token.Pos(posUseCol-1),
							Category: nilguard.CategoryUnguardedPointer,
							Message:  `unguarded use of pointer "p"`,
						})
					}
				}
				return nil, nil
			},
		}, nil
	}

	oracleRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(oracle): %v", err)
	}
	if oracleRep.TotalGuards != 1 || oracleRep.Detected != 1 || oracleRep.Missed != 0 ||
		oracleRep.BaselineConflicts != 0 || oracleRep.Errors != 0 || oracleRep.RecallRate != 1.0 {
		t.Fatalf("convergepaths oracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v ineligible=%+v",
			oracleRep.TotalGuards, oracleRep.Detected, oracleRep.Missed, oracleRep.BaselineConflicts, oracleRep.Errors, oracleRep.RecallRate,
			oracleRep.Results, oracleRep.IneligibleGuards)
	}
	if oracleRep.Results[0].Site.Line != posGuardLine {
		t.Errorf("eligible guard line = %d, want %d", oracleRep.Results[0].Site.Line, posGuardLine)
	}
	ineligByLine := make(map[int]string, len(oracleRep.IneligibleGuards))
	for _, ig := range oracleRep.IneligibleGuards {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	for _, tc := range expectPostUse {
		if !tc.wantInval {
			continue
		}
		gl := lineOf(tc.guardMarker)
		if got := ineligByLine[gl]; got != "already reported in baseline" {
			t.Errorf("guard %s (line %d) ineligible reason = %q, want %q", tc.guardMarker, gl, got, "already reported in baseline")
		}
	}
	if got := ineligByLine[lineOf("I:sw-guarded-break")]; got != "subsequent dereference independently nil-guarded" {
		t.Errorf("I:sw-guarded-break reason = %q, want %q", got, "subsequent dereference independently nil-guarded")
	}

	// Step 3: Also verify against the real analyzer that there are zero errors or
	// baseline conflicts and that the single-guard non-nil control is detected.
	realRep, err := RunGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("RunGuardDeletionPackages(real): %v", err)
	}
	if realRep.BaselineConflicts != 0 || realRep.Errors != 0 {
		t.Fatalf("RunGuardDeletionPackages(real) = Conflicts:%d Errors:%d; results=%+v",
			realRep.BaselineConflicts, realRep.Errors, realRep.Results)
	}
	foundPosDetected := false
	for _, r := range realRep.Results {
		if r.Site.Line == posGuardLine && r.Detected {
			foundPosDetected = true
			break
		}
	}
	if !foundPosDetected {
		t.Errorf("RunGuardDeletionPackages(real) did not detect positive control at line %d; results=%+v", posGuardLine, realRep.Results)
	}
}

func TestClassifyUnsupportedGuardEnclosingAndGotoAccounting(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/unsupportedacct\n\ngo 1.24\n")

	srcLines := []string{
		`package unsupportedacct`,
		``,
		`type User struct {`,
		`	X    int`,
		`	Name string`,
		`}`,
		`type Box struct {`,
		`	U *User`,
		`}`,
		``,
		// 1. Exact regression snippet 1: guard inside `if c` escaping via `goto use` where `use:` derefs p.X -> Unsupported[untracked-control-flow].
		`func GotoEnclosingTarget(c bool, p *User) int {`,
		`	if c {`,
		`		if p == nil { // U:goto-enclosing`,
		`			return 0`,
		`		}`,
		`		goto use`,
		`	}`,
		`	return 0`,
		`use:`,
		`	return p.X`,
		`}`,
		``,
		// 2. Exact regression snippet 2: guard inside `if c` followed by enclosing continuation `b := Box{U: p}; return b.U.Name` -> Unsupported[untracked-subsequent-use].
		`func BoxEnclosingContinuation(c bool, p *User) string {`,
		`	if c {`,
		`		if p == nil { // U:box-enclosing`,
		`			return ""`,
		`		}`,
		`	} else {`,
		`		return ""`,
		`	}`,
		`	b := Box{U: p}`,
		`	return b.U.Name`,
		`}`,
		``,
		// 3. Enclosing continuation itself escapes via `goto use` where `use:` derefs p.X -> Unsupported[untracked-control-flow].
		`func EnclosingContinuationGoto(a, b bool, p *User) int {`,
		`	if a {`,
		`		if b {`,
		`			if p == nil { // U:cont-goto`,
		`				return 0`,
		`			}`,
		`		} else {`,
		`			return 0`,
		`		}`,
		`		goto use`,
		`	}`,
		`	return 0`,
		`use:`,
		`	return p.X`,
		`}`,
		``,
		// 4. Chained goto (`goto step1` -> `step1: goto step2` -> `step2: return p.X`) -> Unsupported[untracked-control-flow].
		`func ChainedGotoTarget(c bool, p *User) int {`,
		`	if c {`,
		`		if p == nil { // U:chained-goto`,
		`			return 0`,
		`		}`,
		`		goto step1`,
		`	}`,
		`	return 0`,
		`step1:`,
		`	goto step2`,
		`step2:`,
		`	return p.X`,
		`}`,
		``,
		// 5. Backward goto to earlier label mentioning p -> Unsupported[untracked-control-flow].
		`func BackwardGotoTarget(c, flag bool, p *User) int {`,
		`retry:`,
		`	if flag {`,
		`		return p.X`,
		`	}`,
		`	if c {`,
		`		if p == nil { // U:backward-goto`,
		`			return 0`,
		`		}`,
		`		goto retry`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 6. Loop enclosing continuation mentioning p in composite literal -> Unsupported[untracked-subsequent-use].
		`func LoopEnclosingBoxMention(items []int, p *User) Box {`,
		`	for _, x := range items {`,
		`		_ = x`,
		`		if p == nil { // U:loop-box`,
		`			return Box{}`,
		`		}`,
		`	}`,
		`	return Box{U: p}`,
		`}`,
		``,
		// 7. Negative control: goto target `done: return 1` never references p (even though p was checked earlier).
		`func GotoDoneNoMentionNegative(c bool, p *User) int {`,
		`	if c {`,
		`		if p == nil { // N:goto-no-mention`,
		`			return 0`,
		`		}`,
		`		goto done`,
		`	}`,
		`	return 0`,
		`done:`,
		`	return 1`,
		`}`,
		``,
		// 8. Negative control: local `goto cleanup` exits early inside `if c`, never reaching outer `return p.X`.
		`func LocalGotoExitsBeforeOuterUseNegative(c bool, p *User) int {`,
		`	if c {`,
		`		if p == nil { // N:local-goto-exit`,
		`			return 0`,
		`		}`,
		`		goto cleanup`,
		`	cleanup:`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 9. Negative control: infinite loop with only the guard itself (must not self-match guardStmt).
		`func InfiniteLoopSelfGuardOnlyNegative(p *User) {`,
		`	for {`,
		`		if p == nil { // N:loop-self-only`,
		`			return`,
		`		}`,
		`	}`,
		`}`,
		``,
		// 10. Negative control: loop-body-local variable checked and never used afterward (cobra/flag_groups.go:114 shape).
		`func LoopLocalExistenceCheckOnlyNegative(items []int, lookup func(int) *User) bool {`,
		`	for _, x := range items {`,
		`		f := lookup(x)`,
		`		if f == nil { // N:loop-local-only`,
		`			return false`,
		`		}`,
		`	}`,
		`	return true`,
		`}`,
		``,
		// 11. Negative control: loop-body-local map index key dies on back-edge.
		`func LoopLocalIndexKeyOnlyNegative(items []int, m map[int]*User) bool {`,
		`	for _, x := range items {`,
		`		k := x + 1`,
		`		if m[k] == nil { // N:loop-local-key`,
		`			return false`,
		`		}`,
		`	}`,
		`	return true`,
		`}`,
		``,
		// 12. Switch fallthrough and break reaching enclosing Box{U: p} -> Unsupported[untracked-subsequent-use].
		`func SwitchFallthroughAndBreakBoxMention(k int, flag bool, p *User) Box {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // U:switch-fallthrough-box`,
		`			return Box{}`,
		`		}`,
		`		if flag {`,
		`			break`,
		`		}`,
		`		fallthrough`,
		`	case 2:`,
		`		_ = 1`,
		`	default:`,
		`		return Box{}`,
		`	}`,
		`	return Box{U: p}`,
		`}`,
		``,
		// 13. For-loop back-edge continue reaching pre-guard Box{U: p} -> Unsupported[untracked-subsequent-use].
		`func ForLoopContinueBackEdgeBoxMention(flag bool, p *User) {`,
		`	for true {`,
		`		if flag {`,
		`			_ = Box{U: p}`,
		`		}`,
		`		if p == nil { // U:for-cont-box`,
		`			return`,
		`		}`,
		`		continue`,
		`	}`,
		`}`,
		``,
		// 14. Goto into label nested across block/else/switch/type-switch/select/for/range falling out to return p.X -> Unsupported[untracked-control-flow].
		`func GotoNestedBlockFallsThroughToUse(c, d bool, k int, anyV any, ch <-chan int, p *User) int {`,
		`	if c {`,
		`		if p == nil { // U:goto-nested-fallthrough`,
		`			return 0`,
		`		}`,
		`		goto resume`,
		`	} else if d {`,
		`		switch k {`,
		`		case 1:`,
		`			_ = 1`,
		`		}`,
		`		switch anyV.(type) {`,
		`		case int:`,
		`			_ = 1`,
		`		}`,
		`		select {`,
		`		case <-ch:`,
		`			_ = 1`,
		`		default:`,
		`			_ = 2`,
		`		}`,
		`		for i := 0; i < 1; i++ {`,
		`			_ = i`,
		`		}`,
		`		for range []int{1} {`,
		`			_ = 1`,
		`		}`,
		`	} else {`,
		`		{`,
		`			_ = 1`,
		`		}`,
		`	}`,
		`resume:`,
		`	_ = 1`,
		`	return p.X`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "unsupportedacct.go"), src)

	targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(unsupportedacct): %v", err)
	}
	if len(targets) != 0 {
		t.Fatalf("unsupportedacct targets = %+v, want empty", targets)
	}
	if len(ineligible) != 5 {
		t.Fatalf("unsupportedacct ineligible = %+v, want 5 no-subsequent-use controls", ineligible)
	}
	for _, ig := range ineligible {
		if ig.Reason != ineligibleNoSubsequentUse {
			t.Errorf("unsupportedacct ineligible %+v reason = %q, want %q", ig.Site, ig.Reason, ineligibleNoSubsequentUse)
		}
	}
	// 5 goto guards (U:goto-enclosing, U:cont-goto, U:chained-goto, U:backward-goto, U:goto-nested-fallthrough)
	if got := unsupported[unsupportedUntrackedControlFlow]; got != 5 {
		t.Errorf("unsupported[untracked-control-flow] = %d, want 5 (all=%v)", got, unsupported)
	}
	// 4 enclosing-continuation untracked-subsequent-use guards (U:box-enclosing, U:loop-box, U:switch-fallthrough-box, U:for-cont-box)
	if got := unsupported["untracked-subsequent-use"]; got != 4 {
		t.Errorf("unsupported[untracked-subsequent-use] = %d, want 4 (all=%v)", got, unsupported)
	}
	totalUnsupported := 0
	for _, n := range unsupported {
		totalUnsupported += n
	}
	if totalUnsupported != 9 {
		t.Errorf("total unsupported = %d (%v), want 9 (5 negative controls must remain excluded)", totalUnsupported, unsupported)
	}
}

func TestNestedLoopsSiblingExitAndPostLoopRedundancyOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/nestedloops\n\ngo 1.24\n")

	srcLines := []string{
		`package nestedloops`,
		``,
		`type S struct {`,
		`	X int`,
		`}`,
		`func nextS() *S { return nil }`,
		``,
		// 1. Nested for-loop inside if: BOTH outer and inner-loop guards Eligible & Detected.
		`func NestedForInIfEligible(p *S, c, cond bool) int {`,
		`	if p == nil { // G:if-for-outer`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		for cond {`,
		`			p = nextS()`,
		`			if p == nil { // G:if-for-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	return p.X // D:if-for`,
		`}`,
		``,
		// 2. Redundant post-loop guard after nested for-loop inside if -> Ineligible ("already guarded by dominating nil check").
		`func NestedForInIfRedundantPostLoop(p *S, c, cond bool) int {`,
		`	if p == nil { // I:if-for-red-outer`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		for cond {`,
		`			p = nextS()`,
		`			if p == nil { // I:if-for-red-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	if p == nil { // I:if-for-red-post`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 3. Nested range-loop inside if: BOTH outer and inner guards Eligible & Detected.
		`func NestedRangeInIfEligible(p *S, c bool, xs []int) int {`,
		`	if p == nil { // G:if-range-outer`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		for _, x := range xs {`,
		`			_ = x`,
		`			p = nextS()`,
		`			if p == nil { // G:if-range-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	return p.X // D:if-range`,
		`}`,
		``,
		// 4. Redundant post-loop guard after nested range-loop inside if -> Ineligible ("already guarded by dominating nil check").
		`func NestedRangeInIfRedundantPostLoop(p *S, c bool, xs []int) int {`,
		`	if p == nil { // I:if-range-red-outer`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		for _, x := range xs {`,
		`			_ = x`,
		`			p = nextS()`,
		`			if p == nil { // I:if-range-red-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	if p == nil { // I:if-range-red-post`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 5. Nested for-loop inside switch: BOTH outer and inner guards Eligible & Detected.
		`func NestedForInSwitchEligible(p *S, k int, cond bool) int {`,
		`	if p == nil { // G:sw-for-outer`,
		`		return 0`,
		`	}`,
		`	switch k {`,
		`	case 1:`,
		`		for cond {`,
		`			p = nextS()`,
		`			if p == nil { // G:sw-for-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	return p.X // D:sw-for`,
		`}`,
		``,
		// 6. Redundant post-loop guard after nested for-loop inside switch -> Ineligible ("already guarded by dominating nil check").
		`func NestedForInSwitchRedundantPostLoop(p *S, k int, cond bool) int {`,
		`	if p == nil { // I:sw-for-red-outer`,
		`		return 0`,
		`	}`,
		`	switch k {`,
		`	case 1:`,
		`		for cond {`,
		`			p = nextS()`,
		`			if p == nil { // I:sw-for-red-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	if p == nil { // I:sw-for-red-post`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 7. Nested for-loop inside select: BOTH outer and inner guards Eligible & Detected.
		`func NestedForInSelectEligible(p *S, ch <-chan struct{}, cond bool) int {`,
		`	if p == nil { // G:sel-for-outer`,
		`		return 0`,
		`	}`,
		`	select {`,
		`	case <-ch:`,
		`		for cond {`,
		`			p = nextS()`,
		`			if p == nil { // G:sel-for-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	default:`,
		`	}`,
		`	return p.X // D:sel-for`,
		`}`,
		``,
		// 8. Redundant post-loop guard after nested for-loop inside select -> Ineligible ("already guarded by dominating nil check").
		`func NestedForInSelectRedundantPostLoop(p *S, ch <-chan struct{}, cond bool) int {`,
		`	if p == nil { // I:sel-for-red-outer`,
		`		return 0`,
		`	}`,
		`	select {`,
		`	case <-ch:`,
		`		for cond {`,
		`			p = nextS()`,
		`			if p == nil { // I:sel-for-red-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	default:`,
		`	}`,
		`	if p == nil { // I:sel-for-red-post`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 9. Nested for-loop inside outer for-loop: BOTH outer and inner guards Eligible & Detected.
		`func NestedForInOuterForEligible(p *S, outer, inner bool) int {`,
		`	if p == nil { // G:loop-for-outer`,
		`		return 0`,
		`	}`,
		`	for outer {`,
		`		for inner {`,
		`			p = nextS()`,
		`			if p == nil { // G:loop-for-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	return p.X // D:loop-for`,
		`}`,
		``,
		// 10. Redundant post-loop guard after nested for-loop inside outer for-loop -> Ineligible ("already guarded by dominating nil check").
		`func NestedForInOuterForRedundantPostLoop(p *S, outer, inner bool) int {`,
		`	if p == nil { // I:loop-for-red-outer`,
		`		return 0`,
		`	}`,
		`	for outer {`,
		`		for inner {`,
		`			p = nextS()`,
		`			if p == nil { // I:loop-for-red-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	if p == nil { // I:loop-for-red-post`,
		`		return 0`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 11. Negative control: no outer guard before if + nested loop -> inner guard Ineligible (non-dominating).
		`func NestedForInIfNoOuterGuardNegative(p *S, c, cond bool) int {`,
		`	if c {`,
		`		for cond {`,
		`			p = nextS()`,
		`			if p == nil { // I:if-for-no-outer`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 12. Negative control: unguarded break before inner guard -> inner guard Ineligible (reassigned on next-iter break / unguarded sibling), outer guard baseline Ineligible.
		`func NestedForInIfUnguardedBreakNegative(p *S, c, cond, abort bool) int {`,
		`	if p == nil { // B:if-for-break-outer`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		for cond {`,
		`			p = nextS()`,
		`			if abort {`,
		`				break`,
		`			}`,
		`			if p == nil { // I:if-for-break-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	}`,
		`	return p.X // U:if-for-break`,
		`}`,
		``,
		// 13. Negative control: sibling else branch has unguarded nested loop -> inner guard Ineligible (non-dominating), outer guard baseline Ineligible.
		`func NestedForInIfElseUnguardedLoopNegative(p *S, c, cond1, cond2 bool) int {`,
		`	if p == nil { // B:if-for-else-outer`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		for cond1 {`,
		`			p = nextS()`,
		`			if p == nil { // I:if-for-else-inner`,
		`				return 0`,
		`			}`,
		`		}`,
		`	} else {`,
		`		for cond2 {`,
		`			p = nextS()`,
		`		}`,
		`	}`,
		`	return p.X // U:if-for-else`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "nestedloops.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}
	colOf := func(line int, tok string) int {
		idx := strings.Index(srcLines[line-1], tok)
		if idx < 0 {
			t.Fatalf("token %q not found on line %d (%q)", tok, line, srcLines[line-1])
		}
		return idx + 1
	}

	type oracleRule struct {
		guardMarker string
		diagMarker  string
	}
	ruleSpecs := []oracleRule{
		{"G:if-for-outer", "D:if-for"},
		{"G:if-for-inner", "D:if-for"},
		{"G:if-range-outer", "D:if-range"},
		{"G:if-range-inner", "D:if-range"},
		{"G:sw-for-outer", "D:sw-for"},
		{"G:sw-for-inner", "D:sw-for"},
		{"G:sel-for-outer", "D:sel-for"},
		{"G:sel-for-inner", "D:sel-for"},
		{"G:loop-for-outer", "D:loop-for"},
		{"G:loop-for-inner", "D:loop-for"},
	}
	type resolvedRule struct {
		guardLine int
		diagLine  int
		diagCol   int
	}
	rules := make([]resolvedRule, 0, len(ruleSpecs))
	wantEligible := make([]int, 0, len(ruleSpecs))
	for _, sp := range ruleSpecs {
		gl := lineOf(sp.guardMarker)
		dl := lineOf(sp.diagMarker)
		dc := colOf(dl, "p.X")
		rules = append(rules, resolvedRule{guardLine: gl, diagLine: dl, diagCol: dc})
		wantEligible = append(wantEligible, gl)
	}
	slices.Sort(wantEligible)

	baselineUseMarkers := []string{"U:if-for-break", "U:if-for-else"}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "nested_loops_oracle",
			Doc:  "independent oracle for nested loops in sibling exits and post-loop redundancy",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, um := range baselineUseMarkers {
						ul := lineOf(um)
						uc := colOf(ul, "p.X")
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(ul) + token.Pos(uc-1),
							Category: nilguard.CategoryUnguardedPointer,
							Message:  `unguarded use of pointer "p"`,
						})
					}
					for _, r := range rules {
						if mutatedLines[r.guardLine] {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  `unguarded use of pointer "p"`,
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	oracleRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(nestedloops oracle): %v", err)
	}
	gotEligible := make([]int, 0, len(oracleRep.Results))
	for _, r := range oracleRep.Results {
		gotEligible = append(gotEligible, r.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("nestedloops eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, oracleRep.Results, oracleRep.IneligibleGuards, oracleRep.UnsupportedByReason)
	}
	if oracleRep.TotalGuards != len(wantEligible) || oracleRep.Detected != len(wantEligible) || oracleRep.Missed != 0 ||
		oracleRep.BaselineConflicts != 0 || oracleRep.Errors != 0 || oracleRep.Unsupported != 0 || oracleRep.RecallRate != 1.0 {
		t.Fatalf("nestedloops oracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Unsupported:%d Recall:%.2f",
			oracleRep.TotalGuards, oracleRep.Detected, oracleRep.Missed, oracleRep.BaselineConflicts, oracleRep.Errors, oracleRep.Unsupported, oracleRep.RecallRate)
	}

	ineligByLine := make(map[int]string, len(oracleRep.IneligibleGuards))
	for _, ig := range oracleRep.IneligibleGuards {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	for _, m := range []string{
		"I:if-for-red-post",
		"I:if-range-red-post",
		"I:sw-for-red-post",
		"I:sel-for-red-post",
		"I:loop-for-red-post",
	} {
		ln := lineOf(m)
		if got := ineligByLine[ln]; got != "already guarded by dominating nil check" {
			t.Errorf("redundant post-loop guard %s (line %d) reason = %q, want %q", m, ln, got, "already guarded by dominating nil check")
		}
	}
	for _, m := range []string{
		"I:if-for-no-outer",
		"I:if-for-else-inner",
	} {
		ln := lineOf(m)
		if got := ineligByLine[ln]; got != "non-dominating branch guard: sibling path reaches use unguarded" {
			t.Errorf("non-dominating guard %s (line %d) reason = %q, want %q", m, ln, got, "non-dominating branch guard: sibling path reaches use unguarded")
		}
	}
	if ln := lineOf("I:if-for-break-inner"); ineligByLine[ln] != "reassigned before dereference" {
		t.Errorf("unguarded-break guard I:if-for-break-inner (line %d) reason = %q, want %q", ln, ineligByLine[ln], "reassigned before dereference")
	}
	for _, m := range []string{"B:if-for-break-outer", "B:if-for-else-outer"} {
		ln := lineOf(m)
		if got := ineligByLine[ln]; got != "already reported in baseline" {
			t.Errorf("baseline-invalidated guard %s (line %d) reason = %q, want %q", m, ln, got, "already reported in baseline")
		}
	}

	// Verify real analyzer also has zero errors and zero baseline conflicts.
	realRep, err := RunGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("RunGuardDeletionPackages(nestedloops real): %v", err)
	}
	if realRep.BaselineConflicts != 0 || realRep.Errors != 0 {
		t.Fatalf("RunGuardDeletionPackages(nestedloops real) = Conflicts:%d Errors:%d; results=%+v",
			realRep.BaselineConflicts, realRep.Errors, realRep.Results)
	}
}

func TestPostStopAliasReassignAndInvalidationOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/poststop\n\ngo 1.24\n")

	srcLines := []string{
		`package poststop`,
		``,
		`type S struct {`,
		`	X int`,
		`	Y int`,
		`}`,
		`func lookup() *S { return nil }`,
		`func mutate(pp **S) { *pp = nil }`,
		`func nextFrom(x int) *S { _ = x; return nil }`,
		`func useAndMutate(x int, pp **S) int { *pp = nil; return x }`,
		``,
		// 1. Raw reassignment AFTER aliasStoppedByUse -> p.X clean (invalidated=false), p.Y invalidated=true.
		`func PostUseReassignRaw(c bool, p *S) int {`,
		`	if p == nil { // G:reassign`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = p.X // U1:reassign`,
		`		p = lookup()`,
		`	}`,
		`	return p.Y // U2:reassign`,
		`}`,
		``,
		// 2. Addr-taken invalidation AFTER aliasStoppedByUse -> p.X clean (invalidated=false), p.Y invalidated=true.
		`func PostUseMutateAddr(c bool, p *S) int {`,
		`	if p == nil { // G:mutate`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = p.X // U1:mutate`,
		`		mutate(&p)`,
		`	}`,
		`	return p.Y // U2:mutate`,
		`}`,
		``,
		// 3. Negative control: guaranteed non-nil reassignment `&S{}` AFTER aliasStoppedByUse -> BOTH p.X and p.Y clean (invalidated=false).
		`func PostUseReassignNonNilControl(c bool, p *S) int {`,
		`	if p == nil { // G:nonnil`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = p.X // U1:nonnil`,
		`		p = &S{}`,
		`	}`,
		`	return p.Y // U2:nonnil`,
		`}`,
		``,
		// 4. Same-statement RHS deref + LHS raw reassignment -> p.X clean, p.Y invalidated=true.
		`func PostUseSameStmtReassign(c bool, p *S) int {`,
		`	if p == nil { // G:samestmt`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		p = nextFrom(p.X) // U1:samestmt`,
		`	}`,
		`	return p.Y // U2:samestmt`,
		`}`,
		``,
		// 5. Same-call arg0 deref + arg1 &p invalidation -> p.X clean, p.Y invalidated=true.
		`func PostUseSameCallMutate(c bool, p *S) int {`,
		`	if p == nil { // G:samecall`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = useAndMutate(p.X, &p) // U1:samecall`,
		`	}`,
		`	return p.Y // U2:samecall`,
		`}`,
		``,
		// 6. Post-use raw reassignment followed by re-guard before branch exit -> BOTH p.X and p.Y clean.
		`func PostUseReassignThenReguard(c bool, p *S) int {`,
		`	if p == nil { // G:reguard`,
		`		return 0`,
		`	}`,
		`	if c {`,
		`		_ = p.X // U1:reguard`,
		`		p = lookup()`,
		`		if p == nil { // G:reguard-inner`,
		`			return 0`,
		`		}`,
		`	}`,
		`	return p.Y // U2:reguard`,
		`}`,
		``,
		// 7. Post-use raw reassignment before escaping switch break -> p.X clean, p.Y invalidated=true.
		`func PostUseSwitchBreakReassign(k int, c bool, p *S) int {`,
		`	switch k {`,
		`	case 1:`,
		`		if p == nil { // G:swbreak`,
		`			return 0`,
		`		}`,
		`		if c {`,
		`			_ = p.X // U1:swbreak`,
		`			p = lookup()`,
		`			break`,
		`		}`,
		`	default:`,
		`		return 0`,
		`	}`,
		`	return p.Y // U2:swbreak`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "poststop.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}
	colOf := func(line int, tok string) int {
		idx := strings.Index(srcLines[line-1], tok)
		if idx < 0 {
			t.Fatalf("token %q not found on line %d (%q)", tok, line, srcLines[line-1])
		}
		return idx + 1
	}

	targets, rawInelig, rawUnsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(poststop): %v", err)
	}
	if len(rawInelig) != 0 || len(rawUnsupported) != 0 {
		t.Fatalf("poststop unexpected rawInelig=%+v rawUnsupported=%v", rawInelig, rawUnsupported)
	}
	targetByLine := make(map[int]guardTarget, len(targets))
	for _, tgt := range targets {
		targetByLine[tgt.site.Line] = tgt
	}

	type useExpect struct {
		guardMarker string
		u1Marker    string
		u2Marker    string
		u2Inval     bool
	}
	expects := []useExpect{
		{"G:reassign", "U1:reassign", "U2:reassign", true},
		{"G:mutate", "U1:mutate", "U2:mutate", true},
		{"G:nonnil", "U1:nonnil", "U2:nonnil", false},
		{"G:samestmt", "U1:samestmt", "U2:samestmt", true},
		{"G:samecall", "U1:samecall", "U2:samecall", true},
		{"G:reguard", "U1:reguard", "U2:reguard", false},
		{"G:swbreak", "U1:swbreak", "U2:swbreak", true},
	}
	for _, tc := range expects {
		gl := lineOf(tc.guardMarker)
		u1l := lineOf(tc.u1Marker)
		u2l := lineOf(tc.u2Marker)
		tgt, ok := targetByLine[gl]
		if !ok {
			t.Fatalf("guard %s (line %d) missing from findGuardTargets", tc.guardMarker, gl)
		}
		if len(tgt.postUses) != 2 {
			t.Fatalf("guard %s (line %d) postUses len = %d (%+v), want 2", tc.guardMarker, gl, len(tgt.postUses), tgt.postUses)
		}
		if tgt.postUses[0].line != u1l || tgt.postUses[0].invalidated {
			t.Errorf("guard %s postUses[0] = (line=%d, invalidated=%v), want (line=%d, invalidated=false)",
				tc.guardMarker, tgt.postUses[0].line, tgt.postUses[0].invalidated, u1l)
		}
		if tgt.postUses[1].line != u2l || tgt.postUses[1].invalidated != tc.u2Inval {
			t.Errorf("guard %s postUses[1] = (line=%d, invalidated=%v), want (line=%d, invalidated=%v)",
				tc.guardMarker, tgt.postUses[1].line, tgt.postUses[1].invalidated, u2l, tc.u2Inval)
		}
	}

	// Independent -strict [R-JOIN] oracle: reports baseline U2 whenever u2Inval=true,
	// and reports deleted-guard U1 (plus U2 when clean) when each guard is deleted.
	reguardInnerLine := lineOf("G:reguard-inner")
	reguardU2Line := lineOf("U2:reguard")
	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "poststop_strict_oracle",
			Doc:  "independent -strict oracle for post-stop reassignments and invalidations",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					report := func(line int, tok string) {
						col := colOf(line, tok)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(line) + token.Pos(col-1),
							Category: nilguard.CategoryUnguardedPointer,
							Message:  `unguarded use of pointer "p"`,
						})
					}
					for _, tc := range expects {
						gl := lineOf(tc.guardMarker)
						u1l := lineOf(tc.u1Marker)
						u2l := lineOf(tc.u2Marker)
						if tc.u2Inval {
							report(u2l, "p.Y")
						}
						if mutatedLines[gl] {
							report(u1l, "p.X")
							if !tc.u2Inval {
								report(u2l, "p.Y")
							}
						}
					}
					if mutatedLines[reguardInnerLine] {
						report(reguardU2Line, "p.Y")
					}
				}
				return nil, nil
			},
		}, nil
	}

	oracleRep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(poststop oracle): %v", err)
	}
	wantTotal := len(expects) + 1 // 7 outer guards + G:reguard-inner
	if oracleRep.TotalGuards != wantTotal || oracleRep.Detected != wantTotal || oracleRep.Missed != 0 ||
		oracleRep.BaselineConflicts != 0 || oracleRep.Errors != 0 || oracleRep.RecallRate != 1.0 {
		t.Fatalf("poststop oracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			oracleRep.TotalGuards, oracleRep.Detected, oracleRep.Missed, oracleRep.BaselineConflicts, oracleRep.Errors, oracleRep.RecallRate, oracleRep.Results)
	}

	realRep, err := RunGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("RunGuardDeletionPackages(poststop real): %v", err)
	}
	if realRep.BaselineConflicts != 0 || realRep.Errors != 0 {
		t.Fatalf("RunGuardDeletionPackages(poststop real) = Conflicts:%d Errors:%d; results=%+v",
			realRep.BaselineConflicts, realRep.Errors, realRep.Results)
	}
}

func TestGotoTargetLabelsInPostGuardCollection(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/gototarget\n\ngo 1.24\n")

	srcLines := []string{
		`package gototarget`,
		``,
		`type S struct {`,
		`	X int`,
		`}`,
		`func lookup() *S { return nil }`,
		``,
		// 1. Forward bypass: `if c { goto use }` bypasses guard -> Unsupported[untracked-control-flow].
		`func GotoForwardBypass(c bool, p *S) int {`,
		`	if c {`,
		`		goto use`,
		`	}`,
		`	if p == nil { // U:forward-bypass`,
		`		return 0`,
		`	}`,
		`use:`,
		`	return p.X`,
		`}`,
		``,
		// 2. Backward re-entry: `goto use` re-enters `use: _ = p.X` after `p = lookup()` -> Unsupported[untracked-control-flow].
		`func GotoBackwardReentry(cond bool, p *S) int {`,
		`	if p == nil { // U:backward-reentry`,
		`		return 0`,
		`	}`,
		`use:`,
		`	_ = p.X`,
		`	if cond {`,
		`		p = lookup()`,
		`		goto use`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 3. Guard inside if-branch whose enclosing continuation starts at a goto-targeted label -> Unsupported[untracked-control-flow].
		`func GotoEnclosingContinuationLabelBypass(c, d bool, p *S) int {`,
		`	if c {`,
		`		goto use`,
		`	}`,
		`	if d {`,
		`		if p == nil { // U:enclosing-bypass`,
		`			return 0`,
		`		}`,
		`	} else {`,
		`		return 0`,
		`	}`,
		`use:`,
		`	return p.X`,
		`}`,
		``,
		// 4. Stacked goto-targeted labels -> Unsupported[untracked-control-flow].
		`func GotoStackedLabelBypass(c, d bool, p *S) int {`,
		`	if c {`,
		`		goto inner`,
		`	}`,
		`	if d {`,
		`		goto outer`,
		`	}`,
		`	if p == nil { // U:stacked-bypass`,
		`		return 0`,
		`	}`,
		`outer:`,
		`inner:`,
		`	return p.X`,
		`}`,
		``,
		// 5. Positive control: non-bypassing `goto done` AFTER dereference `x := p.X` -> Eligible & Detected.
		`func GotoNonBypassingDonePositive(p *S) int {`,
		`	if p == nil { // G:non-bypass-done`,
		`		return 0`,
		`	}`,
		`	x := p.X`,
		`	goto done`,
		`done:`,
		`	return x`,
		`}`,
		``,
		// 6. Positive control: non-goto break label `loop:` in a function with an unrelated `goto done` -> Eligible & Detected.
		`func BreakLabelWithUnrelatedGotoPositive(p *S) int {`,
		`	if p == nil { // G:break-label-unrelated-goto`,
		`		return 0`,
		`	}`,
		`	x := 0`,
		`loop:`,
		`	for i := 0; i < 1; i++ {`,
		`		x = p.X`,
		`		break loop`,
		`	}`,
		`	goto done`,
		`done:`,
		`	return x`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "gototarget.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(gototarget): %v", err)
	}
	if len(ineligible) != 0 {
		t.Fatalf("gototarget ineligible = %+v, want empty", ineligible)
	}
	wantEligible := []int{
		lineOf("G:non-bypass-done"),
		lineOf("G:break-label-unrelated-goto"),
	}
	slices.Sort(wantEligible)
	gotEligible := make([]int, 0, len(targets))
	for _, tgt := range targets {
		gotEligible = append(gotEligible, tgt.site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("gototarget eligible lines = %v, want %v (targets=%+v, unsupported=%v)",
			gotEligible, wantEligible, targets, unsupported)
	}
	if got := unsupported[unsupportedUntrackedControlFlow]; got != 4 {
		t.Errorf("gototarget unsupported[untracked-control-flow] = %d, want 4 (all=%v)", got, unsupported)
	}
	if len(unsupported) != 1 {
		t.Errorf("gototarget unexpected unsupported reasons: %v", unsupported)
	}

	// Verify positive controls are cleanly detected by real nilguard with 0 conflicts/errors.
	realRep, err := RunGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("RunGuardDeletionPackages(gototarget): %v", err)
	}
	if realRep.TotalGuards != 2 || realRep.Detected != 2 || realRep.Missed != 0 ||
		realRep.BaselineConflicts != 0 || realRep.Errors != 0 || realRep.UnsupportedByReason[unsupportedUntrackedControlFlow] != 4 {
		t.Fatalf("gototarget realRep = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Unsupported:%v",
			realRep.TotalGuards, realRep.Detected, realRep.Missed, realRep.BaselineConflicts, realRep.Errors, realRep.UnsupportedByReason)
	}
}

func TestNestedLoopWideningGotoFallbackAndRangeTargets(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/loopedges\n\ngo 1.24\n")

	srcLines := []string{
		`package loopedges`,
		``,
		`import "errors"`,
		``,
		`type S struct {`,
		`	X   int`,
		`	Sub *S`,
		`}`,
		`func (s *S) Reset() { s.Sub = nil }`,
		`type Holder struct {`,
		`	A *S`,
		`	B *S`,
		`	K int`,
		`	N int`,
		`}`,
		`type customErr struct{ Msg string }`,
		`func (e *customErr) Error() string { return e.Msg }`,
		`func nextS() *S { return nil }`,
		`func mutate(pp **S) { *pp = nil }`,
		`func sink(any) {}`,
		``,
		// 1. Nested range-loop (including all-non-nil composite lit) + for-false + infinite-for-break inside outer for-loop.
		`func NestedRangeAndSpecialForsInOuterFor(p *S, outer, cond bool, xs []int) int {`,
		`	if p == nil { // G:outer-nested-range`,
		`		return 0`,
		`	}`,
		`	var v *S`,
		`	for outer {`,
		`		for _, v = range []*S{{X: 1}, {X: 2}} {`,
		`			_ = v.X`,
		`			p = nextS()`,
		`			if p == nil { // G:inner-nested-range`,
		`				return 0`,
		`			}`,
		`		}`,
		`		for _, x := range xs {`,
		`			_ = x`,
		`			if cond {`,
		`				break`,
		`			}`,
		`		}`,
		`		for false {`,
		`			p = nil`,
		`		}`,
		`		for {`,
		`			if cond {`,
		`				break`,
		`			}`,
		`			break`,
		`		}`,
		`	}`,
		`	return p.X`,
		`}`,
		``,
		// 2. 5-variable shift loop exercising maxLoopFactsPasses widening fallback.
		`func FiveVarCyclicShiftWidening(cond bool) int {`,
		`	a, b, c, d, e := &S{X: 1}, &S{X: 2}, &S{X: 3}, &S{X: 4}, &S{X: 5}`,
		`	for cond {`,
		`		a = b`,
		`		b = c`,
		`		c = d`,
		`		d = e`,
		`		e = nextS()`,
		`	}`,
		`	if a == nil { // G:widened-shift`,
		`		return 0`,
		`	}`,
		`	return a.X`,
		`}`,
		``,
		// 3. Value-struct copy divergence inside loop (exercises eqPeerDivergedEqual & segsSliceEqual).
		`func ValueStructDivergedInLoop(h Holder, cond bool) int {`,
		`	if h.A == nil { // G:div-outer`,
		`		return 0`,
		`	}`,
		`	cp := h`,
		`	cp.B = nil`,
		`	for cond {`,
		`		cp.B = &S{X: 1}`,
		`		_ = cp.B`,
		`	}`,
		`	return h.A.X`,
		`}`,
		``,
		// 4. Range header targets: selector, index, and star deref.
		`func RangeHeaderTargetsInvalidated(h *Holder, arr [2]*S, vp **S, items []*S) int {`,
		`	if h == nil { // G:range-hdr-h`,
		`		return 0`,
		`	}`,
		`	if vp == nil { // G:range-hdr-vp`,
		`		return 0`,
		`	}`,
		`	h.A = &S{X: 1}`,
		`	arr[1] = &S{X: 2}`,
		`	*vp = &S{X: 3}`,
		`	for h.K, h.A = range items {`,
		`	}`,
		`	for _, arr[1] = range items {`,
		`	}`,
		`	for _, *vp = range items {`,
		`	}`,
		`	if h.A == nil { // G:range-hdr-ha`,
		`		return 0`,
		`	}`,
		`	if arr[1] == nil { // G:range-hdr-arr`,
		`		return 0`,
		`	}`,
		`	return h.A.X + arr[1].X + (*vp).X`,
		`}`,
		``,
		// 5. Goto-labeled for and range loops exercising invalidateMutatedVars fallback paths.
		`func GotoLabeledLoopsFallback(p, q, r, keep *S, h Holder, arr [2]*S, pp **S, items []*S, ch chan *S, err error, cond bool) int {`,
		`	if p == nil { // G:goto-loop-p`,
		`		return 0`,
		`	}`,
		`	if q == nil { // G:goto-loop-q`,
		`		return 0`,
		`	}`,
		`	if r == nil { // U:goto-loop-r`,
		`		return 0`,
		`	}`,
		`	if keep == nil { // G:goto-loop-keep`,
		`		return 0`,
		`	}`,
		`	if pp == nil { // G:goto-loop-pp`,
		`		return 0`,
		`	}`,
		`	var ce *customErr`,
		`	fn := func() { q = nil }`,
		`	rp := &r`,
		`	s2 := &S{X: 1}`,
		`	for i := 0; cond; i++ {`,
		`		if i == 1 {`,
		`			goto inFor`,
		`		}`,
		`	inFor:`,
		`		keep = &S{X: 9}`,
		`		p = &S{X: 1}`,
		`		h.A = nil`,
		`		h.N++`,
		`		arr[0] = nil`,
		`		*pp = nil`,
		`		mutate(&p)`,
		`		s2.Reset()`,
		`		fn()`,
		`		func() { _ = rp }()`,
		`		_ = errors.As(err, &ce)`,
		`		sink([]any{&q, fn, s2.Reset})`,
		`		ch <- p`,
		`		for _, p = range items {`,
		`		}`,
		`	}`,
		`	for range items {`,
		`		if cond {`,
		`			goto inRange`,
		`		}`,
		`	inRange:`,
		`		r = nil`,
		`	}`,
		`	if r == nil { // G:goto-loop-after-r`,
		`		return 0`,
		`	}`,
		`	return r.X + p.X + q.X + keep.X + (*pp).X`,
		`}`,
		``,
		// 6. Unguarded-sibling stopped alias inside enclosing continuation with labeled break/continue loops.
		`func UnguardedSiblingStoppedInsideContinuationLoop(c, cond, flag bool, p *S) int {`,
		`	if c {`,
		`		if p == nil { // I:sibling-cont-loop`,
		`			return 0`,
		`		}`,
		`	}`,
		`outer:`,
		`	for cond {`,
		`		if flag {`,
		`			for {`,
		`				break outer`,
		`			}`,
		`		}`,
		`		if cond {`,
		`			for {`,
		`				continue outer`,
		`			}`,
		`		}`,
		`		return p.X`,
		`	}`,
		`	return p.X`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "loopedges.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	targets, ineligible, unsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(loopedges): %v", err)
	}
	if len(unsupported) != 1 || unsupported[unsupportedUntrackedControlFlow] != 1 {
		t.Fatalf("loopedges unsupported = %v, want map[untracked-control-flow:1]", unsupported)
	}
	targetLines := make(map[int]bool, len(targets))
	for _, tgt := range targets {
		targetLines[tgt.site.Line] = true
	}
	for _, m := range []string{
		"G:outer-nested-range",
		"G:inner-nested-range",
		"G:widened-shift",
		"G:div-outer",
		"G:range-hdr-h",
		"G:range-hdr-vp",
		"G:range-hdr-ha",
		"G:range-hdr-arr",
		"G:goto-loop-keep",
		"G:goto-loop-after-r",
	} {
		ln := lineOf(m)
		if !targetLines[ln] {
			t.Errorf("expected guard %s (line %d) to be in targets; targets=%+v ineligible=%+v", m, ln, targets, ineligible)
		}
	}
	ineligByLine := make(map[int]string, len(ineligible))
	for _, ig := range ineligible {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	if got := ineligByLine[lineOf("I:sibling-cont-loop")]; got != "non-dominating branch guard: sibling path reaches use unguarded" {
		t.Errorf("I:sibling-cont-loop reason = %q, want non-dominating branch guard", got)
	}
}

func TestShortCircuitCondSyncIIFEAndMixedExitOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/shortcircuit\n\ngo 1.24\n")

	srcLines := []string{
		`package shortcircuit`,
		``,
		`import "encoding/json"`,
		``,
		`type T struct {`,
		`	X int`,
		`	Y int`,
		`}`,
		``,
		// 1a. Item 1 (||): short-circuit left-to-right order invalidates p on RHS after p == nil false edge.
		`func CondOrUnmarshalInvalidates(b []byte, p *T) int {`,
		`	if p == nil || json.Unmarshal(b, &p) != nil {`,
		`		return 0`,
		`	}`,
		`	if p == nil { // G:cond-or`,
		`		return 0`,
		`	}`,
		`	return p.X // U:cond-or`,
		`}`,
		``,
		// 1b. Item 1 (&&): short-circuit left-to-right order invalidates p on RHS after p != nil true edge.
		`func CondAndUnmarshalInvalidates(b []byte, p *T) int {`,
		`	if p != nil && json.Unmarshal(b, &p) == nil {`,
		`		if p == nil { // G:cond-and`,
		`			return 0`,
		`		}`,
		`		return p.X // U:cond-and`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 1c. Item 1 (!): negated || flips (whenFalse, whenTrue) preserving RHS invalidation.
		`func CondNotOrUnmarshalInvalidates(b []byte, p *T) int {`,
		`	if !(p == nil || json.Unmarshal(b, &p) != nil) {`,
		`		if p == nil { // G:cond-not-or`,
		`			return 0`,
		`		}`,
		`		return p.X // U:cond-not-or`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 1d. Item 1 positive control (&&): len(b) > 0 && p != nil STILL dominates inner guard.
		`func CondAndCleanDominates(b []byte, p *T) int {`,
		`	if len(b) > 0 && p != nil {`,
		`		if p == nil { // I:cond-and-clean`,
		`			return 0`,
		`		}`,
		`		return p.X`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 1e. Item 1 (||) with sync IIFE mutation on RHS after p == nil false edge.
		`func CondOrSyncIIFENilInvalidates(p *T) int {`,
		`	if p == nil || func() bool { p = nil; return false }() {`,
		`		return 0`,
		`	}`,
		`	if p == nil { // G:cond-or-iife`,
		`		return 0`,
		`	}`,
		`	return p.X // U:cond-or-iife`,
		`}`,
		``,
		// 2a. Item 2 (&&): RHS &p invalidation joins back into post-guard state (invalidated=true).
		`func PostAndRHSAddrTaken(b []byte, p *T) int {`,
		`	if p == nil { // I:post-and-addr`,
		`		return 0`,
		`	}`,
		`	if len(b) > 0 && json.Unmarshal(b, &p) != nil {`,
		`		return 0`,
		`	}`,
		`	return p.X // B:post-and-addr`,
		`}`,
		``,
		// 2b. Item 2 (||): RHS &p invalidation joins back into post-guard state (invalidated=true).
		`func PostOrRHSAddrTaken(ready bool, b []byte, p *T) int {`,
		`	if p == nil { // I:post-or-addr`,
		`		return 0`,
		`	}`,
		`	if ready || json.Unmarshal(b, &p) != nil {`,
		`		_ = ready`,
		`	}`,
		`	return p.X // B:post-or-addr`,
		`}`,
		``,
		// 2c. Item 2 positive control: short-circuit p != nil && p.X > 0 leaves post-guard p.Y clean.
		`func PostAndGuardedRHSControl(p *T) int {`,
		`	if p == nil { // G:post-and-clean`,
		`		return 0`,
		`	}`,
		`	if p != nil && p.X > 0 {`,
		`		return p.X`,
		`	}`,
		`	return p.Y // U:post-and-clean`,
		`}`,
		``,
		// 3a. Item 3: direct sync IIFE unconditional non-nil reassign drops outer guard (Ineligible).
		`func SyncIIFEReassignBeforeUse(p *T) int {`,
		`	if p == nil { // I:iife-reassign`,
		`		return 0`,
		`	}`,
		`	func() {`,
		`		p = &T{X: 1}`,
		`	}()`,
		`	return p.X`,
		`}`,
		``,
		// 3b. Item 3: direct sync IIFE unrecovered panic guard drops outer guard (Ineligible).
		`func SyncIIFEPanicGuardBeforeUse(p *T) int {`,
		`	if p == nil { // I:iife-panic`,
		`		return 0`,
		`	}`,
		`	func() {`,
		`		if p == nil {`,
		`			panic("nil")`,
		`		}`,
		`	}()`,
		`	return p.X`,
		`}`,
		``,
		// 3c. Item 3 negative control: conditional reassign inside sync IIFE keeps outer guard Eligible.
		`func SyncIIFEConditionalReassignEligible(c bool, p *T) int {`,
		`	if p == nil { // G:iife-cond`,
		`		return 0`,
		`	}`,
		`	func() {`,
		`		if c {`,
		`			p = &T{X: 1}`,
		`		}`,
		`	}()`,
		`	return p.X // U:iife-cond`,
		`}`,
		``,
		// 3d. Item 3 negative control: recovering defer inside sync IIFE keeps outer guard Eligible.
		`func SyncIIFERecoveringDeferEligible(p *T) int {`,
		`	if p == nil { // G:iife-recover`,
		`		return 0`,
		`	}`,
		`	func() {`,
		`		defer func() { recover() }()`,
		`		if p == nil {`,
		`			panic("nil")`,
		`		}`,
		`	}()`,
		`	return p.X // U:iife-recover`,
		`}`,
		``,
		// 3e. Item 3 forward-pass control: recovering defer BEFORE guard also keeps guard Eligible.
		`func SyncIIFERecoveringDeferBeforeGuardEligible(p *T) int {`,
		`	func() {`,
		`		defer func() { recover() }()`,
		`		if p == nil {`,
		`			panic("nil")`,
		`		}`,
		`	}()`,
		`	if p == nil { // G:iife-recover-pre`,
		`		return 0`,
		`	}`,
		`	return p.X // U:iife-recover-pre`,
		`}`,
		``,
		// 3f. Item 3: stored closure and go closure keep coarse write summary (outer guard stays Eligible).
		`func StoredAndGoClosureKeepCoarseSummary(p, q *T) int {`,
		`	if p == nil { // G:stored-closure`,
		`		return 0`,
		`	}`,
		`	setP := func() { p = &T{X: 1} }`,
		`	setP()`,
		`	if q == nil { // G:go-closure`,
		`		return 0`,
		`	}`,
		`	go func() { q = &T{X: 2} }()`,
		`	return p.X + q.X // U:stored-go`,
		`}`,
		``,
		// 4a. Item 4: mixed break + return guard body MUST be Unsupported (non-return-exit).
		`func MixedBreakReturnGuardUnsupported(cond, done bool, p *T) int {`,
		`	for cond {`,
		`		if p == nil { // NRE:mixed-break`,
		`			if done {`,
		`				break`,
		`			}`,
		`			return 0`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	return p.Y`,
		`}`,
		``,
		// 4b. Item 4: mixed continue + return guard body MUST be Unsupported (non-return-exit).
		`func MixedContinueReturnGuardUnsupported(cond, done bool, p *T) int {`,
		`	for cond {`,
		`		if p == nil { // NRE:mixed-continue`,
		`			if done {`,
		`				continue`,
		`			}`,
		`			return 0`,
		`		}`,
		`		_ = p.X`,
		`	}`,
		`	return 0`,
		`}`,
		``,
		// 4c. Item 4 positive control: break bound to an inner loop inside the guard body stays Eligible.
		`func InnerLoopBreakInsideGuardBodyEligible(done bool, p *T) int {`,
		`	if p == nil { // G:inner-loop-break`,
		`		for i := 0; i < 2; i++ {`,
		`			if done {`,
		`				break`,
		`			}`,
		`		}`,
		`		return 0`,
		`	}`,
		`	return p.X // U:inner-loop-break`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "shortcircuit.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}
	colOf := func(line int, tok string) int {
		idx := strings.Index(srcLines[line-1], tok)
		if idx < 0 {
			t.Fatalf("token %q not found on line %d (%q)", tok, line, srcLines[line-1])
		}
		return idx + 1
	}

	targets, rawInelig, rawUnsupported, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets(shortcircuit): %v", err)
	}

	targetByLine := make(map[int]guardTarget, len(targets))
	for _, tgt := range targets {
		targetByLine[tgt.site.Line] = tgt
	}
	ineligByLine := make(map[int]string, len(rawInelig))
	for _, ig := range rawInelig {
		ineligByLine[ig.Site.Line] = ig.Reason
	}

	// Verify Item 4 unsupported classification (2 mixed break/continue guards, 0 eligible)
	// and sync-IIFE caller-use classification (3 inner panic guards in SyncIIFEPanicGuardBeforeUse,
	// SyncIIFERecoveringDeferEligible, SyncIIFERecoveringDeferBeforeGuardEligible).
	if got := rawUnsupported["non-return-exit"]; got != 2 {
		t.Errorf("unsupported[non-return-exit] = %d, want 2 (all=%v)", got, rawUnsupported)
	}
	if got := rawUnsupported[unsupportedSyncIIFECallerUse]; got != 3 {
		t.Errorf("unsupported[%s] = %d, want 3 (all=%v)", unsupportedSyncIIFECallerUse, got, rawUnsupported)
	}
	for _, m := range []string{"NRE:mixed-break", "NRE:mixed-continue"} {
		if _, ok := targetByLine[lineOf(m)]; ok {
			t.Errorf("mixed-exit guard %s (line %d) must NOT be in targets", m, lineOf(m))
		}
	}

	// Verify Item 1 & Item 3 raw Ineligible guards.
	if got := ineligByLine[lineOf("I:cond-and-clean")]; got != "already guarded by dominating nil check" {
		t.Errorf("I:cond-and-clean reason = %q, want already guarded by dominating nil check", got)
	}
	if got := ineligByLine[lineOf("I:iife-reassign")]; got != "reassigned before dereference" {
		t.Errorf("I:iife-reassign reason = %q, want reassigned before dereference", got)
	}
	if got := ineligByLine[lineOf("I:iife-panic")]; got != "subsequent dereference independently nil-guarded" {
		t.Errorf("I:iife-panic reason = %q, want subsequent dereference independently nil-guarded", got)
	}

	// Verify Item 2 targets have allPostUsesInvalidated() == true.
	for _, m := range []string{"I:post-and-addr", "I:post-or-addr"} {
		tgt, ok := targetByLine[lineOf(m)]
		if !ok {
			t.Fatalf("expected %s (line %d) in raw targets before baseline check; inelig=%+v", m, lineOf(m), rawInelig)
		}
		if !tgt.allPostUsesInvalidated() {
			t.Errorf("expected %s (line %d) to have allPostUsesInvalidated=true; postUses=%+v", m, lineOf(m), tgt.postUses)
		}
	}

	// Independent hand-written -strict policy oracle covering every site.
	type guardOracle struct {
		guardMarker string
		useMarker   string
		tok         string
		ptrName     string
	}
	eligibleOracles := []guardOracle{
		{"G:cond-or", "U:cond-or", "p.X", "p"},
		{"G:cond-and", "U:cond-and", "p.X", "p"},
		{"G:cond-not-or", "U:cond-not-or", "p.X", "p"},
		{"G:cond-or-iife", "U:cond-or-iife", "p.X", "p"},
		{"G:post-and-clean", "U:post-and-clean", "p.Y", "p"},
		{"G:iife-cond", "U:iife-cond", "p.X", "p"},
		{"G:iife-recover", "U:iife-recover", "p.X", "p"},
		{"G:iife-recover-pre", "U:iife-recover-pre", "p.X", "p"},
		{"G:stored-closure", "U:stored-go", "p.X", "p"},
		{"G:go-closure", "U:stored-go", "q.X", "q"},
		{"G:inner-loop-break", "U:inner-loop-break", "p.X", "p"},
	}
	baselineInvalidated := []struct {
		useMarker string
		tok       string
	}{
		{"B:post-and-addr", "p.X"},
		{"B:post-or-addr", "p.X"},
	}

	for _, g := range eligibleOracles {
		if _, ok := targetByLine[lineOf(g.guardMarker)]; !ok {
			t.Errorf("expected %s (line %d) to be eligible; inelig=%q", g.guardMarker, lineOf(g.guardMarker), ineligByLine[lineOf(g.guardMarker)])
		}
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "shortcircuit_strict_oracle",
			Doc:  "independent -strict oracle for short-circuit conds, sync IIFEs, and mixed exits",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					report := func(line int, tok, ptrName string) {
						col := colOf(line, tok)
						pass.Report(analysis.Diagnostic{
							Pos:      tf.LineStart(line) + token.Pos(col-1),
							Category: nilguard.CategoryUnguardedPointer,
							Message:  fmt.Sprintf(`unguarded use of pointer %q`, ptrName),
						})
					}
					// Baseline diagnostics on invalidated RHS short-circuit uses.
					for _, b := range baselineInvalidated {
						report(lineOf(b.useMarker), b.tok, "p")
					}
					// Baseline diagnostic on MixedBreakReturnGuardUnsupported's return p.Y (unreachable nil via break).
					for _, g := range eligibleOracles {
						if mutatedLines[lineOf(g.guardMarker)] {
							report(lineOf(g.useMarker), g.tok, g.ptrName)
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(shortcircuit oracle): %v", err)
	}
	wantTotal := len(eligibleOracles)
	if rep.TotalGuards != wantTotal || rep.Detected != wantTotal || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("shortcircuit oracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v; inelig=%+v; unsupported=%v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	// 3 raw ineligible + 2 baseline-reported invalidated RHS short-circuit guards = 5 ineligible.
	if rep.Ineligible != 5 {
		t.Errorf("shortcircuit oracle Ineligible = %d, want 5; got=%+v", rep.Ineligible, rep.IneligibleGuards)
	}
	if rep.UnsupportedByReason["non-return-exit"] != 2 {
		t.Errorf("shortcircuit oracle Unsupported[non-return-exit] = %d, want 2 (all=%v)",
			rep.UnsupportedByReason["non-return-exit"], rep.UnsupportedByReason)
	}
	if rep.UnsupportedByReason[unsupportedSyncIIFECallerUse] != 3 {
		t.Errorf("shortcircuit oracle Unsupported[%s] = %d, want 3 (all=%v)",
			unsupportedSyncIIFECallerUse, rep.UnsupportedByReason[unsupportedSyncIIFECallerUse], rep.UnsupportedByReason)
	}

	t.Run("edge cases: const short-circuit, eq-pair filtering, defer/recover variants, sync IIFE adoption, and goto guard bodies", func(t *testing.T) {
		edgeDir := t.TempDir()
		writeTestFile(t, filepath.Join(edgeDir, "go.mod"), "module example.com/scedge\n\ngo 1.24\n")
		edgeLines := []string{
			`package scedge`,
			``,
			`import (`,
			`	"encoding/json"`,
			`	"errors"`,
			`	"log"`,
			`	"os"`,
			`)`,
			``,
			`type T struct {`,
			`	X int`,
			`}`,
			`type myErr struct{ Msg string }`,
			`func (e *myErr) Error() string { return e.Msg }`,
			`func helperRecover() { _ = recover() }`,
			`func loadPair() (*T, error) { return nil, nil }`,
			``,
			// Literal short-circuit folding in both forward conds and post-guard collector.
			`func ConstShortCircuitConds(b []byte, p *T) int {`,
			`	if p == nil { // G:const-post`,
			`		return 0`,
			`	}`,
			`	if false && json.Unmarshal(b, &p) != nil {`,
			`		return 0`,
			`	}`,
			`	if true || json.Unmarshal(b, &p) != nil {`,
			`		_ = b`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ConstTrueAndFalseOrConds(b []byte, p, q, r *T) int {`,
			`	if true && p != nil {`,
			`		if p == nil { // I:const-true-and`,
			`			return 0`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	if false || q != nil {`,
			`		if q == nil { // I:const-false-or`,
			`			return 0`,
			`		}`,
			`		_ = q.X`,
			`	}`,
			`	if (r == nil || json.Unmarshal(b, &r) != nil) == false {`,
			`		if r == nil { // G:const-eq-false`,
			`			return 0`,
			`		}`,
			`		_ = r.X`,
			`	}`,
			`	return 0`,
			`}`,
			``,
			// eqPairs / uneqPairs with pure builtins/type-convs, mutating calls, errors.As, joins, and knownNil propagation.
			`func EqPairsCallsAndErrorsAs(b []byte, err error, c, d bool, p, q *T, e1, e2 *myErr) int {`,
			`	if p == q && len(b) > 0 && (*T)(q) == q && q != nil {`,
			`		if p == nil { // I:eq-pure-call`,
			`			return 0`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	if p == q && json.Unmarshal(b, &p) == nil && q != nil {`,
			`		if p == nil { // G:eq-mutating-call`,
			`			return 0`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	if e1 == e2 && errors.As(err, &e1) {`,
			`		if e2 == nil { // G:eq-errors-as-killed`,
			`			return 0`,
			`		}`,
			`		_ = e2.Msg`,
			`	}`,
			`	if p == q && errors.As(err, &e1) && q != nil {`,
			`		if p == nil { // I:eq-errors-as-unrelated`,
			`			return 0`,
			`		}`,
			`		_ = p.X`,
			`	}`,
			`	if (p == q && c) || (q == p && d) {`,
			`		if q != nil {`,
			`			_ = p`,
			`		}`,
			`	}`,
			`	if p == q && q == nil {`,
			`		_ = p`,
			`	}`,
			`	return 0`,
			`}`,
			``,
			// Sync IIFE defer/recover/panic variants, return exits, goto fallback, infinite loop, and captured state adoption.
			`func SyncIIFERecoverLogPanic(p *T) int {`,
			`	if p == nil { // G:iife-log-panic-recover`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer helperRecover()`,
			`		if p == nil {`,
			`			log.Panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func SyncIIFENonRecoverBuiltinDeferAndOsExit(ch chan int, p *T) int {`,
			`	if p == nil { // I:iife-os-exit`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer close(ch)`,
			`		if p == nil {`,
			`			os.Exit(1)`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func SyncIIFENestedFuncLitRecoverDoesNotRecover(p *T) int {`,
			`	if p == nil { // I:iife-nested-recover`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer func() {`,
			`			fn := func() { _ = recover() }`,
			`			_ = fn`,
			`		}()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func SyncIIFEReturnExitsAllReassign(c bool, p *T) int {`,
			`	if p == nil { // I:iife-ret-all`,
			`		return 0`,
			`	}`,
			`	_ = func() int {`,
			`		if c {`,
			`			p = &T{X: 1}`,
			`			return 1`,
			`		}`,
			`		p = &T{X: 2}`,
			`		return 2`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func SyncIIFEGotoAndInfiniteLoop(c bool, p, q *T) int {`,
			`	if p == nil { // G:iife-goto`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		if c {`,
			`			goto skip`,
			`		}`,
			`		p = &T{X: 1}`,
			`	skip:`,
			`	}()`,
			`	if q == nil { // G:iife-inf`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		func() {`,
			`			for {`,
			`			}`,
			`		}()`,
			`	}`,
			`	return p.X + q.X`,
			`}`,
			``,
			`func SyncIIFECapturedStateAdoption(p, q *T, m map[int]*T) int {`,
			`	if p == nil { // G:iife-adopt`,
			`		return 0`,
			`	}`,
			`	var outerFn func()`,
			`	var outerAddr **T`,
			`	var outerOk bool`,
			`	var outerV *T`,
			`	var outerErr error`,
			`	func() {`,
			`		localKey := 1`,
			`		if m != nil {`,
			`			m[localKey] = p`,
			`		}`,
			`		localFn := func() {}`,
			`		localAddr := &q`,
			`		localOk := q != nil`,
			`		localV, localErr := loadPair()`,
			`		outerFn = func() {}`,
			`		outerAddr = &q`,
			`		outerOk = q != nil`,
			`		outerV, outerErr = loadPair()`,
			`		_, _, _, _, _ = localFn, localAddr, localOk, localV, localErr`,
			`	}()`,
			`	_, _, _, _, _ = outerFn, outerAddr, outerOk, outerV, outerErr`,
			`	return p.X`,
			`}`,
			``,
			// Escaping goto vs local goto inside guard body.
			`func GuardBodyEscapingAndLocalGoto(done bool, p, q *T) int {`,
			`	if p == nil { // NRE:escaping-goto`,
			`		if done {`,
			`			goto fail`,
			`		}`,
			`		return 0`,
			`	}`,
			`	if q == nil { // G:local-goto`,
			`		if done {`,
			`			fn := func() {`,
			`			inner:`,
			`				goto inner`,
			`			}`,
			`			_ = fn`,
			`			goto clean`,
			`		}`,
			`	clean:`,
			`		return 0`,
			`	}`,
			`	return p.X + q.X`,
			`fail:`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(edgeDir, "edge.go"), strings.Join(edgeLines, "\n")+"\n")
		edgeLineOf := func(marker string) int {
			for i, line := range edgeLines {
				if strings.Contains(line, marker) {
					return i + 1
				}
			}
			t.Fatalf("edge marker %q not found", marker)
			return 0
		}

		eTargets, eInelig, eUnsupported, err := findGuardTargets(edgeDir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets(scedge): %v", err)
		}
		eTargetByLine := make(map[int]guardTarget, len(eTargets))
		for _, tgt := range eTargets {
			eTargetByLine[tgt.site.Line] = tgt
		}
		eIneligByLine := make(map[int]string, len(eInelig))
		for _, ig := range eInelig {
			eIneligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:const-post",
			"G:const-eq-false",
			"G:eq-mutating-call",
			"G:eq-errors-as-killed",
			"G:iife-log-panic-recover",
			"G:iife-goto",
			"G:iife-inf",
			"G:iife-adopt",
			"G:local-goto",
		} {
			ln := edgeLineOf(m)
			tgt, ok := eTargetByLine[ln]
			if !ok {
				t.Errorf("expected %s (line %d) to be eligible; inelig=%q", m, ln, eIneligByLine[ln])
				continue
			}
			if m == "G:const-post" && tgt.allPostUsesInvalidated() {
				t.Errorf("G:const-post must NOT be invalidated by dead false&& / true|| RHS")
			}
		}
		for _, tc := range []struct {
			marker string
			want   string
		}{
			{"I:const-true-and", "already guarded by dominating nil check"},
			{"I:const-false-or", "already guarded by dominating nil check"},
			{"I:eq-pure-call", "already guarded by dominating nil check"},
			{"I:eq-errors-as-unrelated", "already guarded by dominating nil check"},
			{"I:iife-os-exit", "subsequent dereference independently nil-guarded"},
			{"I:iife-nested-recover", "subsequent dereference independently nil-guarded"},
			{"I:iife-ret-all", "reassigned before dereference"},
		} {
			ln := edgeLineOf(tc.marker)
			if got := eIneligByLine[ln]; got != tc.want {
				t.Errorf("%s (line %d) inelig reason = %q, want %q", tc.marker, ln, got, tc.want)
			}
		}
		// 3 non-return-exit guards: log.Panic in SyncIIFERecoverLogPanic, os.Exit in
		// SyncIIFENonRecoverBuiltinDeferAndOsExit, and NRE:escaping-goto.
		if got := eUnsupported["non-return-exit"]; got != 3 {
			t.Errorf("scedge unsupported[non-return-exit] = %d, want 3 (all=%v)", got, eUnsupported)
		}
		if _, ok := eTargetByLine[edgeLineOf("NRE:escaping-goto")]; ok {
			t.Errorf("NRE:escaping-goto must NOT be in targets")
		}
	})
}

func TestNestedLoopFixpointDeferRecoverAndSelectExitOracle(t *testing.T) {
	t.Run("nested infinite and range loop back-edge fixpoint", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/nestedfix\n\ngo 1.24\n")
		lines := []string{
			`package nestedfix`,
			``,
			`type T struct {`,
			`	X int`,
			`}`,
			`func done() bool { return false }`,
			`func lookup() *T { return nil }`,
			`func next() *T { return nil }`,
			``,
			`func NestedInfiniteBreakDirty(n int, p *T) int {`,
			`	if p == nil { // G:nested-for-break-dirty`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for i := 0; i < n; i++ {`,
			`		sum += p.X // U:nested-for-break-dirty`,
			`		for {`,
			`			if done() {`,
			`				break`,
			`			}`,
			`			p = lookup()`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func NestedInfiniteContinueOuterDirty(n int, p *T) int {`,
			`	if p == nil { // G:nested-for-cont-dirty`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`outer:`,
			`	for i := 0; i < n; i++ {`,
			`		sum += p.X // U:nested-for-cont-dirty`,
			`		for {`,
			`			if done() {`,
			`				continue outer`,
			`			}`,
			`			p = lookup()`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func NestedRangeContinueOuterDirty(n int, items []int, p *T) int {`,
			`	if p == nil { // G:nested-range-cont-dirty`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`outer:`,
			`	for i := 0; i < n; i++ {`,
			`		sum += p.X // U:nested-range-cont-dirty`,
			`		for range items {`,
			`			if done() {`,
			`				continue outer`,
			`			}`,
			`			p = lookup()`,
			`		}`,
			`		return sum`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func NestedInfiniteGuardedBreakClean(n int, p *T) int {`,
			`	if p == nil { // G:nested-for-guarded-clean`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for i := 0; i < n; i++ {`,
			`		sum += p.X // U:nested-for-guarded-clean`,
			`		for {`,
			`			p = next()`,
			`			if p != nil {`,
			`				break`,
			`			}`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "nested.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, line := range lines {
				if strings.Contains(line, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			targetByLine[tgt.site.Line] = tgt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:nested-for-break-dirty",
			"G:nested-for-cont-dirty",
			"G:nested-range-cont-dirty",
		} {
			ln := lineOf(m)
			tgt, ok := targetByLine[ln]
			if !ok {
				t.Fatalf("expected %s (line %d) in targets; inelig=%q", m, ln, ineligByLine[ln])
			}
			if !tgt.allPostUsesInvalidated() {
				t.Errorf("expected %s (line %d) post-use p.X to be marked invalidated", m, ln)
			}
		}

		cleanLine := lineOf("G:nested-for-guarded-clean")
		cleanTgt, ok := targetByLine[cleanLine]
		if !ok {
			t.Fatalf("expected G:nested-for-guarded-clean (line %d) in targets; inelig=%q", cleanLine, ineligByLine[cleanLine])
		}
		if cleanTgt.allPostUsesInvalidated() {
			t.Errorf("G:nested-for-guarded-clean (line %d) must NOT mark guarded break path invalidated", cleanLine)
		}

		colOf := func(line int, tok string) int {
			idx := strings.Index(lines[line-1], tok)
			if idx < 0 {
				t.Fatalf("token %q not found on line %d", tok, line)
			}
			return idx + 1
		}
		makeNestedOracle := func(faultyCleanBaseline bool) func(nilguard.Config) (*analysis.Analyzer, error) {
			return func(nilguard.Config) (*analysis.Analyzer, error) {
				return &analysis.Analyzer{
					Name: "nested_fixpoint_oracle",
					Doc:  "conforming strict analyzer for nested loop fixpoint test",
					Run: func(pass *analysis.Pass) (any, error) {
						for _, f := range pass.Files {
							tf := pass.Fset.File(f.Pos())
							if tf == nil || filepath.Base(tf.Name()) != "nested.go" {
								continue
							}
							mutatedLines := make(map[int]bool)
							ast.Inspect(f, func(n ast.Node) bool {
								if ifStmt, ok := n.(*ast.IfStmt); ok {
									if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
										mutatedLines[tf.Line(ifStmt.Pos())] = true
									}
								}
								return true
							})
							report := func(line int) {
								col := colOf(line, "p.X")
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(line) + token.Pos(col-1),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `unguarded use of pointer "p"`,
								})
							}
							for _, um := range []string{
								"U:nested-for-break-dirty",
								"U:nested-for-cont-dirty",
								"U:nested-range-cont-dirty",
							} {
								report(lineOf(um))
							}
							if faultyCleanBaseline || mutatedLines[cleanLine] {
								report(lineOf("U:nested-for-guarded-clean"))
							}
						}
						return nil, nil
					},
				}, nil
			}
		}

		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeNestedOracle(false))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(conforming): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.Ineligible != 3 {
			t.Errorf("conforming oracle = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Inelig:%d",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Ineligible)
		}

		faultyRep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeNestedOracle(true))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(faulty): %v", err)
		}
		if faultyRep.BaselineConflicts != 1 || faultyRep.Missed != 1 {
			t.Errorf("faulty oracle must flag clean guarded break as BaselineConflict+Missed; got Conflicts:%d Missed:%d",
				faultyRep.BaselineConflicts, faultyRep.Missed)
		}
	})

	t.Run("deferCallMayRecover closed partition under R-CLOSURE", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/deferrec\n\ngo 1.24\n")
		if err := os.MkdirAll(filepath.Join(dir, "ext"), 0o755); err != nil {
			t.Fatalf("mkdir ext: %v", err)
		}
		writeTestFile(t, filepath.Join(dir, "ext", "ext.go"), strings.Join([]string{
			`package ext`,
			``,
			`func Hook() {}`,
		}, "\n")+"\n")
		lines := []string{
			`package deferrec`,
			``,
			`import (`,
			`	"context"`,
			`	"io"`,
			`	"os"`,
			`	"sync"`,
			``,
			`	"example.com/deferrec/ext"`,
			`)`,
			``,
			`type T struct {`,
			`	X int`,
			`}`,
			`type helper struct{}`,
			`func (h *helper) close() {}`,
			`type myFn func()`,
			`type cancelAlias = context.CancelFunc`,
			``,
			`var pkgCleanup = func() {}`,
			`func samePkgCleanup() {}`,
			`func samePkgRecover() { _ = recover() }`,
			`func unknownFn() func() { return nil }`,
			`func pairFn() (func(), int) { return nil, 0 }`,
			``,
			`func DeferMutexUnlockPost(mu *sync.Mutex, p *T) int {`,
			`	if p == nil { // I:defer-mutex-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		mu.Lock()`,
			`		defer mu.Unlock()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func DeferMutexUnlockForward(mu *sync.Mutex, p *T) int {`,
			`	func() {`,
			`		mu.Lock()`,
			`		defer mu.Unlock()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // I:defer-mutex-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func DeferFileCloseAndCancel(ctx context.Context, f *os.File, p, q, r *T) int {`,
			`	if p == nil { // I:defer-file-close`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer f.Close()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if q == nil { // I:defer-cancel`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		var cancel cancelAlias`,
			`		_, cancel = context.WithCancel(ctx)`,
			`		defer cancel()`,
			`		if q == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if r == nil { // I:defer-cancel-cause`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		_, cancel := context.WithCancelCause(ctx)`,
			`		defer cancel(nil)`,
			`		if r == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X + q.X + r.X // U:dead-then-uses`,
			`}`,
			``,
			`func DeferSamePkgHelpers(h *helper, p, q, r *T) int {`,
			`	if p == nil { // I:defer-same-pkg-clean`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer samePkgCleanup()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if q == nil { // I:defer-same-pkg-method`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer h.close()`,
			`		if q == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if r == nil { // G:defer-same-pkg-recover`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer samePkgRecover()`,
			`		if r == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X + q.X + r.X // U:dead-then-uses`,
			`}`,
			``,
			`func DeferInterfaceCloser(c io.Closer, p, q *T) int {`,
			`	if p == nil { // G:defer-interface-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer c.Close()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	func() {`,
			`		defer c.Close()`,
			`		if q == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if q == nil { // G:defer-interface-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X + q.X`,
			`}`,
			``,
			`func DeferLocalVarsAndBoundaryCases(cond bool, cb func(), fns []func(), mu *sync.Mutex, p1, p2, p3, p4, p5, p6, p7, p8, p9 *T) int {`,
			`	if p1 == nil { // I:defer-local-clean`,
			`		return 0`,
			`	}`,
			`	outerClean := myFn(samePkgCleanup)`,
			`	func() {`,
			`		var fn func()`,
			`		var a, b func()`,
			`		a = b`,
			`		b = a`,
			`		_ = a`,
			`		if cond {`,
			`			fn = mu.Unlock`,
			`		} else {`,
			`			fn = outerClean`,
			`		}`,
			`		defer fn()`,
			`		defer b()`,
			`		if p1 == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p2 == nil { // G:defer-local-recover-branch`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		var fn func()`,
			`		if cond {`,
			`			fn = samePkgCleanup`,
			`		} else {`,
			`			fn = samePkgRecover`,
			`		}`,
			`		defer fn()`,
			`		if p2 == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p3 == nil { // G:defer-param-cb`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer cb()`,
			`		if p3 == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p4 == nil { // G:defer-addr-taken-local`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		fn := samePkgCleanup`,
			`		_ = &fn`,
			`		defer fn()`,
			`		if p4 == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p5 == nil { // G:defer-pkg-var`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer pkgCleanup()`,
			`		if p5 == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p6 == nil { // G:defer-ext-pkg`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer ext.Hook()`,
			`		if p6 == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p7 == nil { // G:defer-multi-return-local`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		fn, _ := pairFn()`,
			`		defer fn()`,
			`		if p7 == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p8 == nil { // G:defer-range-local`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		var fn func()`,
			`		for _, fn = range fns {`,
			`			_ = fn`,
			`		}`,
			`		defer fn()`,
			`		if p8 == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p9 == nil { // G:defer-unknown-call-local`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		var fn = unknownFn()`,
			`		defer fn()`,
			`		if p9 == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p1.X + p2.X + p3.X + p4.X + p5.X + p6.X + p7.X + p8.X + p9.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "deferrec.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, line := range lines {
				if strings.Contains(line, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			targetByLine[tgt.site.Line] = tgt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, tc := range []struct {
			marker string
			want   string
		}{
			{"I:defer-mutex-post", "subsequent dereference independently nil-guarded"},
			{"I:defer-mutex-fwd", "already guarded by dominating nil check"},
			{"I:defer-file-close", "subsequent dereference independently nil-guarded"},
			{"I:defer-cancel", "subsequent dereference independently nil-guarded"},
			{"I:defer-cancel-cause", "subsequent dereference independently nil-guarded"},
			{"I:defer-same-pkg-clean", "subsequent dereference independently nil-guarded"},
			{"I:defer-same-pkg-method", "subsequent dereference independently nil-guarded"},
			{"I:defer-local-clean", "subsequent dereference independently nil-guarded"},
		} {
			ln := lineOf(tc.marker)
			if got := ineligByLine[ln]; got != tc.want {
				t.Errorf("%s (line %d) inelig reason = %q, want %q", tc.marker, ln, got, tc.want)
			}
			if _, ok := targetByLine[ln]; ok {
				t.Errorf("%s (line %d) must NOT be in eligible targets", tc.marker, ln)
			}
		}

		for _, m := range []string{
			"G:defer-same-pkg-recover",
			"G:defer-interface-post",
			"G:defer-interface-fwd",
			"G:defer-local-recover-branch",
			"G:defer-param-cb",
			"G:defer-addr-taken-local",
			"G:defer-pkg-var",
			"G:defer-ext-pkg",
			"G:defer-multi-return-local",
			"G:defer-range-local",
			"G:defer-unknown-call-local",
		} {
			ln := lineOf(m)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("expected %s (line %d) to be eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("select and break-less infinite loops in early exit and guard accounting", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/selexit\n\ngo 1.24\n")
		lines := []string{
			`package selexit`,
			``,
			`type T struct {`,
			`	X int`,
			`}`,
			`func lookup() *T { return nil }`,
			`func done() bool { return false }`,
			``,
			`func DeadThenSelectAndInfiniteFor(c bool, a, b <-chan struct{}, p, q, r *T) int {`,
			`	if p == nil { // G:dead-then-select`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		p = lookup()`,
			`		select {`,
			`		case <-a:`,
			`			return 1`,
			`		case <-b:`,
			`			return 2`,
			`		}`,
			`	}`,
			`	if q == nil { // G:dead-then-empty-select`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		q = lookup()`,
			`		select {}`,
			`	}`,
			`	if r == nil { // G:dead-then-inf-for`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		r = lookup()`,
			`		for true {`,
			`		}`,
			`	}`,
			`	return p.X + q.X + r.X // U:dead-then-uses`,
			`}`,
			``,
			`func FallthroughSelectAndForWithBreak(c bool, a, b <-chan struct{}, p, q, r, s *T) int {`,
			`	if p == nil { // G:select-break-dirty`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		p = lookup()`,
			`		select {`,
			`		case <-a:`,
			`			return 1`,
			`		case <-b:`,
			`			break`,
			`		}`,
			`	}`,
			`	if q == nil { // G:labeled-select-break-dirty`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		q = lookup()`,
			`	sel:`,
			`		select {`,
			`		case <-a:`,
			`			return 1`,
			`		case <-b:`,
			`			for {`,
			`				break sel`,
			`			}`,
			`		}`,
			`	}`,
			`	if r == nil { // G:for-break-dirty`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		r = lookup()`,
			`		for {`,
			`			if done() {`,
			`				break`,
			`			}`,
			`		}`,
			`	}`,
			`	if s == nil { // G:labeled-for-break-dirty`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		s = lookup()`,
			`	loop:`,
			`		for {`,
			`			if done() {`,
			`				break loop`,
			`			}`,
			`		}`,
			`	}`,
			`	return p.X + q.X + r.X + s.X // U:fallthrough-uses`,
			`}`,
			``,
			`func GuardBodiesWithSelectAndInfiniteLoop(a, b <-chan struct{}, p, q, r, s, u, v, w *T) int {`,
			`	if p == nil { // NRE:guard-empty-select`,
			`		select {}`,
			`	}`,
			`	_ = p.X`,
			`	if q == nil { // NRE:guard-inf-for`,
			`		for {`,
			`		}`,
			`	}`,
			`	_ = q.X`,
			`	if r == nil { // NRE:guard-inf-for-true`,
			`		for true {`,
			`		}`,
			`	}`,
			`	_ = r.X`,
			`	if s == nil { // NRE:guard-select-mixed-block`,
			`		select {`,
			`		case <-a:`,
			`			return 0`,
			`		case <-b:`,
			`			select {}`,
			`		}`,
			`	}`,
			`	_ = s.X`,
			`	if u == nil { // G:guard-select-return`,
			`		select {`,
			`		case <-a:`,
			`			return 0`,
			`		case <-b:`,
			`			return 1`,
			`		}`,
			`	}`,
			`	if v == nil { // G:guard-select-return-panic`,
			`		select {`,
			`		case <-a:`,
			`			return 0`,
			`		case <-b:`,
			`			panic("nil")`,
			`		}`,
			`	}`,
			`	if w == nil { // NOTGUARD:select-break`,
			`		select {`,
			`		case <-a:`,
			`			return 0`,
			`		case <-b:`,
			`			break`,
			`		}`,
			`	}`,
			`	return u.X + v.X + w.X // U:guard-select-uses`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "selexit.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, line := range lines {
				if strings.Contains(line, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			targetByLine[tgt.site.Line] = tgt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:dead-then-select",
			"G:dead-then-empty-select",
			"G:dead-then-inf-for",
			"G:guard-select-return",
			"G:guard-select-return-panic",
		} {
			ln := lineOf(m)
			tgt, ok := targetByLine[ln]
			if !ok {
				t.Fatalf("expected %s (line %d) to be eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
			if tgt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) must have invalidated=false", m, ln)
			}
		}

		for _, m := range []string{
			"G:select-break-dirty",
			"G:labeled-select-break-dirty",
			"G:for-break-dirty",
			"G:labeled-for-break-dirty",
		} {
			ln := lineOf(m)
			tgt, ok := targetByLine[ln]
			if !ok {
				t.Fatalf("expected %s (line %d) in targets; inelig=%q", m, ln, ineligByLine[ln])
			}
			if !tgt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) must have invalidated=true (branch can fall through via break)", m, ln)
			}
		}

		for _, m := range []string{
			"NRE:guard-empty-select",
			"NRE:guard-inf-for",
			"NRE:guard-inf-for-true",
			"NRE:guard-select-mixed-block",
			"NOTGUARD:select-break",
		} {
			ln := lineOf(m)
			if _, ok := targetByLine[ln]; ok {
				t.Errorf("%s (line %d) must NOT be in eligible targets", m, ln)
			}
		}

		if got := unsupported["non-return-exit"]; got != 4 {
			t.Errorf("unsupported[non-return-exit] = %d, want 4 (all=%v)", got, unsupported)
		}

		colOf := func(line int, tok string) int {
			idx := strings.Index(lines[line-1], tok)
			if idx < 0 {
				t.Fatalf("token %q not found on line %d", tok, line)
			}
			return idx + 1
		}
		type oracleSpec struct {
			guardMarker string
			useMarker   string
			tok         string
			ptrName     string
		}
		cleanOracles := []oracleSpec{
			{"G:dead-then-select", "U:dead-then-uses", "p.X", "p"},
			{"G:dead-then-empty-select", "U:dead-then-uses", "q.X", "q"},
			{"G:dead-then-inf-for", "U:dead-then-uses", "r.X", "r"},
			{"G:guard-select-return", "U:guard-select-uses", "u.X", "u"},
			{"G:guard-select-return-panic", "U:guard-select-uses", "v.X", "v"},
		}
		dirtyBaseline := []oracleSpec{
			{"", "U:fallthrough-uses", "p.X", "p"},
			{"", "U:fallthrough-uses", "q.X", "q"},
			{"", "U:fallthrough-uses", "r.X", "r"},
			{"", "U:fallthrough-uses", "s.X", "s"},
		}
		makeSelectOracle := func(faultyDeadThen bool) func(nilguard.Config) (*analysis.Analyzer, error) {
			return func(nilguard.Config) (*analysis.Analyzer, error) {
				return &analysis.Analyzer{
					Name: "select_exit_oracle",
					Doc:  "conforming strict analyzer for select/infinite-loop exit test",
					Run: func(pass *analysis.Pass) (any, error) {
						for _, f := range pass.Files {
							tf := pass.Fset.File(f.Pos())
							if tf == nil || filepath.Base(tf.Name()) != "selexit.go" {
								continue
							}
							mutatedLines := make(map[int]bool)
							ast.Inspect(f, func(n ast.Node) bool {
								if ifStmt, ok := n.(*ast.IfStmt); ok {
									if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
										mutatedLines[tf.Line(ifStmt.Pos())] = true
									}
								}
								return true
							})
							report := func(line int, tok, ptr string) {
								col := colOf(line, tok)
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(line) + token.Pos(col-1),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  fmt.Sprintf(`unguarded use of pointer %q`, ptr),
								})
							}
							for _, b := range dirtyBaseline {
								report(lineOf(b.useMarker), b.tok, b.ptrName)
							}
							for i, g := range cleanOracles {
								if (faultyDeadThen && i == 0) || mutatedLines[lineOf(g.guardMarker)] {
									report(lineOf(g.useMarker), g.tok, g.ptrName)
								}
							}
						}
						return nil, nil
					},
				}, nil
			}
		}

		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeSelectOracle(false))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(conforming): %v", err)
		}
		if rep.TotalGuards != 5 || rep.Detected != 5 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.Ineligible != 4 {
			t.Errorf("conforming oracle = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Inelig:%d",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Ineligible)
		}
		faultyRep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeSelectOracle(true))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(faulty): %v", err)
		}
		if faultyRep.BaselineConflicts != 1 || faultyRep.Missed != 1 {
			t.Errorf("faulty oracle reporting dead-then select p.X must trigger BaselineConflict+Missed; got Conflicts:%d Missed:%d",
				faultyRep.BaselineConflicts, faultyRep.Missed)
		}
	})
}

func TestGate4RecursiveCondsLoopIIFERecoveryCallerGuardsAndAltCol(t *testing.T) {
	t.Run("Item 1: recursive left-to-right cond evaluation in if, switch, and loop back-edge for OR and AND", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/reccond\n\ngo 1.24\n")
		lines := []string{
			`package reccond`,
			``,
			`import "encoding/json"`,
			``,
			`type T struct{ X int }`,
			``,
			// 1a. Post-guard if with ||: left nil-check must NOT erase right-hand invalidation.
			`func PostIfOrInvalidated(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:if-or-inv`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		if p == nil || json.Unmarshal(b, &p) != nil {`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:if-or-inv`,
			`}`,
			``,
			// 1b. Post-guard if with &&: left non-nil check must NOT erase right-hand invalidation.
			`func PostIfAndInvalidated(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:if-and-inv`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		if p != nil && json.Unmarshal(b, &p) != nil {`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:if-and-inv`,
			`}`,
			``,
			// 1c. Negative control: right-hand nil check AFTER left-hand invalidation keeps use clean.
			`func PostIfOrReguardedClean(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:if-or-clean`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		if json.Unmarshal(b, &p) != nil || p == nil {`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:if-or-clean`,
			`}`,
			``,
			// 1d. Tagless switch with ||: left nil-check must NOT erase right-hand invalidation.
			`func PostSwitchOrInvalidated(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:sw-or-inv`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		switch {`,
			`		case p == nil || json.Unmarshal(b, &p) != nil:`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:sw-or-inv`,
			`}`,
			``,
			// 1e. Tagless switch with &&: left non-nil check must NOT erase right-hand invalidation.
			`func PostSwitchAndInvalidated(c bool, b []byte, p *T) int {`,
			`	if p == nil { // G:sw-and-inv`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		switch {`,
			`		case p != nil && json.Unmarshal(b, &p) != nil:`,
			`			return 0`,
			`		}`,
			`	}`,
			`	return p.X // U:sw-and-inv`,
			`}`,
			``,
			// 1f. Loop back-edge with ||: right-hand invalidation survives to next iteration.
			`func LoopBackEdgeOrInvalidated(cond bool, b []byte, p *T) int {`,
			`	if p == nil { // G:loop-or-inv`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X // U:loop-or-inv`,
			`		if p == nil || json.Unmarshal(b, &p) != nil {`,
			`			return sum`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// 1g. Loop back-edge with &&: right-hand invalidation survives to next iteration.
			`func LoopBackEdgeAndInvalidated(cond bool, b []byte, p *T) int {`,
			`	if p == nil { // G:loop-and-inv`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X // U:loop-and-inv`,
			`		if p != nil && json.Unmarshal(b, &p) != nil {`,
			`			return sum`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// 1h. Loop back-edge negative control: right-hand nil check AFTER left-hand invalidation keeps use clean.
			`func LoopBackEdgeOrReguardedClean(cond bool, b []byte, p *T) int {`,
			`	if p == nil { // G:loop-or-clean`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X // U:loop-or-clean`,
			`		if json.Unmarshal(b, &p) != nil || p == nil {`,
			`			return sum`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// 1i. Loop back-edge tagless switch with ||.
			`func LoopSwitchOrInvalidated(cond bool, b []byte, p *T) int {`,
			`	if p == nil { // G:loop-sw-or-inv`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X // U:loop-sw-or-inv`,
			`		switch {`,
			`		case p == nil || json.Unmarshal(b, &p) != nil:`,
			`			return sum`,
			`		}`,
			`	}`,
			`	return sum`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "reccond.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		colOf := func(line int, tok string) int {
			idx := strings.Index(lines[line-1], tok)
			if idx < 0 {
				t.Fatalf("token %q not found on line %d", tok, line)
			}
			return idx + 1
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}

		invalidatedMarkers := []string{
			"G:if-or-inv",
			"G:if-and-inv",
			"G:sw-or-inv",
			"G:sw-and-inv",
			"G:loop-or-inv",
			"G:loop-and-inv",
			"G:loop-sw-or-inv",
		}
		for _, m := range invalidatedMarkers {
			ln := lineOf(m)
			tgt, ok := byLine[ln]
			if !ok {
				t.Fatalf("expected %s (line %d) in raw targets; inelig=%+v", m, ln, inelig)
			}
			if !tgt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected allPostUsesInvalidated=true; postUses=%+v", m, ln, tgt.postUses)
			}
		}

		cleanMarkers := []string{
			"G:if-or-clean",
			"G:loop-or-clean",
		}
		for _, m := range cleanMarkers {
			ln := lineOf(m)
			tgt, ok := byLine[ln]
			if !ok {
				t.Fatalf("expected %s (line %d) in raw targets; inelig=%+v", m, ln, inelig)
			}
			if tgt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected clean postUse (invalidated=false); postUses=%+v", m, ln, tgt.postUses)
			}
		}

		// End-to-end oracle: baseline reports all 7 invalidated uses, and mutation reports the 2 clean uses.
		invUses := []string{"U:if-or-inv", "U:if-and-inv", "U:sw-or-inv", "U:sw-and-inv", "U:loop-or-inv", "U:loop-and-inv", "U:loop-sw-or-inv"}
		cleanSpecs := [][2]string{
			{"G:if-or-clean", "U:if-or-clean"},
			{"G:loop-or-clean", "U:loop-or-clean"},
		}
		oracle := func(nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "reccond_oracle",
				Doc:  "strict oracle for recursive short-circuit condition evaluation",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil || filepath.Base(tf.Name()) != "reccond.go" {
							continue
						}
						mutated := make(map[int]bool)
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
									mutated[tf.Line(ifStmt.Pos())] = true
								}
							}
							return true
						})
						report := func(uMarker string) {
							ln := lineOf(uMarker)
							col := colOf(ln, "p.X")
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(ln) + token.Pos(col-1),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  `unguarded use of pointer "p"`,
							})
						}
						for _, u := range invUses {
							report(u)
						}
						for _, sp := range cleanSpecs {
							if mutated[lineOf(sp[0])] {
								report(sp[1])
							}
						}
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracle)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.TotalGuards != 2 || rep.Detected != 2 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.Ineligible != 7 {
			t.Errorf("reccond oracle = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Inelig:%d; results=%+v; inelig=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Ineligible, rep.Results, rep.IneligibleGuards)
		}
	})

	t.Run("Item 2: return and defer inside loops inside direct sync IIFEs", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/loopiife\n\ngo 1.24\n")
		lines := []string{
			`package loopiife`,
			``,
			`type T struct{ X int }`,
			`func done() bool { return false }`,
			`func lookup() *T { return nil }`,
			`func next() *T { return nil }`,
			``,
			// 2a. Loop-return invalidation in sync IIFE: guard MUST stay Eligible (NOT dropped as non-nil origin).
			`func LoopReturnInvalidatesOriginInSyncIIFE() int {`,
			`	p := &T{X: 1}`,
			`	func() {`,
			`		for {`,
			`			if done() {`,
			`				p = lookup()`,
			`				return`,
			`			}`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:loop-ret-inval`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// 2b. Loop-return non-nil proof in sync IIFE: outer guard MUST be Ineligible.
			`func LoopReturnProvesNonNilInSyncIIFE(p *T) int {`,
			`	if p == nil { // I:loop-ret-nonnil`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		for {`,
			`			p = next()`,
			`			if p != nil {`,
			`				return`,
			`			}`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 2c. Loop-defer invalidation in sync IIFE (forward): p := &T{} invalidated by deferred closure in loop -> Eligible.
			`func LoopDeferInvalidatesOriginInSyncIIFE() int {`,
			`	p := &T{X: 1}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			defer func() { p = nil }()`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:loop-defer-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// 2d. Loop-defer invalidation in sync IIFE (post-guard): post-use invalidated=true.
			`func LoopDeferInvalidatesPostGuardInSyncIIFE(p *T) int {`,
			`	if p == nil { // G:loop-defer-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			defer func() { p = nil }()`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 2e. Loop-defer recover() in sync IIFE (forward): recover registered inside loop catches subsequent panic -> Eligible.
			`func LoopDeferRecoverForwardInSyncIIFE(p *T) int {`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			defer func() { _ = recover() }()`,
			`		}`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:loop-recover-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// 2f. Loop-defer recover() in sync IIFE (post-guard): recover registered inside loop catches panic -> outer guard stays Eligible.
			`func LoopDeferRecoverPostGuardInSyncIIFE(p *T) int {`,
			`	if p == nil { // G:loop-recover-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			defer func() { _ = recover() }()`,
			`		}`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 2g. Loop-carried recover() registered AFTER panic inside loop catches iter-1 panic (forward).
			`func LoopCarriedRecoverAfterPanicInSyncIIFE(p *T) int {`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			if p == nil {`,
			`				panic("nil")`,
			`			}`,
			`			defer func() { _ = recover() }()`,
			`			p = lookup()`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:loop-carried-recover`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "loopiife.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:loop-ret-inval",
			"G:loop-defer-fwd",
			"G:loop-recover-fwd",
			"G:loop-recover-post",
			"G:loop-carried-recover",
		} {
			ln := lineOf(m)
			tgt, ok := byLine[ln]
			if !ok {
				t.Fatalf("expected %s (line %d) to be Eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
			if tgt.allPostUsesInvalidated() {
				t.Errorf("expected %s (line %d) to have clean post-use; postUses=%+v", m, ln, tgt.postUses)
			}
		}

		postDeferLn := lineOf("G:loop-defer-post")
		if tgt, ok := byLine[postDeferLn]; !ok || !tgt.allPostUsesInvalidated() {
			t.Errorf("G:loop-defer-post (line %d) expected invalidated=true; ok=%v tgt=%+v inelig=%q",
				postDeferLn, ok, tgt, ineligByLine[postDeferLn])
		}

		nonNilLn := lineOf("I:loop-ret-nonnil")
		if _, ok := byLine[nonNilLn]; ok {
			t.Errorf("I:loop-ret-nonnil (line %d) must NOT be Eligible", nonNilLn)
		}
		if reason := ineligByLine[nonNilLn]; reason != "reassigned before dereference" {
			t.Errorf("I:loop-ret-nonnil (line %d) reason = %q, want reassigned before dereference", nonNilLn, reason)
		}
	})

	t.Run("Item 3: guard inside direct sync IIFE protecting caller use is explicitly counted in Unsupported", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/iifecaller\n\ngo 1.24\n")
		lines := []string{
			`package iifecaller`,
			``,
			`type T struct{ X int }`,
			`func lookup() *T { return nil }`,
			``,
			// 3a. Sync IIFE panic guard protecting caller use (captured var) -> Unsupported[sync-iife-caller-use].
			`func SyncIIFEPanicProtectsCaller(p *T) int {`,
			`	func() {`,
			`		if p == nil { // U:panic-caller`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 3b. Sync IIFE return guard with caller use (captured var) -> Unsupported[sync-iife-caller-use].
			`func SyncIIFEReturnBeforeCaller(p *T) int {`,
			`	func() {`,
			`		if p == nil { // U:ret-caller`,
			`			return`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 3c. Sync IIFE panic guard on param bound to caller arg -> Unsupported[sync-iife-caller-use].
			`func SyncIIFEParamProtectsCaller(p *T) int {`,
			`	func(x *T) {`,
			`		if x == nil { // U:param-caller`,
			`			panic("nil")`,
			`		}`,
			`	}(p)`,
			`	return p.X`,
			`}`,
			``,
			// 3d. Nested sync IIFE panic guard protecting outer caller use -> Unsupported[sync-iife-caller-use].
			`func NestedSyncIIFEPanicProtectsCaller(p *T) int {`,
			`	func() {`,
			`		func() {`,
			`			if p == nil { // U:nested-caller`,
			`				panic("nil")`,
			`			}`,
			`		}()`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 3e. Positive control: guard inside sync IIFE with local use INSIDE IIFE stays Eligible.
			`func SyncIIFELocalUseEligible(p *T) int {`,
			`	return func() int {`,
			`		if p == nil { // G:iife-local`,
			`			return 0`,
			`		}`,
			`		return p.X`,
			`	}()`,
			`}`,
			``,
			// 3f. Negative controls: no caller use / local var / async go closure -> NOT counted as sync-iife-caller-use.
			`func SyncIIFENoCallerUse(p *T) {`,
			`	func() {`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`}`,
			``,
			`func SyncIIFELocalVarGuard(p *T) int {`,
			`	func() {`,
			`		q := lookup()`,
			`		if q == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func GoClosureNotSyncIIFE(p *T) int {`,
			`	go func() {`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "iifecaller.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(targets) != 1 || targets[0].site.Line != lineOf("G:iife-local") {
			t.Errorf("targets = %+v, want single eligible guard at G:iife-local (line %d)", targets, lineOf("G:iife-local"))
		}
		if len(inelig) != 3 {
			t.Errorf("inelig = %+v, want 3 no-subsequent-use negative controls", inelig)
		}
		for _, ig := range inelig {
			if ig.Reason != ineligibleNoSubsequentUse {
				t.Errorf("inelig %+v reason = %q, want %q", ig.Site, ig.Reason, ineligibleNoSubsequentUse)
			}
		}
		if got := unsupported[unsupportedSyncIIFECallerUse]; got != 4 {
			t.Errorf("unsupported[%s] = %d, want 4 (all=%v)", unsupportedSyncIIFECallerUse, got, unsupported)
		}
		totalAccounted := len(targets) + len(inelig) + unsupported[unsupportedSyncIIFECallerUse]
		if totalAccounted != 8 {
			t.Errorf("total accounted guards = %d, want 8 (1 eligible + 3 no-subsequent-use + 4 unsupported)", totalAccounted)
		}
	})

	t.Run("Item 4: deferFuncVarMayRecover gaps and visible recover() runtime-panic pre-panic joins", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/recovergaps\n\ngo 1.24\n")
		lines := []string{
			`package recovergaps`,
			``,
			`import "sync"`,
			``,
			`type T struct{ X int }`,
			`func safe() {}`,
			`func rec() { _ = recover() }`,
			`func work() {}`,
			``,
			// 4a. Uninitialized local func var `var cleanup func(); defer cleanup()` -> potentially recovering (forward & post-guard).
			`func UninitDeferFuncVarForward(p *T) int {`,
			`	func() {`,
			`		var cleanup func()`,
			`		defer cleanup()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:uninit-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func UninitDeferFuncVarPostGuard(p *T) int {`,
			`	if p == nil { // G:uninit-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		var cleanup func()`,
			`		defer cleanup()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 4b. Closure-mutated local func var `fn := safe; func() { fn = rec }(); defer fn()` -> potentially recovering.
			`func ClosureMutatedDeferVarForward(p *T) int {`,
			`	func() {`,
			`		fn := safe`,
			`		func() { fn = rec }()`,
			`		defer fn()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:clmut-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ClosureMutatedDeferVarPostGuard(p *T) int {`,
			`	if p == nil { // G:clmut-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		fn := safe`,
			`		func() { fn = rec }()`,
			`		defer fn()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// 4c. Positive control: directly initialized non-recovering local func var stays non-recovering.
			`func DirectSafeDeferVarNonRecovering(p *T) int {`,
			`	func() {`,
			`		fn := safe`,
			`		defer fn()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // I:safe-defer-var`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// 4d. Explicit recover() + runtime panic ops (deref, slice index, map write, type assert, call) BEFORE p = &T{} -> Eligible.
			`func ExplicitRecoverDerefBeforeAssign(q *T) int {`,
			`	var p *T`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = q.X`,
			`		p = &T{X: 1}`,
			`	}()`,
			`	if p == nil { // G:rec-deref-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ExplicitRecoverDerefPostGuard(p, q *T) int {`,
			`	if p == nil { // G:rec-deref-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = q.X`,
			`		p = &T{X: 1}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			`func ExplicitRecoverRuntimeOpsBeforeAssign(s []int, m map[string]int, anyVal any) int {`,
			`	var p1, p2, p3, p4 *T`,
			`	func() {`,
			`		defer rec()`,
			`		_ = s[0]`,
			`		p1 = &T{X: 1}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		m["k"] = 1`,
			`		p2 = &T{X: 2}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = anyVal.(*T)`,
			`		p3 = &T{X: 3}`,
			`	}()`,
			`	func() {`,
			`		r := func() { _ = recover() }`,
			`		defer r()`,
			`		work()`,
			`		p4 = &T{X: 4}`,
			`	}()`,
			`	if p1 == nil { // G:rec-index`,
			`		return 0`,
			`	}`,
			`	if p2 == nil { // G:rec-mapwrite`,
			`		return 0`,
			`	}`,
			`	if p3 == nil { // G:rec-assert`,
			`		return 0`,
			`	}`,
			`	if p4 == nil { // G:rec-call`,
			`		return 0`,
			`	}`,
			`	return p1.X + p2.X + p3.X + p4.X`,
			`}`,
			``,
			// 4e. Negative controls: p = &T{} BEFORE panicking op -> Ineligible; non-recovering defer -> Ineligible.
			`func ExplicitRecoverAssignBeforeDerefIneligible(q *T) int {`,
			`	var p *T`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		p = &T{X: 1}`,
			`		_ = q.X`,
			`	}()`,
			`	if p == nil { // I:assign-before-deref`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func NonRecoveringDeferDerefIneligible(mu *sync.Mutex, q *T) int {`,
			`	var p *T`,
			`	func() {`,
			`		defer mu.Unlock()`,
			`		_ = q.X`,
			`		p = &T{X: 1}`,
			`	}()`,
			`	if p == nil { // I:nonrec-defer`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "recovergaps.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:uninit-fwd",
			"G:uninit-post",
			"G:clmut-fwd",
			"G:clmut-post",
			"G:rec-deref-fwd",
			"G:rec-deref-post",
			"G:rec-index",
			"G:rec-mapwrite",
			"G:rec-assert",
			"G:rec-call",
		} {
			ln := lineOf(m)
			if _, ok := byLine[ln]; !ok {
				t.Errorf("expected %s (line %d) to be Eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
		}

		for _, m := range []string{"I:safe-defer-var", "I:assign-before-deref", "I:nonrec-defer"} {
			ln := lineOf(m)
			if _, ok := byLine[ln]; ok {
				t.Errorf("expected %s (line %d) to be Ineligible, got Eligible", m, ln)
			}
			if ineligByLine[ln] == "" {
				t.Errorf("expected %s (line %d) in IneligibleGuards", m, ln)
			}
		}
	})

	t.Run("Item 5: altPos populated for selector, star, array index/slice, and map writes", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/altcol\n\ngo 1.24\n")
		lines := []string{
			`package altcol`,
			``,
			`type T struct{ Field int }`,
			``,
			`func UseSelector(p *T) int {`,
			`	if p == nil { // G:sel`,
			`		return 0`,
			`	}`,
			`	return p.Field // U:sel`,
			`}`,
			``,
			`func UseStar(p *int) int {`,
			`	if p == nil { // G:star`,
			`		return 0`,
			`	}`,
			`	return *p // U:star`,
			`}`,
			``,
			`func UseArrayIndex(a *[4]int) int {`,
			`	if a == nil { // G:arr-idx`,
			`		return 0`,
			`	}`,
			`	return a[0] // U:arr-idx`,
			`}`,
			``,
			`func UseArraySlice(a *[4]int) []int {`,
			`	if a == nil { // G:arr-slice`,
			`		return nil`,
			`	}`,
			`	return a[0:2] // U:arr-slice`,
			`}`,
			``,
			`func UseMapWrite(m map[string]int) {`,
			`	if m == nil { // G:map-write`,
			`		return`,
			`	}`,
			`	m["k"] = 1 // U:map-write`,
			`}`,
			``,
			`func UseMapInc(m map[string]int) {`,
			`	if m == nil { // G:map-inc`,
			`		return`,
			`	}`,
			`	m["k"]++ // U:map-inc`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "altcol.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		colOf := func(line int, tok string) int {
			idx := strings.Index(lines[line-1], tok)
			if idx < 0 {
				t.Fatalf("token %q not found on line %d (%q)", tok, line, lines[line-1])
			}
			return idx + 1
		}

		targets, _, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}

		type altCase struct {
			guardMarker string
			useMarker   string
			primaryTok  string
			altTok      string
			badCol      int
			ptrName     string
			isMap       bool
		}
		cases := []altCase{
			{"G:sel", "U:sel", "p.Field", "Field", 1, "p", false},
			{"G:star", "U:star", "*p", "p //", 1, "p", false},
			{"G:arr-idx", "U:arr-idx", "a[0]", "[0]", 1, "a", false},
			{"G:arr-slice", "U:arr-slice", "a[0:2]", "[0:2]", 1, "a", false},
			{"G:map-write", "U:map-write", `m["k"]`, `["k"]`, 1, "m", true},
			{"G:map-inc", "U:map-inc", `m["k"]++`, `["k"]++`, 1, "m", true},
		}

		for _, tc := range cases {
			tgt, ok := byLine[lineOf(tc.guardMarker)]
			if !ok {
				t.Fatalf("expected %s in targets", tc.guardMarker)
			}
			useLn := lineOf(tc.useMarker)
			wantCol := colOf(useLn, tc.primaryTok)
			wantAltCol := colOf(useLn, tc.altTok)
			if len(tgt.postUses) != 1 {
				t.Fatalf("%s postUses = %+v, want 1 use", tc.guardMarker, tgt.postUses)
			}
			got := tgt.postUses[0]
			if got.line != useLn || got.col != wantCol || got.altCol != wantAltCol {
				t.Errorf("%s postUse = (line=%d col=%d altCol=%d), want (line=%d col=%d altCol=%d)",
					tc.guardMarker, got.line, got.col, got.altCol, useLn, wantCol, wantAltCol)
			}
		}

		makeOracle := func(mode string) func(nilguard.Config) (*analysis.Analyzer, error) {
			return func(nilguard.Config) (*analysis.Analyzer, error) {
				return &analysis.Analyzer{
					Name: "altcol_oracle_" + mode,
					Doc:  "oracle anchoring on primary, secondary altCol, or unrelated column",
					Run: func(pass *analysis.Pass) (any, error) {
						for _, f := range pass.Files {
							tf := pass.Fset.File(f.Pos())
							if tf == nil || filepath.Base(tf.Name()) != "altcol.go" {
								continue
							}
							mutated := make(map[int]bool)
							ast.Inspect(f, func(n ast.Node) bool {
								if ifStmt, ok := n.(*ast.IfStmt); ok {
									if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
										mutated[tf.Line(ifStmt.Pos())] = true
									}
								}
								return true
							})
							for _, tc := range cases {
								if !mutated[lineOf(tc.guardMarker)] {
									continue
								}
								useLn := lineOf(tc.useMarker)
								var col int
								switch mode {
								case "primary":
									col = colOf(useLn, tc.primaryTok)
								case "alt":
									col = colOf(useLn, tc.altTok)
								case "bad":
									col = tc.badCol
								}
								cat := nilguard.CategoryUnguardedPointer
								msg := fmt.Sprintf(`unguarded use of pointer %q`, tc.ptrName)
								if tc.isMap {
									cat = nilguard.CategoryNilMapWrite
									msg = fmt.Sprintf(`nil map write on %q`, tc.ptrName)
								}
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(useLn) + token.Pos(col-1),
									Category: cat,
									Message:  msg,
								})
							}
						}
						return nil, nil
					},
				}, nil
			}
		}

		for _, mode := range []string{"primary", "alt"} {
			rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeOracle(mode))
			if err != nil {
				t.Fatalf("runGuardDeletionPackages(%s): %v", mode, err)
			}
			if rep.TotalGuards != len(cases) || rep.Detected != len(cases) || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 {
				t.Errorf("mode=%s report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v",
					mode, rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Results)
			}
		}

		badRep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, makeOracle("bad"))
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(bad): %v", err)
		}
		if badRep.TotalGuards != len(cases) || badRep.Detected != 0 || badRep.Missed != len(cases) {
			t.Errorf("mode=bad report = Total:%d Detected:%d Missed:%d, want 0 detected / %d missed",
				badRep.TotalGuards, badRep.Detected, badRep.Missed, len(cases))
		}
	})

	t.Run("Edge cases: cond pairs, goto-loop IIFE, return-vs-panic IIFE caller, and runtime panic ops", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/edge5\n\ngo 1.24\n")
		reqDir := filepath.Join(dir, "stretchr", "testify", "require")
		if err := os.MkdirAll(reqDir, 0o755); err != nil {
			t.Fatalf("MkdirAll: %v", err)
		}
		writeTestFile(t, filepath.Join(reqDir, "require.go"), `package require
type TestingT interface{}
func True(t TestingT, v bool, args ...any) {}
func False(t TestingT, v bool, args ...any) {}
`)
		lines := []string{
			`package edge5`,
			``,
			`import (`,
			`	"encoding/json"`,
			`	"log"`,
			`	"os"`,
			`	"example.com/edge5/stretchr/testify/require"`,
			`)`,
			``,
			`type T struct{ X int }`,
			`func (T) ValM() {}`,
			`type Wrap struct{ P *T }`,
			`type I interface{ M() }`,
			`func lookup() *T { return nil }`,
			`var extCleanup = func() { _ = os.Stdout }`,
			`func useInt(int) {}`,
			`func noop() {}`,
			``,
			// Item 1 edge cases: negations, bool-const comparisons, eq/uneq pairs, and testify require inside loops.
			`func LoopCondEdgeCases(t require.TestingT, cond bool, b []byte, p, q *T) int {`,
			`	if p == nil { // G:edge-not-eq`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for cond {`,
			`		sum += p.X`,
			`		if !(p != nil && json.Unmarshal(b, &p) == nil) == false {`,
			`			if p == q && q != nil {`,
			`				continue`,
			`			}`,
			`			if p != q && q == nil {`,
			`				continue`,
			`			}`,
			`		}`,
			`		if false && json.Unmarshal(b, &p) != nil {`,
			`			return 0`,
			`		}`,
			`		if true || json.Unmarshal(b, &p) != nil {`,
			`			continue`,
			`		}`,
			`		require.True(t, p != nil && json.Unmarshal(b, &p) == nil, "msg")`,
			`		require.False(t, p == nil || json.Unmarshal(b, &p) != nil, "msg")`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func PostCondPairsAndRequire(t require.TestingT, c bool, b []byte, p, q, r *T) int {`,
			`	if p == nil { // G:post-pairs`,
			`		return 0`,
			`	}`,
			`	if c {`,
			`		if q == r && q == nil && p != r {`,
			`			return 0`,
			`		}`,
			`		if q == r && q != nil && p == r {`,
			`			return 0`,
			`		}`,
			`		require.False(t, p == nil || json.Unmarshal(b, &p) != nil, "msg")`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// Item 2 edge cases: goto-labeled for & range loops inside sync IIFE + continue-based back-edge.
			`func GotoLoopInSyncIIFE(c bool, xs []int) int {`,
			`	p := &T{X: 1}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			if c {`,
			`				goto insideFor`,
			`			}`,
			`			continue`,
			`		insideFor:`,
			`			defer func() { p = nil }()`,
			`			p = lookup()`,
			`			return`,
			`		}`,
			`	}()`,
			`	q := &T{X: 2}`,
			`	func() {`,
			`		for range xs {`,
			`			if c {`,
			`				goto insideRange`,
			`			}`,
			`			continue`,
			`		insideRange:`,
			`			defer func() { _ = recover() }()`,
			`			q = lookup()`,
			`			return`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:goto-for-iife`,
			`		return 0`,
			`	}`,
			`	if q == nil { // G:goto-range-iife`,
			`		return 0`,
			`	}`,
			`	return p.X + q.X`,
			`}`,
			``,
			`func ContinueLoopRecoverInPostSyncIIFE(p *T, c bool) int {`,
			`	if p == nil { // G:cont-loop-recover`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		for i := 0; i < 2; i++ {`,
			`			if c {`,
			`				defer func() { _ = recover() }()`,
			`				continue`,
			`			}`,
			`			if p == nil {`,
			`				panic("nil")`,
			`			}`,
			`			return`,
			`		}`,
			`	}()`,
			`	return p.X`,
			`}`,
			``,
			// Item 3 edge cases: trailing return (reaches caller -> unsupported), trailing unconditional panic (cannot reach caller), param sub-path.
			`func SyncIIFETrailingReturnVsPanic(p *T, w *Wrap, c bool) int {`,
			`	func() {`,
			`		if p == nil { // U:trailing-ret`,
			`			panic("nil")`,
			`		}`,
			`		if c {`,
			`			return`,
			`		}`,
			`		panic("other")`,
			`	}()`,
			`	func() {`,
			`		if p == nil { // NOT:always-panic`,
			`			panic("nil")`,
			`		}`,
			`		panic("always")`,
			`	}()`,
			`	func(s *Wrap) {`,
			`		if s.P == nil { // U:param-subpath`,
			`			panic("nil")`,
			`		}`,
			`	}(w)`,
			`	return p.X + w.P.X`,
			`}`,
			``,
			// Item 4 edge cases: log.Panic with opaque defer (non-explicit recover) + range-written defer var + diverse runtime panic ops.
			`func OpaqueDeferLogPanicAndRangeVar(p *T, fnCh chan func()) int {`,
			`	func() {`,
			`		defer extCleanup()`,
			`		if p == nil {`,
			`			log.Panic("nil")`,
			`		}`,
			`	}()`,
			`	func() {`,
			`		fn := noop`,
			`		func() {`,
			`			for fn = range fnCh {`,
			`			}`,
			`		}()`,
			`		defer fn()`,
			`		if p == nil {`,
			`			panic("nil")`,
			`		}`,
			`	}()`,
			`	if p == nil { // G:log-panic-opaque`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ExplicitRecoverAllRuntimePanicOps(q *T, arr *[2]int, s []int, ch chan int, iface I, m map[any]int, a, b int, anyVal any) int {`,
			`	var p1, p2, p3, p4, p5, p6, p7, p8, p9, p10 *T`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a / b`,
			`		p1 = &T{X: 1}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = ([2]int)(s)`,
			`		p2 = &T{X: 2}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = s[0:1]`,
			`		p3 = &T{X: 3}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		close(ch)`,
			`		p4 = &T{X: 4}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		ch <- 1`,
			`		p5 = &T{X: 5}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = iface.M`,
			`		p6 = &T{X: 6}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		delete(m, anyVal)`,
			`		p7 = &T{X: 7}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		for _, v := range arr {`,
			`			_ = v`,
			`		}`,
			`		p8 = &T{X: 8}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		switch q.X {`,
			`		case 1:`,
			`		}`,
			`		p9 = &T{X: 9}`,
			`	}()`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		switch anyVal.(type) {`,
			`		case int:`,
			`		}`,
			`		go useInt(q.X)`,
			`		defer useInt(q.X)`,
			`		_ = q.ValM`,
			`		p10 = &T{X: 10}`,
			`	}()`,
			`	if p1 == nil { // G:rp1`,
			`		return 0`,
			`	}`,
			`	if p2 == nil { // G:rp2`,
			`		return 0`,
			`	}`,
			`	if p3 == nil { // G:rp3`,
			`		return 0`,
			`	}`,
			`	if p4 == nil { // G:rp4`,
			`		return 0`,
			`	}`,
			`	if p5 == nil { // G:rp5`,
			`		return 0`,
			`	}`,
			`	if p6 == nil { // G:rp6`,
			`		return 0`,
			`	}`,
			`	if p7 == nil { // G:rp7`,
			`		return 0`,
			`	}`,
			`	if p8 == nil { // G:rp8`,
			`		return 0`,
			`	}`,
			`	if p9 == nil { // G:rp9`,
			`		return 0`,
			`	}`,
			`	if p10 == nil { // G:rp10`,
			`		return 0`,
			`	}`,
			`	return p1.X + p2.X + p3.X + p4.X + p5.X + p6.X + p7.X + p8.X + p9.X + p10.X`,
			`}`,
			``,
			// Post-guard sync IIFE explicit-recover runtime panic on switch/typeswitch/for/range + const &&/|| + generic/map/conv panics.
			`func ExplicitRecoverPostAndGeneric[S ~[]int](p, q *T, xs S, s []int, arr *[2]int, m map[any]int, anyVal any, flag bool) int {`,
			`	if p == nil { // G:rec-post-ctrl`,
			`		return 0`,
			`	}`,
			`	ok1 := true && flag`,
			`	ok2 := false || !flag`,
			`	_ = ok1 && ok2`,
			`	if p == q && (true && flag) && (false || flag) && (q != nil) {`,
			`		_ = p.X`,
			`	}`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		switch v := q.X; v {`,
			`		case 1:`,
			`			return`,
			`			_ = v`,
			`		}`,
			`		switch v := q.X; anyVal.(type) {`,
			`		case int:`,
			`			_ = v`,
			`		}`,
			`		for i := q.X; i < 1; i++ {`,
			`			_ = xs[0]`,
			`			_ = m[anyVal]`,
			`			_ = (*[2]int)(s)`,
			`		}`,
			`		for _, v := range arr {`,
			`			_ = v`,
			`		}`,
			`		p = &T{X: 1}`,
			`	}()`,
			`	for flag {`,
			`		if p == q && useBool() && q != nil {`,
			`			break`,
			`		}`,
			`	}`,
			`	if p == q && useBool() && q != nil {`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			`func useBool() bool { return false }`,
		}
		writeTestFile(t, filepath.Join(dir, "edge5.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, tgt := range targets {
			byLine[tgt.site.Line] = tgt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"G:goto-for-iife",
			"G:goto-range-iife",
			"G:cont-loop-recover",
			"G:log-panic-opaque",
			"G:rec-post-ctrl",
			"G:rp1", "G:rp2", "G:rp3", "G:rp4", "G:rp5", "G:rp6", "G:rp7", "G:rp8", "G:rp9", "G:rp10",
		} {
			ln := lineOf(m)
			if _, ok := byLine[ln]; !ok {
				t.Errorf("expected %s (line %d) to be Eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
		}
		if tgt, ok := byLine[lineOf("G:post-pairs")]; !ok || !tgt.allPostUsesInvalidated() {
			t.Errorf("G:post-pairs expected invalidated=true; ok=%v tgt=%+v", ok, tgt)
		}
		// 4 sync-iife-caller-use guards: ContinueLoopRecoverInPostSyncIIFE, U:trailing-ret, U:param-subpath,
		// and OpaqueDeferLogPanicAndRangeVar's panic guard (NOT:always-panic cannot reach caller; log.Panic is non-return-exit).
		if got := unsupported[unsupportedSyncIIFECallerUse]; got != 4 {
			t.Errorf("unsupported[%s] = %d, want 4 (all=%v)", unsupportedSyncIIFECallerUse, got, unsupported)
		}
		if got := unsupported["non-return-exit"]; got != 1 {
			t.Errorf("unsupported[non-return-exit] = %d, want 1 (all=%v)", got, unsupported)
		}
	})
}

func TestOptimisticCopyAndEscapeByStorageOracle(t *testing.T) {
	dir := t.TempDir()
	writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/copyescape\n\ngo 1.25\n")

	lines := []string{
		`package copyescape`,
		``,
		`import "net/http"`,
		``,
		`type User struct{ X int }`,
		`type Holder struct {`,
		`	Ptr    **User`,
		`	ReqPtr **http.Request`,
		`	Any    any`,
		`}`,
		`type OuterHolder struct{ H Holder }`,
		`func (h Holder) UseVal() { _ = h }`,
		`func useHolder(h Holder) { _ = h }`,
		`func useHolderPtr(h *Holder) { _ = h }`,
		`func usePtrPtr(p **User) { _ = p }`,
		`func useSlice(s []**User) { _ = s }`,
		`func useMap(m map[string]**User) { _ = m }`,
		`func drainChan(ch chan **User) { _ = ch }`,
		`func sinkAny(v any) { _ = v }`,
		`func getKey() string { return "k" }`,
		``,
		// 1. copy(dst, src) retains proven non-nil optimistically: second guard is Ineligible!
		`func CopyRetainsNonNilSecondGuardIneligible(items, src []*User) {`,
		`	if items[0] == nil { // I:copy-first`,
		`		return`,
		`	}`,
		`	copy(items, src)`,
		`	if items[0] == nil { // I:copy-second`,
		`		return`,
		`	}`,
		`	_ = items[0].X`,
		`}`,
		``,
		// 2. copy(dst, src) keeps post-use invalidated=false (Eligible, faulty baseline -> BaselineConflict).
		`func CopyPostGuardNotInvalidated(items, src []*User) {`,
		`	if items[0] == nil { // E:copy-post`,
		`		return`,
		`	}`,
		`	copy(items, src)`,
		`	_ = items[0].X // U:copy-post`,
		`}`,
		``,
		// 3. append on non-fresh slice keeps proven non-nil on elements optimistically.
		`func AppendRetainsNonNil(items []*User) {`,
		`	if items[0] == nil { // I:append-first`,
		`		return`,
		`	}`,
		`	_ = append(items[:0], &User{})`,
		`	if items[0] == nil { // I:append-second`,
		`		return`,
		`	}`,
		`	_ = items[0].X`,
		`}`,
		``,
		// 4. copy(items, src) clears knownNil & localNilEvidence on trusted elements.
		`func CopyClearsZeroNilEvidence(src []*http.Request, n int) {`,
		`	items := make([]*http.Request, n)`,
		`	copy(items, src)`,
		`	if items[0] == nil { // I:copy-clears-zero`,
		`		return`,
		`	}`,
		`	_ = items[0].Method`,
		`	litItems := []*http.Request{nil}`,
		`	copy(litItems, src)`,
		`	if litItems[0] == nil { // I:copy-clears-known-nil`,
		`		return`,
		`	}`,
		`	_ = litItems[0].Method`,
		`}`,
		``,
		// 4b. copy(dst, src) propagates addrTargets from src to dst so useSlice(dst) invalidates!
		`func CopyPropagatesAddrHolders(u *User, dst []**User) {`,
		`	if u == nil { // E:copy-addr-prop`,
		`		return`,
		`	}`,
		`	src := []**User{&u}`,
		`	copy(dst, src)`,
		`	useSlice(dst)`,
		`	_ = u.X`,
		`}`,
		``,
		// 4c. Map, slice, and nested-struct composite literal field/element addrs.
		`func CompositeLitMapSliceNestedAddrs(u1, u2, u3 *User) {`,
		`	if u1 == nil { // E:comp-map-elem`,
		`		return`,
		`	}`,
		`	mp := map[string]**User{"k": &u1}`,
		`	usePtrPtr(mp["k"])`,
		`	_ = u1.X`,
		`	if u2 == nil { // E:comp-slice-elem`,
		`		return`,
		`	}`,
		`	sl := []**User{&u2}`,
		`	usePtrPtr(sl[0])`,
		`	_ = u2.X`,
		`	if u3 == nil { // E:comp-nested-struct`,
		`		return`,
		`	}`,
		`	oh := OuterHolder{H: Holder{Ptr: &u3}}`,
		`	usePtrPtr(oh.H.Ptr)`,
		`	_ = u3.X`,
		`}`,
		``,
		// 5. Contrast: clear(items) STILL invalidates proven non-nil facts.
		`func ClearStillInvalidates(items []*User) {`,
		`	if items[0] == nil { // E:clear-first`,
		`		return`,
		`	}`,
		`	clear(items)`,
		`	_ = items[0].X`,
		`}`,
		``,
		// 6. Escape-by-storage (h.Ptr = &u, Holder{Ptr: &u}, ch <- &u, ptrs[0] = &u, m[k] = &u, append, any(&u)):
		//    keeps non-nil facts AND invalidated=false!
		`func EscapeByStorageFieldNoCall(u *User, h Holder) {`,
		`	if u == nil { // E:esc-field`,
		`		return`,
		`	}`,
		`	h.Ptr = &u`,
		`	_ = u.X // U:esc-field`,
		`}`,
		``,
		`func EscapeByStorageFieldSecondGuardIneligible(u *User, h Holder) {`,
		`	if u == nil { // I:esc-field-first`,
		`		return`,
		`	}`,
		`	h.Ptr = &u`,
		`	if u == nil { // I:esc-field-second`,
		`		return`,
		`	}`,
		`	_ = u.X`,
		`}`,
		``,
		`func EscapeByStorageCompositeAndChanAndSliceAndMap(u1, u2, u3, u4, u5, u6 *User, ch chan **User, ptrs []**User, m map[string]**User, h Holder) {`,
		`	if u1 == nil { // E:esc-comp`,
		`		return`,
		`	}`,
		`	h1 := Holder{Ptr: &u1}`,
		`	_ = h1`,
		`	_ = u1.X // U:esc-comp`,
		`	if u2 == nil { // E:esc-chan`,
		`		return`,
		`	}`,
		`	ch <- &u2`,
		`	_ = u2.X // U:esc-chan`,
		`	if u3 == nil { // E:esc-slice`,
		`		return`,
		`	}`,
		`	ptrs[0] = &u3`,
		`	_ = u3.X // U:esc-slice`,
		`	if u4 == nil { // E:esc-map`,
		`		return`,
		`	}`,
		`	m[getKey()] = &u4`,
		`	_ = u4.X // U:esc-map`,
		`	if u5 == nil { // E:esc-append`,
		`		return`,
		`	}`,
		`	ptrs = append(ptrs, &u5)`,
		`	_ = u5.X // U:esc-append`,
		`	if u6 == nil { // E:esc-typeconv`,
		`		return`,
		`	}`,
		`	h.Any = any(&u6)`,
		`	_ = u6.X // U:esc-typeconv`,
		`}`,
		``,
		// 7. [R-DOWNGRADE] item 5: escape-by-storage clears zero-value localNilEvidence on trusted type.
		`func EscapeByStorageDowngradesTrustedNilEvidence(h Holder, ch chan **http.Request) {`,
		`	var r1 *http.Request`,
		`	h.ReqPtr = &r1`,
		`	if r1 == nil { // I:downgrade-field`,
		`		return`,
		`	}`,
		`	_ = r1.Method`,
		`	var r2 *http.Request`,
		`	_ = Holder{ReqPtr: &r2}`,
		`	if r2 == nil { // I:downgrade-comp`,
		`		return`,
		`	}`,
		`	_ = r2.Method`,
		`	var r3 *http.Request`,
		`	ch <- &r3`,
		`	if r3 == nil { // I:downgrade-chan`,
		`		return`,
		`	}`,
		`	_ = r3.Method`,
		`}`,
		``,
		// 8. Contrasts: subsequent call use(h), use(&h), h.UseVal(), *h.Ptr = nil,
		//    h := Holder{Ptr: &u}; use(h)/use(h.Ptr), sink(Holder{Ptr: &u}),
		//    mutate(&u), useSlice(ptrs), useMap(m), drainChan(ch) ALL invalidate u!
		`func EscapeThenCallInvalidates(u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11 *User, h Holder, ptrs []**User, m map[string]**User, ch chan **User) {`,
		`	if u1 == nil { // E:call-use-h`,
		`		return`,
		`	}`,
		`	h.Ptr = &u1`,
		`	useHolder(h)`,
		`	_ = u1.X`,
		`	if u2 == nil { // E:call-use-addr-h`,
		`		return`,
		`	}`,
		`	h.Ptr = &u2`,
		`	useHolderPtr(&h)`,
		`	_ = u2.X`,
		`	if u3 == nil { // E:call-val-method`,
		`		return`,
		`	}`,
		`	h.Ptr = &u3`,
		`	h.UseVal()`,
		`	_ = u3.X`,
		`	if u4 == nil { // E:star-write`,
		`		return`,
		`	}`,
		`	h.Ptr = &u4`,
		`	*h.Ptr = nil`,
		`	_ = u4.X`,
		`	if u5 == nil { // E:comp-then-use-h`,
		`		return`,
		`	}`,
		`	h5 := Holder{Ptr: &u5}`,
		`	useHolder(h5)`,
		`	_ = u5.X`,
		`	if u6 == nil { // E:comp-then-use-field`,
		`		return`,
		`	}`,
		`	h6 := Holder{Ptr: &u6}`,
		`	usePtrPtr(h6.Ptr)`,
		`	_ = u6.X`,
		`	if u7 == nil { // E:direct-sink-comp`,
		`		return`,
		`	}`,
		`	sinkAny(Holder{Ptr: &u7})`,
		`	_ = u7.X`,
		`	if u8 == nil { // E:direct-mutate`,
		`		return`,
		`	}`,
		`	usePtrPtr(&u8)`,
		`	_ = u8.X`,
		`	if u9 == nil { // E:slice-then-call`,
		`		return`,
		`	}`,
		`	ptrs[0] = &u9`,
		`	useSlice(ptrs)`,
		`	_ = u9.X`,
		`	if u10 == nil { // E:map-then-call`,
		`		return`,
		`	}`,
		`	m[getKey()] = &u10`,
		`	useMap(m)`,
		`	_ = u10.X`,
		`	if u11 == nil { // E:chan-then-call`,
		`		return`,
		`	}`,
		`	ch <- &u11`,
		`	drainChan(ch)`,
		`	_ = u11.X`,
		`}`,
		``,
		// 9. Forward pass: second guard after h.Ptr = &u; use(h) IS Eligible!
		`func ForwardPassEscapeThenCallSecondGuardEligible(u *User, h Holder) {`,
		`	if u == nil { // I:fwd-use-first`,
		`		return`,
		`	}`,
		`	h.Ptr = &u`,
		`	useHolder(h)`,
		`	if u == nil { // E:fwd-use-second`,
		`		return`,
		`	}`,
		`	_ = u.X`,
		`}`,
		``,
		// 10. Loop pass: h.Ptr = &u alone preserves non-nil; h.Ptr = &u; useHolder(h) invalidates!
		`func LoopEscapeStorageVsCall(u1, u2 *User, h Holder, cond bool) {`,
		`	if u1 == nil { // E:loop-esc-only`,
		`		return`,
		`	}`,
		`	for cond {`,
		`		h.Ptr = &u1`,
		`		_ = u1.X`,
		`	}`,
		`	if u2 == nil { // E:loop-esc-call`,
		`		return`,
		`	}`,
		`	for cond {`,
		`		h.Ptr = &u2`,
		`		useHolder(h)`,
		`		_ = u2.X`,
		`	}`,
		`}`,
	}
	src := strings.Join(lines, "\n") + "\n"
	writeTestFile(t, filepath.Join(dir, "copyescape.go"), src)

	lineOf := func(marker string) int {
		for i, l := range lines {
			if strings.Contains(l, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
	if err != nil {
		t.Fatalf("findGuardTargets: %v", err)
	}
	byLine := make(map[int]guardTarget, len(targets))
	for _, gt := range targets {
		byLine[gt.site.Line] = gt
	}
	ineligByLine := make(map[int]string, len(inelig))
	for _, ig := range inelig {
		ineligByLine[ig.Site.Line] = ig.Reason
	}

	// Verify copy/append/escape-by-storage second guards are Ineligible ("already guarded by dominating nil check").
	for _, m := range []string{"I:copy-second", "I:append-second", "I:esc-field-second"} {
		ln := lineOf(m)
		if got := ineligByLine[ln]; got != "already guarded by dominating nil check" {
			t.Errorf("%s (line %d) reason = %q, want %q", m, ln, got, "already guarded by dominating nil check")
		}
	}
	// Verify copy & escape-by-storage clear zero-value localNilEvidence on trusted *http.Request.
	for _, m := range []string{"I:copy-clears-zero", "I:copy-clears-known-nil", "I:downgrade-field", "I:downgrade-comp", "I:downgrade-chan"} {
		ln := lineOf(m)
		if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
			t.Errorf("%s (line %d) reason = %q, want %q", m, ln, got, "trusted type *net/http.Request")
		}
	}
	// Verify escape-by-storage & copy guards stay Eligible with invalidated=false.
	for _, m := range []string{
		"E:copy-post", "E:esc-field", "E:esc-comp", "E:esc-chan",
		"E:esc-slice", "E:esc-map", "E:esc-append", "E:esc-typeconv", "E:loop-esc-only",
	} {
		ln := lineOf(m)
		gt, ok := byLine[ln]
		if !ok {
			t.Errorf("%s (line %d) expected Eligible; inelig=%q", m, ln, ineligByLine[ln])
			continue
		}
		if gt.allPostUsesInvalidated() {
			t.Errorf("%s (line %d) expected invalidated=false, got true (uses=%+v)", m, ln, gt.postUses)
		}
	}
	// Verify clear & direct/holder-call contrasts set invalidated=true!
	for _, m := range []string{
		"E:clear-first", "E:copy-addr-prop", "E:comp-map-elem", "E:comp-slice-elem", "E:comp-nested-struct",
		"E:call-use-h", "E:call-use-addr-h", "E:call-val-method",
		"E:star-write", "E:comp-then-use-h", "E:comp-then-use-field",
		"E:direct-sink-comp", "E:direct-mutate", "E:slice-then-call",
		"E:map-then-call", "E:chan-then-call", "E:loop-esc-call",
	} {
		ln := lineOf(m)
		gt, ok := byLine[ln]
		if !ok {
			t.Errorf("%s (line %d) expected Eligible; inelig=%q", m, ln, ineligByLine[ln])
			continue
		}
		if !gt.allPostUsesInvalidated() {
			t.Errorf("%s (line %d) expected invalidated=true, got false (uses=%+v)", m, ln, gt.postUses)
		}
	}
	// Verify forward pass second guard after h.Ptr = &u; useHolder(h) IS Eligible!
	if _, ok := byLine[lineOf("E:fwd-use-second")]; !ok {
		t.Errorf("E:fwd-use-second expected Eligible; inelig=%q", ineligByLine[lineOf("E:fwd-use-second")])
	}

	// End-to-end BaselineConflict verification: a faulty analyzer that wrongly reports
	// `u.X` in `EscapeByStorageFieldNoCall` (line U:esc-field) on the unmodified baseline
	// MUST produce a BaselineConflict (NOT hide the guard as "already reported in baseline")!
	// By contrast, a baseline report on `u1.X` in `EscapeThenCallInvalidates` (after useHolder(h))
	// IS explained by invalidation -> "already reported in baseline", NOT BaselineConflict.
	t.Run("faulty baseline on escape-by-storage produces BaselineConflict", func(t *testing.T) {
		escDir := t.TempDir()
		writeTestFile(t, filepath.Join(escDir, "go.mod"), "module example.com/escconflict\n\ngo 1.25\n")
		escSrc := strings.Join([]string{
			`package escconflict`,
			``,
			`type User struct{ X int }`,
			`type Holder struct{ Ptr **User }`,
			`func useHolder(h Holder) { _ = h }`,
			``,
			`func FaultyBaselineStorage(u *User, h Holder) int {`,
			`	if u == nil {`, // line 8: Eligible, invalidated=false -> BaselineConflict!
			`		return 0`,
			`	}`,
			`	h.Ptr = &u`,
			`	return u.X`, // line 12: faulty baseline reports here
			`}`,
			``,
			`func ConformingBaselineAfterUse(u *User, h Holder) int {`,
			`	if u == nil {`, // line 16: invalidated=true -> "already reported in baseline" (NO conflict)
			`		return 0`,
			`	}`,
			`	h.Ptr = &u`,
			`	useHolder(h)`,
			`	return u.X`, // line 21: conforming baseline reports here
			`}`,
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(escDir, "esc.go"), escSrc)

		faultyFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "faulty_storage_oracle",
				Doc:  "reports u.X on line 12 and line 21 even in unmodified baseline",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							sel, ok := n.(*ast.SelectorExpr)
							if !ok || sel.Sel.Name != "X" {
								return true
							}
							line := pass.Fset.Position(sel.Pos()).Line
							if line == 12 || line == 21 {
								pass.Report(analysis.Diagnostic{
									Pos:      sel.Pos(),
									Category: nilguard.CategoryUnguardedPointer,
									Message:  `pointer "u" may be nil`,
								})
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(escDir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, faultyFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.TotalGuards != 1 || rep.BaselineConflicts != 1 {
			t.Fatalf("TotalGuards=%d BaselineConflicts=%d, want 1, 1 (results=%+v inelig=%+v)",
				rep.TotalGuards, rep.BaselineConflicts, rep.Results, rep.IneligibleGuards)
		}
		if rep.Results[0].Site.Line != 8 || !rep.Results[0].BaselineConflict {
			t.Errorf("Results[0] = %+v, want Line=8 BaselineConflict=true", rep.Results[0])
		}
		if rep.Ineligible != 1 || rep.IneligibleByReason["already reported in baseline"] != 1 {
			t.Errorf("Ineligible=%d IneligibleByReason=%v, want 1 already reported in baseline",
				rep.Ineligible, rep.IneligibleByReason)
		}
	})
}

func TestRangeDefiniteAssignAndMakeSliceZeroNilEvidence(t *testing.T) {
	dir := t.TempDir()
	writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/rangemake\n\ngo 1.25\n")

	lines := []string{
		`package rangemake`,
		``,
		`import "net/http"`,
		``,
		`type ReqHolder struct{ Req *http.Request }`,
		`type ReqSliceHolder struct{ Items []*http.Request }`,
		`func populateReqs(xs []*http.Request) { _ = xs }`,
		``,
		// 1. Range-header definite overwrite resets stale localNilEvidence on bare var, field, and index!
		`func RangeHeaderResetsVarNilEvidence(reqs []*http.Request) {`,
		`	var r *http.Request`,
		`	for _, r = range reqs {`,
		`		if r == nil { // I:range-var-trusted`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`}`,
		``,
		`func RangeHeaderResetsFieldAndIndexNilEvidence(reqs []*http.Request) {`,
		`	h := ReqHolder{}`,
		`	for _, h.Req = range reqs {`,
		`		if h.Req == nil { // I:range-field-trusted`,
		`			return`,
		`		}`,
		`		_ = h.Req.Method`,
		`	}`,
		`	var arr [2]*http.Request`,
		`	for _, arr[0] = range reqs {`,
		`		if arr[0] == nil { // I:range-idx-trusted`,
		`			return`,
		`		}`,
		`		_ = arr[0].Method`,
		`	}`,
		`}`,
		``,
		// 2. Contrast: 0-iteration exit preserves pre-loop var nil-evidence!
		`func RangeZeroIterExitPreservesPreLoopNilEvidence(reqs []*http.Request) {`,
		`	var r *http.Request`,
		`	for _, r = range reqs {`,
		`		_ = r`,
		`	}`,
		`	if r == nil { // E:range-zero-exit`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`}`,
		``,
		// 3. Contrast: range over nil-containing literal still seeds localNilEvidence!
		`func RangeOverNilLitSeedsNilEvidence() {`,
		`	var r *http.Request`,
		`	for _, r = range []*http.Request{nil} {`,
		`		if r == nil { // E:range-nil-lit`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`}`,
		``,
		// 4. make([]*http.Request, n) / make([]*http.Request, n, cap) / make([]*http.Request, 3)
		//    seeds zero-value element localNilEvidence!
		`func MakeSliceSeedsZeroNilEvidence(n, capN, i int, req *http.Request) {`,
		`	items := make([]*http.Request, n)`,
		`	if items[0] == nil { // E:make-n-idx0`,
		`		return`,
		`	}`,
		`	_ = items[0].Method`,
		`	itemsCap := make([]*http.Request, n, capN)`,
		`	if itemsCap[i] == nil { // E:make-ncap-idxi`,
		`		return`,
		`	}`,
		`	_ = itemsCap[i].Method`,
		`	itemsConst := make([]*http.Request, 3)`,
		`	if itemsConst[1] == nil { // E:make-const3`,
		`		return`,
		`	}`,
		`	_ = itemsConst[1].Method`,
		`	itemsCopy := make([]*http.Request, n)`,
		`	rCopy := itemsCopy[0]`,
		`	if rCopy == nil { // E:make-copy-r`,
		`		return`,
		`	}`,
		`	_ = rCopy.Method`,
		`	itemsRange := make([]*http.Request, n)`,
		`	for _, r := range itemsRange {`,
		`		if r == nil { // E:make-range`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`	itemsStruct := make([]ReqHolder, n)`,
		`	if itemsStruct[0].Req == nil { // E:make-struct-elem`,
		`		return`,
		`	}`,
		`	_ = itemsStruct[0].Req.Method`,
		`	itemsArr := make([][2]*http.Request, n)`,
		`	if itemsArr[0][0] == nil { // E:make-arr-elem`,
		`		return`,
		`	}`,
		`	_ = itemsArr[0][0].Method`,
		`	_ = make([][0]*http.Request, n)`,
		`	_ = make([]int, n)`,
		`	itemsLen := make([]*http.Request, n)`,
		`	if len(itemsLen) == 0 {`,
		`		return`,
		`	}`,
		`	if itemsLen[0] == nil { // E:make-after-len`,
		`		return`,
		`	}`,
		`	_ = itemsLen[0].Method`,
		`	itemsComp := ReqSliceHolder{Items: make([]*http.Request, n)}`,
		`	if itemsComp.Items[0] == nil { // E:make-in-comp`,
		`		return`,
		`	}`,
		`	_ = itemsComp.Items[0].Method`,
		`	itemsOverwrite := make([]*http.Request, n)`,
		`	itemsOverwrite[0] = req`,
		`	if itemsOverwrite[0] == nil { // I:make-overwritten-0`,
		`		return`,
		`	}`,
		`	_ = itemsOverwrite[0].Method`,
		`	if itemsOverwrite[1] == nil { // E:make-unwritten-1`,
		`		return`,
		`	}`,
		`	_ = itemsOverwrite[1].Method`,
		`	itemsZero := make([]*http.Request, 0, n)`,
		`	if itemsZero[0] == nil { // I:make-len0`,
		`		return`,
		`	}`,
		`	_ = itemsZero[0].Method`,
		`	itemsPop := make([]*http.Request, n)`,
		`	populateReqs(itemsPop)`,
		`	if itemsPop[0] == nil { // I:make-populated`,
		`		return`,
		`	}`,
		`	_ = itemsPop[0].Method`,
		`}`,
	}
	src := strings.Join(lines, "\n") + "\n"
	writeTestFile(t, filepath.Join(dir, "rangemake.go"), src)

	lineOf := func(marker string) int {
		for i, l := range lines {
			if strings.Contains(l, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
		category    string
	}
	rules := []oracleRule{
		{"E:range-zero-exit", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:range-nil-lit", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:make-n-idx0", 3, "items[0]", nilguard.CategoryUnguardedPath},
		{"E:make-ncap-idxi", 3, "itemsCap[i]", nilguard.CategoryUnguardedPath},
		{"E:make-const3", 3, "itemsConst[1]", nilguard.CategoryUnguardedPath},
		{"E:make-copy-r", 3, "rCopy", nilguard.CategoryUnguardedPointer},
		{"E:make-range", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:make-struct-elem", 3, "itemsStruct[0].Req", nilguard.CategoryUnguardedPath},
		{"E:make-arr-elem", 3, "itemsArr[0][0]", nilguard.CategoryUnguardedPath},
		{"E:make-after-len", 3, "itemsLen[0]", nilguard.CategoryUnguardedPath},
		{"E:make-in-comp", 3, "itemsComp.Items[0]", nilguard.CategoryUnguardedPath},
		{"E:make-unwritten-1", 3, "itemsOverwrite[1]", nilguard.CategoryUnguardedPath},
	}

	// Build an independent oracle analyzer that reports each rule's deref iff its guard was mutated to `if false`.
	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "rangemake_oracle",
			Doc:  "independent oracle for range-header and make([]*T, n) tests",
			Run: func(pass *analysis.Pass) (any, error) {
				deleted := make(map[int]bool)
				for _, f := range pass.Files {
					ast.Inspect(f, func(n ast.Node) bool {
						ifStmt, ok := n.(*ast.IfStmt)
						if !ok {
							return true
						}
						if id, isID := unwrapParens(ifStmt.Cond).(*ast.Ident); isID && id.Name == "false" {
							deleted[pass.Fset.Position(ifStmt.Pos()).Line] = true
						}
						return true
					})
				}
				for _, r := range rules {
					gl := lineOf(r.guardMarker)
					if !deleted[gl] {
						continue
					}
					dl := gl + r.diagOffset
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							sel, ok := n.(*ast.SelectorExpr)
							if !ok || sel.Sel.Name != "Method" {
								return true
							}
							if pass.Fset.Position(sel.Pos()).Line == dl {
								pass.Report(analysis.Diagnostic{
									Pos:      sel.Pos(),
									Category: r.category,
									Message:  fmt.Sprintf("pointer %q may be nil", r.target),
								})
							}
							return true
						})
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(rangemake): %v", err)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 {
		t.Fatalf("rangemake recall: total=%d detected=%d missed=%d conflicts=%d errors=%d (want total=%d detected=%d); inelig=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, len(rules), len(rules), rep.IneligibleGuards)
	}
	ineligByLine := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	for _, m := range []string{
		"I:range-var-trusted", "I:range-field-trusted", "I:range-idx-trusted",
		"I:make-overwritten-0", "I:make-len0", "I:make-populated",
	} {
		ln := lineOf(m)
		if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
			t.Errorf("%s (line %d) reason = %q, want %q", m, ln, got, "trusted type *net/http.Request")
		}
	}
}

func TestExprMayPanicShiftsAndInterfaceEquality(t *testing.T) {
	t.Run("direct exprMayPanic and simpleStmtMayPanic cases", func(t *testing.T) {
		src := `package panicexpr

type Box struct {
	V any
}
type SafeBox struct {
	X int
	P *Box
}
type SignedInt interface{ ~int | ~int64 }
type UnsignedInt interface{ ~uint | ~uint64 }

func checks[S SignedInt, U UnsignedInt, C comparable](
	x int,
	n int,
	u uint,
	s S,
	ug U,
	a, b any,
	box1, box2 Box,
	sb1, sb2 SafeBox,
	arr1, arr2 [2]any,
	empty1, empty2 [0]any,
	c1, c2 C,
	mb map[Box]int,
) {
	// Panicking shifts & compound shifts & generic division
	_ = x << n         // P:shl-signed
	_ = x >> n         // P:shr-signed
	_ = x << s         // P:shl-generic-signed
	_ = s / s          // P:quo-generic-int
	x <<= n            // PS:shl-assign-signed
	x >>= n            // PS:shr-assign-signed
	x /= n             // PS:quo-assign-int
	x %= n             // PS:rem-assign-int
	// Non-panicking shifts & generic comparable union equality
	_ = x << 2         // NP:shl-const
	_ = x >> 0         // NP:shr-const
	_ = x << u         // NP:shl-uint
	_ = x >> ug        // NP:shr-generic-uint
	_ = s == s         // NP:eql-generic-int
	x <<= u            // NPS:shl-assign-uint
	x /= 2             // NPS:quo-assign-nonzero
	// Panicking interface/struct/array/type-param equalities and map ops
	_ = a == b         // P:eql-any
	_ = a != b         // P:neq-any
	_ = a == 1         // P:eql-any-int
	_ = box1 == box2   // P:eql-box-iface
	_ = arr1 == arr2   // P:eql-arr-iface
	_ = c1 == c2       // P:eql-comparable-tp
	_ = mb[box1]       // P:map-idx-box-iface
	delete(mb, box1)   // P:map-del-box-iface
	// Non-panicking equalities
	_ = a == nil       // NP:eql-any-nil
	_ = nil != a       // NP:neq-nil-any
	_ = x == n         // NP:eql-int
	_ = sb1 == sb2     // NP:eql-safebox-ptr
	_ = empty1 == empty2 // NP:eql-empty-arr
}
`
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, "panicexpr.go", src, parser.ParseComments)
		if err != nil {
			t.Fatalf("ParseFile: %v", err)
		}
		info := &types.Info{
			Types:      make(map[ast.Expr]types.TypeAndValue),
			Defs:       make(map[*ast.Ident]types.Object),
			Uses:       make(map[*ast.Ident]types.Object),
			Selections: make(map[*ast.SelectorExpr]*types.Selection),
		}
		tcfg := &types.Config{}
		if _, err := tcfg.Check("panicexpr", fset, []*ast.File{f}, info); err != nil {
			t.Fatalf("types.Config.Check: %v", err)
		}

		srcLines := strings.Split(src, "\n")
		markerAtLine := make(map[int]string)
		for i, l := range srcLines {
			if _, after, ok := strings.Cut(l, "// "); ok {
				markerAtLine[i+1] = strings.TrimSpace(after)
			}
		}

		var fnBody *ast.BlockStmt
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Name.Name == "checks" {
				fnBody = fd.Body
			}
		}
		if fnBody == nil {
			t.Fatalf("checks body not found")
		}

		checked := 0
		for _, stmt := range fnBody.List {
			ln := fset.Position(stmt.Pos()).Line
			marker := markerAtLine[ln]
			if marker == "" {
				continue
			}
			checked++
			switch {
			case strings.HasPrefix(marker, "P:"):
				var expr ast.Expr
				switch s := stmt.(type) {
				case *ast.AssignStmt:
					expr = s.Rhs[0]
				case *ast.ExprStmt:
					expr = s.X
				}
				if !exprMayPanic(info, expr) {
					t.Errorf("%s (line %d): exprMayPanic = false, want true", marker, ln)
				}
			case strings.HasPrefix(marker, "NP:"):
				assign := stmt.(*ast.AssignStmt)
				if exprMayPanic(info, assign.Rhs[0]) {
					t.Errorf("%s (line %d): exprMayPanic = true, want false", marker, ln)
				}
			case strings.HasPrefix(marker, "PS:"):
				if !simpleStmtMayPanic(info, stmt) {
					t.Errorf("%s (line %d): simpleStmtMayPanic = false, want true", marker, ln)
				}
			case strings.HasPrefix(marker, "NPS:"):
				if simpleStmtMayPanic(info, stmt) {
					t.Errorf("%s (line %d): simpleStmtMayPanic = true, want false", marker, ln)
				}
			}
		}
		if checked != 28 {
			t.Fatalf("checked %d marked statements, want 28", checked)
		}
	})

	t.Run("sync IIFE recover preserves pre-panic state on signed shifts and interface equality", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/iifepanic\n\ngo 1.25\n")
		lines := []string{
			`package iifepanic`,
			``,
			`type User struct{ X int }`,
			`type Box struct{ V any }`,
			``,
			`func SignedShiftRecoverForward(p *User, n int) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = 1 << n`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // E:shift-signed-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func UnsignedShiftRecoverForward(p *User, u uint) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = 1 << u`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // I:shift-uint-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func InterfaceEqRecoverForward(p *User, a, b any) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a == b`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // E:iface-eq-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func BoxInterfaceEqRecoverForward(p *User, b1, b2 Box) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = b1 == b2`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // E:box-eq-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func InterfaceNilEqRecoverForward(p *User, a any) int {`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a == nil`,
			`		p = &User{X: 1}`,
			`	}()`,
			`	if p == nil { // I:iface-nil-fwd`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func SignedShiftAndIfaceEqRecoverPostGuard(p1, p2 *User, n int, a, b any) int {`,
			`	if p1 == nil { // E:shift-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = 1 << n`,
			`		p1 = &User{X: 1}`,
			`	}()`,
			`	if p2 == nil { // E:iface-post`,
			`		return 0`,
			`	}`,
			`	func() {`,
			`		defer func() { _ = recover() }()`,
			`		_ = a != b`,
			`		p2 = &User{X: 2}`,
			`	}()`,
			`	return p1.X + p2.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "iifepanic.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, inelig, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		byLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			byLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(inelig))
		for _, ig := range inelig {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{"E:shift-signed-fwd", "E:iface-eq-fwd", "E:box-eq-fwd", "E:shift-post", "E:iface-post"} {
			ln := lineOf(m)
			if _, ok := byLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible; inelig=%q", m, ln, ineligByLine[ln])
			}
		}
		for _, m := range []string{"I:shift-uint-fwd", "I:iface-nil-fwd"} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got == "" {
				t.Errorf("%s (line %d) expected Ineligible, got Eligible", m, ln)
			}
		}
	})
}

func TestIneligibleByReasonAndDeletionSiteBaselineConflict(t *testing.T) {
	t.Run("FormatRecallReport renders sorted IneligibleByReason and UnsupportedByReason", func(t *testing.T) {
		rep := RecallReport{
			TotalGuards:       4,
			Detected:          3,
			Missed:            1,
			BaselineConflicts: 1,
			Errors:            0,
			Ineligible:        3,
			Unsupported:       2,
			RecallRate:        0.75,
			IneligibleByReason: map[string]int{
				"reassigned before dereference":        2,
				"only used in non-panicking operation": 1,
				"zero-count-ignored":                   0,
			},
			UnsupportedByReason: map[string]int{
				"untracked-subsequent-use": 1,
				"compound-condition":       1,
			},
		}
		got := FormatRecallReport(rep)
		want := "Guard-deletion recall: total=4 detected=3 missed=1 conflicts=1 errors=0 ineligible=3 unsupported=2 rate=0.75\n" +
			"Ineligible by reason: only used in non-panicking operation=1, reassigned before dereference=2\n" +
			"Unsupported by reason: compound-condition=1, untracked-subsequent-use=1\n"
		if got != want {
			t.Errorf("FormatRecallReport() =\n%q\nwant:\n%q", got, want)
		}

		empty := FormatRecallReport(RecallReport{IneligibleByReason: map[string]int{"none": 0}})
		wantEmpty := "Guard-deletion recall: total=0 detected=0 missed=0 conflicts=0 errors=0 ineligible=0 unsupported=0 rate=0.00\n"
		if empty != wantEmpty {
			t.Errorf("FormatRecallReport(empty) = %q, want %q", empty, wantEmpty)
		}
	})

	t.Run("deletion-site BaselineConflict detects guarded pointer and alias while ignoring unrelated receiver", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/delsite\n\ngo 1.25\n")
		srcLines := []string{
			`package delsite`,
			``,
			`type User struct{ X int }`,
			`type Svc struct{ def int }`,
			``,
			`func UnrelatedReceiverInGuardBody(s *Svc, p *User) int {`,
			`	if p == nil {`, // line 7: Eligible, BaselineConflict MUST be false!
			`		return s.def`, // line 8: baseline reports unrelated "s" here
			`	}`,
			`	return p.X`, // line 10
			`}`,
			``,
			`func ConflictOnGuardedPointerAtDeletionSite(p *User) int {`,
			`	if p == nil {`, // line 14: Eligible, BaselineConflict MUST be true!
			`		return 0`,
			`	}`,
			`	return p.X`, // line 17
			`}`,
			``,
			`func ConflictOnLiveAliasInsideGuardBody(p *User) int {`,
			`	q := p`,
			`	if p == nil {`, // line 22: Eligible, BaselineConflict MUST be true (q == p)!
			`		return q.X`,   // line 23: baseline reports live alias "q" inside guard body
			`	}`,
			`	return p.X`, // line 25
			`}`,
			``,
			`func CleanGuardWithNoBaselineFindings(p *User) int {`,
			`	if p == nil {`, // line 29: clean, no baseline finding
			`		return 0`,
			`	}`,
			`	return p.X`, // line 32
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "delsite.go"), strings.Join(srcLines, "\n")+"\n")

		factory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "delsite_oracle",
				Doc:  "emits baseline findings on line 8 (s), line 14 (p), line 23 (q) and post-use findings when guards deleted",
				Run: func(pass *analysis.Pass) (any, error) {
					deleted := make(map[int]bool)
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok {
								if id, isID := unwrapParens(ifStmt.Cond).(*ast.Ident); isID && id.Name == "false" {
									deleted[pass.Fset.Position(ifStmt.Pos()).Line] = true
								}
							}
							return true
						})
					}
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							switch x := n.(type) {
							case *ast.SelectorExpr:
								pos := pass.Fset.Position(x.Pos())
								switch pos.Line {
								case 8:
									if x.Sel.Name == "def" {
										pass.Report(analysis.Diagnostic{
											Pos:      x.Pos(),
											Category: nilguard.CategoryUnguardedPointer,
											Message:  `pointer "s" is used in this function but never nil-checked`,
										})
									}
								case 23:
									if x.Sel.Name == "X" {
										pass.Report(analysis.Diagnostic{
											Pos:      x.Pos(),
											Category: nilguard.CategoryUnguardedPointer,
											Message:  `pointer "q" is dereferenced while known nil`,
										})
									}
								case 10:
									if deleted[7] && x.Sel.Name == "X" {
										pass.Report(analysis.Diagnostic{
											Pos:      x.Pos(),
											Category: nilguard.CategoryUnguardedPointer,
											Message:  `pointer "p" may be nil`,
										})
									}
								case 17:
									if deleted[14] && x.Sel.Name == "X" {
										pass.Report(analysis.Diagnostic{
											Pos:      x.Pos(),
											Category: nilguard.CategoryUnguardedPointer,
											Message:  `pointer "p" may be nil`,
										})
									}
								case 25:
									if deleted[22] && x.Sel.Name == "X" {
										pass.Report(analysis.Diagnostic{
											Pos:      x.Pos(),
											Category: nilguard.CategoryUnguardedPointer,
											Message:  `pointer "p" may be nil`,
										})
									}
								case 32:
									if deleted[29] && x.Sel.Name == "X" {
										pass.Report(analysis.Diagnostic{
											Pos:      x.Pos(),
											Category: nilguard.CategoryUnguardedPointer,
											Message:  `pointer "p" may be nil`,
										})
									}
								}
							case *ast.IfStmt:
								pos := pass.Fset.Position(x.Pos())
								if pos.Line == 14 && !deleted[14] {
									pass.Report(analysis.Diagnostic{
										Pos:      x.Cond.Pos(),
										Category: nilguard.CategoryUnguardedPointer,
										Message:  `pointer "p" may be nil`,
									})
								}
							}
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, factory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(delsite): %v", err)
		}
		if rep.TotalGuards != 4 || rep.Detected != 4 || rep.Missed != 0 || rep.Errors != 0 {
			t.Fatalf("delsite recall: total=%d detected=%d missed=%d errors=%d, want 4,4,0,0 (results=%+v)",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, rep.Results)
		}
		if rep.BaselineConflicts != 2 {
			t.Fatalf("delsite BaselineConflicts = %d, want 2 (results=%+v)", rep.BaselineConflicts, rep.Results)
		}
		conflictByLine := make(map[int]bool, len(rep.Results))
		for _, res := range rep.Results {
			conflictByLine[res.Site.Line] = res.BaselineConflict
		}
		if conflictByLine[7] {
			t.Errorf("line 7 (unrelated s.def) BaselineConflict = true, want false")
		}
		if !conflictByLine[14] {
			t.Errorf("line 14 (deletion-site p) BaselineConflict = false, want true")
		}
		if !conflictByLine[22] {
			t.Errorf("line 22 (deletion-site live alias q) BaselineConflict = false, want true")
		}
		if conflictByLine[29] {
			t.Errorf("line 29 (clean guard) BaselineConflict = true, want false")
		}

		// Direct unit check on classifyBaselinePostUses edge cases: col=0 fallback, empty postUses,
		// column outside guardSpan on the same line, and zero guardSpan line fallback.
		target := guardTarget{
			site:              GuardSite{File: "a.go", Line: 10, Pointer: "p"},
			guardSpan:         posSpan{startLine: 10, startCol: 2, endLine: 12, endCol: 3},
			guardMatchTargets: []string{"p", "q"},
			matchTargets:      []string{"p"},
		}
		allRep, anyUnexp := classifyBaselinePostUses(Report{
			Findings: []Finding{{File: "a.go", Line: 11, Col: 0, Message: `pointer "q" is nil`}},
		}, target)
		if allRep || !anyUnexp {
			t.Errorf("classifyBaselinePostUses(col=0 alias inside span) = (%v, %v), want (false, true)", allRep, anyUnexp)
		}
		allRep, anyUnexp = classifyBaselinePostUses(Report{
			Findings: []Finding{{File: "a.go", Line: 11, Col: 5, Message: `pointer "s" is nil`}},
		}, target)
		if allRep || anyUnexp {
			t.Errorf("classifyBaselinePostUses(unrelated s inside span) = (%v, %v), want (false, false)", allRep, anyUnexp)
		}
		allRep, anyUnexp = classifyBaselinePostUses(Report{
			Findings: []Finding{{File: "a.go", Line: 12, Col: 10, Message: `pointer "p" is nil`}},
		}, target)
		if allRep || anyUnexp {
			t.Errorf("classifyBaselinePostUses(col after guardSpan end) = (%v, %v), want (false, false)", allRep, anyUnexp)
		}
		fallbackTarget := guardTarget{
			site: GuardSite{File: "a.go", Line: 10, Pointer: "p"},
		}
		allRep, anyUnexp = classifyBaselinePostUses(Report{
			Findings: []Finding{{File: "a.go", Line: 10, Col: 5, Message: `pointer "p" is nil`}},
		}, fallbackTarget)
		if allRep || !anyUnexp {
			t.Errorf("classifyBaselinePostUses(zero guardSpan line match) = (%v, %v), want (false, true)", allRep, anyUnexp)
		}
	})
}

func TestReviewFindingsPolicyAlignment(t *testing.T) {
	t.Run("Finding 2: bare-local copy resets path depth to 0 in strict mode (u.Profile.Addr.Geo and n = n.Next chains)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/rpathdepth\n\ngo 1.25\n")
		lines := []string{
			`package rpathdepth`,
			``,
			`type Leaf struct{ X int }`,
			`type Geo struct{ X int; TooDeep *Leaf }`,
			`type Addr struct{ Geo *Geo }`,
			`type Profile struct{ Addr *Addr }`,
			`type User struct{ Profile *Profile }`,
			`type Req struct{ User *User }`,
			`type Node struct{ Next *Node; Val int }`,
			``,
			`func CopyDepth3Eligible(req *Req) int {`,
			`	if req == nil || req.User == nil {`,
			`		return 0`,
			`	}`,
			`	u := req.User`,
			`	if u == nil || u.Profile == nil || u.Profile.Addr == nil {`,
			`		return 0`,
			`	}`,
			`	if u.Profile.Addr.Geo == nil { // G:depth3-copy`,
			`		return 0`,
			`	}`,
			`	return u.Profile.Addr.Geo.X`,
			`}`,
			``,
			`func CopyDepth4TooDeep(req *Req) int {`,
			`	if req == nil || req.User == nil {`,
			`		return 0`,
			`	}`,
			`	u := req.User`,
			`	if u == nil || u.Profile == nil || u.Profile.Addr == nil || u.Profile.Addr.Geo == nil {`,
			`		return 0`,
			`	}`,
			`	if u.Profile.Addr.Geo.TooDeep == nil { // U:depth4-copy`,
			`		return 0`,
			`	}`,
			`	return u.Profile.Addr.Geo.TooDeep.X`,
			`}`,
			``,
			`func RepeatedNextHopsEligible(n *Node) int {`,
			`	if n == nil { // G:hop0`,
			`		return 0`,
			`	}`,
			`	n = n.Next`,
			`	if n == nil { // G:hop1`,
			`		return 0`,
			`	}`,
			`	n = n.Next`,
			`	if n == nil { // G:hop2`,
			`		return 0`,
			`	}`,
			`	n = n.Next`,
			`	if n == nil { // G:hop3`,
			`		return 0`,
			`	}`,
			`	if n.Next == nil { // G:hop4-next`,
			`		return 0`,
			`	}`,
			`	return n.Next.Val`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		eligByLine := make(map[int]string, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt.site.Pointer
		}
		for _, tc := range []struct {
			marker string
			ptr    string
		}{
			{"G:depth3-copy", "u.Profile.Addr.Geo"},
			{"G:hop0", "n"},
			{"G:hop1", "n"},
			{"G:hop2", "n"},
			{"G:hop3", "n"},
			{"G:hop4-next", "n.Next"},
		} {
			ln := lineOf(tc.marker)
			if eligByLine[ln] != tc.ptr {
				t.Errorf("%s (line %d) eligible ptr = %q, want %q; ineligible=%+v unsupported=%v",
					tc.marker, ln, eligByLine[ln], tc.ptr, ineligible, unsupported)
			}
		}
		if unsupported["path-too-deep"] != 1 {
			t.Errorf("unsupported[path-too-deep] = %d, want 1 (all=%v)", unsupported["path-too-deep"], unsupported)
		}
	})

	t.Run("Finding 3: exported package vars are NOT guaranteed non-nil in strict mode, contrasting with unexported", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/expkgvar\n\ngo 1.25\n")
		lines := []string{
			`package expkgvar`,
			``,
			`type DB struct{ X int }`,
			`type Config struct{ X int; DB *DB }`,
			``,
			`var Default = &Config{X: 1}`,
			`var defaultCfg = &Config{X: 2}`,
			``,
			`func ExportedDirectGuard() int {`,
			`	if Default == nil { // G:exp-direct`,
			`		return 0`,
			`	}`,
			`	return Default.X`,
			`}`,
			``,
			`func ExportedCopyGuard() int {`,
			`	d := Default`,
			`	if d == nil { // G:exp-copy`,
			`		return 0`,
			`	}`,
			`	return d.X`,
			`}`,
			``,
			`func ExportedPrefixGuards() int {`,
			`	if Default == nil { // G:exp-prefix-base`,
			`		return 0`,
			`	}`,
			`	if Default.DB == nil { // G:exp-prefix-db`,
			`		return 0`,
			`	}`,
			`	return Default.DB.X`,
			`}`,
			``,
			`func ExportedUnguardedPrefixMasksDB() int {`,
			`	if Default.DB == nil { // I:exp-unguarded-prefix`,
			`		return 0`,
			`	}`,
			`	return Default.DB.X`,
			`}`,
			``,
			`func UnexportedDirectGuard() int {`,
			`	if defaultCfg == nil { // I:unexp-direct`,
			`		return 0`,
			`	}`,
			`	return defaultCfg.X`,
			`}`,
			``,
			`func UnexportedCopyGuard() int {`,
			`	d := defaultCfg`,
			`	if d == nil { // I:unexp-copy`,
			`		return 0`,
			`	}`,
			`	return d.X`,
			`}`,
			``,
			`func UnexportedPrefixDBGuard() int {`,
			`	if defaultCfg.DB == nil { // G:unexp-prefix-db`,
			`		return 0`,
			`	}`,
			`	return defaultCfg.DB.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		eligByLine := make(map[int]string, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt.site.Pointer
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, tc := range []struct {
			marker string
			ptr    string
		}{
			{"G:exp-direct", "Default"},
			{"G:exp-copy", "d"},
			{"G:exp-prefix-base", "Default"},
			{"G:exp-prefix-db", "Default.DB"},
			{"G:unexp-prefix-db", "defaultCfg.DB"},
		} {
			ln := lineOf(tc.marker)
			if eligByLine[ln] != tc.ptr {
				t.Errorf("%s (line %d) eligible ptr = %q, want %q; inelig=%q unsupported=%v",
					tc.marker, ln, eligByLine[ln], tc.ptr, ineligByLine[ln], unsupported)
			}
		}
		for _, tc := range []struct {
			marker string
			substr string
		}{
			{"I:exp-unguarded-prefix", "outer pointer prefix Default is unguarded"},
			{"I:unexp-direct", "non-nil package var initialized with address-of expression"},
			{"I:unexp-copy", "non-nil origin: address-of expression"},
		} {
			ln := lineOf(tc.marker)
			if !strings.Contains(ineligByLine[ln], tc.substr) {
				t.Errorf("%s (line %d) ineligible reason = %q, want substring %q", tc.marker, ln, ineligByLine[ln], tc.substr)
			}
		}
	})

	t.Run("Finding 4: [R-COPY] must-equal producers 2-5 (comma-ok map, map/slice/ptr-array/value-array ranges) and back-edge suppression", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/copyprod\n\ngo 1.25\n")
		lines := []string{
			`package copyprod`,
			``,
			`type T struct{ X int }`,
			`type Node struct{ ParentID string; Val int }`,
			``,
			// Producer 2: v, ok := m[k]
			`func CommaOkMapGuardProtectsMapElem(m map[string]*T, k string) int {`,
			`	v, ok := m[k]`,
			`	if !ok {`,
			`		return 0`,
			`	}`,
			`	if v == nil { // G:p2-direct`,
			`		return 0`,
			`	}`,
			`	return m[k].X`,
			`}`,
			``,
			`func CommaOkMapRedundantSecondGuard(m map[string]*T, k string) int {`,
			`	v, ok := m[k]`,
			`	if !ok {`,
			`		return 0`,
			`	}`,
			`	if v == nil { // I:p2-first`,
			`		return 0`,
			`	}`,
			`	if m[k] == nil { // I:p2-second`,
			`		return 0`,
			`	}`,
			`	return m[k].X`,
			`}`,
			``,
			`func CommaOkMapRedundantSecondGuardUncheckedOk(m map[string]*T, k string) int {`,
			`	v, ok := m[k]`,
			`	_ = ok`,
			`	if v == nil { // I:p2-unck-first`,
			`		return 0`,
			`	}`,
			`	if m[k] == nil { // I:p2-unck-second`,
			`		return 0`,
			`	}`,
			`	return m[k].X`,
			`}`,
			``,
			`func CommaOkMapGuardBeforeLookupProtectsV(m map[string]*T, k string) int {`,
			`	if m[k] == nil { // G:p2-before-mk`,
			`		return 0`,
			`	}`,
			`	v, ok := m[k]`,
			`	_ = ok`,
			`	return v.X`,
			`}`,
			``,
			`func CommaOkMapKeyMutationBreaksLink(m map[string]*T, k, other string) int {`,
			`	v, ok := m[k]`,
			`	if !ok {`,
			`		return 0`,
			`	}`,
			`	k = other`,
			`	if v == nil { // G:p2-broken-v`,
			`		return 0`,
			`	}`,
			`	if m[k] == nil { // G:p2-broken-mk`,
			`		return 0`,
			`	}`,
			`	return v.X + m[k].X`,
			`}`,
			``,
			`func CommaOkSelfKeyedSuppressesLink(nodes map[string]*Node, node *Node) int {`,
			`	if nodes == nil || node == nil {`,
			`		return 0`,
			`	}`,
			`	var ok bool`,
			`	node, ok = nodes[node.ParentID]`,
			`	if !ok {`,
			`		return 0`,
			`	}`,
			`	if node == nil { // G:p2-self-v`,
			`		return 0`,
			`	}`,
			`	if nodes[node.ParentID] == nil { // G:p2-self-mk`,
			`		return 0`,
			`	}`,
			`	return node.Val + nodes[node.ParentID].Val`,
			`}`,
			``,
			// Producer 3: for k, v := range m
			`func MapRangeGuardProtectsMapElem(m map[string]*T) int {`,
			`	sum := 0`,
			`	for k, v := range m {`,
			`		if v == nil { // G:p3-direct`,
			`			return 0`,
			`		}`,
			`		sum += m[k].X`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func MapRangeBackEdgeReassignSuppressesLink(m, other map[string]*T) int {`,
			`	sum := 0`,
			`	for k, v := range m {`,
			`		if v == nil { // G:p3-backedge-v`,
			`			return 0`,
			`		}`,
			`		if m[k] == nil { // G:p3-backedge-mk`,
			`			return 0`,
			`		}`,
			`		sum += v.X + m[k].X`,
			`		m = other`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// Producer 4: for i, v := range items (slice & *[N]*T)
			`func SliceRangeGuardProtectsIndexElem(items []*T) int {`,
			`	sum := 0`,
			`	for i, v := range items {`,
			`		if v == nil { // G:p4-slice`,
			`			return 0`,
			`		}`,
			`		sum += items[i].X`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func PtrArrayRangeGuardProtectsIndexElem(p *[2]*T) int {`,
			`	if p == nil { // G:p4-ptrarr-base`,
			`		return 0`,
			`	}`,
			`	sum := 0`,
			`	for i, v := range p {`,
			`		if v == nil { // G:p4-ptrarr-elem`,
			`			return 0`,
			`		}`,
			`		sum += p[i].X`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func SliceRangeBackEdgeReassignSuppressesLink(items, other []*T) int {`,
			`	sum := 0`,
			`	for i, v := range items {`,
			`		if v == nil { // G:p4-backedge-v`,
			`			return 0`,
			`		}`,
			`		if items[i] == nil { // G:p4-backedge-idx`,
			`			return 0`,
			`		}`,
			`		sum += v.X + items[i].X`,
			`		items = other`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			// Producer 5: for i, v := range arr (value array [N]*T)
			`func ValueArrayRangeGuardProtectsIndexElem(arr [2]*T) int {`,
			`	sum := 0`,
			`	for i, v := range arr {`,
			`		if v == nil { // G:p5-readonly`,
			`			return 0`,
			`		}`,
			`		sum += arr[i].X`,
			`	}`,
			`	return sum`,
			`}`,
			``,
			`func ValueArrayRangeBackEdgeMutationSuppressesLink(arr [2]*T) int {`,
			`	sum := 0`,
			`	for i, v := range arr {`,
			`		if v == nil { // G:p5-mut-v`,
			`			return 0`,
			`		}`,
			`		if arr[i] == nil { // G:p5-mut-idx`,
			`			return 0`,
			`		}`,
			`		sum += v.X + arr[i].X`,
			`		arr[1] = nil`,
			`	}`,
			`	return sum`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		eligByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, tc := range []struct {
			marker    string
			ptr       string
			wantMatch string
		}{
			{"G:p2-direct", "v", "m[k]"},
			{"G:p2-before-mk", "m[k]", "v"},
			{"G:p2-broken-v", "v", "v"},
			{"G:p2-broken-mk", "m[k]", "m[k]"},
			{"G:p2-self-v", "node", "node"},
			{"G:p2-self-mk", "nodes[node.ParentID]", "nodes[node.ParentID]"},
			{"G:p3-direct", "v", "m[k]"},
			{"G:p3-backedge-v", "v", "v"},
			{"G:p3-backedge-mk", "m[k]", "m[k]"},
			{"G:p4-slice", "v", "items[i]"},
			{"G:p4-ptrarr-base", "p", "p"},
			{"G:p4-ptrarr-elem", "v", "p[i]"},
			{"G:p4-backedge-v", "v", "v"},
			{"G:p4-backedge-idx", "items[i]", "items[i]"},
			{"G:p5-readonly", "v", "arr[i]"},
			{"G:p5-mut-v", "v", "v"},
			{"G:p5-mut-idx", "arr[i]", "arr[i]"},
		} {
			ln := lineOf(tc.marker)
			gt, ok := eligByLine[ln]
			if !ok || gt.site.Pointer != tc.ptr {
				t.Errorf("%s (line %d) eligible = %v (%q), want %q; inelig=%q unsupported=%v",
					tc.marker, ln, ok, gt.site.Pointer, tc.ptr, ineligByLine[ln], unsupported)
				continue
			}
			if !gt.matchesDiagTarget(tc.wantMatch) {
				t.Errorf("%s (line %d) matchTargets=%v missing %q", tc.marker, ln, gt.matchTargets, tc.wantMatch)
			}
		}
		if r := ineligByLine[lineOf("I:p2-first")]; r != "subsequent dereference independently nil-guarded" && r != "redundant before subsequent nil check" {
			t.Errorf("I:p2-first reason = %q, want independently nil-guarded / redundant", r)
		}
		if r := ineligByLine[lineOf("I:p2-second")]; r != "already guarded by dominating nil check" {
			t.Errorf("I:p2-second reason = %q, want already guarded by dominating nil check", r)
		}
		if r := ineligByLine[lineOf("I:p2-unck-first")]; r != "subsequent dereference independently nil-guarded" && r != "redundant before subsequent nil check" {
			t.Errorf("I:p2-unck-first reason = %q, want independently nil-guarded / redundant", r)
		}
		if r := ineligByLine[lineOf("I:p2-unck-second")]; r != "already guarded by dominating nil check" {
			t.Errorf("I:p2-unck-second reason = %q, want already guarded by dominating nil check", r)
		}
		if len(targets) != 17 || len(ineligible) != 4 {
			t.Errorf("accounting mismatch: eligible=%d ineligible=%d unsupported=%v, want 17 eligible + 4 ineligible",
				len(targets), len(ineligible), unsupported)
		}
	})

	t.Run("Finding 5: infeasible edge pruning for hard-proven non-nil and knownNil (not policy-trusted/demoted)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/infeasible\n\ngo 1.25\n")
		lines := []string{
			`package infeasible`,
			``,
			`type T struct{ X int }`,
			`type Srv struct{ Conn *T }`,
			`func (s *Srv) Reset() {}`,
			`func load() *T         { return nil }`,
			`func open() (*T, error) { return &T{}, nil }`,
			``,
			// Hard-proven non-nil: `if p == nil { p = load() }` is infeasible and pruned.
			`func HardProvenPrunesContradictoryBranch() int {`,
			`	p := &T{}`,
			`	if p == nil {`,
			`		p = load()`,
			`	}`,
			`	if p == nil { // I:hard-proven`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// knownNil: `if p != nil { p = load() }` is infeasible and pruned, so else `&T{}` dominates.
			`func KnownNilPrunesElseAllocDominates() int {`,
			`	var p *T`,
			`	if p != nil {`,
			`		p = load()`,
			`	} else {`,
			`		p = &T{}`,
			`	}`,
			`	if p == nil { // I:known-nil-else-alloc`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// knownNil: `if p != nil { p = &T{} }` is infeasible and pruned, so p stays knownNil (eligible guard).
			`func KnownNilPrunesTrueAlloc() int {`,
			`	var p *T`,
			`	if p != nil {`,
			`		p = &T{}`,
			`	}`,
			`	if p == nil { // G:known-nil-stays-eligible`,
			`		return 0`,
			`	}`,
			`	return p.X`,
			`}`,
			``,
			// Policy-trusted (val, err): NOT hard-proven, so `if res == nil { res = load() }` is NOT pruned!
			`func PolicyTrustedErrGuardedNotPruned() int {`,
			`	res, err := open()`,
			`	if err != nil {`,
			`		return 0`,
			`	}`,
			`	if res == nil {`,
			`		res = load()`,
			`	}`,
			`	if res == nil { // G:err-guarded-not-pruned`,
			`		return 0`,
			`	}`,
			`	return res.X`,
			`}`,
			``,
			// Demoted softNonNil after s.Reset(): NOT hard-proven, so `if s.Conn == nil { s.Conn = load() }` is NOT pruned!
			`func DemotedSoftNonNilNotPruned(s *Srv) int {`,
			`	if s == nil || s.Conn == nil {`,
			`		return 0`,
			`	}`,
			`	s.Reset()`,
			`	if s.Conn == nil {`,
			`		s.Conn = load()`,
			`	}`,
			`	if s.Conn == nil { // G:soft-non-nil-not-pruned`,
			`		return 0`,
			`	}`,
			`	return s.Conn.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		eligByLine := make(map[int]string, len(targets))
		for _, gt := range targets {
			eligByLine[gt.site.Line] = gt.site.Pointer
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, tc := range []struct {
			marker string
			substr string
		}{
			{"I:hard-proven", "non-nil origin: address-of expression"},
			{"I:known-nil-else-alloc", "non-nil origin: address-of expression"},
		} {
			ln := lineOf(tc.marker)
			if !strings.Contains(ineligByLine[ln], tc.substr) {
				t.Errorf("%s (line %d) ineligible = %q, want substring %q (elig=%q unsupported=%v)",
					tc.marker, ln, ineligByLine[ln], tc.substr, eligByLine[ln], unsupported)
			}
		}
		for _, tc := range []struct {
			marker string
			ptr    string
		}{
			{"G:known-nil-stays-eligible", "p"},
			{"G:err-guarded-not-pruned", "res"},
			{"G:soft-non-nil-not-pruned", "s.Conn"},
		} {
			ln := lineOf(tc.marker)
			if eligByLine[ln] != tc.ptr {
				t.Errorf("%s (line %d) eligible = %q, want %q (inelig=%q unsupported=%v)",
					tc.marker, ln, eligByLine[ln], tc.ptr, ineligByLine[ln], unsupported)
			}
		}
	})

	t.Run("Finding 7: pass-only fn(p) is Ineligible (pass-only), distinct from Box{U: p} and unsafe.Pointer(p) Unsupported", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/passonly\n\ngo 1.25\n")
		lines := []string{
			`package passonly`,
			``,
			`import "unsafe"`,
			``,
			`type T struct{ X int }`,
			`type Box struct{ U *T }`,
			`func consume(p *T) {}`,
			`func usePtr(p unsafe.Pointer) {}`,
			``,
			`func DirectPassOnly(p *T) {`,
			`	if p == nil { // I:direct-pass-only`,
			`		return`,
			`	}`,
			`	consume(p)`,
			`}`,
			``,
			`func EnclosingPassOnly(c bool, p *T) {`,
			`	if c {`,
			`		if p == nil { // I:enclosing-pass-only`,
			`			return`,
			`		}`,
			`	}`,
			`	consume(p)`,
			`}`,
			``,
			`func PreGuardBeatsPassOnly() {`,
			`	p := &T{}`,
			`	if p == nil { // I:pre-guard-beats-pass-only`,
			`		return`,
			`	}`,
			`	consume(p)`,
			`}`,
			``,
			`func CompositeLitStaysUnsupported(p *T) Box {`,
			`	if p == nil { // U:box`,
			`		return Box{}`,
			`	}`,
			`	return Box{U: p}`,
			`}`,
			``,
			`func UnsafeConvStaysUnsupported(p *T) {`,
			`	if p == nil { // U:unsafe`,
			`		return`,
			`	}`,
			`	usePtr(unsafe.Pointer(p))`,
			`}`,
			``,
			`func MixedPassAndBoxStaysUnsupported(p *T) Box {`,
			`	if p == nil { // U:mixed`,
			`		return Box{}`,
			`	}`,
			`	consume(p)`,
			`	return Box{U: p}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sample.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(targets) != 0 {
			t.Fatalf("targets = %+v, want 0", targets)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		if ineligByLine[lineOf("I:direct-pass-only")] != "pass-only" {
			t.Errorf("I:direct-pass-only = %q, want pass-only", ineligByLine[lineOf("I:direct-pass-only")])
		}
		if ineligByLine[lineOf("I:enclosing-pass-only")] != "pass-only" {
			t.Errorf("I:enclosing-pass-only = %q, want pass-only", ineligByLine[lineOf("I:enclosing-pass-only")])
		}
		if !strings.Contains(ineligByLine[lineOf("I:pre-guard-beats-pass-only")], "non-nil origin: address-of expression") {
			t.Errorf("I:pre-guard-beats-pass-only = %q, want non-nil origin", ineligByLine[lineOf("I:pre-guard-beats-pass-only")])
		}
		if len(ineligible) != 3 {
			t.Errorf("ineligible len = %d (%+v), want 3", len(ineligible), ineligible)
		}
		if unsupported["untracked-subsequent-use"] != 3 {
			t.Errorf("unsupported[untracked-subsequent-use] = %d (all=%v), want 3", unsupported["untracked-subsequent-use"], unsupported)
		}
	})
}

func TestPR11ReviewFixesOracle(t *testing.T) {
	t.Run("Item 1: slice-header must-equal aliases and sub-slice/array-slice may-alias invalidations", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/slicealiases\n\ngo 1.24\n")
		lines := []string{
			`package slicealiases`,
			``,
			`type T struct{ X int }`,
			``,
			// 1a. Direct slice-header copy guard -> eligible (never dropped silently).
			`func SliceCopyGuardEligible(items []*T) {`,
			`	ys := items`,
			`	if ys[0] == nil { // E:1a-ys-guards-items`,
			`		return`,
			`	}`,
			`	_ = items[0].X // D:1a-ys-guards-items`,
			`}`,
			``,
			// 1a reverse: guard items[0], deref ys[0].
			`func SliceCopyForwardGuardEligible(items []*T) {`,
			`	if items[0] == nil { // E:1a-items-guards-ys`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	_ = ys[0].X // D:1a-items-guards-ys`,
			`}`,
			``,
			// 1b(i). Unconditional direct slice-copy element overwrite: reassigned before dereference (0 BaselineConflict).
			`func SliceCopyUncondWriteNil(items []*T) {`,
			`	if items[0] == nil { // I:1b-uncond-write`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys[0] = nil`,
			`	_ = items[0].X`,
			`}`,
			``,
			// 1b(ii). Conditional direct slice-copy element overwrite: post-use invalidated=true (0 BaselineConflict).
			`func SliceCopyCondWriteNil(items []*T, cond bool) {`,
			`	if items[0] == nil { // INV:1b-cond-write`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	if cond {`,
			`		ys[0] = nil`,
			`	}`,
			`	_ = items[0].X // B:1b-cond-write`,
			`}`,
			``,
			// 1b(iii). Dynamic-index slice-copy element overwrite: post-use invalidated=true (0 BaselineConflict).
			`func SliceCopyDynIdxWriteNil(items []*T, j int) {`,
			`	if items[0] == nil { // INV:1b-dyn-write`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys[j] = nil`,
			`	_ = items[0].X // B:1b-dyn-write`,
			`}`,
			``,
			// 1b(iv). Sub-slice write via variable: Policy [R-PATH]/[R-COND] demotes hard -> soft (NOT hard-killed, invalidated=false).
			`func SubSliceVarWriteNil(items []*T) {`,
			`	if items[0] == nil { // E:1b-subslice-var`,
			`		return`,
			`	}`,
			`	sub := items[:1]`,
			`	sub[0] = nil`,
			`	_ = items[0].X // D:1b-subslice-var`,
			`}`,
			``,
			// 1b(v). Inline sub-slice write: Policy [R-PATH]/[R-COND] demotes hard -> soft (invalidated=false).
			`func SubSliceInlineWriteNil(items []*T) {`,
			`	if items[0] == nil { // E:1b-subslice-inline`,
			`		return`,
			`	}`,
			`	items[:1][0] = nil`,
			`	_ = items[0].X // D:1b-subslice-inline`,
			`}`,
			``,
			// 1b(vi). Array-slice write via variable: Policy [R-PATH]/[R-COND] demotes hard -> soft (invalidated=false).
			`func ArraySliceVarWriteNil(xs [2]*T) {`,
			`	if xs[0] == nil { // E:1b-arrslice-var`,
			`		return`,
			`	}`,
			`	sub := xs[:]`,
			`	sub[0] = nil`,
			`	_ = xs[0].X // D:1b-arrslice-var`,
			`}`,
			``,
			// 1b(vii). Inline array-slice write: Policy [R-PATH]/[R-COND] demotes hard -> soft (invalidated=false).
			`func ArraySliceInlineWriteNil(xs [2]*T) {`,
			`	if xs[0] == nil { // E:1b-arrslice-inline`,
			`		return`,
			`	}`,
			`	xs[:][0] = nil`,
			`	_ = xs[0].X // D:1b-arrslice-inline`,
			`}`,
			``,
			// 1b(viii). Clear on sub-slice and array-slice: STILL hard-kills -> post-use invalidated=true (0 BaselineConflict).
			`func ClearSubSliceAndArraySlice(items []*T, xs [2]*T) {`,
			`	if items[0] == nil { // INV:1b-clear-subslice`,
			`		return`,
			`	}`,
			`	clear(items[:1])`,
			`	_ = items[0].X // B:1b-clear-subslice`,
			`	if xs[0] == nil { // INV:1b-clear-arrslice`,
			`		return`,
			`	}`,
			`	clear(xs[:])`,
			`	_ = xs[0].X // B:1b-clear-arrslice`,
			`}`,
			``,
			// 1c(i). Direct slice-copy write hard-kills forward fact -> second guard eligible (NOT already guarded).
			`func SliceCopyWriteThenSecondGuard(items []*T) {`,
			`	if items[0] == nil { // I:1c-first-reassigned`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys[0] = nil`,
			`	if items[0] == nil { // E:1c-second-after-copy-write`,
			`		return`,
			`	}`,
			`	_ = items[0].X // D:1c-second-after-copy-write`,
			`}`,
			``,
			// 1c(ii). Sub-slice write demotes hard -> soft: immediate second guard is Ineligible (soft retained),
			// while a non-pruning reload `if items[0] == nil { items[0] = maybe() }` reopens the final guard as Eligible!
			`func SubSliceWriteThenSecondGuard(items []*T, maybe func() *T) {`,
			`	if items[0] == nil { // I:1c-subslice-first`,
			`		return`,
			`	}`,
			`	sub := items[:1]`,
			`	sub[0] = nil`,
			`	if items[0] == nil { // I:1c-second-after-subslice-write`,
			`		return`,
			`	}`,
			`	_ = items[0].X`,
			`	sub[0] = nil`,
			`	if items[0] == nil {`,
			`		items[0] = maybe()`,
			`	}`,
			`	if items[0] == nil { // E:1c-reload-after-subslice-write`,
			`		return`,
			`	}`,
			`	_ = items[0].X // D:1c-reload-after-subslice-write`,
			`}`,
			``,
			// 1c(iii). Array-slice write demotes hard -> soft: immediate second guard Ineligible, reload branch NOT pruned!
			`func ArraySliceWriteThenSecondGuard(xs [2]*T, maybe func() *T) {`,
			`	if xs[0] == nil { // I:1c-arrslice-first`,
			`		return`,
			`	}`,
			`	sub := xs[:]`,
			`	sub[0] = nil`,
			`	if xs[0] == nil { // I:1c-second-after-arrslice-write`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	sub[0] = nil`,
			`	if xs[0] == nil {`,
			`		xs[0] = maybe()`,
			`	}`,
			`	if xs[0] == nil { // E:1c-reload-after-arrslice-write`,
			`		return`,
			`	}`,
			`	_ = xs[0].X // D:1c-reload-after-arrslice-write`,
			`}`,
			``,
			// 1c(iv). Reverse/sibling sub-slice writes demote hard -> soft (immediate second guard Ineligible, reload NOT pruned).
			`func ReverseAndSiblingSubSliceWrite(items []*T, maybe func() *T) {`,
			`	sub1 := items[:2]`,
			`	sub2 := items[1:]`,
			`	if sub1[0] == nil { // I:1c-rev-first`,
			`		return`,
			`	}`,
			`	items[0] = nil`,
			`	if sub1[0] == nil { // I:1c-rev-second`,
			`		return`,
			`	}`,
			`	items[0] = nil`,
			`	if sub1[0] == nil {`,
			`		sub1[0] = maybe()`,
			`	}`,
			`	if sub1[0] == nil { // E:1c-rev-reload`,
			`		return`,
			`	}`,
			`	_ = sub1[0].X // D:1c-rev-reload`,
			`	if sub2[0] == nil { // I:1c-sib-first`,
			`		return`,
			`	}`,
			`	sub1[1] = nil`,
			`	if sub2[0] == nil { // I:1c-sib-second`,
			`		return`,
			`	}`,
			`	sub1[1] = nil`,
			`	if sub2[0] == nil {`,
			`		sub2[0] = maybe()`,
			`	}`,
			`	if sub2[0] == nil { // E:1c-sib-reload`,
			`		return`,
			`	}`,
			`	_ = sub2[0].X // D:1c-sib-reload`,
			`}`,
			``,
			// Negative controls: disjoint const key on must-equal copy AND reassigned slice header do NOT invalidate.
			`func SliceCopyControls(items []*T) {`,
			`	if items[0] == nil { // E:1-ctrl-disjoint-key`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys[1] = nil`,
			`	_ = items[0].X // D:1-ctrl-disjoint-key`,
			`}`,
			``,
			`func SliceCopyReassignedHeaderControl(items []*T) {`,
			`	if items[0] == nil { // E:1-ctrl-reassigned-hdr`,
			`		return`,
			`	}`,
			`	ys := items`,
			`	ys = make([]*T, 2)`,
			`	ys[0] = nil`,
			`	_ = items[0].X // D:1-ctrl-reassigned-hdr`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "slicealiases.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		// Verify eligible non-invalidated guards (including sub-slice/array-slice writes which demote hard -> soft without hard-killing).
		for _, marker := range []string{
			"E:1a-ys-guards-items",
			"E:1a-items-guards-ys",
			"E:1b-subslice-var",
			"E:1b-subslice-inline",
			"E:1b-arrslice-var",
			"E:1b-arrslice-inline",
			"E:1c-second-after-copy-write",
			"E:1c-reload-after-subslice-write",
			"E:1c-reload-after-arrslice-write",
			"E:1c-rev-reload",
			"E:1c-sib-reload",
			"E:1-ctrl-disjoint-key",
			"E:1-ctrl-reassigned-hdr",
		} {
			ln := lineOf(marker)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from eligible targets (inelig=%q)", marker, ln, ineligByLine[ln])
				continue
			}
			if len(gt.postUses) == 0 || gt.postUses[0].invalidated {
				t.Errorf("%s (line %d) postUses = %+v, want non-empty with invalidated=false", marker, ln, gt.postUses)
			}
		}

		// Verify immediate second guards after may-alias writes are Ineligible (optimistic softNonNil retained).
		for _, marker := range []string{
			"I:1c-second-after-subslice-write",
			"I:1c-second-after-arrslice-write",
			"I:1c-rev-second",
			"I:1c-sib-second",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != "already guarded by dominating nil check" {
				t.Errorf("%s (line %d) inelig = %q, want %q", marker, ln, got, "already guarded by dominating nil check")
			}
		}

		// Verify exact-alias / clear() invalidations STILL mark postUses[0].invalidated == true.
		invMarkers := []string{
			"INV:1b-cond-write",
			"INV:1b-dyn-write",
			"INV:1b-clear-subslice",
			"INV:1b-clear-arrslice",
		}
		for _, marker := range invMarkers {
			ln := lineOf(marker)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from eligible targets (inelig=%q)", marker, ln, ineligByLine[ln])
				continue
			}
			if len(gt.postUses) == 0 || !gt.postUses[0].invalidated {
				t.Errorf("%s (line %d) postUses = %+v, want invalidated=true", marker, ln, gt.postUses)
			}
		}

		// Verify unconditional direct must-equal overwrite is Ineligible ("reassigned before dereference").
		if got := ineligByLine[lineOf("I:1b-uncond-write")]; got != "reassigned before dereference" {
			t.Errorf("I:1b-uncond-write reason = %q, want %q", got, "reassigned before dereference")
		}

		// Run full oracle where baseline reports ALL hard-invalidated derefs (B:*) and mutated guards report D:*,
		// verifying ZERO BaselineConflict and 100% recall!
		baselineLines := map[int]string{
			lineOf("B:1b-cond-write"):     "items[0]",
			lineOf("B:1b-dyn-write"):      "items[0]",
			lineOf("B:1b-clear-subslice"): "items[0]",
			lineOf("B:1b-clear-arrslice"): "xs[0]",
		}
		mutRules := []struct {
			g, d   string
			target string
		}{
			{"E:1a-ys-guards-items", "D:1a-ys-guards-items", "items[0]"},
			{"E:1a-items-guards-ys", "D:1a-items-guards-ys", "ys[0]"},
			{"E:1b-subslice-var", "D:1b-subslice-var", "items[0]"},
			{"E:1b-subslice-inline", "D:1b-subslice-inline", "items[0]"},
			{"E:1b-arrslice-var", "D:1b-arrslice-var", "xs[0]"},
			{"E:1b-arrslice-inline", "D:1b-arrslice-inline", "xs[0]"},
			{"E:1c-second-after-copy-write", "D:1c-second-after-copy-write", "items[0]"},
			{"E:1c-reload-after-subslice-write", "D:1c-reload-after-subslice-write", "items[0]"},
			{"E:1c-reload-after-arrslice-write", "D:1c-reload-after-arrslice-write", "xs[0]"},
			{"E:1c-rev-reload", "D:1c-rev-reload", "sub1[0]"},
			{"E:1c-sib-reload", "D:1c-sib-reload", "sub2[0]"},
			{"E:1-ctrl-disjoint-key", "D:1-ctrl-disjoint-key", "items[0]"},
			{"E:1-ctrl-reassigned-hdr", "D:1-ctrl-reassigned-hdr", "items[0]"},
		}
		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "slice_alias_oracle",
				Doc:  "oracle for slice aliases and sub-slice invalidation",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutated := make(map[int]bool)
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
									mutated[tf.Line(ifStmt.Pos())] = true
								}
							}
							return true
						})
						for bl, tgt := range baselineLines {
							col := strings.Index(lines[bl-1], tgt+".")
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(bl) + token.Pos(col),
								Category: nilguard.CategoryIncompleteGuard,
								Message:  fmt.Sprintf("unguarded use of %q", tgt),
							})
						}
						for _, r := range mutRules {
							if mutated[lineOf(r.g)] {
								dl := lineOf(r.d)
								col := strings.Index(lines[dl-1], r.target+".")
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(dl) + token.Pos(col),
									Category: nilguard.CategoryUnguardedPath,
									Message:  fmt.Sprintf("unguarded use of %q", r.target),
								})
							}
						}
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.BaselineConflicts != 0 {
			t.Fatalf("BaselineConflicts = %d, want 0 (results=%+v)", rep.BaselineConflicts, rep.Results)
		}
		if rep.TotalGuards != len(mutRules) || rep.Detected != len(mutRules) || rep.Missed != 0 || rep.Errors != 0 {
			t.Fatalf("recall = Total:%d Detected:%d Missed:%d Errors:%d, want %d/%d/0/0",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.Errors, len(mutRules), len(mutRules))
		}
		if got := rep.IneligibleByReason["already reported in baseline"]; got != len(invMarkers) {
			t.Errorf("IneligibleByReason[already reported in baseline] = %d, want %d (all=%v)", got, len(invMarkers), rep.IneligibleByReason)
		}
	})

	t.Run("Item 2: opaque mutating calls clear allElemsNonNil on map args, ptr args, ptr receivers, slices, and post-use", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/callelems\n\ngo 1.24\n")
		lines := []string{
			`package callelems`,
			``,
			`type T struct{ X int }`,
			`type Cfg struct{ Items []*T; M map[string]*T }`,
			`func (c *Cfg) Reset() {}`,
			`func mutateMap(m map[string]*T) {}`,
			`func mutateCfgPtr(c *Cfg) {}`,
			`func mutateCfgVal(c Cfg) {}`,
			`func mutateSlice(s []*T) {}`,
			`func sinkBox(b struct{ M map[string]*T }) {}`,
			``,
			// Exact prompt case 1: map argument clears allElemsNonNil.
			`func MutateMapArg() {`,
			`	m := map[string]*T{"a": {}}`,
			`	mutateMap(m)`,
			`	for _, v := range m {`,
			`		if v == nil { // E:map-arg`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Aliased map argument clears allElemsNonNil on original map too.
			`func MutateAliasedMapArg() {`,
			`	m := map[string]*T{"a": {}}`,
			`	m2 := m`,
			`	mutateMap(m2)`,
			`	for _, v := range m {`,
			`		if v == nil { // E:aliased-map-arg`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Exact prompt case 2: pointer receiver Reset() clears allElemsNonNil on cfg.Items (even when fact carries ONLY allElemsNonNil!).
			`func MutatePtrReceiver(cfg *Cfg) {`,
			`	cfg.Items = []*T{{}}`,
			`	cfg.Reset()`,
			`	for _, v := range cfg.Items {`,
			`		if v == nil { // E:ptr-recv`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Pointer argument clears allElemsNonNil on cfg.Items & cfg.M.
			`func MutatePtrArg(cfg *Cfg) {`,
			`	cfg.Items = []*T{{}}`,
			`	cfg.M = map[string]*T{"a": {}}`,
			`	mutateCfgPtr(cfg)`,
			`	for _, v := range cfg.Items {`,
			`		if v == nil { // E:ptr-arg-items`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range cfg.M {`,
			`		if v == nil { // E:ptr-arg-map`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Value-struct argument clears allElemsNonNil on shared slice/map fields.
			`func MutateValStructArg() {`,
			`	cfg := Cfg{Items: []*T{{}}, M: map[string]*T{"a": {}}}`,
			`	mutateCfgVal(cfg)`,
			`	for _, v := range cfg.Items {`,
			`		if v == nil { // E:val-struct-items`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Array-slice argument clears allElemsNonNil on underlying array.
			`func MutateArraySliceArg() {`,
			`	arr := [1]*T{{}}`,
			`	mutateSlice(arr[:])`,
			`	for _, v := range arr {`,
			`		if v == nil { // E:arr-slice-arg`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Composite lit call argument clears allElemsNonNil on embedded map.
			`func MutateCompositeLitCallArg() {`,
			`	m := map[string]*T{"a": {}}`,
			`	sinkBox(struct{ M map[string]*T }{M: m})`,
			`	for _, v := range m {`,
			`		if v == nil { // E:complit-arg`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Post-use mirroring: after guard on v, map mutated by mutateMap(m) must NOT treat `for _, v = range m` as guaranteed non-nil reassignment!
			`func PostUseMutateMapMirror(v *T, flag bool) {`,
			`	m := map[string]*T{"a": {}}`,
			`	if v == nil { // E:post-map-mirror`,
			`		return`,
			`	}`,
			`	mutateMap(m)`,
			`	if flag {`,
			`		for _, v = range m {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
			``,
			// Post-use mirroring: after guard on v, cfg.Reset() clears cfg.Items allElemsNonNil so `for _, v = range cfg.Items` invalidates v!
			`func PostUsePtrRecvMirror(cfg *Cfg, v *T, flag bool) {`,
			`	cfg.Items = []*T{{}}`,
			`	if v == nil { // E:post-recv-mirror`,
			`		return`,
			`	}`,
			`	cfg.Reset()`,
			`	if flag {`,
			`		for _, v = range cfg.Items {`,
			`			_ = v.X`,
			`		}`,
			`	}`,
			`	_ = v.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "callelems.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, marker := range []string{
			"E:map-arg",
			"E:aliased-map-arg",
			"E:ptr-recv",
			"E:ptr-arg-items",
			"E:ptr-arg-map",
			"E:val-struct-items",
			"E:arr-slice-arg",
			"E:complit-arg",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		// Post-use mirroring checks: the post-loop `_ = v.X` MUST be invalidated because `for _, v = range ...` ran over a mutated container!
		for _, marker := range []string{"E:post-map-mirror", "E:post-recv-mirror"} {
			ln := lineOf(marker)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", marker, ln, ineligByLine[ln])
				continue
			}
			sawInv := false
			for _, u := range gt.postUses {
				if u.invalidated {
					sawInv = true
				}
			}
			if !sawInv {
				t.Errorf("%s (line %d) postUses = %+v, want invalidated=true after mutated range", marker, ln, gt.postUses)
			}
		}
	})

	t.Run("Item 3: NonTargetingOps demotion on channel recv, channel send, select comm clauses, and chan/func-iterator range", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/chantaint\n\ngo 1.24\n")
		lines := []string{
			`package chantaint`,
			``,
			`type Conn struct{ X int }`,
			`type Svc struct{ conn *Conn }`,
			`func load() *Conn { return nil }`,
			``,
			// Exact prompt channel receive analogue: dead-branch pruning MUST NOT prune `if s.conn == nil { s.conn = load() }`!
			`func ChanRecvDemotesHeap(s *Svc, ch <-chan struct{}) {`,
			`	if s.conn == nil { // I:recv-first`,
			`		return`,
			`	}`,
			`	<-ch`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:recv-final`,
			`		return`,
			`	}`,
			`	_ = s.conn.X`,
			`}`,
			``,
			// Channel receive inside expression/assignment.
			`func ChanRecvAssignDemotesHeap(s *Svc, ch <-chan int) int {`,
			`	if s.conn == nil { // I:recv-assign-first`,
			`		return 0`,
			`	}`,
			`	n := <-ch + 1`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:recv-assign-final`,
			`		return n`,
			`	}`,
			`	return s.conn.X + n`,
			`}`,
			``,
			// Channel send demotes hard non-nil on s.conn.
			`func ChanSendDemotesHeap(s *Svc, ch chan<- int) {`,
			`	if s.conn == nil { // I:send-first`,
			`		return`,
			`	}`,
			`	ch <- 1`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:send-final`,
			`		return`,
			`	}`,
			`	_ = s.conn.X`,
			`}`,
			``,
			// Select comm clauses (recv, recv-assign, send) demote hard non-nil on s.conn.
			`func SelectCommDemotesHeap(s *Svc, in <-chan int, out chan<- int) {`,
			`	if s.conn == nil { // I:select-first`,
			`		return`,
			`	}`,
			`	select {`,
			`	case <-in:`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:select-recv`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	case v := <-in:`,
			`		_ = v`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:select-recv-assign`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	case out <- 1:`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:select-send`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	default:`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // I:select-default-not-demoted`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	}`,
			`}`,
			``,
			// Channel for-range demotes on entry, back-edge, and loop exit.
			`func RangeChanDemotesEntryAndExit(s *Svc, ch <-chan int) {`,
			`	if s.conn == nil { // I:range-chan-pre`,
			`		return`,
			`	}`,
			`	for range ch {`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:range-chan-body`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:range-chan-exit`,
			`		return`,
			`	}`,
			`	_ = s.conn.X`,
			`}`,
			``,
			// Range-over-func iterator demotes on entry, back-edge, and loop exit (including break).
			`func RangeFuncIterDemotesEntryAndExit(s *Svc, seq func(func(int) bool)) {`,
			`	if s.conn == nil { // I:range-func-pre`,
			`		return`,
			`	}`,
			`	for range seq {`,
			`		if s.conn == nil {`,
			`			s.conn = load()`,
			`		}`,
			`		if s.conn == nil { // E:range-func-body`,
			`			return`,
			`		}`,
			`		_ = s.conn.X`,
			`		break`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:range-func-exit`,
			`		return`,
			`	}`,
			`	_ = s.conn.X`,
			`}`,
			``,
			// Negative control: bare unescaped local is NOT demoted by <-ch (dead branch stays pruned -> already guarded).
			`func ChanRecvPreservesUnescapedLocal(c *Conn, ch <-chan struct{}) {`,
			`	if c == nil { // I:local-first`,
			`		return`,
			`	}`,
			`	<-ch`,
			`	if c == nil {`,
			`		c = load()`,
			`	}`,
			`	if c == nil { // I:local-final-still-guarded`,
			`		return`,
			`	}`,
			`	_ = c.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "chantaint.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, marker := range []string{
			"E:recv-final",
			"E:recv-assign-final",
			"E:send-final",
			"E:select-recv",
			"E:select-recv-assign",
			"E:select-send",
			"E:range-chan-body",
			"E:range-chan-exit",
			"E:range-func-body",
			"E:range-func-exit",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		if got := ineligByLine[lineOf("I:select-default-not-demoted")]; got != "already guarded by dominating nil check" {
			t.Errorf("I:select-default-not-demoted reason = %q, want already guarded", got)
		}
		if got := ineligByLine[lineOf("I:local-final-still-guarded")]; got != "already guarded by dominating nil check" {
			t.Errorf("I:local-final-still-guarded reason = %q, want already guarded", got)
		}
	})

	t.Run("Item 4: allElemsHardNonNil across append, safe/unsafe slicing, copies, empty containers, and NonTargetingOps", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/appendrange\n\ngo 1.24\n")
		lines := []string{
			`package appendrange`,
			``,
			`import "sync"`,
			``,
			`type T struct{ X int }`,
			`type Svc struct {`,
			`	mu    sync.Mutex`,
			`	items []*T`,
			`}`,
			`func maybeT() *T { return nil }`,
			`func nop() {}`,
			``,
			// Exact prompt case 1: append([]*T(nil), &T{}) -> Ineligible (all-non-nil range).
			`func AppendNilSliceHardNonNil() {`,
			`	xs := append([]*T(nil), &T{})`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:append-nil-hard`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Empty var + loop append of hard non-nil -> Ineligible.
			`func VarSliceLoopAppend(n int, p *T) {`,
			`	if p == nil { // E:guard-p`,
			`		return`,
			`	}`,
			`	var xs []*T`,
			`	for i := 0; i < n; i++ {`,
			`		xs = append(xs, &T{}, new(T), p)`,
			`	}`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:loop-append-hard`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	_ = p.X`,
			`}`,
			``,
			// Variadic append of two allElemsNonNil slices -> Ineligible.
			`func VariadicAppendAllNonNil() {`,
			`	a := []*T{{}}`,
			`	b := append([]*T{}, &T{})`,
			`	c := append(a, b...)`,
			`	for _, v := range c {`,
			`		if v == nil { // I:variadic-append`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Exact prompt case 2: make([]*T, 0, n); range xs[:n] -> Eligible (reslicing past len exposes nil capacity!).
			`func ReslicePastLenEligible(n int) {`,
			`	xs := make([]*T, 0, n)`,
			`	for _, v := range xs[:n] {`,
			`		if v == nil { // E:reslice-past-len-inline`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	ys := xs[:n]`,
			`	for _, v := range ys {`,
			`		if v == nil { // E:reslice-past-len-var`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Exact prompt case 3: direct copy ys := xs AND safe slices xs[0:], xs[:1] (known len 2), xs[:len(xs)-1], arr[:n] -> Ineligible.
			`func CopyAndSafeSlicesIneligible(n int) {`,
			`	xs := []*T{{}, {}}`,
			`	ys := xs`,
			`	for _, v := range ys {`,
			`		if v == nil { // I:direct-copy`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	s0 := xs[0:]`,
			`	for _, v := range s0 {`,
			`		if v == nil { // I:safe-slice-omitted-hi`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	s1 := xs[:1]`,
			`	for _, v := range s1 {`,
			`		if v == nil { // I:safe-slice-known-len`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	s2 := xs[:len(xs)-1]`,
			`	for _, v := range s2 {`,
			`		if v == nil { // I:safe-slice-len-sub`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	arr := [2]*T{{}, {}}`,
			`	for _, v := range arr[:n] {`,
			`		if v == nil { // I:safe-array-slice`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Append with non-hard-non-nil element stays Eligible.
			`func AppendMaybeNilEligible() {`,
			`	xs := append([]*T(nil), maybeT())`,
			`	for _, v := range xs {`,
			`		if v == nil { // E:append-maybe-nil`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// NonTargetingOp (s.mu.Lock()) demotes pointer-reached s.items and aliased local ys
			// from allElemsHardNonNil -> allElemsSoftNonNil (v is still optimistically non-nil so
			// `if v == nil` is Ineligible, while `if v == nil { ... }` is NOT pruned!), whereas
			// unescaped bare local `local` retains allElemsHardNonNil across nop() (pruning `if v == nil`).
			`func NonTargetingOpDemotesHeapContainerAllElems(s *Svc, other1, other2, other3 *T) {`,
			`	s.items = []*T{{}}`,
			`	ys := s.items`,
			`	local := []*T{{}}`,
			`	s.mu.Lock()`,
			`	nop()`,
			`	for _, v := range s.items {`,
			`		if v == nil { // I:lock-demotes-heap-items`,
			`			if other1 == nil { // E:heap-items-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other1.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range ys {`,
			`		if v == nil { // I:lock-demotes-aliased-local`,
			`			if other2 == nil { // E:aliased-local-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other2.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range local {`,
			`		if v == nil { // I:nop-keeps-unescaped-local`,
			`			if other3 == nil { // I:local-pruned-infeasible`,
			`				return`,
			`			}`,
			`			_ = other3.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "appendrange.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, marker := range []string{
			"I:append-nil-hard",
			"I:loop-append-hard",
			"I:variadic-append",
			"I:direct-copy",
			"I:safe-slice-omitted-hi",
			"I:safe-slice-known-len",
			"I:safe-slice-len-sub",
			"I:safe-array-slice",
			"I:lock-demotes-heap-items",
			"I:lock-demotes-aliased-local",
			"I:nop-keeps-unescaped-local",
		} {
			ln := lineOf(marker)
			got := ineligByLine[ln]
			if !strings.Contains(got, "all-non-nil") {
				t.Errorf("%s (line %d) inelig reason = %q, want all-non-nil (in targets=%v)", marker, ln, got, targetByLine[ln].site.Line != 0)
			}
		}
		if got := ineligByLine[lineOf("I:local-pruned-infeasible")]; got != ineligibleInfeasibleBranch {
			t.Errorf("I:local-pruned-infeasible reason = %q, want %q", got, ineligibleInfeasibleBranch)
		}
		for _, marker := range []string{
			"E:guard-p",
			"E:reslice-past-len-inline",
			"E:reslice-past-len-var",
			"E:append-maybe-nil",
			"E:heap-items-not-pruned",
			"E:aliased-local-not-pruned",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("Item 6: pointer-constrained type-parameter guards and no-subsequent-use guards", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/typeparam\n\ngo 1.24\n")
		lines := []string{
			`package typeparam`,
			``,
			`type T struct{ X int }`,
			`type U struct{ Y int }`,
			`type PtrOf[E any] interface{ ~*E }`,
			`func logDone() {}`,
			``,
			// Pointer-core type parameter guard: [P ~*T] -> Unsupported[type-parameter-guard].
			`func TypeParamPtrGuard[P ~*T](p P) int {`,
			`	if p == nil { // U:tp-ptr`,
			`		return 0`,
			`	}`,
			`	return (*T)(p).X`,
			`}`,
			``,
			// Union of pointer types: [P *T | *U] -> Unsupported[type-parameter-guard].
			`func TypeParamUnionPtrGuard[P *T | *U](p P) bool {`,
			`	if p == nil { // U:tp-union`,
			`		return false`,
			`	}`,
			`	return true`,
			`}`,
			``,
			// Named pointer constraint interface: [P PtrOf[T]] -> Unsupported[type-parameter-guard].
			`func TypeParamNamedConstraint[P PtrOf[T]](p P) int {`,
			`	if p == nil { // U:tp-named`,
			`		return 0`,
			`	}`,
			`	return (*T)(p).X`,
			`}`,
			``,
			// Map-constrained type parameter: [M ~map[string]int] -> Unsupported[type-parameter-guard].
			`func TypeParamMapGuard[M ~map[string]int](m M) {`,
			`	if m == nil { // U:tp-map`,
			`		return`,
			`	}`,
			`	m["a"] = 1`,
			`}`,
			``,
			// Compound condition with pointer type parameter -> Unsupported[compound-condition].
			`func TypeParamCompound[P ~*T](p P, flag bool) {`,
			`	if p == nil || flag { // U:tp-compound`,
			`		return`,
			`	}`,
			`	_ = (*T)(p).X`,
			`}`,
			``,
			// Non-pointer-core type parameter [E any] (error/any) -> NOT counted as type-parameter-guard.
			`func NonPtrAnyGuard(x any) {`,
			`	if x == nil {`,
			`		return`,
			`	}`,
			`	_ = x`,
			`}`,
			``,
			// Matched guards with no subsequent reference -> Ineligible[no-subsequent-use].
			`func NoSubsequentUseDirect(p *T) {`,
			`	if p == nil { // I:no-use-direct`,
			`		return`,
			`	}`,
			`	logDone()`,
			`}`,
			``,
			`func NoSubsequentUseEmptyTail(m map[string]int) {`,
			`	if m == nil { // I:no-use-empty-tail`,
			`		return`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "typeparam.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(targets) != 0 {
			t.Fatalf("targets = %+v, want 0", targets)
		}
		if got := unsupported[unsupportedTypeParameterGuard]; got != 4 {
			t.Errorf("unsupported[%s] = %d, want 4 (all=%v)", unsupportedTypeParameterGuard, got, unsupported)
		}
		if got := unsupported["compound-condition"]; got != 1 {
			t.Errorf("unsupported[compound-condition] = %d, want 1 (all=%v)", got, unsupported)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{"I:no-use-direct", "I:no-use-empty-tail"} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != ineligibleNoSubsequentUse {
				t.Errorf("%s (line %d) reason = %q, want %q", marker, ln, got, ineligibleNoSubsequentUse)
			}
		}
		if len(ineligible) != 2 {
			t.Errorf("ineligible len = %d (%+v), want 2", len(ineligible), ineligible)
		}
	})
}

func TestPR11ReviewFixesEdgeCases(t *testing.T) {
	t.Run("slice storage aliases, conversions, array-ptrs, sync IIFEs, loops, var decls, and branch joins", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/sliceedges\n\ngo 1.24\n")
		lines := []string{
			`package sliceedges`,
			``,
			`type T struct{ X int }`,
			`type TSlice []*T`,
			`type Box struct {`,
			`	Items []*T`,
			`	M     map[string]*T`,
			`}`,
			`func mutateSlice(s []*T) {}`,
			`func mutateBox(b Box) {}`,
			`func load() *T { return &T{X: 1} }`,
			``,
			// Slice conversion & array-pointer sub-slice writes demote hard -> soft (non-pruning reload reopens guard).
			`func SliceConvAndArrayPtrInvalidation(items []*T, arr [2]*T) int {`,
			`	if items[0] == nil { // I:slice-conv-first`,
			`		return 0`,
			`	}`,
			`	sub := TSlice(items[:1])`,
			`	sub[0] = nil`,
			`	if items[0] == nil {`,
			`		items[0] = load()`,
			`	}`,
			`	if items[0] == nil { // E:slice-conv-reopen`,
			`		return 0`,
			`	}`,
			`	if arr[0] == nil { // I:arr-ptr-slice-first`,
			`		return 0`,
			`	}`,
			`	asub := (&arr)[:1]`,
			`	asub[0] = nil`,
			`	if arr[0] == nil {`,
			`		arr[0] = load()`,
			`	}`,
			`	if arr[0] == nil { // E:arr-ptr-slice-reopen`,
			`		return 0`,
			`	}`,
			`	return items[0].X + arr[0].X`,
			`}`,
			``,
			// Transitive sub-slice, sibling sub-slice, branch union of sliceBases, and base reassignment.
			`func TransitiveSiblingAndBranchSliceBases(items, other []*T, cond bool) int {`,
			`	if items[0] == nil { // I:sibling-first`,
			`		return 0`,
			`	}`,
			`	a := items[:2]`,
			`	b := a[:1]`,
			`	c := b`,
			`	if cond {`,
			`		c = other[:1]`,
			`	}`,
			`	c[0] = nil`,
			`	if items[0] == nil { // I:sibling-reassigned`,
			`		return 0`,
			`	}`,
			`	items = other`,
			`	if items[0] == nil { // E:reassigned-base`,
			`		return 0`,
			`	}`,
			`	return items[0].X`,
			`}`,
			``,
			// Sync IIFE receives sub-slice, allElemsNonNil append, make(len>0), and composite lit; adopts sliceBases/knownLen back.
			`func SyncIIFESliceAndContainerAdoption(items []*T) int {`,
			`	if items[0] == nil { // I:iife-sub-first`,
			`		return 0`,
			`	}`,
			`	var outerSub []*T`,
			`	var outerClean []*T`,
			`	func(sub []*T, clean []*T, z []*T, b Box) {`,
			`		outerSub = sub`,
			`		outerClean = clean`,
			`		for _, v := range clean {`,
			`			if v == nil { // I:iife-clean-param`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`		for _, v := range z {`,
			`			if v == nil { // E:iife-zero-param`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`		for _, v := range b.Items {`,
			`			if v == nil { // I:iife-box-param`,
			`				return`,
			`			}`,
			`			_ = v.X`,
			`		}`,
			`	}(items[:1], append([]*T(nil), &T{}), make([]*T, 2), Box{Items: []*T{{}}})`,
			`	outerSub[0] = nil`,
			`	if items[0] == nil {`,
			`		items[0] = load()`,
			`	}`,
			`	if items[0] == nil { // E:iife-adopted-reopen`,
			`		return 0`,
			`	}`,
			`	for _, v := range outerClean {`,
			`		if v == nil { // I:iife-adopted-clean`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	return items[0].X`,
			`}`,
			``,
			// DeclStmt (`var`) empty/initialized slice/map/array/Box/sub-slice in both post-use and loop body.
			`func VarDeclsInPostUseAndLoop(p *T, items []*T, cond bool) int {`,
			`	if p == nil { // E:vardecl-p`,
			`		return 0`,
			`	}`,
			`	var emptyM map[string]*T`,
			`	var emptyS []*T`,
			`	var emptyA [0]*T`,
			`	var sub = items[:1]`,
			`	var clean = []*T{{}}`,
			`	var box = Box{Items: []*T{{}}}`,
			`	sub[0] = nil`,
			`	for range 2 {`,
			`		var lm map[string]*T`,
			`		var ls []*T`,
			`		var la [0]*T`,
			`		var lsub = items[:1]`,
			`		var lbox = Box{Items: []*T{{}}}`,
			`		lsub[0] = nil`,
			`		_, _, _, _ = lm, ls, la, lbox`,
			`	}`,
			`	for _, v := range clean {`,
			`		if v == nil { // I:vardecl-clean`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	_, _, _, _ = emptyM, emptyS, emptyA, box`,
			`	return p.X`,
			`}`,
			``,
			// Post-use call arg clearing (slice-expr, value struct Box) + append/reslice forms + NonTargetingOp container demotion.
			`func PostUseCallsReslicesAndDemotion(p *T, ch <-chan int, items []*T, more []*T) int {`,
			`	if p == nil { // E:post-calls-p`,
			`		return 0`,
			`	}`,
			`	xs := []*T{{}, {}}`,
			`	ys := xs`,
			`	mutateSlice(xs[:1])`,
			`	mutateBox(Box{Items: []*T{{}}})`,
			`	zs := append(append([]*T(nil), &T{}), []*T{{}}...)`,
			`	for _, v := range zs[:len(zs)] {`,
			`		if v == nil { // I:reslice-len`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range zs[:len(zs)-1] {`,
			`		if v == nil { // I:reslice-len-sub`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	zsCopy := zs`,
			`	for _, v := range zs[:len(zsCopy)] {`,
			`		if v == nil { // I:reslice-eq-len`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	for _, v := range more[:0] {`,
			`		if v == nil { // I:reslice-zero`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	var nilSlice []*T = nil`,
			`	nilSlice = append(nilSlice, &T{})`,
			`	for _, v := range nilSlice {`,
			`		if v == nil { // I:direct-nil-append`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	var arr [2]*T = [2]*T{{}, {}}`,
			`	ap := &arr`,
			`	for _, v := range ap[:1] {`,
			`		if v == nil { // I:array-ptr-safe-slice`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	sub := items[:1]`,
			`	<-ch`,
			`	_ = ys`,
			`	_ = sub`,
			`	return p.X`,
			`}`,
			``,
			// Loop break exits for channel and range-over-func iterators.
			`func FuncIterAndChanBreak(s *struct{ conn *T }, ch <-chan int, iter func(func(int) bool), cond bool) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil { // I:iter-break-first`,
			`		return 0`,
			`	}`,
			`	for v := range iter {`,
			`		if cond && v > 0 {`,
			`			break`,
			`		}`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // I:iter-break-mid`,
			`		return 0`,
			`	}`,
			`	for v := range ch {`,
			`		if cond && v > 0 {`,
			`			break`,
			`		}`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:chan-break-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X`,
			`}`,
			``,
			// Goto fallback inside func-iterator range loop.
			`func FuncIterGotoFallback(s *struct{ conn *T }, iter func(func(int) bool)) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil {`,
			`		return 0`,
			`	}`,
			`	for v := range iter {`,
			`		if v < 0 {`,
			`			goto done`,
			`		}`,
			`	}`,
			`done:`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:goto-iter-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X`,
			`}`,
			``,
			// Generic channel and func-iterator type parameters.
			`func GenericChanAndIterRange[C ~<-chan int, F ~func(func(int) bool)](s *struct{ conn *T }, ch C, iter F) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil { // I:gen-first`,
			`		return 0`,
			`	}`,
			`	for range ch {`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // I:gen-chan-mid`,
			`		return 0`,
			`	}`,
			`	for range iter {`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:gen-iter-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X`,
			`}`,
			``,
			// Append variadic all-non-nil in facts + non-pointer type param negative control.
			`func AppendVariadicSelfAndNonPtrTP[N ~int](n N) int {`,
			`	xs := []*T{{}}`,
			`	xs = append(xs, []*T{{}}...)`,
			`	for _, v := range xs {`,
			`		if v == nil { // I:append-variadic-self`,
			`			return 0`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	return int(n)`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "sliceedges.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, marker := range []string{
			"E:slice-conv-reopen",
			"E:arr-ptr-slice-reopen",
			"E:reassigned-base",
			"E:iife-zero-param",
			"E:iife-adopted-reopen",
			"E:vardecl-p",
			"E:post-calls-p",
			"E:chan-break-final",
			"E:goto-iter-final",
			"E:gen-iter-final",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:slice-conv-first",
			"I:arr-ptr-slice-first",
			"I:sibling-first",
			"I:sibling-reassigned",
			"I:iife-sub-first",
			"I:iife-clean-param",
			"I:iife-box-param",
			"I:iife-adopted-clean",
			"I:vardecl-clean",
			"I:reslice-len",
			"I:reslice-len-sub",
			"I:reslice-eq-len",
			"I:reslice-zero",
			"I:direct-nil-append",
			"I:array-ptr-safe-slice",
			"I:iter-break-first",
			"I:iter-break-mid",
			"I:gen-first",
			"I:gen-chan-mid",
			"I:append-variadic-self",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got == "" {
				t.Errorf("%s (line %d) expected Ineligible, got Eligible", marker, ln)
			}
		}
	})
}

func TestPR11ReviewSyncSuite(t *testing.T) {
	t.Run("Item 1: hard/soft containers, xs[i] lookup, init/softInitConstIndices, append soft, s[:0] filter", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item1sync\n\ngo 1.24\n")
		lines := []string{
			`package item1sync`,
			``,
			`type T struct{ X int }`,
			`func getT() (*T, error) { return &T{X: 1}, nil }`,
			``,
			// Slice indexing honors allElemsHardNonNil; arbitrary map indexing m[k] NEVER does.
			`func SliceIndexVsMapIndex(other *T, k string) {`,
			`	xs := append([]*T(nil), &T{})`,
			`	if xs[0] == nil { // I:slice-idx-hard`,
			`		if other == nil { // I:slice-idx-hard-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	m := map[string]*T{"k": &T{}}`,
			`	if m[k] == nil { // E:map-idx-not-container-proven`,
			`		return`,
			`	}`,
			`	_ = m[k].X`,
			`}`,
			``,
			// initConstIndices == {0,1} -> hard non-nil (prunes == nil).
			`func InitConstIndicesHard(i int, other *T) {`,
			`	xs := make([]*T, 2)`,
			`	xs[0] = &T{}`,
			`	xs[1] = &T{}`,
			`	if xs[i] == nil { // I:const-init-hard-idx`,
			`		if other == nil { // I:const-init-hard-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[i].X`,
			`}`,
			``,
			// softInitConstIndices == {0,1} (err == nil checked) -> soft non-nil (ineligible, non-pruning).
			`func SoftInitConstIndicesAndSoftAppend(i int, other1, other2, other3 *T) {`,
			`	c0, err0 := getT()`,
			`	if err0 != nil {`,
			`		return`,
			`	}`,
			`	c1, err1 := getT()`,
			`	if err1 != nil {`,
			`		return`,
			`	}`,
			`	xs := make([]*T, 2)`,
			`	xs[0] = c0`,
			`	xs[1] = c1`,
			`	if xs[i] == nil { // I:soft-const-init-idx`,
			`		if other1 == nil { // E:soft-const-init-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other1.X`,
			`		return`,
			`	}`,
			`	_ = xs[i].X`,
			`	ys := append([]*T(nil), c0)`,
			`	if ys[0] == nil { // I:soft-append-idx`,
			`		if other2 == nil { // E:soft-append-idx-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other2.X`,
			`		return`,
			`	}`,
			`	_ = ys[0].X`,
			`	for _, v := range ys {`,
			`		if v == nil { // I:soft-append-range`,
			`			if other3 == nil { // E:soft-append-range-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other3.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Empty reslice s[:0] and s[k:k] filter idioms -> allElemsHardNonNil.
			`func EmptyResliceFilterIdiom(items []*T, k int, p *T) {`,
			`	kept := items[:0]`,
			`	for _, x := range items {`,
			`		if x != nil {`,
			`			kept = append(kept, x)`,
			`		}`,
			`	}`,
			`	for _, v := range kept {`,
			`		if v == nil { // I:reslice-zero-filter-range`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	if kept[0] == nil { // I:reslice-zero-filter-idx`,
			`		return`,
			`	}`,
			`	_ = kept[0].X`,
			`	emptyK := items[k:k]`,
			`	emptyK = append(emptyK, &T{})`,
			`	if emptyK[0] == nil { // I:reslice-kk-idx`,
			`		return`,
			`	}`,
			`	_ = emptyK[0].X`,
			`	// Post-use reassignment from all-non-nil container index makes prior guard Ineligible.`,
			`	if p == nil { // I:post-use-reassigned-from-container-idx`,
			`		return`,
			`	}`,
			`	p = kept[0]`,
			`	_ = p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "item1.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if len(unsupported) != 0 {
			t.Fatalf("unsupported = %v, want empty", unsupported)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:map-idx-not-container-proven",
			"E:soft-const-init-not-pruned",
			"E:soft-append-idx-not-pruned",
			"E:soft-append-range-not-pruned",
		} {
			ln := lineOf(marker)
			if _, ok := targetByLine[ln]; !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:slice-idx-hard",
			"I:const-init-hard-idx",
			"I:soft-const-init-idx",
			"I:soft-append-idx",
			"I:soft-append-range",
			"I:reslice-zero-filter-range",
			"I:reslice-zero-filter-idx",
			"I:reslice-kk-idx",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; !strings.Contains(got, "all-non-nil") {
				t.Errorf("%s (line %d) reason = %q, want all-non-nil (in targets=%v)", marker, ln, got, targetByLine[ln].site.Line != 0)
			}
		}
		for _, marker := range []string{
			"I:slice-idx-hard-pruned",
			"I:const-init-hard-pruned",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != ineligibleInfeasibleBranch {
				t.Errorf("%s (line %d) reason = %q, want %q", marker, ln, got, ineligibleInfeasibleBranch)
			}
		}
		if got := ineligByLine[lineOf("I:post-use-reassigned-from-container-idx")]; got != "reassigned before dereference" {
			t.Errorf("I:post-use-reassigned-from-container-idx reason = %q, want %q", got, "reassigned before dereference")
		}
	})

	t.Run("Item 2: unified index segment depth (+1 regardless of element type)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item2depth\n\ngo 1.24\n")
		src := `package item2depth

type T struct{ X int }
type SecCtx struct{ RunAsRoot *bool }
type Container struct{ SecurityContext *SecCtx }
type PodSpec struct{ Containers []Container }
type Pod struct{ Spec PodSpec }
type C struct{ Containers []Container }
type B struct{ C *C }
type A struct{ B *B }
type Box struct{ Ptr *T }

func DepthExamples(a *A, pod *Pod, grid [][]*T, m map[string]Box, items []*T, i, j int, k string) {
	if a != nil && a.B != nil && a.B.C != nil {
		if a.B.C.Containers[i].SecurityContext == nil { // U:depth-4
			return
		}
		_ = a.B.C.Containers[i].SecurityContext.RunAsRoot
	}
	if pod != nil {
		if pod.Spec.Containers[i].SecurityContext == nil { // E:depth-2-pod
			return
		}
		_ = pod.Spec.Containers[i].SecurityContext.RunAsRoot
	}
	if grid[i][j] == nil { // E:depth-2-grid
		return
	}
	_ = grid[i][j].X
	if m[k].Ptr == nil { // E:depth-2-map-box
		return
	}
	_ = m[k].Ptr.X
	if items[i] == nil { // E:depth-1-items
		return
	}
	_ = items[i].X
}
`
		writeTestFile(t, filepath.Join(dir, "depth.go"), src)
		pkgs, err := loadPackages(dir, []string{"./..."}, false, nil)
		if err != nil || len(pkgs) != 1 {
			t.Fatalf("loadPackages: err=%v len=%d", err, len(pkgs))
		}
		info := pkgs[0].TypesInfo
		wantDepth := map[string]struct {
			status pathStatus
			depth  int
		}{
			"a.B.C.Containers[i].SecurityContext":    {pathTooDeep, 0},
			"pod.Spec.Containers[i].SecurityContext": {pathOK, 2},
			"grid[i][j]":                             {pathOK, 2},
			"m[k].Ptr":                               {pathOK, 2},
			"items[i]":                               {pathOK, 1},
		}
		seen := make(map[string]bool)
		ast.Inspect(pkgs[0].Syntax[0], func(n ast.Node) bool {
			ifStmt, ok := n.(*ast.IfStmt)
			if !ok {
				return true
			}
			bin, ok := ifStmt.Cond.(*ast.BinaryExpr)
			if !ok || bin.Op != token.EQL {
				return true
			}
			lhs := otherSideOfNil(info, bin)
			if lhs == nil {
				return true
			}
			gp, st := resolveGuardPath(info, lhs)
			key := gp.display
			if st == pathTooDeep {
				key = "a.B.C.Containers[i].SecurityContext"
			}
			if want, tracked := wantDepth[key]; tracked {
				seen[key] = true
				if st != want.status || (st == pathOK && gp.depth != want.depth) {
					t.Errorf("resolveGuardPath(%s) = (status=%v, depth=%d), want (status=%v, depth=%d)",
						key, st, gp.depth, want.status, want.depth)
				}
			}
			return true
		})
		for k := range wantDepth {
			if !seen[k] {
				t.Errorf("depth test case %q was not visited", k)
			}
		}
		targets, _, unsupported, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		if unsupported["path-too-deep"] != 1 {
			t.Errorf("unsupported[path-too-deep] = %d, want 1 (all=%v)", unsupported["path-too-deep"], unsupported)
		}
		if len(targets) != 4 {
			t.Errorf("eligible targets len = %d, want 4", len(targets))
		}
	})

	t.Run("Item 3: mayAlias direct slice conversion & Go 1.17 array-ptr conversion demote hard -> soft", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item3conv\n\ngo 1.24\n")
		lines := []string{
			`package item3conv`,
			``,
			`type T struct{ X int }`,
			`type TSlice []*T`,
			`func load() *T { return &T{X: 1} }`,
			``,
			`func DirectSliceConv(items []*T) int {`,
			`	if items[0] == nil { // I:conv-first`,
			`		return 0`,
			`	}`,
			`	cs := TSlice(items)`,
			`	cs[0] = nil`,
			`	if items[0] == nil { // I:conv-soft-retained`,
			`		return 0`,
			`	}`,
			`	cs[0] = nil`,
			`	if items[0] == nil {`,
			`		items[0] = load()`,
			`	}`,
			`	if items[0] == nil { // E:conv-reload-eligible`,
			`		return 0`,
			`	}`,
			`	return items[0].X`,
			`}`,
			``,
			`func ArrPtrConv(items []*T) int {`,
			`	if items[0] == nil { // I:arrptr-first`,
			`		return 0`,
			`	}`,
			`	ap := (*[2]*T)(items)`,
			`	ap[0] = nil`,
			`	if items[0] == nil { // I:arrptr-soft-retained`,
			`		return 0`,
			`	}`,
			`	ap[0] = nil`,
			`	if items[0] == nil {`,
			`		items[0] = load()`,
			`	}`,
			`	if items[0] == nil { // E:arrptr-reload-eligible`,
			`		return 0`,
			`	}`,
			`	return items[0].X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "conv.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{"E:conv-reload-eligible", "E:arrptr-reload-eligible"} {
			if !targetByLine[lineOf(marker)] {
				t.Errorf("%s expected Eligible, got Ineligible=%q", marker, ineligByLine[lineOf(marker)])
			}
		}
		for _, marker := range []string{"I:conv-soft-retained", "I:arrptr-soft-retained"} {
			if got := ineligByLine[lineOf(marker)]; got != "already guarded by dominating nil check" {
				t.Errorf("%s reason = %q, want already guarded by dominating nil check", marker, got)
			}
		}
	})

	t.Run("Item 4: elemsZeroNilEvidence hasZeroedSpareCap, append exclusion, triggers (a) and (d)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item4zero\n\ngo 1.24\n")
		lines := []string{
			`package item4zero`,
			``,
			`import "net/http"`,
			``,
			`func makeReq() *http.Request { return nil }`,
			``,
			// Param reslice and slice-delete idiom: NO hasZeroedSpareCap -> trusted type stays Ineligible!
			`func ParamResliceTrusted(reqs []*http.Request, n, i int) {`,
			`	for _, r := range reqs[:n] {`,
			`		if r == nil { // I:param-reslice-trusted`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	reqs = append(reqs[:i], reqs[i+1:]...)`,
			`	for _, r := range reqs {`,
			`		if r == nil { // I:param-delete-idiom-trusted`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			// Local 3-arg make with spare cap -> reslice injects elemsZeroNilEvidence (Eligible);
			// 3-index cap clamp clears hasZeroedSpareCap (Ineligible).
			`func LocalSpareCapReslice(n int) {`,
			`	reqs := make([]*http.Request, 0, n)`,
			`	for _, r := range reqs[:n] {`,
			`		if r == nil { // E:spare-cap-reslice`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	capped := reqs[:0:0]`,
			`	for _, r := range capped[:n] {`,
			`		if r == nil { // I:cap-clamped-no-spare-cap`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			// append(reqs, r) does NOT clear elemsZeroNilEvidence on reqs or its exact alias!
			`func AppendDoesNotClearZeroInit(r *http.Request) {`,
			`	reqs := make([]*http.Request, 1)`,
			`	reqs = append(reqs, r)`,
			`	for _, x := range reqs {`,
			`		if x == nil { // E:append-preserves-zero-init`,
			`			return`,
			`		}`,
			`		_ = x.Method`,
			`	}`,
			`	reqs2 := make([]*http.Request, 1)`,
			`	alias := reqs2`,
			`	alias = append(alias, r)`,
			`	_ = alias`,
			`	for _, x := range reqs2 {`,
			`		if x == nil { // E:alias-append-preserves-zero-init`,
			`			return`,
			`		}`,
			`		_ = x.Method`,
			`	}`,
			`}`,
			``,
			// Trigger (a): population-loop exit clears elemsZeroNilEvidence; negative controls preserve it.
			`func PopulationLoopTriggerA(n int, skip, stop bool) {`,
			`	pop := make([]*http.Request, n)`,
			`	for i := range pop {`,
			`		pop[i] = makeReq()`,
			`	}`,
			`	for _, r := range pop {`,
			`		if r == nil { // I:trigger-a-populated`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	withContinue := make([]*http.Request, n)`,
			`	for i := range withContinue {`,
			`		if skip {`,
			`			continue`,
			`		}`,
			`		withContinue[i] = makeReq()`,
			`	}`,
			`	for _, r := range withContinue {`,
			`		if r == nil { // E:trigger-a-continue-unpopulated`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	withBreak := make([]*http.Request, n)`,
			`	for i := range withBreak {`,
			`		if stop {`,
			`			break`,
			`		}`,
			`		withBreak[i] = makeReq()`,
			`	}`,
			`	for _, r := range withBreak {`,
			`		if r == nil { // E:trigger-a-break-unpopulated`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	withAppend := make([]*http.Request, 1)`,
			`	for i := 0; i < n; i++ {`,
			`		withAppend = append(withAppend, makeReq())`,
			`	}`,
			`	for _, r := range withAppend {`,
			`		if r == nil { // E:trigger-a-append-excluded`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			// Trigger (d): complete constant-length overwrite clears elemsZeroNilEvidence; partial preserves it.
			`func CompleteConstOverwriteTriggerD() {`,
			`	full := make([]*http.Request, 2)`,
			`	full[0] = makeReq()`,
			`	full[1] = makeReq()`,
			`	for _, r := range full {`,
			`		if r == nil { // I:trigger-d-complete`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	partial := make([]*http.Request, 2)`,
			`	partial[0] = makeReq()`,
			`	for _, r := range partial {`,
			`		if r == nil { // E:trigger-d-partial`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "zeroinit.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"I:param-reslice-trusted",
			"I:param-delete-idiom-trusted",
			"I:cap-clamped-no-spare-cap",
			"I:trigger-a-populated",
			"I:trigger-d-complete",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; !strings.Contains(got, "trusted type") {
				t.Errorf("%s (line %d) reason = %q, want trusted type (in targets=%v)", marker, ln, got, targetByLine[ln])
			}
		}
		for _, marker := range []string{
			"E:spare-cap-reslice",
			"E:append-preserves-zero-init",
			"E:alias-append-preserves-zero-init",
			"E:trigger-a-continue-unpopulated",
			"E:trigger-a-break-unpopulated",
			"E:trigger-a-append-excluded",
			"E:trigger-d-partial",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("Item 5: isUnescapedLocalStorage (struct field, value array, pkg var) & {U,T,NT} link demotion", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item5storage\n\ngo 1.24\n")
		lines := []string{
			`package item5storage`,
			``,
			`type T struct{ X int }`,
			`type Config struct{ DB *T }`,
			`type Mutex struct{}`,
			`func (m *Mutex) Lock() {}`,
			`type Svc struct {`,
			`	mu   Mutex`,
			`	conn *T`,
			`}`,
			`var defaultCfg = &T{X: 7}`,
			`func logPrint() {}`,
			`func escapeCfg(c *Config) {}`,
			`func load() *T { return &T{X: 1} }`,
			``,
			// Unescaped local value-struct field, unescaped local value-array element,
			// and guaranteed unexported pkg var retain hard non-nil across logPrint() (pruning == nil).
			`func UnescapedLocalStorageRetainsHard(in Config, inArr [2]*T, o1, o2, o3, o4, o5 *T) {`,
			`	cfg := in`,
			`	if cfg.DB == nil { // E:cfg-db-guard`,
			`		return`,
			`	}`,
			`	logPrint()`,
			`	if cfg.DB == nil {`,
			`		if o1 == nil { // I:cfg-db-pruned`,
			`			return`,
			`		}`,
			`		_ = o1.X`,
			`	}`,
			`	_ = cfg.DB.X`,
			`	escCfg := in`,
			`	escapeCfg(&escCfg)`,
			`	if escCfg.DB == nil { // E:esc-cfg-guard`,
			`		return`,
			`	}`,
			`	logPrint()`,
			`	if escCfg.DB == nil {`,
			`		if o2 == nil { // E:esc-cfg-not-pruned`,
			`			return`,
			`		}`,
			`		_ = o2.X`,
			`	}`,
			`	_ = escCfg.DB.X`,
			`	arr := inArr`,
			`	if arr[0] == nil { // E:arr-guard`,
			`		return`,
			`	}`,
			`	logPrint()`,
			`	if arr[0] == nil {`,
			`		if o3 == nil { // I:arr-pruned`,
			`			return`,
			`		}`,
			`		_ = o3.X`,
			`	}`,
			`	_ = arr[0].X`,
			`	aliasedArr := inArr`,
			`	_ = aliasedArr[:]`,
			`	if aliasedArr[0] == nil { // E:aliased-arr-guard`,
			`		return`,
			`	}`,
			`	logPrint()`,
			`	if aliasedArr[0] == nil {`,
			`		if o4 == nil { // E:aliased-arr-not-pruned`,
			`			return`,
			`		}`,
			`		_ = o4.X`,
			`	}`,
			`	_ = aliasedArr[0].X`,
			`	logPrint()`,
			`	if defaultCfg == nil {`,
			`		if o5 == nil { // I:pkgvar-pruned`,
			`			return`,
			`		}`,
			`		_ = o5.X`,
			`	}`,
			`}`,
			``,
			// {NT} demoted eqAlias and boolGuardLink propagate ONLY softNonNil (reload branch NOT pruned!).
			`func DemotedLinksPropagateSoftOnly(s *Svc) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	conn := s.conn`,
			`	s.mu.Lock()`,
			`	if conn == nil { // E:demoted-eq-conn`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:demoted-eq-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X + conn.X`,
			`}`,
			``,
			`func DemotedBoolLinkPropagatesSoftOnly(s *Svc) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	missing := s.conn == nil`,
			`	s.mu.Lock()`,
			`	if missing {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:demoted-bool-final`,
			`		return 0`,
			`	}`,
			`	return s.conn.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "storage.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{"I:cfg-db-pruned", "I:arr-pruned", "I:pkgvar-pruned"} {
			if got := ineligByLine[lineOf(marker)]; got != ineligibleInfeasibleBranch {
				t.Errorf("%s reason = %q, want %q", marker, got, ineligibleInfeasibleBranch)
			}
		}
		for _, marker := range []string{
			"E:esc-cfg-not-pruned",
			"E:aliased-arr-not-pruned",
			"E:demoted-eq-final",
			"E:demoted-bool-final",
		} {
			if !targetByLine[lineOf(marker)] {
				t.Errorf("%s expected Eligible, got Ineligible=%q", marker, ineligByLine[lineOf(marker)])
			}
		}
	})

	t.Run("Item 6: infeasible-branch accounting (if/else/switch/guard-body) & errors.As target.* baseline exclusion", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item6infeas\n\ngo 1.24\n")
		lines := []string{
			`package item6infeas`,
			``,
			`import "errors"`,
			``,
			`type Inner struct{ X int }`,
			`type MyErr struct{ Inner *Inner }`,
			`func (e *MyErr) Error() string { return "err" }`,
			``,
			`func InfeasibleBranchWalk(q1, q2, q3, q4 *Inner) {`,
			`	p := &Inner{X: 1}`,
			`	if p == nil {`,
			`		if q1 == nil { // I:infeas-then`,
			`			return`,
			`		}`,
			`		_ = q1.X`,
			`	}`,
			`	if p != nil {`,
			`		_ = p.X`,
			`	} else {`,
			`		if q2 == nil { // I:infeas-else`,
			`			return`,
			`		}`,
			`		_ = q2.X`,
			`	}`,
			`	switch {`,
			`	case p == nil:`,
			`		if q3 == nil { // I:infeas-switch`,
			`			return`,
			`		}`,
			`		_ = q3.X`,
			`	}`,
			`	if p == nil { // I:outer-nonnil-guard`,
			`		if q4 == nil { // I:infeas-guard-body`,
			`			return`,
			`		}`,
			`		_ = q4.X`,
			`		return`,
			`	}`,
			`	_ = p.X`,
			`}`,
			``,
			`func ErrorsAsInvalidatesSubPathBaseline(err error, t *MyErr) int {`,
			`	if t == nil {`,
			`		return 0`,
			`	}`,
			`	if t.Inner == nil { // INV:errors-as-bare`,
			`		return 0`,
			`	}`,
			`	_ = errors.As(err, &t)`,
			`	return t.Inner.X // B:errors-as-bare`,
			`}`,
			``,
			`func ErrorsAsBranchInvalidatesSubPathBaseline(err error, t *MyErr) int {`,
			`	if t == nil {`,
			`		return 0`,
			`	}`,
			`	if t.Inner == nil { // INV:errors-as-branch`,
			`		return 0`,
			`	}`,
			`	if errors.As(err, &t) {`,
			`		return t.Inner.X // B:errors-as-branch`,
			`	}`,
			`	return 0`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "infeas.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{"I:infeas-then", "I:infeas-else", "I:infeas-switch", "I:infeas-guard-body"} {
			if got := ineligByLine[lineOf(marker)]; got != ineligibleInfeasibleBranch {
				t.Errorf("%s reason = %q, want %q", marker, got, ineligibleInfeasibleBranch)
			}
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		for _, marker := range []string{"INV:errors-as-bare", "INV:errors-as-branch"} {
			gt, ok := targetByLine[lineOf(marker)]
			if !ok {
				t.Fatalf("%s missing from targets", marker)
			}
			if !gt.allPostUsesInvalidated() {
				t.Errorf("%s allPostUsesInvalidated = false, want true (postUses=%+v)", marker, gt.postUses)
			}
		}
		// Oracle emits mandated F2-17 baseline NG004 on t.Inner.X -> 0 BaselineConflicts!
		baselineLines := []int{lineOf("B:errors-as-bare"), lineOf("B:errors-as-branch")}
		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "errors_as_subpath_oracle",
				Doc:  "oracle for errors.As target.* baseline exclusion",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						for _, bl := range baselineLines {
							col := strings.Index(lines[bl-1], "t.Inner.")
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(bl) + token.Pos(col),
								Category: nilguard.CategoryIncompleteGuard,
								Message:  `pointer path "t.Inner" may be nil after errors.As`,
							})
						}
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.BaselineConflicts != 0 {
			t.Fatalf("BaselineConflicts = %d, want 0 (results=%+v)", rep.BaselineConflicts, rep.Results)
		}
		if got := rep.IneligibleByReason["already reported in baseline"]; got != 2 {
			t.Errorf("IneligibleByReason[already reported in baseline] = %d, want 2 (all=%v)", got, rep.IneligibleByReason)
		}
		if got := rep.IneligibleByReason[ineligibleInfeasibleBranch]; got != 4 {
			t.Errorf("IneligibleByReason[infeasible-branch] = %d, want 4 (all=%v)", got, rep.IneligibleByReason)
		}
	})

	t.Run("Coverage edge cases: population loops, copy/append/make caps, soft lits, const masks, demotion joins, require dominance", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/itemedge\n\ngo 1.24\n")
		if err := os.MkdirAll(filepath.Join(dir, "internal", "stretchr", "testify", "require"), 0o755); err != nil {
			t.Fatalf("mkdir require: %v", err)
		}
		writeTestFile(t, filepath.Join(dir, "internal", "stretchr", "testify", "require", "require.go"), `package require

type TestingT interface{}

func NoError(t TestingT, err error, msgAndArgs ...any) {}
func Nil(t TestingT, obj any, msgAndArgs ...any)       {}
func NotNil(t TestingT, obj any, msgAndArgs ...any)    {}
`)
		lines := []string{
			`package itemedge`,
			``,
			`import (`,
			`	"net/http"`,
			`	"example.com/itemedge/internal/stretchr/testify/require"`,
			`)`,
			``,
			`type T struct{ X int }`,
			`type ReqSlice []*http.Request`,
			`func (r *ReqSlice) Fill() {}`,
			`type Mutex struct{}`,
			`func (m *Mutex) Lock() {}`,
			`type Svc struct {`,
			`	mu   Mutex`,
			`	conn *T`,
			`}`,
			`func makeReq() *http.Request { return nil }`,
			`func getT() (*T, error)      { return &T{X: 1}, nil }`,
			`func maybeT() *T             { return nil }`,
			`func load() *T               { return &T{X: 1} }`,
			`func fillReqs(s []*http.Request) {}`,
			`func loadReqPtr(p **http.Request) {}`,
			`func logPrint() {}`,
			``,
			// Population loop variants: if/else, switch (with & without default), copy, fill, &xs[i], method recv,
			// labeled block, early return, disqualifiers (clear, nil write, reassign), and for-post.
			`func PopulationLoopVariants(n int, cond bool, kind int, src []*http.Request) {`,
			`	// 1. if/else both branches populate -> cleared (trusted type Ineligible).`,
			`	a := make([]*http.Request, n)`,
			`	for i := range a {`,
			`		if cond {`,
			`			a[i] = makeReq()`,
			`		} else {`,
			`			a[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range a {`,
			`		if r == nil { // I:pop-ifelse`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 2. switch with default all cases populate -> cleared.`,
			`	b := make([]*http.Request, n)`,
			`	for i := range b {`,
			`		switch kind {`,
			`		case 1:`,
			`			b[i] = makeReq()`,
			`		default:`,
			`			b[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range b {`,
			`		if r == nil { // I:pop-switch-default`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 3. switch without default -> not populated on all back-edges -> Eligible.`,
			`	c := make([]*http.Request, n)`,
			`	for i := range c {`,
			`		switch kind {`,
			`		case 1:`,
			`			c[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range c {`,
			`		if r == nil { // E:pop-switch-nodefault`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 4. copy(d, src) inside loop -> cleared.`,
			`	d := make([]*http.Request, n)`,
			`	for i := 0; i < n; i++ {`,
			`		if cond {`,
			`			return`,
			`		}`,
			`		copy(d, src)`,
			`	}`,
			`	for _, r := range d {`,
			`		if r == nil { // I:pop-copy`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 5. fillReqs(e) + loadReqPtr(&f[i]) + g.Fill() + labeled block.`,
			`	e := make([]*http.Request, n)`,
			`	for i := 0; i < n; i++ {`,
			`		fillReqs(e)`,
			`	}`,
			`	for _, r := range e {`,
			`		if r == nil { // I:pop-fill`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	f := make([]*http.Request, n)`,
			`	for i := range f {`,
			`		loadReqPtr(&f[i])`,
			`	}`,
			`	for _, r := range f {`,
			`		if r == nil { // I:pop-addr-elem`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	g := make(ReqSlice, n)`,
			`	for i := 0; i < n; i++ {`,
			`		if i < 0 {`,
			`			goto step`,
			`		}`,
			`	step:`,
			`		{`,
			`			g.Fill()`,
			`		}`,
			`		if cond {`,
			`			continue`,
			`		}`,
			`	}`,
			`	for _, r := range g {`,
			`		if r == nil { // I:pop-labeled-method`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 5b. for-init/switch-init + post-stmt population + early panic branch.`,
			`	g2 := make([]*http.Request, n)`,
			`	for i := 0; i < n; i++ {`,
			`		if x := i; x < 0 {`,
			`			panic("neg")`,
			`		}`,
			`		switch k2 := kind; k2 {`,
			`		case 1:`,
			`			g2[i] = makeReq()`,
			`		default:`,
			`			g2[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range g2 {`,
			`		if r == nil { // I:pop-switch-init-panic`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// 6. Disqualifiers: literal nil write & clear(xs) & reassign inside loop.`,
			`	h := make([]*http.Request, n)`,
			`	for i := range h {`,
			`		if cond {`,
			`			h[i] = nil`,
			`		} else {`,
			`			h[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range h {`,
			`		if r == nil { // E:pop-disq-nil`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	k := make([]*http.Request, n)`,
			`	for i := range k {`,
			`		clear(k)`,
			`		k[i] = makeReq()`,
			`	}`,
			`	for _, r := range k {`,
			`		if r == nil { // E:pop-disq-clear`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	m := make([]*http.Request, n)`,
			`	for i := range m {`,
			`		m[i] = makeReq()`,
			`		m = make([]*http.Request, n)`,
			`	}`,
			`	for _, r := range m {`,
			`		if r == nil { // E:pop-disq-reassign`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			// Soft map/slice composite literals, sparse keyed literals, variadic/0-arg append,
			// make(len==cap), copy(dst, zeroSrc), full-cap 3-index append, const-index clear/rewrite,
			// and local value array vs aliased array across logPrint().
			`func ContainerLitCapCopyAndArrayEdges(n, j int, param []*T, other1, other2, other3 *T) {`,
			`	c0, err0 := getT()`,
			`	if err0 != nil {`,
			`		return`,
			`	}`,
			`	// Soft map & slice composite literals -> allElemsSoftNonNil (Ineligible, non-pruning).`,
			`	softMap := map[string]*T{"a": c0}`,
			`	for _, v := range softMap {`,
			`		if v == nil { // I:soft-map-lit`,
			`			if other1 == nil { // E:soft-map-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other1.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	nilMap := map[string]*T{"a": nil}`,
			`	for _, v := range nilMap {`,
			`		if v == nil { // E:nil-map-lit`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	softSlice := []*T{c0}`,
			`	softSlice = append(softSlice)`,
			`	softSlice = append(softSlice, []*T{c0}...)`,
			`	for _, v := range softSlice {`,
			`		if v == nil { // I:soft-variadic-append`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	sparse := []*T{1: &T{}}`,
			`	if sparse[0] == nil { // E:sparse-omitted`,
			`		return`,
			`	}`,
			`	_ = sparse[0].X`,
			`	// 3-arg make with cap <= len has NO hasZeroedSpareCap -> reslice stays trusted-type Ineligible.`,
			`	eqCap := make([]*http.Request, 2, 2)`,
			`	eqCap[0] = makeReq()`,
			`	eqCap[1] = makeReq()`,
			`	for _, r := range eqCap[:n] {`,
			`		if r == nil { // I:eqcap-const-reslice`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	sameCap := make([]*http.Request, 0, 0)`,
			`	for _, r := range sameCap[:n] {`,
			`		if r == nil { // I:samecap-zero-reslice`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// copy from zero-init src propagates elemsWrittenNilEvidence to dst.`,
			`	zsrc := make([]*http.Request, 2)`,
			`	zdst := make([]*http.Request, 2)`,
			`	copy(zdst, zsrc)`,
			`	for _, r := range zdst {`,
			`		if r == nil { // E:copy-from-zero-src`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	// Full-cap 3-index slice append does not clobber parent container's allElemsHardNonNil.`,
			`	base := []*T{{}, {}}`,
			`	_ = append(base[:1:1], maybeT())`,
			`	if base[0] == nil { // I:fullcap-append-keeps-parent`,
			`		return`,
			`	}`,
			`	_ = base[0].X`,
			`	// Constant-index write nil clears bit; non-const write clears allElemsHard.`,
			`	cm := make([]*T, 2)`,
			`	cm[0] = &T{}`,
			`	cm[0] = nil`,
			`	cm[1] = &T{}`,
			`	if cm[j] == nil { // E:const-bit-cleared-by-nil`,
			`		return`,
			`	}`,
			`	_ = cm[j].X`,
			`	cm2 := []*T{{}, {}}`,
			`	cm2[j] = c0`,
			`	if cm2[0] == nil { // I:dyn-soft-write-demotes-hard-to-soft`,
			`		return`,
			`	}`,
			`	_ = cm2[0].X`,
			`	// Local value array retains allElemsHardNonNil across logPrint(); element-aliased array demotes.`,
			`	arrClean := [2]*T{{}, {}}`,
			`	logPrint()`,
			`	if arrClean[0] == nil { // I:arr-clean-hard`,
			`		if other2 == nil { // I:arr-clean-pruned`,
			`			return`,
			`		}`,
			`		_ = other2.X`,
			`		return`,
			`	}`,
			`	_ = arrClean[0].X`,
			`	arrAliased := [2]*T{{}, {}}`,
			`	_ = arrAliased[:]`,
			`	logPrint()`,
			`	if arrAliased[0] == nil { // I:arr-aliased-soft`,
			`		if other3 == nil { // E:arr-aliased-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other3.X`,
			`		return`,
			`	}`,
			`	_ = arrAliased[0].X`,
			`	// Parameter slice reslice is not localFreshContainer.`,
			`	ps := param[:0]`,
			`	ps = append(ps, &T{})`,
			`	logPrint()`,
			`	_ = ps`,
			`}`,
			``,
			// Branch join of {U} and {NT} demoted eqAlias + transitive demoted alias + post-use container index & append.
			`func DemotedJoinAndPostUseContainer(s *Svc, cond bool, p *T, q *T, tt require.TestingT) int {`,
			`	if s == nil {`,
			`		return 0`,
			`	}`,
			`	conn := s.conn`,
			`	if cond {`,
			`		s.mu.Lock()`,
			`	}`,
			`	conn2 := conn`,
			`	if conn2 == nil {`,
			`		return 0`,
			`	}`,
			`	if s.conn == nil {`,
			`		s.conn = load()`,
			`	}`,
			`	if s.conn == nil { // E:joined-demoted-reload`,
			`		return 0`,
			`	}`,
			`	// require.NoError known-nil dominance & eqAlias propagation.`,
			`	res, err := getT()`,
			`	resAlias := res`,
			`	require.NoError(tt, err)`,
			`	if resAlias == nil { // I:require-noerror-alias`,
			`		return 0`,
			`	}`,
			`	_ = resAlias.X`,
			`	resNil, errNil := getT()`,
			`	require.Nil(tt, resNil)`,
			`	require.NoError(tt, errNil)`,
			`	if resNil == nil { // E:require-nil-dominates-noerror`,
			`		return 0`,
			`	}`,
			`	_ = resNil.X`,
			`	// Post-use container indexing & variadic append.`,
			`	if p == nil { // I:post-reassigned-from-slice-idx`,
			`		return 0`,
			`	}`,
			`	xs := append([]*T(nil), []*T{{}}...)`,
			`	p = xs[0]`,
			`	if q == nil { // E:post-q-with-nonnil-append`,
			`		return 0`,
			`	}`,
			`	xs = append(xs, q)`,
			`	_ = xs[0].X`,
			`	return s.conn.X + p.X + q.X`,
			`}`,
			``,
			// Closure writes to captured container clear/invalidate elements.
			`func ClosureWritesContainer() {`,
			`	xs := []*T{{}}`,
			`	fn := func() {`,
			`		xs[0] = nil`,
			`	}`,
			`	fn()`,
			`	if xs[0] == nil { // E:closure-wrote-nil`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "edge.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"I:pop-ifelse",
			"I:pop-switch-default",
			"I:pop-copy",
			"I:pop-fill",
			"I:pop-addr-elem",
			"I:eqcap-const-reslice",
			"I:samecap-zero-reslice",
			"I:soft-map-lit",
			"I:soft-variadic-append",
			"I:fullcap-append-keeps-parent",
			"I:dyn-soft-write-demotes-hard-to-soft",
			"I:arr-clean-hard",
			"I:arr-clean-pruned",
			"I:arr-aliased-soft",
			"I:require-noerror-alias",
			"I:post-reassigned-from-slice-idx",
		} {
			ln := lineOf(marker)
			if ineligByLine[ln] == "" {
				t.Errorf("%s (line %d) expected Ineligible, got Eligible", marker, ln)
			}
		}
		for _, marker := range []string{
			"E:pop-switch-nodefault",
			"E:pop-disq-nil",
			"E:pop-disq-clear",
			"E:pop-disq-reassign",
			"E:soft-map-not-pruned",
			"E:nil-map-lit",
			"E:sparse-omitted",
			"E:copy-from-zero-src",
			"E:const-bit-cleared-by-nil",
			"E:arr-aliased-not-pruned",
			"E:joined-demoted-reload",
			"E:require-nil-dominates-noerror",
			"E:post-q-with-nonnil-append",
			"E:closure-wrote-nil",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("Coverage edge cases 2: closure inc/range/chan, sub-slice append demotion, value-array range suppress, loop-break post-use", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/itemedge2\n\ngo 1.24\n")
		lines := []string{
			`package itemedge2`,
			``,
			`import "errors"`,
			``,
			`type T struct{ X int; Cnt int; Inner *T }`,
			`type MyErr struct{ Inner *T }`,
			`func (e *MyErr) Error() string { return "e" }`,
			`type Mutex struct{}`,
			`func (m *Mutex) Lock() {}`,
			`type Svc struct{ mu Mutex; conn *T }`,
			`type Arr2 [2]*T`,
			`func (a *Arr2) Touch() {}`,
			`func getT() (*T, error) { return &T{X: 1}, nil }`,
			`func maybeT() *T        { return nil }`,
			`func takeAddr(p **T)    {}`,
			`func takeArr(a *Arr2)   {}`,
			``,
			// Closure writes: IncDec on captured var & field, range reassignment of captured vars, &p, <-ch, ch <- 1.
			`func ClosureOpsOnCapturedVars(items []*T, ch chan int, s *T) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	i := 0`,
			`	var cur *T`,
			`	if items[i] == nil {`,
			`		return`,
			`	}`,
			`	cur = &T{X: 1}`,
			`	fn := func() {`,
			`		i++`,
			`		s.Cnt++`,
			`		for i, cur = range items {`,
			`			_ = i`,
			`			_ = cur`,
			`		}`,
			`		takeAddr(&cur)`,
			`		<-ch`,
			`		ch <- 1`,
			`	}`,
			`	fn()`,
			`	if cur == nil { // E:closure-range-addr-cur`,
			`		return`,
			`	}`,
			`	_ = cur.X`,
			`	if items[i] == nil { // E:closure-inc-idx`,
			`		return`,
			`	}`,
			`	_ = items[i].X`,
			`}`,
			``,
			// Sub-slice non-fresh append: nil arg, soft arg (demotes hard->soft!), variadic arg,
			// dynamic full-cap slice s[:k:k], and const-mask container demotion.
			`func SubSliceAppendDemotions(k int, more []*T, other *T) {`,
			`	c0, err := getT()`,
			`	if err != nil {`,
			`		return`,
			`	}`,
			`	// Soft append through sub-slice demotes parent allElemsHard -> allElemsSoft.`,
			`	b1 := []*T{{}, {}}`,
			`	s1 := b1[:1]`,
			`	_ = append(s1, c0)`,
			`	if b1[0] == nil { // I:subslice-soft-append-demotes`,
			`		if other == nil { // E:subslice-soft-append-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = b1[0].X`,
			`	// Nil append and variadic append through sub-slice clear allElems*.`,
			`	b2 := make([]*T, 2)`,
			`	b2[0] = &T{}`,
			`	s2 := b2[:1]`,
			`	_ = append(s2, nil)`,
			`	if b2[0] == nil { // I:subslice-nil-append-soft-elem`,
			`		return`,
			`	}`,
			`	_ = b2[0].X`,
			`	b3 := []*T{{}, {}}`,
			`	s3 := b3[:1]`,
			`	_ = append(s3, more...)`,
			`	if b3[k] == nil { // E:subslice-variadic-append-clears`,
			`		return`,
			`	}`,
			`	_ = b3[k].X`,
			`	// Dynamic full-cap 3-index slice append preserves parent.`,
			`	b4 := []*T{{}, {}}`,
			`	_ = append(b4[:k:k], maybeT())`,
			`	if b4[0] == nil { // I:dyn-fullcap-append-keeps`,
			`		return`,
			`	}`,
			`	_ = b4[0].X`,
			`}`,
			``,
			// Value-array range body-entry link suppression triggers (&arr, arr[:], arr.Touch(), arr[0] = ...).
			`func ValueArrayRangeSuppress(arr1, arr2, arr3, arr4 Arr2) {`,
			`	for i, v := range arr1 {`,
			`		takeArr(&arr1)`,
			`		if v == nil { // E:arr-range-addr`,
			`			return`,
			`		}`,
			`		_ = arr1[i].X`,
			`		_ = v.X`,
			`	}`,
			`	for i, v := range arr2 {`,
			`		_ = arr2[:]`,
			`		if v == nil { // E:arr-range-slice`,
			`			return`,
			`		}`,
			`		_ = arr2[i].X`,
			`		_ = v.X`,
			`	}`,
			`	for i, v := range arr3 {`,
			`		arr3.Touch()`,
			`		if v == nil { // E:arr-range-method`,
			`			return`,
			`		}`,
			`		_ = arr3[i].X`,
			`		_ = v.X`,
			`	}`,
			`	for i, v := range arr4 {`,
			`		arr4[0] = maybeT()`,
			`		if v == nil { // E:arr-range-write`,
			`			return`,
			`		}`,
			`		_ = arr4[i].X`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// Enclosing loop break exits (for, range chan, range func-iter) for post-loop uses.
			`func EnclosingLoopBreakPostUses(p1, p2, p3 *T, ch <-chan int, iter func(func(int) bool), cond bool) int {`,
			`	for i := 0; i < 2; i++ {`,
			`		if p1 == nil { // I:break-for-non-dom`,
			`			return 0`,
			`		}`,
			`		if cond {`,
			`			break`,
			`		}`,
			`	}`,
			`	for range ch {`,
			`		if p2 == nil { // I:break-chan-non-dom`,
			`			return 0`,
			`		}`,
			`		if cond {`,
			`			break`,
			`		}`,
			`	}`,
			`	for range iter {`,
			`		if p3 == nil { // I:break-iter-non-dom`,
			`			return 0`,
			`		}`,
			`		if cond {`,
			`			break`,
			`		}`,
			`	}`,
			`	return p1.X + p2.X + p3.X`,
			`}`,
			``,
			// Post-use container element non-nil on slice vs map + prefix safety + err/errors.As compound conds + demoted prefix expansion.
			`func PostUseContainerElemAndMap(p *T, p2 *T, m map[string]*T, k string, err error, cond bool, svc *Svc) int {`,
			`	type Box struct{ Inner *T }`,
			`	if p == nil { // E:post-map-not-container-safe`,
			`		return 0`,
			`	}`,
			`	xs := []*Box{{Inner: &T{X: 1}}}`,
			`	_ = xs[0].Inner.X`,
			`	_ = m[k]`,
			`	if p2 == nil { // I:post-slice-alias-reassigned`,
			`		return 0`,
			`	}`,
			`	ys := []*T{{X: 1}}`,
			`	zs := ys`,
			`	p2 = zs[0]`,
			`	_ = p2.X`,
			`	// Compound err == nil and errors.As conditions.`,
			`	r1, e1 := getT()`,
			`	okE1 := e1 == nil`,
			`	if okE1 && cond {`,
			`		if r1 == nil { // I:compound-bool-err-nil`,
			`			return 0`,
			`		}`,
			`		_ = r1.X`,
			`	}`,
			`	r2, e2 := getT()`,
			`	if !(e2 != nil) {`,
			`		if r2 == nil { // I:negated-err-neq`,
			`			return 0`,
			`		}`,
			`		_ = r2.X`,
			`	}`,
			`	var te *MyErr`,
			`	okAs := errors.As(err, &te)`,
			`	if !okAs || !cond {`,
			`		_ = te`,
			`	}`,
			`	if cond && !errors.As(err, &te) {`,
			`		_ = te`,
			`	}`,
			`	// Demoted eqAlias prefix expansion: svc.conn == c -> c.Inner <-> svc.conn.Inner.`,
			`	if svc != nil {`,
			`		c := svc.conn`,
			`		svc.mu.Lock()`,
			`		if c != nil && c.Inner != nil {`,
			`			if svc.conn != nil && svc.conn.Inner == nil {`,
			`				svc.conn.Inner = maybeT()`,
			`			}`,
			`			if svc.conn != nil {`,
			`				if svc.conn.Inner == nil { // E:demoted-prefix-reload`,
			`					return 0`,
			`				}`,
			`				_ = svc.conn.Inner.X`,
			`			}`,
			`		}`,
			`	}`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "edge2.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:closure-range-addr-cur",
			"E:closure-inc-idx",
			"E:subslice-soft-append-not-pruned",
			"E:subslice-variadic-append-clears",
			"E:arr-range-addr",
			"E:arr-range-slice",
			"E:arr-range-method",
			"E:arr-range-write",
			"E:post-map-not-container-safe",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:subslice-soft-append-demotes",
			"I:dyn-fullcap-append-keeps",
			"I:break-for-non-dom",
			"I:break-chan-non-dom",
			"I:break-iter-non-dom",
		} {
			ln := lineOf(marker)
			if ineligByLine[ln] == "" {
				t.Errorf("%s (line %d) expected Ineligible, got Eligible", marker, ln)
			}
		}
	})
}

func TestPR11FinalPolishFixes(t *testing.T) {
	t.Run("1. Companion links preserved on known-nil rebuilds (http.Client.Do, pre-err check, comma-ok, AsType, testify)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item1links\n\ngo 1.25\n")
		if err := os.MkdirAll(filepath.Join(dir, "github.com/stretchr/testify/require"), 0o755); err != nil {
			t.Fatalf("MkdirAll: %v", err)
		}
		writeTestFile(t, filepath.Join(dir, "github.com/stretchr/testify/require/require.go"), `package require
type TestingT interface{}
func Nil(t TestingT, object any, msgAndArgs ...any) {}
func NoError(t TestingT, err error, msgAndArgs ...any) {}
`)
		lines := []string{
			`package item1links`,
			``,
			`import (`,
			`	"log"`,
			`	"net/http"`,
			`	"example.com/item1links/github.com/stretchr/testify/require"`,
			`)`,
			``,
			`type Res struct{ X int }`,
			`func open() (*Res, error) { return nil, nil }`,
			``,
			`func HTTPClientDoDeferClose(c *http.Client, req *http.Request) error {`,
			`	resp, err := c.Do(req)`,
			`	if resp != nil {`,
			`		defer resp.Body.Close()`,
			`	}`,
			`	if err != nil {`,
			`		return err`,
			`	}`,
			`	if resp == nil { // I:http-do-err-guarded`,
			`		return nil`,
			`	}`,
			`	_ = resp.StatusCode`,
			`	return nil`,
			`}`,
			``,
			`func PreErrNilCheckPreservesErrLink() error {`,
			`	res, err := open()`,
			`	if res == nil {`,
			`		log.Print()`,
			`	}`,
			`	if err != nil {`,
			`		return err`,
			`	}`,
			`	if res == nil { // I:pre-err-check-err-guarded`,
			`		return nil`,
			`	}`,
			`	_ = res.X`,
			`	return nil`,
			`}`,
			``,
			`func SameEdgeAndPostErrContrasts() error {`,
			`	res1, err1 := open()`,
			`	if res1 == nil && err1 == nil {`,
			`		if res1 == nil { // E:same-edge-known-nil-blocks-unlock`,
			`			return nil`,
			`		}`,
			`		_ = res1.X`,
			`	}`,
			`	res2, err2 := open()`,
			`	if res2 == nil && err2 == nil {`,
			`		log.Print()`,
			`	}`,
			`	if err2 != nil {`,
			`		return err2`,
			`	}`,
			`	if res2 == nil { // E:same-edge-fallthrough-clears-err-link`,
			`		return nil`,
			`	}`,
			`	_ = res2.X`,
			`	res3, err3 := open()`,
			`	if err3 != nil {`,
			`		return err3`,
			`	}`,
			`	if res3 == nil {`,
			`		log.Print()`,
			`	}`,
			`	if res3 == nil { // E:post-err-check-clears-err-guarded`,
			`		return nil`,
			`	}`,
			`	_ = res3.X`,
			`	return nil`,
			`}`,
			``,
			`func CommaOkPreCheckAndSameEdge(m map[string]*http.Request, k string) {`,
			`	v, ok := m[k]`,
			`	if v == nil {`,
			`		log.Print()`,
			`	}`,
			`	if !ok {`,
			`		return`,
			`	}`,
			`	if v.URL == nil { // I:comma-ok-precheck-trusted`,
			`		return`,
			`	}`,
			`	_ = v.URL.Path`,
			`	v2, ok2 := m[k]`,
			`	if v2 == nil && ok2 {`,
			`		if v2 == nil { // E:comma-ok-same-edge-known-nil`,
			`			return`,
			`		}`,
			`		_ = v2.Method`,
			`	}`,
			`}`,
			``,
			`func TestifyMarkNilPreservesAndBlocks(tt require.TestingT, flag bool) {`,
			`	r1, e1 := open()`,
			`	if flag {`,
			`		require.Nil(tt, r1)`,
			`	} else if r1 == nil {`,
			`		return`,
			`	}`,
			`	require.NoError(tt, e1)`,
			`	if r1 == nil { // I:testify-marknil-branch-join-err-guarded`,
			`		return`,
			`	}`,
			`	_ = r1.X`,
			`	r2, e2 := open()`,
			`	require.Nil(tt, r2)`,
			`	require.NoError(tt, e2)`,
			`	if r2 == nil { // E:testify-marknil-same-path-blocks-unlock`,
			`		return`,
			`	}`,
			`	_ = r2.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "links.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		wantInelig := map[string]string{
			"I:http-do-err-guarded":                     "pointer from error-checked (T, error) call",
			"I:pre-err-check-err-guarded":               "pointer from error-checked (T, error) call",
			"I:comma-ok-precheck-trusted":               "trusted type (*net/http.Request).URL",
			"I:testify-marknil-branch-join-err-guarded": "pointer from error-checked (T, error) call",
		}
		for marker, wantReason := range wantInelig {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != wantReason {
				t.Errorf("%s (line %d) Ineligible reason = %q (eligible=%v), want %q", marker, ln, got, targetByLine[ln], wantReason)
			}
		}
		for _, marker := range []string{
			"E:same-edge-known-nil-blocks-unlock",
			"E:same-edge-fallthrough-clears-err-link",
			"E:post-err-check-clears-err-guarded",
			"E:comma-ok-same-edge-known-nil",
			"E:testify-marknil-same-path-blocks-unlock",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}

		// Verify rebuildKnownNilFact preserves all three companion links (fromErrVar, fromAsTypeOk, fromCommaOk).
		vErr := types.NewVar(token.NoPos, nil, "err", types.Universe.Lookup("error").Type())
		vAsOk := types.NewVar(token.NoPos, nil, "asOk", types.Typ[types.Bool])
		vCommaOk := types.NewVar(token.NoPos, nil, "ok", types.Typ[types.Bool])
		rebuilt := rebuildKnownNilFact(ptrFacts{
			fromErrVar:   vErr,
			fromAsTypeOk: vAsOk,
			fromCommaOk:  vCommaOk,
			nilGuarded:   true,
			errGuarded:   true,
		})
		if !rebuilt.knownNil || !rebuilt.localNilEvidence || rebuilt.nilGuarded || rebuilt.errGuarded ||
			rebuilt.fromErrVar != vErr || rebuilt.fromAsTypeOk != vAsOk || rebuilt.fromCommaOk != vCommaOk {
			t.Errorf("rebuildKnownNilFact did not preserve companion links cleanly: %+v", rebuilt)
		}
	})

	t.Run("2. Gated unsafe-reslice elemsZeroNilEvidence (post-append idioms vs provable zeroed-cap exposure)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item2reslice\n\ngo 1.25\n")
		lines := []string{
			`package item2reslice`,
			``,
			`import "net/http"`,
			``,
			`func makeReq() *http.Request { return nil }`,
			``,
			`func PostAppendResliceIdioms(in []*http.Request, limit, i, end int) {`,
			`	out1 := make([]*http.Request, 0, len(in))`,
			`	for _, r := range in {`,
			`		out1 = append(out1, r)`,
			`	}`,
			`	out1 = out1[:limit]`,
			`	for _, r := range out1 {`,
			`		if r == nil { // I:post-append-truncate`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	out2 := make([]*http.Request, 0, len(in))`,
			`	for _, r := range in {`,
			`		out2 = append(out2, r)`,
			`	}`,
			`	batch := out2[i:end]`,
			`	for _, r := range batch {`,
			`		if r == nil { // I:post-append-batch`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	out3 := make([]*http.Request, 0, len(in))`,
			`	for _, r := range in {`,
			`		out3 = append(out3, r)`,
			`	}`,
			`	out3 = append(out3[:i], out3[i+1:]...)`,
			`	for _, r := range out3 {`,
			`		if r == nil { // I:post-append-delete`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			`func ProvableZeroedCapExposure(n int) {`,
			`	xs := make([]*http.Request, 0, n)`,
			`	for _, r := range xs[:n] {`,
			`		if r == nil { // E:len0-reslice-dynamic`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	ys := make([]*http.Request, 1, 4)`,
			`	ys[0] = makeReq()`,
			`	for _, r := range ys[:2] {`,
			`		if r == nil { // E:const-hi-gt-known-len`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	zs := make([]*http.Request, 1, 4)`,
			`	zs[0] = makeReq()`,
			`	for _, r := range zs[:n] {`,
			`		if r == nil { // I:len1-reslice-dynamic-not-provable`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "reslice.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"I:post-append-truncate",
			"I:post-append-batch",
			"I:post-append-delete",
			"I:len1-reslice-dynamic-not-provable",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible reason = %q (eligible=%v), want %q", marker, ln, got, targetByLine[ln], "trusted type *net/http.Request")
			}
		}
		for _, marker := range []string{
			"E:len0-reslice-dynamic",
			"E:const-hi-gt-known-len",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
	})

	t.Run("3. Trigger (a) induction index validation & switch/select-local break", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item3loop\n\ngo 1.25\n")
		lines := []string{
			`package item3loop`,
			``,
			`import "net/http"`,
			``,
			`func makeReq() *http.Request { return nil }`,
			`func load(dst **http.Request) {}`,
			`func logPrint() {}`,
			``,
			`func TriggerANegatives(n, k, kind int, val any, ch <-chan int) {`,
			`	xsConst := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsConst); i++ {`,
			`		xsConst[0] = makeReq()`,
			`	}`,
			`	for _, r := range xsConst {`,
			`		if r == nil { // E:const-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsInvar := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsInvar); i++ {`,
			`		xsInvar[k] = makeReq()`,
			`	}`,
			`	for _, r := range xsInvar {`,
			`		if r == nil { // E:invariant-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsAddr0 := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsAddr0); i++ {`,
			`		load(&xsAddr0[0])`,
			`	}`,
			`	for _, r := range xsAddr0 {`,
			`		if r == nil { // E:addr-const-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsFreshLocal := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsFreshLocal); i++ {`,
			`		j := 0`,
			`		xsFreshLocal[j] = makeReq()`,
			`	}`,
			`	for _, r := range xsFreshLocal {`,
			`		if r == nil { // E:fresh-body-local-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSwBreak := make([]*http.Request, n)`,
			`	for i := range xsSwBreak {`,
			`		switch kind {`,
			`		case 1:`,
			`			break`,
			`		default:`,
			`			xsSwBreak[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsSwBreak {`,
			`		if r == nil { // E:switch-break-skips-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsTypeSwBreak := make([]*http.Request, n)`,
			`	for i := range xsTypeSwBreak {`,
			`		switch val.(type) {`,
			`		case int:`,
			`			break`,
			`		default:`,
			`			xsTypeSwBreak[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsTypeSwBreak {`,
			`		if r == nil { // E:typeswitch-break-skips-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSelBreak := make([]*http.Request, n)`,
			`	for i := range xsSelBreak {`,
			`		select {`,
			`		case <-ch:`,
			`			break`,
			`		default:`,
			`			xsSelBreak[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsSelBreak {`,
			`		if r == nil { // E:select-break-skips-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsLabeledSw := make([]*http.Request, n)`,
			`	for i := range xsLabeledSw {`,
			`	sw:`,
			`		switch kind {`,
			`		case 1:`,
			`			break sw`,
			`		default:`,
			`			xsLabeledSw[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsLabeledSw {`,
			`		if r == nil { // E:labeled-switch-break-skips-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
			``,
			`func TriggerAPositives(n, kind int, flag bool, ch <-chan int) {`,
			`	xsRange := make([]*http.Request, n)`,
			`	for i := range xsRange {`,
			`		xsRange[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsRange {`,
			`		if r == nil { // I:range-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsFor := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsFor); i++ {`,
			`		xsFor[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsFor {`,
			`		if r == nil { // I:for-induction-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsAddr := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsAddr); i++ {`,
			`		load(&xsAddr[i])`,
			`	}`,
			`	for _, r := range xsAddr {`,
			`		if r == nil { // I:addr-induction-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSwThenPop := make([]*http.Request, n)`,
			`	for i := range xsSwThenPop {`,
			`		switch kind {`,
			`		case 1:`,
			`			if flag {`,
			`				break`,
			`			}`,
			`			logPrint()`,
			`		}`,
			`		xsSwThenPop[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsSwThenPop {`,
			`		if r == nil { // I:switch-break-then-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSelThenPop := make([]*http.Request, n)`,
			`	for i := range xsSelThenPop {`,
			`		select {`,
			`		case <-ch:`,
			`			break`,
			`		default:`,
			`			logPrint()`,
			`		}`,
			`		xsSelThenPop[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsSelThenPop {`,
			`		if r == nil { // I:select-break-then-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "loop.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:const-index",
			"E:invariant-index",
			"E:addr-const-index",
			"E:fresh-body-local-index",
			"E:switch-break-skips-pop",
			"E:typeswitch-break-skips-pop",
			"E:select-break-skips-pop",
			"E:labeled-switch-break-skips-pop",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:range-index",
			"I:for-induction-index",
			"I:addr-induction-index",
			"I:switch-break-then-pop",
			"I:select-break-then-pop",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible reason = %q (eligible=%v), want %q", marker, ln, got, targetByLine[ln], "trusted type *net/http.Request")
			}
		}
	})

	t.Run("4. Propagate elemsWrittenNilEvidence onto mayAlias parent containers", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item4mayalias\n\ngo 1.25\n")
		lines := []string{
			`package item4mayalias`,
			``,
			`import "net/http"`,
			``,
			`func MayAliasNilWrites(reqs1, reqs2, reqs3, reqs4, reqs5, reqs6, clean []*http.Request) {`,
			`	ys1 := reqs1[:1]`,
			`	ys1[0] = nil`,
			`	if reqs1[0] == nil { // E:subslice-explicit-nil`,
			`		return`,
			`	}`,
			`	_ = reqs1[0].Method`,
			``,
			`	var nilReq *http.Request`,
			`	ys2 := reqs2[:1]`,
			`	ys2[0] = nilReq`,
			`	for _, r := range reqs2 {`,
			`		if r == nil { // E:subslice-nilev-val`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	_ = append(reqs3[:0], nil)`,
			`	for _, r := range reqs3 {`,
			`		if r == nil { // E:append-subslice-nil`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	_ = append(reqs4[:0], nilReq)`,
			`	for _, r := range reqs4 {`,
			`		if r == nil { // E:append-subslice-nilev-val`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	srcWithNil := []*http.Request{nil}`,
			`	copy(reqs5[:1], srcWithNil)`,
			`	for _, r := range reqs5 {`,
			`		if r == nil { // E:copy-inline-subslice-nilsrc`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	ys6 := reqs6[:1]`,
			`	copy(ys6, srcWithNil)`,
			`	for _, r := range reqs6 {`,
			`		if r == nil { // E:copy-subslice-var-nilsrc`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			``,
			`	for _, r := range clean {`,
			`		if r == nil { // I:clean-trusted`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "mayalias.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:subslice-explicit-nil",
			"E:subslice-nilev-val",
			"E:append-subslice-nil",
			"E:append-subslice-nilev-val",
			"E:copy-inline-subslice-nilsrc",
			"E:copy-subslice-var-nilsrc",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		if ln := lineOf("I:clean-trusted"); ineligByLine[ln] != "trusted type *net/http.Request" {
			t.Errorf("I:clean-trusted (line %d) Ineligible=%q (eligible=%v), want trusted type *net/http.Request", ln, ineligByLine[ln], targetByLine[ln])
		}
	})

	t.Run("5. Deterministic closure/addr collection and order-independent joined write summaries (50 iterations)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item5det\n\ngo 1.25\n")
		lines := []string{
			`package item5det`,
			``,
			`import "net/http"`,
			``,
			`type hooks struct {`,
			`	A func()`,
			`	B func()`,
			`}`,
			``,
			`func load() *http.Request { return nil }`,
			`func run(h hooks) {}`,
			`func run2(a, b func()) {}`,
			``,
			`func DeterministicHooks(r1, r2, r3, r4 *http.Request) {`,
			`	h1 := hooks{A: func() { r1 = nil }, B: func() { r1 = load() }}`,
			`	g1 := h1`,
			`	run(g1)`,
			`	if r1 == nil { // E:hooks-ab`,
			`		return`,
			`	}`,
			`	_ = r1.Method`,
			``,
			`	h2 := hooks{B: func() { r2 = load() }, A: func() { r2 = nil }}`,
			`	g2 := h2`,
			`	run(g2)`,
			`	if r2 == nil { // E:hooks-ba`,
			`		return`,
			`	}`,
			`	_ = r2.Method`,
			``,
			`	var h3 hooks`,
			`	h3.A = func() { r3 = nil }`,
			`	h3.B = func() { r3 = load() }`,
			`	run(h3)`,
			`	if r3 == nil { // E:hooks-field-assign`,
			`		return`,
			`	}`,
			`	_ = r3.Method`,
			``,
			`	run2(func() { r4 = nil }, func() { r4 = load() })`,
			`	if r4 == nil { // E:multi-arg-closures`,
			`		return`,
			`	}`,
			`	_ = r4.Method`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "det.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		wantLines := []int{
			lineOf("E:hooks-ab"),
			lineOf("E:hooks-ba"),
			lineOf("E:hooks-field-assign"),
			lineOf("E:multi-arg-closures"),
		}
		pkgs, err := loadPackages(dir, []string{"./..."}, false, nil)
		if err != nil {
			t.Fatalf("loadPackages: %v", err)
		}
		pkg := selectPackages(pkgs)[0]
		f := pkg.Syntax[0]
		tf := pkg.Fset.File(f.Pos())
		trusted := buildTrustedTypeSet(nil)
		pkgNonNil := collectPkgNonNilVars(pkg)
		pkgNilEv := collectPkgNilEvidenceVars(pkg)
		pkgRecovers := collectPkgFuncRecovers(pkg)
		for iter := range 50 {
			targets, ineligible, _ := scanFileGuards(pkg, f, tf, dir, trusted, pkgNonNil, pkgNilEv, pkgRecovers, true)
			got := make([]int, 0, len(targets))
			for _, gt := range targets {
				got = append(got, gt.site.Line)
			}
			slices.Sort(got)
			if !slices.Equal(got, wantLines) {
				t.Fatalf("iter %d: got eligible lines %v (ineligible=%+v), want %v", iter, got, ineligible, wantLines)
			}
		}
	})

	t.Run("6. Phase-0 escapedContainers & range body-entry {U,T}/{U,NT} demotion", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item6escape\n\ngo 1.25\n")
		lines := []string{
			`package item6escape`,
			``,
			`type T struct{ X int }`,
			`func logPrint() {}`,
			`func sink(xs []*T) {}`,
			`func maybeT() *T { return nil }`,
			``,
			`func LaterReturnEscapes(other *T) []*T {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // E:later-return-prevents-pruning`,
			`			return nil`,
			`		}`,
			`		_ = other.X`,
			`		return nil`,
			`	}`,
			`	_ = xs[0].X`,
			`	return xs`,
			`}`,
			``,
			`func LaterSinkEscapes(other *T) {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // E:later-sink-prevents-pruning`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	sink(xs)`,
			`}`,
			``,
			`func LaterAliasSinkEscapes(other *T) {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // E:later-alias-sink-prevents-pruning`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	ys := xs[:1]`,
			`	sink(ys)`,
			`}`,
			``,
			`func LaterClosureCaptureEscapes(other *T) func() {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // E:later-closure-capture-prevents-pruning`,
			`			return nil`,
			`		}`,
			`		_ = other.X`,
			`		return nil`,
			`	}`,
			`	_ = xs[0].X`,
			`	return func() { _ = xs[0] }`,
			`}`,
			``,
			`func TrulyUnescapedStillPrunes(other *T) {`,
			`	xs := []*T{{}, {}}`,
			`	logPrint()`,
			`	if xs[0] == nil {`,
			`		if other == nil { // I:unescaped-still-prunes`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`}`,
			``,
			`func RangeDemotedLinks(xs []*T, m map[string]*T, other1, other2, other3, other4 *T) {`,
			`	for i, v := range xs {`,
			`		if v != nil {`,
			`			if xs[i] == nil { // I:range-nt-soft-redundant`,
			`				if other1 == nil { // E:range-nt-not-pruned`,
			`					return`,
			`				}`,
			`				_ = other1.X`,
			`				return`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`		logPrint()`,
			`	}`,
			`	ys := xs[:1]`,
			`	for i, v := range xs {`,
			`		if v != nil {`,
			`			if xs[i] == nil {`,
			`				if other2 == nil { // E:range-t-not-pruned`,
			`					return`,
			`				}`,
			`				_ = other2.X`,
			`				return`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`		ys[0] = maybeT()`,
			`	}`,
			`	for k, v := range m {`,
			`		if v != nil {`,
			`			if m[k] == nil {`,
			`				if other3 == nil { // E:map-range-nt-not-pruned`,
			`					return`,
			`				}`,
			`				_ = other3.X`,
			`				return`,
			`			}`,
			`			_ = m[k].X`,
			`		}`,
			`		logPrint()`,
			`	}`,
			`	for i, v := range xs {`,
			`		if v != nil {`,
			`			if xs[i] == nil {`,
			`				if other4 == nil { // I:range-clean-still-prunes`,
			`					return`,
			`				}`,
			`				_ = other4.X`,
			`				return`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`	}`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "escape.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:later-return-prevents-pruning",
			"E:later-sink-prevents-pruning",
			"E:later-alias-sink-prevents-pruning",
			"E:later-closure-capture-prevents-pruning",
			"E:range-nt-not-pruned",
			"E:range-t-not-pruned",
			"E:map-range-nt-not-pruned",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for marker, wantReason := range map[string]string{
			"I:unescaped-still-prunes":   "infeasible-branch",
			"I:range-clean-still-prunes": "infeasible-branch",
			"I:range-nt-soft-redundant":  "already guarded by dominating nil check",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != wantReason {
				t.Errorf("%s (line %d) Ineligible reason = %q (eligible=%v), want %q", marker, ln, got, targetByLine[ln], wantReason)
			}
		}
	})

	t.Run("7. Deletion-site BaselineConflict matches by *types.Var identity, not bare name", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item7shadow\n\ngo 1.25\n")
		lines := []string{
			`package item7shadow`,
			``,
			`type T struct{ X int }`,
			`func newDefault() *T { return nil }`,
			``,
			`func ShadowInnerVarInGuard(p *T) int {`,
			`	if p == nil { // guard-shadow`,
			`		p := newDefault()`,
			`		return p.X`, // baseline NG001 on inner p
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func ShadowInnerVarSameLine(p *T) int {`,
			`	if p == nil { p := newDefault(); return p.X } // guard-shadow-sameline`,
			`	return p.X`,
			`}`,
			``,
			`func ShadowAliasInGuard(p *T) int {`,
			`	q := p`,
			`	_ = q`,
			`	if p == nil { // guard-shadow-alias`,
			`		q := newDefault()`,
			`		return q.X`, // baseline NG001 on inner q
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func GenuineSameVarConflict(p *T) int {`,
			`	if p == nil { // guard-same-var-conflict`,
			`		return p.X`, // oracle reports outer p here
			`	}`,
			`	return p.X`,
			`}`,
			``,
			`func GenuineLiveAliasConflict(p *T) int {`,
			`	q := p`,
			`	_ = q`,
			`	if p == nil { // guard-live-alias-conflict`,
			`		return q.X`, // oracle reports outer alias q here
			`	}`,
			`	return p.X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "shadow.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}

		// 1. Real nilguard analyzer: shadowing inner p / inner q produce baseline NG001
		// inside the guard span, and MUST register BaselineConflict=false (while the
		// genuine live-alias NG001 on outer q inside GenuineLiveAliasConflict registers
		// BaselineConflict=true).
		shadowLine := lineOf("guard-shadow")
		sameLine := lineOf("guard-shadow-sameline")
		shadowAliasLine := lineOf("guard-shadow-alias")
		sameVarLine := lineOf("guard-same-var-conflict")
		liveAliasLine := lineOf("guard-live-alias-conflict")
		rep, err := RunGuardDeletion(dir, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("RunGuardDeletion: %v", err)
		}
		if rep.TotalGuards != 5 || rep.Errors != 0 || rep.BaselineConflicts != 1 {
			t.Fatalf("real nilguard report = Total:%d Detected:%d Conflicts:%d Errors:%d (results=%+v)",
				rep.TotalGuards, rep.Detected, rep.BaselineConflicts, rep.Errors, rep.Results)
		}
		realConflictByLine := make(map[int]bool, len(rep.Results))
		for _, r := range rep.Results {
			realConflictByLine[r.Site.Line] = r.BaselineConflict
		}
		if realConflictByLine[shadowLine] || realConflictByLine[sameLine] || realConflictByLine[shadowAliasLine] {
			t.Errorf("shadowing guards had unexpected real BaselineConflict: %+v", realConflictByLine)
		}
		if !realConflictByLine[liveAliasLine] {
			t.Errorf("GenuineLiveAliasConflict (line %d) expected real BaselineConflict=true", liveAliasLine)
		}

		// 2. Oracle reporting baseline diagnostics inside every guard body's return expr:
		// shadowing inner p/q MUST remain BaselineConflict=false, while genuine same-var p
		// and live alias q inside the guard span MUST register BaselineConflict=true!
		factory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "shadow_varid_oracle",
				Doc:  "reports baseline diagnostics on every guard body's return selector",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok || ifStmt.Body == nil {
								return true
							}
							ast.Inspect(ifStmt.Body, func(bn ast.Node) bool {
								sel, isSel := bn.(*ast.SelectorExpr)
								if !isSel || sel.Sel.Name != "X" {
									return true
								}
								if id, isID := sel.X.(*ast.Ident); isID {
									pass.Report(analysis.Diagnostic{
										Pos:      sel.Pos(),
										Category: nilguard.CategoryUnguardedPointer,
										Message:  fmt.Sprintf(`pointer %q may be nil`, id.Name),
									})
								}
								return false
							})
							return true
						})
					}
					return nil, nil
				},
			}, nil
		}
		oracleRep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{Strict: true}, factory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		conflictByLine := make(map[int]bool, len(oracleRep.Results))
		for _, r := range oracleRep.Results {
			conflictByLine[r.Site.Line] = r.BaselineConflict
		}
		if conflictByLine[shadowLine] {
			t.Errorf("ShadowInnerVarInGuard (line %d) BaselineConflict = true, want false", shadowLine)
		}
		if conflictByLine[sameLine] {
			t.Errorf("ShadowInnerVarSameLine (line %d) BaselineConflict = true, want false", sameLine)
		}
		if conflictByLine[shadowAliasLine] {
			t.Errorf("ShadowAliasInGuard (line %d) BaselineConflict = true, want false", shadowAliasLine)
		}
		if !conflictByLine[sameVarLine] {
			t.Errorf("GenuineSameVarConflict (line %d) BaselineConflict = false, want true", sameVarLine)
		}
		if !conflictByLine[liveAliasLine] {
			t.Errorf("GenuineLiveAliasConflict (line %d) BaselineConflict = false, want true", liveAliasLine)
		}
		if oracleRep.BaselineConflicts != 2 {
			t.Errorf("oracle BaselineConflicts = %d, want 2 (results=%+v)", oracleRep.BaselineConflicts, oracleRep.Results)
		}

		// Direct unit tests for resolveGuardSiteRootVars edge cases (col==0, sel.Sel pos, nil==p, (*p).X).
		targets, _, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{Strict: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		for _, gt := range targets {
			switch gt.site.Line {
			case shadowLine:
				// Line-only (col == 0) diagnostic on `return p.X` inside guard body resolves to inner p -> false!
				if gt.matchesGuardSiteFinding(shadowLine+2, 0, "p") {
					t.Errorf("col=0 finding on inner p.X should not match outer p")
				}
				// Line-only (col == 0) diagnostic on `if p == nil` resolves to outer p -> true!
				if !gt.matchesGuardSiteFinding(shadowLine, 0, "p") {
					t.Errorf("col=0 finding on outer if p == nil should match outer p")
				}
			case sameVarLine:
				// Diagnostic positioned at sel.Sel (`X` of `p.X`) resolves via sel.X to outer p -> true!
				var selPos token.Position
				ast.Inspect(gt.guardStmt.Body, func(n ast.Node) bool {
					if sel, ok := n.(*ast.SelectorExpr); ok && sel.Sel.Name == "X" {
						selPos = gt.basePkg.Fset.Position(sel.Sel.Pos())
						return false
					}
					return true
				})
				if !gt.matchesGuardSiteFinding(selPos.Line, selPos.Column, "p") {
					t.Errorf("sel.Sel.Pos() finding on outer p.X should match outer p")
				}
			}
		}
	})

	t.Run("8. Additional branch coverage for index conversions, switch fallthrough/nested loops, range fallback demotion, and root-var resolution", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item8cov\n\ngo 1.25\n")
		lines := []string{
			`package item8cov`,
			``,
			`import "net/http"`,
			``,
			`type T struct{ X int }`,
			`type ReqBox struct{ R *http.Request }`,
			`func (b *ReqBox) Fill() {}`,
			`type RecNode struct { Next *RecNode; Items []*T }`,
			`type ValBox struct { Items []*T; Arr [2]*T }`,
			`var globalSlice []*T`,
			`func makeReq() *http.Request { return nil }`,
			`func maybeT() *T { return nil }`,
			`func logPrint() {}`,
			`func sink(xs []*T) {}`,
			`func sinkAny(v any) {}`,
			``,
			`func LoopAndSwitchEdgeCases(n, kind int, flag bool, val any, ch chan int) {`,
			`	xsConv := make([]*http.Request, n)`,
			`	for i := uint(0); i < uint(len(xsConv)); i++ {`,
			`		xsConv[int(i)] = makeReq()`,
			`	}`,
			`	for _, r := range xsConv {`,
			`		if r == nil { // I:uint-conv-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsExprIdx := make([]*http.Request, n)`,
			`	for i := 0; i < len(xsExprIdx); i++ {`,
			`		xsExprIdx[i+0] = makeReq()`,
			`	}`,
			`	for _, r := range xsExprIdx {`,
			`		if r == nil { // E:non-ident-index`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsFall := make([]*http.Request, n)`,
			`	for i := range xsFall {`,
			`		switch kind {`,
			`		case 1:`,
			`			fallthrough`,
			`		default:`,
			`			xsFall[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsFall {`,
			`		if r == nil { // I:switch-fallthrough`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsMultiBrk := make([]*http.Request, n)`,
			`	for i := range xsMultiBrk {`,
			`		switch kind {`,
			`		case 1:`,
			`			if flag {`,
			`				break`,
			`			}`,
			`			xsMultiBrk[i] = makeReq()`,
			`			break`,
			`		default:`,
			`			xsMultiBrk[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsMultiBrk {`,
			`		if r == nil { // E:multi-switch-break-one-unpop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsNested := make([]*http.Request, n)`,
			`outer:`,
			`	for i := range xsNested {`,
			`		for j := 0; j < 2; j++ {`,
			`			if flag {`,
			`				continue outer`,
			`			}`,
			`		}`,
			`		xsNested[i] = makeReq()`,
			`	}`,
			`	for _, r := range xsNested {`,
			`		if r == nil { // E:nested-loop-continue-outer`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsTypeSw := make([]*http.Request, n)`,
			`	for i := range xsTypeSw {`,
			`		switch x := val; x.(type) {`,
			`		case int:`,
			`			xsTypeSw[i] = makeReq()`,
			`		default:`,
			`			xsTypeSw[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsTypeSw {`,
			`		if r == nil { // I:typeswitch-all-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsSelSend := make([]*http.Request, n)`,
			`	for i := range xsSelSend {`,
			`		select {`,
			`		case ch <- i:`,
			`			xsSelSend[i] = makeReq()`,
			`		default:`,
			`			xsSelSend[i] = makeReq()`,
			`		}`,
			`	}`,
			`	for _, r := range xsSelSend {`,
			`		if r == nil { // I:select-send-all-pop`,
			`			return`,
			`		}`,
			`		_ = r.Method`,
			`	}`,
			`	xsPtrRecv := make([]ReqBox, n)`,
			`	for i := range xsPtrRecv {`,
			`		(&xsPtrRecv[i]).Fill()`,
			`	}`,
			`	for i := range xsPtrRecv {`,
			`		if xsPtrRecv[i].R == nil { // I:ptr-recv-elem-method`,
			`			return`,
			`		}`,
			`		_ = xsPtrRecv[i].R.Method`,
			`	}`,
			`	xsPtrRecv0 := make([]ReqBox, n)`,
			`	for i := 0; i < len(xsPtrRecv0); i++ {`,
			`		(&xsPtrRecv0[0]).Fill()`,
			`	}`,
			`	for i := range xsPtrRecv0 {`,
			`		if xsPtrRecv0[i].R == nil { // E:ptr-recv-const-index`,
			`			return`,
			`		}`,
			`		_ = xsPtrRecv0[i].R.Method`,
			`	}`,
			`}`,
			``,
			`func RangeFallbackAndEscapeEdgeCases(xs []*T, m map[string]*T, ch chan int, other *T, flag bool) (namedOut []*T) {`,
			`	for i, v := range xs {`,
			`		if v != nil {`,
			`			if xs[i] == nil {`,
			`				if other == nil { // E:range-reassigned-v-fallback-nt`,
			`					return nil`,
			`				}`,
			`				_ = other.X`,
			`				return nil`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`		v = maybeT()`,
			`		func() { sink(xs) }()`,
			`		_ = copy(xs, xs)`,
			`		xs[i] = maybeT()`,
			`		ch <- 1`,
			`		<-ch`,
			`		logPrint()`,
			`	}`,
			`	for k, v := range m {`,
			`		if v != nil {`,
			`			if m[k] == nil {`,
			`				if other == nil { // E:map-range-reassigned-v-delete`,
			`					return nil`,
			`				}`,
			`				_ = other.X`,
			`				return nil`,
			`			}`,
			`			_ = m[k].X`,
			`		}`,
			`		v = maybeT()`,
			`		delete(m, k)`,
			`	}`,
			`	for i, v := range xs {`,
			`		if flag {`,
			`			goto skip`,
			`		}`,
			`	skip:`,
			`		if v != nil {`,
			`			if xs[i] == nil {`,
			`				if other == nil { // E:goto-range-fallback`,
			`					return nil`,
			`				}`,
			`				_ = other.X`,
			`				return nil`,
			`			}`,
			`			_ = xs[i].X`,
			`		}`,
			`		logPrint()`,
			`	}`,
			`	namedOut = []*T{{}, {}}`,
			`	logPrint()`,
			`	if namedOut[0] == nil {`,
			`		if other == nil { // E:named-return-escapes`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = namedOut[0].X`,
			`	locGlobal := []*T{{}, {}}`,
			`	var box ValBox`,
			`	var rec RecNode`,
			`	_ = rec`,
			`	box.Items = []*T{{}, {}}`,
			`	_ = &locGlobal[0]`,
			`	var anyHold any = locGlobal`,
			`	sinkAny(anyHold)`,
			`	globalSlice = locGlobal`,
			`	return`,
			`}`,
			``,
			`type wrap struct {`,
			`	S *T`,
			`	F func()`,
			`}`,
			`func runAny(v any) {}`,
			`func ClosureSubLitsAndShallowOrder(w *wrap, r *http.Request) {`,
			`	sub := func() { r = nil }`,
			`	fnSlice := []func(){func() { sub() }, func() { r = makeReq() }}`,
			`	runAny(fnSlice[0])`,
			`	if r == nil { // E:closure-sublit-index`,
			`		return`,
			`	}`,
			`	_ = r.Method`,
			`	w2 := wrap{F: func() { w = nil; w.S = nil }}`,
			`	runAny(w2.F)`,
			`	if w == nil { // E:closure-nested-nil-order`,
			`		return`,
			`	}`,
			`	_ = w.S`,
			`}`,
			``,
			`func RootVarExprForms(p *T, xs []*T, x any) {`,
			`	_ = (*p).X`,
			`	_ = *p`,
			`	_ = &p`,
			`	_ = xs[0]`,
			`	_ = xs[:1]`,
			`	_ = x.(*T)`,
			`	_ = (nil == p)`,
			`	_ = (*T)(p)`,
			`	_ = p == nil`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "cov8.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, marker := range []string{
			"E:non-ident-index",
			"E:multi-switch-break-one-unpop",
			"E:nested-loop-continue-outer",
			"E:ptr-recv-const-index",
			"E:range-reassigned-v-fallback-nt",
			"E:map-range-reassigned-v-delete",
			"E:goto-range-fallback",
			"E:named-return-escapes",
			"E:closure-sublit-index",
			"E:closure-nested-nil-order",
		} {
			ln := lineOf(marker)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", marker, ln, ineligByLine[ln])
			}
		}
		for _, marker := range []string{
			"I:uint-conv-index",
			"I:switch-fallthrough",
			"I:typeswitch-all-pop",
			"I:select-send-all-pop",
			"I:ptr-recv-elem-method",
		} {
			ln := lineOf(marker)
			if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want trusted type *net/http.Request", marker, ln, got, targetByLine[ln])
			}
		}

		// Exercise resolveExprRootVar and diagTargetRootName on every AST expression kind.
		if diagTargetRootName("s.P") != "s" || diagTargetRootName("xs[0]") != "xs" || diagTargetRootName("p") != "p" {
			t.Errorf("diagTargetRootName mismatch")
		}
		if resolveExprRootVar(nil, nil) != nil {
			t.Errorf("resolveExprRootVar(nil, nil) should be nil")
		}
		pkgs, err := loadPackages(dir, []string{"./..."}, false, nil)
		if err != nil {
			t.Fatalf("loadPackages: %v", err)
		}
		pkg := selectPackages(pkgs)[0]
		ast.Inspect(pkg.Syntax[0], func(n ast.Node) bool {
			fd, ok := n.(*ast.FuncDecl)
			if !ok || fd.Name.Name != "RootVarExprForms" {
				return true
			}
			for _, stmt := range fd.Body.List {
				if as, ok := stmt.(*ast.AssignStmt); ok && len(as.Rhs) == 1 {
					if v := resolveExprRootVar(pkg.TypesInfo, as.Rhs[0]); v == nil {
						t.Errorf("resolveExprRootVar returned nil for RHS %T", as.Rhs[0])
					}
				}
			}
			return false
		})
	})
}
