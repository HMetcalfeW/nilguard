package corpus

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"runtime"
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

	t.Run("excludes suppressed uses from requiring baseline reports while preserving conflicts", func(t *testing.T) {
		mixedTarget := guardTarget{
			site:         GuardSite{File: "sample.go", Line: 8, Pointer: "p", Kind: "return"},
			matchTargets: []string{"p"},
			baseFile:     "sample.go",
			postUses: []guardUseLoc{
				{line: 13, col: 9, invalidated: true},
				{line: 15, col: 9, suppressed: true},
			},
		}
		if !mixedTarget.allPostUsesInvalidated() {
			t.Errorf("allPostUsesInvalidated() = false, want true when only non-invalidated use is suppressed")
		}

		// Explained invalidated branch reported in baseline + suppressed protected branch omitted.
		invBaseline := Report{
			Findings: []Finding{
				{File: "sample.go", Line: 13, Col: 9, Category: nilguard.CategoryUnguardedPointer, Message: `pointer "p" is dereferenced without nil check`},
			},
		}
		allRep, anyUnexp := classifyBaselinePostUses(invBaseline, mixedTarget)
		if !allRep || anyUnexp {
			t.Errorf("classifyBaselinePostUses(invalidated + suppressed) = (%v, %v), want (true, false)", allRep, anyUnexp)
		}

		// Faulty baseline reporting the protected suppressed branch still flags BaselineConflict.
		faultyBaseline := Report{
			Findings: []Finding{
				{File: "sample.go", Line: 13, Col: 9, Category: nilguard.CategoryUnguardedPointer, Message: `pointer "p" is dereferenced without nil check`},
				{File: "sample.go", Line: 15, Col: 9, Category: nilguard.CategoryUnguardedPointer, Message: `pointer "p" is dereferenced without nil check`},
			},
		}
		allRep, anyUnexp = classifyBaselinePostUses(faultyBaseline, mixedTarget)
		if !allRep || !anyUnexp {
			t.Errorf("classifyBaselinePostUses(faulty baseline on suppressed use) = (%v, %v), want (true, true)", allRep, anyUnexp)
		}

		// Suppressed-only target with an unrelated baseline finding must NOT report allReported=true.
		supOnlyTarget := guardTarget{
			site:         GuardSite{File: "sample.go", Line: 8, Pointer: "p", Kind: "return"},
			matchTargets: []string{"p"},
			baseFile:     "sample.go",
			postUses: []guardUseLoc{
				{line: 15, col: 9, suppressed: true},
			},
		}
		if supOnlyTarget.allPostUsesInvalidated() {
			t.Errorf("allPostUsesInvalidated() = true for suppressed-only target, want false")
		}
		unrelatedBaseline := Report{
			Findings: []Finding{
				{File: "sample.go", Line: 99, Col: 1, Category: nilguard.CategoryUnguardedPointer, Message: `pointer "other" is dereferenced without nil check`},
			},
		}
		allRep, anyUnexp = classifyBaselinePostUses(unrelatedBaseline, supOnlyTarget)
		if allRep || anyUnexp {
			t.Errorf("classifyBaselinePostUses(suppressed-only + unrelated baseline) = (%v, %v), want (false, false)", allRep, anyUnexp)
		}

		// Unsuppressed protected branch + suppressed branch with unrelated baseline stays eligible.
		partialSupTarget := guardTarget{
			site:         GuardSite{File: "sample.go", Line: 8, Pointer: "p", Kind: "return"},
			matchTargets: []string{"p"},
			baseFile:     "sample.go",
			postUses: []guardUseLoc{
				{line: 13, col: 9, suppressed: true},
				{line: 15, col: 9},
			},
		}
		allRep, anyUnexp = classifyBaselinePostUses(unrelatedBaseline, partialSupTarget)
		if allRep || anyUnexp {
			t.Errorf("classifyBaselinePostUses(partial suppressed + unrelated baseline) = (%v, %v), want (false, false)", allRep, anyUnexp)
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
