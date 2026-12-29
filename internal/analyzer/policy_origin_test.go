package analyzer

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"testing"
)

func TestIsExportedFunc(t *testing.T) {
	src := `package sample

type Exported struct{}
type unexported struct{}
type genericBox[T any] struct{}

func ExportedPkgFunc(p *int) {}
func unexportedPkgFunc(p *int) {}
func init() {}
func _() {}
func GenericExported[T any](p *T) {}
func genericUnexported[T any](p *T) {}

func (e *Exported) ExportedPtrMethod(p *int) {}
func (e Exported) ExportedValMethod(p *int) {}
func (e *Exported) unexportedMethod(p *int) {}

func (u *unexported) ExportedOnUnexportedPtr(p *int) {}
func (u unexported) ExportedOnUnexportedVal(p *int) {}
func (u *unexported) unexportedOnUnexported(p *int) {}
func (b *genericBox[T]) ExportedOnGenericUnexported(p *T) {}

var closureHolder = func(p *int) {}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "sample.go", src, 0)
	if err != nil {
		t.Fatalf("ParseFile failed: %v", err)
	}

	decls := make(map[string]*ast.FuncDecl)
	var sawFuncLit bool
	ast.Inspect(file, func(n ast.Node) bool {
		switch fn := n.(type) {
		case *ast.FuncDecl:
			decls[fn.Name.Name] = fn
		case *ast.FuncLit:
			sawFuncLit = true
		}
		return true
	})
	if !sawFuncLit {
		t.Fatal("expected sample source to contain a FuncLit")
	}

	t.Run("nil and nameless decls return false", func(t *testing.T) {
		if IsExportedFunc(nil) {
			t.Error("IsExportedFunc(nil) = true, want false (FuncLit / nil safety)")
		}
		if IsExportedFunc(&ast.FuncDecl{}) {
			t.Error("IsExportedFunc(&ast.FuncDecl{Name: nil}) = true, want false")
		}
	})

	tests := []struct {
		name string
		want bool
	}{
		{name: "ExportedPkgFunc", want: true},
		{name: "unexportedPkgFunc", want: false},
		{name: "init", want: false},
		{name: "_", want: false},
		{name: "GenericExported", want: true},
		{name: "genericUnexported", want: false},
		{name: "ExportedPtrMethod", want: true},
		{name: "ExportedValMethod", want: true},
		{name: "unexportedMethod", want: false},
		{name: "ExportedOnUnexportedPtr", want: true},
		{name: "ExportedOnUnexportedVal", want: true},
		{name: "unexportedOnUnexported", want: false},
		{name: "ExportedOnGenericUnexported", want: true},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			decl := decls[tc.name]
			if decl == nil {
				t.Fatalf("missing FuncDecl %q", tc.name)
			}
			if got := IsExportedFunc(decl); got != tc.want {
				t.Errorf("IsExportedFunc(%s) = %v, want %v", tc.name, got, tc.want)
			}
		})
	}
}

func TestExportedDepthLattice(t *testing.T) {
	stepTests := []struct {
		name string
		in   ExportedDepth
		want ExportedDepth
		seed bool
	}{
		{name: "depth 0 steps to 1 and seeds", in: ExportedDepth0, want: ExportedDepth1, seed: true},
		{name: "depth 1 steps to 2 and seeds", in: ExportedDepth1, want: ExportedDepth2, seed: true},
		{name: "depth 2 steps to 3 without seeding", in: ExportedDepth2, want: ExportedDepth3, seed: false},
		{name: "depth 3 steps to 4 without seeding", in: ExportedDepth3, want: ExportedDepthMax, seed: false},
		{name: "depth 4 saturates at 4", in: ExportedDepthMax, want: ExportedDepthMax, seed: false},
		{name: "out-of-band finite depth saturates at 4", in: ExportedDepth(99), want: ExportedDepthMax, seed: false},
		{name: "Inf stays Inf", in: ExportedDepthInf, want: ExportedDepthInf, seed: false},
	}

	for _, tc := range stepTests {
		t.Run(tc.name, func(t *testing.T) {
			if got := StepExportedDepth(tc.in); got != tc.want {
				t.Errorf("StepExportedDepth(%d) = %d, want %d", tc.in, got, tc.want)
			}
			if gotSeed := tc.in.SeedsExportedBoundary(); gotSeed != tc.seed {
				t.Errorf("ExportedDepth(%d).SeedsExportedBoundary() = %v, want %v", tc.in, gotSeed, tc.seed)
			}
		})
	}

	depths := []ExportedDepth{
		ExportedDepth0,
		ExportedDepth1,
		ExportedDepth2,
		ExportedDepth3,
		ExportedDepthMax,
		ExportedDepth(17),
		ExportedDepthInf,
	}
	for _, a := range depths {
		for _, b := range depths {
			ab := MinExportedDepth(a, b)
			ba := MinExportedDepth(b, a)
			if ab != ba {
				t.Fatalf("MinExportedDepth not commutative for (%d, %d): %d vs %d", a, b, ab, ba)
			}
			for _, c := range depths {
				lhs := MinExportedDepth(MinExportedDepth(a, b), c)
				rhs := MinExportedDepth(a, MinExportedDepth(b, c))
				if lhs != rhs {
					t.Fatalf("MinExportedDepth not associative for (%d, %d, %d): %d vs %d", a, b, c, lhs, rhs)
				}
			}
		}
		norm := MinExportedDepth(a, ExportedDepthInf)
		if MinExportedDepth(a, a) != norm {
			t.Errorf("MinExportedDepth(%d, %d) != %d", a, a, norm)
		}
	}
}

func TestOriginKindPrecedenceAndLabels(t *testing.T) {
	if OriginNone != 0 || OriginExplicitNilAssign != 1 || OriginDefaultElement != 27 || originKindLimit != 28 {
		t.Fatalf("unexpected 1..27 OriginKind numbering: None=%d ExplicitNil=%d DefaultElem=%d Limit=%d",
			OriginNone, OriginExplicitNilAssign, OriginDefaultElement, originKindLimit)
	}
	if OriginReceiverField != OriginStructField {
		t.Fatalf("OriginReceiverField (%d) != OriginStructField (%d)", OriginReceiverField, OriginStructField)
	}
	if OriginClassAuto != 0 || OriginClassNone != OriginClassAuto ||
		OriginClassLocalNilEvidence != 1 || OriginClassExportedBoundary != 2 || OriginClassStrictDefaultTrusted != 3 {
		t.Fatal("unexpected OriginReportabilityClass enum values")
	}

	ordered := []struct {
		kind           OriginKind
		class          OriginReportabilityClass
		isExp          bool
		isNilEv        bool
		isLitZero      bool
		baseLabel      string
		emptyRootLabel string
		rootLabel      string
		rangeLabel     string
	}{
		{OriginExplicitNilAssign, OriginClassLocalNilEvidence, false, true, true, "explicit nil", "explicit nil", "explicit nil", "explicit nil"},
		{OriginZeroValueLocal, OriginClassLocalNilEvidence, false, true, true, "zero-initialized local", "zero-initialized local", "zero-initialized local", "zero-initialized local"},
		{OriginNamedResult, OriginClassStrictDefaultTrusted, false, false, false, "named result", "named result", "named result", "named result"},
		{OriginNonStableMapLookup, OriginClassLocalNilEvidence, false, true, false, "non-stable map lookup", "non-stable map lookup", "non-stable map lookup", "non-stable map lookup"},
		{OriginCapturedMapLookup, OriginClassLocalNilEvidence, false, true, false, "captured map lookup", "captured map lookup", "captured map lookup", "captured map lookup"},
		{OriginMapLookup, OriginClassStrictDefaultTrusted, false, false, false, "map lookup", "map lookup", "map lookup", "map lookup"},
		{OriginExportedParam, OriginClassExportedBoundary, true, false, false, "exported parameter", "exported parameter", "exported parameter", "exported parameter"},
		{OriginExportedParamField, OriginClassExportedBoundary, true, false, false, "field of exported parameter", "exported parameter", `field of exported parameter "req"`, `field of exported parameter "req"`},
		{OriginExportedSliceElem, OriginClassExportedBoundary, true, false, false, "element of exported slice parameter", "exported parameter", `element of exported slice parameter "items"`, `element of exported slice parameter "items"`},
		{OriginExportedArrayElem, OriginClassExportedBoundary, true, false, false, "element of exported array parameter", "exported parameter", `element of exported array parameter "arr"`, `element of exported array parameter "arr"`},
		{OriginExportedFieldElem, OriginClassExportedBoundary, true, false, false, "element of field of exported parameter", "exported parameter", `element of field of exported parameter "req"`, `element of field of exported parameter "req"`},
		{OriginReceiver, OriginClassStrictDefaultTrusted, false, false, false, "method receiver", "method receiver", "method receiver", "method receiver"},
		{OriginPointerIndirection, OriginClassStrictDefaultTrusted, false, false, false, "pointer indirection", "pointer indirection", "pointer indirection", "pointer indirection"},
		{OriginAliasedFieldAssign, OriginClassStrictDefaultTrusted, false, false, false, "field assigned before aliasing write", "field assigned before aliasing write", "field assigned before aliasing write", "field assigned before aliasing write"},
		{OriginStructField, OriginClassStrictDefaultTrusted, false, false, false, "struct field", "struct field", "struct field", "struct field"},
		{OriginElementOfSliceArray, OriginClassStrictDefaultTrusted, false, false, false, "element of slice/array", "element of slice/array", "element of slice/array", "element of slice/array"},
		{OriginErrorReturnCall, OriginClassStrictDefaultTrusted, false, false, false, "result of error-returning call", "result of error-returning call", "result of error-returning call", "result of error-returning call"},
		{OriginTypeAssertion, OriginClassStrictDefaultTrusted, false, false, false, "type assertion result", "type assertion result", "type assertion result", "type assertion result"},
		{OriginChannelReceive, OriginClassStrictDefaultTrusted, false, false, false, "channel receive", "channel receive", "channel receive", "channel receive"},
		{OriginRangeElement, OriginClassStrictDefaultTrusted, false, false, false, "range element", "range element", "range element", "range element"},
		{OriginPackageVar, OriginClassStrictDefaultTrusted, false, false, false, "package variable", "package variable", "package variable", "package variable"},
		{OriginCapturedLocal, OriginClassStrictDefaultTrusted, false, false, false, "captured local", "captured local", "captured local", "captured local"},
		{OriginUnexportedParam, OriginClassStrictDefaultTrusted, false, false, false, "unexported parameter", "unexported parameter", "unexported parameter", "unexported parameter"},
		{OriginClosureParam, OriginClassStrictDefaultTrusted, false, false, false, "closure parameter", "closure parameter", "closure parameter", "closure parameter"},
		{OriginCallResult, OriginClassStrictDefaultTrusted, false, false, false, "call result", "call result", "call result", "call result"},
		{OriginLocalVar, OriginClassStrictDefaultTrusted, false, false, false, "local variable", "local variable", "local variable", "local variable"},
		{OriginDefaultElement, OriginClassStrictDefaultTrusted, false, false, false, "element of slice/array", "element of slice/array", "element of slice/array", "range element"},
	}

	if len(ordered) != 27 {
		t.Fatalf("expected 27 concrete OriginKinds, got %d", len(ordered))
	}

	roots := map[OriginKind]string{
		OriginExportedParamField: "req",
		OriginExportedSliceElem:  "items",
		OriginExportedArrayElem:  "arr",
		OriginExportedFieldElem:  "req",
	}

	for i, tc := range ordered {
		if int(tc.kind) != i+1 {
			t.Fatalf("expected 1-to-1 kind index %d, got %v (%d)", i+1, tc.kind, tc.kind)
		}
		if !tc.kind.Valid() {
			t.Errorf("expected %v to be Valid()", tc.kind)
		}
		if got := tc.kind.ReportabilityClass(); got != tc.class {
			t.Errorf("%v.ReportabilityClass() = %v, want %v", tc.kind, got, tc.class)
		}
		if got := tc.kind.IsExportedBoundary(); got != tc.isExp {
			t.Errorf("%v.IsExportedBoundary() = %v, want %v", tc.kind, got, tc.isExp)
		}
		if got := tc.kind.IsLocalNilEvidence(); got != tc.isNilEv {
			t.Errorf("%v.IsLocalNilEvidence() = %v, want %v", tc.kind, got, tc.isNilEv)
		}
		if got := tc.kind.IsLiteralOrZeroLocalNil(); got != tc.isLitZero {
			t.Errorf("%v.IsLiteralOrZeroLocalNil() = %v, want %v", tc.kind, got, tc.isLitZero)
		}
		if got := tc.kind.String(); got != tc.baseLabel {
			t.Errorf("%v.String() = %q, want %q", tc.kind, got, tc.baseLabel)
		}
		root := roots[tc.kind]
		if got := tc.kind.FormatLabel(root, false); got != tc.rootLabel {
			t.Errorf("%v.FormatLabel(%q, false) = %q, want %q", tc.kind, root, got, tc.rootLabel)
		}
		if got := tc.kind.FormatLabel("", false); got != tc.emptyRootLabel {
			t.Errorf("%v.FormatLabel(\"\", false) = %q, want %q", tc.kind, got, tc.emptyRootLabel)
		}
		if got := tc.kind.FormatLabel(root, true); got != tc.rangeLabel {
			t.Errorf("%v.FormatLabel(%q, true) = %q, want %q", tc.kind, root, got, tc.rangeLabel)
		}
	}

	for _, invalid := range []OriginKind{OriginNone, originKindLimit, OriginKind(250)} {
		if invalid.Valid() {
			t.Errorf("expected invalid OriginKind(%d).Valid() == false", invalid)
		}
		if invalid.ReportabilityClass() != OriginClassNone {
			t.Errorf("invalid OriginKind(%d).ReportabilityClass() != OriginClassNone", invalid)
		}
		if invalid.IsExportedBoundary() || invalid.IsLocalNilEvidence() || invalid.IsLiteralOrZeroLocalNil() {
			t.Errorf("invalid OriginKind(%d) predicate returned true", invalid)
		}
		if invalid.String() != "" || invalid.FormatLabel("req", true) != "" {
			t.Errorf("invalid OriginKind(%d) rendered non-empty string", invalid)
		}
	}
}

func TestOriginSetOperationsAndJoinSemilattice(t *testing.T) {
	t.Run("empty set properties", func(t *testing.T) {
		var empty OriginSet
		if !empty.IsEmpty() || empty.Len() != 0 {
			t.Fatalf("zero OriginSet should be empty: %+v", empty)
		}
		if empty.Has(OriginExportedParam) || empty.Has(OriginNone) || empty.Has(OriginKind(200)) {
			t.Error("empty OriginSet reported Has == true")
		}
		if empty.HasExportedBoundary() || empty.HasLocalNilEvidenceOrigin() {
			t.Error("empty OriginSet reported boundary or nil-evidence")
		}
		if _, ok := empty.TokenFor(OriginExportedParam); ok {
			t.Error("empty OriginSet TokenFor returned true")
		}
		if _, ok := empty.HighestPrecedence(); ok {
			t.Error("empty OriginSet HighestPrecedence returned true")
		}
		if toks := empty.Tokens(); toks != nil {
			t.Errorf("empty OriginSet Tokens() = %v, want nil", toks)
		}
		if cands := empty.MsgCandidates(); cands != nil {
			t.Errorf("empty OriginSet MsgCandidates() = %v, want nil", cands)
		}
		if got := empty.MinExportedDepth(); got != ExportedDepthInf {
			t.Errorf("empty MinExportedDepth() = %d, want ExportedDepthInf", got)
		}
		// Ignoring invalid tokens keeps set canonically equal to zero value.
		withInvalid := empty.WithToken(OriginToken{Kind: OriginNone, Depth: ExportedDepth0, AssignPos: 10})
		if withInvalid != empty || !withInvalid.Equal(empty) {
			t.Fatal("adding OriginNone modified canonical empty OriginSet")
		}
	})

	t.Run("deterministic token ordering, value comparability, and per-kind merge", func(t *testing.T) {
		a := NewOriginSet(
			OriginToken{Kind: OriginCallResult, Depth: ExportedDepthInf, Root: "ignored", AssignPos: 80},
			OriginToken{Kind: OriginExportedParamField, Depth: ExportedDepth2, Root: "cfg", AssignPos: 50},
			OriginToken{Kind: OriginDefaultElement, Depth: ExportedDepth(77), LocalNilEv: true, AssignPos: token.Pos(-5)},
		)
		b := NewOriginSet(
			OriginToken{Kind: OriginExportedParamField, Depth: ExportedDepth1, Root: "req", AssignPos: 30},
			OriginToken{Kind: OriginCallResult, Depth: ExportedDepth3, AssignPos: token.NoPos},
			OriginToken{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, AssignPos: 95},
			OriginToken{Kind: OriginDefaultElement, Depth: ExportedDepthInf, AssignPos: 12},
		)

		joinedAB := JoinOriginSets(a, b)
		joinedBA := b.Union(a)

		// Value comparability via Go == and Equal must agree irrespective of insertion order.
		if joinedAB != joinedBA || !joinedAB.Equal(joinedBA) {
			t.Fatalf("OriginSet join not commutative under ==: %+v vs %+v", joinedAB, joinedBA)
		}
		// OriginSet must be usable as a Go map key (compile-time & runtime value-comparability check).
		seen := map[OriginSet]bool{joinedAB: true}
		if !seen[joinedBA] {
			t.Fatal("value-comparable map lookup failed for identical OriginSet")
		}

		if !joinedAB.HasExportedBoundary() || !joinedAB.HasLocalNilEvidenceOrigin() {
			t.Fatal("joined set missing boundary or local-nil-evidence flags")
		}
		if got := joinedAB.MinExportedDepth(); got != ExportedDepth1 {
			t.Errorf("joinedAB.MinExportedDepth() = %d, want 1", got)
		}

		top, ok := joinedAB.HighestPrecedence()
		if !ok || top.Kind != OriginExplicitNilAssign || !top.LocalNilEv || top.AssignPos != 95 {
			t.Fatalf("HighestPrecedence() = (%+v, %v), want OriginExplicitNilAssign@95", top, ok)
		}

		toks := joinedAB.Tokens()
		wantOrder := []OriginToken{
			{Kind: OriginExplicitNilAssign, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: 95},
			{Kind: OriginExportedParamField, Depth: ExportedDepth1, Root: "req", AssignPos: 30},
			{Kind: OriginCallResult, Depth: ExportedDepth3, AssignPos: 80},
			{Kind: OriginDefaultElement, Depth: ExportedDepthMax, LocalNilEv: false, AssignPos: 12},
		}
		if len(toks) != len(wantOrder) {
			t.Fatalf("Tokens() len = %d, want %d: %+v", len(toks), len(wantOrder), toks)
		}
		cands := joinedAB.MsgCandidates()
		if len(cands) != len(wantOrder) {
			t.Fatalf("MsgCandidates() len = %d, want %d", len(cands), len(wantOrder))
		}
		for i, want := range wantOrder {
			if toks[i] != want {
				t.Errorf("Tokens()[%d] = %+v, want %+v", i, toks[i], want)
			}
			gotTok, exists := joinedAB.TokenFor(want.Kind)
			if !exists || gotTok != want {
				t.Errorf("TokenFor(%v) = (%+v, %v), want (%+v, true)", want.Kind, gotTok, exists, want)
			}
			if cands[i].Kind != want.Kind || cands[i].HasLocalNilEvidence != want.LocalNilEv ||
				cands[i].Root != want.Root || cands[i].Pos != want.AssignPos {
				t.Errorf("MsgCandidates()[%d] = %+v, want projection of %+v", i, cands[i], want)
			}
		}

		// Clone and ReseedUnguardedOrigins produce independent value copies.
		cloned := joinedAB.Clone()
		reseeded := ReseedUnguardedOrigins(joinedAB)
		if cloned != joinedAB || reseeded != joinedAB {
			t.Fatal("Clone / ReseedUnguardedOrigins mismatch")
		}
		mutated := cloned.WithToken(OriginToken{Kind: OriginReceiver, Depth: ExportedDepthInf, AssignPos: 5})
		if mutated.Equal(joinedAB) || joinedAB.Has(OriginReceiver) {
			t.Fatal("WithToken mutated original OriginSet")
		}
	})

	t.Run("dynamic LocalNilEv outranks exported boundary and exportedRoots tie-break", func(t *testing.T) {
		// Dynamic concrete nil-evidence (OriginErrorReturnCall with LocalNilEv: true)
		// must outrank OriginExportedParam, which must outrank ok==true OriginMapLookup
		// and downgraded OriginNamedResult (LocalNilEv: false).
		set := NewOriginSet(
			OriginToken{Kind: OriginMapLookup, Depth: ExportedDepthInf, LocalNilEv: false, AssignPos: 5},
			OriginToken{Kind: OriginNamedResult, Depth: ExportedDepthInf, LocalNilEv: false, AssignPos: 3},
			OriginToken{Kind: OriginExportedParam, Depth: ExportedDepth0, AssignPos: 10},
			OriginToken{Kind: OriginErrorReturnCall, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: 50},
		)
		top, ok := set.HighestPrecedence()
		if !ok || top.Kind != OriginErrorReturnCall || !top.LocalNilEv {
			t.Fatalf("expected dynamic LocalNilEv OriginErrorReturnCall to win, got (%+v, %v)", top, ok)
		}
		toks := set.Tokens()
		wantKinds := []OriginKind{OriginErrorReturnCall, OriginExportedParam, OriginNamedResult, OriginMapLookup}
		for i, wk := range wantKinds {
			if toks[i].Kind != wk {
				t.Errorf("Tokens()[%d].Kind = %v, want %v", i, toks[i].Kind, wk)
			}
		}

		// OR-joining LocalNilEv on duplicate dynamic OriginKind is commutative.
		dFalse := NewOriginSet(OriginToken{Kind: OriginTypeAssertion, LocalNilEv: false, AssignPos: 10})
		dTrue := NewOriginSet(OriginToken{Kind: OriginTypeAssertion, LocalNilEv: true, AssignPos: 20})
		if dFalse.Union(dTrue) != dTrue.Union(dFalse) {
			t.Fatal("OR-join of LocalNilEv across duplicate dynamic OriginKind not commutative")
		}
		if tok, _ := dFalse.Union(dTrue).TokenFor(OriginTypeAssertion); !tok.LocalNilEv || tok.AssignPos != 10 {
			t.Fatalf("expected LocalNilEv=true and AssignPos=10, got %+v", tok)
		}

		// exportedRoots tie-breaking: (earliest valid AssignPos, non-empty Root, lexicographic Root).
		rEmpty := NewOriginSet(OriginToken{Kind: OriginExportedSliceElem, Depth: ExportedDepth1, Root: "", AssignPos: 20})
		rItemsB := NewOriginSet(OriginToken{Kind: OriginExportedSliceElem, Depth: ExportedDepth1, Root: "itemsB", AssignPos: 20})
		rItemsA := NewOriginSet(OriginToken{Kind: OriginExportedSliceElem, Depth: ExportedDepth1, Root: "itemsA", AssignPos: 20})
		if rEmpty.Union(rItemsB) != rItemsB.Union(rEmpty) {
			t.Fatal("non-empty vs empty Root tie-break not commutative")
		}
		if tok, _ := rEmpty.Union(rItemsB).TokenFor(OriginExportedSliceElem); tok.Root != "itemsB" {
			t.Fatalf("expected non-empty Root to beat empty Root, got %q", tok.Root)
		}
		if rItemsB.Union(rItemsA) != rItemsA.Union(rItemsB) {
			t.Fatal("lexicographic Root tie-break not commutative")
		}
		if tok, _ := rItemsB.Union(rItemsA).TokenFor(OriginExportedSliceElem); tok.Root != "itemsA" {
			t.Fatalf("expected lexicographically smaller Root 'itemsA', got %q", tok.Root)
		}
		lhs := rEmpty.Union(rItemsB).Union(rItemsA)
		rhs := rEmpty.Union(rItemsB.Union(rItemsA))
		if lhs != rhs {
			t.Fatal("exportedRoots tie-breaking is not associative")
		}

		// Stripping exported-boundary bits zeroes exportedRoots so result == OriginSet{}.
		allFourRoots := NewOriginSet(
			OriginToken{Kind: OriginExportedParamField, Depth: ExportedDepth1, Root: "req", AssignPos: 1},
			OriginToken{Kind: OriginExportedSliceElem, Depth: ExportedDepth1, Root: "xs", AssignPos: 2},
			OriginToken{Kind: OriginExportedArrayElem, Depth: ExportedDepth1, Root: "arr", AssignPos: 3},
			OriginToken{Kind: OriginExportedFieldElem, Depth: ExportedDepth1, Root: "box", AssignPos: 4},
		)
		if stripped := allFourRoots.withoutMask(exportedBoundaryOriginMask); stripped != (OriginSet{}) {
			t.Fatalf("withoutMask did not zero exportedRoots cleanly: %+v", stripped)
		}
	})

	t.Run("semilattice laws and canonical removal", func(t *testing.T) {
		var empty OriginSet
		s1 := OriginSetOf(OriginExportedParam, ExportedDepth0, 10)
		s2 := OriginSetOf(OriginExportedParam, ExportedDepth1, 5)
		s3 := OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, token.NoPos)

		if JoinOriginSets(empty, s1) != s1 || JoinOriginSets(s1, empty) != s1 {
			t.Error("empty OriginSet is not join identity")
		}
		if JoinOriginSets(s1, s1) != s1 {
			t.Error("JoinOriginSets is not idempotent")
		}
		lhs := JoinOriginSets(JoinOriginSets(s1, s2), s3)
		rhs := JoinOriginSets(s1, JoinOriginSets(s2, s3))
		if lhs != rhs {
			t.Errorf("JoinOriginSets is not associative: %+v vs %+v", lhs, rhs)
		}

		// Stripping all present bits zeroes depths/pos so result == empty.
		stripped := s3.withoutMask(literalOrZeroLocalNilMask)
		if stripped != empty || !stripped.IsEmpty() {
			t.Errorf("stripped set not canonically equal to zero OriginSet: %+v", stripped)
		}
		// Stripping absent mask is a no-op.
		if s1.withoutMask(literalOrZeroLocalNilMask) != s1 {
			t.Error("withoutMask modified set without matching bits")
		}
	})
}

func TestShouldReportInMode(t *testing.T) {
	empty := OriginSet{}
	exported := OriginSetOf(OriginExportedParam, ExportedDepth0, 10)
	exportedField := OriginSetOf(OriginExportedParamField, ExportedDepth1, 12)
	receiver := OriginSetOf(OriginReceiver, ExportedDepthInf, 14)
	receiverField := OriginSetOf(OriginReceiverField, ExportedDepthInf, 16)
	unexported := OriginSetOf(OriginUnexportedParam, ExportedDepthInf, 18)
	callRes := OriginSetOf(OriginCallResult, ExportedDepthInf, 20)
	defElem := OriginSetOf(OriginDefaultElement, ExportedDepthInf, 0)

	tests := []struct {
		name          string
		strict        bool
		nonNil        bool
		trustedExempt bool
		localNilEv    bool
		unguarded     OriginSet
		want          bool
	}{
		// Proven/active-mode non-nil never reports in either mode.
		{name: "nonNil in default with localNilEv", strict: false, nonNil: true, localNilEv: true, unguarded: exported, want: false},
		{name: "nonNil in strict with localNilEv", strict: true, nonNil: true, localNilEv: true, unguarded: exported, want: false},

		// POL-01: exported boundary origins report in both modes (unless trustedExempt without localNilEv).
		{name: "POL-01 exported param default", strict: false, unguarded: exported, want: true},
		{name: "POL-01 exported param strict", strict: true, unguarded: exported, want: true},
		{name: "POL-01 exported depth-1 field default", strict: false, unguarded: exportedField, want: true},

		// POL-02 / POL-03: default-trusted origins (receivers, unexported, call result, default element).
		{name: "POL-02 method receiver default trusted", strict: false, unguarded: receiver, want: false},
		{name: "POL-02 method receiver strict reported", strict: true, unguarded: receiver, want: true},
		{name: "POL-02 receiver field default trusted", strict: false, unguarded: receiverField, want: false},
		{name: "POL-02 receiver field strict reported", strict: true, unguarded: receiverField, want: true},
		{name: "POL-02 unexported param default trusted", strict: false, unguarded: unexported, want: false},
		{name: "POL-02 unexported param strict reported", strict: true, unguarded: unexported, want: true},
		{name: "POL-03 call result default trusted", strict: false, unguarded: callRes, want: false},
		{name: "POL-03 call result strict reported", strict: true, unguarded: callRes, want: true},
		{name: "POL-03 default element sentinel default trusted", strict: false, unguarded: defElem, want: false},
		{name: "POL-03 default element sentinel strict reported", strict: true, unguarded: defElem, want: true},

		// POL-04: universal local nil-evidence reports in both modes regardless of origin.
		{name: "POL-04 localNilEv on unexported in default", strict: false, localNilEv: true, unguarded: unexported, want: true},
		{name: "POL-04 check-injected localNilEv on empty set default", strict: false, localNilEv: true, unguarded: empty, want: true},

		// POL-05 & POL-06: trusted-types exempts both modes ONLY when !localNilEv; localNilEv ALWAYS overrides!
		{name: "POL-06 trusted-types exported param default exempt", strict: false, trustedExempt: true, unguarded: exported, want: false},
		{name: "POL-06 trusted-types exported param strict exempt", strict: true, trustedExempt: true, unguarded: exported, want: false},
		{name: "POL-05 var r *http.Request localNilEv overrides trustedExempt default", strict: false, trustedExempt: true, localNilEv: true, unguarded: empty, want: true},
		{name: "POL-05 var r *http.Request localNilEv overrides trustedExempt strict", strict: true, trustedExempt: true, localNilEv: true, unguarded: exported, want: true},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got := ShouldReportInMode(tc.strict, tc.nonNil, tc.trustedExempt, tc.localNilEv, tc.unguarded)
			if got != tc.want {
				t.Errorf("ShouldReportInMode(strict=%v, nonNil=%v, trusted=%v, nilEv=%v) = %v, want %v",
					tc.strict, tc.nonNil, tc.trustedExempt, tc.localNilEv, got, tc.want)
			}
		})
	}
}

func TestTrustedTypeMatcher(t *testing.T) {
	src := `package testpkg

import (
	"net/http"
	"net/url"
	"testing"
)

type CustomCtx struct {
	User string
}

type CustomPtr *CustomCtx
type ReqPtrAlias = *http.Request
type ReqStructAlias = http.Request
type DefinedReq http.Request

type PtrEmbedReq struct {
	*http.Request
}

type ValEmbedReq struct {
	http.Request
}

type FakeURLHolder struct {
	URL *url.URL
}

type GenericTrusted[T any] struct {
	Val T
}

var (
	vHTTPReq       *http.Request
	vHTTPReqVal    http.Request
	vHTTPReqPP     **http.Request
	vReqPtrAlias   ReqPtrAlias
	vReqStructPtr  *ReqStructAlias
	vDefinedReqPtr *DefinedReq
	vTestingT      *testing.T
	vTestingB      *testing.B
	vTestingF      *testing.F
	vTestingM      *testing.M
	vTestingPB     *testing.PB
	vTestingTB     testing.TB
	vURL           *url.URL
	vCustomCtx     *CustomCtx
	vCustomPtr     CustomPtr
	vGeneric       *GenericTrusted[int]
	vIntPtr        *int
	vErr           error
)

func checkSelections[P ~*http.Request](r *http.Request, rVal http.Request, pe *PtrEmbedReq, ve *ValEmbedReq, fk *FakeURLHolder, tp P) {
	_ = r.URL
	_ = r.Header
	_ = r.Clone
	_ = rVal.URL
	_ = pe.URL
	_ = ve.URL
	_ = fk.URL
	_ = tp
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "trusted.go", src, 0)
	if err != nil {
		t.Fatalf("ParseFile failed: %v", err)
	}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	conf := types.Config{Importer: importer.Default()}
	pkg, err := conf.Check("example.com/project/testpkg", fset, []*ast.File{file}, info)
	if err != nil {
		t.Fatalf("types.Check failed: %v", err)
	}

	lookupVarType := func(name string) types.Type {
		t.Helper()
		obj := pkg.Scope().Lookup(name)
		if obj == nil {
			t.Fatalf("missing var %q", name)
		}
		return obj.Type()
	}

	var typeParamType types.Type
	selections := make(map[string]*types.Selection)
	ast.Inspect(file, func(n ast.Node) bool {
		switch node := n.(type) {
		case *ast.FuncDecl:
			if node.Name.Name == "checkSelections" {
				fnObj := info.Defs[node.Name].(*types.Func)
				sig := fnObj.Type().(*types.Signature)
				typeParamType = sig.TypeParams().At(0)
			}
		case *ast.SelectorExpr:
			if sel := info.Selections[node]; sel != nil {
				if id, ok := node.X.(*ast.Ident); ok {
					selections[id.Name+"."+node.Sel.Name] = sel
				}
			}
		}
		return true
	})

	matcher := NewTrustedTypeMatcher([]string{
		"",
		"   ",
		"invalidNoDot",
		".LeadingDot",
		"TrailingDot.",
		"vendor/.EmptyAfterVendor",
		"bad pkg.Space",
		"example.com/bad.123",
		"example.com/bad._",
		"example.com/project/testpkg.CustomCtx",
		" *example.com/project/testpkg.CustomPtr , app/vendor/example.com/project/testpkg.GenericTrusted ",
	})

	nilMatcher := nilRecv[TrustedTypeMatcher]()

	typeTests := []struct {
		name        string
		typ         types.Type
		wantCustom  bool
		wantDefault bool
	}{
		{name: "nil type", typ: nil, wantCustom: false, wantDefault: false},
		{name: "type parameter ~*http.Request", typ: typeParamType, wantCustom: false, wantDefault: false},
		{name: "builtin *http.Request", typ: lookupVarType("vHTTPReq"), wantCustom: true, wantDefault: true},
		{name: "value http.Request not trusted", typ: lookupVarType("vHTTPReqVal"), wantCustom: false, wantDefault: false},
		{name: "double pointer **http.Request not trusted", typ: lookupVarType("vHTTPReqPP"), wantCustom: false, wantDefault: false},
		{name: "alias ReqPtrAlias = *http.Request", typ: lookupVarType("vReqPtrAlias"), wantCustom: true, wantDefault: true},
		{name: "pointer to alias *ReqStructAlias", typ: lookupVarType("vReqStructPtr"), wantCustom: true, wantDefault: true},
		{name: "defined struct *DefinedReq not trusted", typ: lookupVarType("vDefinedReqPtr"), wantCustom: false, wantDefault: false},
		{name: "builtin *testing.T", typ: lookupVarType("vTestingT"), wantCustom: true, wantDefault: true},
		{name: "builtin *testing.B", typ: lookupVarType("vTestingB"), wantCustom: true, wantDefault: true},
		{name: "builtin *testing.F", typ: lookupVarType("vTestingF"), wantCustom: true, wantDefault: true},
		{name: "builtin *testing.M", typ: lookupVarType("vTestingM"), wantCustom: true, wantDefault: true},
		{name: "builtin *testing.PB", typ: lookupVarType("vTestingPB"), wantCustom: true, wantDefault: true},
		{name: "interface testing.TB not pointer", typ: lookupVarType("vTestingTB"), wantCustom: false, wantDefault: false},
		{name: "*url.URL not globally trusted", typ: lookupVarType("vURL"), wantCustom: false, wantDefault: false},
		{name: "custom pkg/path.Type without star", typ: lookupVarType("vCustomCtx"), wantCustom: true, wantDefault: false},
		{name: "custom defined pointer type *pkg.CustomPtr", typ: lookupVarType("vCustomPtr"), wantCustom: true, wantDefault: false},
		{name: "custom vendored generic *GenericTrusted[int]", typ: lookupVarType("vGeneric"), wantCustom: true, wantDefault: false},
		{name: "basic *int", typ: lookupVarType("vIntPtr"), wantCustom: false, wantDefault: false},
		{name: "non-pointer basic int", typ: types.Typ[types.Int], wantCustom: false, wantDefault: false},
		{name: "universe error named type (nil pkg)", typ: lookupVarType("vErr"), wantCustom: false, wantDefault: false},
		{name: "pointer to universe error (*error)", typ: types.NewPointer(lookupVarType("vErr")), wantCustom: false, wantDefault: false},
	}

	emptyMatcher := NewTrustedTypeMatcher(nil)
	for _, tc := range typeTests {
		t.Run(tc.name, func(t *testing.T) {
			if got := matcher.IsTrustedType(tc.typ); got != tc.wantCustom {
				t.Errorf("matcher.IsTrustedType(%v) = %v, want %v", tc.typ, got, tc.wantCustom)
			}
			if got := emptyMatcher.IsTrustedType(tc.typ); got != tc.wantDefault {
				t.Errorf("emptyMatcher.IsTrustedType(%v) = %v, want %v", tc.typ, got, tc.wantDefault)
			}
			if got := nilMatcher.IsTrustedType(tc.typ); got != tc.wantDefault {
				t.Errorf("nilMatcher.IsTrustedType(%v) = %v, want %v", tc.typ, got, tc.wantDefault)
			}
		})
	}

	fieldTests := []struct {
		key  string
		want bool
	}{
		{key: "r.URL", want: true},
		{key: "pe.URL", want: true},
		{key: "rVal.URL", want: false},
		{key: "ve.URL", want: false},
		{key: "fk.URL", want: false},
		{key: "r.Header", want: false},
		{key: "r.Clone", want: false},
	}
	for _, tc := range fieldTests {
		t.Run("field_"+tc.key, func(t *testing.T) {
			sel := selections[tc.key]
			if sel == nil {
				t.Fatalf("missing selection %q", tc.key)
			}
			if got := matcher.IsTrustedField(sel); got != tc.want {
				t.Errorf("IsTrustedField(%s) = %v, want %v", tc.key, got, tc.want)
			}
			if got := nilMatcher.IsTrustedField(sel); got != tc.want {
				t.Errorf("nilMatcher.IsTrustedField(%s) = %v, want %v", tc.key, got, tc.want)
			}
		})
	}

	t.Run("nil selection and stepSelectionOwner guard rails", func(t *testing.T) {
		if matcher.IsTrustedField(nil) {
			t.Error("IsTrustedField(nil) = true, want false")
		}
		// Fake net/http.Request with wrong URL field type (*int instead of *net/url.URL).
		fakeHTTP := types.NewPackage("net/http", "http")
		badURLField := types.NewField(token.NoPos, fakeHTTP, "URL", types.NewPointer(types.Typ[types.Int]), false)
		fakeReqStruct := types.NewStruct([]*types.Var{badURLField}, nil)
		fakeReqObj := types.NewTypeName(token.NoPos, fakeHTTP, "Request", nil)
		fakeReqNamed := types.NewNamed(fakeReqObj, fakeReqStruct, nil)
		fakeHTTP.Scope().Insert(fakeReqObj)
		fakeHTTP.MarkComplete()
		fakeSelObj, _, _ := types.LookupFieldOrMethod(types.NewPointer(fakeReqNamed), false, fakeHTTP, "URL")
		if fakeSelObj == nil {
			t.Fatal("failed to construct synthetic fake Request.URL")
		}
		// Also exercise stepSelectionOwner guard paths directly.
		if stepSelectionOwner(nil, []int{0}) != nil {
			t.Error("stepSelectionOwner(nil) should return nil")
		}
		if stepSelectionOwner(types.Typ[types.Int], []int{0}) != nil {
			t.Error("stepSelectionOwner on non-struct should return nil")
		}
		if stepSelectionOwner(fakeReqNamed, []int{99}) != nil {
			t.Error("stepSelectionOwner out-of-range index should return nil")
		}
		if isPointerToNamedType(nil, "net/http", "Request") {
			t.Error("isPointerToNamedType(nil) should return false")
		}
		if isPointerToNamedType(types.NewPointer(types.Typ[types.Int]), "net/http", "Request") {
			t.Error("isPointerToNamedType(*int) should return false")
		}

		// Verify real LookupFieldOrMethod selection on synthetic bad-type Request.URL is rejected.
		fakeSrc := `package p
type S struct { X int }
`
		f2, err := parser.ParseFile(fset, "fake.go", fakeSrc, 0)
		if err != nil {
			t.Fatal(err)
		}
		_ = f2
		// Type-check a tiny snippet importing our synthetic fakeHTTP to obtain a real *types.Selection.
		useSrc := `package u
import "net/http"
func f(r *http.Request) { _ = r.URL }
`
		uf, err := parser.ParseFile(fset, "use.go", useSrc, 0)
		if err != nil {
			t.Fatal(err)
		}
		uInfo := &types.Info{Selections: make(map[*ast.SelectorExpr]*types.Selection)}
		uConf := types.Config{Importer: policyPkgImporter{"net/http": fakeHTTP}}
		if _, err := uConf.Check("u", fset, []*ast.File{uf}, uInfo); err != nil {
			t.Fatalf("synthetic check failed: %v", err)
		}
		for _, sel := range uInfo.Selections {
			if matcher.IsTrustedField(sel) {
				t.Error("expected fake (*net/http.Request).URL of type *int to be rejected")
			}
		}
	})
}

type policyPkgImporter map[string]*types.Package

func (m policyPkgImporter) Import(path string) (*types.Package, error) {
	if pkg, ok := m[path]; ok {
		return pkg, nil
	}
	return importer.Default().Import(path)
}

func TestIsBuiltinNonNilConstructor(t *testing.T) {
	awsV1 := types.NewPackage("github.com/aws/aws-sdk-go/aws", "aws")
	awsV2 := types.NewPackage("github.com/aws/aws-sdk-go-v2/aws", "aws")
	awsV2Vendor := types.NewPackage("example.com/mod/vendor/github.com/aws/aws-sdk-go-v2/aws", "aws")
	k8sPtr := types.NewPackage("k8s.io/utils/ptr", "ptr")
	k8sVendor := types.NewPackage("corp.internal/vendor/k8s.io/utils/ptr", "ptr")
	otherPkg := types.NewPackage("example.com/other/aws", "aws")

	mkFunc := func(pkg *types.Package, name string, recv *types.Var) *types.Func {
		res := types.NewTuple(types.NewVar(token.NoPos, pkg, "", types.NewPointer(types.Typ[types.String])))
		sig := types.NewSignatureType(recv, nil, nil, nil, res, false)
		return types.NewFunc(token.NoPos, pkg, name, sig)
	}

	// Generic instantiated k8s.io/utils/ptr.To[int].
	tpObj := types.NewTypeName(token.NoPos, k8sPtr, "T", nil)
	tp := types.NewTypeParam(tpObj, types.Universe.Lookup("any").Type())
	genParams := types.NewTuple(types.NewVar(token.NoPos, k8sPtr, "v", tp))
	genRes := types.NewTuple(types.NewVar(token.NoPos, k8sPtr, "", types.NewPointer(tp)))
	genSig := types.NewSignatureType(nil, nil, []*types.TypeParam{tp}, genParams, genRes, false)
	genPtrTo := types.NewFunc(token.NoPos, k8sPtr, "To", genSig)
	k8sPtr.Scope().Insert(genPtrTo)
	k8sPtr.MarkComplete()

	instSrc := `package caller
import "k8s.io/utils/ptr"
func use() *int { return ptr.To(42) }
`
	fset := token.NewFileSet()
	instFile, err := parser.ParseFile(fset, "caller.go", instSrc, 0)
	if err != nil {
		t.Fatal(err)
	}
	instInfo := &types.Info{Uses: make(map[*ast.Ident]types.Object)}
	instConf := types.Config{Importer: policyPkgImporter{"k8s.io/utils/ptr": k8sPtr}}
	if _, err := instConf.Check("caller", fset, []*ast.File{instFile}, instInfo); err != nil {
		t.Fatalf("instantiated ptr.To typecheck failed: %v", err)
	}
	var instantiatedTo *types.Func
	for id, obj := range instInfo.Uses {
		if id.Name == "To" {
			instantiatedTo = obj.(*types.Func)
		}
	}
	if instantiatedTo == nil {
		t.Fatal("failed to resolve instantiated ptr.To")
	}

	awsAllowed := []string{"String", "Int32", "Int64", "Bool", "Float32", "Float64", "Time"}
	for _, pkg := range []*types.Package{awsV1, awsV2, awsV2Vendor} {
		for _, fnName := range awsAllowed {
			fn := mkFunc(pkg, fnName, nil)
			if !IsBuiltinNonNilConstructor(fn) {
				t.Errorf("expected %s.%s to be recognized as built-in non-nil constructor", pkg.Path(), fnName)
			}
		}
	}

	recvVar := types.NewVar(token.NoPos, awsV2, "r", types.Typ[types.Int])
	negatives := []struct {
		name string
		fn   *types.Func
	}{
		{name: "nil func", fn: nil},
		{name: "nil pkg func", fn: mkFunc(nil, "String", nil)},
		{name: "method named String in aws", fn: mkFunc(awsV2, "String", recvVar)},
		{name: "method named To in k8s ptr", fn: mkFunc(k8sPtr, "To", recvVar)},
		{name: "k8s ptr.Deref MUST NOT match", fn: mkFunc(k8sPtr, "Deref", nil)},
		{name: "k8s ptr.Equal MUST NOT match", fn: mkFunc(k8sPtr, "Equal", nil)},
		{name: "aws.ToString MUST NOT match", fn: mkFunc(awsV2, "ToString", nil)},
		{name: "aws.StringValue MUST NOT match", fn: mkFunc(awsV1, "StringValue", nil)},
		{name: "non-table aws.Int MUST NOT match", fn: mkFunc(awsV2, "Int", nil)},
		{name: "other package aws.String MUST NOT match", fn: mkFunc(otherPkg, "String", nil)},
	}
	for _, tc := range negatives {
		t.Run(tc.name, func(t *testing.T) {
			if IsBuiltinNonNilConstructor(tc.fn) {
				t.Errorf("IsBuiltinNonNilConstructor(%s) = true, want false", tc.name)
			}
		})
	}

	for _, posFn := range []*types.Func{
		genPtrTo,
		instantiatedTo,
		mkFunc(k8sVendor, "To", nil),
	} {
		if !IsBuiltinNonNilConstructor(posFn) {
			t.Errorf("expected %v to be recognized as built-in non-nil constructor", posFn)
		}
	}
}
