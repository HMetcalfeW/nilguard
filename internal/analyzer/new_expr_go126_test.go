//go:build go1.26

package analyzer

import "testing"

// TestNewExprGo126 verifies that Go 1.26+ new(expr) value expressions do not
// receive zero-value / knownNil facts (unlike classic new(Type)), preventing
// false dead-code pruning of reachable nil checks and missed dereferences.
func TestNewExprGo126(t *testing.T) {
	files := map[string]string{
		"newexpr/newexpr.go": `package newexpr

type T struct {
	X int
	P *T
}

func getT() T        { return T{P: &T{}} }
func getArr() [1]*T  { return [1]*T{&T{}} }

func newStructLitNonNilField(q *T) {
	p := new(T{P: &T{}})
	_ = p.X
	_ = p.P.X
	if p.P != nil {
		_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
	}
}

func newCallExprStruct(q *T) {
	p := new(getT())
	_ = p.X
	if p.P != nil {
		_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
	}
}

func newCallExprStructFieldDeref() {
	p := new(getT())
	_ = p.P.X // want "path \"p.P\" is used in this function but never nil-checked"
}

func newArrayLitNonNilElem(q *T) {
	a := new([1]*T{&T{}})
	_ = a[0].X
	for _, v := range a {
		if v != nil {
			_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
		}
	}
}

func inlineRangeNewArrayLit(q *T) {
	for _, v := range new([1]*T{&T{}}) {
		_ = v.X
		if v != nil {
			_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
		}
	}
}

func inlineRangeNewCallArr(q *T) {
	for _, v := range new(getArr()) {
		if v != nil {
			_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
		}
	}
}

func newStructLitOmittedFieldZero(q *T) {
	p := new(T{})
	if p.P != nil {
		_ = q.X // unreachable: omitted field P in T{} is zero-initialized (nil)
	}
	_ = p.P.X // want "path \"p.P\" has a nil check that may not cover this use"
}

func classicNewTypeZero(q *T) {
	p := new(T)
	_ = p.X
	if p.P != nil {
		_ = q.X // unreachable: classic new(T) zero-initializes P to nil
	}
	_ = p.P.X // want "path \"p.P\" has a nil check that may not cover this use"
}
`,
	}
	runFlowPackageBothModes(t, files, "newexpr")
}
