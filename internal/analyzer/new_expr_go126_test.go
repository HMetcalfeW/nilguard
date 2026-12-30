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
		_ = q.X // want "unguarded use of pointer \"q\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func newCallExprStruct(q *T) {
	p := new(getT())
	_ = p.X
	if p.P != nil {
		_ = q.X // want "unguarded use of pointer \"q\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
	}
}

func newCallExprStructFieldDeref() {
	p := new(getT())
	_ = p.P.X // want "unguarded use of path \"p\\.P\" \\(struct field\\): no nil check on \"p\\.P\" dominates this use; check for nil before dereferencing"
}

func newArrayLitNonNilElem(q *T) {
	a := new([1]*T{&T{}})
	_ = a[0].X
	for _, v := range a {
		if v != nil {
			_ = q.X // want "unguarded use of pointer \"q\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
		}
	}
}

func inlineRangeNewArrayLit(q *T) {
	for _, v := range new([1]*T{&T{}}) {
		_ = v.X
		if v != nil {
			_ = q.X // want "unguarded use of pointer \"q\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
		}
	}
}

func inlineRangeNewCallArr(q *T) {
	for _, v := range new(getArr()) {
		if v != nil {
			_ = q.X // want "unguarded use of pointer \"q\" \\(unexported parameter\\): no nil check dominates this use; check for nil before dereferencing"
		}
	}
}

func newStructLitOmittedFieldZero(q *T) {
	p := new(T{})
	if p.P != nil {
		_ = q.X // unreachable: omitted field P in T{} is zero-initialized (nil)
	}
	_ = p.P.X // want "unguarded use of path \"p\\.P\" \\(struct field\\): \"p\\.P\" is nil on this branch \\(checked at line 62\\); return an error, initialize \"p\\.P\", or handle the nil case before dereferencing"
}

func classicNewTypeZero(q *T) {
	p := new(T)
	_ = p.X
	if p.P != nil {
		_ = q.X // unreachable: classic new(T) zero-initializes P to nil
	}
	_ = p.P.X // want "unguarded use of path \"p\\.P\" \\(struct field\\): \"p\\.P\" is nil on this branch \\(checked at line 71\\); return an error, initialize \"p\\.P\", or handle the nil case before dereferencing"
}
`,
	}
	runFlowPackageBothModes(t, files, "newexpr")
}
