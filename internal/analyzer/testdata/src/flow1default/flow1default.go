package flow1default

import (
	"testing"

	"github.com/stretchr/testify/require"
)

type S struct {
	X int
}

func (s *S) M() {}

type I interface{ Foo() }

func (s *S) Foo() {}

func logNil() {}

// typeAssertOk demonstrates that a two-value type assertion (v, ok := x.(*T))
// guards v on the ok branch in default mode.
func typeAssertOk(x I) {
	v, ok := x.(*S)
	if ok {
		_ = v.X
	}
}

// typeSwitchCase demonstrates that a single-type pointer switch case guards v
// in default mode.
func typeSwitchCase(x I) {
	switch v := x.(type) {
	case *S:
		_ = v.X
		v.M()
	}
}

func mapOkEdgeReassign(m map[string]*S, k string) {
	p, ok := m[k]
	if !ok {
		p = &S{}
	}
	_ = p.X
}

func mapOkExplicitBoolCompare(m map[string]*S, k string) {
	p, ok := m[k]
	if ok == false {
		return
	}
	_ = p.X
	q, ok2 := m[k]
	if ok2 == true {
		_ = q.X
	}
}

func typeAssertOkEdgeReassign(x any) {
	p, ok := x.(*S)
	if !ok {
		p = &S{}
	}
	_ = p.X
}

func doubleOkCheck(x any) {
	v, ok := x.(*S)
	if !ok {
		logNil()
	}
	if ok {
		_ = v.X
	}
}

func okShortCircuitAndRequireTrue(t *testing.T, m map[string]*S, k string) bool {
	p, ok := m[k]
	if ok && p.X > 0 {
		return true
	}
	q, ok2 := m[k]
	require.True(t, ok2)
	return !ok || q.X == 0
}

func Get[M ~map[K]*V, K comparable, V any](m M, k K) {
	if v, ok := m[k]; ok {
		_ = *v
	}
}

func fetchS(_ string) (*S, error) { return &S{}, nil }

func mapOkPolicyTrustedMergedWithResolvedErr(cache map[string]*S, k string) error {
	v, ok := cache[k]
	if !ok {
		var err error
		v, err = fetchS(k)
		if err != nil {
			return err
		}
	}
	_ = v.X
	return nil
}

func doWorkDefault() {}

func okLinkGuaranteedFirstIterLoopDiamondSafe(m map[string]*S, k string) {
	v1, ok1 := m[k]
	if v1 != nil {
		for i := 0; i < 3; i++ {
			doWorkDefault()
		}
	}
	if ok1 {
		_ = v1.X
	}

	v2, ok2 := m[k]
	if v2 != nil {
		for range 3 {
			doWorkDefault()
		}
	}
	if !ok2 {
		return
	}
	_ = v2.X

	func() {
		v3, ok3 := m[k]
		if v3 != nil {
			for i := 0; i < 3; i++ {
				doWorkDefault()
			}
		}
		if ok3 {
			_ = v3.X
		}
	}()
}
