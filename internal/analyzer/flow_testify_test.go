package analyzer

import (
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"
)

func TestTestifyTrueFalseEdgeCases(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
type Assertions struct{}
func True(_ TestingT, _ bool, _ ...any)             {}
func Truef(_ TestingT, _ bool, _ string, _ ...any)  {}
func False(_ TestingT, _ bool, _ ...any)            {}
func Falsef(_ TestingT, _ bool, _ string, _ ...any) {}
func (*Assertions) True(_ bool, _ ...any)           {}
func (*Assertions) False(_ bool, _ ...any)          {}
`,
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
type Assertions struct{}
func True(_ TestingT, _ bool, _ ...any) bool             { return true }
func False(_ TestingT, _ bool, _ ...any) bool            { return true }
func (*Assertions) True(_ bool, _ ...any) bool           { return true }
func (*Assertions) False(_ bool, _ ...any) bool          { return true }
`,
		"tfedge/tfedge.go": `package tfedge

import (
	"errors"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type S struct{ X int }
type MyErr struct{ Msg string }

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func resetInt(p **S) int {
	if p != nil {
		*p = nil
	}
	return 0
}

func requireTrueFormatArgUnguarded(t *testing.T, p *S) {
	require.True(t, p != nil, p.X) // want "pointer \"p\" has a nil check that may not cover this use"
	_ = p.X
}

func requireTruePostArgKills(t *testing.T, p *S) {
	require.True(t, p != nil, resetInt(&p))
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
}

func assertTruePostArgKills(t *testing.T, p *S) {
	if assert.True(t, p != nil, resetInt(&p)) {
		_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	}
}

func requireTrueErrorsAsGuarded(t *testing.T, err error) {
	var target *MyErr
	require.True(t, errors.As(err, &target))
	_ = target.Msg
}

func requireTrueCompoundShortCircuitSafe(t *testing.T, p *S) {
	require.True(t, p != nil && p.X > 0)
	_ = p.X
}

func assertFalseEarlyReturnSafe(t *testing.T, p *S) {
	if !assert.False(t, p == nil) {
		return
	}
	_ = p.X
}
`,
	}
	dir := writeTestFiles(t, files)
	results := analysistest.Run(t, dir, NewAnalyzer(DefaultConfig()), "tfedge")
	if len(results) != 1 {
		t.Fatalf("got %d results, want 1", len(results))
	}
	diags := results[0].Diagnostics
	if len(diags) != 3 {
		t.Fatalf("got %d diagnostics (%+v), want 3", len(diags), diags)
	}
	for i, d := range diags {
		if d.Category != CategoryIncompleteGuard {
			t.Errorf("diag[%d] %q category = %q, want %q", i, d.Message, d.Category, CategoryIncompleteGuard)
		}
	}
}

func TestAssignedTestifyAssertLoopMasking(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/assert/assert.go": `package assert
type TestingT interface{ Errorf(string, ...any) }
func NotNil(_ TestingT, _ any, _ ...any) bool { return true }
func Nil(_ TestingT, _ any, _ ...any) bool    { return false }
`,
		"assertloop/assertloop.go": `package assertloop

import (
	"testing"

	"github.com/stretchr/testify/assert"
)

type S struct {
	X    int
	Next *S
}

func next() *S { return &S{} }

func assignedAssertNotNilInLoopIsNG001(t *testing.T, p *S) {
	for {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
		p = next()
		ok := assert.NotNil(t, p)
		if !ok {
			return
		}
	}
}

func assignedAssertNilInLoopIsNG001(t *testing.T, p *S) {
	for {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
		p = next()
		isNil := assert.Nil(t, p)
		if isNil {
			return
		}
	}
}

func valueSpecAssertInLoopIsNG001(t *testing.T, p *S) {
	for {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
		p = next()
		var ok = assert.NotNil(t, p)
		if !ok {
			return
		}
	}
}

func logicalAssertInLoopIsNG001(t *testing.T, q *S, flag bool) {
	for {
		_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
		q = next()
		ok := flag && assert.NotNil(t, q)
		if !ok {
			return
		}
	}
}

func assignedAssertNotNilPostUseSameValueIsNG004(t *testing.T, p *S) {
	_ = p.X // want "pointer \"p\" has a nil check that may not cover this use"
	ok := assert.NotNil(t, p)
	if !ok {
		return
	}
}

func bareAssertNotNilPostUseRemainsNG001(t *testing.T, p *S) {
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	assert.NotNil(t, p)
}
`,
	}
	runFlowPackageBothModes(t, files, "assertloop")
}

func TestTestifyPostArgRecheckRespectsPhase1aInfeasibility(t *testing.T) {
	files := map[string]string{
		"github.com/stretchr/testify/require/require.go": `package require
type TestingT interface{ FailNow() }
func True(_ TestingT, _ bool, _ ...any) {}
`,
		"tfphase1a/tfphase1a.go": `package tfphase1a

import (
	"testing"

	"github.com/stretchr/testify/require"
)

type S struct{ X int }

func resetInt(p **S) int {
	if p != nil {
		*p = nil
	}
	return 0
}

func deadSiblingNilCheckIgnoredOnPostArgRecheck(t *testing.T, cond bool) {
	p := &S{}
	if cond {
		require.True(t, p.X > 0, resetInt(&p)) // want "pointer \"p\" is used in this function but never nil-checked"
	} else if false {
		if p == nil {
			return
		}
	}
}

func liveSiblingNilCheckStillNG004OnPostArgRecheck(t *testing.T, cond, cond2 bool) {
	q := &S{}
	if cond {
		require.True(t, q.X > 0, resetInt(&q)) // want "pointer \"q\" has a nil check that may not cover this use"
	} else if cond2 {
		if q == nil {
			return
		}
	}
}
`,
	}
	runFlowPackageBothModes(t, files, "tfphase1a")
}
