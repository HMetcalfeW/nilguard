//go:build go1.26

package analyzer

import (
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"
)

func TestErrorsAsTypeStdlib(t *testing.T) {
	src := `package astype

import "errors"

type MyErr struct {
	Msg string
}

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func guarded(err error) {
	if e, ok := errors.AsType[*MyErr](err); ok {
		_ = e.Msg
	}
}

func edgeReassign(err error) {
	e, ok := errors.AsType[*MyErr](err)
	if !ok {
		e = &MyErr{Msg: "default"}
	}
	_ = e.Msg
}

func unguardedBlankOk(err error) {
	e, _ := errors.AsType[*MyErr](err)
	_ = e.Msg // want "pointer \"e\" is used in this function but never nil-checked"
}

func falseBranch(err error) {
	if e, ok := errors.AsType[*MyErr](err); !ok {
		_ = e.Msg // want "pointer \"e\" is used in this function but never nil-checked"
	}
}

func shortCircuitOk(err error) bool {
	if e, ok := errors.AsType[*MyErr](err); ok && e.Msg != "" {
		return true
	}
	return false
}

func shortCircuitNotOk(err error) bool {
	if e, ok := errors.AsType[*MyErr](err); !ok && e.Msg != "" { // want "pointer \"e\" is used in this function but never nil-checked"
		return true
	}
	return false
}
`
	for _, strict := range []bool{false, true} {
		name := "default"
		if strict {
			name = "strict"
		}
		t.Run(name, func(t *testing.T) {
			dir := writeTestFiles(t, map[string]string{"astype/astype.go": src})
			a := NewAnalyzer(Config{Strict: strict})
			results := analysistest.Run(t, dir, a, "astype")
			if len(results) != 1 || len(results[0].Diagnostics) != 3 {
				t.Fatalf("strict=%v: unexpected diagnostics: %+v", strict, results)
			}
			for _, d := range results[0].Diagnostics {
				if got := d.Category; got != CategoryUnguardedPointer {
					t.Errorf("strict=%v: category = %q, want %q", strict, got, CategoryUnguardedPointer)
				}
			}
		})
	}
}
