package flow1strict

import "errors"

type S struct {
	X      int
	Active bool
}

type MyErr struct {
	Msg string
}

func (e *MyErr) Error() string {
	if e == nil {
		return ""
	}
	return e.Msg
}

func open() (*S, error) { return &S{}, nil }

// (T, error) after err == nil is trusted in BOTH default and -strict modes.
func errReturnStillTrustedInStrict() {
	res, err := open()
	if err != nil {
		return
	}
	_ = res.X
}

// errors.As(err, &target) on true branch is trusted in BOTH default and -strict modes.
func errorsAsStillTrustedInStrict(err error) {
	var target *MyErr
	if errors.As(err, &target) {
		_ = target.Msg
	}
}

// Comma-ok map lookup is NOT trusted in -strict mode.
func mapLookupFlaggedInStrict(m map[string]*S, k string) {
	p, ok := m[k]
	if ok {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

// Type assertion ok is NOT trusted in -strict mode (typed-nil safety).
func typeAssertFlaggedInStrict(x any) {
	v, ok := x.(*S)
	if ok {
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

// Single-type switch case *T is NOT trusted in -strict mode (typed-nil safety).
func typeSwitchFlaggedInStrict(x any) {
	switch v := x.(type) {
	case *S:
		_ = v.X // want "pointer \"v\" is used in this function but never nil-checked"
	}
}

// Explicit nil check inside type switch satisfies -strict mode.
func typeSwitchGuardedInStrict(x any) {
	switch v := x.(type) {
	case *S:
		if v != nil {
			_ = v.X
		}
	}
}

// Comma-ok short-circuit is NOT trusted in -strict mode.
func mapLookupShortCircuitFlaggedInStrict(m map[string]*S, k string) {
	if v, ok := m[k]; ok && v.Active { // want "pointer \"v\" is used in this function but never nil-checked"
		return
	}
}

// Comma-ok edge reassignment on !ok does NOT guard the ok path in -strict mode.
func mapLookupEdgeReassignFlaggedInStrict(m map[string]*S, k string) {
	p, ok := m[k]
	if !ok {
		p = &S{}
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

// Generic map comma-ok lookup is NOT trusted in -strict mode.
func Get[M ~map[K]*V, K comparable, V any](m M, k K) {
	if v, ok := m[k]; ok {
		_ = *v // want "pointer \"v\" is used in this function but never nil-checked"
	}
}
