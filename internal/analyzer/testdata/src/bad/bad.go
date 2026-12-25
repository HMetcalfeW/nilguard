package bad

// S is a sample struct used throughout the tests to model a pointer target.
type S struct {
	// X is a dummy field used for selector access in tests.
	X int
}

// M is a method on *S used to exercise method calls on pointer receivers.
func (s *S) M() {}

// noCheck demonstrates a simple violation: p is dereferenced via a selector
// in a function that never checks p for nil. This MUST produce a diagnostic.
func noCheck(p *S) {
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

// noCheckStar demonstrates a violation using a star dereference on *int.
func noCheckStar(p *int) {
	_ = *p // want "pointer \"p\" is used in this function but never nil-checked"
}

// nestedLiteralCheckOnly demonstrates that a check in a nested function
// literal does NOT satisfy uses in the outer function. The check inside
// the goroutine is intentionally ignored; the outer dereference must still
// produce a diagnostic.
func nestedLiteralCheckOnly(p *S) {
	go func() {
		if p != nil {
			_ = p.X
		}
	}()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

// checkAfterUse demonstrates that a nil check occurring after a dereference
// does not dominate the earlier use (NG004).
func checkAfterUse(p *S) {
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	if p != nil {
		_ = p.X
	}
}

// multiPointers demonstrates that checks are tracked per-pointer identifier.
// p is checked, q is not. The use of q MUST produce a diagnostic.
func multiPointers(p, q *S) {
	if p != nil {
		_ = p.X
	}

	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

// methodCall demonstrates a violation using a method call on a pointer receiver.
func methodCall(p *S) {
	p.M() // want "pointer \"p\" is used in this function but never nil-checked"
}

// pointerReceiverUnchecked demonstrates that a pointer receiver used
// without a nil-check still produces a diagnostic.
func (s *S) PointerReceiverUnchecked() int {
	return s.X // want "pointer \"s\" is used in this function but never nil-checked"
}

// multiReturnUnchecked demonstrates that a pointer from a multi-return
// function that is used without a nil-check produces a diagnostic.
func multiReturnUnchecked() {
	p, _ := getPointer()
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func getPointer() (*S, error) { return nil, nil }

// compoundOrNoExit demonstrates that `if p == nil || q == nil { ... }`
// without an early exit does NOT dominate uses after the if (NG004).
func compoundOrNoExit(p, q *S) {
	if p == nil || q == nil {
		_ = "handle it" // no early exit
	}
	_ = p.X // want "pointer \"p\" has a nil check that does not dominate this use"
	_ = q.X // want "pointer \"q\" has a nil check that does not dominate this use"
}

// structFieldUnchecked demonstrates that a pointer extracted from a struct
// field and used without a nil-check produces a diagnostic.
type Container struct {
	Ptr *S
}

func structFieldUnchecked(c Container) {
	p := c.Ptr
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}
