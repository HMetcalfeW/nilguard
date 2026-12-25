package bugs

type S struct {
	X int
}

type SPtr = *S
type NamedSPtr *S

// typeExprNotFlagged verifies that pointer type expressions like *SPtr are not
// mistaken for pointer value dereferences.
func typeExprNotFlagged() {
	var pp *SPtr
	var np *NamedSPtr
	_ = (*SPtr)(nil)
	_ = new(*SPtr)
	_ = pp
	_ = np
}

// aliasVarUnchecked verifies that a variable whose type is a pointer alias is
// still flagged when dereferenced without a nil check.
func aliasVarUnchecked(p SPtr) {
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

// namedPtrUnchecked verifies that a defined pointer type variable dereferenced
// without a nil check is flagged.
func namedPtrUnchecked(p NamedSPtr) {
	_ = *p // want "pointer \"p\" is used in this function but never nil-checked"
}

// namedPtrGuarded verifies that a defined pointer type variable dereferenced
// after a nil check is accepted.
func namedPtrGuarded(p NamedSPtr) {
	if p != nil {
		_ = *p
	}
}

// shadowedNilNeq verifies that comparing against a shadowed local variable
// named "nil" is not treated as a real nil check.
func shadowedNilNeq(p *S) {
	nil := &S{}
	if p != nil {
		_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	}
}

// shadowedNilEql verifies that an early-exit check against a shadowed "nil"
// does not count as a real nil check.
func shadowedNilEql(p *S) {
	nil := &S{}
	if nil == p {
		return
	}
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

// parenNilChecks verifies that parenthesized operands on either side of == / !=
// with unshadowed nil are recognized as qualifying nil checks.
func parenNilChecks(p, q *S) {
	if (p) != (nil) {
		_ = p.X
	}
	if (nil) == (q) {
		return
	}
	_ = q.X
}

// multiOrder exercises deterministic diagnostic ordering when a single function
// has many unchecked pointers.
func multiOrder(a, b, c, d, e, f *S) {
	_ = a.X // want "pointer \"a\" is used in this function but never nil-checked"
	_ = b.X // want "pointer \"b\" is used in this function but never nil-checked"
	_ = c.X // want "pointer \"c\" is used in this function but never nil-checked"
	_ = d.X // want "pointer \"d\" is used in this function but never nil-checked"
	_ = e.X // want "pointer \"e\" is used in this function but never nil-checked"
	_ = f.X // want "pointer \"f\" is used in this function but never nil-checked"
}
