//nolint:nilguard
package nolintstrict

type S struct {
	X int
}

// fileLevelNotHonored verifies that a top-of-file //nolint:nilguard above
// package does not suppress diagnostics in functions.
func fileLevelNotHonored(p *S) {
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

// inlineVariants exercises accepted inline //nolint:nilguard forms.
func inlineVariants(a, b, c, d, e *S) {
	_ = a.X //nolint:nilguard // caller guarantees non-nil
	_ = b.X //NOLINT:NILGUARD
	_ = c.X //nolint:nilguard//no space before reason
	_ = d.X // nolint:foo,nilguard,bar // reason
	_ = e.X //nolint:errcheck, nilguard // spaces after comma
}

// inlineSamePointerDoesNotHideLaterUse verifies that suppressing the first use
// of a pointer does not hide subsequent unannotated uses of the same pointer.
func inlineSamePointerDoesNotHideLaterUse(p, q *S) {
	_ = p.X //nolint:nilguard
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
	//nolint:nilguard
	_ = q.X
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

// lineAboveStandalone verifies that a standalone //nolint:nilguard on line-1
// suppresses the statement immediately below it and nothing further.
func lineAboveStandalone(p, q *S) {
	//nolint:nilguard // caller guarantees non-nil
	_ = p.X
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

// inlineDoesNotBleedToNextLine verifies that an inline comment on line N does
// not suppress line N+1.
func inlineDoesNotBleedToNextLine(p, q *S) {
	_ = p.X //nolint:nilguard
	_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
}

// blankLineBreaksStandalone verifies that a blank line stops a standalone
// directive from suppressing the next statement.
func blankLineBreaksStandalone(p *S) {
	//nolint:nilguard

	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

//nolint:nilguard // contract enforced by caller
func funcDeclSuppressed(p *S) {
	_ = p.X
}

// funcDeclMultiLineDocSuppressed verifies directives inside multi-line doc comments.
//
//nolint:nilguard // contract enforced by caller
func funcDeclMultiLineDocSuppressed(p *S) {
	_ = p.X
}

//nolint:nilguard // contract enforced by caller across nested closures
func funcDeclNestedLitSuppressed(p *S) {
	go func() {
		_ = p.X
	}()
	fn := func(q *S) {
		_ = q.X
	}
	_ = fn
}

//nolint:nilguard // caller guarantees non-nil
/* multi-line trailing block comment
   preceding a FuncDecl */
func funcDeclTrailingBlockComment(p *S) {
	_ = p.X
}

//nolint:nilguard

func funcDeclBlankLineNotSuppressed(p *S) {
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}

func funcLitSuppressed() {
	//nolint:nilguard // caller validates
	fn1 := func(p *S) {
		_ = p.X
	}
	// helper comment
	//nolint:nilguard // caller validates
	fn2 := func(q *S) {
		_ = q.X
	}
	//nolint:nilguard // caller validates
	// trailing doc line
	fn3 := func(r *S) {
		_ = r.X
	}
	//nolint:nilguard // caller validates
	/* multi-line trailing block comment
	   preceding a FuncLit */
	fn4 := func(s *S) {
		_ = s.X
	}
	_ = fn1
	_ = fn2
	_ = fn3
	_ = fn4
}

func funcLitInlineDoesNotBleed(p *S) {
	_ = p.X //nolint:nilguard
	fn := func(q *S) {
		_ = q.X // want "pointer \"q\" is used in this function but never nil-checked"
	}
	_ = fn
}

// rejectedDirectives verifies that non-matching comments do not suppress diagnostics.
func rejectedDirectives(a, b, c, d, e, f, g *S) {
	_ = a.X //nolint // want "pointer \"a\" is used in this function but never nil-checked"
	_ = b.X //nolint // nilguard // want "pointer \"b\" is used in this function but never nil-checked"
	_ = c.X //nolint:nilguardx // want "pointer \"c\" is used in this function but never nil-checked"
	_ = d.X // see nolint:nilguard // want "pointer \"d\" is used in this function but never nil-checked"
	_ = e.X //nolint:foo // nilguard in reason // want "pointer \"e\" is used in this function but never nil-checked"
	_ = f.X /* nolint:nilguard */ // want "pointer \"f\" is used in this function but never nil-checked"
	_ = g.X //nolint:errcheck nilguard // want "pointer \"g\" is used in this function but never nil-checked"
}
