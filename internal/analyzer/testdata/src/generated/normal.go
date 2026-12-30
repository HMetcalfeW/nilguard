package generated

type S struct {
	X int
}

func normalUnchecked(p *S) {
	_ = p.X // want "unguarded use of (pointer|non-stable expression) \"p\""
}
