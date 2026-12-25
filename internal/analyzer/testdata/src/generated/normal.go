package generated

type S struct {
	X int
}

func normalUnchecked(p *S) {
	_ = p.X // want "pointer \"p\" is used in this function but never nil-checked"
}
