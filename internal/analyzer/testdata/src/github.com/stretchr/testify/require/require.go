package require

type TestingT interface {
	Errorf(format string, args ...any)
	FailNow()
}

type Assertions struct{}

func New(_ TestingT) *Assertions { return &Assertions{} }

func NotNil(_ TestingT, _ any, _ ...any)               {}
func NotNilf(_ TestingT, _ any, _ string, _ ...any)    {}
func NoError(_ TestingT, _ error, _ ...any)            {}
func NoErrorf(_ TestingT, _ error, _ string, _ ...any) {}

func (*Assertions) NotNil(_ any, _ ...any)               {}
func (*Assertions) NotNilf(_ any, _ string, _ ...any)    {}
func (*Assertions) NoError(_ error, _ ...any)            {}
func (*Assertions) NoErrorf(_ error, _ string, _ ...any) {}
