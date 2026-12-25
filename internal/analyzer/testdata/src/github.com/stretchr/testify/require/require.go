package require

type TestingT interface {
	Errorf(format string, args ...any)
	FailNow()
}

type Assertions struct{}

func New(_ TestingT) *Assertions { return &Assertions{} }

func NotNil(_ TestingT, _ any, _ ...any)               {}
func NotNilf(_ TestingT, _ any, _ string, _ ...any)    {}
func Nil(_ TestingT, _ any, _ ...any)                  {}
func Nilf(_ TestingT, _ any, _ string, _ ...any)       {}
func NoError(_ TestingT, _ error, _ ...any)            {}
func NoErrorf(_ TestingT, _ error, _ string, _ ...any) {}
func True(_ TestingT, _ bool, _ ...any)                {}
func Truef(_ TestingT, _ bool, _ string, _ ...any)     {}
func False(_ TestingT, _ bool, _ ...any)               {}
func Falsef(_ TestingT, _ bool, _ string, _ ...any)    {}
func Equal(_ TestingT, _, _ any, _ ...any)             {}

func (*Assertions) NotNil(_ any, _ ...any)               {}
func (*Assertions) NotNilf(_ any, _ string, _ ...any)    {}
func (*Assertions) Nil(_ any, _ ...any)                  {}
func (*Assertions) Nilf(_ any, _ string, _ ...any)       {}
func (*Assertions) NoError(_ error, _ ...any)            {}
func (*Assertions) NoErrorf(_ error, _ string, _ ...any) {}
func (*Assertions) True(_ bool, _ ...any)                {}
func (*Assertions) Truef(_ bool, _ string, _ ...any)     {}
func (*Assertions) False(_ bool, _ ...any)               {}
func (*Assertions) Falsef(_ bool, _ string, _ ...any)    {}
func (*Assertions) Equal(_, _ any, _ ...any)             {}
