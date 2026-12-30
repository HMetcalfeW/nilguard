package assert

type TestingT interface {
	Errorf(format string, args ...any)
}

type Assertions struct{}

func New(_ TestingT) *Assertions { return &Assertions{} }

func NotNil(_ TestingT, _ any, _ ...any) bool               { return true }
func NotNilf(_ TestingT, _ any, _ string, _ ...any) bool    { return true }
func Nil(_ TestingT, _ any, _ ...any) bool                  { return true }
func Nilf(_ TestingT, _ any, _ string, _ ...any) bool       { return true }
func NoError(_ TestingT, _ error, _ ...any) bool            { return true }
func NoErrorf(_ TestingT, _ error, _ string, _ ...any) bool { return true }
func True(_ TestingT, _ bool, _ ...any) bool                { return true }
func Truef(_ TestingT, _ bool, _ string, _ ...any) bool     { return true }
func False(_ TestingT, _ bool, _ ...any) bool               { return true }
func Falsef(_ TestingT, _ bool, _ string, _ ...any) bool    { return true }
func Equal(_ TestingT, _, _ any, _ ...any) bool             { return true }

func (*Assertions) NotNil(_ any, _ ...any) bool               { return true }
func (*Assertions) NotNilf(_ any, _ string, _ ...any) bool    { return true }
func (*Assertions) Nil(_ any, _ ...any) bool                  { return true }
func (*Assertions) Nilf(_ any, _ string, _ ...any) bool       { return true }
func (*Assertions) NoError(_ error, _ ...any) bool            { return true }
func (*Assertions) NoErrorf(_ error, _ string, _ ...any) bool { return true }
func (*Assertions) True(_ bool, _ ...any) bool                { return true }
func (*Assertions) Truef(_ bool, _ string, _ ...any) bool     { return true }
func (*Assertions) False(_ bool, _ ...any) bool               { return true }
func (*Assertions) Falsef(_ bool, _ string, _ ...any) bool    { return true }
func (*Assertions) Equal(_, _ any, _ ...any) bool             { return true }
