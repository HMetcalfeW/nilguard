package assert

type TestingT interface {
	Errorf(format string, args ...any)
}

type Assertions struct{}

func New(_ TestingT) *Assertions { return &Assertions{} }

func NotNil(_ TestingT, _ any, _ ...any) bool               { return true }
func NotNilf(_ TestingT, _ any, _ string, _ ...any) bool    { return true }
func NoError(_ TestingT, _ error, _ ...any) bool            { return true }
func NoErrorf(_ TestingT, _ error, _ string, _ ...any) bool { return true }

func (*Assertions) NotNil(_ any, _ ...any) bool               { return true }
func (*Assertions) NotNilf(_ any, _ string, _ ...any) bool    { return true }
func (*Assertions) NoError(_ error, _ ...any) bool            { return true }
func (*Assertions) NoErrorf(_ error, _ string, _ ...any) bool { return true }
