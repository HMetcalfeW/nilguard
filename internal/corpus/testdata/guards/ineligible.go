package guards

import (
	"errors"
	"log"
	"os"
	"runtime"
	"unsafe"
)

type customErr struct {
	Msg string
}

func (e *customErr) Error() string {
	return e.Msg
}

type Server struct {
	Name string
}

func (s *Server) Handle() {}

func (s Server) ValueHandle() {}

func registerHandler(fn func()) {
	_ = fn
}

var (
	defaultPkgUser = &User{Name: "default-pkg"}
	mutablePkgUser = &User{Name: "mutable-pkg"}
	uninitPkgUser  *User
)

func mutatePkgUser() {
	mutablePkgUser = nil
}

func fetchUser(ok bool) (*User, error) {
	if !ok {
		return nil, errors.New("not found")
	}
	return &User{Name: "alice"}, nil
}

func maybeUser(ok bool) *User {
	if !ok {
		return nil
	}
	return &User{Name: "bob"}
}

func normalizeUser(u *User) (*User, error) {
	return u, nil
}

// --- Ineligible guards (excluded from recall denominator) ---

func IneligibleErrCheckedReturn(ok bool) (string, error) {
	u, err := fetchUser(ok)
	if err != nil {
		return "", err
	}
	if u == nil {
		return "", errors.New("nil user")
	}
	return u.Name, nil
}

func IneligibleErrCheckedPanic(ok bool) string {
	u, err := fetchUser(ok)
	if err != nil {
		panic(err)
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleErrReusedAfterCheck(ok bool) (string, error) {
	u, err := fetchUser(ok)
	if err != nil {
		return "", err
	}
	v, err := fetchUser(ok)
	if err != nil {
		return "", err
	}
	if u == nil {
		return "", errors.New("nil user")
	}
	return u.Name + v.Name, nil
}

func IneligibleErrCheckedOSExit(ok bool) string {
	u, err := fetchUser(ok)
	if err != nil {
		os.Exit(1)
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleErrCheckedGoexit(ok bool) string {
	u, err := fetchUser(ok)
	if err != nil {
		runtime.Goexit()
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleErrCheckedLogFatal(ok bool) string {
	u, err := fetchUser(ok)
	if err != nil {
		log.Fatalf("fetch failed: %v", err)
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleErrCheckedLogPanic(ok bool) string {
	u, err := fetchUser(ok)
	if err != nil {
		log.Panicln(err)
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligiblePkgNonNilVar() string {
	if defaultPkgUser == nil {
		return ""
	}
	return defaultPkgUser.Name
}

func IneligibleErrorsAsTrueBranch(err error) string {
	var target *customErr
	if errors.As(err, &target) {
		if target == nil {
			return ""
		}
		return target.Msg
	}
	return ""
}

func IneligibleErrorsAsNegatedExit(err error) string {
	var target *customErr
	if !errors.As(err, &target) {
		return ""
	}
	if target == nil {
		return ""
	}
	return target.Msg
}

func IneligiblePtrMethodValueOnly(s *Server) {
	if s == nil {
		return
	}
	registerHandler(s.Handle)
}

func IneligibleAddrOfLiteral() string {
	u := &User{Name: "literal"}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleNewAlloc() string {
	u := new(User)
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleVarDeclAddrOf() string {
	var u = &User{Name: "var"}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleDominatingNilCheck(u *User) string {
	if u != nil {
		if u == nil {
			return ""
		}
		return u.Name
	}
	return ""
}

func IneligibleDuplicateGuard(u *User) string {
	if u == nil {
		return ""
	}
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligiblePreGuardDeref(u *User) string {
	_ = u.Name
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleReassignedAddrOf(u *User) string {
	if u == nil {
		return ""
	}
	u = &User{Name: "fresh"}
	return u.Name
}

func IneligibleReassignedNew(u *User) string {
	if u == nil {
		return ""
	}
	u = new(User)
	return u.Name
}

func IneligibleReassignedMultiReturn(c *User) (string, error) {
	var err error
	if c == nil {
		return "", errors.New("nil user")
	}
	c, err = normalizeUser(c)
	if err != nil {
		return "", err
	}
	return c.Name, nil
}

func IneligibleReassignedArbitrary(c *User) string {
	if c == nil {
		return ""
	}
	c = maybeUser(true)
	return c.Name
}

func IneligibleIndependentlyGuarded(u *User) string {
	if u == nil {
		return ""
	}
	if u != nil {
		return u.Name
	}
	return ""
}

func IneligibleUnsafeSizeofOnly(u *User) uintptr {
	if u == nil {
		return 0
	}
	return unsafe.Sizeof(*u)
}

func IneligibleArrayPtrLenOnly(p *[4]int) int {
	if p == nil {
		return 0
	}
	return len(p)
}

func IneligibleArrayPtrCapOnly(p *[4]int) int {
	if p == nil {
		return 0
	}
	return cap(p)
}

// --- Positive eligible counterparts (must stay in recall denominator) ---

func EligibleErrIgnored(ok bool) string {
	u, _ := fetchUser(ok)
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleReassignedBeforeGuard(ok bool) string {
	u := &User{Name: "init"}
	u = maybeUser(ok)
	if u == nil {
		return ""
	}
	return u.Name
}

func EligibleDerefInReassignRHS(u *User) string {
	if u == nil {
		return ""
	}
	u = &User{Name: u.Name}
	return u.Name
}

func EligibleMutablePkgVar() string {
	mutatePkgUser()
	if mutablePkgUser == nil {
		return ""
	}
	return mutablePkgUser.Name
}

func EligibleUninitPkgVar() string {
	if uninitPkgUser == nil {
		return ""
	}
	return uninitPkgUser.Name
}

func EligibleErrorsAsFalseBranch(err error) string {
	var target *customErr
	if !errors.As(err, &target) {
		if target == nil {
			return ""
		}
		return target.Msg
	}
	return ""
}

func EligibleValMethodValue(s *Server) {
	if s == nil {
		return
	}
	registerHandler(s.ValueHandle)
}

func EligibleDirectPtrMethodCall(s *Server) {
	if s == nil {
		return
	}
	s.Handle()
}
