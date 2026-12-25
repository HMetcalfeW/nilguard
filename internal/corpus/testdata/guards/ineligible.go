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

type OuterServer struct {
	*Server
	Label string
}

type BodyCloser struct{}

func (b *BodyCloser) Close() error { return nil }

type Response struct {
	Status string
	Body   *BodyCloser
}

type Iter struct {
	Current string
	More    bool
}

func (it Iter) HasNext() bool { return it.More }

type ItemsHolder struct {
	Items []int
}

func useName(name string) { _ = name }

func registerHandler(fn func()) {
	_ = fn
}

var (
	defaultPkgUser          = &User{Name: "default-pkg"}
	reassignedNonNilPkgUser = &User{Name: "init-non-nil-pkg"}
	addrTakenPkgUser        = &User{Name: "addr-taken-pkg"}
	mutablePkgUser          = &User{Name: "mutable-pkg"}
	uninitPkgUser           *User
)

func mutatePkgUser() {
	mutablePkgUser = nil
}

func updateNonNilPkgUser() {
	reassignedNonNilPkgUser = &User{Name: "updated-non-nil-pkg"}
}

func takeAddrOfPkgUser() **User {
	return &addrTakenPkgUser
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

func IneligiblePkgNonNilReassignedNonNil() string {
	updateNonNilPkgUser()
	if reassignedNonNilPkgUser == nil {
		return ""
	}
	return reassignedNonNilPkgUser.Name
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

func IneligibleValueMethodBeforeGuard(s *Server) string {
	s.ValueHandle()
	if s == nil {
		return ""
	}
	return s.Name
}

func IneligiblePromotedMethodBeforeGuard(o *OuterServer) string {
	o.Handle()
	if o == nil {
		return ""
	}
	return o.Label
}

func IneligibleChainedMethodBeforeGuard(o *OuterServer) string {
	o.Server.Handle()
	if o == nil {
		return ""
	}
	return o.Label
}

func IneligibleDeferFieldBeforeGuard(resp *Response) string {
	defer resp.Body.Close()
	if resp == nil {
		return ""
	}
	return resp.Status
}

func IneligibleGoArgDerefBeforeGuard(u *User) string {
	go useName(u.Name)
	if u == nil {
		return ""
	}
	return u.Name
}

func IneligibleGoValMethodBeforeGuard(s *Server) string {
	go s.ValueHandle()
	if s == nil {
		return ""
	}
	return s.Name
}

func IneligibleForCondValMethodBeforeGuard(it *Iter) string {
	for it.HasNext() {
		if it == nil {
			return ""
		}
		return it.Current
	}
	return ""
}

func IneligibleRangeDerefXBeforeBodyGuard(p *[4]int) int {
	for _, x := range *p {
		if p == nil {
			return 0
		}
		return p[0] + x
	}
	return 0
}

func IneligibleRangeFieldBeforeBodyGuard(h *ItemsHolder) int {
	for _, x := range h.Items {
		if h == nil {
			return 0
		}
		return h.Items[0] + x
	}
	return 0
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

func IneligibleLocalCopyOfNonNil() string {
	u := &User{Name: "copy"}
	v := u
	if v == nil {
		return ""
	}
	return v.Name
}

func IneligibleLocalCopyOfGuarded(u *User) string {
	if u != nil {
		v := u
		if v == nil {
			return ""
		}
		return v.Name
	}
	return ""
}

func IneligibleClosureInherited(u *User) string {
	if u != nil {
		fn := func() string {
			if u == nil {
				return ""
			}
			return u.Name
		}
		return fn()
	}
	return ""
}

func IneligibleClosureNamedResultNakedReturn() (u *User) {
	u = &User{Name: "named"}
	defer func() {
		if u == nil {
			return
		}
		_ = u.Name
	}()
	return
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

func EligibleAddrTakenPkgVar() string {
	_ = takeAddrOfPkgUser()
	if addrTakenPkgUser == nil {
		return ""
	}
	return addrTakenPkgUser.Name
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

func EligiblePtrMethodCallBeforeGuard(s *Server) string {
	s.Handle()
	if s == nil {
		return ""
	}
	return s.Name
}

func EligibleClosureMutatedCapture(u *User) string {
	if u != nil {
		fn := func() string {
			if u == nil {
				return ""
			}
			return u.Name
		}
		u = nil
		return fn()
	}
	return ""
}

func EligibleClosureAddrTakenCapture(u *User) string {
	if u != nil {
		_ = &u
		fn := func() string {
			if u == nil {
				return ""
			}
			return u.Name
		}
		return fn()
	}
	return ""
}

func EligibleClosureNamedResultReturn() (u *User, err error) {
	u = &User{Name: "named"}
	defer func() {
		if u == nil {
			return
		}
		_ = u.Name
	}()
	return nil, nil
}
