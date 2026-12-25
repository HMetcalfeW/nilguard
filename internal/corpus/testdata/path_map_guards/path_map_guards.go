package pathmapguards

type User struct {
	Name string
}

type Base struct {
	User *User
}

type Request struct {
	Base
	Headers map[string]string
}

type Wrapper struct {
	User *User
}

type LevelA struct{ B *LevelB }
type LevelB struct{ C *LevelC }
type LevelC struct {
	Name string
	D    *LevelD
}
type LevelD struct {
	Name string
	E    *LevelE
}
type LevelE struct{ Name string }

type Server struct {
	DB *User
}

type KeyReq struct {
	ID string
}

// --- Eligible bare pointer, stable path (depth 1..3), and map guards ---

func BarePointerGuard(u *User) string {
	if u == nil {
		return ""
	}
	return u.Name
}

func Depth1ValueRootPathGuard(w Wrapper) string {
	if w.User == nil {
		return ""
	}
	return w.User.Name
}

func Depth1PointerRootPathGuard(req *Request) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	return req.User.Name
}

func Depth1PromotedPathGuard(req *Request) string {
	if req == nil {
		return ""
	}
	if req.User == nil {
		return ""
	}
	return req.Base.User.Name
}

func Depth1IndexPathGuard(items []*User, i int) string {
	if items[i] == nil {
		return ""
	}
	return items[i].Name
}

func Depth2PathGuard(a *LevelA) string {
	if a == nil {
		return ""
	}
	if a.B == nil {
		return ""
	}
	if a.B.C == nil {
		return ""
	}
	return a.B.C.Name
}

func Depth3PathGuard(a *LevelA) string {
	if a == nil {
		return ""
	}
	if a.B == nil {
		return ""
	}
	if a.B.C == nil {
		return ""
	}
	if a.B.C.D == nil {
		return ""
	}
	return a.B.C.D.Name
}

func MapAssignGuard(m map[string]int) {
	if m == nil {
		return
	}
	m["k"] = 1
}

func MapCompoundAssignGuard(m map[string]int) {
	if m == nil {
		return
	}
	m["k"] += 2
}

func MapIncDecGuard(m map[string]int) {
	if m == nil {
		return
	}
	m["k"]++
}

func MapFieldPathGuard(req *Request) {
	if req == nil {
		return
	}
	if req.Headers == nil {
		return
	}
	req.Headers["X-Test"] = "ok"
}

func MapStringLiteralKeyGuard(m map[string]*User) string {
	if m["k"] == nil {
		return ""
	}
	return m["k"].Name
}

func MapSelectorKeyGuard(m map[string]*User, req KeyReq) string {
	if m[req.ID] == nil {
		return ""
	}
	return m[req.ID].Name
}

func MapSelectorKeyMutationInvalidates(m map[string]*User, req KeyReq) string {
	if m[req.ID] == nil {
		return ""
	}
	req.ID = "other"
	if m[req.ID] == nil {
		return ""
	}
	return m[req.ID].Name
}

// --- Ineligible guards ---

func IneligibleMapReadOnly(m map[string]int) int {
	if m == nil {
		return 0
	}
	return m["k"]
}

func IneligibleMapDeleteOnly(m map[string]int) {
	if m == nil {
		return
	}
	delete(m, "k")
}

func IneligibleMapMakeInit() {
	m := make(map[string]int)
	if m == nil {
		return
	}
	m["k"] = 1
}

func IneligibleMapLiteralInit() {
	m := map[string]int{}
	if m == nil {
		return
	}
	m["k"] = 1
}

func IneligiblePreGuardMapWrite(m map[string]int) {
	m["a"] = 1
	if m == nil {
		return
	}
	m["b"] = 2
}

func IneligibleUnguardedOuterPrefix(s *Server) string {
	if s.DB == nil {
		return ""
	}
	return s.DB.Name
}

// --- Unsupported guards ---

func UnsupportedDepth4PathGuard(a LevelA) string {
	if a.B.C.D.E == nil {
		return ""
	}
	return a.B.C.D.E.Name
}

func UnsupportedNonStableIndexGuard(items []*User, i int) string {
	if items[i+1] == nil {
		return ""
	}
	return items[i+1].Name
}
