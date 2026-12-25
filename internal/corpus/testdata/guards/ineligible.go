package guards

import (
	"errors"
	"unsafe"
)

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
