package guards

type User struct {
	Name string
}

func (u User) Label() string {
	return u.Name
}

func ReturnGuardField(u *User) string {
	if u == nil {
		return ""
	}
	return u.Name
}

func ReturnGuardStar(n *int) int {
	if nil == n {
		return 0
	}
	return *n
}

func PanicGuardMethod(u *User) string {
	if u == nil {
		panic("nil user")
	}
	return u.Label()
}

func TwoGuards(a, b *User) string {
	if a == nil {
		return ""
	}
	if b == nil {
		return ""
	}
	return a.Name + b.Name
}

func LoopGuard(users []*User) int {
	total := 0
	for _, u := range users {
		if u == nil {
			return total
		}
		total += len(u.Name)
	}
	return total
}

func SwitchGuard(kind int, u *User) string {
	switch kind {
	case 1:
		if u == nil {
			return ""
		}
		return u.Name
	default:
		return ""
	}
}

func SelectGuard(ch <-chan struct{}, u *User) string {
	select {
	case <-ch:
		if u == nil {
			return ""
		}
		return u.Name
	default:
		return ""
	}
}

func TypeSwitchAndForGuard(v any, u *User) string {
	switch v.(type) {
	case int:
		for i := 0; i < 1; i++ {
			{
				if (u) == (nil) {
					return ""
				}
				return u.Name
			}
		}
	}
	return ""
}

func ClosureGuard() func(*User) string {
	return func(u *User) string {
		if u == nil {
			return ""
		}
		return u.Name
	}
}

func NonGuardPositive(u *User) string {
	if u != nil {
		return u.Name
	}
	return ""
}

func NonGuardDefault(u *User) string {
	if u == nil {
		u = &User{Name: "default"}
	}
	return u.Name
}

func NonGuardCompound(a, b *User) string {
	if a == nil || b == nil {
		return ""
	}
	return a.Name + b.Name
}

func NonGuardElse(u *User) string {
	if u == nil {
		return ""
	} else {
		return u.Name
	}
}

func NonGuardElseIf(flag bool, u *User) string {
	if flag {
		return "flag"
	} else if u == nil {
		return ""
	}
	return u.Name
}

func NonGuardErrorInterface(err error) string {
	if err == nil {
		return ""
	}
	return err.Error()
}

func NonGuardUnusedAfter(u *User) bool {
	if u == nil {
		return false
	}
	return true
}

func NonGuardContinue(users []*User) int {
	total := 0
	for _, u := range users {
		if u == nil {
			continue
		}
		total += len(u.Name)
	}
	return total
}

func defaultUser() *User {
	return &User{Name: "default"}
}

func NonGuardInit() string {
	if u := defaultUser(); u == nil {
		return ""
	}
	return "ok"
}

func NonGuardPreDerefOnly(u *User) string {
	name := u.Name
	if u == nil {
		return ""
	}
	return name
}

func NonGuardLabeled(u *User) string {
	if false {
		goto check
	}
check:
	if u == nil {
		return ""
	}
	return u.Name
}

func NonGuardSwitchOtherCase(kind int, u *User) string {
	switch kind {
	case 1:
		if u == nil {
			return ""
		}
		return "no deref in case 1"
	case 2:
		return u.Name
	}
	return ""
}

func NonGuardIfElseOtherBranch(flag bool, u *User) string {
	if flag {
		if u == nil {
			return ""
		}
		return "no deref in if branch"
	} else {
		return u.Name
	}
}
