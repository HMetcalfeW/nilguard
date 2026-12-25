package guards

type Wrapper struct {
	User *User
}

func UnsupportedPathGuard(w Wrapper) string {
	if w.User == nil {
		return ""
	}
	return w.User.Name
}

func UnsupportedMapGuard(m map[string]int) {
	if m == nil {
		return
	}
	m["k"] = 1
}

func UnsupportedClosureOnlyDeref(u *User) func() string {
	if u == nil {
		return nil
	}
	return func() string {
		return u.Name
	}
}
