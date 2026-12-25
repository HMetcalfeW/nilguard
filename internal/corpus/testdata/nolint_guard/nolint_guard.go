package nolintguard

type User struct {
	Name string
}

//nolint:nilguard // documented contract for testing DisableNoLint toggle
func SuppressedGuard(u *User) string {
	if u == nil {
		return ""
	}
	return u.Name
}
