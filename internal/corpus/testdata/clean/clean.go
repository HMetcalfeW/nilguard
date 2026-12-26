package clean

type User struct {
	Name string
}

func SafeName(u *User) string {
	if u != nil {
		return u.Name
	}
	return ""
}
