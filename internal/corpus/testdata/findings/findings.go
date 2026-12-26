package findings

type User struct {
	Name string
}

func BadDirect(u *User) string {
	return u.Name
}

func SuppressedInline(u *User) string {
	return u.Name //nolint:nilguard // caller guarantees non-nil user
}

func SuppressedAbove(u *User) string {
	//nolint:errcheck,nilguard // caller guarantees non-nil user
	return u.Name
}

func BareNoLintNotSuppressed(u *User) string {
	//nolint
	return u.Name
}

func ProseCommentNotSuppressed(u *User) string {
	// mentions nolint and nilguard in prose only
	return u.Name
}

func WrongNameNotSuppressed(u *User) string {
	//nolint:nilguard2
	return u.Name
}

func StringLiteralNotCounted() string {
	return "//nolint:nilguard"
}
