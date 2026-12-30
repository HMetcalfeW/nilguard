package guards

type NodeL1 struct{ Next *NodeL2 }
type NodeL2 struct{ Next *NodeL3 }
type NodeL3 struct{ Next *NodeL4 }
type NodeL4 struct{ User *User }

func UnsupportedPathTooDeep(n NodeL1) string {
	if n.Next.Next.Next.User == nil {
		return ""
	}
	return n.Next.Next.Next.User.Name
}

func UnsupportedNonStablePath(users []*User, i int) string {
	if users[i+1] == nil {
		return ""
	}
	return users[i+1].Name
}

func UnsupportedNonInheritableClosureOnlyDeref(u *User) func() string {
	if u == nil {
		return nil
	}
	fn := func() string {
		return u.Name
	}
	u = nil
	return fn
}

func EligibleClosureCaptureDeref(u *User) func() string {
	if u == nil {
		return nil
	}
	return func() string {
		return u.Name
	}
}
