package findings

import "testing"

func TestHelperBad(t *testing.T) {
	var u *User
	_ = u.Name
}
