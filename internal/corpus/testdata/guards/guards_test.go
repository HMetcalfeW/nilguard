package guards

import "testing"

func TestGuardSkipped(t *testing.T) {
	var u *User
	if u == nil {
		return
	}
	_ = u.Name
}
