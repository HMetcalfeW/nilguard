package guards

import . "errors"

func DotImportGuard(u *User) (string, error) {
	if u == nil {
		return "", New("nil user")
	}
	return u.Name, nil
}
