package guards

import "errors"

func SingleImportGuard(u *User) (string, error) {
	if u == nil {
		return "", errors.New("nil user")
	}
	return u.Name, nil
}
