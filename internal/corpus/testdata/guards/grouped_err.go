package guards

import (
	errs "errors"
	"strings"
)

func GroupedImportGuard(u *User) (string, error) {
	if u == nil {
		return "", errs.New("nil user")
	}
	return strings.ToUpper(u.Name), nil
}
