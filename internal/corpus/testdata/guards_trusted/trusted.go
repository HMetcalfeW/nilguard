package guardstrusted

import (
	"net/http"
	"testing"
)

func IneligibleTrustedHTTPRequest(r *http.Request) string {
	if r == nil {
		return ""
	}
	return r.Method
}

func IneligibleTrustedTestingT(t *testing.T) string {
	if t == nil {
		return ""
	}
	return t.Name()
}

func IneligibleTrustedTestingB(b *testing.B) string {
	if b == nil {
		return ""
	}
	return b.Name()
}

func IneligibleTrustedTestingF(f *testing.F) string {
	if f == nil {
		return ""
	}
	return f.Name()
}

func IneligibleTrustedTestingM(m *testing.M) int {
	if m == nil {
		return 0
	}
	return m.Run()
}

func IneligibleTrustedTestingPB(pb *testing.PB) bool {
	if pb == nil {
		return false
	}
	return pb.Next()
}
