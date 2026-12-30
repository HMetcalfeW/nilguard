package guardstrusted

import (
	"errors"
	"net/http"
	"testing"
)

type Item struct {
	Name string
}

type reqHolder struct {
	ptr **http.Request
}

func decodeRequest(dst **http.Request) {
	_ = dst
}

func fetchItem(ok bool) (*Item, error) {
	if !ok {
		return nil, errors.New("missing")
	}
	return &Item{Name: "item"}, nil
}

// --- Built-in trusted types (ineligible when no local nil-evidence) ---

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

func IneligibleErrCheckedHTTPRequest() string {
	req, err := http.NewRequest("GET", "/", nil)
	if err != nil {
		return ""
	}
	if req == nil {
		return ""
	}
	return req.Header.Get("X-Test")
}

// --- Indirect-write / address-taken downgrade clears local nil-evidence ---

func IneligibleAddrTakenDowngradeHTTPRequest() string {
	var req *http.Request
	decodeRequest(&req)
	if req == nil {
		return ""
	}
	return req.URL.Path
}

func IneligibleCompositeLitDowngradeHTTPRequest() string {
	var req *http.Request
	_ = reqHolder{ptr: &req}
	if req == nil {
		return ""
	}
	return req.URL.Path
}

func IneligibleAddrOfCompositeLitDowngradeHTTPRequest() string {
	var req *http.Request
	_ = &reqHolder{ptr: &req}
	if req == nil {
		return ""
	}
	return req.URL.Path
}

func IneligibleChannelDowngradeHTTPRequest(ch chan<- **http.Request) string {
	var req *http.Request
	ch <- &req
	if req == nil {
		return ""
	}
	return req.URL.Path
}

// --- testing.TB terminating calls recognized by blockExitsEarly ---

func IneligibleTestingTBFatalf(tb testing.TB, ok bool) string {
	it, err := fetchItem(ok)
	if err != nil {
		tb.Fatalf("fetch failed: %v", err)
	}
	if it == nil {
		return ""
	}
	return it.Name
}

func IneligibleTestingTBFailNow(tb testing.TB, ok bool) string {
	it, err := fetchItem(ok)
	if err != nil {
		tb.FailNow()
	}
	if it == nil {
		return ""
	}
	return it.Name
}

func IneligibleTestingTBSkipf(tb testing.TB, ok bool) string {
	it, err := fetchItem(ok)
	if err != nil {
		tb.Skipf("skip: %v", err)
	}
	if it == nil {
		return ""
	}
	return it.Name
}

// --- Local nil-evidence overrides trusted-types (must remain eligible) ---

func EligibleDiscardedErrHTTPRequest() string {
	req, _ := http.NewRequest("GET", "/", nil)
	if req == nil {
		return ""
	}
	return req.Header.Get("X-Test")
}

func EligibleAddrTakenThenExplicitNilHTTPRequest() string {
	var req *http.Request
	decodeRequest(&req)
	req = nil
	if req == nil {
		return ""
	}
	return req.URL.Path
}

// --- Non-exiting testing.TB.Skipped() does not guard err (must remain eligible) ---

func EligibleTestingTBSkippedDoesNotExit(tb testing.TB, ok bool) string {
	it, err := fetchItem(ok)
	if err != nil {
		_ = tb.Skipped()
	}
	if it == nil {
		return ""
	}
	return it.Name
}

// --- Map lookups, type assertions, and closure captures (local nil-evidence) ---

func EligibleMapLookupHTTPRequest(m map[string]*http.Request, k string) string {
	r := m[k]
	if r == nil {
		return ""
	}
	return r.Method
}

func EligibleCommaOkMapUncheckedHTTPRequest(m map[string]*http.Request, k string) string {
	r, ok := m[k]
	_ = ok
	if r == nil {
		return ""
	}
	return r.Method
}

func EligibleCommaOkMapDiscardedHTTPRequest(m map[string]*http.Request, k string) string {
	r, _ := m[k]
	if r == nil {
		return ""
	}
	return r.Method
}

func EligibleCommaOkMapFalseBranchHTTPRequest(m map[string]*http.Request, k string) string {
	if r, ok := m[k]; !ok {
		if r == nil {
			return ""
		}
		return r.Method
	}
	return ""
}

func IneligibleCommaOkMapEarlyExitHTTPRequest(m map[string]*http.Request, k string) string {
	r, ok := m[k]
	if !ok {
		return ""
	}
	if r == nil {
		return ""
	}
	return r.Method
}

func IneligibleCommaOkMapTrueBranchHTTPRequest(m map[string]*http.Request, k string) string {
	if r, ok := m[k]; ok {
		if r == nil {
			return ""
		}
		return r.Method
	}
	return ""
}

// Single-value type assertion panics on mismatch and does not carry local nil-evidence.
func IneligibleTypeAssertSingleHTTPRequest(x any) string {
	r := x.(*http.Request)
	if r == nil {
		return ""
	}
	return r.Method
}

func EligibleTypeAssertDiscardedOkHTTPRequest(x any) string {
	r, _ := x.(*http.Request)
	if r == nil {
		return ""
	}
	return r.Method
}

func IneligibleTypeAssertCheckedOkHTTPRequest(x any) string {
	r, ok := x.(*http.Request)
	if !ok {
		return ""
	}
	if r == nil {
		return ""
	}
	return r.Method
}

func EligibleClosureCapturedNilEvidenceHTTPRequest() string {
	var req *http.Request
	fn := func() string {
		if req == nil {
			return ""
		}
		return req.Method
	}
	return fn()
}
