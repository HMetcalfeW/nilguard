package corpus

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis"
)

func TestCompositeLitPropagationAndTrustedRequestURL(t *testing.T) {
	t.Run("Finding 5: composite-literal field propagation and default-trusted (*net/http.Request).URL", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/compliturl\n\ngo 1.25\n")
		writeTestFile(t, filepath.Join(tmp, "sample.go"), `package compliturl

import (
	"net/http"
	"net/url"
)

type DB struct{ Name string }

type Config struct {
	DB *DB
	M  map[string]int
}

func IneligiblePtrCompositeLitField() string {
	cfg := &Config{DB: &DB{Name: "main"}}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func IneligibleValueCompositeLitField() string {
	cfg := Config{DB: &DB{Name: "val"}}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func IneligiblePositionalCompositeLitField() string {
	cfg := &Config{&DB{Name: "pos"}, make(map[string]int)}
	if cfg.DB == nil {
		return ""
	}
	if cfg.M == nil {
		return ""
	}
	cfg.M["k"] = 1
	return cfg.DB.Name
}

func IneligibleStarAssignCompositeLitField(cfg *Config) string {
	*cfg = Config{DB: &DB{Name: "star"}}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func EligibleOmittedCompositeLitField() string {
	cfg := &Config{}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func EligibleExplicitNilCompositeLitField() string {
	cfg := &Config{DB: nil}
	if cfg.DB == nil {
		return ""
	}
	return cfg.DB.Name
}

func IneligibleTrustedHTTPRequestURL(r *http.Request) string {
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func IneligibleHTTPRequestWithExplicitNonNilURL() string {
	r := &http.Request{URL: &url.URL{Path: "/ok"}}
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func EligibleOmittedHTTPRequestURL() string {
	r := &http.Request{}
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func EligibleNewHTTPRequestURL() string {
	r := new(http.Request)
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func EligibleExplicitNilHTTPRequestURL(r *http.Request) string {
	r.URL = nil
	if r.URL == nil {
		return ""
	}
	return r.URL.Path
}

func EligibleDirectMapLookupHTTPRequest(m map[string]*http.Request, k string) string {
	if m[k] == nil {
		return ""
	}
	return m[k].Method
}
`)
		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, newTestFlowAnalyzer)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(compliturl): %v", err)
		}
		// Eligible:
		// EligibleOmittedCompositeLitField (cfg.DB),
		// EligibleExplicitNilCompositeLitField (cfg.DB),
		// EligibleOmittedHTTPRequestURL (r.URL),
		// EligibleNewHTTPRequestURL (r.URL),
		// EligibleExplicitNilHTTPRequestURL (r.URL),
		// EligibleDirectMapLookupHTTPRequest (m[k]) = 6 eligible!
		// Note: EligibleExplicitNilHTTPRequestURL has outer prefix `r` (*http.Request) which is trusted,
		// while newTestFlowAnalyzer does not track trusted-types so it would mask `r.URL` unless `r` is checked;
		// verify eligibility & reasons directly plus flow detection on the non-param-prefix guards.
		targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true, DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets(compliturl): %v", err)
		}
		if len(targets) != 6 {
			t.Fatalf("compliturl eligible len=%d, want 6; targets=%+v (ineligible=%+v)", len(targets), targets, ineligible)
		}
		if len(ineligible) != 7 {
			t.Fatalf("compliturl ineligible len=%d, want 7; got=%+v", len(ineligible), ineligible)
		}
		var reasons strings.Builder
		for _, ig := range ineligible {
			reasons.WriteString(ig.Reason + "\n")
		}
		for _, wantSub := range []string{
			"non-nil origin: address-of expression",
			"non-nil origin: make(map...) allocation",
			"trusted type (*net/http.Request).URL",
		} {
			if !strings.Contains(reasons.String(), wantSub) {
				t.Errorf("compliturl ineligible reasons missing %q:\n%s", wantSub, reasons.String())
			}
		}
		// All 5 guards whose outer prefix is guaranteed non-nil or map are detected by newTestFlowAnalyzer.
		if rep.Detected < 5 || rep.Errors != 0 {
			t.Errorf("compliturl Detected=%d Errors=%d, want >=5 and 0; results=%+v", rep.Detected, rep.Errors, rep.Results)
		}
	})
}

func TestIndependentOracleMapProofsClosureAndChainDedup(t *testing.T) {
	// Completely independent hand-written oracle with ZERO shared calls into
	// matchGuardIf, selectorDerefs, canInheritVarInClosure,
	// collectCondImpliedPaths, or guaranteedNonNilOrigin.
	// Covers F2-07, F2-20, F2-23, §5 chain dedup, and [R-CLOSURE]/[R-DOWNGRADE].
	t.Run("Go 1.25 independent hand-written oracle for map proofs, closures, and chain dedup", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/mapclosureoracle\n\ngo 1.25\n")
		src := strings.Join([]string{
			`package mapclosureoracle`,               // 1
			``,                                       // 2
			`import (`,                               // 3
			`	"net/http"`,                            // 4
			`	"strings"`,                             // 5
			`)`,                                      // 6
			``,                                       // 7
			`type User struct{ X int; Name string }`, // 8
			`type Req struct{ User *User }`,          // 9
			`type Node struct{ Val int; Next *Node }`,        // 10
			`type Client struct{ Name string }`,              // 11
			`func (c *Client) Do() {}`,                       // 12
			`type Cfg struct{ Name string; Client *Client }`, // 13
			`type Root struct{ Cfg *Cfg }`,                   // 14
			`type DB struct{ Host string; Port string }`,     // 15
			`func (d *DB) Ping() {}`,                         // 16
			`type Svc struct{ DB *DB }`,                      // 17
			``,                                               // 18
			`func loadUser() *User         { return &User{X: 1, Name: "u"} }`, // 19
			`func norm(u *User) *User      { return u }`,                      // 20
			`func newReq() *http.Request   { return &http.Request{} }`,        // 21
			`func sink(u *User)            { _ = u }`,                         // 22
			``, // 23
			`// --- Finding 1: map base m non-nil on for range m & ok == true ---`, // 24
			`func F1RangeMapBodyIneligible(m map[string]string) {`,                 // 25
			`	if m == nil {`,                // 26: Ineligible (for range m proves m != nil)
			`		return`,                      // 27
			`	}`,                            // 28
			`	for k, v := range m {`,        // 29
			`		m[k] = strings.TrimSpace(v)`, // 30
			`	}`,                            // 31
			`}`,                             // 32
			``,                              // 33
			`func F1CommaOkDirectIneligible(m map[string]string, k, v string) {`, // 34
			`	if m == nil {`,          // 35: Ineligible (ok == true proves m != nil)
			`		return`,                // 36
			`	}`,                      // 37
			`	if _, ok := m[k]; ok {`, // 38
			`		m[k] = v`,              // 39
			`	}`,                      // 40
			`}`,                       // 41
			``,                        // 42
			`func F1CommaOkCompanionIneligible(m map[string]string, k, v string) {`, // 43
			`	if m == nil {`, // 44: Ineligible (companion ok == true)
			`		return`,       // 45
			`	}`,             // 46
			`	_, ok := m[k]`, // 47
			`	if ok {`,       // 48
			`		m[k] = v`,     // 49
			`	}`,             // 50
			`}`,              // 51
			``,               // 52
			`func F1RangeBodyInnerGuardIneligible(m map[string]string) {`, // 53
			`	for k, v := range m {`, // 54
			`		if m == nil {`,        // 55: Ineligible (map range body entry)
			`			return`,              // 56
			`		}`,                    // 57
			`		m[k] = v`,             // 58
			`	}`,                     // 59
			`}`,                      // 60
			``,                       // 61
			`func F1CommaOkInnerGuardIneligible(m map[string]string, k, v string) {`, // 62
			`	if _, ok := m[k]; ok {`, // 63
			`		if m == nil {`,         // 64: Ineligible (already guarded by ok == true)
			`			return`,               // 65
			`		}`,                     // 66
			`		m[k] = v`,              // 67
			`	}`,                      // 68
			`}`,                       // 69
			``,                        // 70
			`func F1PostLoopWriteEligible(m map[string]string) {`, // 71
			`	if m == nil {`,      // 72: Eligible (loop runs 0 times if nil)
			`		return`,            // 73
			`	}`,                  // 74
			`	for k := range m {`, // 75
			`		_ = k`,             // 76
			`	}`,                  // 77
			`	m["new"] = "v"`,     // 78 col 2: NG003 on "m"
			`}`,                   // 79
			``,                    // 80
			`func F1NotOkWriteEligible(m map[string]string, k, v string) {`, // 81
			`	if m == nil {`,           // 82: Eligible (!ok does not prove m != nil)
			`		return`,                 // 83
			`	}`,                       // 84
			`	if _, ok := m[k]; !ok {`, // 85
			`		m[k] = v`,               // 86 col 3: NG003 on "m"
			`	}`,                       // 87
			`}`,                        // 88
			``,                         // 89
			`func F1RangeReassignedInBodyEligible(m map[string]string) {`, // 90
			`	for k := range m {`, // 91
			`		if m == nil {`,     // 92: Eligible (m = nil on back-edge)
			`			return`,           // 93
			`		}`,                 // 94
			`		m[k] = "v"`,        // 95 col 3: NG003 on "m"
			`		m = nil`,           // 96
			`	}`,                  // 97
			`}`,                   // 98
			``,                    // 99
			`func F1RangeReassignedPostLoopBaselineIneligible(m map[string]string) {`, // 100
			`	if m == nil {`,      // 101: Ineligible (already reported in baseline)
			`		return`,            // 102
			`	}`,                  // 103
			`	for k := range m {`, // 104
			`		if k == "x" {`,     // 105
			`			m = nil`,          // 106
			`		}`,                 // 107
			`	}`,                  // 108
			`	m["after"] = "v"`,   // 109 col 2: always reported in baseline
			`}`,                   // 110
			``,                    // 111
			`// --- Finding 2: must-equal copy-alias partition [R-COPY] (F2-07) ---`, // 112
			`func F2CopyAliasBareEligible(p *User) int {`,                            // 113
			`	q := p`,        // 114
			`	if q == nil {`, // 115: Eligible (protects p via q == p)
			`		return 0`,     // 116
			`	}`,             // 117
			`	return p.X`,    // 118 col 9: NG001 on "p"
			`}`,              // 119
			``,               // 120
			`func F2CopyAliasFieldEligible(req *Req) string {`, // 121
			`	if req == nil {`,      // 122: Eligible (deref req.User at 125 col 7)
			`		return ""`,           // 123
			`	}`,                    // 124
			`	u := req.User`,        // 125
			`	if u == nil {`,        // 126: Eligible (protects req.User via u == req.User)
			`		return ""`,           // 127
			`	}`,                    // 128
			`	return req.User.Name`, // 129 col 9: NG002 on "req.User"
			`}`,                     // 130
			``,                      // 131
			`func F2CopyAliasDuplicateIneligible(req *Req) string {`, // 132
			`	if req == nil {`,      // 133: Eligible (deref req.User at 136 col 7)
			`		return ""`,           // 134
			`	}`,                    // 135
			`	u := req.User`,        // 136
			`	if u == nil {`,        // 137: Ineligible (req.User guarded at 140)
			`		return ""`,           // 138
			`	}`,                    // 139
			`	if req.User == nil {`, // 140: Ineligible (already guarded via u == req.User)
			`		return ""`,           // 141
			`	}`,                    // 142
			`	return req.User.Name`, // 143
			`}`,                     // 144
			``,                      // 145
			`func F2CopyAliasBrokenByWrite(req *Req) string {`, // 146
			`	if req == nil {`,       // 147: Eligible (deref req.User at 150 col 7)
			`		return ""`,            // 148
			`	}`,                     // 149
			`	u := req.User`,         // 150
			`	req.User = loadUser()`, // 151
			`	if u == nil {`,         // 152: unused after write broke u == req.User
			`		return ""`,            // 153
			`	}`,                     // 154
			`	if req.User == nil {`,  // 155: Eligible (u == req.User broken by 151)
			`		return ""`,            // 156
			`	}`,                     // 157
			`	return req.User.Name`,  // 158 col 9: NG002 on "req.User"
			`}`,                      // 159
			``,                       // 160
			`func F2CopyAliasBrokenByMayAliasNonNil(a, b *Node) int {`, // 161
			`	if a == nil || b == nil {`,                               // 162: Unsupported[compound-condition]
			`		return 0`,                                               // 163
			`	}`,                                                       // 164
			`	u := a.Next`,                                             // 165
			`	b.Next = &Node{Val: 1}`,                                  // 166
			`	if u == nil {`,                                           // 167: unused after may-alias write broke u == a.Next
			`		return 0`,                                               // 168
			`	}`,                                                       // 169
			`	if a.Next == nil {`,                                      // 170: Eligible (b.Next = &Node{} broke u == a.Next)
			`		return 0`,                                               // 171
			`	}`,                                                       // 172
			`	return a.Next.Val`,                                       // 173 col 9: NG002 on "a.Next"
			`}`,                                                        // 174
			``,                                                         // 175
			`func F2SelfPrefixOverwrite(n *Node) int {`, // 176
			`	if n == nil {`,      // 177: Eligible (deref n.Next at 180 col 6)
			`		return 0`,          // 178
			`	}`,                  // 179
			`	n = n.Next`,         // 180
			`	if n == nil {`,      // 181: Eligible (deref n.Next at 184 col 5)
			`		return 0`,          // 182
			`	}`,                  // 183
			`	if n.Next == nil {`, // 184: Eligible (n != post-assign n.Next!)
			`		return 0`,          // 185
			`	}`,                  // 186
			`	return n.Next.Val`,  // 187 col 9: NG002 on "n.Next"
			`}`,                   // 188
			``,                    // 189
			`func F2ClosureKeepsBareLocalEqLinks(p *User) {`, // 190
			`	q := p`,         // 191
			`	go func() {`,    // 192
			`		if q == nil {`, // 193: Ineligible (deref p.X guarded by line 196 via q==p)
			`			return`,       // 194
			`		}`,             // 195
			`		if p == nil {`, // 196: Ineligible (already guarded by q == nil via q==p)
			`			return`,       // 197
			`		}`,             // 198
			`		_ = p.X`,       // 199
			`	}()`,            // 200
			`}`,               // 201
			``,                // 202
			`func F2CopyAliasPassOnlyIneligible(p *User) {`, // 203
			`	q := p`,        // 204
			`	if q == nil {`, // 205: Ineligible (pass-only)
			`		return`,       // 206
			`	}`,             // 207
			`	sink(p)`,       // 208
			`}`,              // 209
			``,               // 210
			`// --- Finding 3: innermost-first chain deduplication (§5) ---`, // 211
			`func F3OuterUnguardedMasksClientIneligible(r *Root) {`,          // 212
			`	_ = r.Cfg.Name`,           // 213 col 6: baseline NG001 on "r" (only r propagated!)
			`	if r.Cfg.Client == nil {`, // 214: Ineligible (outer prefix r.Cfg is unguarded)
			`		return`,                  // 215
			`	}`,                        // 216
			`	r.Cfg.Client.Do()`,        // 217 col 2: baseline NG002 on "r.Cfg"
			`}`,                         // 218
			``,                          // 219
			`func F3OuterUnguardedKeepsInnerEligible(s *Svc) {`, // 220
			`	_ = s.DB.Host`,    // 221 col 6: baseline NG001 on "s" (s.DB NOT propagated!)
			`	if s.DB == nil {`, // 222: Eligible (s.DB not deref-propagated!)
			`		return`,          // 223
			`	}`,                // 224
			`	s.DB.Ping()`,      // 225 col 2: NG002 on "s.DB" when guard 222 deleted
			`}`,                 // 226
			``,                  // 227
			`func F3TwoStmtsProveBothIneligible(s *Svc) {`, // 228
			`	_ = s.DB.Host`,    // 229 col 6: baseline NG001 on "s"
			`	_ = s.DB.Port`,    // 230 col 6: baseline NG002 on "s.DB" (propagates s.DB!)
			`	if s.DB == nil {`, // 231: Ineligible (already dereferenced before guard)
			`		return`,          // 232
			`	}`,                // 233
			`	s.DB.Ping()`,      // 234
			`}`,                 // 235
			``,                  // 236
			`// --- Finding 4: loop-body-declared & Go 1.22+ header loop vars (F2-20) ---`, // 237
			`func F4LoopBodyLocalReassignedEligible(xs []*User) {`,                         // 238
			`	for i := range xs {`, // 239
			`		u := xs[i]`,         // 240
			`		u = norm(u)`,        // 241
			`		if u == nil {`,      // 242: Eligible (body-declared local fresh per iter)
			`			return`,            // 243
			`		}`,                  // 244
			`		go func() {`,        // 245
			`			_ = u.X`,           // 246 col 8: NG001 on "u" when guard 242 deleted
			`		}()`,                // 247
			`	}`,                   // 248
			`}`,                    // 249
			``,                     // 250
			`func F4LoopBodyLocalInnerRedundantIneligible(xs []*User) {`, // 251
			`	for i := range xs {`, // 252
			`		u := xs[i]`,         // 253
			`		u = norm(u)`,        // 254
			`		if u == nil {`,      // 255: Ineligible (inner guard at 259 covers u.X)
			`			return`,            // 256
			`		}`,                  // 257
			`		go func() {`,        // 258
			`			if u == nil {`,     // 259: Ineligible (inherited non-nil from enclosing)
			`				return`,           // 260
			`			}`,                 // 261
			`			_ = u.X`,           // 262
			`		}()`,                // 263
			`	}`,                   // 264
			`}`,                    // 265
			``,                     // 266
			`func F4Go122HeaderVarReassignedEligible(xs []*User) {`, // 267
			`	for _, u := range xs {`,                               // 268
			`		u = norm(u)`,                                         // 269
			`		if u == nil {`,                                       // 270: Eligible (Go 1.22+ header := var fresh per iter)
			`			return`,                                             // 271
			`		}`,                                                   // 272
			`		go func() {`,                                         // 273
			`			_ = u.X`,                                            // 274 col 8: NG001 on "u" when guard 270 deleted
			`		}()`,                                                 // 275
			`	}`,                                                    // 276
			`}`,                                                     // 277
			``,                                                      // 278
			`func F4WriteAfterClosureUnsupported(xs []*User) {`, // 279
			`	for i := range xs {`,                              // 280
			`		u := xs[i]`,                                      // 281
			`		if u == nil {`,                                   // 282: Unsupported[non-inheritable-closure-only-deref]
			`			return`,                                         // 283
			`		}`,                                               // 284
			`		go func() {`,                                     // 285
			`			_ = u.X`,                                        // 286
			`		}()`,                                             // 287
			`		u = norm(u)`,                                     // 288
			`	}`,                                                // 289
			`}`,                                                 // 290
			``,                                                  // 291
			`func F4OuterVarInLoopUnsupported(xs []*User) {`, // 292
			`	var u *User`,         // 293
			`	for i := range xs {`, // 294
			`		u = xs[i]`,          // 295
			`		if u == nil {`,      // 296: Unsupported[non-inheritable-closure-only-deref]
			`			return`,            // 297
			`		}`,                  // 298
			`		go func() {`,        // 299
			`			_ = u.X`,           // 300
			`		}()`,                // 301
			`	}`,                   // 302
			`}`,                    // 303
			``,                     // 304
			`// --- Finding 5: closure entry nil-evidence when inheritance fails ---`, // 305
			`func F5TrustedDowngradedIneligible() {`,                                  // 306
			`	var req *http.Request`,                                                  // 307
			`	h := func() {`,                                                          // 308
			`		if req == nil {`,                                                       // 309: Ineligible (trusted type *net/http.Request)
			`			return`,                                                               // 310
			`		}`,                                                                     // 311
			`		_ = req.Method`,                                                        // 312
			`	}`,                                                                      // 313
			`	req = newReq()`,                                                         // 314
			`	h()`,                                                                    // 315
			`}`,                                                                       // 316
			``,                                                                        // 317
			`func F5TrustedPostNilWriteEligible() {`,                                  // 318
			`	req := &http.Request{}`,                                                 // 319
			`	h := func() {`,                                                          // 320
			`		if req == nil {`,                                                       // 321: Eligible (req = nil injects local nil-evidence)
			`			return`,                                                               // 322
			`		}`,                                                                     // 323
			`		_ = req.Method`,                                                        // 324 col 7: NG001 on "req"
			`	}`,                                                                      // 325
			`	req = nil`,                                                              // 326
			`	h()`,                                                                    // 327
			`}`,                                                                       // 328
			``,                                                                        // 329
			`func f5UnexportedParamPostNilEligible(req *http.Request) {`, // 330
			`	h := func() {`,    // 331
			`		if req == nil {`, // 332: Eligible (req = nil injects local nil-evidence)
			`			return`,         // 333
			`		}`,               // 334
			`		_ = req.Method`,  // 335 col 7: NG001 on "req"
			`	}`,                // 336
			`	req = nil`,        // 337
			`	h()`,              // 338
			`}`,                 // 339
			``,                  // 340
			`func F5TrustedIIFEBeforeNilIneligible() {`, // 341
			`	req := &http.Request{}`,                   // 342
			`	func() {`,                                 // 343
			`		if req == nil {`,                         // 344: Ineligible (trusted type, IIFE runs before req = nil)
			`			return`,                                 // 345
			`		}`,                                       // 346
			`		_ = req.Method`,                          // 347
			`	}()`,                                      // 348
			`	req = nil`,                                // 349
			`}`,                                         // 350
			``,                                          // 351
			`func F5UntrustedIIFEBeforeNilIneligible() {`, // 352
			`	u := &User{X: 1}`,                           // 353
			`	func() {`,                                   // 354
			`		if u == nil {`,                             // 355: Ineligible (inherited non-nil in sync IIFE)
			`			return`,                                   // 356
			`		}`,                                         // 357
			`		_ = u.X`,                                   // 358
			`	}()`,                                        // 359
			`	u = nil`,                                    // 360
			`}`,                                           // 361
			``,                                            // 362
			`func F5UntrustedDowngradedStillStrictEligible() {`, // 363
			`	var u *User`,    // 364
			`	h := func() {`,  // 365
			`		if u == nil {`, // 366: Eligible in -strict (unknown non-trusted type)
			`			return`,       // 367
			`		}`,             // 368
			`		_ = u.X`,       // 369 col 7: NG001 on "u"
			`	}`,              // 370
			`	u = loadUser()`, // 371
			`	h()`,            // 372
			`}`,               // 373
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "mapclosureoracle.go"), src)

		type oracleRule struct {
			guardLine int // 0 means always emitted (baseline + mutated)
			diagLine  int
			diagCol   int
			category  string
			message   string
		}
		rules := []oracleRule{
			// Finding 1:
			{guardLine: 72, diagLine: 78, diagCol: 2, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m"`},
			{guardLine: 82, diagLine: 86, diagCol: 3, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m"`},
			{guardLine: 92, diagLine: 95, diagCol: 3, category: nilguard.CategoryNilMapWrite, message: `unguarded write to map "m"`},
			{guardLine: 0, diagLine: 109, diagCol: 2, category: nilguard.CategoryIncompleteGuard, message: `invalidated write to map "m"`},
			// Finding 2:
			{guardLine: 115, diagLine: 118, diagCol: 9, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "p"`},
			{guardLine: 122, diagLine: 125, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 126, diagLine: 129, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "req.User"`},
			{guardLine: 133, diagLine: 136, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 147, diagLine: 150, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 155, diagLine: 158, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "req.User"`},
			{guardLine: 170, diagLine: 173, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "a.Next"`},
			{guardLine: 177, diagLine: 180, diagCol: 6, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "n"`},
			{guardLine: 181, diagLine: 184, diagCol: 5, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "n"`},
			{guardLine: 184, diagLine: 187, diagCol: 9, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "n.Next"`},
			// Finding 3:
			{guardLine: 0, diagLine: 213, diagCol: 6, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "r"`},
			{guardLine: 0, diagLine: 217, diagCol: 2, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "r.Cfg"`},
			{guardLine: 0, diagLine: 221, diagCol: 6, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
			{guardLine: 222, diagLine: 225, diagCol: 2, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "s.DB"`},
			{guardLine: 0, diagLine: 229, diagCol: 6, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "s"`},
			{guardLine: 0, diagLine: 230, diagCol: 6, category: nilguard.CategoryUnguardedPath, message: `unguarded use of path "s.DB"`},
			// Finding 4:
			{guardLine: 242, diagLine: 246, diagCol: 8, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "u"`},
			{guardLine: 270, diagLine: 274, diagCol: 8, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "u"`},
			// Finding 5:
			{guardLine: 321, diagLine: 324, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 332, diagLine: 335, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "req"`},
			{guardLine: 366, diagLine: 369, diagCol: 7, category: nilguard.CategoryUnguardedPointer, message: `unguarded use of pointer "u"`},
		}

		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "map_closure_handwritten_oracle",
				Doc:  "independent hand-written policy oracle for Findings 1-5",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutatedLines := make(map[int]bool)
						ast.Inspect(f, func(n ast.Node) bool {
							ifStmt, ok := n.(*ast.IfStmt)
							if !ok {
								return true
							}
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
							return true
						})
						for _, r := range rules {
							if r.guardLine == 0 || mutatedLines[r.guardLine] {
								pass.Report(analysis.Diagnostic{
									Pos:      tf.LineStart(r.diagLine) + token.Pos(r.diagCol-1),
									Category: r.category,
									Message:  r.message,
								})
							}
						}
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(mapclosureoracle): %v", err)
		}

		wantEligibleLines := []int{
			72, 82, 92, // Finding 1
			115, 122, 126, 133, 147, 155, 170, 177, 181, 184, // Finding 2
			222,      // Finding 3
			242, 270, // Finding 4
			321, 332, 366, // Finding 5
		}
		gotEligibleLines := make([]int, 0, len(rep.Results))
		for _, res := range rep.Results {
			gotEligibleLines = append(gotEligibleLines, res.Site.Line)
		}
		if !slices.Equal(gotEligibleLines, wantEligibleLines) {
			t.Fatalf("mapclosureoracle eligible lines = %v, want %v\nresults=%+v\nineligible=%+v\nunsupported=%v",
				gotEligibleLines, wantEligibleLines, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
		}
		if rep.TotalGuards != len(wantEligibleLines) || rep.Detected != len(wantEligibleLines) ||
			rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
			t.Fatalf("mapclosureoracle report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
		}

		wantIneligible := map[int]string{
			26:  "subsequent dereference independently nil-guarded",
			35:  "subsequent dereference independently nil-guarded",
			44:  "subsequent dereference independently nil-guarded",
			55:  "non-nil origin: map range body entry",
			64:  "already guarded by dominating nil check",
			101: "already reported in baseline",
			137: "subsequent dereference independently nil-guarded",
			140: "already guarded by dominating nil check",
			152: ineligibleNoSubsequentUse,
			167: ineligibleNoSubsequentUse,
			193: "subsequent dereference independently nil-guarded",
			196: "already guarded by dominating nil check",
			205: "pass-only",
			214: "outer pointer prefix r.Cfg is unguarded",
			231: "already dereferenced before guard",
			255: "subsequent dereference independently nil-guarded",
			259: "inherited non-nil from enclosing scope",
			309: "trusted type *net/http.Request",
			344: "trusted type *net/http.Request",
			355: "inherited non-nil from enclosing scope",
		}
		gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
		for _, ig := range rep.IneligibleGuards {
			gotIneligible[ig.Site.Line] = ig.Reason
		}
		if len(gotIneligible) != len(wantIneligible) {
			t.Fatalf("mapclosureoracle Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
		}
		for line, wantReason := range wantIneligible {
			if got := gotIneligible[line]; got != wantReason {
				t.Errorf("mapclosureoracle Ineligible line %d reason = %q, want %q", line, got, wantReason)
			}
		}

		wantUnsupported := map[string]int{
			"compound-condition":                 1, // line 162
			"non-inheritable-closure-only-deref": 2, // lines 282, 296
		}
		if rep.Unsupported != 3 {
			t.Fatalf("mapclosureoracle Unsupported = %d, want 3; byReason=%v", rep.Unsupported, rep.UnsupportedByReason)
		}
		for reason, wantCount := range wantUnsupported {
			if got := rep.UnsupportedByReason[reason]; got != wantCount {
				t.Errorf("mapclosureoracle UnsupportedByReason[%q] = %d, want %d (all=%v)", reason, got, wantCount, rep.UnsupportedByReason)
			}
		}
	})

	t.Run("Go 1.21 independent oracle: body-declared local stays inheritable while header := loop var does not", func(t *testing.T) {
		tmp := t.TempDir()
		writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/mapclosurego121\n\ngo 1.21\n")
		src := strings.Join([]string{
			`package mapclosurego121`,               // 1
			``,                                      // 2
			`type User struct{ X int }`,             // 3
			`func norm(u *User) *User { return u }`, // 4
			``,                                      // 5
			`func BodyDeclaredFreshInGo121(xs []*User) {`, // 6
			`	for i := range xs {`,                        // 7
			`		u := xs[i]`,                                // 8
			`		u = norm(u)`,                               // 9
			`		if u == nil {`,                             // 10: Eligible (body-declared local is fresh in EVERY Go version)
			`			return`,                                   // 11
			`		}`,                                         // 12
			`		go func() {`,                               // 13
			`			_ = u.X`,                                  // 14 col 8: NG001 on "u"
			`		}()`,                                       // 15
			`	}`,                                          // 16
			`}`,                                           // 17
			``,                                            // 18
			`func HeaderVarNotFreshInGo121(xs []*User) {`, // 19
			`	for _, u := range xs {`,                     // 20
			`		u = norm(u)`,                               // 21
			`		if u == nil {`,                             // 22: Unsupported[non-inheritable-closure-only-deref] in Go 1.21
			`			return`,                                   // 23
			`		}`,                                         // 24
			`		go func() {`,                               // 25
			`			_ = u.X`,                                  // 26
			`		}()`,                                       // 27
			`	}`,                                          // 28
			`}`,                                           // 29
		}, "\n") + "\n"
		writeTestFile(t, filepath.Join(tmp, "go121.go"), src)

		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "map_closure_go121_oracle",
				Doc:  "independent Go 1.21 loop-var closure oracle",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						mutated10 := false
						ast.Inspect(f, func(n ast.Node) bool {
							if ifStmt, ok := n.(*ast.IfStmt); ok && tf.Line(ifStmt.Pos()) == 10 {
								if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
									mutated10 = true
								}
							}
							return true
						})
						if mutated10 {
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(14) + token.Pos(7),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  `unguarded use of pointer "u"`,
							})
						}
					}
					return nil, nil
				},
			}, nil
		}

		rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages(mapclosurego121): %v", err)
		}
		if rep.TotalGuards != 1 || rep.Detected != 1 || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 {
			t.Fatalf("mapclosurego121 report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d; results=%+v; ineligible=%+v; unsupported=%v",
				rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.Results, rep.IneligibleGuards, rep.UnsupportedByReason)
		}
		if rep.Results[0].Site.Line != 10 {
			t.Errorf("mapclosurego121 eligible line = %d, want 10", rep.Results[0].Site.Line)
		}
		if rep.Unsupported != 1 || rep.UnsupportedByReason["non-inheritable-closure-only-deref"] != 1 {
			t.Errorf("mapclosurego121 Unsupported = %d (%v), want 1 (non-inheritable-closure-only-deref=1)", rep.Unsupported, rep.UnsupportedByReason)
		}
	})
}

func TestMapProofsClosureAndEnclosingUseEdgeCases(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/mapclosureedges\n\ngo 1.25\n")
	edgesSrc := strings.Join([]string{
		`package mapclosureedges`,    // 1
		``,                           // 2
		`import (`,                   // 3
		`	"errors"`,                  // 4
		`	"net/http"`,                // 5
		`)`,                          // 6
		``,                           // 7
		`type User struct{ X int }`,  // 8
		`type Box struct{ U *User }`, // 9
		`type Node struct {`,         // 10
		`	Val  int`,                  // 11
		`	Next *Node`,                // 12
		`}`,                          // 13
		`type MyErr struct {`,        // 14
		`	Code int`,                  // 15
		`	Sub  *User`,                // 16
		`}`,                          // 17
		``,                           // 18
		`func (e *MyErr) Error() string { return "err" }`, // 19
		``,                           // 20
		`type Req struct {`,          // 21
		`	Headers map[string]string`, // 22
		`}`,                          // 23
		``,                           // 24
		`func newReq() *http.Request { return &http.Request{} }`, // 25
		`func loadUser() *User       { return &User{X: 1} }`,     // 26
		`func sink(u *User)          { _ = u }`,                  // 27
		`func mutateBox(bp **Box)    { _ = bp }`,                 // 28
		``,                                                       // 25
		`func ParallelSwapPreservesSwappedEq(a, b *User) int {`,  // 26
		`	x := a`,           // 27
		`	y := b`,           // 28
		`	a, b = b, a`,      // 29
		`	if a == nil {`,    // 30: Ineligible (y guarded at 33)
		`		return 0`,        // 31
		`	}`,                // 32
		`	if y == nil {`,    // 33: Ineligible (a == y after swap!)
		`		return 0`,        // 34
		`	}`,                // 35
		`	if x == nil {`,    // 36: Eligible (a != x after swap!)
		`		return 0`,        // 37
		`	}`,                // 38
		`	return y.X + x.X`, // 39
		`}`,                 // 40
		``,                  // 41
		`func ParallelSwapSingleGuard(a, b *User) int {`, // 42
		`	y := b`,        // 43
		`	a, b = b, a`,   // 44
		`	if a == nil {`, // 45: Eligible (protects y via a == y!)
		`		return 0`,     // 46
		`	}`,             // 47
		`	return y.X`,    // 48
		`}`,              // 49
		``,               // 50
		`func JoinEqIntersection(c bool, a, b *User) int {`, // 51
		`	var q *User`,            // 52
		`	if c {`,                 // 53
		`		q = a`,                 // 54
		`	} else {`,               // 55
		`		q = b`,                 // 56
		`	}`,                      // 57
		`	if q == nil {`,          // 58
		`		return 0`,              // 59
		`	}`,                      // 60
		`	if a == nil {`,          // 61: Eligible (join dropped q == a)
		`		return 0`,              // 62
		`	}`,                      // 63
		`	var r *User`,            // 64
		`	if c {`,                 // 65
		`		r = b`,                 // 66
		`	} else {`,               // 67
		`		r = b`,                 // 68
		`	}`,                      // 69
		`	if r == nil {`,          // 70
		`		return 0`,              // 71
		`	}`,                      // 72
		`	if b == nil {`,          // 73: Ineligible (join kept r == b)
		`		return 0`,              // 74
		`	}`,                      // 75
		`	return a.X + b.X + q.X`, // 76
		`}`,                       // 77
		``,                        // 78
		`func ErrorsAsBreaksEq(t *MyErr, err error) int {`, // 79
		`	q := t`,                  // 80
		`	if errors.As(err, &t) {`, // 81
		`		if q == nil {`,          // 82: Eligible (errors.As broke q == t)
		`			return 0`,              // 83
		`		}`,                      // 84
		`		return q.Code + t.Code`, // 85
		`	}`,                       // 86
		`	return 0`,                // 87
		`}`,                        // 88
		``,                         // 89
		`func ClearAndDeleteBreakEq(m map[string]*User, k string) int {`, // 90
		`	u := m[k]`,                       // 91
		`	delete(m, k)`,                    // 92
		`	if u == nil {`,                   // 93
		`		return 0`,                       // 94
		`	}`,                               // 95
		`	if m[k] == nil {`,                // 96: Eligible (delete broke u == m[k])
		`		return 0`,                       // 97
		`	}`,                               // 98
		`	sum := m[k].X`,                   // 99
		`	v := m[k]`,                       // 100
		`	clear(m)`,                        // 101
		`	if v == nil {`,                   // 102
		`		return 0`,                       // 103
		`	}`,                               // 104
		`	if m[k] == nil {`,                // 105: Eligible (clear broke v == m[k])
		`		return 0`,                       // 106
		`	}`,                               // 107
		`	return sum + m[k].X + u.X + v.X`, // 108
		`}`,                                // 109
		``,                                 // 110
		`func PostGuardCopyGuardedIneligible(p *User) int {`, // 111
		`	if p == nil {`, // 112: Ineligible (q := p; if q == nil guards p too!)
		`		return 0`,     // 113
		`	}`,             // 114
		`	q := p`,        // 115
		`	if q == nil {`, // 116: Ineligible (p already guarded q)
		`		return 0`,     // 117
		`	}`,             // 118
		`	return p.X`,    // 119
		`}`,              // 120
		``,               // 121
		`func LoopBackEdgeCopyGuard(n *Node) int {`, // 122
		`	if n == nil {`,    // 123: Eligible, invalidated=false
		`		return 0`,        // 124
		`	}`,                // 125
		`	sum := 0`,         // 126
		`	for {`,            // 127
		`		sum += n.Val`,    // 128
		`		n = n.Next`,      // 129
		`		cur := n`,        // 130
		`		if cur == nil {`, // 131
		`			return sum`,     // 132
		`		}`,               // 133
		`	}`,                // 134
		`}`,                 // 135
		``,                  // 136
		`func MapWriteUnguardedOuterPrefixKeepsMapEligible(req *Req) {`, // 137
		`	req.Headers["a"] = "1"`,  // 138
		`	if req.Headers == nil {`, // 139: Eligible (line 138 only proved req!)
		`		return`,                 // 140
		`	}`,                       // 141
		`	req.Headers["b"] = "2"`,  // 142
		`}`,                        // 143
		``,                         // 144
		`func CommaOkNonStableAndMakeNotInvalidated(m map[string]string, fn func() string) {`, // 145
		`	if m == nil {`,                 // 146: Ineligible (ok == true proves m != nil even for fn())
		`		return`,                       // 147
		`	}`,                             // 148
		`	if _, ok := m[fn()]; ok {`,     // 149
		`		m["x"] = "1"`,                 // 150
		`	}`,                             // 151
		`	m2 := make(map[string]string)`, // 152
		`	if _, ok := m2["k"]; !ok {`,    // 153
		`		if m2 == nil {`,               // 154: Ineligible (!ok does not overwrite make())
		`			return`,                      // 155
		`		}`,                            // 156
		`		m2["k"] = "v"`,                // 157
		`	}`,                             // 158
		`}`,                              // 159
		``,                               // 160
		`func ClosureNilEvidenceMatrix(cond bool) {`, // 161
		`	req1 := &http.Request{}`,                   // 162
		`	h1 := func() {`,                            // 163
		`		if req1 == nil {`,                         // 164: Eligible (nil branch injects localNilEvidence)
		`			return`,                                  // 165
		`		}`,                                        // 166
		`		_ = req1.Method`,                          // 167
		`	}`,                                         // 168
		`	if cond {`,                                 // 169
		`		req1 = newReq()`,                          // 170
		`	} else {`,                                  // 171
		`		req1 = nil`,                               // 172
		`	}`,                                         // 173
		`	h1()`,                                      // 174
		`	var req2 *http.Request`,                    // 175
		`	h2 := func() {`,                            // 176
		`		if req2 == nil {`,                         // 177: Eligible (no post-creation write, retains localNilEvidence)
		`			return`,                                  // 178
		`		}`,                                        // 179
		`		_ = req2.Method`,                          // 180
		`	}`,                                         // 181
		`	h2()`,                                      // 182
		`	var req3 *http.Request`,                    // 183
		`	defer func() {`,                            // 184
		`		if req3 == nil {`,                         // 185: Ineligible (downgraded trusted type by req3 = newReq())
		`			return`,                                  // 186
		`		}`,                                        // 187
		`		_ = req3.Method`,                          // 188
		`	}()`,                                       // 189
		`	req3 = newReq()`,                           // 190
		`}`,                                          // 191
		``,                                           // 192
		`func EnclosingBlockUseViaEqAlias(cond bool, p *User) int {`, // 193
		`	q := p`,         // 194
		`	if cond {`,      // 195
		`		if q == nil {`, // 196: Ineligible (non-dominating branch guard)
		`			return 0`,     // 197
		`		}`,             // 198
		`	}`,              // 199
		`	return p.X`,     // 200
		`}`,               // 201
		``,                // 202
		`func NonPanickingUseViaEqAlias(m map[string]int) int {`, // 207
		`	m2 := m`,        // 208
		`	if m2 == nil {`, // 209: Ineligible (only used in non-panicking op len(m))
		`		return 0`,      // 210
		`	}`,              // 211
		`	return len(m)`,  // 212
		`}`,               // 213
		``,                // 214
		`func ErrorsAsBreaksSubPathEq(t *MyErr, err error) int {`, // 215
		`	if t == nil {`,           // 216
		`		return 0`,               // 217
		`	}`,                       // 218
		`	u := t.Sub`,              // 219
		`	if u == nil {`,           // 220: Eligible (errors.As breaks u == t.Sub!)
		`		return 0`,               // 221
		`	}`,                       // 222
		`	if errors.As(err, &t) {`, // 223
		`		if t.Sub == nil {`,      // 224: Eligible (u == t.Sub was killed by errors.As)
		`			return 0`,              // 225
		`		}`,                      // 226
		`		return t.Sub.X + u.X`,   // 227
		`	}`,                       // 228
		`	return u.X`,              // 229
		`}`,                        // 230
		``,                         // 231
		`func AddrTakenBreaksEqPostGuard(b *Box) int {`, // 232
		`	if b == nil {`,      // 233
		`		return 0`,          // 234
		`	}`,                  // 235
		`	u := b.U`,           // 236
		`	if u == nil {`,      // 237: Eligible (protects u.X; mutateBox breaks u == b.U)
		`		return 0`,          // 238
		`	}`,                  // 239
		`	mutateBox(&b)`,      // 240
		`	if b == nil {`,      // 241
		`		return 0`,          // 242
		`	}`,                  // 243
		`	if b.U == nil {`,    // 244: Eligible (mutateBox(&b) broke u == b.U)
		`		return 0`,          // 245
		`	}`,                  // 246
		`	return b.U.X + u.X`, // 247
		`}`,                   // 248
		``,                    // 249
		`func JoinOneSidedBoolPredBothDirections(c bool, m1, m2 map[string]string) {`, // 250
		`	var ok1 bool`,                  // 251
		`	if c {`,                        // 252
		`		m1 = make(map[string]string)`, // 253
		`		ok1 = true`,                   // 254
		`	} else {`,                      // 255
		`		_, ok1 = m1["k"]`,             // 256
		`	}`,                             // 257
		`	if ok1 {`,                      // 258
		`		if m1 == nil {`,               // 259: Ineligible (m1 proven non-nil across join when ok1)
		`			return`,                      // 260
		`		}`,                            // 261
		`		m1["k"] = "1"`,                // 262
		`	}`,                             // 263
		`	var ok2 bool`,                  // 264
		`	if c {`,                        // 265
		`		_, ok2 = m2["k"]`,             // 266
		`	} else {`,                      // 267
		`		m2 = make(map[string]string)`, // 268
		`		ok2 = true`,                   // 269
		`	}`,                             // 270
		`	if ok2 {`,                      // 271
		`		if m2 == nil {`,               // 272: Ineligible (m2 proven non-nil across join when ok2)
		`			return`,                      // 273
		`		}`,                            // 274
		`		m2["k"] = "2"`,                // 275
		`	}`,                             // 276
		`}`,                              // 277
		``,                               // 278
		`func ParallelAssignInvalidatesOtherLHS(a, b, c *User, box, other *Box) int {`, // 279
		`	if box == nil || other == nil {`,                                             // 280
		`		return 0`,                                                                   // 281
		`	}`,                                                                           // 282
		`	a, a = b, c`,                                                                 // 283: a overwritten at slot 1 -> a != b, a == c
		`	if a == nil {`,                                                               // 284
		`		return 0`,                                                                   // 285
		`	}`,                                                                           // 286
		`	if b == nil {`,                                                               // 287: Eligible (a != b because later LHS overwrote a)
		`		return 0`,                                                                   // 288
		`	}`,                                                                           // 289
		`	box.U, box = c, other`,                                                       // 290: box overwritten -> box.U != c
		`	if box.U == nil {`,                                                           // 291: Eligible (box overwritten at slot 1!)
		`		return 0`,                                                                   // 292
		`	}`,                                                                           // 293
		`	return a.X + b.X + box.U.X`,                                                  // 294
		`}`,                                                                            // 295
		`type RecMap map[string]RecMap`,                                                // 296
		`func MapCommaOkOverwritesOwnBase(m RecMap) {`, // 297
		`	var ok bool`,    // 298
		`	m, ok = m["k"]`, // 299: lhs[0]=m overwrote m, so ok does NOT prove new m != nil!
		`	if ok {`,        // 300
		`		if m == nil {`, // 301: Eligible (ok did NOT prove overwritten m != nil)
		`			return`,       // 302
		`		}`,             // 303
		`		m["x"] = nil`,  // 304
		`	}`,              // 305
		`}`,               // 306
		``,                // 307
		`func LabeledBreakInPostGuardLoop(p *User, flag bool) int {`, // 308
		`	if p == nil {`,            // 309: Eligible (break out of outer loop still reaches p.X)
		`		return 0`,                // 310
		`	}`,                        // 311
		`outer:`,                    // 312
		`	for i := 0; i < 2; i++ {`, // 313
		`		switch {`,                // 314
		`		case flag:`,              // 315
		`			if i == 0 {`,            // 316
		`				break outer`,           // 317
		`			}`,                      // 318
		`		default:`,                // 319
		`			return 0`,               // 320
		`		}`,                       // 321
		`	}`,                        // 322
		`	return p.X`,               // 323
		`}`,                         // 324
		``,                          // 325
		`var _ = []any{loadUser, sink, Box{}, mutateBox}`, // 326
	}, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "edges.go"), edgesSrc)

	targets, ineligible, _, err := findGuardTargets(tmp, []string{"./..."}, nilguard.Config{Strict: true})
	if err != nil {
		t.Fatalf("findGuardTargets(mapclosureedges): %v", err)
	}

	eligibleByLine := make(map[int]guardTarget, len(targets))
	for _, gt := range targets {
		eligibleByLine[gt.site.Line] = gt
	}
	ineligByLine := make(map[int]string, len(ineligible))
	for _, ig := range ineligible {
		ineligByLine[ig.Site.Line] = ig.Reason
	}

	// ParallelSwapPreservesSwappedEq & ParallelSwapSingleGuard:
	if ineligByLine[34] != "subsequent dereference independently nil-guarded" {
		t.Errorf("ParallelSwap a@34 reason = %q, want independently nil-guarded", ineligByLine[34])
	}
	if ineligByLine[37] != "already guarded by dominating nil check" {
		t.Errorf("ParallelSwap y@37 reason = %q, want already guarded by dominating nil check", ineligByLine[37])
	}
	if _, ok := eligibleByLine[40]; !ok {
		t.Errorf("ParallelSwap x@40 expected Eligible; ineligible=%q", ineligByLine[40])
	}
	if _, ok := eligibleByLine[49]; !ok {
		t.Errorf("ParallelSwapSingleGuard a@49 expected Eligible; ineligible=%q", ineligByLine[49])
	}

	// JoinEqIntersection:
	if _, ok := eligibleByLine[65]; !ok {
		t.Errorf("JoinEqIntersection a@65 expected Eligible; ineligible=%q", ineligByLine[65])
	}
	if ineligByLine[77] != "already guarded by dominating nil check" {
		t.Errorf("JoinEqIntersection b@77 reason = %q, want already guarded by dominating nil check", ineligByLine[77])
	}

	// ErrorsAsBreaksEq:
	if _, ok := eligibleByLine[86]; !ok {
		t.Errorf("ErrorsAsBreaksEq q@86 expected Eligible; ineligible=%q", ineligByLine[86])
	}

	// ClearAndDeleteBreakEq:
	if _, ok := eligibleByLine[100]; !ok {
		t.Errorf("ClearAndDeleteBreakEq m[k]@100 expected Eligible; ineligible=%q", ineligByLine[100])
	}
	if _, ok := eligibleByLine[109]; !ok {
		t.Errorf("ClearAndDeleteBreakEq m[k]@109 expected Eligible; ineligible=%q", ineligByLine[109])
	}

	// PostGuardCopyGuardedIneligible:
	if ineligByLine[116] != "subsequent dereference independently nil-guarded" {
		t.Errorf("PostGuardCopyGuarded p@116 reason = %q, want independently nil-guarded", ineligByLine[116])
	}
	if ineligByLine[120] != "already guarded by dominating nil check" {
		t.Errorf("PostGuardCopyGuarded q@120 reason = %q, want already guarded", ineligByLine[120])
	}

	// LoopBackEdgeCopyGuard:
	gtLoop, ok := eligibleByLine[127]
	if !ok {
		t.Errorf("LoopBackEdgeCopyGuard n@127 expected Eligible; ineligible=%q", ineligByLine[127])
	} else if gtLoop.allPostUsesInvalidated() {
		t.Errorf("LoopBackEdgeCopyGuard n@127 unexpectedly invalidated; postUses=%+v", gtLoop.postUses)
	}

	// MapWriteUnguardedOuterPrefixKeepsMapEligible:
	if _, ok := eligibleByLine[143]; !ok {
		t.Errorf("MapWriteUnguardedOuterPrefix req.Headers@143 expected Eligible; ineligible=%q", ineligByLine[143])
	}

	// CommaOkNonStableAndMakeNotInvalidated:
	if ineligByLine[150] != "subsequent dereference independently nil-guarded" {
		t.Errorf("CommaOkNonStable m@150 reason = %q, want independently nil-guarded", ineligByLine[150])
	}
	if ineligByLine[158] != "non-nil origin: make(map...) allocation" {
		t.Errorf("CommaOkMakeNotInvalidated m2@158 reason = %q, want non-nil origin: make(map...) allocation", ineligByLine[158])
	}

	// ClosureNilEvidenceMatrix:
	if _, ok := eligibleByLine[168]; !ok {
		t.Errorf("ClosureNilEvidenceMatrix req1@168 expected Eligible; ineligible=%q", ineligByLine[168])
	}
	if _, ok := eligibleByLine[181]; !ok {
		t.Errorf("ClosureNilEvidenceMatrix req2@181 expected Eligible; ineligible=%q", ineligByLine[181])
	}
	if ineligByLine[189] != "trusted type *net/http.Request" {
		t.Errorf("ClosureNilEvidenceMatrix req3@189 reason = %q, want trusted type *net/http.Request", ineligByLine[189])
	}

	// EnclosingBlockUseViaEqAlias & NonPanickingUseViaEqAlias:
	if ineligByLine[200] != "non-dominating branch guard: sibling path reaches use unguarded" {
		t.Errorf("EnclosingBlockUseViaEqAlias q@200 reason = %q, want non-dominating branch guard", ineligByLine[200])
	}
	if ineligByLine[209] != "only used in non-panicking operation" {
		t.Errorf("NonPanickingUseViaEqAlias m2@209 reason = %q, want only used in non-panicking operation", ineligByLine[209])
	}

	// ErrorsAsBreaksSubPathEq:
	if _, ok := eligibleByLine[220]; !ok {
		t.Errorf("ErrorsAsBreaksSubPathEq u@220 expected Eligible; ineligible=%q", ineligByLine[220])
	}
	if _, ok := eligibleByLine[224]; !ok {
		t.Errorf("ErrorsAsBreaksSubPathEq t.Sub@224 expected Eligible; ineligible=%q", ineligByLine[224])
	}

	// AddrTakenBreaksEqPostGuard:
	if _, ok := eligibleByLine[237]; !ok {
		t.Errorf("AddrTakenBreaksEqPostGuard u@237 expected Eligible; ineligible=%q", ineligByLine[237])
	}
	if _, ok := eligibleByLine[244]; !ok {
		t.Errorf("AddrTakenBreaksEqPostGuard b.U@244 expected Eligible; ineligible=%q", ineligByLine[244])
	}

	// JoinOneSidedBoolPredBothDirections:
	if ineligByLine[259] != "already guarded by dominating nil check" {
		t.Errorf("JoinOneSidedBoolPred m1@259 reason = %q, want already guarded by dominating nil check", ineligByLine[259])
	}
	if ineligByLine[272] != "already guarded by dominating nil check" {
		t.Errorf("JoinOneSidedBoolPred m2@272 reason = %q, want already guarded by dominating nil check", ineligByLine[272])
	}

	// ParallelAssignInvalidatesOtherLHS:
	if _, ok := eligibleByLine[287]; !ok {
		t.Errorf("ParallelAssignInvalidatesOtherLHS b@287 expected Eligible; ineligible=%q", ineligByLine[287])
	}
	if _, ok := eligibleByLine[291]; !ok {
		t.Errorf("ParallelAssignInvalidatesOtherLHS box.U@291 expected Eligible; ineligible=%q", ineligByLine[291])
	}

	// MapCommaOkOverwritesOwnBase:
	if _, ok := eligibleByLine[301]; !ok {
		t.Errorf("MapCommaOkOverwritesOwnBase m@301 expected Eligible; ineligible=%q", ineligByLine[301])
	}

	// LabeledBreakInPostGuardLoop:
	if _, ok := eligibleByLine[309]; !ok {
		t.Errorf("LabeledBreakInPostGuardLoop p@309 expected Eligible; ineligible=%q", ineligByLine[309])
	}
}

func TestCompositeLitAndRangePropagationOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/complitrange\n\ngo 1.24\n")

	srcLines := []string{
		`package complitrange`,
		``,
		`import "net/http"`,
		``,
		`type T struct{ X int }`,
		`type DB struct{ Host string }`,
		`type Config struct {`,
		`	DB    *DB`,
		`	Map   map[string]*T`,
		`	Items []*T`,
		`}`,
		``,
		`func getVal() *T             { return nil }`,
		`func getReq() *http.Request  { return nil }`,
		`func mutatePtr(p **T)        { *p = nil }`,
		`func getSlice() []*T         { return nil }`,
		``,
		// 1. Constant-key map literal elements (elided {}, &T{}, explicit nil, missing key, nested)
		`func MapCompositeLitElements() {`,
		`	m := map[string]*T{"a": {}, "b": &T{}, "c": nil}`,
		`	if m["a"] == nil { // I:map-elided`,
		`		return`,
		`	}`,
		`	_ = m["a"].X`,
		`	if m["b"] == nil { // I:map-addr`,
		`		return`,
		`	}`,
		`	_ = m["b"].X`,
		`	if m["c"] == nil { // E:map-explicit-nil`,
		`		return`,
		`	}`,
		`	_ = m["c"].X`,
		`	if m["missing"] == nil { // E:map-missing-key`,
		`		return`,
		`	}`,
		`	_ = m["missing"].X`,
		`	nm := map[string]map[string]*T{"outer": {"inner": {}}}`,
		`	if nm["outer"]["inner"] == nil { // I:map-nested-elided`,
		`		return`,
		`	}`,
		`	_ = nm["outer"]["inner"].X`,
		`	mc := map[string]*Config{"a": {DB: &DB{}}}`,
		`	if mc["a"].DB == nil { // I:map-elided-struct-field`,
		`		return`,
		`	}`,
		`	_ = mc["a"].DB.Host`,
		`	cfg := &Config{Map: map[string]*T{"a": {}}, Items: []*T{{}}}`,
		`	if cfg.Map["a"] == nil { // I:struct-field-map-elided`,
		`		return`,
		`	}`,
		`	_ = cfg.Map["a"].X`,
		`	if cfg.Items[0] == nil { // I:struct-field-slice-elided`,
		`		return`,
		`	}`,
		`	_ = cfg.Items[0].X`,
		`}`,
		``,
		// 2. Constant-index slice & array literals (elided {}, explicit nil, keyed gap, omitted array index, R-COPY)
		`func SliceAndArrayCompositeLitElements() {`,
		`	xs := []*T{{}, nil}`,
		`	if xs[0] == nil { // I:slice-elided-0`,
		`		return`,
		`	}`,
		`	_ = xs[0].X`,
		`	if xs[1] == nil { // E:slice-nil-1`,
		`		return`,
		`	}`,
		`	_ = xs[1].X`,
		`	arr := [2]*T{&T{}, nil}`,
		`	if arr[0] == nil { // I:array-addr-0`,
		`		return`,
		`	}`,
		`	_ = arr[0].X`,
		`	if arr[1] == nil { // E:array-nil-1`,
		`		return`,
		`	}`,
		`	_ = arr[1].X`,
		`	sparse := []*T{1: {}}`,
		`	if sparse[1] == nil { // I:slice-keyed-1`,
		`		return`,
		`	}`,
		`	_ = sparse[1].X`,
		`	if sparse[0] == nil { // E:slice-keyed-gap-0`,
		`		return`,
		`	}`,
		`	_ = sparse[0].X`,
		`	partialArr := [2]*T{&T{}}`,
		`	if partialArr[0] == nil { // I:array-partial-0`,
		`		return`,
		`	}`,
		`	_ = partialArr[0].X`,
		`	if partialArr[1] == nil { // E:array-omitted-1`,
		`		return`,
		`	}`,
		`	_ = partialArr[1].X`,
		`	p := &T{}`,
		`	copied := []*T{p, getVal()}`,
		`	if copied[0] == nil { // I:slice-copy-nonnil`,
		`		return`,
		`	}`,
		`	_ = copied[0].X`,
		`	if copied[1] == nil { // E:slice-unproven-1`,
		`		return`,
		`	}`,
		`	_ = copied[1].X`,
		`	var zeroReqArr [2]*http.Request`,
		`	if zeroReqArr[0] == nil { // E:zero-trusted-array`,
		`		return`,
		`	}`,
		`	_ = zeroReqArr[0].Method`,
		`}`,
		``,
		// 3. All-non-nil composite-literal ranges (inline + local + CFG join)
		`func AllNonNilCompositeLitRanges(cond bool) {`,
		`	for _, v := range []*T{{}, {}} {`,
		`		if v == nil { // I:inline-slice-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, v := range [2]*T{&T{}, {}} {`,
		`		if v == nil { // I:inline-array-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, v := range map[string]*T{"a": {}, "b": &T{}} {`,
		`		if v == nil { // I:inline-map-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xs := []*T{{}, &T{}}`,
		`	for _, v := range xs {`,
		`		if v == nil { // I:local-slice-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	keyedFull := []*T{1: {}, 0: {}}`,
		`	for _, v := range keyedFull {`,
		`		if v == nil { // I:local-keyed-full-slice-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	arr := [2]*T{{}, &T{}}`,
		`	for _, v := range &arr {`,
		`		if v == nil { // I:local-array-ptr-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	m := map[string]*T{"a": {}}`,
		`	for _, v := range m {`,
		`		if v == nil { // I:local-map-range`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	var joined []*T`,
		`	if cond {`,
		`		joined = []*T{{}}`,
		`	} else {`,
		`		joined = []*T{&T{}}`,
		`	}`,
		`	for _, v := range joined {`,
		`		if v == nil { // I:joined-both-allnonnil`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, r := range []*http.Request{{}, getReq()} {`,
		`		if r == nil { // I:inline-trusted-unproven-range`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`}`,
		``,
		// 4. Negative controls: explicit nil, omitted array index, keyed slice gap, unproven elem, mutations
		`func RangeNegativeControls(cond bool) {`,
		`	for _, v := range []*T{{}, nil} {`,
		`		if v == nil { // E:range-explicit-nil`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, r := range []*http.Request{{}, nil} {`,
		`		if r == nil { // E:range-trusted-explicit-nil`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`	for _, r := range [2]*http.Request{{}} {`,
		`		if r == nil { // E:range-trusted-omitted-array`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`	for _, v := range [2]*T{&T{}} {`,
		`		if v == nil { // E:range-omitted-array`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, v := range []*T{1: {}} {`,
		`		if v == nil { // E:range-keyed-slice-gap`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	for _, v := range []*T{{}, getVal()} {`,
		`		if v == nil { // E:range-unproven-elem`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsMut := []*T{{}, &T{}}`,
		`	xsMut[0] = nil`,
		`	for _, v := range xsMut {`,
		`		if v == nil { // E:range-mutated-elem`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsApp := []*T{{}, &T{}}`,
		`	xsApp = append(xsApp, nil)`,
		`	for _, v := range xsApp {`,
		`		if v == nil { // E:range-appended`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsCopy := []*T{{}, &T{}}`,
		`	copy(xsCopy, getSlice())`,
		`	for _, v := range xsCopy {`,
		`		if v == nil { // E:range-copied`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsClear := []*T{{}, &T{}}`,
		`	clear(xsClear)`,
		`	for _, v := range xsClear {`,
		`		if v == nil { // E:range-cleared`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	mAlias := map[string]*T{"a": {}}`,
		`	mAlias2 := mAlias`,
		`	mAlias2["b"] = nil`,
		`	for _, v := range mAlias {`,
		`		if v == nil { // E:range-map-alias-mutated`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsAddr := []*T{{}, &T{}}`,
		`	mutatePtr(&xsAddr[0])`,
		`	for _, v := range xsAddr {`,
		`		if v == nil { // E:range-addr-elem-mutated`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	xsInLoop := []*T{{}, &T{}}`,
		`	for _, v := range xsInLoop {`,
		`		xsInLoop[0] = nil`,
		`		if v == nil { // E:range-mutated-in-loop`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`	var joinedBad []*T`,
		`	if cond {`,
		`		joinedBad = []*T{{}}`,
		`	} else {`,
		`		joinedBad = []*T{nil}`,
		`	}`,
		`	for _, v := range joinedBad {`,
		`		if v == nil { // E:range-joined-one-nil`,
		`			return`,
		`		}`,
		`		_ = v.X`,
		`	}`,
		`}`,
		``,
		// 5. Post-use collector & loop back-edge integration
		`func PostUseAndLoopBackEdgeCompositeLit(p *T, m map[string]*T, xs []*T) {`,
		`	if p == nil { // I:post-range-eq-guarded`,
		`		return`,
		`	}`,
		`	ys := []*T{{}, &T{}}`,
		`	for _, v := range ys {`,
		`		if p == v {`,
		`			_ = p.X`,
		`		}`,
		`	}`,
		`	if m["a"] == nil { // I:post-map-lit-reassign`,
		`		return`,
		`	}`,
		`	m = map[string]*T{"a": {}}`,
		`	_ = m["a"].X`,
		`	if xs[0] == nil { // I:post-slice-lit-reassign`,
		`		return`,
		`	}`,
		`	xs = []*T{{}}`,
		`	_ = xs[0].X`,
		`}`,
		``,
		`func PostRangeReassignDirect(p *T) {`,
		`	if p == nil { // I:post-range-reassign-direct`,
		`		return`,
		`	}`,
		`	for _, p = range []*T{{}, {}} {`,
		`		_ = p.X`,
		`	}`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "complit.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int // lines after guardMarker line
		target      string
		category    string
	}
	rules := []oracleRule{
		{"E:map-explicit-nil", 3, `m["c"]`, nilguard.CategoryUnguardedPath},
		{"E:map-missing-key", 3, `m["missing"]`, nilguard.CategoryUnguardedPath},
		{"E:slice-nil-1", 3, "xs[1]", nilguard.CategoryUnguardedPath},
		{"E:array-nil-1", 3, "arr[1]", nilguard.CategoryUnguardedPath},
		{"E:slice-keyed-gap-0", 3, "sparse[0]", nilguard.CategoryUnguardedPath},
		{"E:array-omitted-1", 3, "partialArr[1]", nilguard.CategoryUnguardedPath},
		{"E:slice-unproven-1", 3, "copied[1]", nilguard.CategoryUnguardedPath},
		{"E:zero-trusted-array", 3, "zeroReqArr[0]", nilguard.CategoryUnguardedPath},
		{"E:range-explicit-nil", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-trusted-explicit-nil", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:range-trusted-omitted-array", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:range-omitted-array", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-keyed-slice-gap", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-unproven-elem", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-mutated-elem", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-appended", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-copied", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-cleared", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-map-alias-mutated", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-addr-elem-mutated", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-mutated-in-loop", 3, "v", nilguard.CategoryUnguardedPointer},
		{"E:range-joined-one-nil", 3, "v", nilguard.CategoryUnguardedPointer},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "complit_range_oracle",
			Doc:  "independent hand-written policy oracle for composite-lit and range propagation",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: r.category,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(complit): %v", err)
	}

	wantEligibleLines := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligibleLines = append(wantEligibleLines, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligibleLines)

	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	slices.Sort(gotEligibleLines)
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("complit eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("complit report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	ineligByLine := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	wantIneligibleMarkers := []string{
		"I:map-elided",
		"I:map-addr",
		"I:map-nested-elided",
		"I:map-elided-struct-field",
		"I:struct-field-map-elided",
		"I:struct-field-slice-elided",
		"I:slice-elided-0",
		"I:array-addr-0",
		"I:slice-keyed-1",
		"I:array-partial-0",
		"I:slice-copy-nonnil",
		"I:inline-slice-range",
		"I:inline-array-range",
		"I:inline-map-range",
		"I:local-slice-range",
		"I:local-keyed-full-slice-range",
		"I:local-array-ptr-range",
		"I:local-map-range",
		"I:joined-both-allnonnil",
		"I:inline-trusted-unproven-range",
		"I:post-range-eq-guarded",
		"I:post-map-lit-reassign",
		"I:post-slice-lit-reassign",
		"I:post-range-reassign-direct",
	}
	if len(ineligByLine) != len(wantIneligibleMarkers) {
		t.Fatalf("complit Ineligible len = %d, want %d; got=%+v", len(ineligByLine), len(wantIneligibleMarkers), rep.IneligibleGuards)
	}
	for _, m := range wantIneligibleMarkers {
		ln := lineOf(m)
		if _, ok := ineligByLine[ln]; !ok {
			t.Errorf("line %d (%s) expected Ineligible, not found in %+v", ln, m, ineligByLine)
		}
	}
	if got := ineligByLine[lineOf("I:inline-trusted-unproven-range")]; got != "trusted type *net/http.Request" {
		t.Errorf("I:inline-trusted-unproven-range reason = %q, want trusted type *net/http.Request", got)
	}
	if rep.Unsupported != 0 {
		t.Errorf("complit Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestTrustedTypeNilEvidenceOverridesOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/trustedoverrides\n\ngo 1.24\n")

	srcLines := []string{
		`package trustedoverrides`,
		``,
		`import "net/http"`,
		``,
		`var pkgReqInitNil *http.Request = nil`,
		`var pkgReqAssignedNil *http.Request`,
		`var pkgReqClean *http.Request`,
		``,
		`func resetPkgReq() {`,
		`	pkgReqAssignedNil = nil`,
		`}`,
		``,
		`func loadReq() *http.Request { return nil }`,
		``,
		// 1. Post-use (b) nil check overrides trusted type (*http.Request and (*http.Request).URL)
		`func PostUseTrustedOverride(r *http.Request) {`,
		`	if r == nil { // E:post-use-req`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	if r == nil { // I:post-use-req-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func PostUseTrustedURLOverride(r *http.Request) {`,
		`	if r.URL == nil { // E:post-use-url`,
		`		return`,
		`	}`,
		`	_ = r.URL.Path`,
		`	if r.URL == nil { // I:post-use-url-second`,
		`		return`,
		`	}`,
		`	_ = r.URL.Host`,
		`}`,
		``,
		// 2. Disjoint sibling-branch (c) nil check overrides trusted type (exact policy/review example)
		`func SiblingTrustedOverride(r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // E:sibling-first`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	if r == nil { // E:sibling-second`,
		`		return`,
		`	}`,
		`	_ = r.URL`,
		`}`,
		``,
		`func SwitchSiblingTrustedOverride(r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // E:switch-sibling`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	switch r {`,
		`	case nil:`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func UnbranchedPriorTrustedOverride(r *http.Request) {`,
		`	valid := r != nil`,
		`	_ = valid`,
		`	if r == nil { // E:prior-unbranched`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`}`,
		``,
		// 3. Package-level variable nil-evidence overrides trusted type (init nil, assigned nil, copy, closure)
		`func PkgVarInitNilOverride() {`,
		`	if pkgReqInitNil == nil { // E:pkg-init-nil`,
		`		return`,
		`	}`,
		`	_ = pkgReqInitNil.Method`,
		`}`,
		``,
		`func PkgVarAssignedNilOverride() {`,
		`	if pkgReqAssignedNil == nil { // E:pkg-assigned-nil`,
		`		return`,
		`	}`,
		`	_ = pkgReqAssignedNil.Method`,
		`}`,
		``,
		`func PkgVarCopiedNilOverride() {`,
		`	r := pkgReqAssignedNil`,
		`	if r == nil { // E:pkg-copied-nil`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`}`,
		``,
		`func PkgVarClosureNilOverride() {`,
		`	go func() {`,
		`		if pkgReqAssignedNil == nil { // E:pkg-closure-nil`,
		`			return`,
		`		}`,
		`		_ = pkgReqAssignedNil.Method`,
		`	}()`,
		`}`,
		``,
		// 4. Clean negative controls: NO other qualifying check / intervening write / shadowed var / nested closure
		`func CleanTrustedNoOtherCheck(r *http.Request) {`,
		`	if r == nil { // I:clean-trusted`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`}`,
		``,
		`func CleanPkgVarNoNilEvidence() {`,
		`	if pkgReqClean == nil { // I:clean-pkg-var`,
		`		return`,
		`	}`,
		`	_ = pkgReqClean.Method`,
		`}`,
		``,
		`func InterveningWriteBlocksPostUse(r *http.Request) {`,
		`	if r == nil { // I:write-blocks-post-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	r = loadReq()`,
		`	if r == nil { // I:write-blocks-post-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func InterveningWriteBlocksSibling(r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // I:write-blocks-sibling-first`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	r = loadReq()`,
		`	if r == nil { // I:write-blocks-sibling-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func ShadowedVarDoesNotMatchSibling(r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // I:shadowed-outer`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	{`,
		`		r := loadReq()`,
		`		if r == nil { // I:shadowed-inner`,
		`			return`,
		`		}`,
		`		_ = r.Host`,
		`	}`,
		`}`,
		``,
		`func NestedFuncLitCheckDoesNotOverrideOuter(r *http.Request) {`,
		`	if r == nil { // I:nested-lit-outer`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	_ = func() {`,
		`		if r == nil {`,
		`			return`,
		`		}`,
		`	}`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "trusted_overrides.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
		category    string
	}
	rules := []oracleRule{
		{"E:post-use-req", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:post-use-url", 3, "r.URL", nilguard.CategoryIncompleteGuard},
		{"E:sibling-first", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:sibling-second", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:switch-sibling", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:prior-unbranched", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:pkg-init-nil", 3, "pkgReqInitNil", nilguard.CategoryUnguardedPointer},
		{"E:pkg-assigned-nil", 3, "pkgReqAssignedNil", nilguard.CategoryUnguardedPointer},
		{"E:pkg-copied-nil", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:pkg-closure-nil", 3, "pkgReqAssignedNil", nilguard.CategoryUnguardedPointer},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "trusted_overrides_oracle",
			Doc:  "independent hand-written policy oracle for trusted-type local nil-evidence overrides",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: r.category,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(trusted_overrides): %v", err)
	}

	wantEligibleLines := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligibleLines = append(wantEligibleLines, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligibleLines)

	gotEligibleLines := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligibleLines = append(gotEligibleLines, res.Site.Line)
	}
	slices.Sort(gotEligibleLines)
	if !slices.Equal(gotEligibleLines, wantEligibleLines) {
		t.Fatalf("trusted_overrides eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligibleLines, wantEligibleLines, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("trusted_overrides report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f; results=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate, rep.Results)
	}

	wantIneligible := map[int]string{
		lineOf("I:post-use-req-second"):         "already guarded by dominating nil check",
		lineOf("I:post-use-url-second"):         "already guarded by dominating nil check",
		lineOf("I:clean-trusted"):               "trusted type *net/http.Request",
		lineOf("I:clean-pkg-var"):               "trusted type *net/http.Request",
		lineOf("I:write-blocks-post-first"):     "trusted type *net/http.Request",
		lineOf("I:write-blocks-post-second"):    "trusted type *net/http.Request",
		lineOf("I:write-blocks-sibling-first"):  "trusted type *net/http.Request",
		lineOf("I:write-blocks-sibling-second"): "trusted type *net/http.Request",
		lineOf("I:shadowed-outer"):              "trusted type *net/http.Request",
		lineOf("I:shadowed-inner"):              "trusted type *net/http.Request",
		lineOf("I:nested-lit-outer"):            "trusted type *net/http.Request",
		lineOf("I:nested-lit-outer") + 5:        ineligibleNoSubsequentUse,
	}
	gotIneligible := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		gotIneligible[ig.Site.Line] = ig.Reason
	}
	if len(gotIneligible) != len(wantIneligible) {
		t.Fatalf("trusted_overrides Ineligible len = %d, want %d; got=%+v", len(gotIneligible), len(wantIneligible), rep.IneligibleGuards)
	}
	for line, wantReason := range wantIneligible {
		if got := gotIneligible[line]; got != wantReason {
			t.Errorf("trusted_overrides Ineligible line %d (%q) reason = %q, want %q",
				line, strings.TrimSpace(srcLines[line-1]), got, wantReason)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("trusted_overrides Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestCompositeLitPostUseAndInvalidationOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/complitpost\n\ngo 1.24\n")

	srcLines := []string{
		`package post`,
		``,
		`import "net/http"`,
		``,
		`type Item struct{ V int }`,
		`type Box struct{ Sub *Item }`,
		`type Holder struct{ Items []*Item }`,
		`type ReqBox struct{ Req *http.Request }`,
		`type ReqArrHolder struct {`,
		`	Arr    [2]*http.Request`,
		`	Nested [2][2]*http.Request`,
		`	Boxes  [2]ReqBox`,
		`}`,
		``,
		`func getItem() *Item { return nil }`,
		`func getBox() *Box { return nil }`,
		``,
		// 1. Forward-flow star-write invalidations of allElemsNonNil (slice elem, array, map)
		`func StarWriteElemInvalidatesSliceAllElems() {`,
		`	xs := []*Item{{}, {}}`,
		`	p := &xs[0]`,
		`	*p = nil`,
		`	for _, v := range xs {`,
		`		if v == nil { // E:star-slice-elem`,
		`			return`,
		`		}`,
		`		_ = v.V`,
		`	}`,
		`}`,
		``,
		`func StarWriteArrayInvalidatesAllElems() {`,
		`	arr := [2]*Item{{}, {}}`,
		`	ap := &arr`,
		`	*ap = [2]*Item{}`,
		`	for _, v := range arr {`,
		`		if v == nil { // E:star-array`,
		`			return`,
		`		}`,
		`		_ = v.V`,
		`	}`,
		`}`,
		``,
		`func StarWriteMapInvalidatesAllElems() {`,
		`	m := map[string]*Item{"a": {}}`,
		`	mp := &m`,
		`	*mp = nil`,
		`	for _, v := range m {`,
		`		if v == nil { // E:star-map`,
		`			return`,
		`		}`,
		`		_ = v.V`,
		`	}`,
		`}`,
		``,
		// 2. Zero-initialized struct containing fixed arrays of trusted pointers / structs / nested arrays
		`func ZeroStructArrayNilEvidenceOverridesTrusted() {`,
		`	h := ReqArrHolder{}`,
		`	if h.Arr[0] == nil { // E:zero-arr`,
		`		return`,
		`	}`,
		`	_ = h.Arr[0].Method`,
		`}`,
		``,
		`func ZeroStructNestedArrayNilEvidenceOverridesTrusted() {`,
		`	h := ReqArrHolder{}`,
		`	if h.Nested[0][1] == nil { // E:zero-nested-arr`,
		`		return`,
		`	}`,
		`	_ = h.Nested[0][1].Method`,
		`}`,
		``,
		`func ZeroStructArrayOfStructNilEvidenceOverridesTrusted() {`,
		`	h := ReqArrHolder{}`,
		`	if h.Boxes[0].Req == nil { // E:zero-arr-box`,
		`		return`,
		`	}`,
		`	_ = h.Boxes[0].Req.Method`,
		`}`,
		``,
		`func ParamStructArrayTrustedControl(h ReqArrHolder) {`,
		`	if h.Arr[0] == nil { // I:param-arr-trusted`,
		`		return`,
		`	}`,
		`	_ = h.Arr[0].Method`,
		`}`,
		``,
		// 3. Map & slice literals with new(Box), non-const map keys, empty & non-ptr literals
		`func MapNewBoxZeroFieldOverridesOrEligible() {`,
		`	m := map[string]*Box{"a": new(Box)}`,
		`	if m["a"].Sub == nil { // E:map-new-box-sub`,
		`		return`,
		`	}`,
		`	_ = m["a"].Sub.V`,
		`}`,
		``,
		`func SliceNewBoxZeroFieldEligible() {`,
		`	xs := []*Box{new(Box)}`,
		`	if xs[0].Sub == nil { // E:slice-new-box-sub`,
		`		return`,
		`	}`,
		`	_ = xs[0].Sub.V`,
		`}`,
		``,
		`func NonConstKeyMapRangeAllNonNil(k string) {`,
		`	m := map[string]*Item{k: {}}`,
		`	for _, v := range m {`,
		`		if v == nil { // I:dyn-key-map-range`,
		`			return`,
		`		}`,
		`		_ = v.V`,
		`	}`,
		`}`,
		``,
		`func EmptyAndNonPtrCompositeLits(v *Item) {`,
		`	if v == nil { // E:empty-lits-surviving`,
		`		return`,
		`	}`,
		`	for range []int{1, 2} {`,
		`		_ = v.V`,
		`	}`,
		`	for range map[string]*Item{} {`,
		`		_ = v.V`,
		`	}`,
		`	for range []*Item{} {`,
		`		_ = v.V`,
		`	}`,
		`	_ = v.V`,
		`}`,
		``,
		// 4. Post-use composite-literal re-initialization (compositeLitPathGuaranteedNonNil)
		`func PostUseMapReinitKillsUse(m map[string]*Item) {`,
		`	if m["a"] == nil { // I:post-map-reinit`,
		`		return`,
		`	}`,
		`	m = map[string]*Item{"a": {}}`,
		`	_ = m["a"].V`,
		`}`,
		``,
		`func PostUseMapNestedReinitKillsUse() {`,
		`	m := map[string]*Box{"a": {Sub: getItem()}}`,
		`	if m["a"].Sub == nil { // I:post-map-nested-reinit`,
		`		return`,
		`	}`,
		`	m = map[string]*Box{"a": {Sub: &Item{}}}`,
		`	_ = m["a"].Sub.V`,
		`}`,
		``,
		`func PostUseSliceReinitKillsUse(xs []*Item) {`,
		`	if xs[0] == nil { // I:post-slice-reinit`,
		`		return`,
		`	}`,
		`	xs = []*Item{{}}`,
		`	_ = xs[0].V`,
		`}`,
		``,
		`func PostUseSliceNestedReinitKillsUse() {`,
		`	xs := []*Box{{Sub: getItem()}}`,
		`	if xs[0].Sub == nil { // I:post-slice-nested-reinit`,
		`		return`,
		`	}`,
		`	xs = []*Box{{Sub: &Item{}}}`,
		`	_ = xs[0].Sub.V`,
		`}`,
		``,
		`func PostUseArrayReinitKillsUse(arr [2]*Item) {`,
		`	if arr[0] == nil { // I:post-arr-reinit`,
		`		return`,
		`	}`,
		`	arr = [2]*Item{{}, {}}`,
		`	_ = arr[0].V`,
		`}`,
		``,
		// 5. Post-use range over allElemsNonNil containers + post-use invalidations
		`func PostUseRangeOverAllNonNilContainers(v *Item, h *Holder) {`,
		`	p := &Item{}`,
		`	if v == nil { // E:post-range-invalidation`,
		`		return`,
		`	}`,
		`	m := map[string]*Item{"a": {}}`,
		`	for _, x := range m {`,
		`		_ = x.V`,
		`	}`,
		`	delete(m, "a")`,
		`	clear(m)`,
		`	xs := []*Item{{}, {}}`,
		`	xs[0] = nil`,
		`	clear(xs)`,
		`	xs2 := []*Item{{}, {}}`,
		`	xp := &xs2[0]`,
		`	*xp = nil`,
		`	h.Items = []*Item{{}, {}}`,
		`	h.Items[0] = nil`,
		`	arr := [2]*Item{{}, {}}`,
		`	for _, x := range &arr {`,
		`		_ = x.V`,
		`	}`,
		`	for _, x := range []*Item{{}, p} {`,
		`		_ = x.V`,
		`	}`,
		`	for _, x := range []*Item{{}, getItem()} {`,
		`		_ = x`,
		`	}`,
		`	_ = v.V`,
		`}`,
		``,
		`func PostUseMapFieldDeleteAndRange(v *Item, h *struct{ M map[string]*Item }) {`,
		`	if v == nil { // E:post-field-map-delete`,
		`		return`,
		`	}`,
		`	h.M = map[string]*Item{"a": {}}`,
		`	delete(h.M, "a")`,
		`	for _, x := range h.M {`,
		`		_ = x`,
		`	}`,
		`	_ = v.V`,
		`}`,
		``,
		`func PostUseBoxHelper() { _ = getBox() }`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "post_invalidation.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
	}
	rules := []oracleRule{
		{"E:star-slice-elem", 3, "v"},
		{"E:star-array", 3, "v"},
		{"E:star-map", 3, "v"},
		{"E:zero-arr", 3, "h.Arr[0]"},
		{"E:zero-nested-arr", 3, "h.Nested[0][1]"},
		{"E:zero-arr-box", 3, "h.Boxes[0].Req"},
		{"E:map-new-box-sub", 3, `m["a"].Sub`},
		{"E:slice-new-box-sub", 3, "xs[0].Sub"},
		{"E:empty-lits-surviving", 12, "v"},
		{"E:post-range-invalidation", 27, "v"},
		{"E:post-field-map-delete", 8, "v"},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "complit_post_oracle",
			Doc:  "independent oracle for composite-lit post-use and invalidation",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: nilguard.CategoryUnguardedPointer,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(post_invalidation): %v", err)
	}

	wantEligible := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligible = append(wantEligible, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligible)
	gotEligible := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligible = append(gotEligible, res.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("post_invalidation eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("post_invalidation report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate)
	}

	wantIneligible := map[int]string{
		lineOf("I:param-arr-trusted"):        "trusted type *net/http.Request",
		lineOf("I:dyn-key-map-range"):        "non-nil origin: all-non-nil composite literal range",
		lineOf("I:post-map-reinit"):          "reassigned before dereference",
		lineOf("I:post-map-nested-reinit"):   "reassigned before dereference",
		lineOf("I:post-slice-reinit"):        "reassigned before dereference",
		lineOf("I:post-slice-nested-reinit"): "reassigned before dereference",
		lineOf("I:post-arr-reinit"):          "reassigned before dereference",
	}
	if len(rep.IneligibleGuards) != len(wantIneligible) {
		t.Fatalf("post_invalidation Ineligible = %+v, want %v", rep.IneligibleGuards, wantIneligible)
	}
	for _, ig := range rep.IneligibleGuards {
		if want := wantIneligible[ig.Site.Line]; ig.Reason != want {
			t.Errorf("Ineligible line %d reason = %q, want %q", ig.Site.Line, ig.Reason, want)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("post_invalidation Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestTrustedTypeOverridesExtendedOracle(t *testing.T) {
	tmp := t.TempDir()
	writeTestFile(t, filepath.Join(tmp, "go.mod"), "module example.com/trustedext\n\ngo 1.24\n")
	if err := os.MkdirAll(filepath.Join(tmp, "internal", "stretchr", "testify", "require"), 0o755); err != nil {
		t.Fatalf("mkdir require: %v", err)
	}
	if err := os.MkdirAll(filepath.Join(tmp, "internal", "stretchr", "testify", "assert"), 0o755); err != nil {
		t.Fatalf("mkdir assert: %v", err)
	}
	writeTestFile(t, filepath.Join(tmp, "internal", "stretchr", "testify", "require", "require.go"), `package require

type TestingT interface{}

type Assertions struct{ t TestingT }

func New(t TestingT) *Assertions { return &Assertions{t: t} }
func NotNil(t TestingT, obj any) {}
func (a *Assertions) NotNil(obj any) {}
`)
	writeTestFile(t, filepath.Join(tmp, "internal", "stretchr", "testify", "assert", "assert.go"), `package assert

type TestingT interface{}

func NotNil(t TestingT, obj any) bool { return obj != nil }
`)

	srcLines := []string{
		`package trustedext`,
		``,
		`import (`,
		`	"errors"`,
		`	"net/http"`,
		``,
		`	"example.com/trustedext/internal/stretchr/testify/assert"`,
		`	"example.com/trustedext/internal/stretchr/testify/require"`,
		`)`,
		``,
		`type ReqHolder struct{ Req *http.Request }`,
		``,
		`func (h *ReqHolder) Reset() { h.Req = nil }`,
		`func mutateReq(r **http.Request) { *r = nil }`,
		`func loadReq() *http.Request { return nil }`,
		``,
		// 1. testify require/assert qualifying nil checks override trusted type; bare assert does not
		`func RequireNotNilPostUseOverrides(t require.TestingT, r *http.Request) {`,
		`	if r == nil { // E:require-post`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	require.NotNil(t, r)`,
		`}`,
		``,
		`func RequireReceiverNotNilSiblingOverrides(t require.TestingT, r *http.Request, fast bool) {`,
		`	if fast {`,
		`		if r == nil { // E:require-recv-sibling`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`		return`,
		`	}`,
		`	req := require.New(t)`,
		`	req.NotNil(r)`,
		`}`,
		``,
		`func AssertCondPostUseOverrides(t assert.TestingT, r *http.Request) {`,
		`	if r == nil { // E:assert-cond-post`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	if assert.NotNil(t, r) {`,
		`		_ = r.Host`,
		`	}`,
		`}`,
		``,
		`func BareAssertDoesNotOverrideTrusted(t assert.TestingT, r *http.Request) {`,
		`	if r == nil { // I:bare-assert`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	assert.NotNil(t, r)`,
		`}`,
		``,
		// 2. Must-equal alias post-use check overrides; intervening write to alias blocks override
		`func AliasPostUseOverridesTrusted(r *http.Request) {`,
		`	alias := r`,
		`	if r == nil { // E:alias-post`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	if alias == nil { // I:alias-post-second`,
		`		return`,
		`	}`,
		`	_ = alias.Host`,
		`}`,
		``,
		`func AliasWriteBlocksPostUse(r *http.Request) {`,
		`	alias := r`,
		`	if r == nil { // I:alias-write-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	alias = loadReq()`,
		`	if alias == nil { // I:alias-write-second`,
		`		return`,
		`	}`,
		`	_ = alias.Host`,
		`}`,
		``,
		// 3. Intervening write blockers in cfgNodeWritesPath & cfgBlockRangeHasWrite
		`func ClearSliceBlocksPostUse(xs []*http.Request) {`,
		`	if xs[0] == nil { // I:clear-blocks-first`,
		`		return`,
		`	}`,
		`	_ = xs[0].Method`,
		`	clear(xs)`,
		`	if xs[0] == nil { // E:clear-sets-nil`,
		`		return`,
		`	}`,
		`	_ = xs[0].Host`,
		`}`,
		``,
		`func AddrArgCallBlocksPostUse(r *http.Request) {`,
		`	if r == nil { // I:addr-arg-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	mutateReq(&r)`,
		`	if r == nil { // I:addr-arg-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
		``,
		`func MethodRecvBlocksPostUse(h ReqHolder) {`,
		`	if h.Req == nil { // I:method-recv-first`,
		`		return`,
		`	}`,
		`	_ = h.Req.Method`,
		`	h.Reset()`,
		`	if h.Req == nil { // I:method-recv-second`,
		`		return`,
		`	}`,
		`	_ = h.Req.Host`,
		`}`,
		``,
		`func IncDecIndexBlocksPostUse(xs []*http.Request, i int) {`,
		`	if xs[i] == nil { // I:incdec-first`,
		`		return`,
		`	}`,
		`	_ = xs[i].Method`,
		`	i++`,
		`	if xs[i] == nil { // I:incdec-second`,
		`		return`,
		`	}`,
		`	_ = xs[i].Host`,
		`}`,
		``,
		`func RangeLoopWriteBlocksPostUse(r *http.Request, reqs []*http.Request) {`,
		`	if r == nil { // I:range-write-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	for _, r = range reqs {`,
		`		if r == nil { // I:range-write-second`,
		`			return`,
		`		}`,
		`		_ = r.Host`,
		`	}`,
		`}`,
		``,
		`func ErrorsAsBlocksPostUse(err error, r *http.Request) {`,
		`	if r == nil { // I:errors-as-first`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`	var target any`,
		`	_ = errors.As(err, &r)`,
		`	_ = target`,
		`	if r == nil { // I:errors-as-second`,
		`		return`,
		`	}`,
		`	_ = r.Host`,
		`}`,
	}
	src := strings.Join(srcLines, "\n") + "\n"
	writeTestFile(t, filepath.Join(tmp, "trusted_overrides_ext.go"), src)

	lineOf := func(marker string) int {
		for i, line := range srcLines {
			if strings.Contains(line, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
		category    string
	}
	rules := []oracleRule{
		{"E:require-post", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:require-recv-sibling", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:assert-cond-post", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:alias-post", 3, "r", nilguard.CategoryIncompleteGuard},
		{"E:clear-sets-nil", 3, "xs[0]", nilguard.CategoryUnguardedPointer},
	}

	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "trusted_ext_oracle",
			Doc:  "independent oracle for extended trusted-type overrides",
			Run: func(pass *analysis.Pass) (any, error) {
				for _, f := range pass.Files {
					tf := pass.Fset.File(f.Pos())
					if tf == nil {
						continue
					}
					mutatedLines := make(map[int]bool)
					ast.Inspect(f, func(n ast.Node) bool {
						if ifStmt, ok := n.(*ast.IfStmt); ok {
							if id, isID := ifStmt.Cond.(*ast.Ident); isID && id.Name == "false" {
								mutatedLines[tf.Line(ifStmt.Pos())] = true
							}
						}
						return true
					})
					for _, r := range rules {
						gl := lineOf(r.guardMarker)
						if mutatedLines[gl] {
							diagLine := gl + r.diagOffset
							colOff := strings.Index(srcLines[diagLine-1], r.target+".")
							if colOff < 0 {
								t.Fatalf("deref %q not found on line %d (%q)", r.target+".", diagLine, srcLines[diagLine-1])
							}
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(diagLine) + token.Pos(colOff),
								Category: r.category,
								Message:  fmt.Sprintf("unguarded use of %q", r.target),
							})
						}
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(tmp, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(trusted_overrides_ext): %v", err)
	}

	wantEligible := make([]int, 0, len(rules))
	for _, r := range rules {
		wantEligible = append(wantEligible, lineOf(r.guardMarker))
	}
	slices.Sort(wantEligible)
	gotEligible := make([]int, 0, len(rep.Results))
	for _, res := range rep.Results {
		gotEligible = append(gotEligible, res.Site.Line)
	}
	slices.Sort(gotEligible)
	if !slices.Equal(gotEligible, wantEligible) {
		t.Fatalf("trusted_overrides_ext eligible lines = %v, want %v\nineligible=%+v\nunsupported=%v",
			gotEligible, wantEligible, rep.IneligibleGuards, rep.UnsupportedByReason)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 ||
		rep.BaselineConflicts != 0 || rep.Errors != 0 || rep.RecallRate != 1.0 {
		t.Fatalf("trusted_overrides_ext report = Total:%d Detected:%d Missed:%d Conflicts:%d Errors:%d Recall:%.2f",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, rep.RecallRate)
	}

	wantIneligible := map[int]string{
		lineOf("I:bare-assert"):        "trusted type *net/http.Request",
		lineOf("I:alias-post-second"):  "already guarded by dominating nil check",
		lineOf("I:alias-write-first"):  "trusted type *net/http.Request",
		lineOf("I:alias-write-second"): "trusted type *net/http.Request",
		lineOf("I:clear-blocks-first"): "trusted type *net/http.Request",
		lineOf("I:addr-arg-first"):     "trusted type *net/http.Request",
		lineOf("I:addr-arg-second"):    "trusted type *net/http.Request",
		lineOf("I:method-recv-first"):  "trusted type *net/http.Request",
		lineOf("I:method-recv-second"): "trusted type *net/http.Request",
		lineOf("I:incdec-first"):       "trusted type *net/http.Request",
		lineOf("I:incdec-second"):      "trusted type *net/http.Request",
		lineOf("I:range-write-first"):  "trusted type *net/http.Request",
		lineOf("I:range-write-second"): "trusted type *net/http.Request",
		lineOf("I:errors-as-first"):    "trusted type *net/http.Request",
		lineOf("I:errors-as-second"):   "trusted type *net/http.Request",
	}
	if len(rep.IneligibleGuards) != len(wantIneligible) {
		t.Fatalf("trusted_overrides_ext Ineligible len = %d, want %d; got=%+v",
			len(rep.IneligibleGuards), len(wantIneligible), rep.IneligibleGuards)
	}
	for _, ig := range rep.IneligibleGuards {
		if want := wantIneligible[ig.Site.Line]; ig.Reason != want {
			t.Errorf("Ineligible line %d (%q) reason = %q, want %q",
				ig.Site.Line, strings.TrimSpace(srcLines[ig.Site.Line-1]), ig.Reason, want)
		}
	}
	if rep.Unsupported != 0 {
		t.Errorf("trusted_overrides_ext Unsupported = %d (%v), want 0", rep.Unsupported, rep.UnsupportedByReason)
	}
}

func TestRangeDefiniteAssignAndMakeSliceZeroNilEvidence(t *testing.T) {
	dir := t.TempDir()
	writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/rangemake\n\ngo 1.25\n")

	lines := []string{
		`package rangemake`,
		``,
		`import "net/http"`,
		``,
		`type ReqHolder struct{ Req *http.Request }`,
		`type ReqSliceHolder struct{ Items []*http.Request }`,
		`func populateReqs(xs []*http.Request) { _ = xs }`,
		``,
		// 1. Range-header definite overwrite resets stale localNilEvidence on bare var, field, and index!
		`func RangeHeaderResetsVarNilEvidence(reqs []*http.Request) {`,
		`	var r *http.Request`,
		`	for _, r = range reqs {`,
		`		if r == nil { // I:range-var-trusted`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`}`,
		``,
		`func RangeHeaderResetsFieldAndIndexNilEvidence(reqs []*http.Request) {`,
		`	h := ReqHolder{}`,
		`	for _, h.Req = range reqs {`,
		`		if h.Req == nil { // I:range-field-trusted`,
		`			return`,
		`		}`,
		`		_ = h.Req.Method`,
		`	}`,
		`	var arr [2]*http.Request`,
		`	for _, arr[0] = range reqs {`,
		`		if arr[0] == nil { // I:range-idx-trusted`,
		`			return`,
		`		}`,
		`		_ = arr[0].Method`,
		`	}`,
		`}`,
		``,
		// 2. Contrast: 0-iteration exit preserves pre-loop var nil-evidence!
		`func RangeZeroIterExitPreservesPreLoopNilEvidence(reqs []*http.Request) {`,
		`	var r *http.Request`,
		`	for _, r = range reqs {`,
		`		_ = r`,
		`	}`,
		`	if r == nil { // E:range-zero-exit`,
		`		return`,
		`	}`,
		`	_ = r.Method`,
		`}`,
		``,
		// 3. Contrast: range over nil-containing literal still seeds localNilEvidence!
		`func RangeOverNilLitSeedsNilEvidence() {`,
		`	var r *http.Request`,
		`	for _, r = range []*http.Request{nil} {`,
		`		if r == nil { // E:range-nil-lit`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`}`,
		``,
		// 4. make([]*http.Request, n) / make([]*http.Request, n, cap) / make([]*http.Request, 3)
		//    seeds zero-value element localNilEvidence!
		`func MakeSliceSeedsZeroNilEvidence(n, capN, i int, req *http.Request) {`,
		`	items := make([]*http.Request, n)`,
		`	if items[0] == nil { // E:make-n-idx0`,
		`		return`,
		`	}`,
		`	_ = items[0].Method`,
		`	itemsCap := make([]*http.Request, n, capN)`,
		`	if itemsCap[i] == nil { // E:make-ncap-idxi`,
		`		return`,
		`	}`,
		`	_ = itemsCap[i].Method`,
		`	itemsConst := make([]*http.Request, 3)`,
		`	if itemsConst[1] == nil { // E:make-const3`,
		`		return`,
		`	}`,
		`	_ = itemsConst[1].Method`,
		`	itemsCopy := make([]*http.Request, n)`,
		`	rCopy := itemsCopy[0]`,
		`	if rCopy == nil { // E:make-copy-r`,
		`		return`,
		`	}`,
		`	_ = rCopy.Method`,
		`	itemsRange := make([]*http.Request, n)`,
		`	for _, r := range itemsRange {`,
		`		if r == nil { // E:make-range`,
		`			return`,
		`		}`,
		`		_ = r.Method`,
		`	}`,
		`	itemsStruct := make([]ReqHolder, n)`,
		`	if itemsStruct[0].Req == nil { // E:make-struct-elem`,
		`		return`,
		`	}`,
		`	_ = itemsStruct[0].Req.Method`,
		`	itemsArr := make([][2]*http.Request, n)`,
		`	if itemsArr[0][0] == nil { // E:make-arr-elem`,
		`		return`,
		`	}`,
		`	_ = itemsArr[0][0].Method`,
		`	_ = make([][0]*http.Request, n)`,
		`	_ = make([]int, n)`,
		`	itemsLen := make([]*http.Request, n)`,
		`	if len(itemsLen) == 0 {`,
		`		return`,
		`	}`,
		`	if itemsLen[0] == nil { // E:make-after-len`,
		`		return`,
		`	}`,
		`	_ = itemsLen[0].Method`,
		`	itemsComp := ReqSliceHolder{Items: make([]*http.Request, n)}`,
		`	if itemsComp.Items[0] == nil { // E:make-in-comp`,
		`		return`,
		`	}`,
		`	_ = itemsComp.Items[0].Method`,
		`	itemsOverwrite := make([]*http.Request, n)`,
		`	itemsOverwrite[0] = req`,
		`	if itemsOverwrite[0] == nil { // I:make-overwritten-0`,
		`		return`,
		`	}`,
		`	_ = itemsOverwrite[0].Method`,
		`	if itemsOverwrite[1] == nil { // E:make-unwritten-1`,
		`		return`,
		`	}`,
		`	_ = itemsOverwrite[1].Method`,
		`	itemsZero := make([]*http.Request, 0, n)`,
		`	if itemsZero[0] == nil { // I:make-len0`,
		`		return`,
		`	}`,
		`	_ = itemsZero[0].Method`,
		`	itemsPop := make([]*http.Request, n)`,
		`	populateReqs(itemsPop)`,
		`	if itemsPop[0] == nil { // I:make-populated`,
		`		return`,
		`	}`,
		`	_ = itemsPop[0].Method`,
		`}`,
	}
	src := strings.Join(lines, "\n") + "\n"
	writeTestFile(t, filepath.Join(dir, "rangemake.go"), src)

	lineOf := func(marker string) int {
		for i, l := range lines {
			if strings.Contains(l, marker) {
				return i + 1
			}
		}
		t.Fatalf("marker %q not found", marker)
		return 0
	}

	type oracleRule struct {
		guardMarker string
		diagOffset  int
		target      string
		category    string
	}
	rules := []oracleRule{
		{"E:range-zero-exit", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:range-nil-lit", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:make-n-idx0", 3, "items[0]", nilguard.CategoryUnguardedPath},
		{"E:make-ncap-idxi", 3, "itemsCap[i]", nilguard.CategoryUnguardedPath},
		{"E:make-const3", 3, "itemsConst[1]", nilguard.CategoryUnguardedPath},
		{"E:make-copy-r", 3, "rCopy", nilguard.CategoryUnguardedPointer},
		{"E:make-range", 3, "r", nilguard.CategoryUnguardedPointer},
		{"E:make-struct-elem", 3, "itemsStruct[0].Req", nilguard.CategoryUnguardedPath},
		{"E:make-arr-elem", 3, "itemsArr[0][0]", nilguard.CategoryUnguardedPath},
		{"E:make-after-len", 3, "itemsLen[0]", nilguard.CategoryUnguardedPath},
		{"E:make-in-comp", 3, "itemsComp.Items[0]", nilguard.CategoryUnguardedPath},
		{"E:make-unwritten-1", 3, "itemsOverwrite[1]", nilguard.CategoryUnguardedPath},
	}

	// Build an independent oracle analyzer that reports each rule's deref iff its guard was mutated to `if false`.
	oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
		return &analysis.Analyzer{
			Name: "rangemake_oracle",
			Doc:  "independent oracle for range-header and make([]*T, n) tests",
			Run: func(pass *analysis.Pass) (any, error) {
				deleted := make(map[int]bool)
				for _, f := range pass.Files {
					ast.Inspect(f, func(n ast.Node) bool {
						ifStmt, ok := n.(*ast.IfStmt)
						if !ok {
							return true
						}
						if id, isID := unwrapParens(ifStmt.Cond).(*ast.Ident); isID && id.Name == "false" {
							deleted[pass.Fset.Position(ifStmt.Pos()).Line] = true
						}
						return true
					})
				}
				for _, r := range rules {
					gl := lineOf(r.guardMarker)
					if !deleted[gl] {
						continue
					}
					dl := gl + r.diagOffset
					for _, f := range pass.Files {
						ast.Inspect(f, func(n ast.Node) bool {
							sel, ok := n.(*ast.SelectorExpr)
							if !ok || sel.Sel.Name != "Method" {
								return true
							}
							if pass.Fset.Position(sel.Pos()).Line == dl {
								pass.Report(analysis.Diagnostic{
									Pos:      sel.Pos(),
									Category: r.category,
									Message:  fmt.Sprintf("pointer %q may be nil", r.target),
								})
							}
							return true
						})
					}
				}
				return nil, nil
			},
		}, nil
	}

	rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
	if err != nil {
		t.Fatalf("runGuardDeletionPackages(rangemake): %v", err)
	}
	if rep.TotalGuards != len(rules) || rep.Detected != len(rules) || rep.Missed != 0 || rep.BaselineConflicts != 0 || rep.Errors != 0 {
		t.Fatalf("rangemake recall: total=%d detected=%d missed=%d conflicts=%d errors=%d (want total=%d detected=%d); inelig=%+v",
			rep.TotalGuards, rep.Detected, rep.Missed, rep.BaselineConflicts, rep.Errors, len(rules), len(rules), rep.IneligibleGuards)
	}
	ineligByLine := make(map[int]string, len(rep.IneligibleGuards))
	for _, ig := range rep.IneligibleGuards {
		ineligByLine[ig.Site.Line] = ig.Reason
	}
	for _, m := range []string{
		"I:range-var-trusted", "I:range-field-trusted", "I:range-idx-trusted",
		"I:make-overwritten-0", "I:make-len0", "I:make-populated",
	} {
		ln := lineOf(m)
		if got := ineligByLine[ln]; got != "trusted type *net/http.Request" {
			t.Errorf("%s (line %d) reason = %q, want %q", m, ln, got, "trusted type *net/http.Request")
		}
	}
}

func TestPR11FinalReviewFixesSuite(t *testing.T) {
	t.Run("1. Visible may-alias writes, copy, non-fresh append, demoted map/ptr links, and map derivation chains follow RHS kills", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item1rhs\n\ngo 1.25\n")
		lines := []string{
			`package item1rhs`,
			``,
			`type T struct{ X int }`,
			`type Mutex struct{}`,
			`func (m *Mutex) Lock() {}`,
			`type Inner struct{ arr [2]*T }`,
			`type Svc struct {`,
			`	mu Mutex`,
			`	m  map[string]*T`,
			`	p  *Inner`,
			`}`,
			`func makeItem() *T          { return nil }`,
			`func lookup() *T            { return nil }`,
			`func getT() (*T, error)     { return &T{X: 1}, nil }`,
			``,
			// 1. copy(items, src): post-use invalidated=true + re-guard Eligible; guaranteed non-nil src preserves.
			`func CopyPostAndReguard(items, src []*T) {`,
			`	if items[0] == nil { // INV:copy-post`,
			`		return`,
			`	}`,
			`	copy(items, src)`,
			`	_ = items[0].X // B:copy-post`,
			`}`,
			`func CopyReguardEligible(items, src []*T) {`,
			`	if items[0] == nil {`,
			`		return`,
			`	}`,
			`	copy(items, src)`,
			`	if items[0] == nil { // E:copy-reguard`,
			`		return`,
			`	}`,
			`	_ = items[0].X`,
			`}`,
			`func CopyGuaranteedNonNilPreserves(items []*T) {`,
			`	if items[0] == nil { // E:copy-nonnil-post`,
			`		return`,
			`	}`,
			`	copy(items, []*T{&T{}})`,
			`	_ = items[0].X`,
			`}`,
			`func CopyGuaranteedNonNilReguardIneligible(items []*T) {`,
			`	if items[0] == nil {`,
			`		return`,
			`	}`,
			`	copy(items, []*T{&T{}})`,
			`	if items[0] == nil { // I:copy-nonnil-reguard`,
			`		return`,
			`	}`,
			`	_ = items[0].X`,
			`}`,
			``,
			// 2. ys := items[:1]; ys[0] = nil: post-use invalidated=true + re-guard Eligible.
			`func SubSliceNilPost(items []*T) {`,
			`	if items[0] == nil { // INV:subslice-nil-post`,
			`		return`,
			`	}`,
			`	ys := items[:1]`,
			`	ys[0] = nil`,
			`	_ = items[0].X // B:subslice-nil-post`,
			`}`,
			`func SubSliceNilReguard(items []*T) {`,
			`	if items[0] == nil {`,
			`		return`,
			`	}`,
			`	ys := items[:1]`,
			`	ys[0] = nil`,
			`	if items[0] == nil { // E:subslice-nil-reguard`,
			`		return`,
			`	}`,
			`	_ = items[0].X`,
			`}`,
			``,
			// 3. ys := items[:1]; ys[0] = makeItem(): post-use invalidated=true + re-guard Eligible.
			`func SubSliceUnprovenPost(items []*T) {`,
			`	if items[0] == nil { // INV:subslice-unproven-post`,
			`		return`,
			`	}`,
			`	ys := items[:1]`,
			`	ys[0] = makeItem()`,
			`	_ = items[0].X // B:subslice-unproven-post`,
			`}`,
			`func SubSliceUnprovenReguard(items []*T) {`,
			`	if items[0] == nil {`,
			`		return`,
			`	}`,
			`	ys := items[:1]`,
			`	ys[0] = makeItem()`,
			`	if items[0] == nil { // E:subslice-unproven-reguard`,
			`		return`,
			`	}`,
			`	_ = items[0].X`,
			`}`,
			``,
			// 4. ys := items[:1]; ys[0] = &T{}: post-use invalidated=false + re-guard Ineligible; soft RHS preserves soft.
			`func SubSliceNonNilPost(items []*T) {`,
			`	if items[0] == nil { // E:subslice-nonnil-post`,
			`		return`,
			`	}`,
			`	ys := items[:1]`,
			`	ys[0] = &T{}`,
			`	_ = items[0].X`,
			`}`,
			`func SubSliceNonNilReguard(items []*T, other *T) {`,
			`	if items[0] == nil {`,
			`		return`,
			`	}`,
			`	ys := items[:1]`,
			`	ys[0] = &T{}`,
			`	if items[0] == nil { // I:subslice-nonnil-reguard`,
			`		if other == nil { // I:subslice-nonnil-hard-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = items[0].X`,
			`}`,
			`func SubSliceSoftNonNilPreservesSoft(items []*T, other *T) {`,
			`	sv, err := getT()`,
			`	if err != nil {`,
			`		return`,
			`	}`,
			`	if items[0] == nil {`,
			`		return`,
			`	}`,
			`	ys := items[:1]`,
			`	ys[0] = sv`,
			`	if items[0] == nil { // I:subslice-soft-reguard`,
			`		if other == nil { // E:subslice-soft-not-pruned`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = items[0].X`,
			`}`,
			``,
			// 4b. Non-fresh append on derivedBacking parent: unproven/nil kills & invalidates, &T{} preserves.
			`func DerivedAppendUnprovenPost(items []*T) {`,
			`	if items[0] == nil { // INV:append-unproven-post`,
			`		return`,
			`	}`,
			`	ys := items[:0]`,
			`	_ = append(ys, makeItem())`,
			`	_ = items[0].X // B:append-unproven-post`,
			`}`,
			`func DerivedAppendUnprovenReguard(items []*T) {`,
			`	if items[0] == nil {`,
			`		return`,
			`	}`,
			`	ys := items[:0]`,
			`	_ = append(ys, makeItem())`,
			`	if items[0] == nil { // E:append-unproven-reguard`,
			`		return`,
			`	}`,
			`	_ = items[0].X`,
			`}`,
			`func DerivedAppendNonNilPost(items []*T) {`,
			`	if items[0] == nil { // E:append-nonnil-post`,
			`		return`,
			`	}`,
			`	ys := items[:0]`,
			`	_ = append(ys, &T{})`,
			`	_ = items[0].X`,
			`}`,
			``,
			// 5. Demoted map link: m := s.m; s.mu.Lock(); m[k] = nil / lookup() / &T{}.
			`func DemotedMapWriteNilPost(s *Svc, k string) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	if s.m[k] == nil { // INV:demoted-map-nil-post`,
			`		return`,
			`	}`,
			`	m := s.m`,
			`	s.mu.Lock()`,
			`	m[k] = nil`,
			`	_ = s.m[k].X // B:demoted-map-nil-post`,
			`}`,
			`func DemotedMapWriteNilReguard(s *Svc, k string) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	if s.m[k] == nil {`,
			`		return`,
			`	}`,
			`	m := s.m`,
			`	s.mu.Lock()`,
			`	m[k] = nil`,
			`	if s.m[k] == nil { // E:demoted-map-nil-reguard`,
			`		return`,
			`	}`,
			`	_ = s.m[k].X`,
			`}`,
			`func DemotedMapWriteUnprovenPostAndReguard(s *Svc, k string) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	if s.m[k] == nil { // INV:demoted-map-unproven-post`,
			`		return`,
			`	}`,
			`	m := s.m`,
			`	s.mu.Lock()`,
			`	m[k] = lookup()`,
			`	_ = s.m[k].X // B:demoted-map-unproven-post`,
			`}`,
			`func DemotedMapWriteUnprovenReguard(s *Svc, k string) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	if s.m[k] == nil {`,
			`		return`,
			`	}`,
			`	m := s.m`,
			`	s.mu.Lock()`,
			`	m[k] = lookup()`,
			`	if s.m[k] == nil { // E:demoted-map-unproven-reguard`,
			`		return`,
			`	}`,
			`	_ = s.m[k].X`,
			`}`,
			`func DemotedMapWriteNonNilPreserves(s *Svc, k string) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	if s.m[k] == nil { // E:demoted-map-nonnil-post`,
			`		return`,
			`	}`,
			`	m := s.m`,
			`	s.mu.Lock()`,
			`	m[k] = &T{}`,
			`	_ = s.m[k].X`,
			`}`,
			`func DemotedMapWriteNonNilReguard(s *Svc, k string) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	if s.m[k] == nil {`,
			`		return`,
			`	}`,
			`	m := s.m`,
			`	s.mu.Lock()`,
			`	m[k] = &T{}`,
			`	if s.m[k] == nil { // I:demoted-map-nonnil-reguard`,
			`		return`,
			`	}`,
			`	_ = s.m[k].X`,
			`}`,
			``,
			// 6. Demoted map link delete(m, k): post-use invalidated=true + re-guard Eligible.
			`func DemotedMapDeletePost(s *Svc, k string) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	if s.m[k] == nil { // INV:demoted-map-del-post`,
			`		return`,
			`	}`,
			`	m := s.m`,
			`	s.mu.Lock()`,
			`	delete(m, k)`,
			`	_ = s.m[k].X // B:demoted-map-del-post`,
			`}`,
			`func DemotedMapDeleteReguard(s *Svc, k string) {`,
			`	if s == nil {`,
			`		return`,
			`	}`,
			`	if s.m[k] == nil {`,
			`		return`,
			`	}`,
			`	m := s.m`,
			`	s.mu.Lock()`,
			`	delete(m, k)`,
			`	if s.m[k] == nil { // E:demoted-map-del-reguard`,
			`		return`,
			`	}`,
			`	_ = s.m[k].X`,
			`}`,
			``,
			// 6b. Demoted pointer link to array field: p := s.p; s.mu.Lock(); p.arr[0] = nil.
			`func DemotedPtrArrWritePost(s *Svc) {`,
			`	if s == nil || s.p == nil {`,
			`		return`,
			`	}`,
			`	if s.p.arr[0] == nil { // INV:demoted-ptr-arr-post`,
			`		return`,
			`	}`,
			`	p := s.p`,
			`	s.mu.Lock()`,
			`	p.arr[0] = nil`,
			`	_ = s.p.arr[0].X // B:demoted-ptr-arr-post`,
			`}`,
			`func DemotedPtrArrWriteReguard(s *Svc) {`,
			`	if s == nil || s.p == nil {`,
			`		return`,
			`	}`,
			`	if s.p.arr[0] == nil {`,
			`		return`,
			`	}`,
			`	p := s.p`,
			`	s.mu.Lock()`,
			`	p.arr[0] = nil`,
			`	if s.p.arr[0] == nil { // E:demoted-ptr-arr-reguard`,
			`		return`,
			`	}`,
			`	_ = s.p.arr[0].X`,
			`}`,
			``,
			// 7. Map derivation chain across branch: m2 := m; if c { m2 = other }; delete(m2, k); _ = m[k].X.
			`func MapDerivationChainDeletePost(m, other map[string]*T, k string, c bool) {`,
			`	if m[k] == nil { // INV:map-chain-del-post`,
			`		return`,
			`	}`,
			`	m2 := m`,
			`	if c {`,
			`		m2 = other`,
			`	}`,
			`	delete(m2, k)`,
			`	_ = m[k].X // B:map-chain-del-post`,
			`}`,
			`func MapDerivationChainDeleteReguard(m, other map[string]*T, k string, c bool) {`,
			`	if m[k] == nil {`,
			`		return`,
			`	}`,
			`	m2 := m`,
			`	if c {`,
			`		m2 = other`,
			`	}`,
			`	delete(m2, k)`,
			`	if m[k] == nil { // E:map-chain-del-reguard`,
			`		return`,
			`	}`,
			`	_ = m[k].X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "item1rhs.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		invMarkers := []string{
			"INV:copy-post",
			"INV:subslice-nil-post",
			"INV:subslice-unproven-post",
			"INV:append-unproven-post",
			"INV:demoted-map-nil-post",
			"INV:demoted-map-unproven-post",
			"INV:demoted-map-del-post",
			"INV:demoted-ptr-arr-post",
			"INV:map-chain-del-post",
		}
		for _, m := range invMarkers {
			ln := lineOf(m)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) missing from targets (inelig=%q)", m, ln, ineligByLine[ln])
				continue
			}
			if !gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=true, got %+v", m, ln, gt.postUses)
			}
		}

		eligCleanMarkers := []string{
			"E:copy-reguard",
			"E:copy-nonnil-post",
			"E:subslice-nil-reguard",
			"E:subslice-unproven-reguard",
			"E:subslice-nonnil-post",
			"E:subslice-soft-not-pruned",
			"E:append-unproven-reguard",
			"E:append-nonnil-post",
			"E:demoted-map-nil-reguard",
			"E:demoted-map-unproven-reguard",
			"E:demoted-map-nonnil-post",
			"E:demoted-map-del-reguard",
			"E:demoted-ptr-arr-reguard",
			"E:map-chain-del-reguard",
		}
		for _, m := range eligCleanMarkers {
			ln := lineOf(m)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
				continue
			}
			if gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=false, got %+v", m, ln, gt.postUses)
			}
		}

		for m, want := range map[string]string{
			"I:copy-nonnil-reguard":         "already guarded by dominating nil check",
			"I:subslice-nonnil-reguard":     "already guarded by dominating nil check",
			"I:subslice-nonnil-hard-pruned": ineligibleInfeasibleBranch,
			"I:subslice-soft-reguard":       "already guarded by dominating nil check",
			"I:demoted-map-nonnil-reguard":  "already guarded by dominating nil check",
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != want {
				t.Errorf("%s (line %d) reason = %q (eligible=%v), want %q", m, ln, got, targetByLine[ln].site.Line != 0, want)
			}
		}

		// End-to-end oracle verifying baseline diagnostics on all INV:* post-uses produce ZERO BaselineConflict!
		baselineLines := map[int]string{
			lineOf("B:copy-post"):                 "items[0]",
			lineOf("B:subslice-nil-post"):         "items[0]",
			lineOf("B:subslice-unproven-post"):    "items[0]",
			lineOf("B:append-unproven-post"):      "items[0]",
			lineOf("B:demoted-map-nil-post"):      "s.m[k]",
			lineOf("B:demoted-map-unproven-post"): "s.m[k]",
			lineOf("B:demoted-map-del-post"):      "s.m[k]",
			lineOf("B:demoted-ptr-arr-post"):      "s.p.arr[0]",
			lineOf("B:map-chain-del-post"):        "m[k]",
		}
		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "item1_rhs_oracle",
				Doc:  "reports baseline diagnostics on invalidated deref lines",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						for bl, tgt := range baselineLines {
							col := strings.Index(lines[bl-1], tgt+".")
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(bl) + token.Pos(col),
								Category: nilguard.CategoryIncompleteGuard,
								Message:  fmt.Sprintf("unguarded use of %q", tgt),
							})
						}
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.BaselineConflicts != 0 {
			t.Fatalf("BaselineConflicts = %d, want 0 (results=%+v)", rep.BaselineConflicts, rep.Results)
		}
		if got := rep.IneligibleByReason["already reported in baseline"]; got != len(invMarkers) {
			t.Errorf("already reported in baseline = %d, want %d (all=%v)", got, len(invMarkers), rep.IneligibleByReason)
		}
	})

	t.Run("2. knownConstLen on unsafe const reslices, Go 1.20+ [N]*T(s), and isUnescapedLocalHeader", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item2hdr\n\ngo 1.25\n")
		lines := []string{
			`package item2hdr`,
			``,
			`import "net/http"`,
			``,
			`type T struct{ X int }`,
			`type Box struct{ Items []*http.Request }`,
			`func sink(xs []*http.Request) {}`,
			`func sinkPtr(p *[]*http.Request) {}`,
			`func sinkT(xs []*T) {}`,
			`func logPrint() {}`,
			`func makeReq() *http.Request { return nil }`,
			`func getT() (*T, error) { return &T{X: 1}, nil }`,
			``,
			// (a) Unsafe constant reslice `items[:2]` and `items[1:3]` still set knownConstLen == 2,
			// so writing both indices achieves allElemsHardNonNil = true!
			`func UnsafeConstResliceAllElemsHard(items []*T, other *T) {`,
			`	ys := items[:2]`,
			`	ys[0] = &T{}`,
			`	ys[1] = &T{}`,
			`	for _, v := range ys {`,
			`		if v == nil { // I:2a-reslice-hard`,
			`			if other == nil { // I:2a-reslice-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	zs := items[1:3]`,
			`	zs[0] = &T{}`,
			`	zs[1] = &T{}`,
			`	for _, v := range zs {`,
			`		if v == nil { // I:2a-offset-reslice-hard`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// (b) Go 1.20+ slice-to-array value conversion `[2]*http.Request(reqs)` has independent storage,
			// knownConstLen == 2 (preferring N over len(reqs) == 4), and hasZeroedSpareCap == false.
			`func SliceToArrayValueConv(r0, r1 *http.Request, reqs2 []*T, other *T) {`,
			`	reqs := make([]*http.Request, 4)`,
			`	arr := [2]*http.Request(reqs)`,
			`	arr[0] = r0`,
			`	arr[1] = r1`,
			`	for _, v := range arr {`,
			`		if v == nil { // I:2b-arrconv-overwritten`,
			`			return`,
			`		}`,
			`		_ = v.Method`,
			`	}`,
			`	// Partial overwrite preserves zero-init nil evidence -> Eligible.`,
			`	arrPartial := [2]*http.Request(reqs)`,
			`	arrPartial[0] = r0`,
			`	for _, v := range arrPartial {`,
			`		if v == nil { // E:2b-arrconv-partial`,
			`			return`,
			`		}`,
			`		_ = v.Method`,
			`	}`,
			`	// Independent storage: writing arrIndep[0] = nil does NOT invalidate reqs2[0].`,
			`	arrIndep := [2]*T(reqs2)`,
			`	if reqs2[0] == nil {`,
			`		return`,
			`	}`,
			`	arrIndep[0] = nil`,
			`	for _, v := range arrIndep {`,
			`		if v == nil { // E:2b-arrconv-nil-write`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	if reqs2[0] == nil { // I:2b-arrconv-indep-src`,
			`		return`,
			`	}`,
			`	_ = reqs2[0].X`,
			`	// Empty [0]*T(reqs2) -> allElemsHardNonNil.`,
			`	emptyArr := [0]*T(reqs2)`,
			`	for _, v := range emptyArr {`,
			`		if v == nil { // I:2b-arrconv-empty`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	// Soft slice -> [2]*T(softSlice) inherits allElemsSoftNonNil.`,
			`	sv, err := getT()`,
			`	if err != nil {`,
			`		return`,
			`	}`,
			`	softArr := [2]*T([]*T{sv, sv})`,
			`	for _, v := range softArr {`,
			`		if v == nil { // I:2b-arrconv-soft`,
			`			if other == nil { // E:2b-arrconv-soft-not-pruned`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`}`,
			``,
			// (c) isUnescapedLocalHeader retains knownConstLen & hasZeroedSpareCap across
			// NonTargetingOps (logPrint), retains knownConstLen across opaque TargetingOps
			// (sink(xs)) while clearing hasZeroedSpareCap, and drops header length on &xs
			// (addrTaken) or closure mutation.
			// Also copy/self-reslice/delete do NOT mark containers escaped in collectFuncScopeInfo.
			`func UnescapedLocalHeaderRetainsLenAcrossSink(r *http.Request, other *T, src []*T, m map[string]*T, k string) {`,
			`	xs := make([]*http.Request, 1, 4)`,
			`	xs[0] = r`,
			`	logPrint()`,
			`	for _, v := range xs[:2] {`,
			`		if v == nil { // E:2c-nontarget-retains-header-len`,
			`			return`,
			`		}`,
			`		_ = v.Method`,
			`	}`,
			`	// Value-struct field header also retains knownConstLen & hasZeroedSpareCap across NonTargetingOp.`,
			`	var b Box`,
			`	b.Items = make([]*http.Request, 1, 4)`,
			`	b.Items[0] = r`,
			`	logPrint()`,
			`	for _, v := range b.Items[:2] {`,
			`		if v == nil { // E:2c-valstruct-header-len`,
			`			return`,
			`		}`,
			`		_ = v.Method`,
			`	}`,
			`	// Opaque TargetingOp sink(xs) clears hasZeroedSpareCap (since sink can write spare cap),`,
			`	// while still retaining knownConstLen == 2 on unescaped local slice headers.`,
			`	xsSinkCap := make([]*http.Request, 1, 4)`,
			`	xsSinkCap[0] = r`,
			`	sink(xsSinkCap)`,
			`	for _, v := range xsSinkCap[:2] {`,
			`		if v == nil { // I:2c-sink-clears-spare-cap`,
			`			return`,
			`		}`,
			`		_ = v.Method`,
			`	}`,
			`	xsSinkLen := []*T{{}, {}}`,
			`	sinkT(xsSinkLen)`,
			`	xsSinkLen[0] = &T{}`,
			`	xsSinkLen[1] = &T{}`,
			`	for _, v := range xsSinkLen {`,
			`		if v == nil {`,
			`			if other == nil { // I:2c-sink-retains-known-len`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	// Contrast: &xs2 (addrTaken) drops header length across call so xs2[:2] is NOT provably > len.`,
			`	xs2 := make([]*http.Request, 1, 4)`,
			`	xs2[0] = r`,
			`	sinkPtr(&xs2)`,
			`	for _, v := range xs2[:2] {`,
			`		if v == nil { // I:2c-addrtaken-drops-len`,
			`			return`,
			`		}`,
			`		_ = v.Method`,
			`	}`,
			`	// Contrast: closure-mutated header drops header length across call.`,
			`	xs3 := make([]*http.Request, 1, 4)`,
			`	xs3[0] = r`,
			`	mut := func() { xs3 = append(xs3, makeReq()) }`,
			`	_ = mut`,
			`	logPrint()`,
			`	for _, v := range xs3[:2] {`,
			`		if v == nil { // I:2c-closure-mut-drops-len`,
			`			return`,
			`		}`,
			`		_ = v.Method`,
			`	}`,
			`	// copy, self-reslice, and delete do not mark local containers escaped -> retain hard pruning across logPrint().`,
			`	cleanSlice := []*T{&T{}, &T{}}`,
			`	cleanSlice = cleanSlice[:1]`,
			`	_ = copy(cleanSlice, []*T{&T{}})`,
			`	logPrint()`,
			`	if cleanSlice[0] == nil {`,
			`		if other == nil { // I:2c-selfreslice-copy-unescaped`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = cleanSlice[0].X`,
			`	cleanMap := map[string]*T{"a": &T{}}`,
			`	delete(cleanMap, "b")`,
			`	logPrint()`,
			`	for _, v := range cleanMap {`,
			`		if v == nil {`,
			`			if other == nil { // I:2c-delete-unescaped`,
			`				return`,
			`			}`,
			`			_ = other.X`,
			`			return`,
			`		}`,
			`		_ = v.X`,
			`	}`,
			`	_ = src`,
			`	_ = m`,
			`	_ = k`,
			`	_ = r`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "item2hdr.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]bool, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = true
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"E:2b-arrconv-partial",
			"E:2b-arrconv-nil-write",
			"E:2b-arrconv-soft-not-pruned",
			"E:2c-nontarget-retains-header-len",
			"E:2c-valstruct-header-len",
		} {
			ln := lineOf(m)
			if !targetByLine[ln] {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
			}
		}
		for m, wantSubstr := range map[string]string{
			"I:2a-reslice-hard":               "all-non-nil",
			"I:2a-reslice-pruned":             ineligibleInfeasibleBranch,
			"I:2a-offset-reslice-hard":        "all-non-nil",
			"I:2b-arrconv-overwritten":        "trusted type *net/http.Request",
			"I:2b-arrconv-indep-src":          "already guarded by dominating nil check",
			"I:2b-arrconv-empty":              "all-non-nil",
			"I:2b-arrconv-soft":               "all-non-nil",
			"I:2c-sink-clears-spare-cap":      "trusted type *net/http.Request",
			"I:2c-sink-retains-known-len":     ineligibleInfeasibleBranch,
			"I:2c-addrtaken-drops-len":        "trusted type *net/http.Request",
			"I:2c-closure-mut-drops-len":      "trusted type *net/http.Request",
			"I:2c-selfreslice-copy-unescaped": ineligibleInfeasibleBranch,
			"I:2c-delete-unescaped":           ineligibleInfeasibleBranch,
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; !strings.Contains(got, wantSubstr) {
				t.Errorf("%s (line %d) Ineligible=%q (eligible=%v), want containing %q", m, ln, got, targetByLine[ln], wantSubstr)
			}
		}
	})

	t.Run("3. mergeStateWithSiblingFacts unions sliceBases and intersects knownSliceLen (zero false BaselineConflict)", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item3sib\n\ngo 1.25\n")
		lines := []string{
			`package item3sib`,
			``,
			`type T struct{ X int }`,
			``,
			// Fixture 3a: ONLY the sibling else-branch sets `ys = items[:1]`.
			// After merge, clear(ys) MUST invalidate items[0] -> invalidated=true & 0 BaselineConflict!
			`func SiblingBranchSliceBaseClear(cond bool, items []*T) {`,
			`	var ys []*T`,
			`	if cond {`,
			`		if items[0] == nil { // INV:3a-sibling-clear`,
			`			return`,
			`		}`,
			`	} else {`,
			`		if items[0] == nil {`,
			`			return`,
			`		}`,
			`		ys = items[:1]`,
			`	}`,
			`	clear(ys)`,
			`	_ = items[0].X // B:3a-sibling-clear`,
			`}`,
			``,
			// Fixture 3b: sibling else-branch reslices `ys = ys[:1]` (knownLen 2 vs 1 -> dropped by intersection).
			// Subsequent `sub := ys[:2]` is therefore NOT safe -> `if flag { p = sub[0] }` marks p invalidated=true!
			`func SiblingBranchResliceLenDropsKnownLen(cond, flag bool, p *T) {`,
			`	ys := []*T{&T{}, &T{}}`,
			`	if cond {`,
			`		if p == nil { // INV:3b-sibling-len`,
			`			return`,
			`		}`,
			`	} else {`,
			`		if p == nil {`,
			`			return`,
			`		}`,
			`		ys = ys[:1]`,
			`	}`,
			`	sub := ys[:2]`,
			`	if flag {`,
			`		p = sub[0]`,
			`	}`,
			`	_ = p.X // B:3b-sibling-len`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "item3sib.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}
		for _, m := range []string{"INV:3a-sibling-clear", "INV:3b-sibling-len"} {
			ln := lineOf(m)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Fatalf("%s (line %d) missing from targets (inelig=%q)", m, ln, ineligByLine[ln])
			}
			if !gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=true, got %+v", m, ln, gt.postUses)
			}
		}

		// End-to-end oracle reporting baseline diagnostics on B:3a and B:3b -> 0 BaselineConflict!
		baselineLines := map[int]string{
			lineOf("B:3a-sibling-clear"): "items[0]",
			lineOf("B:3b-sibling-len"):   "p",
		}
		oracleFactory := func(cfg nilguard.Config) (*analysis.Analyzer, error) {
			return &analysis.Analyzer{
				Name: "item3_sibling_oracle",
				Doc:  "reports baseline diagnostics on sibling-invalidated post-uses",
				Run: func(pass *analysis.Pass) (any, error) {
					for _, f := range pass.Files {
						tf := pass.Fset.File(f.Pos())
						if tf == nil {
							continue
						}
						for bl, tgt := range baselineLines {
							col := strings.Index(lines[bl-1], tgt+".")
							pass.Report(analysis.Diagnostic{
								Pos:      tf.LineStart(bl) + token.Pos(col),
								Category: nilguard.CategoryIncompleteGuard,
								Message:  fmt.Sprintf("unguarded use of %q", tgt),
							})
						}
					}
					return nil, nil
				},
			}, nil
		}
		rep, err := runGuardDeletionPackages(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true}, oracleFactory)
		if err != nil {
			t.Fatalf("runGuardDeletionPackages: %v", err)
		}
		if rep.BaselineConflicts != 0 {
			t.Fatalf("BaselineConflicts = %d, want 0 (results=%+v)", rep.BaselineConflicts, rep.Results)
		}
		if got := rep.IneligibleByReason["already reported in baseline"]; got < 2 {
			t.Errorf("already reported in baseline = %d, want >= 2 (all=%v)", got, rep.IneligibleByReason)
		}
	})

	t.Run("4. speculativeExternalAlias demotion-only for external slices and maps", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFile(t, filepath.Join(dir, "go.mod"), "module example.com/item4spec\n\ngo 1.25\n")
		lines := []string{
			`package item4spec`,
			``,
			`type T struct{ X int }`,
			`type U struct{ Y int }`,
			`func load() *T { return &T{X: 1} }`,
			`func sink(xs []*T) {}`,
			``,
			// Slice speculativeExternalAlias: a[0] = nil demotes b[0] hard -> soft so reload branch is NOT pruned!
			`func SpeculativeSliceReload(a, b []*T) {`,
			`	if b[0] == nil {`,
			`		return`,
			`	}`,
			`	a[0] = nil`,
			`	if b[0] == nil {`,
			`		b[0] = load()`,
			`	}`,
			`	if b[0] == nil { // E:4-slice-reload-not-pruned`,
			`		return`,
			`	}`,
			`	_ = b[0].X`,
			`}`,
			// Slice speculativeExternalAlias preserves soft non-nil & does NOT invalidate prior check!
			`func SpeculativeSliceKeepsSoftAndPostUse(a, b []*T) {`,
			`	if b[0] == nil { // E:4-slice-post-clean`,
			`		return`,
			`	}`,
			`	a[0] = nil`,
			`	_ = b[0].X`,
			`}`,
			`func SpeculativeSliceImmediateSecondIneligible(a, b []*T) {`,
			`	if b[0] == nil {`,
			`		return`,
			`	}`,
			`	a[0] = nil`,
			`	if b[0] == nil { // I:4-slice-soft-retained`,
			`		return`,
			`	}`,
			`	_ = b[0].X`,
			`}`,
			``,
			// Map speculativeExternalAlias: delete(b, k) / clear(b) demotes a[k] hard -> soft so reload branch is NOT pruned!
			`func SpeculativeMapDeleteReload(a, b map[string]*T, k string) {`,
			`	if a[k] == nil {`,
			`		return`,
			`	}`,
			`	delete(b, k)`,
			`	if a[k] == nil {`,
			`		a[k] = load()`,
			`	}`,
			`	if a[k] == nil { // E:4-map-del-reload-not-pruned`,
			`		return`,
			`	}`,
			`	_ = a[k].X`,
			`}`,
			`func SpeculativeMapClearReload(a, b map[string]*T, k string) {`,
			`	if a[k] == nil {`,
			`		return`,
			`	}`,
			`	clear(b)`,
			`	if a[k] == nil {`,
			`		a[k] = load()`,
			`	}`,
			`	if a[k] == nil { // E:4-map-clear-reload-not-pruned`,
			`		return`,
			`	}`,
			`	_ = a[k].X`,
			`}`,
			`func SpeculativeMapKeepsSoftAndPostUse(a, b map[string]*T, k string) {`,
			`	if a[k] == nil { // E:4-map-post-clean`,
			`		return`,
			`	}`,
			`	delete(b, k)`,
			`	_ = a[k].X`,
			`}`,
			`func SpeculativeMapImmediateSecondIneligible(a, b map[string]*T, k string) {`,
			`	if a[k] == nil {`,
			`		return`,
			`	}`,
			`	delete(b, k)`,
			`	if a[k] == nil { // I:4-map-soft-retained`,
			`		return`,
			`	}`,
			`	_ = a[k].X`,
			`}`,
			``,
			// Escaped container allElemsHardNonNil demotes to allElemsSoftNonNil on speculative external write.
			`func SpeculativeEscapedAllElemsDemotes(a []*T, other *T) {`,
			`	xs := []*T{&T{}, &T{}}`,
			`	a[0] = nil`,
			`	if xs[0] == nil {`,
			`		if other == nil { // E:4-escaped-allelems-demoted`,
			`			return`,
			`		}`,
			`		_ = other.X`,
			`		return`,
			`	}`,
			`	_ = xs[0].X`,
			`	sink(xs)`,
			`}`,
			``,
			// Negative controls: phase0FreshLocal, disjoint element/map types, and disjoint const keys on same container STILL prune!
			`func SpeculativeNegativeControls(a []*T, b []*T, u []*U, m1 map[string]*T, m2 map[int]*T, o1, o2, o3, o4 *T) {`,
			`	local := []*T{&T{}}`,
			`	if b[0] == nil {`,
			`		return`,
			`	}`,
			`	local[0] = nil`,
			`	if b[0] == nil {`,
			`		if o1 == nil { // I:4-ctrl-local-pruned`,
			`			return`,
			`		}`,
			`		_ = o1.X`,
			`		return`,
			`	}`,
			`	_ = b[0].X`,
			`	if a[1] == nil {`,
			`		return`,
			`	}`,
			`	a[0] = nil`,
			`	if a[1] == nil {`,
			`		if o2 == nil { // I:4-ctrl-same-slice-disjoint-key-pruned`,
			`			return`,
			`		}`,
			`		_ = o2.X`,
			`		return`,
			`	}`,
			`	_ = a[1].X`,
			`	u[0] = nil`,
			`	if a[1] == nil {`,
			`		if o3 == nil { // I:4-ctrl-disjoint-type-pruned`,
			`			return`,
			`		}`,
			`		_ = o3.X`,
			`		return`,
			`	}`,
			`	if m1["a"] == nil {`,
			`		return`,
			`	}`,
			`	delete(m2, 1)`,
			`	if m1["a"] == nil {`,
			`		if o4 == nil { // I:4-ctrl-disjoint-map-type-pruned`,
			`			return`,
			`		}`,
			`		_ = o4.X`,
			`		return`,
			`	}`,
			`	_ = m1["a"].X`,
			`}`,
		}
		writeTestFile(t, filepath.Join(dir, "item4spec.go"), strings.Join(lines, "\n")+"\n")
		lineOf := func(marker string) int {
			for i, l := range lines {
				if strings.Contains(l, marker) {
					return i + 1
				}
			}
			t.Fatalf("marker %q not found", marker)
			return 0
		}
		targets, ineligible, _, err := findGuardTargets(dir, []string{"./..."}, nilguard.Config{DisableNoLint: true})
		if err != nil {
			t.Fatalf("findGuardTargets: %v", err)
		}
		targetByLine := make(map[int]guardTarget, len(targets))
		for _, gt := range targets {
			targetByLine[gt.site.Line] = gt
		}
		ineligByLine := make(map[int]string, len(ineligible))
		for _, ig := range ineligible {
			ineligByLine[ig.Site.Line] = ig.Reason
		}

		for _, m := range []string{
			"E:4-slice-reload-not-pruned",
			"E:4-slice-post-clean",
			"E:4-map-del-reload-not-pruned",
			"E:4-map-clear-reload-not-pruned",
			"E:4-map-post-clean",
			"E:4-escaped-allelems-demoted",
		} {
			ln := lineOf(m)
			gt, ok := targetByLine[ln]
			if !ok {
				t.Errorf("%s (line %d) expected Eligible, got Ineligible=%q", m, ln, ineligByLine[ln])
				continue
			}
			if gt.allPostUsesInvalidated() {
				t.Errorf("%s (line %d) expected invalidated=false, got %+v", m, ln, gt.postUses)
			}
		}

		for m, want := range map[string]string{
			"I:4-slice-soft-retained":                 "already guarded by dominating nil check",
			"I:4-map-soft-retained":                   "already guarded by dominating nil check",
			"I:4-ctrl-local-pruned":                   ineligibleInfeasibleBranch,
			"I:4-ctrl-same-slice-disjoint-key-pruned": ineligibleInfeasibleBranch,
			"I:4-ctrl-disjoint-type-pruned":           ineligibleInfeasibleBranch,
			"I:4-ctrl-disjoint-map-type-pruned":       ineligibleInfeasibleBranch,
		} {
			ln := lineOf(m)
			if got := ineligByLine[ln]; got != want {
				t.Errorf("%s (line %d) reason = %q (eligible=%v), want %q", m, ln, got, targetByLine[ln].site.Line != 0, want)
			}
		}
	})

	t.Run("5. Parity unit test: ptrFacts, postFlowState, and loopDirtyState agree on container/alias joins", func(t *testing.T) {
		pt := newPathTable()
		pkg := types.NewPackage("example.com/parity", "parity")
		elemPtr := types.NewPointer(types.Typ[types.Int])
		sliceTyp := types.NewSlice(elemPtr)
		mapTyp := types.NewMap(types.Typ[types.String], elemPtr)

		vItems := types.NewVar(token.NoPos, pkg, "items", sliceTyp)
		vOther := types.NewVar(token.NoPos, pkg, "other", sliceTyp)
		vYs := types.NewVar(token.NoPos, pkg, "ys", sliceTyp)
		vZs := types.NewVar(token.NoPos, pkg, "zs", sliceTyp)
		vMap := types.NewVar(token.NoPos, pkg, "m", mapTyp)
		vMap2 := types.NewVar(token.NoPos, pkg, "m2", mapTyp)

		idItems := pt.bareVar(vItems)
		idOther := pt.bareVar(vOther)
		idYs := pt.bareVar(vYs)
		idZs := pt.bareVar(vZs)
		idMap := pt.bareVar(vMap)
		idMap2 := pt.bareVar(vMap2)

		// Branch A: ys derived from items (len 2, allElemsHard, localFresh), zs len 3, m2 derived from m.
		factsA := map[pathID]ptrFacts{
			idYs: {
				sliceBases:          []pathID{idItems},
				knownLenPlusOne:     3, // len 2
				allElemsHardNonNil:  true,
				localFreshContainer: true,
			},
			idZs: {
				knownLenPlusOne:    4, // len 3
				allElemsHardNonNil: true,
			},
			idMap2: {
				sliceBases: []pathID{idMap},
			},
		}
		// Branch B: ys derived from other (len 2, allElemsSoft, localFresh), zs len 1 (mismatch!), m2 no extra base.
		factsB := map[pathID]ptrFacts{
			idYs: {
				sliceBases:          []pathID{idOther},
				knownLenPlusOne:     3, // len 2 (matches!)
				allElemsSoftNonNil:  true,
				localFreshContainer: true,
			},
			idZs: {
				knownLenPlusOne:    2, // len 1 (differs from 3!)
				allElemsHardNonNil: true,
			},
		}

		// 1. Forward ptrFacts join
		joinedFacts := joinFacts(pt, factsA, factsB)
		fwdSliceBases := sliceBasesFromFacts(joinedFacts)
		fwdKnownLen := knownSliceLenFromFacts(joinedFacts)

		// 2. postFlowState join via joinPostFlowState
		makePostFromFacts := func(f map[pathID]ptrFacts) *postFlowState {
			st := &postFlowState{
				closures:            make(map[pathID][]*ast.FuncLit),
				addrAliases:         make(map[pathID][]pathID),
				sliceBases:          sliceBasesFromFacts(f),
				nonNilPaths:         make(map[pathID]bool),
				indepNonNil:         make(map[pathID]bool),
				knownNilPaths:       make(map[pathID]bool),
				allElemsNonNil:      make(map[pathID]bool),
				localFreshContainer: make(map[pathID]bool),
				knownSliceLen:       knownSliceLenFromFacts(f),
				boolNilLinks:        make(map[*types.Var]*boolGuardLink),
				errLinks:            make(map[pathID]*types.Var),
				eqAliases:           eqPartitionFromFacts(f),
			}
			for id, pf := range f {
				if pf.hasAllElemsNonNil() {
					st.allElemsNonNil[id] = true
				}
				if pf.localFreshContainer {
					st.localFreshContainer[id] = true
				}
			}
			return st
		}
		postJoined := joinPostFlowState(pt, makePostFromFacts(factsA), makePostFromFacts(factsB))

		// 3. postFlowState merge via mergeStateWithSiblingFacts
		sibState := makePostFromFacts(factsA)
		collector := &postUseCollector{ctx: &fileGuardCtx{paths: pt}}
		collector.mergeStateWithSiblingFacts(sibState, []map[pathID]ptrFacts{factsB})

		// 4. loopDirtyState join via mergeOr
		makeDirtyFromFacts := func(f map[pathID]ptrFacts) *loopDirtyState {
			ps := makePostFromFacts(f)
			return &loopDirtyState{
				nonNilPaths:         ps.nonNilPaths,
				indepNonNil:         ps.indepNonNil,
				knownNilPaths:       ps.knownNilPaths,
				allElemsNonNil:      ps.allElemsNonNil,
				localFreshContainer: ps.localFreshContainer,
				knownSliceLen:       ps.knownSliceLen,
				sliceBases:          ps.sliceBases,
				boolNilLinks:        ps.boolNilLinks,
				errLinks:            ps.errLinks,
				eqAliases:           ps.eqAliases,
			}
		}
		dirtyJoined := makeDirtyFromFacts(factsA)
		dirtyJoined.mergeOr(pt, makeDirtyFromFacts(factsB))

		// Assert 100% parity across all 4 representations!
		wantYsBases := []pathID{idItems, idOther}
		slices.Sort(wantYsBases)
		wantMap2Bases := []pathID{idMap}

		checkEngine := func(name string, sb map[pathID][]pathID, kl map[pathID]int, allElems, fresh map[pathID]bool) {
			t.Helper()
			if !slices.Equal(sb[idYs], wantYsBases) {
				t.Errorf("%s: sliceBases[ys] = %v, want %v", name, sb[idYs], wantYsBases)
			}
			if !slices.Equal(sb[idMap2], wantMap2Bases) {
				t.Errorf("%s: sliceBases[m2] = %v, want %v", name, sb[idMap2], wantMap2Bases)
			}
			if got, ok := kl[idYs]; !ok || got != 2 {
				t.Errorf("%s: knownSliceLen[ys] = (%d, %v), want (2, true)", name, got, ok)
			}
			if got, ok := kl[idZs]; ok {
				t.Errorf("%s: knownSliceLen[zs] = (%d, true), want absent (3 vs 1 mismatch)", name, got)
			}
			if !allElems[idYs] || !allElems[idZs] {
				t.Errorf("%s: allElemsNonNil = %v, want ys and zs true", name, allElems)
			}
			if !fresh[idYs] || fresh[idZs] {
				t.Errorf("%s: localFreshContainer = %v, want ys=true zs=false", name, fresh)
			}
			// Verify expandSliceStorageAliases produces identical mayAlias sets across engines.
			_, mayYs := expandSliceStorageAliases(pt, eqPartition{}, sb, bareVarPath(vYs), false)
			if len(mayYs) != 2 {
				t.Errorf("%s: expandSliceStorageAliases(ys) mayAlias = %v, want 2 bases (items, other)", name, mayYs)
			}
			_, mayM2 := expandSliceStorageAliases(pt, eqPartition{}, sb, bareVarPath(vMap2), false)
			if len(mayM2) != 1 || !mayM2[0].equal(bareVarPath(vMap)) {
				t.Errorf("%s: expandSliceStorageAliases(m2) mayAlias = %v, want [m]", name, mayM2)
			}
		}

		fwdAllElems := map[pathID]bool{
			idYs: joinedFacts[idYs].hasAllElemsNonNil(),
			idZs: joinedFacts[idZs].hasAllElemsNonNil(),
		}
		fwdFresh := map[pathID]bool{
			idYs: joinedFacts[idYs].localFreshContainer,
			idZs: joinedFacts[idZs].localFreshContainer,
		}
		checkEngine("ptrFacts(joinFacts)", fwdSliceBases, fwdKnownLen, fwdAllElems, fwdFresh)
		checkEngine("postFlowState(joinPostFlowState)", postJoined.sliceBases, postJoined.knownSliceLen, postJoined.allElemsNonNil, postJoined.localFreshContainer)
		checkEngine("postFlowState(mergeStateWithSiblingFacts)", sibState.sliceBases, sibState.knownSliceLen, sibState.allElemsNonNil, sibState.localFreshContainer)
		checkEngine("loopDirtyState(mergeOr)", dirtyJoined.sliceBases, dirtyJoined.knownSliceLen, dirtyJoined.allElemsNonNil, dirtyJoined.localFreshContainer)
	})
}
