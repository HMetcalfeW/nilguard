package analyzer

import (
	"go/ast"
	"go/token"
	"strings"
	"testing"
)

func assertDiag(t *testing.T, req DiagFormatRequest, wantCat, wantMsg string) {
	t.Helper()
	gotCat, gotMsg := FormatDiagnostic(req)
	if gotCat != wantCat {
		t.Errorf("FormatDiagnostic category = %q, want %q\nmessage: %s", gotCat, wantCat, gotMsg)
	}
	if gotMsg != wantMsg {
		t.Errorf("FormatDiagnostic message mismatch:\n got: %s\nwant: %s", gotMsg, wantMsg)
	}
	verifySection2Step15Invariants(t, req, gotCat, gotMsg)
}

// verifySection2Step15Invariants enforces docs/policy.md §2 Step 1(5) anti-factually-wrong rules
// on every diagnostic asserted by the unit suite.
func verifySection2Step15Invariants(t *testing.T, req DiagFormatRequest, gotCat, gotMsg string) {
	t.Helper()
	ck := ResolveCheckKind(req.CheckKind, req.CheckKinds...)
	if (ck == CheckPostUse || ck == CheckBranchLocal) && strings.Contains(gotMsg, "prior") {
		t.Errorf("§2 Step 1(5) violation: check kind %v emitted forbidden 'prior' in: %s", ck, gotMsg)
	}
	if ck == CheckBranchLocal && strings.Contains(gotMsg, "occurs after this") {
		t.Errorf("§2 Step 1(5) violation: sibling-branch check (c) emitted 'occurs after this' in: %s", gotMsg)
	}
	if strings.Contains(gotMsg, "is not nil-checked") {
		t.Errorf("§2 Step 1(5) violation: forbidden 'is not nil-checked' phrasing in: %s", gotMsg)
	}
	if req.Tier == Tier4MayAlias && req.Tier4Select == Tier4SelectContainerElementWrite && strings.Contains(gotMsg, "aliasing write") {
		t.Errorf("§2 Step 1(5) violation: direct containerElementWrite called 'aliasing write' in: %s", gotMsg)
	}
	if req.Tier == Tier12Plain && req.Tier12Sub == Tier12SubBareAssertNil && strings.Contains(gotMsg, "use require.") {
		t.Errorf("§2 Step 1(5) violation: nil-asserting assert.* suggested 'use require.' in: %s", gotMsg)
	}
	if gotCat != CategoryUnguardedPointer && gotCat != CategoryUnguardedPath &&
		gotCat != CategoryNilMapWrite && gotCat != CategoryIncompleteGuard {
		t.Errorf("unexpected diagnostic category %q", gotCat)
	}
}

func TestCanonicalPolicyExamples(t *testing.T) {
	tests := []struct {
		name    string
		req     DiagFormatRequest
		wantCat string
		wantMsg string
	}{
		{
			name: "NG001 Tier 12 plain exported param",
			req: DiagFormatRequest{
				Tier:   Tier12Plain,
				Target: "req",
				Origin: MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `unguarded use of pointer "req" (exported parameter): no nil check dominates this use; return an error or validate at the caller`,
		},
		{
			name: "NG001 Tier 12 bare assert.Nil",
			req: DiagFormatRequest{
				Tier:       Tier12Plain,
				Tier12Sub:  Tier12SubBareAssertNil,
				Target:     "p",
				Origin:     MsgOriginCandidate{Kind: MsgOriginExportedParam},
				AssertName: "Nil",
				AssertLine: 12,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `unguarded use of pointer "p" (exported parameter): assert.Nil at line 12 asserts nil and does not stop execution; remove/invert the assertion or check "p" != nil before dereferencing`,
		},
		{
			name: "NG001 Tier 8 branch-merge",
			req: DiagFormatRequest{
				Tier:         Tier8BranchMerge,
				Target:       "f",
				Origin:       MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
				PathFromLine: 10,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "f" (zero-initialized local): "f" may be nil on a path from line 10; initialize on all paths or check for nil before dereferencing`,
		},
		{
			name: "NG001 Tier 5 direct err != nil branch",
			req: DiagFormatRequest{
				Tier:     Tier5BranchOrFallThrough,
				Tier5Sub: Tier5SubDirectErrNotNil,
				Target:   "res",
				Origin:   MsgOriginCandidate{Kind: MsgOriginErrorCallResult},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `unguarded use of pointer "res" (result of error-returning call): "res" is dereferenced on the "err != nil" path where the call may have returned nil; handle the error or check for nil before dereferencing`,
		},
		{
			name: "NG001 Tier 5 if err != nil fall-through",
			req: DiagFormatRequest{
				Tier:     Tier5BranchOrFallThrough,
				Tier5Sub: Tier5SubErrNotNilFallThrough,
				Target:   "res",
				Origin:   MsgOriginCandidate{Kind: MsgOriginErrorCallResult},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "res" (result of error-returning call): "err != nil" branch may fall through without terminating before dereferencing "res"; return the error or check for nil`,
		},
		{
			name: "NG001 Tier 4 unsafe.Pointer strict",
			req: DiagFormatRequest{
				Tier:        Tier4MayAlias,
				Tier4Select: Tier4SelectUnsafePointer,
				Strict:      true,
				Target:      "q",
				WriteLine:   12,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "q" converted via unsafe.Pointer at line 12; check "q" before dereferencing`,
		},
		{
			name: "NG001 Tier 3 post-creation nil write",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubPostCreationLiteralNil,
				Target:    "c",
				Origins:   []MsgOriginCandidate{{Kind: MsgOriginExplicitNil}, {Kind: MsgOriginCapturedLocal}},
				WriteLine: 18,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "c" (captured local): "c" may be modified to nil by enclosing scope at line 18 before this closure runs; bind a non-reassigned local or check for nil inside the closure`,
		},
		{
			name: "NG001 Tier 3 container closure write strict",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubClosureWriteContainer,
				Strict:    true,
				Target:    "x",
				Container: "xs",
				Origin:    MsgOriginCandidate{Kind: MsgOriginCallResult},
				WriteLine: 14,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "x" (call result): "x" may be nil (elements of "xs" may be written by closure at line 14); check for nil before dereferencing`,
		},
		{
			name: "NG001 Tier 4 Trigger (a) direct container write strict",
			req: DiagFormatRequest{
				Tier:        Tier4MayAlias,
				Tier4Select: Tier4SelectContainerElementWrite,
				Strict:      true,
				Target:      "x",
				Container:   "xs",
				IsRangeRead: true,
				Origin:      MsgOriginCandidate{Kind: MsgOriginDefaultElement},
				WriteLine:   13,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "x" (range element): "x" may be nil (elements of "xs" may be modified at line 13); check for nil before dereferencing`,
		},
		{
			name: "NG001 Tier 3 unstable-err defer",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubUnstableErrDefer,
				Target:    "c",
				Origin:    MsgOriginCandidate{Kind: MsgOriginNamedResult},
				WriteLine: 14,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "c" (named result) inside defer; named result "err" may be modified at line 14 before this defer runs (by another defer, address-taken write, goroutine, or escaping closure); check "c" directly inside the defer`,
		},
		{
			name: "NG001 Tier 1 copied non-stable lookup",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableMap,
				Tier1CopyReason: Tier1ReasonPriorCheck,
				Target:          "v",
				SourceExpr:      "m[fn()]",
				SourceLine:      12,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "v" copied from non-stable map lookup "m[fn()]"; prior check at line 12 may not guard this lookup — assign the lookup once and check it`,
		},
		{
			name: "NG002 Tier 12 plain exported field",
			req: DiagFormatRequest{
				Tier:           Tier12Plain,
				Target:         "req.User",
				IsCompoundPath: true,
				PathDepth:      1,
				Origin:         MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "req"},
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `unguarded use of path "req.User" (field of exported parameter "req"): no nil check on "req.User" dominates this use; return an error or validate at the caller`,
		},
		{
			name: "NG002 Tier 12 bare assert.NotNil",
			req: DiagFormatRequest{
				Tier:           Tier12Plain,
				Tier12Sub:      Tier12SubBareAssertNonNil,
				Target:         "req.User",
				IsCompoundPath: true,
				PathDepth:      1,
				Origin:         MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "req"},
				AssertName:     "NotNil",
				AssertLine:     12,
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `unguarded use of path "req.User" (field of exported parameter "req"): assert.NotNil at line 12 does not stop execution; use require.NotNil or check "req.User" before dereferencing`,
		},
		{
			name: "NG002 Tier 4 may-alias field assigned before aliasing write",
			req: DiagFormatRequest{
				Tier:                     Tier4MayAlias,
				Tier4Select:              Tier4SelectAliasingWrite,
				Target:                   "cur.next",
				IsCompoundPath:           true,
				PathDepth:                1,
				FieldAssignedBeforeAlias: true,
				Origins:                  []MsgOriginCandidate{{Kind: MsgOriginExplicitNil}, {Kind: MsgOriginStructField}},
				WriteLine:                19,
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "cur.next" (field assigned before aliasing write): "cur.next" may be nil before dereference (possible aliasing write at line 19); re-check for nil before dereferencing`,
		},
		{
			name: "NG002 Tier 3 lost m[k] presence link",
			req: DiagFormatRequest{
				Tier:           Tier3ClosureImprecision,
				Tier3Sub:       Tier3SubNonInheritedPresenceLink,
				Target:         "m[k]",
				IsCompoundPath: true,
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "m[k]" (captured map lookup): nilguard does not inherit enclosing ok/range presence link on "m[k]" into non-IIFE closures; check "m[k]" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "NG003 Tier 12 plain zero-init map",
			req: DiagFormatRequest{
				Tier:   Tier12Plain,
				Op:     DerefMapWrite,
				Target: "m",
				Origin: MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `unguarded write to map "m" (zero-initialized local): "m" may be nil on this path; initialize with make or return an error`,
		},
		{
			name: "NG004 Tier 5 proven-nil",
			req: DiagFormatRequest{
				Tier:      Tier5BranchOrFallThrough,
				Tier5Sub:  Tier5SubProvenNil,
				CheckKind: CheckDominatingInvalidated,
				CheckLine: 12,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `unguarded use of pointer "p" (exported parameter): "p" is nil on this branch (checked at line 12); return an error, initialize "p", or handle the nil case before dereferencing`,
		},
		{
			name: "NG004 Tier 5 fall-through",
			req: DiagFormatRequest{
				Tier:      Tier5BranchOrFallThrough,
				Tier5Sub:  Tier5SubNilFallThrough,
				CheckKind: CheckDominatingInvalidated,
				CheckLine: 14,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): nil check at line 14 may not cover this use (branch may fall through); return an error or validate at the caller`,
		},
		{
			name: "NG004 Tier 6 errors.As modification",
			req: DiagFormatRequest{
				Tier:           Tier6PrefixOrErrorsAs,
				Tier6Sub:       Tier6SubErrorsAsModification,
				CheckKind:      CheckDominatingInvalidated,
				CheckLine:      12,
				WriteLine:      14,
				Target:         "t.Inner",
				IsCompoundPath: true,
				PathDepth:      1,
				Origin:         MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "t"},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "t.Inner" (field of exported parameter "t"): nil check at line 12 may not cover this use ("t.Inner" may have been modified by errors.As at line 14); re-check for nil before dereferencing`,
		},
		{
			name: "NG004 Tier 7 direct invalidation",
			req: DiagFormatRequest{
				Tier:           Tier7DirectInvalidation,
				CheckKind:      CheckDominatingInvalidated,
				CheckLine:      12,
				WriteLine:      14,
				Target:         "items[i]",
				IsCompoundPath: true,
				PathDepth:      1,
				Origin:         MsgOriginCandidate{Kind: MsgOriginExportedSliceElem, Root: "items"},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `unguarded use of path "items[i]" (element of exported slice parameter "items"): prior nil check at line 12 was invalidated by direct write at line 14; re-check for nil before dereferencing`,
		},
		{
			name: "NG004 Tier 8 branch-merge + kind (b)",
			req: DiagFormatRequest{
				Tier:         Tier8BranchMerge,
				CheckKind:    CheckPostUse,
				CheckLine:    18,
				PathFromLine: 10,
				Target:       "f",
				Origin:       MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "f" (zero-initialized local): nil check at line 18 does not cover this use ("f" may be nil on a path from line 10); check for nil before dereferencing`,
		},
		{
			name: "NG004 Tier 9 post-use",
			req: DiagFormatRequest{
				Tier:      Tier9PostUse,
				CheckKind: CheckPostUse,
				CheckLine: 18,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `unguarded use of pointer "p" (exported parameter): nil check at line 18 occurs after this use; move the nil check before the dereference`,
		},
		{
			name: "NG004 Tier 10 sibling-branch",
			req: DiagFormatRequest{
				Tier:      Tier10SiblingBranch,
				CheckKind: CheckBranchLocal,
				CheckLine: 18,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): nil check at line 18 is on another branch and does not cover this use; check for nil before dereferencing`,
		},
		{
			name: "NG004 Tier 2 outer closure guard",
			req: DiagFormatRequest{
				Tier:           Tier2OuterClosureGuard,
				Target:         "req.User",
				IsCompoundPath: true,
				PathDepth:      1,
				Origin:         MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "req"},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "req.User" (field of exported parameter "req"): outer nil guard on "req.User" is not inherited by this closure; re-check inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "NG004 Tier 1 covered non-stable map strict",
			req: DiagFormatRequest{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCoveredMapCheckOrOk,
				CheckKind: CheckDominatingInvalidated,
				Strict:    true,
				Target:    "m[fn()]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "m[fn()]" (non-stable map lookup): non-stable map lookup may not refer to the same entry; assign the lookup to a local variable and check for nil`,
		},
		{
			name: "NG004 Tier 1 depth->3 copy kind (a)",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyDepthGt3,
				Tier1CopyReason: Tier1ReasonPriorCheck,
				CheckKind:       CheckDominatingInvalidated,
				CheckLine:       14,
				SourceLine:      12,
				Target:          "v",
				SourceExpr:      "a.B.C.D.E",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" copied from untracked depth->3 path "a.B.C.D.E": nil check at line 14 may not cover this use (nilguard does not track guards on paths deeper than depth 3 (checked at line 12)); check "v" directly`,
		},
		{
			name: "NG004 Tier 4 unsafe.Pointer kind (b)",
			req: DiagFormatRequest{
				Tier:        Tier4MayAlias,
				Tier4Select: Tier4SelectUnsafePointer,
				CheckKind:   CheckPostUse,
				CheckLine:   15,
				WriteLine:   12,
				Target:      "q",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "q" converted via unsafe.Pointer at line 12: nil check at line 15 does not cover this use; check "q" before dereferencing`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			assertDiag(t, tc.req, tc.wantCat, tc.wantMsg)
		})
	}
}

func TestPOL08a_Tier1DirectAndCopies(t *testing.T) {
	tests := []struct {
		name      string
		req       DiagFormatRequest
		wantCat   string
		wantMsg   string
		forbidSub string
	}{
		{
			name: "covered map ok == true deref NG002",
			req: DiagFormatRequest{
				Tier:     Tier1Untracked,
				Tier1Sub: Tier1DirectCoveredMapCheckOrOk,
				Strict:   true,
				Target:   "m[fn()]",
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "m[fn()]" (non-stable map lookup): non-stable map lookup may not refer to the same entry; assign the lookup to a local variable and check for nil`,
		},
		{
			name: "covered map ok == true map write NG003",
			req: DiagFormatRequest{
				Tier:     Tier1Untracked,
				Tier1Sub: Tier1DirectCoveredMapCheckOrOk,
				Op:       DerefMapWrite,
				Strict:   true,
				Target:   "m[fn()]",
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m[fn()]" (non-stable map lookup): non-stable map lookup may not refer to the same entry; assign the lookup to a local variable and check before writing`,
		},
		{
			name: "covered map check map write NG004",
			req: DiagFormatRequest{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCoveredMapCheckOrOk,
				Op:        DerefMapWrite,
				CheckKind: CheckDominatingInvalidated,
				Strict:    true,
				Target:    "m[fn()]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "m[fn()]" (non-stable map lookup): non-stable map lookup may not refer to the same entry; assign the lookup to a local variable and check before writing`,
		},
		{
			name: "covered map proven write deref NG002 never may have written nil",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectCoveredMapProvenWrite,
				CheckKind:  CheckDominatingInvalidated, // write superseded check -> must still be NG002
				SourceLine: 10,
				Target:     "m[fn()]",
			},
			wantCat:   CategoryUnguardedPath,
			wantMsg:   `possibly unguarded use of non-stable map lookup "m[fn()]"; prior write at line 10 may not refer to the same entry; assign to a local variable and check before dereferencing`,
			forbidSub: "may have written nil",
		},
		{
			name: "covered map proven write map write NG003",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectCoveredMapProvenWrite,
				Op:         DerefMapWrite,
				SourceLine: 10,
				Target:     "m[fn()]",
			},
			wantCat:   CategoryNilMapWrite,
			wantMsg:   `possibly unguarded write to map "m[fn()]" (non-stable map lookup): prior write at line 10 may not refer to the same entry; assign to a local variable and check before writing`,
			forbidSub: "may have written nil",
		},
		{
			name: "covered map default-trusted write deref NG002 never branch may fall through",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectCoveredMapDefaultTrustedWrite,
				SourceLine: 11,
				Target:     "m[i+1]",
			},
			wantCat:   CategoryUnguardedPath,
			wantMsg:   `possibly unguarded use of path "m[i+1]" (non-stable map lookup): prior write at line 11 may have written nil or may not refer to the same entry; assign the lookup to a local variable and check for nil`,
			forbidSub: "branch may fall through",
		},
		{
			name: "covered map default-trusted write map write NG003",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectCoveredMapDefaultTrustedWrite,
				Op:         DerefMapWrite,
				SourceLine: 11,
				Target:     "m[i+1]",
			},
			wantCat:   CategoryNilMapWrite,
			wantMsg:   `possibly unguarded write to map "m[i+1]" (non-stable map lookup): prior write at line 11 may have written nil or may not refer to the same entry; assign the lookup to a local variable and check before writing`,
			forbidSub: "branch may fall through",
		},
		{
			name: "uncovered map fall-through deref NG002",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectUncoveredMapFallThrough,
				CheckKind:  CheckDominatingInvalidated, // uncovered map never qualifies for NG004
				SourceLine: 13,
				Target:     "m[fn()]",
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "m[fn()]" (non-stable map lookup): prior check at line 13 may not guard this non-stable map lookup (branch may fall through); assign the lookup to a local variable and check it`,
		},
		{
			name: "uncovered map fall-through map write NG003",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectUncoveredMapFallThrough,
				Op:         DerefMapWrite,
				SourceLine: 13,
				Target:     "m[fn()]",
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m[fn()]" (non-stable map lookup): prior check at line 13 may not guard this non-stable map lookup (branch may fall through); assign the lookup to a local variable and check before writing`,
		},
		{
			name: "uncovered map other check deref NG002",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectUncoveredMapOtherCheck,
				SourceLine: 14,
				Target:     "m[i+1]",
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "m[i+1]" (non-stable map lookup): prior check at line 14 does not guard this non-stable map lookup; assign the lookup to a local variable and check it`,
		},
		{
			name: "uncovered map other check map write NG003",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectUncoveredMapOtherCheck,
				Op:         DerefMapWrite,
				SourceLine: 14,
				Target:     "m[i+1]",
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m[i+1]" (non-stable map lookup): prior check at line 14 does not guard this non-stable map lookup; assign the lookup to a local variable and check before writing`,
		},
		{
			name: "uncovered map invalidated write deref NG002 never prior check",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectUncoveredMapInvalidatedWrite,
				SourceLine: 15,
				Target:     "m[i+1]",
			},
			wantCat:   CategoryUnguardedPath,
			wantMsg:   `possibly unguarded use of path "m[i+1]" (non-stable map lookup): prior write at line 15 was invalidated or may not refer to the same entry; assign the lookup to a local variable and check for nil`,
			forbidSub: "prior check",
		},
		{
			name: "uncovered map invalidated write map write NG003",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectUncoveredMapInvalidatedWrite,
				Op:         DerefMapWrite,
				SourceLine: 15,
				Target:     "m[i+1]",
			},
			wantCat:   CategoryNilMapWrite,
			wantMsg:   `possibly unguarded write to map "m[i+1]" (non-stable map lookup): prior write at line 15 was invalidated or may not refer to the same entry; assign the lookup to a local variable and check before writing`,
			forbidSub: "prior check",
		},
		{
			name: "uncovered map default-reportable RHS write deref NG002 never prior check",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectUncoveredMapNilOrReportableWrite,
				SourceLine: 16,
				Target:     "m[i+1]",
			},
			wantCat:   CategoryUnguardedPath,
			wantMsg:   `possibly unguarded use of path "m[i+1]" (non-stable map lookup): prior write at line 16 may have written nil or may not refer to the same entry; assign the lookup to a local variable and check for nil`,
			forbidSub: "prior check",
		},
		{
			name: "uncovered map default-reportable RHS write map write NG003",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectUncoveredMapNilOrReportableWrite,
				Op:         DerefMapWrite,
				SourceLine: 16,
				Target:     "m[i+1]",
			},
			wantCat:   CategoryNilMapWrite,
			wantMsg:   `possibly unguarded write to map "m[i+1]" (non-stable map lookup): prior write at line 16 may have written nil or may not refer to the same entry; assign the lookup to a local variable and check before writing`,
			forbidSub: "prior check",
		},
		{
			name: "direct checked call kind (a) deref NG004",
			req: DiagFormatRequest{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCheckedCall,
				CheckKind: CheckDominatingInvalidated,
				Target:    "getPtr()",
				Origin:    MsgOriginCandidate{Kind: MsgOriginCallResult},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "getPtr()" (call result): prior nil check on non-stable call "getPtr()" may not cover this use (call may return a different value); assign to a local variable and check before dereferencing`,
		},
		{
			name: "direct checked call kind (a) map write NG004",
			req: DiagFormatRequest{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCheckedCall,
				Op:        DerefMapWrite,
				CheckKind: CheckDominatingInvalidated,
				Target:    "getMap()",
				Origin:    MsgOriginCandidate{Kind: MsgOriginCallResult},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "getMap()" (call result): prior nil check on non-stable call "getMap()" may not cover this write (call may return a different value); assign to a local variable and check before writing`,
		},
		{
			name: "direct checked call kind (b) deref NG004",
			req: DiagFormatRequest{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCheckedCall,
				CheckKind: CheckPostUse,
				CheckLine: 20,
				Target:    "getPtr()",
				Origin:    MsgOriginCandidate{Kind: MsgOriginCallResult},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "getPtr()" (call result): nil check at line 20 does not cover this non-stable call "getPtr()" (call may return a different value); assign to a local variable and check before dereferencing`,
		},
		{
			name: "direct checked call kind (c) map write NG004",
			req: DiagFormatRequest{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCheckedCall,
				Op:        DerefMapWrite,
				CheckKind: CheckBranchLocal,
				CheckLine: 21,
				Target:    "getMap()",
				Origin:    MsgOriginCandidate{Kind: MsgOriginCallResult},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "getMap()" (call result): nil check at line 21 does not cover this non-stable call "getMap()" (call may return a different value); assign to a local variable and check before writing`,
		},
		{
			name: "direct checked non-map expr kind (a) deref NG004",
			req: DiagFormatRequest{
				Tier:           Tier1Untracked,
				Tier1Sub:       Tier1DirectCheckedExpr,
				CheckKind:      CheckDominatingInvalidated,
				Target:         "m[fn()].Ptr",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "m[fn()].Ptr" (struct field): prior nil check on non-stable expression "m[fn()].Ptr" may not cover this use; assign to a local variable and check before dereferencing`,
		},
		{
			name: "direct checked non-map expr kind (a) map write NG004",
			req: DiagFormatRequest{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCheckedExpr,
				Op:        DerefMapWrite,
				CheckKind: CheckDominatingInvalidated,
				Target:    "(*pm)",
				Origin:    MsgOriginCandidate{Kind: MsgOriginPointerIndirection},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "(*pm)" (pointer indirection): prior nil check on non-stable expression "(*pm)" may not cover this write; assign to a local variable and check before writing`,
		},
		{
			name: "direct checked non-map expr post-use POL-08a items[i+1]",
			req: DiagFormatRequest{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCheckedExpr,
				CheckKind: CheckPostUse,
				CheckLine: 19,
				Strict:    true,
				Target:    "items[i+1]",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedSliceElem, Root: "items"},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "items[i+1]" (element of exported slice parameter "items"): nil check at line 19 does not cover this non-stable expression "items[i+1]"; assign to a local variable and check before dereferencing`,
		},
		{
			name: "direct checked non-map expr sibling-branch map write NG004",
			req: DiagFormatRequest{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCheckedExpr,
				Op:        DerefMapWrite,
				CheckKind: CheckBranchLocal,
				CheckLine: 22,
				Target:    "items[i+1]",
				Origin:    MsgOriginCandidate{Kind: MsgOriginSliceOrArrayElem},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "items[i+1]" (element of slice/array): nil check at line 22 does not cover this non-stable expression "items[i+1]"; assign to a local variable and check before writing`,
		},
		{
			name: "direct written non-map expr proven element NG001",
			req: DiagFormatRequest{
				Tier:       Tier1Untracked,
				Tier1Sub:   Tier1DirectWrittenExprProven,
				SourceLine: 10,
				Target:     "items[i+1]",
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of non-stable expression "items[i+1]": prior write at line 10 may not refer to the same element; assign the expression to a local variable and check for nil`,
		},
		{
			name: "direct written non-map expr unproven *pp same value NG001",
			req: DiagFormatRequest{
				Tier:                 Tier1Untracked,
				Tier1Sub:             Tier1DirectWrittenExprUnproven,
				IsPointerIndirection: true,
				SourceLine:           11,
				Target:               "*pp",
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of non-stable expression "*pp": prior write at line 11 may have written nil or may not refer to the same value; assign the expression to a local variable and check for nil`,
		},
		{
			name: "direct written non-map expr invalidated compound NG002",
			req: DiagFormatRequest{
				Tier:           Tier1Untracked,
				Tier1Sub:       Tier1DirectWrittenExprInvalidated,
				IsCompoundPath: true,
				SourceLine:     12,
				Target:         "xs[i+1]",
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of non-stable expression "xs[i+1]": prior write at line 12 was invalidated or may not refer to the same element; assign the expression to a local variable and check for nil`,
		},
		{
			name: "direct written non-map expr map write NG003",
			req: DiagFormatRequest{
				Tier:                 Tier1Untracked,
				Tier1Sub:             Tier1DirectWrittenExprUnproven,
				Op:                   DerefMapWrite,
				IsPointerIndirection: true,
				SourceLine:           13,
				Target:               "*pm",
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "*pm" (non-stable expression): prior write at line 13 may have written nil or may not refer to the same value; assign the expression to a local variable and check before writing`,
		},
		{
			name: "if *pp != nil { *pp = x; _ = (*pp).X } qualifies for NG004 checked-expr template",
			req: DiagFormatRequest{
				Tier:                 Tier1Untracked,
				Tier1Sub:             Tier1DirectWrittenExprUnproven,
				CheckKind:            CheckDominatingInvalidated,
				CheckLine:            10,
				SourceLine:           11,
				IsPointerIndirection: true,
				Target:               "*pp",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "*pp" (pointer indirection): prior nil check on non-stable expression "*pp" may not cover this use; assign to a local variable and check before dereferencing`,
		},
		{
			name: "if items[i+1].Ptr != nil { items[i+1].Ptr = x; _ = items[i+1].Ptr.X } qualifies for NG004 checked-expr template",
			req: DiagFormatRequest{
				Tier:           Tier1Untracked,
				Tier1Sub:       Tier1DirectWrittenExprUnproven,
				CheckKind:      CheckDominatingInvalidated,
				CheckLine:      10,
				SourceLine:     11,
				IsCompoundPath: true,
				Target:         "items[i+1].Ptr",
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "items[i+1].Ptr" (struct field): prior nil check on non-stable expression "items[i+1].Ptr" may not cover this use; assign to a local variable and check before dereferencing`,
		},
		{
			name: "invalidated written non-map expr with post-use check qualifies for NG004 without prior",
			req: DiagFormatRequest{
				Tier:           Tier1Untracked,
				Tier1Sub:       Tier1DirectWrittenExprInvalidated,
				CheckKind:      CheckPostUse,
				CheckLine:      16,
				SourceLine:     11,
				IsCompoundPath: true,
				Target:         "items[i+1].Ptr",
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "items[i+1].Ptr" (struct field): nil check at line 16 does not cover this non-stable expression "items[i+1].Ptr"; assign to a local variable and check before dereferencing`,
		},
		// Tier 1 copies: non-stable map
		{
			name: "copy non-stable map NG003 proven write",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableMap,
				Tier1CopyReason: Tier1ReasonProvenWrite,
				Op:              DerefMapWrite,
				Target:          "v",
				SourceExpr:      "m[fn()]",
				SourceLine:      10,
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "v" copied from non-stable map lookup "m[fn()]"; prior write at line 10 may not refer to the same entry — assign the lookup once and check before writing`,
		},
		{
			name: "copy non-stable map NG004 kind (a) unproven write",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableMap,
				Tier1CopyReason: Tier1ReasonUnprovenWrite,
				CheckKind:       CheckDominatingInvalidated,
				CheckLine:       15,
				SourceLine:      11,
				Target:          "v",
				SourceExpr:      "m[i+1]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" copied from non-stable map lookup "m[i+1]": nil check at line 15 may not cover this use (prior write at line 11 may have written nil or may not refer to the same entry); check "v" before dereferencing`,
		},
		{
			name: "copy non-stable map NG004 kind (a) map write invalidated",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableMap,
				Tier1CopyReason: Tier1ReasonInvalidatedWrite,
				Op:              DerefMapWrite,
				CheckKind:       CheckDominatingInvalidated,
				CheckLine:       16,
				SourceLine:      12,
				Target:          "v",
				SourceExpr:      "m[i+1]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "v" copied from non-stable map lookup "m[i+1]": nil check at line 16 may not cover this write (prior write at line 12 was invalidated or may not refer to the same entry); check "v" or initialize with make before writing`,
		},
		{
			name: "copy non-stable map NG004 kind (b) deref strips prior",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableMap,
				Tier1CopyReason: Tier1ReasonPriorCheck,
				CheckKind:       CheckPostUse,
				CheckLine:       18,
				SourceLine:      12,
				Target:          "v",
				SourceExpr:      "m[fn()]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" copied from non-stable map lookup "m[fn()]": nil check at line 18 does not cover this use (check at line 12 may not guard this lookup); check "v" before dereferencing`,
		},
		{
			name: "copy non-stable map NG004 kind (c) map write strips prior",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableMap,
				Tier1CopyReason: Tier1ReasonProvenWrite,
				Op:              DerefMapWrite,
				CheckKind:       CheckBranchLocal,
				CheckLine:       19,
				SourceLine:      12,
				Target:          "v",
				SourceExpr:      "m[fn()]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "v" copied from non-stable map lookup "m[fn()]": nil check at line 19 does not cover this write (write at line 12 may not refer to the same entry); check "v" or initialize with make before writing`,
		},
		// Tier 1 copies: non-map non-stable expr & call
		{
			name: "copy non-stable call NG001 prior check",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableCall,
				Tier1CopyReason: Tier1ReasonPriorCheck,
				Target:          "v",
				SourceExpr:      "getPtr()",
				SourceLine:      10,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "v" copied from non-stable call "getPtr()"; prior check at line 10 may not guard this call — assign the expression once and check it`,
		},
		{
			name: "copy non-stable expr NG003 invalidated *pp",
			req: DiagFormatRequest{
				Tier:                 Tier1Untracked,
				Tier1Sub:             Tier1CopyNonStableExpr,
				Tier1CopyReason:      Tier1ReasonInvalidatedWrite,
				IsPointerIndirection: true,
				Op:                   DerefMapWrite,
				Target:               "v",
				SourceExpr:           "*pm",
				SourceLine:           11,
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "v" copied from non-stable expression "*pm"; prior write at line 11 was invalidated or may not refer to the same value — assign the expression once and check before writing`,
		},
		{
			name: "copy non-stable expr NG004 kind (a) deref proven write",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableExpr,
				Tier1CopyReason: Tier1ReasonProvenWrite,
				CheckKind:       CheckDominatingInvalidated,
				CheckLine:       15,
				SourceLine:      12,
				Target:          "v",
				SourceExpr:      "items[i+1]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" copied from non-stable expression "items[i+1]": nil check at line 15 may not cover this use (prior write at line 12 may not refer to the same element); check "v" before dereferencing`,
		},
		{
			name: "copy non-stable expr NG004 kind (a) map write unproven write",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableExpr,
				Tier1CopyReason: Tier1ReasonUnprovenWrite,
				Op:              DerefMapWrite,
				CheckKind:       CheckDominatingInvalidated,
				CheckLine:       16,
				SourceLine:      12,
				Target:          "v",
				SourceExpr:      "items[i+1]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "v" copied from non-stable expression "items[i+1]": nil check at line 16 may not cover this write (prior write at line 12 may have written nil or may not refer to the same element); check "v" or initialize with make before writing`,
		},
		{
			name: "copy non-stable call NG004 kind (b) deref strips prior",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableCall,
				Tier1CopyReason: Tier1ReasonPriorCheck,
				CheckKind:       CheckPostUse,
				CheckLine:       18,
				SourceLine:      10,
				Target:          "v",
				SourceExpr:      "getPtr()",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" copied from non-stable call "getPtr()": nil check at line 18 does not cover this use (check at line 10 may not guard this call); check "v" before dereferencing`,
		},
		{
			name: "copy non-stable expr NG004 kind (c) map write strips prior",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyNonStableExpr,
				Tier1CopyReason: Tier1ReasonPriorCheck,
				Op:              DerefMapWrite,
				CheckKind:       CheckBranchLocal,
				CheckLine:       19,
				SourceLine:      10,
				Target:          "v",
				SourceExpr:      "items[i+1]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "v" copied from non-stable expression "items[i+1]": nil check at line 19 does not cover this write (check at line 10 may not guard this expression); check "v" or initialize with make before writing`,
		},
		// Tier 1 copies: depth->3
		{
			name: "copy depth->3 NG001 populated write",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyDepthGt3,
				Tier1CopyReason: Tier1ReasonProvenWrite,
				Target:          "v",
				SourceExpr:      "a.B.C.D.E",
				SourceLine:      10,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "v" copied from untracked depth->3 path "a.B.C.D.E"; prior write at line 10 is not tracked past depth 3 — check "v" directly`,
		},
		{
			name: "copy depth->3 map NG003 invalidated write",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyDepthGt3,
				Tier1CopyReason: Tier1ReasonInvalidatedWrite,
				Op:              DerefMapWrite,
				Target:          "v",
				SourceExpr:      "a.B.C.M[k]",
				SourceLine:      11,
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "v" copied from untracked depth->3 path "a.B.C.M[k]"; prior write at line 11 was invalidated and is not tracked past depth 3 — check "v" or initialize with make before writing`,
		},
		{
			name: "copy depth->3 NG004 kind (a) map write",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyDepthGt3,
				Tier1CopyReason: Tier1ReasonProvenWrite,
				Op:              DerefMapWrite,
				CheckKind:       CheckDominatingInvalidated,
				CheckLine:       15,
				SourceLine:      10,
				Target:          "v",
				SourceExpr:      "a.B.C.M[k]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "v" copied from untracked depth->3 path "a.B.C.M[k]": nil check at line 15 may not cover this write (prior write at line 10 is not tracked past depth 3); check "v" or initialize with make before writing`,
		},
		{
			name: "copy depth->3 NG004 kind (b) POL-08a",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyDepthGt3,
				Tier1CopyReason: Tier1ReasonPriorCheck,
				CheckKind:       CheckPostUse,
				CheckLine:       17,
				SourceLine:      12,
				Target:          "v",
				SourceExpr:      "a.B.C.D.E",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" copied from untracked depth->3 path "a.B.C.D.E": nil check at line 17 does not cover this use (nilguard does not track guards on paths deeper than depth 3 (checked at line 12)); check "v" directly`,
		},
		{
			name: "copy depth->3 NG004 kind (b) populated write strips prior",
			req: DiagFormatRequest{
				Tier:            Tier1Untracked,
				Tier1Sub:        Tier1CopyDepthGt3,
				Tier1CopyReason: Tier1ReasonInvalidatedWrite,
				Op:              DerefMapWrite,
				CheckKind:       CheckPostUse,
				CheckLine:       18,
				SourceLine:      12,
				Target:          "v",
				SourceExpr:      "a.B.C.M[k]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "v" copied from untracked depth->3 path "a.B.C.M[k]": nil check at line 18 does not cover this write (write at line 12 was invalidated and is not tracked past depth 3); check "v" or initialize with make before writing`,
		},
		{
			name: "Tier 1 copy yields to Tier 5 proven-nil on direct check",
			req: DiagFormatRequest{
				Tier:           Tier1Untracked,
				CandidateTiers: []DiagTier{Tier5BranchOrFallThrough},
				Tier1Sub:       Tier1CopyDepthGt3,
				Tier5Sub:       Tier5SubProvenNil,
				CheckKind:      CheckDominatingInvalidated,
				CheckLine:      16,
				Target:         "v",
				SourceExpr:     "a.B.C.D.E",
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `unguarded use of pointer "v" (struct field): "v" is nil on this branch (checked at line 16); return an error, initialize "v", or handle the nil case before dereferencing`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			assertDiag(t, tc.req, tc.wantCat, tc.wantMsg)
			if tc.forbidSub != "" {
				_, gotMsg := FormatDiagnostic(tc.req)
				if strings.Contains(gotMsg, tc.forbidSub) {
					t.Errorf("message contains forbidden %q: %s", tc.forbidSub, gotMsg)
				}
			}
		})
	}
}

func TestPOL08b_Tiers2To4ClosuresMayAliasAndUnsafe(t *testing.T) {
	callSite := &ast.CallExpr{Fun: ast.NewIdent("fill")}
	goSite := &ast.GoStmt{Call: callSite}
	assignSite := &ast.AssignStmt{Tok: token.ASSIGN}

	tests := []struct {
		name    string
		req     DiagFormatRequest
		wantCat string
		wantMsg string
	}{
		// Tier 2
		{
			name: "Tier 2 outer closure guard map write",
			req: DiagFormatRequest{
				Tier:   Tier2OuterClosureGuard,
				Op:     DerefMapWrite,
				Target: "m",
				Origin: MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "m" (exported parameter): outer nil guard on "m" is not inherited by this closure; re-check inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 2 yields to inner Tier 5 proven-nil",
			req: DiagFormatRequest{
				Tier:                  Tier2OuterClosureGuard,
				InnerClosureProvenNil: true,
				Tier5Sub:              Tier5SubProvenNil,
				CheckKind:             CheckDominatingInvalidated,
				CheckLine:             20,
				Target:                "p",
				Origin:                MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `unguarded use of pointer "p" (exported parameter): "p" is nil on this branch (checked at line 20); return an error, initialize "p", or handle the nil case before dereferencing`,
		},
		// Tier 3 scalar closure write (F2-20 xs[0])
		{
			name: "Tier 3 scalar closure write exact constant slot F2-20 NG002",
			req: DiagFormatRequest{
				Tier:           Tier3ClosureImprecision,
				Tier3Sub:       Tier3SubClosureWriteScalar,
				Target:         "xs[0]",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
				WriteLine:      14,
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "xs[0]" (zero-initialized local): "xs[0]" may be modified by closure at line 14; re-check for nil before dereferencing`,
		},
		{
			name: "Tier 3 scalar closure write NG003",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubClosureWriteScalar,
				Op:        DerefMapWrite,
				Target:    "m",
				Origin:    MsgOriginCandidate{Kind: MsgOriginLocalVar},
				WriteLine: 14,
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m" (local variable): "m" may be modified by closure at line 14; check map for nil before writing`,
		},
		{
			name: "Tier 3 scalar closure write NG004 kind (a)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubClosureWriteScalar,
				CheckKind: CheckDominatingInvalidated,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
				WriteLine: 14,
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): prior nil guard on "p" may not cover this use (closure write at line 14); re-check for nil before dereferencing`,
		},
		{
			name: "Tier 3 scalar closure write NG004 kind (b) map write",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubClosureWriteScalar,
				Op:        DerefMapWrite,
				CheckKind: CheckPostUse,
				CheckLine: 19,
				WriteLine: 14,
				Target:    "m",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "m" (exported parameter): nil check at line 19 does not cover this use (closure write at line 14); check map for nil before writing`,
		},
		// Tier 3 containerClosureWrite (F2-20)
		{
			name: "Tier 3 containerClosureWrite non-constant xs[1] F2-20 NG002",
			req: DiagFormatRequest{
				Tier:           Tier3ClosureImprecision,
				Tier3Sub:       Tier3SubClosureWriteContainer,
				Target:         "xs[1]",
				Container:      "xs",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
				WriteLine:      14,
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "xs[1]" (zero-initialized local): "xs[1]" may be nil (elements of "xs" may be written by closure at line 14); check for nil before dereferencing`,
		},
		{
			name: "Tier 3 containerClosureWrite NG003",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubClosureWriteContainer,
				Op:        DerefMapWrite,
				Target:    "ms[i]",
				Container: "ms",
				Origin:    MsgOriginCandidate{Kind: MsgOriginSliceOrArrayElem},
				WriteLine: 14,
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "ms[i]" (element of slice/array): "ms[i]" may be nil (elements of "ms" may be written by closure at line 14); check map for nil before writing`,
		},
		{
			name: "Tier 3 containerClosureWrite NG004 kind (a) deref and map write",
			req: DiagFormatRequest{
				Tier:           Tier3ClosureImprecision,
				Tier3Sub:       Tier3SubClosureWriteContainer,
				CheckKind:      CheckDominatingInvalidated,
				Target:         "xs[i]",
				Container:      "xs",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginSliceOrArrayElem},
				WriteLine:      14,
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "xs[i]" (element of slice/array): prior nil guard on "xs[i]" may not cover this use (elements of "xs" may be written by closure at line 14); re-check for nil before dereferencing`,
		},
		{
			name: "Tier 3 containerClosureWrite NG004 kind (c) map write",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubClosureWriteContainer,
				Op:        DerefMapWrite,
				CheckKind: CheckBranchLocal,
				CheckLine: 20,
				WriteLine: 14,
				Target:    "ms[i]",
				Container: "ms",
				Origin:    MsgOriginCandidate{Kind: MsgOriginSliceOrArrayElem},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "ms[i]" (element of slice/array): nil check at line 20 does not cover this use (elements of "ms" may be written by closure at line 14); check map for nil before writing`,
		},
		// Tier 3 post-creation literal-nil & non-literal (scalar + container)
		{
			name: "Tier 3 post-creation literal-nil scalar NG004 kind (b)",
			req: DiagFormatRequest{
				Tier:              Tier3ClosureImprecision,
				Tier3Sub:          Tier3SubPostCreationLiteralNil,
				CheckKind:         CheckPostUse,
				CheckLine:         22,
				WriteLine:         18,
				Target:            "c",
				PreCaptureOrigins: []MsgOriginCandidate{{Kind: MsgOriginExportedParam}},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "c" (exported parameter): nil check at line 22 does not cover this use ("c" may be modified to nil by enclosing scope at line 18 before this closure runs); re-check for nil inside the closure or avoid mutating "c" after capture`,
		},
		{
			name: "Tier 3 post-creation literal-nil captured container F2-20",
			req: DiagFormatRequest{
				Tier:        Tier3ClosureImprecision,
				Tier3Sub:    Tier3SubPostCreationLiteralNil,
				Target:      "v",
				Container:   "xs",
				IsRangeRead: true,
				Origins:     []MsgOriginCandidate{{Kind: MsgOriginExplicitNil}},
				WriteLine:   19,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "v" (range element): "v" may be nil (elements of "xs" may be modified to nil by enclosing scope at line 19 before this closure runs); check "v" inside the closure`,
		},
		{
			name: "Tier 3 post-creation literal-nil captured container NG004 kind (a)",
			req: DiagFormatRequest{
				Tier:        Tier3ClosureImprecision,
				Tier3Sub:    Tier3SubPostCreationLiteralNil,
				CheckKind:   CheckDominatingInvalidated,
				CheckLine:   17,
				WriteLine:   19,
				Target:      "v",
				Container:   "xs",
				IsRangeRead: true,
				Origin:      MsgOriginCandidate{Kind: MsgOriginRangeElement},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" (range element): nil check at line 17 may not cover this use (elements of "xs" may be modified to nil by enclosing scope at line 19 before this closure runs); check "v" inside the closure`,
		},
		{
			name: "Tier 3 post-creation non-literal scalar NG001 and NG004 kind (c)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubPostCreationNonLiteral,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
				WriteLine: 20,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): "p" may be modified by enclosing scope at line 20 before this closure runs (nilguard does not track post-creation writes to captured variables); check "p" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 post-creation non-literal scalar NG004 kind (c)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubPostCreationNonLiteral,
				CheckKind: CheckBranchLocal,
				CheckLine: 16,
				WriteLine: 20,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): nil check at line 16 does not cover this use ("p" may be modified by enclosing scope at line 20 before this closure runs); check "p" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 post-creation non-literal captured container NG001 and NG004",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubPostCreationNonLiteral,
				Target:    "v",
				Container: "xs",
				Origin:    MsgOriginCandidate{Kind: MsgOriginRangeElement},
				WriteLine: 21,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "v" (range element): "v" may be nil (elements of "xs" may be modified by enclosing scope at line 21 before this closure runs); check "v" inside the closure`,
		},
		{
			name: "Tier 3 post-creation non-literal captured container NG004 kind (a)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubPostCreationNonLiteral,
				CheckKind: CheckDominatingInvalidated,
				CheckLine: 15,
				WriteLine: 21,
				Target:    "v",
				Container: "xs",
				Origin:    MsgOriginCandidate{Kind: MsgOriginRangeElement},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" (range element): nil check at line 15 may not cover this use (elements of "xs" may be modified by enclosing scope at line 21 before this closure runs); check "v" inside the closure`,
		},
		// Tier 3 unstable-err defer generalized & NG003 / NG004
		{
			name: "Tier 3 unstable-err defer map write custom named error",
			req: DiagFormatRequest{
				Tier:          Tier3ClosureImprecision,
				Tier3Sub:      Tier3SubUnstableErrDefer,
				Op:            DerefMapWrite,
				Target:        "m",
				CompanionName: "retErr",
				Origin:        MsgOriginCandidate{Kind: MsgOriginNamedResult},
				WriteLine:     15,
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m" (named result) inside defer; named result "retErr" may be modified at line 15 before this defer runs (by another defer, address-taken write, goroutine, or escaping closure); check "m" directly inside the defer`,
		},
		{
			name: "Tier 3 unstable-err defer NG004 kind (b)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubUnstableErrDefer,
				CheckKind: CheckPostUse,
				CheckLine: 18,
				WriteLine: 14,
				Target:    "c",
				Origin:    MsgOriginCandidate{Kind: MsgOriginNamedResult},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "c" (named result) inside defer: nil check at line 18 does not cover this use (named result "err" may be modified at line 14 before this defer runs by another defer, address-taken write, goroutine, or escaping closure); check "c" directly inside the defer`,
		},
		// Tier 3 carried outer imprecision
		{
			name: "Tier 3 carried Limitation #5 copy preserves Tier 1 copy explanation",
			req: DiagFormatRequest{
				Tier:            Tier3ClosureImprecision,
				Tier3Sub:        Tier3SubCarriedLimitation5Copy,
				Tier1Sub:        Tier1CopyDepthGt3,
				Tier1CopyReason: Tier1ReasonPriorCheck,
				Target:          "v",
				SourceExpr:      "a.B.C.D.E",
				SourceLine:      10,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "v" copied from untracked depth->3 path "a.B.C.D.E"; nilguard does not track guards on paths deeper than depth 3 (checked at line 10) — check "v" directly`,
		},
		{
			name: "Tier 3 carried Limitation #5 copy with carried outer check qualifies for NG004",
			req: DiagFormatRequest{
				Tier:                    Tier3ClosureImprecision,
				Tier3Sub:                Tier3SubCarriedLimitation5Copy,
				Tier1Sub:                Tier1CopyNonStableExpr,
				Tier1CopyReason:         Tier1ReasonPriorCheck,
				IsCarriedEnclosingCheck: true,
				CarriedCheckLine:        15,
				SourceLine:              10,
				Target:                  "v",
				SourceExpr:              "items[i+1]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" copied from non-stable expression "items[i+1]": nil check at line 15 may not cover this use (prior check at line 10 may not guard this expression); check "v" before dereferencing`,
		},
		{
			name: "Tier 3 post-creation literal-nil captured slice indexing falls back to element of slice/array",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubPostCreationLiteralNil,
				Op:        DerefSliceIndex,
				Target:    "xs[0]",
				Container: "xs",
				Origins:   []MsgOriginCandidate{{Kind: MsgOriginExplicitNil}},
				WriteLine: 19,
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "xs[0]" (element of slice/array): "xs[0]" may be nil (elements of "xs" may be modified to nil by enclosing scope at line 19 before this closure runs); check "xs[0]" inside the closure`,
		},
		{
			name: "Tier 3 carried Limitation #3 mutating call with carried enclosing check",
			req: DiagFormatRequest{
				Tier:                    Tier3ClosureImprecision,
				Tier3Sub:                Tier3SubCarriedLimitation3,
				Tier4Site:               callSite,
				IsCarriedEnclosingCheck: true,
				CarriedCheckLine:        10,
				WriteLine:               12,
				Target:                  "p",
				Origin:                  MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): enclosing nil check at line 10 may not cover this use inside closure (possible mutating call at line 12); check "p" inside the closure`,
		},
		{
			name: "Tier 3 carried Limitation #3 aliasing write with inner check kind (b)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubCarriedLimitation3,
				Tier4Site: assignSite,
				CheckKind: CheckPostUse,
				CheckLine: 18,
				WriteLine: 12,
				Target:    "cur.next",
				Origin:    MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "cur.next" (struct field): nil check at line 18 does not cover this use inside closure (possible aliasing write at line 12); check "cur.next" inside the closure`,
		},
		{
			name: "Tier 3 carried Limitation #3 containerElementWrite NG001",
			req: DiagFormatRequest{
				Tier:        Tier3ClosureImprecision,
				Tier3Sub:    Tier3SubCarriedLimitation3,
				Tier4Select: Tier4SelectContainerElementWrite,
				Target:      "x",
				Container:   "xs",
				WriteLine:   12,
				Origin:      MsgOriginCandidate{Kind: MsgOriginRangeElement},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "x" (range element): "x" may be nil inside closure (elements of "xs" may be modified at line 12); check "x" inside the closure`,
		},
		{
			name: "Tier 3 carried unsafe.Pointer NG001 NG003 and NG004",
			req: DiagFormatRequest{
				Tier:        Tier3ClosureImprecision,
				Tier3Sub:    Tier3SubCarriedLimitation3,
				Tier4Select: Tier4SelectUnsafePointer,
				Target:      "q",
				WriteLine:   11,
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "q" converted via unsafe.Pointer at line 11; check "q" inside the closure`,
		},
		{
			name: "Tier 3 carried unsafe.Pointer NG003",
			req: DiagFormatRequest{
				Tier:        Tier3ClosureImprecision,
				Tier3Sub:    Tier3SubCarriedLimitation3,
				Tier4Select: Tier4SelectUnsafePointer,
				Op:          DerefMapWrite,
				Target:      "qm",
				WriteLine:   11,
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "qm" converted via unsafe.Pointer at line 11; initialize with make or check for nil inside the closure`,
		},
		{
			name: "Tier 3 carried unsafe.Pointer NG004 kind (a) map write and kind (b) deref",
			req: DiagFormatRequest{
				Tier:        Tier3ClosureImprecision,
				Tier3Sub:    Tier3SubCarriedLimitation3,
				Tier4Select: Tier4SelectUnsafePointer,
				Op:          DerefMapWrite,
				CheckKind:   CheckDominatingInvalidated,
				CheckLine:   15,
				WriteLine:   11,
				Target:      "qm",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "qm" converted via unsafe.Pointer at line 11: nil check at line 15 may not cover this write inside closure; initialize with make or check for nil inside the closure`,
		},
		{
			name: "Tier 3 carried unsafe.Pointer NG004 kind (b) deref",
			req: DiagFormatRequest{
				Tier:        Tier3ClosureImprecision,
				Tier3Sub:    Tier3SubCarriedLimitation3,
				Tier4Select: Tier4SelectUnsafePointer,
				CheckKind:   CheckPostUse,
				CheckLine:   17,
				WriteLine:   11,
				Target:      "q",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "q" converted via unsafe.Pointer at line 11: nil check at line 17 does not cover this use inside closure; check "q" inside the closure`,
		},
		{
			name: "Tier 3 carried Limitation #1 fall-through carried check",
			req: DiagFormatRequest{
				Tier:                    Tier3ClosureImprecision,
				Tier3Sub:                Tier3SubCarriedLimitation1,
				IsCarriedEnclosingCheck: true,
				CarriedCheckLine:        12,
				Target:                  "p",
				Origin:                  MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): enclosing nil check at line 12 may not cover this use inside closure (branch may fall through); check "p" inside the closure`,
		},
		{
			name: "Tier 3 carried Limitation #1 fall-through inner check kind (b)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubCarriedLimitation1,
				CheckKind: CheckPostUse,
				CheckLine: 18,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): nil check at line 18 does not cover this use inside closure (branch may fall through); check "p" inside the closure`,
		},
		{
			name: "Tier 3 carried Limitation #1 ok == false NG001",
			req: DiagFormatRequest{
				Tier:                   Tier3ClosureImprecision,
				Tier3Sub:               Tier3SubCarriedLimitation1,
				CarriedFallThroughCond: Tier5SubNotOkFallThrough,
				Target:                 "v",
				Origin:                 MsgOriginCandidate{Kind: MsgOriginTypeAssertionResult},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "v" (type assertion result): enclosing "ok == false" branch may fall through without terminating before this closure uses "v"; re-check "v" inside the closure or ensure the helper returns/terminates`,
		},
		{
			name: "Tier 3 carried branch-merge NG001 carried check and inner check",
			req: DiagFormatRequest{
				Tier:         Tier3ClosureImprecision,
				Tier3Sub:     Tier3SubCarriedBranchMerge,
				PathFromLine: 9,
				Target:       "f",
				Origin:       MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "f" (zero-initialized local): "f" may be nil inside closure on a path from line 9; check "f" inside the closure`,
		},
		{
			name: "Tier 3 carried branch-merge carried enclosing check",
			req: DiagFormatRequest{
				Tier:                    Tier3ClosureImprecision,
				Tier3Sub:                Tier3SubCarriedBranchMerge,
				IsCarriedEnclosingCheck: true,
				CarriedCheckLine:        11,
				PathFromLine:            9,
				Target:                  "f",
				Origin:                  MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "f" (zero-initialized local): enclosing nil check at line 11 may not cover this use inside closure ("f" may be nil on a path from line 9); check "f" inside the closure`,
		},
		{
			name: "Tier 3 carried branch-merge inner check kind (b)",
			req: DiagFormatRequest{
				Tier:         Tier3ClosureImprecision,
				Tier3Sub:     Tier3SubCarriedBranchMerge,
				CheckKind:    CheckPostUse,
				CheckLine:    17,
				PathFromLine: 9,
				Target:       "f",
				Origin:       MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "f" (zero-initialized local): nil check at line 17 does not cover this use inside closure ("f" may be nil on a path from line 9); check "f" inside the closure`,
		},
		// Tier 3 remaining closure-imprecision sub-cases
		{
			name: "Tier 3 post-creation guard NG001 and NG004",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubPostCreationGuard,
				WriteLine: 19,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): nilguard does not track enclosing nil guards after closure creation (checked at line 19); check "p" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 post-creation guard NG004 kind (b)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubPostCreationGuard,
				CheckKind: CheckPostUse,
				CheckLine: 16,
				WriteLine: 19,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): nil check at line 16 does not cover this use (nilguard does not track enclosing nil guards after closure creation at line 19); check "p" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 non-inherited enclosing non-nil state scalar NG002 and NG004",
			req: DiagFormatRequest{
				Tier:           Tier3ClosureImprecision,
				Tier3Sub:       Tier3SubNonInheritedNonNilState,
				Target:         "cfg.DB",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "cfg.DB" (struct field): nilguard does not inherit enclosing non-nil state on "cfg.DB" into closures; check "cfg.DB" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 non-inherited enclosing non-nil state scalar NG004",
			req: DiagFormatRequest{
				Tier:           Tier3ClosureImprecision,
				Tier3Sub:       Tier3SubNonInheritedNonNilState,
				CheckKind:      CheckDominatingInvalidated,
				CheckLine:      15,
				Target:         "cfg.DB",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "cfg.DB" (struct field): nil check at line 15 may not cover this use (nilguard does not inherit enclosing non-nil state on "cfg.DB" into closures); check "cfg.DB" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 non-inherited container element non-nil state NG001 and NG004",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubNonInheritedNonNilState,
				Target:    "v",
				Container: "xs",
				Origin:    MsgOriginCandidate{Kind: MsgOriginRangeElement},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "v" (range element): "v" may be nil (nilguard does not inherit enclosing element non-nil state on "xs" into closures); check "v" inside the closure`,
		},
		{
			name: "Tier 3 non-inherited container element non-nil state NG004 kind (b)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubNonInheritedNonNilState,
				CheckKind: CheckPostUse,
				CheckLine: 18,
				Target:    "v",
				Container: "xs",
				Origin:    MsgOriginCandidate{Kind: MsgOriginRangeElement},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "v" (range element): nil check at line 18 does not cover this use (nilguard does not inherit enclosing element non-nil state on "xs" into closures); check "v" inside the closure`,
		},
		{
			name: "Tier 3 lost presence link NG003 and NG004",
			req: DiagFormatRequest{
				Tier:     Tier3ClosureImprecision,
				Tier3Sub: Tier3SubNonInheritedPresenceLink,
				Op:       DerefMapWrite,
				Target:   "m[k]",
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m[k]" (captured map lookup): nilguard does not inherit enclosing ok/range presence link on "m[k]" into non-IIFE closures; check "m[k]" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 lost presence link NG004 kind (b)",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubNonInheritedPresenceLink,
				CheckKind: CheckPostUse,
				CheckLine: 18,
				Target:    "m[k]",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "m[k]" (captured map lookup): nil check at line 18 does not cover this use (nilguard does not inherit enclosing ok/range presence link on "m[k]" into non-IIFE closures); check "m[k]" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 lost bare-local companion link NG001 NG003 NG004",
			req: DiagFormatRequest{
				Tier:           Tier3ClosureImprecision,
				Tier3Sub:       Tier3SubNonInheritedCompanionLink,
				Target:         "res",
				IsCompoundPath: true, // ignored for bare-local companion link -> stays NG001
				CompanionName:  "err",
				WriteLine:      22,
				Origin:         MsgOriginCandidate{Kind: MsgOriginErrorCallResult},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "res" (result of error-returning call) inside closure; companion "err" may be modified at line 22 before this closure runs (or failed closure-inheritance invariants); check "res" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 lost bare-local companion link NG003",
			req: DiagFormatRequest{
				Tier:          Tier3ClosureImprecision,
				Tier3Sub:      Tier3SubNonInheritedCompanionLink,
				Op:            DerefMapWrite,
				Target:        "m",
				CompanionName: "ok",
				WriteLine:     22,
				Origin:        MsgOriginCandidate{Kind: MsgOriginMapLookup},
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m" (map lookup) inside closure; companion "ok" may be modified at line 22 before this closure runs (or failed closure-inheritance invariants); check "m" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 lost bare-local companion link NG004 kind (b)",
			req: DiagFormatRequest{
				Tier:          Tier3ClosureImprecision,
				Tier3Sub:      Tier3SubNonInheritedCompanionLink,
				CheckKind:     CheckPostUse,
				CheckLine:     19,
				WriteLine:     22,
				Target:        "res",
				CompanionName: "err",
				Origin:        MsgOriginCandidate{Kind: MsgOriginErrorCallResult},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "res" (result of error-returning call) inside closure: nil check at line 19 does not cover this use (companion "err" may be modified at line 22 before this closure runs, or failed closure-inheritance invariants); check "res" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 non-inherited copy-alias NG002 and NG004",
			req: DiagFormatRequest{
				Tier:           Tier3ClosureImprecision,
				Tier3Sub:       Tier3SubNonInheritedCopyAlias,
				Target:         "req.User",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "req"},
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "req.User" (field of exported parameter "req"): nilguard does not inherit enclosing copy-alias relation involving "req.User" into non-IIFE closures; check "req.User" inside the closure or bind a non-reassigned local before capturing`,
		},
		{
			name: "Tier 3 non-inherited copy-alias NG004 map write",
			req: DiagFormatRequest{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubNonInheritedCopyAlias,
				Op:        DerefMapWrite,
				CheckKind: CheckPostUse,
				CheckLine: 18,
				Target:    "req.Headers",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "req"},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "req.Headers" (field of exported parameter "req"): nil check at line 18 does not cover this use (nilguard does not inherit enclosing copy-alias relation involving "req.Headers" into non-IIFE closures); check "req.Headers" inside the closure or bind a non-reassigned local before capturing`,
		},
		// Tier 4 3-way selector, unsafe.Pointer, and unified superseding rule
		{
			name: "Tier 4 mutating call via GoStmt AST site NG004 kind (a)",
			req: DiagFormatRequest{
				Tier:      Tier4MayAlias,
				Tier4Site: goSite,
				CheckKind: CheckDominatingInvalidated,
				Target:    "p",
				WriteLine: 14,
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): prior nil check on "p" may not cover this use (possible mutating call at line 14); re-check for nil before dereferencing`,
		},
		{
			name: "Tier 4 mutating call NG002 and NG003",
			req: DiagFormatRequest{
				Tier:           Tier4MayAlias,
				Tier4Site:      callSite,
				Target:         "s.conn",
				IsCompoundPath: true,
				WriteLine:      15,
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "s.conn" (struct field): "s.conn" may be nil before dereference (possible mutating call at line 15); re-check for nil before dereferencing`,
		},
		{
			name: "Tier 4 mutating call NG003 uses may be nil on this path",
			req: DiagFormatRequest{
				Tier:      Tier4MayAlias,
				Tier4Site: callSite,
				Op:        DerefMapWrite,
				Target:    "m",
				WriteLine: 15,
				Origin:    MsgOriginCandidate{Kind: MsgOriginLocalVar},
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m" (local variable): "m" may be nil on this path (possible mutating call at line 15); re-check or initialize with make`,
		},
		{
			name: "Tier 4 containerElementWrite F2-16 indexing NG002 and NG004",
			req: DiagFormatRequest{
				Tier:        Tier4MayAlias,
				Tier4Select: Tier4SelectContainerElementWrite,
				Op:          DerefSliceIndex,
				Target:      "xs[0]",
				Container:   "xs",
				WriteLine:   13,
				Origin:      MsgOriginCandidate{Kind: MsgOriginDefaultElement},
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `possibly unguarded use of path "xs[0]" (element of slice/array): "xs[0]" may be nil (elements of "xs" may be modified at line 13); check for nil before dereferencing`,
		},
		{
			name: "Tier 4 containerElementWrite NG004 uses re-check",
			req: DiagFormatRequest{
				Tier:        Tier4MayAlias,
				Tier4Select: Tier4SelectContainerElementWrite,
				CheckKind:   CheckPostUse,
				CheckLine:   17,
				WriteLine:   13,
				Target:      "xs[0]",
				Container:   "xs",
				Origin:      MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "xs[0]" (zero-initialized local): nil check at line 17 does not cover this use (elements of "xs" may be modified at line 13); re-check for nil before dereferencing`,
		},
		{
			name: "Tier 4 aliasing write NG004 uses retained origin rather than field assigned before aliasing write",
			req: DiagFormatRequest{
				Tier:                     Tier4MayAlias,
				Tier4Select:              Tier4SelectAliasingWrite,
				CheckKind:                CheckDominatingInvalidated,
				FieldAssignedBeforeAlias: true,
				Target:                   "cur.next",
				IsCompoundPath:           true,
				WriteLine:                19,
				Origins:                  []MsgOriginCandidate{{Kind: MsgOriginFieldAssignedBeforeAlias}, {Kind: MsgOriginExportedField, Root: "cur"}},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "cur.next" (field of exported parameter "cur"): prior nil check on "cur.next" may not cover this use (possible aliasing write at line 19); re-check for nil before dereferencing`,
		},
		{
			name: "Tier 4 unsafe.Pointer NG003 and NG004 kind (a)",
			req: DiagFormatRequest{
				Tier:        Tier4MayAlias,
				Tier4Select: Tier4SelectUnsafePointer,
				Op:          DerefMapWrite,
				Target:      "qm",
				WriteLine:   12,
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "qm" converted via unsafe.Pointer at line 12; initialize with make or check for nil`,
		},
		{
			name: "Tier 4 unsafe.Pointer NG004 kind (a) deref and map write",
			req: DiagFormatRequest{
				Tier:        Tier4MayAlias,
				Tier4Select: Tier4SelectUnsafePointer,
				CheckKind:   CheckDominatingInvalidated,
				CheckLine:   14,
				WriteLine:   12,
				Target:      "q",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "q" converted via unsafe.Pointer at line 12: nil check at line 14 may not cover this use; check "q" before dereferencing`,
		},
		{
			name: "Tier 4 unsafe.Pointer NG004 kind (c) map write",
			req: DiagFormatRequest{
				Tier:        Tier4MayAlias,
				Tier4Select: Tier4SelectUnsafePointer,
				Op:          DerefMapWrite,
				CheckKind:   CheckBranchLocal,
				CheckLine:   16,
				WriteLine:   12,
				Target:      "qm",
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "qm" converted via unsafe.Pointer at line 12: nil check at line 16 does not cover this write; initialize with make or check for nil`,
		},
		{
			name: "Tier 4 superseded by later Tier 5 fall-through check",
			req: DiagFormatRequest{
				Tier:                      Tier4MayAlias,
				CandidateTiers:            []DiagTier{Tier5BranchOrFallThrough},
				Tier4Select:               Tier4SelectUnsafePointer,
				LaterCheckSupersedesTier4: true,
				Tier5Sub:                  Tier5SubNilFallThrough,
				CheckKind:                 CheckDominatingInvalidated,
				CheckLine:                 15,
				WriteLine:                 12,
				Target:                    "q",
				Origin:                    MsgOriginCandidate{Kind: MsgOriginLocalVar},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "q" (local variable): nil check at line 15 may not cover this use (branch may fall through); check for nil before dereferencing`,
		},
		{
			name: "Tier 4 superseded by later Tier 8 positive-guard branch merge",
			req: DiagFormatRequest{
				Tier:                      Tier4MayAlias,
				CandidateTiers:            []DiagTier{Tier8BranchMerge},
				Tier4Select:               Tier4SelectUnsafePointer,
				LaterCheckSupersedesTier4: true,
				CheckKind:                 CheckDominatingInvalidated,
				CheckLine:                 15,
				PathFromLine:              12,
				Target:                    "q",
				Origin:                    MsgOriginCandidate{Kind: MsgOriginLocalVar},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "q" (local variable): nil check at line 15 may not cover this use ("q" may be nil on a path from line 12); check for nil before dereferencing`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			assertDiag(t, tc.req, tc.wantCat, tc.wantMsg)
		})
	}

	t.Run("ClassifyTier4Site 3-way selector", func(t *testing.T) {
		if got := ClassifyTier4Site(callSite, true); got != Tier4SelectContainerElementWrite {
			t.Errorf("ClassifyTier4Site(directContainerElem) = %v, want %v", got, Tier4SelectContainerElementWrite)
		}
		if got := ClassifyTier4Site(callSite, false); got != Tier4SelectMutatingCall {
			t.Errorf("ClassifyTier4Site(CallExpr) = %v, want %v", got, Tier4SelectMutatingCall)
		}
		if got := ClassifyTier4Site(goSite, false); got != Tier4SelectMutatingCall {
			t.Errorf("ClassifyTier4Site(GoStmt) = %v, want %v", got, Tier4SelectMutatingCall)
		}
		if got := ClassifyTier4Site(assignSite, false); got != Tier4SelectAliasingWrite {
			t.Errorf("ClassifyTier4Site(AssignStmt) = %v, want %v", got, Tier4SelectAliasingWrite)
		}
	})
}

func TestPOL08c_Tiers5To8(t *testing.T) {
	tests := []struct {
		name    string
		req     DiagFormatRequest
		wantCat string
		wantMsg string
	}{
		// Tier 5 all 7 sub-variants
		{
			name: "Tier 5.1 proven-nil map write",
			req: DiagFormatRequest{
				Tier:      Tier5BranchOrFallThrough,
				Tier5Sub:  Tier5SubProvenNil,
				Op:        DerefMapWrite,
				CheckKind: CheckDominatingInvalidated,
				CheckLine: 11,
				Target:    "m",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `unguarded write to map "m" (exported parameter): "m" is nil on this branch (checked at line 11); initialize with make or return an error`,
		},
		{
			name: "Tier 5.2 call-killed == nil deref and map write",
			req: DiagFormatRequest{
				Tier:           Tier5BranchOrFallThrough,
				Tier5Sub:       Tier5SubCallKilledNil,
				CheckKind:      CheckDominatingInvalidated,
				CheckLine:      12,
				WriteLine:      13,
				Target:         "c.conn",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "c.conn" (struct field): nil check at line 12 may not cover this use (value may have been modified by call or channel operation at line 13); re-check for nil before dereferencing`,
		},
		{
			name: "Tier 5.2 call-killed == nil map write",
			req: DiagFormatRequest{
				Tier:      Tier5BranchOrFallThrough,
				Tier5Sub:  Tier5SubCallKilledNil,
				Op:        DerefMapWrite,
				CheckKind: CheckDominatingInvalidated,
				CheckLine: 12,
				WriteLine: 13,
				Target:    "c.m",
				Origin:    MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "c.m" (struct field): nil check at line 12 may not cover this write (value may have been modified by call or channel operation at line 13); initialize map with make() or check for nil before writing`,
		},
		{
			name: "Tier 5.3 if p == nil fall-through non-exported guidance and map write",
			req: DiagFormatRequest{
				Tier:           Tier5BranchOrFallThrough,
				Tier5Sub:       Tier5SubNilFallThrough,
				CheckKind:      CheckDominatingInvalidated,
				CheckLine:      14,
				Target:         "s.conn",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "s.conn" (struct field): nil check at line 14 may not cover this use (branch may fall through); check for nil before dereferencing`,
		},
		{
			name: "Tier 5.3 if m == nil fall-through map write",
			req: DiagFormatRequest{
				Tier:      Tier5BranchOrFallThrough,
				Tier5Sub:  Tier5SubNilFallThrough,
				Op:        DerefMapWrite,
				CheckKind: CheckDominatingInvalidated,
				CheckLine: 14,
				Target:    "m",
				Origin:    MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "m" (zero-initialized local): nil check at line 14 may not cover this use (branch may fall through); initialize map with make() or check for nil before writing`,
		},
		{
			name: "Tier 5.4 direct err != nil NG003 is written to",
			req: DiagFormatRequest{
				Tier:     Tier5BranchOrFallThrough,
				Tier5Sub: Tier5SubDirectErrNotNil,
				Op:       DerefMapWrite,
				Target:   "m",
				Origin:   MsgOriginCandidate{Kind: MsgOriginErrorCallResult},
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `unguarded write to map "m" (result of error-returning call): "m" is written to on the "err != nil" path where the call may have returned nil; initialize map with make() or check for nil before writing`,
		},
		{
			name: "Tier 5.4 direct err != nil NG004 hedged",
			req: DiagFormatRequest{
				Tier:      Tier5BranchOrFallThrough,
				Tier5Sub:  Tier5SubDirectErrNotNil,
				CheckKind: CheckPostUse,
				CheckLine: 18,
				Target:    "res",
				Origin:    MsgOriginCandidate{Kind: MsgOriginErrorCallResult},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "res" (result of error-returning call): nil check at line 18 may not cover this use ("res" is used on the "err != nil" path where the call may have returned nil); handle the error or check for nil before dereferencing`,
		},
		{
			name: "Tier 5.5-5.7 fall-throughs !ok and !errors.As deref map write and NG004",
			req: DiagFormatRequest{
				Tier:     Tier5BranchOrFallThrough,
				Tier5Sub: Tier5SubNotOkFallThrough,
				Target:   "v",
				Origin:   MsgOriginCandidate{Kind: MsgOriginMapLookup},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "v" (map lookup): "ok == false" branch may fall through without terminating before dereferencing "v"; check for nil before dereferencing`,
		},
		{
			name: "Tier 5.7 !errors.As fall-through NG001 and NG003 and NG004",
			req: DiagFormatRequest{
				Tier:     Tier5BranchOrFallThrough,
				Tier5Sub: Tier5SubNotErrorsAsFallThrough,
				Target:   "target",
				Origin:   MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "target" (zero-initialized local): "!errors.As(...)" branch may fall through without terminating before dereferencing "target"; check for nil before dereferencing`,
		},
		{
			name: "Tier 5.6 !ok fall-through NG003",
			req: DiagFormatRequest{
				Tier:     Tier5BranchOrFallThrough,
				Tier5Sub: Tier5SubNotOkFallThrough,
				Op:       DerefMapWrite,
				Target:   "m",
				Origin:   MsgOriginCandidate{Kind: MsgOriginMapLookup},
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m" (map lookup): "ok == false" branch may fall through without terminating before writing to map "m"; initialize map with make() or check for nil before writing`,
		},
		{
			name: "Tier 5.7 !errors.As fall-through NG004",
			req: DiagFormatRequest{
				Tier:      Tier5BranchOrFallThrough,
				Tier5Sub:  Tier5SubNotErrorsAsFallThrough,
				CheckKind: CheckPostUse,
				CheckLine: 20,
				Target:    "target",
				Origin:    MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "target" (zero-initialized local): nil check at line 20 may not cover this use ("!errors.As(...)" branch may fall through); check for nil before dereferencing`,
		},
		// Tier 6 prefix reassignment & errors.As
		{
			name: "Tier 6 prefix reassignment kind (a) auto-extracted base and kind (b) map write",
			req: DiagFormatRequest{
				Tier:           Tier6PrefixOrErrorsAs,
				Tier6Sub:       Tier6SubPrefixReassignment,
				CheckKind:      CheckDominatingInvalidated,
				CheckLine:      10,
				WriteLine:      12,
				Target:         "n.next",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of path "n.next" (struct field): nil check at line 10 may not cover this use (prefix "n" reassigned at line 12); re-check for nil before dereferencing`,
		},
		{
			name: "Tier 6 prefix reassignment kind (b) map write",
			req: DiagFormatRequest{
				Tier:       Tier6PrefixOrErrorsAs,
				Tier6Sub:   Tier6SubPrefixReassignment,
				Op:         DerefMapWrite,
				CheckKind:  CheckPostUse,
				CheckLine:  18,
				WriteLine:  13,
				Target:     "req.Headers",
				PrefixBase: "req",
				Origin:     MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "req"},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "req.Headers" (field of exported parameter "req"): nil check at line 18 does not cover this write (prefix "req" reassigned at line 13); re-check or initialize with make`,
		},
		{
			name: "Tier 6 errors.As modification kind (c) map write",
			req: DiagFormatRequest{
				Tier:      Tier6PrefixOrErrorsAs,
				Tier6Sub:  Tier6SubErrorsAsModification,
				Op:        DerefMapWrite,
				CheckKind: CheckBranchLocal,
				CheckLine: 18,
				WriteLine: 14,
				Target:    "t.Meta",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "t"},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "t.Meta" (field of exported parameter "t"): nil check at line 18 does not cover this write ("t.Meta" may have been modified by errors.As at line 14); re-check or initialize with make`,
		},
		// Tier 7 direct invalidation
		{
			name: "Tier 7 direct invalidation kind (a) map write unhedged",
			req: DiagFormatRequest{
				Tier:      Tier7DirectInvalidation,
				Op:        DerefMapWrite,
				CheckKind: CheckDominatingInvalidated,
				CheckLine: 10,
				WriteLine: 12,
				Target:    "m",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExplicitNil},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `unguarded write to map "m" (explicit nil): prior nil check at line 10 was invalidated by direct write at line 12; re-check or initialize with make`,
		},
		{
			name: "Tier 7 direct invalidation kind (b) hedged deref and map write",
			req: DiagFormatRequest{
				Tier:      Tier7DirectInvalidation,
				CheckKind: CheckPostUse,
				CheckLine: 16,
				WriteLine: 12,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExplicitNil},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (explicit nil): nil check at line 16 does not cover this use (direct write at line 12); re-check for nil before dereferencing`,
		},
		{
			name: "Tier 7 direct invalidation kind (c) hedged map write",
			req: DiagFormatRequest{
				Tier:      Tier7DirectInvalidation,
				Op:        DerefMapWrite,
				CheckKind: CheckBranchLocal,
				CheckLine: 16,
				WriteLine: 12,
				Target:    "m",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExplicitNil},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "m" (explicit nil): nil check at line 16 does not cover this use (direct write at line 12); re-check or initialize with make`,
		},
		// Tier 8 branch merge citing L2 (selected origin) over L1, ignoring guard stmt
		{
			name: "Tier 8 branch-merge POL-08c p := lookup() L1; if c { p = nil L2 } cites L2",
			req: DiagFormatRequest{
				Tier:   Tier8BranchMerge,
				Target: "p",
				Origins: []MsgOriginCandidate{
					{Kind: MsgOriginCallResult, Pos: token.Pos(100)},
					{Kind: MsgOriginExplicitNil, Pos: token.Pos(200)},
				},
				ReachingDefs: []ReachingDefCandidate{
					{Origin: MsgOriginCallResult, Pos: token.Pos(100), Line: 10, IsUnprovenEdge: true},
					{Origin: MsgOriginExplicitNil, Pos: token.Pos(150), Line: 11, IsUnprovenEdge: true, IsGuardStmt: true},
					{Origin: MsgOriginExplicitNil, Pos: token.Pos(200), Line: 12, IsUnprovenEdge: true},
				},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "p" (explicit nil): "p" may be nil on a path from line 12; initialize on all paths or check for nil before dereferencing`,
		},
		{
			name: "Tier 8 branch-merge NG003 and NG004 kind (a) map write",
			req: DiagFormatRequest{
				Tier:         Tier8BranchMerge,
				Op:           DerefMapWrite,
				Target:       "m",
				PathFromLine: 8,
				Origin:       MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `possibly unguarded write to map "m" (zero-initialized local): "m" may be nil on a path from line 8; re-check or initialize with make`,
		},
		{
			name: "Tier 8 branch-merge NG004 kind (a) deref and map write",
			req: DiagFormatRequest{
				Tier:         Tier8BranchMerge,
				Op:           DerefMapWrite,
				CheckKind:    CheckDominatingInvalidated,
				CheckLine:    15,
				PathFromLine: 8,
				Target:       "m",
				Origin:       MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "m" (zero-initialized local): nil check at line 15 may not cover this use ("m" may be nil on a path from line 8); re-check or initialize with make`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			assertDiag(t, tc.req, tc.wantCat, tc.wantMsg)
		})
	}
}

func TestPOL08d_Tiers9To12AndOverlapTieBreakers(t *testing.T) {
	tests := []struct {
		name    string
		req     DiagFormatRequest
		wantCat string
		wantMsg string
	}{
		{
			name: "Tier 9 post-use map write before the write",
			req: DiagFormatRequest{
				Tier:      Tier9PostUse,
				Op:        DerefMapWrite,
				CheckKind: CheckPostUse,
				CheckLine: 15,
				Target:    "m",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `unguarded write to map "m" (exported parameter): nil check at line 15 occurs after this write; move the nil check before the write`,
		},
		{
			name: "Tier 10 sibling-branch compound path and map write",
			req: DiagFormatRequest{
				Tier:      Tier10SiblingBranch,
				Op:        DerefMapWrite,
				CheckKind: CheckBranchLocal,
				CheckLine: 20,
				Target:    "req.Headers",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "req"},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "req.Headers" (field of exported parameter "req"): nil check at line 20 is on another branch and does not cover this use; re-check or initialize with make`,
		},
		{
			name: "Tier 11 kind (a) fallback deref and map write",
			req: DiagFormatRequest{
				Tier:      Tier11PriorFallback,
				CheckKind: CheckDominatingInvalidated,
				CheckLine: 11,
				Target:    "p",
				Origin:    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): prior nil check at line 11 may not cover this use; branch on the check or return an error before dereferencing`,
		},
		{
			name: "Tier 11 kind (a) fallback map write",
			req: DiagFormatRequest{
				Tier:      Tier11PriorFallback,
				Op:        DerefMapWrite,
				CheckKind: CheckDominatingInvalidated,
				CheckLine: 11,
				Target:    "m",
				Origin:    MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded write to map "m" (zero-initialized local): prior nil check at line 11 may not cover this write; initialize with make or check for nil`,
		},
		{
			name: "Tier 12 bare non-nil assert on map write with qualified receiver name",
			req: DiagFormatRequest{
				Tier:       Tier12Plain,
				Tier12Sub:  Tier12SubBareAssertNonNil,
				Op:         DerefMapWrite,
				Target:     "m",
				AssertName: "a.NotNilf",
				AssertLine: 14,
				Origin:     MsgOriginCandidate{Kind: MsgOriginZeroInitLocal},
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `unguarded write to map "m" (zero-initialized local): assert.NotNilf at line 14 does not stop execution; use require.NotNilf or check "m" before writing`,
		},
		{
			name: "Tier 12 bare nil-asserting assert on map write never suggests require",
			req: DiagFormatRequest{
				Tier:       Tier12Plain,
				Tier12Sub:  Tier12SubBareAssertNil,
				Op:         DerefMapWrite,
				Target:     "m",
				AssertName: "assert.True",
				AssertLine: 14,
				Origin:     MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryNilMapWrite,
			wantMsg: `unguarded write to map "m" (exported parameter): assert.True at line 14 asserts nil and does not stop execution; remove/invert the assertion or initialize "m" before writing`,
		},
		{
			name: "Tier 12 plain non-exported NG001 and NG002 use check for nil before dereferencing",
			req: DiagFormatRequest{
				Tier:           Tier12Plain,
				Target:         "cfg.DB",
				IsCompoundPath: true,
				Origin:         MsgOriginCandidate{Kind: MsgOriginStructField},
			},
			wantCat: CategoryUnguardedPath,
			wantMsg: `unguarded use of path "cfg.DB" (struct field): no nil check on "cfg.DB" dominates this use; check for nil before dereferencing`,
		},
		// POL-08d overlap precedence & (b) > (a) > (c) tie-breakers
		{
			name: "Tier 4 yields to Tier 5 proven-nil carve-out",
			req: DiagFormatRequest{
				Tier:                      Tier4MayAlias,
				CandidateTiers:            []DiagTier{Tier5BranchOrFallThrough},
				LaterCheckSupersedesTier4: true,
				Tier5Sub:                  Tier5SubProvenNil,
				CheckKind:                 CheckDominatingInvalidated,
				CheckLine:                 16,
				WriteLine:                 14,
				Target:                    "p",
				Origin:                    MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `unguarded use of pointer "p" (exported parameter): "p" is nil on this branch (checked at line 16); return an error, initialize "p", or handle the nil case before dereferencing`,
		},
		{
			name: "die() fall-through + post-use -> Tier 5 beats Tier 9",
			req: DiagFormatRequest{
				CandidateTiers: []DiagTier{Tier9PostUse, Tier5BranchOrFallThrough},
				Tier5Sub:       Tier5SubNilFallThrough,
				CheckKinds:     []CheckKind{CheckDominatingInvalidated, CheckPostUse},
				CheckLine:      12,
				Target:         "p",
				Origin:         MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): nil check at line 12 may not cover this use (branch may fall through); return an error or validate at the caller`,
		},
		{
			name: "err != nil fall-through + post-use -> Tier 5 beats Tier 9 without prior",
			req: DiagFormatRequest{
				CandidateTiers: []DiagTier{Tier9PostUse, Tier5BranchOrFallThrough},
				Tier5Sub:       Tier5SubErrNotNilFallThrough,
				CheckKinds:     []CheckKind{CheckPostUse},
				CheckLine:      18,
				Target:         "res",
				Origin:         MsgOriginCandidate{Kind: MsgOriginErrorCallResult},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "res" (result of error-returning call): nil check at line 18 may not cover this use ("err != nil" branch may fall through); return the error or check for nil`,
		},
		{
			name: "may-alias + post-use -> Tier 4 beats Tier 9 without prior",
			req: DiagFormatRequest{
				CandidateTiers: []DiagTier{Tier9PostUse, Tier4MayAlias},
				Tier4Select:    Tier4SelectMutatingCall,
				CheckLine:      19,
				WriteLine:      14,
				Target:         "p",
				Origin:         MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): nil check at line 19 does not cover this use (possible mutating call at line 14); re-check for nil before dereferencing`,
		},
		{
			name: "loop same-check tie for range xs { _ = p.X; if p == nil { return } } -> (b) > (a) > (c) Tier 8 kind (b)",
			req: DiagFormatRequest{
				CandidateTiers: []DiagTier{Tier8BranchMerge, Tier9PostUse, Tier11PriorFallback},
				CheckKinds:     []CheckKind{CheckDominatingInvalidated, CheckBranchLocal, CheckPostUse},
				CheckLine:      16,
				PathFromLine:   10,
				Target:         "p",
				Origin:         MsgOriginCandidate{Kind: MsgOriginExportedParam},
			},
			wantCat: CategoryIncompleteGuard,
			wantMsg: `possibly unguarded use of pointer "p" (exported parameter): nil check at line 16 does not cover this use ("p" may be nil on a path from line 10); check for nil before dereferencing`,
		},
		{
			name: "Tier 5 fall-through with subsequent non-nil merge yields to Tier 8",
			req: DiagFormatRequest{
				Tier:                  Tier5BranchOrFallThrough,
				Tier5Sub:              Tier5SubErrNotNilFallThrough,
				SubsequentNonNilMerge: true,
				PathFromLine:          11,
				Target:                "res",
				Origin:                MsgOriginCandidate{Kind: MsgOriginErrorCallResult},
			},
			wantCat: CategoryUnguardedPointer,
			wantMsg: `possibly unguarded use of pointer "res" (result of error-returning call): "res" may be nil on a path from line 11; initialize on all paths or check for nil before dereferencing`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			assertDiag(t, tc.req, tc.wantCat, tc.wantMsg)
		})
	}
}

func TestClosedOriginLabelsAndPrecedence(t *testing.T) {
	allKinds := []struct {
		cand        MsgOriginCandidate
		isRangeRead bool
		wantLabel   string
		wantBound   bool
	}{
		{MsgOriginCandidate{Kind: MsgOriginExplicitNil}, false, "explicit nil", false},
		{MsgOriginCandidate{Kind: MsgOriginZeroInitLocal}, false, "zero-initialized local", false},
		{MsgOriginCandidate{Kind: MsgOriginNamedResult}, false, "named result", false},
		{MsgOriginCandidate{Kind: MsgOriginNonStableMapLookup}, false, "non-stable map lookup", false},
		{MsgOriginCandidate{Kind: MsgOriginCapturedMapLookup}, false, "captured map lookup", false},
		{MsgOriginCandidate{Kind: MsgOriginMapLookup}, false, "map lookup", false},
		{MsgOriginCandidate{Kind: MsgOriginExportedParam}, false, "exported parameter", true},
		{MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "req"}, false, `field of exported parameter "req"`, true},
		{MsgOriginCandidate{Kind: MsgOriginExportedSliceElem, Root: "items"}, false, `element of exported slice parameter "items"`, true},
		{MsgOriginCandidate{Kind: MsgOriginExportedArrayElem, Root: "arr"}, false, `element of exported array parameter "arr"`, true},
		{MsgOriginCandidate{Kind: MsgOriginExportedFieldElem, Root: "req"}, false, `element of field of exported parameter "req"`, true},
		{MsgOriginCandidate{Kind: MsgOriginMethodReceiver}, false, "method receiver", false},
		{MsgOriginCandidate{Kind: MsgOriginPointerIndirection}, false, "pointer indirection", false},
		{MsgOriginCandidate{Kind: MsgOriginFieldAssignedBeforeAlias}, false, "field assigned before aliasing write", false},
		{MsgOriginCandidate{Kind: MsgOriginStructField}, false, "struct field", false},
		{MsgOriginCandidate{Kind: MsgOriginSliceOrArrayElem}, false, "element of slice/array", false},
		{MsgOriginCandidate{Kind: MsgOriginErrorCallResult}, false, "result of error-returning call", false},
		{MsgOriginCandidate{Kind: MsgOriginTypeAssertionResult}, false, "type assertion result", false},
		{MsgOriginCandidate{Kind: MsgOriginChannelReceive}, false, "channel receive", false},
		{MsgOriginCandidate{Kind: MsgOriginRangeElement}, false, "range element", false},
		{MsgOriginCandidate{Kind: MsgOriginPackageVar}, false, "package variable", false},
		{MsgOriginCandidate{Kind: MsgOriginCapturedLocal}, false, "captured local", false},
		{MsgOriginCandidate{Kind: MsgOriginUnexportedParam}, false, "unexported parameter", false},
		{MsgOriginCandidate{Kind: MsgOriginClosureParam}, false, "closure parameter", false},
		{MsgOriginCandidate{Kind: MsgOriginCallResult}, false, "call result", false},
		{MsgOriginCandidate{Kind: MsgOriginLocalVar}, false, "local variable", false},
		{MsgOriginCandidate{Kind: MsgOriginDefaultElement}, false, "element of slice/array", false},
		{MsgOriginCandidate{Kind: MsgOriginDefaultElement}, true, "range element", false},
	}

	for _, tc := range allKinds {
		t.Run(tc.wantLabel, func(t *testing.T) {
			if tc.cand.Kind.IsExportedBoundary() != tc.wantBound {
				t.Errorf("%v.IsExportedBoundary() = %v, want %v", tc.cand.Kind, tc.cand.Kind.IsExportedBoundary(), tc.wantBound)
			}
			ctx := OriginSelectContext{
				Tier:        Tier4MayAlias,
				Category:    CategoryUnguardedPath,
				Target:      "cur.next",
				IsRangeRead: tc.isRangeRead,
			}
			gotKind, gotLabel := SelectOriginLabel(ctx, []MsgOriginCandidate{tc.cand}, nil)
			if gotKind != tc.cand.Kind {
				t.Errorf("SelectOriginLabel kind = %v, want %v", gotKind, tc.cand.Kind)
			}
			if gotLabel != tc.wantLabel {
				t.Errorf("SelectOriginLabel label = %q, want %q", gotLabel, tc.wantLabel)
			}
		})
	}

	t.Run("strict closed total-order within equal reportability class", func(t *testing.T) {
		for i := MsgOriginExplicitNil; i < MsgOriginDefaultElement; i++ {
			a := MsgOriginCandidate{Kind: i, Class: OriginClassStrictDefaultTrusted, Root: "a"}
			b := MsgOriginCandidate{Kind: i + 1, Class: OriginClassStrictDefaultTrusted, Root: "a"}
			gotKind, _ := SelectOriginLabel(OriginSelectContext{Tier: Tier4MayAlias, Category: CategoryUnguardedPath}, []MsgOriginCandidate{b, a}, nil)
			if gotKind != i {
				t.Errorf("expected %v to outrank %v, got %v", i, i+1, gotKind)
			}
		}
	})

	t.Run("reportability class beats closed-order position and token.Pos breaks ties", func(t *testing.T) {
		// Error-returning call with concrete local nil-evidence beats exported parameter;
		// exported parameter beats ok==true map lookup (strict default-trusted).
		errCallNilEv := MsgOriginCandidate{Kind: MsgOriginErrorCallResult, HasLocalNilEvidence: true, Pos: token.Pos(50)}
		expParam := MsgOriginCandidate{Kind: MsgOriginExportedParam, Pos: token.Pos(10)}
		okMapTrusted := MsgOriginCandidate{Kind: MsgOriginMapLookup, Class: OriginClassStrictDefaultTrusted, Pos: token.Pos(5)}
		defaultElem := MsgOriginCandidate{Kind: MsgOriginDefaultElement, HasLocalNilEvidence: true, Pos: token.Pos(1)} // defaultElementOrigin stays strict default-trusted

		gotKind, gotLabel := SelectOriginLabel(OriginSelectContext{Tier: Tier8BranchMerge}, []MsgOriginCandidate{defaultElem, okMapTrusted, expParam, errCallNilEv}, nil)
		if gotKind != MsgOriginErrorCallResult || gotLabel != "result of error-returning call" {
			t.Errorf("got (%v, %q), want (MsgOriginErrorCallResult, result of error-returning call)", gotKind, gotLabel)
		}

		gotKind, gotLabel = SelectOriginLabel(OriginSelectContext{Tier: Tier8BranchMerge}, []MsgOriginCandidate{defaultElem, okMapTrusted, expParam}, nil)
		if gotKind != MsgOriginExportedParam || gotLabel != "exported parameter" {
			t.Errorf("got (%v, %q), want (MsgOriginExportedParam, exported parameter)", gotKind, gotLabel)
		}

		// Earliest valid token.Pos and Root tie-break.
		later := MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "b", Pos: token.Pos(40)}
		earlier := MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "z", Pos: token.Pos(20)}
		noPos := MsgOriginCandidate{Kind: MsgOriginExportedField, Root: "a"}
		_, gotLabel = SelectOriginLabel(OriginSelectContext{Tier: Tier12Plain}, []MsgOriginCandidate{noPos, later, earlier}, nil)
		if gotLabel != `field of exported parameter "z"` {
			t.Errorf("pos tie-break got %q, want field of exported parameter \"z\"", gotLabel)
		}

		_, gotLabel = SelectOriginLabel(OriginSelectContext{Tier: Tier12Plain}, []MsgOriginCandidate{
			{Kind: MsgOriginExportedField, Root: "b"},
			{Kind: MsgOriginExportedField, Root: "a"},
		}, nil)
		if gotLabel != `field of exported parameter "a"` {
			t.Errorf("root tie-break got %q, want field of exported parameter \"a\"", gotLabel)
		}
	})
}

func TestSubOrderPrecedenceAndEdgeFallbacks(t *testing.T) {
	t.Run("CheckKind iota aligns 1-to-1 with checkKindPriority", func(t *testing.T) {
		if CheckNone != 0 || CheckBranchLocal != 1 || CheckDominatingInvalidated != 2 || CheckPostUse != 3 {
			t.Fatalf("unexpected CheckKind iota values: None=%d BranchLocal=%d Dominating=%d PostUse=%d",
				CheckNone, CheckBranchLocal, CheckDominatingInvalidated, CheckPostUse)
		}
		for _, ck := range []CheckKind{CheckNone, CheckBranchLocal, CheckDominatingInvalidated, CheckPostUse} {
			if checkKindPriority(ck) != int(ck) {
				t.Errorf("checkKindPriority(%v) = %d, want %d", ck, checkKindPriority(ck), ck)
			}
		}
		if got := ResolveCheckKind(CheckBranchLocal, CheckDominatingInvalidated, CheckPostUse); got != CheckPostUse {
			t.Errorf("ResolveCheckKind((c), (a), (b)) = %v, want CheckPostUse", got)
		}
	})

	t.Run("sub-tier candidate precedence Tiers 3, 5, 6, 12 including primary=#1 vs lower candidates", func(t *testing.T) {
		// Primary = #1 highest-priority sub-kind MUST beat lower-priority Candidates!
		_, msg3Top := FormatDiagnostic(DiagFormatRequest{
			Tier:            Tier3ClosureImprecision,
			Tier3Sub:        Tier3SubClosureWriteScalar,
			Tier3Candidates: []Tier3SubKind{Tier3SubPostCreationGuard, Tier3SubNonInheritedCopyAlias},
			Target:          "p",
			WriteLine:       14,
			Origin:          MsgOriginCandidate{Kind: MsgOriginExportedParam},
		})
		if !strings.Contains(msg3Top, `"p" may be modified by closure at line 14`) {
			t.Errorf("primary=#1 Tier3SubClosureWriteScalar lost to lower candidates: %s", msg3Top)
		}

		_, msg5Top := FormatDiagnostic(DiagFormatRequest{
			Tier:            Tier5BranchOrFallThrough,
			Tier5Sub:        Tier5SubProvenNil,
			Tier5Candidates: []Tier5SubKind{Tier5SubNotOkFallThrough, Tier5SubErrNotNilFallThrough},
			CheckLine:       12,
			Target:          "p",
			Origin:          MsgOriginCandidate{Kind: MsgOriginExportedParam},
		})
		if !strings.Contains(msg5Top, `"p" is nil on this branch (checked at line 12)`) {
			t.Errorf("primary=#1 Tier5SubProvenNil lost to lower candidates: %s", msg5Top)
		}

		_, msg6Top := FormatDiagnostic(DiagFormatRequest{
			Tier:            Tier6PrefixOrErrorsAs,
			Tier6Sub:        Tier6SubPrefixReassignment,
			Tier6Candidates: []Tier6SubKind{Tier6SubErrorsAsModification},
			CheckLine:       10,
			WriteLine:       12,
			Target:          "s.conn",
			Origin:          MsgOriginCandidate{Kind: MsgOriginStructField},
		})
		if !strings.Contains(msg6Top, `prefix "s" reassigned at line 12`) {
			t.Errorf("primary=#1 Tier6SubPrefixReassignment lost to lower candidates: %s", msg6Top)
		}

		// Auto (0) primary yields to non-empty Candidates.
		_, msg3Auto := FormatDiagnostic(DiagFormatRequest{
			Tier:            Tier3ClosureImprecision,
			Tier3Candidates: []Tier3SubKind{Tier3SubPostCreationGuard},
			Target:          "p",
			WriteLine:       19,
			Origin:          MsgOriginCandidate{Kind: MsgOriginExportedParam},
		})
		if !strings.Contains(msg3Auto, "after closure creation (checked at line 19)") {
			t.Errorf("Tier3SubAuto wrongly overrode candidate: %s", msg3Auto)
		}

		_, msg5Auto := FormatDiagnostic(DiagFormatRequest{
			Tier:            Tier5BranchOrFallThrough,
			Tier5Candidates: []Tier5SubKind{Tier5SubNotOkFallThrough},
			Target:          "v",
			Origin:          MsgOriginCandidate{Kind: MsgOriginMapLookup},
		})
		if !strings.Contains(msg5Auto, `"ok == false" branch may fall through`) {
			t.Errorf("Tier5SubAuto wrongly overrode candidate: %s", msg5Auto)
		}

		_, msg6Auto := FormatDiagnostic(DiagFormatRequest{
			Tier:            Tier6PrefixOrErrorsAs,
			Tier6Candidates: []Tier6SubKind{Tier6SubErrorsAsModification},
			CheckLine:       10,
			WriteLine:       14,
			Target:          "t.Inner",
			Origin:          MsgOriginCandidate{Kind: MsgOriginStructField},
		})
		if !strings.Contains(msg6Auto, `"t.Inner" may have been modified by errors.As at line 14`) {
			t.Errorf("Tier6SubAuto wrongly overrode candidate: %s", msg6Auto)
		}
		_, msg3 := FormatDiagnostic(DiagFormatRequest{
			Tier:            Tier3ClosureImprecision,
			Tier3Sub:        Tier3SubNonInheritedCopyAlias,
			Tier3Candidates: []Tier3SubKind{Tier3SubPostCreationGuard, Tier3SubPostCreationNonLiteral},
			Target:          "p",
			WriteLine:       14,
			Origin:          MsgOriginCandidate{Kind: MsgOriginExportedParam},
		})
		if !strings.Contains(msg3, "may be modified by enclosing scope at line 14") {
			t.Errorf("Tier 3 sub-order failed: %s", msg3)
		}

		_, msg5 := FormatDiagnostic(DiagFormatRequest{
			Tier:            Tier5BranchOrFallThrough,
			Tier5Sub:        Tier5SubNotErrorsAsFallThrough,
			Tier5Candidates: []Tier5SubKind{Tier5SubNotOkFallThrough, Tier5SubCallKilledNil},
			CheckLine:       10,
			WriteLine:       11,
			Target:          "p",
			Origin:          MsgOriginCandidate{Kind: MsgOriginExportedParam},
		})
		if !strings.Contains(msg5, "value may have been modified by call or channel operation at line 11") {
			t.Errorf("Tier 5 sub-order failed: %s", msg5)
		}

		_, msg6 := FormatDiagnostic(DiagFormatRequest{
			Tier:            Tier6PrefixOrErrorsAs,
			Tier6Sub:        Tier6SubErrorsAsModification,
			Tier6Candidates: []Tier6SubKind{Tier6SubErrorsAsModification, Tier6SubPrefixReassignment},
			CheckLine:       10,
			WriteLine:       12,
			Target:          "s.conn",
			Origin:          MsgOriginCandidate{Kind: MsgOriginStructField},
		})
		if !strings.Contains(msg6, `prefix "s" reassigned at line 12`) {
			t.Errorf("Tier 6 sub-order failed: %s", msg6)
		}

		_, msg12 := FormatDiagnostic(DiagFormatRequest{
			Tier:             Tier12Plain,
			Tier12Candidates: []Tier12SubKind{Tier12SubPlain, Tier12SubBareAssertNil, Tier12SubBareAssertNonNil},
			Target:           "p",
			AssertLine:       9,
			Origin:           MsgOriginCandidate{Kind: MsgOriginExportedParam},
		})
		if !strings.Contains(msg12, "use require.NotNil") {
			t.Errorf("Tier 12 sub-order failed: %s", msg12)
		}
	})

	t.Run("SelectBranchMergeLine fallback and defaultElementOrigin matching", func(t *testing.T) {
		defs := []ReachingDefCandidate{
			{Origin: MsgOriginCallResult, Line: 30, IsUnprovenEdge: true},
			{Origin: MsgOriginExportedParam, Line: 10, IsUnprovenEdge: false}, // proven edge ignored
			{Origin: MsgOriginLocalVar, Line: 20, IsUnprovenEdge: true},
		}
		if got := SelectBranchMergeLine(MsgOriginPackageVar, defs, 99); got != 20 {
			t.Errorf("fallback unmatched origin = %d, want 20", got)
		}
		if got := SelectBranchMergeLine(MsgOriginDefaultElement, []ReachingDefCandidate{
			{Origin: MsgOriginRangeElement, Line: 14, IsUnprovenEdge: true},
		}, 99); got != 14 {
			t.Errorf("defaultElementOrigin matching = %d, want 14", got)
		}
		if got := SelectBranchMergeLine(MsgOriginPackageVar, nil, 42); got != 42 {
			t.Errorf("empty defs fallback = %d, want 42", got)
		}
	})

	t.Run("graceful zero and partial edge inputs never panic", func(t *testing.T) {
		edgeCases := []DiagFormatRequest{
			{},
			{IsExportedFunc: true},
			{IsExportedFunc: true, PathDepth: 1, Target: "req.User"},
			{IsExportedFunc: true, PathDepth: 1, Target: "_"},
			{IsRangeRead: true},
			{Op: DerefSliceIndex},
			{PathDepth: 2},
			{CheckKind: CheckPostUse},
			{CheckKind: CheckBranchLocal},
			{CheckKind: CheckDominatingInvalidated},
			{Category: CategoryIncompleteGuard},
			{Tier: Tier11PriorFallback, CheckKind: CheckPostUse},
			{Tier: Tier11PriorFallback, CheckKind: CheckBranchLocal},
			{CandidateTiers: []DiagTier{Tier10SiblingBranch}},
			{CandidateTiers: []DiagTier{Tier11PriorFallback}},
			{Tier: DiagTier(255), CheckKind: CheckKind(255)},
			{Origin: MsgOriginCandidate{Kind: MsgOriginExportedField}},
			{Origin: MsgOriginCandidate{Kind: MsgOriginExportedSliceElem}},
			{Origin: MsgOriginCandidate{Kind: MsgOriginExportedArrayElem}},
			{Origin: MsgOriginCandidate{Kind: MsgOriginExportedFieldElem}},
			{Origin: MsgOriginCandidate{Kind: MsgOriginKind(255)}},
			{Origin: MsgOriginCandidate{Kind: MsgOriginLocalVar}, Origins: []MsgOriginCandidate{{Kind: MsgOriginExplicitNil}}},
			{Tier: Tier3ClosureImprecision, Tier3Sub: Tier3SubClosureWriteContainer},
			{Tier: Tier3ClosureImprecision, Tier3Sub: Tier3SubPostCreationLiteralNil},
			{Tier: Tier6PrefixOrErrorsAs, Target: "fn()"},
			{Tier: Tier12Plain, Tier12Sub: Tier12SubBareAssertNonNil},
		}
		for i, req := range edgeCases {
			cat, msg := FormatDiagnostic(req)
			if cat == "" || msg == "" {
				t.Errorf("edge case %d produced empty output: (%q, %q)", i, cat, msg)
			}
		}

		if g := SelectGuidance(Tier2OuterClosureGuard, DerefMapWrite, CategoryIncompleteGuard, false, false, MsgOriginNone, Tier4SelectAliasingWrite, Tier5SubProvenNil); g == "" {
			t.Error("expected non-empty fallback map-write guidance")
		}
		if g := SelectGuidance(Tier2OuterClosureGuard, DerefPointer, CategoryIncompleteGuard, false, false, MsgOriginNone, Tier4SelectAliasingWrite, Tier5SubProvenNil); g == "" {
			t.Error("expected non-empty fallback deref guidance")
		}
		if got := renderOriginCandidate(MsgOriginCandidate{Kind: MsgOriginNone}, "x", false); got != "local variable" {
			t.Errorf("renderOriginCandidate(MsgOriginNone) = %q, want local variable", got)
		}
		if c := compareValidPos(token.NoPos, token.Pos(10)); c != 1 {
			t.Errorf("compareValidPos(NoPos, 10) = %d, want 1", c)
		}

		moreEdges := []DiagFormatRequest{
			{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubPostCreationLiteralNil,
				Target:    "c",
				Origins:   []MsgOriginCandidate{{Kind: MsgOriginExplicitNil}},
				WriteLine: 18,
			},
			{
				Tier:    Tier12Plain,
				Target:  "p",
				Origins: []MsgOriginCandidate{{Kind: MsgOriginNone}, {Kind: MsgOriginExportedParam}},
			},
			{
				Tier:            Tier3ClosureImprecision,
				Tier3Sub:        Tier3SubPostCreationLiteralNil,
				Tier3Candidates: []Tier3SubKind{Tier3SubPostCreationGuard},
				Target:          "c",
				WriteLine:       18,
			},
			{
				Tier:            Tier5BranchOrFallThrough,
				Tier5Sub:        Tier5SubCallKilledNil,
				Tier5Candidates: []Tier5SubKind{Tier5SubNotOkFallThrough},
				CheckLine:       10,
				WriteLine:       11,
				Target:          "p",
			},
			{
				Tier:            Tier6PrefixOrErrorsAs,
				Tier6Sub:        Tier6SubErrorsAsModification,
				Tier6Candidates: []Tier6SubKind{Tier6SubKind(99)},
				CheckLine:       10,
				WriteLine:       11,
				Target:          "t.Inner",
			},
			{
				Tier:     Tier12Plain,
				Category: CategoryUnguardedPointer,
				Target:   "a.b",
			},
			{
				Tier:             Tier6PrefixOrErrorsAs,
				CarriedCheckLine: 12,
				WriteLine:        14,
				Target:           "s",
			},
			{
				Tier:      Tier1Untracked,
				Tier1Sub:  Tier1DirectCoveredMapDefaultTrustedWrite,
				WriteLine: 11,
				Target:    "m[fn()]",
			},
			{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubClosureWriteContainer,
				Target:    "xs[i]",
				WriteLine: 14,
			},
			{
				Tier:                    Tier3ClosureImprecision,
				Tier3Sub:                Tier3SubCarriedLimitation3,
				Tier4Select:             Tier4SelectUnsafePointer,
				IsCarriedEnclosingCheck: true,
				Target:                  "q",
			},
			{
				Tier:      Tier3ClosureImprecision,
				Tier3Sub:  Tier3SubNonInheritedCompanionLink,
				Target:    "res",
				WriteLine: 18,
			},
		}
		for i, req := range moreEdges {
			cat, msg := FormatDiagnostic(req)
			if cat == "" || msg == "" {
				t.Errorf("moreEdges[%d] produced empty output: (%q, %q)", i, cat, msg)
			}
		}
	})
}

func TestOriginSetToFormatDiagnosticIntegration(t *testing.T) {
	t.Run("copied exported depth-1 field preserves original parameter Root on bare local target", func(t *testing.T) {
		// `u := req.User; _ = u.Name` -> target is "u", but OriginSet preserves Root: "req"!
		copiedFieldOrigins := NewOriginSet(OriginToken{
			Kind:      OriginExportedParamField,
			Depth:     ExportedDepth1,
			Root:      "req",
			AssignPos: token.Pos(12),
		})
		assertDiag(t, DiagFormatRequest{
			Tier:           Tier12Plain,
			IsExportedFunc: true,
			Target:         "u",
			Origins:        copiedFieldOrigins.MsgCandidates(),
		}, CategoryUnguardedPointer,
			`unguarded use of pointer "u" (field of exported parameter "req"): no nil check dominates this use; return an error or validate at the caller`)

		// Empty root on non-identifier target falls back cleanly to "exported parameter".
		emptyRootOrigins := NewOriginSet(OriginToken{
			Kind:      OriginExportedSliceElem,
			Depth:     ExportedDepth1,
			AssignPos: token.Pos(14),
		})
		assertDiag(t, DiagFormatRequest{
			Tier:           Tier12Plain,
			IsExportedFunc: true,
			Target:         "fn()",
			Origins:        emptyRootOrigins.MsgCandidates(),
		}, CategoryUnguardedPointer,
			`unguarded use of pointer "fn()" (exported parameter): no nil check dominates this use; return an error or validate at the caller`)
	})

	t.Run("dynamic concrete LocalNilEv in OriginSet outranks exported parameter while ok==true map lookup yields", func(t *testing.T) {
		// `func Handle(p *T) { if cond { var err error; p, err = load(); _ = err }; _ = p.X }`
		// Unchecked (..., error) result carries dynamic LocalNilEv=true and MUST outrank exported param p!
		expSet := NewOriginSet(OriginToken{
			Kind:      OriginExportedParam,
			Depth:     ExportedDepth0,
			AssignPos: token.Pos(10),
		})
		errCallSet := NewOriginSet(OriginToken{
			Kind:       OriginErrorReturnCall,
			Depth:      ExportedDepthInf,
			LocalNilEv: true,
			AssignPos:  token.Pos(40),
		})
		joined := JoinOriginSets(expSet, errCallSet)
		assertDiag(t, DiagFormatRequest{
			Tier:           Tier8BranchMerge,
			IsExportedFunc: true,
			Target:         "p",
			PathFromLine:   14,
			Origins:        joined.MsgCandidates(),
		}, CategoryUnguardedPointer,
			`possibly unguarded use of pointer "p" (result of error-returning call): "p" may be nil on a path from line 14; initialize on all paths or check for nil before dereferencing`)

		// Conversely, an ok==true map lookup has LocalNilEv=false, so exported param wins at the join!
		okMapSet := NewOriginSet(OriginToken{
			Kind:       OriginMapLookup,
			Depth:      ExportedDepthInf,
			LocalNilEv: false,
			AssignPos:  token.Pos(5),
		})
		joinedTrustedMap := JoinOriginSets(okMapSet, expSet)
		assertDiag(t, DiagFormatRequest{
			Tier:           Tier8BranchMerge,
			IsExportedFunc: true,
			Target:         "p",
			PathFromLine:   9,
			Origins:        joinedTrustedMap.MsgCandidates(),
		}, CategoryUnguardedPointer,
			`possibly unguarded use of pointer "p" (exported parameter): "p" may be nil on a path from line 9; initialize on all paths or check for nil before dereferencing`)
	})

	t.Run("downgraded OriginSet labels across guarded local re-seed, struct field, named result, and PreCaptureOrigins", func(t *testing.T) {
		callNode := &ast.CallExpr{Fun: ast.NewIdent("mutate")}

		// 1. Guarded zero-init local + mutate(&u) + ReseedUnguardedOrigins -> "local variable" in -strict.
		guardedLocal := SlotState{
			LocalNilEv: false,
			Unguarded:  OriginSet{},
			Retained:   OriginSetOf(OriginZeroValueLocal, ExportedDepthInf, 15),
		}
		downgradedLocal := ApplyIndirectDowngrade(guardedLocal, false, false, OriginLocalVar)
		reseededLocal := ReseedUnguardedOrigins(downgradedLocal.Retained)
		assertDiag(t, DiagFormatRequest{
			Tier:      Tier4MayAlias,
			Tier4Site: callNode,
			CheckKind: CheckDominatingInvalidated,
			Strict:    true,
			Target:    "u",
			WriteLine: 12,
			Origins:   reseededLocal.MsgCandidates(),
		}, CategoryIncompleteGuard,
			`possibly unguarded use of pointer "u" (local variable): prior nil check on "u" may not cover this use (possible mutating call at line 12); re-check for nil before dereferencing`)

		// 2. Omitted struct field downgraded via json.Unmarshal(b, &cfg) -> "struct field" in -strict.
		omittedField := SlotState{
			LocalNilEv: true,
			Unguarded:  OriginSetOf(OriginExplicitNilAssign, ExportedDepthInf, 22),
			Retained:   OriginSetOf(OriginExplicitNilAssign, ExportedDepthInf, 22),
		}
		downgradedField := ApplyIndirectDowngrade(omittedField, false, false, OriginStructField)
		assertDiag(t, DiagFormatRequest{
			Tier:           Tier4MayAlias,
			Tier4Site:      callNode,
			Strict:         true,
			Target:         "cfg.DB",
			IsCompoundPath: true,
			WriteLine:      16,
			Origins:        downgradedField.Unguarded.MsgCandidates(),
		}, CategoryUnguardedPath,
			`possibly unguarded use of path "cfg.DB" (struct field): "cfg.DB" may be nil before dereference (possible mutating call at line 16); re-check for nil before dereferencing`)

		// 3. Downgraded named result clears LocalNilEv so exported param outranks it at join,
		// while alone in -strict it still formats as "named result".
		namedResSlot := SlotState{
			LocalNilEv: true,
			Unguarded:  NewOriginSet(OriginToken{Kind: OriginNamedResult, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: 4}),
			Retained:   NewOriginSet(OriginToken{Kind: OriginNamedResult, Depth: ExportedDepthInf, LocalNilEv: true, AssignPos: 4}),
		}
		downgradedNamed := ApplyIndirectDowngrade(namedResSlot, false, false, OriginLocalVar)
		assertDiag(t, DiagFormatRequest{
			Tier:      Tier4MayAlias,
			Tier4Site: callNode,
			Strict:    true,
			Target:    "res",
			WriteLine: 11,
			Origins:   downgradedNamed.Unguarded.MsgCandidates(),
		}, CategoryUnguardedPointer,
			`possibly unguarded use of pointer "res" (named result): "res" may be nil before dereference (possible mutating call at line 11); re-check for nil before dereferencing`)

		expPlusDowngradedNamed := downgradedNamed.Unguarded.Union(OriginSetOf(OriginExportedParam, ExportedDepth0, 20))
		assertDiag(t, DiagFormatRequest{
			Tier:         Tier8BranchMerge,
			Target:       "res",
			PathFromLine: 8,
			Origins:      expPlusDowngradedNamed.MsgCandidates(),
		}, CategoryUnguardedPointer,
			`possibly unguarded use of pointer "res" (exported parameter): "res" may be nil on a path from line 8; initialize on all paths or check for nil before dereferencing`)

		// 4. PreCaptureOrigins projected directly from OriginSet into Tier 3 post-creation nil write.
		preCapture := NewOriginSet(OriginToken{
			Kind:      OriginExportedParamField,
			Depth:     ExportedDepth1,
			Root:      "req",
			AssignPos: 6,
		})
		postCapture := preCapture.WithToken(OriginToken{
			Kind:      OriginExplicitNilAssign,
			Depth:     ExportedDepthInf,
			AssignPos: 30,
		})
		assertDiag(t, DiagFormatRequest{
			Tier:              Tier3ClosureImprecision,
			Tier3Sub:          Tier3SubPostCreationLiteralNil,
			Target:            "u",
			WriteLine:         18,
			Origins:           postCapture.MsgCandidates(),
			PreCaptureOrigins: preCapture.MsgCandidates(),
		}, CategoryUnguardedPointer,
			`possibly unguarded use of pointer "u" (field of exported parameter "req"): "u" may be modified to nil by enclosing scope at line 18 before this closure runs; bind a non-reassigned local or check for nil inside the closure`)
	})
}
