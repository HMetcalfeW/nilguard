package analyzer

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"strings"
)

// DerefOpKind classifies the potentially panicking operation at the diagnostic site.
type DerefOpKind uint8

const (
	// DerefPointer is a pointer dereference, selector access, method call, or array-pointer range/index.
	DerefPointer DerefOpKind = iota
	// DerefMapWrite is a write to a potentially nil map (m[k] = v, m[k] += v, m[k]++).
	DerefMapWrite
	// DerefSliceIndex is an element dereference reached via slice or array indexing.
	DerefSliceIndex
)

// CheckKind classifies the CFG relation between a qualifying nil check and an unproven use ([R-CHECK]).
type CheckKind uint8

const (
	// CheckNone indicates no qualifying nil check applies to the use.
	CheckNone CheckKind = iota
	// CheckDominatingInvalidated represents [R-CHECK] kind (a): a prior nil check on a
	// reaching CFG path (incomplete, fall-through, unbranched, proven-nil, or invalidated).
	// Only kind (a) may emit phrases containing "prior".
	CheckDominatingInvalidated
	// CheckBranchLocal represents [R-CHECK] kind (c): a disjoint sibling-branch nil check
	// that is neither prior nor forward-reachable from the unproven use.
	CheckBranchLocal
	// CheckPostUse represents [R-CHECK] kind (b): a post-use nil check forward-reachable
	// from the unproven use with no intervening invalidating write or declaration re-execution.
	CheckPostUse
)

// checkKindPriority implements [R-CHECK]'s deterministic tie-breaker:
// post-use (b) > prior (a) > sibling-branch (c) > none.
func checkKindPriority(k CheckKind) int {
	switch k {
	case CheckPostUse:
		return 3
	case CheckDominatingInvalidated:
		return 2
	case CheckBranchLocal:
		return 1
	default:
		return 0
	}
}

// ResolveCheckKind selects the highest-priority CheckKind using [R-CHECK]'s
// deterministic tie-breaker: CheckPostUse (b) > CheckDominatingInvalidated (a) > CheckBranchLocal (c).
func ResolveCheckKind(primary CheckKind, extra ...CheckKind) CheckKind {
	best := primary
	if checkKindPriority(best) == 0 {
		best = CheckNone
	}
	for _, k := range extra {
		if checkKindPriority(k) > checkKindPriority(best) {
			best = k
		}
	}
	return best
}

// DiagTier identifies the strict total-order message template tier (1 > 2 > ... > 12) in [R-MSG].
type DiagTier uint8

const (
	// TierAuto selects the highest-ranked applicable tier automatically.
	TierAuto DiagTier = iota
	// Tier1Untracked covers non-stable expressions and depth->3 copies (Limitation #5).
	Tier1Untracked
	// Tier2OuterClosureGuard covers non-inherited outer nil guards in non-IIFE closures.
	Tier2OuterClosureGuard
	// Tier3ClosureImprecision covers closure writes, post-creation writes, unstable-err defers,
	// and non-IIFE closure capture imprecision (Limitation #2).
	Tier3ClosureImprecision
	// Tier4MayAlias covers may-alias writes, opaque/mutating calls, direct container element writes,
	// and hedged unsafe.Pointer conversions (Limitation #3).
	Tier4MayAlias
	// Tier5BranchOrFallThrough covers proven-nil branches, call-killed == nil branches,
	// explicit fall-through guards, and direct err != nil branches (Limitation #1 / anti-gaming).
	Tier5BranchOrFallThrough
	// Tier6PrefixOrErrorsAs covers prefix reassignments and errors.As sub-path modifications.
	Tier6PrefixOrErrorsAs
	// Tier7DirectInvalidation covers dominating direct writes/deletes/clears/shifts.
	Tier7DirectInvalidation
	// Tier8BranchMerge covers path-insensitive CFG branch merges citing earliest unproven RD line (Limitation #4).
	Tier8BranchMerge
	// Tier9PostUse covers post-use nil checks (kind (b)).
	Tier9PostUse
	// Tier10SiblingBranch covers disjoint sibling-branch nil checks (kind (c)).
	Tier10SiblingBranch
	// Tier11PriorFallback covers remaining prior nil checks (kind (a) fallback).
	Tier11PriorFallback
	// Tier12Plain covers bare statement-level assert.* calls and plain unguarded uses.
	Tier12Plain
)

// MsgOriginClass ranks candidate origins at CFG joins before closed-order tie-breaking ([R-JOIN], [R-MSG]).
type MsgOriginClass uint8

const (
	// OriginClassAuto infers the default reportability class from MsgOriginKind and HasLocalNilEvidence.
	OriginClassAuto MsgOriginClass = iota
	// OriginClassLocalNilEvidence is the highest-priority concrete local nil-evidence class.
	OriginClassLocalNilEvidence
	// OriginClassExportedBoundary is the exported function parameter boundary class (depth 0..1).
	OriginClassExportedBoundary
	// OriginClassStrictDefaultTrusted is the default-trusted (-strict reportable) class.
	OriginClassStrictDefaultTrusted
)

// MsgOriginKind enumerates the closed set of <origin> kinds in exact [R-MSG] total-order precedence,
// followed by the emission-time MsgOriginDefaultElement sentinel.
type MsgOriginKind uint8

const (
	// MsgOriginNone indicates an unspecified origin (falls back deterministically).
	MsgOriginNone MsgOriginKind = iota

	// Group 1: explicit nil / zero-value local (sub-order: explicit nil > zero-initialized local > named result).
	MsgOriginExplicitNil
	MsgOriginZeroInitLocal
	MsgOriginNamedResult

	// Group 2: map lookup (sub-order: non-stable map lookup > captured map lookup > map lookup).
	MsgOriginNonStableMapLookup
	MsgOriginCapturedMapLookup
	MsgOriginMapLookup

	// Group 3: exported boundary (sub-order: param > field > slice/array elem > elem of field).
	MsgOriginExportedParam
	MsgOriginExportedField
	MsgOriginExportedSliceElem
	MsgOriginExportedArrayElem
	MsgOriginExportedFieldElem

	// Group 4–5: method receiver > pointer indirection.
	MsgOriginMethodReceiver
	MsgOriginPointerIndirection

	// Group 6: struct field (sub-order: field assigned before aliasing write > struct field).
	MsgOriginFieldAssignedBeforeAlias
	MsgOriginStructField

	// Group 7–13: slice/array elem > (..., error) result > type assertion > channel > range > pkg var > captured local.
	MsgOriginSliceOrArrayElem
	MsgOriginErrorCallResult
	MsgOriginTypeAssertionResult
	MsgOriginChannelReceive
	MsgOriginRangeElement
	MsgOriginPackageVar
	MsgOriginCapturedLocal

	// Group 14: unexported parameter (sub-order: unexported parameter > closure parameter).
	MsgOriginUnexportedParam
	MsgOriginClosureParam

	// Group 15–16: call result > local variable.
	MsgOriginCallResult
	MsgOriginLocalVar

	// MsgOriginDefaultElement is the lowest-ranked strict default-trusted sentinel ([R-COPY], [R-MSG]),
	// rendered at Phase-2 emission time as "range element" (range) or "element of slice/array" (indexing)
	// only when no higher-ranked concrete origin survives.
	MsgOriginDefaultElement
)

// IsExportedBoundary reports whether k is one of the exported-parameter boundary origins ([R-MSG]).
func (k MsgOriginKind) IsExportedBoundary() bool {
	switch k {
	case MsgOriginExportedParam,
		MsgOriginExportedField,
		MsgOriginExportedSliceElem,
		MsgOriginExportedArrayElem,
		MsgOriginExportedFieldElem:
		return true
	default:
		return false
	}
}

func (k MsgOriginKind) isValid() bool {
	return k >= MsgOriginExplicitNil && k <= MsgOriginDefaultElement
}

func (k MsgOriginKind) defaultClass() MsgOriginClass {
	switch k {
	case MsgOriginExplicitNil,
		MsgOriginZeroInitLocal,
		MsgOriginNamedResult,
		MsgOriginNonStableMapLookup,
		MsgOriginCapturedMapLookup:
		return OriginClassLocalNilEvidence
	case MsgOriginExportedParam,
		MsgOriginExportedField,
		MsgOriginExportedSliceElem,
		MsgOriginExportedArrayElem,
		MsgOriginExportedFieldElem:
		return OriginClassExportedBoundary
	default:
		return OriginClassStrictDefaultTrusted
	}
}

// MsgOriginCandidate pairs an origin kind with its reportability class, root parameter name,
// and introducing token.Pos for deterministic join ranking ([R-JOIN], [R-MSG]).
type MsgOriginCandidate struct {
	Kind                MsgOriginKind
	Class               MsgOriginClass
	HasLocalNilEvidence bool
	Root                string
	Pos                 token.Pos
}

func (c MsgOriginCandidate) effectiveClass() MsgOriginClass {
	if c.Kind == MsgOriginDefaultElement {
		return OriginClassStrictDefaultTrusted
	}
	if c.HasLocalNilEvidence {
		return OriginClassLocalNilEvidence
	}
	if c.Class >= OriginClassLocalNilEvidence && c.Class <= OriginClassStrictDefaultTrusted {
		return c.Class
	}
	return c.Kind.defaultClass()
}

// OriginSelectContext provides tier and emission-site context needed for [R-MSG]'s
// closed <origin> precedence, Tier 3/4 carve-outs, and MsgOriginDefaultElement resolution.
type OriginSelectContext struct {
	Tier                     DiagTier
	Tier3Sub                 Tier3SubKind
	Category                 string
	Target                   string
	IsRangeRead              bool
	IsExportedFunc           bool
	PathDepth                int
	Op                       DerefOpKind
	FieldAssignedBeforeAlias bool
}

// Tier1SubKind selects the exact Tier 1 non-stable or depth->3 template ([R-MSG] Tier 1).
type Tier1SubKind uint8

const (
	Tier1SubDefault Tier1SubKind = iota
	// Direct non-stable map lookups.
	Tier1DirectCoveredMapCheckOrOk
	Tier1DirectCoveredMapProvenWrite
	Tier1DirectCoveredMapDefaultTrustedWrite
	Tier1DirectUncoveredMapFallThrough
	Tier1DirectUncoveredMapOtherCheck
	Tier1DirectUncoveredMapInvalidatedWrite
	Tier1DirectUncoveredMapNilOrReportableWrite
	// Direct non-map non-stable expressions.
	Tier1DirectCheckedCall
	Tier1DirectCheckedExpr
	Tier1DirectWrittenExprProven
	Tier1DirectWrittenExprUnproven
	Tier1DirectWrittenExprInvalidated
	// Copied locals (v := <expr>).
	Tier1CopyNonStableMap
	Tier1CopyNonStableExpr
	Tier1CopyNonStableCall
	Tier1CopyDepthGt3
)

func (s Tier1SubKind) isCopy() bool {
	return s >= Tier1CopyNonStableMap && s <= Tier1CopyDepthGt3
}

func (s Tier1SubKind) isUncoveredOrWriteSupersededDirect() bool {
	switch s {
	case Tier1DirectCoveredMapProvenWrite,
		Tier1DirectCoveredMapDefaultTrustedWrite,
		Tier1DirectUncoveredMapFallThrough,
		Tier1DirectUncoveredMapOtherCheck,
		Tier1DirectUncoveredMapInvalidatedWrite,
		Tier1DirectUncoveredMapNilOrReportableWrite,
		Tier1DirectWrittenExprProven,
		Tier1DirectWrittenExprUnproven,
		Tier1DirectWrittenExprInvalidated:
		return true
	default:
		return false
	}
}

// Tier1CopyReasonKind selects <srcReason> / <srcReasonNoPrior> for Tier 1 copied locals.
type Tier1CopyReasonKind uint8

const (
	Tier1ReasonPriorCheck Tier1CopyReasonKind = iota
	Tier1ReasonProvenWrite
	Tier1ReasonUnprovenWrite
	Tier1ReasonInvalidatedWrite
)

// Tier3SubKind enumerates all Tier 3 sub-cases in exact [R-MSG] sub-order precedence.
type Tier3SubKind uint8

const (
	Tier3SubClosureWriteScalar Tier3SubKind = iota
	Tier3SubClosureWriteContainer
	Tier3SubPostCreationLiteralNil
	Tier3SubPostCreationNonLiteral
	Tier3SubUnstableErrDefer
	Tier3SubCarriedLimitation5Copy
	Tier3SubCarriedLimitation3
	Tier3SubCarriedLimitation1
	Tier3SubCarriedBranchMerge
	Tier3SubPostCreationGuard
	Tier3SubNonInheritedNonNilState
	Tier3SubNonInheritedPresenceLink
	Tier3SubNonInheritedCompanionLink
	Tier3SubNonInheritedCopyAlias
)

// Tier4Selector selects the 3-way parenthetical or unsafe.Pointer variant in [R-MSG] Tier 4
// (and Tier 3 carried Limitation #3).
type Tier4Selector uint8

const (
	Tier4SelectAliasingWrite Tier4Selector = iota
	Tier4SelectMutatingCall
	Tier4SelectContainerElementWrite
	Tier4SelectUnsafePointer
)

// ClassifyTier4Site maps an invalidating/downgrading AST node to [R-MSG] Tier 4's 3-way selector.
func ClassifyTier4Site(site ast.Node, isDirectContainerElemWrite bool) Tier4Selector {
	if isDirectContainerElemWrite {
		return Tier4SelectContainerElementWrite
	}
	switch site.(type) {
	case *ast.CallExpr, *ast.GoStmt:
		return Tier4SelectMutatingCall
	default:
		return Tier4SelectAliasingWrite
	}
}

// Tier5SubKind enumerates all 7 Tier 5 sub-cases in exact [R-MSG] zero-tie sub-order.
type Tier5SubKind uint8

const (
	Tier5SubProvenNil Tier5SubKind = iota
	Tier5SubCallKilledNil
	Tier5SubNilFallThrough
	Tier5SubDirectErrNotNil
	Tier5SubErrNotNilFallThrough
	Tier5SubNotOkFallThrough
	Tier5SubNotErrorsAsFallThrough
)

// Tier6SubKind enumerates Tier 6 sub-cases in exact [R-MSG] sub-order (prefix reassignment > errors.As).
type Tier6SubKind uint8

const (
	Tier6SubPrefixReassignment Tier6SubKind = iota
	Tier6SubErrorsAsModification
)

// Tier12SubKind enumerates Tier 12 sub-cases in exact [R-MSG] sub-order.
type Tier12SubKind uint8

const (
	Tier12SubPlain Tier12SubKind = iota
	Tier12SubBareAssertNonNil
	Tier12SubBareAssertNil
)

func tier12SubPriority(s Tier12SubKind) int {
	switch s {
	case Tier12SubBareAssertNonNil:
		return 3
	case Tier12SubBareAssertNil:
		return 2
	default:
		return 1
	}
}

// ReachingDefCandidate represents an incoming-edge reaching definition for [R-MSG] Tier 8's
// earliest-token.Pos line-citation rule.
type ReachingDefCandidate struct {
	Origin         MsgOriginKind
	Pos            token.Pos
	Line           int
	IsUnprovenEdge bool
	IsGuardStmt    bool
}

// DiagFormatRequest supplies all facts needed to format a deterministic 4-part [R-MSG] diagnostic.
type DiagFormatRequest struct {
	// Target expression or path being dereferenced or written (e.g. "req", "req.User", "items[i]", "m").
	Target string
	// Op classifies pointer dereference vs. nil-map write vs. slice/array element index.
	Op DerefOpKind
	// Category optionally supplies a pre-selected category; FormatDiagnostic enforces NG004 > NG003 > NG002 > NG001.
	Category string

	// Mode & function context.
	IsExportedFunc bool
	Strict         bool
	PathDepth      int
	IsCompoundPath bool
	IsRangeRead    bool

	// Check-kind inputs ([R-CHECK] (b) > (a) > (c)).
	CheckKind  CheckKind
	CheckKinds []CheckKind
	CheckLine  int

	// Tier & overlap inputs ([R-MSG] 1 > 2 > ... > 12).
	Tier           DiagTier
	CandidateTiers []DiagTier

	// Superseding / carve-out flags for overlapping tiers ([R-MSG] Tiers 1–8).
	InnerClosureProvenNil     bool
	LaterCheckSupersedesTier4 bool
	SubsequentNonNilMerge     bool

	// Origin candidates ([R-JOIN], [R-MSG]).
	Origin                   MsgOriginCandidate
	Origins                  []MsgOriginCandidate
	PreCaptureOrigins        []MsgOriginCandidate
	FieldAssignedBeforeAlias bool

	// Tier 1 fields.
	Tier1Sub             Tier1SubKind
	Tier1CopyReason      Tier1CopyReasonKind
	SourceExpr           string
	SourceLine           int
	IsPointerIndirection bool

	// Tier 3 fields.
	Tier3Sub                Tier3SubKind
	Tier3Candidates         []Tier3SubKind
	Container               string
	CompanionName           string
	CarriedCheckLine        int
	IsCarriedEnclosingCheck bool
	CarriedFallThroughCond  Tier5SubKind

	// Tier 4 fields.
	Tier4Select Tier4Selector
	Tier4Site   ast.Node
	WriteLine   int

	// Tier 5 fields.
	Tier5Sub        Tier5SubKind
	Tier5Candidates []Tier5SubKind

	// Tier 6 fields.
	Tier6Sub        Tier6SubKind
	Tier6Candidates []Tier6SubKind
	PrefixBase      string

	// Tier 8 fields.
	PathFromLine int
	ReachingDefs []ReachingDefCandidate

	// Tier 12 fields.
	Tier12Sub        Tier12SubKind
	Tier12Candidates []Tier12SubKind
	AssertName       string
	AssertLine       int
}

// SelectOriginLabel chooses the winning MsgOriginKind and renders its canonical [R-MSG] <origin> label.
func SelectOriginLabel(ctx OriginSelectContext, candidates []MsgOriginCandidate, preCapture []MsgOriginCandidate) (MsgOriginKind, string) {
	if ctx.Tier == Tier3ClosureImprecision && ctx.Tier3Sub == Tier3SubNonInheritedPresenceLink {
		return MsgOriginCapturedMapLookup, "captured map lookup"
	}
	if ctx.Tier == Tier4MayAlias && ctx.Category != CategoryIncompleteGuard && ctx.FieldAssignedBeforeAlias {
		return MsgOriginFieldAssignedBeforeAlias, "field assigned before aliasing write"
	}

	pool := candidates
	if ctx.Tier == Tier3ClosureImprecision && ctx.Tier3Sub == Tier3SubPostCreationLiteralNil {
		pool = filterPostCreationNilOrigins(candidates, preCapture, ctx.IsRangeRead)
	}

	best, ok := pickBestOriginCandidate(pool, ctx.Tier, ctx.Category)
	if !ok {
		best = fallbackOriginCandidate(ctx)
	}
	return best.Kind, renderOriginCandidate(best, ctx.Target, ctx.IsRangeRead)
}

func filterPostCreationNilOrigins(candidates, preCapture []MsgOriginCandidate, isRangeRead bool) []MsgOriginCandidate {
	src := candidates
	if len(preCapture) > 0 {
		src = preCapture
	}
	filtered := make([]MsgOriginCandidate, 0, len(src))
	for _, c := range src {
		if c.Kind.isValid() && c.Kind != MsgOriginExplicitNil {
			filtered = append(filtered, c)
		}
	}
	if len(filtered) > 0 {
		return filtered
	}
	for _, c := range src {
		if c.Kind == MsgOriginExplicitNil {
			if isRangeRead {
				return []MsgOriginCandidate{{Kind: MsgOriginDefaultElement}}
			}
			return []MsgOriginCandidate{{Kind: MsgOriginCapturedLocal}}
		}
	}
	return nil
}

func pickBestOriginCandidate(pool []MsgOriginCandidate, tier DiagTier, category string) (MsgOriginCandidate, bool) {
	var best MsgOriginCandidate
	found := false
	for _, raw := range pool {
		c := normalizeOriginForContext(raw, tier, category)
		if !c.Kind.isValid() {
			continue
		}
		if !found || compareOriginCandidates(c, best) < 0 {
			best = c
			found = true
		}
	}
	return best, found
}

func normalizeOriginForContext(c MsgOriginCandidate, tier DiagTier, category string) MsgOriginCandidate {
	if c.Kind == MsgOriginFieldAssignedBeforeAlias && (tier != Tier4MayAlias || category == CategoryIncompleteGuard) {
		c.Kind = MsgOriginStructField
	}
	return c
}

func compareOriginCandidates(a, b MsgOriginCandidate) int {
	if c := cmp.Compare(a.effectiveClass(), b.effectiveClass()); c != 0 {
		return c
	}
	if c := cmp.Compare(a.Kind, b.Kind); c != 0 {
		return c
	}
	if c := compareValidPos(a.Pos, b.Pos); c != 0 {
		return c
	}
	return cmp.Compare(a.Root, b.Root)
}

func compareValidPos(a, b token.Pos) int {
	aValid := a > token.NoPos
	bValid := b > token.NoPos
	if aValid && bValid {
		return cmp.Compare(a, b)
	}
	if aValid {
		return -1
	}
	if bValid {
		return 1
	}
	return 0
}

func fallbackOriginCandidate(ctx OriginSelectContext) MsgOriginCandidate {
	if ctx.IsExportedFunc && ctx.PathDepth == 0 {
		return MsgOriginCandidate{Kind: MsgOriginExportedParam}
	}
	if ctx.IsExportedFunc && ctx.PathDepth == 1 {
		if root := extractTargetRoot(ctx.Target); root != "" {
			return MsgOriginCandidate{Kind: MsgOriginExportedField, Root: root}
		}
		return MsgOriginCandidate{Kind: MsgOriginExportedParam}
	}
	if ctx.IsRangeRead {
		return MsgOriginCandidate{Kind: MsgOriginRangeElement}
	}
	if ctx.Op == DerefSliceIndex {
		return MsgOriginCandidate{Kind: MsgOriginSliceOrArrayElem}
	}
	if ctx.PathDepth >= 1 {
		return MsgOriginCandidate{Kind: MsgOriginStructField}
	}
	return MsgOriginCandidate{Kind: MsgOriginLocalVar}
}

func renderOriginCandidate(c MsgOriginCandidate, target string, isRangeRead bool) string {
	root := c.Root
	if root == "" {
		root = extractTargetRoot(target)
	}
	switch c.Kind {
	case MsgOriginExplicitNil:
		return "explicit nil"
	case MsgOriginZeroInitLocal:
		return "zero-initialized local"
	case MsgOriginNamedResult:
		return "named result"
	case MsgOriginNonStableMapLookup:
		return "non-stable map lookup"
	case MsgOriginCapturedMapLookup:
		return "captured map lookup"
	case MsgOriginMapLookup:
		return "map lookup"
	case MsgOriginExportedParam:
		return "exported parameter"
	case MsgOriginExportedField:
		if root == "" {
			return "exported parameter"
		}
		return fmt.Sprintf("field of exported parameter %q", root)
	case MsgOriginExportedSliceElem:
		if root == "" {
			return "exported parameter"
		}
		return fmt.Sprintf("element of exported slice parameter %q", root)
	case MsgOriginExportedArrayElem:
		if root == "" {
			return "exported parameter"
		}
		return fmt.Sprintf("element of exported array parameter %q", root)
	case MsgOriginExportedFieldElem:
		if root == "" {
			return "exported parameter"
		}
		return fmt.Sprintf("element of field of exported parameter %q", root)
	case MsgOriginMethodReceiver:
		return "method receiver"
	case MsgOriginPointerIndirection:
		return "pointer indirection"
	case MsgOriginFieldAssignedBeforeAlias:
		return "field assigned before aliasing write"
	case MsgOriginStructField:
		return "struct field"
	case MsgOriginSliceOrArrayElem:
		return "element of slice/array"
	case MsgOriginErrorCallResult:
		return "result of error-returning call"
	case MsgOriginTypeAssertionResult:
		return "type assertion result"
	case MsgOriginChannelReceive:
		return "channel receive"
	case MsgOriginRangeElement:
		return "range element"
	case MsgOriginPackageVar:
		return "package variable"
	case MsgOriginCapturedLocal:
		return "captured local"
	case MsgOriginUnexportedParam:
		return "unexported parameter"
	case MsgOriginClosureParam:
		return "closure parameter"
	case MsgOriginCallResult:
		return "call result"
	case MsgOriginLocalVar:
		return "local variable"
	case MsgOriginDefaultElement:
		if isRangeRead {
			return "range element"
		}
		return "element of slice/array"
	default:
		return "local variable"
	}
}

func extractTargetRoot(target string) string {
	t := strings.TrimSpace(target)
	if t == "" {
		return ""
	}
	cut := len(t)
	if idx := strings.IndexByte(t, '.'); idx >= 0 && idx < cut {
		cut = idx
	}
	if idx := strings.IndexByte(t, '['); idx >= 0 && idx < cut {
		cut = idx
	}
	root := strings.TrimSpace(t[:cut])
	if !token.IsIdentifier(root) || root == "_" {
		return ""
	}
	return root
}

// SelectBranchMergeLine implements [R-MSG] Tier 8's reaching-definition line citation rule:
// choose the earliest-token.Pos reaching definition on an unproven non-guard incoming edge
// supplying selectedOrigin, falling back to the earliest unproven non-guard incoming edge.
func SelectBranchMergeLine(selectedOrigin MsgOriginKind, defs []ReachingDefCandidate, fallbackLine int) int {
	bestMatchLine := 0
	var bestMatchPos token.Pos
	hasMatch := false

	bestAnyLine := 0
	var bestAnyPos token.Pos
	hasAny := false

	for _, d := range defs {
		if !d.IsUnprovenEdge || d.IsGuardStmt || d.Line <= 0 {
			continue
		}
		if !hasAny || isEarlierDef(d.Pos, d.Line, bestAnyPos, bestAnyLine) {
			bestAnyPos = d.Pos
			bestAnyLine = d.Line
			hasAny = true
		}
		if originMatchesReachingDef(selectedOrigin, d.Origin) {
			if !hasMatch || isEarlierDef(d.Pos, d.Line, bestMatchPos, bestMatchLine) {
				bestMatchPos = d.Pos
				bestMatchLine = d.Line
				hasMatch = true
			}
		}
	}
	if hasMatch {
		return bestMatchLine
	}
	if hasAny {
		return bestAnyLine
	}
	return fallbackLine
}

func isEarlierDef(posA token.Pos, lineA int, posB token.Pos, lineB int) bool {
	if c := compareValidPos(posA, posB); c != 0 {
		return c < 0
	}
	return lineA < lineB
}

func originMatchesReachingDef(selected, defOrigin MsgOriginKind) bool {
	if selected == defOrigin && selected != MsgOriginNone {
		return true
	}
	if selected == MsgOriginDefaultElement {
		return defOrigin == MsgOriginDefaultElement ||
			defOrigin == MsgOriginSliceOrArrayElem ||
			defOrigin == MsgOriginRangeElement
	}
	return false
}

// SelectGuidance returns the deterministic "; <guidance>" suffix for tiers whose templates
// do not embed guidance inline ([R-MSG] guidance table).
func SelectGuidance(tier DiagTier, op DerefOpKind, category string, isExportedFunc bool, strict bool, origin MsgOriginKind, tier4Sel Tier4Selector, tier5Sub Tier5SubKind) string {
	_ = strict
	isMapWrite := op == DerefMapWrite || category == CategoryNilMapWrite

	if isMapWrite {
		switch tier {
		case Tier5BranchOrFallThrough:
			return "; initialize map with make() or check for nil before writing"
		case Tier12Plain:
			return "; initialize with make or return an error"
		case Tier4MayAlias, Tier6PrefixOrErrorsAs, Tier7DirectInvalidation, Tier8BranchMerge, Tier10SiblingBranch:
			return "; re-check or initialize with make"
		default:
			return "; initialize with make or check for nil"
		}
	}

	switch tier {
	case Tier4MayAlias:
		if tier4Sel == Tier4SelectContainerElementWrite && category != CategoryIncompleteGuard {
			return "; check for nil before dereferencing"
		}
		return "; re-check for nil before dereferencing"
	case Tier6PrefixOrErrorsAs, Tier7DirectInvalidation:
		return "; re-check for nil before dereferencing"
	case Tier5BranchOrFallThrough:
		switch tier5Sub {
		case Tier5SubDirectErrNotNil:
			return "; handle the error or check for nil before dereferencing"
		case Tier5SubErrNotNilFallThrough:
			return "; return the error or check for nil"
		case Tier5SubNotOkFallThrough, Tier5SubNotErrorsAsFallThrough:
			return "; check for nil before dereferencing"
		case Tier5SubNilFallThrough:
			if origin.IsExportedBoundary() || (origin == MsgOriginNone && isExportedFunc) {
				return "; return an error or validate at the caller"
			}
			return "; check for nil before dereferencing"
		}
	case Tier8BranchMerge:
		if category != CategoryIncompleteGuard {
			return "; initialize on all paths or check for nil before dereferencing"
		}
		return "; check for nil before dereferencing"
	case Tier10SiblingBranch:
		return "; check for nil before dereferencing"
	case Tier12Plain:
		if origin.IsExportedBoundary() || (origin == MsgOriginNone && isExportedFunc) {
			return "; return an error or validate at the caller"
		}
		return "; check for nil before dereferencing"
	}
	return "; check for nil before dereferencing"
}

// FormatDiagnostic resolves the winning category (NG004 > NG003 > NG002 > NG001), check kind
// ((b) > (a) > (c)), tier (1 > 2 > ... > 12), <origin>, and <guidance> to produce an exact
// 4-part [R-MSG] diagnostic.
func FormatDiagnostic(req DiagFormatRequest) (category string, message string) {
	norm := normalizeRequest(req)
	return norm.category, dispatchTierMessage(norm)
}

type normalizedDiag struct {
	req        DiagFormatRequest
	target     string
	sourceExpr string
	isMapWrite bool
	isPath     bool
	checkKind  CheckKind
	tier       DiagTier
	tier3Sub   Tier3SubKind
	tier4Sel   Tier4Selector
	tier5Sub   Tier5SubKind
	tier6Sub   Tier6SubKind
	tier12Sub  Tier12SubKind
	category   string
	originKind MsgOriginKind
	originText string
}

func normalizeRequest(req DiagFormatRequest) normalizedDiag {
	target := strings.TrimSpace(req.Target)
	if target == "" {
		target = strings.TrimSpace(req.SourceExpr)
	}
	if target == "" {
		target = "<unknown>"
	}
	sourceExpr := strings.TrimSpace(req.SourceExpr)
	if sourceExpr == "" {
		sourceExpr = target
	}

	ck := ResolveCheckKind(req.CheckKind, req.CheckKinds...)
	if ck == CheckNone {
		switch {
		case hasCandidateTier(Tier9PostUse, req.Tier, req.CandidateTiers):
			ck = CheckPostUse
		case hasCandidateTier(Tier11PriorFallback, req.Tier, req.CandidateTiers):
			ck = CheckDominatingInvalidated
		case hasCandidateTier(Tier10SiblingBranch, req.Tier, req.CandidateTiers):
			ck = CheckBranchLocal
		}
	}
	t3Sub := resolveTier3Sub(req.Tier3Sub, req.Tier3Candidates)
	t4Sel := resolveTier4Selector(req)
	t5Sub := resolveTier5Sub(req.Tier5Sub, req.Tier5Candidates)
	t6Sub := resolveTier6Sub(req.Tier6Sub, req.Tier6Candidates)
	t12Sub := resolveTier12Sub(req.Tier12Sub, req.Tier12Candidates)
	tier := resolveEffectiveTier(req, ck, t3Sub, t5Sub)

	isMapWrite := req.Op == DerefMapWrite || req.Category == CategoryNilMapWrite
	isPath := computeIsPathTarget(req, tier, t3Sub, target, isMapWrite)
	category := selectCategory(req, tier, t3Sub, ck, isMapWrite, isPath)

	// Re-align tier when an NG004-only tier has no check kind or vice versa.
	if tier == Tier11PriorFallback && ck == CheckPostUse {
		tier = Tier9PostUse
	} else if tier == Tier11PriorFallback && ck == CheckBranchLocal {
		tier = Tier10SiblingBranch
	}

	candidates := collectOriginCandidates(req)
	originKind, originText := SelectOriginLabel(OriginSelectContext{
		Tier:                     tier,
		Tier3Sub:                 t3Sub,
		Category:                 category,
		Target:                   target,
		IsRangeRead:              req.IsRangeRead,
		IsExportedFunc:           req.IsExportedFunc,
		PathDepth:                effectivePathDepth(req, isPath),
		Op:                       req.Op,
		FieldAssignedBeforeAlias: req.FieldAssignedBeforeAlias,
	}, candidates, req.PreCaptureOrigins)

	return normalizedDiag{
		req:        req,
		target:     target,
		sourceExpr: sourceExpr,
		isMapWrite: isMapWrite,
		isPath:     isPath,
		checkKind:  ck,
		tier:       tier,
		tier3Sub:   t3Sub,
		tier4Sel:   t4Sel,
		tier5Sub:   t5Sub,
		tier6Sub:   t6Sub,
		tier12Sub:  t12Sub,
		category:   category,
		originKind: originKind,
		originText: originText,
	}
}

func collectOriginCandidates(req DiagFormatRequest) []MsgOriginCandidate {
	if len(req.Origins) == 0 {
		if req.Origin.Kind.isValid() {
			return []MsgOriginCandidate{req.Origin}
		}
		return nil
	}
	if !req.Origin.Kind.isValid() {
		return req.Origins
	}
	out := make([]MsgOriginCandidate, 0, len(req.Origins)+1)
	out = append(out, req.Origin)
	out = append(out, req.Origins...)
	return out
}

func resolveTier3Sub(primary Tier3SubKind, extra []Tier3SubKind) Tier3SubKind {
	if len(extra) == 0 {
		return primary
	}
	best := extra[0]
	for _, s := range extra[1:] {
		if s < best {
			best = s
		}
	}
	if primary != 0 && primary < best {
		best = primary
	}
	return best
}

func resolveTier4Selector(req DiagFormatRequest) Tier4Selector {
	if req.Tier4Select != Tier4SelectAliasingWrite || req.Tier4Site == nil {
		return req.Tier4Select
	}
	return ClassifyTier4Site(req.Tier4Site, false)
}

func resolveTier5Sub(primary Tier5SubKind, extra []Tier5SubKind) Tier5SubKind {
	if len(extra) == 0 {
		return primary
	}
	best := extra[0]
	for _, s := range extra[1:] {
		if s < best {
			best = s
		}
	}
	if primary != 0 && primary < best {
		best = primary
	}
	return best
}

func resolveTier6Sub(primary Tier6SubKind, extra []Tier6SubKind) Tier6SubKind {
	if len(extra) == 0 {
		return primary
	}
	best := extra[0]
	for _, s := range extra[1:] {
		if s < best {
			best = s
		}
	}
	if primary != 0 && primary < best {
		best = primary
	}
	return best
}

func resolveTier12Sub(primary Tier12SubKind, extra []Tier12SubKind) Tier12SubKind {
	best := primary
	for _, s := range extra {
		if tier12SubPriority(s) > tier12SubPriority(best) {
			best = s
		}
	}
	return best
}

// resolveEffectiveTier applies [R-MSG]'s strict 1 > 2 > ... > 12 precedence and documented
// superseding carve-outs (Tier 1 copy -> Tier 5 proven-nil; Tiers 2–3 -> inner Tier 5 proven-nil;
// Tier 4 -> later superseding Tier 5 or Tier 8; Tiers 5/7 -> subsequent branch merge Tier 8).
func resolveEffectiveTier(req DiagFormatRequest, ck CheckKind, t3Sub Tier3SubKind, t5Sub Tier5SubKind) DiagTier {
	_ = t3Sub
	tier := pickHighestTier(req.Tier, req.CandidateTiers)
	hasTier5 := hasCandidateTier(Tier5BranchOrFallThrough, req.Tier, req.CandidateTiers)
	hasTier8 := hasCandidateTier(Tier8BranchMerge, req.Tier, req.CandidateTiers)

	if tier == Tier1Untracked && req.Tier1Sub.isCopy() && t5Sub == Tier5SubProvenNil && (hasTier5 || req.InnerClosureProvenNil) {
		return Tier5BranchOrFallThrough
	}
	if (tier == Tier2OuterClosureGuard || tier == Tier3ClosureImprecision) && req.InnerClosureProvenNil {
		return Tier5BranchOrFallThrough
	}
	if tier == Tier4MayAlias && req.LaterCheckSupersedesTier4 {
		if hasTier5 && (t5Sub == Tier5SubProvenNil || t5Sub == Tier5SubCallKilledNil || t5Sub == Tier5SubNilFallThrough) {
			return Tier5BranchOrFallThrough
		}
		if hasTier8 {
			return Tier8BranchMerge
		}
	}
	if (tier == Tier5BranchOrFallThrough && t5Sub != Tier5SubProvenNil && t5Sub != Tier5SubCallKilledNil || tier == Tier7DirectInvalidation) && req.SubsequentNonNilMerge {
		return Tier8BranchMerge
	}
	if tier != TierAuto {
		return tier
	}
	switch ck {
	case CheckPostUse:
		return Tier9PostUse
	case CheckBranchLocal:
		return Tier10SiblingBranch
	case CheckDominatingInvalidated:
		return Tier11PriorFallback
	}
	if req.Category == CategoryIncompleteGuard {
		return Tier11PriorFallback
	}
	return Tier12Plain
}

func pickHighestTier(primary DiagTier, extra []DiagTier) DiagTier {
	best := primary
	if best > Tier12Plain {
		best = TierAuto
	}
	for _, t := range extra {
		if t >= Tier1Untracked && t <= Tier12Plain {
			if best == TierAuto || t < best {
				best = t
			}
		}
	}
	return best
}

func hasCandidateTier(want, primary DiagTier, extra []DiagTier) bool {
	if primary == want {
		return true
	}
	for _, t := range extra {
		if t == want {
			return true
		}
	}
	return false
}

func computeIsPathTarget(req DiagFormatRequest, tier DiagTier, t3Sub Tier3SubKind, target string, isMapWrite bool) bool {
	if isMapWrite {
		return false
	}
	if tier == Tier1Untracked {
		if req.Tier1Sub.isCopy() {
			return false
		}
		switch req.Tier1Sub {
		case Tier1DirectCoveredMapCheckOrOk,
			Tier1DirectCoveredMapProvenWrite,
			Tier1DirectCoveredMapDefaultTrustedWrite,
			Tier1DirectUncoveredMapFallThrough,
			Tier1DirectUncoveredMapOtherCheck,
			Tier1DirectUncoveredMapInvalidatedWrite,
			Tier1DirectUncoveredMapNilOrReportableWrite:
			return true
		default:
			return req.IsCompoundPath || req.PathDepth >= 1 || req.Category == CategoryUnguardedPath
		}
	}
	if tier == Tier4MayAlias && req.Tier4Select == Tier4SelectUnsafePointer {
		return false
	}
	if tier == Tier3ClosureImprecision && t3Sub == Tier3SubCarriedLimitation3 && req.Tier4Select == Tier4SelectUnsafePointer {
		return false
	}
	if tier == Tier3ClosureImprecision && t3Sub == Tier3SubNonInheritedPresenceLink {
		return true
	}
	if tier == Tier3ClosureImprecision && t3Sub == Tier3SubNonInheritedCompanionLink {
		return false
	}
	if req.Category == CategoryUnguardedPointer {
		return false
	}
	if req.Category == CategoryUnguardedPath || req.IsCompoundPath || req.PathDepth >= 1 || req.Op == DerefSliceIndex {
		return true
	}
	return !strings.Contains(target, "(") && (strings.Contains(target, ".") || strings.Contains(target, "["))
}

func effectivePathDepth(req DiagFormatRequest, isPath bool) int {
	if req.PathDepth > 0 {
		return req.PathDepth
	}
	if isPath {
		return 1
	}
	return 0
}

// selectCategory enforces [R-CHECK]'s deterministic category order: NG004 > NG003 > NG002 > NG001.
func selectCategory(req DiagFormatRequest, tier DiagTier, t3Sub Tier3SubKind, ck CheckKind, isMapWrite bool, isPath bool) string {
	if qualifiesForNG004(req, tier, t3Sub, ck) {
		return CategoryIncompleteGuard
	}
	if isMapWrite {
		return CategoryNilMapWrite
	}
	if isPath {
		return CategoryUnguardedPath
	}
	return CategoryUnguardedPointer
}

func qualifiesForNG004(req DiagFormatRequest, tier DiagTier, t3Sub Tier3SubKind, ck CheckKind) bool {
	if tier == Tier12Plain {
		return false
	}
	if tier == Tier1Untracked && req.Tier1Sub.isUncoveredOrWriteSupersededDirect() {
		return false
	}
	if ck != CheckNone || req.Category == CategoryIncompleteGuard {
		return true
	}
	switch tier {
	case Tier2OuterClosureGuard,
		Tier6PrefixOrErrorsAs,
		Tier7DirectInvalidation,
		Tier9PostUse,
		Tier10SiblingBranch,
		Tier11PriorFallback:
		return true
	case Tier1Untracked:
		return req.Tier1Sub == Tier1DirectCheckedCall || req.Tier1Sub == Tier1DirectCheckedExpr
	case Tier3ClosureImprecision:
		if t3Sub == Tier3SubCarriedLimitation5Copy {
			return false
		}
		return req.IsCarriedEnclosingCheck || req.CarriedCheckLine > 0
	case Tier5BranchOrFallThrough:
		sub := resolveTier5Sub(req.Tier5Sub, req.Tier5Candidates)
		return sub == Tier5SubProvenNil || sub == Tier5SubCallKilledNil || sub == Tier5SubNilFallThrough
	default:
		return false
	}
}

func (d normalizedDiag) noun() string {
	if d.isPath {
		return "path"
	}
	return "pointer"
}

func (d normalizedDiag) prefix(hedged bool) string {
	guardWord := "unguarded"
	if hedged {
		guardWord = "possibly unguarded"
	}
	if d.isMapWrite {
		return fmt.Sprintf("%s write to map %q (%s): ", guardWord, d.target, d.originText)
	}
	return fmt.Sprintf("%s use of %s %q (%s): ", guardWord, d.noun(), d.target, d.originText)
}

func (d normalizedDiag) coverVerb() string {
	if d.checkKind == CheckPostUse || d.checkKind == CheckBranchLocal {
		return "does not cover"
	}
	return "may not cover"
}

func (d normalizedDiag) checkLine() int {
	if d.req.CheckLine > 0 {
		return d.req.CheckLine
	}
	if d.req.CarriedCheckLine > 0 {
		return d.req.CarriedCheckLine
	}
	return d.req.WriteLine
}

func (d normalizedDiag) writeLine() int {
	if d.req.WriteLine > 0 {
		return d.req.WriteLine
	}
	return d.req.SourceLine
}

func (d normalizedDiag) sourceLine() int {
	if d.req.SourceLine > 0 {
		return d.req.SourceLine
	}
	if d.req.WriteLine > 0 {
		return d.req.WriteLine
	}
	return d.req.CheckLine
}

func (d normalizedDiag) containerName() string {
	if c := strings.TrimSpace(d.req.Container); c != "" {
		return c
	}
	if root := extractTargetRoot(d.target); root != "" {
		return root
	}
	return "<container>"
}

func (d normalizedDiag) guidance() string {
	return SelectGuidance(
		d.tier,
		d.req.Op,
		d.category,
		d.req.IsExportedFunc,
		d.req.Strict,
		d.originKind,
		d.tier4Sel,
		d.tier5Sub,
	)
}

func dispatchTierMessage(d normalizedDiag) string {
	switch d.tier {
	case Tier1Untracked:
		return formatTier1(d)
	case Tier2OuterClosureGuard:
		return formatTier2(d)
	case Tier3ClosureImprecision:
		return formatTier3(d)
	case Tier4MayAlias:
		return formatTier4(d)
	case Tier5BranchOrFallThrough:
		return formatTier5(d)
	case Tier6PrefixOrErrorsAs:
		return formatTier6(d)
	case Tier7DirectInvalidation:
		return formatTier7(d)
	case Tier8BranchMerge:
		return formatTier8(d)
	case Tier9PostUse:
		return formatTier9(d)
	case Tier10SiblingBranch:
		return formatTier10(d)
	case Tier11PriorFallback:
		return formatTier11(d)
	default:
		return formatTier12(d)
	}
}

func formatTier1(d normalizedDiag) string {
	if d.req.Tier1Sub.isCopy() {
		return formatTier1Copy(d)
	}
	switch d.req.Tier1Sub {
	case Tier1DirectCheckedCall,
		Tier1DirectCheckedExpr,
		Tier1DirectWrittenExprProven,
		Tier1DirectWrittenExprUnproven,
		Tier1DirectWrittenExprInvalidated:
		return formatTier1DirectNonMap(d)
	default:
		return formatTier1DirectMap(d)
	}
}

func formatTier1DirectMap(d normalizedDiag) string {
	lineN := d.sourceLine()
	if d.req.Tier1Sub == Tier1DirectCoveredMapProvenWrite {
		if d.isMapWrite {
			return fmt.Sprintf("possibly unguarded write to map %q; prior write at line %d may not refer to the same entry; assign to a local variable and check before writing", d.target, lineN)
		}
		return fmt.Sprintf("possibly unguarded use of non-stable map lookup %q; prior write at line %d may not refer to the same entry; assign to a local variable and check before dereferencing", d.target, lineN)
	}

	head := fmt.Sprintf("possibly unguarded use of path %q (non-stable map lookup): ", d.target)
	if d.isMapWrite {
		head = fmt.Sprintf("possibly unguarded write to map %q (non-stable map lookup): ", d.target)
	}
	switch d.req.Tier1Sub {
	case Tier1DirectCoveredMapDefaultTrustedWrite, Tier1DirectUncoveredMapNilOrReportableWrite:
		return head + fmt.Sprintf("prior write at line %d may have written nil or may not refer to the same entry; %s", lineN, tier1MapAssignSuffix(d.isMapWrite, "for nil"))
	case Tier1DirectUncoveredMapFallThrough:
		return head + fmt.Sprintf("prior check at line %d may not guard this non-stable map lookup (branch may fall through); %s", lineN, tier1MapAssignSuffix(d.isMapWrite, "it"))
	case Tier1DirectUncoveredMapOtherCheck:
		return head + fmt.Sprintf("prior check at line %d does not guard this non-stable map lookup; %s", lineN, tier1MapAssignSuffix(d.isMapWrite, "it"))
	case Tier1DirectUncoveredMapInvalidatedWrite:
		return head + fmt.Sprintf("prior write at line %d was invalidated or may not refer to the same entry; %s", lineN, tier1MapAssignSuffix(d.isMapWrite, "for nil"))
	default:
		return head + fmt.Sprintf("non-stable map lookup may not refer to the same entry; %s", tier1MapAssignSuffix(d.isMapWrite, "for nil"))
	}
}

func tier1MapAssignSuffix(isMapWrite bool, derefCheckObj string) string {
	if isMapWrite {
		return "assign the lookup to a local variable and check before writing"
	}
	return "assign the lookup to a local variable and check " + derefCheckObj
}

func formatTier1DirectNonMap(d normalizedDiag) string {
	action := "before dereferencing"
	if d.isMapWrite {
		action = "before writing"
	}
	coverObj := "this use"
	if d.isMapWrite {
		coverObj = "this write"
	}

	switch d.req.Tier1Sub {
	case Tier1DirectCheckedCall:
		if d.checkKind == CheckPostUse || d.checkKind == CheckBranchLocal {
			return d.prefix(true) + fmt.Sprintf("nil check at line %d does not cover this non-stable call %q (call may return a different value); assign to a local variable and check %s", d.checkLine(), d.target, action)
		}
		return d.prefix(true) + fmt.Sprintf("prior nil check on non-stable call %q may not cover %s (call may return a different value); assign to a local variable and check %s", d.target, coverObj, action)
	case Tier1DirectCheckedExpr:
		if d.checkKind == CheckPostUse || d.checkKind == CheckBranchLocal {
			return d.prefix(true) + fmt.Sprintf("nil check at line %d does not cover this non-stable expression %q; assign to a local variable and check %s", d.checkLine(), d.target, action)
		}
		return d.prefix(true) + fmt.Sprintf("prior nil check on non-stable expression %q may not cover %s; assign to a local variable and check %s", d.target, coverObj, action)
	}

	unit := "same element"
	if d.req.IsPointerIndirection {
		unit = "same value"
	}
	var detail string
	switch d.req.Tier1Sub {
	case Tier1DirectWrittenExprUnproven:
		detail = fmt.Sprintf("prior write at line %d may have written nil or may not refer to the %s", d.sourceLine(), unit)
	case Tier1DirectWrittenExprInvalidated:
		detail = fmt.Sprintf("prior write at line %d was invalidated or may not refer to the %s", d.sourceLine(), unit)
	default:
		detail = fmt.Sprintf("prior write at line %d may not refer to the %s", d.sourceLine(), unit)
	}
	if d.isMapWrite {
		return fmt.Sprintf("possibly unguarded write to map %q (non-stable expression): %s; assign the expression to a local variable and check before writing", d.target, detail)
	}
	return fmt.Sprintf("possibly unguarded use of non-stable expression %q: %s; assign the expression to a local variable and check for nil", d.target, detail)
}

func formatTier1Copy(d normalizedDiag) string {
	srcDesc, srcReason, unguardedGuidance, checkedGuidance := tier1CopyParts(d)
	head := fmt.Sprintf("possibly unguarded use of pointer %q copied from %s", d.target, srcDesc)
	coverObj := "this use"
	if d.isMapWrite {
		head = fmt.Sprintf("possibly unguarded write to map %q copied from %s", d.target, srcDesc)
		coverObj = "this write"
	}

	if d.category != CategoryIncompleteGuard {
		return fmt.Sprintf("%s; %s — %s", head, srcReason, unguardedGuidance)
	}
	if d.checkKind == CheckPostUse || d.checkKind == CheckBranchLocal {
		noPrior := strings.TrimPrefix(srcReason, "prior ")
		return fmt.Sprintf("%s: nil check at line %d does not cover %s (%s); %s", head, d.checkLine(), coverObj, noPrior, checkedGuidance)
	}
	return fmt.Sprintf("%s: nil check at line %d may not cover %s (%s); %s", head, d.checkLine(), coverObj, srcReason, checkedGuidance)
}

func tier1CopyParts(d normalizedDiag) (srcDesc, srcReason, unguardedGuidance, checkedGuidance string) {
	lineN := d.sourceLine()
	switch d.req.Tier1Sub {
	case Tier1CopyNonStableMap:
		srcDesc = fmt.Sprintf("non-stable map lookup %q", d.sourceExpr)
		srcReason = tier1MapCopyReason(d.req.Tier1CopyReason, lineN)
		unguardedGuidance = "assign the lookup once and check it"
		checkedGuidance = fmt.Sprintf("check %q before dereferencing", d.target)
		if d.isMapWrite {
			unguardedGuidance = "assign the lookup once and check before writing"
			checkedGuidance = fmt.Sprintf("check %q or initialize with make before writing", d.target)
		}
	case Tier1CopyDepthGt3:
		srcDesc = fmt.Sprintf("untracked depth->3 path %q", d.sourceExpr)
		srcReason = tier1DepthGt3CopyReason(d.req.Tier1CopyReason, lineN)
		unguardedGuidance = fmt.Sprintf("check %q directly", d.target)
		checkedGuidance = unguardedGuidance
		if d.isMapWrite {
			unguardedGuidance = fmt.Sprintf("check %q or initialize with make before writing", d.target)
			checkedGuidance = unguardedGuidance
		}
	default:
		isCall := d.req.Tier1Sub == Tier1CopyNonStableCall
		kindLabel := "non-stable expression"
		if isCall {
			kindLabel = "non-stable call"
		}
		srcDesc = fmt.Sprintf("%s %q", kindLabel, d.sourceExpr)
		srcReason = tier1ExprCopyReason(d.req.Tier1CopyReason, lineN, isCall, d.req.IsPointerIndirection)
		unguardedGuidance = "assign the expression once and check it"
		checkedGuidance = fmt.Sprintf("check %q before dereferencing", d.target)
		if d.isMapWrite {
			unguardedGuidance = "assign the expression once and check before writing"
			checkedGuidance = fmt.Sprintf("check %q or initialize with make before writing", d.target)
		}
	}
	return srcDesc, srcReason, unguardedGuidance, checkedGuidance
}

func tier1MapCopyReason(kind Tier1CopyReasonKind, lineN int) string {
	switch kind {
	case Tier1ReasonProvenWrite:
		return fmt.Sprintf("prior write at line %d may not refer to the same entry", lineN)
	case Tier1ReasonUnprovenWrite:
		return fmt.Sprintf("prior write at line %d may have written nil or may not refer to the same entry", lineN)
	case Tier1ReasonInvalidatedWrite:
		return fmt.Sprintf("prior write at line %d was invalidated or may not refer to the same entry", lineN)
	default:
		return fmt.Sprintf("prior check at line %d may not guard this lookup", lineN)
	}
}

func tier1ExprCopyReason(kind Tier1CopyReasonKind, lineN int, isCall bool, isPtrIndir bool) string {
	unit := "same element"
	if isPtrIndir {
		unit = "same value"
	}
	switch kind {
	case Tier1ReasonProvenWrite:
		return fmt.Sprintf("prior write at line %d may not refer to the %s", lineN, unit)
	case Tier1ReasonUnprovenWrite:
		return fmt.Sprintf("prior write at line %d may have written nil or may not refer to the %s", lineN, unit)
	case Tier1ReasonInvalidatedWrite:
		return fmt.Sprintf("prior write at line %d was invalidated or may not refer to the %s", lineN, unit)
	default:
		if isCall {
			return fmt.Sprintf("prior check at line %d may not guard this call", lineN)
		}
		return fmt.Sprintf("prior check at line %d may not guard this expression", lineN)
	}
}

func tier1DepthGt3CopyReason(kind Tier1CopyReasonKind, lineN int) string {
	switch kind {
	case Tier1ReasonProvenWrite, Tier1ReasonUnprovenWrite:
		return fmt.Sprintf("prior write at line %d is not tracked past depth 3", lineN)
	case Tier1ReasonInvalidatedWrite:
		return fmt.Sprintf("prior write at line %d was invalidated and is not tracked past depth 3", lineN)
	default:
		return fmt.Sprintf("nilguard does not track guards on paths deeper than depth 3 (checked at line %d)", lineN)
	}
}

func formatTier2(d normalizedDiag) string {
	return d.prefix(true) + fmt.Sprintf("outer nil guard on %q is not inherited by this closure; re-check inside the closure or bind a non-reassigned local before capturing", d.target)
}

func formatTier3(d normalizedDiag) string {
	switch d.tier3Sub {
	case Tier3SubClosureWriteScalar:
		return formatTier3ClosureWriteScalar(d)
	case Tier3SubClosureWriteContainer:
		return formatTier3ClosureWriteContainer(d)
	case Tier3SubPostCreationLiteralNil:
		return formatTier3PostCreationNil(d)
	case Tier3SubPostCreationNonLiteral:
		return formatTier3PostCreationNonLiteral(d)
	case Tier3SubUnstableErrDefer:
		return formatTier3UnstableErrDefer(d)
	case Tier3SubCarriedLimitation5Copy:
		return formatTier1Copy(d)
	case Tier3SubCarriedLimitation3, Tier3SubCarriedLimitation1, Tier3SubCarriedBranchMerge:
		return formatTier3Carried(d)
	case Tier3SubPostCreationGuard:
		return formatTier3PostCreationGuard(d)
	case Tier3SubNonInheritedNonNilState:
		return formatTier3NonInheritedState(d)
	case Tier3SubNonInheritedPresenceLink:
		return formatTier3PresenceLink(d)
	case Tier3SubNonInheritedCompanionLink:
		return formatTier3CompanionLink(d)
	default:
		return formatTier3CopyAlias(d)
	}
}

func formatTier3ClosureWriteScalar(d normalizedDiag) string {
	suffix := "; re-check for nil before dereferencing"
	if d.isMapWrite {
		suffix = "; check map for nil before writing"
	}
	lineM := d.writeLine()
	if d.category != CategoryIncompleteGuard {
		return d.prefix(true) + fmt.Sprintf("%q may be modified by closure at line %d%s", d.target, lineM, suffix)
	}
	if d.checkKind == CheckPostUse || d.checkKind == CheckBranchLocal {
		return d.prefix(true) + fmt.Sprintf("nil check at line %d does not cover this use (closure write at line %d)%s", d.checkLine(), lineM, suffix)
	}
	return d.prefix(true) + fmt.Sprintf("prior nil guard on %q may not cover this use (closure write at line %d)%s", d.target, lineM, suffix)
}

func formatTier3ClosureWriteContainer(d normalizedDiag) string {
	container := d.containerName()
	lineM := d.writeLine()
	if d.category != CategoryIncompleteGuard {
		suffix := "; check for nil before dereferencing"
		if d.isMapWrite {
			suffix = "; check map for nil before writing"
		}
		return d.prefix(true) + fmt.Sprintf("%q may be nil (elements of %q may be written by closure at line %d)%s", d.target, container, lineM, suffix)
	}
	suffix := "; re-check for nil before dereferencing"
	if d.isMapWrite {
		suffix = "; check map for nil before writing"
	}
	if d.checkKind == CheckPostUse || d.checkKind == CheckBranchLocal {
		return d.prefix(true) + fmt.Sprintf("nil check at line %d does not cover this use (elements of %q may be written by closure at line %d)%s", d.checkLine(), container, lineM, suffix)
	}
	return d.prefix(true) + fmt.Sprintf("prior nil guard on %q may not cover this use (elements of %q may be written by closure at line %d)%s", d.target, container, lineM, suffix)
}

func formatTier3PostCreationNil(d normalizedDiag) string {
	lineM := d.writeLine()
	if container := strings.TrimSpace(d.req.Container); container != "" {
		if d.category != CategoryIncompleteGuard {
			return d.prefix(true) + fmt.Sprintf("%q may be nil (elements of %q may be modified to nil by enclosing scope at line %d before this closure runs); check %q inside the closure", d.target, container, lineM, d.target)
		}
		return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use (elements of %q may be modified to nil by enclosing scope at line %d before this closure runs); check %q inside the closure", d.checkLine(), d.coverVerb(), container, lineM, d.target)
	}
	if d.category != CategoryIncompleteGuard {
		return d.prefix(true) + fmt.Sprintf("%q may be modified to nil by enclosing scope at line %d before this closure runs; bind a non-reassigned local or check for nil inside the closure", d.target, lineM)
	}
	return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use (%q may be modified to nil by enclosing scope at line %d before this closure runs); re-check for nil inside the closure or avoid mutating %q after capture", d.checkLine(), d.coverVerb(), d.target, lineM, d.target)
}

func formatTier3PostCreationNonLiteral(d normalizedDiag) string {
	lineM := d.writeLine()
	if container := strings.TrimSpace(d.req.Container); container != "" {
		if d.category != CategoryIncompleteGuard {
			return d.prefix(true) + fmt.Sprintf("%q may be nil (elements of %q may be modified by enclosing scope at line %d before this closure runs); check %q inside the closure", d.target, container, lineM, d.target)
		}
		return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use (elements of %q may be modified by enclosing scope at line %d before this closure runs); check %q inside the closure", d.checkLine(), d.coverVerb(), container, lineM, d.target)
	}
	if d.category != CategoryIncompleteGuard {
		return d.prefix(true) + fmt.Sprintf("%q may be modified by enclosing scope at line %d before this closure runs (nilguard does not track post-creation writes to captured variables); check %q inside the closure or bind a non-reassigned local before capturing", d.target, lineM, d.target)
	}
	return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use (%q may be modified by enclosing scope at line %d before this closure runs); check %q inside the closure or bind a non-reassigned local before capturing", d.checkLine(), d.coverVerb(), d.target, lineM, d.target)
}

func formatTier3UnstableErrDefer(d normalizedDiag) string {
	errName := strings.TrimSpace(d.req.CompanionName)
	if errName == "" {
		errName = "err"
	}
	head := fmt.Sprintf("possibly unguarded use of %s %q (%s) inside defer", d.noun(), d.target, d.originText)
	if d.isMapWrite {
		head = fmt.Sprintf("possibly unguarded write to map %q (%s) inside defer", d.target, d.originText)
	}
	if d.category != CategoryIncompleteGuard {
		return fmt.Sprintf("%s; named result %q may be modified at line %d before this defer runs (by another defer, address-taken write, goroutine, or escaping closure); check %q directly inside the defer", head, errName, d.writeLine(), d.target)
	}
	return fmt.Sprintf("%s: nil check at line %d %s this use (named result %q may be modified at line %d before this defer runs by another defer, address-taken write, goroutine, or escaping closure); check %q directly inside the defer", head, d.checkLine(), d.coverVerb(), errName, d.writeLine(), d.target)
}

func formatTier3Carried(d normalizedDiag) string {
	useCarriedCheck := d.category == CategoryIncompleteGuard && d.checkKind != CheckPostUse && d.checkKind != CheckBranchLocal &&
		(d.req.IsCarriedEnclosingCheck || (d.req.CarriedCheckLine > 0 && d.req.CheckLine == 0))
	carriedLine := d.req.CarriedCheckLine
	if carriedLine <= 0 {
		carriedLine = d.checkLine()
	}

	switch d.tier3Sub {
	case Tier3SubCarriedLimitation3:
		if d.tier4Sel == Tier4SelectUnsafePointer {
			return formatTier3CarriedUnsafePointer(d, carriedLine)
		}
		sel := d.tier4Parenthetical()
		if d.category != CategoryIncompleteGuard {
			return d.prefix(true) + fmt.Sprintf("%q may be nil inside closure %s; check %q inside the closure", d.target, sel, d.target)
		}
		if useCarriedCheck {
			return d.prefix(true) + fmt.Sprintf("enclosing nil check at line %d may not cover this use inside closure %s; check %q inside the closure", carriedLine, sel, d.target)
		}
		return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use inside closure %s; check %q inside the closure", d.checkLine(), d.coverVerb(), sel, d.target)

	case Tier3SubCarriedLimitation1:
		if d.category != CategoryIncompleteGuard {
			cond := tier5FallThroughLabel(d.req.CarriedFallThroughCond)
			return d.prefix(true) + fmt.Sprintf("enclosing %q branch may fall through without terminating before this closure uses %q; re-check %q inside the closure or ensure the helper returns/terminates", cond, d.target, d.target)
		}
		if useCarriedCheck {
			return d.prefix(true) + fmt.Sprintf("enclosing nil check at line %d may not cover this use inside closure (branch may fall through); check %q inside the closure", carriedLine, d.target)
		}
		return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use inside closure (branch may fall through); check %q inside the closure", d.checkLine(), d.coverVerb(), d.target)

	default:
		lineM := d.branchMergeLine()
		if d.category != CategoryIncompleteGuard {
			return d.prefix(true) + fmt.Sprintf("%q may be nil inside closure on a path from line %d; check %q inside the closure", d.target, lineM, d.target)
		}
		if useCarriedCheck {
			return d.prefix(true) + fmt.Sprintf("enclosing nil check at line %d may not cover this use inside closure (%q may be nil on a path from line %d); check %q inside the closure", carriedLine, d.target, lineM, d.target)
		}
		return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use inside closure (%q may be nil on a path from line %d); check %q inside the closure", d.checkLine(), d.coverVerb(), d.target, lineM, d.target)
	}
}

func formatTier3CarriedUnsafePointer(d normalizedDiag, fallbackCheckLine int) string {
	convLine := d.writeLine()
	if d.category != CategoryIncompleteGuard {
		if d.isMapWrite {
			return fmt.Sprintf("possibly unguarded write to map %q converted via unsafe.Pointer at line %d; initialize with make or check for nil inside the closure", d.target, convLine)
		}
		return fmt.Sprintf("possibly unguarded use of pointer %q converted via unsafe.Pointer at line %d; check %q inside the closure", d.target, convLine, d.target)
	}
	checkLine := d.checkLine()
	if checkLine <= 0 {
		checkLine = fallbackCheckLine
	}
	if d.isMapWrite {
		return fmt.Sprintf("possibly unguarded write to map %q converted via unsafe.Pointer at line %d: nil check at line %d %s this write inside closure; initialize with make or check for nil inside the closure", d.target, convLine, checkLine, d.coverVerb())
	}
	return fmt.Sprintf("possibly unguarded use of pointer %q converted via unsafe.Pointer at line %d: nil check at line %d %s this use inside closure; check %q inside the closure", d.target, convLine, checkLine, d.coverVerb(), d.target)
}

func formatTier3PostCreationGuard(d normalizedDiag) string {
	lineM := d.writeLine()
	if d.category != CategoryIncompleteGuard {
		return d.prefix(true) + fmt.Sprintf("nilguard does not track enclosing nil guards after closure creation (checked at line %d); check %q inside the closure or bind a non-reassigned local before capturing", lineM, d.target)
	}
	return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use (nilguard does not track enclosing nil guards after closure creation at line %d); check %q inside the closure or bind a non-reassigned local before capturing", d.checkLine(), d.coverVerb(), lineM, d.target)
}

func formatTier3NonInheritedState(d normalizedDiag) string {
	if container := strings.TrimSpace(d.req.Container); container != "" {
		if d.category != CategoryIncompleteGuard {
			return d.prefix(true) + fmt.Sprintf("%q may be nil (nilguard does not inherit enclosing element non-nil state on %q into closures); check %q inside the closure", d.target, container, d.target)
		}
		return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use (nilguard does not inherit enclosing element non-nil state on %q into closures); check %q inside the closure", d.checkLine(), d.coverVerb(), container, d.target)
	}
	if d.category != CategoryIncompleteGuard {
		return d.prefix(true) + fmt.Sprintf("nilguard does not inherit enclosing non-nil state on %q into closures; check %q inside the closure or bind a non-reassigned local before capturing", d.target, d.target)
	}
	return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use (nilguard does not inherit enclosing non-nil state on %q into closures); check %q inside the closure or bind a non-reassigned local before capturing", d.checkLine(), d.coverVerb(), d.target, d.target)
}

func formatTier3PresenceLink(d normalizedDiag) string {
	head := fmt.Sprintf("possibly unguarded use of path %q (captured map lookup): ", d.target)
	if d.isMapWrite {
		head = fmt.Sprintf("possibly unguarded write to map %q (captured map lookup): ", d.target)
	}
	if d.category != CategoryIncompleteGuard {
		return head + fmt.Sprintf("nilguard does not inherit enclosing ok/range presence link on %q into non-IIFE closures; check %q inside the closure or bind a non-reassigned local before capturing", d.target, d.target)
	}
	return head + fmt.Sprintf("nil check at line %d %s this use (nilguard does not inherit enclosing ok/range presence link on %q into non-IIFE closures); check %q inside the closure or bind a non-reassigned local before capturing", d.checkLine(), d.coverVerb(), d.target, d.target)
}

func formatTier3CompanionLink(d normalizedDiag) string {
	comp := strings.TrimSpace(d.req.CompanionName)
	if comp == "" {
		comp = "err"
	}
	head := fmt.Sprintf("possibly unguarded use of pointer %q (%s) inside closure", d.target, d.originText)
	if d.isMapWrite {
		head = fmt.Sprintf("possibly unguarded write to map %q (%s) inside closure", d.target, d.originText)
	}
	if d.category != CategoryIncompleteGuard {
		return fmt.Sprintf("%s; companion %q may be modified at line %d before this closure runs (or failed closure-inheritance invariants); check %q inside the closure or bind a non-reassigned local before capturing", head, comp, d.writeLine(), d.target)
	}
	return fmt.Sprintf("%s: nil check at line %d %s this use (companion %q may be modified at line %d before this closure runs, or failed closure-inheritance invariants); check %q inside the closure or bind a non-reassigned local before capturing", head, d.checkLine(), d.coverVerb(), comp, d.writeLine(), d.target)
}

func formatTier3CopyAlias(d normalizedDiag) string {
	if d.category != CategoryIncompleteGuard {
		return d.prefix(true) + fmt.Sprintf("nilguard does not inherit enclosing copy-alias relation involving %q into non-IIFE closures; check %q inside the closure or bind a non-reassigned local before capturing", d.target, d.target)
	}
	return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use (nilguard does not inherit enclosing copy-alias relation involving %q into non-IIFE closures); check %q inside the closure or bind a non-reassigned local before capturing", d.checkLine(), d.coverVerb(), d.target, d.target)
}

func (d normalizedDiag) tier4Parenthetical() string {
	lineM := d.writeLine()
	switch d.tier4Sel {
	case Tier4SelectMutatingCall:
		return fmt.Sprintf("(possible mutating call at line %d)", lineM)
	case Tier4SelectContainerElementWrite:
		return fmt.Sprintf("(elements of %q may be modified at line %d)", d.containerName(), lineM)
	default:
		return fmt.Sprintf("(possible aliasing write at line %d)", lineM)
	}
}

func formatTier4(d normalizedDiag) string {
	if d.tier4Sel == Tier4SelectUnsafePointer {
		return formatTier4UnsafePointer(d)
	}
	sel := d.tier4Parenthetical()
	guidance := d.guidance()

	if d.category == CategoryIncompleteGuard {
		if d.checkKind == CheckPostUse || d.checkKind == CheckBranchLocal {
			return d.prefix(true) + fmt.Sprintf("nil check at line %d does not cover this use %s%s", d.checkLine(), sel, guidance)
		}
		return d.prefix(true) + fmt.Sprintf("prior nil check on %q may not cover this use %s%s", d.target, sel, guidance)
	}
	if d.tier4Sel == Tier4SelectContainerElementWrite {
		return d.prefix(true) + fmt.Sprintf("%q may be nil %s%s", d.target, sel, guidance)
	}
	if d.isMapWrite {
		return d.prefix(true) + fmt.Sprintf("%q may be nil on this path %s%s", d.target, sel, guidance)
	}
	return d.prefix(true) + fmt.Sprintf("%q may be nil before dereference %s%s", d.target, sel, guidance)
}

func formatTier4UnsafePointer(d normalizedDiag) string {
	convLine := d.writeLine()
	if d.category != CategoryIncompleteGuard {
		if d.isMapWrite {
			return fmt.Sprintf("possibly unguarded write to map %q converted via unsafe.Pointer at line %d; initialize with make or check for nil", d.target, convLine)
		}
		return fmt.Sprintf("possibly unguarded use of pointer %q converted via unsafe.Pointer at line %d; check %q before dereferencing", d.target, convLine, d.target)
	}
	if d.isMapWrite {
		return fmt.Sprintf("possibly unguarded write to map %q converted via unsafe.Pointer at line %d: nil check at line %d %s this write; initialize with make or check for nil", d.target, convLine, d.checkLine(), d.coverVerb())
	}
	return fmt.Sprintf("possibly unguarded use of pointer %q converted via unsafe.Pointer at line %d: nil check at line %d %s this use; check %q before dereferencing", d.target, convLine, d.checkLine(), d.coverVerb(), d.target)
}

func formatTier5(d normalizedDiag) string {
	switch d.tier5Sub {
	case Tier5SubProvenNil:
		if d.isMapWrite {
			return d.prefix(false) + fmt.Sprintf("%q is nil on this branch (checked at line %d); initialize with make or return an error", d.target, d.checkLine())
		}
		return d.prefix(false) + fmt.Sprintf("%q is nil on this branch (checked at line %d); return an error, initialize %q, or handle the nil case before dereferencing", d.target, d.checkLine(), d.target)

	case Tier5SubCallKilledNil:
		if d.isMapWrite {
			return d.prefix(true) + fmt.Sprintf("nil check at line %d may not cover this write (value may have been modified by call or channel operation at line %d); initialize map with make() or check for nil before writing", d.checkLine(), d.writeLine())
		}
		return d.prefix(true) + fmt.Sprintf("nil check at line %d may not cover this use (value may have been modified by call or channel operation at line %d); re-check for nil before dereferencing", d.checkLine(), d.writeLine())

	case Tier5SubNilFallThrough:
		return d.prefix(true) + fmt.Sprintf("nil check at line %d may not cover this use (branch may fall through)%s", d.checkLine(), d.guidance())

	case Tier5SubDirectErrNotNil:
		if d.category == CategoryIncompleteGuard {
			return d.prefix(true) + fmt.Sprintf("nil check at line %d may not cover this use (%q is used on the \"err != nil\" path where the call may have returned nil)%s", d.checkLine(), d.target, d.guidance())
		}
		if d.isMapWrite {
			return d.prefix(false) + fmt.Sprintf("%q is written to on the \"err != nil\" path where the call may have returned nil%s", d.target, d.guidance())
		}
		return d.prefix(false) + fmt.Sprintf("%q is dereferenced on the \"err != nil\" path where the call may have returned nil%s", d.target, d.guidance())

	default:
		cond := tier5FallThroughLabel(d.tier5Sub)
		if d.category == CategoryIncompleteGuard {
			return d.prefix(true) + fmt.Sprintf("nil check at line %d may not cover this use (%q branch may fall through)%s", d.checkLine(), cond, d.guidance())
		}
		if d.isMapWrite {
			return d.prefix(true) + fmt.Sprintf("%q branch may fall through without terminating before writing to map %q%s", cond, d.target, d.guidance())
		}
		return d.prefix(true) + fmt.Sprintf("%q branch may fall through without terminating before dereferencing %q%s", cond, d.target, d.guidance())
	}
}

func tier5FallThroughLabel(sub Tier5SubKind) string {
	switch sub {
	case Tier5SubNotOkFallThrough:
		return "ok == false"
	case Tier5SubNotErrorsAsFallThrough:
		return "!errors.As(...)"
	default:
		return "err != nil"
	}
}

func formatTier6(d normalizedDiag) string {
	coverObj := "this use"
	if d.isMapWrite {
		coverObj = "this write"
	}
	if d.tier6Sub == Tier6SubErrorsAsModification {
		return d.prefix(true) + fmt.Sprintf("nil check at line %d %s %s (%q may have been modified by errors.As at line %d)%s", d.checkLine(), d.coverVerb(), coverObj, d.target, d.writeLine(), d.guidance())
	}
	base := strings.TrimSpace(d.req.PrefixBase)
	if base == "" {
		base = extractPrefixBase(d.target)
	}
	return d.prefix(true) + fmt.Sprintf("nil check at line %d %s %s (prefix %q reassigned at line %d)%s", d.checkLine(), d.coverVerb(), coverObj, base, d.writeLine(), d.guidance())
}

func extractPrefixBase(target string) string {
	if idx := strings.LastIndexAny(target, ".["); idx > 0 {
		return strings.TrimSpace(target[:idx])
	}
	if root := extractTargetRoot(target); root != "" {
		return root
	}
	return "<base>"
}

func formatTier7(d normalizedDiag) string {
	if d.checkKind == CheckPostUse || d.checkKind == CheckBranchLocal {
		return d.prefix(true) + fmt.Sprintf("nil check at line %d does not cover this use (direct write at line %d)%s", d.checkLine(), d.writeLine(), d.guidance())
	}
	if d.isMapWrite {
		return d.prefix(false) + fmt.Sprintf("prior nil check at line %d was invalidated by direct write at line %d; re-check or initialize with make", d.checkLine(), d.writeLine())
	}
	return d.prefix(false) + fmt.Sprintf("prior nil check at line %d was invalidated by direct write at line %d; re-check for nil before dereferencing", d.checkLine(), d.writeLine())
}

func (d normalizedDiag) branchMergeLine() int {
	fallback := d.req.PathFromLine
	if fallback <= 0 {
		fallback = d.writeLine()
	}
	if len(d.req.ReachingDefs) > 0 {
		return SelectBranchMergeLine(d.originKind, d.req.ReachingDefs, fallback)
	}
	return fallback
}

func formatTier8(d normalizedDiag) string {
	lineM := d.branchMergeLine()
	if d.category != CategoryIncompleteGuard {
		return d.prefix(true) + fmt.Sprintf("%q may be nil on a path from line %d%s", d.target, lineM, d.guidance())
	}
	return d.prefix(true) + fmt.Sprintf("nil check at line %d %s this use (%q may be nil on a path from line %d)%s", d.checkLine(), d.coverVerb(), d.target, lineM, d.guidance())
}

func formatTier9(d normalizedDiag) string {
	if d.isMapWrite {
		return d.prefix(false) + fmt.Sprintf("nil check at line %d occurs after this write; move the nil check before the write", d.checkLine())
	}
	return d.prefix(false) + fmt.Sprintf("nil check at line %d occurs after this use; move the nil check before the dereference", d.checkLine())
}

func formatTier10(d normalizedDiag) string {
	return d.prefix(true) + fmt.Sprintf("nil check at line %d is on another branch and does not cover this use%s", d.checkLine(), d.guidance())
}

func formatTier11(d normalizedDiag) string {
	if d.isMapWrite {
		return d.prefix(true) + fmt.Sprintf("prior nil check at line %d may not cover this write; initialize with make or check for nil", d.checkLine())
	}
	return d.prefix(true) + fmt.Sprintf("prior nil check at line %d may not cover this use; branch on the check or return an error before dereferencing", d.checkLine())
}

func formatTier12(d normalizedDiag) string {
	assertLine := d.req.AssertLine
	if assertLine <= 0 {
		assertLine = d.checkLine()
	}
	switch d.tier12Sub {
	case Tier12SubBareAssertNonNil:
		name := normalizeAssertMethodName(d.req.AssertName, "NotNil")
		action := "before dereferencing"
		if d.isMapWrite {
			action = "before writing"
		}
		return d.prefix(false) + fmt.Sprintf("assert.%s at line %d does not stop execution; use require.%s or check %q %s", name, assertLine, name, d.target, action)

	case Tier12SubBareAssertNil:
		name := normalizeAssertMethodName(d.req.AssertName, "Nil")
		if d.isMapWrite {
			return d.prefix(false) + fmt.Sprintf("assert.%s at line %d asserts nil and does not stop execution; remove/invert the assertion or initialize %q before writing", name, assertLine, d.target)
		}
		return d.prefix(false) + fmt.Sprintf("assert.%s at line %d asserts nil and does not stop execution; remove/invert the assertion or check %q != nil before dereferencing", name, assertLine, d.target)
	}

	if d.isMapWrite {
		return d.prefix(false) + fmt.Sprintf("%q may be nil on this path%s", d.target, d.guidance())
	}
	if d.category == CategoryUnguardedPath {
		return d.prefix(false) + fmt.Sprintf("no nil check on %q dominates this use%s", d.target, d.guidance())
	}
	return d.prefix(false) + fmt.Sprintf("no nil check dominates this use%s", d.guidance())
}

func normalizeAssertMethodName(raw, fallback string) string {
	name := strings.TrimSpace(raw)
	name = strings.TrimPrefix(name, "assert.")
	name = strings.TrimPrefix(name, "require.")
	if dot := strings.LastIndexByte(name, '.'); dot >= 0 && dot < len(name)-1 {
		name = name[dot+1:]
	}
	if name == "" {
		return fallback
	}
	return name
}
