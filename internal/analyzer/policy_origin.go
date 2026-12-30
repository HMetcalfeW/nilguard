package analyzer

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"math/bits"
	"strings"
)

// ExportedDepth represents the monotone saturating 6-element provenance lattice
// {0, 1, 2, 3, 4, ExportedDepthInf} tracking pointer/map/index step distance
// from an exported function parameter for exported-boundary origin seeding.
type ExportedDepth uint8

const (
	ExportedDepth0   ExportedDepth = 0
	ExportedDepth1   ExportedDepth = 1
	ExportedDepth2   ExportedDepth = 2
	ExportedDepth3   ExportedDepth = 3
	ExportedDepthMax ExportedDepth = 4
	ExportedDepthInf ExportedDepth = 255
)

// StepExportedDepth advances d by one pointer, map, or index/key segment:
// step(Inf) = Inf and step(d) = min(d+1, 4).
func StepExportedDepth(d ExportedDepth) ExportedDepth {
	if d == ExportedDepthInf {
		return ExportedDepthInf
	}
	if d >= ExportedDepthMax {
		return ExportedDepthMax
	}
	return d + 1
}

// MinExportedDepth joins two ExportedDepth provenance values via min(a, b),
// where ExportedDepthInf (255) acts as the top identity element.
func MinExportedDepth(a, b ExportedDepth) ExportedDepth {
	if a != ExportedDepthInf && a > ExportedDepthMax {
		a = ExportedDepthMax
	}
	if b != ExportedDepthInf && b > ExportedDepthMax {
		b = ExportedDepthMax
	}
	if a < b {
		return a
	}
	return b
}

// SeedsExportedBoundary reports whether d (0..1) seeds an exported-boundary
// origin when a parameter, container element, or path extension is first derived.
func (d ExportedDepth) SeedsExportedBoundary() bool {
	return d <= ExportedDepth1
}

// IsExportedFunc implements [R-EXPORT]: true for exported package-level
// functions and exported methods on either exported or unexported receiver
// types; false for unexported functions/methods, blank names, and nil decls
// (including FuncLits, which have no *ast.FuncDecl).
func IsExportedFunc(decl *ast.FuncDecl) bool {
	if decl == nil || decl.Name == nil {
		return false
	}
	return ast.IsExported(decl.Name.Name)
}

// IsInternalPackagePath reports whether pkgPath refers to a Go internal
// package ("internal", "internal/...", ".../internal", or ".../internal/..."),
// whose exported functions are package-internal rather than public API
// boundaries.
func IsInternalPackagePath(pkgPath string) bool {
	return pkgPath == "internal" ||
		strings.HasPrefix(pkgPath, "internal/") ||
		strings.HasSuffix(pkgPath, "/internal") ||
		strings.Contains(pkgPath, "/internal/")
}

// OriginReportabilityClass classifies concrete origin tokens for [R-JOIN] and
// [R-MSG] join precedence: LocalNilEvidence > ExportedBoundary > StrictDefaultTrusted.
type OriginReportabilityClass uint8

const (
	OriginClassAuto OriginReportabilityClass = iota
	OriginClassLocalNilEvidence
	OriginClassExportedBoundary
	OriginClassStrictDefaultTrusted

	OriginClassNone = OriginClassAuto
)

// OriginKind enumerates the closed concrete <origin> kinds in exact [R-MSG]
// join precedence order (smaller non-zero value = higher precedence within a
// reportability class), followed by the lowest-ranked OriginDefaultElement sentinel.
type OriginKind uint8

const (
	OriginNone OriginKind = iota

	// Group 1: explicit nil / zero-value local / named result.
	OriginExplicitNilAssign
	OriginZeroValueLocal
	OriginNamedResult

	// Group 2: map lookup.
	OriginNonStableMapLookup
	OriginCapturedMapLookup
	OriginMapLookup

	// Group 3: exported-boundary origins (depth 0..1 from an exported parameter).
	OriginExportedParam
	OriginExportedParamField
	OriginExportedSliceElem
	OriginExportedArrayElem
	OriginExportedFieldElem

	// Groups 4-16: default-trusted origins checked in -strict mode (plus dynamic
	// concrete local nil-evidence and Tier 4 field carve-out).
	OriginReceiver
	OriginPointerIndirection
	OriginAliasedFieldAssign
	OriginStructField
	OriginElementOfSliceArray
	OriginErrorReturnCall
	OriginTypeAssertion
	OriginChannelReceive
	OriginRangeElement
	OriginPackageVar
	OriginCapturedLocal
	OriginUnexportedParam
	OriginClosureParam
	OriginCallResult
	OriginLocalVar

	// Lowest-ranked container element sentinel (strict default-trusted).
	OriginDefaultElement

	originKindLimit
)

// OriginReceiverField aliases OriginStructField so receiver-field callers share
// the canonical [R-MSG] "struct field" origin kind without shifting 1..27 indices.
const OriginReceiverField = OriginStructField

const (
	localNilEvidenceOriginMask uint32 = (1 << OriginExplicitNilAssign) |
		(1 << OriginZeroValueLocal) |
		(1 << OriginNonStableMapLookup) |
		(1 << OriginCapturedMapLookup)

	exportedBoundaryOriginMask uint32 = (1 << OriginExportedParam) |
		(1 << OriginExportedParamField) |
		(1 << OriginExportedSliceElem) |
		(1 << OriginExportedArrayElem) |
		(1 << OriginExportedFieldElem)

	literalOrZeroLocalNilMask uint32 = (1 << OriginExplicitNilAssign) |
		(1 << OriginZeroValueLocal)

	validOriginMask uint32 = ((1 << originKindLimit) - 1) &^ (1 << OriginNone)
)

// Valid reports whether k is a defined non-zero OriginKind.
func (k OriginKind) Valid() bool {
	return k > OriginNone && k < originKindLimit
}

// ReportabilityClass returns k's reportability class under [R-ORIGIN]/[R-MSG].
func (k OriginKind) ReportabilityClass() OriginReportabilityClass {
	if !k.Valid() {
		return OriginClassNone
	}
	bit := uint32(1) << k
	if bit&localNilEvidenceOriginMask != 0 {
		return OriginClassLocalNilEvidence
	}
	if bit&exportedBoundaryOriginMask != 0 {
		return OriginClassExportedBoundary
	}
	return OriginClassStrictDefaultTrusted
}

// IsExportedBoundary reports whether k is an exported-parameter boundary origin.
// Method receivers (OriginReceiver, OriginReceiverField) return false.
func (k OriginKind) IsExportedBoundary() bool {
	return k.Valid() && (uint32(1)<<k)&exportedBoundaryOriginMask != 0
}

// IsLocalNilEvidence reports whether k is an intrinsic local nil-evidence origin.
func (k OriginKind) IsLocalNilEvidence() bool {
	return k.Valid() && (uint32(1)<<k)&localNilEvidenceOriginMask != 0
}

// IsLiteralOrZeroLocalNil reports whether k is {explicit nil, zero-initialized local}.
func (k OriginKind) IsLiteralOrZeroLocalNil() bool {
	return k.Valid() && (uint32(1)<<k)&literalOrZeroLocalNilMask != 0
}

var originBaseLabels = [originKindLimit]string{
	OriginNone:                "",
	OriginExplicitNilAssign:   "explicit nil",
	OriginZeroValueLocal:      "zero-initialized local",
	OriginNamedResult:         "named result",
	OriginNonStableMapLookup:  "non-stable map lookup",
	OriginCapturedMapLookup:   "captured map lookup",
	OriginMapLookup:           "map lookup",
	OriginExportedParam:       "exported parameter",
	OriginExportedParamField:  "field of exported parameter",
	OriginExportedSliceElem:   "element of exported slice parameter",
	OriginExportedArrayElem:   "element of exported array parameter",
	OriginExportedFieldElem:   "element of field of exported parameter",
	OriginReceiver:            "method receiver",
	OriginPointerIndirection:  "pointer indirection",
	OriginAliasedFieldAssign:  "field assigned before aliasing write",
	OriginStructField:         "struct field",
	OriginElementOfSliceArray: "element of slice/array",
	OriginErrorReturnCall:     "result of error-returning call",
	OriginTypeAssertion:       "type assertion result",
	OriginChannelReceive:      "channel receive",
	OriginRangeElement:        "range element",
	OriginPackageVar:          "package variable",
	OriginCapturedLocal:       "captured local",
	OriginUnexportedParam:     "unexported parameter",
	OriginClosureParam:        "closure parameter",
	OriginCallResult:          "call result",
	OriginLocalVar:            "local variable",
	OriginDefaultElement:      "element of slice/array",
}

// String returns the base canonical [R-MSG] label for k (without parameter root).
func (k OriginKind) String() string {
	if !k.Valid() {
		return ""
	}
	return originBaseLabels[k]
}

// FormatLabel renders k's canonical [R-MSG] <origin> string, quoting root for
// depth-1 exported-parameter sub-origins and rendering OriginDefaultElement as
// "range element" when forRange is true or "element of slice/array" otherwise.
func (k OriginKind) FormatLabel(root string, forRange bool) string {
	if !k.Valid() {
		return ""
	}
	if k == OriginDefaultElement {
		if forRange {
			return "range element"
		}
		return "element of slice/array"
	}
	base := originBaseLabels[k]
	switch k {
	case OriginExportedParamField, OriginExportedSliceElem, OriginExportedArrayElem, OriginExportedFieldElem:
		if root == "" {
			return "exported parameter"
		}
		return fmt.Sprintf("%s %q", base, root)
	}
	return base
}

// OriginToken pairs a concrete OriginKind with its ExportedDepth provenance,
// concrete local nil-evidence flag, exported parameter root (for depth-1
// exported sub-origins), and introducing AST definition/assignment position.
type OriginToken struct {
	Kind       OriginKind
	Depth      ExportedDepth
	LocalNilEv bool
	Root       string
	AssignPos  token.Pos
}

// OriginSet is a canonical, value-comparable set of OriginTokens maintaining at
// most one canonical token per OriginKind (minimum ExportedDepth, OR-joined
// LocalNilEv, and deterministic (earliest valid AssignPos, non-empty Root,
// lexicographic Root) tie-break). Unused array entries and mask bits are always
// zeroed so Go's == operator and Equal agree identically with zero heap allocs.
type OriginSet struct {
	mask          uint32
	nilEvMask     uint32
	depths        [originKindLimit]ExportedDepth
	pos           [originKindLimit]token.Pos
	exportedRoots [4]string
}

func exportedRootIndex(k OriginKind) (int, bool) {
	if k >= OriginExportedParamField && k <= OriginExportedFieldElem {
		return int(k - OriginExportedParamField), true
	}
	return 0, false
}

func (s OriginSet) rootFor(k OriginKind) string {
	if idx, ok := exportedRootIndex(k); ok {
		return s.exportedRoots[idx]
	}
	return ""
}

func (s OriginSet) tokenAt(k OriginKind) OriginToken {
	return OriginToken{
		Kind:       k,
		Depth:      s.depths[k],
		LocalNilEv: s.nilEvMask&(uint32(1)<<k) != 0,
		Root:       s.rootFor(k),
		AssignPos:  s.pos[k],
	}
}

func (s OriginSet) precedenceGroups() [3]uint32 {
	m := s.mask & validOriginMask
	c1 := m & s.nilEvMask
	c2 := (m &^ c1) & exportedBoundaryOriginMask
	c3 := m &^ (c1 | c2)
	return [3]uint32{c1, c2, c3}
}

// NewOriginSet builds a canonical OriginSet from zero or more tokens, merging
// duplicate kinds by minimum ExportedDepth, OR-joined LocalNilEv, and earliest
// valid AssignPos / Root tie-breaking.
func NewOriginSet(tokens ...OriginToken) OriginSet {
	var s OriginSet
	for _, tok := range tokens {
		s = s.WithToken(tok)
	}
	return s
}

// OriginSetOf constructs a singleton OriginSet for kind, depth, and pos.
func OriginSetOf(kind OriginKind, depth ExportedDepth, pos token.Pos) OriginSet {
	return (OriginSet{}).WithToken(OriginToken{
		Kind:      kind,
		Depth:     depth,
		AssignPos: pos,
	})
}

// WithToken returns a copy of s with tok merged into it. Invalid OriginKinds
// are ignored.
func (s OriginSet) WithToken(tok OriginToken) OriginSet {
	if !tok.Kind.Valid() {
		return s
	}
	nilEv := (tok.LocalNilEv || tok.Kind.IsLocalNilEvidence()) && tok.Kind != OriginDefaultElement
	return s.mergeRawToken(tok.Kind, tok.Depth, nilEv, tok.Root, tok.AssignPos)
}

func (s OriginSet) mergeRawToken(kind OriginKind, depth ExportedDepth, nilEv bool, root string, rawPos token.Pos) OriginSet {
	if depth != ExportedDepthInf && depth > ExportedDepthMax {
		depth = ExportedDepthMax
	}
	pos := normalizePos(rawPos)
	rootIdx, hasRootSlot := exportedRootIndex(kind)
	if !hasRootSlot {
		root = ""
	}
	bit := uint32(1) << kind
	if nilEv {
		s.nilEvMask |= bit
	}
	if s.mask&bit == 0 {
		s.mask |= bit
		s.depths[kind] = depth
		s.pos[kind] = pos
		if hasRootSlot {
			s.exportedRoots[rootIdx] = root
		}
		return s
	}
	s.depths[kind] = MinExportedDepth(s.depths[kind], depth)
	curRoot := ""
	if hasRootSlot {
		curRoot = s.exportedRoots[rootIdx]
	}
	if posAndRootBefore(pos, root, s.pos[kind], curRoot) {
		s.pos[kind] = pos
		if hasRootSlot {
			s.exportedRoots[rootIdx] = root
		}
	}
	return s
}

// IsEmpty reports whether s contains zero origin tokens.
func (s OriginSet) IsEmpty() bool {
	return (s.mask & validOriginMask) == 0
}

// Len returns the number of distinct OriginKinds present in s.
func (s OriginSet) Len() int {
	return bits.OnesCount32(s.mask & validOriginMask)
}

// Has reports whether k is present in s.
func (s OriginSet) Has(k OriginKind) bool {
	return k.Valid() && s.mask&(uint32(1)<<k) != 0
}

// TokenFor returns the canonical OriginToken stored for k if present.
func (s OriginSet) TokenFor(k OriginKind) (OriginToken, bool) {
	if !s.Has(k) {
		return OriginToken{}, false
	}
	return s.tokenAt(k), true
}

// HighestPrecedence returns the single winning OriginToken under [R-MSG]
// reportability-class and closed total-order precedence, or (OriginToken{}, false)
// when s is empty.
func (s OriginSet) HighestPrecedence() (OriginToken, bool) {
	for _, w := range s.precedenceGroups() {
		if w != 0 {
			return s.tokenAt(OriginKind(bits.TrailingZeros32(w))), true
		}
	}
	return OriginToken{}, false
}

// Tokens returns all OriginTokens in deterministic [R-MSG] precedence order:
// concrete local nil-evidence > exported boundary > strict default-trusted,
// then closed OriginKind order.
func (s OriginSet) Tokens() []OriginToken {
	m := s.mask & validOriginMask
	if m == 0 {
		return nil
	}
	out := make([]OriginToken, 0, bits.OnesCount32(m))
	for _, group := range s.precedenceGroups() {
		for w := group; w != 0; w &= w - 1 {
			out = append(out, s.tokenAt(OriginKind(bits.TrailingZeros32(w))))
		}
	}
	return out
}

// MsgCandidates projects s into deterministic [R-MSG] MsgOriginCandidates
// carrying (Kind, LocalNilEv, Root, AssignPos) directly for DiagFormatRequest.
func (s OriginSet) MsgCandidates() []MsgOriginCandidate {
	m := s.mask & validOriginMask
	if m == 0 {
		return nil
	}
	out := make([]MsgOriginCandidate, 0, bits.OnesCount32(m))
	for _, group := range s.precedenceGroups() {
		for w := group; w != 0; w &= w - 1 {
			k := OriginKind(bits.TrailingZeros32(w))
			hasNilEv := s.nilEvMask&(uint32(1)<<k) != 0
			cls := OriginClassAuto
			if !hasNilEv && k.IsLocalNilEvidence() {
				cls = OriginClassStrictDefaultTrusted
			}
			out = append(out, MsgOriginCandidate{
				Kind:                k,
				Class:               cls,
				HasLocalNilEvidence: hasNilEv,
				Root:                s.rootFor(k),
				Pos:                 s.pos[k],
			})
		}
	}
	return out
}

// HasExportedBoundary reports whether s contains any exported-boundary origin.
func (s OriginSet) HasExportedBoundary() bool {
	return s.mask&exportedBoundaryOriginMask != 0
}

// HasLocalNilEvidenceOrigin reports whether s contains any token carrying
// concrete local nil-evidence.
func (s OriginSet) HasLocalNilEvidenceOrigin() bool {
	return (s.mask & s.nilEvMask & validOriginMask) != 0
}

// Union merges s and other deterministically, preserving minimum ExportedDepth
// and earliest valid AssignPos per OriginKind.
func (s OriginSet) Union(other OriginSet) OriginSet {
	return JoinOriginSets(s, other)
}

// Equal reports whether s and other contain the exact same canonical tokens.
func (s OriginSet) Equal(other OriginSet) bool {
	return s == other
}

// Clone returns an independent copy of s. Because OriginSet is a pure value
// type with no reference fields, value return copies all storage directly.
func (s OriginSet) Clone() OriginSet {
	return s
}

// MinExportedDepth returns the minimum ExportedDepth across all tokens in s,
// or ExportedDepthInf when s is empty.
func (s OriginSet) MinExportedDepth() ExportedDepth {
	d := ExportedDepthInf
	for w := s.mask & validOriginMask; w != 0; w &= w - 1 {
		k := OriginKind(bits.TrailingZeros32(w))
		d = MinExportedDepth(d, s.depths[k])
	}
	return d
}

func (s OriginSet) clearLocalNilEv() OriginSet {
	s.nilEvMask = 0
	return s
}

// withoutMask returns a copy of s with all OriginKinds in dropMask removed and
// their canonical array slots and nilEvMask bits zeroed.
func (s OriginSet) withoutMask(dropMask uint32) OriginSet {
	removed := s.mask & dropMask
	if removed == 0 {
		return s
	}
	s.mask &^= dropMask
	s.nilEvMask &^= dropMask
	for w := removed; w != 0; w &= w - 1 {
		k := OriginKind(bits.TrailingZeros32(w))
		s.depths[k] = 0
		s.pos[k] = 0
		if idx, ok := exportedRootIndex(k); ok {
			s.exportedRoots[idx] = ""
		}
	}
	return s
}

// JoinOriginSets implements [R-JOIN] origin-set union: deterministic union
// preserving minimum ExportedDepth, OR-joined LocalNilEv, and deterministic
// (earliest valid AssignPos, non-empty Root, lexicographic Root) per OriginKind.
func JoinOriginSets(a, b OriginSet) OriginSet {
	if b.IsEmpty() {
		return a
	}
	if a.IsEmpty() {
		return b
	}
	out := a
	for w := b.mask & validOriginMask; w != 0; w &= w - 1 {
		k := OriginKind(bits.TrailingZeros32(w))
		nilEv := b.nilEvMask&(uint32(1)<<k) != 0
		out = out.mergeRawToken(k, b.depths[k], nilEv, b.rootFor(k), b.pos[k])
	}
	return out
}

// ReseedUnguardedOrigins implements [R-JOIN]'s single-home universal
// unguardedOrigins re-seeding rule across all 7 non-assignment revocation/kill
// events, returning an independent copy of retained.
func ReseedUnguardedOrigins(retained OriginSet) OriginSet {
	return retained.Clone()
}

// ShouldReportInMode implements [R-ORIGIN]'s single normative reportability
// predicate for default and -strict modes (POL-01 through POL-06):
//   - Proven/active-mode non-nil targets never report.
//   - trusted-types exempts targets in both modes ONLY when !localNilEv
//     (localNilEv always overrides trustedExempt per POL-05/POL-06).
//   - -strict reports all remaining unguarded uses.
//   - Default mode reports iff localNilEv || unguarded.HasExportedBoundary().
func ShouldReportInMode(strict, nonNil, trustedExempt, localNilEv bool, unguarded OriginSet) bool {
	if nonNil {
		return false
	}
	if trustedExempt && !localNilEv {
		return false
	}
	if strict {
		return true
	}
	return localNilEv || unguarded.HasExportedBoundary()
}

type trustedTypeKey struct {
	pkgPath  string
	typeName string
}

// TrustedTypeMatcher matches built-in and user-configured trusted pointer types
// and fields (POL-05, POL-06). A nil *TrustedTypeMatcher still enforces all
// built-in defaults (*net/http.Request, (*net/http.Request).URL, and
// *testing.{T,B,F,M,PB}).
type TrustedTypeMatcher struct {
	custom map[trustedTypeKey]struct{}
}

// NewTrustedTypeMatcher returns a TrustedTypeMatcher unioning always-active
// built-in defaults with entries (accepting both "pkg/path.Type" and
// "*pkg/path.Type", comma-separated lists, and ignoring empty/invalid entries).
func NewTrustedTypeMatcher(entries []string) *TrustedTypeMatcher {
	m := &TrustedTypeMatcher{}
	for _, raw := range entries {
		for _, part := range strings.Split(raw, ",") {
			key, ok := parseTrustedTypeKey(part)
			if !ok {
				continue
			}
			if m.custom == nil {
				m.custom = make(map[trustedTypeKey]struct{})
			}
			m.custom[key] = struct{}{}
		}
	}
	return m
}

func parseTrustedTypeKey(entry string) (trustedTypeKey, bool) {
	trimmed := strings.TrimSpace(entry)
	if trimmed == "" {
		return trustedTypeKey{}, false
	}
	trimmed = strings.TrimPrefix(trimmed, "*")
	dot := strings.LastIndexByte(trimmed, '.')
	if dot <= 0 || dot == len(trimmed)-1 {
		return trustedTypeKey{}, false
	}
	pkgPath := stripVendor(trimmed[:dot])
	typeName := trimmed[dot+1:]
	if pkgPath == "" || strings.ContainsAny(pkgPath, " \t\r\n*,") {
		return trustedTypeKey{}, false
	}
	if !token.IsIdentifier(typeName) || typeName == "_" {
		return trustedTypeKey{}, false
	}
	return trustedTypeKey{pkgPath: pkgPath, typeName: typeName}, true
}

// IsTrustedType reports whether t matches a built-in or configured trusted
// pointer type, unwrapping type aliases via types.Unalias without conflating
// non-pointer structs or double pointers (**T).
func (m *TrustedTypeMatcher) IsTrustedType(t types.Type) bool {
	if t == nil {
		return false
	}
	unaliased := types.Unalias(t)
	if _, isTP := unaliased.(*types.TypeParam); isTP {
		return false
	}
	// Support custom defined pointer types (e.g. `type MyPtr *S` configured as
	// `*pkg.MyPtr` or `pkg.MyPtr`).
	if named, ok := unaliased.(*types.Named); ok {
		if _, isPtr := named.Underlying().(*types.Pointer); isPtr {
			return m.matchesKey(namedObjKey(named))
		}
		return false
	}
	ptr, ok := unaliased.(*types.Pointer)
	if !ok {
		return false
	}
	elem := types.Unalias(ptr.Elem())
	named, ok := elem.(*types.Named)
	if !ok {
		return false
	}
	return m.matchesKey(namedObjKey(named))
}

// IsTrustedField reports whether sel selects a built-in trusted pointer field
// whose field type is not itself globally trusted — specifically
// (*net/http.Request).URL (direct or promoted through an embedded
// *net/http.Request).
func (m *TrustedTypeMatcher) IsTrustedField(sel *types.Selection) bool {
	if sel == nil || sel.Kind() != types.FieldVal {
		return false
	}
	field, ok := sel.Obj().(*types.Var)
	if !ok || !field.IsField() || field.Name() != "URL" || field.Pkg() == nil {
		return false
	}
	if stripVendor(field.Pkg().Path()) != "net/http" {
		return false
	}
	if !isPointerToNamedType(sel.Type(), "net/url", "URL") {
		return false
	}
	idx := sel.Index()
	owner := stepSelectionOwner(sel.Recv(), idx[:len(idx)-1])
	return isPointerToNamedType(owner, "net/http", "Request")
}

func stepSelectionOwner(recv types.Type, steps []int) types.Type {
	cur := recv
	for _, fieldIdx := range steps {
		if cur == nil {
			return nil
		}
		cur = types.Unalias(cur)
		if ptr, ok := cur.(*types.Pointer); ok {
			cur = types.Unalias(ptr.Elem())
		}
		st, ok := cur.Underlying().(*types.Struct)
		if !ok || fieldIdx < 0 || fieldIdx >= st.NumFields() {
			return nil
		}
		cur = st.Field(fieldIdx).Type()
	}
	return cur
}

func isPointerToNamedType(t types.Type, wantPkg, wantName string) bool {
	if t == nil {
		return false
	}
	ptr, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok {
		return false
	}
	key, ok := namedObjKey(named)
	return ok && key.pkgPath == wantPkg && key.typeName == wantName
}

func namedObjKey(named *types.Named) (trustedTypeKey, bool) {
	if named == nil || named.Obj() == nil || named.Obj().Pkg() == nil {
		return trustedTypeKey{}, false
	}
	return trustedTypeKey{
		pkgPath:  stripVendor(named.Obj().Pkg().Path()),
		typeName: named.Obj().Name(),
	}, true
}

func (m *TrustedTypeMatcher) matchesKey(key trustedTypeKey, ok bool) bool {
	if !ok {
		return false
	}
	if isBuiltinTrustedType(key) {
		return true
	}
	if m == nil || len(m.custom) == 0 {
		return false
	}
	_, found := m.custom[key]
	return found
}

func isBuiltinTrustedType(key trustedTypeKey) bool {
	switch key.pkgPath {
	case "net/http":
		return key.typeName == "Request"
	case "testing":
		switch key.typeName {
		case "T", "B", "F", "M", "PB":
			return true
		}
	}
	return false
}

// IsBuiltinNonNilConstructor reports whether fn is in the fixed Section 3
// Built-In Non-Nil Constructor Table:
//   - github.com/aws/aws-sdk-go/aws and github.com/aws/aws-sdk-go-v2/aws:
//     String, Int32, Int64, Bool, Float32, Float64, Time
//   - k8s.io/utils/ptr: To
func IsBuiltinNonNilConstructor(fn *types.Func) bool {
	if fn == nil {
		return false
	}
	fn = fn.Origin()
	if fn.Pkg() == nil {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() != nil {
		return false
	}
	switch stripVendor(fn.Pkg().Path()) {
	case "github.com/aws/aws-sdk-go/aws", "github.com/aws/aws-sdk-go-v2/aws":
		switch fn.Name() {
		case "String", "Int32", "Int64", "Bool", "Float32", "Float64", "Time":
			return true
		default:
			return false
		}
	case "k8s.io/utils/ptr":
		return fn.Name() == "To"
	default:
		return false
	}
}

func normalizePos(p token.Pos) token.Pos {
	if p <= token.NoPos {
		return token.NoPos
	}
	return p
}

func minValidPos(a, b token.Pos) token.Pos {
	if a <= token.NoPos {
		return normalizePos(b)
	}
	if b <= token.NoPos {
		return a
	}
	if a < b {
		return a
	}
	return b
}

func posAndRootBefore(aPos token.Pos, aRoot string, bPos token.Pos, bRoot string) bool {
	if c := compareValidPos(aPos, bPos); c != 0 {
		return c < 0
	}
	return compareOriginRoot(aRoot, bRoot) < 0
}

func compareOriginRoot(a, b string) int {
	if (a != "") != (b != "") {
		if a != "" {
			return -1
		}
		return 1
	}
	return strings.Compare(a, b)
}
