#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SCRIPT="$SCRIPT_DIR/check-release-tag.sh"

TMP_ROOT="$(mktemp -d)"
trap 'rm -rf "$TMP_ROOT"' EXIT

STUB_BIN="$TMP_ROOT/bin"
mkdir -p "$STUB_BIN"

cat <<'EOF' >"$STUB_BIN/git"
#!/usr/bin/env bash
set -euo pipefail

printf 'git' >>"$STUB_CALLS_FILE"
printf ' %s' "$@" >>"$STUB_CALLS_FILE"
printf '\n' >>"$STUB_CALLS_FILE"

if [ "$#" -eq 6 ] &&
  [ "$1" = "-c" ] &&
  [ "$2" = "versionsort.suffix=-" ] &&
  [ "$3" = "tag" ] &&
  [ "$4" = "--list" ] &&
  [ "$5" = "v*" ] &&
  [ "$6" = "--sort=-v:refname" ]; then
  exit_code="${STUB_GIT_TAG_EXIT:-0}"
  if [ "$exit_code" -ne 0 ]; then
    exit "$exit_code"
  fi
  if [ -n "${STUB_GIT_TAGS:-}" ]; then
    printf '%s\n' "$STUB_GIT_TAGS"
  fi
  exit 0
fi

if [ "$#" -eq 2 ] && [ "$1" = "rev-parse" ] && [ "$2" = "HEAD" ]; then
  exit_code="${STUB_GIT_HEAD_EXIT:-0}"
  if [ "$exit_code" -ne 0 ]; then
    exit "$exit_code"
  fi
  if [ -n "${STUB_GIT_HEAD:-}" ]; then
    printf '%s\n' "$STUB_GIT_HEAD"
  fi
  exit 0
fi

echo "unexpected git invocation: $*" >&2
exit 99
EOF

cat <<'EOF' >"$STUB_BIN/gh"
#!/usr/bin/env bash
set -euo pipefail

printf 'gh' >>"$STUB_CALLS_FILE"
printf ' %s' "$@" >>"$STUB_CALLS_FILE"
printf '\n' >>"$STUB_CALLS_FILE"

if [ "$#" -eq 8 ] &&
  [ "$1" = "release" ] &&
  [ "$2" = "list" ] &&
  [ "$3" = "--limit" ] &&
  [ "$4" = "100" ] &&
  [ "$5" = "--json" ] &&
  [ "$6" = "tagName" ] &&
  [ "$7" = "--jq" ] &&
  [ "$8" = ".[].tagName" ]; then
  exit_code="${STUB_GH_RELEASE_EXIT:-0}"
  if [ "$exit_code" -ne 0 ]; then
    exit "$exit_code"
  fi
  if [ -n "${STUB_GH_RELEASES:-}" ]; then
    printf '%s\n' "$STUB_GH_RELEASES"
  fi
  exit 0
fi

if [ "$#" -eq 16 ] &&
  [ "$1" = "run" ] &&
  [ "$2" = "list" ] &&
  [ "$3" = "--workflow" ] &&
  [ "$4" = "ci.yml" ] &&
  [ "$5" = "--branch" ] &&
  [ "$6" = "main" ] &&
  [ "$7" = "--event" ] &&
  [ "$8" = "push" ] &&
  [ "$9" = "--status" ] &&
  [ "${10}" = "success" ] &&
  [ "${11}" = "--commit" ] &&
  [ "${12}" = "${STUB_EXPECTED_COMMIT:-}" ] &&
  [ "${13}" = "--json" ] &&
  [ "${14}" = "databaseId" ] &&
  [ "${15}" = "--jq" ] &&
  [ "${16}" = "length" ]; then
  exit_code="${STUB_GH_RUN_EXIT:-0}"
  if [ "$exit_code" -ne 0 ]; then
    exit "$exit_code"
  fi
  printf '%s\n' "${STUB_GH_RUN_COUNT:-0}"
  exit 0
fi

echo "unexpected gh invocation: $*" >&2
exit 99
EOF

chmod +x "$STUB_BIN/git" "$STUB_BIN/gh"

PASSED=0
FAILED=0
CASE_INDEX=0
DEFAULT_COMMIT="deadbeefdeadbeefdeadbeefdeadbeefdeadbeef"

fail_case() {
  local name="$1"
  local detail="$2"
  echo "FAIL: $name — $detail" >&2
  FAILED=$((FAILED + 1))
}

pass_case() {
  local name="$1"
  echo "PASS: $name"
  PASSED=$((PASSED + 1))
}

# Usage:
#   run_pass <name> <expected_prerelease> <tag> <github_ref> <git_tags> <gh_releases> <gh_run_count> [use_github_output]
run_pass() {
  local name="$1"
  local expected_prerelease="$2"
  local tag="$3"
  local github_ref="$4"
  local git_tags="$5"
  local gh_releases="$6"
  local gh_run_count="$7"
  local use_github_output="${8:-yes}"

  CASE_INDEX=$((CASE_INDEX + 1))
  local calls_file="$TMP_ROOT/calls_$CASE_INDEX.log"
  local out_file="$TMP_ROOT/output_$CASE_INDEX.txt"
  local log_file="$TMP_ROOT/log_$CASE_INDEX.txt"
  : >"$calls_file"
  : >"$out_file"

  local gh_output_val="$out_file"
  if [ "$use_github_output" = "no" ]; then
    gh_output_val=""
  fi

  local rc=0
  PATH="$STUB_BIN:$PATH" \
    TAG="$tag" \
    GITHUB_REF="$github_ref" \
    GITHUB_OUTPUT="$gh_output_val" \
    STUB_CALLS_FILE="$calls_file" \
    STUB_GIT_TAGS="$git_tags" \
    STUB_GIT_HEAD="$DEFAULT_COMMIT" \
    STUB_EXPECTED_COMMIT="$DEFAULT_COMMIT" \
    STUB_GH_RELEASES="$gh_releases" \
    STUB_GH_RUN_COUNT="$gh_run_count" \
    "$SCRIPT" >"$log_file" 2>&1 || rc=$?

  if [ "$rc" -ne 0 ]; then
    fail_case "$name" "expected exit 0, got $rc; output: $(cat "$log_file")"
    return
  fi

  if [ "$use_github_output" = "yes" ]; then
    local actual_output
    actual_output="$(cat "$out_file")"
    if [ "$actual_output" != "prerelease=$expected_prerelease" ]; then
      fail_case "$name" "expected GITHUB_OUTPUT 'prerelease=$expected_prerelease', got '$actual_output'"
      return
    fi
  fi

  if ! grep -qxF "git -c versionsort.suffix=- tag --list v* --sort=-v:refname" "$calls_file"; then
    fail_case "$name" "missing expected git versionsort call; calls: $(cat "$calls_file")"
    return
  fi

  if ! grep -qxF "gh run list --workflow ci.yml --branch main --event push --status success --commit $DEFAULT_COMMIT --json databaseId --jq length" "$calls_file"; then
    fail_case "$name" "missing expected gh run list call; calls: $(cat "$calls_file")"
    return
  fi

  pass_case "$name"
}

# Usage:
#   run_fail <name> <expected_err_substr> <tag> <github_ref> <git_tags> <gh_releases> <gh_run_count> [git_tag_exit] [gh_release_exit] [gh_run_exit] [git_head] [git_head_exit]
run_fail() {
  local name="$1"
  local expected_err="$2"
  local tag="$3"
  local github_ref="$4"
  local git_tags="$5"
  local gh_releases="$6"
  local gh_run_count="$7"
  local git_tag_exit="${8:-0}"
  local gh_release_exit="${9:-0}"
  local gh_run_exit="${10:-0}"
  local git_head="${11-$DEFAULT_COMMIT}"
  local git_head_exit="${12:-0}"

  CASE_INDEX=$((CASE_INDEX + 1))
  local calls_file="$TMP_ROOT/calls_$CASE_INDEX.log"
  local out_file="$TMP_ROOT/output_$CASE_INDEX.txt"
  local log_file="$TMP_ROOT/log_$CASE_INDEX.txt"
  : >"$calls_file"
  : >"$out_file"

  local rc=0
  PATH="$STUB_BIN:$PATH" \
    TAG="$tag" \
    GITHUB_REF="$github_ref" \
    GITHUB_OUTPUT="$out_file" \
    STUB_CALLS_FILE="$calls_file" \
    STUB_GIT_TAGS="$git_tags" \
    STUB_GIT_TAG_EXIT="$git_tag_exit" \
    STUB_GIT_HEAD="$git_head" \
    STUB_GIT_HEAD_EXIT="$git_head_exit" \
    STUB_EXPECTED_COMMIT="$git_head" \
    STUB_GH_RELEASES="$gh_releases" \
    STUB_GH_RELEASE_EXIT="$gh_release_exit" \
    STUB_GH_RUN_COUNT="$gh_run_count" \
    STUB_GH_RUN_EXIT="$gh_run_exit" \
    "$SCRIPT" >"$log_file" 2>&1 || rc=$?

  if [ "$rc" -eq 0 ]; then
    fail_case "$name" "expected non-zero exit, got 0"
    return
  fi

  if [ "$rc" -eq 99 ]; then
    fail_case "$name" "stub rejected unexpected command arguments: $(cat "$log_file")"
    return
  fi

  if ! grep -qF -- "$expected_err" "$log_file"; then
    fail_case "$name" "expected error containing '$expected_err', got: $(cat "$log_file")"
    return
  fi

  if [ -s "$out_file" ]; then
    fail_case "$name" "expected empty GITHUB_OUTPUT on failure, got: $(cat "$out_file")"
    return
  fi

  pass_case "$name"
}

# Positive cases
run_pass "push newest stable tag" \
  "false" "v0.2.0" "refs/tags/v0.2.0" $'v0.2.0\nv0.1.0' "v0.1.0" "1"

run_pass "push newest prerelease tag" \
  "true" "v0.3.0-rc.1" "refs/tags/v0.3.0-rc.1" $'v0.3.0-rc.1\nv0.2.0' "v0.2.0" "1"

run_pass "push stable tag with SemVer build metadata" \
  "false" "v0.2.0+build.1" "refs/tags/v0.2.0+build.1" $'v0.2.0+build.1\nv0.1.0' "v0.1.0" "2"

run_pass "push stable tag with hyphenated build metadata" \
  "false" "v0.2.0+build-1" "refs/tags/v0.2.0+build-1" $'v0.2.0+build-1\nv0.1.0' "v0.1.0" "1"

run_pass "push prerelease tag with build metadata" \
  "true" "v0.3.0-beta.1+meta" "refs/tags/v0.3.0-beta.1+meta" $'v0.3.0-beta.1+meta\nv0.2.0' "v0.2.0" "1"

run_pass "workflow_dispatch from main with empty release list" \
  "false" "v0.1.0" "refs/heads/main" "v0.1.0" "" "1"

run_pass "workflow_dispatch from main with older existing release" \
  "false" "v0.2.0" "refs/heads/main" $'v0.2.0\nv0.1.0' "v0.1.0" "1"

run_pass "succeeds when GITHUB_OUTPUT is empty" \
  "false" "v0.2.0" "refs/tags/v0.2.0" $'v0.2.0\nv0.1.0' "v0.1.0" "1" "no"

# Negative cases
run_fail "empty TAG" \
  "TAG must be set" "" "refs/heads/main" "v0.2.0" "" "1"

run_fail "empty GITHUB_REF" \
  "GITHUB_REF must be set" "v0.2.0" "" "v0.2.0" "" "1"

run_fail "wrong GITHUB_REF (feature branch)" \
  "Start it from main" "v0.2.0" "refs/heads/feature" "v0.2.0" "" "1"

run_fail "mismatched tag GITHUB_REF" \
  "Start it from main" "v0.2.0" "refs/tags/v0.1.0" "v0.2.0" "" "1"

run_fail "stale tag older than newest" \
  "Only the newest tag, 'v0.2.0', can be published, not 'v0.1.0'" \
  "v0.1.0" "refs/tags/v0.1.0" $'v0.2.0\nv0.1.0' "" "1"

run_fail "prerelease older than stable" \
  "Only the newest tag, 'v0.2.0', can be published, not 'v0.2.0-rc.1'" \
  "v0.2.0-rc.1" "refs/tags/v0.2.0-rc.1" $'v0.2.0\nv0.2.0-rc.1' "" "1"

run_fail "already-published release" \
  "v0.2.0 has a release already" \
  "v0.2.0" "refs/tags/v0.2.0" $'v0.2.0\nv0.1.0' $'v0.2.0\nv0.1.0' "1"

run_fail "absent CI pass on main" \
  "CI has not passed on main for $DEFAULT_COMMIT" \
  "v0.2.0" "refs/tags/v0.2.0" "v0.2.0" "v0.1.0" "0"

run_fail "gh release list API error" \
  "Could not list the releases" \
  "v0.2.0" "refs/tags/v0.2.0" "v0.2.0" "" "1" 0 1 0

run_fail "gh run list API error" \
  "Could not list the CI runs" \
  "v0.2.0" "refs/tags/v0.2.0" "v0.2.0" "v0.1.0" "1" 0 0 1

run_fail "git tag returns empty" \
  "No matching 'v*' tags" \
  "v0.2.0" "refs/tags/v0.2.0" "" "" "1"

run_fail "git tag command error" \
  "Could not list git tags" \
  "v0.2.0" "refs/tags/v0.2.0" "" "" "1" 1 0 0

run_fail "git rev-parse HEAD returns empty" \
  "Could not resolve HEAD commit" \
  "v0.2.0" "refs/tags/v0.2.0" "v0.2.0" "" "1" 0 0 0 "" 0

run_fail "git rev-parse HEAD command error" \
  "Could not resolve HEAD commit" \
  "v0.2.0" "refs/tags/v0.2.0" "v0.2.0" "" "1" 0 0 0 "" 1

echo "Results: $PASSED passed, $FAILED failed"
if [ "$FAILED" -ne 0 ]; then
  exit 1
fi
