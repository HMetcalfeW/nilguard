#!/usr/bin/env bash
set -euo pipefail

if [ "${CUSTOM_GCL_BIN+set}" = "set" ]; then
  BIN_PATH="$CUSTOM_GCL_BIN"
else
  BIN_PATH="${BIN_DIR:-bin}/custom-gcl"
fi

if [ -z "$BIN_PATH" ]; then
  echo "error: CUSTOM_GCL_BIN must not be empty" >&2
  exit 1
fi

case "$BIN_PATH" in
  */)
    echo "error: ${BIN_PATH} must be a file path, not a directory" >&2
    exit 1
    ;;
esac

if [ ! -L "$BIN_PATH" ] && [ -d "$BIN_PATH" ]; then
  echo "error: ${BIN_PATH} is a directory" >&2
  exit 1
fi

BIN_DIR="$(dirname "$BIN_PATH")"
BIN_NAME="$(basename "$BIN_PATH")"
BIN_DIR_PREFIX="${BIN_DIR%/}"
STAMP_PATH="${BIN_DIR_PREFIX}/.${BIN_NAME}.stamp"
CACHE_ROOT="${BIN_DIR_PREFIX}/.${BIN_NAME}.cache"
SCRIPT_PATH="${BASH_SOURCE[0]}"

if [ ! -L "$STAMP_PATH" ] && [ -d "$STAMP_PATH" ]; then
  echo "error: ${STAMP_PATH} is a directory" >&2
  exit 1
fi

for req in Makefile .custom-gcl.yml go.mod go.sum; do
  if [ ! -f "$req" ]; then
    echo "error: required file missing: ${req}" >&2
    exit 1
  fi
done

if command -v sha256sum >/dev/null 2>&1; then
  hash_stdin() {
    local out digest
    out="$(sha256sum)" || return 1
    digest="${out%% *}"
    [[ "$digest" =~ ^[0-9a-f]{64}$ ]] || return 1
    printf '%s' "$digest"
  }
elif command -v shasum >/dev/null 2>&1; then
  hash_stdin() {
    local out digest
    out="$(shasum -a 256)" || return 1
    digest="${out%% *}"
    [[ "$digest" =~ ^[0-9a-f]{64}$ ]] || return 1
    printf '%s' "$digest"
  }
else
  echo "error: neither sha256sum nor shasum found in PATH" >&2
  exit 1
fi

hash_file() {
  hash_stdin < "$1" || return 1
}

STAMP_TMP=""
BUILD_TMP=""

cleanup() {
  if [ -n "$STAMP_TMP" ]; then
    rm -rf "$STAMP_TMP"
    STAMP_TMP=""
  fi
  if [ -n "$BUILD_TMP" ]; then
    rm -rf "$BUILD_TMP"
    BUILD_TMP=""
  fi
}

trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

emit_stamp_inputs() {
  local list_file="$1"
  local bin_dir_clean
  bin_dir_clean="${BIN_DIR#./}"
  bin_dir_clean="${bin_dir_clean%/}"
  if [ "${bin_dir_clean#"$PWD"/}" != "$bin_dir_clean" ]; then
    bin_dir_clean="${bin_dir_clean#"$PWD"/}"
  fi

  printf 'custom-gcl-stamp-v1\0' || return 1

  local go_ver
  if command -v go >/dev/null 2>&1; then
    go_ver="$(go version)" || return 1
    printf 'go-version\0%s\0' "$go_ver" || return 1
  fi

  local f file_hash
  file_hash="$(hash_file "$SCRIPT_PATH")" || return 1
  printf '%s\0%s\0' "$file_hash" "scripts/build-custom-gcl.sh" || return 1

  for f in Makefile .custom-gcl.yml go.mod go.sum; do
    file_hash="$(hash_file "$f")" || return 1
    printf '%s\0%s\0' "$file_hash" "$f" || return 1
  done

  local -a find_args
  find_args=( . "(" -path ./bin -o -path ./dist -o -path ./.git -o -path "*/testdata" )
  if [ "$bin_dir_clean" = "." ]; then
    find_args+=( -o -path "./.${BIN_NAME}.*" )
  elif [ -n "$bin_dir_clean" ] && [ "${bin_dir_clean#/}" = "$bin_dir_clean" ]; then
    find_args+=( -o -path "./${bin_dir_clean}/.${BIN_NAME}.*" )
  fi
  find_args+=( ")" -prune -o "(" -type f -o -type l ")" -name "*.go" "!" -name "*_test.go" -print0 )

  find "${find_args[@]}" > "${list_file}.raw" || return 1
  LC_ALL=C sort -z < "${list_file}.raw" > "$list_file" || return 1

  while IFS= read -r -d '' f; do
    if [ -f "$f" ]; then
      file_hash="$(hash_file "$f")" || return 1
      printf '%s\0%s\0' "$file_hash" "$f" || return 1
    fi
  done < "$list_file"
}

tmp_root="${TMPDIR:-/tmp}"
tmp_root="${tmp_root%/}"
STAMP_TMP="$(mktemp -d "${tmp_root}/custom-gcl-stamp.XXXXXX")"
if ! emit_stamp_inputs "${STAMP_TMP}/files" > "${STAMP_TMP}/inputs"; then
  echo "error: failed to compute custom-gcl stamp" >&2
  exit 1
fi
if ! stamp="$(hash_file "${STAMP_TMP}/inputs")" || [[ ! "$stamp" =~ ^[0-9a-f]{64}$ ]]; then
  echo "error: failed to compute custom-gcl stamp" >&2
  exit 1
fi
rm -rf "$STAMP_TMP"
STAMP_TMP=""

if [ ! -L "$BIN_PATH" ] && [ -f "$BIN_PATH" ] && [ -s "$BIN_PATH" ] && [ -x "$BIN_PATH" ] &&
   [ ! -L "$STAMP_PATH" ] && [ -f "$STAMP_PATH" ]; then
  current_stamp="$(< "$STAMP_PATH")"
  if ! current_bin_hash="$(hash_file "$BIN_PATH")" || [[ ! "$current_bin_hash" =~ ^[0-9a-f]{64}$ ]]; then
    echo "error: failed to hash existing ${BIN_PATH}" >&2
    exit 1
  fi
  if [ "$current_stamp" = "${stamp} ${current_bin_hash}" ]; then
    exit 0
  fi
fi

if ! command -v golangci-lint >/dev/null 2>&1; then
  echo "error: golangci-lint not found in PATH; install with 'make tools'" >&2
  exit 1
fi

mkdir -p "$BIN_DIR"
BUILD_TMP="$(mktemp -d "${BIN_DIR_PREFIX}/.${BIN_NAME}.XXXXXX")"

golangci-lint custom --destination "$BUILD_TMP"

built_bin="${BUILD_TMP}/custom-gcl"
if [ -L "$built_bin" ] || [ ! -f "$built_bin" ] || [ ! -s "$built_bin" ] || [ ! -x "$built_bin" ]; then
  echo "error: golangci-lint custom did not produce a valid executable at ${built_bin}" >&2
  exit 1
fi

if ! built_bin_hash="$(hash_file "$built_bin")" || [[ ! "$built_bin_hash" =~ ^[0-9a-f]{64}$ ]]; then
  echo "error: failed to hash built custom-gcl binary at ${built_bin}" >&2
  exit 1
fi

printf '%s %s\n' "$stamp" "$built_bin_hash" > "${BUILD_TMP}/.${BIN_NAME}.stamp"

# Invalidate any prior stamp and only the previously generated cache entry
# before replacing the binary so an interrupted install cannot leave the new
# binary paired with an old stamp and unrelated files are never removed.
prev_input_stamp=""
if [ ! -L "$STAMP_PATH" ] && [ -f "$STAMP_PATH" ]; then
  IFS=' ' read -r prev_input_stamp _ < "$STAMP_PATH" || true
fi
if [ -L "$STAMP_PATH" ] || [ -f "$STAMP_PATH" ]; then
  rm -f "$STAMP_PATH"
fi
if [[ "$prev_input_stamp" =~ ^[0-9a-f]{64}$ ]] && [ "$prev_input_stamp" != "$stamp" ] &&
   [ ! -L "$CACHE_ROOT" ] && [ -d "$CACHE_ROOT" ]; then
  prev_cache_entry="${CACHE_ROOT}/${prev_input_stamp}"
  if [ ! -L "$prev_cache_entry" ] && [ -d "$prev_cache_entry" ]; then
    rm -rf "$prev_cache_entry"
  fi
fi
if [ -L "$BIN_PATH" ]; then
  rm -f "$BIN_PATH"
fi
mv -f "$built_bin" "$BIN_PATH"
mv -f "${BUILD_TMP}/.${BIN_NAME}.stamp" "$STAMP_PATH"
