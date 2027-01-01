#!/usr/bin/env bash
set -euo pipefail

BIN_DIR="${BIN_DIR:-bin}"
BIN_PATH="${CUSTOM_GCL_BIN:-${BIN_DIR}/custom-gcl}"
STAMP_PATH="${BIN_DIR}/.custom-gcl.stamp"
SCRIPT_PATH="${BASH_SOURCE[0]}"

if [ ! -L "$BIN_PATH" ] && [ -d "$BIN_PATH" ]; then
  echo "error: ${BIN_PATH} is a directory" >&2
  exit 1
fi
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
    local out
    out="$(sha256sum)"
    printf '%s' "${out%% *}"
  }
elif command -v shasum >/dev/null 2>&1; then
  hash_stdin() {
    local out
    out="$(shasum -a 256)"
    printf '%s' "${out%% *}"
  }
else
  echo "error: neither sha256sum nor shasum found in PATH" >&2
  exit 1
fi

hash_file() {
  hash_stdin < "$1"
}

emit_stamp_inputs() {
  local bin_dir_clean
  bin_dir_clean="${BIN_DIR#./}"
  bin_dir_clean="${bin_dir_clean%/}"

  printf 'custom-gcl-stamp-v1\0'

  local go_ver
  if command -v go >/dev/null 2>&1; then
    go_ver="$(go version)"
    printf 'go-version\0%s\0' "$go_ver"
  fi

  local f file_hash
  file_hash="$(hash_file "$SCRIPT_PATH")"
  printf '%s\0%s\0' "$file_hash" "scripts/build-custom-gcl.sh"

  for f in Makefile .custom-gcl.yml go.mod go.sum; do
    file_hash="$(hash_file "$f")"
    printf '%s\0%s\0' "$file_hash" "$f"
  done

  local -a find_args
  find_args=( . "(" -path ./bin -o -path ./dist -o -path ./.git -o -path "*/testdata" )
  if [ -n "$bin_dir_clean" ] && [ "$bin_dir_clean" != "." ] && [ "${bin_dir_clean#/}" = "$bin_dir_clean" ]; then
    find_args+=( -o -path "./${bin_dir_clean}" )
  fi
  find_args+=( ")" -prune -o "(" -type f -o -type l ")" -name "*.go" "!" -name "*_test.go" -print0 )

  find "${find_args[@]}" | LC_ALL=C sort -z | while IFS= read -r -d '' f; do
    if [ -f "$f" ]; then
      file_hash="$(hash_file "$f")"
      printf '%s\0%s\0' "$file_hash" "$f"
    fi
  done
}

stamp="$(emit_stamp_inputs | hash_stdin)"

if [ ! -L "$BIN_PATH" ] && [ -f "$BIN_PATH" ] && [ -s "$BIN_PATH" ] && [ -x "$BIN_PATH" ] &&
   [ ! -L "$STAMP_PATH" ] && [ -f "$STAMP_PATH" ]; then
  current_stamp="$(< "$STAMP_PATH")"
  if [ "$current_stamp" = "$stamp" ]; then
    exit 0
  fi
fi

if ! command -v golangci-lint >/dev/null 2>&1; then
  echo "error: golangci-lint not found in PATH; install with 'make tools'" >&2
  exit 1
fi

mkdir -p "$BIN_DIR"
tmp="$(mktemp -d "${BIN_DIR}/.custom-gcl.XXXXXX")"
trap 'rm -rf "$tmp"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

golangci-lint custom --destination "$tmp"

built_bin="${tmp}/custom-gcl"
if [ -L "$built_bin" ] || [ ! -f "$built_bin" ] || [ ! -s "$built_bin" ] || [ ! -x "$built_bin" ]; then
  echo "error: golangci-lint custom did not produce a valid executable at ${built_bin}" >&2
  exit 1
fi

printf '%s\n' "$stamp" > "${tmp}/.custom-gcl.stamp"

if [ -L "$BIN_PATH" ]; then
  rm -f "$BIN_PATH"
fi
mv -f "$built_bin" "$BIN_PATH"

if [ -L "$STAMP_PATH" ]; then
  rm -f "$STAMP_PATH"
fi
mv -f "${tmp}/.custom-gcl.stamp" "$STAMP_PATH"
