MODULE := github.com/HMetcalfeW/nilguard

BIN_DIR := bin
CLI_BIN := $(BIN_DIR)/nilguard
VET_BIN := $(BIN_DIR)/nilguard-vet
CUSTOM_GCL_BIN := $(BIN_DIR)/custom-gcl
GOLANGCI_LINT_VERSION ?= v2.15.0

CUSTOM_GCL_DEPS := $(shell find . -path './$(BIN_DIR)' -prune -o -path './bin' -prune -o -path './dist' -prune -o -path './.git' -prune -o -path '*/testdata' -prune -o -name '*.go' ! -name '*_test.go' -print)

.PHONY: all build cli vettool test lint tidy ci clean tools

all: build

build: cli vettool

cli:
	go build -o $(CLI_BIN) ./cmd/nilguard

vettool:
	go build -o $(VET_BIN) ./cmd/nilguard-vet

test:
	go test -race -timeout 25m ./... -v

$(CUSTOM_GCL_BIN): .custom-gcl.yml go.mod go.sum $(CUSTOM_GCL_DEPS)
	@set -eu; \
	if ! command -v golangci-lint >/dev/null 2>&1; then \
		echo "error: golangci-lint not found in PATH; install with 'make tools'" >&2; \
		exit 1; \
	fi; \
	if [ -d "$@" ]; then \
		echo "error: $@ is a directory" >&2; \
		exit 1; \
	fi; \
	mkdir -p "$(BIN_DIR)"; \
	tmp=$$(mktemp -d "$(BIN_DIR)/.custom-gcl.XXXXXX"); \
	trap 'rm -rf "$$tmp"' EXIT; \
	trap 'exit 130' INT; \
	trap 'exit 143' TERM; \
	golangci-lint custom --destination "$$tmp"; \
	if [ ! -f "$$tmp/custom-gcl" ] || [ ! -s "$$tmp/custom-gcl" ] || [ ! -x "$$tmp/custom-gcl" ]; then \
		echo "error: golangci-lint custom did not produce a valid executable at $$tmp/custom-gcl" >&2; \
		exit 1; \
	fi; \
	if [ -L "$@" ]; then \
		rm -f "$@"; \
	fi; \
	mv -f "$$tmp/custom-gcl" "$@"

# golangci-lint v2 custom binary with nilguard module plugin via .custom-gcl.yml.
lint: $(CUSTOM_GCL_BIN)
	@if [ ! -f "./$(BIN_DIR)/custom-gcl" ] || [ ! -s "./$(BIN_DIR)/custom-gcl" ] || [ ! -x "./$(BIN_DIR)/custom-gcl" ]; then \
		echo "error: ./$(BIN_DIR)/custom-gcl is missing, empty, or not executable" >&2; \
		exit 1; \
	fi
	./$(BIN_DIR)/custom-gcl config verify
	./$(BIN_DIR)/custom-gcl run

tools:
	go install github.com/golangci/golangci-lint/v2/cmd/golangci-lint@$(GOLANGCI_LINT_VERSION)

tidy:
	go mod tidy

ci: tidy build test lint

clean:
	rm -rf $(BIN_DIR)
