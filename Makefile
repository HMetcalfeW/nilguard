MODULE := github.com/HMetcalfeW/nilguard

BIN_DIR := bin
CLI_BIN := $(BIN_DIR)/nilguard
VET_BIN := $(BIN_DIR)/nilguard-vet
CUSTOM_GCL_BIN := $(BIN_DIR)/custom-gcl
GOLANGCI_LINT_VERSION ?= v2.15.0

.PHONY: all build cli vettool test custom-gcl lint tidy ci clean tools

all: build

build: cli vettool

cli:
	go build -o $(CLI_BIN) ./cmd/nilguard

vettool:
	go build -o $(VET_BIN) ./cmd/nilguard-vet

test:
	go test -race -timeout 25m ./... -v

custom-gcl:
	@BIN_DIR="$(BIN_DIR)" CUSTOM_GCL_BIN="$(CUSTOM_GCL_BIN)" bash ./scripts/build-custom-gcl.sh

$(CUSTOM_GCL_BIN): custom-gcl
	@:

# golangci-lint v2 custom binary with nilguard module plugin via .custom-gcl.yml.
lint: custom-gcl
	@if [ -L "./$(BIN_DIR)/custom-gcl" ] || [ ! -f "./$(BIN_DIR)/custom-gcl" ] || [ ! -s "./$(BIN_DIR)/custom-gcl" ] || [ ! -x "./$(BIN_DIR)/custom-gcl" ]; then \
		echo "error: ./$(BIN_DIR)/custom-gcl is missing, a symlink, empty, or not executable" >&2; \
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
