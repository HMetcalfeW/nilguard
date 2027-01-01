MODULE := github.com/HMetcalfeW/nilguard

BIN_DIR := bin
CLI_BIN := $(BIN_DIR)/nilguard
VET_BIN := $(BIN_DIR)/nilguard-vet
CUSTOM_GCL_BIN := $(BIN_DIR)/custom-gcl
GOLANGCI_LINT_VERSION ?= v2.15.0

.PHONY: all build cli vettool test build-custom-gcl lint tidy ci clean tools

all: build

build: cli vettool

cli:
	go build -o $(CLI_BIN) ./cmd/nilguard

vettool:
	go build -o $(VET_BIN) ./cmd/nilguard-vet

test:
	go test -race -timeout 25m ./... -v

build-custom-gcl:
	@CUSTOM_GCL_BIN="$(CUSTOM_GCL_BIN)" bash ./scripts/build-custom-gcl.sh

ifneq ($(CUSTOM_GCL_BIN),build-custom-gcl)
$(CUSTOM_GCL_BIN): build-custom-gcl
	@:
endif

# golangci-lint v2 custom binary with nilguard module plugin via .custom-gcl.yml.
lint: build-custom-gcl
	@set -eu; \
	bin="$(CUSTOM_GCL_BIN)"; \
	case "$$bin" in \
		/*|./*|../*) ;; \
		*) bin="./$$bin" ;; \
	esac; \
	if [ -L "$$bin" ] || [ ! -f "$$bin" ] || [ ! -s "$$bin" ] || [ ! -x "$$bin" ]; then \
		echo "error: $$bin is missing, a symlink, empty, or not executable" >&2; \
		exit 1; \
	fi; \
	"$$bin" config verify; \
	"$$bin" run

tools:
	go install github.com/golangci/golangci-lint/v2/cmd/golangci-lint@$(GOLANGCI_LINT_VERSION)

tidy:
	go mod tidy

ci: tidy build test lint

clean:
	rm -rf $(BIN_DIR)
