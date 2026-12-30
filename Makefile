MODULE := github.com/HMetcalfeW/nilguard

BIN_DIR := bin
CLI_BIN := $(BIN_DIR)/nilguard
VET_BIN := $(BIN_DIR)/nilguard-vet

.PHONY: all build cli vettool test lint tidy ci clean tools

all: build

build: cli vettool

cli:
	go build -o $(CLI_BIN) ./cmd/nilguard

vettool:
	go build -o $(VET_BIN) ./cmd/nilguard-vet

test:
	go test -race -timeout 25m ./... -v

# golangci-lint v2 runs staticcheck natively via .golangci.yml.
lint:
	golangci-lint run

tools:
	go install github.com/golangci/golangci-lint/v2/cmd/golangci-lint@latest

tidy:
	go mod tidy

ci: tidy build test lint

clean:
	rm -rf $(BIN_DIR)
