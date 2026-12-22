MODULE := github.com/HMetcalfeW/nilguard

BIN_DIR := bin
CLI_BIN := $(BIN_DIR)/nilguard
VET_BIN := $(BIN_DIR)/nilguard-vet
PLUGIN  := $(BIN_DIR)/nilguard.so

.PHONY: all build cli vettool plugin test lint tidy ci clean tools

all: build

build: cli vettool

cli:
	go build -o $(CLI_BIN) ./cmd/nilguard

vettool:
	go build -o $(VET_BIN) ./cmd/nilguard-vet

plugin:
	GOFLAGS=-buildmode=plugin go build -o $(PLUGIN) ./plugin

test:
	go test ./... -v

lint:
	golangci-lint run
	staticcheck ./...

tools:
	go install github.com/golangci/golangci-lint/cmd/golangci-lint@latest
	go install honnef.co/go/tools/cmd/staticcheck@latest

tidy:
	go mod tidy

ci: tidy build test lint

clean:
	rm -rf $(BIN_DIR)
