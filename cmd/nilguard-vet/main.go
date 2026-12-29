// Command nilguard-vet builds a vettool-compatible binary.
// Usage:
//
//	go build -o ./bin/nilguard-vet ./cmd/nilguard-vet
//	go vet -vettool=$(pwd)/bin/nilguard-vet ./...
package main

import (
	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis/multichecker"
)

func main() {
	multichecker.Main(nilguard.Analyzer)
}
