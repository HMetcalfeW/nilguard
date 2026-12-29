// Command nilguard runs the analyzer as a singlechecker CLI.
package main

import (
	"github.com/HMetcalfeW/nilguard"
	"golang.org/x/tools/go/analysis/singlechecker"
)

func main() {
	singlechecker.Main(nilguard.Analyzer)
}
