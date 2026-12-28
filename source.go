package leanstep

import "embed"

// Source is what cmd/leanstep puts next to the project it checks.
//
//go:embed go.mod leanstep.go LeanStep.lean Inventory.lean
var Source embed.FS
