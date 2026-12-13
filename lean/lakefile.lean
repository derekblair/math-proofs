import Lake
open Lake DSL

package mathproofs where
  version := v!"0.1.0"
  fixedToolchain := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib Mathproofs where

lean_lib Mathproofs.NumberTheory where

lean_lib Mathproofs.Combinatorics where

lean_lib Mathproofs.Topology where

lean_lib Mathproofs.Dynamics where

lean_lib Mathproofs.MatrixExponent where

lean_lib ComparatorChallenges where
  globs := #[.submodules `ComparatorChallenges]

-- Post-scope Seam B / Seam C libraries preserved without invented remapping (PR #45, D1; see ../history.md)
lean_lib MathProofs where
  globs := #[.submodules `MathProofs]

lean_lib SeamC where
  globs := #[.submodules `SeamC]

@[default_target]
lean_exe mathproofs where
  root := `Main
