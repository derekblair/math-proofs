import Lean.Util.CollectAxioms
import JumpStarReduction

/-! # Additional imports for the joint check

HasseJumpAudit checks the PR #196 library on its own. Here check every
declaration of the companion modules and the ten joint proofs, including
private and generated declarations.
-/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let joint := [`JumpStarOracle, `JumpStarClique, `JumpStarBatch, `JumpStarRecovery,
    `JumpStarGraph, `JumpStarLists, `JumpStarNames, `JumpStarEmit, `JumpStarCost, `JumpStarReduction]
  let mut companion := 0
  let mut proofs := 0
  let mut declarations := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.HasseStarForest).isPrefixOf name || joint.contains name then
      if joint.contains name then
        proofs := proofs + 1
      else
        companion := companion + 1
      for n in data.constNames do
        if (← getConstInfo n) matches .axiomInfo _ then
          throwError "Project axiom {n} in {name}"
        for a in (← collectAxioms n) do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n} in {name}"
      declarations := declarations + data.constNames.size
      IO.println s!"checked {name} {data.constNames.size}"
  if companion != 30 || proofs != joint.length || declarations == 0 then
    throwError "Expected 30 companion modules and 10 joint proofs, found {companion} and {proofs}"
  IO.println s!"companion={companion} joint={proofs} declarations={declarations}"
