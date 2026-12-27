import Lean.Util.CollectAxioms
import JumpStarTruthTable
import JumpStarShared
import JumpStarFormula

/-! # Additional imports for the joint check

HasseJumpAudit checks the PR #196 library on its own. Here check every
declaration of the companion modules and the eighteen joint proofs, including
private and generated declarations.
-/

open Lean

#print axioms JumpStar.shift
#print axioms JumpStar.input
#print axioms JumpStar.call
#print axioms JumpStar.tag
#print axioms JumpStar.response

#eval show CoreM Unit from do
  let env ← getEnv
  let joint := [`JumpStarOracle, `JumpStarClique, `JumpStarBatch, `JumpStarRecovery,
    `JumpStarGraph, `JumpStarLists, `JumpStarNames, `JumpStarEmit, `JumpStarCost, `JumpStarReduction,
    `JumpStarDecision, `JumpStarDivisor, `JumpStarTests, `JumpStarTruthTable, `JumpStarTranscript, `JumpStarShared,
    `JumpStarCounting, `JumpStarFormula]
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
    throwError "Expected 30 companion modules and 18 joint proofs, found {companion} and {proofs}"
  IO.println s!"companion={companion} joint={proofs} declarations={declarations}"

open HasseTreedepth Param JumpStar.Matrix in
example (M : CostModel) (h : FPTComputable M HasseJump.AnchorOrder.fours
    HasseJump.AnchorOrder.countFour) : FPTComputable M JumpStar.Matrix.problem
    JumpStar.Matrix.answer := clique_fpt h

open HasseTreedepth Param JumpStar.Matrix HasseJump.AnchorOrder in
example (M : CostModel) : TTReduction M clique divFour := primeReduction M

open HasseTreedepth Param JumpStar.Matrix HasseJump.AnchorOrder in
example (h : FPT treeModel divFour) : ∀ P, W1 treeModel P → FPT treeModel P :=
  w1_of_divisibility h

open HasseTreedepth Param JumpStar.Matrix in
example (M : CostModel) :
    ∃ u v, M.Runs jobs u ∧ M.Runs readCount v ∧
      PolyIn (fun x => u x + v (x,transcript x) + csize (jobs x)) (fun x => x.2.m+x.1) ∧
      ∀ x, readCount (x,transcript x) = JumpStar.Matrix.answer x :=
  countReduction M

open HasseTreedepth.Param JumpStar.Matrix in
#eval show IO Unit from do
  let g : GraphCode := ⟨0,fun _ _ => false⟩
  unless packet (2,g) == (2,491,5,131,[(0,1,131),(1,5,110),(1,5,111)]) do
    throw (IO.userError "empty matrix with two colours")
  unless pairs 3 == [(0,1),(0,2),(1,2)] &&
      arcs 2 [[true,true],[false,false]] == [(0,1),(1,0)] do
    throw (IO.userError "pair order, loop or asymmetric adjacency")
  IO.println "matrix convention, pair order, source, final carries and threshold"

open HasseTreedepth Param HasseJump.WeightedCNF JumpStar.Matrix in
example (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    Nonempty (JumpReduction M P) := sharp_hard M P hP

open HasseTreedepth Param HasseJump.WeightedCNF JumpStar.Matrix HasseJump.AnchorOrder in
example (h : FPTComputable treeModel fours countFour) :
    ∀ P, SharpW1 treeModel P → FPTComputable treeModel P.base P.value :=
  sharp_of_four h
