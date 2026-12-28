import Lean.Util.CollectAxioms
import JumpStarTruthTable
import JumpStarResidueCost
import JumpStarFormula

/-! # Project imports for the joint check

Check every project declaration used by this joint proof, including
private and generated declarations. The local imports are checked here
even when a different target blocks the full HasseJumpAudit.
-/

open Lean

#print axioms JumpStar.shift
#print axioms JumpStar.input
#print axioms JumpStar.call
#print axioms JumpStar.tag
#print axioms JumpStar.response
#check JumpStar.Formula.parameters
#check JumpStar.Formula.polynomial
#check JumpStar.Formula.correct
#check JumpStar.Matrix.sharp_binary
#print axioms JumpStar.Matrix.sharp_binary
#check HasseJump.WeightedCNF.JumpReduction.binary_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_cost
#check JumpStar.Matrix.sharp_transcript
#print axioms JumpStar.Matrix.sharp_transcript
#check JumpStar.Matrix.primeJobs_val
#check JumpStar.Matrix.pts_primeJobs
#check JumpStar.Matrix.unpack_returned
#check JumpStar.Matrix.readPrimes_eq
#print axioms JumpStar.Matrix.primeJobs_val
#print axioms JumpStar.Matrix.pts_primeJobs
#print axioms JumpStar.Matrix.unpack_returned
#print axioms JumpStar.Matrix.readPrimes_eq
#check JumpStar.Matrix.residueReduction
#check JumpStar.Matrix.sharp_residues
#check JumpStar.Matrix.sharp_of_residues
#print axioms JumpStar.Matrix.residueReduction
#print axioms JumpStar.Matrix.sharp_residues
#print axioms JumpStar.Matrix.sharp_of_residues
#print axioms JumpStar.Formula.parameters
#print axioms JumpStar.Formula.polynomial
#print axioms JumpStar.Formula.correct
#check JumpStar.Matrix.sharp_of_five
#check JumpStar.Matrix.w1_of_five
#print axioms JumpStar.Matrix.sharp_of_five
#print axioms JumpStar.Matrix.w1_of_five

#check JumpStar.Matrix.sharp_binary_run
#print axioms JumpStar.Matrix.sharp_binary_run
#check HasseJump.WeightedCNF.JumpReduction.tagged_time
#check HasseJump.AnchorOrder.Batch.binaryAnswer
#check HasseJump.AnchorOrder.Batch.unpack_answer
#check HasseJump.AnchorOrder.Batch.binaryAnswer_size
#check HasseJump.AnchorOrder.Batch.bits_le
#check HasseJump.AnchorOrder.Batch.mail_size
#check HasseJump.AnchorOrder.Batch.countFour_of_binary
#check HasseJump.WeightedCNF.JumpReduction.binary_run
#check HasseJump.WeightedCNF.JumpReduction.binary_transcript
#check HasseJump.WeightedCNF.JumpReduction.fpt_of_binary
#print axioms HasseJump.WeightedCNF.JumpReduction.tagged_time
#print axioms HasseJump.AnchorOrder.Batch.binaryAnswer
#print axioms HasseJump.AnchorOrder.Batch.unpack_answer
#print axioms HasseJump.AnchorOrder.Batch.binaryAnswer_size
#print axioms HasseJump.AnchorOrder.Batch.bits_le
#print axioms HasseJump.AnchorOrder.Batch.mail_size
#print axioms HasseJump.AnchorOrder.Batch.countFour_of_binary
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_run
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_transcript
#print axioms HasseJump.WeightedCNF.JumpReduction.fpt_of_binary

section BinaryMailAudit
open HasseJump.AnchorOrder HasseTreedepth Param

example (q : Batch.Tagged) : csize ([q,q].map Batch.bits) ≤ 2 * csize [q,q] :=
  Batch.mail_size [q,q]

example (M : CostModel) (h : FPTComputable M fours Batch.binaryAnswer) :
    FPTComputable M fours countFour := Batch.countFour_of_binary h

end BinaryMailAudit


#eval show CoreM Unit from do
  let env ← getEnv
  let joint := [`JumpStarOracle, `JumpStarClique, `JumpStarBatch, `JumpStarRecovery,
    `JumpStarGraph, `JumpStarLists, `JumpStarNames, `JumpStarEmit, `JumpStarCost, `JumpStarReduction,
    `JumpStarDecision, `JumpStarDivisor, `JumpStarTests, `JumpStarTruthTable, `JumpStarTranscript, `JumpStarShared,
    `JumpStarCounting, `JumpStarFormula, `JumpStarResidues, `JumpStarResidueCost]
  let mut companion := 0
  let mut current := 0
  let mut proofs := 0
  let mut declarations := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name.toString.startsWith "JumpStar" && !(joint.contains name) then
      throwError "Unlisted joint module {name}"
    if (`MathProofs).isPrefixOf name || joint.contains name then
      if joint.contains name then
        proofs := proofs + 1
      else if (`MathProofs.HasseStarForest).isPrefixOf name then
        companion := companion + 1
      else
        current := current + 1
      for n in data.constNames do
        if (← getConstInfo n) matches .axiomInfo _ then
          throwError "Project axiom {n} in {name}"
        for a in (← collectAxioms n) do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n} in {name}"
      declarations := declarations + data.constNames.size
      IO.println s!"checked {name} {data.constNames.size}"
  if current != 124 || companion != 30 || proofs != joint.length || declarations == 0 then
    throwError "Expected 124 local, 30 companion and 20 joint modules, found {current}, {companion}, {proofs}"
  IO.println s!"local={current} companion={companion} joint={proofs} declarations={declarations}"

open HasseJump.WeightedCNF in
example {w : ℕ} (hw : 1 ≤ w) (x : Input w) :
    JumpStar.Formula.read (x,(JumpStar.Formula.ask x).map HasseJump.AnchorOrder.Batch.answered) =
      (weighted w).value x := JumpStar.Formula.correct hw x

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
  let names : List JumpStar.Matrix.Key :=
    [(0,0,0,0),(1,1,0,1),(2,1,3,0),(2,2,3,0),(3,1,0,0),(4,1,1,0),(5,1,0,0)]
  unless names.map (JumpStar.Matrix.emit 3 3 5 7 11 13 17 (pairs 3)) ==
      [(0,1,334),(2,5,138),(2,3,258),(3,10,224),(5,7,23),(5,9,115),(8,10,82)] do
    throw (IO.userError "synthetic item arithmetic or carry destination")
  IO.println "matrix convention, pair order, six item families, both carries and threshold"

open HasseTreedepth Param HasseJump.WeightedCNF JumpStar.Matrix in
example (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    Nonempty (JumpReduction M P) := sharp_hard M P hP

open HasseTreedepth Param HasseJump.WeightedCNF JumpStar.Matrix HasseJump.AnchorOrder in
example (h : FPTComputable treeModel fours countFour) :
    ∀ P, SharpW1 treeModel P → FPTComputable treeModel P.base P.value :=
  sharp_of_four h

open HasseTreedepth Param HasseJump.WeightedCNF in
example (h : FPTComputable treeModel HasseJump.Modulator.forests HasseJump.Modulator.countTarget) :
    ∀ P, SharpW1 treeModel P → FPTComputable treeModel P.base P.value :=
  JumpStar.Matrix.sharp_of_five h

open HasseTreedepth Param in
example (h : FPTComputable treeModel HasseJump.Modulator.forests HasseJump.Modulator.countTarget) :
    ∀ P, W1 treeModel P → FPT treeModel P :=
  JumpStar.Matrix.w1_of_five h

open HasseTreedepth Param HasseJump.WeightedCNF JumpStar.Matrix HasseJump.AnchorOrder in
example (h : FPTComputable treeModel divFour.toParameterized residue) :
    ∀ P, SharpW1 treeModel P → FPTComputable treeModel P.base P.value :=
  sharp_of_residues h

open HasseTreedepth Param JumpStar.Matrix HasseJump.AnchorOrder in
example (x : JumpStar.Matrix.Input) :
    readPrimes (x,(primeJobs x).map returned) = JumpStar.Matrix.answer x :=
  readPrimes_eq x
