import Lean.Util.CollectAxioms
import MathProofs.HasseJump.SolutionReview

/-! # Focused audit for the automatic solver and its two numerical reports

Use only the objects from the current library build. This entry point
also works when an unrelated branch of the umbrella fails.
-/

open HasseJump HasseJump.Frontier HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param Finset

#print axioms guess_spec
#print axioms guess_time
#print axioms solve_correct
#print axioms automatic_correct
#print axioms automatic_time
#print axioms minimumJumps_correct
#print axioms jumpResult_correct
#print axioms jumpResult_bound
#print axioms decompose_spec
#print axioms decompose_time
#print axioms BagTree.readFin_iff
#print axioms BagTree.validBit_iff
#print axioms BagTree.checkAt_width
#print axioms firstBit_iff
#print axioms reportBit_iff
#print axioms reportBit_bounds
#print axioms width_of_match
#print axioms witnessBit_iff
#print axioms optimal_witness_iff
#print axioms solution_checked
#print axioms solutionBit_iff
#print axioms solution_spec
#print axioms solutionBit_bounds
#print axioms solutionBit_optimal
#print axioms solutionBit_size
#print axioms solution_bound
#print axioms fpt_solution
#print axioms WitnessRows.inspectList_eq
#print axioms pts_witnessBit
#print axioms review_time
#print axioms firstBit_time
#print axioms optimalBit_time
#print axioms optimalBit_iff

example (P : Poset) :
    let s := solution P
    let w := treewidth (HasseAdj P.code.rel)
    (∃ v ∈ minJumpExts (R := P.code.rel) univ,
      s.1.2 = v.map Fin.val ∧ s.1.1 = jumps (R := P.code.rel) v) ∧
    s.2.1 ≤ w ∧ w ≤ s.2.2.1 ∧ s.2.2.1 ≤ 5*(s.2.1+1) ∧
    s.2.2.2.length ≤ 2*P.code.N+1 ∧ BagTree.width s.2.2.2 = s.2.2.1 ∧
    ∃ T : BagTree (Fin P.code.N), BagTree.readFin P.code.N s.2.2.2 = some T ∧
      BagTree.Valid (HasseAdj P.code.rel) T s.2.2.1 :=
  solution_spec P

example (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs solution time ∧
      ∀ P,
        let w := treewidth (HasseAdj P.code.rel)
        time P ≤ C * ((w+2)^(73*(w+1)) * (P.code.N+1))^E :=
  solution_bound M

example (P : Poset) (q : ℕ × List ℕ) (h : witnessBit P q = true) :
    (solution P).1.1 ≤ q.1 := witnessBit_lower P h

example (P : Poset) (a : BagReport) (h : reportBit P a = true) (e : a.1 = a.2.1) :
    treewidth (HasseAdj P.code.rel) = a.1 := width_of_match P h e

example (M : CostModel) : PTS M fun x : Poset × ℕ × List ℕ => witnessBit x.1 x.2 :=
  pts_witnessBit

example (P : Poset) (q : ℕ × List ℕ) :
    optimalBit P q = true ↔ ∃ v ∈ minJumpExts (R := P.code.rel) univ,
      q.2 = v.map Fin.val ∧ q.1 = jumps (R := P.code.rel) v :=
  optimalBit_iff P q

private def two : Poset :=
  ⟨⟨2, fun i j => decide (i < j)⟩, by
    show IsStrictOrder (Fin 2) (fun i j => decide (i < j) = true)
    simp only [decide_eq_true_eq]
    infer_instance⟩

private def singleComparison : Poset :=
  ⟨⟨3, fun i j => decide (i.val = 0 ∧ j.val = 2)⟩, by
    show IsStrictOrder (Fin 3) (fun i j => decide (i.val = 0 ∧ j.val = 2) = true)
    exact { irrefl := by decide, trans := by decide }⟩

#eval show IO Unit from do
  let empty : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
  unless solution empty == ((0,[]),(0,0,[(true,[])])) && solutionBit empty (solution empty) &&
      solution two == ((0,[0,1]),(0,1,[(true,[0,1])])) && solutionBit two (solution two) do
    throw (IO.userError "paired output on the empty order or the two-chain")
  let fork : BagTree.Tape := [(true,[0]),(true,[1]),(false,[1,0])]
  unless solutionBit two ((0,[0,1]),(0,1,fork)) &&
      !reportBit two (1,1,fork) && !reportBit two (0,2,fork) do
    throw (IO.userError "edge covered at root only, false guess or inflated width")
  unless !witnessBit two (1,[0,1]) && !witnessBit two (1,[1,0]) &&
      !witnessBit two (0,[0]) && !witnessBit two (0,[0,0]) && !witnessBit two (0,[0,2]) do
    throw (IO.userError "incorrect count, inversion, missing, duplicate or unknown vertex")
  unless WitnessRows.inspectList two (0,[0,1]) && optimalBit two (0,[0,1]) &&
      !WitnessRows.inspectList two (1,[1,0]) && !WitnessRows.inspectList two (0,[0,2]) &&
      !WitnessRows.inspectList two (0,[0]) && !WitnessRows.inspectList two (1,[0,0,1]) do
    throw (IO.userError "numerical list checker")
  unless witnessBit singleComparison (2,[0,1,2]) &&
      !optimalBit singleComparison (2,[0,1,2]) &&
      optimalBit singleComparison (1,[0,2,1]) && optimalBit singleComparison (1,[1,0,2]) do
    throw (IO.userError "feasible suboptimal extension or tied optima")
  let gap : BagTree.Tape := [(true,[0]),(true,[]),(false,[]),(true,[]),(false,[0,1])]
  unless !bagsBit two 1 gap && !bagsBit two 0 [(true,[0]),(true,[1]),(false,[])] &&
      !bagsBit two 1 [(true,[0,1]),(true,[2]),(false,[])] &&
      !bagsBit two 2 [(true,[0,1,0])] && !bagsBit two 0 [(true,[0])] &&
      !bagsBit empty 0 [] && !bagsBit empty 0 [(false,[])] &&
      !bagsBit empty 0 [(true,[]),(true,[])] do
    throw (IO.userError "running intersection, edge, index, row, coverage or postorder")
  IO.println "paired reports, alternate bags and malformed witness controls"

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut modules := 0
  let mut declarations := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs).isPrefixOf name then
      modules := modules + 1
      for n in data.constNames do
        if (← getConstInfo n) matches .axiomInfo _ then
          throwError "Project axiom {n} in {name}"
        for a in (← collectAxioms n) do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n} in {name}"
      declarations := declarations + data.constNames.size
      IO.println s!"checked {name} {data.constNames.size}"
  if modules != 154 || declarations == 0 then
    throwError "Expected 154 project modules, found {modules}"
  IO.println s!"modules={modules} declarations={declarations}"
