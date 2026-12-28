import Lean.Util.CollectAxioms
import MathProofs.HasseJump.SolutionVerdictCost
import MathProofs.HasseJump.SolutionLeast
import MathProofs.HasseJump.BagWidths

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
#print axioms BagTree.singleRoot_iff
#print axioms BagTree.pts_reduceTape
#print axioms BagTree.connected_iff
#print axioms BagTree.cleanRows_iff
#print axioms BagTree.covered_iff
#print axioms BagTree.pts_covered
#print axioms BagTree.scan_write
#print axioms BagTree.scan_size
#print axioms BagTree.pts_scan
#print axioms BagTree.allConnected_iff
#print axioms BagTree.shape_range_iff
#print axioms BagTree.inspect_iff
#print axioms BagTree.inspectWidth_eq
#print axioms BagTree.pts_within
#print axioms pts_bagsBit
#print axioms matchReport_eq
#print axioms verdict_eq
#print axioms verdict_optimal_iff
#print axioms pts_assess
#print axioms reportBit_time
#print axioms solutionBit_time
#print axioms verdict_time
#print axioms Frontier.complete
#print axioms Exact.split
#print axioms Exact.binary_iff
#print axioms Exact.short_iff
#print axioms BagTree.pts_shortBit
#print axioms BagTree.shortBit_size
#print axioms BagTree.treewidth_le_iff
#print axioms BagTree.attained
#print axioms reportBit_attained
#print axioms least_report_width
#print axioms joint_attainment
#print axioms least_pair
#print axioms Frontier.BagTree.enlarge
#print axioms Frontier.BagTree.enlarge_length
#print axioms Frontier.BagTree.enlarge_valid
#print axioms Frontier.BagTree.enlarge_exact
#print axioms Frontier.BagTree.longest
#print axioms Frontier.BagTree.raise_width
#print axioms Frontier.Transfer.Traversal.bagsBit_upper
#print axioms Frontier.Transfer.Traversal.bagsBit_exists
#print axioms Frontier.Transfer.Traversal.report_widths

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

example (M : CostModel) : PTS M fun x : Poset × ℕ × BagTree.Tape =>
    bagsBit x.1 x.2.1 x.2.2 := pts_bagsBit

example (M : CostModel) :
    ∃ (time : Poset × Solution → ℕ) (C E : ℕ),
      M.Runs (fun x : Poset × Solution => verdict x.1 x.2) time ∧
      ∀ x,
        let w := treewidth (HasseAdj x.1.code.rel)
        time x ≤ C * ((w+2)^(73*(w+1)) * (csize x + 1))^E :=
  verdict_time M

example (P : Poset) (s : Solution) :
    (verdict P s).2 = true ↔ reportBit P s.2 = true ∧
      ∃ v ∈ minJumpExts (R := P.code.rel) univ,
        s.1.2 = v.map Fin.val ∧ s.1.1 = jumps (R := P.code.rel) v :=
  verdict_optimal_iff P s

example (P : Poset) (k : ℕ) :
    treewidth (HasseAdj P.code.rel) ≤ k ↔ ∃ w, BagTree.shortBit P k w = true :=
  BagTree.treewidth_le_iff P k

example (P : Poset) :
    ∃ s : Solution, verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 :=
  joint_attainment P

example (P : Poset) (t b : ℕ) :
    (∃ w, reportBit P (t,b,w) = true) ↔ t = guess P.code ∧
      treewidth (HasseAdj P.code.rel) ≤ b ∧ b ≤ P.code.N - 1 ∧ b ≤ 5*(t+1) :=
  report_widths P t b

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

#eval show IO Unit from do
  let empty : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
  unless BagTree.shortBit empty 0 [(true,[])] &&
      !BagTree.inspect empty [] && !BagTree.inspect empty [(true,[]),(true,[])] &&
      !BagTree.inspect empty [(false,[]),(true,[])] &&
      !BagTree.inspect empty [(true,[]),(false,[]),(true,[])] do
    throw (IO.userError "empty order, surplus roots or stack underflow")
  let exactTree : BagTree.Tape :=
    [(true,[0,1]),(true,[0]),(false,[0]),(true,[]),(false,[])]
  unless BagTree.shortBit two 1 exactTree && BagTree.shortBit two 2 exactTree &&
      !BagTree.shortBit two 0 exactTree && !BagTree.inspectWidth two 2 exactTree &&
      !BagTree.shortBit two 1 [(true,[0,1])] && BagTree.inspectWidth two 1 [(true,[0,1])] do
    throw (IO.userError "allowance, exact width and exact record count")
  let gap : BagTree.Tape := [(true,[0]),(true,[]),(false,[]),(true,[]),(false,[0,1])]
  unless !BagTree.inspect two gap && !BagTree.inspect two [(true,[0,1]),(true,[0]),(false,[])] &&
      !BagTree.inspect two [(true,[0]),(true,[1]),(false,[])] &&
      !BagTree.inspect two [(true,[0,1]),(true,[2]),(false,[])] &&
      !BagTree.inspect two [(true,[0,1,0])] && !BagTree.inspect two [(true,[0])] do
    throw (IO.userError "vertical gap, separated children, uncovered edge, index, repeat or absence")
  let tape : BagTree.Tape := [(true,[0,1]),(true,[2]),(false,[2,0])]
  let ref := solution singleComparison
  unless assess singleComparison ((1,[0,2,1]),(0,1,tape)) ref == (true,true) &&
      assess singleComparison ((1,[1,0,2]),(0,1,tape)) ref == (true,true) &&
      assess singleComparison ((2,[0,1,2]),(0,1,tape)) ref == (true,false) &&
      assess singleComparison ((1,[0,2,1]),(10000,1,tape)) ref == (false,false) &&
      assess singleComparison ((1,[0,2,1]),(0,2,tape)) ref == (false,false) do
    throw (IO.userError "tied winners, feasible third list or inconsistent width fields")
  let narrow : BagTree (Fin 3) := .fork [2,0] (.tip [0,1]) (.tip [2])
  let wide := BagTree.write Fin.val (BagTree.enlarge 1 narrow)
  unless BagTree.write Fin.val narrow == tape &&
      wide == [(true,[0,1]),(true,[1,2]),(false,[1,2,0])] &&
      BagTree.inspectWidth singleComparison 2 wide &&
      assess singleComparison ((1,[0,2,1]),(0,2,wide)) ref == (true,true) do
    throw (IO.userError "increasing the measured width preserves the optimal list")
  IO.println "three-bit scans, short width witnesses, paired verdicts and larger bags"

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
  if modules != 171 || declarations == 0 then
    throwError "Expected 171 project modules, found {modules}"
  IO.println s!"modules={modules} declarations={declarations}"
