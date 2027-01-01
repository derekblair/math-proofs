import MathProofs.HasseJump.BagIncidenceCalls
import MathProofs.HasseJump.BagIncidenceIndex
import MathProofs.HasseJump.BagIncidenceMachine
import MathProofs.HasseJump.BagIncidenceValue
import MathProofs.HasseJump.BagIncidenceFill
import MathProofs.HasseJump.BagIncidenceFillStep
import MathProofs.HasseJump.BagIncidenceFillTime
import MathProofs.HasseJump.BagIncidenceTapeRows
import MathProofs.HasseJump.BagIncidenceTape
import MathProofs.HasseJump.BagIncidenceTapeStep
import MathProofs.HasseJump.BagIncidenceTapeSpace
import MathProofs.HasseJump.BagIncidenceTapeResult
import MathProofs.HasseJump.BagIncidenceTapeJoint
import Lean.Util.CollectAxioms
import MathProofs.HasseJump.SolutionVerdictCost
import MathProofs.HasseJump.SolutionLeast
import MathProofs.HasseJump.BagWidths
import MathProofs.HasseJump.BagPowerCost
import MathProofs.HasseJump.BagBankTime
import MathProofs.HasseJump.BagActiveMatching
import MathProofs.HasseJump.BagBlocksGuardCost
import MathProofs.HasseJump.BagSlicesWriter
import MathProofs.HasseJump.BagDistrictFPT
import MathProofs.HasseJump.BagPairsWriter
import MathProofs.HasseJump.BagAtomWriter
import MathProofs.HasseJump.BagAtomLocalCost
import MathProofs.HasseJump.BagBankFPT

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

section TernaryWidthAudit
open HasseJump.Frontier.Transfer.Traversal

#print axioms Frontier.BagTree.CoversRegion.tip
#print axioms Frontier.BagTree.CoversRegion.fork
#print axioms Frontier.BagTree.together
#print axioms Frontier.Exact.insideRows
#print axioms Frontier.Exact.homes
#print axioms Frontier.Exact.induced
#print axioms Frontier.Exact.regionBit
#print axioms Frontier.Exact.regionBit_iff
#print axioms Frontier.Exact.pts_insideRows
#print axioms Frontier.Exact.pts_homes
#print axioms Frontier.Exact.RegionInput
#print axioms Frontier.Exact.pts_induced
#print axioms Frontier.Exact.pts_regionBit
#print axioms Frontier.Exact.cellBit
#print axioms Frontier.Exact.row
#print axioms Frontier.Exact.row_nd
#print axioms Frontier.Exact.row_set
#print axioms Frontier.Exact.row_length
#print axioms Frontier.Exact.key
#print axioms Frontier.Exact.key_mem
#print axioms Frontier.Exact.Witness
#print axioms Frontier.Exact.cellBit_iff
#print axioms Frontier.Exact.Bank
#print axioms Frontier.Exact.pool
#print axioms Frontier.Exact.pick
#print axioms Frontier.Exact.pick_pass
#print axioms Frontier.Exact.nextBank
#print axioms Frontier.Exact.bank
#print axioms Frontier.Exact.bank_length
#print axioms Frontier.Exact.pool_tip
#print axioms Frontier.Exact.pool_fork
#print axioms Frontier.Exact.retain
#print axioms Frontier.Exact.zone_present
#print axioms Frontier.Exact.probe
#print axioms Frontier.Exact.probe_pass
#print axioms Frontier.Exact.probe_iff
#print axioms Frontier.Exact.tapeSpace
#print axioms Frontier.Exact.bankSpace
#print axioms Frontier.Exact.cell_size
#print axioms Frontier.Exact.bank_size
#print axioms Frontier.Exact.bankSpace_poly
#print axioms Frontier.Exact.CellInput
#print axioms Frontier.Exact.pts_cellBit
#print axioms Frontier.Exact.pts_pool
#print axioms Frontier.Exact.pts_pick
#print axioms Frontier.Exact.RoundInput
#print axioms Frontier.Exact.pts_nextBank
#print axioms Frontier.Exact.fails
#print axioms Frontier.Exact.leastWidth
#print axioms Frontier.Exact.minimum
#print axioms Frontier.Exact.fails_iff
#print axioms Frontier.Exact.leastWidth_eq
#print axioms Frontier.Exact.minimum_spec
#print axioms Frontier.Exact.optimal
#print axioms Frontier.Exact.optimal_checked
#print axioms Frontier.Exact.optimal_spec
#print axioms Frontier.Exact.pts_finalBank
#print axioms Frontier.Exact.pts_probe
#print axioms Frontier.Exact.pts_leastWidth
#print axioms Frontier.Exact.pts_minimum_of_power
#print axioms Frontier.Exact.Pad
#print axioms Frontier.Exact.pts_minimum
#print axioms Frontier.Exact.minimum_time
#print axioms Frontier.Exact.thirds
#print axioms Frontier.Exact.thirds_eq
#print axioms Frontier.Exact.enough
#print axioms Frontier.Exact.enough_iff
#print axioms Frontier.Exact.boundedOrder
#print axioms Frontier.Exact.boundedOrder_power
#print axioms Frontier.Exact.improve
#print axioms Frontier.Exact.enabled
#print axioms Frontier.Exact.adaptive
#print axioms Frontier.Exact.adaptive_eq
#print axioms Frontier.Exact.adaptive_spec
#print axioms Frontier.Exact.adaptive_exact
#print axioms Frontier.Exact.pts_thirds
#print axioms Frontier.Exact.pts_improve
#print axioms Frontier.Exact.improve_time
#print axioms Frontier.Exact.optimal_time
#print axioms Frontier.Exact.adaptive_time
#print axioms Frontier.Exact.adaptive_bound
#print axioms Frontier.Exact.fpt_adaptive

example (P : Poset) (k : ℕ) :
    Frontier.BagTree.shortBit P k (Frontier.Exact.probe P k) = true ↔
      treewidth (HasseAdj P.code.rel) ≤ k := Frontier.Exact.probe_iff P k

example (P : Poset) :
    let a := Frontier.Exact.minimum P
    a.1 = treewidth (HasseAdj P.code.rel) ∧ a.2.length = 2*P.code.N+1 ∧
      Frontier.BagTree.width a.2 = a.1 ∧ ∃ T : Frontier.BagTree (Fin P.code.N),
        Frontier.BagTree.readFin P.code.N a.2 = some T ∧
        Frontier.BagTree.Valid (HasseAdj P.code.rel) T a.1 :=
  Frontier.Exact.minimum_spec P

example (M : CostModel) :
    ∃ t, M.Runs Frontier.Exact.minimum t ∧ PolyIn t (fun P => 3^P.code.N + P.code.N) :=
  Frontier.Exact.minimum_time M

example (P : Poset) :
    let s := Frontier.Exact.adaptive P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (decompose P).2.1 :=
  Frontier.Exact.adaptive_spec P

example (P : Poset) (h : 3^P.code.N ≤ (treewidth (HasseAdj P.code.rel)+2)^
    (2*(treewidth (HasseAdj P.code.rel)+1))) :
    Frontier.Exact.enabled P = true ∧ Frontier.Exact.adaptive P = Frontier.Exact.optimal P :=
  Frontier.Exact.adaptive_exact P h

example (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs Frontier.Exact.adaptive time ∧
      ∀ P,
        let w := treewidth (HasseAdj P.code.rel)
        time P ≤ C * ((w+2)^(73*(w+1)) * (P.code.N+1))^E :=
  Frontier.Exact.adaptive_bound M

#eval show IO Unit from do
  let empty : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
  unless Frontier.Exact.minimum empty == (0,[(true,[])]) &&
      Frontier.Exact.fails two 0 && !Frontier.Exact.fails two 1 do
    throw (IO.userError "empty table or failed width allowances")
  let a := Frontier.Exact.adaptive two
  unless (Frontier.Exact.bank two 1 3).length == 9 &&
      a.2.2.1 == 1 && a.2.2.2.length == 5 && verdict two a == (true,true) do
    throw (IO.userError "ternary table, minimum width or jump verdict")
  let w : Frontier.BagTree.Tape := [(true,[0]),(true,[]),(false,[])]
  unless Frontier.Exact.cellBit two 0 ([0],[]) w &&
      !Frontier.Exact.cellBit two 0 ([0],[1]) w &&
      !Frontier.Exact.regionBit two [0,1] [(true,[0]),(true,[1]),(false,[])] &&
      !Frontier.Exact.regionBit two [0] [(true,[0,1])] do
    throw (IO.userError "wrong root, missing induced edge or extra vertex")
  unless Frontier.Exact.enough 39 0 && !Frontier.Exact.enough 40 0 &&
      Frontier.Exact.thirds 81 4 == 1 && Frontier.Exact.thirds 80 4 == 0 do
    throw (IO.userError "cutoff and truncated division")

end TernaryWidthAudit

section PowerCutoffAudit
open HasseJump.Frontier.Transfer.Traversal

#check Frontier.Exact.pts_budget_power
#check Frontier.Exact.Power.gate
#check Frontier.Exact.Power.gate_iff
#check Frontier.Exact.Power.target
#check Frontier.Exact.Power.target_bound
#check Frontier.Exact.Power.output
#check Frontier.Exact.Power.solve
#check Frontier.Exact.Power.active
#check Frontier.Exact.Power.solve_eq
#check Frontier.Exact.Power.solve_one
#check Frontier.Exact.Power.solve_spec
#check Frontier.Exact.Power.floorGuess
#check Frontier.Exact.Power.floor_iff
#check Frontier.Exact.Power.exact_of_width
#check Frontier.Exact.Power.small
#check Frontier.Exact.Power.region
#check Frontier.Exact.Power.region_exact
#check Frontier.Exact.Power.active_region
#check Frontier.Exact.Power.uniform_iff
#check Frontier.Exact.Power.monotone
#check Frontier.Exact.Power.pts_output
#check Frontier.Exact.Power.output_time
#check Frontier.Exact.Power.solve_time
#check Frontier.Exact.Power.fpt_solve
#check Frontier.Exact.Power.exact_family

#print axioms Frontier.Exact.pts_budget_power
#print axioms Frontier.Exact.Power.gate
#print axioms Frontier.Exact.Power.gate_iff
#print axioms Frontier.Exact.Power.target
#print axioms Frontier.Exact.Power.target_bound
#print axioms Frontier.Exact.Power.output
#print axioms Frontier.Exact.Power.solve
#print axioms Frontier.Exact.Power.active
#print axioms Frontier.Exact.Power.solve_eq
#print axioms Frontier.Exact.Power.solve_one
#print axioms Frontier.Exact.Power.solve_spec
#print axioms Frontier.Exact.Power.floorGuess
#print axioms Frontier.Exact.Power.floor_iff
#print axioms Frontier.Exact.Power.exact_of_width
#print axioms Frontier.Exact.Power.small
#print axioms Frontier.Exact.Power.region
#print axioms Frontier.Exact.Power.region_exact
#print axioms Frontier.Exact.Power.active_region
#print axioms Frontier.Exact.Power.uniform_iff
#print axioms Frontier.Exact.Power.monotone
#print axioms Frontier.Exact.Power.pts_output
#print axioms Frontier.Exact.Power.output_time
#print axioms Frontier.Exact.Power.solve_time
#print axioms Frontier.Exact.Power.fpt_solve
#print axioms Frontier.Exact.Power.exact_family

example (P : Poset) (h : P.code.N ≤ 39) :
    Frontier.Exact.adaptive P = Frontier.Exact.optimal P :=
  Frontier.Exact.Power.small P h

example (A : Poset → Prop) :
    (∃ d, ∀ P, A P → Frontier.Exact.Power.active d P = true) ↔
      ∃ c, ∀ P, A P → Frontier.Exact.Power.region c P :=
  Frontier.Exact.Power.uniform_iff A

example (M : CostModel) (d : ℕ) (A : Poset → Prop)
    (h : ∀ P, A P → Frontier.Exact.Power.region d P) :
    FPTComputable M jumpProblem (Frontier.Exact.Power.solve d) ∧
      ∀ P, A P → (Frontier.Exact.Power.solve d P).2.2.1 = treewidth (HasseAdj P.code.rel) :=
  Frontier.Exact.Power.exact_family M d A h

open HasseJump.Frontier.Exact.Power in
#eval show IO Unit from do
  unless gate 0 0 0 && !gate 0 1 0 && gate 1 39 0 && !gate 1 40 0 &&
      gate 2 78 0 && !gate 2 79 0 do
    throw (IO.userError "fixed power or rounded cutoff")
  unless [0,1,5,6,10,11].map floorGuess == [0,0,0,1,1,2] do
    throw (IO.userError "least possible successful guess")

end PowerCutoffAudit

section BankTimeAudit

#check HasseJump.Clique.Verifier.PacketDepth.depth
#check HasseJump.Clique.Verifier.PacketDepth.literalBudget
#check HasseJump.Clique.Verifier.PacketDepth.left
#check HasseJump.Clique.Verifier.PacketDepth.right
#check HasseJump.Clique.Verifier.PacketDepth.depth_le_size
#check HasseJump.Clique.Verifier.PacketDepth.eval_bound
#check HasseJump.Clique.Verifier.PacketDepth.list_depth
#check HasseJump.Clique.Verifier.PacketDepth.machine
#check HasseJump.Frontier.Exact.Power.factor
#check HasseJump.Frontier.Exact.Power.absorb
#check HasseJump.Frontier.Exact.Power.base
#check HasseJump.Frontier.Exact.Power.base_ge
#check HasseJump.Frontier.Exact.Power.region_iff_base
#check HasseJump.Frontier.Exact.Power.finalTable
#check HasseJump.Frontier.Exact.Power.final_length
#check HasseJump.Frontier.Exact.Power.pts_final
#check HasseJump.Frontier.Exact.Power.final_time
#check HasseJump.Frontier.Exact.Power.scale
#check HasseJump.Frontier.Exact.Power.Affordable
#check HasseJump.Frontier.Exact.Power.affordable_of_region
#check HasseJump.Frontier.Exact.Power.region_of_affordable
#check HasseJump.Frontier.Exact.Power.affordable_iff

#print axioms HasseJump.Clique.Verifier.PacketDepth.depth
#print axioms HasseJump.Clique.Verifier.PacketDepth.literalBudget
#print axioms HasseJump.Clique.Verifier.PacketDepth.left
#print axioms HasseJump.Clique.Verifier.PacketDepth.right
#print axioms HasseJump.Clique.Verifier.PacketDepth.depth_le_size
#print axioms HasseJump.Clique.Verifier.PacketDepth.eval_bound
#print axioms HasseJump.Clique.Verifier.PacketDepth.list_depth
#print axioms HasseJump.Clique.Verifier.PacketDepth.machine
#print axioms HasseJump.Frontier.Exact.Power.factor
#print axioms HasseJump.Frontier.Exact.Power.absorb
#print axioms HasseJump.Frontier.Exact.Power.base
#print axioms HasseJump.Frontier.Exact.Power.base_ge
#print axioms HasseJump.Frontier.Exact.Power.region_iff_base
#print axioms HasseJump.Frontier.Exact.Power.finalTable
#print axioms HasseJump.Frontier.Exact.Power.final_length
#print axioms HasseJump.Frontier.Exact.Power.pts_final
#print axioms HasseJump.Frontier.Exact.Power.final_time
#print axioms HasseJump.Frontier.Exact.Power.scale
#print axioms HasseJump.Frontier.Exact.Power.Affordable
#print axioms HasseJump.Frontier.Exact.Power.affordable_of_region
#print axioms HasseJump.Frontier.Exact.Power.region_of_affordable
#print axioms HasseJump.Frontier.Exact.Power.affordable_iff

open HasseJump.Frontier.Exact.Power

section FullBankDepth
example (τ : Poset → ℕ) (run : treeModel.Runs finalTable τ) :
    ∃ a c : ℕ, ∀ P : Poset, 3^P.code.N ≤ csize P + a + c * (τ P + 1) := by
  obtain ⟨a,c,h⟩ := HasseJump.Clique.Verifier.PacketDepth.machine run
  refine ⟨a,c,fun P => ?_⟩
  rw [← final_length P]
  exact (HasseJump.Clique.Verifier.PacketDepth.list_depth (finalTable P)).trans (h P)
end FullBankDepth

section BankSubstitution
example (M : CostModel) (A : Poset → Prop) (f : Poset → Frontier.Exact.Bank)
    (cost : Affordable treeModel A f)
    (wide : ∀ P, A P → 3^P.code.N ≤ (f P).length) :
    Affordable M A finalTable := by
  obtain ⟨d,h⟩ := region_of_affordable cost wide
  exact affordable_of_region M d h
end BankSubstitution

#eval show IO Unit from do
  let empty : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
  unless (finalTable empty).length == 1 && (finalTable two).length == 9 do
    throw (IO.userError "wrong number of ternary cells at the least width")

end BankTimeAudit

#check HasseJump.Frontier.Exact.Power.FPTOn
#check HasseJump.Frontier.Exact.Power.SlicePoly
#check HasseJump.Frontier.Exact.Power.BoundedSlices
#check HasseJump.Frontier.Exact.Power.WidthGates
#check HasseJump.Frontier.Exact.Power.slices_of_fpt
#check HasseJump.Frontier.Exact.Power.gates_of_slices
#check HasseJump.Frontier.Exact.Power.bounded_of_gates
#check HasseJump.Frontier.Exact.Power.fpt_of_bounded
#check HasseJump.Frontier.Exact.Power.fpt_iff_bounded
#check HasseJump.Frontier.Exact.Power.fpt_iff_gates
#check HasseJump.Frontier.Exact.Power.fpt_iff_slices
#check HasseJump.Frontier.Exact.Power.discrete
#check HasseJump.Frontier.Exact.Power.discrete_width
#check HasseJump.Frontier.Exact.Power.no_fpt_writer
#check HasseJump.Frontier.Exact.Power.no_fpt_final
#print axioms HasseJump.Frontier.Exact.Power.FPTOn
#print axioms HasseJump.Frontier.Exact.Power.SlicePoly
#print axioms HasseJump.Frontier.Exact.Power.BoundedSlices
#print axioms HasseJump.Frontier.Exact.Power.WidthGates
#print axioms HasseJump.Frontier.Exact.Power.slices_of_fpt
#print axioms HasseJump.Frontier.Exact.Power.gates_of_slices
#print axioms HasseJump.Frontier.Exact.Power.bounded_of_gates
#print axioms HasseJump.Frontier.Exact.Power.fpt_of_bounded
#print axioms HasseJump.Frontier.Exact.Power.fpt_iff_bounded
#print axioms HasseJump.Frontier.Exact.Power.fpt_iff_gates
#print axioms HasseJump.Frontier.Exact.Power.fpt_iff_slices
#print axioms HasseJump.Frontier.Exact.Power.discrete
#print axioms HasseJump.Frontier.Exact.Power.discrete_width
#print axioms HasseJump.Frontier.Exact.Power.no_fpt_writer
#print axioms HasseJump.Frontier.Exact.Power.no_fpt_final

#check HasseJump.Frontier.Exact.Active.extra
#check HasseJump.Frontier.Exact.Active.expand
#check HasseJump.Frontier.Exact.Active.expand_pass
#check HasseJump.Frontier.Exact.Active.table
#check HasseJump.Frontier.Exact.Active.table_length
#check HasseJump.Frontier.Exact.Active.present
#check HasseJump.Frontier.Exact.Active.core
#check HasseJump.Frontier.Exact.Active.table_size
#check HasseJump.Frontier.Exact.Active.pts_incident
#check HasseJump.Frontier.Exact.Active.pts_vertices
#check HasseJump.Frontier.Exact.Active.pts_isolates
#check HasseJump.Frontier.Exact.Active.pts_extra
#check HasseJump.Frontier.Exact.Active.pts_expand
#check HasseJump.Frontier.Exact.Active.pts_table
#check HasseJump.Frontier.Exact.Active.allowance
#check HasseJump.Frontier.Exact.Active.test
#check HasseJump.Frontier.Exact.Active.test_iff
#check HasseJump.Frontier.Exact.Active.bounded
#check HasseJump.Frontier.Exact.Active.bounded_power
#check HasseJump.Frontier.Exact.Active.report
#check HasseJump.Frontier.Exact.Active.guarded
#check HasseJump.Frontier.Exact.Active.enabledAt
#check HasseJump.Frontier.Exact.Active.guarded_eq
#check HasseJump.Frontier.Exact.Active.guarded_spec
#check HasseJump.Frontier.Exact.Active.fits
#check HasseJump.Frontier.Exact.Active.fits_exact
#check HasseJump.Frontier.Exact.Active.fits_of_enabled
#check HasseJump.Frontier.Exact.Active.extends_old
#check HasseJump.Frontier.Exact.Active.pts_report
#check HasseJump.Frontier.Exact.Active.report_time
#check HasseJump.Frontier.Exact.Active.guarded_time
#check HasseJump.Frontier.Exact.Active.fpt_guarded
#check HasseJump.Frontier.Exact.Active.exact_on
#check HasseJump.Frontier.Exact.Active.OnFamily
#check HasseJump.Frontier.Exact.Active.OnFamily.add
#check HasseJump.Frontier.Exact.Active.OnFamily.poly
#check HasseJump.Frontier.Exact.Active.smallTable
#check HasseJump.Frontier.Exact.Active.small_of_writer
#check HasseJump.Frontier.Exact.Active.writer_of_small
#check HasseJump.Frontier.Exact.Active.writer_iff
#check HasseJump.Frontier.Exact.Active.joint_of_small
#check HasseJump.Frontier.Exact.Active.lift_length
#check HasseJump.Frontier.Exact.Active.matching
#check HasseJump.Frontier.Exact.Active.matching_width
#check HasseJump.Frontier.Exact.Active.matching_length
#check HasseJump.Frontier.Exact.Active.no_matching_writer
#check HasseJump.Frontier.Exact.Active.no_fpt_reduced
#check HasseJump.Frontier.Exact.Active.searchAt
#check HasseJump.Frontier.Exact.Active.reject
#check HasseJump.Frontier.Exact.Active.least
#check HasseJump.Frontier.Exact.Active.bestTape
#check HasseJump.Frontier.Exact.Active.searchAt_iff
#check HasseJump.Frontier.Exact.Active.least_eq
#check HasseJump.Frontier.Exact.Active.bestTape_spec
#check HasseJump.Frontier.Exact.Active.joint
#check HasseJump.Frontier.Exact.Active.joint_spec
#check HasseJump.Frontier.Exact.Active.incident
#check HasseJump.Frontier.Exact.Active.vertices
#check HasseJump.Frontier.Exact.Active.isolates
#check HasseJump.Frontier.Exact.Active.support
#check HasseJump.Frontier.Exact.Active.in_support
#check HasseJump.Frontier.Exact.Active.endpoints
#check HasseJump.Frontier.Exact.Active.vertices_eq
#check HasseJump.Frontier.Exact.Active.isolates_eq
#check HasseJump.Frontier.Exact.Active.vertices_length
#check HasseJump.Frontier.Exact.Active.key_in
#check HasseJump.Frontier.Exact.Active.separate
#check HasseJump.Frontier.Exact.Active.pts_searchAt
#check HasseJump.Frontier.Exact.Active.pts_least
#check HasseJump.Frontier.Exact.Active.pts_bestTape
#check HasseJump.Frontier.Exact.Active.ActivePad
#check HasseJump.Frontier.Exact.Active.pts_padded
#check HasseJump.Frontier.Exact.Active.bestTape_time
#check HasseJump.Frontier.Exact.Active.joint_time
#check HasseJump.Frontier.Exact.Active.reducedTable
#check HasseJump.Frontier.Exact.Active.reduced_length
#check HasseJump.Frontier.Exact.Active.pts_reduced
#check HasseJump.Frontier.Exact.Active.reduced_time
#check HasseJump.Frontier.Exact.Active.affordable_of_fits
#check HasseJump.Frontier.Exact.Active.fits_of_affordable
#check HasseJump.Frontier.Exact.Active.affordable_iff_enabled
#check HasseJump.Frontier.Exact.Active.discrete_length
#check HasseJump.Frontier.Exact.Active.discrete_exact
#print axioms HasseJump.Frontier.Exact.Active.extra
#print axioms HasseJump.Frontier.Exact.Active.expand
#print axioms HasseJump.Frontier.Exact.Active.expand_pass
#print axioms HasseJump.Frontier.Exact.Active.table
#print axioms HasseJump.Frontier.Exact.Active.table_length
#print axioms HasseJump.Frontier.Exact.Active.present
#print axioms HasseJump.Frontier.Exact.Active.core
#print axioms HasseJump.Frontier.Exact.Active.table_size
#print axioms HasseJump.Frontier.Exact.Active.pts_incident
#print axioms HasseJump.Frontier.Exact.Active.pts_vertices
#print axioms HasseJump.Frontier.Exact.Active.pts_isolates
#print axioms HasseJump.Frontier.Exact.Active.pts_extra
#print axioms HasseJump.Frontier.Exact.Active.pts_expand
#print axioms HasseJump.Frontier.Exact.Active.pts_table
#print axioms HasseJump.Frontier.Exact.Active.allowance
#print axioms HasseJump.Frontier.Exact.Active.test
#print axioms HasseJump.Frontier.Exact.Active.test_iff
#print axioms HasseJump.Frontier.Exact.Active.bounded
#print axioms HasseJump.Frontier.Exact.Active.bounded_power
#print axioms HasseJump.Frontier.Exact.Active.report
#print axioms HasseJump.Frontier.Exact.Active.guarded
#print axioms HasseJump.Frontier.Exact.Active.enabledAt
#print axioms HasseJump.Frontier.Exact.Active.guarded_eq
#print axioms HasseJump.Frontier.Exact.Active.guarded_spec
#print axioms HasseJump.Frontier.Exact.Active.fits
#print axioms HasseJump.Frontier.Exact.Active.fits_exact
#print axioms HasseJump.Frontier.Exact.Active.fits_of_enabled
#print axioms HasseJump.Frontier.Exact.Active.extends_old
#print axioms HasseJump.Frontier.Exact.Active.pts_report
#print axioms HasseJump.Frontier.Exact.Active.report_time
#print axioms HasseJump.Frontier.Exact.Active.guarded_time
#print axioms HasseJump.Frontier.Exact.Active.fpt_guarded
#print axioms HasseJump.Frontier.Exact.Active.exact_on
#print axioms HasseJump.Frontier.Exact.Active.OnFamily
#print axioms HasseJump.Frontier.Exact.Active.OnFamily.add
#print axioms HasseJump.Frontier.Exact.Active.OnFamily.poly
#print axioms HasseJump.Frontier.Exact.Active.smallTable
#print axioms HasseJump.Frontier.Exact.Active.small_of_writer
#print axioms HasseJump.Frontier.Exact.Active.writer_of_small
#print axioms HasseJump.Frontier.Exact.Active.writer_iff
#print axioms HasseJump.Frontier.Exact.Active.joint_of_small
#print axioms HasseJump.Frontier.Exact.Active.lift_length
#print axioms HasseJump.Frontier.Exact.Active.matching
#print axioms HasseJump.Frontier.Exact.Active.matching_width
#print axioms HasseJump.Frontier.Exact.Active.matching_length
#print axioms HasseJump.Frontier.Exact.Active.no_matching_writer
#print axioms HasseJump.Frontier.Exact.Active.no_fpt_reduced
#print axioms HasseJump.Frontier.Exact.Active.searchAt
#print axioms HasseJump.Frontier.Exact.Active.reject
#print axioms HasseJump.Frontier.Exact.Active.least
#print axioms HasseJump.Frontier.Exact.Active.bestTape
#print axioms HasseJump.Frontier.Exact.Active.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Active.least_eq
#print axioms HasseJump.Frontier.Exact.Active.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Active.joint
#print axioms HasseJump.Frontier.Exact.Active.joint_spec
#print axioms HasseJump.Frontier.Exact.Active.incident
#print axioms HasseJump.Frontier.Exact.Active.vertices
#print axioms HasseJump.Frontier.Exact.Active.isolates
#print axioms HasseJump.Frontier.Exact.Active.support
#print axioms HasseJump.Frontier.Exact.Active.in_support
#print axioms HasseJump.Frontier.Exact.Active.endpoints
#print axioms HasseJump.Frontier.Exact.Active.vertices_eq
#print axioms HasseJump.Frontier.Exact.Active.isolates_eq
#print axioms HasseJump.Frontier.Exact.Active.vertices_length
#print axioms HasseJump.Frontier.Exact.Active.key_in
#print axioms HasseJump.Frontier.Exact.Active.separate
#print axioms HasseJump.Frontier.Exact.Active.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Active.pts_least
#print axioms HasseJump.Frontier.Exact.Active.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Active.ActivePad
#print axioms HasseJump.Frontier.Exact.Active.pts_padded
#print axioms HasseJump.Frontier.Exact.Active.bestTape_time
#print axioms HasseJump.Frontier.Exact.Active.joint_time
#print axioms HasseJump.Frontier.Exact.Active.reducedTable
#print axioms HasseJump.Frontier.Exact.Active.reduced_length
#print axioms HasseJump.Frontier.Exact.Active.pts_reduced
#print axioms HasseJump.Frontier.Exact.Active.reduced_time
#print axioms HasseJump.Frontier.Exact.Active.affordable_of_fits
#print axioms HasseJump.Frontier.Exact.Active.fits_of_affordable
#print axioms HasseJump.Frontier.Exact.Active.affordable_iff_enabled
#print axioms HasseJump.Frontier.Exact.Active.discrete_length
#print axioms HasseJump.Frontier.Exact.Active.discrete_exact

#check HasseJump.Frontier.Exact.Blocks.pts_reached
#check HasseJump.Frontier.Exact.Blocks.pts_label
#check HasseJump.Frontier.Exact.Blocks.pts_members
#check HasseJump.Frontier.Exact.Blocks.pts_remaining
#check HasseJump.Frontier.Exact.Blocks.pts_largest
#check HasseJump.Frontier.Exact.Blocks.table_length
#check HasseJump.Frontier.Exact.Blocks.table_size
#check HasseJump.Frontier.Exact.Blocks.pts_keys
#check HasseJump.Frontier.Exact.Blocks.pts_table
#check HasseJump.Frontier.Exact.Blocks.finalTable
#check HasseJump.Frontier.Exact.Blocks.final_length
#check HasseJump.Frontier.Exact.Blocks.final_bounds
#check HasseJump.Frontier.Exact.Blocks.final_time
#check HasseJump.Frontier.Exact.Blocks.smallTable
#check HasseJump.Frontier.Exact.Blocks.small_of_writer
#check HasseJump.Frontier.Exact.Blocks.writer_of_small
#check HasseJump.Frontier.Exact.Blocks.writer_iff
#check HasseJump.Frontier.Exact.Blocks.joint_of_small
#check HasseJump.Frontier.Exact.Blocks.members
#check HasseJump.Frontier.Exact.Blocks.remaining
#check HasseJump.Frontier.Exact.Blocks.largest
#check HasseJump.Frontier.Exact.Blocks.keys
#check HasseJump.Frontier.Exact.Blocks.table
#check HasseJump.Frontier.Exact.Blocks.members_eq
#check HasseJump.Frontier.Exact.Blocks.members_length
#check HasseJump.Frontier.Exact.Blocks.le_largest
#check HasseJump.Frontier.Exact.Blocks.largest_le_iff
#check HasseJump.Frontier.Exact.Blocks.suffix_key
#check HasseJump.Frontier.Exact.Blocks.local_key
#check HasseJump.Frontier.Exact.Blocks.keep
#check HasseJump.Frontier.Exact.Blocks.present
#check HasseJump.Frontier.Exact.Blocks.matching_largest
#check HasseJump.Frontier.Exact.Blocks.matching_bound
#check HasseJump.Frontier.Exact.Blocks.matching_small
#check HasseJump.Frontier.Exact.Blocks.matching_writer
#check HasseJump.Frontier.Exact.Blocks.searchAt
#check HasseJump.Frontier.Exact.Blocks.reject
#check HasseJump.Frontier.Exact.Blocks.least
#check HasseJump.Frontier.Exact.Blocks.bestTape
#check HasseJump.Frontier.Exact.Blocks.searchAt_iff
#check HasseJump.Frontier.Exact.Blocks.least_eq
#check HasseJump.Frontier.Exact.Blocks.bestTape_spec
#check HasseJump.Frontier.Exact.Blocks.joint
#check HasseJump.Frontier.Exact.Blocks.joint_spec
#check HasseJump.Frontier.Exact.Blocks.step
#check HasseJump.Frontier.Exact.Blocks.reached
#check HasseJump.Frontier.Exact.Blocks.label
#check HasseJump.Frontier.Exact.Blocks.group
#check HasseJump.Frontier.Exact.Blocks.suffix
#check HasseJump.Frontier.Exact.Blocks.mem_group
#check HasseJump.Frontier.Exact.Blocks.mem_suffix
#check HasseJump.Frontier.Exact.Blocks.reached_iff
#check HasseJump.Frontier.Exact.Blocks.label_mem
#check HasseJump.Frontier.Exact.Blocks.label_lt
#check HasseJump.Frontier.Exact.Blocks.label_edge
#check HasseJump.Frontier.Exact.Blocks.closed_eq
#check HasseJump.Frontier.Exact.Blocks.separate
#check HasseJump.Frontier.Exact.Blocks.entrance
#check HasseJump.Frontier.Exact.Blocks.partition
#check HasseJump.Frontier.Exact.Blocks.suffix_present
#check HasseJump.Frontier.Exact.Blocks.pts_searchAt
#check HasseJump.Frontier.Exact.Blocks.pts_least
#check HasseJump.Frontier.Exact.Blocks.pts_bestTape
#check HasseJump.Frontier.Exact.Blocks.BlockPad
#check HasseJump.Frontier.Exact.Blocks.pts_padded
#check HasseJump.Frontier.Exact.Blocks.bestTape_time
#check HasseJump.Frontier.Exact.Blocks.joint_time

#print axioms HasseJump.Frontier.Exact.Blocks.pts_reached
#print axioms HasseJump.Frontier.Exact.Blocks.pts_label
#print axioms HasseJump.Frontier.Exact.Blocks.pts_members
#print axioms HasseJump.Frontier.Exact.Blocks.pts_remaining
#print axioms HasseJump.Frontier.Exact.Blocks.pts_largest
#print axioms HasseJump.Frontier.Exact.Blocks.table_length
#print axioms HasseJump.Frontier.Exact.Blocks.table_size
#print axioms HasseJump.Frontier.Exact.Blocks.pts_keys
#print axioms HasseJump.Frontier.Exact.Blocks.pts_table
#print axioms HasseJump.Frontier.Exact.Blocks.finalTable
#print axioms HasseJump.Frontier.Exact.Blocks.final_length
#print axioms HasseJump.Frontier.Exact.Blocks.final_bounds
#print axioms HasseJump.Frontier.Exact.Blocks.final_time
#print axioms HasseJump.Frontier.Exact.Blocks.smallTable
#print axioms HasseJump.Frontier.Exact.Blocks.small_of_writer
#print axioms HasseJump.Frontier.Exact.Blocks.writer_of_small
#print axioms HasseJump.Frontier.Exact.Blocks.writer_iff
#print axioms HasseJump.Frontier.Exact.Blocks.joint_of_small
#print axioms HasseJump.Frontier.Exact.Blocks.members
#print axioms HasseJump.Frontier.Exact.Blocks.remaining
#print axioms HasseJump.Frontier.Exact.Blocks.largest
#print axioms HasseJump.Frontier.Exact.Blocks.keys
#print axioms HasseJump.Frontier.Exact.Blocks.table
#print axioms HasseJump.Frontier.Exact.Blocks.members_eq
#print axioms HasseJump.Frontier.Exact.Blocks.members_length
#print axioms HasseJump.Frontier.Exact.Blocks.le_largest
#print axioms HasseJump.Frontier.Exact.Blocks.largest_le_iff
#print axioms HasseJump.Frontier.Exact.Blocks.suffix_key
#print axioms HasseJump.Frontier.Exact.Blocks.local_key
#print axioms HasseJump.Frontier.Exact.Blocks.keep
#print axioms HasseJump.Frontier.Exact.Blocks.present
#print axioms HasseJump.Frontier.Exact.Blocks.matching_largest
#print axioms HasseJump.Frontier.Exact.Blocks.matching_bound
#print axioms HasseJump.Frontier.Exact.Blocks.matching_small
#print axioms HasseJump.Frontier.Exact.Blocks.matching_writer
#print axioms HasseJump.Frontier.Exact.Blocks.searchAt
#print axioms HasseJump.Frontier.Exact.Blocks.reject
#print axioms HasseJump.Frontier.Exact.Blocks.least
#print axioms HasseJump.Frontier.Exact.Blocks.bestTape
#print axioms HasseJump.Frontier.Exact.Blocks.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Blocks.least_eq
#print axioms HasseJump.Frontier.Exact.Blocks.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Blocks.joint
#print axioms HasseJump.Frontier.Exact.Blocks.joint_spec
#print axioms HasseJump.Frontier.Exact.Blocks.step
#print axioms HasseJump.Frontier.Exact.Blocks.reached
#print axioms HasseJump.Frontier.Exact.Blocks.label
#print axioms HasseJump.Frontier.Exact.Blocks.group
#print axioms HasseJump.Frontier.Exact.Blocks.suffix
#print axioms HasseJump.Frontier.Exact.Blocks.mem_group
#print axioms HasseJump.Frontier.Exact.Blocks.mem_suffix
#print axioms HasseJump.Frontier.Exact.Blocks.reached_iff
#print axioms HasseJump.Frontier.Exact.Blocks.label_mem
#print axioms HasseJump.Frontier.Exact.Blocks.label_lt
#print axioms HasseJump.Frontier.Exact.Blocks.label_edge
#print axioms HasseJump.Frontier.Exact.Blocks.closed_eq
#print axioms HasseJump.Frontier.Exact.Blocks.separate
#print axioms HasseJump.Frontier.Exact.Blocks.entrance
#print axioms HasseJump.Frontier.Exact.Blocks.partition
#print axioms HasseJump.Frontier.Exact.Blocks.suffix_present
#print axioms HasseJump.Frontier.Exact.Blocks.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Blocks.pts_least
#print axioms HasseJump.Frontier.Exact.Blocks.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Blocks.BlockPad
#print axioms HasseJump.Frontier.Exact.Blocks.pts_padded
#print axioms HasseJump.Frontier.Exact.Blocks.bestTape_time
#print axioms HasseJump.Frontier.Exact.Blocks.joint_time

#check HasseJump.Frontier.Exact.Blocks.budget
#check HasseJump.Frontier.Exact.Blocks.check
#check HasseJump.Frontier.Exact.Blocks.check_iff
#check HasseJump.Frontier.Exact.Blocks.nine
#check HasseJump.Frontier.Exact.Blocks.bounded
#check HasseJump.Frontier.Exact.Blocks.bounded_power
#check HasseJump.Frontier.Exact.Blocks.report
#check HasseJump.Frontier.Exact.Blocks.guarded
#check HasseJump.Frontier.Exact.Blocks.guarded_eq
#check HasseJump.Frontier.Exact.Blocks.guarded_spec
#check HasseJump.Frontier.Exact.Blocks.preserves_exact
#check HasseJump.Frontier.Exact.Blocks.matching_exact
#check HasseJump.Frontier.Exact.Blocks.pts_report
#check HasseJump.Frontier.Exact.Blocks.report_time
#check HasseJump.Frontier.Exact.Blocks.guarded_time
#check HasseJump.Frontier.Exact.Blocks.fpt_guarded

#print axioms HasseJump.Frontier.Exact.Blocks.budget
#print axioms HasseJump.Frontier.Exact.Blocks.check
#print axioms HasseJump.Frontier.Exact.Blocks.check_iff
#print axioms HasseJump.Frontier.Exact.Blocks.nine
#print axioms HasseJump.Frontier.Exact.Blocks.bounded
#print axioms HasseJump.Frontier.Exact.Blocks.bounded_power
#print axioms HasseJump.Frontier.Exact.Blocks.report
#print axioms HasseJump.Frontier.Exact.Blocks.guarded
#print axioms HasseJump.Frontier.Exact.Blocks.guarded_eq
#print axioms HasseJump.Frontier.Exact.Blocks.guarded_spec
#print axioms HasseJump.Frontier.Exact.Blocks.preserves_exact
#print axioms HasseJump.Frontier.Exact.Blocks.matching_exact
#print axioms HasseJump.Frontier.Exact.Blocks.pts_report
#print axioms HasseJump.Frontier.Exact.Blocks.report_time
#print axioms HasseJump.Frontier.Exact.Blocks.guarded_time
#print axioms HasseJump.Frontier.Exact.Blocks.fpt_guarded

#check HasseJump.Frontier.Exact.Slices.step
#print axioms HasseJump.Frontier.Exact.Slices.step
#check HasseJump.Frontier.Exact.Slices.reached
#print axioms HasseJump.Frontier.Exact.Slices.reached
#check HasseJump.Frontier.Exact.Slices.label
#print axioms HasseJump.Frontier.Exact.Slices.label
#check HasseJump.Frontier.Exact.Slices.names
#print axioms HasseJump.Frontier.Exact.Slices.names
#check HasseJump.Frontier.Exact.Slices.names_mem
#print axioms HasseJump.Frontier.Exact.Slices.names_mem
#check HasseJump.Frontier.Exact.Slices.tag
#print axioms HasseJump.Frontier.Exact.Slices.tag
#check HasseJump.Frontier.Exact.Slices.link
#print axioms HasseJump.Frontier.Exact.Slices.link
#check HasseJump.Frontier.Exact.Slices.reached_iff
#print axioms HasseJump.Frontier.Exact.Slices.reached_iff
#check HasseJump.Frontier.Exact.Slices.tag_mem
#print axioms HasseJump.Frontier.Exact.Slices.tag_mem
#check HasseJump.Frontier.Exact.Slices.tag_lt
#print axioms HasseJump.Frontier.Exact.Slices.tag_lt
#check HasseJump.Frontier.Exact.Slices.tag_link
#print axioms HasseJump.Frontier.Exact.Slices.tag_link
#check HasseJump.Frontier.Exact.Slices.constant_on
#print axioms HasseJump.Frontier.Exact.Slices.constant_on
#check HasseJump.Frontier.Exact.Slices.part
#print axioms HasseJump.Frontier.Exact.Slices.part
#check HasseJump.Frontier.Exact.Slices.mem_part
#print axioms HasseJump.Frontier.Exact.Slices.mem_part
#check HasseJump.Frontier.Exact.Slices.connected
#print axioms HasseJump.Frontier.Exact.Slices.connected
#check HasseJump.Frontier.Exact.Slices.rows
#print axioms HasseJump.Frontier.Exact.Slices.rows
#check HasseJump.Frontier.Exact.Slices.rows_mem
#print axioms HasseJump.Frontier.Exact.Slices.rows_mem
#check HasseJump.Frontier.Exact.Slices.select
#print axioms HasseJump.Frontier.Exact.Slices.select
#check HasseJump.Frontier.Exact.Slices.entries
#print axioms HasseJump.Frontier.Exact.Slices.entries
#check HasseJump.Frontier.Exact.Slices.keys
#print axioms HasseJump.Frontier.Exact.Slices.keys
#check HasseJump.Frontier.Exact.Slices.table
#print axioms HasseJump.Frontier.Exact.Slices.table
#check HasseJump.Frontier.Exact.Slices.Indexed
#print axioms HasseJump.Frontier.Exact.Slices.Indexed
#check HasseJump.Frontier.Exact.Slices.indexed_univ
#print axioms HasseJump.Frontier.Exact.Slices.indexed_univ
#check HasseJump.Frontier.Exact.Slices.indexed_key
#print axioms HasseJump.Frontier.Exact.Slices.indexed_key
#check HasseJump.Frontier.Exact.Slices.Frame
#print axioms HasseJump.Frontier.Exact.Slices.Frame
#check HasseJump.Frontier.Exact.Slices.first_part
#print axioms HasseJump.Frontier.Exact.Slices.first_part
#check HasseJump.Frontier.Exact.Slices.entrance
#print axioms HasseJump.Frontier.Exact.Slices.entrance
#check HasseJump.Frontier.Exact.Slices.present
#print axioms HasseJump.Frontier.Exact.Slices.present
#check HasseJump.Frontier.Exact.Slices.searchAt
#print axioms HasseJump.Frontier.Exact.Slices.searchAt
#check HasseJump.Frontier.Exact.Slices.reject
#print axioms HasseJump.Frontier.Exact.Slices.reject
#check HasseJump.Frontier.Exact.Slices.least
#print axioms HasseJump.Frontier.Exact.Slices.least
#check HasseJump.Frontier.Exact.Slices.bestTape
#print axioms HasseJump.Frontier.Exact.Slices.bestTape
#check HasseJump.Frontier.Exact.Slices.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Slices.searchAt_iff
#check HasseJump.Frontier.Exact.Slices.least_eq
#print axioms HasseJump.Frontier.Exact.Slices.least_eq
#check HasseJump.Frontier.Exact.Slices.enabled_iff
#print axioms HasseJump.Frontier.Exact.Slices.enabled_iff
#check HasseJump.Frontier.Exact.Slices.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Slices.bestTape_spec
#check HasseJump.Frontier.Exact.Slices.joint
#print axioms HasseJump.Frontier.Exact.Slices.joint
#check HasseJump.Frontier.Exact.Slices.joint_spec
#print axioms HasseJump.Frontier.Exact.Slices.joint_spec
#check HasseJump.Frontier.Exact.Slices.rows_length
#print axioms HasseJump.Frontier.Exact.Slices.rows_length
#check HasseJump.Frontier.Exact.Slices.pts_rows
#print axioms HasseJump.Frontier.Exact.Slices.pts_rows
#check HasseJump.Frontier.Exact.Slices.Query
#print axioms HasseJump.Frontier.Exact.Slices.Query
#check HasseJump.Frontier.Exact.Slices.pts_label
#print axioms HasseJump.Frontier.Exact.Slices.pts_label
#check HasseJump.Frontier.Exact.Slices.pts_entries
#print axioms HasseJump.Frontier.Exact.Slices.pts_entries
#check HasseJump.Frontier.Exact.Slices.pts_keys
#print axioms HasseJump.Frontier.Exact.Slices.pts_keys
#check HasseJump.Frontier.Exact.Slices.table_length
#print axioms HasseJump.Frontier.Exact.Slices.table_length
#check HasseJump.Frontier.Exact.Slices.table_size
#print axioms HasseJump.Frontier.Exact.Slices.table_size
#check HasseJump.Frontier.Exact.Slices.pts_table
#print axioms HasseJump.Frontier.Exact.Slices.pts_table
#check HasseJump.Frontier.Exact.Slices.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Slices.pts_searchAt
#check HasseJump.Frontier.Exact.Slices.pts_least
#print axioms HasseJump.Frontier.Exact.Slices.pts_least
#check HasseJump.Frontier.Exact.Slices.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Slices.pts_bestTape
#check HasseJump.Frontier.Exact.Slices.cutoff_time
#print axioms HasseJump.Frontier.Exact.Slices.cutoff_time
#check HasseJump.Frontier.Exact.Slices.report
#print axioms HasseJump.Frontier.Exact.Slices.report
#check HasseJump.Frontier.Exact.Slices.guarded
#print axioms HasseJump.Frontier.Exact.Slices.guarded
#check HasseJump.Frontier.Exact.Slices.guarded_eq
#print axioms HasseJump.Frontier.Exact.Slices.guarded_eq
#check HasseJump.Frontier.Exact.Slices.exact_of_le
#print axioms HasseJump.Frontier.Exact.Slices.exact_of_le
#check HasseJump.Frontier.Exact.Slices.guarded_spec
#print axioms HasseJump.Frontier.Exact.Slices.guarded_spec
#check HasseJump.Frontier.Exact.Slices.preserves_exact
#print axioms HasseJump.Frontier.Exact.Slices.preserves_exact
#check HasseJump.Frontier.Exact.Slices.pts_report
#print axioms HasseJump.Frontier.Exact.Slices.pts_report
#check HasseJump.Frontier.Exact.Slices.report_time
#print axioms HasseJump.Frontier.Exact.Slices.report_time
#check HasseJump.Frontier.Exact.Slices.guarded_time
#print axioms HasseJump.Frontier.Exact.Slices.guarded_time
#check HasseJump.Frontier.Exact.Slices.fpt_guarded
#print axioms HasseJump.Frontier.Exact.Slices.fpt_guarded
#check HasseJump.Frontier.Exact.Slices.ceiling
#print axioms HasseJump.Frontier.Exact.Slices.ceiling
#check HasseJump.Frontier.Exact.Slices.automaticJoint
#print axioms HasseJump.Frontier.Exact.Slices.automaticJoint
#check HasseJump.Frontier.Exact.Slices.automaticJoint_spec
#print axioms HasseJump.Frontier.Exact.Slices.automaticJoint_spec
#check HasseJump.Frontier.Exact.Slices.automaticJoint_time
#print axioms HasseJump.Frontier.Exact.Slices.automaticJoint_time
#check HasseJump.Frontier.Exact.Slices.limit
#print axioms HasseJump.Frontier.Exact.Slices.limit
#check HasseJump.Frontier.Exact.Slices.limit_power
#print axioms HasseJump.Frontier.Exact.Slices.limit_power
#check HasseJump.Frontier.Exact.Slices.adaptive
#print axioms HasseJump.Frontier.Exact.Slices.adaptive
#check HasseJump.Frontier.Exact.Slices.adaptive_spec
#print axioms HasseJump.Frontier.Exact.Slices.adaptive_spec
#check HasseJump.Frontier.Exact.Slices.adaptive_exact
#print axioms HasseJump.Frontier.Exact.Slices.adaptive_exact
#check HasseJump.Frontier.Exact.Slices.adaptive_preserves
#print axioms HasseJump.Frontier.Exact.Slices.adaptive_preserves
#check HasseJump.Frontier.Exact.Slices.adaptiveReport
#print axioms HasseJump.Frontier.Exact.Slices.adaptiveReport
#check HasseJump.Frontier.Exact.Slices.pts_adaptiveReport
#print axioms HasseJump.Frontier.Exact.Slices.pts_adaptiveReport
#check HasseJump.Frontier.Exact.Slices.adaptiveReport_time
#print axioms HasseJump.Frontier.Exact.Slices.adaptiveReport_time
#check HasseJump.Frontier.Exact.Slices.adaptive_time
#print axioms HasseJump.Frontier.Exact.Slices.adaptive_time
#check HasseJump.Frontier.Exact.Slices.fpt_adaptive
#print axioms HasseJump.Frontier.Exact.Slices.fpt_adaptive
#check HasseJump.Frontier.Exact.Slices.finalTable
#print axioms HasseJump.Frontier.Exact.Slices.finalTable
#check HasseJump.Frontier.Exact.Slices.final_wide
#print axioms HasseJump.Frontier.Exact.Slices.final_wide
#check HasseJump.Frontier.Exact.Slices.final_time
#print axioms HasseJump.Frontier.Exact.Slices.final_time
#check HasseJump.Frontier.Exact.Slices.region
#print axioms HasseJump.Frontier.Exact.Slices.region
#check HasseJump.Frontier.Exact.Slices.Covered
#print axioms HasseJump.Frontier.Exact.Slices.Covered
#check HasseJump.Frontier.Exact.Slices.region_exact
#print axioms HasseJump.Frontier.Exact.Slices.region_exact
#check HasseJump.Frontier.Exact.Slices.lower_region
#print axioms HasseJump.Frontier.Exact.Slices.lower_region
#check HasseJump.Frontier.Exact.Slices.upper_region
#print axioms HasseJump.Frontier.Exact.Slices.upper_region
#check HasseJump.Frontier.Exact.Slices.covered_of_writer
#print axioms HasseJump.Frontier.Exact.Slices.covered_of_writer
#check HasseJump.Frontier.Exact.Slices.writer_of_covered
#print axioms HasseJump.Frontier.Exact.Slices.writer_of_covered
#check HasseJump.Frontier.Exact.Slices.writer_iff
#print axioms HasseJump.Frontier.Exact.Slices.writer_iff
#check HasseJump.Frontier.Exact.Slices.exact_of_writer
#print axioms HasseJump.Frontier.Exact.Slices.exact_of_writer

#check HasseJump.Frontier.Exact.Slices.parts
#print axioms HasseJump.Frontier.Exact.Slices.parts
#check HasseJump.Frontier.Exact.Pairs.edge
#print axioms HasseJump.Frontier.Exact.Pairs.edge
#check HasseJump.Frontier.Exact.Pairs.neighbors
#print axioms HasseJump.Frontier.Exact.Pairs.neighbors
#check HasseJump.Frontier.Exact.Pairs.common
#print axioms HasseJump.Frontier.Exact.Pairs.common
#check HasseJump.Frontier.Exact.Pairs.edge_iff
#print axioms HasseJump.Frontier.Exact.Pairs.edge_iff
#check HasseJump.Frontier.Exact.Pairs.mem_common
#print axioms HasseJump.Frontier.Exact.Pairs.mem_common
#check HasseJump.Frontier.Exact.Pairs.count
#print axioms HasseJump.Frontier.Exact.Pairs.count
#check HasseJump.Frontier.Exact.Pairs.count_eq
#print axioms HasseJump.Frontier.Exact.Pairs.count_eq
#check HasseJump.Frontier.Exact.Pairs.omitBit
#print axioms HasseJump.Frontier.Exact.Pairs.omitBit
#check HasseJump.Frontier.Exact.Pairs.Leaf
#print axioms HasseJump.Frontier.Exact.Pairs.Leaf
#check HasseJump.Frontier.Exact.Pairs.leaf_iff
#print axioms HasseJump.Frontier.Exact.Pairs.leaf_iff
#check HasseJump.Frontier.Exact.Pairs.members
#print axioms HasseJump.Frontier.Exact.Pairs.members
#check HasseJump.Frontier.Exact.Pairs.largest
#print axioms HasseJump.Frontier.Exact.Pairs.largest
#check HasseJump.Frontier.Exact.Pairs.core
#print axioms HasseJump.Frontier.Exact.Pairs.core
#check HasseJump.Frontier.Exact.Pairs.mem_core
#print axioms HasseJump.Frontier.Exact.Pairs.mem_core
#check HasseJump.Frontier.Exact.Pairs.members_eq
#print axioms HasseJump.Frontier.Exact.Pairs.members_eq
#check HasseJump.Frontier.Exact.Pairs.members_length
#print axioms HasseJump.Frontier.Exact.Pairs.members_length
#check HasseJump.Frontier.Exact.Pairs.le_largest
#print axioms HasseJump.Frontier.Exact.Pairs.le_largest
#check HasseJump.Frontier.Exact.Pairs.largest_le
#print axioms HasseJump.Frontier.Exact.Pairs.largest_le
#check HasseJump.Frontier.Exact.Pairs.via_common
#print axioms HasseJump.Frontier.Exact.Pairs.via_common
#check HasseJump.Frontier.Exact.Pairs.leaf_small
#print axioms HasseJump.Frontier.Exact.Pairs.leaf_small
#check HasseJump.Frontier.Exact.Pairs.independent
#print axioms HasseJump.Frontier.Exact.Pairs.independent
#check HasseJump.Frontier.Exact.Pairs.move
#print axioms HasseJump.Frontier.Exact.Pairs.move
#check HasseJump.Frontier.Exact.Pairs.keys
#print axioms HasseJump.Frontier.Exact.Pairs.keys
#check HasseJump.Frontier.Exact.Pairs.table
#print axioms HasseJump.Frontier.Exact.Pairs.table
#check HasseJump.Frontier.Exact.Pairs.Located
#print axioms HasseJump.Frontier.Exact.Pairs.Located
#check HasseJump.Frontier.Exact.Pairs.located_univ
#print axioms HasseJump.Frontier.Exact.Pairs.located_univ
#check HasseJump.Frontier.Exact.Pairs.located_key
#print axioms HasseJump.Frontier.Exact.Pairs.located_key
#check HasseJump.Frontier.Exact.Pairs.first_part
#print axioms HasseJump.Frontier.Exact.Pairs.first_part
#check HasseJump.Frontier.Exact.Pairs.locate_left
#print axioms HasseJump.Frontier.Exact.Pairs.locate_left
#check HasseJump.Frontier.Exact.Pairs.present
#print axioms HasseJump.Frontier.Exact.Pairs.present
#check HasseJump.Frontier.Exact.Pairs.searchAt
#print axioms HasseJump.Frontier.Exact.Pairs.searchAt
#check HasseJump.Frontier.Exact.Pairs.reject
#print axioms HasseJump.Frontier.Exact.Pairs.reject
#check HasseJump.Frontier.Exact.Pairs.least
#print axioms HasseJump.Frontier.Exact.Pairs.least
#check HasseJump.Frontier.Exact.Pairs.bestTape
#print axioms HasseJump.Frontier.Exact.Pairs.bestTape
#check HasseJump.Frontier.Exact.Pairs.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Pairs.searchAt_iff
#check HasseJump.Frontier.Exact.Pairs.least_eq
#print axioms HasseJump.Frontier.Exact.Pairs.least_eq
#check HasseJump.Frontier.Exact.Pairs.enabled_iff
#print axioms HasseJump.Frontier.Exact.Pairs.enabled_iff
#check HasseJump.Frontier.Exact.Pairs.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Pairs.bestTape_spec
#check HasseJump.Frontier.Exact.Pairs.joint
#print axioms HasseJump.Frontier.Exact.Pairs.joint
#check HasseJump.Frontier.Exact.Pairs.joint_spec
#print axioms HasseJump.Frontier.Exact.Pairs.joint_spec
#check HasseJump.Frontier.Exact.Pairs.pts_edge
#print axioms HasseJump.Frontier.Exact.Pairs.pts_edge
#check HasseJump.Frontier.Exact.Pairs.pts_neighbors
#print axioms HasseJump.Frontier.Exact.Pairs.pts_neighbors
#check HasseJump.Frontier.Exact.Pairs.pts_count
#print axioms HasseJump.Frontier.Exact.Pairs.pts_count
#check HasseJump.Frontier.Exact.Pairs.pts_omitBit
#print axioms HasseJump.Frontier.Exact.Pairs.pts_omitBit
#check HasseJump.Frontier.Exact.Pairs.pts_members
#print axioms HasseJump.Frontier.Exact.Pairs.pts_members
#check HasseJump.Frontier.Exact.Pairs.pts_largest
#print axioms HasseJump.Frontier.Exact.Pairs.pts_largest
#check HasseJump.Frontier.Exact.Pairs.pts_keys
#print axioms HasseJump.Frontier.Exact.Pairs.pts_keys
#check HasseJump.Frontier.Exact.Pairs.table_length
#print axioms HasseJump.Frontier.Exact.Pairs.table_length
#check HasseJump.Frontier.Exact.Pairs.table_size
#print axioms HasseJump.Frontier.Exact.Pairs.table_size
#check HasseJump.Frontier.Exact.Pairs.pts_table
#print axioms HasseJump.Frontier.Exact.Pairs.pts_table
#check HasseJump.Frontier.Exact.Pairs.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Pairs.pts_searchAt
#check HasseJump.Frontier.Exact.Pairs.pts_least
#print axioms HasseJump.Frontier.Exact.Pairs.pts_least
#check HasseJump.Frontier.Exact.Pairs.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Pairs.pts_bestTape
#check HasseJump.Frontier.Exact.Pairs.cutoff_time
#print axioms HasseJump.Frontier.Exact.Pairs.cutoff_time
#check HasseJump.Frontier.Exact.Pairs.check
#print axioms HasseJump.Frontier.Exact.Pairs.check
#check HasseJump.Frontier.Exact.Pairs.check_iff
#print axioms HasseJump.Frontier.Exact.Pairs.check_iff
#check HasseJump.Frontier.Exact.Pairs.cutoff
#print axioms HasseJump.Frontier.Exact.Pairs.cutoff
#check HasseJump.Frontier.Exact.Pairs.bounded_power
#print axioms HasseJump.Frontier.Exact.Pairs.bounded_power
#check HasseJump.Frontier.Exact.Pairs.report
#print axioms HasseJump.Frontier.Exact.Pairs.report
#check HasseJump.Frontier.Exact.Pairs.guarded
#print axioms HasseJump.Frontier.Exact.Pairs.guarded
#check HasseJump.Frontier.Exact.Pairs.active
#print axioms HasseJump.Frontier.Exact.Pairs.active
#check HasseJump.Frontier.Exact.Pairs.guarded_eq
#print axioms HasseJump.Frontier.Exact.Pairs.guarded_eq
#check HasseJump.Frontier.Exact.Pairs.active_exact
#print axioms HasseJump.Frontier.Exact.Pairs.active_exact
#check HasseJump.Frontier.Exact.Pairs.guarded_spec
#print axioms HasseJump.Frontier.Exact.Pairs.guarded_spec
#check HasseJump.Frontier.Exact.Pairs.preserves_exact
#print axioms HasseJump.Frontier.Exact.Pairs.preserves_exact
#check HasseJump.Frontier.Exact.Pairs.pts_report
#print axioms HasseJump.Frontier.Exact.Pairs.pts_report
#check HasseJump.Frontier.Exact.Pairs.report_time
#print axioms HasseJump.Frontier.Exact.Pairs.report_time
#check HasseJump.Frontier.Exact.Pairs.guarded_time
#print axioms HasseJump.Frontier.Exact.Pairs.guarded_time
#check HasseJump.Frontier.Exact.Pairs.fpt_guarded
#print axioms HasseJump.Frontier.Exact.Pairs.fpt_guarded
#check HasseJump.Frontier.Exact.Pairs.CoversGroup
#print axioms HasseJump.Frontier.Exact.Pairs.CoversGroup
#check HasseJump.Frontier.Exact.Pairs.LocalCovers
#print axioms HasseJump.Frontier.Exact.Pairs.LocalCovers
#check HasseJump.Frontier.Exact.Pairs.coverNumber
#print axioms HasseJump.Frontier.Exact.Pairs.coverNumber
#check HasseJump.Frontier.Exact.Pairs.cover_spec
#print axioms HasseJump.Frontier.Exact.Pairs.cover_spec
#check HasseJump.Frontier.Exact.Pairs.cover_le
#print axioms HasseJump.Frontier.Exact.Pairs.cover_le
#check HasseJump.Frontier.Exact.Pairs.core_bound
#print axioms HasseJump.Frontier.Exact.Pairs.core_bound
#check HasseJump.Frontier.Exact.Pairs.largest_bound
#print axioms HasseJump.Frontier.Exact.Pairs.largest_bound
#check HasseJump.Frontier.Exact.Pairs.cover_le_largest
#print axioms HasseJump.Frontier.Exact.Pairs.cover_le_largest
#check HasseJump.Frontier.Exact.Pairs.width_le_cover
#print axioms HasseJump.Frontier.Exact.Pairs.width_le_cover
#check HasseJump.Frontier.Exact.Pairs.demand
#print axioms HasseJump.Frontier.Exact.Pairs.demand
#check HasseJump.Frontier.Exact.Pairs.Fits
#print axioms HasseJump.Frontier.Exact.Pairs.Fits
#check HasseJump.Frontier.Exact.Pairs.base_bound
#print axioms HasseJump.Frontier.Exact.Pairs.base_bound
#check HasseJump.Frontier.Exact.Pairs.active_of_covers
#print axioms HasseJump.Frontier.Exact.Pairs.active_of_covers
#check HasseJump.Frontier.Exact.Pairs.guarded_exact
#print axioms HasseJump.Frontier.Exact.Pairs.guarded_exact
#check HasseJump.Frontier.Exact.Pairs.power_bound
#print axioms HasseJump.Frontier.Exact.Pairs.power_bound
#check HasseJump.Frontier.Exact.Pairs.active_of_fits
#print axioms HasseJump.Frontier.Exact.Pairs.active_of_fits
#check HasseJump.Frontier.Exact.Pairs.uniform_iff
#print axioms HasseJump.Frontier.Exact.Pairs.uniform_iff
#check HasseJump.Frontier.Exact.Pairs.automaticJoint
#print axioms HasseJump.Frontier.Exact.Pairs.automaticJoint
#check HasseJump.Frontier.Exact.Pairs.automaticJoint_spec
#print axioms HasseJump.Frontier.Exact.Pairs.automaticJoint_spec
#check HasseJump.Frontier.Exact.Pairs.scale
#print axioms HasseJump.Frontier.Exact.Pairs.scale
#check HasseJump.Frontier.Exact.Pairs.with_guess
#print axioms HasseJump.Frontier.Exact.Pairs.with_guess
#check HasseJump.Frontier.Exact.Pairs.automaticJoint_time
#print axioms HasseJump.Frontier.Exact.Pairs.automaticJoint_time
#check HasseJump.Frontier.Exact.Pairs.cover_time
#print axioms HasseJump.Frontier.Exact.Pairs.cover_time
#check HasseJump.Frontier.Exact.Pairs.coverProblem
#print axioms HasseJump.Frontier.Exact.Pairs.coverProblem
#check HasseJump.Frontier.Exact.Pairs.fpt_cover
#print axioms HasseJump.Frontier.Exact.Pairs.fpt_cover
#check HasseJump.Frontier.Exact.Pairs.finalTable
#print axioms HasseJump.Frontier.Exact.Pairs.finalTable
#check HasseJump.Frontier.Exact.Pairs.final_wide
#print axioms HasseJump.Frontier.Exact.Pairs.final_wide
#check HasseJump.Frontier.Exact.Pairs.final_time
#print axioms HasseJump.Frontier.Exact.Pairs.final_time
#check HasseJump.Frontier.Exact.Pairs.fits_of_writer
#print axioms HasseJump.Frontier.Exact.Pairs.fits_of_writer
#check HasseJump.Frontier.Exact.Pairs.writer_of_fits
#print axioms HasseJump.Frontier.Exact.Pairs.writer_of_fits
#check HasseJump.Frontier.Exact.Pairs.writer_iff
#print axioms HasseJump.Frontier.Exact.Pairs.writer_iff
#check HasseJump.Frontier.Exact.Pairs.scale_bound
#print axioms HasseJump.Frontier.Exact.Pairs.scale_bound
#check HasseJump.Frontier.Exact.Pairs.demand_of_output
#print axioms HasseJump.Frontier.Exact.Pairs.demand_of_output
#check HasseJump.Frontier.Exact.Pairs.output_of_demand
#print axioms HasseJump.Frontier.Exact.Pairs.output_of_demand
#check HasseJump.Frontier.Exact.Pairs.fpt_iff
#print axioms HasseJump.Frontier.Exact.Pairs.fpt_iff
#check HasseJump.Frontier.Exact.Pairs.joint_of_demand
#print axioms HasseJump.Frontier.Exact.Pairs.joint_of_demand

#check HasseJump.Frontier.Exact.Atoms.completeBit
#print axioms HasseJump.Frontier.Exact.Atoms.completeBit
#check HasseJump.Frontier.Exact.Atoms.cuts
#print axioms HasseJump.Frontier.Exact.Atoms.cuts
#check HasseJump.Frontier.Exact.Atoms.Together
#print axioms HasseJump.Frontier.Exact.Atoms.Together
#check HasseJump.Frontier.Exact.Atoms.Together.subset
#print axioms HasseJump.Frontier.Exact.Atoms.Together.subset
#check HasseJump.Frontier.Exact.Atoms.cut_edge
#print axioms HasseJump.Frontier.Exact.Atoms.cut_edge
#check HasseJump.Frontier.Exact.Atoms.cut_length
#print axioms HasseJump.Frontier.Exact.Atoms.cut_length
#check HasseJump.Frontier.Exact.Atoms.same_label
#print axioms HasseJump.Frontier.Exact.Atoms.same_label
#check HasseJump.Frontier.Exact.Atoms.Touches
#print axioms HasseJump.Frontier.Exact.Atoms.Touches
#check HasseJump.Frontier.Exact.Atoms.side
#print axioms HasseJump.Frontier.Exact.Atoms.side
#check HasseJump.Frontier.Exact.Atoms.side_connected
#print axioms HasseJump.Frontier.Exact.Atoms.side_connected
#check HasseJump.Frontier.Exact.Atoms.side_touches
#print axioms HasseJump.Frontier.Exact.Atoms.side_touches
#check HasseJump.Frontier.Exact.Atoms.local_contact
#print axioms HasseJump.Frontier.Exact.Atoms.local_contact
#check HasseJump.Frontier.Exact.Atoms.extend_bag
#print axioms HasseJump.Frontier.Exact.Atoms.extend_bag
#check HasseJump.Frontier.Exact.Atoms.bridge
#print axioms HasseJump.Frontier.Exact.Atoms.bridge
#check HasseJump.Frontier.Exact.Atoms.fitsCut
#print axioms HasseJump.Frontier.Exact.Atoms.fitsCut
#check HasseJump.Frontier.Exact.Atoms.fits
#print axioms HasseJump.Frontier.Exact.Atoms.fits
#check HasseJump.Frontier.Exact.Atoms.fits_iff
#print axioms HasseJump.Frontier.Exact.Atoms.fits_iff
#check HasseJump.Frontier.Exact.Atoms.seed
#print axioms HasseJump.Frontier.Exact.Atoms.seed
#check HasseJump.Frontier.Exact.Atoms.members
#print axioms HasseJump.Frontier.Exact.Atoms.members
#check HasseJump.Frontier.Exact.Atoms.core
#print axioms HasseJump.Frontier.Exact.Atoms.core
#check HasseJump.Frontier.Exact.Atoms.largest
#print axioms HasseJump.Frontier.Exact.Atoms.largest
#check HasseJump.Frontier.Exact.Atoms.mem_core
#print axioms HasseJump.Frontier.Exact.Atoms.mem_core
#check HasseJump.Frontier.Exact.Atoms.members_eq
#print axioms HasseJump.Frontier.Exact.Atoms.members_eq
#check HasseJump.Frontier.Exact.Atoms.members_length
#print axioms HasseJump.Frontier.Exact.Atoms.members_length
#check HasseJump.Frontier.Exact.Atoms.together_core
#print axioms HasseJump.Frontier.Exact.Atoms.together_core
#check HasseJump.Frontier.Exact.Atoms.le_largest
#print axioms HasseJump.Frontier.Exact.Atoms.le_largest
#check HasseJump.Frontier.Exact.Atoms.attaining
#print axioms HasseJump.Frontier.Exact.Atoms.attaining
#check HasseJump.Frontier.Exact.Atoms.retained_bound
#print axioms HasseJump.Frontier.Exact.Atoms.retained_bound
#check HasseJump.Frontier.Exact.Atoms.size_iff
#print axioms HasseJump.Frontier.Exact.Atoms.size_iff
#check HasseJump.Frontier.Exact.Atoms.any_length
#print axioms HasseJump.Frontier.Exact.Atoms.any_length
#check HasseJump.Frontier.Exact.Atoms.le_pairs
#print axioms HasseJump.Frontier.Exact.Atoms.le_pairs
#check HasseJump.Frontier.Exact.Atoms.mono
#print axioms HasseJump.Frontier.Exact.Atoms.mono
#check HasseJump.Frontier.Exact.Atoms.Local
#print axioms HasseJump.Frontier.Exact.Atoms.Local
#check HasseJump.Frontier.Exact.Atoms.Local.alphabet
#print axioms HasseJump.Frontier.Exact.Atoms.Local.alphabet
#check HasseJump.Frontier.Exact.Atoms.Local.bound
#print axioms HasseJump.Frontier.Exact.Atoms.Local.bound
#check HasseJump.Frontier.Exact.Atoms.options
#print axioms HasseJump.Frontier.Exact.Atoms.options
#check HasseJump.Frontier.Exact.Atoms.keys
#print axioms HasseJump.Frontier.Exact.Atoms.keys
#check HasseJump.Frontier.Exact.Atoms.table
#print axioms HasseJump.Frontier.Exact.Atoms.table
#check HasseJump.Frontier.Exact.Atoms.Frame
#print axioms HasseJump.Frontier.Exact.Atoms.Frame
#check HasseJump.Frontier.Exact.Atoms.root
#print axioms HasseJump.Frontier.Exact.Atoms.root
#check HasseJump.Frontier.Exact.Atoms.option_mem
#print axioms HasseJump.Frontier.Exact.Atoms.option_mem
#check HasseJump.Frontier.Exact.Atoms.frame_key
#print axioms HasseJump.Frontier.Exact.Atoms.frame_key
#check HasseJump.Frontier.Exact.Atoms.first_part
#print axioms HasseJump.Frontier.Exact.Atoms.first_part
#check HasseJump.Frontier.Exact.Atoms.entrance
#print axioms HasseJump.Frontier.Exact.Atoms.entrance
#check HasseJump.Frontier.Exact.Atoms.present
#print axioms HasseJump.Frontier.Exact.Atoms.present
#check HasseJump.Frontier.Exact.Atoms.searchAt
#print axioms HasseJump.Frontier.Exact.Atoms.searchAt
#check HasseJump.Frontier.Exact.Atoms.reject
#print axioms HasseJump.Frontier.Exact.Atoms.reject
#check HasseJump.Frontier.Exact.Atoms.least
#print axioms HasseJump.Frontier.Exact.Atoms.least
#check HasseJump.Frontier.Exact.Atoms.bestTape
#print axioms HasseJump.Frontier.Exact.Atoms.bestTape
#check HasseJump.Frontier.Exact.Atoms.passes
#print axioms HasseJump.Frontier.Exact.Atoms.passes
#check HasseJump.Frontier.Exact.Atoms.width_le
#print axioms HasseJump.Frontier.Exact.Atoms.width_le
#check HasseJump.Frontier.Exact.Atoms.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Atoms.searchAt_iff
#check HasseJump.Frontier.Exact.Atoms.least_eq
#print axioms HasseJump.Frontier.Exact.Atoms.least_eq
#check HasseJump.Frontier.Exact.Atoms.enabled_iff
#print axioms HasseJump.Frontier.Exact.Atoms.enabled_iff
#check HasseJump.Frontier.Exact.Atoms.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Atoms.bestTape_spec
#check HasseJump.Frontier.Exact.Atoms.joint
#print axioms HasseJump.Frontier.Exact.Atoms.joint
#check HasseJump.Frontier.Exact.Atoms.joint_spec
#print axioms HasseJump.Frontier.Exact.Atoms.joint_spec
#check HasseJump.Frontier.Exact.Atoms.pts_short
#print axioms HasseJump.Frontier.Exact.Atoms.pts_short
#check HasseJump.Frontier.Exact.Atoms.pts_completeBit
#print axioms HasseJump.Frontier.Exact.Atoms.pts_completeBit
#check HasseJump.Frontier.Exact.Atoms.pts_cuts
#print axioms HasseJump.Frontier.Exact.Atoms.pts_cuts
#check HasseJump.Frontier.Exact.Atoms.pts_fitsCut
#print axioms HasseJump.Frontier.Exact.Atoms.pts_fitsCut
#check HasseJump.Frontier.Exact.Atoms.pts_fits
#print axioms HasseJump.Frontier.Exact.Atoms.pts_fits
#check HasseJump.Frontier.Exact.Atoms.pts_members
#print axioms HasseJump.Frontier.Exact.Atoms.pts_members
#check HasseJump.Frontier.Exact.Atoms.pts_largest
#print axioms HasseJump.Frontier.Exact.Atoms.pts_largest
#check HasseJump.Frontier.Exact.Atoms.pts_options
#print axioms HasseJump.Frontier.Exact.Atoms.pts_options
#check HasseJump.Frontier.Exact.Atoms.pts_keys
#print axioms HasseJump.Frontier.Exact.Atoms.pts_keys
#check HasseJump.Frontier.Exact.Atoms.table_length
#print axioms HasseJump.Frontier.Exact.Atoms.table_length
#check HasseJump.Frontier.Exact.Atoms.table_size
#print axioms HasseJump.Frontier.Exact.Atoms.table_size
#check HasseJump.Frontier.Exact.Atoms.pts_table
#print axioms HasseJump.Frontier.Exact.Atoms.pts_table
#check HasseJump.Frontier.Exact.Atoms.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Atoms.pts_searchAt
#check HasseJump.Frontier.Exact.Atoms.pts_least
#print axioms HasseJump.Frontier.Exact.Atoms.pts_least
#check HasseJump.Frontier.Exact.Atoms.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Atoms.pts_bestTape
#check HasseJump.Frontier.Exact.Atoms.cutoff_time
#print axioms HasseJump.Frontier.Exact.Atoms.cutoff_time
#check HasseJump.Frontier.Exact.Atoms.probe
#print axioms HasseJump.Frontier.Exact.Atoms.probe
#check HasseJump.Frontier.Exact.Atoms.scan
#print axioms HasseJump.Frontier.Exact.Atoms.scan
#check HasseJump.Frontier.Exact.Atoms.allowance
#print axioms HasseJump.Frontier.Exact.Atoms.allowance
#check HasseJump.Frontier.Exact.Atoms.population
#print axioms HasseJump.Frontier.Exact.Atoms.population
#check HasseJump.Frontier.Exact.Atoms.demand
#print axioms HasseJump.Frontier.Exact.Atoms.demand
#check HasseJump.Frontier.Exact.Atoms.width_population
#print axioms HasseJump.Frontier.Exact.Atoms.width_population
#check HasseJump.Frontier.Exact.Atoms.allowance_mono
#print axioms HasseJump.Frontier.Exact.Atoms.allowance_mono
#check HasseJump.Frontier.Exact.Atoms.success
#print axioms HasseJump.Frontier.Exact.Atoms.success
#check HasseJump.Frontier.Exact.Atoms.width_size
#print axioms HasseJump.Frontier.Exact.Atoms.width_size
#check HasseJump.Frontier.Exact.Atoms.scan_eq
#print axioms HasseJump.Frontier.Exact.Atoms.scan_eq
#check HasseJump.Frontier.Exact.Atoms.step_time
#print axioms HasseJump.Frontier.Exact.Atoms.step_time
#check HasseJump.Frontier.Exact.Atoms.scale
#print axioms HasseJump.Frontier.Exact.Atoms.scale
#check HasseJump.Frontier.Exact.Atoms.scan_time
#print axioms HasseJump.Frontier.Exact.Atoms.scan_time
#check HasseJump.Frontier.Exact.Atoms.with_scan
#print axioms HasseJump.Frontier.Exact.Atoms.with_scan
#check HasseJump.Frontier.Exact.Atoms.automaticJoint
#print axioms HasseJump.Frontier.Exact.Atoms.automaticJoint
#check HasseJump.Frontier.Exact.Atoms.automaticJoint_spec
#print axioms HasseJump.Frontier.Exact.Atoms.automaticJoint_spec
#check HasseJump.Frontier.Exact.Atoms.width_budget
#print axioms HasseJump.Frontier.Exact.Atoms.width_budget
#check HasseJump.Frontier.Exact.Atoms.automaticJoint_time
#print axioms HasseJump.Frontier.Exact.Atoms.automaticJoint_time
#check HasseJump.Frontier.Exact.Atoms.atom_time
#print axioms HasseJump.Frontier.Exact.Atoms.atom_time
#check HasseJump.Frontier.Exact.Atoms.atomProblem
#print axioms HasseJump.Frontier.Exact.Atoms.atomProblem
#check HasseJump.Frontier.Exact.Atoms.fpt_atom
#print axioms HasseJump.Frontier.Exact.Atoms.fpt_atom
#check HasseJump.Frontier.Exact.Atoms.check
#print axioms HasseJump.Frontier.Exact.Atoms.check
#check HasseJump.Frontier.Exact.Atoms.check_iff
#print axioms HasseJump.Frontier.Exact.Atoms.check_iff
#check HasseJump.Frontier.Exact.Atoms.cutoff
#print axioms HasseJump.Frontier.Exact.Atoms.cutoff
#check HasseJump.Frontier.Exact.Atoms.bounded_power
#print axioms HasseJump.Frontier.Exact.Atoms.bounded_power
#check HasseJump.Frontier.Exact.Atoms.report
#print axioms HasseJump.Frontier.Exact.Atoms.report
#check HasseJump.Frontier.Exact.Atoms.guarded
#print axioms HasseJump.Frontier.Exact.Atoms.guarded
#check HasseJump.Frontier.Exact.Atoms.active
#print axioms HasseJump.Frontier.Exact.Atoms.active
#check HasseJump.Frontier.Exact.Atoms.active_iff
#print axioms HasseJump.Frontier.Exact.Atoms.active_iff
#check HasseJump.Frontier.Exact.Atoms.cutoff_works
#print axioms HasseJump.Frontier.Exact.Atoms.cutoff_works
#check HasseJump.Frontier.Exact.Atoms.guarded_eq
#print axioms HasseJump.Frontier.Exact.Atoms.guarded_eq
#check HasseJump.Frontier.Exact.Atoms.guarded_spec
#print axioms HasseJump.Frontier.Exact.Atoms.guarded_spec
#check HasseJump.Frontier.Exact.Atoms.guarded_exact
#print axioms HasseJump.Frontier.Exact.Atoms.guarded_exact
#check HasseJump.Frontier.Exact.Atoms.pts_report
#print axioms HasseJump.Frontier.Exact.Atoms.pts_report
#check HasseJump.Frontier.Exact.Atoms.report_time
#print axioms HasseJump.Frontier.Exact.Atoms.report_time
#check HasseJump.Frontier.Exact.Atoms.guarded_time
#print axioms HasseJump.Frontier.Exact.Atoms.guarded_time
#check HasseJump.Frontier.Exact.Atoms.fpt_guarded
#print axioms HasseJump.Frontier.Exact.Atoms.fpt_guarded
#check HasseJump.Frontier.Exact.Atoms.Fits
#print axioms HasseJump.Frontier.Exact.Atoms.Fits
#check HasseJump.Frontier.Exact.Atoms.active_of_population
#print axioms HasseJump.Frontier.Exact.Atoms.active_of_population
#check HasseJump.Frontier.Exact.Atoms.active_of_pairs
#print axioms HasseJump.Frontier.Exact.Atoms.active_of_pairs
#check HasseJump.Frontier.Exact.Atoms.exact_range
#print axioms HasseJump.Frontier.Exact.Atoms.exact_range
#check HasseJump.Frontier.Exact.Atoms.active_of_fits
#print axioms HasseJump.Frontier.Exact.Atoms.active_of_fits
#check HasseJump.Frontier.Exact.Atoms.uniform_iff
#print axioms HasseJump.Frontier.Exact.Atoms.uniform_iff
#check HasseJump.Frontier.Exact.Atoms.finalTable
#print axioms HasseJump.Frontier.Exact.Atoms.finalTable
#check HasseJump.Frontier.Exact.Atoms.final_wide
#print axioms HasseJump.Frontier.Exact.Atoms.final_wide
#check HasseJump.Frontier.Exact.Atoms.final_time
#print axioms HasseJump.Frontier.Exact.Atoms.final_time
#check HasseJump.Frontier.Exact.Atoms.fits_of_writer
#print axioms HasseJump.Frontier.Exact.Atoms.fits_of_writer
#check HasseJump.Frontier.Exact.Atoms.writer_of_fits
#print axioms HasseJump.Frontier.Exact.Atoms.writer_of_fits
#check HasseJump.Frontier.Exact.Atoms.writer_iff
#print axioms HasseJump.Frontier.Exact.Atoms.writer_iff
#check HasseJump.Frontier.Exact.Atoms.scale_bound
#print axioms HasseJump.Frontier.Exact.Atoms.scale_bound
#check HasseJump.Frontier.Exact.Atoms.demand_of_output
#print axioms HasseJump.Frontier.Exact.Atoms.demand_of_output
#check HasseJump.Frontier.Exact.Atoms.output_of_demand
#print axioms HasseJump.Frontier.Exact.Atoms.output_of_demand
#check HasseJump.Frontier.Exact.Atoms.fpt_iff
#print axioms HasseJump.Frontier.Exact.Atoms.fpt_iff
#check HasseJump.Frontier.Exact.Atoms.joint_of_demand
#print axioms HasseJump.Frontier.Exact.Atoms.joint_of_demand

section IncidentAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

#check HasseJump.Frontier.Exact.Atoms.Incident.Covers
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Covers
#check HasseJump.Frontier.Exact.Atoms.Incident.Bounded
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Bounded
#check HasseJump.Frontier.Exact.Atoms.Incident.number
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.number
#check HasseJump.Frontier.Exact.Atoms.Incident.spec
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.spec
#check HasseJump.Frontier.Exact.Atoms.Incident.number_le
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.number_le
#check HasseJump.Frontier.Exact.Atoms.Incident.le_order
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.le_order
#check HasseJump.Frontier.Exact.Atoms.Incident.le_component
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.le_component
#check HasseJump.Frontier.Exact.Atoms.Incident.largest_bound
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.largest_bound
#check HasseJump.Frontier.Exact.Atoms.Incident.base_bound
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.base_bound
#check HasseJump.Frontier.Exact.Atoms.Incident.active_of_bound
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.active_of_bound
#check HasseJump.Frontier.Exact.Atoms.Incident.exact_range
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.exact_range
#check HasseJump.Frontier.Exact.Atoms.Incident.cut_card
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.cut_card
#check HasseJump.Frontier.Exact.Atoms.Incident.subcut
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.subcut
#check HasseJump.Frontier.Exact.Atoms.Incident.exits
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.exits
#check HasseJump.Frontier.Exact.Atoms.Incident.reroute
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.reroute
#check HasseJump.Frontier.Exact.Atoms.Incident.number_bound
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.number_bound
#check HasseJump.Frontier.Exact.Atoms.Incident.le_population
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.le_population
#check HasseJump.Frontier.Exact.Atoms.Incident.Survives
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Survives
#check HasseJump.Frontier.Exact.Atoms.Incident.Tight
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Tight
#check HasseJump.Frontier.Exact.Atoms.Incident.Almost
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Almost
#check HasseJump.Frontier.Exact.Atoms.Incident.Ready
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Ready
#check HasseJump.Frontier.Exact.Atoms.Incident.tight_exists
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.tight_exists
#check HasseJump.Frontier.Exact.Atoms.Incident.restrict_tight
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.restrict_tight
#check HasseJump.Frontier.Exact.Atoms.Incident.miss_one
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.miss_one
#check HasseJump.Frontier.Exact.Atoms.Incident.Ready.small
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Ready.small
#check HasseJump.Frontier.Exact.Atoms.Incident.prepare
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.prepare
#check HasseJump.Frontier.Exact.Atoms.Incident.joint_contact
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.joint_contact
#check HasseJump.Frontier.Exact.Atoms.Incident.advance
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.advance
#check HasseJump.Frontier.Exact.Atoms.Incident.Border
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Border
#check HasseJump.Frontier.Exact.Atoms.Incident.divide
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.divide
#check HasseJump.Frontier.Exact.Atoms.Incident.witness
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.witness
#check HasseJump.Frontier.Exact.Atoms.Incident.width_le_number
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.width_le_number
#check HasseJump.Frontier.Exact.Atoms.Incident.cube
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.cube
#check HasseJump.Frontier.Exact.Atoms.Incident.measure
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.measure
#check HasseJump.Frontier.Exact.Atoms.Incident.demand_le
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.demand_le
#check HasseJump.Frontier.Exact.Atoms.Incident.measure_le
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.measure_le
#check HasseJump.Frontier.Exact.Atoms.Incident.Fits
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Fits
#check HasseJump.Frontier.Exact.Atoms.Incident.fits_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.fits_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.uniform_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.uniform_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.writer_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.writer_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.family_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.family_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.fpt_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.fpt_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.cover_time
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.cover_time
#check HasseJump.Frontier.Exact.Atoms.Incident.problem
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.problem
#check HasseJump.Frontier.Exact.Atoms.Incident.fpt
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.fpt

example (P : Poset) :
    treewidth (HasseAdj P.code.rel) ≤ Atoms.Incident.number P ∧
      Atoms.Incident.number P ≤ Pairs.coverNumber P :=
  ⟨Atoms.Incident.width_le_number P,Atoms.Incident.le_component P⟩

example (P : Poset) (h : 2 ≤ treewidth (HasseAdj P.code.rel)) :
    Atoms.Incident.number P ≤ Atoms.population P ∧
      Atoms.demand P ≤ Atoms.Incident.measure P ^ 3 :=
  ⟨Atoms.Incident.le_population P h,Atoms.Incident.demand_le P⟩

example (A : Poset → Prop) :
    Power.Affordable treeModel A Atoms.finalTable ↔ Atoms.Incident.Fits A :=
  Atoms.Incident.writer_iff A

example (M : CostModel) :
    FPTComputable M Atoms.Incident.problem Atoms.automaticJoint := Atoms.Incident.fpt M

end IncidentAudit

section AtomAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

example (P : Poset) :
    treewidth (HasseAdj P.code.rel) ≤ Atoms.population P ∧
      Atoms.population P ≤ Pairs.largest P (treewidth (HasseAdj P.code.rel)) :=
  ⟨Atoms.width_population P,Atoms.le_pairs P _⟩

example (A : Poset → Prop) :
    Power.Affordable treeModel A Atoms.finalTable ↔
      ∃ d, ∀ P, A P → Atoms.active d P = true :=
  (Atoms.writer_iff A).trans (Atoms.uniform_iff A).symm

example (M : CostModel) :
    FPTComputable M Atoms.atomProblem Atoms.automaticJoint := Atoms.fpt_atom M

#eval show IO Unit from do
  unless (Atoms.keys (Power.discrete 0) 0).length == 4 &&
      (Atoms.keys (Power.discrete 1) 0).length == 1024 &&
      (Atoms.options (Power.discrete 2) 0).length == 90 &&
      Atoms.largest (Power.discrete 3) 2 == 0 do
    throw (IO.userError "clique cuts or independently chosen words on isolates")

end AtomAudit

section PairCoverAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

example (P : Poset) (L : ℕ) (h : treewidth (HasseAdj P.code.rel) ≤ L) :
    Pairs.coverNumber P ≤ Pairs.largest P L ∧
      Pairs.largest P L ≤ Pairs.coverNumber P + Pairs.coverNumber P * Pairs.coverNumber P * L :=
  ⟨Pairs.cover_le_largest P L h,Pairs.largest_bound P L⟩

example (P : Poset) (K d : ℕ)
    (h : Pairs.coverNumber P ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    (Pairs.guarded K (d+1) P).2.2.1 = treewidth (HasseAdj P.code.rel) :=
  (Pairs.guarded_exact K d P (.inr h)).1

example (A : Poset → Prop) :
    Power.Affordable treeModel A Pairs.finalTable ↔
      ∃ d, ∀ P, A P → Pairs.active d P = true :=
  (Pairs.writer_iff A).trans (Pairs.uniform_iff A).symm

example (M : CostModel) :
    FPTComputable M Pairs.coverProblem Pairs.automaticJoint :=
  Pairs.fpt_cover M

#eval show IO Unit from do
  unless (Pairs.keys (Power.discrete 0) 0).length == 4 &&
      (Pairs.keys (Power.discrete 1) 0).length == 64 &&
      (Pairs.keys (Power.discrete 2) 0).length == 324 &&
      Pairs.largest (Power.discrete 3) 2 == 0 do
    throw (IO.userError "pair threshold or nominal extra letter on isolates")

end PairCoverAudit

#check HasseJump.Frontier.Exact.District.words
#print axioms HasseJump.Frontier.Exact.District.words
#check HasseJump.Frontier.Exact.District.words_mem
#print axioms HasseJump.Frontier.Exact.District.words_mem
#check HasseJump.Frontier.Exact.District.panel
#print axioms HasseJump.Frontier.Exact.District.panel
#check HasseJump.Frontier.Exact.District.keys
#print axioms HasseJump.Frontier.Exact.District.keys
#check HasseJump.Frontier.Exact.District.table
#print axioms HasseJump.Frontier.Exact.District.table
#check HasseJump.Frontier.Exact.District.Located
#print axioms HasseJump.Frontier.Exact.District.Located
#check HasseJump.Frontier.Exact.District.located_univ
#print axioms HasseJump.Frontier.Exact.District.located_univ
#check HasseJump.Frontier.Exact.District.located_key
#print axioms HasseJump.Frontier.Exact.District.located_key
#check HasseJump.Frontier.Exact.District.first_part
#print axioms HasseJump.Frontier.Exact.District.first_part
#check HasseJump.Frontier.Exact.District.locate_left
#print axioms HasseJump.Frontier.Exact.District.locate_left
#check HasseJump.Frontier.Exact.District.present
#print axioms HasseJump.Frontier.Exact.District.present
#check HasseJump.Frontier.Exact.District.searchAt
#print axioms HasseJump.Frontier.Exact.District.searchAt
#check HasseJump.Frontier.Exact.District.reject
#print axioms HasseJump.Frontier.Exact.District.reject
#check HasseJump.Frontier.Exact.District.least
#print axioms HasseJump.Frontier.Exact.District.least
#check HasseJump.Frontier.Exact.District.bestTape
#print axioms HasseJump.Frontier.Exact.District.bestTape
#check HasseJump.Frontier.Exact.District.searchAt_iff
#print axioms HasseJump.Frontier.Exact.District.searchAt_iff
#check HasseJump.Frontier.Exact.District.least_eq
#print axioms HasseJump.Frontier.Exact.District.least_eq
#check HasseJump.Frontier.Exact.District.enabled_iff
#print axioms HasseJump.Frontier.Exact.District.enabled_iff
#check HasseJump.Frontier.Exact.District.bestTape_spec
#print axioms HasseJump.Frontier.Exact.District.bestTape_spec
#check HasseJump.Frontier.Exact.District.joint
#print axioms HasseJump.Frontier.Exact.District.joint
#check HasseJump.Frontier.Exact.District.joint_spec
#print axioms HasseJump.Frontier.Exact.District.joint_spec
#check HasseJump.Frontier.Exact.District.pts_words
#print axioms HasseJump.Frontier.Exact.District.pts_words
#check HasseJump.Frontier.Exact.District.pts_panel
#print axioms HasseJump.Frontier.Exact.District.pts_panel
#check HasseJump.Frontier.Exact.District.pts_keys
#print axioms HasseJump.Frontier.Exact.District.pts_keys
#check HasseJump.Frontier.Exact.District.table_length
#print axioms HasseJump.Frontier.Exact.District.table_length
#check HasseJump.Frontier.Exact.District.table_size
#print axioms HasseJump.Frontier.Exact.District.table_size
#check HasseJump.Frontier.Exact.District.pts_table
#print axioms HasseJump.Frontier.Exact.District.pts_table
#check HasseJump.Frontier.Exact.District.pts_searchAt
#print axioms HasseJump.Frontier.Exact.District.pts_searchAt
#check HasseJump.Frontier.Exact.District.pts_least
#print axioms HasseJump.Frontier.Exact.District.pts_least
#check HasseJump.Frontier.Exact.District.pts_bestTape
#print axioms HasseJump.Frontier.Exact.District.pts_bestTape
#check HasseJump.Frontier.Exact.District.cutoff_time
#print axioms HasseJump.Frontier.Exact.District.cutoff_time
#check HasseJump.Frontier.Exact.District.automaticJoint
#print axioms HasseJump.Frontier.Exact.District.automaticJoint
#check HasseJump.Frontier.Exact.District.automaticJoint_spec
#print axioms HasseJump.Frontier.Exact.District.automaticJoint_spec
#check HasseJump.Frontier.Exact.District.scale
#print axioms HasseJump.Frontier.Exact.District.scale
#check HasseJump.Frontier.Exact.District.with_guess
#print axioms HasseJump.Frontier.Exact.District.with_guess
#check HasseJump.Frontier.Exact.District.automaticJoint_time
#print axioms HasseJump.Frontier.Exact.District.automaticJoint_time
#check HasseJump.Frontier.Exact.District.shrink
#print axioms HasseJump.Frontier.Exact.District.shrink
#check HasseJump.Frontier.Exact.District.shrink_eq
#print axioms HasseJump.Frontier.Exact.District.shrink_eq
#check HasseJump.Frontier.Exact.District.budget
#print axioms HasseJump.Frontier.Exact.District.budget
#check HasseJump.Frontier.Exact.District.check
#print axioms HasseJump.Frontier.Exact.District.check
#check HasseJump.Frontier.Exact.District.check_iff
#print axioms HasseJump.Frontier.Exact.District.check_iff
#check HasseJump.Frontier.Exact.District.bounded
#print axioms HasseJump.Frontier.Exact.District.bounded
#check HasseJump.Frontier.Exact.District.bounded_power
#print axioms HasseJump.Frontier.Exact.District.bounded_power
#check HasseJump.Frontier.Exact.District.report
#print axioms HasseJump.Frontier.Exact.District.report
#check HasseJump.Frontier.Exact.District.guarded
#print axioms HasseJump.Frontier.Exact.District.guarded
#check HasseJump.Frontier.Exact.District.active
#print axioms HasseJump.Frontier.Exact.District.active
#check HasseJump.Frontier.Exact.District.guarded_eq
#print axioms HasseJump.Frontier.Exact.District.guarded_eq
#check HasseJump.Frontier.Exact.District.guarded_spec
#print axioms HasseJump.Frontier.Exact.District.guarded_spec
#check HasseJump.Frontier.Exact.District.preserves_exact
#print axioms HasseJump.Frontier.Exact.District.preserves_exact
#check HasseJump.Frontier.Exact.District.pts_shrink
#print axioms HasseJump.Frontier.Exact.District.pts_shrink
#check HasseJump.Frontier.Exact.District.pts_report
#print axioms HasseJump.Frontier.Exact.District.pts_report
#check HasseJump.Frontier.Exact.District.report_time
#print axioms HasseJump.Frontier.Exact.District.report_time
#check HasseJump.Frontier.Exact.District.guarded_time
#print axioms HasseJump.Frontier.Exact.District.guarded_time
#check HasseJump.Frontier.Exact.District.fpt_guarded
#print axioms HasseJump.Frontier.Exact.District.fpt_guarded
#check HasseJump.Frontier.Exact.District.demand
#print axioms HasseJump.Frontier.Exact.District.demand
#check HasseJump.Frontier.Exact.District.Fits
#print axioms HasseJump.Frontier.Exact.District.Fits
#check HasseJump.Frontier.Exact.District.lift_power
#print axioms HasseJump.Frontier.Exact.District.lift_power
#check HasseJump.Frontier.Exact.District.active_of_small_components
#print axioms HasseJump.Frontier.Exact.District.active_of_small_components
#check HasseJump.Frontier.Exact.District.guarded_exact
#print axioms HasseJump.Frontier.Exact.District.guarded_exact
#check HasseJump.Frontier.Exact.District.region_exact
#print axioms HasseJump.Frontier.Exact.District.region_exact
#check HasseJump.Frontier.Exact.District.active_of_fits
#print axioms HasseJump.Frontier.Exact.District.active_of_fits
#check HasseJump.Frontier.Exact.District.power_poly
#print axioms HasseJump.Frontier.Exact.District.power_poly
#check HasseJump.Frontier.Exact.District.width_poly
#print axioms HasseJump.Frontier.Exact.District.width_poly
#check HasseJump.Frontier.Exact.District.uniform_iff
#print axioms HasseJump.Frontier.Exact.District.uniform_iff
#check HasseJump.Frontier.Exact.District.finalTable
#print axioms HasseJump.Frontier.Exact.District.finalTable
#check HasseJump.Frontier.Exact.District.final_wide
#print axioms HasseJump.Frontier.Exact.District.final_wide
#check HasseJump.Frontier.Exact.District.final_time
#print axioms HasseJump.Frontier.Exact.District.final_time
#check HasseJump.Frontier.Exact.District.fits_of_writer
#print axioms HasseJump.Frontier.Exact.District.fits_of_writer
#check HasseJump.Frontier.Exact.District.writer_of_fits
#print axioms HasseJump.Frontier.Exact.District.writer_of_fits
#check HasseJump.Frontier.Exact.District.writer_iff
#print axioms HasseJump.Frontier.Exact.District.writer_iff
#check HasseJump.Frontier.Exact.District.exact_of_writer
#print axioms HasseJump.Frontier.Exact.District.exact_of_writer
#check HasseJump.Frontier.Exact.District.scale_bound
#print axioms HasseJump.Frontier.Exact.District.scale_bound
#check HasseJump.Frontier.Exact.District.demand_of_output
#print axioms HasseJump.Frontier.Exact.District.demand_of_output
#check HasseJump.Frontier.Exact.District.output_of_demand
#print axioms HasseJump.Frontier.Exact.District.output_of_demand
#check HasseJump.Frontier.Exact.District.fpt_iff
#print axioms HasseJump.Frontier.Exact.District.fpt_iff
#check HasseJump.Frontier.Exact.District.joint_of_demand
#print axioms HasseJump.Frontier.Exact.District.joint_of_demand
#check HasseJump.Frontier.Exact.District.slices_poly
#print axioms HasseJump.Frontier.Exact.District.slices_poly

section DistrictWidthAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

example (P : Poset) (K d : ℕ)
    (h : Blocks.largest P+1 ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    (District.guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) :=
  (District.guarded_exact K d P (.inr h)).1

example (A : Poset → Prop) :
    Power.Affordable treeModel A District.finalTable ↔
      ∃ d, ∀ P, A P → District.active d P = true :=
  (District.writer_iff A).trans (District.uniform_iff A).symm

example (M : CostModel) (A : Poset → Prop)
    (h : Power.FPTOn treeModel A District.finalTable) :
    ∃ t, M.Runs District.automaticJoint t ∧ Active.OnFamily A t :=
  District.joint_of_demand M ((District.fpt_iff A).mp h)

#eval show IO Unit from do
  unless (District.keys (Power.discrete 0) 0).length == 1 &&
      (District.keys (Power.discrete 1) 0).length == 20 &&
      (District.keys (Power.discrete 2) 0).length == 81 &&
      District.shrink 26 3 3 == 0 && District.shrink 27 3 3 == 1 do
    throw (IO.userError "component alphabets or equality at power cutoff")

end DistrictWidthAudit

section BoundaryWidthAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

example (P : Poset) (K : ℕ) :
    Slices.least P K = min (K+1) (treewidth (HasseAdj P.code.rel)) :=
  Slices.least_eq P K

example (P : Poset) (K d : ℕ) (h : Slices.region K d P) :
    (Slices.adaptive K d P).2.2.1 = treewidth (HasseAdj P.code.rel) :=
  Slices.region_exact h

example (A : Poset → Prop) :
    Power.Affordable treeModel A Slices.finalTable ↔ Slices.Covered A :=
  Slices.writer_iff A

#eval show IO Unit from do
  unless (Slices.rows 2 2).length == 7 && (Slices.keys (Power.discrete 1) 0).length == 16 &&
      Slices.limit 1 1 0 10 == 5 && Slices.limit 1 1 0 11 == 1 do
    throw (IO.userError "boundary words, repeated keys or adaptive threshold")

end BoundaryWidthAudit

section ComponentWidthAudit
open HasseJump.Frontier.Exact HasseTreedepth Param

example (M : CostModel) (n : ℕ) :
    Power.FPTOn M (fun P => ∃ i, P = Active.matching i) Blocks.finalTable ∧
      (Blocks.finalTable (Active.matching n)).length ≤ 20*n+1 :=
  ⟨Blocks.matching_writer M,Blocks.matching_bound n⟩

example (P : Poset) :
    (Blocks.bestTape P).1 = HasseJump.treewidth (HasseAdj P.code.rel) ∧
      (Blocks.bestTape P).2.length = 2*P.code.N+1 :=
  ⟨Blocks.least_eq P,(Blocks.bestTape_spec P).2.1⟩

#eval show IO Unit from do
  let p := Power.discrete 3
  unless (Blocks.keys (Power.discrete 0)).length == 1 &&
      Blocks.largest p == 1 && (Blocks.finalTable p).length == 13 &&
      (Blocks.bestTape p).1 == 0 && (Blocks.bestTape p).2.length == 7 do
    throw (IO.userError "component keys, empty suffix or width on isolated vertices")

example (d n : ℕ) :
    Blocks.guarded d (Active.matching n) = Blocks.joint (Active.matching n) :=
  Blocks.matching_exact d n

end ComponentWidthAudit

section ActiveWidthAudit
open HasseJump.Frontier.Exact HasseTreedepth Param

example (M : CostModel) (A : Poset → Prop) (h : Power.FPTOn treeModel A Active.reducedTable) :
    ∃ t, M.Runs Active.joint t ∧ Active.OnFamily A t :=
  Active.joint_of_small M ((Active.writer_iff A).mp h)

example (n : ℕ) : (Active.reducedTable (Active.matching n)).length = 3^(2*n) :=
  Active.matching_length n

#eval show IO Unit from do
  let p := Power.discrete 3
  unless (Active.reducedTable p).length == 1 &&
      Active.bestTape p == (0,[(true,[]),(true,[0]),(false,[]),(true,[1]),(false,[]),
        (true,[2]),(false,[])]) do
    throw (IO.userError "isolated vertices and empty forks")

end ActiveWidthAudit

section WidthSliceAudit
open HasseJump.Frontier.Exact.Power HasseTreedepth Param

example (M : CostModel) (A : Poset → Prop) (h : SlicePoly treeModel A finalTable) :
    FPTOn M A finalTable :=
  fpt_of_bounded M ((fpt_iff_bounded A).mp ((fpt_iff_slices A).mpr h))

example : ¬ SlicePoly treeModel (fun _ => True) finalTable := by
  intro h
  obtain ⟨N,cap⟩ := (fpt_iff_bounded _).mp ((fpt_iff_slices _).mpr h)
  have bad := cap (HasseJump.Frontier.Exact.Power.discrete (N 0+1)) trivial
  rw [discrete_width] at bad
  exact Nat.not_succ_le_self (N 0) bad

#eval show IO Unit from do
  let p := HasseJump.Frontier.Exact.Power.discrete 3
  unless (finalTable p).length == 27 do throw (IO.userError "incomplete antichain bank")

end WidthSliceAudit


#check HasseJump.Frontier.Exact.Completion.joinPair
#print axioms HasseJump.Frontier.Exact.Completion.joinPair
#check HasseJump.Frontier.Exact.Completion.Inside
#print axioms HasseJump.Frontier.Exact.Completion.Inside
#check HasseJump.Frontier.Exact.Completion.restrictWidth
#print axioms HasseJump.Frontier.Exact.Completion.restrictWidth
#check HasseJump.Frontier.Exact.Completion.fill
#print axioms HasseJump.Frontier.Exact.Completion.fill
#check HasseJump.Frontier.Exact.Completion.Decides
#print axioms HasseJump.Frontier.Exact.Completion.Decides
#check HasseJump.Frontier.Exact.Completion.Sealed
#print axioms HasseJump.Frontier.Exact.Completion.Sealed
#check HasseJump.Frontier.Exact.Completion.scan
#print axioms HasseJump.Frontier.Exact.Completion.scan
#check HasseJump.Frontier.Exact.Completion.fill_spec
#print axioms HasseJump.Frontier.Exact.Completion.fill_spec
#check HasseJump.Frontier.Exact.Completion.Sealed.adj
#print axioms HasseJump.Frontier.Exact.Completion.Sealed.adj
#check HasseJump.Frontier.Exact.Completion.CliqueOn
#print axioms HasseJump.Frontier.Exact.Completion.CliqueOn
#check HasseJump.Frontier.Exact.Completion.lowest
#print axioms HasseJump.Frontier.Exact.Completion.lowest
#check HasseJump.Frontier.Exact.Completion.clique_size
#print axioms HasseJump.Frontier.Exact.Completion.clique_size
#check HasseJump.Frontier.Exact.Completion.entrance
#print axioms HasseJump.Frontier.Exact.Completion.entrance
#check HasseJump.Frontier.Exact.Completion.contacts
#print axioms HasseJump.Frontier.Exact.Completion.contacts
#check HasseJump.Frontier.Exact.Completion.choices
#print axioms HasseJump.Frontier.Exact.Completion.choices
#check HasseJump.Frontier.Exact.Completion.component
#print axioms HasseJump.Frontier.Exact.Completion.component
#check HasseJump.Frontier.Exact.Completion.available
#print axioms HasseJump.Frontier.Exact.Completion.available
#check HasseJump.Frontier.Exact.Completion.step
#print axioms HasseJump.Frontier.Exact.Completion.step
#check HasseJump.Frontier.Exact.Completion.tree
#print axioms HasseJump.Frontier.Exact.Completion.tree
#check HasseJump.Frontier.Exact.Completion.tree_spec
#print axioms HasseJump.Frontier.Exact.Completion.tree_spec
#check HasseJump.Frontier.Exact.Completion.extract
#print axioms HasseJump.Frontier.Exact.Completion.extract
#check HasseJump.Frontier.Exact.Completion.base
#print axioms HasseJump.Frontier.Exact.Completion.base
#check HasseJump.Frontier.Exact.Completion.missing
#print axioms HasseJump.Frontier.Exact.Completion.missing
#check HasseJump.Frontier.Exact.Completion.covers
#print axioms HasseJump.Frontier.Exact.Completion.covers
#check HasseJump.Frontier.Exact.Completion.attempts
#print axioms HasseJump.Frontier.Exact.Completion.attempts
#check HasseJump.Frontier.Exact.Completion.base_width
#print axioms HasseJump.Frontier.Exact.Completion.base_width
#check HasseJump.Frontier.Exact.Completion.Service
#print axioms HasseJump.Frontier.Exact.Completion.Service
#check HasseJump.Frontier.Exact.Completion.budget
#print axioms HasseJump.Frontier.Exact.Completion.budget
#check HasseJump.Frontier.Exact.Completion.output
#print axioms HasseJump.Frontier.Exact.Completion.output
#check HasseJump.Frontier.Exact.Completion.budget_eq
#print axioms HasseJump.Frontier.Exact.Completion.budget_eq
#check HasseJump.Frontier.Exact.Completion.output_at
#print axioms HasseJump.Frontier.Exact.Completion.output_at
#check HasseJump.Frontier.Exact.Completion.output_spec
#print axioms HasseJump.Frontier.Exact.Completion.output_spec

#check HasseJump.Frontier.contract_width
#print axioms HasseJump.Frontier.contract_width
#check HasseJump.Frontier.contract_stars
#print axioms HasseJump.Frontier.contract_stars
#check HasseJump.Frontier.Exact.Incidence.Points
#print axioms HasseJump.Frontier.Exact.Incidence.Points
#check HasseJump.Frontier.Exact.Incidence.endpoint
#print axioms HasseJump.Frontier.Exact.Incidence.endpoint
#check HasseJump.Frontier.Exact.Incidence.lt
#print axioms HasseJump.Frontier.Exact.Incidence.lt
#check HasseJump.Frontier.Exact.Incidence.flat
#print axioms HasseJump.Frontier.Exact.Incidence.flat
#check HasseJump.Frontier.Exact.Incidence.height
#print axioms HasseJump.Frontier.Exact.Incidence.height
#check HasseJump.Frontier.Exact.Incidence.link
#print axioms HasseJump.Frontier.Exact.Incidence.link
#check HasseJump.Frontier.Exact.Incidence.reflect
#print axioms HasseJump.Frontier.Exact.Incidence.reflect
#check HasseJump.Frontier.Exact.Incidence.preserve
#print axioms HasseJump.Frontier.Exact.Incidence.preserve
#check HasseJump.Frontier.Exact.Incidence.iff_width
#print axioms HasseJump.Frontier.Exact.Incidence.iff_width

#check HasseJump.Frontier.Exact.Completion.trial
#print axioms HasseJump.Frontier.Exact.Completion.trial
#check HasseJump.Frontier.Exact.Completion.Reliable
#print axioms HasseJump.Frontier.Exact.Completion.Reliable
#check HasseJump.Frontier.Exact.Completion.limited
#print axioms HasseJump.Frontier.Exact.Completion.limited
#check HasseJump.Frontier.Exact.Incidence.number
#print axioms HasseJump.Frontier.Exact.Incidence.number
#check HasseJump.Frontier.Exact.Incidence.matrix
#print axioms HasseJump.Frontier.Exact.Incidence.matrix
#check HasseJump.Frontier.Exact.Incidence.read
#print axioms HasseJump.Frontier.Exact.Incidence.read
#check HasseJump.Frontier.Exact.Incidence.query
#print axioms HasseJump.Frontier.Exact.Incidence.query
#check HasseJump.Frontier.Exact.Incidence.size
#print axioms HasseJump.Frontier.Exact.Incidence.size
#check HasseJump.Frontier.Exact.Incidence.short
#print axioms HasseJump.Frontier.Exact.Incidence.short
#check HasseJump.Frontier.Exact.Incidence.query_iff
#print axioms HasseJump.Frontier.Exact.Incidence.query_iff
#check HasseJump.Frontier.Exact.Incidence.Oracle
#print axioms HasseJump.Frontier.Exact.Incidence.Oracle
#check HasseJump.Frontier.Exact.Incidence.service
#print axioms HasseJump.Frontier.Exact.Incidence.service
#check HasseJump.Frontier.Exact.Incidence.solve
#print axioms HasseJump.Frontier.Exact.Incidence.solve
#check HasseJump.Frontier.Exact.Incidence.Answers
#print axioms HasseJump.Frontier.Exact.Incidence.Answers
#check HasseJump.Frontier.Exact.Incidence.usable
#print axioms HasseJump.Frontier.Exact.Incidence.usable
#check HasseJump.Frontier.Exact.Incidence.locate
#print axioms HasseJump.Frontier.Exact.Incidence.locate
#check HasseJump.Frontier.Exact.Incidence.solve_spec
#print axioms HasseJump.Frontier.Exact.Incidence.solve_spec

#check HasseJump.Frontier.Exact.Incidence.decision
#print axioms HasseJump.Frontier.Exact.Incidence.decision
#check HasseJump.Frontier.Exact.Incidence.answers
#print axioms HasseJump.Frontier.Exact.Incidence.answers
section WidthDecisionAudit
open HasseJump HasseTreedepth Param HasseJump.Frontier.Exact
open HasseJump.Frontier.Transfer.Traversal (verdict)

example (P : Poset) (d : Incidence.Oracle)
    (ok : Incidence.Answers d P.code.N (treewidth (HasseAdj P.code.rel))) :
    verdict P (Incidence.solve P d) = (true,true) := (Incidence.solve_spec (P := P) ok).1

example (P : Poset) :
    (Incidence.solve P Incidence.decision).2.2.1 = treewidth (HasseAdj P.code.rel) := (Incidence.example_report P).2.1

example (P : Poset) (d : Incidence.Oracle)
    (h : ∀ q ∈ Incidence.transcript P d, d q.1 q.2 = Incidence.decision q.1 q.2) :
    ∀ q ∈ Incidence.transcript P d,
      Incidence.Allowed P.code.N (treewidth (HasseAdj P.code.rel)) q :=
  (Incidence.local_spec P d h).2.2.2.2

end WidthDecisionAudit

#check HasseJump.Frontier.Exact.Incidence.example_report
#print axioms HasseJump.Frontier.Exact.Incidence.example_report

#check HasseJump.Frontier.Exact.Completion.trials
#print axioms HasseJump.Frontier.Exact.Completion.trials
#check HasseJump.Frontier.Exact.Completion.trials_length
#print axioms HasseJump.Frontier.Exact.Completion.trials_length
#check HasseJump.Frontier.Exact.Completion.replay
#print axioms HasseJump.Frontier.Exact.Completion.replay
#check HasseJump.Frontier.Exact.Completion.trials_fit
#print axioms HasseJump.Frontier.Exact.Completion.trials_fit
#check HasseJump.Frontier.Exact.Incidence.Request
#print axioms HasseJump.Frontier.Exact.Incidence.Request
#check HasseJump.Frontier.Exact.Incidence.record
#print axioms HasseJump.Frontier.Exact.Incidence.record
#check HasseJump.Frontier.Exact.Incidence.transcript
#print axioms HasseJump.Frontier.Exact.Incidence.transcript
#check HasseJump.Frontier.Exact.Incidence.same_report
#print axioms HasseJump.Frontier.Exact.Incidence.same_report
#check HasseJump.Frontier.Exact.Incidence.Allowed
#print axioms HasseJump.Frontier.Exact.Incidence.Allowed
#check HasseJump.Frontier.Exact.Incidence.calls
#print axioms HasseJump.Frontier.Exact.Incidence.calls
#check HasseJump.Frontier.Exact.Incidence.local_spec
#print axioms HasseJump.Frontier.Exact.Incidence.local_spec

open Lean
#check HasseJump.Frontier.Exact.Incidence.Coded.serial
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.serial
#check HasseJump.Frontier.Exact.Incidence.Coded.serial_injective
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.serial_injective
#check HasseJump.Frontier.Exact.Incidence.Coded.numbering
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.numbering
#check HasseJump.Frontier.Exact.Incidence.Coded.relation
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.relation
#check HasseJump.Frontier.Exact.Incidence.Coded.cell
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.cell
#check HasseJump.Frontier.Exact.Incidence.Coded.code
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.code
#check HasseJump.Frontier.Exact.Incidence.Coded.cell_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.cell_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.read
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.read
#check HasseJump.Frontier.Exact.Incidence.Coded.lower
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.lower
#check HasseJump.Frontier.Exact.Incidence.Coded.lower_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.lower_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_lower
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_lower
#check HasseJump.Frontier.Exact.Incidence.Coded.target
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.target
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_target
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_target
#check HasseJump.Frontier.Exact.Incidence.Coded.target_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.target_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_local
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_local
#check HasseJump.Frontier.Exact.Incidence.Coded.ticks
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.ticks
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_ticks
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_ticks
#check HasseJump.Frontier.Exact.Incidence.Coded.Question
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Question
#check HasseJump.Frontier.Exact.Incidence.Coded.Correct
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Correct
#check HasseJump.Frontier.Exact.Incidence.Coded.test
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.test
#check HasseJump.Frontier.Exact.Incidence.Coded.excess
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.excess
#check HasseJump.Frontier.Exact.Incidence.Coded.value
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.value
#check HasseJump.Frontier.Exact.Incidence.Coded.test_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.test_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.success
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.success
#check HasseJump.Frontier.Exact.Incidence.Coded.excess_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.excess_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.value_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.value_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.step_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.step_time
#check HasseJump.Frontier.Exact.Incidence.Coded.value_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.value_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Saved
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Saved
#check HasseJump.Frontier.Exact.Incidence.Coded.pending
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pending
#check HasseJump.Frontier.Exact.Incidence.Coded.jobs
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.jobs
#check HasseJump.Frontier.Exact.Incidence.Coded.matchesPair
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.matchesPair
#check HasseJump.Frontier.Exact.Incidence.Coded.edge
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.edge
#check HasseJump.Frontier.Exact.Incidence.Coded.current
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.current
#check HasseJump.Frontier.Exact.Incidence.Coded.attempt
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.attempt
#check HasseJump.Frontier.Exact.Incidence.Coded.insertIf
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.insertIf
#check HasseJump.Frontier.Exact.Incidence.Coded.complete
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.complete
#check HasseJump.Frontier.Exact.Incidence.Coded.result
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.result
#check HasseJump.Frontier.Exact.Incidence.Coded.pending_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pending_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.current_nil
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.current_nil
#check HasseJump.Frontier.Exact.Incidence.Coded.current_cons
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.current_cons
#check HasseJump.Frontier.Exact.Incidence.Coded.simulate
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.simulate
#check HasseJump.Frontier.Exact.Incidence.Coded.complete_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.complete_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.tape_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.tape_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Trial
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Trial
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_jobs
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_jobs
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_edge
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_edge
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_attempt
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_attempt
#check HasseJump.Frontier.Exact.Incidence.Coded.insert_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.insert_time
#check HasseJump.Frontier.Exact.Incidence.Coded.saved_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.saved_size
#check HasseJump.Frontier.Exact.Incidence.Coded.complete_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.complete_time
#check HasseJump.Frontier.Exact.Incidence.Coded.result_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.result_time
section NumberedIncidenceAudit
open HasseJump HasseTreedepth Param HasseJump.Frontier.Exact

example (M : CostModel) : PTS M Incidence.Coded.target := Incidence.Coded.pts_target

example {d : Incidence.Coded.Question → Bool} (ok : Incidence.Coded.Correct d) (p : Poset) :
    Incidence.Coded.value d p = treewidth (HasseAdj p.code.rel) :=
  Incidence.Coded.value_eq ok p

#eval show IO Unit from do
  let off := fun _ _ : ℕ => false
  let bit := fun i j : ℕ => decide (i = 0 ∧ j = 1)
  unless Incidence.Coded.cell off 2 0 3 && !Incidence.Coded.cell off 2 1 3 &&
      Incidence.Coded.cell bit 2 1 3 && !Incidence.Coded.cell bit 2 2 3 &&
      !Incidence.Coded.cell bit 2 1 1 && !Incidence.Coded.cell bit 0 0 0 do
    throw (IO.userError "numbering of upper pairs or lower endpoint test")

example {d : Incidence.Coded.Question → Bool} (ok : Incidence.Coded.Correct d) (p : Poset) :
    HasseJump.Frontier.Transfer.Traversal.verdict p (Incidence.Coded.Writer.joint d p) =
      (true,true) := (Incidence.Coded.Writer.joint_spec ok p).1

#eval show IO Unit from do
  let p : Poset := ⟨PosetCode.empty, PosetCode.isPoset_empty⟩
  unless Incidence.Coded.Writer.writeTape p [] == [(true,[])] do
    throw (IO.userError "the empty graph must emit just one empty leaf")

end NumberedIncidenceAudit

#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.least
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.least
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.clean
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.clean
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.difference
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.difference
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.extend
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.extend
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.region
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.region
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.boundary
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.boundary
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.clique
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.clique
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pivots
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pivots
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.names_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.names_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.all_names
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.all_names
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.any_names
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.any_names
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.least_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.least_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.clean_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.clean_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.difference_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.difference_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.erase_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.erase_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.extend_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.extend_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.region_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.region_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.boundary_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.boundary_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pivots_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pivots_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.Job
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.Job
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.State
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.State
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.visit
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.visit
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.start
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.start
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.writeTape
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.writeTape
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.job
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.job
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick_cons
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick_cons
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.walk
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.walk
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_least
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_least
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_clean
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_clean
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_difference
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_difference
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_extend
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_extend
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_region
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_region
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_boundary
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_boundary
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_clique
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_clique
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_pivots
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_pivots
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_visit
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_visit
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_tick
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_tick
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.growth
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.growth
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.stack_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.stack_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.Input
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.Input
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_writeTape
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_writeTape
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.write_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.write_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.finish
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.finish
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_finish
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_finish
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.fpt_joint
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.fpt_joint
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.decision
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.decision
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.from_decision
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.from_decision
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
  if modules != 312 || declarations == 0 then
    throwError "Expected 312 project modules, found {modules}"
  IO.println s!"modules={modules} declarations={declarations}"
