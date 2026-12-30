import HasseEdgeClock
import HasseGridPairs

/-! Evaluate the controller component of the four one-edge predictions.
Use the same digit scans as the stack code for the partial tallies. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Odometer
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private def tally (m j : ℕ) :=
  (List.range j).foldl (fun l i => bump l (Census.digitType (oneEdge m) [0,1] i))
    (List.replicate 11 0)

private theorem tally_eq (m j : ℕ) (hj : j ≤ (oneEdge m).n) :
    Census.partialCensus (pick (Exec.core (oneEdge m)) [0,1]) 11 j = tally m j := by
  have core : (Exec.core (oneEdge m)).length = 2 := by rw [edge_core]; rfl
  have digits : ∀ d ∈ ([0,1] : List ℕ), d < (Exec.core (oneEdge m)).length := by
    rw [core]
    simp
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Census.partialCensus_succ _ _ hj, ih (by omega),
      ← Census.digitType_eq digits (by rw [core]; rfl) (by decide) hj]
    simp only [tally, List.range_succ, List.foldl_append]
    rfl

/-- The first two labels have private types. Every isolated label has
the full gap interval and therefore contributes to the third entry. -/
theorem edge_population (m : ℕ) :
    Loop.roundCensus (oneEdge m) 1 = [1,1,m+1,0,0,0,0,0,0,0,0] := by
  have table : tableAt (oneEdge m) = fun a b => decide (a = 0 ∧ b = 1) := by
    funext a b
    unfold tableAt
    split
    · rfl
    · rename_i h
      change ¬ (a < m+3 ∧ b < m+3) at h
      exact (decide_eq_false (by omega : ¬ (a = 0 ∧ b = 1))).symm
  have isolated (i : ℕ) : Census.digitType (oneEdge m) [0,1] (i+2) = 2 := by
    simp only [Census.digitType, edge_core, table]
    change Census.typeVal 2
      (Census.lowScan (fun d => decide (d = i+2)) [0,1] 0 0)
      (Census.lowScan (fun d => decide (i+2 = 0 ∧ d = 1)) [1,0] 0 0)
      (Census.lowScan (fun d => decide (d = 0 ∧ i+2 = 1)) [0,1] 0 0) = 2
    simp [Census.lowScan, Census.typeVal]
  have step (j : ℕ) : tally m (j+1) = bump (tally m j) (Census.digitType (oneEdge m) [0,1] j) := by
    simp only [tally, List.range_succ, List.foldl_append]
    rfl
  have counts (k : ℕ) : tally m (k+2) = [1,1,k,0,0,0,0,0,0,0,0] := by
    induction k with
    | zero => simp only [tally, Census.digitType, edge_core, table]; rfl
    | succ k ih => rw [Nat.succ_add, step, ih, isolated]; rfl
  have word : Loop.tuple (oneEdge m) 1 = [0,1] := by
    rw [Loop.tuple, Loop.rounds, edge_core]
    simp only [List.length_cons, List.length_nil]
    decide +kernel
  rw [Loop.roundCensus, word, show types (Exec.core (oneEdge m)).length = 11 by
    rw [edge_core]; rfl, ← Census.partialCensus_all, tally_eq m _ le_rfl]
  exact counts (m+1)

private def edgeCensus (m : ℕ) :=
  let I := oneEdge m
  Census.initCost 2 11 + ((2*I.n+2) +
    ((((List.range I.n).map fun j => Census.labelTicks I [0,1] j (tally m j) + 1).sum + 1) +
      (I.n+1)))

private theorem edge_census (m : ℕ) :
    Census.censusTicks (oneEdge m) [0,1] = edgeCensus m := by
  have core : (Exec.core (oneEdge m)).length = 2 := by rw [edge_core]; rfl
  have prices : (∑ j ∈ Finset.range (oneEdge m).n, (Census.visitTicks (oneEdge m) [0,1] j + 1)) =
      ∑ j ∈ Finset.range (oneEdge m).n,
        (Census.labelTicks (oneEdge m) [0,1] j (tally m j) + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Census.visitTicks, core, show types 2 = 11 from rfl, tally_eq m j (Finset.mem_range.mp hj).le]
  simp only [Census.censusTicks, core, prices, edgeCensus, Minor.sum_range_list]
  rfl

/-- All four trials still pay the comparison and decrement costs.
Only the tuple [0,1] runs the body, so one body price suffices. -/
private theorem edge_loop (m b : ℕ) :
    let I := oneEdge m
    let price := edgeCensus m + (b + (I.n + 11 + 1))
    Loop.loopTicks I (fun _ => b) =
      ((List.range 4).map fun j =>
        orderedTicks (lessAt (Exec.core I)) (coreTicks I.n (ids (Exec.core I)))
          (Loop.tuple I j) price + decrementTicks 2 (Loop.tuple I j) + 1).sum + 1 := by
  have rounds : Loop.rounds (oneEdge m) = 4 := by rw [Loop.rounds, edge_core]; rfl
  have word : Loop.tuple (oneEdge m) 1 = [0,1] := by
    rw [Loop.tuple, rounds, edge_core]
    simp only [List.length_cons, List.length_nil]
    decide +kernel
  have body : Loop.bodyTicks (oneEdge m) 1 b = edgeCensus m + (b + ((oneEdge m).n + 11 + 1)) := by
    rw [Loop.bodyTicks, word, edge_census, edge_core]
    rfl
  dsimp only
  rw [Loop.loopTicks, rounds, Minor.sum_range_list]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun j hj => ?_)
  have limit := Finset.mem_range.mp hj
  have size : (Exec.core (oneEdge m)).length = 2 := by simp [edge_core]
  rw [Loop.passTicks, Loop.trialTicks, size]
  by_cases ok : violations (lessAt (Exec.core (oneEdge m))) [] (Loop.tuple (oneEdge m) j) = 0
  · have mem : j ∈ Loop.indices (oneEdge m) := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (by rw [rounds]; exact limit), ?_⟩
      exact beq_iff_eq.mpr ok
    rw [edge_indices, List.mem_singleton] at mem
    subst j
    rw [body]
  · simp only [orderedTicks, ite_eq_right ok]

theorem edge_outside_prices :
    outsideTicks (oneEdge 0) = 4810 ∧ outsideTicks (oneEdge 1) = 9323 ∧
    outsideTicks (oneEdge 2) = 18074 ∧ outsideTicks (oneEdge 3) = 34024 := by
  simp only [outsideTicks, Loop.ordersTicks, Loop.frontTicks, Loop.closeTicks, edge_loop,
    Loop.tuple, Loop.rounds, edgeCensus, Census.labelTicks, tally, Census.digitType, edge_core,
    Cover.coverTicks, Cover.scanTicks, Cover.rowTicks, Cover.pairTicks, Cover.interTicks,
    Cover.listTicks, ← Minor.sum_range_list]
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment
