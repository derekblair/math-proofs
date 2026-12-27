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
  have core : (Exec.core (oneEdge m)).length = 2 := by rw [edge_core] <;> rfl
  have digits : ∀ d ∈ ([0,1] : List ℕ), d < (Exec.core (oneEdge m)).length := by
    rw [core]
    simp
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Census.partialCensus_succ _ _ hj, ih (by omega),
      ← Census.digitType_eq digits (by rw [core] <;> rfl) (by decide) hj]
    simp only [tally, List.range_succ, List.foldl_append] <;> rfl

private def edgeCensus (m : ℕ) :=
  let I := oneEdge m
  Census.initCost 2 11 + ((2*I.n+2) +
    ((((List.range I.n).map fun j => Census.labelTicks I [0,1] j (tally m j) + 1).sum + 1) +
      (I.n+1)))

private theorem edge_census (m : ℕ) :
    Census.censusTicks (oneEdge m) [0,1] = edgeCensus m := by
  have core : (Exec.core (oneEdge m)).length = 2 := by rw [edge_core] <;> rfl
  have prices : (∑ j ∈ Finset.range (oneEdge m).n, Census.visitTicks (oneEdge m) [0,1] j + 1) =
      ∑ j ∈ Finset.range (oneEdge m).n,
        Census.labelTicks (oneEdge m) [0,1] j (tally m j) + 1 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Census.visitTicks, core, show types 2 = 11 from rfl, tally_eq m j (Finset.mem_range.mp hj).le]
  simp only [Census.censusTicks, core, prices, edgeCensus, Minor.sum_range_list] <;> rfl

/-- All four trials still pay the comparison and decrement costs.
Only the tuple [0,1] runs the body, so one body price suffices. -/
private theorem edge_loop (m b : ℕ) :
    let I := oneEdge m
    let price := edgeCensus m + (b + (I.n + 11 + 1))
    Loop.loopTicks I (fun _ => b) =
      ((List.range 4).map fun j =>
        orderedTicks (lessAt (Exec.core I)) (coreTicks I.n (ids (Exec.core I)))
          (Loop.tuple I j) price + decrementTicks 2 (Loop.tuple I j) + 1).sum + 1 := by
  have rounds : Loop.rounds (oneEdge m) = 4 := by rw [Loop.rounds, edge_core] <;> rfl
  have word : Loop.tuple (oneEdge m) 1 = [0,1] := by rw [Loop.tuple, rounds, edge_core] <;> rfl
  have body : Loop.bodyTicks (oneEdge m) 1 b = edgeCensus m + (b + ((oneEdge m).n + 11 + 1)) := by
    rw [Loop.bodyTicks, word, edge_census, edge_core] <;> rfl
  dsimp only
  rw [Loop.loopTicks, rounds, Minor.sum_range_list]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun j hj => ?_)
  have limit := Finset.mem_range.mp hj
  rw [Loop.passTicks, Loop.trialTicks]
  interval_cases j <;> simp only [body, Loop.tuple, rounds, edge_core] <;> rfl

theorem edge_outside_prices :
    outsideTicks (oneEdge 0) = 4810 ∧ outsideTicks (oneEdge 1) = 9323 ∧
    outsideTicks (oneEdge 2) = 18074 ∧ outsideTicks (oneEdge 3) = 34024 := by
  simp only [outsideTicks, Loop.ordersTicks, Loop.frontTicks, Loop.closeTicks, edge_loop,
    Loop.tuple, Loop.rounds, edgeCensus, Census.labelTicks, tally, Census.digitType, edge_core,
    Cover.coverTicks, Cover.scanTicks, Cover.rowTicks, Cover.pairTicks, Cover.interTicks,
    Cover.listTicks, ← Minor.sum_range_list] <;> decide

end HasseCounting.Stack.SampleSweep.Segment
