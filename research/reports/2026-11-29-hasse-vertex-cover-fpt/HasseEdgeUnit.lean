import HasseEdgeController
import HasseEdgeReduction

/-! The three-label price needs neither a sign certificate nor a grid
sum. Eight zero coordinates precede the first positive frame. The
largest offset scan in this computation has only 7^2 candidates. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open Reg Arith
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def edgeUnitPrice (W : ℕ) := 5688*W^2 + 206049*W + 839536

set_option maxHeartbeats 12000000 in
/-- Evaluate the original unit recurrence at the actual pair width.
Only the clock is reduced. No word of that width is constructed. -/
theorem edge_unit_price :
    unitRoot 2 3 [1,1,1,0,0,0,0,0,0,0,0] = edgeUnitPrice (Reader.pairWidth 2 3) := by
  decide +kernel

-- For repeated targets these evaluate the common unit part only.
-- Each calculation uses the width belonging to the full input.
set_option maxHeartbeats 12000000 in
theorem edge_unit_price_4 :
    unitRoot 2 4 [1,1,1,0,0,0,0,0,0,0,0] = edgeUnitPrice (Reader.pairWidth 2 4) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem edge_unit_price_5 :
    unitRoot 2 5 [1,1,1,0,0,0,0,0,0,0,0] = edgeUnitPrice (Reader.pairWidth 2 5) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem edge_unit_price_6 :
    unitRoot 2 6 [1,1,1,0,0,0,0,0,0,0,0] = edgeUnitPrice (Reader.pairWidth 2 6) := by
  decide +kernel

set_option exponentiation.threshold 400 in
theorem edge_root_three (t : ℕ) :
    edgeRoot 0 t = edgeUnitPrice (Reader.pairWidth 2 3) := by
  rw [edgeRoot, edge_population]
  exact edge_unit_price

/-- With any pending samples and prior output, the solve at each of
the 60,555,267 retained points has the same exact duration. -/
theorem edge_unit_flow (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ 60555268)
    (rest : List ℕ) (out : List Bool) :
    let I := oneEdge 0
    let s := countedRoot I 1 t rest out
    Runs rootFlow s (Function.update s total (enc (width I) (numerator I 1 t)))
      (edgeUnitPrice (Reader.pairWidth 2 3)) := by
  have hc : (Exec.core (oneEdge 0)).length = 2 := by rw [edge_core]; rfl
  have ht := (Reader.mem_retained_two (oneEdge 0) hc t).mpr ⟨lo,hi⟩
  have mem : 1 ∈ Loop.indices (oneEdge 0) := by rw [edge_indices]; simp
  obtain ⟨hj,hv⟩ := List.mem_filter.mp mem
  have ho : Points.order (oneEdge 0) 1 ≠ [] := by
    intro e
    have len : (Points.order (oneEdge 0) 1).length = (Exec.core (oneEdge 0)).length :=
      Points.pick_length _ _
    rw [e, edge_core] at len
    exact absurd len (by decide)
  have small : ∀ a ∈ Loop.roundCensus (oneEdge 0) 1, a ≤ 1 := by
    rw [edge_population]
    simp
  have duration : recursiveTicks (oneEdge 0) 1 t rest out = edgeUnitPrice (Reader.pairWidth 2 3) := by
    rw [recursiveTicks_unit _ _ _ _ _ small, edge_population, edge_core]
    exact edge_unit_price
  have run := rootFlow_exact (oneEdge 0) 1 (List.mem_range.mp hj) hv ho t ht rest out
  rw [duration] at run
  exact run

end HasseCounting.Stack.SampleSweep.Segment
