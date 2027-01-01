import HasseEdgeEquations
import HasseEdgePivotData
import HasseEdgeWeights

/-! Match the stored matrix to the machine, then check both triangular
conditions and the sign of each paired pivot. The reductions are split
by row to keep the intermediate polynomial lists local. -/
namespace HasseCounting.Stack.Pivot
set_option maxRecDepth 8000

private def test (i : Fin 168) : Bool :=
  decide (cached i = machineRow (reorder rowSwaps) (reorder colSwaps) i) &&
  checkRow cached (lower i) (fun t => direction t i) i

private def index (b : Fin 14) (k : Fin 12) : Fin 168 := ⟨12*b.val+k.val, by omega⟩

set_option maxHeartbeats 16000000
private theorem group0 (k : Fin 12) : test (index 0 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group1 (k : Fin 12) : test (index 1 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group2 (k : Fin 12) : test (index 2 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group3 (k : Fin 12) : test (index 3 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group4 (k : Fin 12) : test (index 4 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group5 (k : Fin 12) : test (index 5 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group6 (k : Fin 12) : test (index 6 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group7 (k : Fin 12) : test (index 7 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group8 (k : Fin 12) : test (index 8 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group9 (k : Fin 12) : test (index 9 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group10 (k : Fin 12) : test (index 10 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group11 (k : Fin 12) : test (index 11 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group12 (k : Fin 12) : test (index 12 k) = true := by
  fin_cases k <;> decide +kernel

private theorem group13 (k : Fin 12) : test (index 13 k) = true := by
  fin_cases k <;> decide +kernel

private theorem groups (b : Fin 14) (k : Fin 12) : test (index b k) = true := by
  fin_cases b
  · exact group0 k
  · exact group1 k
  · exact group2 k
  · exact group3 k
  · exact group4 k
  · exact group5 k
  · exact group6 k
  · exact group7 k
  · exact group8 k
  · exact group9 k
  · exact group10 k
  · exact group11 k
  · exact group12 k
  · exact group13 k

private theorem tested (i : Fin 168) : test i = true := by
  let b : Fin 14 := ⟨i.val/12, by omega⟩
  let k : Fin 12 := ⟨i.val%12, by omega⟩
  have eq : index b k = i := by
    apply Fin.ext
    change 12*(i.val/12)+i.val%12 = i.val
    omega
  have h := groups b k
  rwa [eq] at h

theorem cached_det (t : ℕ) : (table ((t : ℤ)-5) cached).det = SampleSweep.Segment.edgeDet t := by
  have actual : cached = machineRow (reorder rowSwaps) (reorder colSwaps) := by
    funext i
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (tested i)).1
  rw [actual]
  exact machine_det rowSwaps colSwaps t (by decide +kernel) (by decide +kernel)

theorem pivot_rows (i : Fin 168) :
    checkRow cached (lower i) (fun t => direction t i) i = true :=
  (Bool.and_eq_true_iff.mp (tested i)).2

private theorem phase_product (t : ℕ) (ht : 2 ≤ t) :
    (∏ i, direction (min t 5) i) = if t = 2 ∨ t = 4 then 1 else -1 := by
  rw [← List.prod_ofFn]
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t by omega) with rfl | rfl | rfl | late
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [min_eq_right late, ite_eq_right (by omega : ¬ (t = 2 ∨ t = 4))]
    decide +kernel

theorem signed_det (t : ℕ) (ht : 2 ≤ t) :
    0 < (if t = 2 ∨ t = 4 then (1 : ℤ) else -1) * SampleSweep.Segment.edgeDet t := by
  have h := det_sign cached lower direction pivot_rows t ht
  rwa [phase_product t ht, cached_det] at h

end HasseCounting.Stack.Pivot

namespace HasseCounting.Stack.SampleSweep.Segment
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

/-- Strict signs in the original compressed row and column orders. -/
theorem edge_det_negative (t : ℕ) (ht : 2 ≤ t) :
    edgeDet t < 0 ↔ ¬ (t = 2 ∨ t = 4) := by
  have signed := Pivot.signed_det t ht
  by_cases h : t = 2 ∨ t = 4
  · rw [ite_eq_left h, one_mul] at signed
    exact iff_of_false (not_lt.mpr signed.le) (not_not.mpr h)
  · rw [ite_eq_right h, neg_one_mul, neg_pos] at signed
    exact iff_of_true signed h

theorem edge_prices {m g b : ℕ}
    (grid : gridFixed 2 (m+3) +
      Layout.gridVisits 2 (m+3) (Minor.compactInspection (Layout.width 2 (m+3))) = g)
    (base : edgeUnsigned m = b) : EdgePrices m g b := by
  refine ⟨grid, ?_⟩
  intro t ht _
  rw [edge_root_price, base, rootPattern]
  by_cases ex : t = 2 ∨ t = 4
  · rw [ite_eq_left ex, ite_eq_right (mt (edge_det_negative t ht).mp (not_not.mpr ex)),
      Nat.add_zero]
  · rw [ite_eq_right ex, ite_eq_left ((edge_det_negative t ht).mpr ex)]

end HasseCounting.Stack.SampleSweep.Segment
