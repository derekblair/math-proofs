import HasseEdgeRecurrence
import HasseEdgeNonsingular

/-! Use the same finite sign test for every nonzero number of
successor levels. The determinant is taken in machine order. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open Odometer Differences
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

theorem edge_order : SystemTables.order 6 2 = 168 := by
  have count (k : ℕ) :
      (bankOrder 6 2 k).length * 6 =
        ∑ j ∈ Finset.range k, if (tuple 6 2 j).sum ≤ 6 then 6*1 else 0 := by
    induction k with
    | zero => simp [bankOrder]
    | succ k ih =>
      rw [bankOrder, roundDegree, Finset.sum_range_succ]
      by_cases ok : (tuple 6 2 k).sum ≤ 6
      · rw [ite_eq_left ok, ite_eq_left ok, List.length_cons, Nat.succ_mul, ih, Nat.mul_one]
      · rw [ite_eq_right ok, ite_eq_right ok, Nat.add_zero, ih]
  exact (count ((6+1)^2)).trans edge_slot_counts.1

/-- These hypotheses concern only the ordinary system, independently
of the minor sweeps used to determine grid retention. -/
structure EdgeSystemSigns : Prop where
  two : 0 ≤ edgeDet 2
  three : edgeDet 3 < 0
  four : 0 ≤ edgeDet 4
  row : ∀ j ≤ 168, difference j edgeDet 5 ≤ 0

theorem EdgeSystemSigns.negative (s : EdgeSystemSigns) (t : ℕ) (ht : 2 ≤ t) :
    edgeDet t < 0 ↔ ¬ (t = 2 ∨ t = 4) := by
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t by omega) with rfl | rfl | rfl | late
  · exact iff_of_false (not_lt.mpr s.two) (by decide)
  · exact iff_of_true s.three (by decide)
  · exact iff_of_false (not_lt.mpr s.four) (by decide)
  have stop (a : ℕ) : difference (168+1) edgeDet a = 0 := by
    rw [← edge_order]
    exact SystemTables.baseDet_difference 2 2 (fun _ : Fin 6 => 1) (by decide) a
  have nonpos : edgeDet 5 ≤ 0 := s.row 0 (by decide)
  have five : edgeDet 5 < 0 := lt_of_le_of_ne nonpos (edge_det_ne 5 (by decide))
  have head : 0 < (-1 : ℤ) * edgeDet 5 := by simpa only [neg_one_mul, neg_pos] using five
  have row (j : ℕ) (hj : j ≤ 168) : 0 ≤ (-1 : ℤ) * difference j edgeDet 5 := by
    rw [neg_one_mul]
    have := s.row j hj
    omega
  refine iff_of_true ?_ (by omega)
  simpa only [neg_one_mul, neg_pos] using positive_from stop head row t late

theorem edge_prices {m g b : ℕ} (signs : EdgePass) (system : EdgeSystemSigns)
    (grid : gridFixed 2 (m+3) +
      Layout.gridVisits 2 (m+3) (Minor.compactInspection (Layout.width 2 (m+3))) = g)
    (base : edgeUnsigned m = b) : EdgePrices m g b := by
  refine ⟨signs, grid, ?_⟩
  intro t ht _
  rw [edge_root_price, base, rootPattern]
  by_cases ex : t = 2 ∨ t = 4
  · rw [ite_eq_left ex, ite_eq_right (mt (system.negative t ht).mp (not_not.mpr ex)),
      Nat.add_zero]
  · rw [ite_eq_right ex, ite_eq_left ((system.negative t ht).mpr ex)]

end HasseCounting.Stack.SampleSweep.Segment
