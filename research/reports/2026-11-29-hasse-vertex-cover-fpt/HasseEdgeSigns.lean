import HasseMinorSigns

/-! Finite obligations for the h = 2 grid, shared by every label count.
A grid increment needs only these signs and inspections at the new point.
The absolute inspection sum on the first grid remains a separate problem. -/
namespace HasseCounting.Stack
open Grid Minor
set_option maxHeartbeats 1200000

def edgeVisits (t : ℕ) (f : ℤ → ℕ) :=
  visitsSum (pt (acceptZ 2) powerZ t) 10 6 f

def zeroVisit (x : ℤ) : ℕ := if x = 0 then 1 else 0

/-- No assertion about a point beyond the finite difference rows.
The failure counts also record which nodes the machine retains. -/
structure EdgeSigns : Prop where
  rows : SweepSigns (acceptZ 2) powerZ 10 6 21
  early : (∑ j ∈ Finset.range 20, edgeVisits (j+1) negative) = 159595
  nextNeg : edgeVisits 21 negative = 7926
  failures : ∀ t, 0 < t → t ≤ 21 → edgeVisits t zeroVisit = if t = 1 then 5 else 0

namespace EdgeSigns

theorem zeros (s : EdgeSigns) {t : ℕ} (pos : 0 < t) :
    edgeVisits t zeroVisit = if t = 1 then 5 else 0 := by
  by_cases small : t ≤ 21
  · exact s.failures t pos small
  have eq : edgeVisits t zeroVisit = edgeVisits 21 zeroVisit := by
    refine visitsSum_tail s.rows (by omega) zeroVisit ?_
    intro x y h
    rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩ <;>
      simp [zeroVisit, show x ≠ 0 by omega, show y ≠ 0 by omega]
  rw [eq, s.failures 21 (by decide) le_rfl, ite_eq_right (show t ≠ 1 by omega)] <;> rfl

theorem negatives (s : EdgeSigns) (n : ℕ) :
    Layout.gridVisits 2 n negative = 7926 * Layout.points 2 n + 1075 := by
  have point (t : ℕ) (ht : 21 ≤ t) : edgeVisits t negative = 7926 := by
    rw [← s.nextNeg]
    refine visitsSum_tail s.rows ht negative ?_
    intro x y h
    have sign : y < 0 ↔ x < 0 := by
      rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩ <;> omega
    simp only [negative, sign]
  have total (k : ℕ) :
      (∑ j ∈ Finset.range (20+k), edgeVisits (j+1) negative) = 7926 * (20+k) + 1075 := by
    induction k with
    | zero => exact s.early
    | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih, point (20+k+1) (by omega)]
      omega
  have bound : 20 ≤ Layout.points 2 n := by
    change 20 ≤ n+1+60555264
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le bound
  change (∑ j ∈ Finset.range (Layout.points 2 n), edgeVisits (j+1) negative) = _
  rw [hk]
  exact total k

end EdgeSigns

namespace SampleSweep.Segment

theorem edge_grid_step (s : EdgeSigns) (n : ℕ) :
    gridTicks 2 (n+1) + gridFixed 2 n =
      gridTicks 2 n + gridFixed 2 (n+1) + 11 * (7926 * Layout.points 2 n + 1075) +
        edgeVisits (Layout.points 2 n+1) (inspection (Layout.width 2 (n+1))) := by
  rw [gridTicks_succ, s.negatives] <;> rfl

end SampleSweep.Segment
end HasseCounting.Stack
