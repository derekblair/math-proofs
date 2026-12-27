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

/-- Only the interior points before the sign rows need zero counts.
The first point has an explicit rejection witness. -/
structure EdgePass : Prop where
  rows : SweepSigns (acceptZ 2) powerZ 10 6 21
  clear : ∀ t, 2 ≤ t → t < 21 → edgeVisits t zeroVisit = 0

theorem EdgePass.zeros (s : EdgePass) {t : ℕ} (ht : 2 ≤ t) :
    edgeVisits t zeroVisit = 0 := by
  by_cases small : t < 21
  · exact s.clear t ht small
  have vanish (x y : ℤ) (h : 0 < x*y) : zeroVisit y = 0 := by
    have ne : y ≠ 0 := fun e => by simp [e] at h
    rw [zeroVisit, ite_eq_right ne]
  rw [edgeVisits, visitsSum_transfer s.rows (le_of_not_gt small) zeroVisit (fun _ => 0) vanish]
  unfold visitsSum
  exact Finset.sum_eq_zero fun _ _ => by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_zero]

/-- Only grid widening uses the numbers of negative determinants. -/
structure EdgeSigns : Prop where
  rows : SweepSigns (acceptZ 2) powerZ 10 6 21
  early : (∑ j ∈ Finset.range 20, edgeVisits (j+1) negative) = 159595
  nextNeg : edgeVisits 21 negative = 7926

namespace EdgeSigns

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
