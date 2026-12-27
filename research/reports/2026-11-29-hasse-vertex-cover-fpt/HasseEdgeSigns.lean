import HasseEdgeSelections
import HasseEdgeOrientations

/-! Finite obligations for the h = 2 grid, shared by every label count.
A grid increment needs only these signs and inspections at the new point.
The absolute inspection sum on the first grid remains a separate problem. -/
namespace HasseCounting.Stack
open Grid Minor Odometer
set_option maxHeartbeats 1200000

def edgeVisits (t : ℕ) (f : ℤ → ℕ) :=
  visitsSum (pt (acceptZ 2) powerZ t) 10 6 f

def zeroVisit (x : ℤ) : ℕ := if x = 0 then 1 else 0

/-- The remaining retention certificate from tranche 53. -/
def EdgePass : Prop :=
  ∀ w : List ℕ, w.length = 16 → (∀ d ∈ w, d < 2) →
    2 < (picks w 0 10).length → (picks w 0 10).length = (picks w 10 6).length →
    RoundSigns (acceptZ 2) powerZ 10 6 21 w ∧
    ∀ t, 2 ≤ t → t < 21 →
      ((roundValues (pt (acceptZ 2) powerZ t) 10 6 w).map zeroVisit).sum = 0

private theorem edge_round (w : List ℕ) (same : (picks w 0 10).length = (picks w 10 6).length)
    (curves : GridCurve (picks w 0 10).length
        (fun t => sub (pt (acceptZ 2) powerZ t) (picks w 10 6) (picks w 0 10)) ∧
      ∀ k ∈ skips w 10 6, GridCurve ((picks w 0 10).length+1)
        (fun t => augSub (pt (acceptZ 2) powerZ t) (picks w 10 6) (picks w 0 10) k)) :
    RoundSigns (acceptZ 2) powerZ 10 6 21 w ∧
      ∀ t, 2 ≤ t → ((roundValues (pt (acceptZ 2) powerZ t) 10 6 w).map zeroVisit).sum = 0 := by
  obtain ⟨raw, aug⟩ := curves
  refine ⟨fun _ => ⟨fun _ => raw.2, fun k hk => (aug k hk).2⟩, fun t ht => ?_⟩
  rw [List.sum_eq_zero_iff]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  simp only [roundValues, ite_eq_left same] at hx
  rcases List.mem_append.mp hx with left | right
  · split at left
    · simp at left
    rw [List.mem_singleton] at left
    rw [left, zeroVisit]
    exact ite_eq_right (raw.1 t ht)
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp right
    rw [zeroVisit]
    exact ite_eq_right ((aug k hk).1 t ht)

theorem edge_pass : EdgePass := by
  intro w len bits large same
  obtain ⟨signs, clear⟩ := edge_round w same (edge_large_round w len bits large same)
  exact ⟨signs, fun t ht _ => clear t ht⟩

theorem edge_sweep_signs : SweepSigns (acceptZ 2) powerZ 10 6 21 := by
  intro j _
  let w := unrank 2 16 (2^16-1-j)
  have len : w.length = 16 := length_unrank _ _ _
  have bits : ∀ d ∈ w, d < 2 := unrank_lt (by decide) _ _
  by_cases same : (picks w 0 10).length = (picks w 10 6).length
  · by_cases small : (picks w 0 10).length ≤ 2
    · exact (edge_round w same
        (edge_small_round 10 w len bits small (edge_selections le_rfl w small) same)).1
    exact (edge_pass w len bits (lt_of_not_ge small) same).1
  · exact fun h => (same h).elim

theorem edge_small_zeros (t : ℕ) (ht : 2 ≤ t) (w : List ℕ)
    (len : w.length = 16) (bits : ∀ d ∈ w, d < 2) (size : (picks w 0 10).length ≤ 2) :
    ((roundValues (pt (acceptZ 2) powerZ t) 10 6 w).map zeroVisit).sum = 0 := by
  by_cases same : (picks w 0 10).length = (picks w 10 6).length
  · exact (edge_round w same
      (edge_small_round 10 w len bits size (edge_selections le_rfl w size) same)).2 t ht
  · simp [roundValues, same]

theorem EdgePass.zeros (s : EdgePass) {t : ℕ} (ht : 2 ≤ t) :
    edgeVisits t zeroVisit = 0 := by
  unfold edgeVisits visitsSum
  refine Finset.sum_eq_zero fun j _ => ?_
  let w := unrank 2 16 (2^16-1-j)
  have len : w.length = 16 := length_unrank _ _ _
  have bits : ∀ d ∈ w, d < 2 := unrank_lt (by decide) _ _
  change ((roundValues (pt (acceptZ 2) powerZ t) 10 6 w).map zeroVisit).sum = 0
  by_cases small : (picks w 0 10).length ≤ 2
  · exact edge_small_zeros t ht w len bits small
  by_cases same : (picks w 0 10).length = (picks w 10 6).length
  · obtain ⟨rows, clear⟩ := s w len bits (lt_of_not_ge small) same
    by_cases early : t < 21
    · exact clear t ht early
    have vanish (x y : ℤ) (h : 0 < x*y) : zeroVisit y = 0 := by
      have ne : y ≠ 0 := fun e => by simp [e] at h
      rw [zeroVisit, ite_eq_right ne]
    rw [roundValues_transfer rows (le_of_not_gt early) zeroVisit (fun _ => 0) vanish]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_zero]
  · simp [roundValues, same]

/-- Only grid widening uses the numbers of negative determinants. -/
structure EdgeSigns : Prop where
  early : (∑ j ∈ Finset.range 20, edgeVisits (j+1) negative) = 159595
  nextNeg : edgeVisits 21 negative = 7926

namespace EdgeSigns

theorem negatives (s : EdgeSigns) (n : ℕ) :
    Layout.gridVisits 2 n negative = 7926 * Layout.points 2 n + 1075 := by
  have point (t : ℕ) (ht : 21 ≤ t) : edgeVisits t negative = 7926 := by
    rw [← s.nextNeg]
    refine visitsSum_tail edge_sweep_signs ht negative ?_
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
