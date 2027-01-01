import MathProofs.DyadicRank.StoredQuotBlocks

/-! The correction has one entry per vertex. Dropping the equal
representative pairs would also drop legitimate injections. -/
namespace DyadicRank.StoredQuot
open Finset
open Route (Input)
open StoredJet (Site)
variable {n p : ℕ} {N : Input n} {R : Type} [CommRing R]

theorem regroup (hn : ∀ x, x ∉ N x) (v : Site n p → R) :
    let C := labels N
    (∑ i ∈ (reps C.left).toFinset, ∑ j ∈ (reps C.right).toFinset, block N C v i j) =
      ∑ x, ∑ y, raw N v x y := by
  let C := labels N
  have hc : C.Valid N := by
    unfold C
    rw [labels_eq]
    exact MomentTwin.canonical_valid N
  have hl (x : Fin n) (_ : x ∈ univ) : C.left x ∈ (reps C.left).toFinset :=
    ((reps_spec _).2 _).mpr ((stable N).1 x)
  have hr (y : Fin n) (_ : y ∈ univ) : C.right y ∈ (reps C.right).toFinset :=
    ((reps_spec _).2 _).mpr ((stable N).2 y)
  dsimp only
  symm
  rw [← sum_fiberwise_of_maps_to hl]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,← sum_fiberwise_of_maps_to hr]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  unfold block weight
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [raw,transport hn hc x y,(mem_filter.mp hx).2,(mem_filter.mp hy).2]

theorem subtract_diagonal (N : Input n) (v : Site n p → R) :
    (∑ x, ∑ y, raw N v x y) - (∑ x, raw N v x x) = StoredCut.polynomial N p R v := by
  rw [StoredCut.apply_poly,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hs : raw N v x x = ∑ y, if x = y then raw N v x y else 0 := by simp
  rw [hs,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← StoredJet.pair]
  by_cases h : x = y <;> simp [raw,middle,StoredJet.ends,h]

end DyadicRank.StoredQuot
