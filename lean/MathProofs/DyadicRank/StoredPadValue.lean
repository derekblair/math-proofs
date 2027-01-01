import MathProofs.DyadicRank.StoredPadRows

/-! All terms with an extra endpoint vanish. The independent product
may repeat the anchor arbitrarily often, even in small characteristic. -/
noncomputable section
namespace DyadicRank.StoredPad
open Tape (Formula)
open Tape.Formula (value)
open StoredJet (Site ends independent)
open Sieve.Pinned (allowed)
variable {n p : ℕ} {R : Type} [CommRing R]

theorem middle_prod (N : Route.Input n) (a x y : Fin n) (v : Site n p → R)
    (j : ℕ) (zs : List (Fin n → Formula (Site n p))) (hz : zs.length ≤ j) :
    (∏ i, weight v (allowed (hostList N a) (old x) (old y)) (middle a j zs i)) =
      independent (allowed N x y) (zs.map fun z t => value v (z t)) := by
  induction j generalizing zs with
  | zero =>
    have he : zs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hz)
    simp [he,independent]
  | succ j ih =>
    cases zs with
    | nil => simp [middle,marker_sum,independent]
    | cons z zs =>
      have ht := ih zs (Nat.le_of_succ_le_succ hz)
      rw [Fin.prod_univ_succ]
      simp only [middle,Fin.cons_zero,Fin.cons_succ,extend_sum,ht,independent,
        List.map_cons,List.prod_cons]

theorem padded_eq (N : Route.Input n) (a : Fin n) (v : Site n p → R)
    (zs : List (Fin n → Formula (Site n p))) (hz : zs.length ≤ p) :
    StoredBuild.freeTerm (hostList N a) (fun i => value v (inputs a zs i)) =
      StoredCut.leafSum N v (zs.map fun z t => value v (z t)) := by
  let u := fun i => value v (inputs a zs i)
  let f := fun x y => ends u x y * ∏ i : Fin p,
    weight v (allowed (hostList N a) x y) (middle a p zs i)
  have hl (x : Fin n) (y : Fin (n+n)) : f (extra x) y = 0 := by
    simp [f,ends,u,inputs,extend_extra,value]
  have hr (x : Fin (n+n)) (y : Fin n) : f x (extra y) = 0 := by
    simp [f,ends,u,inputs,extend_extra,value]
  have ho (x y : Fin n) : ends u (old x) (old y) = ends v x y := by
    simp only [ends,ne_eq,old_injective.eq_iff,u,inputs,extend_old,value]
  rw [StoredBuild.free_eq,StoredCut.leafSum]
  change (∑ x, ∑ y, f x y) = _
  rw [sum_sides]
  simp only [hl,Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_sides]
  simp only [hr,Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold f
  rw [ho,middle_prod N a x y v p zs hz]

end DyadicRank.StoredPad
