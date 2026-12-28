import MathProofs.DyadicRank.StoredQuotProgram
import MathProofs.DyadicRank.MomentTwinValue

/-! A cell of the endpoint partition sums the original, loopless
assignment polynomial. A dense joint injection is one specification
of this cell, never needed as an intermediate value. -/
noncomputable section
namespace DyadicRank.StoredCover
open Finset Tape.Formula
open MomentTwin (Maps Plan)
open StoredJet (Site)
open Route (Input)
open Sieve.Pinned (term)
open StoredQuot (labels reps reps_spec stable)
variable {n p : ℕ} {N : Input n} {R : Type} [CommRing R]

def cell (N : Input n) (C : Maps n) (v : Site n p → R) (i j : Fin n) :=
  ∑ x ∈ univ.filter (fun x => C.left x = i),
    ∑ y ∈ univ.filter (fun y => C.right y = j), ∑ f : Fin p → Fin n, term N v x y f

theorem total (N B : Input n) (v : Site n p → R) :
    let C := labels B
    (∑ i ∈ (reps C.left).toFinset, ∑ j ∈ (reps C.right).toFinset, cell N C v i j) =
      StoredCut.polynomial N p R v := by
  let C := labels B
  have hl (x : Fin n) (_ : x ∈ univ) : C.left x ∈ (reps C.left).toFinset :=
    ((reps_spec _).2 _).mpr ((stable B).1 x)
  have hr (y : Fin n) (_ : y ∈ univ) : C.right y ∈ (reps C.right).toFinset :=
    ((reps_spec _).2 _).mpr ((stable B).2 y)
  dsimp only
  rw [StoredCut.apply_poly,← sum_fiberwise_of_maps_to hl]
  refine sum_congr rfl fun i _ => ?_
  unfold cell
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_fiberwise_of_maps_to hr _

theorem dense {P : Plan n} (h : P.Sound N) (C : Maps n) (v : Site n p → R)
    (i j : Fin n) (hl : P.left = C.left) (hr : P.right = C.right) :
    value v (P.part p (i,j)) = cell N C v i j := by
  rw [Plan.part,MomentTwin.inject_rows,cell,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split
  next hx =>
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split
    next hy =>
      have he : (i,j) = P.key x y := by simp [Plan.key,hl,hr,hx,hy]
      rw [he]
      exact sum_congr rfl fun f _ => h.on_key v x y f
    next hy =>
      have he : (i,j) ≠ P.key x y := by
        intro e
        have ht : P.right y = j := (congrArg Prod.snd e).symm
        exact hy ((congrFun hr y).symm.trans ht)
      exact sum_eq_zero fun f _ => P.off_key v _ x y f he
  next hx =>
    have he (y : Fin n) : (i,j) ≠ P.key x y := by
      intro e
      have ht : P.left x = i := (congrArg Prod.fst e).symm
      exact hx ((congrFun hl x).symm.trans ht)
    exact sum_eq_zero fun y _ => sum_eq_zero fun f _ => P.off_key v _ x y f (he y)

end DyadicRank.StoredCover
