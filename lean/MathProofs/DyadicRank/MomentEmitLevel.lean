import MathProofs.DyadicRank.MomentEmitDraft
import MathProofs.DyadicRank.MomentLevelBuild

/-! Fuse the instruction counter into both nested sums and the product.
The level sheets, reports and mask tests have the original semantics.
This file does not price producing the lists over which the sums run. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Finset
open Route (Input)
open MomentLevel (Sheet)
open MomentShore (eligibleAt child slates)
variable {n : ℕ} {I : Type} [DecidableEq I]
variable (N : Input n) (E : I → I → Prop)

def bottom (s : Finset (Fin n)) (A : Finset I) (M : I → Fin n → Prop) :
    Draft (I × Fin n) :=
  if A = ∅ then lit 1 else
  if A.card = 1 then total A (fun i => total (eligibleAt N E s M i) (fun x => input (i,x)))
  else lit 0

theorem bottom_ok (s : Finset (Fin n)) (A : Finset I) (M : I → Fin n → Prop) :
    Built (bottom N E s A M) (MomentShore.tip N E s A M) := by
  unfold bottom MomentShore.tip
  by_cases ha : A = ∅
  · rw [ite_eq_left ha,ite_eq_left ha]
    exact lit_ok 1
  rw [ite_eq_right ha,ite_eq_right ha]
  by_cases hc : A.card = 1
  · rw [ite_eq_left hc,ite_eq_left hc]
    refine total_ok A fun i => ?_
    refine total_ok _ fun x => ?_
    exact input_ok (i,x)
  rw [ite_eq_right hc,ite_eq_right hc]
  exact lit_ok 0

variable [Fintype I]

def grow : ℕ → List (Fin n) → (ℕ → Sheet n) → Finset I → (I → Fin n → Prop) →
    Draft (I × Fin n)
  | 0, vs, _, A, M => bottom N E vs.toFinset A M
  | d+1, vs, P, A, M =>
    if A = ∅ then lit 1 else
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let D := (P 0).read
    let Q := fun j => P (j+1)
    total A.powerset fun B =>
      total (slates D s t B (A \ B)) fun u =>
        pair true (grow d (left vs) Q B (child D E M t (A \ B) u))
          (grow d (right vs) Q (A \ B) (child D E M s B u))

set_option maxHeartbeats 800000 in
theorem grow_ok (d : ℕ) (vs : List (Fin n)) (P : ℕ → Sheet n)
    (A : Finset I) (M : I → Fin n → Prop) :
    Built (grow N E d vs P A M) (MomentLevel.assemble N E d vs P A M) := by
  induction d generalizing vs P A M with
  | zero => exact bottom_ok _ _ _ _ _
  | succ d ih =>
    rw [grow,MomentLevel.assemble]
    by_cases ha : A = ∅
    · rw [ite_eq_left ha,ite_eq_left ha]
      exact lit_ok 1
    · rw [ite_eq_right ha,ite_eq_right ha]
      refine total_ok A.powerset fun B => ?_
      refine total_ok _ fun u => ?_
      exact pair_ok true (ih _ _ _ _) (ih _ _ _ _)

def make (o : Order (Fin n)) (p : ℕ) (P : ℕ → Sheet n) :
    Draft (Sieve.Pinned.Role p × Fin n) :=
  if n = 0 then lit 0 else
    grow N (MomentShore.need p) (depth o) o.vertices P univ (fun _ _ => True)

theorem make_ok (o : Order (Fin n)) (p : ℕ) {P : ℕ → Sheet n}
    (h : MomentLevel.Covers N P (depth o) o.vertices) :
    Built (make N o p P) (MomentShore.program o N p) := by
  rw [← MomentLevel.compile_eq N o p h]
  unfold make MomentLevel.compile
  by_cases hn : n = 0
  · rw [ite_eq_left hn,ite_eq_left hn]
    exact lit_ok 0
  rw [ite_eq_right hn,ite_eq_right hn]
  exact grow_ok _ _ _ _ _ _ _

end DyadicRank.MomentEmit
