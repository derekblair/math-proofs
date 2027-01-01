import MathProofs.DyadicRank.MomentTwinValue

/-! Restrict the collision recursion to a finite pool of possible
images. Missing a single middle image kills the whole product. -/
noncomputable section
namespace DyadicRank.MomentDomain
open Finset Tape.Formula Sieve.Pinned
open MomentTwin (Expr contribution separate_iff)
open scoped Classical
variable {n p : ℕ} {R : Type} [CommRing R]

theorem product (z : Role p × Fin n → R) (S : Finset (Fin n))
    (w : Fin p → Fin n → Expr n p) (f : Fin p → Fin n) :
    (∏ i, masked z S (w i) (f i)) =
      if ∀ i, f i ∈ S then ∏ i, value z (w i (f i)) else 0 := by
  split
  next h => simp [masked,h]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by simp [masked,hi])

theorem restricted (z : Role p × Fin n → R) (S : Finset (Fin n))
    (u v : Fin n → Expr n p) (w : Fin p → Fin n → Expr n p) :
    value z (inject S (p+2) (MomentTwin.rows u v w)) =
      ∑ x, ∑ y, ∑ f : Fin p → Fin n,
        if x ∈ S ∧ y ∈ S ∧ ∀ i, f i ∈ S then contribution z u v w x y f else 0 := by
  rw [value_inject,injSum,sum_tuples]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_tuples]
  refine sum_congr rfl fun y _ => sum_congr rfl fun f _ => ?_
  simp only [separate_iff,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,MomentTwin.rows,contribution]
  rw [product z S w f]
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · by_cases hf : ∀ i, f i ∈ S
      · simp [masked,hx,hy,hf,mul_assoc]
      · simp [masked,hx,hy,hf]
    · simp [masked,hy]
  · simp [masked,hx]

end DyadicRank.MomentDomain
