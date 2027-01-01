import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

open scoped BigOperators Nat

namespace CoMoMDuality

variable {ι : Type*} [Fintype ι]

def weight (a : ι → ℕ) : ℕ := ∏ i, (a i)!

def chooseProd (a b : ι → ℕ) : ℕ := ∏ i, (a i).choose (b i)

theorem weightChoose (a b : ι → ℕ) (h : b ≤ a) :
    (chooseProd a b * weight b) * weight (fun i => a i - b i) = weight a := by
  unfold chooseProd weight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact Nat.choose_mul_factorial_mul_factorial (h i)

theorem scalarNat (a b : ι → ℕ) (h : b ≤ a) :
    (chooseProd a b * weight b) * (∑ i, (a i - b i))! =
      Nat.multinomial Finset.univ (fun i => a i - b i) * weight a := by
  rw [← Nat.multinomial_spec (s := Finset.univ) (f := fun i => a i - b i)]
  change (chooseProd a b * weight b) *
      (weight (fun i => a i - b i) * Nat.multinomial Finset.univ (fun i => a i - b i)) = _
  rw [← mul_assoc, weightChoose a b h, mul_comm]

noncomputable def shiftCoeff (D : ι → ℚ) (a b : ι → ℕ) (j : ℕ) : ℚ :=
  if b ≤ a ∧ (∑ i, (a i - b i)) = j then
    (chooseProd a b : ℚ) * ∏ i, D i ^ (a i - b i)
  else 0

noncomputable def restrictCoeff (D : ι → ℚ) (b : ι → ℕ) (j : ℕ) (a : ι → ℕ) : ℚ :=
  if b ≤ a ∧ (∑ i, (a i - b i)) = j then
    (Nat.multinomial Finset.univ (fun i => a i - b i) : ℚ) * ∏ i, D i ^ (a i - b i)
  else 0

/-- The two substitution matrices are transposes after scaling the monomial
pairings by component factorials (with the additional t factorial). -/
theorem scalarAdjoint (D : ι → ℚ) (a b : ι → ℕ) (j : ℕ) :
    shiftCoeff D a b j * ((weight b : ℚ) * ((j)! : ℚ)) =
      restrictCoeff D b j a * (weight a : ℚ) := by
  classical
  by_cases h : b ≤ a ∧ (∑ i, (a i - b i)) = j
  · simp only [shiftCoeff, restrictCoeff, ite_eq_left h]
    have he := congrArg (fun z : ℕ => (z : ℚ)) (scalarNat a b h.1)
    simp only [Nat.cast_mul] at he
    rw [h.2] at he
    calc
      _ = (((chooseProd a b : ℚ) * (weight b : ℚ)) * ((j)! : ℚ)) *
          ∏ i, D i ^ (a i - b i) := by ring
      _ = _ := by rw [he]; ring
  · simp [shiftCoeff, restrictCoeff, h]

theorem finiteAdjoint
    {P Q : Type*} [Fintype P] [Fintype Q]
    (a : P → ι → ℕ) (b : Q → ι → ℕ) (j : Q → ℕ)
    (D : ι → ℚ) (H : P → ℚ) (F : Q → ℚ) :
    (∑ q, (∑ p, shiftCoeff D (a p) (b q) (j q) * H p) * F q *
      ((weight (b q) : ℚ) * ((j q)! : ℚ))) =
    ∑ p, H p * (∑ q, restrictCoeff D (b q) (j q) (a p) * F q) *
      (weight (a p) : ℚ) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  calc
    _ = (shiftCoeff D (a p) (b q) (j q) *
        ((weight (b q) : ℚ) * ((j q)! : ℚ))) * (H p * F q) := by ring
    _ = _ := by rw [scalarAdjoint]; ring

/-- Positive factorial rescaling does not affect injectivity.  Both index
types have been identified with one finite square index type. -/
theorem primalInjectiveOfAdjoint {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℚ) (wa wb : I → ℚ)
    (ha : ∀ p, wa p ≠ 0) (hb : ∀ q, wb q ≠ 0)
    (h : ∀ p q, A q p * wb q = B p q * wa p)
    (dualInj : Function.Injective B.mulVec) : Function.Injective A.mulVec := by
  have ht : Function.Injective (Matrix.transpose A).mulVec := by
    intro v w hEq
    have hx (u : I → ℚ) (p : I) :
        (Matrix.transpose A).mulVec u p =
          wa p * B.mulVec (fun q => u q / wb q) p := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have he := congrArg (fun z : ℚ => z * (u q / wb q)) (h p q)
      calc
        _ = (A q p * wb q) * (u q / wb q) := by field_simp [hb q]
        _ = _ := by rw [he]; ring
    have hh : B.mulVec (fun q => v q / wb q) =
        B.mulVec (fun q => w q / wb q) := by
      funext p
      have hh := congrFun hEq p
      rw [hx v p, hx w p] at hh
      exact mul_left_cancel₀ (ha p) hh
    have hv := dualInj hh
    funext q
    have he := congrFun hv q
    exact (div_left_inj' (hb q)).mp he
  rw [Matrix.mulVec_injective_iff_isUnit] at ht ⊢
  simpa using ht

/-- A station coefficient multiplies both entries of the adjoint pair. -/
theorem stationEntryAdjoint (D : ι → ℚ) (c : ℚ)
    (a b : ι → ℕ) (j : ℕ) :
    (c * shiftCoeff D a b j) * ((weight b : ℚ) * ((j)! : ℚ)) =
      (c * restrictCoeff D b j a) * (weight a : ℚ) := by
  rw [mul_assoc, scalarAdjoint, ← mul_assoc]

end CoMoMDuality

#print axioms CoMoMDuality.scalarAdjoint

#print axioms CoMoMDuality.finiteAdjoint

#print axioms CoMoMDuality.primalInjectiveOfAdjoint
#print axioms CoMoMDuality.stationEntryAdjoint
