import Mathlib

open scoped BigOperators
open Finset Nat
namespace WilsonLift

variable {p : ℕ} [Fact p.Prime]

/-- The two reflected factorials convert a numerator into a unit
denominator with a sign determined by the total degree. -/
theorem reflected_product {j : ℕ} (hj : j < p) :
    ((Nat.factorial j : ℕ) : ZMod p) * ((Nat.factorial (p-1-j) : ℕ) : ZMod p) = (-1)^(j+1) := by
  have hx : j ≤ p-1 := by omega
  have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.factorial_mul_descFactorial hx)
  change (((Nat.factorial (p-1-j) * (p-1).descFactorial j : ℕ)) : ZMod p) =
    ((Nat.factorial (p-1) : ℕ) : ZMod p) at h
  rw [Nat.cast_mul, ZMod.cast_descFactorial (by omega), ZMod.wilsons_lemma] at h
  let a : ZMod p := (-1)^j
  have b : a*a=1 := by
    dsimp [a]
    rw [← mul_pow]
    simp
  have t : a * (((Nat.factorial j : ℕ) : ZMod p) * ((Nat.factorial (p-1-j) : ℕ) : ZMod p)) = -1 := by
    calc
      a * (((Nat.factorial j : ℕ) : ZMod p) * ((Nat.factorial (p-1-j) : ℕ) : ZMod p)) =
          ((Nat.factorial (p-1-j) : ℕ) : ZMod p) * (a * ((Nat.factorial j : ℕ) : ZMod p)) := by ring
      _ = -1 := h
  rw [pow_succ]
  change ((Nat.factorial j : ℕ) : ZMod p) * ((Nat.factorial (p-1-j) : ℕ) : ZMod p) = a * (-1)
  rw [← t, ← mul_assoc, b, one_mul]

theorem reflected_inverse {j : ℕ} (hj : j < p) :
    ((Nat.factorial j : ℕ) : ZMod p) = (-1)^(j+1) * ((Nat.factorial (p-1-j) : ℕ) : ZMod p)⁻¹ := by
  have h := reflected_product (p:=p) hj
  have nz : ((Nat.factorial (p-1-j) : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h.symm
  calc
    ((Nat.factorial j : ℕ) : ZMod p) =
        (((Nat.factorial j : ℕ) : ZMod p) * ((Nat.factorial (p-1-j) : ℕ) : ZMod p)) * ((Nat.factorial (p-1-j) : ℕ) : ZMod p)⁻¹ := by
      rw [mul_assoc,mul_inv_cancel₀ nz,mul_one]
    _ = (-1)^(j+1) * ((Nat.factorial (p-1-j) : ℕ) : ZMod p)⁻¹ := by rw [h]

theorem reflected_prod {ι : Type*} [Fintype ι] (m : ι → ℕ) (h : ∀ i, m i < p) :
    (∏ i, ((Nat.factorial (m i) : ℕ) : ZMod p)) =
    (-1)^((∑ i, m i)+Fintype.card ι) * ∏ i, ((Nat.factorial (p-1-m i) : ℕ) : ZMod p)⁻¹ := by
  simp_rw [reflected_inverse (p:=p) (h _)]
  rw [Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  simp [Finset.sum_add_distrib]

#print axioms reflected_product
#print axioms reflected_inverse
#print axioms reflected_prod
end WilsonLift
