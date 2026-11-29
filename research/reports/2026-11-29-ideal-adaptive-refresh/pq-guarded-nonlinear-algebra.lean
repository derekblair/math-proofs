import Mathlib

namespace GuardedNonlinear
open scoped BigOperators

theorem mixture {ι : Type*} [Fintype ι] (w a : ι → ℝ) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, |a i| ≤ ε)
    (h1 : (∑ i, w i) = 1) : |∑ i, w i * a i| ≤ ε := by
  calc
    |∑ i, w i * a i| ≤ ∑ i, |w i*a i| :=
      Finset.abs_sum_le_sum_abs (fun i => w i*a i) Finset.univ
    _ ≤ ∑ i, w i*ε := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (ha i) (hw i)
    _ = ε := by rw [← Finset.sum_mul, h1, one_mul]

theorem cubePolar {K : Type*} [Field K] [CharP K 2] (x h : K) :
    (x+h)^3 - x^3 - h^3 = h*x^2+h^2*x := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have h3 : (3:K)=1 := by linear_combination h2
  linear_combination ((h*x^2+h^2*x) * h3)

def K : Nat := 100*15*8759*2^256
theorem bitMargin :
    K<2^280 ∧ 2^512-1≤K*(2^233-1) ∧ (281:Nat)≤512 ∧ 512≤2*281 ∧
    Nat.Coprime 3 (2^281-1) := by decide +kernel
end GuardedNonlinear

#print axioms GuardedNonlinear.mixture
#print axioms GuardedNonlinear.cubePolar
#print axioms GuardedNonlinear.bitMargin
