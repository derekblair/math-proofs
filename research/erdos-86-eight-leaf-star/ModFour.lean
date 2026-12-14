import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace ModFour

theorem half_row_sum {ι : Type*} (S : Finset ι) (m b : ι → ℤ) (k c : ℤ)
    (hrow : (∑ i ∈ S, m i) = 2 * k)
    (heq : (∑ i ∈ S, m i * (1 - 2 * b i)) = 2 * c) :
    (∑ i ∈ S, m i * b i) = k - c := by
  have hh : (∑ i ∈ S, m i * (1 - 2 * b i)) =
      (∑ i ∈ S, m i) - 2 * (∑ i ∈ S, m i * b i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hh, hrow] at heq
  omega

theorem anomaly_unsigned (a c : ℤ) (h : c = a ∨ c = -a) :
    c % 2 = a % 2 := by omega

theorem exact_local_field {q neg a : ℤ} (ha : a = 0 ∨ a = 1) :
    8 - q - 2 * neg = 2 + q % 2 + a * (2 - 4 * (q % 2)) ↔
      neg = 3 - (q+1)/2 - a * (1-2*(q%2)) := by
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases ha with h|h <;> rcases hq with k|k <;> rw [h,k] <;> omega

#print axioms exact_local_field
#print axioms half_row_sum
#print axioms anomaly_unsigned
end ModFour
