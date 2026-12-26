import Mathlib

namespace ActiveCompressionArithmetic
open Finset

/-- Termwise buffer replacement only pays for strict moves. Stationary
    live factors retain their original multiplicity, however long the word. -/
theorem bounded_replacements {ι : Type*} [DecidableEq ι]
    (s moves : Finset ι) (a b : ι → ℕ) (C : ℕ)
    (hmove : ∀ i ∈ s, i ∈ moves → a i ≤ C*b i)
    (hstay : ∀ i ∈ s, i ∉ moves → a i ≤ b i) :
    (∏ i ∈ s, a i) ≤ C^(s.filter (· ∈ moves)).card * (∏ i ∈ s, b i) := by
  classical
  calc
    _ ≤ ∏ i ∈ s, (if i ∈ moves then C else 1) * b i := by
      apply Finset.prod_le_prod
      intro i hi
      by_cases hj : i ∈ moves
      · simpa [hj] using hmove i hi hj
      · simpa [hj] using hstay i hi hj
    _ = _ := by rw [Finset.prod_mul_distrib, ← Finset.prod_filter]; simp

/-- Spacing is not cosmetic: the exact same middle buffer may change a
    linear path count to a quadratic one when there is no original gap. -/
theorem unspaced_exceeds (C H : ℕ) (hH : 6*C+1 ≤ H) (h : 2 ≤ H) :
    C*(4*H+4) < 2*H^2 := by
  have h₁ := Nat.mul_le_mul_right H hH
  have h₂ := Nat.mul_le_mul_left C (show 4 ≤ 2*H by omega)
  nlinarith

#print axioms bounded_replacements
#print axioms unspaced_exceeds
end ActiveCompressionArithmetic
