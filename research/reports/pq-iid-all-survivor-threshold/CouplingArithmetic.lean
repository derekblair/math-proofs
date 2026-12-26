import Mathlib

namespace CouplingArithmetic
open Finset

/-- One-variable transport preserves an exactly uniform marginal under
a doubly stochastic relabeling. -/
theorem uniform_transport {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (c : ℝ)
    (hK : ∀ j, ∑ i, K i j = 1) (j : ι) :
    ∑ i, c * K i j = c := by
  rw [← mul_sum, hK, mul_one]

/-- The residual power after selecting the global maximum is adequate
for the (n−1,k−1) induction. -/
theorem residual_power (k n : ℝ) (hk : k ≤ n) (hn : 1 < n) :
    (k-1)/(n-1) ≤ k/n := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n-1 := by linarith
  rw [div_le_div_iff₀ hn₁ hn₀]
  nlinarith

/-- The exact real-power threshold is equivalent to a rational
integer-power comparison. -/
theorem compare_power (a b : ℝ) {n k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 < n) :
    a ≤ b ^ ((k:ℝ)/(n:ℝ)) ↔ a^n ≤ b^k := by
  have hnn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hval : (b ^ ((k:ℝ)/(n:ℝ)))^n = b^k := by
    have H : (k:ℝ)/(n:ℝ)*(n:ℝ) = (k:ℝ) := div_mul_cancel₀ _ hnn
    calc
      _ = (b ^ ((k:ℝ)/(n:ℝ))) ^ (n:ℝ) := by rw [Real.rpow_natCast]
      _ = b ^ (((k:ℝ)/(n:ℝ))*(n:ℝ)) := (Real.rpow_mul hb _ _).symm
      _ = _ := by rw [H, Real.rpow_natCast]
  have hR : 0 ≤ b ^ ((k:ℝ)/(n:ℝ)) := Real.rpow_nonneg hb _
  rw [← hval]
  exact (pow_le_pow_iff_left₀ ha hR hn.ne').symm

#print axioms uniform_transport
#print axioms residual_power
#print axioms compare_power
end CouplingArithmetic
