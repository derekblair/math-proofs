import Mathlib

namespace MultiBlockArithmetic

open Finset

/-- One atom in each uniform-margin branch is bounded by the corresponding
    marginal mass. Summing branches retains exactly this bound. -/
theorem atom_bound {ι : Type*} (s : Finset ι) (w total : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, w i ≤ C * total i) (ht : ∑ i ∈ s, total i = 1) :
    ∑ i ∈ s, w i ≤ C := by
  calc
    _ ≤ ∑ i ∈ s, C * total i := Finset.sum_le_sum h
    _ = _ := by rw [← Finset.mul_sum, ht, mul_one]

/-- The Fourier tables in the one-reveal construction are nonnegative
    when lambda covers the sum of assigned unsigned coefficients. -/
theorem character_table_nonneg {ι : Type*} (s : Finset ι)
    (a x : ι → ℝ) (l : ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hx : ∀ i ∈ s, -1 ≤ x i) (hl : ∑ i ∈ s, a i ≤ l) :
    0 ≤ l + ∑ i ∈ s, a i * x i := by
  have H : -(∑ i ∈ s, a i) ≤ ∑ i ∈ s, a i * x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i hi => by
      simpa using mul_le_mul_of_nonneg_left (hx i hi) (ha i hi))
  linarith

/-- The binomial likelihood-ratio successive multiplier is monotone in h. -/
theorem binomial_ratio_mono (n k h : ℝ) (hk : h+1 < k) (hn : k ≤ n) :
    (n-h)/(k-h) ≤ (n-(h+1))/(k-(h+1)) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

#print axioms atom_bound
#print axioms character_table_nonneg
#print axioms binomial_ratio_mono
end MultiBlockArithmetic
