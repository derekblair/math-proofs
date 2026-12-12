import Mathlib

namespace HarmonicArithmetic
open Finset

/-- Weighted Cauchy inequality for the globally cubic square example. -/
theorem weighted_squares {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, x i)^2 ≤
      (∑ i ∈ s, w i * (x i)^2) * (∑ i ∈ s, 1 / w i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i) * x i) (fun i => 1 / Real.sqrt (w i))
  have h1 : ∀ i ∈ s, Real.sqrt (w i) * x i * (1 / Real.sqrt (w i)) = x i := by
    intro i hi
    field_simp [ne_of_gt (Real.sqrt_pos_of_pos (hw i hi))]
  have h2 : ∀ i ∈ s, (Real.sqrt (w i) * x i)^2 = w i * (x i)^2 := by
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  have h3 : ∀ i ∈ s, (1 / Real.sqrt (w i))^2 = 1 / w i := by
    intro i hi
    rw [div_pow, one_pow, Real.sq_sqrt (hw i hi).le]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3] at h
  exact h

#print axioms weighted_squares
end HarmonicArithmetic
