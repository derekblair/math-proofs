import Mathlib

namespace ThresholdArithmetic

/-- Sorting two columns increases their high maximum only at the
    expense of the low one. -/
theorem compressed_sum (a b high low : ℝ)
    (h₁ : high ≤ max a b) (h₂ : low ≤ min a b) :
    high+low ≤ a+b := by
  have H := add_le_add h₁ h₂
  rwa [max_add_min] at H

/-- Endpoint rounding preserves one zero probability and increases the
    other in expectation because reciprocal is convex. -/
theorem reciprocal_chord (l h t : ℝ)
    (hl : 0 < l) (hh : 0 < h) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/(t*l+(1-t)*h) ≤ t/l+(1-t)/h := by
  let x := t*l+(1-t)*h
  have hx : 0 < x := by
    dsimp [x]
    by_cases h0 : t = 0
    · simp [h0,hh]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ht (Ne.symm h0)) hl)
        (mul_nonneg (sub_nonneg.mpr ht') hh.le)
  change 1/x ≤ t/l+(1-t)/h
  have heq : t/l+(1-t)/h-1/x = t*(1-t)*(h-l)^2/(l*h*x) := by
    field_simp [hl.ne',hh.ne',hx.ne']
    dsimp [x]
    ring
  have H : 0 ≤ t*(1-t)*(h-l)^2/(l*h*x) := by
    exact div_nonneg
      (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hl.le hh.le) hx.le)
  rw [← heq] at H
  linarith

#print axioms compressed_sum
#print axioms reciprocal_chord
end ThresholdArithmetic

namespace ThresholdArithmetic

/-- A modular feasible vector's tight rank sets are closed under union
    whenever rank is submodular. -/
theorem tight_union (xa xb xu xi ra rb ru ri : ℝ)
    (hmod : xu+xi = xa+xb) (hsub : ru+ri ≤ ra+rb)
    (ha : xa = ra) (hb : xb = rb) (hu : xu ≤ ru) (hi : xi ≤ ri) :
    xu=ru ∧ xi=ri := by
  constructor <;> linarith

theorem rational_nonmatroid_separator :
    ((1-(1-7/10)^2)^2 : ℚ) = 8281/10000 ∧
    (3/4 : ℚ) < 8281/10000 ∧ ((7/10)^2 : ℚ) < 1/2 := by
  norm_num

#print axioms tight_union
#print axioms rational_nonmatroid_separator
end ThresholdArithmetic
