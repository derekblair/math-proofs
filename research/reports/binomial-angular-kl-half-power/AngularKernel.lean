import Mathlib

namespace BinomialAngularKL

open Real Set

/-- The exact logarithmic inequality used to lower-bound angular KL.
The affinity equals the cosine of the angular separation in dimension two. -/
theorem angle_sq_le_neg_two_log_cos {t : ℝ} (h₀ : 0 ≤ t) (ht : t < π/2) :
    t^2 ≤ -2 * log (cos t) := by
  let f := fun x : ℝ => -2*log (cos x)-x^2
  have hc : ∀ x ∈ Ico (0:ℝ) (π/2), 0 < cos x := by
    intro x hx
    exact cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos],hx.2⟩
  have hd (x : ℝ) (hx : x ∈ Ico (0:ℝ) (π/2)) :
      HasDerivAt f (-2 * (-sin x / cos x) - 2*x) x := by
    have h := ((((hasDerivAt_cos x).log (hc x hx).ne').const_mul (-2)).sub
      ((hasDerivAt_id x).pow 2))
    have hfun : ((fun y : ℝ => -2 * log (cos y)) - (id : ℝ → ℝ)^2) = f := by
      funext y
      rfl
    rw [hfun] at h
    simpa using h
  have hm : MonotoneOn f (Ico (0:ℝ) (π/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · refine (continuousOn_const.mul ((continuous_cos.continuousOn).log
          (fun x hx => (hc x hx).ne'))).sub ?_
      fun_prop
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv, neg_div, ← tan_eq_sin_div_cos]
      linarith [le_tan hx'.1 hx'.2]
  have h := hm (show (0:ℝ) ∈ Ico (0:ℝ) (π/2) from ⟨le_rfl,by positivity⟩)
    (show t ∈ Ico (0:ℝ) (π/2) from ⟨h₀,ht⟩) h₀
  simp [f] at h
  linarith

/-- A two-cell Jensen inequality for log, written as its tangent at the
weighted mean. Endpoints with zero weight may be removed separately. -/
theorem log_affinity_jensen {u v q : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q*log u + (1-q)*log v ≤ log (q*u+(1-q)*v) := by
  let s := q*u+(1-q)*v
  have hsq : 0 < s := by
    dsimp [s]
    rcases eq_or_lt_of_le hq with h | h
    · subst q
      simpa using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu)
        (mul_nonneg (sub_nonneg.mpr hq') hv.le)
  have hlogu := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hu hsq)) hq
  have hlogv := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hv hsq)) (sub_nonneg.mpr hq')
  rw [log_div hu.ne' hsq.ne'] at hlogu
  rw [log_div hv.ne' hsq.ne'] at hlogv
  have he : q*(u/s-1)+(1-q)*(v/s-1)=0 := by
    field_simp [hsq.ne']
    dsimp [s]
    ring
  change q*log u + (1-q)*log v ≤ log s
  linarith [add_le_add hlogu hlogv, mul_add (log s) q (1-q)]

#print axioms angle_sq_le_neg_two_log_cos
#print axioms log_affinity_jensen
end BinomialAngularKL
