import Mathlib

open Real Set

namespace AgrawalIV1

private theorem interval_mono_of_derivative_nonneg {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, 0 ≤ g t) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    exact hg x (interior_subset hx)

private theorem interval_anti_of_derivative_nonpos {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, g t ≤ 0) : AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    exact hg x (interior_subset hx)

noncomputable def angularPoissonH (v : ℝ) : ℝ := 1-v^2+2*v^2*log v

private noncomputable def angularA (v : ℝ) : ℝ := v^2-4*v+2*log v+3

private noncomputable def angularD (v : ℝ) : ℝ :=
  (v^3-6*v^2+6*v*log v+3*v+2)/3

private theorem angularA_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt angularA (2*(v-1)^2/v) v := by
  have h := hasDerivAt_id v
  convert ((((h.pow 2).sub (h.const_mul 4)).add ((hasDerivAt_log hv.ne').const_mul 2)).add_const 3) using 1
  · rfl
  · simp only [id_eq]; field_simp; ring

private theorem angularD_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt angularD (angularA v) v := by
  have h := hasDerivAt_id v
  have hl := hasDerivAt_log hv.ne'
  convert ((((((h.pow 3).sub ((h.pow 2).const_mul 6)).add
    ((h.const_mul 6).mul hl)).add (h.const_mul 3)).add_const 2).div_const 3) using 1
  · rfl
  · simp only [angularA,id_eq]; field_simp; ring

/-- A stronger polynomial minorant of the centered angular Poisson
kernel. It avoids logarithms in the subsequent quadrature. -/
theorem angularPoissonH_quartic {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    2*(1-v)^2-(2/3)*(1-v)^3-(1/3)*(1-v)^4 ≤ angularPoissonH v := by
  rcases eq_or_lt_of_le hv with hz | hp
  · rw [← hz]
    norm_num [angularPoissonH]
  have hA (x : ℝ) (hx : x ∈ Icc v 1) : angularA x ≤ 0 := by
    have hm := interval_mono_of_derivative_nonneg (a:=v) (b:=1)
      (fun t ht => angularA_deriv (hp.trans_le ht.1))
      (fun t ht => div_nonneg (by positivity) (hp.trans_le ht.1).le)
    have h := hm hx ⟨hv',le_rfl⟩ hx.2
    norm_num [angularA] at h ⊢
    exact h
  have hM := interval_anti_of_derivative_nonpos (a:=v) (b:=1)
    (fun t ht => angularD_deriv (hp.trans_le ht.1)) hA
  have h := hM ⟨le_rfl,hv'⟩ ⟨hv',le_rfl⟩ hv'
  have hD0 : 0 ≤ angularD v := by
    norm_num [angularD] at h ⊢
    exact h
  unfold angularPoissonH
  have hE : (1-v^2+2*v^2*log v) -
      (2*(1-v)^2-(2/3)*(1-v)^3-(1/3)*(1-v)^4) = v*angularD v := by
    unfold angularD
    ring
  linarith only [hE,mul_nonneg hv hD0]

theorem cubic_le_angular_quartic {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (2-t)*t^2 ≤ 2*t^2-(2/3)*t^3-(1/3)*t^4 := by
  nlinarith only [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht')]

private theorem angularCos_pos {t : ℝ} (ht : 0 ≤ t) (ht' : t < π/2) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨(show -(π/2) < 0 by linarith [Real.pi_pos]).trans_le ht, ht'⟩

private theorem angularTan_deriv {t : ℝ} (hc : cos t ≠ 0) :
    HasDerivAt tan (1+(tan t)^2) t := by
  convert Real.hasDerivAt_tan hc using 1
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem angularTan_ge (t : ℝ) (ht : 0 ≤ t) (ht' : t < π/2) : t ≤ tan t := by
  have hh := interval_mono_of_derivative_nonneg (a:=0) (b:=t)
    (f:=fun x => tan x-x) (g:=fun x => (tan x)^2) (by
      intro x hx
      convert (angularTan_deriv (angularCos_pos hx.1 (hx.2.trans_lt ht')).ne').sub
        (hasDerivAt_id x) using 1
      · rfl
      · ring) (fun _ _ => sq_nonneg _)
  have h := hh ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  simp at h
  linarith

theorem angularTan_ge_cubic (t : ℝ) (ht : 0 ≤ t) (ht' : t < π/2) :
    t+t^3/3 ≤ tan t := by
  have hh := interval_mono_of_derivative_nonneg (a:=0) (b:=t)
    (f:=fun x => tan x-x-x^3/3) (g:=fun x => (tan x)^2-x^2) (by
      intro x hx
      have hid := hasDerivAt_id x
      convert ((angularTan_deriv (angularCos_pos hx.1 (hx.2.trans_lt ht')).ne').sub hid).sub
        ((hid.pow 3).div_const 3) using 1
      · rfl
      · simp [id_eq] <;> ring) (by
      intro x hx
      exact sub_nonneg.2 (pow_le_pow_left₀ hx.1 (angularTan_ge x hx.1 (hx.2.trans_lt ht')) _))
  have h := hh ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  norm_num at h
  linarith

/-- Analytic quartic endpoint exponent used in the joint angular bound. -/
theorem angular_neg_log_cos_quartic (t : ℝ) (ht : 0 ≤ t) (ht' : t < π/2) :
    t^2+t^4/6 ≤ -2*log (cos t) := by
  have hh := interval_mono_of_derivative_nonneg (a:=0) (b:=t)
    (f:=fun x => -2*log (cos x)-x^2-x^4/6)
    (g:=fun x => 2*(tan x-x-x^3/3)) (by
      intro x hx
      have hid := hasDerivAt_id x
      have hlog := (Real.hasDerivAt_cos x).log (angularCos_pos hx.1 (hx.2.trans_lt ht')).ne'
      convert (((hlog.const_mul (-2)).sub (hid.pow 2)).sub ((hid.pow 4).div_const 6)) using 1
      · rfl
      · simp [id_eq,Real.tan_eq_sin_div_cos] <;> ring) (by
      intro x hx
      linarith only [angularTan_ge_cubic x hx.1 (hx.2.trans_lt ht')])
  have h := hh ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  norm_num at h
  linarith

noncomputable def angularQuartic (t : ℝ) : ℝ := 2*t^2-(2/3)*t^3-(1/3)*t^4

theorem angularQuartic_monotone : MonotoneOn angularQuartic (Icc 0 1) := by
  apply interval_mono_of_derivative_nonneg (g:=fun t => 4*t-2*t^2-(4/3)*t^3)
  · intro t _
    have h := hasDerivAt_id t
    convert (((h.pow 2).const_mul 2).sub ((h.pow 3).const_mul (2/3))).sub
      ((h.pow 4).const_mul (1/3)) using 1
    · rfl
    · simp [id_eq] <;> ring
  · intro t ht
    have h2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have h3 : t^3 ≤ t := by
      have h := mul_le_mul_of_nonneg_left h2 ht.1
      nlinarith only [h,h2]
    linarith only [ht.1,h2,h3]

theorem angularQuartic_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ angularQuartic t ∧ angularQuartic t ≤ 1 := by
  have hl := angularQuartic_monotone ⟨le_rfl,by norm_num⟩ ⟨ht,ht'⟩ ht
  have hr := angularQuartic_monotone ⟨ht,ht'⟩ ⟨by norm_num,le_rfl⟩ ht'
  norm_num [angularQuartic] at hl hr ⊢
  exact ⟨hl,hr⟩

theorem angular_endpoint_exp_le_quartic {T t : ℝ} (ht : 0 ≤ t) (ht' : t < π/2) :
    exp (T^2*log ((cos t)^2)) ≤ exp (-(T^2*t^2+T^2*t^4/6)) := by
  rw [Real.log_pow]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (angular_neg_log_cos_quartic t ht ht') (sq_nonneg T)
  nlinarith only [h]

#print axioms angularQuartic_bounds
#print axioms angular_endpoint_exp_le_quartic
#print axioms angularPoissonH_quartic
#print axioms angular_neg_log_cos_quartic

end AgrawalIV1
