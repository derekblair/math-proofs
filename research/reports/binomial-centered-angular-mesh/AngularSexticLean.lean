namespace AgrawalIV1
open Real Set

theorem angularTan_ge_quintic (t : ℝ) (ht : 0 ≤ t) (ht' : t < π/2) :
    t+t^3/3+2*t^5/15 ≤ tan t := by
  have hh := interval_mono_of_derivative_nonneg (a:=0) (b:=t)
    (f:=fun x => tan x-x-x^3/3-2*x^5/15)
    (g:=fun x => (tan x)^2-x^2-(2/3)*x^4) (by
      intro x hx
      have hid := hasDerivAt_id x
      convert (((angularTan_deriv (angularCos_pos hx.1 (hx.2.trans_lt ht')).ne').sub hid).sub
        ((hid.pow 3).div_const 3)).sub (((hid.pow 5).const_mul 2).div_const 15) using 1
      · rfl
      · simp [id_eq] <;> ring) (by
      intro x hx
      have h := pow_le_pow_left₀ (show 0 ≤ x+x^3/3 from by have := hx.1; positivity)
        (angularTan_ge_cubic x hx.1 (hx.2.trans_lt ht')) 2
      nlinarith only [h,sq_nonneg (x^3)])
  have h := hh ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  norm_num at h
  linarith

theorem angular_neg_log_cos_sextic (t : ℝ) (ht : 0 ≤ t) (ht' : t < π/2) :
    t^2+t^4/6+2*t^6/45 ≤ -2*log (cos t) := by
  have hh := interval_mono_of_derivative_nonneg (a:=0) (b:=t)
    (f:=fun x => -2*log (cos x)-x^2-x^4/6-2*x^6/45)
    (g:=fun x => 2*(tan x-x-x^3/3-2*x^5/15)) (by
      intro x hx
      have hid := hasDerivAt_id x
      have hlog := (Real.hasDerivAt_cos x).log (angularCos_pos hx.1 (hx.2.trans_lt ht')).ne'
      convert ((((hlog.const_mul (-2)).sub (hid.pow 2)).sub ((hid.pow 4).div_const 6)).sub
        (((hid.pow 6).const_mul 2).div_const 45)) using 1
      · rfl
      · simp [id_eq,Real.tan_eq_sin_div_cos] <;> ring) (by
      intro x hx
      linarith only [angularTan_ge_quintic x hx.1 (hx.2.trans_lt ht')])
  have h := hh ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  norm_num at h
  linarith

#print axioms angular_neg_log_cos_sextic
end AgrawalIV1
