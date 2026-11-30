namespace BinomialAngularKL
open Real Set AgrawalIV1

noncomputable def centeredEndpoint (T p : ℝ) : ℝ :=
  p^(T^2)+(1-p)^(T^2)

noncomputable def centeredEndpointExp (T r : ℝ) : ℝ :=
  r^2+r^4/(6*T^2)+2*r^6/(45*T^4)

private theorem centered_cos_rpow_le {T t : ℝ} (hT : 0<T)
    (ht : 0 ≤ t) (ht' : t < π/2) :
    (cos t ^ 2)^(T^2) ≤ exp (-centeredEndpointExp T (T*t)) := by
  have hc := angularCos_pos ht ht'
  rw [rpow_def_of_pos (sq_pos_of_pos hc),log_pow]
  push_cast
  apply exp_le_exp.mpr
  have H := mul_le_mul_of_nonneg_left (angular_neg_log_cos_sextic t ht ht') (sq_nonneg T)
  have he : centeredEndpointExp T (T*t)=T^2*(t^2+t^4/6+2*t^6/45) := by
    unfold centeredEndpointExp
    field_simp [hT.ne'] <;> ring
  rw [he]
  linarith only [H,show T^2*(-2*log (cos t))= -(2*log (cos t)*T^2) by ring]

theorem centeredEndpoint_le_sextic {T p : ℝ} (hT : 0<T) (hp : 0<p) (hp1 : p<1) :
    centeredEndpoint T p ≤ exp (-centeredEndpointExp T (T*angle p)) +
      exp (-centeredEndpointExp T (T*(π/2-angle p))) := by
  have hβ0 : 0 < angle p := arcsin_pos.2 (sqrt_pos.2 hp)
  have hβ1 : angle p < π/2 := arcsin_lt_pi_div_two.2 (by simpa using sqrt_lt_sqrt hp.le hp1)
  have hcos : cos (angle p)^2=1-p := by
    rw [angle,cos_arcsin,sq_sqrt hp.le,sq_sqrt (sub_nonneg.2 hp1.le)]
  have hcos' : cos (π/2-angle p)^2=p := by
    rw [cos_pi_div_two_sub]
    unfold angle
    rw [sin_arcsin (by linarith [sqrt_nonneg p]) (by simpa using sqrt_le_sqrt hp1.le),sq_sqrt hp.le]
  have H := centered_cos_rpow_le hT hβ0.le hβ1
  have G := centered_cos_rpow_le hT (sub_nonneg.2 hβ1.le) (by linarith)
  rw [hcos] at H
  rw [hcos'] at G
  exact (add_le_add G H).trans_eq (add_comm _ _)

theorem centeredEndpoint_le_concavity {T p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    centeredEndpoint T p ≤ max 1 (2*exp (-(log 2*T^2))) := by
  by_cases hT : T^2 ≤ 1
  · have C := (Real.concaveOn_rpow (sq_nonneg T) hT).2
        (show p ∈ Ici 0 from hp.le) (show 1-p ∈ Ici 0 from sub_nonneg.2 hp1.le)
        (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
        (show (1/2:ℝ)+1/2=1 by norm_num)
    simp only [smul_eq_mul,show (1/2:ℝ)*p+(1/2)*(1-p)=1/2 by ring] at C
    rw [rpow_def_of_pos (by norm_num : 0 < (1/2:ℝ)),
      log_div one_ne_zero (by norm_num : (2:ℝ)≠0),log_one,zero_sub,neg_mul] at C
    apply le_trans _ (le_max_right _ _)
    unfold centeredEndpoint
    linarith only [C]
  · have h := le_of_lt (lt_of_not_ge hT)
    have H := rpow_le_rpow_of_exponent_ge hp hp1.le h
    have G := rpow_le_rpow_of_exponent_ge (sub_pos.2 hp1) (show 1-p ≤ 1 by linarith) h
    simp only [rpow_one] at H G
    apply le_trans _ (le_max_left _ _)
    unfold centeredEndpoint
    linarith only [H,G]

#print axioms centeredEndpoint_le_sextic
#print axioms centeredEndpoint_le_concavity
end BinomialAngularKL
