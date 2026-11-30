namespace BinomialAngularKL
open Real Set AgrawalIV1
open scoped BigOperators

def endpointRecip (z : ℚ) : ℚ :=
  (∑ j ∈ Finset.range 13, z^j/(j.factorial:ℚ))⁻¹

theorem exp_neg_le_endpointRecip {y : ℝ} {z : ℚ} (hz : 0 ≤ z) (hzy : (z:ℝ) ≤ y) :
    exp (-y) ≤ (endpointRecip z:ℝ) := by
  have hr : 0 ≤ (z:ℝ) := by exact_mod_cast hz
  have hS : 0 < (∑ j ∈ Finset.range 13, (z:ℝ)^j/(j.factorial:ℝ)) := by
    rw [Finset.sum_range_succ']
    positivity
  have H := (inv_anti₀ hS (Real.sum_le_exp_of_nonneg hr 13))
  have hcast : (endpointRecip z:ℝ) = (∑ j ∈ Finset.range 13, (z:ℝ)^j/(j.factorial:ℝ))⁻¹ := by
    simp [endpointRecip]
  rw [hcast]
  exact ((exp_le_exp.mpr (neg_le_neg hzy)).trans_eq (Real.exp_neg _)).trans H

theorem centeredEndpointExp_box {T U l r : ℝ} (hT : 0 < T) (hTU : T ≤ U)
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    centeredEndpointExp U l ≤ centeredEndpointExp T r := by
  have hU := hT.trans_le hTU
  have h2 := pow_le_pow_left₀ hl hlr 2
  have h4 := pow_le_pow_left₀ hl hlr 4
  have h6 := pow_le_pow_left₀ hl hlr 6
  have hd4 : l^4/(6*U^2) ≤ r^4/(6*T^2) :=
    (div_le_div_of_nonneg_right h4 (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hTU 2) (by norm_num)))
  have hd6 : 2*l^6/(45*U^4) ≤ 2*r^6/(45*T^4) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hTU 4) (by norm_num)))
  unfold centeredEndpointExp
  linarith only [h2,hd4,hd6]

theorem centeredEndpoint_box_bound {T p : ℝ} {U l s : ℚ} (hT : 0 < T) (hp : 0 < p)
    (hp1 : p < 1) (hTU : T ≤ (U:ℝ)) (hl : 0 ≤ l) (hs : 0 ≤ s)
    (hlr : (l:ℝ) ≤ T*angle p) (hss : (s:ℝ) ≤ T*(π/2-angle p)) :
    centeredEndpoint T p ≤
      (endpointRecip (l^2+l^4/(6*U^2)+2*l^6/(45*U^4)):ℝ)+
      (endpointRecip (s^2+s^4/(6*U^2)+2*s^6/(45*U^4)):ℝ) := by
  have hU : 0 < U := by exact_mod_cast hT.trans_le hTU
  refine (centeredEndpoint_le_sextic hT hp hp1).trans (add_le_add ?_ ?_)
  · apply exp_neg_le_endpointRecip (by positivity)
    simpa [centeredEndpointExp] using
      centeredEndpointExp_box hT hTU (by exact_mod_cast hl) hlr
  · apply exp_neg_le_endpointRecip (by positivity)
    simpa [centeredEndpointExp] using
      centeredEndpointExp_box hT hTU (by exact_mod_cast hs) hss

theorem centeredEndpoint_box_concave {T p : ℝ} {t : ℚ} (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 ≤ t) (htT : (t:ℝ) ≤ T) :
    centeredEndpoint T p ≤ max 1 (2*(endpointRecip ((693147/1000000)*t^2):ℝ)) := by
  have ht0 : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have hl : (693147/1000000:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have he : (((693147/1000000:ℚ)*t^2:ℚ):ℝ) ≤ log 2*T^2 := by
    push_cast
    have h : (t:ℝ)^2 ≤ T^2 := pow_le_pow_left₀ ht0 htT 2
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hl (sq_nonneg T))
  exact (centeredEndpoint_le_concavity hp hp1).trans
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (exp_neg_le_endpointRecip (by positivity) he) (by norm_num)))

#print axioms centeredEndpoint_box_bound
#print axioms centeredEndpoint_box_concave
end BinomialAngularKL
