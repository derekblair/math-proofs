namespace AgrawalIV1
open Real

private theorem sqrt_ratio_exp {n k : ℝ} (hn : 0 < n) (hk : 0 ≤ k)
    (hkn : k < n) (hcut : (9/10:ℝ)*n ≤ n-k) :
    sqrt (n/(n-k)) ≤ exp ((5/9)*k/n) := by
  have hd := sub_pos.2 hkn
  have hr : 0 < n/(n-k) := div_pos hn hd
  have hs : 0 < sqrt (n/(n-k)) := sqrt_pos.2 hr
  apply (Real.log_le_log_iff hs (exp_pos _)).1
  rw [log_exp,Real.log_sqrt hr.le]
  have H := log_le_sub_one_of_pos hr
  have he : n/(n-k)-1=k/(n-k) := by field_simp [hd.ne']; ring
  rw [he] at H
  have h9 : 0 < (9/10:ℝ)*n := by positivity
  have B := div_le_div_of_nonneg_left hk h9 hcut
  have B' : k/((9/10:ℝ)*n) = (10/9)*k/n := by ring
  rw [B'] at B
  have H' := div_le_div_of_nonneg_right (H.trans B) (show (0:ℝ)≤2 by norm_num)
  exact H'.trans_eq (by ring)

/-- The complementary Poisson deviance pays for the Stirling prefactor
uniformly, even though the prefactor alone would be too large. -/
theorem compensated_poisson_factor {n k q a : ℝ}
    (hn : 16000 ≤ n) (hk : 0 ≤ k) (hk' : k ≤ 1600)
    (hq : 0 < q) (hq' : q ≤ 413) (ha : 1/6 ≤ a) :
    sqrt (n/(n-k))*exp (-a*poissonDev (n-k) (n-q)) ≤ 203/200 := by
  have hn0 : 0 < n := by linarith
  have hkn : k < n := by linarith
  have hqn : q < n := by linarith
  have hP := sqrt_ratio_exp hn0 hk hkn (by linarith)
  have hD := poissonDev_ge_quadratic (sub_nonneg.2 hkn.le) (sub_pos.2 hqn)
    (by linarith : n-k ≤ n) (by linarith : n-q ≤ n)
  have hdev : (k-q)^2/(2*n) ≤ poissonDev (n-k) (n-q) := by
    rw [show (k-q)^2=(n-k-(n-q))^2 by ring]
    exact hD
  have hD0 : 0 ≤ (k-q)^2/(2*n) := by positivity
  have hA : (k-q)^2/(12*n) ≤ a*poissonDev (n-k) (n-q) := by
    have H := mul_le_mul ha hdev hD0 (show 0 ≤ a by linarith)
    convert H using 1 <;> ring
  have hSquare : (5/9:ℝ)*k - (k-q)^2/12 ≤ (5/9)*q +25/27 := by
    nlinarith only [sq_nonneg (k-q-10/3)]
  have hN : ((5/9:ℝ)*q+25/27)/n ≤ 29/2000 := by
    apply (div_le_iff₀ hn0).2
    linarith
  have hExp : (5/9:ℝ)*k/n-(k-q)^2/(12*n) ≤ 29/2000 := by
    rw [show (5/9:ℝ)*k/n-(k-q)^2/(12*n)=((5/9)*k-(k-q)^2/12)/n by ring]
    exact (div_le_div_of_nonneg_right hSquare hn0.le).trans hN
  calc
    _ ≤ exp ((5/9:ℝ)*k/n)*exp (-a*poissonDev (n-k) (n-q)) :=
      mul_le_mul_of_nonneg_right hP (exp_nonneg _)
    _ = exp ((5/9:ℝ)*k/n-a*poissonDev (n-k) (n-q)) := by rw [←exp_add]; congr 1; ring
    _ ≤ exp (29/2000) := exp_le_exp.mpr (by linarith only [hA,hExp])
    _ ≤ 203/200 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)

theorem sparse_intensity_cap_413 {n q : ℝ}
    (hn : 16000 ≤ n) (hq : 0 ≤ q) (hqh : q ≤ n/2)
    (hvar : q*(1-q/n) ≤ 400) : q ≤ 413 := by
  have hn0 : 0 < n := by linarith
  have H := (sparse_intensity_caps hn0 hq hqh hvar).2
  have hcopy := div_le_div_of_nonneg_left (show 0 ≤ (640000:ℝ) by norm_num)
    (show (0:ℝ) < 16000 by norm_num) hn
  have hq440 : q ≤ 440 := by linarith only [H,hcopy]
  have hs : q*q ≤ 193600 := by
    have h := mul_le_mul hq440 hq440 hq (show 0 ≤ (440:ℝ) by norm_num)
    norm_num at h
    exact h
  have HD := (div_le_div_of_nonneg_right hs hn0.le).trans
    (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (193600:ℝ))
      (show (0:ℝ) < 16000 by norm_num) hn)
  have he : q*(1-q/n) = q-q*q/n := by ring
  linarith only [he,hvar,HD]

#print axioms compensated_poisson_factor
#print axioms sparse_intensity_cap_413
end AgrawalIV1
