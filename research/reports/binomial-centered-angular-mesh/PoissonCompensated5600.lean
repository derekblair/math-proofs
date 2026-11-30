namespace AgrawalIV1
open Real

def transferEta5600 (u : ℚ) : ℚ := ((3/5)*u+27/25)/5600
def transferCoeff5600 (u : ℚ) : ℚ := (1-transferEta5600 u)*(9999/10000)

noncomputable def eta5600 (u : ℝ) : ℝ := ((3/5)*u+27/25)/5600
noncomputable def coeff5600 (u : ℝ) : ℝ := (1-eta5600 u)*(9999/10000)

theorem transferCoeff5600_cast (u : ℚ) :
    (transferCoeff5600 u:ℝ)=coeff5600 (u:ℝ) := by
  unfold transferCoeff5600 transferEta5600 coeff5600 eta5600
  push_cast
  rfl

private theorem sqrt_ratio_exp_5600 {n k : ℝ}
    (hn : 5600 ≤ n) (hk : 0 ≤ k) (hk' : k ≤ 1600) :
    sqrt (n/(n-k)) ≤ exp ((3/5)*k/n) := by
  have hn0 : 0 < n := by linarith
  have hkn : 0 < n-k := by linarith
  let v := k/n
  have hv : 0 ≤ v := div_nonneg hk hn0.le
  have hv7 : v ≤ 2/7 := (div_le_iff₀ hn0).2 (by linarith)
  have hv1 : v < 1 := by linarith
  have hp : 0 < 1-v := sub_pos.2 hv1
  have hR : n/(n-k)=(1-v)⁻¹ := by
    dsimp [v]
    field_simp [hn0.ne',hkn.ne']
  rw [hR]
  apply (Real.log_le_log_iff (sqrt_pos.2 (inv_pos.2 hp)) (exp_pos _)).1
  rw [Real.log_sqrt (inv_pos.2 hp).le,Real.log_inv,Real.log_exp]
  have H := neg_log_one_sub_le_second hv hv1
  have HB : v/(4*(1-v)) ≤ 1/10 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hB := mul_le_mul_of_nonneg_left HB hv
  have e : v*(v/(4*(1-v))) = (v^2/(2*(1-v)))/2 := by field_simp [hp.ne'] <;> ring
  rw [e] at hB
  have hvK : (3/5:ℝ)*k/n=(3/5)*v := by dsimp [v]; ring
  rw [hvK]
  linarith only [H,hB]

theorem eta5600_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 436) :
    0 ≤ eta5600 u ∧ eta5600 u < 1 := by
  unfold eta5600
  constructor <;> linarith

theorem compensated_factor_5600 {n k q u a : ℝ}
    (hn : 5600 ≤ n) (hk : 0 ≤ k) (hk' : k ≤ 1600)
    (hq : 0 < q) (hqu : q ≤ u) (hU : u ≤ 436) (ha : 1/6 ≤ a) :
    sqrt (n/(n-k))*exp (-a*poissonDev (n-k) (n-q)) ≤ (1-eta5600 u)⁻¹ := by
  have hn0 : 0 < n := by linarith
  have hkn : k < n := by linarith
  have hqn : q < n := by linarith
  have hP := sqrt_ratio_exp_5600 hn hk hk'
  have hD := poissonDev_ge_quadratic (sub_nonneg.2 hkn.le) (sub_pos.2 hqn)
    (by linarith : n-k ≤ n) (by linarith : n-q ≤ n)
  have hdev : (k-q)^2/(2*n) ≤ poissonDev (n-k) (n-q) := by
    rw [show (k-q)^2=(n-k-(n-q))^2 by ring]
    exact hD
  have hD0 : 0 ≤ (k-q)^2/(2*n) := by positivity
  have hA : (k-q)^2/(12*n) ≤ a*poissonDev (n-k) (n-q) := by
    have H := mul_le_mul ha hdev hD0 (show 0 ≤ a by linarith)
    convert H using 1 <;> ring
  have hSquare : (3/5:ℝ)*k - (k-q)^2/12 ≤ (3/5)*u +27/25 := by
    nlinarith only [sq_nonneg (k-q-18/5),hqu]
  have hh : 0 ≤ (3/5:ℝ)*u+27/25 := by linarith
  have hN : ((3/5:ℝ)*u+27/25)/n ≤ eta5600 u :=
    div_le_div_of_nonneg_left hh (by norm_num) hn
  have hExp : (3/5:ℝ)*k/n-(k-q)^2/(12*n) ≤ eta5600 u := by
    rw [show (3/5:ℝ)*k/n-(k-q)^2/(12*n)=((3/5)*k-(k-q)^2/12)/n by ring]
    exact (div_le_div_of_nonneg_right hSquare hn0.le).trans hN
  have hB := eta5600_bounds (hq.le.trans hqu) hU
  calc
    _ ≤ exp ((3/5:ℝ)*k/n)*exp (-a*poissonDev (n-k) (n-q)) :=
      mul_le_mul_of_nonneg_right hP (exp_nonneg _)
    _ = exp ((3/5:ℝ)*k/n-a*poissonDev (n-k) (n-q)) := by rw [←exp_add]; congr 1; ring
    _ ≤ exp (eta5600 u) := exp_le_exp.mpr (by linarith only [hA,hExp])
    _ ≤ (1-eta5600 u)⁻¹ := by simpa [one_div] using Real.exp_bound_div_one_sub_of_interval hB.1 hB.2

theorem sparse_intensity_cap_436 {n q : ℝ}
    (hn : 5600 ≤ n) (hq : 0 ≤ q) (hqh : q ≤ n/2)
    (hvar : q*(1-q/n) ≤ 400) : q ≤ 436 := by
  have hn0 : 0 < n := by linarith
  have H := (sparse_intensity_caps hn0 hq hqh hvar).1
  have step {c : ℝ} (hc : 0 ≤ c) (hqc : q ≤ c) : q ≤ 400+c^2/5600 := by
    have hQ : q^2 ≤ c^2 := pow_le_pow_left₀ hq hqc _
    have H := (div_le_div_of_nonneg_right hQ hn0.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg c) (show (0:ℝ) < 5600 by norm_num) hn)
    have he : q*(1-q/n)=q-q^2/n := by ring
    linarith only [hvar,he,H]
  have h1 : q ≤ 515 := (step (by norm_num) H).trans (by norm_num)
  have h2 : q ≤ 448 := (step (by norm_num) h1).trans (by norm_num)
  exact (step (by norm_num) h2).trans (by norm_num)

#print axioms compensated_factor_5600
#print axioms sparse_intensity_cap_436
end AgrawalIV1
