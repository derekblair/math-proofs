namespace AgrawalIV1.JointCover
open Real BinomialAngularKL

def tailSmall (l r : ℚ) : ℚ :=
  kernelCap+lRat l r+rateCap*(1+hRat 22+min 1 (expRecip (l^2)+expRecip 9))

def tailBig : ℚ :=
  2*kernelCap+rateCap*(1+hRat 22+expRecip (16/25)+expRecip 9)

private theorem tailBig_check : tailBig < 2 := by decide +kernel
private theorem tailSmall_0 : tailSmall 0 (2/5) < 2 := by decide +kernel
private theorem tailSmall_1 : tailSmall (2/5) (3/5) < 2 := by decide +kernel
private theorem tailSmall_2 : tailSmall (3/5) (7/10) < 2 := by decide +kernel
private theorem tailSmall_3 : tailSmall (7/10) (4/5) < 2 := by decide +kernel

theorem guard_reflection {n : ℕ} {a p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    guard n a (1-p)=guard n a p := by
  have e := angle_reflection hp hp1
  have e2 : π/2-angle (1-p)=angle p := by rw [e]; ring
  unfold guard centeredEndpoint
  rw [e2,e,show 1-(1-p)=p by ring]
  ring

private theorem tail_sample {a T r s : ℝ} {n : ℕ} (ha : a ≤ 1/6)
    (hT : T^2=a*n) (hr : 0 ≤ r) (hs : 3 ≤ s) (hid : r+s=π*T/2) :
    (1:ℝ) ≤ T ∧ 22 ≤ n := by
  have ht : (19/10:ℝ) ≤ T := by
    apply (le_of_mul_le_mul_right _ pi_pos)
    have h := mul_le_mul_of_nonneg_left Real.pi_lt_d2.le (show (0:ℝ) ≤ 19/10 by norm_num)
    linarith only [h,hr,hs,hid]
  have hs2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (19/10:ℝ)) ht 2
  rw [hT] at hs2
  have h := mul_le_mul_of_nonneg_right ha (show 0 ≤ (n:ℝ) by positivity)
  have hn : (21:ℝ) < n := by linarith
  have hn' : 21 < n := by exact_mod_cast hn
  exact ⟨by linarith,by omega⟩

private theorem centeredEndpoint_le_one {T p : ℝ} (hT : 1 ≤ T) (hp : 0 < p) (hp1 : p < 1) :
    centeredEndpoint T p ≤ 1 := by
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hT 2
  have h1 : 1 ≤ T^2 := by simpa using h
  have H := rpow_le_rpow_of_exponent_ge hp hp1.le h1
  have G := rpow_le_rpow_of_exponent_ge (sub_pos.2 hp1) (show 1-p ≤ 1 by linarith) h1
  simp only [rpow_one] at H G
  unfold centeredEndpoint
  linarith only [H,G]

private theorem end_tail_with_lower {l : ℚ} {T p : ℝ} (hT : 0 < T) (hp : 0 < p) (hp1 : p < 1)
    (hl : 0 ≤ l) (hrr : (l:ℝ) ≤ T*angle p) (hss : 3 ≤ T*(π/2-angle p)) :
    centeredEndpoint T p ≤ (expRecip (l^2):ℝ)+(expRecip 9:ℝ) := by
  have hl0 : (0:ℝ) ≤ l := by exact_mod_cast hl
  have hr := pow_le_pow_left₀ hl0 hrr 2
  have hs := pow_le_pow_left₀ (show 0 ≤ (3:ℝ) by norm_num) hss 2
  have H₁ : (l:ℝ)^2 ≤ centeredEndpointExp T (T*angle p) := by
    unfold centeredEndpointExp
    have h4 : 0 ≤ (T*angle p)^4/(6*T^2) := by positivity
    have h6 : 0 ≤ 2*(T*angle p)^6/(45*T^4) := by positivity
    linarith only [hr,h4,h6]
  have H₂ : (9:ℝ) ≤ centeredEndpointExp T (T*(π/2-angle p)) := by
    unfold centeredEndpointExp
    have h4 : 0 ≤ (T*(π/2-angle p))^4/(6*T^2) := by positivity
    have h6 : 0 ≤ 2*(T*(π/2-angle p))^6/(45*T^4) := by positivity
    linarith only [hs,h4,h6]
  refine (centeredEndpoint_le_sextic hT hp hp1).trans (add_le_add ?_ ?_)
  · exact exp_neg_le_endpointRecip (z:=l^2) (by positivity) (by simpa using H₁)
  · exact exp_neg_le_endpointRecip (z:=9) (by norm_num) (by simpa using H₂)

theorem tail_guard_right {n : ℕ} {a p : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (ha1 : a ≤ 1/6)
    (hp : 0 < p) (hp1 : p < 1) (hS : 3 ≤ sqrt (a*n)*(π/2-angle p)) :
    guard n a p < 2 := by
  let T := sqrt (a*n)
  let r := T*angle p
  let s := T*(π/2-angle p)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hT : 0 < T := sqrt_pos.2 (mul_pos ha hn0)
  have he : T^2=a*n := sq_sqrt (mul_pos ha hn0).le
  have hr : 0 ≤ r := mul_nonneg hT.le (arcsin_nonneg.2 (sqrt_nonneg _))
  have hS' : 3 ≤ s := hS
  obtain ⟨hT1,hN⟩ := tail_sample ha1 he hr hS' (by dsimp [r,s]; ring)
  have hA : sqrt a ≤ (rateCap:ℝ) := by
    apply (sqrt_le_iff).2
    unfold rateCap
    push_cast
    constructor <;> norm_num
    linarith
  have hM := hRat_sound (m:=22) (by norm_num) hN
  have hKR : angularKernelIntegral s ≤ (kernelCap:ℝ) := by
    simpa [kernelCap] using angularKernelIntegral_le (show 0 ≤ s by linarith)
  have hKL : angularKernelIntegral r ≤ (kernelCap:ℝ) := by
    simpa [kernelCap] using angularKernelIntegral_le hr
  have hF : 0 ≤ 1+angularMeshError (n:ℝ)+centeredEndpoint T p := by
    linarith [angularMeshError_nonneg (n:ℝ),centeredEndpoint_nonneg (T:=T) hp hp1]
  have up {v : ℝ} (hv : centeredEndpoint T p ≤ v) :
      sqrt a*(1+angularMeshError (n:ℝ)+centeredEndpoint T p) ≤
        (rateCap:ℝ)*(1+(hRat 22:ℝ)+v) :=
    mul_le_mul hA (by linarith only [hM,hv]) hF ((sqrt_nonneg a).trans hA)
  have small {l u : ℚ} (hl : 0 ≤ l) (hlr : (l:ℝ) ≤ r) (hru : r ≤ (u:ℝ))
      (hcheck : tailSmall l u < 2) : guard n a p < 2 := by
    have hv := le_min (centeredEndpoint_le_one hT1 hp hp1)
      (end_tail_with_lower hT hp hp1 hl hlr hS)
    have h := add_le_add (add_le_add (lRat_sound hl hlr hru) hKR) (up hv)
    have hh : guard n a p ≤ (tailSmall l u:ℝ) := by
      unfold tailSmall guard
      push_cast
      dsimp only [r,s,T] at h
      linarith only [h]
    exact hh.trans_lt (by exact_mod_cast hcheck)
  by_cases hbig : (4/5:ℝ) ≤ r
  · have h := end_tail_with_lower (l:=4/5) hT hp hp1 (by norm_num)
      (by simpa using hbig) hS
    have hQ : (4/5:ℚ)^2=16/25 := by norm_num
    rw [hQ] at h
    have hh := add_le_add (add_le_add hKL hKR) (up h)
    have H : guard n a p ≤ (tailBig:ℝ) := by
      unfold tailBig guard
      push_cast
      dsimp only [r,s,T] at hh
      linarith only [hh]
    exact H.trans_lt (by exact_mod_cast tailBig_check)
  · by_cases h0 : r ≤ 2/5
    · exact small (l:=0) (u:=2/5) (by norm_num) (by simpa using hr) (by simpa using h0) tailSmall_0
    by_cases h1 : r ≤ 3/5
    · exact small (l:=2/5) (u:=3/5) (by norm_num) (by push_cast; linarith)
        (by simpa using h1) tailSmall_1
    by_cases h2 : r ≤ 7/10
    · exact small (l:=3/5) (u:=7/10) (by norm_num) (by push_cast; linarith)
        (by simpa using h2) tailSmall_2
    exact small (l:=7/10) (u:=4/5) (by norm_num) (by push_cast; linarith)
      (by push_cast; linarith) tailSmall_3

theorem large_tilt_guard {n : ℕ} {a p : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (ha1 : a ≤ 1/6)
    (hp : 0 < p) (hp1 : p < 1) : guard n a p < 2 := by
  by_cases H : max (sqrt (a*n)*angle p) (sqrt (a*n)*(π/2-angle p)) ≤ 3
  · exact compact_guard hn ha ha1 hp hp1 H
  · by_cases hs : 3 ≤ sqrt (a*n)*(π/2-angle p)
    · exact tail_guard_right hn ha ha1 hp hp1 hs
    · have hr : 3 ≤ sqrt (a*n)*angle p := by
        by_contra! hr
        exact H (max_le hr.le (le_of_not_ge hs))
      rw [←guard_reflection hp.le hp1.le]
      apply tail_guard_right hn ha ha1 (by linarith) (by linarith)
      rw [angle_reflection hp.le hp1.le,show π/2-(π/2-angle p)=angle p by ring]
      exact hr

#print axioms tail_guard_right
#print axioms large_tilt_guard
end AgrawalIV1.JointCover
