import Mathlib

namespace AgrawalIV1
open Real

/-- Poisson deviance with the continuous convention at zero observation. -/
noncomputable def poissonDev (y m : ℝ) : ℝ := y * log (y / m) - y + m

/-- Adding the same nonnegative intensity and count cannot increase deviance.
This is convexity of u log u, including the zero-count endpoint. -/
theorem poissonDev_add_same_le {y m d : ℝ} (hy : 0 ≤ y) (hm : 0 < m) (hd : 0 ≤ d) :
    poissonDev (y + d) (m + d) ≤ poissonDev y m := by
  have hm' : 0 < m + d := by linarith
  let a := m / (m + d)
  let b := d / (m + d)
  have ha : 0 ≤ a := div_nonneg hm.le hm'.le
  have hb : 0 ≤ b := div_nonneg hd hm'.le
  have hab : a + b = 1 := by dsimp [a,b]; rw [← add_div, div_self hm'.ne']
  have hmix : a * (y / m) + b * 1 = (y + d) / (m + d) := by
    dsimp [a,b]
    field_simp [hm.ne', hm'.ne']

  have hj := Real.convexOn_mul_log.2
    (show y / m ∈ Set.Ici (0 : ℝ) from div_nonneg hy hm.le)
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.mpr (by norm_num)) ha hb hab
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hj
  rw [hmix] at hj
  have h := mul_le_mul_of_nonneg_left hj hm'.le
  have hleft : (m+d) * ((y+d)/(m+d)) = y+d := by
    field_simp [hm'.ne']
  have hright : (m+d) * (a * (y/m)) = y := by
    dsimp [a]
    field_simp [hm.ne', hm'.ne']
  have he : (m+d) * (a * ((y/m) * log (y/m))) = y * log (y/m) := by
    calc
      _ = ((m+d)*(a*(y/m))) * log (y/m) := by ring
      _ = _ := by rw [hright]
  rw [he, ← mul_assoc, hleft] at h
  unfold poissonDev
  linarith

theorem poissonDev_nonneg {y m : ℝ} (hy : 0 ≤ y) (hm : 0 < m) :
    0 ≤ poissonDev y m := by
  rcases hy.eq_or_lt with he | hy
  · simp [poissonDev, ← he, hm.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hm hy)
  have he : log (m / y) = -log (y / m) := by
    rw [Real.log_div hm.ne' hy.ne', Real.log_div hy.ne' hm.ne']
    ring
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_left h hy.le
  have hmul : y * (m / y) = m := by field_simp [hy.ne']
  rw [mul_sub, mul_one, hmul] at hh
  unfold poissonDev
  linarith

/-- The exact two-cell likelihood-ratio statistic in count coordinates. -/
noncomputable def countKL (n k l : ℝ) : ℝ :=
  poissonDev k l + poissonDev (n-k) (n-l)

theorem poissonDev_le_countKL {n k l : ℝ} (hk : k ≤ n) (hl : l < n) :
    poissonDev k l ≤ countKL n k l := by
  exact le_add_of_nonneg_right (poissonDev_nonneg (sub_nonneg.mpr hk) (sub_pos.mpr hl))

/-- Increasing the sample size at fixed count and rate lowers the tilt exponent,
including a sample whose observed count is its sample size. -/
theorem countKL_antitone_size {n N k l : ℝ} (hk : k ≤ n) (hl : l < n) (hn : n ≤ N) :
    countKL N k l ≤ countKL n k l := by
  have h := poissonDev_add_same_le (sub_nonneg.mpr hk) (sub_pos.mpr hl) (sub_nonneg.mpr hn)
  rw [show n-k+(N-n) = N-k by ring, show n-l+(N-n) = N-l by ring] at h
  unfold countKL
  linarith

theorem countKL_eq_bernKL_formula {n k l : ℝ} (hn : 0 < n) :
    countKL n k l =
      n * ((k/n)*log ((k/n)/(l/n)) + (1-k/n)*log ((1-k/n)/(1-l/n))) := by
  have h₁ : (k/n)/(l/n)=k/l := by rw [div_div_div_cancel_right₀ hn.ne']
  have h₂ : 1-k/n=(n-k)/n := by field_simp [hn.ne']
  have h₃ : 1-l/n=(n-l)/n := by field_simp [hn.ne']
  rw [h₁,h₂,h₃,div_div_div_cancel_right₀ hn.ne']
  unfold countKL poissonDev
  field_simp [hn.ne']
  ring

#print axioms poissonDev_add_same_le
#print axioms poissonDev_nonneg
#print axioms countKL_antitone_size
#print axioms countKL_eq_bernKL_formula

private theorem obsLog_move {k m M : ℝ} (hk : 0 ≤ k) (hm : 0 < m) (hM : 0 < M) :
    k * log (k/M) - k * log (k/m) ≤ k*(m/M - 1) := by
  by_cases hz : k = 0
  · simp [hz]
  rw [← mul_sub]
  have he : log (k/M) - log (k/m) = log (m/M) := by
    rw [Real.log_div hz hM.ne', Real.log_div hz hm.ne', Real.log_div hm.ne' hM.ne']
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hM)) hk

/-- The likelihood-ratio statistic falls as the fitted intensity moves toward
the observation from below. -/
theorem countKL_antitone_left {n k l u : ℝ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (hl : 0 < l) (hlu : l ≤ u) (huk : u ≤ k) (hun : u < n) :
    countKL n k u ≤ countKL n k l := by
  have hu : 0 < u := lt_of_lt_of_le hl hlu
  have hnu : 0 < n-u := sub_pos.mpr hun
  have hnl : 0 < n-l := by linarith
  have h₁ := obsLog_move hk hl hu
  have h₂ := obsLog_move (sub_nonneg.mpr hkn) hnl hnu
  have hsum :
      k*(l/u-1) + (n-k)*((n-l)/(n-u)-1) =
        (u-l)*(n*(u-k)/(u*(n-u))) := by
    field_simp [hu.ne', hnu.ne']
    ring
  have hnon : (u-l)*(n*(u-k)/(u*(n-u))) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlu)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr huk))
      (mul_nonneg hu.le hnu.le)
  unfold countKL poissonDev
  linarith

/-- The statistic rises as the fitted intensity moves away from the
observation on its right. -/
theorem countKL_monotone_right {n k l u : ℝ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (hl : 0 < l) (hkl : k ≤ l) (hlu : l ≤ u) (hun : u < n) :
    countKL n k l ≤ countKL n k u := by
  have h := countKL_antitone_left (sub_nonneg.mpr hkn)
    (show n-k ≤ n by linarith) (sub_pos.mpr hun)
    (show n-u ≤ n-l by linarith) (show n-l ≤ n-k by linarith)
    (show n-l < n by linarith)
  unfold countKL at *
  rw [show n-(n-k)=k by ring, show n-(n-l)=l by ring, show n-(n-u)=u by ring] at h
  linarith

private theorem poissonDev_self (y : ℝ) : poissonDev y y = 0 := by
  by_cases h : y=0
  · simp [h, poissonDev]
  · simp [poissonDev,div_self h]

/-- The clamped count minimizes deviance on an intensity box. The box may
start at zero; an actual fitted intensity is kept in the open domain. -/
theorem countKL_clamp_min {n k l u p : ℝ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (hul : u < n) (hp : 0 < p) (hlp : l ≤ p) (hpu : p ≤ u) :
    countKL n k (max l (min k u)) ≤ countKL n k p := by
  by_cases hkl : k < l
  · have hlu : l ≤ u := le_trans hlp hpu
    rw [min_eq_left (by linarith), max_eq_left hkl.le]
    exact countKL_monotone_right hk hkn (by linarith) hkl.le hlp (by linarith)
  by_cases huk : u < k
  · rw [min_eq_right huk.le, max_eq_right (le_trans hlp hpu)]
    exact countKL_antitone_left hk hkn hp hpu huk.le hul
  rw [min_eq_left (le_of_not_gt huk), max_eq_right (le_of_not_gt hkl)]
  simp only [countKL, poissonDev_self, add_zero]
  exact add_nonneg (poissonDev_nonneg hk hp)
    (poissonDev_nonneg (sub_nonneg.mpr hkn) (by linarith))

#print axioms countKL_antitone_left
#print axioms countKL_monotone_right
#print axioms countKL_clamp_min

/-- A variance cap yields the three intensity caps of the compact census. -/
theorem sparse_intensity_caps {n l : ℝ} (hn : 0 < n) (hl : 0 ≤ l)
    (hhalf : l ≤ n/2) (hvar : l*(1-l/n) ≤ 400) :
    l ≤ 800 ∧ l ≤ 400 + 640000/n := by
  have h₁ : l/n ≤ 1/2 := (div_le_iff₀ hn).2 (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-l/n by linarith) hl
  have hcap : l ≤ 800 := by linarith
  refine ⟨hcap, ?_⟩
  have hsq : l*l ≤ 640000 := by
    have h := mul_le_mul hcap hcap hl (by norm_num : (0:ℝ) ≤ 800)
    norm_num at h
    exact h
  have hdiv := div_le_div_of_nonneg_right hsq hn.le
  have he : l*(1-l/n) = l - (l*l)/n := by ring
  linarith

/-- One finite term is bounded by the upper block size, clamped intensity
and lower tilt rate. No differentiability at a deterministic endpoint
is required. -/
theorem clamped_tilt_le {n N k l u p a a₀ : ℝ}
    (hk : 0 ≤ k) (hkn : k ≤ n) (hn : n ≤ N)
    (hp : 0 < p) (hpn : p < n) (hlu : l ≤ p) (hpu : p ≤ u)
    (huN : u < N) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) :
    exp (-a * countKL n k p) ≤
      exp (-a₀ * countKL N k (max l (min k u))) := by
  have hy : 0 ≤ countKL n k p := by
    exact add_nonneg (poissonDev_nonneg hk hp)
      (poissonDev_nonneg (sub_nonneg.mpr hkn) (sub_pos.mpr hpn))
  have hz := le_trans (countKL_clamp_min hk (le_trans hkn hn) huN hp hlu hpu)
    (countKL_antitone_size hkn hpn hn)
  have ht := le_trans (mul_le_mul_of_nonneg_left hz ha₀)
    (mul_le_mul_of_nonneg_right ha hy)
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul] using neg_le_neg ht

#print axioms sparse_intensity_caps
#print axioms clamped_tilt_le
end AgrawalIV1


namespace AgrawalIV1
open Real

/-- The binomial probability at the empirically fitted parameter. -/
noncomputable def selfMode (k l : ℕ) : ℝ :=
  ((k+l).choose k : ℝ) * ((k:ℝ)/((k+l : ℕ):ℝ))^k *
    ((l:ℝ)/((k+l : ℕ):ℝ))^l

private theorem selfMode_nonneg (k l : ℕ) : 0 ≤ selfMode k l := by
  unfold selfMode
  positivity

private theorem growth_mono {l n : ℕ} (hl : 0 < l) (hln : l ≤ n) :
    ((1+1/(l:ℝ))^l : ℝ) ≤ (1+1/(n:ℝ))^n := by
  have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le hl hln)
  have hle : (l:ℝ) ≤ n := by exact_mod_cast hln
  let a : ℝ := l/(n:ℝ)
  have ha : 0 ≤ a := div_nonneg hlr.le hnr.le
  have ha' : a ≤ 1 := (div_le_one hnr).2 hle
  have hs : a+(1-a)=1 := by ring
  have hL : 0 < 1+1/(l:ℝ) := by positivity
  have hN : 0 < 1+1/(n:ℝ) := by positivity
  have hm : a*(1+1/(l:ℝ)) + (1-a)*1 = 1+1/(n:ℝ) := by
    dsimp [a]
    field_simp [hlr.ne',hnr.ne']; ring
  have hj := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hL)
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr one_pos)
    ha (sub_nonneg.mpr ha') hs
  simp only [smul_eq_mul, log_one, mul_zero, add_zero] at hj
  rw [hm] at hj
  have h := mul_le_mul_of_nonneg_left hj hnr.le
  have he : (n:ℝ)*a=l := by dsimp [a]; field_simp [hnr.ne']
  rw [← mul_assoc, he] at h
  apply (Real.log_le_log_iff (pow_pos hL _) (pow_pos hN _)).1
  rwa [Real.log_pow, Real.log_pow]

/-- At fixed observed success count, an extra observation decreases the
self-mode probability. Includes the two deterministic mode cases. -/
theorem selfMode_succ_le (k l : ℕ) : selfMode k (l+1) ≤ selfMode k l := by
  by_cases hk : k=0
  · subst k
    cases l with
    | zero => simp [selfMode]
    | succ l =>
      have hl : (l:ℝ)+1 ≠ 0 := by positivity
      have hl' : (l:ℝ)+1+1 ≠ 0 := by positivity
      simp [selfMode, Nat.cast_succ, hl, hl']
  by_cases hl : l=0
  · subst l
    have hkr : 0 < (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
    have hd : 0 < (k:ℝ)+1 := by positivity
    have he : ((k:ℝ)+1) * ((k:ℝ)/((k:ℝ)+1))^k * (1/((k:ℝ)+1)) =
        ((k:ℝ)/((k:ℝ)+1))^k := by field_simp [hd.ne']
    simp only [selfMode, Nat.add_zero, Nat.choose_self, Nat.cast_one, div_self hkr.ne',
       one_pow, mul_one, pow_zero, Nat.choose_succ_self_right, Nat.cast_add]
    simp only [Nat.cast_zero, zero_add, pow_one]
    rw [he]
    exact pow_le_one₀ (by positivity) ((div_le_one hd).2 (by linarith))
  let n := k+l
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have hnr' : 0 < (n:ℝ)+1 := by positivity
  have hlr : 0 < (l:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hl)
  have hlr' : 0 < (l:ℝ)+1 := by positivity
  have hnv : k+(l+1)=n+1 := by dsimp [n]; omega
  have hc : (n.choose k : ℝ)*((n:ℝ)+1) = ((n+1).choose k : ℝ)*((l:ℝ)+1) := by
    have h := Nat.choose_mul_succ_eq n k
    rw [show n+1-k=l+1 by dsimp [n]; omega] at h
    exact_mod_cast h
  have hce : ((n+1).choose k : ℝ) = (n.choose k : ℝ)*((n:ℝ)+1)/((l:ℝ)+1) :=
    (eq_div_iff hlr'.ne').2 hc.symm
  have hr : selfMode k (l+1) * (((n:ℝ)+1)/(n:ℝ))^n =
      selfMode k l * (((l:ℝ)+1)/(l:ℝ))^l := by
    unfold selfMode
    rw [hnv]
    change ((n+1).choose k : ℝ) * ((k:ℝ)/((n+1:ℕ):ℝ))^k *
        (((l+1:ℕ):ℝ)/((n+1:ℕ):ℝ))^(l+1) * (((n:ℝ)+1)/(n:ℝ))^n =
      (n.choose k : ℝ) * ((k:ℝ)/(n:ℝ))^k * ((l:ℝ)/(n:ℝ))^l *
        (((l:ℝ)+1)/(l:ℝ))^l
    rw [hce]
    simp only [Nat.cast_add,Nat.cast_one,div_pow,pow_succ]
    have hnPow : ((n:ℝ)+1)^n = ((n:ℝ)+1)^k * ((n:ℝ)+1)^l := by
      change ((n:ℝ)+1)^(k+l) = _
      rw [pow_add]
    have hnPow' : (n:ℝ)^n = (n:ℝ)^k * (n:ℝ)^l := by
      change (n:ℝ)^(k+l) = _
      rw [pow_add]
    rw [hnPow,hnPow']
    field_simp [hnr.ne',hnr'.ne',hlr.ne',hlr'.ne']
  have h := growth_mono (Nat.pos_of_ne_zero hl)
    (show l ≤ n by dsimp [n]; omega)
  have hf (r : ℝ) (hr : r ≠ 0) : 1+1/r=(r+1)/r := by field_simp [hr]
  rw [hf _ hlr.ne',hf _ hnr.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h (selfMode_nonneg k l)
  rw [← hr] at hh
  exact le_of_mul_le_mul_right hh (pow_pos (div_pos hnr' hnr) n)

/-- Full sample-size monotonicity for a fixed observed count. -/
theorem selfMode_antitone (k : ℕ) : Antitone (selfMode k) :=
  antitone_nat_of_succ_le (selfMode_succ_le k)

#print axioms selfMode_succ_le
#print axioms selfMode_antitone
end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

theorem selfMode_zero (k : ℕ) : selfMode k 0 = 1 := by
  by_cases hk : k=0
  · simp [hk,selfMode]
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  simp [selfMode,div_self hkr]

/-- The sample-size block's self-mode envelope, including impossible counts
in its smaller members. -/
noncomputable def selfModeCap (L k : ℕ) : ℝ :=
  if k ≤ L then selfMode k (L-k) else 1

theorem selfModeCap_nonneg (L k : ℕ) : 0 ≤ selfModeCap L k := by
  unfold selfModeCap
  split_ifs
  · exact selfMode_nonneg _ _
  · norm_num

theorem selfMode_le_cap {n L k : ℕ} (hLn : L ≤ n) :
    selfMode k (n-k) ≤ selfModeCap L k := by
  unfold selfModeCap
  split_ifs
  · exact selfMode_antitone k (Nat.sub_le_sub_right hLn k)
  · simpa only [selfMode_zero] using selfMode_antitone k (Nat.zero_le (n-k))

/-- Exact inequality for the entire untruncated finite head in a box.
For a truncated head, use the same arbitrary cutoff B; the discarded
tails and directed numeral bounds are separate. -/
theorem finite_head_le_block {n L N B : ℕ} {l u p a a₀ : ℝ}
    (hL : L ≤ n) (hN : n ≤ N) (hp : 0 < p) (hpn : p < (n:ℝ))
    (hlp : l ≤ p) (hpu : p ≤ u) (huN : u < (N:ℝ)) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) :
    ∑ k ∈ Finset.range (min n B + 1),
      selfMode k (n-k) * exp (-a * countKL (n:ℝ) k p) ≤
    ∑ k ∈ Finset.range (min N B + 1),
      selfModeCap L k * exp (-a₀ * countKL (N:ℝ) k (max l (min (k:ℝ) u))) := by
  let f (k : ℕ) := selfModeCap L k * exp (-a₀ * countKL (N:ℝ) k (max l (min (k:ℝ) u)))
  have hf (k : ℕ) : 0 ≤ f k := by
    exact mul_nonneg (selfModeCap_nonneg _ _) (exp_pos _).le
  calc
    _ ≤ ∑ k ∈ Finset.range (min n B + 1), f k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ n :=
        le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (min_le_left _ _)
      have hkr : (k:ℝ) ≤ n := by exact_mod_cast hkn
      have hNr : (n:ℝ) ≤ N := by exact_mod_cast hN
      exact mul_le_mul (selfMode_le_cap hL)
        (clamped_tilt_le (Nat.cast_nonneg k) hkr hNr hp hpn hlp hpu huN ha₀ ha)
        (exp_pos _).le (selfModeCap_nonneg _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_)
      · intro k _ _
        exact hf k
      · omega

#print axioms finite_head_le_block
end AgrawalIV1
