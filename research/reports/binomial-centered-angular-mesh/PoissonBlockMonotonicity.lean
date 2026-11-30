namespace AgrawalIV1
open Real
open scoped BigOperators

/-- The Poisson mass at its own mean decreases with the count. -/
theorem poissonMode_antitone : Antitone poissonMode := by
  apply antitone_nat_of_succ_le
  intro k
  cases k with
  | zero =>
    simpa [poissonMode] using (exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num))
  | succ k =>
    let m := k+1
    change poissonMode (m+1) ≤ poissonMode m
    have hm : 0 < m := by unfold m; omega
    have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
    have hm1 : 0 < (m:ℝ)+1 := by positivity
    have hF : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hpos (j : ℕ) (hj : 0 < j) : 0 < poissonMode j := by
      have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
      unfold poissonMode
      positivity
    apply (log_le_log_iff (hpos (m+1) (by omega)) (hpos m hm)).1
    rw [log_poissonMode hm,log_poissonMode (show 0 < m+1 by omega),Nat.factorial_succ]
    push_cast
    rw [log_mul hm1.ne' hF.ne']
    have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hm1 hmR)) hmR.le
    rw [log_div hm1.ne' hmR.ne'] at H
    have he : (m:ℝ)*(((m:ℝ)+1)/(m:ℝ)-1)=1 := by field_simp [hmR.ne']; ring
    rw [he] at H
    linarith only [H]

/-- Supporting-line comparison identifies the closest end of a count block
without differentiating at the zero count. -/
theorem poissonDev_count_tangent {y z m : ℝ} (hy : 0 ≤ y) (hz : 0 < z) (hm : 0 < m) :
    poissonDev z m+(y-z)*log (z/m) ≤ poissonDev y m := by
  have H := poissonDev_nonneg hy hz
  have E : poissonDev y m-(poissonDev z m+(y-z)*log (z/m))=poissonDev y z := by
    unfold poissonDev
    rw [mul_log_div_split y m hm,mul_log_div_split z m hm,mul_log_div_split y z hz,
      log_div hz.ne' hm.ne']
    ring
  linarith only [H,E]

theorem poissonDev_count_right {z y m : ℝ} (hm : 0 < m) (hmz : m ≤ z) (hzy : z ≤ y) :
    poissonDev z m ≤ poissonDev y m := by
  have hz := hm.trans_le hmz
  have h := poissonDev_count_tangent (hz.le.trans hzy) hz hm
  have hL : 0 ≤ log (z/m) := log_nonneg ((le_div_iff₀ hm).2 (by simpa using hmz))
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hzy) hL)).trans h

theorem poissonDev_count_left {z y m : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z)
    (hzm : z ≤ m) (hm : 0 < m) : poissonDev z m ≤ poissonDev y m := by
  rcases eq_or_lt_of_le (hy.trans hyz) with he | hz
  · have hy0 : y=0 := le_antisymm (he ▸ hyz) hy
    simpa [←he,hy0]
  have h := poissonDev_count_tangent hy hz hm
  have hL : log (z/m) ≤ 0 := log_nonpos (by positivity) ((div_le_one hm).2 hzm)
  exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hyz) hL)).trans h

/-- Count-block lower deviance for any member of the cell, including a
block that intersects the cell. -/
theorem poissonDev_block_lower {j lo hi k : ℕ} (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap)
    (hlo : lo ≤ k) (hhi : k ≤ hi) :
    ((if 1024*hi < (j-1)^2 then poissonCellDevNat j hi else
      if min (j*j) poissonCap < 1024*lo then poissonCellDevNat j lo else 0 : ℕ):ℝ) ≤
      (2:ℝ)^40*poissonDev (k:ℝ) (poissonCellFit j k) := by
  let l := (j-1)^2
  let u := min (j*j) poissonCap
  have heL : coarseIntensityLo j = (l:ℝ)/1024 := by unfold coarseIntensityLo l; push_cast; rfl
  have heU : coarseIntensityHi poissonCap j = (u:ℝ)/1024 := by unfold coarseIntensityHi u; push_cast; rfl
  have hlu : l ≤ u := by
    unfold l u
    apply le_min ?_ hjcap.le
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hulu : (l:ℝ)/1024 ≤ (u:ℝ)/1024 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlu) (by norm_num)
  have hush : 0 < u := lt_min (Nat.mul_pos hj hj) (by norm_num [poissonCap])
  change ((if 1024*hi<l then poissonCellDevNat j hi else
    if u<1024*lo then poissonCellDevNat j lo else 0 : ℕ):ℝ) ≤ _
  split_ifs with hL hR
  · have hh : (1024:ℝ)*hi < l := by exact_mod_cast hL
    have hh' : (hi:ℝ) ≤ (l:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    have hkl : (k:ℝ) ≤ hi := by exact_mod_cast hhi
    have hhit : poissonCellFit j hi = (l:ℝ)/1024 := by
      unfold poissonCellFit
      rw [heL,heU,min_eq_left (hh'.trans hulu),max_eq_left hh']
    have hkit : poissonCellFit j k = (l:ℝ)/1024 := by
      have hk := hkl.trans hh'
      unfold poissonCellFit
      rw [heL,heU,min_eq_left (hk.trans hulu),max_eq_left hk]
    rw [hkit]
    have H := poissonCellDevNat_sound j hi hj hjcap
    rw [hhit] at H
    exact H.trans (mul_le_mul_of_nonneg_left
      (poissonDev_count_left (by positivity) hkl hh' (by linarith [show (0:ℝ) ≤ hi by positivity]))
      (by positivity))
  · have hh : (u:ℝ) < 1024*lo := by exact_mod_cast hR
    have hh' : (u:ℝ)/1024 ≤ lo := (div_le_iff₀ (by norm_num)).2 (by linarith)
    have hkl : (lo:ℝ) ≤ k := by exact_mod_cast hlo
    have hhit : poissonCellFit j lo = (u:ℝ)/1024 := by
      unfold poissonCellFit
      rw [heL,heU,min_eq_right hh',max_eq_right hulu]
    have hkit : poissonCellFit j k = (u:ℝ)/1024 := by
      have hk := hh'.trans hkl
      unfold poissonCellFit
      rw [heL,heU,min_eq_right hk,max_eq_right hulu]
    rw [hkit]
    have H := poissonCellDevNat_sound j lo hj hjcap
    rw [hhit] at H
    exact H.trans (mul_le_mul_of_nonneg_left
      (poissonDev_count_right (div_pos (by exact_mod_cast hush) (by norm_num)) hh' hkl)
      (by positivity))
  · by_cases hk : k=0
    · subst k
      simp [poissonDev]
      unfold poissonCellFit
      rw [heL,heU]
      positivity
    · have huR : 0 < (u:ℝ)/1024 := div_pos (by exact_mod_cast hush) (by norm_num)
      have hfit : 0 < poissonCellFit j k := by
        unfold poissonCellFit
        rw [heL,heU]
        exact (lt_min (by exact_mod_cast (show 0 < k by omega)) huR).trans_le (le_max_right _ _)
      simp only [Nat.cast_zero]
      exact mul_nonneg (by positivity) (poissonDev_nonneg (by positivity) hfit)

#print axioms poissonMode_antitone
#print axioms poissonDev_block_lower
end AgrawalIV1
