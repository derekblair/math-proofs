namespace AgrawalIV1
open Real
def poissonQuickCellDev (j k : ℕ) : ℕ :=
  let l := (j-1)^2
  let u := min (j*j) poissonCap
  if 1024*k < l then poissonQuickDev k l else
  if u < 1024*k then poissonQuickDev k u else 0

theorem poissonQuickCellDev_sound (j k : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap) :
    (poissonQuickCellDev j k:ℝ) ≤ (2:ℝ)^40*poissonDev (k:ℝ) (poissonCellFit j k) := by
  let l := (j-1)^2
  let u := min (j*j) poissonCap
  have heL : coarseIntensityLo j = (l:ℝ)/1024 := by
    unfold coarseIntensityLo l
    push_cast
    rfl
  have heU : coarseIntensityHi poissonCap j = (u:ℝ)/1024 := by
    unfold coarseIntensityHi u
    push_cast
    rfl
  have hlu : l ≤ u := by
    unfold l u
    apply le_min ?_ hjcap.le
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hu : 0 < u := lt_min (Nat.mul_pos hj hj) (by norm_num [poissonCap])
  have hluR : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have hluD : (l:ℝ)/1024 ≤ (u:ℝ)/1024 := div_le_div_of_nonneg_right hluR (by norm_num)
  unfold poissonCellFit
  rw [heL,heU]
  unfold poissonQuickCellDev
  change ((if 1024*k < l then poissonQuickDev k l else
    if u < 1024*k then poissonQuickDev k u else 0 : ℕ):ℝ) ≤ _
  split_ifs with hL hR
  · have hLr : (1024:ℝ)*k < l := by exact_mod_cast hL
    have hL' : (k:ℝ) ≤ (l:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_left (hL'.trans hluD),max_eq_left hL']
    exact poissonQuickDev_sound _ _ (by omega)
  · have hRr : (u:ℝ) < (1024:ℝ)*k := by exact_mod_cast hR
    have hR' : (u:ℝ)/1024 ≤ (k:ℝ) := (div_le_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_right hR',max_eq_right hluD]
    exact poissonQuickDev_sound _ _ hu
  · have hLl : l ≤ 1024*k := le_of_not_gt hL
    have hRr : 1024*k ≤ u := le_of_not_gt hR
    have hLl' : (l:ℝ) ≤ (1024:ℝ)*k := by exact_mod_cast hLl
    have hRr' : (1024:ℝ)*k ≤ (u:ℝ) := by exact_mod_cast hRr
    have ha : (l:ℝ)/1024 ≤ k := (div_le_iff₀ (by norm_num)).2 (by linarith)
    have hb : (k:ℝ) ≤ (u:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_left hb,max_eq_right ha,poissonDev_self]
    norm_num


/-- Count-block lower deviance for any member of the cell, including a
block that intersects the cell. -/
theorem poissonQuick_block_lower {j lo hi k : ℕ} (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap)
    (hlo : lo ≤ k) (hhi : k ≤ hi) :
    ((if 1024*hi < (j-1)^2 then poissonQuickCellDev j hi else
      if min (j*j) poissonCap < 1024*lo then poissonQuickCellDev j lo else 0 : ℕ):ℝ) ≤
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
  change ((if 1024*hi<l then poissonQuickCellDev j hi else
    if u<1024*lo then poissonQuickCellDev j lo else 0 : ℕ):ℝ) ≤ _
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
    have H := poissonQuickCellDev_sound j hi hj hjcap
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
    have H := poissonQuickCellDev_sound j lo hj hjcap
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


end AgrawalIV1
