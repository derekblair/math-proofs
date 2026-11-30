  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_exp]
  ring

def poissonModeLogUpper (k : ℕ) : ℤ :=
  k*censusLogHi k-logFactorialScaled censusLogLo k-(k:ℤ)*2^40

def poissonMassNat (k : ℕ) : ℕ :=
  if k=0 then 2^40 else
    let u := poissonModeLogUpper k
    if 0 ≤ u then 2^40 else expFast40 (modeIndex u)

theorem poissonMassNat_sound (k : ℕ) :
    poissonMode k ≤ (poissonMassNat k:ℝ)/(2:ℝ)^40 := by
  by_cases hk : k=0
  · norm_num [poissonMassNat,hk]
    exact poissonMode_le_one 0
  let u := poissonModeLogUpper k
  by_cases hu : 0 ≤ u
  · norm_num [poissonMassNat,hk,hu,u]
    exact poissonMode_le_one k
  have hk' : 0 < k := by omega
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk'
  have hFact : (logFactorialScaled censusLogLo k:ℝ) ≤ (2:ℝ)^40*log (k.factorial:ℝ) := by
    unfold logFactorialScaled
    rw [log_factorial_eq,Finset.mul_sum]
    push_cast
    apply Finset.sum_le_sum
    intro j _
    exact_mod_cast (censusLog_bounds (j+1) (by omega)).1
  have hval : (2:ℝ)^40*log (poissonMode k) ≤ (u:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (censusLog_bounds k hk').2 hkR.le
    rw [log_poissonMode hk']
    unfold u poissonModeLogUpper
    push_cast
    linarith only [h,hFact]
  have hlog : log (poissonMode k) ≤ (u:ℝ)/(2:ℝ)^40 :=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hval)
  have hm : 0 < poissonMode k := by unfold poissonMode; positivity
  have hh := Real.exp_le_exp.mpr hlog
  rw [exp_log hm] at hh
  have hex := expFast40_sound (modeIndex u)
    (show modeIndex u ≤ 32768 from min_le_left _ _) (modeIndex_le u (by omega))
  have hy := hh.trans (by simpa only [neg_div,neg_neg] using hex)
  simpa [poissonMassNat,hk,hu,u] using hy

def poissonDevNatAt (k z : ℕ) : ℕ :=
  ((k:ℤ)*censusLogLo k - (k:ℤ)*(logRatScaled z 1024).2 -
    (k:ℤ)*2^40 + (z:ℤ)*2^30).toNat

theorem poissonDevNatAt_sound (k z : ℕ) (hz : 0 < z) :
    (poissonDevNatAt k z:ℝ) ≤ (2:ℝ)^40*poissonDev k ((z:ℝ)/1024) := by
  have hzR : 0 < (z:ℝ)/1024 := div_pos (by exact_mod_cast hz) (by norm_num)
  have hl : (k:ℝ)*(censusLogLo k:ℝ) ≤ (k:ℝ)*((2:ℝ)^40*log (k:ℝ)) := by
    by_cases hk : k=0
    · simp [hk]
    exact mul_le_mul_of_nonneg_left (censusLog_bounds k (by omega)).1 (by positivity)
  have hu := (logRatScaled_sound hz (show 0 < (1024:ℕ) by decide)).2
  simp only [Nat.cast_ofNat] at hu
  have hU := mul_le_mul_of_nonneg_left hu (show 0 ≤ (k:ℝ) by positivity)
  let w : ℤ := (k:ℤ)*censusLogLo k - (k:ℤ)*(logRatScaled z 1024).2 -
    (k:ℤ)*2^40 + (z:ℤ)*2^30
  have hh : (w:ℝ) ≤ (2:ℝ)^40*poissonDev k ((z:ℝ)/1024) := by
    unfold w poissonDev
    push_cast
    rw [mul_log_div_split _ _ hzR]
    norm_num at *
    linarith only [hl,hU]
  by_cases hw : 0 ≤ w
  · have hcast : (w.toNat:ℝ)=(w:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw
    change (w.toNat:ℝ) ≤ _
    rwa [hcast]
  · change (w.toNat:ℝ) ≤ _
    rw [Int.toNat_eq_zero.mpr (by omega),Nat.cast_zero]
    exact mul_nonneg (by positivity) (poissonDev_nonneg (by positivity) hzR)

def poissonCellDevNat (j k : ℕ) : ℕ :=
  let l := (j-1)^2
  let u := min (j*j) poissonCap
  if 1024*k < l then poissonDevNatAt k l else
  if u < 1024*k then poissonDevNatAt k u else 0

theorem poissonCellDevNat_sound (j k : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap) :
    (poissonCellDevNat j k:ℝ) ≤ (2:ℝ)^40*poissonDev (k:ℝ) (poissonCellFit j k) := by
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
  unfold poissonCellDevNat
  change ((if 1024*k < l then poissonDevNatAt k l else
    if u < 1024*k then poissonDevNatAt k u else 0 : ℕ):ℝ) ≤ _
  split_ifs with hL hR
  · have hLr : (1024:ℝ)*k < l := by exact_mod_cast hL
    have hL' : (k:ℝ) ≤ (l:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_left (hL'.trans hluD),max_eq_left hL']
    exact poissonDevNatAt_sound _ _ (by omega)
  · have hRr : (u:ℝ) < (1024:ℝ)*k := by exact_mod_cast hR
    have hR' : (u:ℝ)/1024 ≤ (k:ℝ) := (div_le_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_right hR',max_eq_right hluD]
    exact poissonDevNatAt_sound _ _ hu
  · have hLl : l ≤ 1024*k := le_of_not_gt hL
    have hRr : 1024*k ≤ u := le_of_not_gt hR
    have hLl' : (l:ℝ) ≤ (1024:ℝ)*k := by exact_mod_cast hLl
    have hRr' : (1024:ℝ)*k ≤ (u:ℝ) := by exact_mod_cast hRr
    have ha : (l:ℝ)/1024 ≤ k := (div_le_iff₀ (by norm_num)).2 (by linarith)
    have hb : (k:ℝ) ≤ (u:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_left hb,max_eq_right ha,poissonDev_self]
    norm_num



end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

def poissonRow (j r : ℕ) : ℕ :=
  rowFastNumerator 1599 r poissonMassNat (poissonCellDevNat j)

theorem poissonBox_le_row (j r : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap) :
    poissonBox j (rateLo r) ≤ (poissonRow j r:ℝ)/(2:ℝ)^80 := by
  let v (k : ℕ) := poissonMassNat k *
    expFast40 (devExpIndex (rateScaled r) (poissonCellDevNat j k))
  have hs : poissonBox j (rateLo r) ≤ ∑ k ∈ Finset.range 1600, (v k:ℝ)/(2:ℝ)^80 := by
    unfold poissonBox
    apply Finset.sum_le_sum
    intro k _
    rw [rateLo_eq_scaled]
    calc
      _ ≤ ((poissonMassNat k:ℝ)/(2:ℝ)^40) *
          ((expFast40 (devExpIndex (rateScaled r) (poissonCellDevNat j k)):ℝ)/(2:ℝ)^40) :=
        mul_le_mul (poissonMassNat_sound k)
          (devExpIndex_fast_sound _ _ (poissonCellDevNat_sound j k hj hjcap))
          (exp_pos _).le (by positivity)
      _ = _ := by unfold v; push_cast; ring
  rw [← Finset.sum_div] at hs
  refine hs.trans ?_
  unfold poissonRow rowFastNumerator
  change _ ≤ (((∑ k ∈ Finset.range 1600, v k)+65536:ℕ):ℝ)/(2:ℝ)^80
  push_cast
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def poissonTangentNum (q : ℚ) (r : ℕ) : ℤ :=
  ⌊(197/200:ℚ)*(3/q-1-((rateScaled r:ℚ)/65536)/q^3)*(2:ℚ)^80⌋

theorem poissonTangentNum_sound (q : ℚ) (r : ℕ) :
    (poissonTangentNum q r:ℝ)/(2:ℝ)^80 ≤ (197/200:ℝ)*tangentLine (q:ℝ) (rateLo r) := by
  let v : ℚ := (197/200:ℚ)*(3/q-1-((rateScaled r:ℚ)/65536)/q^3)*(2:ℚ)^80
  have h : ((⌊v⌋:ℤ):ℚ) ≤ v := Int.floor_le v
  have hR : ((((⌊v⌋:ℤ):ℚ)):ℝ) ≤ (v:ℝ) := Rat.cast_le.mpr h
  dsimp only [v] at hR
  push_cast at hR
  unfold poissonTangentNum tangentLine
  rw [rateLo_eq_scaled]
  apply (div_le_iff₀ (by positivity)).2
  rw [show (2:ℝ)^16=65536 by norm_num]
  exact hR

def PoissonIntegerGuard : Prop := ∀ j : ℕ, 0 < j → j ≤ 906 → (j-1)^2 < poissonCap →
    (poissonRow j 10:ℤ) ≤ poissonTangentNum (39/64) 10 ∧
    (poissonRow j 32:ℤ) ≤ min (poissonTangentNum (39/64) 32) (poissonTangentNum (29/32) 32) ∧
    (poissonRow j 56:ℤ) ≤ poissonTangentNum (29/32) 56

theorem poissonSecantGuard_of_integer (h : PoissonIntegerGuard) : PoissonSecantGuard := by
  intro j hj hj₁ hjcap
  obtain ⟨h0,h1,h2⟩ := h j hj hj₁ hjcap
  have step (r : ℕ) (q : ℚ) (hh : (poissonRow j r:ℤ) ≤ poissonTangentNum q r) :
      poissonBox j (rateLo r) ≤ (197/200:ℝ)*tangentLine (q:ℝ) (rateLo r) := by
    refine (poissonBox_le_row j r hj hjcap).trans ?_
    have hh' : (poissonRow j r:ℝ) ≤ (poissonTangentNum q r:ℝ) := by exact_mod_cast hh
    exact (div_le_div_of_nonneg_right hh' (by positivity)).trans (poissonTangentNum_sound q r)
  refine ⟨?_,?_,?_⟩
  · have h := step 10 (39/64) h0
    norm_num at h ⊢
    exact h
  · have hl := step 32 (39/64) (h1.trans (min_le_left _ _))
    have hr := step 32 (29/32) (h1.trans (min_le_right _ _))
    rcases le_total (tangentLine (39/64) (rateLo 32)) (tangentLine (29/32) (rateLo 32)) with he|he
    · rw [min_eq_left he]
      norm_num at hl ⊢
      exact hl
    · rw [min_eq_right he]
      norm_num at hr ⊢
      exact hr
  · have h := step 56 (29/32) h2
    norm_num at h ⊢
    exact h

theorem large_n_sparse_of_poisson_integer
    {n : ℕ} {p a : ℝ} (hn : 55000 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (h : PoissonIntegerGuard) :
    ∑ k ∈ Finset.range (n+1), BinomialAngularKL.countMass n p k *
      exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a :=
  large_n_sparse_of_poissonHead hn hp hp₂ hvar ha ha₁
    (poissonHeadGuard_of_secants (poissonSecantGuard_of_integer h))



end AgrawalIV1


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



end AgrawalIV1


namespace AgrawalIV1
open scoped BigOperators

/-- A structural fuel recursion for clipped positive-length consecutive blocks. -/
def clippedBlockFold (M : ℕ) (width : ℕ → ℕ) (term : ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, l =>
    if l < M then
      let u := min M (l+(max 1 (width l)))
      term l u + clippedBlockFold M width term fuel u
    else 0

theorem clippedBlockFold_sound {M : ℕ} {width : ℕ → ℕ} {term : ℕ → ℕ → ℕ}
    {f : ℕ → ℝ} {D : ℝ} (hD : 0 < D)
    (hterm : ∀ l u : ℕ, l < u → u ≤ M →
      ∑ k ∈ Finset.Ico l u, f k ≤ (term l u:ℝ)/D)
    (fuel l : ℕ) (hf : M-l ≤ fuel) :
    ∑ k ∈ Finset.Ico l M, f k ≤ (clippedBlockFold M width term fuel l:ℝ)/D := by
  induction fuel generalizing l with
  | zero =>
    have h : M ≤ l := by omega
    simp [Finset.Ico_eq_empty_of_le h,clippedBlockFold]
  | succ fuel ih =>
    by_cases hl : l<M
    · let u := min M (l+max 1 (width l))
      have hu : u≤M := min_le_left _ _
      have hw : 1 ≤ max 1 (width l) := le_max_left _ _
      have hlt : l<u := lt_min hl (by omega)
      have hnext : M-u ≤ fuel := by omega
      have hempty : Disjoint (Finset.Ico l u) (Finset.Ico u M) := by
        apply Finset.disjoint_left.mpr
        intro k h1 h2
        exact (Nat.not_lt_of_ge (Finset.mem_Ico.1 h2).1) (Finset.mem_Ico.1 h1).2
      rw [←Finset.Ico_union_Ico_eq_Ico hlt.le hu,Finset.sum_union hempty]
      have hh := add_le_add (hterm l u hlt hu) (ih u hnext)
      simp only [clippedBlockFold,if_pos hl]
      change _ ≤ ((term l u+clippedBlockFold M width term fuel u:ℕ):ℝ)/D
      rw [Nat.cast_add,add_div]
      exact hh
    · have h : M≤l := Nat.le_of_not_gt hl
      simp [Finset.Ico_eq_empty_of_le h,clippedBlockFold,hl]


end AgrawalIV1


namespace AgrawalIV1
open Real
open scoped BigOperators

def poissonBlockWidth (j l : ℕ) : ℕ :=
  let m := (j-1)^2/1024
  let u := min (j*j) poissonCap
  let d := max l m-min l m
  1+(d-2*(u.sqrt/32+1))/5

def poissonBlockDev (j l u : ℕ) : ℕ :=
  if 1024*(u-1)<(j-1)^2 then poissonCellDevNat j (u-1) else
  if min (j*j) poissonCap<1024*l then poissonCellDevNat j l else 0

def poissonBlockTerm (j r l u : ℕ) : ℕ :=
  (u-l)*poissonMassNat l*expFast40 (devExpIndex (rateScaled r) (poissonBlockDev j l u))

def poissonBlockedRow (j r : ℕ) : ℕ :=
  clippedBlockFold 1600 (poissonBlockWidth j) (poissonBlockTerm j r) 1600 0 + 65536

theorem poissonBlockTerm_sound (j r l u : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap) :
    ∑ k ∈ Finset.Ico l u, poissonMode k*exp (-rateLo r*poissonDev (k:ℝ) (poissonCellFit j k))
      ≤ (poissonBlockTerm j r l u:ℝ)/(2:ℝ)^80 := by
  let b := (poissonMassNat l:ℝ)/(2:ℝ)^40
  let c := (expFast40 (devExpIndex (rateScaled r) (poissonBlockDev j l u)):ℝ)/(2:ℝ)^40
  calc
    _ ≤ ∑ k ∈ Finset.Ico l u, b*c := by
      apply Finset.sum_le_sum
      intro k hk
      have hl := (Finset.mem_Ico.1 hk).1
      have hu := (Finset.mem_Ico.1 hk).2
      have hd := poissonDev_block_lower (j:=j) (lo:=l) (hi:=u-1) (k:=k) hj hjcap hl (by omega)
      have hm := (poissonMode_antitone hl).trans (poissonMassNat_sound l)
      rw [rateLo_eq_scaled]
      exact mul_le_mul hm (devExpIndex_fast_sound _ _ hd) (exp_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
      unfold poissonBlockTerm b c
      push_cast
      ring

theorem poissonBox_le_blocked_row (j r : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap) :
    poissonBox j (rateLo r) ≤ (poissonBlockedRow j r:ℝ)/(2:ℝ)^80 := by
  have H := clippedBlockFold_sound (width:=poissonBlockWidth j) (M:=1600) (D:=(2:ℝ)^80)
    (by positivity) (fun l u _ _ => poissonBlockTerm_sound j r l u hj hjcap) 1600 0 (by decide)
  unfold poissonBox
  rw [Nat.Ico_zero_eq_range] at H
  exact H.trans (div_le_div_of_nonneg_right (by unfold poissonBlockedRow; exact_mod_cast Nat.le_add_right _ _)
    (by positivity))

def PoissonBlockedGuard : Prop := ∀ j : ℕ, 0 < j → j ≤ 906 → (j-1)^2 < poissonCap →
    (poissonBlockedRow j 10:ℤ) ≤ poissonTangentNum (39/64) 10 ∧
    (poissonBlockedRow j 32:ℤ) ≤ min (poissonTangentNum (39/64) 32) (poissonTangentNum (29/32) 32) ∧
    (poissonBlockedRow j 56:ℤ) ≤ poissonTangentNum (29/32) 56

theorem poissonSecantGuard_of_blocked (h : PoissonBlockedGuard) : PoissonSecantGuard := by
  intro j hj hj₁ hjcap
  obtain ⟨h0,h1,h2⟩ := h j hj hj₁ hjcap
  have step (r : ℕ) (q : ℚ) (hh : (poissonBlockedRow j r:ℤ) ≤ poissonTangentNum q r) :
      poissonBox j (rateLo r) ≤ (197/200:ℝ)*tangentLine (q:ℝ) (rateLo r) := by
    refine (poissonBox_le_blocked_row j r hj hjcap).trans ?_
    have hh' : (poissonBlockedRow j r:ℝ) ≤ (poissonTangentNum q r:ℝ) := by exact_mod_cast hh
    exact (div_le_div_of_nonneg_right hh' (by positivity)).trans (poissonTangentNum_sound q r)
  refine ⟨?_,?_,?_⟩
  · have h := step 10 (39/64) h0
    norm_num at h ⊢
    exact h
  · have hl := step 32 (39/64) (h1.trans (min_le_left _ _))
    have hr := step 32 (29/32) (h1.trans (min_le_right _ _))
    rcases le_total (tangentLine (39/64) (rateLo 32)) (tangentLine (29/32) (rateLo 32)) with he|he
    · rw [min_eq_left he]
      norm_num at hl ⊢
      exact hl
    · rw [min_eq_right he]
      norm_num at hr ⊢
      exact hr
  · have h := step 56 (29/32) h2
    norm_num at h ⊢
    exact h

theorem large_n_sparse_of_poisson_blocked
    {n : ℕ} {p a : ℝ} (hn : 55000 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (h : PoissonBlockedGuard) :
    ∑ k ∈ Finset.range (n+1), BinomialAngularKL.countMass n p k *
      exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a :=
  large_n_sparse_of_poissonHead hn hp hp₂ hvar ha ha₁
    (poissonHeadGuard_of_secants (poissonSecantGuard_of_blocked h))



end AgrawalIV1


namespace AgrawalIV1
open Real Set

noncomputable def atanh3 (q : ℝ) : ℝ := q+q^3/3+q^5/5

private noncomputable def atanhCore (q : ℝ) : ℝ := (log (1+q)-log (1-q))/2

private theorem atanhDerivative {q : ℝ} (h0 : -1 < q) (h1 : q < 1) :
    HasDerivAt atanhCore (1/(1-q^2)) q := by
  have hp : 0 < 1+q := by linarith
  have hm : 0 < 1-q := by linarith
  have L := (hasDerivAt_log hp.ne').comp q ((hasDerivAt_id q).const_add 1)
  have R := (hasDerivAt_log hm.ne').comp q ((hasDerivAt_id q).const_sub 1)
  convert (L.sub R).div_const 2 using 1
  · rfl
  · have hsq : 1-q^2 ≠ 0 := by
      rw [show 1-q^2=(1-q)*(1+q) by ring]
      positivity
    field_simp [hp.ne',hm.ne',hsq]
    ring

private theorem atanh3Derivative (q : ℝ) :
    HasDerivAt atanh3 (1+q^2+q^4) q := by
  have h := hasDerivAt_id q
  convert (h.add ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5) using 1
  · rfl
  · simp [id_eq] <;> ring

private theorem atanhErrorDerivative {q : ℝ} (h0 : -1 < q) (h1 : q < 1) :
    HasDerivAt (fun t => atanhCore t-atanh3 t) (q^6/(1-q^2)) q := by
  have hz : 0 < 1-q^2 := by nlinarith
  convert (atanhDerivative h0 h1).sub (atanh3Derivative q) using 1
  field_simp [hz.ne']
  ring

private theorem derivative_nonneg_endpoint {f : ℝ → ℝ} {g : ℝ → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hd : ∀ t ∈ Icc 0 q, HasDerivAt f (g t) t) (hg : ∀ t ∈ Icc 0 q, 0 ≤ g t) :
    f 0 ≤ f q := by
  have h : MonotoneOn f (Icc 0 q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hd t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have he : t ∈ Icc 0 q := ⟨ht.1.le,ht.2.le⟩
      rw [(hd t he).deriv]
      exact hg _ he
  exact h ⟨le_rfl,hq⟩ ⟨hq,le_rfl⟩ hq

/-- Three atanh terms and a directed geometric remainder on the full interval. -/
theorem atanh3_bounds {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    atanh3 q ≤ (log (1+q)-log (1-q))/2 ∧
    (log (1+q)-log (1-q))/2 ≤ atanh3 q+q^7/(7*(1-q^2)) := by
  have hd (t) (ht : t ∈ Icc 0 q) : HasDerivAt (fun x => atanhCore x-atanh3 x)
      (t^6/(1-t^2)) t :=
    atanhErrorDerivative (by linarith [ht.1]) (ht.2.trans_lt h1)
  have hz (t) (ht : t ∈ Icc 0 q) : 0 < 1-t^2 := by
    have ht' : t < 1 := ht.2.trans_lt h1
    rw [show 1-t^2=(1-t)*(1+t) by ring]
    exact mul_pos (by linarith) (by linarith [ht.1])
  have hL := derivative_nonneg_endpoint h0 hd (fun t ht => div_nonneg (by positivity) (hz t ht).le)
  have hx : 0 < 1-q^2 := hz q ⟨h0,le_rfl⟩
  let F := fun t : ℝ => t^7/(7*(1-q^2))-(atanhCore t-atanh3 t)
  have hD (t) (ht : t ∈ Icc 0 q) :
      HasDerivAt F (t^6/(1-q^2)-t^6/(1-t^2)) t := by
    convert ((((hasDerivAt_id t).pow 7).div_const (7*(1-q^2))).sub (hd t ht)) using 1
    · rfl
    · simp [id_eq]
      field_simp [hx.ne']
  have hG (t) (ht : t ∈ Icc 0 q) : 0 ≤ t^6/(1-q^2)-t^6/(1-t^2) := by
    apply sub_nonneg.2
    apply div_le_div_of_nonneg_left (by positivity) hx
    have H := pow_le_pow_left₀ ht.1 ht.2 2
    linarith
  have hU := derivative_nonneg_endpoint h0 hD hG
  dsimp [F,atanhCore,atanh3] at hL hU ⊢
  norm_num at hL hU
  constructor <;> linarith only [hL,hU]


end AgrawalIV1


namespace AgrawalIV1
open Real

/-- Lower deviance from three terms in the upper count half. -/
theorem poissonDev_atanh_right {y m : ℝ} (hm : 0 < m) (hmy : m ≤ y) :
    let S := y+m
    let q := (y-m)/S
    S*((1+q)*atanh3 q-q) ≤ poissonDev y m := by
  dsimp only
  let S := y+m
  let q := (y-m)/S
  have hy := hm.trans_le hmy
  have hS : 0 < S := by dsimp [S]; positivity
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.2 hmy) hS.le
  have hq1 : q < 1 := (div_lt_one hS).2 (by dsimp [S]; linarith)
  have hB : S*q=y-m := by dsimp [q]; field_simp [hS.ne']
  have hA : S*(1+q)=2*y := by dsimp [S] at *; linarith only [hB,show (y+m)*(1+q)=(y+m)+(y+m)*q by ring]
  have hC : S*(1-q)=2*m := by dsimp [S] at *; linarith only [hB,show (y+m)*(1-q)=(y+m)-(y+m)*q by ring]
  have hP : 0 < 1+q := by linarith
  have hQ : 0 < 1-q := by linarith
  have hR : (1+q)/(1-q)=y/m := by
    apply (div_eq_div_iff hQ.ne' hm.ne').2
    have h1 : S*((1+q)*m)=2*y*m := by rw [←mul_assoc,hA]
    have h2 : S*(y*(1-q))=2*y*m := by rw [mul_left_comm,hC]; ring
    exact mul_left_cancel₀ hS.ne' (h1.trans h2.symm)
  have hL : log (y/m)=log (1+q)-log (1-q) := by
    rw [←hR,log_div hP.ne' hQ.ne']
  have H := mul_le_mul_of_nonneg_left (atanh3_bounds hq hq1).1 (by positivity : 0 ≤ 1+q)
  have HH := mul_le_mul_of_nonneg_left (sub_le_sub_right H q) hS.le
  change S*((1+q)*atanh3 q-q) ≤ _
  refine HH.trans_eq ?_
  unfold poissonDev
  rw [mul_sub,←mul_assoc,hA,hB,hL]
  ring

/-- Below the mean, the upper atanh error is multiplied by 1-q.
It cancels the potentially singular factor in the denominator. -/
theorem poissonDev_atanh_left {y m : ℝ} (hy : 0 < y) (hym : y ≤ m) :
    let S := y+m
    let q := (m-y)/S
    S*(q-(1-q)*atanh3 q-q^7/(7*(1+q))) ≤ poissonDev y m := by
  dsimp only
  let S := y+m
  let q := (m-y)/S
  have hm := hy.trans_le hym
  have hS : 0 < S := by dsimp [S]; positivity
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.2 hym) hS.le
  have hq1 : q < 1 := (div_lt_one hS).2 (by dsimp [S]; linarith)
  have hB : S*q=m-y := by dsimp [q]; field_simp [hS.ne']
  have hA : S*(1-q)=2*y := by dsimp [S] at *; linarith only [hB,show (y+m)*(1-q)=(y+m)-(y+m)*q by ring]
  have hC : S*(1+q)=2*m := by dsimp [S] at *; linarith only [hB,show (y+m)*(1+q)=(y+m)+(y+m)*q by ring]
  have hP : 0 < 1+q := by linarith
  have hQ : 0 < 1-q := by linarith
  have hR : (1-q)/(1+q)=y/m := by
    apply (div_eq_div_iff hP.ne' hm.ne').2
    have h1 : S*((1-q)*m)=2*y*m := by rw [←mul_assoc,hA]
    have h2 : S*(y*(1+q))=2*y*m := by rw [mul_left_comm,hC]; ring
    exact mul_left_cancel₀ hS.ne' (h1.trans h2.symm)
  have hL : log (y/m)=log (1-q)-log (1+q) := by
    rw [←hR,log_div hQ.ne' hP.ne']
  have hF : (1-q)*(q^7/(7*(1-q^2)))=q^7/(7*(1+q)) := by
    rw [show 1-q^2=(1-q)*(1+q) by ring]
    field_simp [hP.ne',hQ.ne']
  have H := mul_le_mul_of_nonneg_left (atanh3_bounds hq hq1).2 hQ.le
  rw [mul_add,hF] at H
  have HH := mul_le_mul_of_nonneg_left (sub_le_sub_left H q) hS.le
  change S*(q-(1-q)*atanh3 q-q^7/(7*(1+q))) ≤ _
  refine (le_of_eq (by ring :
    S*(q-(1-q)*atanh3 q-q^7/(7*(1+q)))=
    S*(q-((1-q)*atanh3 q+q^7/(7*(1+q)))))).trans (HH.trans_eq ?_)
  unfold poissonDev
  rw [mul_sub,hB,←mul_assoc,hA,hL]
  ring



end AgrawalIV1


namespace AgrawalIV1
open Real Stirling

def atanh3Rat (q : ℚ) : ℚ := q+q^3/3+q^5/5

def poissonRatDev (y m : ℚ) : ℚ :=
  if y=0 then m else
    let S := y+m
    if m≤y then
      let q := (y-m)/S
      S*((1+q)*atanh3Rat q-q)
    else
      let q := (m-y)/S
      S*(q-(1-q)*atanh3Rat q-q^7/(7*(1+q)))

theorem poissonRatDev_sound {y m : ℚ} (hy : 0 ≤ y) (hm : 0 < m) :
    (poissonRatDev y m:ℝ) ≤ poissonDev (y:ℝ) (m:ℝ) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold poissonRatDev
  split_ifs with hzero hgt
  · subst y
    simp [poissonDev]
  · have hR : (m:ℝ) ≤ y := by exact_mod_cast hgt
    dsimp only
    push_cast
    simpa [atanh3Rat,atanh3] using poissonDev_atanh_right hmR hR
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hzero)
    have hp : 0 < (y:ℝ) := by exact_mod_cast hy'
    have hR : (y:ℝ) ≤ m := by exact_mod_cast le_of_not_ge hgt
    dsimp only
    push_cast
    simpa [atanh3Rat,atanh3] using poissonDev_atanh_left hp hR

def poissonQuickDev (k z : ℕ) : ℕ :=
  ⌊max 0 (poissonRatDev (k:ℚ) ((z:ℚ)/1024))*(2:ℚ)^40⌋.toNat

theorem poissonQuickDev_sound (k z : ℕ) (hz : 0 < z) :
    (poissonQuickDev k z:ℝ) ≤ (2:ℝ)^40*poissonDev (k:ℝ) ((z:ℝ)/1024) := by
  let w : ℚ := max 0 (poissonRatDev (k:ℚ) ((z:ℚ)/1024))*(2:ℚ)^40
  have hzQ : 0 < (z:ℚ)/1024 := div_pos (by exact_mod_cast hz) (by norm_num)
  have hzR : 0 < (z:ℝ)/1024 := div_pos (by exact_mod_cast hz) (by norm_num)
  have h := poissonRatDev_sound (show (0:ℚ) ≤ k by positivity) hzQ
  push_cast at h
  have ho : (0:ℤ) ≤ ⌊w⌋ := Int.le_floor.mpr (by dsimp [w]; positivity)
  have hF := Rat.cast_le (K:=ℝ).mpr (Int.floor_le w)
  change ((⌊w⌋.toNat:ℕ):ℝ) ≤ _
  have hC : (⌊w⌋.toNat:ℝ)=(⌊w⌋:ℤ) := by exact_mod_cast Int.toNat_of_nonneg ho
  rw [hC]
  push_cast at hF
  refine hF.trans ?_
  dsimp only [w]
  push_cast
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left
  · exact max_le (poissonDev_nonneg (by positivity) hzR) h
  · positivity

def poissonMassRoot (k : ℕ) : ℕ := (2*k*3141592653*10^9).sqrt
def poissonQuickMass (k : ℕ) : ℕ :=
  if k<8 then poissonMassNat k else ceilDivNat (2^40*10^9) (poissonMassRoot k)

theorem poissonMode_stirling_bound {k : ℕ} (hk : 0 < k) :
    poissonMode k ≤ (sqrt (2*π*(k:ℝ)))⁻¹ := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hfac : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have he : poissonMode k=(scaledFactorial k)⁻¹ := by
    unfold poissonMode scaledFactorial
    rw [exp_neg]
    field_simp [hfac.ne',(pow_pos hkR _).ne',(exp_pos _).ne']
  rw [he,scaledFactorial_stirling hk]
  have hS := mul_le_mul_of_nonneg_right (sqrt_pi_le_stirlingSeq hk.ne') (sqrt_nonneg (2*(k:ℝ)))
  have hsp : 0 ≤ π := pi_pos.le
  have hEq : sqrt (2*π*(k:ℝ))=sqrt π*sqrt (2*(k:ℝ)) := by
    rw [show 2*π*(k:ℝ)=π*(2*(k:ℝ)) by ring,sqrt_mul hsp]
  rw [hEq]
  exact inv_anti₀ (by positivity) hS

theorem poissonMassRoot_le {k : ℕ} :
    (poissonMassRoot k:ℝ)/10^9 ≤ sqrt (2*π*(k:ℝ)) := by
  have hpi : (3141592653/10^9:ℝ) ≤ π := by linarith [Real.pi_gt_d20]
  have h := Nat.sqrt_le' (2*k*3141592653*10^9)
  have hR : (poissonMassRoot k:ℝ)^2 ≤ 2*(k:ℝ)*3141592653*10^9 := by
    unfold poissonMassRoot
    exact_mod_cast h
  apply (le_sqrt (by positivity) (by positivity)).2
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hR,mul_le_mul_of_nonneg_right hpi (show 0 ≤ 2*(k:ℝ)*10^18 by positivity)]

theorem poissonQuickMass_sound (k : ℕ) :
    poissonMode k ≤ (poissonQuickMass k:ℝ)/(2:ℝ)^40 := by
  unfold poissonQuickMass
  split_ifs with hk
  · exact poissonMassNat_sound k
  have hk0 : 0 < k := by omega
  have hr : 0 < poissonMassRoot k := by
    unfold poissonMassRoot
    have hh : 1 ≤ (2*k*3141592653*10^9).sqrt :=
      Nat.le_sqrt'.2 (by
        rw [one_pow]
        exact Nat.succ_le_iff.mpr (by positivity))
    omega
  have hrR : 0 < (poissonMassRoot k:ℝ) := by exact_mod_cast hr
  have H := (poissonMode_stirling_bound hk0).trans
    (inv_anti₀ (div_pos hrR (by norm_num)) (poissonMassRoot_le (k:=k)))
  refine H.trans ?_
  have hc := le_ceilDivNat_mul (2^40*10^9) (poissonMassRoot k) hr
  have hR : (2:ℝ)^40*10^9 ≤ (ceilDivNat (2^40*10^9) (poissonMassRoot k):ℝ)*(poissonMassRoot k:ℝ) := by
    exact_mod_cast hc
  rw [inv_div]
  exact (div_le_div_iff₀ hrR (by positivity)).2 (by linarith only [hR])



end AgrawalIV1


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


namespace AgrawalIV1
open Real
open scoped BigOperators

def quickExpIndex (v : ℕ) : ℕ := (v/8)*8

theorem quickExpUpper_sound (a d : ℕ) {Y : ℝ} (hd : (d:ℝ) ≤ (2:ℝ)^40*Y) :
    exp (-((a:ℝ)/(2:ℝ)^16)*Y) ≤
      ((expFast40 (quickExpIndex (devExpIndex a d)):ℕ):ℝ)/(2:ℝ)^40 := by
  rw [neg_mul]
  have hb : quickExpIndex (devExpIndex a d) ≤ devExpIndex a d := Nat.div_mul_le_self _ _
  refine expFast40_sound _ (hb.trans (show devExpIndex a d ≤ 32768 from min_le_left _ _)) ?_
  have h₁ : quickExpIndex (devExpIndex a d)*(2^46) ≤ a*d := by
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    unfold devExpIndex
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have h₁' : (quickExpIndex (devExpIndex a d):ℝ)*(2:ℝ)^46 ≤ (a:ℝ)*(d:ℝ) := by exact_mod_cast h₁
  have h₂ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg a : (0:ℝ)≤a)
  norm_num at h₁' h₂
  rw [show (2:ℝ)^16=65536 by norm_num]
  linarith only [h₁',h₂]

def poissonFastBlockDev (j l u : ℕ) : ℕ :=
  if 1024*(u-1)<(j-1)^2 then poissonQuickCellDev j (u-1) else
  if min (j*j) poissonCap<1024*l then poissonQuickCellDev j l else 0

def poissonFastBlockTerm (j r l u : ℕ) : ℕ :=
  (u-l)*poissonQuickMass l*expFast40 (quickExpIndex (devExpIndex (rateScaled r) (poissonFastBlockDev j l u)))

def poissonFastBlockedRow (j r : ℕ) : ℕ :=
  clippedBlockFold 1600 (poissonBlockWidth j) (poissonFastBlockTerm j r) 1600 0 + 65536

theorem poissonFastBlockTerm_sound (j r l u : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap) :
    ∑ k ∈ Finset.Ico l u, poissonMode k*exp (-rateLo r*poissonDev (k:ℝ) (poissonCellFit j k))
      ≤ (poissonFastBlockTerm j r l u:ℝ)/(2:ℝ)^80 := by
  let b := (poissonQuickMass l:ℝ)/(2:ℝ)^40
  let c := (expFast40 (quickExpIndex (devExpIndex (rateScaled r) (poissonFastBlockDev j l u))):ℝ)/(2:ℝ)^40
  calc
    _ ≤ ∑ k ∈ Finset.Ico l u, b*c := by
      apply Finset.sum_le_sum
      intro k hk
      have hl := (Finset.mem_Ico.1 hk).1
      have hu := (Finset.mem_Ico.1 hk).2
      have hd := poissonQuick_block_lower (j:=j) (lo:=l) (hi:=u-1) (k:=k) hj hjcap hl (by omega)
      have hm := (poissonMode_antitone hl).trans (poissonQuickMass_sound l)
      rw [rateLo_eq_scaled]
      exact mul_le_mul hm (quickExpUpper_sound _ _ hd) (exp_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
      unfold poissonFastBlockTerm b c
      push_cast
      ring

theorem poissonBox_le_fast_blocked_row (j r : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap) :
    poissonBox j (rateLo r) ≤ (poissonFastBlockedRow j r:ℝ)/(2:ℝ)^80 := by
  have H := clippedBlockFold_sound (width:=poissonBlockWidth j) (M:=1600) (D:=(2:ℝ)^80)
    (by positivity) (fun l u _ _ => poissonFastBlockTerm_sound j r l u hj hjcap) 1600 0 (by decide)
  unfold poissonBox
  rw [Nat.Ico_zero_eq_range] at H
  exact H.trans (div_le_div_of_nonneg_right (by unfold poissonFastBlockedRow; exact_mod_cast Nat.le_add_right _ _)
    (by positivity))

def PoissonFastBlockedGuard : Prop := ∀ j : ℕ, 0 < j → j ≤ 906 → (j-1)^2 < poissonCap →
    (poissonFastBlockedRow j 10:ℤ) ≤ poissonTangentNum (39/64) 10 ∧
    (poissonFastBlockedRow j 32:ℤ) ≤ min (poissonTangentNum (39/64) 32) (poissonTangentNum (29/32) 32) ∧
    (poissonFastBlockedRow j 56:ℤ) ≤ poissonTangentNum (29/32) 56

theorem poissonSecantGuard_of_fast_blocked (h : PoissonFastBlockedGuard) : PoissonSecantGuard := by
  intro j hj hj₁ hjcap
  obtain ⟨h0,h1,h2⟩ := h j hj hj₁ hjcap
  have step (r : ℕ) (q : ℚ) (hh : (poissonFastBlockedRow j r:ℤ) ≤ poissonTangentNum q r) :
      poissonBox j (rateLo r) ≤ (197/200:ℝ)*tangentLine (q:ℝ) (rateLo r) := by
    refine (poissonBox_le_fast_blocked_row j r hj hjcap).trans ?_
    have hh' : (poissonFastBlockedRow j r:ℝ) ≤ (poissonTangentNum q r:ℝ) := by exact_mod_cast hh
    exact (div_le_div_of_nonneg_right hh' (by positivity)).trans (poissonTangentNum_sound q r)
  refine ⟨?_,?_,?_⟩
  · have h := step 10 (39/64) h0
    norm_num at h ⊢
    exact h
  · have hl := step 32 (39/64) (h1.trans (min_le_left _ _))
    have hr := step 32 (29/32) (h1.trans (min_le_right _ _))
    rcases le_total (tangentLine (39/64) (rateLo 32)) (tangentLine (29/32) (rateLo 32)) with he|he
    · rw [min_eq_left he]
      norm_num at hl ⊢
      exact hl
    · rw [min_eq_right he]
      norm_num at hr ⊢
      exact hr
  · have h := step 56 (29/32) h2
    norm_num at h ⊢
    exact h

theorem large_n_sparse_of_poisson_fast_blocked
    {n : ℕ} {p a : ℝ} (hn : 55000 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (h : PoissonFastBlockedGuard) :
    ∑ k ∈ Finset.range (n+1), BinomialAngularKL.countMass n p k *
      exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a :=
  large_n_sparse_of_poissonHead hn hp hp₂ hvar ha ha₁
    (poissonHeadGuard_of_secants (poissonSecantGuard_of_fast_blocked h))



end AgrawalIV1


open Real Set

namespace AgrawalIV1

noncomputable def normalKL (u p : ℝ) : ℝ :=
  u * log (u / p) + (1 - u) * log ((1 - u) / (1 - p))

noncomputable def normalSlope (u p : ℝ) : ℝ :=
  log (u / p) - log ((1 - u) / (1 - p))

theorem normalKL_hasDerivAt {u p : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun v => normalKL v p) (normalSlope u p) u := by
  have h := hasDerivAt_id u
  have hq : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
    simpa using h.const_sub (1 : ℝ)
  have hl := (h.div_const p).log (div_ne_zero hu.ne' hp.ne')
  have hr := (hq.div_const (1-p)).log (div_ne_zero (sub_pos.mpr hu1).ne' (sub_pos.mpr hp1).ne')
  convert (h.mul hl).add (hq.mul hr) using 1
  · rfl
  · simp only [normalSlope, id_eq]
    field_simp [hu.ne', hp.ne', (sub_ne_zero.mpr hu1.ne'), (sub_ne_zero.mpr hp1.ne')]
    <;> ring

theorem normalSlope_hasDerivAt {u p : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun v => normalSlope v p) (1 / (u * (1-u))) u := by
  have h := hasDerivAt_id u
  have hq : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
    simpa using h.const_sub (1 : ℝ)
  have hl := (h.div_const p).log (div_ne_zero hu.ne' hp.ne')
  have hr := (hq.div_const (1-p)).log (div_ne_zero (sub_pos.mpr hu1).ne' (sub_pos.mpr hp1).ne')
  convert hl.sub hr using 1
  · rfl
  · simp only [id_eq]
    field_simp [hu.ne', hp.ne', (sub_ne_zero.mpr hu1.ne'), (sub_ne_zero.mpr hp1.ne')]
    <;> ring

private theorem quadratic_of_curvature {f g d : ℝ → ℝ} {l h p u C : ℝ}
    (hp : p ∈ Icc l h) (hu : u ∈ Icc l h)
    (hf : ∀ x ∈ Icc l h, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc l h, HasDerivAt g (d x) x)
    (hd : ∀ x ∈ Icc l h, C ≤ d x) (hfp : f p = 0) (hgp : g p = 0) :
    C / 2 * (u-p)^2 ≤ f u := by
  let F : ℝ → ℝ := fun x => f x - C/2*(x-p)^2
  let G : ℝ → ℝ := fun x => g x - C*(x-p)
  have hF (x) (hx : x ∈ Icc l h) : HasDerivAt F (G x) x := by
    convert (hf x hx).sub (((hasDerivAt_id x).sub_const p).pow 2 |>.const_mul (C/2)) using 1
    · rfl
    · simp [G, id_eq]
      <;> ring
  have hG (x) (hx : x ∈ Icc l h) : HasDerivAt G (d x - C) x := by
    convert (hg x hx).sub (((hasDerivAt_id x).sub_const p).const_mul C) using 1
    · rfl
    · simp
  have hM : MonotoneOn G (Icc l h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l h)
    · exact fun x hx => (hG x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hG x (interior_subset hx)).deriv]
      exact sub_nonneg.mpr (hd x (interior_subset hx))
  have hpF : F p = 0 := by simp [F, hfp]
  have hpG : G p = 0 := by simp [G, hgp]
  have hres : 0 ≤ F u := by
    rcases le_total p u with hpu | hup
    · have hsub : Icc p u ⊆ Icc l h :=
        fun _ hx => ⟨hp.1.trans hx.1, hx.2.trans hu.2⟩
      have hm : MonotoneOn F (Icc p u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc p u)
        · exact fun x hx => (hF x (hsub hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hF x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hF x (hsub hx')).deriv, ← hpG]
          exact hM hp (hsub hx') hx'.1
      simpa only [hpF] using hm ⟨le_rfl,hpu⟩ ⟨hpu,le_rfl⟩ hpu
    · have hsub : Icc u p ⊆ Icc l h :=
        fun _ hx => ⟨hu.1.trans hx.1, hx.2.trans hp.2⟩
      have hm : AntitoneOn F (Icc u p) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u p)
        · exact fun x hx => (hF x (hsub hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hF x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hF x (hsub hx')).deriv, ← hpG]
          exact hM (hsub hx') hp hx'.2
      simpa only [hpF] using hm ⟨le_rfl,hup⟩ ⟨hup,le_rfl⟩ hup
  exact sub_nonneg.mp hres

theorem normalKL_of_var_upper {l h u p B : ℝ} (hl : 0 < l) (hh : h < 1)
    (hp : p ∈ Icc l h) (hu : u ∈ Icc l h)
    (hB : ∀ v ∈ Icc l h, v*(1-v) ≤ B) :
    (u-p)^2 / (2*B) ≤ normalKL u p := by
  have hp0 := hl.trans_le hp.1
  have hp1 := hp.2.trans_lt hh
  have hb := mul_pos hp0 (sub_pos.mpr hp1) |>.trans_le (hB p hp)
  have h := quadratic_of_curvature (f := fun v => normalKL v p)
      (g := fun v => normalSlope v p) (d := fun v => 1 / (v*(1-v))) (C := 1/B)
      hp hu (fun _ hv => normalKL_hasDerivAt (hl.trans_le hv.1) (hv.2.trans_lt hh) hp0 hp1)
      (fun _ hv => normalSlope_hasDerivAt (hl.trans_le hv.1) (hv.2.trans_lt hh) hp0 hp1)
      (fun v hv => div_le_div_of_nonneg_left zero_le_one
        (mul_pos (hl.trans_le hv.1) (sub_pos.mpr (hv.2.trans_lt hh))) (hB v hv))
      (by simp [normalKL, hp0.ne', (sub_ne_zero.mpr hp1.ne')])
      (by simp [normalSlope, hp0.ne', (sub_ne_zero.mpr hp1.ne')])
  convert h using 1
  field_simp

theorem normalKL_window_left {p r : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/3) :
    (p * (1-p)*r)^2 / (2*p*(1-p)) ≤ normalKL (p-p*(1-p)*r) p := by
  have hv : 0 < p*(1-p) := mul_pos hp (by linarith)
  have he : p-p*(1-p)*r ≤ p := sub_le_self _ (mul_nonneg hv.le hr)
  have he0 : 0 < p-p*(1-p)*r := by
    have h : (1-p)*r ≤ 1/3 := by
      calc
        (1-p)*r ≤ 1*r := mul_le_mul_of_nonneg_right (by linarith) hr
        _ ≤ 1/3 := by simpa using hr'
    have hh := mul_le_mul_of_nonneg_left h hp.le
    nlinarith
  have h := normalKL_of_var_upper (l := p-p*(1-p)*r) (h := p) (B := p*(1-p))
    he0 (by linarith) ⟨he, le_rfl⟩ ⟨le_rfl, he⟩ (by
      intro v hv'
      have hx : 0 ≤ (p-v)*(1-p-v) := mul_nonneg (sub_nonneg.mpr hv'.2) (by linarith [hv'.2])
      nlinarith)
  convert h using 1
  ring

theorem normalKL_window_right {p r : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/3) :
    (p*(1-p)*r)^2 / (2*(p*(1-p)*(1+r))) ≤ normalKL (p+p*(1-p)*r) p := by
  have hv : 0 < p*(1-p) := mul_pos hp (by linarith)
  have he : p ≤ p+p*(1-p)*r := le_add_of_nonneg_right (mul_nonneg hv.le hr)
  have he1 : p+p*(1-p)*r < 1 := by
    have h : p*r ≤ 1/6 := by
      calc
        p*r ≤ (1/2)*r := mul_le_mul_of_nonneg_right hp' hr
        _ ≤ 1/6 := by linarith
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 1-p by linarith)
    nlinarith
  have h := normalKL_of_var_upper (l := p) (h := p+p*(1-p)*r)
    (B := p*(1-p)*(1+r)) hp he1 ⟨le_rfl,he⟩ ⟨he,le_rfl⟩ (by
      intro v hv'
      have hx : 0 ≤ (v-p)*(2*p) := mul_nonneg (sub_nonneg.mpr hv'.1) (by positivity)
      nlinarith [sq_nonneg (v-p),hv'.2])
  convert h using 1
  ring

/-- Lower variance enclosure for the left half of the Stirling prefactor. -/
theorem normalVar_window_left {p r : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/3) :
    p*(1-p)*(1-r) ≤ (p-p*(1-p)*r)*(1-(p-p*(1-p)*r)) := by
  have hv : 0 ≤ p*(1-p) := mul_nonneg hp.le (by linarith)
  have hpr : (1-p)*r ≤ 1 := by
    calc
      (1-p)*r ≤ 1*r := mul_le_mul_of_nonneg_right (by linarith) hr
      _ ≤ 1 := by linarith
  have hh : 0 ≤ 2*p - p*(1-p)*r := by
    nlinarith [mul_le_mul_of_nonneg_left hpr hp.le]
  calc
    p*(1-p)*(1-r) ≤ p*(1-p)*(1-r) + (p*(1-p)*r)*(2*p-p*(1-p)*r) :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg hv hr) hh)
    _ = _ := by ring

/-- Lower variance enclosure for the right half of the Stirling prefactor. -/
theorem normalVar_window_right {p r : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hr : 0 ≤ r) :
    p*(1-p)*(1-r^2/4) ≤ (p+p*(1-p)*r)*(1-(p+p*(1-p)*r)) := by
  have hv : 0 ≤ p*(1-p) := mul_nonneg hp.le (by linarith)
  have hquarter : 0 ≤ 1/4-p*(1-p) := by nlinarith [sq_nonneg (p-1/2)]
  calc
    p*(1-p)*(1-r^2/4) ≤ p*(1-p)*(1-r^2/4) +
        (p*(1-p))*((1-2*p)*r + (1/4-p*(1-p))*r^2) :=
      le_add_of_nonneg_right (mul_nonneg hv
        (add_nonneg (mul_nonneg (by linarith) hr) (mul_nonneg hquarter (sq_nonneg _))))
    _ = _ := by ring






end AgrawalIV1


open Real

namespace AgrawalIV1

/-- Reciprocal square-root enclosure for the variance correction. -/
theorem invSqrt_le_one_add {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/3) :
    (sqrt (1-s))⁻¹ ≤ 1+s := by
  have hs0 : 0 < 1-s := by linarith
  have hs2 : s*s ≤ (1/3)*s := mul_le_mul_of_nonneg_right hs' hs
  have hprod : 0 ≤ s*(1-s-s*s) :=
    mul_nonneg hs (by linarith)
  have hsq : 1 ≤ (1+s)^2*(1-s) := by nlinarith only [hprod]
  have ho : 0 ≤ (1+s)*sqrt (1-s) := by positivity
  have hh : ((1+s)*sqrt (1-s))^2 = (1+s)^2*(1-s) := by
    rw [mul_pow, Real.sq_sqrt hs0.le]
  have hle : 1 ≤ (1+s)*sqrt (1-s) := by nlinarith only [hh, hsq, ho]
  rw [← one_div]
  exact (div_le_iff₀ (Real.sqrt_pos.2 hs0)).2 hle

/-- A multiplicative lower variance enclosure bounds the normalized mass prefactor. -/
theorem normal_prefactor {V W s : ℝ} (hV : 0 < V) (hs : 0 ≤ s) (hs' : s ≤ 1/3)
    (hW : V*(1-s) ≤ W) : sqrt V / sqrt W ≤ 1+s := by
  have h0 : 0 < 1-s := by linarith
  have hW0 : 0 < W := (mul_pos hV h0).trans_le hW
  calc
    sqrt V / sqrt W ≤ sqrt V / sqrt (V*(1-s)) :=
      div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity) (sqrt_le_sqrt hW)
    _ = (sqrt (1-s))⁻¹ := by
      rw [Real.sqrt_mul hV.le]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hV)]
    _ ≤ 1+s := invSqrt_le_one_add hs hs'

theorem normal_prefactor_right {V W r : ℝ} (hV : 0 < V) (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hW : V*(1-r^2/4) ≤ W) : sqrt V / sqrt W ≤ 1+r/12 := by
  have hr2 : r*r ≤ (1/3)*r := mul_le_mul_of_nonneg_right hr' hr
  have hr3 : r^2/4 ≤ 1/3 := by nlinarith
  exact (normal_prefactor hV (by positivity) hr3 hW).trans (by nlinarith)

/-- Local tilted mass on the left, with its Stirling normalization already extracted. -/
theorem normal_envelope_left {w Y z r : ℝ} (hr : 0 ≤ r) (hw : w ≤ 1+r)
    (hz : z ≤ Y) : w * exp (-Y) ≤ exp (-z) + r * exp (-z) := by
  calc
    w * exp (-Y) ≤ (1+r) * exp (-Y) :=
      mul_le_mul_of_nonneg_right hw (exp_nonneg _)
    _ ≤ (1+r) * exp (-z) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hz)) (by linarith)
    _ = _ := by ring

/-- Local tilted mass on the right. The exponent and Stirling corrections are
charged separately, avoiding multiplication of their errors. -/
theorem normal_envelope_right {w Y z r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hz : 0 ≤ z) (hw : w ≤ 1+r/12) (hY : z/(1+r) ≤ Y) :
    w * exp (-Y) ≤ exp (-z) + (r/12 + z*r) * exp (-(3*z/4)) := by
  set q := z/(1+r) with hq
  have hp : 0 < 1+r := by linarith
  have hq0 : 0 ≤ q := div_nonneg hz hp.le
  have hqle : q ≤ z := (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg hz hr])
  have hqge : 3*z/4 ≤ q := (le_div_iff₀ hp).2 (by
    nlinarith [mul_le_mul_of_nonneg_left hr' hz])
  have hdiff : z-q ≤ z*r := by
    have he : q*(1+r)=z := div_mul_cancel₀ _ hp.ne'
    nlinarith [mul_le_mul_of_nonneg_right hqle hr]
  have hexp : exp (-q) ≤ exp (-(3*z/4)) := exp_le_exp.mpr (neg_le_neg hqge)
  have hrem : exp (-q) ≤ exp (-z) + (z*r)*exp (-(3*z/4)) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (q-z)) (exp_nonneg (-q))
    rw [← Real.exp_add, show q-z + -q = -z by ring] at h
    have hmm := mul_le_mul hdiff hexp (exp_nonneg _) (mul_nonneg hz hr)
    nlinarith only [h, hmm]
  calc
    w * exp (-Y) ≤ (1+r/12) * exp (-Y) :=
      mul_le_mul_of_nonneg_right hw (exp_nonneg _)
    _ ≤ (1+r/12) * exp (-q) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hY)) (by linarith)
    _ = exp (-q) + (r/12)*exp (-q) := by ring
    _ ≤ exp (-z) + (r/12+z*r)*exp (-(3*z/4)) := by
      linarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ r/12 by linarith)]







end AgrawalIV1

namespace AgrawalIV1

open Real Stirling BinomialAngularKL

/-- The normalized Poisson mode bound follows from Stirling's lower bound. -/
theorem poissonMode_mul_sqrt_le_one {k : ℕ} (hk : 0 < k) :
    poissonMode k * sqrt (2 * π * (k:ℝ)) ≤ 1 := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hscaled : sqrt (2 * π * (k:ℝ)) ≤ scaledFactorial k := by
    rw [scaledFactorial_stirling hk,
      show 2 * π * (k:ℝ) = π * (2*(k:ℝ)) by ring, Real.sqrt_mul Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_right (sqrt_pi_le_stirlingSeq hk.ne') (sqrt_nonneg _)
  have he : exp (-(k:ℝ)) * exp (k:ℝ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hs : poissonMode k * scaledFactorial k = 1 := by
    unfold poissonMode scaledFactorial
    rw [show (k:ℝ)^k/(k.factorial:ℝ)*exp (-(k:ℝ))*
        ((k.factorial:ℝ)/(k:ℝ)^k*exp (k:ℝ)) =
        ((k:ℝ)^k/(k.factorial:ℝ)*((k.factorial:ℝ)/(k:ℝ)^k)) *
          (exp (-(k:ℝ))*exp (k:ℝ)) by ring, he]
    field_simp
  exact (mul_le_mul_of_nonneg_left hscaled (poissonMode_nonneg _)).trans_eq hs

/-- Stirling prefactor for an interior binomial self-mode. -/
theorem selfMode_stirling_bound {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    let n : ℝ := (k:ℝ) + (l:ℝ)
    let u : ℝ := (k:ℝ)/n
    selfMode k l ≤ 1 / sqrt (2*π*(n*u*(1-u))) := by
  let n : ℝ := (k:ℝ)+(l:ℝ)
  let u : ℝ := (k:ℝ)/n
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  have hn : 0 < n := by dsimp [n]; positivity
  have hkfac : 0 < 2*π*(k:ℝ) := by positivity
  have hOne : 1-u = (l:ℝ)/n := by dsimp [u,n]; field_simp; ring
  have hKu : n*u=(k:ℝ) := by dsimp [u]; field_simp
  have hcoord : n*u*(1-u) = (k:ℝ)*((l:ℝ)/n) := by rw [hKu,hOne]
  have hroot : sqrt (n/(l:ℝ)) / sqrt (2*π*(k:ℝ)) = 1 / sqrt (2*π*(n*u*(1-u))) := by
    rw [hcoord, ← Real.sqrt_div (by positivity : 0 ≤ n/(l:ℝ)), ← sqrt_one,
      ← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
    congr 1
    have hp := Real.pi_pos
    field_simp
  have hP : poissonMode k ≤ 1 / sqrt (2*π*(k:ℝ)) :=
    (le_div_iff₀ (Real.sqrt_pos.2 hkfac)).2 (poissonMode_mul_sqrt_le_one hk)
  change selfMode k l ≤ 1 / sqrt (2*π*(n*u*(1-u)))
  calc
    selfMode k l ≤ poissonMode k * sqrt (n/(l:ℝ)) := by
      simpa [n] using selfMode_le_poissonMode k l hl
    _ ≤ (1 / sqrt (2*π*(k:ℝ))) * sqrt (n/(l:ℝ)) :=
      mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg _)
    _ = _ := by rw [← hroot]; ring

theorem binMass_self_eq_selfMode {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    binMass ((k:ℝ)/((k:ℝ)+(l:ℝ))) k l = selfMode k l := by
  unfold binMass selfMode
  push_cast
  rw [show 1-(k:ℝ)/((k:ℝ)+(l:ℝ))=(l:ℝ)/((k:ℝ)+(l:ℝ)) by
    have hkr : (0:ℝ) < k := by exact_mod_cast hk
    have hlr : (0:ℝ) < l := by exact_mod_cast hl
    field_simp
    <;> ring]





end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL

/-- Gaussian-normalized binomial tilted mass for an interior count. -/
noncomputable def normalWeight (p b : ℝ) (k l : ℕ) : ℝ :=
  let n : ℝ := (k:ℝ)+l
  sqrt (2*π) * sqrt (n*(p*(1-p))) *
    (binMass p k l * exp ((1-b)*n*bernKL ((k:ℝ)/n) p))

private theorem normalWeight_eq {p b : ℝ} {k l : ℕ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 0 < k) (hl : 0 < l) :
    let n : ℝ := (k:ℝ)+l
    let u := (k:ℝ)/n
    normalWeight p b k l = (sqrt (2*π)*sqrt (n*(p*(1-p)))*selfMode k l) *
      exp (-(b*n*normalKL u p)) := by
  have h := binomial_tilt p (1-b) k l hp (by linarith) (by omega)
  dsimp at h ⊢
  unfold normalWeight
  dsimp
  rw [h, binMass_self_eq_selfMode hk hl]
  rw [show -(1-(1-b)) = -b by ring, ← mul_assoc]
  simp only [show normalKL = bernKL from rfl, neg_mul]

private theorem stirling_norm_le {p : ℝ} {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) :
    let n : ℝ := (k:ℝ)+l
    let u := (k:ℝ)/n
    sqrt (2*π)*sqrt (n*(p*(1-p)))*selfMode k l ≤
      sqrt (n*(p*(1-p))) / sqrt (n*(u*(1-u))) := by
  let n : ℝ := (k:ℝ)+l
  let u := (k:ℝ)/n
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  have hn : 0 < n := by dsimp [n]; positivity
  have hu : 0 < u := div_pos hkr hn
  have hu1 : u < 1 := (div_lt_one hn).2 (by dsimp [n]; linarith)
  have hW : 0 < n*(u*(1-u)) := mul_pos hn (mul_pos hu (sub_pos.2 hu1))
  have hpi : 0 < 2*π := by positivity
  change _ ≤ sqrt (n*(p*(1-p))) / sqrt (n*(u*(1-u)))
  calc
    _ ≤ sqrt (2*π)*sqrt (n*(p*(1-p))) * (1/sqrt (2*π*(n*(u*(1-u))))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := selfMode_stirling_bound hk hl
      dsimp at h
      convert h using 3
      ring
    _ = _ := by
      rw [sqrt_mul hpi.le]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hpi), ne_of_gt (Real.sqrt_pos.2 hW)]

/-- Actual binomial summand on the local left half of the lattice. -/
theorem normalWeight_left {p b r : ℝ} {k l : ℕ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 0 < k) (hl : 0 < l) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hu : (k:ℝ)/((k:ℝ)+l) = p-p*(1-p)*r) :
    let v := p*(1-p)
    let n : ℝ := (k:ℝ)+l
    let t := sqrt (n*v)*r
    let z := b*t^2/2
    normalWeight p b k l ≤ exp (-z) + r * exp (-z) := by
  let v := p*(1-p)
  let n : ℝ := (k:ℝ)+l
  let z := b*(sqrt (n*v)*r)^2/2
  have hn : 0 < n := by dsimp [n]; positivity
  have hv : 0 < v := mul_pos hp (by linarith)
  have hnv := mul_pos hn hv
  have hW : n*v*(1-r) ≤ n*((p-v*r)*(1-(p-v*r))) := by
    simpa [v,mul_assoc] using
      mul_le_mul_of_nonneg_left (normalVar_window_left hp hp' hr hr') hn.le
  have hpf : sqrt (2*π)*sqrt (n*v)*selfMode k l ≤ 1+r := by
    apply (stirling_norm_le (p:=p) hk hl).trans
    rw [hu]
    exact normal_prefactor hnv hr hr' hW
  have hkl : (v*r)^2/(2*v) ≤ normalKL (p-v*r) p := by
    have h := normalKL_window_left hp hp' hr hr'
    dsimp [v]
    convert h using 2
    ring
  have hz : z = (b*n)*((v*r)^2/(2*v)) := by
    dsimp [z]
    rw [mul_pow, sq_sqrt hnv.le]
    field_simp [hv.ne']
    <;> ring
  have hY : z ≤ b*n*normalKL ((k:ℝ)/n) p := by
    rw [hz, show (k:ℝ)/n = p-v*r from hu]
    exact mul_le_mul_of_nonneg_left hkl (mul_nonneg hb hn.le)
  change normalWeight p b k l ≤ exp (-z) + r*exp (-z)
  rw [normalWeight_eq hp hp' hk hl]
  exact normal_envelope_left hr hpf hY

/-- Actual binomial summand on the local right half of the lattice. -/
theorem normalWeight_right {p b r : ℝ} {k l : ℕ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 0 < k) (hl : 0 < l) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hu : (k:ℝ)/((k:ℝ)+l) = p+p*(1-p)*r) :
    let v := p*(1-p)
    let n : ℝ := (k:ℝ)+l
    let t := sqrt (n*v)*r
    let z := b*t^2/2
    normalWeight p b k l ≤ exp (-z) + (r/12+z*r)*exp (-(3*z/4)) := by
  let v := p*(1-p)
  let n : ℝ := (k:ℝ)+l
  let z := b*(sqrt (n*v)*r)^2/2
  have hn : 0 < n := by dsimp [n]; positivity
  have hv : 0 < v := mul_pos hp (by linarith)
  have hnv := mul_pos hn hv
  have hW : n*v*(1-r^2/4) ≤ n*((p+v*r)*(1-(p+v*r))) := by
    simpa [v,mul_assoc] using
      mul_le_mul_of_nonneg_left (normalVar_window_right hp hp' hr) hn.le
  have hpf : sqrt (2*π)*sqrt (n*v)*selfMode k l ≤ 1+r/12 := by
    apply (stirling_norm_le (p:=p) hk hl).trans
    rw [hu]
    exact normal_prefactor_right hnv hr hr' hW
  have hkl : (v*r)^2/(2*(v*(1+r))) ≤ normalKL (p+v*r) p :=
    normalKL_window_right hp hp' hr hr'
  have hr1 : 0 < 1+r := by linarith
  have hz : z/(1+r) = (b*n)*((v*r)^2/(2*(v*(1+r)))) := by
    dsimp [z]
    rw [mul_pow, sq_sqrt hnv.le]
    field_simp [hv.ne', hr1.ne']
    <;> ring
  have hY : z/(1+r) ≤ b*n*normalKL ((k:ℝ)/n) p := by
    rw [hz, show (k:ℝ)/n = p+v*r from hu]
    exact mul_le_mul_of_nonneg_left hkl (mul_nonneg hb hn.le)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  change normalWeight p b k l ≤ exp (-z) + (r/12+z*r)*exp (-(3*z/4))
  rw [normalWeight_eq hp hp' hk hl]
  exact normal_envelope_right hr hr' hz0 hpf hY



end AgrawalIV1


open Set MeasureTheory intervalIntegral

namespace AgrawalIV1

private theorem intervalIntegral_affine (c C m a b : ℝ) :
    (∫ x in a..b, c+C*(x-m)) =
      c*(b-a)+C/2*((b-m)^2-(a-m)^2) := by
  let A : ℝ → ℝ := fun x => c*x+C/2*(x-m)^2
  have hA (x : ℝ) : HasDerivAt A (c+C*(x-m)) x := by
    convert (((hasDerivAt_id x).const_mul c).add
      (((hasDerivAt_id x).sub_const m).pow 2 |>.const_mul (C/2))) using 1
    · rfl
    · simp [id_eq]
      ring
  have hint : IntervalIntegrable (fun x : ℝ => c+C*(x-m)) volume a b :=
    (show Continuous (fun x : ℝ => c+C*(x-m)) by fun_prop).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hA x) hint]
  dsimp [A]
  ring

/-- Midpoint rule lower error, using derivative bounds separately on the half cells.
Only the derivative's one-sided deviations enter, with no second differentiability
assumption on the integrand. -/
theorem midpoint_cell_derivative_budget {f g : ℝ → ℝ} {m d L R : ℝ} (hd : 0 ≤ d)
    (hf : ∀ x ∈ Icc (m-d) (m+d), HasDerivAt f (g x) x)
    (hL : ∀ x ∈ Icc (m-d) m, g x ≤ g m+L)
    (hR : ∀ x ∈ Icc m (m+d), g m-R ≤ g x) :
    (2*d)*f m ≤ (∫ x in (m-d)..(m+d), f x) + (d^2/2)*(L+R) := by
  have hmL : m-d ≤ m := by linarith
  have hmR : m ≤ m+d := by linarith
  have subL : Icc (m-d) m ⊆ Icc (m-d) (m+d) :=
    fun _ hx => ⟨hx.1,hx.2.trans hmR⟩
  have subR : Icc m (m+d) ⊆ Icc (m-d) (m+d) :=
    fun _ hx => ⟨hmL.trans hx.1,hx.2⟩
  have contL : ContinuousOn f (Icc (m-d) m) :=
    fun x hx => (hf x (subL hx)).continuousAt.continuousWithinAt
  have contR : ContinuousOn f (Icc m (m+d)) :=
    fun x hx => (hf x (subR hx)).continuousAt.continuousWithinAt
  have diffL : DifferentiableOn ℝ f (interior (Icc (m-d) m)) :=
    fun x hx => (hf x (subL (interior_subset hx))).differentiableAt.differentiableWithinAt
  have diffR : DifferentiableOn ℝ f (interior (Icc m (m+d))) :=
    fun x hx => (hf x (subR (interior_subset hx))).differentiableAt.differentiableWithinAt
  have hl (x) (hx : x ∈ Icc (m-d) m) : f m+(g m+L)*(x-m) ≤ f x := by
    have hh := (convex_Icc (m-d) m).image_sub_le_mul_sub_of_deriv_le contL diffL
      (C := g m+L) (fun y hy => by
        rw [(hf y (subL (interior_subset hy))).deriv]; exact hL y (interior_subset hy))
      x hx m ⟨hmL,le_rfl⟩ hx.2
    linarith
  have hr (x) (hx : x ∈ Icc m (m+d)) : f m+(g m-R)*(x-m) ≤ f x := by
    have hh := (convex_Icc m (m+d)).mul_sub_le_image_sub_of_le_deriv contR diffR
      (C := g m-R) (fun y hy => by
        rw [(hf y (subR (interior_subset hy))).deriv]; exact hR y (interior_subset hy))
      m ⟨le_rfl,hmR⟩ x hx hx.1
    linarith
  have intL : IntervalIntegrable f volume (m-d) m :=
    contL.intervalIntegrable_of_Icc hmL
  have intR : IntervalIntegrable f volume m (m+d) :=
    contR.intervalIntegrable_of_Icc hmR
  have hbL := integral_mono_on hmL
    ((show Continuous (fun x : ℝ => f m+(g m+L)*(x-m)) by fun_prop).intervalIntegrable _ _)
    intL hl
  have hbR := integral_mono_on hmR
    ((show Continuous (fun x : ℝ => f m+(g m-R)*(x-m)) by fun_prop).intervalIntegrable _ _)
    intR hr
  rw [intervalIntegral_affine] at hbL hbR
  have hh := add_le_add hbL hbR
  rw [integral_add_adjacent_intervals intL intR] at hh
  linarith only [show
      f m*(m-(m-d))+(g m+L)/2*((m-m)^2-(m-d-m)^2) +
        (f m*(m+d-m)+(g m-R)/2*((m+d-m)^2-(m-m)^2)) =
      2*d*f m-(d^2/2)*(L+R) by ring, hh]

/-- Midpoint rule on a finite shifted lattice. A cumulative derivative
variation envelope pays the error once, not once per grid point. -/
theorem midpoint_grid_derivative_budget {f g V : ℝ → ℝ} {a h : ℝ} {n : ℕ} (hh : 0 ≤ h)
    (hf : ∀ x, HasDerivAt f (g x) x)
    (hV : ∀ x y, x ≤ y → |g y-g x| ≤ V y-V x) :
    h * (∑ i ∈ Finset.range n, f (a+(i:ℝ)*h+h/2)) ≤
      (∫ x in a..(a+(n:ℝ)*h), f x) + h^2/8*(V (a+(n:ℝ)*h)-V a) := by
  let A : ℕ → ℝ := fun i => a+(i:ℝ)*h
  have hcell (i : ℕ) : h*f (A i+h/2) ≤
      (∫ x in A i..A (i+1), f x) + (h^2/8)*(V (A (i+1))-V (A i)) := by
    let m := A i+h/2
    have hl : m-h/2 = A i := by dsimp [m]; ring
    have hr : m+h/2 = A (i+1) := by dsimp [m,A]; push_cast; ring
    have hL : ∀ x ∈ Icc (m-h/2) m, g x ≤ g m+(V m-V (m-h/2)) := by
      intro x hx
      have hmx := hV x m hx.2
      have hax := hV (m-h/2) x hx.1
      linarith [neg_le_abs (g m-g x),abs_nonneg (g x-g (m-h/2))]
    have hR : ∀ x ∈ Icc m (m+h/2), g m-(V (m+h/2)-V m) ≤ g x := by
      intro x hx
      have hmx := hV m x hx.1
      have hax := hV x (m+h/2) hx.2
      linarith [neg_le_abs (g x-g m),abs_nonneg (g (m+h/2)-g x)]
