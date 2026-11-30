
namespace AgrawalIV1
open Real BigOperators

private theorem poissonMode_le_one (k : ℕ) : poissonMode k ≤ 1 := by
  have hk : 0 ≤ (k:ℝ) := by positivity
  have h := Finset.single_le_sum (s:=Finset.range (k+1))
    (f:=fun j : ℕ ↦ (k:ℝ)^j/(j.factorial:ℝ))
    (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega : k < k+1))
  have hh := h.trans (Real.sum_le_exp_of_nonneg hk (k+1))
  unfold poissonMode
  rw [exp_neg]
  exact (mul_inv_le_iff₀ (exp_pos _)).2 (by simpa using hh)

private theorem log_poissonMode {k : ℕ} (hk : 0 < k) :
    log (poissonMode k) = (k:ℝ)*log (k:ℝ)-log (k.factorial:ℝ)-(k:ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold poissonMode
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

#print axioms poissonMassNat_sound
#print axioms poissonCellDevNat_sound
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

#print axioms poissonSecantGuard_of_integer
#print axioms large_n_sparse_of_poisson_integer
end AgrawalIV1
