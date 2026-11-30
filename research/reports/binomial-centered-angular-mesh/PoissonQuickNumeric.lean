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

#print axioms poissonQuickDev_sound
#print axioms poissonQuickMass_sound
end AgrawalIV1
