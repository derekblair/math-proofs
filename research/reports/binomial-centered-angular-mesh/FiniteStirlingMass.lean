
namespace AgrawalIV1
open Real
def finiteModeRoot (L m : ℕ) : ℕ :=
  (((L-m)*10^18)/L).sqrt

def finiteStirlingMass (L k : ℕ) : ℕ :=
  if k=0 ∨ L≤k then 2^40 else
    let m := min k (L-k)
    ceilDivNat (poissonQuickMass m*10^9) (finiteModeRoot L m)

theorem finiteModeRoot_pos {L m : ℕ} (hL : 0<L) (hm : m≤L-m) : 0<finiteModeRoot L m := by
  have hb : 1 ≤ ((L-m)*10^18)/L := by
    apply (Nat.le_div_iff_mul_le hL).2
    omega
  exact (Nat.le_sqrt'.2 (by simpa using hb) : 1 ≤ finiteModeRoot L m)

theorem finiteModeRoot_sound {L m : ℕ} (hL : 0<L) (hm : m≤L-m) :
    (finiteModeRoot L m:ℝ)/10^9 ≤ sqrt (((L-m:ℕ):ℝ)/(L:ℝ)) := by
  have hLR : (0:ℝ)<L := by exact_mod_cast hL
  have hroot : (finiteModeRoot L m)^2 ≤ (L-m)*10^18/L := Nat.sqrt_le' _
  have hD : (finiteModeRoot L m)^2*L ≤ (L-m)*10^18 :=
    (Nat.le_div_iff_mul_le hL).1 hroot
  have hd : (finiteModeRoot L m:ℝ)^2*(L:ℝ) ≤ ((L-m:ℕ):ℝ)*10^18 := by exact_mod_cast hD
  apply (le_sqrt (by positivity) (by positivity)).2
  apply (le_div_iff₀ hLR).2
  rw [div_pow, show (10^9:ℝ)^2=10^18 by norm_num,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<10^18)).2 hd

theorem finiteStirlingMass_sound (L k : ℕ) :
    selfModeCap L k ≤ (finiteStirlingMass L k:ℝ)/(2:ℝ)^40 := by
  by_cases h : k=0 ∨ L≤k
  · rw [finiteStirlingMass,if_pos h]
    norm_num
    exact selfModeCap_le_one L k
  have hkL : k<L := by omega
  have hL : 0<L := by omega
  let m := min k (L-k)
  have hm : m≤L-m := by
    dsimp [m]
    omega
  have hmL : 0<L-m := by omega
  have h₁ : selfModeCap L k = selfMode m (L-m) := by
    rw [selfModeCap,if_pos hkL.le]
    by_cases hk : k≤L-k
    · simp [m,min_eq_left hk]
    · simp only [m,min_eq_right (by omega : L-k≤k),show L-(L-k)=k by omega]
      exact selfMode_symm _ _
  have h₂ : selfMode m (L-m) ≤ poissonMode m*sqrt ((L:ℝ)/((L-m:ℕ):ℝ)) := by
    have H := selfMode_le_poissonMode m (L-m) hmL
    rwa [Nat.add_sub_of_le (show m≤L by omega)] at H
  have hroot := finiteModeRoot_pos hL hm
  have hrootR : (0:ℝ)<finiteModeRoot L m := by exact_mod_cast hroot
  have hInv := inv_anti₀ (div_pos hrootR (by norm_num)) (finiteModeRoot_sound hL hm)
  rw [← sqrt_inv,inv_div,inv_div] at hInv
  have hadd :
      (poissonQuickMass m:ℝ)*10^9 ≤
        (ceilDivNat (poissonQuickMass m*10^9) (finiteModeRoot L m):ℝ) * finiteModeRoot L m := by
    exact_mod_cast le_ceilDivNat_mul (poissonQuickMass m*10^9) (finiteModeRoot L m) hroot
  rw [h₁,finiteStirlingMass,if_neg h]
  change _ ≤ (ceilDivNat (poissonQuickMass m*10^9) (finiteModeRoot L m):ℝ)/(2:ℝ)^40
  refine h₂.trans ((mul_le_mul (poissonQuickMass_sound m) hInv (by positivity) (by positivity)).trans ?_)
  field_simp [hrootR.ne']
  simpa only [mul_comm] using hadd

#print axioms finiteStirlingMass_sound
end AgrawalIV1
