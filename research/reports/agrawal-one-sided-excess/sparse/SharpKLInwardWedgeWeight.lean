import SharpKLInwardWedgeRect
import SharpKLOutwardGrid

namespace SharpKL
open Real Set

def wedgeFittedWeight18 (k : ℕ) : ℕ :=
  rootRat18 (50*1024) (314*k*(1024-k))

/-- The fitted mode's Stirling envelope for every n≥1024. -/
theorem wedgeFittedWeight18_sound {n k : ℕ} (hn : 1024≤n) (hk : 0<k) (hj : k<768) :
    fittedMass n k≤(wedgeFittedWeight18 k:ℝ)/(capScale18:ℝ) := by
  have hkN : k<n := by omega
  have hnP : 0<n := by omega
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hnR : (0:ℝ)<n := by exact_mod_cast hnP
  have hNR : (1024:ℝ)≤n := by exact_mod_cast hn
  have hkR' : (k:ℝ)<1024 := by exact_mod_cast (show k<1024 by omega)
  have hV : 0<1-(k:ℝ)/(n:ℝ) := sub_pos.mpr
    ((div_lt_one hnR).2 (by exact_mod_cast hkN))
  have hQ : (1024:ℝ)-(k:ℝ)>0 := sub_pos.mpr hkR'
  have hPm : (314/100:ℝ)≤π := by linarith only [pi_gt_d2]
  have hSmall : ((1024:ℝ)-(k:ℝ))/1024≤1-(k:ℝ)/(n:ℝ) := by
    have h := div_le_div_of_nonneg_left hkR.le (by norm_num : (0:ℝ)<1024) hNR
    linarith only [h]
  have hDen : (314/100:ℝ)*(k:ℝ)*(((1024:ℝ)-(k:ℝ))/1024)≤π*(k:ℝ)*(1-(k:ℝ)/(n:ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hPm hkR.le) hSmall (by positivity) (by positivity)
  let R := (50*1024:ℝ)/(314*(k:ℝ)*((1024:ℝ)-(k:ℝ)))
  have hR : 0≤R := by unfold R; positivity
  have hS := fitted_mass_stirling_scaled hk hkN (a:=1) (B:=1)
    (by norm_num) (by norm_num)
  unfold jacWeight at hS
  norm_num [Real.sqrt_one] at hS
  have hSt : 2*fittedMass n k≤sqrt (2/π)*((sqrt (k:ℝ))⁻¹*(sqrt (1-(k:ℝ)/(n:ℝ)))⁻¹) := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤2)]
    simpa only [mul_comm ((n:ℝ)⁻¹) (k:ℝ),div_eq_mul_inv] using hS
  have hRt : sqrt (2/π)*((sqrt (k:ℝ))⁻¹*(sqrt (1-(k:ℝ)/(n:ℝ)))⁻¹)≤2*sqrt R := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    simp only [←pow_two,mul_pow,inv_pow,sq_sqrt (by positivity : (0:ℝ)≤2/π),
      sq_sqrt hkR.le,sq_sqrt hV.le,sq_sqrt hR]
    have he : (2/π:ℝ)*((k:ℝ)⁻¹*(1-(k:ℝ)/(n:ℝ))⁻¹)=
        2/(π*(k:ℝ)*(1-(k:ℝ)/(n:ℝ))) := by
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [he]
    calc
      _ ≤ 2/((314/100:ℝ)*(k:ℝ)*(((1024:ℝ)-(k:ℝ))/1024)) :=
        div_le_div₀ (by norm_num) le_rfl (by positivity) hDen
      _ = 2^2 * R := by
        dsimp [R]
        field_simp [hkR.ne',hQ.ne']
        <;> ring
  have hMass : fittedMass n k≤sqrt R := by linarith only [hSt,hRt]
  have hKsub : k≤1024 := by omega
  have hN : 0<314*k*(1024-k) := Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.sub_pos_of_lt (by omega))
  apply hMass.trans
  apply rootRat18_sound hN hR
  dsimp [R]
  push_cast [Nat.cast_sub hKsub]
  norm_num

#print axioms wedgeFittedWeight18_sound
end SharpKL
