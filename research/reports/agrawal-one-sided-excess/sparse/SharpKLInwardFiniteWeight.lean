import SharpKLInwardFiniteBand

namespace SharpKL
open Real Set
set_option maxRecDepth 15000

def inwardFiniteWeight18 (m k : ℕ) : ℕ :=
  let l := max m (k+1)
  rootRat18 (50*l) (314*k*(l-k))

private theorem inward_finite_mode_stirling {n k : ℕ} (hk : 0<k) (hkn : k<n) :
    fittedMass n k≤sqrt (1/(2*π*(k:ℝ)*(1-(k:ℝ)/(n:ℝ)))) := by
  have hn₀ : 0<n := by omega
  have hn : (0:ℝ)<n := by exact_mod_cast hn₀
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hV : 0<1-(k:ℝ)/(n:ℝ) := sub_pos.mpr ((div_lt_one hn).2 (by exact_mod_cast hkn))
  have hS := fitted_mass_stirling_scaled hk hkn (a:=1) (B:=1) (by norm_num) (by norm_num)
  unfold jacWeight at hS
  norm_num [Real.sqrt_one] at hS
  have hSt : 2*fittedMass n k≤sqrt (2/π)*((sqrt (k:ℝ))⁻¹*(sqrt (1-(k:ℝ)/(n:ℝ)))⁻¹) := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤2)]
    simpa only [mul_comm ((n:ℝ)⁻¹) (k:ℝ),div_eq_mul_inv] using hS
  have hR : sqrt (2/π)*((sqrt (k:ℝ))⁻¹*(sqrt (1-(k:ℝ)/(n:ℝ)))⁻¹)≤
      2*sqrt (1/(2*π*(k:ℝ)*(1-(k:ℝ)/(n:ℝ)))) := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    simp only [←pow_two,mul_pow,inv_pow,sq_sqrt (by positivity : (0:ℝ)≤2/π),
      sq_sqrt hkR.le,sq_sqrt hV.le,
      sq_sqrt (by positivity : (0:ℝ)≤1/(2*π*(k:ℝ)*(1-(k:ℝ)/(n:ℝ))))]
    simp only [div_eq_mul_inv,mul_inv]
    ring_nf
    exact le_rfl
  linarith only [hSt,hR]

theorem inwardFiniteWeight18_sound {m n k : ℕ}
    (hm : m≤n) (hk : 0<k) (hkn : k<n) :
    fittedMass n k≤(inwardFiniteWeight18 m k:ℝ)/(capScale18:ℝ) := by
  let l := max m (k+1)
  have hlN : l≤n := max_le hm (by omega)
  have hlK : k<l := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  have hlN' : 0<l := hk.trans hlK
  have hl : (0:ℝ)<l := by exact_mod_cast hlN'
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hklR : (k:ℝ)<l := by exact_mod_cast hlK
  have hV : 0<1-(k:ℝ)/(l:ℝ) := sub_pos.mpr ((div_lt_one hl).2 hklR)
  apply (fitted_mass_antitone_order hlK hlN).trans
  apply (inward_finite_mode_stirling hk hlK).trans
  unfold inwardFiniteWeight18
  dsimp only
  have hDen : 0<314*k*(l-k) :=
    Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.sub_pos_of_lt hlK)
  apply rootRat18_sound hDen (by positivity)
  have hπ : (157/50:ℝ)≤π := by linarith only [pi_gt_d2]
  have hD : 2*(157/50:ℝ)*(k:ℝ)*(1-(k:ℝ)/(l:ℝ))≤2*π*(k:ℝ)*(1-(k:ℝ)/(l:ℝ)) := by
    gcongr
  calc
    _ ≤ 1/(2*(157/50:ℝ)*(k:ℝ)*(1-(k:ℝ)/(l:ℝ))) :=
      div_le_div₀ (by norm_num) le_rfl (by positivity) hD
    _ = _ := by
      change _ = ((50*l:ℕ):ℝ)/((314*k*(l-k):ℕ):ℝ)
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hlK.le]
      field_simp [hl.ne',hkR.ne',show (l:ℝ)-(k:ℝ)≠0 from (sub_pos.mpr hklR).ne']
      <;> ring

#print axioms inwardFiniteWeight18_sound
end SharpKL
