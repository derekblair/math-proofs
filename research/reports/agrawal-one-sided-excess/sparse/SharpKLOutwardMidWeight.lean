import SharpKLOutwardDirectNumer
import SharpKLOutwardMass256Terminal

namespace SharpKL
open Real Set SharpKL.Cover
set_option maxRecDepth 15000

def outwardMidWeight18 (P R Q D k : ℕ) : ℕ :=
  if k=0 then capScale18
  else let H := max Q (k*D)
       rootRat18 (50*R*H) (314*k*(R*H-P*k*D))

private theorem fitted_mode_stirling_root {n k : ℕ} (hk : 0<k) (hkn : k<n) :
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

theorem outwardMidWeight18_sound {P R Q D n k : ℕ} {p : ℝ}
    (hP : P<R) (hQ : 0<Q) (hD : 0<D) (hn : 0<n) (hp : 0<p) (hp' : p≤1/2)
    (hPro : p≤(P:ℝ)/(R:ℝ)) (hE : (Q:ℝ)/(D:ℝ)≤(n:ℝ)*p) (hk : (k:ℝ)≤(n:ℝ)*p) :
    fittedMass n k≤(outwardMidWeight18 P R Q D k:ℝ)/(capScale18:ℝ) := by
  have hNR : (0:ℝ)<n := by exact_mod_cast hn
  have hR := Nat.zero_lt_of_lt hP
  have hRR : (0:ℝ)<R := by exact_mod_cast hR
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have hC : (0:ℝ)<capScale18 := by norm_num [capScale18]
  unfold outwardMidWeight18
  split
  · rename_i h
    subst k
    simp [fittedMass,hNR.ne',hC.ne']
  · rename_i h
    have hk₀ := Nat.pos_of_ne_zero h
    have hkR : (0:ℝ)<k := by exact_mod_cast hk₀
    have hkn : k<n := by
      have h := mul_le_mul_of_nonneg_left hp' hNR.le
      exact_mod_cast (show (k:ℝ)<n by linarith only [hk,h,hNR])
    let T := max Q (k*D)
    have hT : 0<T := hQ.trans_le (le_max_left _ _)
    have hTR : (0:ℝ)<T := by exact_mod_cast hT
    have hKT : k*D≤T := le_max_right _ _
    have hKT' : (k:ℝ)*(D:ℝ)≤T := by exact_mod_cast hKT
    have hQq : (T:ℝ)/(D:ℝ)≤(n:ℝ)*p := by
      apply (div_le_iff₀ hDR).2
      push_cast [T]
      exact max_le ((div_le_iff₀ hDR).1 hE) (mul_le_mul_of_nonneg_right hk hDR.le)
    have hRho : (k:ℝ)/(n:ℝ)≤(P:ℝ)/(R:ℝ)*(((k:ℝ)*(D:ℝ))/(T:ℝ)) := by
      apply (div_le_iff₀ hNR).2
      have he : (P:ℝ)/(R:ℝ)*(((k:ℝ)*(D:ℝ))/(T:ℝ))*(n:ℝ) =
          (((n:ℝ)*((P:ℝ)/(R:ℝ)))*((k:ℝ)*(D:ℝ)))/(T:ℝ) := by ring
      rw [he]
      apply (le_div_iff₀ hTR).2
      have h := (div_le_iff₀ hDR).1 (hQq.trans (mul_le_mul_of_nonneg_left hPro hNR.le))
      have h' := mul_le_mul_of_nonneg_left h hkR.le
      linarith only [h']
    have hT1 : P*k*D<R*T := calc
      _ = P*(k*D) := by ring
      _ ≤ P*T := Nat.mul_le_mul_left _ hKT
      _ < _ := Nat.mul_lt_mul_of_pos_right hP hT
    have hInt : 0<314*k*(R*T-P*k*D) :=
      Nat.mul_pos (Nat.mul_pos (by decide) hk₀) (Nat.sub_pos_of_lt hT1)
    have hS : ((R*T-P*k*D:ℕ):ℝ)=(R:ℝ)*(T:ℝ)-(P:ℝ)*(k:ℝ)*(D:ℝ) := by
      push_cast [Nat.cast_sub hT1.le]
      rfl
    have hD₁ : 0<(R:ℝ)*(T:ℝ)-(P:ℝ)*(k:ℝ)*(D:ℝ) := by
      rw [←hS]
      exact_mod_cast Nat.sub_pos_of_lt hT1
    have hVar : ((R:ℝ)*(T:ℝ)-(P:ℝ)*(k:ℝ)*(D:ℝ))/((R:ℝ)*(T:ℝ))≤1-(k:ℝ)/(n:ℝ) := by
      have hZ : ((P:ℝ)/(R:ℝ))*(((k:ℝ)*(D:ℝ))/(T:ℝ)) = (P:ℝ)*(k:ℝ)*(D:ℝ)/((R:ℝ)*(T:ℝ)) := by ring
      rw [hZ] at hRho
      rw [sub_div,div_self (by positivity : (R:ℝ)*(T:ℝ)≠0)]
      exact sub_le_sub_left hRho 1
    apply (fitted_mode_stirling_root hk₀ hkn).trans
    have hVar0 : 0<1-(k:ℝ)/(n:ℝ) := sub_pos.mpr ((div_lt_one hNR).2 (by exact_mod_cast hkn))
    apply rootRat18_sound hInt (by positivity)
    have hPi : (157/50:ℝ)≤π := by linarith only [pi_gt_d2]
    have hDen : (2*(157/50:ℝ)*(k:ℝ))*(((R:ℝ)*(T:ℝ)-(P:ℝ)*(k:ℝ)*(D:ℝ))/((R:ℝ)*(T:ℝ))) ≤
        2*π*(k:ℝ)*(1-(k:ℝ)/(n:ℝ)) := by
      apply mul_le_mul _ hVar (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPi (by norm_num)) hkR.le
    calc
      _ ≤ 1/((2*(157/50:ℝ)*(k:ℝ))*(((R:ℝ)*(T:ℝ)-(P:ℝ)*(k:ℝ)*(D:ℝ))/((R:ℝ)*(T:ℝ)))) :=
        div_le_div₀ (by norm_num) le_rfl (by positivity) hDen
      _ = _ := by
        change _ = ((50*R*T:ℕ):ℝ)/((314*k*(R*T-P*k*D):ℕ):ℝ)
        simp only [Nat.cast_mul,Nat.cast_ofNat,hS]
        field_simp [hkR.ne',hRR.ne',hTR.ne',hD₁.ne']
        <;> ring

#print axioms outwardMidWeight18_sound
end SharpKL
