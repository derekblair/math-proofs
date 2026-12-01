import SharpKLOutwardDirectBand

namespace SharpKL
open Real Set SharpKL.Cover

def outwardWeightOrder (P₁ R Q₀ D k : ℕ) : ℕ :=
  min 256 (max 33 (ceilDiv (R*max Q₀ (k*D)) (P₁*D)))

def outwardDirectWeight18 (P₁ R Q₀ D k : ℕ) : ℕ :=
  if k=0 then capScale18 else
    let m := outwardWeightOrder P₁ R Q₀ D k
    ceilDiv (capScale18*modeNum m k) (modeDen m)

theorem outwardDirectWeight18_sound {P₁ R Q₀ D n k : ℕ} {p : ℝ}
    (hn : 33≤n) (hP₁ : 0<P₁) (hR : 0<R) (hD : 0<D)
    (hP : p≤(P₁:ℝ)/(R:ℝ))
    (hQ : (Q₀:ℝ)/(D:ℝ)≤(n:ℝ)*p) (hK : (k:ℝ)≤(n:ℝ)*p) (hk₁ : k≤32) :
    fittedMass n k≤(outwardDirectWeight18 P₁ R Q₀ D k:ℝ)/(capScale18:ℝ) := by
  have hn₀ : 0<n := by omega
  have hNR : (0:ℝ)<n := by exact_mod_cast hn₀
  have hRR : (0:ℝ)<R := by exact_mod_cast hR
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have hC : (0:ℝ)<capScale18 := by norm_num [capScale18]
  unfold outwardDirectWeight18
  split
  · rename_i h
    subst k
    simp [fittedMass,hNR.ne',hC.ne']
  · let m := outwardWeightOrder P₁ R Q₀ D k
    have hPm : (n:ℝ)*p≤(n:ℝ)*((P₁:ℝ)/(R:ℝ)) :=
      mul_le_mul_of_nonneg_left hP hNR.le
    have h1 : (R:ℝ)*(Q₀:ℝ)≤(n:ℝ)*((P₁:ℝ)*(D:ℝ)) := by
      have h := hQ.trans hPm
      rw [←mul_div_assoc] at h
      have hh := (div_le_div_iff₀ hDR hRR).1 h
      linarith only [hh]
    have h2 : (R:ℝ)*((k:ℝ)*(D:ℝ))≤(n:ℝ)*((P₁:ℝ)*(D:ℝ)) := by
      have h := hK.trans hPm
      have hh := (le_div_iff₀ hRR).1 (show (k:ℝ)≤(n:ℝ)*(P₁:ℝ)/(R:ℝ) by
        rwa [mul_div_assoc])
      have h3 := mul_le_mul_of_nonneg_right hh hDR.le
      nlinarith only [h3]
    have hN : R*max Q₀ (k*D)≤n*(P₁*D) := by
      have hh : (R:ℝ)*max (Q₀:ℝ) ((k:ℝ)*(D:ℝ))≤(n:ℝ)*((P₁:ℝ)*(D:ℝ)) := by
        rcases le_total (Q₀:ℝ) ((k:ℝ)*(D:ℝ)) with r|r
        · simpa only [max_eq_right r] using h2
        · simpa only [max_eq_left r] using h1
      exact_mod_cast hh
    have hM : m≤n := min_le_of_right_le (max_le hn
      (ceilDiv_le_of_le_mul (Nat.mul_pos hP₁ hD) hN))
    have hm₀ : 33≤m := le_min (by decide) (le_max_left _ _)
    have hkM : k<m := hk₁.trans_lt (by omega)
    have hm₁ : 0<m := by omega
    have hmD : 0<modeDen m := Nat.pow_pos hm₁
    apply (fitted_mass_antitone_order hkM hM).trans
    rw [fittedMass_rat hm₁ hkM.le]
    have hDR' : (0:ℝ)<modeDen m := by exact_mod_cast hmD
    apply (div_le_div_iff₀ hDR' hC).2
    have hh := le_ceilDiv_mul (capScale18*modeNum m k) (modeDen m) hmD
    have hr : (capScale18:ℝ)*(modeNum m k:ℝ)≤
        (ceilDiv (capScale18*modeNum m k) (modeDen m):ℝ)*(modeDen m:ℝ) := by exact_mod_cast hh
    dsimp only
    change (modeNum m k:ℝ)*(capScale18:ℝ)≤
        (ceilDiv (capScale18*modeNum m k) (modeDen m):ℝ)*(modeDen m:ℝ)
    simpa only [mul_comm (modeNum m k:ℝ)] using hr

#print axioms outwardDirectWeight18_sound
end SharpKL
