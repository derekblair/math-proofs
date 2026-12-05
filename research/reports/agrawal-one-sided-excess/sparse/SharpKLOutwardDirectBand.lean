import SharpKLOutwardDirectScore

namespace SharpKL
open Real Set SharpKL.Cover

def outwardDirectTickLo (P R Q D A B k : ℕ) : ℕ :=
  if k*D≤Q then (tiltScale17*A*Q*shapeLower18 P R (k*D) Q)/(B*D) else 0

def outwardDirectTickHi (P R Q D A B k : ℕ) : ℕ :=
  ceilDiv (tiltScale17*A*Q*shapeUpper18 P R (k*D) Q) (B*D)

def outwardDirectBand18 (P₀ P₁ R Q₀ Q₁ D A₀ A₁ B k : ℕ) : ℕ :=
  bandCap18 (outwardDirectTickLo P₀ R Q₀ D A₀ B k)
    (outwardDirectTickHi P₁ R Q₁ D A₁ B k)

private theorem outward_direct_tick_eq (A B Q D L : ℕ) (hB : 0<B) (hD : 0<D) :
    ((tiltScale17*A*Q*L:ℕ):ℝ)/((B:ℝ)*(D:ℝ))/(bandScale35:ℝ) =
      ((A:ℝ)/(B:ℝ))*((Q:ℝ)/(D:ℝ))*((L:ℝ)/2^18) := by
  have hBr : (0:ℝ)<B := by exact_mod_cast hB
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  push_cast
  norm_num [tiltScale17,bandScale35]
  field_simp [hBr.ne',hDr.ne']
  <;> ring

theorem outwardDirectBand18_sound {P₀ P₁ R Q₀ Q₁ D A₀ A₁ B k : ℕ} {p q a : ℝ}
    (hP₀ : P₀<R) (hP₁ : P₁<R) (hQ₀ : 0<Q₀) (hQ₁ : 0<Q₁) (hD : 0<D) (hB : 0<B)
    (hR₀ : R*Q₀≤2^129) (hR₁ : R*Q₁≤2^129) (hR : R≤2^129)
    (hP : p∈Icc ((P₀:ℝ)/(R:ℝ)) ((P₁:ℝ)/(R:ℝ)))
    (hQ : q∈Icc ((Q₀:ℝ)/(D:ℝ)) ((Q₁:ℝ)/(D:ℝ)))
    (hA : a∈Icc ((A₀:ℝ)/(B:ℝ)) ((A₁:ℝ)/(B:ℝ))) (hk : (k:ℝ)≤q) :
    kernel (a*q*outwardShapeClosed p ((k:ℝ)/q)) ≤
      (outwardDirectBand18 P₀ P₁ R Q₀ Q₁ D A₀ A₁ B k:ℝ)/(capScale18:ℝ) := by
  have hRr : (0:ℝ)<R := by exact_mod_cast Nat.zero_lt_of_lt hP₀
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hBr : (0:ℝ)<B := by exact_mod_cast hB
  have hSr : (0:ℝ)<bandScale35 := by norm_num [bandScale35]
  have hBd : (0:ℝ)<(B:ℝ)*(D:ℝ) := by positivity
  have hK : k*D≤Q₁ := by exact_mod_cast (le_div_iff₀ hDr).1 (hk.trans hQ.2)
  have h := outward_count_score_range (by positivity)
    ((div_lt_one hRr).2 (by exact_mod_cast hP₁)) hP (by positivity) hQ hk (by positivity) hA
  unfold outwardDirectBand18
  apply bandCap18_sound
  · apply le_trans _ h.1
    unfold outwardDirectTickLo
    split
    · rename_i hk₀
      have hk₀' : (k:ℝ)≤(Q₀:ℝ)/(D:ℝ) := (le_div_iff₀ hDr).2 (by exact_mod_cast hk₀)
      rw [if_pos hk₀']
      have hLo := (outwardShapeTicks18_sound hP₀ hk₀ hQ₀ hR₀ hR).1
      have eqU : ((k*D:ℕ):ℝ)/(Q₀:ℝ)=(k:ℝ)/((Q₀:ℝ)/(D:ℝ)) := by
        push_cast
        field_simp [hDr.ne',show (Q₀:ℝ)≠0 by positivity]
      rw [eqU] at hLo
      apply le_trans _ (mul_le_mul_of_nonneg_left hLo (by positivity))
      have hh := Nat.div_mul_le_self (tiltScale17*A₀*Q₀*shapeLower18 P₀ R (k*D) Q₀) (B*D)
      have h0 : ((tiltScale17*A₀*Q₀*shapeLower18 P₀ R (k*D) Q₀/(B*D):ℕ):ℝ) ≤
          ((tiltScale17*A₀*Q₀*shapeLower18 P₀ R (k*D) Q₀:ℕ):ℝ)/((B:ℝ)*(D:ℝ)) := by
        apply (le_div_iff₀ hBd).2
        exact_mod_cast hh
      rw [←outward_direct_tick_eq A₀ B Q₀ D _ hB hD]
      exact div_le_div_of_nonneg_right h0 hSr.le
    · rename_i hk₀
      have hk' : ¬ (k:ℝ)≤(Q₀:ℝ)/(D:ℝ) := by
        intro hv
        exact hk₀ (by exact_mod_cast (le_div_iff₀ hDr).1 hv)
      simp only [if_neg hk',Nat.cast_zero,zero_div,mul_zero,le_refl]
  · apply h.2.trans
    have hHi := (outwardShapeTicks18_sound hP₁ hK hQ₁ hR₁ hR).2
    have eqU : ((k*D:ℕ):ℝ)/(Q₁:ℝ)=(k:ℝ)/((Q₁:ℝ)/(D:ℝ)) := by
      push_cast
      field_simp [hDr.ne',show (Q₁:ℝ)≠0 by positivity]
    rw [eqU] at hHi
    apply (mul_le_mul_of_nonneg_left hHi (by positivity)).trans
    rw [←outward_direct_tick_eq A₁ B Q₁ D _ hB hD]
    apply div_le_div_of_nonneg_right _ hSr.le
    apply (div_le_iff₀ hBd).2
    unfold outwardDirectTickHi
    exact_mod_cast le_ceilDiv_mul _ _ (Nat.mul_pos hB hD)

#print axioms outwardDirectBand18_sound
end SharpKL
