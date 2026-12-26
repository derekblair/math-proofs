import SharpKLOutwardMidWeight

namespace SharpKL
open Real Set SharpKL.Cover

def outwardTauLo (P R Q D T B k : ℕ) : ℕ :=
  if k*D≤Q then tiltScale17*T*shapeLower18 P R (k*D) Q/B else 0

def outwardTauHi (P R Q D T B k : ℕ) : ℕ :=
  ceilDiv (tiltScale17*T*shapeUpper18 P R (k*D) Q) B

def outwardTauBand18 (P₀ P₁ R Q₀ Q₁ D T₀ T₁ B k : ℕ) : ℕ :=
  bandCap18 (outwardTauLo P₀ R Q₀ D T₀ B k) (outwardTauHi P₁ R Q₁ D T₁ B k)

private theorem tauTickEq (T B L : ℕ) (hB : 0<B) :
    (((tiltScale17*T*L:ℕ):ℝ)/(B:ℝ))/(bandScale35:ℝ) =
      ((T:ℝ)/(B:ℝ))*((L:ℝ)/2^18) := by
  have hb : (B:ℝ)≠0 := by exact_mod_cast hB.ne'
  push_cast
  norm_num [tiltScale17,bandScale35]
  field_simp [hb]
  <;> ring

theorem outwardTauBand18_sound {P₀ P₁ R Q₀ Q₁ D T₀ T₁ B k : ℕ} {p q τ : ℝ}
    (hP₀ : P₀<R) (hP₁ : P₁<R) (hQ₀ : 0<Q₀) (hQ₁ : 0<Q₁) (hD : 0<D) (hB : 0<B)
    (hR₀ : R*Q₀≤2^129) (hR₁ : R*Q₁≤2^129) (hR : R≤2^129)
    (hP : p∈Icc ((P₀:ℝ)/(R:ℝ)) ((P₁:ℝ)/(R:ℝ)))
    (hQ : q∈Icc ((Q₀:ℝ)/(D:ℝ)) ((Q₁:ℝ)/(D:ℝ)))
    (hT : τ∈Icc ((T₀:ℝ)/(B:ℝ)) ((T₁:ℝ)/(B:ℝ))) (hk : (k:ℝ)≤q) :
    kernel (τ*outwardShapeClosed p ((k:ℝ)/q)) ≤
      (outwardTauBand18 P₀ P₁ R Q₀ Q₁ D T₀ T₁ B k:ℝ)/(capScale18:ℝ) := by
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hBr : (0:ℝ)<B := by exact_mod_cast hB
  have hRr : (0:ℝ)<R := by exact_mod_cast Nat.zero_lt_of_lt hP₁
  have hSr : (0:ℝ)<bandScale35 := by norm_num [bandScale35]
  have hτ : 0≤τ := (by positivity : 0≤(T₀:ℝ)/(B:ℝ)).trans hT.1
  have hq : 0<q := (by positivity : 0<(Q₀:ℝ)/(D:ℝ)).trans_le hQ.1
  have h1 : (P₁:ℝ)/(R:ℝ)<1 := (div_lt_one hRr).2 (by exact_mod_cast hP₁)
  have hK : k*D≤Q₁ := by exact_mod_cast ((le_div_iff₀ hDr).1 (hk.trans hQ.2))
  have hY : (k:ℝ)/q∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hq).2 hk⟩
  have hY₀ : (k:ℝ)/((Q₁:ℝ)/(D:ℝ))≤(k:ℝ)/q :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq hQ.2
  unfold outwardTauBand18
  apply bandCap18_sound
  · unfold outwardTauLo
    split
    · rename_i hk₀
      have hk₀' : (k:ℝ)≤(Q₀:ℝ)/(D:ℝ) := (le_div_iff₀ hDr).2 (by exact_mod_cast hk₀)
      have hY₁ : (k:ℝ)/q≤(k:ℝ)/((Q₀:ℝ)/(D:ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hQ.1
      have hLo := (outwardShapeTicks18_sound hP₀ hk₀ hQ₀ hR₀ hR).1
      have eqU : ((k*D:ℕ):ℝ)/(Q₀:ℝ)=(k:ℝ)/((Q₀:ℝ)/(D:ℝ)) := by
        push_cast
        field_simp [hDr.ne',show (Q₀:ℝ)≠0 by positivity]
      rw [eqU] at hLo
      have hS := (outward_score_box (by positivity) h1 hP
        (show (0:ℝ)≤(k:ℝ)/q by positivity) ((div_le_one (by positivity)).2 hk₀')
        ⟨le_rfl,hY₁⟩ (by positivity) hT).1
      apply le_trans _ ((mul_le_mul_of_nonneg_left hLo (by positivity)).trans hS)
      rw [←tauTickEq T₀ B _ hB]
      apply div_le_div_of_nonneg_right _ hSr.le
      apply (le_div_iff₀ hBr).2
      exact_mod_cast Nat.div_mul_le_self (tiltScale17*T₀*shapeLower18 P₀ R (k*D) Q₀) B
    · simp only [Nat.cast_zero,zero_div]
      exact mul_nonneg hτ (outwardShapeClosed_nonneg
        ((by positivity : 0≤(P₀:ℝ)/(R:ℝ)).trans hP.1) (hP.2.trans_lt h1) hY)
  · have hHi := (outwardShapeTicks18_sound hP₁ hK hQ₁ hR₁ hR).2
    have eqU : ((k*D:ℕ):ℝ)/(Q₁:ℝ)=(k:ℝ)/((Q₁:ℝ)/(D:ℝ)) := by
      push_cast
      field_simp [hDr.ne',show (Q₁:ℝ)≠0 by positivity]
    rw [eqU] at hHi
    have hS := (outward_score_box (by positivity) h1 hP
      (show (0:ℝ)≤(k:ℝ)/((Q₁:ℝ)/(D:ℝ)) by positivity) hY.2 ⟨hY₀,le_rfl⟩
      (by positivity) hT).2
    apply (hS.trans (mul_le_mul_of_nonneg_left hHi (by positivity))).trans
    rw [←tauTickEq T₁ B _ hB]
    apply div_le_div_of_nonneg_right _ hSr.le
    apply (div_le_iff₀ hBr).2
    unfold outwardTauHi
    exact_mod_cast le_ceilDiv_mul _ _ hB

#print axioms outwardTauBand18_sound
end SharpKL
