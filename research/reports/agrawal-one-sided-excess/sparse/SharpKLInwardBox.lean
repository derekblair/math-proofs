import SharpKLInwardMovingIntegral
import SharpKLOutwardGrid

namespace SharpKL
open Real Set

theorem inward_step_mem {p c : ℝ} (_hp : 0<p) (hp' : p<1) (hc : c∈Icc (0:ℝ) 1) :
    meanStep p c ∈ Icc p 1 := by
  have hn := sub_nonneg.mpr hp'.le
  have h := mul_le_mul_of_nonneg_left hc.2 hn
  unfold meanStep
  exact ⟨le_add_of_nonneg_right (mul_nonneg hn hc.1),by linarith only [h]⟩

theorem inward_score_nonneg {p c : ℝ} (hp : 0<p) (hp' : p<1) (hc : c∈Icc (0:ℝ) 1) :
    0 ≤ inwardShape p c := by
  rw [inwardShape_eq_unit hp hp' hc]
  have hm := inward_step_mem hp hp' hc
  exact unitKL_nonneg hp hp' ⟨hp.le.trans hm.1,hm.2⟩

theorem inward_unitUpperKL_step {p c : ℝ} (hp : 0<p) (hp' : p<1)
    (hc : c∈Icc (0:ℝ) 1) :
    unitUpperKL p (meanStep p c)=inwardShape p c := by
  rw [unitUpperKL,max_eq_right (inward_step_mem hp hp' hc).1,inwardShape_eq_unit hp hp' hc]

/-- Outward-directed lower and upper score bounds on an inward parameter box. -/
theorem inward_score_box {p₀ p₁ p c₀ c₁ c σ₀ σ₁ σ : ℝ}
    (hp₀ : 0<p₀) (hp₁ : p₁<1) (hp : p∈Icc p₀ p₁)
    (hc₀ : 0≤c₀) (hc₁ : c₁≤1) (hc : c∈Icc c₀ c₁)
    (hσ₀ : 0≤σ₀) (hσ : σ∈Icc σ₀ σ₁) :
    σ₀*inwardShape p₁ c₀ ≤ σ*inwardShape p c ∧
    σ*inwardShape p c ≤ σ₁*inwardShape p₀ c₁ := by
  have hpp := hp.1.trans hp.2
  have hcc := hc.1.trans hc.2
  have hp0 := hp₀.trans_le hp.1
  have hp1 := hp.2.trans_lt hp₁
  have hcL : c₀∈Icc (0:ℝ) 1 := ⟨hc₀,hcc.trans hc₁⟩
  have hcM : c∈Icc (0:ℝ) 1 := ⟨hc₀.trans hc.1,hc.2.trans hc₁⟩
  have hcH : c₁∈Icc (0:ℝ) 1 := ⟨hc₀.trans hcc,hc₁⟩
  have ha := (inwardShape_antitone_p hp₀ hp₁ hcL hp ⟨hpp,le_rfl⟩ hp.2).trans
    ((inwardShape_mono_c hp0 hp1) hcL hcM hc.1)
  have hb := ((inwardShape_mono_c hp0 hp1) hcM hcH hc.2).trans
    (inwardShape_antitone_p hp₀ hp₁ hcH ⟨le_rfl,hpp⟩ hp hp.1)
  exact ⟨mul_le_mul hσ.1 ha (inward_score_nonneg (hp₀.trans_le hpp) hp₁ hcL) (hσ₀.trans hσ.1),
    mul_le_mul hσ.2 hb (inward_score_nonneg hp0 hp1 hcM) (hσ₀.trans (hσ.1.trans hσ.2))⟩

theorem inward_lower_weight_box {p₀ p u u₁ : ℝ} (hp₀ : 0<p₀) (hp₁ : p≤1)
    (hp : p₀≤p) (hu : u∈Icc (0:ℝ) 1) (hu₁ : u₁∈Icc (0:ℝ) 1) (hle : u≤u₁) :
    inwardLowerWeight p u ≤ inwardLowerWeight p₀ u₁ := by
  exact (inwardLowerWeight_anti_p hu ⟨hp₀,hp.trans hp₁⟩ ⟨hp₀.trans_le hp,hp₁⟩ hp).trans
    (inwardLowerWeight_mono_u hp₀ (hp.trans hp₁) hu hu₁ hle)

theorem inward_upper_weight_box {p₀ p u u₁ : ℝ} (hp₀ : 0≤p₀) (hp₁ : p≤1)
    (hp : p₀≤p) (hu : u∈Icc (0:ℝ) 1) (hu₁ : u₁∈Icc (0:ℝ) 1) (hle : u≤u₁) :
    inwardUpperWeight p u ≤ inwardUpperWeight p₀ u₁ := by
  exact (inwardUpperWeight_anti_p hu ⟨hp₀,hp.trans hp₁⟩ ⟨hp₀.trans hp,hp₁⟩ hp).trans
    (inwardUpperWeight_mono_u hp₀ (hp.trans hp₁) hu hu₁ hle)

def inwardFakeK (P Q K D : ℕ) : ℕ := P*D+(Q-P)*K

def inwardScore48 (P Q K D : ℕ) : Int × Int :=
  scoreBounds48 (Q*D) (inwardFakeK P Q K D) P Q

theorem inwardScore48_sound {P Q K D : ℕ} (hP : 0<P) (hPQ : P<Q)
    (hK : K≤D) (hD : 0<D) (hQD : Q*D≤2^129) :
    let z := inwardShape ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ))
    let s := (logScale48:ℝ)*(Q:ℝ)*(D:ℝ)
    ((inwardScore48 P Q K D).1:ℝ)≤s*z ∧
    s*z≤((inwardScore48 P Q K D).2:ℝ) := by
  have hQ := Nat.zero_lt_of_lt hPQ
  have hN := Nat.mul_pos hQ hD
  have hQb : Q≤2^129 := (by simpa using Nat.mul_le_mul_left Q (show 1≤D from hD) : Q≤Q*D).trans hQD
  have heN : P*D+(Q-P)*D=Q*D := by rw [←Nat.add_mul,Nat.add_sub_of_le hPQ.le]
  have hJ : inwardFakeK P Q K D≤Q*D := by
    unfold inwardFakeK
    rw [←heN]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hK) _
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hPr : (0:ℝ)<P := by exact_mod_cast hP
  have hp1 : (P:ℝ)/(Q:ℝ)<1 := (div_lt_one hQr).2 (by exact_mod_cast hPQ)
  have hc : (K:ℝ)/(D:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hDr).2 (by exact_mod_cast hK)⟩
  have hRat : ((inwardFakeK P Q K D:ℕ):ℝ)/((Q*D:ℕ):ℝ) =
      meanStep ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ)) := by
    unfold inwardFakeK meanStep
    push_cast [Nat.cast_sub hPQ.le]
    field_simp [hQr.ne',hDr.ne']
    <;> ring
  have hS := scoreBounds48_sound hJ hQD hP hPQ hQb
  rw [←unitKL_obs hN hJ _,hRat,←inwardShape_eq_unit (div_pos hPr hQr) hp1 hc] at hS
  push_cast at hS
  simpa only [inwardScore48,mul_assoc] using hS

#print axioms inward_score_box
#print axioms inward_lower_weight_box
#print axioms inward_upper_weight_box
#print axioms inwardScore48_sound
end SharpKL
