import SharpKLInwardScoreTicks

namespace SharpKL
open Real Set SharpKL.Cover

/-- Score endpoints are in 18-bit units. Lift exactly to the argument
scale of the previously verified kernel interval envelope. -/
def inwardKernelRect18 (P₀ P₁ Q A₀ A₁ B K₀ K₁ D : ℕ) : ℕ :=
  bandCap18 (tiltScale17*inwardScoreLo18 P₁ Q K₀ D A₀ B)
    (tiltScale17*inwardScoreHi18 P₀ Q K₁ D A₁ B)

private theorem lift_score_ticks (x : ℕ) :
    ((tiltScale17*x:ℕ):ℝ)/(bandScale35:ℝ)=(x:ℝ)/2^18 := by
  push_cast
  norm_num [tiltScale17,bandScale35]
  ring

theorem inwardKernelRect18_sound {P₀ P₁ Q A₀ A₁ B K₀ K₁ D : ℕ}
    {p c σ : ℝ} (hp₀ : 0<P₀) (hp₁ : P₁<Q) (hB : 0<B) (hD : 0<D)
    (hK₁ : K₁≤D) (hSize : Q*D≤2^129)
    (hp : p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (hc : c∈Icc ((K₀:ℝ)/(D:ℝ)) ((K₁:ℝ)/(D:ℝ)))
    (hσ : σ∈Icc ((A₀:ℝ)/(B:ℝ)) ((A₁:ℝ)/(B:ℝ))) :
    kernel (σ*inwardShape p c) ≤
      (inwardKernelRect18 P₀ P₁ Q A₀ A₁ B K₀ K₁ D:ℝ)/(capScale18:ℝ) := by
  have hQ : (0:ℝ)<Q := by exact_mod_cast Nat.zero_lt_of_lt hp₁
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hPP : P₀≤P₁ := by
    exact_mod_cast ((div_le_div_iff_of_pos_right hQ).1 (hp.1.trans hp.2) : (P₀:ℝ)≤P₁)
  have hKK : K₀≤K₁ := by
    exact_mod_cast ((div_le_div_iff_of_pos_right hDr).1 (hc.1.trans hc.2) : (K₀:ℝ)≤K₁)
  have hs := inward_score_box (by positivity) ((div_lt_one hQ).2 (by exact_mod_cast hp₁)) hp
    (by positivity) ((div_le_one hDr).2 (by exact_mod_cast hK₁)) hc (by positivity) hσ
  have hL := inwardScoreTicks18_sound (hp₀.trans_le hPP) hp₁ (hKK.trans hK₁) hD hSize hB (A:=A₀)
  have hU := inwardScoreTicks18_sound hp₀ (hPP.trans_lt hp₁) hK₁ hD hSize hB (A:=A₁)
  unfold inwardKernelRect18
  apply bandCap18_sound
  · rw [lift_score_ticks]
    exact hL.1.trans hs.1
  · rw [lift_score_ticks]
    exact hs.2.trans hU.2

/-- The bound applies to the genuine gated score, not just its closed form. -/
theorem inwardGatedKernelRect18_sound {P₀ P₁ Q A₀ A₁ B K₀ K₁ D : ℕ}
    {p c σ : ℝ} (hp₀ : 0<P₀) (hp₁ : P₁<Q) (hB : 0<B) (hD : 0<D)
    (hK₁ : K₁≤D) (hSize : Q*D≤2^129)
    (hp : p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (hc : c∈Icc ((K₀:ℝ)/(D:ℝ)) ((K₁:ℝ)/(D:ℝ)))
    (hσ : σ∈Icc ((A₀:ℝ)/(B:ℝ)) ((A₁:ℝ)/(B:ℝ))) :
    kernel (σ*unitUpperKL p (meanStep p c)) ≤
      (inwardKernelRect18 P₀ P₁ Q A₀ A₁ B K₀ K₁ D:ℝ)/(capScale18:ℝ) := by
  have hQ : (0:ℝ)<Q := by exact_mod_cast Nat.zero_lt_of_lt hp₁
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  rw [inward_unitUpperKL_step ((by positivity : 0<(P₀:ℝ)/(Q:ℝ)).trans_le hp.1)
    (hp.2.trans_lt ((div_lt_one hQ).2 (by exact_mod_cast hp₁)))
    ⟨(by positivity : 0≤(K₀:ℝ)/(D:ℝ)).trans hc.1,
      hc.2.trans ((div_le_one hDr).2 (by exact_mod_cast hK₁))⟩]
  exact inwardKernelRect18_sound hp₀ hp₁ hB hD hK₁ hSize hp hc hσ

#print axioms inwardKernelRect18_sound
#print axioms inwardGatedKernelRect18_sound
end SharpKL
