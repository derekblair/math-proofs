import SharpKLInwardWedgeTicks

namespace SharpKL
open Real Set SharpKL.Cover

def wedgeBand18 (P₀ P₁ Q A₀ A₁ B k : ℕ) : ℕ :=
  if k*Q<P₀ then 0 else
    bandCap18 (tiltScale17*roundScoreLo18 ((wedgeLo48 P₁ Q A₀ B k:ℕ):Int))
      (tiltScale17*roundScoreHi18 ((wedgeHi48 P₀ Q A₁ B k:ℕ):Int))

private theorem wedge_lift_ticks (x : ℕ) :
    ((tiltScale17*x:ℕ):ℝ)/(bandScale35:ℝ)=(x:ℝ)/2^18 := by
  push_cast
  norm_num [tiltScale17,bandScale35]
  ring

theorem wedgeBand18_sound {P₀ P₁ Q A₀ A₁ B n k : ℕ} {p a : ℝ}
    (hn : 1024≤n) (hk : 0<k) (hk₁ : k<768)
    (hP₀ : 0<P₀) (hP₁ : 0<P₁) (hQ : 0<Q) (hB : 0<B) (hsize : Q≤192*P₀)
    (hp : 0<p) (hp₁ : p<1)
    (hq : (n:ℝ)*p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (ha : a∈Icc ((A₀:ℝ)/(B:ℝ)) ((A₁:ℝ)/(B:ℝ))) :
    gatedKernel n k p a≤(wedgeBand18 P₀ P₁ Q A₀ A₁ B k:ℝ)/(capScale18:ℝ) := by
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hA : 0≤a := (by positivity : 0≤(A₀:ℝ)/(B:ℝ)).trans ha.1
  have hP : P₀≤P₁ := by
    exact_mod_cast (div_le_div_iff_of_pos_right hQr).1 (hq.1.trans hq.2)
  have hsize₀ : k*Q≤2^18*P₀ :=
    (Nat.mul_le_mul_left k hsize).trans (by
      have ht : k*192≤2^18 := by omega
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right P₀ ht)
  have hsize₁ := hsize₀.trans (Nat.mul_le_mul_left (2^18) hP)
  unfold gatedKernel wedgeBand18
  split
  · rename_i hg
    have hLr : (P₀:ℝ)/(Q:ℝ)≤(k:ℝ) := hq.1.trans hg.le
    have hL : P₀≤k*Q := by exact_mod_cast ((div_le_iff₀ hQr).1 hLr)
    rw [if_neg (not_lt.mpr hL)]
    have hZ : 0≤a*binScore n k p :=
      mul_nonneg hA (binScore_nonneg_signed (by omega) (by omega) hp hp₁ hg.le)
    have hR := wedge_binScore_scaled_rect hn hk hk₁ hp hp₁ (by positivity) hq hg.le
      (by positivity) ha
    have hCs : (0:ℝ)≤logScale48 := Nat.cast_nonneg _
    have h₀ : (wedgeLo48 P₁ Q A₀ B k:ℝ)≤(logScale48:ℝ)*(a*binScore n k p) := by
      apply (wedgeLo48_sound hP₁ hQ hB hsize₁).trans
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hR.1 hCs
    have h₁ : (logScale48:ℝ)*(a*binScore n k p)≤(wedgeHi48 P₀ Q A₁ B k:ℝ) := by
      apply le_trans _ (wedgeHi48_sound hP₀ hQ hB hL hsize₀ hk₁)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hR.2 hCs
    apply bandCap18_sound
    · rw [wedge_lift_ticks]
      exact roundScoreLo18_sound hZ (by push_cast; simpa only [mul_assoc] using h₀)
    · rw [wedge_lift_ticks]
      exact roundScoreHi18_sound hZ (by push_cast; simpa only [mul_assoc] using h₁)
  · split <;> positivity

#print axioms wedgeBand18_sound
end SharpKL
