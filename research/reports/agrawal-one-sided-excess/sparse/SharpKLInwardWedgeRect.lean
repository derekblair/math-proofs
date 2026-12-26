import SharpKLInwardWedgeBracket

namespace SharpKL
open Real Set

theorem wedge_poisson_nonneg {k q : ℝ} (hq : 0<q) (hk : q≤k) :
    0≤wedgePoissonRate k q := by
  have hh := wedgePoissonRate_antitone hq hk (le_refl k)
  have hK : 0<k := hq.trans_le hk
  simpa [wedgePoissonRate,div_self hK.ne'] using hh

/-- Safe Poisson score brackets over a rectangle, allowing its upper
intensity edge to cross the count threshold. -/
theorem wedge_binScore_rect {n k : ℕ} (hn : 1024≤n) (hk : 0<k) (hk₁ : k<768)
    {p q₀ q₁ : ℝ} (hp : 0<p) (hp₁ : p<1) (hq₀ : 0<q₀)
    (hq : (n:ℝ)*p∈Icc q₀ q₁) (hgate : (n:ℝ)*p≤k) :
    (if q₁≤(k:ℝ) then wedgePoissonRate (k:ℝ) q₁ else 0)≤binScore n k p ∧
    binScore n k p≤wedgePoissonRate (k:ℝ) q₀+(k:ℝ)^2/(2*(1024-(k:ℝ))) := by
  have hN : 0<n := by omega
  have hK : k<n := by omega
  have hNR : (1024:ℝ)≤n := by exact_mod_cast hn
  have hKR : (k:ℝ)<768 := by exact_mod_cast hk₁
  have hq0 : 0<(n:ℝ)*p := by positivity
  have h := wedge_binScore_interval hN hk hK hp hp₁ hgate
  constructor
  · split
    · rename_i ht
      exact (wedgePoissonRate_antitone hq0 hq.2 ht).trans h.1
    · exact (wedge_poisson_nonneg hq0 hgate).trans h.1
  · apply h.2.trans
    apply add_le_add (wedgePoissonRate_antitone hq₀ hq.1 hgate)
    apply div_le_div₀ (sq_nonneg _) le_rfl (by linarith only [hKR])
    linarith only [hNR]

theorem wedge_binScore_scaled_rect {n k : ℕ} (hn : 1024≤n) (hk : 0<k) (hk₁ : k<768)
    {p q₀ q₁ a a₀ a₁ : ℝ} (hp : 0<p) (hp₁ : p<1) (hq₀ : 0<q₀)
    (hq : (n:ℝ)*p∈Icc q₀ q₁) (hgate : (n:ℝ)*p≤k)
    (ha₀ : 0≤a₀) (ha : a∈Icc a₀ a₁) :
    a₀*(if q₁≤(k:ℝ) then wedgePoissonRate (k:ℝ) q₁ else 0)≤a*binScore n k p ∧
    a*binScore n k p≤a₁*(wedgePoissonRate (k:ℝ) q₀+(k:ℝ)^2/(2*(1024-(k:ℝ)))) := by
  have h := wedge_binScore_rect hn hk hk₁ hp hp₁ hq₀ hq hgate
  have hN : 0<n := by omega
  have hkN : k≤n := by omega
  have hLo : 0≤(if q₁≤(k:ℝ) then wedgePoissonRate (k:ℝ) q₁ else 0) := by
    split
    · rename_i hh
      exact wedge_poisson_nonneg (hq₀.trans_le (hq.1.trans hq.2)) hh
    · exact le_rfl
  have hZ : 0≤binScore n k p := hLo.trans h.1
  exact ⟨mul_le_mul ha.1 h.1 hLo (ha₀.trans ha.1),
    mul_le_mul ha.2 h.2 hZ (ha₀.trans (ha.1.trans ha.2))⟩

#print axioms wedge_binScore_scaled_rect
end SharpKL
