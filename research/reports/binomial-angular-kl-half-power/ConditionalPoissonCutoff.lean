import SharpLowerComparison
import BinomialReflection
import PoissonCutoffs

namespace BinomialAngularKL
open Real

/-- An independently supplied bound for the actual Poisson integral proves the
sharper finite binomial lower-tail inequality. The certificate is a premise. -/
theorem agrawal_lower_sharp_if {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hx0 : 77/78≤x) (hx : x<1)
    (cert : dimensionlessPoissonL (√((1-x)*(n:ℝ))*angle p) ≤ 5725/10000) :
    lowerMoment n p x ≤ 1/√(1-x) := by
  have ha : 0<1-x := sub_pos.mpr hx
  have hunit : (1:ℝ) ≤ 1/√(1-x) := by
    apply (le_div_iff₀ (sqrt_pos.2 ha)).2
    rw [one_mul]
    exact (sqrt_le_left (by norm_num : (0:ℝ)≤1)).2 (by linarith)
  rcases eq_or_lt_of_le hp with rfl | hp
  · rwa [lowerMoment_zero]
  rcases eq_or_lt_of_le hp1 with rfl | hp1
  · rwa [lowerMoment_one]
  have hb : 0 < angle p := arcsin_pos.2 (sqrt_pos.2 hp)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h := binomial_sharp_lower_comparison hn hp hp1 hx
  rw [poissonCoefficient_eq_dimensionless (mul_pos ha hn') hb] at h
  exact h.trans (BinomialPoisson.one_cutoff ha (by linarith) cert)

theorem agrawal_upper_sharp_if {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hx0 : 77/78≤x) (hx : x<1)
    (cert : dimensionlessPoissonL (√((1-x)*(n:ℝ))*angle (1-p)) ≤ 5725/10000) :
    completeTailMoment n p x (fun k : ℕ => p*n<(k:ℝ)) ≤ 1/√(1-x) := by
  rw [upperMoment_reflection hn]
  exact agrawal_lower_sharp_if hn (by linarith) (by linarith) hx0 hx cert

#print axioms agrawal_lower_sharp_if
#print axioms agrawal_upper_sharp_if
end BinomialAngularKL
