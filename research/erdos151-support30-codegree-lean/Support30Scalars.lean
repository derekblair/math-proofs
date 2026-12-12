import Mathlib

namespace Support30

/-- Scalar equality face of the unique exceptional-anchor incidence bounds. -/
theorem incidence (H L h I B : ℕ)
    (lo : 4 * H ≤ I + 2 * h) (hi : I ≤ 2 * L + B)
    (mean : L ≤ H) (spokes : 2 * h ≤ H) (links : B ≤ 2 * h) :
    H = 2 * h ∧ L = H ∧ B = 2 * h ∧ I = 6 * h := by omega

theorem zeroExceptional (H L I B : ℕ)
    (lo : 4 * H ≤ I) (hi : I ≤ 2 * L + B)
    (mean : L ≤ H) (links : B ≤ 0) :
    H = 0 ∧ L = 0 ∧ I = 0 ∧ B = 0 := by
  have hh := incidence H L 0 I B (by omega) hi mean (by omega) (by omega)
  omega

/-- Ordinary incidence saturation, prior to the separate graph coloring argument. -/
theorem ordinary (H L I : ℕ)
    (lo : 4 * H ≤ I) (hi : I ≤ 4 * L) (mean : L ≤ H) :
    L = H ∧ I = 4 * H := by omega

theorem r53_thresholds (k H E : ℤ)
    (edgeCap : 2 * E ≤ 1166 - 7 * k - H)
    (penalty : 17 * k + 7 * H ≤ 33 * E - 15794)
    (threshold : (23 ≤ k ∧ 17 ≤ H) ∨ (24 ≤ k ∧ 11 ≤ H) ∨
      (25 ≤ k ∧ 8 ≤ H)) : False := by omega

theorem r53_nondominant31 (p H bonus E : ℤ)
    (upper : p ≤ 9)
    (share : 5 * p - 24 ≤ H) (bon : 21 ≤ bonus)
    (edgeCap : 2 * E ≤ 1166 - 7 * (31 - p) - H)
    (penalty : 17 * (31 - p) + 7 * H + bonus ≤ 33 * E - 15794) :
    False := by
  by_cases a : p = 9 <;> omega

theorem r54_threshold (k E : ℤ)
    (edgeCap : 2 * E ≤ 1188 - 7 * k)
    (penalty : 27 * k ≤ 32 * E - 16092)
    (threshold : 21 ≤ k) : False := by omega

end Support30
