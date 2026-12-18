import Mathlib
open Polynomial IsFractionRing

private noncomputable def mixedQuartic : Polynomial ℤ :=
  monomial 4 18 + monomial 3 36 + monomial 2 4 - monomial 1 10 - monomial 0 5

/-- The mixed-profile stationarity quartic has no rational root in the relevant interval. -/
theorem mixed_quartic_no_rational_root (u : ℚ) (hl : 5/9 < u) (hh : u < 3/5) :
    18*u^4 + 36*u^3 + 4*u^2 - 10*u - 5 ≠ 0 := by
  intro hu
  have he : aeval u mixedQuartic = 0 := by
    simpa [mixedQuartic, map_ofNat] using hu
  have hc : mixedQuartic.coeff 0 = -5 := by
    simp [mixedQuartic, coeff_add, coeff_sub]
  have hdeg : mixedQuartic.natDegree = 4 := by
    unfold mixedQuartic
    compute_degree!
  have hlead : mixedQuartic.leadingCoeff = 18 := by
    rw [← coeff_natDegree, hdeg]
    norm_num [mixedQuartic, coeff_add, coeff_sub, coeff_monomial]
  let a : ℤ := num ℤ u
  let b : ℤ := den ℤ u
  have ha : a ∣ (-5 : ℤ) := hc ▸ num_dvd_of_is_root he
  have hb : b ∣ (18 : ℤ) := hlead ▸ den_dvd_of_is_root he
  have hr : (a : ℚ) / (b : ℚ) = u := by
    simpa [a, b] using (mk'_num_den' ℤ u)
  have hna : a.natAbs ≤ 5 := Int.natAbs_le_of_dvd_ne_zero ha (by decide)
  have hnb : b.natAbs ≤ 18 := Int.natAbs_le_of_dvd_ne_zero hb (by decide)
  have haL : -5 ≤ a := by omega
  have haU : a ≤ 5 := by omega
  have hbL : -18 ≤ b := by omega
  have hbU : b ≤ 18 := by omega
  rw [← hr] at hl hh
  clear hu he hr hna hnb
  interval_cases a <;> interval_cases b
  all_goals try norm_num at ha
  all_goals try norm_num at hb
  all_goals try norm_num at hl
  all_goals try norm_num at hh

#print axioms mixed_quartic_no_rational_root
