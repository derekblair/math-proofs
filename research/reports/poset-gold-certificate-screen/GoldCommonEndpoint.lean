import Mathlib.Tactic

namespace GoldCommonEndpoint

/-- Scalar obstruction underlying Fishburn–Shepp plus a Gold union test.
The event masses are p and q, overlap is r, and q is the larger mass. -/
theorem quadratic {p q r : ℚ} (hpq : p ≤ q) (hq : q ≤ 1)
    (hcor : p*q ≤ r) (gold : 1 ≤ p+2*q-r) :
    1 ≤ 3*q-q^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hq)
  nlinarith

theorem strict_quadratic {p q r : ℚ} (hpq : p ≤ q) (hq : q ≤ 1)
    (hcor : p*q < r) (gold : 1 ≤ p+2*q-r) :
    1 < 3*q-q^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hq)
  nlinarith

theorem rational_lower_bound {p q r : ℚ} (hpq : p ≤ q) (hq : q ≤ 1)
    (hcor : p*q ≤ r) (gold : 1 ≤ p+2*q-r) :
    (381966 : ℚ)/1000000 < q := by
  have h := quadratic hpq hq hcor gold
  by_contra! H
  have hm := mul_nonneg
    (sub_nonneg.mpr H) (show 0 ≤ (3:ℚ)-q-381966/1000000 by linarith)
  nlinarith

theorem equality_disjoint {p q r : ℚ} (h : p ≤ q) (hr : 0 ≤ r)
    (gold : 1 ≤ p+2*q-r) (upper : q ≤ (1:ℚ)/3) :
    p = (1:ℚ)/3 ∧ q = (1:ℚ)/3 ∧ r = 0 := by
  constructor
  · linarith
  constructor <;> linarith

#print axioms rational_lower_bound
#print axioms equality_disjoint

/-- Finite-size Fishburn bound in its exact odds-ratio form.
The four atom masses are r, p-r, q-r, and 1-p-q+r. -/
theorem finite_odds {p q r c : ℚ}
    (h : p ≤ q) (qhalf : q ≤ 1/2)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hnone : 0 ≤ 1-p-q+r)
    (gold : 1 ≤ p+2*q-r)
    (fishburn : (p-r)*(q-r) ≤ c*r*(1-p-q+r)) :
    (1-2*q)^2 ≤ c*q*(3*q-1) := by
  have h1 : 0 ≤ 1-2*q := by linarith
  have h2 : 1-2*q ≤ p-r := by linarith
  have h3 : 1-2*q ≤ q-r := by linarith
  have hh : (1-2*q)*(1-2*q) ≤ (p-r)*(q-r) :=
    mul_le_mul h2 h3 h1 (le_trans h1 h2)
  have h4 : r ≤ 3*q-1 := by linarith
  have h5 : 1-p-q+r ≤ q := by linarith
  have h6 : r*(1-p-q+r) ≤ (3*q-1)*q :=
    mul_le_mul h4 h5 hnone (le_trans hr h4)
  have h7 := mul_le_mul_of_nonneg_left h6 hc
  calc
    (1-2*q)^2 = (1-2*q)*(1-2*q) := by ring
    _ ≤ (p-r)*(q-r) := hh
    _ ≤ c*r*(1-p-q+r) := fishburn
    _ = c*(r*(1-p-q+r)) := by ring
    _ ≤ c*((3*q-1)*q) := h7
    _ = c*q*(3*q-1) := by ring

#print axioms finite_odds

end GoldCommonEndpoint
