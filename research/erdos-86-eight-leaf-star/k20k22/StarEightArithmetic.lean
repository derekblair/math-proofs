import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace StarEight

theorem overlap_field (t q : ℤ) (hq : 0 ≤ q) (h : q = 0 → Even t) :
    6*t ≤ t^2+8+q := by
  by_cases hs : q = 0
  · have hne : t ≠ 3 := by
      obtain ⟨k, hk⟩ := h hs
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha : 0 ≤ 2-t := by omega
      have hb : 0 ≤ 4-t := by omega
      nlinarith [mul_nonneg ha hb]
    · have ha : 0 ≤ t-2 := by omega
      have hb : 0 ≤ t-4 := by omega
      nlinarith [mul_nonneg ha hb]
  · have hp : 1 ≤ q := by omega
    nlinarith [sq_nonneg (t-3)]

theorem no349 (k0 k1 E eW : ℤ)
    (he : 0 ≤ eW)
    (hfive : 5*(E+k0+k1) ≤ 1792-2*(k0+k1))
    (hsix0 : 6*E ≤ 2048-8*k0)
    (hsix1 : 6*E ≤ 2048-8*k1) :
    E-eW+k0+k1 ≤ 348 := by omega

#print axioms overlap_field
#print axioms no349
end StarEight
