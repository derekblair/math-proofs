import Mathlib.Tactic

namespace Vi6TwoAnchorArithmetic

/-- If one anchor order has mass at least 2/3, it suffices to check the
two endpoint mixtures with first-order mass 2/3 and 1. -/
theorem mixture_of_two_chambers {w x y : ℚ}
    (hw : (2/3 : ℚ) ≤ w) (ht : w ≤ 1)
    (hx0 : (1/3 : ℚ) ≤ x) (hx1 : x ≤ (2/3 : ℚ))
    (hxy0 : 1 ≤ 2*x + y) (hxy1 : 2*x + y ≤ 2) :
    (1/3 : ℚ) ≤ w*x + (1-w)*y ∧ w*x + (1-w)*y ≤ (2/3 : ℚ) := by
  have hw0 : 0 ≤ 3*w-2 := by linarith
  have hw1 : 0 ≤ 1-w := sub_nonneg.2 ht
  constructor
  · have a := mul_nonneg hw0 (sub_nonneg.2 hx0)
    have b := mul_nonneg hw1 (sub_nonneg.2 hxy0)
    nlinarith
  · have a := mul_nonneg hw0 (sub_nonneg.2 hx1)
    have b := mul_nonneg hw1 (sub_nonneg.2 hxy1)
    nlinarith

/-- Exact inclusive balancing test avoiding 3x or 2n overflow. -/
theorem quotient_remainder_thirds (n x : Nat) :
    (n / 3 + (if n % 3 = 0 then 0 else 1) ≤ x ∧
      x ≤ 2 * (n / 3) + (2 * (n % 3)) / 3) ↔ n ≤ 3*x ∧ 3*x ≤ 2*n := by
  have h : n % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hm : n % 3 <;> simp <;> omega

#print axioms mixture_of_two_chambers
#print axioms quotient_remainder_thirds
end Vi6TwoAnchorArithmetic
