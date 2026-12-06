import Mathlib

namespace FrontArithmetic

theorem edge_balance (x y δ : ℚ) (hxy : x ≠ y) :
    (δ/(x-y))*x - (δ/(x-y))*y = δ := by
  rw [← mul_sub]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)

theorem prefix_to_increment (Fpre Fcur Rpre Rcur : ℚ) :
    (Fcur-Fpre)+(Fpre-Rpre)-(Fcur-Rcur)=Rcur-Rpre := by ring

theorem budget (a b c ε : ℚ)
    (h₁ : a ≤ ε/8) (h₂ : b ≤ ε/8) (h₃ : c ≤ ε/4)
    (he : 0 ≤ ε) : a+b+c≤ε := by linarith

#print axioms edge_balance
#print axioms prefix_to_increment
#print axioms budget
end FrontArithmetic
