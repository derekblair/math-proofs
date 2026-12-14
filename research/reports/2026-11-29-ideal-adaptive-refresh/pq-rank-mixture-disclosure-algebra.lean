import Mathlib

namespace RankMixtureDisclosure
set_option exponentiation.threshold 1024
set_option linter.unnecessarySeqFocus false

theorem perspective (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x+y)^2/(a+b) ≤ x^2/a + y^2/b := by
  have hs : 0 < a+b := add_pos ha hb
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hs]
  rw [← sub_nonneg]
  convert sq_nonneg (b*x-a*y) using 1 <;> ring

theorem transferReciprocal (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    1/a + 1/b ≤ 1/(a-1) + 1/(b+1) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a-1 := by linarith
  have hb1 : 0 < b+1 := by linarith
  have h1 : a*(a-1) ≤ b*(b+1) := by
    calc
      a*(a-1) ≤ b*(a-1) := mul_le_mul_of_nonneg_right hab ha1.le
      _ ≤ b*(b+1) := mul_le_mul_of_nonneg_left (by linarith) hb0.le
  have h2 : (b*(b+1))⁻¹ ≤ (a*(a-1))⁻¹ :=
    (inv_le_inv₀ (mul_pos hb0 hb1) (mul_pos ha0 ha1)).2 h1
  have hA : 1/(a-1)-1/a = (a*(a-1))⁻¹ := by
    field_simp [ne_of_gt ha0, ne_of_gt ha1]
    <;> ring
  have hB : 1/b-1/(b+1) = (b*(b+1))⁻¹ := by
    field_simp [ne_of_gt hb0, ne_of_gt hb1]
    <;> ring
  linarith

def K : ℕ := 100*15*8759*2^256
theorem targetedFairBit : K*9 < 2^284 ∧ 2^282 ≤ K*9 ∧
    2^279 ≤ K ∧ K < 2^280-1 ∧
    2^512-1 ≤ K*(2^233-1) := by decide +kernel
theorem finiteSecondMomentSizing : (4:ℚ) < 1+(2^142-1)*(2^232-1)/(2^372-1) ∧
    2^284 ≤ K*25 := by
  constructor <;> norm_num [K]
end RankMixtureDisclosure

#print axioms RankMixtureDisclosure.perspective
#print axioms RankMixtureDisclosure.transferReciprocal
#print axioms RankMixtureDisclosure.targetedFairBit
#print axioms RankMixtureDisclosure.finiteSecondMomentSizing

