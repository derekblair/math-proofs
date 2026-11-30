import Mathlib

namespace PairWeight

def doubled (a b c d : ℚ) :=
  2*(b-a)*(d-c) - (max (b-c) 0)^2

theorem no_overlap {a b c d : ℚ} (h : b≤c) :
    doubled a b c d = 2*(b-a)*(d-c) := by
  simp [doubled,max_eq_right (sub_nonpos.mpr h)]

theorem overlap {a b c d : ℚ} (h : c≤b) :
    doubled a b c d = 2*(b-a)*(d-c)-(b-c)^2 := by
  simp [doubled,max_eq_left (sub_nonneg.mpr h)]

theorem nonnegative {a b c d : ℚ} (hab : a≤b) (hcd : c≤d)
    (hac : a≤c) (hbd : b≤d) : 0≤doubled a b c d := by
  by_cases h : b≤c
  · rw [no_overlap h]
    positivity
  · have hcb : c≤b := le_of_lt (lt_of_not_ge h)
    rw [overlap hcb]
    have hb : 0≤b-c := sub_nonneg.mpr hcb
    have hi : b-c≤b-a := sub_le_sub_left hac b
    have hj : b-c≤d-c := sub_le_sub_right hbd c
    have h0 := mul_le_mul hi hj hb (sub_nonneg.mpr hab)
    rw [← pow_two] at h0
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

#print axioms no_overlap
#print axioms overlap
#print axioms nonnegative
end PairWeight
