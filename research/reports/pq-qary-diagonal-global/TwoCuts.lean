import Mathlib

namespace TwoCuts

theorem ternary_diagonals :
    ((11:ℚ)/13)*(7/13)*(9/13) < 1/3 ∧
    ((12:ℚ)/13)*(11/13)*(11/13) < 2/3 := by
  norm_num

theorem ternary_two_cut_margin :
    (99/100:ℚ)*((11/13)*(11/13)*(9/13)) + 11/13 > 4/3 := by
  norm_num

theorem larger_robust_margin (q : ℚ) (h : 4 ≤ q) :
    (99/100)*(4/(3*q)) + (1-1/(q*q)) > (q+1)/q := by
  have hp : 0 < q := by linarith
  have hh : 0 < (8/25:ℚ)*q - 1 := by linarith
  have he : (99/100)*(4/(3*q)) + (1-1/(q*q)) - (q+1)/q =
      ((8/25:ℚ)*q - 1)/(q*q) := by
    field_simp; ring
  have hpos : 0 < ((8/25:ℚ)*q - 1)/(q*q) := div_pos hh (mul_pos hp hp)
  rw [← he] at hpos
  exact sub_pos.mp hpos

theorem two_cut_demand (a b c : ℚ) (h : a+b+c=1/3) :
    (a+2*b+c)+(3*a+2*b+3*c)=4/3 := by
  linarith

#print axioms ternary_diagonals
#print axioms ternary_two_cut_margin
#print axioms larger_robust_margin
#print axioms two_cut_demand
end TwoCuts
