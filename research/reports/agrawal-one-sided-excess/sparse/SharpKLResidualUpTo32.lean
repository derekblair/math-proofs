import SharpKLCover3to8
import SharpKLCover9to16
import SharpKLCover17to20
import SharpKLCover21to24
import SharpKLCover25to28
import SharpKLCover29to32
import Mathlib.Tactic.IntervalCases

namespace SharpKL
open Real

theorem inward_rectangles_up_to_32 {n : Nat} (nLo : 2≤n) (nHi : n≤32) {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(n:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  interval_cases n
  · exact n2_inward_rectangle_sharp hpL hpU (by norm_num at haL ⊢; exact haL) haU
  · exact n3_inward_rectangle_sharp hpL hpU haL haU
  · exact n4_inward_rectangle_sharp hpL hpU haL haU
  · exact n5_inward_rectangle_sharp hpL hpU haL haU
  · exact n6_inward_rectangle_sharp hpL hpU haL haU
  · exact n7_inward_rectangle_sharp hpL hpU haL haU
  · exact n8_inward_rectangle_sharp hpL hpU haL haU
  · exact n9_inward_rectangle_sharp hpL hpU haL haU
  · exact n10_inward_rectangle_sharp hpL hpU haL haU
  · exact n11_inward_rectangle_sharp hpL hpU haL haU
  · exact n12_inward_rectangle_sharp hpL hpU haL haU
  · exact n13_inward_rectangle_sharp hpL hpU haL haU
  · exact n14_inward_rectangle_sharp hpL hpU haL haU
  · exact n15_inward_rectangle_sharp hpL hpU haL haU
  · exact n16_inward_rectangle_sharp hpL hpU haL haU
  · exact n17_inward_rectangle_sharp hpL hpU haL haU
  · exact n18_inward_rectangle_sharp hpL hpU haL haU
  · exact n19_inward_rectangle_sharp hpL hpU haL haU
  · exact n20_inward_rectangle_sharp hpL hpU haL haU
  · exact n21_inward_rectangle_sharp hpL hpU haL haU
  · exact n22_inward_rectangle_sharp hpL hpU haL haU
  · exact n23_inward_rectangle_sharp hpL hpU haL haU
  · exact n24_inward_rectangle_sharp hpL hpU haL haU
  · exact n25_inward_rectangle_sharp hpL hpU haL haU
  · exact n26_inward_rectangle_sharp hpL hpU haL haU
  · exact n27_inward_rectangle_sharp hpL hpU haL haU
  · exact n28_inward_rectangle_sharp hpL hpU haL haU
  · exact n29_inward_rectangle_sharp hpL hpU haL haU
  · exact n30_inward_rectangle_sharp hpL hpU haL haU
  · exact n31_inward_rectangle_sharp hpL hpU haL haU
  · exact n32_inward_rectangle_sharp hpL hpU haL haU

#print axioms inward_rectangles_up_to_32
end SharpKL
