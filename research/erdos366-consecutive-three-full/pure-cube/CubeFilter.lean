import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos366Cube

theorem adjacent_cube_factors (x : ℤ) :
    x^3-1 = (x-1)*(x^2+x+1) := by ring

/-- Only the prime 3 can divide both factors in the predecessor of a cube. -/
theorem shared_divisor_dvd_three (x p : ℤ)
    (h1 : p ∣ x-1) (h2 : p ∣ x^2+x+1) : p ∣ 3 := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  refine ⟨b-a*(x+2),?_⟩
  calc
    (3 : ℤ) = (x^2+x+1) - (x-1)*(x+2) := by ring
    _ = _ := by rw [ha,hb]; ring

theorem cyclotomic_at_one_mod_three (z : ℤ) :
    (3*z+1)^2+(3*z+1)+1 = 3*(1+3*z+3*z^2) := by ring

theorem cyclotomic_div_three_not_nine (z : ℤ) :
    3 ∣ (3*z+1)^2+(3*z+1)+1 ∧ ¬ 9 ∣ (3*z+1)^2+(3*z+1)+1 := by
  rw [cyclotomic_at_one_mod_three]
  constructor
  · exact dvd_mul_right _ _
  · intro h
    obtain ⟨w,hw⟩ := h
    have h3 : 1+3*(z+z^2)=3*w := by linarith only [hw]
    omega

end Erdos366Cube
#print axioms Erdos366Cube.shared_divisor_dvd_three
#print axioms Erdos366Cube.adjacent_cube_factors
#print axioms Erdos366Cube.cyclotomic_at_one_mod_three
#print axioms Erdos366Cube.cyclotomic_div_three_not_nine
