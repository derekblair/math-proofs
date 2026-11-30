import Mathlib

namespace OptimizerArithmetic

theorem geometric_tangent (x y u : ℝ) (hx : 0≤x) (hy : 0≤y) (hu : 0<u) :
    2*Real.sqrt (x*y) ≤ u*x + y/u := by
  rw [Real.sqrt_mul hx]
  refine le_of_mul_le_mul_left ?_ hu
  have h := sq_nonneg (u*Real.sqrt x-Real.sqrt y)
  have hx' := Real.sq_sqrt hx
  have hy' := Real.sq_sqrt hy
  have hdiv : u*(y/u)=y := by field_simp
  rw [mul_add, hdiv]
  nlinarith [congrArg (fun z : ℝ => u^2*z) hx']

theorem quartic_elimination (u : ℚ)
    (h : (18:ℚ)*u^2*(1+u)^2=5*(1+u)^2+9*u^2) :
    18*u^4+36*u^3+4*u^2-10*u-5=0 := by
  nlinarith only [h]

theorem bracket_squares :
    (59/100:ℚ)^2 < 20/57 ∧
    (12/5:ℚ) < (31/20)^2 ∧
    (10/29:ℚ) < (59/100)^2 ∧
    (8/5:ℚ)^2 < 18/7 ∧
    (5/9:ℚ)^2 < 10/29 ∧
    (20/57:ℚ) < (3/5)^2 := by norm_num

#print axioms geometric_tangent
#print axioms quartic_elimination
#print axioms bracket_squares
end OptimizerArithmetic
