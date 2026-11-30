import Mathlib

namespace PureDiscriminationArithmetic

theorem balance_reduction (a b c d x : ℝ) :
    (a+c = b+d ∧ a+b-c-d = x) ↔ (b-c = x/2 ∧ a-d = x/2) := by
  constructor
  · rintro ⟨h,j⟩
    constructor <;> linarith
  · rintro ⟨h,j⟩
    constructor <;> linarith

theorem threshold (x y : ℝ) :
    ((1+x)/2)*((1-y)/2) ≥ x/2 ↔ (1+x)*(1+y) ≤ 2 := by
  constructor <;> intro h <;> nlinarith

theorem identical_inner (c b : ℝ) :
    ((1+c)/2) * (((1+c)/2)/2 + ((1-c)/2)*(1-b)) -
      ((1-c)/2) * (((1+c)/2)*b + ((1-c)/2)/2)
      = c/2 + ((1+c)/2)*((1-c)/2)*(1-2*b) := by
  ring

theorem diagonal_example :
    (2/3:ℚ)*((2/3:ℚ)*(1/2:ℚ)+(1/3:ℚ)*(1/8:ℚ)) = 1/4 ∧
    (1/3:ℚ)*((2/3:ℚ)*(7/8:ℚ)+(1/3:ℚ)*(1/2:ℚ)) = 1/4 := by
  norm_num

theorem unequal_capacity (W Z x U V : ℝ) (hx : 0 ≤ x)
    (hUV : V ≤ U) :
    (∃ w₀₀ w₀₁ w₁₀ w₁₁ : ℝ,
      0 ≤ w₀₀ ∧ w₀₀ ≤ U ∧ 0 ≤ w₀₁ ∧ w₀₁ ≤ V ∧
      0 ≤ w₁₀ ∧ w₁₀ ≤ W ∧ 0 ≤ w₁₁ ∧ w₁₁ ≤ Z ∧
      w₀₁-w₁₀ = x/2 ∧ w₀₀-w₁₁ = x/2) ↔ x/2 ≤ V ∧
      0 ≤ W ∧ 0 ≤ Z := by
  constructor
  · rintro ⟨w₀₀,w₀₁,w₁₀,w₁₁,h₀₀,hU,h₀₁,hV,h₁₀,hA,h₁₁,hC,he,hr⟩
    exact ⟨by linarith, h₁₀.trans hA, h₁₁.trans hC⟩
  · rintro ⟨h,hA,hC⟩
    exact ⟨x/2,x/2,0,0,by positivity,h.trans hUV,by positivity,h,
      le_rfl,hA,le_rfl,hC,sub_zero _,sub_zero _⟩

#print axioms balance_reduction
#print axioms threshold
#print axioms identical_inner
#print axioms diagonal_example
#print axioms unequal_capacity
end PureDiscriminationArithmetic
