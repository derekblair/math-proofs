import Mathlib

namespace MtpThreshold

/-- Any halfspace relating two coordinates by a nonnegative slope is
closed under the coordinatewise meet and join. -/
theorem upper (m b x₁ x₂ z₁ z₂ : ℚ) (hm : 0 ≤ m)
    (h₁ : x₁ ≤ m * z₁ + b) (h₂ : x₂ ≤ m * z₂ + b) :
    min x₁ x₂ ≤ m * min z₁ z₂ + b ∧
      max x₁ x₂ ≤ m * max z₁ z₂ + b := by
  constructor
  · rcases le_total z₁ z₂ with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans h₁
    · rw [min_eq_right h]; exact (min_le_right _ _).trans h₂
  · apply max_le
    · have h : m * z₁ ≤ m * max z₁ z₂ := mul_le_mul_of_nonneg_left (le_max_left z₁ z₂) hm
      linarith only [h, h₁]
    · have h : m * z₂ ≤ m * max z₁ z₂ := mul_le_mul_of_nonneg_left (le_max_right z₁ z₂) hm
      linarith only [h, h₂]

theorem lower (m b x₁ x₂ z₁ z₂ : ℚ) (hm : 0 ≤ m)
    (h₁ : m * z₁ + b ≤ x₁) (h₂ : m * z₂ + b ≤ x₂) :
    m * min z₁ z₂ + b ≤ min x₁ x₂ ∧
      m * max z₁ z₂ + b ≤ max x₁ x₂ := by
  constructor
  · apply le_min
    · have h : m * min z₁ z₂ ≤ m * z₁ := mul_le_mul_of_nonneg_left (min_le_left z₁ z₂) hm
      linarith only [h, h₁]
    · have h : m * min z₁ z₂ ≤ m * z₂ := mul_le_mul_of_nonneg_left (min_le_right z₁ z₂) hm
      linarith only [h, h₂]
  · rcases le_total z₁ z₂ with h | h
    · rw [max_eq_right h]; exact h₂.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact h₁.trans (le_max_left _ _)

def short₁ : ℚ := (9 / 28) * (1 + (1/4)^2/3)
def short₂ : ℚ := 9/28
def long : ℚ := 1 - (64+9*(1/4)^2/3)/100

theorem margins :
    short₁ = 21/64 ∧ short₂ < 1/3 ∧ short₁ < 1/3 ∧
      long = 573/1600 ∧ 1/3 < long ∧ long < 1/2 := by
  norm_num [short₁, short₂, long]

#print axioms upper
#print axioms lower
#print axioms margins
end MtpThreshold
