import Mathlib

namespace ConicCuts

def form (a b y x z : ℚ) : ℚ := a * x^2 + 2*y*x*z + b*z^2

theorem positive_diagonal {a b y : ℚ} (ha : 0 < a) (h : a*b < y^2) :
    form a b y (-y) a < 0 := by
  have he : form a b y (-y) a = a * (a*b-y^2) := by unfold form; ring
  rw [he]
  exact mul_neg_of_pos_of_neg ha (sub_neg.mpr h)

theorem zero_diagonal {b y : ℚ} (hb : 0 ≤ b) (hy : 0 < y) :
    form 0 b y (-(b+1)) y < 0 := by
  have he : form 0 b y (-(b+1)) y = -(b+2) * y^2 := by unfold form; ring
  rw [he]
  exact mul_neg_of_neg_of_pos (by linarith) (pow_pos hy 2)

theorem baseline_margin {a b y : ℚ} (hy : 0 ≤ y) (ha : 2*y ≤ a) (hb : 2*y ≤ b) :
    y^2 ≤ (a-y)*(b-y) := by
  have this := mul_le_mul (show y ≤ a-y by linarith) (show y ≤ b-y by linarith)
    hy (show 0 ≤ a-y by linarith)
  simpa [pow_two] using this

#print axioms positive_diagonal
#print axioms zero_diagonal
#print axioms baseline_margin
end ConicCuts
