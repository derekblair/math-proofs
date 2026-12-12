import Mathlib

namespace RectangleArithmetic

theorem ratio_sign_descends (t d₀ d₁ n : ℚ) (ht : 0 ≤ t + 1)
    (hd : d₁ ≤ d₀) :
    d₁ * (t + 1) - (n + d₀) ≤ d₀ * t - n := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) ht]

theorem diagonal_counterfamily (q m : ℚ) (hq : 0 < q) (hm : 0 ≤ m) :
    (m*(q+1)/(q*(m+1))) * ((m+1)/(q+1)) = m/q := by
  have hq' : q + 1 ≠ 0 := by linarith
  have hm' : m + 1 ≠ 0 := by linarith
  field_simp [ne_of_gt hq, hq', hm']

theorem counterfamily_demands_incompatible (q a : ℚ) (hq : 3 < q)
    (h₁ : 1/(3*q) ≤ a) (h₂ : a ≤ 1/(q*q)) : False := by
  have hpos : 0 < q := by linarith
  have h : 1/(q*q) < 1/(3*q) := by
    apply one_div_lt_one_div_of_lt (by positivity : 0 < 3*q)
    nlinarith [mul_pos hpos (sub_pos.mpr hq)]
  exact (not_lt_of_ge (le_trans h₁ h₂)) h

theorem four_symbol_witness (a : ℚ)
    (first : (12/15 : ℚ)*(6/15) ≤ 2*a+(1/4-a))
    (second : (14/15 : ℚ)*1 ≤ 3*a+4*(1/4-a)) :
    False := by
  norm_num at first second
  linarith

theorem four_symbol_diagonal :
    (9/15 : ℚ)*(6/15) ≤ 1/4 ∧
    (12/15 : ℚ)*(9/15) ≤ 2/4 ∧
    (14/15 : ℚ)*(12/15) ≤ 3/4 := by
  norm_num

/-- Scalar inequalities for the exact three-symbol diagonal criterion. -/
private theorem diagonal_add (x y c : ℚ)
    (hc : 0 < c) (hx : c ≤ x) (hx' : x ≤ 1) (h : x*y ≤ c) :
    x+y ≤ 1+c := by
  have x_pos : 0 < x := lt_of_lt_of_le hc hx
  apply (le_of_mul_le_mul_right ?_ x_pos)
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hx)]

private theorem ternary_mixed₁ (x z w : ℚ)
    (hx : 1+x ≤ 2*z) (hw : 2/3 ≤ w) (hw' : w ≤ 1) (h : z*w ≤ 2/3) :
    x+2*w ≤ 7/3 := by
  have w_pos : 0 < w := by linarith
  apply (le_of_mul_le_mul_right ?_ w_pos)
  nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hw),
    mul_nonneg (sub_nonneg.mpr hx) w_pos.le]

private theorem ternary_mixed₂ (x y z w : ℚ)
    (hy : 1+y ≤ 2*w) (hy₀ : 1/3 ≤ y) (hy₁ : y ≤ 1) (hz : 0 ≤ z)
    (h₁ : x*y ≤ 1/3) (h₂ : z*w ≤ 2/3) :
    x+2*z*y ≤ 5/3 := by
  have y_pos : 0 < y := by linarith
  have p : 0 < y*(1+y) := by positivity
  have hZ : z*(1+y) ≤ 4/3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy) hz]
  have hZ' : (z*(1+y))*(y*y) ≤ (4/3)*(y*y) :=
    mul_le_mul_of_nonneg_right hZ (mul_nonneg y_pos.le y_pos.le)
  have hX : (x*y)*(1+y) ≤ (1/3)*(1+y) :=
    mul_le_mul_of_nonneg_right h₁ (by linarith)
  apply (le_of_mul_le_mul_right ?_ p)
  nlinarith [mul_nonneg (sub_nonneg.mpr hy₁) (sub_nonneg.mpr hy₀)]

theorem ternary_nine_bounds (x y z w : ℚ)
    (hx : 1/3 ≤ x) (hy : 1/3 ≤ y) (hz : 2/3 ≤ z) (hw : 2/3 ≤ w)
    (hxz : x ≤ z) (hyw : y ≤ w) (hz₁ : z ≤ 1) (hw₁ : w ≤ 1)
    (hx' : 1+x ≤ 2*z) (hy' : 1+y ≤ 2*w) (h₁ : x*y ≤ 1/3) (h₂ : z*w ≤ 2/3) :
    max (z*y-1/3) (max ((y-1/3)/2) (w-2/3)) +
    max (x*w-1/3) (max ((x-1/3)/2) (z-2/3)) ≤ 1/3 := by
  have hZ : 0 ≤ z := by linarith
  have hW : 0 ≤ w := by linarith
  have h11 : z*y+x*w ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr hyw)]
  have h22 : x+y ≤ 4/3 := by
    have H := diagonal_add x y (1/3) (by norm_num) hx (hxz.trans hz₁) h₁
    linarith
  have h33 : z+w ≤ 5/3 := by
    have H := diagonal_add z w (2/3) (by norm_num) hz hz₁ h₂
    linarith
  have h13 : (1+y)*z ≤ 4/3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy') hZ]
  have h31 : (1+x)*w ≤ 4/3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') hW]
  have h23 : y+2*z ≤ 7/3 := ternary_mixed₁ y w z hy' hz hz₁ (by linarith [h₂])
  have h32 : x+2*w ≤ 7/3 := ternary_mixed₁ x z w hx' hw hw₁ h₂
  have h12 : x+2*z*y ≤ 5/3 := ternary_mixed₂ x y z w hy' hy (hyw.trans hw₁) hZ h₁ h₂
  have h21 : y+2*w*x ≤ 5/3 :=
    ternary_mixed₂ y x w z hx' hx (hxz.trans hz₁) hW (by linarith [h₁]) (by linarith [h₂])
  have go (a b d : ℚ) (ha : a+d ≤ 1/3) (hb : b+d ≤ 1/3) :
      max a b+d ≤ 1/3 := by
    rcases le_total a b with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  rw [add_comm]
  apply go
  · rw [add_comm]
    apply go
    · nlinarith only [h11]
    · apply go
      · nlinarith only [h21]
      · nlinarith only [h31]
  · apply go
    · rw [add_comm]
      apply go
      · nlinarith only [h12]
      · apply go
        · nlinarith only [h22]
        · nlinarith only [h32]
    · rw [add_comm]
      apply go
      · nlinarith only [h13]
      · apply go
        · nlinarith only [h23]
        · nlinarith only [h33]

#print axioms ternary_nine_bounds
#print axioms ratio_sign_descends
#print axioms diagonal_counterfamily
#print axioms counterfamily_demands_incompatible
#print axioms four_symbol_witness
#print axioms four_symbol_diagonal
end RectangleArithmetic
