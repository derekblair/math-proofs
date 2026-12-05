import Mathlib

namespace BinomialAngularKL

open Real

private theorem sqrt_pi_bound : √π ≤ (9/5 : ℝ) :=
  (sqrt_le_left (by norm_num)).2 (by linarith [pi_lt_d2])

private theorem sqrt_two_pos : 0 < √(2 : ℝ) := by positivity

private theorem reciprocal_sqrt_two_bound : 1/√(2 : ℝ) ≤ (7073/10000 : ℝ) := by
  apply (div_le_iff₀ sqrt_two_pos).2
  have h : (1414/1000 : ℝ) ≤ √(2 : ℝ) :=
    (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  nlinarith

theorem one_sided_cutoff {a : ℝ} (ha : 0 < a) (h : a ≤ 1/169) :
    2+√π+1/√(2*a) ≤ 1/√a := by
  have hsa : √a ≤ (1/13 : ℝ) :=
    (sqrt_le_left (by norm_num)).2 (by norm_num; exact h)
  have ha' : 0 < √a := sqrt_pos.2 ha
  have hs : (2+√π)*√a ≤ (19/5 : ℝ)*(1/13 : ℝ) :=
    mul_le_mul (by linarith [sqrt_pi_bound]) hsa ha'.le (by norm_num)
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    2+√π+1/(√(2:ℝ)*√a) = ((2+√π)*√a+1/√(2:ℝ))/√a := by
      field_simp [ha'.ne',sqrt_two_pos.ne']
    _ ≤ 1/√a := div_le_div_of_nonneg_right (by
      linarith [reciprocal_sqrt_two_bound]) ha'.le

theorem two_sided_cutoff {a : ℝ} (ha : 0 < a) (h : a ≤ 1/81) :
    2+√π+√(2/a) ≤ 2/√a-1 := by
  have hsa : √a ≤ (1/9 : ℝ) :=
    (sqrt_le_left (by norm_num)).2 (by norm_num; exact h)
  have ha' : 0 < √a := sqrt_pos.2 ha
  have hs : (3+√π)*√a ≤ (24/5 : ℝ)*(1/9 : ℝ) :=
    mul_le_mul (by linarith [sqrt_pi_bound]) hsa ha'.le (by norm_num)
  have ht : √(2:ℝ) ≤ (283/200 : ℝ) :=
    (sqrt_le_left (by norm_num)).2 (by norm_num)
  rw [sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  have hl : ((3+√π)*√a+√(2:ℝ))/√a ≤ 2/√a :=
    div_le_div_of_nonneg_right (by linarith) ha'.le
  have he : ((3+√π)*√a+√(2:ℝ))/√a = 3+√π+√(2:ℝ)/√a := by
    field_simp [ha'.ne']
  linarith

#print axioms one_sided_cutoff
#print axioms two_sided_cutoff
end BinomialAngularKL
