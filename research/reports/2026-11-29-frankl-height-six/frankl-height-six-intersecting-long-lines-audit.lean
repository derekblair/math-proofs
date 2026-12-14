import Mathlib

theorem frankl_intersecting_line_budget
    (a b n t : ℝ) (hb : 2 ≤ b) (hba : b ≤ a) (hbn : b ≤ n)
    (hp : 3 * n ≤ a * b) (ht : t ≤ (5 / 2) * n^2) :
    t * (1 / a + 1 / b) + n < a * b * (a + b - 1) - a*n := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hia : 1 / a ≤ 1 / b := div_le_div_of_nonneg_left (by norm_num) hb0 hba
  have hu : t * (1 / a + 1 / b) ≤ 5 * n^2 / b := by
    calc
      _ ≤ ((5 / 2) * n^2) * (1 / a + 1 / b) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      _ ≤ ((5 / 2) * n^2) * (1 / b + 1 / b) :=
        mul_le_mul_of_nonneg_left (add_le_add hia le_rfl) (by positivity)
      _ = _ := by ring
  have hn : n ≤ n^2 / b := by
    apply (le_div_iff₀ hb0).2
    nlinarith [mul_le_mul_of_nonneg_left hbn hn0]
  have hn6 : 6 * (n^2 / b) ≤ 2*a*n := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hb0).2
    nlinarith [mul_le_mul_of_nonneg_left hp hn0]
  have hstep : 0 < a*b*(b-1) := mul_pos (mul_pos ha0 hb0) (by linarith)
  have hbase : 3*a*n ≤ (a*b)*a := by
    nlinarith [mul_le_mul_of_nonneg_right hp ha0.le]
  calc
    _ ≤ 6 * (n^2 / b) := by
      have heq : 5 * n^2 / b = 5 * (n^2 / b) := by ring
      linarith only [hu, hn, heq]
    _ ≤ 2*a*n := hn6
    _ < _ := by nlinarith only [hstep, hbase]

#print axioms frankl_intersecting_line_budget

theorem frankl_intersecting_exact_cap
    (a n : ℝ) (hn : 200 ≤ n) (ha : 20 ≤ a) (han : a ≤ n)
    (hsq : 2 * n ≤ a^2) :
    2*(n-a)^2+n+4 ≤ 2*n^2*(1-3/a) := by
  have ha0 : 0 < a := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hn4 : 4 ≤ n := by linarith
  have he : 2*n^2*(1-3/a) = 2*n^2-6*n^2/a := by ring
  have hm : 6*n^2/a ≤ 3*n*a := by
    apply (div_le_iff₀ ha0).2
    nlinarith [mul_le_mul_of_nonneg_left hsq hn0]
  rw [he]
  by_cases h : a ≤ n/4
  · have hp := mul_le_mul_of_nonneg_left h ha0.le
    have hna := mul_le_mul_of_nonneg_left ha hn0
    nlinarith only [hp, hm, hna, hn4]
  · have hp := mul_le_mul_of_nonneg_left han ha0.le
    have hma : 6*n^2/a ≤ 24*n := by
      apply (div_le_iff₀ ha0).2
      have h' : n ≤ 4*a := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h' hn0]
    have hna := mul_le_mul_of_nonneg_left ha hn0
    nlinarith only [hp, hma, hna, hn4]

theorem frankl_intersecting_residual_scaled
    (p u v : ℝ) (hp : 2 ≤ p) (hv : 0 ≤ v) (hvu : v ≤ u)
    (_hv1 : v ≤ 1) :
    (3*v < 2*u → 2*(1+u)+v < p*((1+u)*p-1-v)) ∧
    1+u+v < p*((1+u)*p-1-v) := by
  have hu : 0 ≤ u := hv.trans hvu
  have h₁ : 2*((1+u)*2-1-v) ≤ p*((1+u)*2-1-v) :=
    mul_le_mul_of_nonneg_right hp (by linarith)
  have h₂ : p*((1+u)*2-1-v) ≤ p*((1+u)*p-1-v) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+u by linarith)]
  have h₃ : 2+4*u-2*v ≤ p*((1+u)*p-1-v) := by
    nlinarith only [h₁.trans h₂]
  constructor
  · intro h
    linarith
  · linarith

#print axioms frankl_intersecting_exact_cap
#print axioms frankl_intersecting_residual_scaled
