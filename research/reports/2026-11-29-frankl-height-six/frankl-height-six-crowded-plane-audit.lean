import Mathlib
namespace FranklManyLines

theorem residual_bound (q t p r e : ℝ) (hq : 0 < q)
    (ht : (p+r)/2 ≤ t) (h : (q-2)*t+(1-e)*r ≤ (q-1)*p)
    (hq2 : 2 ≤ q) :
    (q/2-e)*r ≤ (q/2)*p := by
  have a := mul_le_mul_of_nonneg_left ht (show 0 ≤ q-2 by linarith)
  nlinarith only [a,h]

theorem three_line_margin (n s e r v : ℝ) (hn : 0 < n)
    (hs : s ≤ (27/200)*n) (h0 : 0 ≤ r) (he : e ≤ 147/n)
    (hr : r ≤ (913/100000)*n^2) (hv : (241/50)*n < v) :
    e*r+(11/2)*s < v/2 := by
  have hmul := mul_le_mul_of_nonneg_right he h0
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (147:ℝ)/n by positivity)
  have hx : (147/n)*((913/100000)*n^2) = (134211/100000)*n := by
    field_simp
    <;> ring
  nlinarith only [hmul,hh,hx,hs,hv,hn]

theorem four_line_margin (n s e r v : ℝ) (hn : 0 < n)
    (hs : s ≤ (27/200)*n) (h0 : 0 ≤ r) (he : e ≤ 196/n)
    (hr : r ≤ (913/100000)*n^2) (hv : (241/50)*n < v) :
    e*r+7*s < v := by
  have hmul := mul_le_mul_of_nonneg_right he h0
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (196:ℝ)/n by positivity)
  have hx : (196/n)*((913/100000)*n^2) = (178948/100000)*n := by
    field_simp
    <;> ring
  nlinarith only [hmul,hh,hx,hs,hv,hn]

theorem enough_exclusive_labels (n k q : ℝ)
    (hn : 64000000 ≤ n) (hk : n/48 ≤ k) (hq : q ≤ 2401) :
    n/49 ≤ k-(q-1) := by linarith

#print axioms residual_bound
#print axioms three_line_margin
#print axioms four_line_margin
#print axioms enough_exclusive_labels
end FranklManyLines
