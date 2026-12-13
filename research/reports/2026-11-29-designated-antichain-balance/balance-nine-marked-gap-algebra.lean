import Mathlib

namespace BalanceNineMarked

theorem observable_competition {x y b z : ℝ}
    (h : (x - b) * (y - b) ≤ b ^ 2)
    (hb : b ≤ z) (hs : 0 ≤ x + y) :
    x * y ≤ z * (x + y) := by
  have h' := mul_le_mul_of_nonneg_right hb hs
  nlinarith only [h, h']

theorem reverse_moment {w v a h c μ ν p : ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hwh : w ^ 2 ≤ a * h) (hv : h ≤ 2 * v)
    (ha : a ≤ 2 * μ ^ 2) (hcv : c ≤ ν ^ 2)
    (hp : μ * ν ≤ p) :
    w ^ 2 * c ≤ 4 * p ^ 2 * v := by
  have hq : 0 ≤ μ * ν := mul_nonneg hμ hν
  have hsq : (μ * ν) ^ 2 ≤ p ^ 2 := by
    have hplus : 0 ≤ p + μ * ν := add_nonneg (hq.trans hp) hq
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hplus]
  calc
    w ^ 2 * c ≤ (a*h)*c := mul_le_mul_of_nonneg_right hwh hc
    _ ≤ (2*μ^2*h)*c := by
      apply mul_le_mul_of_nonneg_right _ hc
      exact mul_le_mul_of_nonneg_right ha hh
    _ ≤ (2*μ^2*h)*ν^2 := by
      exact mul_le_mul_of_nonneg_left hcv (by positivity)
    _ = (2*(μ*ν)^2)*h := by ring
    _ ≤ (2*p^2)*h := by
      apply mul_le_mul_of_nonneg_right _ hh
      linarith only [hsq]
    _ ≤ (2*p^2)*(2*v) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

theorem harmonic_three {a b c v : ℝ}
    (hv : 0 ≤ v) (ha : 3*v < a) (hb : 3*v < b) (hc : 3*v < c) :
    v * (a*b + a*c + b*c) < a*b*c := by
  have ha' : 0 < a := (by linarith only [hv] : 0 ≤ 3*v).trans_lt ha
  have hb' : 0 < b := (by linarith only [hv] : 0 ≤ 3*v).trans_lt hb
  have hc' : 0 < c := (by linarith only [hv] : 0 ≤ 3*v).trans_lt hc
  have h1 := mul_lt_mul_of_pos_right ha (mul_pos hb' hc')
  have h2 := mul_lt_mul_of_pos_right hb (mul_pos ha' hc')
  have h3 := mul_lt_mul_of_pos_right hc (mul_pos ha' hb')
  nlinarith only [h1,h2,h3]

theorem heavy_first {w μ ν c : ℝ}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hw : w ≤ μ^2) (hc : ν^2 ≤ 2*c)
    (h : 18*c < w) : 3*ν < μ := by
  by_contra! h'
  have hs := mul_nonneg (sub_nonneg.mpr h') (by positivity : 0 ≤ 3*ν+μ)
  nlinarith only [hs,hw,hc,h]

theorem literal_M9_not_actual :
    ((19:ℚ)*6/(20*116))*((19:ℚ)*13/(20*116)) > ((1:ℚ)/(20*3024))^2 := by
  norm_num

theorem sparse_S9_reverse_failure :
    ((1:ℚ)/(20*3024)+(19:ℚ)*4/(20*92))^2 > 288*((1:ℚ)/(20*3024))^2 := by
  norm_num

#print axioms observable_competition
#print axioms reverse_moment
#print axioms harmonic_three
#print axioms heavy_first
#print axioms literal_M9_not_actual
#print axioms sparse_S9_reverse_failure
end BalanceNineMarked
