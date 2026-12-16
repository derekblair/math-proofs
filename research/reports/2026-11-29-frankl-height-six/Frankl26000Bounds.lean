import Mathlib

namespace Frankl26000Bounds

theorem highRegimeMargins :
    (26001 : ℚ) / ((159/5) * 26000) < 3145/100000 ∧
    (717:ℚ) * ((1/500)^2 * 826800 - 1) > (1/500)*826800 - 1 ∧
    (29/20 : ℚ)^2 - 29/20 > (716*715 : ℚ)/826800 ∧
    (249/2000 : ℚ) * (2-629/10000)/(1-629/10000) < 129/500 ∧
    (249/2000 : ℚ) + (129/500 - 249/2000) *
      ((3145/100000)^2*(29/20) + 1/500) < 12499/100000 ∧
    ((413400:ℚ)-2)/(4*(2*413400-1)) > 12499/100000 := by
  norm_num

theorem planeAndLine :
    (2:ℚ)+2*910 < (9/2000)*413400 ∧
    (826800:ℚ) < 910^2 ∧
    (69/100:ℚ)+(2/3)*(69/100)^2 >
      1+(3/2)*(9/2000)+1/413400 ∧
    (3/2:ℚ)*(69/100)>1+9/2000 ∧
    1-(1473/50000:ℚ)/((249/2000)-(1473/50000)) > 69/100 := by
  norm_num

/-- Monotonic certificate for the quadratic projected-line length bound. -/
theorem scaledLineIncrease (k gap n N : ℝ)
    (hg : 0 ≤ gap) (hn : N ≤ n) (hN : 0 < N) (hk : 1/N ≤ k) :
    N*(k*gap+k^2)+1/N ≤ n*(k*gap+k^2)+1/n := by
  have hnpos : 0 < n := lt_of_lt_of_le hN hn
  have hkpos : 0 ≤ k := le_trans (by positivity) hk
  have hkb : 1/N^2 ≤ k^2 := by
    rw [← one_div_pow]
    nlinarith only [hk, hkpos, show (0:ℝ) ≤ 1/N by positivity]
  have hunit : 1/(n*N) ≤ 1/N^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hn (le_of_lt hN)]
  have hprod : 0 ≤ (n-N) * (k*gap+k^2-1/(n*N)) := by
    exact mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (le_trans hunit
      (le_trans hkb (by linarith [mul_nonneg hkpos hg]))))
  have hinv : 1/n - 1/N = -(n-N)/(n*N) := by
    field_simp
    ring
  have eqn : (n-N) * (k*gap+k^2-1/(n*N)) =
      (n*(k*gap+k^2)+1/n) - (N*(k*gap+k^2)+1/N) := by
    calc
      _ = (n*(k*gap+k^2)-N*(k*gap+k^2)) + (-(n-N)/(n*N)) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [← hinv]; ring
  rw [eqn] at hprod
  exact sub_nonneg.mp hprod

#print axioms highRegimeMargins
#print axioms planeAndLine
#print axioms scaledLineIncrease
end Frankl26000Bounds
