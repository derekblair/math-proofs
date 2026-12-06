import SharpKLOutward10to12
import SharpKLOutward13to16
import SharpKLOutward17to19
import SharpKLOutward20to22
import SharpKLOutward23to25
import SharpKLOutward26to28
import SharpKLOutward29to30
import SharpKLOutward31to32

namespace SharpKL
open Real
theorem both_signs_up_to_32 {n : ℕ} (hn : 0<n) (hn32 : n≤32) {p a : ℝ}
    (hp : 0≤p) (hp' : p≤1) (ha : 0≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 ∧
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a) ≤ 2/exp 1 := by
  by_cases hn12 : n≤12
  · exact both_signs_up_to_twelve hn hn12 hp hp' ha ha'
  have hn10 : 10≤n := by omega
  have upper (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1) :
      2*a*sqrt a*deriv (signedMoment n q) (1-a) ≤ 2/exp 1 := by
    rcases hq0.eq_or_lt with he|hq
    · subst q
      rw [signedMoment_zero_deriv,mul_zero]
      positivity
    rcases hq1.eq_or_lt with he|hq1'
    · subst q
      rw [signedMoment_one_deriv,mul_zero]
      positivity
    rcases le_total q (1/2:ℝ) with h|h
    · exact derivative_inward_up_to_32 hn (by omega) hq h ha ha'
    by_cases ht : a≤1/(16*(n:ℝ))
    · exact small_tilt_all_orders hn hq hq1' ha ht
    by_cases hQ : (n:ℝ)*(1-q)≤11/8
    · exact two_count_close_strip_sharp hn10 hq hq1' ha ha' hQ
    have hQ' := le_of_not_ge hQ
    have hT' := le_of_not_ge ht
    interval_cases n
    · exact outward_rectangle_13 h hQ' hT' ha'
    · exact outward_rectangle_14 h hQ' hT' ha'
    · exact outward_rectangle_15 h hQ' hT' ha'
    · exact outward_rectangle_16 h hQ' hT' ha'
    · exact outward_rectangle_17 h hQ' hT' ha'
    · exact outward_rectangle_18 h hQ' hT' ha'
    · exact outward_rectangle_19 h hQ' hT' ha'
    · exact outward_rectangle_20 h hQ' hT' ha'
    · exact outward_rectangle_21 h hQ' hT' ha'
    · exact outward_rectangle_22 h hQ' hT' ha'
    · exact outward_rectangle_23 h hQ' hT' ha'
    · exact outward_rectangle_24 h hQ' hT' ha'
    · exact outward_rectangle_25 h hQ' hT' ha'
    · exact outward_rectangle_26 h hQ' hT' ha'
    · exact outward_rectangle_27 h hQ' hT' ha'
    · exact outward_rectangle_28 h hQ' hT' ha'
    · exact outward_rectangle_29 h hQ' hT' ha'
    · exact outward_rectangle_30 h hQ' hT' ha'
    · exact outward_rectangle_31 h hQ' hT' ha'
    · exact outward_rectangle_32 h hQ' hT' ha'
  rw [lowerSignedMoment_reflect]
  exact ⟨upper p hp hp',upper (1-p) (by linarith only [hp']) (by linarith only [hp])⟩

#print axioms both_signs_up_to_32
end SharpKL
