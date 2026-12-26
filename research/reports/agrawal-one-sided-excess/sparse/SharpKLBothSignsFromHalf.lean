import SharpKLOutwardAll

namespace SharpKL
open Real Set

/-- Once the outward half is certified, any inward certificate at this sample
size extends to the full probability interval and both signs. -/
theorem both_signs_sharp_of_inward {n : ℕ} (hn : 0<n)
    (inward : ∀ {q a : ℝ}, 0<q → q≤1/2 → a∈Icc (0:ℝ) 1 →
      2*a*sqrt a*deriv (signedMoment n q) (1-a)≤2/exp 1)
    {p a : ℝ} (hp : p∈Icc (0:ℝ) 1) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 ∧
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a)≤2/exp 1 := by
  have upper (q : ℝ) (hq : q∈Icc (0:ℝ) 1) :
      2*a*sqrt a*deriv (signedMoment n q) (1-a)≤2/exp 1 := by
    rcases hq.1.eq_or_lt with h|hq₀
    · rw [←h,signedMoment_zero_deriv,mul_zero]
      positivity
    rcases hq.2.eq_or_lt with h|hq₁
    · rw [h,signedMoment_one_deriv,mul_zero]
      positivity
    by_cases hQ : q≤1/2
    · exact inward hq₀ hQ ha
    · have hRef : 1-q∈Icc (0:ℝ) (1/2) := by
        exact ⟨(sub_pos.mpr hq₁).le,by linarith only [le_of_not_ge hQ]⟩
      have hU := outward_sharp_all hn hRef ha
      rwa [show 1-(1-q)=q by ring] at hU
  rw [lowerSignedMoment_reflect]
  exact ⟨upper p hp,upper (1-p) ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩⟩

#print axioms both_signs_sharp_of_inward
end SharpKL
