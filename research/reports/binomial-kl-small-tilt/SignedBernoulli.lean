import Mathlib

namespace BinomialAngularKL

private def posSq (x : ℝ) : ℝ := (max x 0)^2

private theorem posSq_pair (x : ℝ) : posSq x + posSq (-x) = x^2 := by
  by_cases hx : 0 ≤ x
  · simp [posSq, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · have hh := le_of_lt (lt_of_not_ge hx)
    simp [posSq, max_eq_right hh, max_eq_left (neg_nonneg.mpr hh)]

private def signedShift (p t : ℝ) : ℝ :=
  p*posSq (1-p-t)+(1-p)*posSq (-p-t) -
  (p*posSq (-(1-p)-t)+(1-p)*posSq (p-t))

private theorem signedShift_neg (p t : ℝ) : signedShift p (-t) = signedShift p t := by
  have A := posSq_pair (1-p+t)
  have B := posSq_pair (-p+t)
  have C := posSq_pair (-(1-p)+t)
  have D := posSq_pair (p+t)
  rw [show -(1-p+t)= -(1-p)-t by ring] at A
  rw [show -(-p+t)=p-t by ring] at B
  rw [show -(-(1-p)+t)=1-p-t by ring] at C
  rw [show -(p+t)=-p-t by ring] at D
  have A' : posSq (1-p+t) = (1-p+t)^2 - posSq (-(1-p)-t) := by linarith
  have B' : posSq (-p+t) = (-p+t)^2 - posSq (p-t) := by linarith
  have C' : posSq (-(1-p)+t) = (-(1-p)+t)^2 - posSq (1-p-t) := by linarith
  have D' : posSq (p+t) = (p+t)^2 - posSq (-p-t) := by linarith
  simp only [signedShift, sub_neg_eq_add]
  rw [A',B',C',D']
  ring

private theorem signedShift_nonneg_nonneg_t {p t : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1/2)
    (ht : 0 ≤ t) : 0 ≤ signedShift p t := by
  unfold signedShift
  have hq : 0 ≤ 1-p := by linarith
  have hA : -p-t ≤ 0 := by linarith
  have hB : -(1-p)-t ≤ 0 := by linarith
  simp only [posSq, max_eq_right hA, max_eq_right hB, zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero, add_zero, zero_add]
  by_cases htP : p ≤ t
  · simp only [max_eq_right (sub_nonpos.mpr htP), zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero, sub_zero]
    exact mul_nonneg hp (sq_nonneg _)
  · have htP' : t ≤ p := le_of_lt (lt_of_not_ge htP)
    have hqP : p ≤ 1-p := by linarith
    simp only [max_eq_left (sub_nonneg.mpr htP'),
      max_eq_left (sub_nonneg.mpr (htP'.trans hqP))]
    have h₁ : t^2 ≤ p^2 := pow_le_pow_left₀ ht htP' _
    have h₂ : p^2 ≤ p*(1-p) := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hqP hp
    have H := mul_nonneg (show 0 ≤ 1-2*p by linarith) (sub_nonneg.mpr (h₁.trans h₂))
    convert H using 1
    ring

/-- Shifted positive-square order comparing a centered Bernoulli to its reflection. -/
theorem shifted_bern_posSq_reflection (p t : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1/2) :
    p*(max (-(1-p)-t) 0)^2 + (1-p)*(max (p-t) 0)^2 ≤
      p*(max (1-p-t) 0)^2 + (1-p)*(max (-p-t) 0)^2 := by
  apply sub_nonneg.mp
  change 0 ≤ signedShift p t
  by_cases ht : 0 ≤ t
  · exact signedShift_nonneg_nonneg_t hp hp₁ ht
  · rw [← signedShift_neg p t]
    exact signedShift_nonneg_nonneg_t hp hp₁ (by linarith)

#print axioms shifted_bern_posSq_reflection
end BinomialAngularKL
