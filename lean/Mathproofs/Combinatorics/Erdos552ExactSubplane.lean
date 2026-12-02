import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Scalar arithmetic for the exact subplane-sized deletion bound. The graph
recognition and the geometric incidence hypotheses are not formalized here. -/

namespace Mathproofs.Erdos552ExactSubplane

theorem centeredPacking (p r D dSq zSq U : ℝ)
    (hsize : r - 1 = p * (p + 1))
    (hpack : dSq - D + 2 * U = r * (r - 1))
    (hcenter : zSq = dSq - 2 * (p + 1) * D + r * (p + 1)^2) :
    zSq + 2 * U = (2 * p + 1) * (r * (p + 1) - D) := by
  have h := congrArg (fun x : ℝ => r * x) hsize
  linear_combination hcenter + hpack + h

theorem nucleus_scalar (p t : ℝ)
    (hp : 4 ≤ p) (ht : 1 ≤ t) (hto : t ≤ 2*p+1) :
    4 * (p+1+t) * (2*p+1-t) < t * (2*(p^2-t)-(2*p+1-t))^2 := by
  let B : ℝ := 2*(p^2-t)-(2*p+1-t)
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have hB : 7*p ≤ 2*B := by
    dsimp [B]
    nlinarith only [hto, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 4*p+1 by linarith)]
  have hBa : 0 ≤ 2*B-7*p := sub_nonneg.mpr hB
  have hBb : 0 ≤ 2*B+7*p := by linarith
  have hBs : 49*p^2 ≤ 4*B^2 := by
    nlinarith only [mul_nonneg hBa hBb]
  have hnum : 32*p*(p+2) < 49*p^2 := by
    nlinarith only [mul_pos hp0 (show 0 < 17*p-64 by linarith)]
  have hstrict : 8*p*(p+2) < B^2 := by nlinarith only [hBs,hnum]
  have hprod : (p+1+t)*(2*p+1-t) ≤ 2*p*(p+2)*t := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (p+1)*(2*p+1)+t by
      exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))]
  have hmul := mul_lt_mul_of_pos_left hstrict ht0
  change 4 * (p+1+t) * (2*p+1-t) < t * B^2
  nlinarith only [hprod,hmul]

theorem absent_nucleus_small_surplus (p : ℝ) (t : ℤ)
    (hp : 4 ≤ p)
    (h : (p+1)^2*(t:ℝ) ≤ (2*p+1)*(p+1+(t:ℝ))) : t ≤ 2 := by
  by_contra hbad
  have ht3 : (3:ℤ) ≤ t := by omega
  have ht3r : (3:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht3
  have hlow := mul_le_mul_of_nonneg_right ht3r (sq_nonneg p)
  have hstrict : (2*p+1)*(p+1) < 3*p^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p+1 by linarith)]
  nlinarith only [hlow,h,hstrict]

theorem absent_nucleus_scalar (p t : ℝ)
    (hp : 4 ≤ p) (ht : 1 ≤ t) (hto : t ≤ 2) :
    4*(p+1+t)*(2*p+1) < t*(2*(p^2-t)-(2*p+1))^2 := by
  let B : ℝ := 2*(p^2-t)-(2*p+1)
  have hB : 4*p ≤ B := by
    dsimp [B]
    nlinarith only [hto, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*p+2 by linarith)]
  have hB0 : 0 ≤ B := by linarith
  have hBa : 0 ≤ B-4*p := sub_nonneg.mpr hB
  have hBb : 0 ≤ B+4*p := by linarith
  have hBs : 16*p^2 ≤ B^2 := by
    nlinarith only [mul_nonneg hBa hBb]
  have hnum : 4*(p+3)*(2*p+1) < 16*p^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*p+1 by linarith)]
  have hleft := mul_le_mul_of_nonneg_right (show p+1+t ≤ p+3 by linarith)
    (show 0 ≤ 2*p+1 by linarith)
  have hright := mul_le_mul_of_nonneg_right ht (sq_nonneg B)
  change 4*(p+1+t)*(2*p+1) < t*B^2
  nlinarith only [hleft,hright,hBs,hnum]

theorem score_value (p r D a score : ℝ)
    (hr : r = p^2+p+1)
    (h : score = (D+a)/2-r)
    (hb : D+a ≤ r*(p+1)+(p+1)) :
    score ≤ (p^3+p)/2 := by
  subst r
  nlinarith only [h,hb]

#print axioms centeredPacking
#print axioms nucleus_scalar
#print axioms absent_nucleus_small_surplus
#print axioms absent_nucleus_scalar
#print axioms score_value

end Mathproofs.Erdos552ExactSubplane
