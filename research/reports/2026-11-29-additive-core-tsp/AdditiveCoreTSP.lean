import Mathlib

namespace AdditiveCoreTSP

theorem diagonalBound {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (nonneg : ∀ i, 0 ≤ f i) : (∑ i ∈ s, (f i)^2) ≤ (∑ i ∈ s, f i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg (fun j _ => nonneg j)
    have hcross := mul_nonneg (nonneg i) hsum
    simp only [Finset.sum_insert hi]
    nlinarith only [ih, hcross]

theorem weightFactors (t : ℚ) (ht : t ≠ 0) :
    (4*t^2)*(1+1/(2*t))^2 = (2*t+1)^2 := by
  field_simp
  ring

theorem exactBaseAtNinetyPercent :
    (169:ℚ) * (10/9:ℚ)^9 < (46/25:ℚ)^10 := by norm_num

theorem explicitModerateCoreBase :
    (49:ℚ)^2 * (13/9:ℚ)^5 < (99/25:ℚ)^7 := by norm_num

#print axioms diagonalBound
#print axioms weightFactors
#print axioms exactBaseAtNinetyPercent
#print axioms explicitModerateCoreBase
end AdditiveCoreTSP
