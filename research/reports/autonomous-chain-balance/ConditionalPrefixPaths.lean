import Lean

namespace ConditionalPrefixPaths

/-- Mixed-endpoint and filter size factors cancel when replacing one
minimal prefix element by a maximal one. All quantities are exact naturals. -/
theorem endpoint_factors_cancel
    (p a b c A B C : Nat)
    (h1 : p*a*C ≤ (p-1)*c*A)
    (h2 : (p-1)*c*B ≤ p*b*C)
    (hp : 0 < p) (hc : 0 < C) :
    a*B ≤ b*A := by
  have h : p*C*(a*B) ≤ p*C*(b*A) := calc
    p*C*(a*B) = (p*a*C)*B := by ac_rfl
    _ ≤ ((p-1)*c*A)*B := Nat.mul_le_mul_right B h1
    _ = ((p-1)*c*B)*A := by ac_rfl
    _ ≤ (p*b*C)*A := Nat.mul_le_mul_right A h2
    _ = p*C*(b*A) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos hp hc)

/-- Matching the common lower mass leaves exactly the same residual totals. -/
theorem residual_masses (total matched lowerLeft upperLeft : Nat)
    (hl : matched+lowerLeft=total) (hu : matched+upperLeft=total) :
    lowerLeft=upperLeft := by omega

/-- If two remaining rows have nonnegative integer masses, greedily
matching the smaller mass exhausts at least one row and conserves both. -/
theorem greedy_step (a b : Nat) :
    min a b + (a-min a b)=a ∧
    min a b + (b-min a b)=b ∧
    ((a-min a b)=0 ∨ (b-min a b)=0) := by omega

#print axioms endpoint_factors_cancel
#print axioms residual_masses
#print axioms greedy_step

end ConditionalPrefixPaths
