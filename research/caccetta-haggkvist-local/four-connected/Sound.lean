import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
open scoped BigOperators
namespace TiltedGate
theorem dual_certificate_sound {r n : ℕ}
    (M : Fin r → Fin n → ℚ) (w : Fin n → ℚ) (y : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ w j) (hy : ∀ i, 0 ≤ y i)
    (hrows : ∀ i, 1 ≤ ∑ j, M i j * w j)
    (hcols : ∀ j, ∑ i, y i * M i j ≤ 1)
    (hs : 1 ≤ ∑ i, y i) : 1 ≤ ∑ j, w j := by
  calc
    1 ≤ ∑ i, y i := hs
    _ ≤ ∑ i, y i * (∑ j, M i j * w j) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrows i) (hy i)
    _ = ∑ j, (∑ i, y i * M i j) * w j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ j, w j :=
      Finset.sum_le_sum fun j _ => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcols j) (hw j)
#print axioms dual_certificate_sound
end TiltedGate
