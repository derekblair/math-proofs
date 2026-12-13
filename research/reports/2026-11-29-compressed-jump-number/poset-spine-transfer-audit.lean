import Mathlib
namespace PosetSpineTransfer
theorem projectedPower {M : Type*} [Monoid M] (F A : M)
    (preserves : A * F * A = A * F) (k : ℕ) :
    (F*A)^(k+1) = F*A*F^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (F*A)^(k+1+1) = (F*A)*(F*A)^(k+1) := by rw [pow_succ']
      _ = F*(A*F*A)*F^k := by rw [ih]; simp only [mul_assoc]
      _ = F*A*F^(k+1) := by rw [preserves, pow_succ']; simp only [mul_assoc]
end PosetSpineTransfer
#print axioms PosetSpineTransfer.projectedPower
