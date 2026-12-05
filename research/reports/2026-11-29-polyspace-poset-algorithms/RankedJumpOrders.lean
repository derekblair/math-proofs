import Mathlib

namespace RankedJumpOrders
/-- Reversible quotient/remainder coordinates inside a product block. -/
theorem productRank (r l s : ℕ) (hs : 0 < s) (hr : r < l*s) :
    r / s < l ∧ r % s < s ∧ r = (r/s)*s + r%s := by
  refine ⟨(Nat.div_lt_iff_lt_mul hs).2 hr, Nat.mod_lt _ hs, ?_⟩
  simpa [Nat.mul_comm] using (Nat.div_add_mod r s).symm

theorem nonTagFinalOrderCount (j : ℕ) (hj : 0 < j) :
    Nat.factorial j - Nat.factorial (j-1) = (j-1) * Nat.factorial (j-1) := by
  have h : (j-1)+1=j := by omega
  have fac := Nat.factorial_succ (j-1)
  rw [h] at fac
  calc
    Nat.factorial j - Nat.factorial (j-1) =
        ((j-1)+1) * Nat.factorial (j-1) - Nat.factorial (j-1) := by rw [fac,h]
    _ = _ := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]

#print axioms productRank
#print axioms nonTagFinalOrderCount
end RankedJumpOrders
