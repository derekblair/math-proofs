import Mathlib

namespace AuxiliaryLift

/-- A bounded correction produces a small representative. -/
theorem bounded {w p t q : ℕ} (hw : w < p) (ht : t < q) :
    w + p * t < p * q := by
  have hs : t + 1 ≤ q := ht
  calc
    w + p * t < p + p * t := Nat.add_lt_add_right hw _
    _ = p * (t + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ p * q := Nat.mul_le_mul_left p hs

/-- The lift preserves the requested residue, regardless of the auxiliary prime. -/
theorem target {w p t : ℕ} (hw : w < p) : (w + p * t) % p = w := by
  simp [Nat.mod_eq_of_lt hw]

#print axioms bounded
#print axioms target
end AuxiliaryLift
