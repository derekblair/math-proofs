import MathProofs.DyadicRank.StoredUniformTrace
import Mathlib.Tactic.Ring

/-! Word accesses of the reverse sweep of Section 581. Newest record
first. Each record reads its own adjoint, the four words before its
value and both parent adjoints; it then writes both parents once, even
when they coincide. A product also reads both parent values. The seed
writes once. -/
namespace DyadicRank.StoredBit
open DyadicRank.StoredUniform (Record)

/-- One for a product record, zero for a linear record. -/
def weight {K : Type} : Option K → ℕ
  | none => 1
  | some _ => 0

/-- Accesses of one record: nine, plus two parent values for a product. -/
def access {K : Type} : Option K → ℕ
  | none => 11
  | some _ => 9

theorem access_eq {K : Type} (o : Option K) : access o = 9 + 2 * weight o := by
  cases o <;> rfl

def products {K : Type} : List (Record K) → ℕ
  | [] => 0
  | r :: rs => weight r.coeff + products rs

def reverseAccesses {K : Type} : List (Record K) → ℕ
  | [] => 1
  | r :: rs => access r.coeff + reverseAccesses rs

theorem reverseAccesses_eq {K : Type} (rs : List (Record K)) :
    reverseAccesses rs = 1 + 9 * rs.length + 2 * products rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [reverseAccesses, access_eq, ih, List.length_cons, products]
    ring

/-- Own adjoint, four preceding words, two read-modify-writes, then the
parent values of a product. -/
theorem record_accesses {K : Type} (o : Option K) : access o = 1 + 4 + 4 + 2 * weight o := by
  cases o <;> rfl

end DyadicRank.StoredBit
