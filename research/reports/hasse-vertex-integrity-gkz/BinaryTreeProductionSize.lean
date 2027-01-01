import Mathlib

namespace BinaryTreeProductionSize

/-- A nonempty CNF derivation has one rule at each leaf and branching vertex. -/
inductive Shape
  | terminal
  | branch (left right : Shape)

def leaves : Shape → ℕ
  | .terminal => 1
  | .branch l r => leaves l + leaves r

def productions : Shape → ℕ
  | .terminal => 1
  | .branch l r => productions l + productions r + 1

theorem productions_succ (t : Shape) : productions t + 1 = 2 * leaves t := by
  induction t with
  | terminal => rfl
  | branch l r il ir =>
    simp only [productions, leaves]
    omega

theorem productions_eq (t : Shape) : productions t = 2 * leaves t - 1 := by
  have h := productions_succ t
  omega

/-- Clearing Laurent exponents by t ↦ u times the product of all y's
selects the zero y-exponents on the corresponding diagonal. -/
theorem diagonal_shift {ι : Type*} (N : ℕ) (e : ι → ℤ) :
    (∀ i, e i + (N : ℤ) = N) ↔ ∀ i, e i = 0 := by
  constructor <;> intro h i <;> have := h i <;> omega

#print axioms productions_succ
#print axioms productions_eq
#print axioms diagonal_shift
end BinaryTreeProductionSize
