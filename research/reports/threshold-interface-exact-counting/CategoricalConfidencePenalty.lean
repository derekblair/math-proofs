import Init
namespace MathProofs.Research.Confidence
theorem signed_disagreement (u r : Int)
    (h : (0 ≤ r ∧ u < 0) ∨ (r < 0 ∧ 0 ≤ u)) : u*r ≤ 0 := by
  cases h with
  | inl h =>
    have q := Int.mul_le_mul_of_nonneg_left (show u ≤ 0 by omega) h.1
    simpa [Int.mul_comm] using q
  | inr h =>
    have q := Int.mul_le_mul_of_nonneg_left (show r ≤ 0 by omega) h.2
    simpa using q

theorem unit_penalty (z : Int) (hz : z ≤ 0) : 1 ≤ (1-z)*(1-z) := by
  have h : 1 ≤ 1-z := by omega
  have q := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 1-z by omega)
  simp at q
  omega

theorem integer_confidence (u r : Int)
    (h : (0 ≤ r ∧ u < 0) ∨ (r < 0 ∧ 0 ≤ u)) :
    1 ≤ (1-u*r)*(1-u*r) :=
  unit_penalty (u*r) (signed_disagreement u r h)

#print axioms integer_confidence
end MathProofs.Research.Confidence
