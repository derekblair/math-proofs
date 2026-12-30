import MathProofs.DyadicRank.StoredHitBudget
import MathProofs.DyadicRank.StoredWordRun

/-! The initial d² allowance covers the two cursor walks. Reload the
matrix only at a pivot, so no dense term is paid for a missed column. -/
namespace DyadicRank.StoredBank
open StoredHit (cost cellFee imageCost unitCost)

def rate (A b : ℕ) :=
  unitCost A b + b + (cellFee A b + StoredWord.rate b + (cellFee A b + A)) + 2*A

theorem start_le (A b d : ℕ) :
    d*A+d*A+imageCost A b d ≤ d^2 * rate A b := by
  have h : d ≤ d^2 := by nlinarith
  have ht : d*A+d*A ≤ d^2*(2*A) :=
    (Nat.add_le_add (Nat.mul_le_mul_right A h) (Nat.mul_le_mul_right A h)).trans_eq (by ring)
  refine (Nat.add_le_add ht (StoredHit.image_le A b d)).trans ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by unfold rate; omega)

theorem probe_le (A b d h t : ℕ) (hh : h ≤ d) (ht : t ≤ b*d) :
    cost A b d h + t ≤ (2*d+d*h)*rate A b := by
  have hu := ht.trans_eq (Nat.mul_comm b d)
  have hv := hu.trans (Nat.mul_le_mul_right b (by omega : d ≤ 2*d+d*h))
  refine (Nat.add_le_add (StoredHit.cost_le A b d h hh) hv).trans ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by unfold rate; omega)

theorem pivot_le (A b d : ℕ) (hd : 1 ≤ d) :
    d^2*cellFee A b + StoredWord.success b d + imageCost A b d ≤ (d+2*d^2)*rate A b := by
  have h : d^2 ≤ d+2*d^2 := by omega
  have hx := Nat.mul_le_mul_right (cellFee A b) h
  have hy := (StoredHit.image_le A b d).trans (Nat.mul_le_mul_right _ h)
  refine (Nat.add_le_add (Nat.add_le_add hx (StoredWord.success_le b d hd)) hy).trans ?_
  rw [← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by unfold rate; omega)

end DyadicRank.StoredBank
