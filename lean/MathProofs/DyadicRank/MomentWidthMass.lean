import MathProofs.DyadicRank.MomentWidthTable

/-! The division rate uses the logarithm of the operand allowance.
Take its logarithm separately to retain a linear bound in digit lengths. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_le)
open Cache.Slots.Deferred.Direct

def table (h w j m : ℕ) := 8*(trials h w m+h*(2*h)+1)*(indexCap h w j+1)

def mass (h w j m : ℕ) := h*(2*h)+1+2*((table h w j m+1)*residue h w j+1)

theorem table_bound (n M m : ℕ) :
    tableRow n (loss n) (WordSieve.rounds n M m) ≤ table (bits n) (bits M) (bits m) m := by
  have hl : loss n ≤ bits n*(2*bits n) := Nat.mul_le_mul (height_digits n) (perRow_digits n)
  have hi := index_digits n M m
  have ht := rounds_bound n M m
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.succ_le_succ (Nat.add_le_add ht hl)))
    (Nat.succ_le_succ hi)

theorem mass_bound (n M m : ℕ) :
    massRow n (loss n) (WordSieve.rounds n M m) ≤ mass (bits n) (bits M) (bits m) m := by
  have hl : loss n ≤ bits n*(2*bits n) := Nat.mul_le_mul (height_digits n) (perRow_digits n)
  have ht := table_bound n M m
  have hb := table_digits n M m
  exact Nat.add_le_add (Nat.succ_le_succ hl) (Nat.mul_le_mul_left 2
    (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ ht) hb)))

theorem row_digits (n M m : ℕ) :
    bits (tableRow n (loss n) (WordSieve.rounds n M m)) ≤
      residue (bits n) (bits M) (bits m) := by
  have ht := sum_digits (rounds_digits n M m) (loss_digits n)
  have hp := mul_digits (show bits 8 ≤ 4 from bits_le (by decide))
    (sum_digits ht (show bits 1 ≤ 1 from bits_le (by decide)))
  have hu := value_digits (Nat.succ_le_succ (index_digits n M m))
  refine (mul_digits hp hu).trans ?_
  unfold residue indexCap
  omega

theorem mass_digits (n M m : ℕ) :
    bits (massRow n (loss n) (WordSieve.rounds n M m)) ≤
      3*bits n+5+2*residue (bits n) (bits M) (bits m) := by
  have h₁ : bits 1 ≤ 1 := bits_le (by decide)
  have hp := mul_digits (sum_digits (row_digits n M m) h₁) (value_digits (table_digits n M m))
  have hu := mul_digits (show bits 2 ≤ 2 from bits_le (by decide)) (sum_digits hp h₁)
  exact (sum_digits (sum_digits (loss_digits n) h₁) hu).trans (by omega)

end DyadicRank.MomentWidth
