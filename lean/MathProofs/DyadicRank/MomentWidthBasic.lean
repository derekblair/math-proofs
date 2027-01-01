import MathProofs.DyadicRank.MomentFastBudget

/-! Count binary digits by composing estimates for the operands.
The convention at zero allows empty tables and zero-length inputs. -/
namespace DyadicRank.MomentWidth
open Batch (bits bits_le)
variable {x y a b : ℕ}

theorem sum_digits (hx : bits x ≤ a) (hy : bits y ≤ b) : bits (x+y) ≤ a+b := by
  have hx' : x+1 ≤ 2^a := (Batch.lt_two_pow x).trans_le (Nat.pow_le_pow_right (by decide) hx)
  have hy' : y+1 ≤ 2^b := (Batch.lt_two_pow y).trans_le (Nat.pow_le_pow_right (by decide) hy)
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact (show x+y+1 ≤ (x+1)*(y+1) by nlinarith).trans (Nat.mul_le_mul hx' hy')

theorem mul_digits (hx : bits x ≤ a) (hy : bits y ≤ b) : bits (x*y) ≤ a+b :=
  (Batch.bits_mul x y).trans (Nat.add_le_add hx hy)

theorem clog_digits (x : ℕ) : Nat.clog 2 x ≤ bits x :=
  Nat.clog_mono_right 2 (Nat.le_succ x)

theorem value_digits (h : x ≤ a) : bits x ≤ a :=
  (bits_le (Nat.lt_two_pow_self (n := x))).trans h

theorem succ_digits (x : ℕ) : bits (x+1) ≤ bits x+1 :=
  sum_digits (le_refl (bits x)) (bits_le (by decide))

theorem search_digits (x : ℕ) : bits (searchLimit x) ≤ 2*bits x+6 := by
  have h := mul_digits (mul_digits (show bits 8 ≤ 4 from bits_le (by decide))
    (succ_digits x)) (value_digits (le_refl (bits x+1)))
  exact h.trans (by omega)

theorem mark_digits (x : ℕ) : PrimeTable.width x ≤ bits x+3 :=
  (mul_digits (show bits 2 ≤ 2 from bits_le (by decide)) (succ_digits x)).trans (by omega)

end DyadicRank.MomentWidth
