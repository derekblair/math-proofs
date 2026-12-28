import MathProofs.DyadicRank.MomentWidthArena

/-! The same width estimate works at host order for the shared
prime bank and at twice the rank for one modular ballot. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_le)
open Cache.Slots.Deferred.Direct Sparse

theorem log_bound (x n : ℕ) :
    logs x (limit (Fin n)) ≤ bits x+bits n+2 :=
  Nat.add_le_add_right (Nat.add_le_add (clog_digits x) (limit_log n)) 2

theorem ceiling_digits (x n : ℕ) :
    bits (PrimeTable.ceiling x (limit (Fin n))) ≤ 2*bits x+bits n+3 :=
  (mul_digits (succ_digits x) (value_digits (log_bound x n))).trans (by omega)

theorem bank_digits (x n : ℕ) :
    bits (searchLimit (PrimeTable.ceiling x (limit (Fin n)))) ≤ 4*bits x+2*bits n+12 :=
  (search_digits _).trans (by have := ceiling_digits x n; omega)

def padding (h : ℕ) := 8*(h+h+2+1)*(2*h+h+3+1)

def bank (h : ℕ) :=
  let b := 4*h+2*h+12
  2*(b+3)*((b+2)*padding h)+((b+4)*padding h+3)*(1+2*(b+3))

theorem padding_bound (n : ℕ) : bankPad n ≤ padding (bits n) :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.succ_le_succ (log_bound n n)))
    (Nat.succ_le_succ (ceiling_digits n n))

theorem bank_bound (n : ℕ) : bankRow n ≤ bank (bits n) := by
  have hb : bits (Cache.bankLimit n) ≤ 4*bits n+2*bits n+12 := bank_digits n n
  have hw := (mark_digits _).trans (Nat.add_le_add_right hb 3)
  have hc := (clog_digits _).trans hb
  have hp := padding_bound n
  dsimp only [bankRow,bank]
  gcongr

end DyadicRank.MomentWidth
