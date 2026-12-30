import MathProofs.DyadicRank.MomentFastRows

/-! Row charges for the non-leaf parts of the injection recurrence.
An empty host still pays for the scalar operations. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Bits
open WordSieve (addCost)

theorem price_rows (b n p : ℕ) :
    WordSieve.price b n p ≤ (n+1)*WordSieve.price b 1 p := by
  induction p with
  | zero => simp [WordSieve.price]
  | succ p ih =>
    simp only [WordSieve.price]
    have hm := Nat.mul_le_mul_right (productCost b) (Nat.le_succ n)
    have ha := Nat.le_mul_of_pos_left (addCost b) (Nat.succ_pos n)
    have hs := Nat.le_mul_of_pos_left (productCost b + addCost b) (Nat.succ_pos n)
    refine (Nat.add_le_add (Nat.add_le_add ih (Nat.mul_le_mul_left p
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left p hm) ih) ha))) hs).trans_eq ?_
    rw [Nat.succ_eq_add_one]
    ring

theorem overhead_rows (n p : ℕ) :
    Sieve.overheadCost n p ≤ (n+1)*Sieve.overheadCost 1 p := by
  induction p with
  | zero => simp [Sieve.overheadCost]
  | succ p ih =>
    simp only [Sieve.overheadCost]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (p+1) ih)
      (Nat.mul_le_mul_left (p*p) (Nat.le_succ n)))
      (Nat.le_mul_of_pos_left (p+1) (Nat.succ_pos n))).trans_eq ?_
    rw [Nat.succ_eq_add_one]
    ring

theorem input_rows (n b M m : ℕ) :
    (2+m)*WordSieve.rowColumns n b M ≤ (n+1)*((2+m)*WordSieve.rowColumns 1 b M) := by
  refine (Nat.mul_le_mul_left (2+m)
    (Nat.mul_le_mul_right (4*(b+1)*Nat.clog 2 (M+1)) (Nat.le_succ n))).trans_eq ?_
  dsimp only [WordSieve.rowColumns,WordSieve.inputPrice]
  rw [Nat.succ_eq_add_one]
  ring

theorem columns_rows (b n M p : ℕ) :
    WordSieve.columns b n M p ≤ (n+1)*WordSieve.columns b 1 M p := by
  dsimp only [WordSieve.columns]
  rw [mul_add (n+1)]
  exact Nat.add_le_add (input_rows n b M p) (price_rows b n p)

end DyadicRank.MomentGrid
