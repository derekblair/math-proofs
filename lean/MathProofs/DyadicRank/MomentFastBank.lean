import MathProofs.DyadicRank.MomentFastTree

/-! The shared selection bank can use a search proportional to the
host order times a function of bit lengths. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse

def bankPad (n : ℕ) :=
  let W := limit (Fin n)
  8*(logs n W+1)*(Nat.clog 2 (PrimeTable.ceiling n W+1)+1)

theorem bank_pad (n : ℕ) : bankLimit n ≤ (n+1)*bankPad n := by
  let W := limit (Fin n)
  have h : PrimeTable.ceiling n W+1 ≤ (n+1)*(logs n W+1) := by
    rw [PrimeTable.ceiling,mul_add (n+1),mul_one]
    omega
  let b := Nat.clog 2 (PrimeTable.ceiling n W+1)+1
  refine (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 8 h)).trans_eq ?_
  dsimp only [bankPad,W,b]
  ring

def bankRow (n : ℕ) :=
  let L := bankLimit n
  2*PrimeTable.width L*((Nat.clog 2 L+2)*bankPad n) +
    ((Nat.clog 2 L+4)*bankPad n+3)*(1+2*PrimeTable.width L)

theorem bank_rows (n : ℕ) : bankBudget n ≤ (n+1)*bankRow n := by
  let L := bankLimit n
  have hs := Nat.mul_le_mul_left (2*PrimeTable.width L)
    (Nat.mul_le_mul_left (Nat.clog 2 L+2) (bank_pad n))
  have hm := Nat.mul_le_mul_right (1+2*PrimeTable.width L)
    (Nat.add_le_add (Nat.mul_le_mul_left (Nat.clog 2 L+4) (bank_pad n))
      (Nat.le_mul_of_pos_left 3 (Nat.succ_pos n)))
  refine (Nat.add_le_add hs hm).trans_eq ?_
  dsimp only [bankRow,L]
  rw [Nat.succ_eq_add_one]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
