import MathProofs.DyadicRank.MomentWidthOdd
import MathProofs.DyadicRank.MomentWidthVote

/-! Bit-length prices for board determinants and ballots. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct Cache.Slots Sparse

def board (h s : ℕ) :=
  let b := oddBits h s
  PanelDet.trialRate b (h+1) s + 92*(h+1)*Bits.perCube b (h+1) + oddPrice h s

theorem board_bound (n r : ℕ) :
    Bits.boardRate (Fin n) r ≤ board (bits n) (bits r) := by
  have hb : Bits.panelWidth (limit (Fin n)^r) ≤ oddBits (bits n) (bits r) := panel_digits n r
  have hk : Nat.clog 2 (limit (Fin n)+1) ≤ bits n+1 := limit_digits n
  have hl := limit_log n
  have hd := clog_digits r
  dsimp only [Bits.boardRate,board]
  refine Nat.add_le_add ?_ (odd_bound n r)
  dsimp only [PanelDet.trialRate,Rank48.setupCost,Bits.perCube,Bits.cellCost,SevenWords.price,
    Bits.productCost]
  gcongr

theorem empty_bound (n : ℕ) : Bits.boardBudget (Fin n) 0 ≤ 4*board (bits n) 0 := by
  have h := Bits.boardBudget_le (Fin n) 0
  have hc : (48 : ℕ)^(Nat.clog 2 0 / 2) = 1 := by decide
  have hb : bits 0 = 0 := by decide
  have ht := board_bound n 0
  rw [hb] at ht
  rw [mul_zero,zero_add,hc,mul_one] at h
  exact h.trans (Nat.mul_le_mul_left 4 ht)

theorem divisor_bound (n r : ℕ) :
    divisorRow n r ≤ (bits n+4)*board (bits n) (bits r)*7 :=
  Nat.mul_le_mul_right 7 (Nat.mul_le_mul (Nat.add_le_add_right (limit_log n) 4)
    (board_bound n r))

theorem vote_bound (n r : ℕ) : voteRow n r ≤ vote (bits n) (bits r) := by
  have hl := (log_bound (2*r) n).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (double_digits r) _) _)
  have hk : Cache.bits (limit (Fin n)) ≤ bits n+1 := limit_digits n
  have hb := ballot_bound n r
  unfold voteRow vote Cache.Slots.keyFee
  gcongr

end DyadicRank.MomentWidth
