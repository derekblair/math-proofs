import MathProofs.DyadicRank.MomentWidthTable

/-! A polynomial allowance for the final mixed-radix sweep.
Use the digit bound for the tape cursor even when no prime is used. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct

def accumulator (h w j m : ℕ) := residue h w j * trials h w m + 1

theorem wide_digits (n M m : ℕ) :
    WordSieve.wide n M m ≤ accumulator (bits n) (bits M) (bits m) m :=
  Nat.succ_le_succ (Nat.mul_le_mul (residue_digits n M m) (rounds_bound n M m))

theorem radix_mono {b k B K : ℕ} (hb : b ≤ B) (hk : k ≤ K) :
    Radix.fee b k ≤ Radix.fee B K := by
  unfold Radix.fee Radix.digitCost WordSieve.addCost Bits.productCost
  gcongr

def tapeFee (b t d : ℕ) := 3*(t*b)+4*(t*d)+7*t+d+2

def recovery (h w j m : ℕ) :=
  let b := residue h w j
  let t := trials h w m
  let k := accumulator h w j m
  t*Radix.fee b k + k + tapeFee b t (4+h+w+j)

theorem tape_bound (n M m : ℕ) :
    Radix.PrimeTape.fee (WordSieve.bits n M m) (WordSieve.rounds n M m) ≤
      tapeFee (residue (bits n) (bits M) (bits m)) (trials (bits n) (bits M) m)
        (4+bits n+bits M+bits m) := by
  have h := rounds_bound n M m
  have hd : Cache.Slots.Deferred.cursorWidth (WordSieve.rounds n M m) ≤
      4+bits n+bits M+bits m := rounds_digits n M m
  have hb := residue_digits n M m
  rw [Radix.PrimeTape.fee_eq,tapeFee]
  gcongr

theorem final_bound (n M m : ℕ) :
    finalFee n M m ≤ recovery (bits n) (bits M) (bits m) m := by
  have hk := wide_digits n M m
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (rounds_bound n M m)
    (radix_mono (residue_digits n M m) hk)) hk) (tape_bound n M m)

end DyadicRank.MomentWidth
