import MathProofs.DyadicRank.StoredSinkReplay

/-! The fixed-width write allowance covers the returned cursor,
including the stop. Only instructions incur label computations. -/
noncomputable section
namespace DyadicRank.StoredSink
open Batch (bits)
open Cache.Slots (transfer)
open StoredNumber (Reg labelFee)
open StoredJet (Program)
open StoredRam (registers address)
open StoredSource (capacity writeFee unitFee width)
open StoredBatch.Packed (access port)
open MomentPacked.Cursor (columns setup)
variable {n p L k : ℕ}

def price (n p L : ℕ) := StoredPhysical.save n p L

def fee (L : ℕ) (P : Program n p) :=
  let A := bits (capacity n p L)
  let w := width (StoredNumber.width n p P.k)
  (P.code.length+1)*writeFee A (L+1) w + labels P.code * labelFee n p P.k

theorem width_le (n p : ℕ) (hk : k+1 ≤ L) :
    StoredNumber.width n p k ≤ address n p L := by
  have hc : Fintype.card (Reg n p k) ≤ registers n p L := by
    rw [StoredNumber.card,registers]
    exact Nat.add_le_add_left hk _
  exact Nat.clog_mono_right 2 hc

theorem fits (n p : ℕ) (hk : k+1 ≤ L) :
    0+(L+1)*width (StoredNumber.width n p k) ≤ capacity n p L := by
  have ha := width_le n p hk
  simp only [capacity,width,Nat.zero_add]
  gcongr

theorem fee_le (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    fee L P ≤ price n p L := by
  have ha := width_le n p hk
  refine Nat.add_le_add ?_ ?_
  · dsimp only [StoredOnce.first,writeFee,unitFee,access,port,columns,setup,width,transfer]
    gcongr
  · unfold StoredPhysical.writing
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul ((labels_le P.code).trans (Nat.mul_le_mul_right _ hl))
      (StoredPhysical.rates n p hk).1

end DyadicRank.StoredSink
