import MathProofs.DyadicRank.MomentLocalRank

/-! Collect the logical charge into a constant, a charge per raw
entry, one per vertex and one per instruction of the length bound. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Batch (bits)
open MomentKey (unitCost eventCost)
open MomentLevel (rawPrice addressFee rate packPrice)

def fixedFee (h d u p : ℕ) :=
  21*unitCost h + MomentSingle.price 0 0 h d u p

def siteFee (h d u p : ℕ) :=
  (22+10*h)*unitCost h +
    h*(addressFee 1 h * Cache.Slots.transfer h h + rate h + packPrice 1 0 h) +
    MomentSingle.vertexPrice h d u p

def nodeFee (h d u p : ℕ) :=
  (h+1)*eventCost h (2+p) + MomentEmit.rate h d u p + MomentSingle.gatePrice h d u p

set_option maxHeartbeats 1000000 in
theorem key_eq (n e h g u p : ℕ) :
    let d := h+1+bits g
    MomentKey.price n e h g u p = fixedFee h d u p + e*rawPrice h +
      n*siteFee h d u p + (n+1)*g*nodeFee h d u p := by
  rw [MomentKey.price,MomentEmit.price_eq]
  dsimp only [MomentKey.extra,MomentKey.setupCost,MomentKey.planLimit,MomentLevel.price,
    MomentLevel.vertexPrice,MomentShore.rowsPrice,fixedFee,siteFee,nodeFee]
  ring

def keyRate (h d u p : ℕ) :=
  fixedFee h d u p + rawPrice h + siteFee h d u p + nodeFee h d u p

theorem key_le {n e g z : ℕ} (hn : n+1 ≤ z) (he : e ≤ z) (hg : (n+1)*g ≤ z)
    (h u p : ℕ) :
    MomentKey.price n e h g u p ≤ z*keyRate h (h+1+bits g) u p := by
  rw [key_eq,keyRate,Nat.mul_add z,Nat.mul_add z,Nat.mul_add z]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_right _ he))
    (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans hn))) (Nat.mul_le_mul_right _ hg)

end DyadicRank.MomentLocal
