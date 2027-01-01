import MathProofs.DyadicRank.MomentPinBudget
import MathProofs.DyadicRank.MomentWidthBudget

/-! The joint transport subtracts the first bus from the shared
charge. Restore that bus before increasing all three parameters. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Cache.Slots.Deferred.Direct
open Radix.Joint
variable {b k t B K T : ℕ}

def sharedPrice (B K T : ℕ) :=
  T*commonFee B K + Radix.PrimeTape.Shift.units B 0 T + K + T*(2*K)

theorem net_bound (hb : b ≤ B) (hk : k ≤ K) : netFee b k ≤ commonFee B K := by
  refine (Nat.sub_le (commonFee b k) (busWidth b k)).trans ?_
  unfold commonFee seedFee Radix.Joint.productFee Bits.productCost
  gcongr

theorem common_bound (hb : b ≤ B) (hk : k ≤ K) (ht : t ≤ T) :
    pinCommon b k t ≤ sharedPrice B K T := by
  have hn := net_bound hb hk
  unfold pinCommon sharedPrice Radix.PrimeTape.Shift.units
  gcongr

theorem each_bound (hb : b ≤ B) (hk : k ≤ K) (ht : t ≤ T) :
    pinEach b k t ≤ pinEach B K T := by
  unfold pinEach valueFee busWidth WordSieve.addCost Bits.productCost
  gcongr

end DyadicRank.MomentWidth
