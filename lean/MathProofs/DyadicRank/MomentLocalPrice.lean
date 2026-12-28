import MathProofs.DyadicRank.MomentLocalTapes

/-! Replace the bit length of the row coefficient by input digit
lengths only. The factor outside the rate has the desired rank power. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Batch (bits)
open Tape.Ram (initRate deliveredRate_eq boundary framePort frameBits)
open MomentSingle (registerDigits)
variable {d D r p : ℕ}

set_option maxHeartbeats 1200000 in
theorem combined_mono (h u p : ℕ) (hd : d ≤ D) :
    combined h d u p ≤ combined h D u p := by
  simp only [combined,keyRate,fixedFee,siteFee,nodeFee,MomentSingle.price,
    MomentSingle.vertexPrice,MomentSingle.gatePrice,MomentSingle.opening,MomentSingle.setup,
    MomentSingle.coordinateFee,MomentSingle.body,MomentEmit.rate,MomentEmit.traffic,
    MomentEmit.record,tapeRate,workRate,registerDigits,initRate,deliveredRate_eq,boundary,
    framePort,frameBits,Cache.Slots.transfer]
  gcongr

def rankRate (h i j u p : ℕ) :=
  4*stretch h p * combined h (h+1+digits h i j p) u p

theorem rank_price (n e u : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    MomentWire.price n e (bits n) (factor n e r p) u p ≤
      quota n e r p * rankRate (bits n) (bits e) (bits r) u p := by
  obtain ⟨hn,he⟩ := quota_base n e hr hp
  have hz : quota n e r p ≤ quota n e r p*(4*stretch (bits n) p) :=
    Nat.le_mul_of_pos_right _ (by unfold stretch growth MomentTrace.scale; positivity)
  refine (linear (hn.trans hz) (he.trans hz) (factor_limit n e hr hp) (bits n) u p).trans ?_
  exact (Nat.mul_le_mul_left _ (combined_mono _ _ _
    (Nat.add_le_add_left (factor_digits n e p hr) (bits n+1)))).trans_eq (Nat.mul_assoc _ _ _)

end DyadicRank.MomentLocal
