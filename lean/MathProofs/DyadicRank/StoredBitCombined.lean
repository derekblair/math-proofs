import MathProofs.DyadicRank.StoredBitServe
import MathProofs.DyadicRank.StoredBitStreamPrice
import MathProofs.DyadicRank.StoredBitPinPrice

/-! The packed program and the pin loop use the same trace at each
prime. The size and group bounds do not certify its graph semantics. -/
noncomputable section
namespace DyadicRank.StoredBit.Shape
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable (s : Shape) (f : Plan) (b : Bank)

def combined (n : ℕ) (groups : ℕ → List ℕ → Groups) :=
  s.budget (fun q => Stream.price (s.program f q).code)
    (fun q a => s.grouped (groups q a)) + s.pinCharge n (s.pairs f b)

theorem combined_bits (groups : ℕ → List ℕ → Groups) {Q r n : ℕ}
    (hp : 1 ≤ s.p) (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q)
    (hr : r * s.e ≤ Q) (hs : r ^ 2 * s.n ≤ Q) (hi : n ≤ (s.p + 2) * s.n)
    (hc : ∀ q ∈ s.screened, s.need f q ≤ words s.n s.e + s.ledger Q)
    (hf : ∀ q ∈ s.screened, ∀ a : List ℕ, a.length = s.p → restricted a →
      s.boundedGroups r (groups q a)) :
    s.combined f b n groups * s.tariff ≤
      ((factor s.p (5 * ledgerFactor s.p) 9 + pinFactor s.p) *
        (600 * (16 * heapFactor s.p) ^ 7)) * Q * s.logSize ^ (s.p + 10) := by
  have h₁ := s.stream_budget (fun q => (s.program f q).code) groups hp hn he hr hs
    (fun q hq => (Stream.total_cost ..).trans_le (hc q hq)) hf
  have h₂ := s.pinCharge_le (s.pairs f b) hp hi hn
  exact total_le ((Nat.add_le_add h₁ h₂).trans_eq (by ring)) s.tariff_le

end DyadicRank.StoredBit.Shape
