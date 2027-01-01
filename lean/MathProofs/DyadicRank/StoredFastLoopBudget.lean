import MathProofs.DyadicRank.StoredFastLoopCost
import MathProofs.DyadicRank.StoredBitCombined

/-! Replace the abstract batch grid by the generated transfer allowance
inside the packed program and pin account. The stream cursor remains
an independent hypothesis. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Shape

variable (s : Shape) (f : Shape.Plan) (b : Bank) (N : Rows) (choose : ℕ → List ℕ → Pick)

def priced (n : ℕ) :=
  s.budget (fun q => Stream.price (s.program f q).code)
    (fun q a => fee s (generate s.n N (choose q a))) + s.pinCharge n (s.pairs f b)

theorem priced_bits {Q r n : ℕ} (hp : 1 ≤ s.p) (hr : 1 ≤ r)
    (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q) (hc : r*s.e ≤ Q) (hq : r^2*s.n ≤ Q)
    (hi : n ≤ (s.p + 2)*s.n) (hv : volume N (List.range s.n) ≤ s.e)
    (hcurs : ∀ q ∈ s.screened, s.need f q ≤ words s.n s.e + s.ledger Q)
    (hs : ∀ q ∈ s.screened, ∀ a : List ℕ, a.length = s.p → restricted a →
      selects (choose q a) ∧ (generate s.n N (choose q a)).peak ≤ r) :
    priced s f b N choose n * s.tariff ≤
      ((factor s.p (5 * ledgerFactor s.p) 172 + pinFactor s.p) *
        (600 * (16 * heapFactor s.p) ^ 7)) * Q * s.logSize ^ (s.p + 10) := by
  unfold priced
  refine total_le ((Nat.add_le_add (s.budget_le (a := 5 * ledgerFactor s.p) (b := 172)
    (Q := Q) (fun q => Stream.price (s.program f q).code)
    (fun q a => fee s (generate s.n N (choose q a))) hp (by omega) ?_ ?_)
    (s.pinCharge_le (s.pairs f b) hp hi hn)).trans_eq (by ring)) s.tariff_le
  · intro q hq'
    exact (Stream.price_le _).trans ((Nat.mul_le_mul_left 5
      (((Stream.total_cost ..).trans_le (hcurs q hq')).trans (s.ledger_le hn he))).trans_eq
        (by ring))
  · intro q hq' a ha hu
    obtain ⟨hsel,hpeak⟩ := hs q hq' a ha hu
    have := s.log_min
    exact (fee_le hsel hr hpeak hv hn he hc hq).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

end DyadicRank.StoredBit.FastLoop
