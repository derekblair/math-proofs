import MathProofs.DyadicRank.DestinationRecovery

/-! Charge growth by walk counts at positive arity. Keep the
previous packing credit through the last dense transfer. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

theorem destinationLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    let g := cursorWidth n
    let u := walks N
    destinationLimit σ N M p ≤ forwardBudget σ N M p +
      ((8*g+7) + n*(20*g+5) + Discovery.rawCount N*(51*g+15)) +
      ((62*g+11)*(u/p) + (41*g+11)*u) :=
  Nat.add_le_add (scratchLimit_degree σ N M hp) (Discovery.Destination.limit_degree N hp)

theorem destinationProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (destinationProfile σ N M w old).1 (s,a) = total N w := by
  rw [(destinationProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeDestination (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (destinationProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writeDestination_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writeDestination σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 + forwardSaving N p ≤ destinationLimit σ N M p +
        sendFee (outputBits n M p+1) ((2+p)*n) :=
  sendProfile_spec o N hn w hm hw (destinationProfile σ N M w old) (forwardSaving N p) _
    (destinationProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
