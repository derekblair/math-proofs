import MathProofs.DyadicRank.GrowthRecovery

/-! Keep the packing credit through the dense copy. At positive
arity the additional fee admits a bound by raw input length alone. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

theorem growthLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    forwardLimit σ N M p + Discovery.Growth.limit N p ≤
      forwardBudget σ N M p + (30*cursorWidth n+11)*Discovery.rawCount N := by
  rw [Discovery.Growth.limit,Discovery.Growth.length,ite_eq_right hp.ne']
  exact Nat.add_le_add (forwardLimit_degree σ N M hp)
    (Nat.mul_le_mul_left _ (Discovery.Linked.arcs_le N))

theorem growthProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (growthProfile σ N M w old).1 (s,a) = total N w := by
  rw [(growthProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeGrowth (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (growthProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writeGrowth_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writeGrowth σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 + forwardSaving N p ≤ forwardLimit σ N M p + Discovery.Growth.limit N p +
        sendFee (outputBits n M p+1) ((2+p)*n) :=
  sendProfile_spec o N hn w hm hw (growthProfile σ N M w old) (forwardSaving N p) _
    (growthProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
