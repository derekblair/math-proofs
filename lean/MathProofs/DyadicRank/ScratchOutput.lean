import MathProofs.DyadicRank.ScratchRecovery

/-! Absorb both allocation charges into a linear term at the
vertex word rate. Preserve the packing credit at dense output. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

theorem scratchLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    let g := cursorWidth n
    scratchLimit σ N M p ≤ forwardBudget σ N M p +
      ((8*g+7) + n*(20*g+5) + Discovery.rawCount N*(51*g+15)) := by
  refine (Nat.add_le_add (growthLimit_degree σ N M hp)
    (Discovery.Scratch.limit_le N hp)).trans_eq ?_
  unfold Discovery.Scratch.ceiling
  ring

theorem scratchProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (scratchProfile σ N M w old).1 (s,a) = total N w := by
  rw [(scratchProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeScratch (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (scratchProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writeScratch_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writeScratch σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 + forwardSaving N p ≤ scratchLimit σ N M p +
        sendFee (outputBits n M p+1) ((2+p)*n) :=
  sendProfile_spec o N hn w hm hw (scratchProfile σ N M w old) (forwardSaving N p) _
    (scratchProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
