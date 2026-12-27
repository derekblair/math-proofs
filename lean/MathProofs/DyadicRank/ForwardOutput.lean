import MathProofs.DyadicRank.ForwardRecovery

/-! A bound using only input and walk counts for discovery and setup,
with the one-time packing credit carried through dense output. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Packed (imageCount)
variable {n p : ℕ}

def forwardBudget (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  tableBudget σ N M p (forwardSetup N p (walks N))

theorem forwardLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    forwardLimit σ N M p ≤ forwardBudget σ N M p := by
  unfold forwardBudget
  refine le_trans ?_ (tableLimit_degree σ N M _ hp)
  rw [forwardLimit]
  split
  · have hs : 1 ≤ Discovery.Forward.sizeFee (Discovery.Forward.width n) (stackWidth n p)
        (min n (walks N)) := by unfold Discovery.Forward.sizeFee; omega
    refine (Nat.add_le_add_left hs _).trans ?_
    unfold tableLimit forwardSetup
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · have hu := (Discovery.Packed.counts_degree N hp).2
    have hl := min_le_min (le_refl n) hu
    have hs : forwardSetup N p (imageCount N p) ≤ forwardSetup N p (walks N) :=
      Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _) _
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs _) _) _

theorem forwardProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (forwardProfile σ N M w old).1 (s,a) = total N w := by
  rw [(forwardProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeForward (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (forwardProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writeForward_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writeForward σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 + forwardSaving N p ≤ forwardLimit σ N M p + sendFee (outputBits n M p+1) ((2+p)*n) :=
  sendProfile_spec o N hn w hm hw (forwardProfile σ N M w old) (forwardSaving N p) _
    (forwardProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
