import MathProofs.DyadicRank.SegmentFeed
import MathProofs.DyadicRank.PairOutput

/-! The frame store passes between primes. Each new prime overwrites
the occupied prefix before reading it, including on the first call. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
variable {n p : ℕ}

abbrev Scratch (n M p : ℕ) := PairStore n p (primeWidth (WordSieve.bound n M p))

def segmentProfile (σ : PrimeTable.Screening) (N : Fin n → List (Fin n))
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (m : Scratch n M p) :=
  recoverFeed σ M (segmentFeed (primeWidth (WordSieve.bound n M p)) M N w) m old

def segmentLimit (σ : PrimeTable.Screening) (N : Fin n → List (Fin n)) (M p : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  feedLimit σ n M p (segmentOpening b N p) (segmentPoint n p b M)

set_option maxHeartbeats 800000 in
theorem segmentProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (m : Scratch n M p) (hs : m.size = depthLimit n p) :
    let y := segmentProfile σ N M w old m
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ segmentLimit σ N M p := by
  exact recoverFeed_spec σ o N hn M w hm hw old
    (ok := fun r : Scratch n M p => r.size = depthLimit n p) (u := m) hs
    (segmentFeed_good (b := primeWidth (WordSieve.bound n M p)) N w hw)

theorem segmentProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (m : Scratch n M p) (hs : m.size = depthLimit n p) (s : Role p) :
    ∑ a, (segmentProfile σ N M w old m).1 (s,a) = total N w := by
  rw [(segmentProfile_spec σ o N hn M w hm hw old m hs).1]
  exact sum_entry o N hn w hm hw s

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeSegments (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (m : Scratch n M p) :=
  sendProfile M (segmentProfile σ N M w old m)

set_option maxHeartbeats 800000 in
theorem writeSegments_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (m : Scratch n M p) (hs : m.size = depthLimit n p) :
    let z := writeSegments σ N M w old m
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 ≤ segmentLimit σ N M p + sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw (segmentProfile σ N M w old m) 0 _
    (segmentProfile_spec σ o N hn M w hm hw old m hs)

end DyadicRank.Cache.Slots.Deferred.Direct
