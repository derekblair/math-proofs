import MathProofs.DyadicRank.LinkedStream
import MathProofs.DyadicRank.PackedRecovery

/-! Substitute streaming discovery once in a signed solve. Both
sources hand the same array contents and peak word to the prime loop. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Template (program)
variable {n p : ℕ}

def linkedProfile (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let code := program p
  let z := Discovery.Linked.load N code
  runTable σ M w old code z.1 z.2

def linkedLimit (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  tableLimit σ N M p (Discovery.Linked.budget N p)

/-- The change in measured charge is entirely in discovery, regardless
of the number of primes or whether the input satisfies the signed bounds. -/
theorem linkedProfile_eq (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    let z := linkedProfile σ N M w old
    let y := packedProfile σ N M w old
    z.1 = y.1 ∧ z.2 + (Discovery.discover N p).2 = y.2 + Discovery.Linked.price N p := by
  simp only [linkedProfile,Discovery.Linked.load_spec,packedProfile,runTable,runSized]
  exact ⟨trivial,by ac_rfl⟩

set_option maxHeartbeats 800000 in
theorem linkedProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := linkedProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ linkedLimit σ N M p := by
  simp only [linkedProfile,Discovery.Linked.load_spec]
  exact runTable_spec σ o N hn M w hm hw old (Discovery.Linked.price_le N p)

theorem linkedProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (linkedProfile σ N M w old).1 (s,a) = total N w := by
  rw [(linkedProfile_eq σ N M w old).1]
  exact packedProfile_sum σ o N hn M w hm hw old s

theorem linkedLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    linkedLimit σ N M p ≤ tableBudget σ N M p (Discovery.Linked.budget N p) :=
  tableLimit_degree σ N M (Discovery.Linked.budget N p) hp

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeLinked (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (linkedProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writeLinked_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writeLinked σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 ≤ linkedLimit σ N M p + sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw (linkedProfile σ N M w old) 0 _
    (linkedProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
