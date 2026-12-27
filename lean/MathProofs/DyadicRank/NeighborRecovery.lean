import MathProofs.DyadicRank.NeighborSpace
import MathProofs.DyadicRank.LinkedRecovery

/-! Feed the measured neighbor source into the shared signed solver.
The width is supplied once. At zero arity even width zero suffices,
regardless of the lengths of the unused input lists. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery
open Discovery.Template (program)
variable {n p R : ℕ}

def neighborProfile (σ : PrimeTable.Screening) (R : ℕ) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let code := program p
  let z := Neighbor.load R N code
  runTable σ M w old code z.1 z.2

def neighborLimit (σ : PrimeTable.Screening) (R : ℕ) (N : Input n) (M p : ℕ) :=
  tableLimit σ N M p (Neighbor.budget N p R)

theorem neighborProfile_eq (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (hr : p ≠ 0 → Neighbor.FitsInput N R) :
    let z := neighborProfile σ R N M w old
    let y := linkedProfile σ N M w old
    z.1 = y.1 ∧ z.2 + Discovery.Linked.price N p = y.2 + Neighbor.price N p R := by
  simp only [neighborProfile,Neighbor.load_spec p hr,linkedProfile,Discovery.Linked.load_spec,runTable,runSized]
  exact ⟨trivial,by ac_rfl⟩

set_option maxHeartbeats 800000 in
theorem neighborProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (hr : p ≠ 0 → Neighbor.FitsInput N R) :
    let y := neighborProfile σ R N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ neighborLimit σ R N M p := by
  simp only [neighborProfile,Neighbor.load_spec p hr]
  exact runTable_spec σ o N hn M w hm hw old (Neighbor.price_le N p R)

theorem neighborProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (hr : p ≠ 0 → Neighbor.FitsInput N R) (s : Role p) :
    ∑ a, (neighborProfile σ R N M w old).1 (s,a) = total N w := by
  rw [(neighborProfile_eq σ N M w old hr).1]
  exact linkedProfile_sum σ o N hn M w hm hw old s

theorem neighborLimit_degree (σ : PrimeTable.Screening) (R : ℕ) (N : Input n)
    (M : ℕ) (hp : 0 < p) :
    neighborLimit σ R N M p ≤ tableBudget σ N M p (Neighbor.budget N p R) :=
  tableLimit_degree σ N M (Neighbor.budget N p R) hp

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p R : ℕ}

def writeNeighbors (σ : PrimeTable.Screening) (R : ℕ) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (neighborProfile σ R N M w old)

set_option maxHeartbeats 800000 in
theorem writeNeighbors_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (hr : p ≠ 0 → Discovery.Neighbor.FitsInput N R) :
    let z := writeNeighbors σ R N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 ≤ neighborLimit σ R N M p + sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw (neighborProfile σ R N M w old) 0 _
    (neighborProfile_spec σ o N hn M w hm hw old hr)

/-- A sufficient raw cursor width without a maximum-row promise. -/
theorem writeNeighbors_total (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let r := cursorWidth (Discovery.rawCount N)
    let z := writeNeighbors σ r N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 ≤ neighborLimit σ r N M p + sendFee (outputBits n M p+1) ((2+p)*n) :=
  writeNeighbors_spec σ o N hn M w hm hw old (fun _ => Discovery.Neighbor.fits_total N)

end DyadicRank.Cache.Slots.Deferred.Direct
