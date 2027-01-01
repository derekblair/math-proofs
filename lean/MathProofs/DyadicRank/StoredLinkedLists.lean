import MathProofs.DyadicRank.StoredLinkedLayout
import MathProofs.DyadicRank.StoredPulseLinked
import MathProofs.DyadicRank.StoredOffsetLists

/-! Start with available list and weight values and include the extra
source writes and reads in the one-word signed caller's allowance. -/
noncomputable section
namespace DyadicRank.StoredLinked
open Batch (bits)
open StoredCover (reply)
open StoredDispatch (add_price)
open StoredFast (OddBank)
open StoredPhysical (paid)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {m d u : Bank}

def fromLists (o : Order (Fin n)) (N : Route.Input n) (rows : Rows n p) (r M : ℕ)
    (m : Bank) (hs : footprint (width n (Arena.entries N)) n (Arena.entries N) ≤ m.size)
    (d : Bank) (hd : StoredThread.space n (Arena.entries N) ≤ d.size) (l : ℕ) (u : Bank)
    (prev : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :=
  let e := Arena.entries N
  let x := make (width n e) o N m
  let w := StoredTraffic.pack l M rows u
  have hi := (make_spec o N (widths n e).1 (widths n e).2 hs).2.1
  let z := StoredPulse.linked (width n e) n e p r M x.1 ⟨o,N,rfl,hi⟩ d hd l w.1 prev j a
  (z.1,z.2.1,z.2.2+(x.2+w.2))

theorem cost_eq (A n e p r M j l : ℕ) :
    StoredPulse.linkedCharge A n e p r M j l + (price A n e + (2+p)*n*StoredBias.price l n p (bits M)) =
      StoredPulse.charge n e p r M j l + StoredOffset.packing n e p M l +
        (price A n e + extra A n e) := by
  unfold StoredPulse.linkedCharge StoredOffset.packing
  ac_rfl

set_option maxHeartbeats 2400000 in
theorem fromLists_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hs : footprint (width n (Arena.entries N)) n (Arena.entries N) ≤ m.size)
    (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hi : StoredTraffic.top l n M p ≤ u.size)
    (prev : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let A := width n e
    let z := fromLists o N rows r M m hs d hd l u prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (WordSieve.bound n M p) ≤
        StoredPulse.charge n e p r M j l + StoredOffset.packing n e p M l +
          (price A n e + extra A n e) := by
  obtain ⟨hv,ht⟩ := widths n (Arena.entries N)
  obtain ⟨_,hg,hc⟩ := make_spec o N hv ht hs
  obtain ⟨_,hu,hf⟩ := StoredTraffic.pack_spec rows hi
  obtain ⟨hb,hz⟩ := StoredPulse.linked_spec o hn rows hm hw hu hr hp ha hg hd prev a hout
  have h := add_price hz (Nat.add_le_add hc.le hf.le)
  rw [cost_eq] at h
  exact ⟨hb,h⟩

end DyadicRank.StoredLinked
