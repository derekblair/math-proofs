import MathProofs.DyadicRank.StoredOffsetRun

/-! Pack both external images once. The core no longer takes a
permutation, a list oracle or a prebuilt collection of work banks.
The combined input bank also supplies the frames and packets. -/
noncomputable section
namespace DyadicRank.StoredOffset
open Batch (bits)
open StoredFast (OddBank)
open StoredPhysical (paid)
open StoredCover (reply)
open StoredDispatch (add_price)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M l j : ℕ} {N : Route.Input n} {d u : Bank}

def fromLists (o : Order (Fin n)) (N : Route.Input n) (rows : Rows n p) (r M : ℕ)
    (d : Bank) (hd : StoredThread.space n (Arena.entries N) ≤ d.size) (l : ℕ) (u : Bank)
    (prev : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :=
  let y := StoredInput.write o N d
  let w := StoredTraffic.pack l M rows u
  have hc := (StoredInput.write_spec o N ((StoredInput.size_le _ _).trans hd)).1.size
  let t := run n (Arena.entries N) p r M y.1 (hd.trans_eq hc.symm) l w.1 prev j a
  (t.1,t.2.1,t.2.2+(y.2+w.2))

def packing (n e p M l : ℕ) :=
  StoredInput.stamp n e + (2+p)*n*StoredBias.price l n p (bits M)

set_option maxHeartbeats 2400000 in
theorem fromLists_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hi : StoredTraffic.top l n M p ≤ u.size)
    (prev : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let z := fromLists o N rows r M d hd l u prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (WordSieve.bound n M p) ≤ charge n e p r M j l + packing n e p M l := by
  obtain ⟨he,hg,ht⟩ := StoredInput.write_spec o N ((StoredInput.size_le _ _).trans hd)
  obtain ⟨_,hu,hc⟩ := StoredTraffic.pack_spec rows hi
  obtain ⟨hb,hz⟩ := run_spec o hn rows hm hw hu hr hp ha hg (hd.trans_eq he.size.symm) prev a hout
  exact ⟨hb,add_price hz (Nat.add_le_add ht.le hc.le)⟩

end DyadicRank.StoredOffset
