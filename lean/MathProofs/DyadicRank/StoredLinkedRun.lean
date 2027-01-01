import MathProofs.DyadicRank.StoredLinkedWrite
import MathProofs.DyadicRank.StoredOffsetRun

/-! The graph and permutation are witnesses to the layout promise.
The caller receives the bank, counts and address width. The weight
image stays in place and is read by the signed engine. -/
noncomputable section
namespace DyadicRank.StoredLinked
open Batch (bits)
open StoredCover (reply)
open StoredDispatch (add_price)
open StoredFast (OddBank)
open StoredPhysical (paid)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {A n e p r M j l : ℕ} {N : Route.Input n} {m d u : Bank}

def Ready (A n e : ℕ) (m : Bank) :=
  ∃ (o : Order (Fin n)) (N : Route.Input n), Arena.entries N = e ∧ Image A o N m

theorem capacity (h : Ready A n e m) (hd : StoredThread.space n e ≤ d.size) :
    StoredThread.space n e ≤ (write A n e m d).1.size := by
  obtain ⟨o,N,rfl,hg⟩ := h
  exact hd.trans_eq (write_spec hg ((StoredInput.size_le _ _).trans hd)).1.size.symm

def run (A n e p r M : ℕ) (m : Bank) (h : Ready A n e m)
    (d : Bank) (hd : StoredThread.space n e ≤ d.size) (l : ℕ) (u : Bank)
    (prev : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :=
  let y := write A n e m d
  let z := StoredOffset.run n e p r M y.1 (capacity h hd) l u prev j a
  (z.1,z.2.1,z.2.2+y.2)

def charge (A n e p r M j l : ℕ) :=
  StoredOffset.charge n e p r M j l + (StoredInput.stamp n e + extra A n e)

set_option maxHeartbeats 2400000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : Image A o N m) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (prev : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let z := run A n e p r M m ⟨o,N,rfl,hg⟩ d hd l u prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (WordSieve.bound n M p) ≤ charge A n e p r M j l := by
  obtain ⟨he,hu,ht⟩ := write_spec hg ((StoredInput.size_le _ _).trans hd)
  obtain ⟨hb,hz⟩ := StoredOffset.run_spec o hn rows hm hw hi hr hp ha hu
    (hd.trans_eq he.size.symm) prev a hout
  exact ⟨hb,add_price hz ht.le⟩

end DyadicRank.StoredLinked
