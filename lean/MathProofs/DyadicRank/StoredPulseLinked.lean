import MathProofs.DyadicRank.StoredPulseRun
import MathProofs.DyadicRank.StoredLinkedRun

/-! A linked source and packed weights suffice for the one-word
collision consumer. The source is read before the prime loop. -/
noncomputable section
namespace DyadicRank.StoredPulse
open StoredLinked (Image Ready capacity extra write_spec)
open Batch (bits)
open StoredCover (reply)
open StoredDispatch (add_price)
open StoredFast (OddBank)
open StoredPhysical (paid)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {A n e p r M j l : ℕ} {N : Route.Input n} {m d u : Bank}

def linked (A n e p r M : ℕ) (m : Bank) (h : Ready A n e m)
    (d : Bank) (hd : StoredThread.space n e ≤ d.size) (l : ℕ) (u : Bank)
    (prev : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :=
  let y := StoredLinked.write A n e m d
  let z := run n e p r M y.1 (capacity h hd) l u prev j a
  (z.1,z.2.1,z.2.2+y.2)

def linkedCharge (A n e p r M j l : ℕ) :=
  charge n e p r M j l + (StoredInput.stamp n e + extra A n e)

set_option maxHeartbeats 2400000 in
theorem linked_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : Image A o N m) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (prev : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let z := linked A n e p r M m ⟨o,N,rfl,hg⟩ d hd l u prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (WordSieve.bound n M p) ≤ linkedCharge A n e p r M j l := by
  obtain ⟨he,hu,ht⟩ := write_spec hg ((StoredInput.size_le _ _).trans hd)
  obtain ⟨hb,hz⟩ := run_spec o hn rows hm hw hi hr hp ha hu
    (hd.trans_eq he.size.symm) prev a hout
  exact ⟨hb,add_price hz ht.le⟩

end DyadicRank.StoredPulse
