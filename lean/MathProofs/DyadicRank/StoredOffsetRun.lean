import MathProofs.DyadicRank.StoredOffsetDelivery
import MathProofs.DyadicRank.StoredArenaRun

/-! Signed bank-to-bank delivery with the collision offset stack.
The graph and order are consumed in the same bank that later holds
the insertion frames and packets. All eight work banks start fresh. -/
noncomputable section
namespace DyadicRank.StoredOffset
open Batch (bits)
open MomentLocal (quota)
open StoredDispatch (add_price)
open StoredFast (oddBits OddBank)
open StoredNet (coefficient)
open StoredPhysical (paid)
open StoredCover (reply)
open StoredArena (fresh freshPrice)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {d u : Bank}

def run (n e p r M : ℕ) (d : Bank) (hd : StoredThread.space n e ≤ d.size)
    (l : ℕ) (u : Bank) (prev : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :=
  let t := StoredOrder.seeded n e d ((StoredInput.size_le n e).trans hd)
  match t.1 with
  | none => (false,a,t.2.2)
  | some o =>
    let B := WordSieve.bound n M p
    let b := oddBits 2 B
    let L := quota n e r p * coefficient n p b
    let z := fresh n e p b r L B
    let y := deliver o e p r M t.2.1 z.space z.work l u z.source 0 z.scratch prev j a
    (true,y.1,y.2+(t.2.2+z.cost))

def charge (n e p r M j l : ℕ) :=
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let Q := quota n e r p
  let C := coefficient n p b
  let L := Q*C
  core n e (Route.height n) p r M j l 0 +
    (StoredOrder.fee n e+bits n+freshPrice n e p b r L B)

set_option maxHeartbeats 650000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : StoredInput.Image o N d) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (prev : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let z := run n e p r M d hd l u prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (WordSieve.bound n M p) ≤ charge n e p r M j l := by
  intro e
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let L := quota n e r p * coefficient n p b
  let z := fresh n e p b r L B
  obtain ⟨he,hg',hd',hf⟩ := StoredOrder.open_spec hg ((StoredInput.size_le _ _).trans hd)
  obtain ⟨hs,hx,hv,hslot,hc⟩ := StoredArena.fresh_spec n e p b r L B
  have h := deliver_spec o hn rows hm hw hi hr hp ha hg' (hd.trans_eq hd'.symm) hs
    z.work hx z.source hv 0 z.scratch hslot prev a hout
  rw [Arena.depth_eq] at h
  dsimp only [run]
  rw [StoredOrder.seeded_eq]
  dsimp only
  rw [he]
  have ht := Nat.add_le_add (Nat.add_le_add_right hf.le (bits n)) hc.le
  exact ⟨rfl,add_price h ht⟩

end DyadicRank.StoredOffset
