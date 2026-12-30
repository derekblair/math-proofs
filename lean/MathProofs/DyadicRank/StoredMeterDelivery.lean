import MathProofs.DyadicRank.StoredMeterIssue
import MathProofs.DyadicRank.StoredDispatchLists

/-! The raw reader runs before the frame writes. Its input bank can
therefore be the frame bank and later the packet bank. The signed
weight image is read at each prime and is never repacked here. -/
noncomputable section
namespace DyadicRank.StoredMeter
open Batch (bits)
open MomentLocal (quota)
open StoredDispatch (Work Ready add_price)
open StoredFast (oddBits oddWide OddBank)
open StoredNet (coefficient)
open StoredPhysical (paid)
open StoredCover (reply)
open StoredIndex (Space)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {d u : Bank} {s : Space}

def deliver (o : Order (Fin n)) (e p r M : ℕ) (d : Bank) (s : Space)
    (x : Work) (l : ℕ) (u : Bank) (v : Bank × Bank × Bank)
    (i : ℕ) (scratch : Bank) (prev : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let B := bound n M p
  let b := oddBits 2 B
  let L := quota n e r p * coefficient n p b
  let t := generate o e p b r d d s
  let z := StoredTraffic.odd B i scratch (StoredPath.feed b M L t.1 l u) (x,v) prev j a
  (z.1,z.2+(t.1.cost+t.2.cost))

def charge (n e h p r M j l i : ℕ) :=
  let b := oddBits 2 (bound n M p)
  let Q := quota n e r p
  let C := coefficient n p b
  StoredPhysical.charge n M p Q C j l i (StoredSink.price n p (Q*C)+budget n e h p b r Q) +
    initial n e

set_option maxHeartbeats 2400000 in
theorem deliver_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N d) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s) :
    let e := Arena.entries N
    let B := bound n M p
    let b := oddBits 2 B
    let L := quota n e r p * coefficient n p b
    ∀ (x : Work), Ready (n+n) b r x →
    ∀ (v : Bank × Bank × Bank), StoredSource.ready n p b L v →
    ∀ (i : ℕ) (scratch : Bank), i+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let z := deliver o e p r M d s x l u v i scratch prev j a
      reply N M rows j a z ∧ z.2 + paid n p B ≤ charge n e (depth o) p r M j l i := by
  intro e B b L x hx v hv i scratch hslot prev a hout
  have hQ : n ≤ quota n e r p := (Nat.le_succ n).trans (MomentLocal.quota_base _ _ hr hp).1
  have h := StoredSink.signed o hn rows hm hw hi (coefficient n p b) hQ
    (issues o hn hr hp ha hg hd hs b) x hx v hv i scratch hslot prev a hout
  dsimp only [deliver]
  rw [StoredPath.feed_eq]
  exact add_price h (initial_le o p b r hg hs hd)

end DyadicRank.StoredMeter
