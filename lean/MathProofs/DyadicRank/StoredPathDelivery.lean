import MathProofs.DyadicRank.StoredPathIssue
import MathProofs.DyadicRank.StoredDispatchLists

/-! Signed replies from the stream-built index and source. There is
no supplied price per emitted gate. The charge is for the stated
schedule, not an implementation of all live compiler objects. -/
noncomputable section
namespace DyadicRank.StoredPath
open Batch (bits)
open MomentLocal (quota)
open StoredDispatch (Work Ready packing add_price)
open StoredFast (oddBits oddWide OddBank)
open StoredNet (coefficient)
open StoredPhysical (paid)
open StoredCover (reply)
open StoredIndex (Space)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {g d u : Bank} {s : Space}

def run (o : Order (Fin n)) (N : Route.Input n) (rows : Rows n p) (r M : ℕ)
    (g d : Bank) (s : Space) (x : Work) (l : ℕ) (u : Bank) (v : Bank × Bank × Bank)
    (i : ℕ) (scratch : Bank) (prev : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let e := Arena.entries N
  let B := bound n M p
  let b := oddBits 2 B
  let L := quota n e r p * coefficient n p b
  let m := StoredRaw.write N g
  let y := StoredTraffic.pack l M rows u
  let t := generate o e p b r m.1 d s
  let z := StoredTraffic.odd B i scratch (feed b M L t l y.1) (x,v) prev j a
  (z.1,z.2+(t.cost+(m.2+y.2)))

def charge (n e h p r M j l i : ℕ) :=
  let b := oddBits 2 (bound n M p)
  let Q := quota n e r p
  let C := coefficient n p b
  let L := Q*C
  StoredPhysical.charge n M p Q C j l i (StoredSink.price n p L+budget n e h p b r Q) +
    (initial n e + packing n e p M l)

set_option maxHeartbeats 2400000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.size n (Arena.entries N) ≤ g.size)
    (hi : StoredTraffic.top l n M p ≤ u.size)
    (hd : StoredDispatch.space n (Arena.entries N) ≤ d.size)
    (hs : Fits (n+n) (Arena.entries N+2*n) s) :
    let e := Arena.entries N
    let B := bound n M p
    let b := oddBits 2 B
    let L := quota n e r p * coefficient n p b
    ∀ (x : Work), Ready (n+n) b r x →
    ∀ (v : Bank × Bank × Bank), StoredSource.ready n p b L v →
    ∀ (i : ℕ) (scratch : Bank), i+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let z := run o N rows r M g d s x l u v i scratch prev j a
      reply N M rows j a z ∧ z.2 + paid n p B ≤ charge n e (depth o) p r M j l i := by
  intro e B b L x hx v hv i scratch hslot prev a hout
  obtain ⟨_,hm',ht⟩ := StoredRaw.write_spec N hg
  obtain ⟨_,hi',hc⟩ := StoredTraffic.pack_spec rows hi
  have hQ : n ≤ quota n e r p := (Nat.le_succ n).trans (MomentLocal.quota_base _ _ hr hp).1
  have h := StoredSink.signed o hn rows hm hw hi' (coefficient n p b) hQ
    (issues o hn hr hp ha hm' hd hs b) x hx v hv i scratch hslot prev a hout
  have hinit := initial_le o p b r hm' d hs
  dsimp only [run]
  rw [feed_eq]
  exact add_price h (Nat.add_le_add hinit (Nat.add_le_add ht.le hc.le))

end DyadicRank.StoredPath
