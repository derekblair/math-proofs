import MathProofs.DyadicRank.StoredIndexGenerator
import MathProofs.DyadicRank.StoredDispatchLists

/-! Start with raw adjacency and signed fields. The code that runs at
each prime uses the packed index for projection filters and binary
entries. Sorted row lists, live compiler objects and wiring still have
logical costs. -/
noncomputable section
namespace DyadicRank.StoredIndex
open Batch (bits)
open MomentLocal (quota)
open StoredDispatch (Work Ready packing add_price)
open StoredFast (oddBits oddWide OddBank)
open StoredNet (coefficient)
open StoredPhysical (save paid)
open StoredCover (reply)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {g d u : Bank} {s : Space}

def run (o : Order (Fin n)) (N : Route.Input n) (rows : Rows n p) (r M w L : ℕ)
    (g d : Bank) (s : Space) (x : Work) (l : ℕ) (u : Bank) (v : Bank × Bank × Bank)
    (i : ℕ) (scratch : Bank) (prev : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let e := Arena.entries N
  let B := bound n M p
  let b := oddBits 2 B
  let m := StoredRaw.write N g
  let y := StoredTraffic.pack l M rows u
  let t := prepare o e p b r w m.1 d s
  let F := StoredIssue.counted b M L (priced e t) l y.1
  let z := StoredTraffic.odd B i scratch F (x,v) prev j a
  (z.1,z.2+(t.setup+(m.2+y.2)))

def charge (n e h p r M w j l i : ℕ) :=
  let b := oddBits 2 (bound n M p)
  let Q := quota n e r p
  let C := coefficient n p b
  let L := Q*C
  let G := budget n e h p b r Q w
  StoredPhysical.charge n M p Q C j l i (save n p L+G+L*bits (L+1)) +
    (initial n e + packing n e p M l)

set_option maxHeartbeats 1800000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.size n (Arena.entries N) ≤ g.size)
    (hi : StoredTraffic.top l n M p ≤ u.size)
    (hd : StoredDispatch.space n (Arena.entries N) ≤ d.size)
    (hs : Fits (n+n) (Arena.entries N+2*n) s) (w : ℕ) :
    let e := Arena.entries N
    let B := bound n M p
    let b := oddBits 2 B
    let L := quota n e r p * coefficient n p b
    ∀ (x : Work), Ready (n+n) b r x →
    ∀ (v : Bank × Bank × Bank), StoredSource.ready n p b L v →
    ∀ (i : ℕ) (scratch : Bank), i+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let z := run o N rows r M w L g d s x l u v i scratch prev j a
      reply N M rows j a z ∧ z.2 + paid n p B ≤ charge n e (depth o) p r M w j l i := by
  intro e B b L x hx v hv i scratch hslot prev a hout
  obtain ⟨_,hm',ht⟩ := StoredRaw.write_spec N hg
  obtain ⟨_,hi',hc⟩ := StoredTraffic.pack_spec rows hi
  have hQ : n ≤ quota n e r p := (Nat.le_succ n).trans (MomentLocal.quota_base _ _ hr hp).1
  have h := StoredIssue.signed o hn rows hm hw hi' (coefficient n p b) hQ
    (issues o hn hr hp ha hm' hd hs b w) x hx v hv i scratch hslot prev a hout
  have hinit := (prepare_spec o p b r w hm' d hs).2.1
  exact add_price h (Nat.add_le_add hinit (Nat.add_le_add ht.le hc.le))

end DyadicRank.StoredIndex
