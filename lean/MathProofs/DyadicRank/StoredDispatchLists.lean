import MathProofs.DyadicRank.StoredDispatchDelivery

/-! Initialize the two input images before invoking the signed caller.
Only capacities and size parameters are needed from the caller. The
input lists, order and signed weight fields are supplied as values. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Batch (bits)
open MomentLocal (quota)
open StoredFast (oddBits oddWide OddBank)
open StoredNet (coefficient)
open StoredPhysical (paid)
open StoredCover (reply)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {g d u : Bank}

def fromLists (o : Order (Fin n)) (N : Route.Input n) (rows : Rows n p) (r M w L : ℕ)
    (g d : Bank) (x : Work) (l : ℕ) (u : Bank) (v : Bank × Bank × Bank)
    (i : ℕ) (scratch : Bank) (prev : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let m := StoredRaw.write N g
  let y := StoredTraffic.pack l M rows u
  let z := execute o (Arena.entries N) p r M w L m.1 d x l y.1 v i scratch prev j a
  (z.1,z.2+(m.2+y.2))

def packing (n e p M l : ℕ) :=
  StoredRaw.stamp n e + (2+p)*n*StoredBias.price l n p (bits M)

set_option maxHeartbeats 1600000 in
theorem fromLists_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.size n (Arena.entries N) ≤ g.size)
    (hi : StoredTraffic.top l n M p ≤ u.size)
    (hd : space n (Arena.entries N) ≤ d.size) (w : ℕ) :
    let e := Arena.entries N
    let B := bound n M p
    let b := oddBits 2 B
    let L := quota n e r p * coefficient n p b
    ∀ (x : Work), Ready (n+n) b r x →
    ∀ (v : Bank × Bank × Bank), StoredSource.ready n p b L v →
    ∀ (i : ℕ) (scratch : Bank), i+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let z := fromLists o N rows r M w L g d x l u v i scratch prev j a
      reply N M rows j a z ∧ z.2 + paid n p B ≤
        charge n e (depth o) p r M w j l i + packing n e p M l := by
  intro e B b L x hx v hv i scratch hs prev a hout
  obtain ⟨_,hm',ht⟩ := StoredRaw.write_spec N hg
  obtain ⟨_,hi',hc⟩ := StoredTraffic.pack_spec rows hi
  have h := deliver o hn rows hm hw hi' hr hp ha hm' hd w x hx v hv i scratch hs prev a hout
  exact add_price h (Nat.add_le_add ht.le hc.le)

end DyadicRank.StoredDispatch
