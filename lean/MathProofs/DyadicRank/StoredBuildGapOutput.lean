import MathProofs.DyadicRank.StoredBuildGapRank

/-! Choose the rank quota as the base allocation. The volume test
and the rank-loss estimate both supply the budget premise. At rank
one the plain coefficient suffices for every promised order. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Batch (bits)
open MomentLocal (quota quota_base)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (save paid)
open StoredTraffic (Image)
open StoredCover (reply)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p ρ M A j l : ℕ} {N : Route.Input n} {u : Bank}

set_option maxHeartbeats 2400000 in
theorem scaled_delivery (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (hb : bounded (Sparse.host N) ρ (depth o) o.vertices)
    (hv : StoredCut.budget n (Arena.entries N) ρ p ≤ quota n (Arena.entries N) ρ p * A)
    (d : Bank × Bank × Bank)
    (hd : StoredSource.ready n p (oddBits 2 (WordSieve.bound n M p))
      (quota n (Arena.entries N) ρ p *
        (A * coefficient (depth o) p (oddBits 2 (WordSieve.bound n M p)))) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (WordSieve.bound n M p) ≤ scratch.size)
    (old : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let B := WordSieve.bound n M p
    let Q := quota n (Arena.entries N) ρ p
    let C := A * coefficient (depth o) p (oddBits 2 B)
    let z := delivery o N p ρ M (Q*C) l u d r scratch old j a
    reply N M w j a z ∧ z.2 + paid n p B ≤ StoredPhysical.charge n M p Q C j l r (save n p (Q*C)) ∧
      Scheduled PrimeTable.direct B o N p ρ :=
  delivery_spec o hn w hm hw hi hr hp hb (quota_base n _ hr hp).1 (scaled_limit _ _ hv)
    d hd r scratch hs old a ha

set_option maxHeartbeats 2400000 in
theorem rank_one_delivery (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hp : 3 ≤ p) (hb : bounded (Sparse.host N) 1 (depth o) o.vertices)
    (d : Bank × Bank × Bank)
    (hd : StoredSource.ready n p (oddBits 2 (WordSieve.bound n M p))
      (quota n (Arena.entries N) 1 p * coefficient (depth o) p (oddBits 2 (WordSieve.bound n M p))) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (WordSieve.bound n M p) ≤ scratch.size)
    (old : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let B := WordSieve.bound n M p
    let Q := quota n (Arena.entries N) 1 p
    let C := coefficient (depth o) p (oddBits 2 B)
    let z := delivery o N p 1 M (Q*C) l u d r scratch old j a
    reply N M w j a z ∧ z.2 + paid n p B ≤ StoredPhysical.charge n M p Q C j l r (save n p (Q*C)) ∧
      Scheduled PrimeTable.direct B o N p 1 :=
  delivery_spec o hn w hm hw hi (le_refl 1) hp hb (quota_base n _ (le_refl 1) hp).1
    (rank_one_limit _ _ _ _ _) d hd r scratch hs old a ha

end DyadicRank.StoredBuild
