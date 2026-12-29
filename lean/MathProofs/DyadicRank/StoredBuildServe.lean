import MathProofs.DyadicRank.StoredBuildAdmission

/-! Put both ledgers on the same family. Supply admit_one,
admit_mass or admit_rank at the actual word width. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Batch (bits)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (changing changing_good save paid)
open StoredTraffic (Image)
open StoredCover (reply)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p ρ M Q C j l : ℕ} {N : Route.Input n} {u : Bank}

def serve (o : Order (Fin n)) (N : Route.Input n) (p M L l : ℕ)
    (u : Bank) (d : Bank × Bank × Bank) (r : ℕ) (scratch : Bank)
    (old : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :=
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  StoredTraffic.odd B r scratch (changing b M L (cached o N p b) l u) d old j a

set_option maxHeartbeats 2400000 in
theorem serve_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (hb : bounded (Sparse.host N) ρ (depth o) o.vertices)
    (hQ : n+1 ≤ Q) (hl : Admitted o N p (oddBits 2 (WordSieve.bound n M p)) (Q*C))
    (d : Bank × Bank × Bank) (hd : StoredSource.ready n p (oddBits 2 (WordSieve.bound n M p)) (Q*C) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (WordSieve.bound n M p) ≤ scratch.size)
    (old : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) (x y z : ℕ) :
    let B := WordSieve.bound n M p
    let ans := serve o N p M (Q*C) l u d r scratch old j a
    reply N M w j a ans ∧ ans.2 + paid n p B ≤ StoredPhysical.charge n M p Q C j l r (save n p (Q*C)) ∧
      bill PrimeTable.direct B o N p x y z ≤
        reserve n (Arena.entries N) (depth o) p ρ B (Q*C) x y z := by
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let P := cached o N p b
  obtain ⟨hz,ht⟩ := StoredPhysical.deliver (ok := StoredSource.ready n p b (Q*C)) o hn w hm hw
    C l (save n p (Q*C)) ((Nat.le_succ n).trans hQ) (changing b M (Q*C) P l u) d hd
    (fun q hq _ => changing_good (N := N) (P := P) (L := Q*C) w hw hi q hq (hl q hq))
    r scratch hs old a ha
  exact ⟨hz,ht,bill_bound PrimeTable.direct B o hr hp hb hl x y z⟩

end DyadicRank.StoredBuild
