import MathProofs.DyadicRank.StoredBuildReduction
import MathProofs.DyadicRank.StoredBuildServe

/-! Only odd primes need the independent-role builder for
the signed output. Its own generation cost remains separate. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Batch (bits)
open MomentLocal (quota quota_base)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (changing changing_good save paid)
open StoredJet (Family)
open StoredTraffic (Image)
open StoredCover (reply)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p ρ M j l : ℕ} {N : Route.Input n} {u : Bank}

def complete (o : Order (Fin n)) (N : Route.Input n) (b : ℕ) (F : Family n p) : Family n p :=
  fun q => joinTape (F q) (correction o N p b q)

set_option maxHeartbeats 2400000 in
theorem complete_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (ht : p ≤ 11) (hb : bounded (Sparse.host N) ρ (depth o) o.vertices)
    (H : ℕ) (F : Family n p) :
    let B := WordSieve.bound n M p
    let b := oddBits 2 B
    let Q := quota n (Arena.entries N) ρ p
    let C := coefficient (depth o) p b + H + 1
    (∀ q : Radix.PrimeTape.Entry, q.val ≤ 2^b → (16 : ZMod q.val) ≠ 0 →
      Independent N (Q*H) q.val (F q)) →
    ∀ (d : Bank × Bank × Bank), StoredSource.ready n p b (Q*C) d →
    ∀ (r : ℕ) (scratch : Bank), r+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (old : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let P := complete o N b F
      let ans := StoredTraffic.odd B r scratch (changing b M (Q*C) P l u) d old j a
      reply N M w j a ans ∧ ans.2 + paid n p B ≤ StoredPhysical.charge n M p Q C j l r (save n p (Q*C)) := by
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let Q := quota n (Arena.entries N) ρ p
  let C := coefficient (depth o) p b + H + 1
  let P := complete o N b F
  have hQ : n ≤ Q := (Nat.le_succ n).trans (quota_base n (Arena.entries N) hr hp).1
  dsimp only
  intro hf d hd r scratch hs old a ha
  exact StoredPhysical.deliver (ok := StoredSource.ready n p b (Q*C)) o hn w hm hw
    C l (save n p (Q*C)) hQ (changing b M (Q*C) P l u) d hd
    (fun q hq ho => changing_good (N := N) (P := P) (L := Q*C) w hw hi q hq
      (reduce_free o hn hr hp ht hb q hq (F q) (hf q hq ho))) r scratch hs old a ha

end DyadicRank.StoredBuild
