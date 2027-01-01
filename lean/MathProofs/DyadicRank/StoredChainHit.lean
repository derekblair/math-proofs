import MathProofs.DyadicRank.StoredChainRun

/-! Positive arity and a successful inspection suffice.
No sibling rank assumptions or field search are needed here. -/
noncomputable section
namespace DyadicRank.StoredChain
open Radix
open Batch (bits)
open StoredFast (oddBits oddWide OddBank)
open StoredTraffic (Image rebate)
open StoredCover (reply)
open Sieve.Pinned (Rows walks)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M U C j l ρ : ℕ} {N : Route.Input n} {u : Bank}

set_option maxHeartbeats 2400000 in
theorem hit_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hp : 0 < p) (hu : n+1 ≤ U) (he : Arena.entries N ≤ U)
    (ht : admitted N U) (hc : commonRate p ≤ C)
    (d : Bank × Bank × Bank) (hd : StoredSource.ready n p (oddBits 2 (WordSieve.bound n M p)) (U*C) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (WordSieve.bound n M p) ≤ scratch.size)
    (old : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let B := WordSieve.bound n M p
    let v := run N p M U C l u d r scratch old j a
    reply N M w j a v ∧ v.2 + StoredBias.credit B n p + rebate n p (oddWide 2 B) (requests B) ≤
      bill n M p U C j l r (StoredOnce.extra n p (U*C) (requests B)) +
        price n (Arena.entries N) p U := by
  obtain ⟨P,hP,hv,hs',hl,hk⟩ := ready hn hp hu he ht
  have hx := Nat.mul_le_mul_left U hc
  obtain ⟨hz,hq,hy⟩ := StoredTraffic.packed_spec o hn w hm hw hi C ((Nat.le_succ n).trans hu)
    P (fun q _ _ => ⟨hv q.val,hs',hl.trans hx,hk.trans hx⟩) d hd r scratch hs old a ha
  dsimp only
  rw [run,hP]
  exact ⟨⟨hz,hq⟩,add_setup hy (setup_bound N p hu he) rfl⟩

end DyadicRank.StoredChain
