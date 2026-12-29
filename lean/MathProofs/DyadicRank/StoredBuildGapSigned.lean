import MathProofs.DyadicRank.StoredBuildGapWidth
import MathProofs.DyadicRank.StoredBuildServe

/-! One and the same capacity witnesses the miss and serves
the signed answer with both charges. No assumption on the
proportion of repeated walks or the order guard is needed. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Batch (bits)
open MomentLocal (quota quota_base)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (paid save)
open StoredTraffic (Image)
open StoredCover (reply)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredChain.Gap (hostList loopless rank_one dispatch_miss)
open StoredOrder (natural)
variable {M j l : ℕ} {u : Bank}

set_option maxHeartbeats 2400000 in
theorem gap_signed (h : ℕ) (hwid : M ≤ 2^(64+h)) :
    let k := 64+h
    let n := 3*2^k
    let N := hostList n
    let o := natural n
    let B := WordSieve.bound n M 3
    let Q := quota n (Arena.entries N) 1 3
    let C := coefficient (depth o) 3 (oddBits 2 B)
    Missed N 3 (Q*C) ∧ Admitted o N 3 (oddBits 2 B) (Q*C) ∧
    ∀ (w : Rows n 3), 1 ≤ M → (∀ i, Sieve.small M (w i)) → Image l M w u →
    ∀ (d : Bank × Bank × Bank), StoredSource.ready n 3 (oddBits 2 B) (Q*C) d →
    ∀ (r : ℕ) (scratch : Bank), r+(2+3)*n*oddWide 2 B ≤ scratch.size →
    ∀ (old : OddBank 2 B) (a : Bank), j+(2+3)*n*(bits B+1) ≤ a.size →
    ∀ (x y z : ℕ),
      let ans := serve o N 3 M (Q*C) l u d r scratch old j a
      reply N M w j a ans ∧ ans.2 + paid n 3 B ≤ StoredPhysical.charge n M 3 Q C j l r (save n 3 (Q*C)) ∧
        bill PrimeTable.direct B o N 3 x y z ≤ reserve n (Arena.entries N) (depth o) 3 1 B (Q*C) x y z := by
  let k := 64+h
  let n := 3*2^k
  let N := hostList n
  let o := natural n
  let b := oddBits 2 (WordSieve.bound n M 3)
  let C := coefficient (depth o) 3 b
  have hm : 3 ≤ 2^k :=
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (show 2 ≤ k by unfold k; omega))
  have ho : Missed N 3 (C * quota n (Arena.entries N) 1 3) :=
    dispatch_miss C (by decide : 0 < 3) hm (gap_coefficient h hwid)
  rw [Nat.mul_comm C] at ho
  have hl := admit_one (b := b) o (N := N) loopless (le_refl 3) (rank_one n)
  refine ⟨ho,hl,?_⟩
  intro w hM hw hi d hd r scratch hs old a ha x y z
  exact serve_spec o loopless w hM hw hi (le_refl 1) (le_refl 3) (rank_one n)
    (quota_base n (Arena.entries N) (le_refl 1) (le_refl 3)).1 hl d hd r scratch hs old a ha x y z

end DyadicRank.StoredBuild
