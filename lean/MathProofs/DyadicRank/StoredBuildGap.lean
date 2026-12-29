import MathProofs.DyadicRank.StoredBuildGapOutput
import MathProofs.DyadicRank.StoredChainGap

/-! Compare the old selector at a *fixed* multiple c with the cut
compiler at its own depth- and width-dependent allowance. The old
selector and the walk tape occur only in the comparison. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Batch (bits)
open MomentLocal (quota)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (Valid paid save)
open StoredTraffic (Image)
open StoredCover (reply)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredChain.Gap (hostList loopless rank_one dispatch_miss)
open StoredOrder (natural)
open StoredSynth (baseline chooseCode limited)
variable {m p M j l : ℕ} {u : Bank}

def Missed {n : ℕ} (N : Route.Input n) (p L : ℕ) :=
  StoredChain.test N = false ∧ StoredCover.select N p L = none ∧
    L < (baseline N p).code.length ∧
    chooseCode (baseline N p) L = fun q => limited (baseline N p) L q

theorem reverse_arc (c : ℕ) (hp : 3 ≤ p) (hm : p ≤ m) (hc : 13*c < m) :
    let N := hostList (3*m)
    let o := natural (3*m)
    let Q := quota (3*m) (Arena.entries N) 1 p
    (∀ x, x ∉ N x) ∧ bounded (Sparse.host N) 1 (depth o) o.vertices ∧
      Missed N p (c*Q) ∧
      ∀ (b : ℕ) (q : Radix.PrimeTape.Entry), q.val ≤ 2^b →
        Valid N (Q*coefficient (depth o) p b) q.val (family o N p 1 b q) :=
  ⟨loopless,rank_one _,dispatch_miss c (show 0 < p by omega) hm hc,
    fun b q hq => rank_one_ready (b := b) (natural (3*m)) loopless hp (rank_one _) q hq⟩

set_option maxHeartbeats 2400000 in
theorem reverse_arc_delivery (c : ℕ) (hp : 3 ≤ p) (hm : p ≤ m) (hc : 13*c < m)
    (w : Rows (3*m) p) (hM : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (d : Bank × Bank × Bank)
    (hd : StoredSource.ready (3*m) p (oddBits 2 (WordSieve.bound (3*m) M p))
      (quota (3*m) (Arena.entries (hostList (3*m))) 1 p *
        coefficient (depth (natural (3*m))) p (oddBits 2 (WordSieve.bound (3*m) M p))) d)
    (r : ℕ) (scratch : Bank)
    (hs : r+(2+p)*(3*m)*oddWide 2 (WordSieve.bound (3*m) M p) ≤ scratch.size)
    (old : OddBank 2 (WordSieve.bound (3*m) M p)) (a : Bank)
    (ha : j+(2+p)*(3*m)*(bits (WordSieve.bound (3*m) M p)+1) ≤ a.size) :
    let N := hostList (3*m)
    let o := natural (3*m)
    let B := WordSieve.bound (3*m) M p
    let Q := quota (3*m) (Arena.entries N) 1 p
    let C := coefficient (depth o) p (oddBits 2 B)
    let z := delivery o N p 1 M (Q*C) l u d r scratch old j a
    Missed N p (c*Q) ∧ reply N M w j a z ∧
      z.2 + paid (3*m) p B ≤ StoredPhysical.charge (3*m) M p Q C j l r (save (3*m) p (Q*C)) ∧
      Scheduled PrimeTable.direct B o N p 1 :=
  ⟨(reverse_arc c hp hm hc).2.2.1,rank_one_delivery (natural (3*m)) loopless w hM hw hi
    hp (rank_one _) d hd r scratch hs old a ha⟩

end DyadicRank.StoredBuild
