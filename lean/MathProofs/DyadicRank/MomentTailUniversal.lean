import MathProofs.DyadicRank.MomentTailSharp
import MathProofs.DyadicRank.MomentTailOutput

/-! A bound using only the raw length and public parameters. Above
the exact threshold of the walk criterion there is no residual term
on any loopless host, regardless of its support or symmetries. -/
noncomputable section
namespace DyadicRank.MomentTail
open Batch (bits)
open Cache (readInts)
open Cache.Slots.Deferred.Direct (writeTemplate)
open MomentGrid (rankScale)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r : ℕ}

set_option maxHeartbeats 800000 in
theorem writeTemplate_order (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (old : InitialBank (WordSieve.bound n M p)) :
    let y := writeTemplate PrimeTable.framedTree N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ rankPrice n (Arena.entries N) (bits n) (bits M) r p +
        n*((n-1)^2 - (2*(n-1)*r + rankScale r p)) * walkPrice (bits n) (bits M) p := by
  obtain ⟨he,hs,hc⟩ := writeTemplate_tail o N hn M w hm hw hr hp old
  exact ⟨he,hs,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (overrun_order N hn r p)) _)⟩

set_option maxHeartbeats 800000 in
theorem writeTemplate_all (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (old : InitialBank (WordSieve.bound n M p))
    (h : (n-1)^2 ≤ 2*(n-1)*r + rankScale r p) :
    let y := writeTemplate PrimeTable.framedTree N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ rankPrice n (Arena.entries N) (bits n) (bits M) r p :=
  writeTemplate_rank o N hn M w hm hw hr hp old ((window_all_iff n r p).mpr h N hn)

end DyadicRank.MomentTail
