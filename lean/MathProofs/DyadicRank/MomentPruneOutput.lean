import MathProofs.DyadicRank.MomentPrunePass
import MathProofs.DyadicRank.MomentPrunePreserve
import MathProofs.DyadicRank.MomentPruneCharge

/-! Signed all-role output with the two support rectangles. The
weight-dependent pruning precedes the usual template run. Neither
the rank nor the walk count is an input to the algorithm. -/
noncomputable section
namespace DyadicRank.MomentPrune
open Batch (bits)
open Cache (readInts)
open Cache.Slots.Deferred.Direct (writeTemplate writeTemplate_spec)
open MomentTail
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r : ℕ}

def writePruned (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let d := build N M w
  let y := writeTemplate PrimeTable.framedTree d.1 M w old
  (y.1,d.2+y.2)

def price (n e h u r p : ℕ) :=
  buildPrice n e h u p + rankPrice n e h u r p

set_option maxHeartbeats 800000 in
theorem writePruned_tail (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (old : InitialBank (WordSieve.bound n M p)) :
    let y := writePruned N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ price n (Arena.entries N) (bits n) (bits M) r p +
        residual (selected N M w) N r p * walkPrice (bits n) (bits M) p := by
  let s := selected N M w
  obtain ⟨ha,hb⟩ := build_spec N hw
  obtain ⟨he,hs,hc⟩ := writeTemplate_spec PrimeTable.framedTree o (prune s N) (loopless s hn)
    M w hm hw old
  have hu : Pinned.entry (prune s N) w = Pinned.entry N w := entry_eq N hw
  rw [hu] at he
  dsimp only [writePruned,price]
  rw [ha,Nat.add_assoc (buildPrice n (Arena.entries N) (bits n) (bits M) p) _ _]
  exact ⟨he,hs,Nat.add_le_add hb (hc.trans (pruned_charge s N M hr hp))⟩

set_option maxHeartbeats 800000 in
theorem writePruned_rank (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (old : InitialBank (WordSieve.bound n M p))
    (h : min (walks N) (envelope (selected N M w)) ≤ window n (Arena.entries N) r p) :
    let y := writePruned N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n) (bits M) r p := by
  obtain ⟨he,hs,hc⟩ := writePruned_tail o N hn M w hm hw hr hp old
  have hz : residual (selected N M w) N r p = 0 :=
    Nat.sub_eq_zero_of_le ((le_min (walks_le _ N) (walks_envelope _ N hn)).trans h)
  refine ⟨he,hs,hc.trans_eq ?_⟩
  rw [hz,Nat.zero_mul,Nat.add_zero (price n (Arena.entries N) (bits n) (bits M) r p)]

end DyadicRank.MomentPrune
