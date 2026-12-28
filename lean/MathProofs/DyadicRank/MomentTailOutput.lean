import MathProofs.DyadicRank.MomentTailCharge

/-! Signed dense output from raw directed lists. One template sweep
supplies all coordinates. The parameter r can be any positive integer,
in particular the sibling rank bound for the given order. -/
noncomputable section
namespace DyadicRank.MomentTail
open Batch (bits)
open Cache (readInts)
open Cache.Slots.Deferred.Direct (writeTemplate writeTemplate_spec)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r : ℕ}

set_option maxHeartbeats 800000 in
theorem writeTemplate_tail (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (old : InitialBank (WordSieve.bound n M p)) :
    let y := writeTemplate PrimeTable.framedTree N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ rankPrice n (Arena.entries N) (bits n) (bits M) r p +
        overrun N r p * walkPrice (bits n) (bits M) p := by
  obtain ⟨he,hs,hc⟩ := writeTemplate_spec PrimeTable.framedTree o N hn M w hm hw old
  exact ⟨he,hs,hc.trans (charge_tail N M hr hp)⟩

set_option maxHeartbeats 800000 in
theorem writeTemplate_rank (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (old : InitialBank (WordSieve.bound n M p))
    (h : walks N ≤ window n (Arena.entries N) r p) :
    let y := writeTemplate PrimeTable.framedTree N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ rankPrice n (Arena.entries N) (bits n) (bits M) r p := by
  obtain ⟨he,hs,hc⟩ := writeTemplate_spec PrimeTable.framedTree o N hn M w hm hw old
  exact ⟨he,hs,hc.trans (charge_rank N M hr hp h)⟩

end DyadicRank.MomentTail
