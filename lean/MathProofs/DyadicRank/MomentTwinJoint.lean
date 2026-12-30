import MathProofs.DyadicRank.MomentTwinPolarity
import MathProofs.DyadicRank.MomentTwinComplete

/-! No labels, diagonal, rank or weight symmetry are supplied to the
joint computation. The analysis can use either diagonal and any valid
representatives on it, even when the other branch was selected. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open MomentTail (window walkPrice complete complete_counts complete_loopless)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

def jointPrice (n e h u r p : ℕ) := pairPrice n e h + price n e h u r p

set_option maxHeartbeats 1200000 in
theorem joint_tail (N : Input n) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (r : ℕ)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := jointWrite N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧ y.1.size = (2+p)*n ∧
      y.2 ≤ jointPrice n (Arena.entries N) (bits n) (bits M) r p +
        (best N M w - window n (Arena.entries N) r p)*
          (walkPrice (bits n) (bits M) p + rate (bits n) (bits M) p) := by
  let B := uniform N (prefer N)
  obtain ⟨he,hs,hc⟩ := (canonical B).writer_tail N (fun _ => prefer N) o hn w hm hw hp r old
  have hv : (canonical B).costUnits N (fun _ => prefer N) M w = best N M w :=
    ((canonical B).score_eq (MomentPrune.prune (MomentPrune.selected N M w) N) (canonical_valid B)).trans (best_eq N M w)
  rw [hv] at hc
  rw [jointWrite_eq,jointPrice,Nat.add_assoc (pairPrice _ _ _)]
  exact ⟨he,hs,Nat.add_le_add (pair_bound N) hc⟩

set_option maxHeartbeats 800000 in
theorem joint_rank (N : Input n) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (old : InitialBank (WordSieve.bound n M p))
    (h : best N M w ≤ window n (Arena.entries N) r p) :
    let y := jointWrite N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ jointPrice n (Arena.entries N) (bits n) (bits M) r p := by
  obtain ⟨he,hs,hc⟩ := joint_tail N o hn w hm hw hp r old
  rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul,Nat.add_zero (jointPrice n (Arena.entries N) (bits n) (bits M) r p)] at hc
  exact ⟨he,hs,hc⟩

theorem best_le (N : Input n) (M : ℕ) (w : Rows n p) (d : Bool)
    {C : Maps n} (h : C.Valid (uniform N d)) :
    best N M w ≤ min C.volume (walks N) := by
  have hu := units_le N (fun _ => d) M w h
  cases d with
  | false => exact (min_le_right _ _).trans hu
  | true => exact (min_le_left _ _).trans hu

set_option maxHeartbeats 800000 in
theorem joint_complete (o : Order (Fin n)) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := jointWrite (complete n) M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry (complete n) w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ jointPrice n (n*(n-1)) (bits n) (bits M) r p := by
  have hu : best (complete n) M w ≤ window n (Arena.entries (complete n)) r p :=
    (min_le_left _ _).trans (complete_window M w hr)
  have h := joint_rank (complete n) o complete_loopless w hm hw (by omega) old hu
  rw [(complete_counts n).1] at h
  exact h

end DyadicRank.MomentTwin
