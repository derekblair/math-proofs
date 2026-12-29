import MathProofs.DyadicRank.StoredWordPacketPrice
import Mathlib.Algebra.BigOperators.Ring.List

/-! Each batch reuses the same per-cut rows. The cost is summed
over the actual candidate sets, including the final basis scan. -/
noncomputable section
namespace DyadicRank.StoredStream
open Route (Input)
open Sparse (support)
variable {n q : ℕ} [Fact q.Prime]

def batch (N : Input n) (s t : Finset (Fin n)) (u : Finset s) :=
  (stream (fun i : u => StoredBuild.screen ((StoredBuild.prepare N).1.rows i.val.val) t)).2

theorem batch_le (N : Input n) (s t : Finset (Fin n)) (u : Finset s) :
    batch N s t u ≤ StoredPivot.batch (ZMod q) (support N s t) u * width n := by
  unfold batch
  rw [funext (prepared N s t u)]
  exact comparisons_le q _

def cutColumns (q : ℕ) [Fact q.Prime] (N : Input n) (s t : Finset (Fin n)) :=
  let a := StoredPivot.plan (ZMod q) (support N s t)
  (a.batches.map (batch N s t)).sum + batch N s t a.ids

theorem cut_le (N : Input n) (s t : Finset (Fin n)) :
    cutColumns q N s t ≤ StoredPivot.cutFee q N s t * width n := by
  let R := support N s t
  let a := StoredPivot.plan (ZMod q) R
  have h : (a.batches.map (batch N s t)).sum ≤ StoredPivot.bill (ZMod q) R a * width n := by
    rw [StoredPivot.bill,← List.sum_map_mul_right]
    exact List.sum_le_sum fun u _ => batch_le (q := q) N s t u
  refine (Nat.add_le_add h (batch_le (q := q) N s t a.ids)).trans ?_
  rw [← add_mul]
  refine Nat.mul_le_mul_right _ ?_
  exact (Nat.le_add_right _ (StoredPivot.replayFee (ZMod q) R a.ids)).trans
    (Nat.le_add_right _ _)

end DyadicRank.StoredStream
