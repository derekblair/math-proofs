import MathProofs.DyadicRank.MomentRediscoverSelect

/-! Bound the selected computation against the four-way minimum.
The fixed part of the rectangle price already fits the old setup. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Batch (bits)
open MomentChoice (jobs)
open MomentLocal (reduced)
open MomentWire (Cells port)
open MomentReuse (Answer)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

theorem open_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (h : choose o N M w = true) :
    (panel (reduced N M w)).volume ≤ units o N M w := by
  have hv := (prefer_iff o N (reduced N M w) p).mp h
  dsimp only [units]
  rw [min_eq_left hv]
  exact Nat.le_add_left _ _

theorem fallback_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (h : ¬ choose o N M w = true) :
    units o N M w = MomentFusion.count o N M w := by
  have hv := le_of_not_ge (mt (prefer_iff o N (reduced N M w) p).mpr h)
  dsimp only [units,MomentFusion.count]
  rw [min_eq_right hv]

set_option maxHeartbeats 1600000 in
theorem solve_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    (request o N M w ≤ s.length → Answer N M w s (boundary o N M w) (solve o N M w s).1) ∧
      (solve o N M w s).2 ≤ units o N M w * MomentFusion.rate (bits n) (bits M) p := by
  by_cases h : choose o N M w = true
  · let G := reduced N M w
    obtain ⟨ha,hc⟩ := deliver_spec (panel G) o G (sound G) (MomentPrune.loopless _ hn) M w hm hw s
    have he : Pinned.entry G w = Pinned.entry N w := MomentPrune.entry_eq N hw
    unfold Answer at ha
    rw [he] at ha
    obtain ⟨hu,hv⟩ := base o N M w
    have hf := MomentFusion.setup_bound o N hw hu hv
    have ht := variable_bound G M p hu (open_le o N M w h)
    rw [request,boundary,ite_eq_left h,ite_eq_left h,on_open o N M w s h,MomentFusion.rate,Nat.mul_add]
    refine ⟨ha,(Nat.add_le_add_left hc _).trans ?_⟩
    rw [← Nat.add_assoc]
    exact Nat.add_le_add hf (ht.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
  · rw [request,boundary,ite_eq_right h,ite_eq_right h,fallback o N w hw s h,fallback_eq o N M w h]
    exact MomentFusion.run_spec o N hn M w hm hw hp s

theorem request_le (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    request o N M w ≤ units o N M w *
      (MomentLocal.ioRate (bits n) (bits M) p + MomentChoice.totalRate (bits n) (bits M) p) := by
  rw [request]
  split
  · rw [Nat.mul_add]
    exact ((MomentWire.port_le n M p).trans (MomentLocal.io_le (base o N M w).1 _ _ _)).trans
      (Nat.le_add_right _ _)
  next h =>
    rw [fallback_eq o N M w h]
    exact MomentFusion.space_le o N hn M w hm hw hp

end DyadicRank.MomentRediscover
