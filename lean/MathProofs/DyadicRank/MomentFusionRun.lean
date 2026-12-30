import MathProofs.DyadicRank.MomentFusionPrice

/-! One probe and one signed computation after the comparisons.
Charge the selection passes even when capacity is insufficient. -/
noncomputable section
namespace DyadicRank.MomentFusion
open Batch (bits)
open MomentLocal (reduced)
open MomentChoice (branch request work jobs)
open MomentWire (Cells port)
open MomentReuse (Answer)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def run (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    MomentChoice.Reply n M p :=
  let G := (MomentPrune.build N M w).1
  let y := if test o N G p then rectangle N M w s else branch o G M w s
  (y.1,fee o N M w+y.2)

def demand (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  let G := reduced N M w
  if test o N G p then port n M p else request o G M p

def boundary (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  let G := reduced N M w
  if test o N G p then 0 else work o G M p

theorem run_iff (o : Order (Fin n)) (N : Input n) (w : Rows n p) (hw : ∀ j, small M (w j))
    (s : Cells) :
    (run o N M w s).1 ≠ none ↔ demand o N M w ≤ s.length := by
  have he : (MomentPrune.build N M w).1 = reduced N M w := (MomentPrune.build_spec N hw).1
  dsimp only [run,demand]
  rw [he]
  split
  · exact rectangle_iff _ _ _ _
  · exact MomentChoice.branch_iff _ _ _ _ _

def Correct (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :=
  demand o N M w ≤ s.length → Answer N M w s (boundary o N M w) (run o N M w s).1

set_option maxHeartbeats 1600000 in
theorem run_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    Correct o N M w s ∧ (run o N M w s).2 ≤ count o N M w * rate (bits n) (bits M) p := by
  let G := reduced N M w
  let z := count o N M w
  have hnz : n+1 ≤ z := by unfold z count; omega
  have hez : Arena.entries N ≤ z := by unfold z count; omega
  have hf := setup_bound o N hw hnz hez
  have hg : (MomentPrune.build N M w).1 = G := (MomentPrune.build_spec N hw).1
  have hr : reduced N M w = G := rfl
  simp only [Correct,boundary,demand,run,hg,hr]
  rw [rate,Nat.mul_add]
  by_cases h : test o N G p = true
  · have hv := (test_iff o N G p).mp h
    have hx : (plan N).volume ≤ z := by unfold z count; rw [hr,min_eq_left hv]; omega
    obtain ⟨ha,hc⟩ := rectangle_spec o N hn M w hm hw s
    simp only [ite_eq_left h]
    refine ⟨ha,(Nat.add_le_add_left hc _).trans ?_⟩
    rw [← Nat.add_assoc]
    exact Nat.add_le_add hf ((rectangle_bound N M hnz hx).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _)))
  · have hv := le_of_not_ge (mt (test_iff o N G p).mpr h)
    have hx : n+1+jobs o G p ≤ z := by unfold z count; rw [hr,min_eq_right hv]; omega
    have he : Arena.entries G ≤ Arena.entries N := MomentPrune.entries_le _ _
    have ht : Pinned.entry G w = Pinned.entry N w := MomentPrune.entry_eq N hw
    obtain ⟨ha,hc⟩ := MomentChoice.branch_spec o G (MomentPrune.loopless _ hn) M w hm hw hp s
      (he.trans hez) hx
    unfold Answer at ha
    rw [ht] at ha
    simp only [ite_eq_right h]
    exact ⟨ha,Nat.add_le_add ((Nat.le_add_right _ _).trans hf)
      (hc.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))⟩

end DyadicRank.MomentFusion
