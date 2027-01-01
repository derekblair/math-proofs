import MathProofs.DyadicRank.MomentChoiceRank
import MathProofs.DyadicRank.MomentTailUniversal

/-! Bound time in the specified charge model and the required tape
length at the same rate. The order-only regime is unconditional in
the lists and weights, subject to the usual input hypotheses. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Batch (bits)
open MomentLocal (quota reduced)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r M c : ℕ} {o : Order (Fin n)} {N : Input n} {w : Rows n p}

def Bound (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (r c : ℕ) : Prop :=
  let cost := c*quota n (Arena.entries N) r p * totalRate (bits n) (bits M) p
  3*demand o N M w+1 ≤ cost ∧
    ∀ s : Cells, ((run o N M w s).1 ≠ none ↔ demand o N M w ≤ s.length) ∧
      Correct o N M w s ∧ (run o N M w s).2 ≤ cost

theorem of_units (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (h : units o N M w ≤ c*quota n (Arena.entries N) r p) : Bound o N M w r c := by
  have ht := Nat.mul_le_mul_right (totalRate (bits n) (bits M) p) h
  refine ⟨(space_le o N hn M w hm hw hp).trans ht,fun s => ?_⟩
  obtain ⟨ha,hb⟩ := run_spec o N hn M w hm hw hp s
  exact ⟨run_iff o N w hw s,ha,hb.trans ht⟩

theorem fast (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (h : Covered o N M w r) :
    Bound o N M w r (2+3*MomentTransfer.loss (2+p)) :=
  of_units hn hm hw (by omega) (units_covered hr hp h)

theorem all_lists (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : (n-1)^2 ≤ 2*(n-1)*r + MomentGrid.rankScale r p) :
    Bound o N M w r 4 := by
  have hx := (MomentTail.window_all_iff n r p).mpr h N hn
  exact of_units hn hm hw (by omega) (units_walk hr hp
    ((MomentPrune.walks_le (MomentPrune.selected N M w) N).trans hx))

theorem half (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p) (h : n ≤ 2*r+1) :
    Bound o N M w r 4 := by
  apply all_lists o hn hm hw hr hp
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [sq,show 2*(n-1)*r = (n-1)*(2*r) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

end DyadicRank.MomentChoice
