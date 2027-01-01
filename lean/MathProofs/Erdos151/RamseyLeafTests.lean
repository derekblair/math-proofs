import MathProofs.Erdos151.RamseyForkSlots
import MathProofs.Erdos151.RamseyMissedTests

/-! At least 128 edges and seven excess marks force a smaller
leaf group as soon as there is even one double. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks

def leafPass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  missedPass A L m t p s ∧ (256 ≤ m → s+2*t+p = 75 → t+p ≤ 26 →
    p ≤ 23 ∧ ∀ x, Fork A L x → ∃ a ∈ other (L x), (group L a).card ≤ 3)

def SparseAfterLeaf : Prop := SparseWithLayer leafPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterLeaf.reduce (test : SparseAfterLeaf) : SparseAfterMissed := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro lo excess few
    have := double_count L
    obtain ⟨d,i⟩ := card_pos.mp (show 0 < (twice L).card by omega)
    have two : (L d).card = 2 := (mem_filter.mp i).2
    obtain ⟨x,f⟩ := (previous.1.2.1 lo excess).1
    obtain ⟨a,_,room⟩ := f.leaf_room two
    have h := f.split.rows
    have small : (once L).card ≤ 23 := by
      by_contra! large
      have := h.singleton_count
      have := h.private_full (by omega) a
      omega
    exact ⟨small,fun _ g => g.leaf_room two⟩

end Erdos151.MarkSums
