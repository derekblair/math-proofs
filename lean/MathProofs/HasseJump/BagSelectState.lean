import MathProofs.HasseJump.BagSelectRules

/-! # A sufficient statistic for a partial colouring

The powerset definition of a trace appears in the specification on
large regions. The transition needs only the two stored trace sets.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset

variable {n : ℕ} {G H : Graph n} {V W U C A B : Area n} {p : Query n} {z : Triple n}

structure State (n : ℕ) where
  marks : Triple n
  good : Bool
  size : Tally n
  outside : Tally n
  first : Tally n
  second : Tally n
  xs : Traces n
  ys : Traces n
  deriving DecidableEq

def summary (G : Graph n) (V A U C : Area n) (p : Query n) (z : Triple n) : State n :=
  ⟨mask A z,decide (Legal G V U p z),tally A (z.1 ∩ V),tally A ((z.1 \ C) ∩ V),
    tally A (hits G z.1 z.2.1),tally A (hits G z.1 z.2.2),
    traces G A (z.2.1 ∩ V),traces G A (z.2.2 ∩ V)⟩

def agree (A B : Area n) (l r : State n) : Bool :=
  decide (mask (A ∩ B) l.marks = mask (A ∩ B) r.marks)

def merge (A B : Area n) (l r : State n) : State n :=
  ⟨l.marks,l.good && r.good,addMarks A l.size r.size,addMarks A l.outside r.outside,
    addMarks A l.first r.first,addMarks A l.second r.second,
    joinTraces A (A ∩ B) l.xs r.xs,joinTraces A (A ∩ B) l.ys r.ys⟩

theorem summary_local (g : Supported G V) (av : A ⊆ V) :
    summary G V A U C p (mask V z) = summary G V A U C p z := by
  have outside : ((z.1 ∩ V) \ C) ∩ V = (z.1 \ C) ∩ V := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  simp only [summary,mask_sub av,legal_local g]
  simp only [mask,outside,hits_local g,inter_assoc,inter_self]

theorem common (av : A ⊆ V) (bw : B ⊆ W) (left : V ∩ W ⊆ A)
    (right : V ∩ W ⊆ B) : A ∩ B = V ∩ W :=
  Subset.antisymm (inter_subset_inter av bw) (subset_inter left right)

theorem agree_iff (av : A ⊆ V) (bw : B ⊆ W) (left : V ∩ W ⊆ A)
    (right : V ∩ W ⊆ B) (x y : Triple n) :
    agree A B (summary G V A U C p x) (summary H W B U C p y) = true ↔
      mask (V ∩ W) x = mask (V ∩ W) y := by
  rw [agree,decide_eq_true_eq]
  change mask (A ∩ B) (mask A x) = mask (A ∩ B) (mask B y) ↔ _
  rw [mask_sub inter_subset_left,mask_sub inter_subset_right,common av bw left right]

theorem merge_summary (g : Supported G V) (h : Supported H W)
    (av : A ⊆ V) (bw : B ⊆ W) (left : V ∩ W ⊆ A) (right : V ∩ W ⊆ B) :
    merge A B (summary G V A U C p (mask V z)) (summary H W B U C p (mask W z)) =
      summary (edgeOr G H) (V ∪ W) A U C p z := by
  rw [summary_local g av,summary_local h bw]
  have good : (decide (Legal G V U p z) && decide (Legal H W U p z)) =
      decide (Legal (edgeOr G H) (V ∪ W) U p z) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,legal_join]
  simp only [merge,summary,good,addMarks_inter left right av,hits_join g h av left right,
    joinTraces_eq g h av bw left right]

end HasseJump.Frontier.Detour.Select.Colour
