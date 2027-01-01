import MathProofs.HasseJump.SignedSccGraph

/-! # A topological number distinguishing the strong components

The number of predecessors increases strictly on leaving a component.
The low digit separates incomparable components with the same count.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram Relation
open Targets (Source)

variable (x : Source)

def label (i : ℕ) := (past x i).length * x.1.code.N + representative x i

variable (a b : Fin x.1.code.N)

theorem past_sub (h : Reach x a b) : (past x a.val).toFinset ⊆ (past x b.val).toFinset := by
  intro i m
  have hi := List.mem_toFinset.mp m
  let c : Fin x.1.code.N := ⟨i,List.mem_range.mp (List.mem_filter.mp hi).1⟩
  exact List.mem_toFinset.mpr ((past_iff x b c).mpr
    (TransGen.trans ((past_iff x a c).mp hi) h))

theorem past_card : (past x a.val).toFinset.card = (past x a.val).length :=
  List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)

theorem past_strict (h : Reach x a b) (g : ¬ Reach x b a) :
    (past x a.val).length < (past x b.val).length := by
  rw [← past_card x a,← past_card x b]
  refine Finset.card_lt_card ⟨past_sub x a b h,fun sub => g ?_⟩
  have m := List.mem_toFinset.mpr ((past_iff x b b).mpr (reflexive x b))
  exact (past_iff x a b).mp (List.mem_toFinset.mp (sub m))

theorem label_lt (h : (past x a.val).length < (past x b.val).length) :
    label x a.val < label x b.val := by
  have le := Nat.mul_le_mul_right x.1.code.N (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at le
  have small := representative_lt x a
  unfold label
  omega

theorem same_iff : label x a.val = label x b.val ↔ Reach x a b ∧ Reach x b a := by
  constructor
  · intro eq
    have len : (past x a.val).length = (past x b.val).length :=
      le_antisymm (le_of_not_gt fun h => (label_lt x b a h).ne eq.symm)
        (le_of_not_gt fun h => (label_lt x a b h).ne eq)
    rw [label,label,len] at eq
    exact (representative_iff x a b).mp (Nat.add_left_cancel eq)
  · rintro ⟨h,g⟩
    have l := Finset.card_le_card (past_sub x a b h)
    have r := Finset.card_le_card (past_sub x b a g)
    have len := le_antisymm l r
    rw [past_card,past_card] at len
    rw [label,label,len,(representative_iff x a b).mpr ⟨h,g⟩]

theorem along_reach (h : Reach x a b) : label x a.val ≤ label x b.val := by
  by_cases g : Reach x b a
  · exact ((same_iff x a b).mpr ⟨h,g⟩).le
  exact (label_lt x a b (past_strict x a b h g)).le

theorem mono (h : x.1.code.rel a b) : label x a.val ≤ label x b.val :=
  along_reach x a b (forward x a b h)

theorem tie (h : Covers x.1.code.rel a b) (g : 0 ≤ wt x (a,b)) :
    label x a.val = label x b.val :=
  (same_iff x a b).mpr ⟨forward x a b h.1,backward x a b h g⟩

end HasseJump.Clique.Active.Scc
