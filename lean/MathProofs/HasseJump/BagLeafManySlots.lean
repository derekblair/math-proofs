import MathProofs.HasseJump.BagLeafCompact

/-! # Number of slots in generated profiles

Bound the expanded list of positions of every generated head, before
any tests on the local graph. Dummy children under a run count as
positions too. A single inactive slot is included in the final list.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Interior Interior.Edit Slack

variable {n μ j d : ℕ} {c : Config n} {p : Head n} {C : Area n}

theorem segment_parts (C : Area n) (s t : Target n) (w : List ℕ) :
    (parts (segment C s t w)).length ≤
      (parts s).length + (parts t).length + 2*w.length + 1 := by
  induction w with
  | nil => simp only [segment,parts,List.length_cons,List.length_append,List.length_nil]; omega
  | cons x w ih =>
    cases w with
    | nil => simp only [segment,parts,List.length_cons,List.length_append,List.length_nil]; omega
    | cons y ys =>
      rw [segment,parts,List.length_cons,List.length_append,parts]
      simp only [List.length_cons,List.length_nil] at ih ⊢
      omega

theorem generate_parts (cheap : Cheap c μ) (sub : C ⊆ c.outgoing)
    (m : p ∈ generate c j C d) :
    (parts p.target).length ≤ d * (8*μ+8) := by
  induction j generalizing C d p with
  | zero => simp [generate] at m
  | succ j ih =>
    cases d with
    | zero => simp [generate] at m
    | succ d =>
      rw [generate,stage] at m
      rw [Nat.succ_mul]
      rcases List.mem_append.mp m with h | g
      · rcases List.mem_append.mp h with z | z
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
          change 1 ≤ _
          omega
        obtain ⟨E,e,r⟩ := List.mem_flatMap.mp z
        exact (ih (move_sub sub e) r).trans (Nat.le_add_right _ _)
      obtain ⟨w,wg,h⟩ := List.mem_flatMap.mp g
      rw [groups,mem_sort] at wg
      have len := sparse_length wg
      have small := cheap C sub
      rcases List.mem_append.mp h with z | z
      · obtain ⟨l,lm,rfl⟩ := List.mem_map.mp z
        have hl := ih sub lm
        refine (segment_parts C l.target (.tip ∅ 0) w).trans ?_
        rw [parts,List.length_cons,List.length_nil]
        omega
      obtain ⟨k,km,hk⟩ := List.mem_flatMap.mp z
      have kd : k ≤ d := Nat.le_of_lt_succ (List.mem_range.mp km)
      obtain ⟨l,lm,r⟩ := List.mem_flatMap.mp hk
      obtain ⟨b,bm,rfl⟩ := List.mem_map.mp r
      have both := Nat.add_le_add (ih sub lm) (ih sub bm)
      rw [← Nat.add_mul,Nat.add_sub_of_le kd] at both
      exact (segment_parts C l.target b.target w).trans (by omega)

theorem slots_bound (cheap : Cheap c μ) (m : p ∈ heads c) :
    (slots p.target).length ≤ budget c.outgoing * (8*μ+8) + 1 := by
  rw [slots,List.length_cons,List.length_map]
  exact Nat.succ_le_succ (generate_parts cheap (empty_subset _) m)

/-- A slot travels with its entire incoming record. Count duplicates
from different scripts and repeated subtrees separately. -/
def choices (c : Config n) :=
  (heads c).flatMap fun h => (slots h.target).map fun z => (h,z)

theorem mem_choices {z : Slot n} :
    (p,z) ∈ choices c ↔ p ∈ heads c ∧ z ∈ slots p.target := by
  simp [choices]

theorem choices_bound (cheap : Cheap c μ) :
    (choices c).length ≤ Interior.Edit.base c.outgoing μ ^ budget c.outgoing *
      (budget c.outgoing * (8*μ+8) + 1) := by
  unfold choices
  refine (flat_bound (heads c) (fun h => (slots h.target).map fun z => (h,z))
    (budget c.outgoing * (8*μ+8) + 1) ?_).trans (Nat.mul_le_mul_right _ (heads_bound cheap))
  intro h m
  rw [List.length_map]
  exact slots_bound cheap m

end HasseJump.Frontier.Detour.Leaf.Port.Many
