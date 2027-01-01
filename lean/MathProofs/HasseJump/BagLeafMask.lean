import MathProofs.HasseJump.BagLeafInterior
import Mathlib.Data.List.Sublists

/-! # Listing subsets using only the names in the supplied set -/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset

variable {n : ℕ} {S C : Area n}

def masks (S : Area n) := (S.sort (· ≤ ·)).sublists.map List.toFinset

theorem mem_masks : C ∈ masks S ↔ C ⊆ S := by
  constructor
  · intro h
    obtain ⟨xs,m,rfl⟩ := List.mem_map.mp h
    intro x mx
    exact (mem_sort _).mp ((List.mem_sublists.mp m).subset (List.mem_toFinset.mp mx))
  intro sub
  refine List.mem_map.mpr ⟨(S.sort (· ≤ ·)).filter (fun x => decide (x ∈ C)),
    List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext x
  simp only [List.mem_toFinset,List.mem_filter,mem_sort,decide_eq_true_eq]
  exact ⟨And.right,fun m => ⟨sub m,m⟩⟩

theorem masks_length (S : Area n) : (masks S).length = 2^S.card := by
  rw [masks,List.length_map,List.length_sublists,length_sort]

end HasseJump.Frontier.Detour.Leaf.Port
