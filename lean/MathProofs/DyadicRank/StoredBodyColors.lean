import MathProofs.DyadicRank.StoredWalkBlocks
import MathProofs.DyadicRank.StoredLiftProduct

/-! The active port rows enumerate the decoded blocks up to a permutation.
Within each row the port product follows the exact order of the fiber. -/
namespace DyadicRank.StoredBody
open StoredBit StoredWalk
variable {p : ℕ} {u : List ℕ}

theorem names_perm (hu : u ∈ partitions p) :
    (List.range (opened u)).Perm (names p u) := by
  obtain ⟨hl,hr⟩ := (mem_partitions p u).mp hu
  have hc : (List.finRange p).map (color u) = u := by
    apply List.ext_getElem (by simp [hl])
    intro i _ hi
    simp [color, hi]
  rw [names, hc]
  refine (List.perm_ext_iff_of_nodup List.nodup_range (unique_nodup u)).mpr ?_
  intro j
  rw [List.mem_range, mem_unique]
  exact ⟨Mix.opened_mem hr, Mix.below_opened⟩

theorem members_eq (hu : u.length = p) (j : ℕ) :
    StoredLift.members u (j+2) = (fiber p u j).map (fun i => i.val+2) := by
  have hr : List.range u.length = (List.finRange p).map Fin.val := by
    apply List.ext_getElem (by simp [hu])
    intros
    simp
  have he : (fun k : ℕ => u[k]? == some j) ∘ (Fin.val : Fin p → ℕ) =
      fun i => color u i == j := by
    funext i
    have hi : i.val < u.length := by rw [hu]; exact i.isLt
    simp [color, hi]
  rw [StoredLift.members, ite_eq_right (show ¬ j+2 < 2 by omega), Nat.add_sub_cancel,
    hr, List.filter_map, he, List.map_map, fiber, Function.comp_def]

end DyadicRank.StoredBody
