import MathProofs.HasseJump.ExpressionCoreGridLayers
import MathProofs.HasseJump.ExpressionCoreGridUnion

/-! # Recovering skipped levels by unions

The numerical operation has no access to the term, its phases or
its unknown optimum. It expands a single list of candidate supports.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open Finset Exterior
open Cuts.Numeric (Masks)

variable {n r i : ℕ} {D : Masks} {K : Type} {t : Term (Fin n) K}

theorem expand_le {S : Finset (Fin n)} (le : i ≤ r)
    (hit : Listed (expand n D i) S) : Listed (expand n D r) S := by
  induction le with
  | refl => exact hit
  | step _ ih => exact List.mem_append_left _ ih

theorem rebuild (le : i ≤ r) (hit : ∀ S ∈ marks r t i, Listed D S) :
    Listed (expand n D i) t.verts ∧ Guided (Listed (expand n D r)) t := by
  induction t generalizing i with
  | empty _ => exact ⟨expand_small i (by simp [Term.verts]),expand_small r (by simp)⟩
  | leaf _ _ => exact ⟨expand_small i (by simp [Term.verts]),expand_small r (by simp)⟩
  | paint _ _ _ ih | link _ _ _ ih => exact ih le hit
  | fork u v il ir =>
    rw [marks] at hit
    split at hit
    next empty =>
      obtain ⟨a,g⟩ := il le (fun S h => hit S (mem_union_left _ h))
      obtain ⟨b,w⟩ := ir le (fun S h => hit S (mem_union_right _ h))
      have root : Listed (expand n D i) (u.verts ∪ v.verts) := by
        rcases empty with h|h
        · rwa [h,empty_union]
        · rwa [h,union_empty]
      exact ⟨root,expand_le le root,g,w⟩
    next =>
      have step : advance r i ≤ r := by unfold advance; split <;> omega
      obtain ⟨a,g⟩ := il step (fun S h => hit S (mem_union_right _ (mem_union_left _ h)))
      obtain ⟨b,w⟩ := ir step (fun S h => hit S (mem_union_right _ (mem_union_right _ h)))
      have root : Listed (expand n D i) (u.verts ∪ v.verts) := by
        cases i with
        | zero => exact expand_mem _ (hit _ (mem_union_left _ (by simp)))
        | succ i => exact expand_union (r := i) a b
      exact ⟨root,expand_le le root,g,w⟩

end HasseJump.Clique.Search.Cores.Traces.Grid
