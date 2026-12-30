import MathProofs.DyadicRank.StoredPivotScan

/-! Compress an arbitrary set of candidate row identifiers in the
target field. No assumption on the rank of its Gram matrix is needed. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Matrix Finset
open Pivot (space row_mem)
variable {I J : Type} [LinearOrder I] [LinearOrder J]
  [Fintype I] [Fintype J]

omit [Fintype J] in
theorem missing {K : Type} [Field K] (R : I → Finset J) :
    ∀ y, y ∉ (active R).sort (· ≤ ·) → ∀ x, ((1 : Matrix I I K) * mat K R) x y = 0 := by
  intro y hy x
  rw [mem_sort] at hy
  have h : y ∉ R x := fun he => hy (mem_biUnion.mpr ⟨x,mem_univ _,he⟩)
  simp [mat,h]

theorem run_spec (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) :
    (run K R).length ≤ (mat K R).rank ∧
    space (mat K R) ≤ space (Pivot.rows (mat K R) (ids (run K R))) := by
  simpa only [run,Matrix.one_mul] using scan_spec R _ _ (missing (K := K) R)

def keep (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) (s : Finset I) :=
  (ids (run K (fun i : s => R i.val))).image Subtype.val

omit [LinearOrder J] [Fintype I] [Fintype J] in
private theorem ids_card_le {K : Type} (w : List (Step I J K)) :
    (ids w).card ≤ w.length := by
  have h := (w.map Step.row).toFinset_card_le
  rw [List.length_map] at h
  exact h

omit [Fintype I] in
theorem keep_spec (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) (s : Finset I) :
    keep K R s ⊆ s ∧ (keep K R s).card ≤ (Pivot.rows (mat K R) s).rank ∧
    space (Pivot.rows (mat K R) s) ≤ space (Pivot.rows (mat K R) (keep K R s)) := by
  let T := fun i : s => R i.val
  obtain ⟨hl,he⟩ := run_spec K T
  refine ⟨?_,card_image_le.trans ?_,he.trans ?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact x.property
  · exact (ids_card_le (run K T)).trans hl
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact row_mem (mat K R) _ (mem_image_of_mem Subtype.val i.property)

end DyadicRank.StoredPivot
