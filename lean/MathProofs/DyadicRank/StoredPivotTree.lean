import MathProofs.DyadicRank.StoredPivotBasis

/-! Reuse the input supports at every merge. The next merge sees
at most twice the rank in the chosen characteristic. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Matrix Finset
open Pivot (space row_mem)
open Sparse (Plan)
variable {I J K : Type} [LinearOrder I] [LinearOrder J]

def tree (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) : ℕ → List I → Plan I
  | 0, vs => ⟨keep K R vs.toFinset,[vs.toFinset]⟩
  | d+1, vs =>
    let a := tree K R d (left vs)
    let b := tree K R d (right vs)
    let t := a.ids ∪ b.ids
    ⟨keep K R t,t :: (a.batches ++ b.batches)⟩

omit [LinearOrder J] in
theorem join_space [Field K] (A : Matrix I J K) (s t : Finset I) :
    space (Pivot.rows A (s ∪ t)) = space (Pivot.rows A s) ⊔ space (Pivot.rows A t) := by
  have hm {u v : Finset I} (h : u ⊆ v) : space (Pivot.rows A u) ≤ space (Pivot.rows A v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact row_mem A _ (h i.property)
  refine le_antisymm ?_ (sup_le (hm subset_union_left) (hm subset_union_right))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases mem_union.mp i.property with h|h
  · exact Submodule.mem_sup_left (row_mem A _ h)
  · exact Submodule.mem_sup_right (row_mem A _ h)

variable [Fintype I] [Fintype J]

theorem tree_spec (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) (d : ℕ)
    (vs : List I) :
    (tree K R d vs).ids ⊆ vs.toFinset ∧ (tree K R d vs).ids.card ≤ (mat K R).rank ∧
    space (Pivot.rows (mat K R) vs.toFinset) ≤ space (Pivot.rows (mat K R) (tree K R d vs).ids) := by
  induction d generalizing vs with
  | zero =>
    obtain ⟨hs,hc,he⟩ := keep_spec K R vs.toFinset
    exact ⟨hs,hc.trans (rank_submatrix_le _ _ _),he⟩
  | succ d ih =>
    obtain ⟨ha,_,hl⟩ := ih (left vs)
    obtain ⟨hb,_,hr⟩ := ih (right vs)
    obtain ⟨hs,hc,he⟩ := keep_spec K R ((tree K R d (left vs)).ids ∪
      (tree K R d (right vs)).ids)
    refine ⟨hs.trans ((union_subset_union ha hb).trans (Sparse.partition vs).subset),
      hc.trans (rank_submatrix_le _ _ _),le_trans ?_ he⟩
    rw [← Sparse.partition vs,join_space,join_space]
    exact sup_le_sup hl hr

end DyadicRank.StoredPivot
