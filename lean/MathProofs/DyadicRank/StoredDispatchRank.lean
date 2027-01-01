import MathProofs.DyadicRank.StoredPivotFactor

/-! The final transcript length can be read off the selected set.
In particular the replay probe count needs no second elimination. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Matrix
open StoredPivot (run ids mat plan)
variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

theorem scan_length (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) :
    (run K R).length = (mat K R).rank := by
  obtain ⟨hu,hs⟩ := StoredPivot.run_spec K R
  let s := ids (run K R)
  have h : (mat K R).rank ≤ (Pivot.rows (mat K R) s).rank := by
    rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
    exact Submodule.finrank_mono hs
  refine le_antisymm hu ((h.trans (rank_le_card_height _)).trans ?_)
  rw [Fintype.card_coe]
  simpa only [s,ids,List.length_map] using ((run K R).map StoredPivot.Step.row).toFinset_card_le

theorem basis_length (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) :
    let s := (plan K R).ids
    (run K (fun i : s => R i.val)).length = s.card ∧ s.card = (mat K R).rank := by
  intro s
  have hh : mat K (fun i : s => R i.val) = Pivot.rows (mat K R) s := rfl
  obtain ⟨hu,he⟩ := StoredPivot.factor K R
  have hl : (mat K R).rank ≤ (Pivot.rows (mat K R) s).rank :=
    (congrArg Matrix.rank he.symm).trans_le (rank_mul_le_right _ _)
  have hd := (rank_le_card_height (Pivot.rows (mat K R) s)).trans_eq (Fintype.card_coe s)
  rw [scan_length,hh]
  exact ⟨le_antisymm hd (hu.trans hl),le_antisymm hu (hl.trans hd)⟩

end DyadicRank.StoredDispatch
