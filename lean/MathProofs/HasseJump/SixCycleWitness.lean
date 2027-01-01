import MathProofs.HasseJump.SixCycle

/-! # Projecting extensions back to induced DAGs

A missing original diagonal costs at least one bump beyond the private
allowance. Projecting an arbitrary extension therefore does not increase
the additive error. On optimal extensions the projection is onto.
-/

namespace HasseJump.SixCycle
open Finset HasseTreedepth URMTreewidth

variable {V : Type*} [DecidableEq V] [Fintype V] (D : Digraph V) {w : List (Vertex D)}

theorem mem_kept (v : V) :
    v ∈ kept D w ↔ w.idxOf (.inl v,false) + 1 = w.idxOf (.inl v,true) := by
  have diag : rel D (.inl v,false) (.inl v,true) := ⟨rfl,rfl,Or.inl rfl⟩
  -- The product and DecidableEq implementations of Boolean equality agree.
  have idx (a : Vertex D) : posUnder w a = w.idxOf a := by
    unfold posUnder
    induction w with
    | nil => rfl
    | cons b l ih => simp only [List.idxOf_cons,beq_iff_eq,ih]
  simp only [kept,chosen,mem_filter,mem_univ,true_and,selOf_eq_true,diag,and_true,idx]

theorem project_extension (hw : w ∈ exts (rel D) univ) :
    IsInducedDAG D (kept D w) ∧ bumps (rel D) w ≤ (kept D w).card + 2 * D.arcs.card := by
  have pos := pos_of_mem_exts hw
  let S := selOf (rel D) (posUnder w)
  have ok : Feasible (coversB (rel D)) S :=
    selOf_feasible pos.1.1 pos.1.2.1 pos.1.2.2 pos.2
  have tails : tailsOf S = bumpSet (rel D) (posUnder w) := by
    ext x
    simp [S,mem_tailsOf,selOf_eq_true,bumpSet]
  have count : bumps (rel D) w = cardRel S := by
    rw [bumps_eq_card (mem_exts.mp hw).1 (fun x => ((mem_exts.mp hw).2.1 x).mpr (mem_univ x)),
      cardRel_eq_card_tailsOf S ok.2.1,tails]
  rw [count]
  exact ⟨chosen_dag D S ok,upper_chosen D S ok⟩

/-- The excess size of the deletion set is bounded by the excess number
of jumps. Both differences are zero for an optimum, even on empty input. -/
theorem deletion_error (hw : w ∈ exts (rel D) univ) :
    dfvs D ≤ (univ \ kept D w).card ∧
    (univ \ kept D w).card - dfvs D ≤
      jumps (R := rel D) w - (Fintype.card V + 2 * D.arcs.card + dfvs D - 1) := by
  obtain ⟨dag,bound⟩ := project_extension D hw
  have top := card_le_maxInducedDAG dag
  have size := card_le_univ (kept D w)
  have cap : maxInducedDAG D ≤ Fintype.card V := by
    obtain ⟨U,_,eq⟩ := exists_inducedDAG_eq_maxInducedDAG D
    rw [← eq]
    exact card_le_univ U
  rw [card_sdiff_of_subset (subset_univ _),card_univ,dfvs,jumps,
    length_isExt' (mem_exts.mp hw),card_univ,order_size]
  omega

theorem project_optimal (hw : w ∈ minJumpExts (R := rel D) univ) :
    IsInducedDAG D (kept D w) ∧ (kept D w).card = maxInducedDAG D := by
  obtain ⟨ext,best⟩ := mem_minJumpExts.mp hw
  obtain ⟨dag,bound⟩ := project_extension D ext
  rw [best,max_bumps] at bound
  exact ⟨dag,le_antisymm (card_le_maxInducedDAG dag) (by omega)⟩

/-- Every maximum induced DAG occurs. No injectivity of the projection
on optimal extensions is required. -/
theorem optimal_image (U : Finset V) :
    (∃ l ∈ minJumpExts (R := rel D) univ, kept D l = U) ↔
      IsInducedDAG D U ∧ U.card = maxInducedDAG D := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact project_optimal D hl
  · rintro ⟨dag,sz⟩
    obtain ⟨l,ext,sub,count⟩ := lift_induced D U dag
    have opt : l ∈ minJumpExts (R := rel D) univ := by
      refine mem_minJumpExts.mpr ⟨ext,le_antisymm (bumps_le_maxBumps ext) ?_⟩
      rwa [max_bumps,← sz]
    exact ⟨l,opt,(eq_of_subset_of_card_le sub ((project_optimal D opt).2.le.trans sz.ge)).symm⟩

end HasseJump.SixCycle
