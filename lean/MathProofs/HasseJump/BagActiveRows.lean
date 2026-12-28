import MathProofs.HasseJump.BagCell

/-! # Restricting a width witness to the nonisolated vertices

Keep the original vertex numbers. Cutting ancestor pairs across the
partition preserves all Hasse edges and can only shrink the frontiers.
-/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param Finset

variable (P : Poset)

def incident (i : ℕ) : Bool :=
  let g := coverRows P.code
  (List.range P.code.N).any fun j => entry g i j || entry g j i

def vertices := (List.range P.code.N).filter (incident P)
def isolates := (List.range P.code.N).filter fun i => !(incident P i)

def support : Finset (Fin P.code.N) := univ.filter fun x => incident P x.val = true

theorem in_support (x : Fin P.code.N) :
    x ∈ support P ↔ ∃ y, HasseAdj P.code.rel x y := by
  simp only [support,mem_filter,mem_univ,true_and,incident,List.any_eq_true,List.mem_range]
  have edge (y : Fin P.code.N) :
      (entry (coverRows P.code) x.val y.val || entry (coverRows P.code) y.val x.val) = true ↔
        HasseAdj P.code.rel x y := by
    simp only [Bool.or_eq_true,entry_coverRows,coversB_eq_true,HasseAdj]
  exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,(edge ⟨j,hj⟩).mp h⟩,
    fun ⟨y,h⟩ => ⟨y.val,y.isLt,(edge y).mpr h⟩⟩

theorem endpoints {x y : Fin P.code.N} (e : HasseAdj P.code.rel x y) :
    x ∈ support P ∧ y ∈ support P :=
  ⟨(in_support P x).mpr ⟨y,e⟩,(in_support P y).mpr ⟨x,Or.symm e⟩⟩

theorem vertices_eq : vertices P = (row (support P)).map Fin.val := by
  rw [vertices,← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp [Function.comp_def,support]

theorem isolates_eq : isolates P = (row (univ \ support P)).map Fin.val := by
  rw [isolates,← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp [Function.comp_def,support]

theorem vertices_length : (vertices P).length = (support P).card := by
  rw [vertices_eq,List.length_map,row_length]

private theorem restrict_row {n : ℕ} {S D : Finset (Fin n)} (h : S ⊆ D) :
    listing (row D) S = row S := by
  simp only [row,listing,List.filter_filter]
  refine List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_
  by_cases hx : x ∈ S
  · simp [hx,h hx]
  · simp [hx]

theorem key_in {S B : Finset (Fin P.code.N)} (d : Disjoint S B)
    (sub : S ∪ B ⊆ support P) : key S B ∈ assignments (vertices P) := by
  let f : Fin P.code.N ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have eq : vertices P = (row (support P)).map f := vertices_eq P
  have m := assignments_mem (row (support P)) S B d
  rw [restrict_row (subset_union_left.trans sub),restrict_row (subset_union_right.trans sub)] at m
  rw [eq,Transport.assign]
  exact List.mem_map.mpr ⟨_,m,rfl⟩

/-- Cutting the forest is only used for completeness, never by the machine. -/
theorem separate [DecidableRel (HasseAdj P.code.rel)] {k : ℕ}
    (h : TreewidthLE (HasseAdj P.code.rel) k) :
    ∃ r, Frontier.Valid (HasseAdj P.code.rel) r k ∧
      Zone (HasseAdj P.code.rel) r k (support P) ∅ := by
  obtain ⟨D⟩ := h
  obtain ⟨a,re,tr,anti,lin,edges,small⟩ := Frontier.complete _ k D
  let r := fun x y => a x y && decide (x ∈ support P ↔ y ∈ support P)
  have iffR (x y) : r x y ↔ a x y ∧ (x ∈ support P ↔ y ∈ support P) := by
    simp only [r,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨r,⟨fun x => (iffR x x).mpr ⟨re x,Iff.rfl⟩,?_,?_,?_,?_,?_⟩,
    ⟨by simp,by simp,fun x hx y ry => ((iffR y x).mp ry).2.mpr hx,?_⟩⟩
  · intro x y z xy yz
    obtain ⟨u,hx⟩ := (iffR x y).mp xy
    obtain ⟨v,hy⟩ := (iffR y z).mp yz
    exact (iffR x z).mpr ⟨tr _ _ _ u v,hx.trans hy⟩
  · exact fun x y xy yx => anti _ _ ((iffR x y).mp xy).1 ((iffR y x).mp yx).1
  · intro x y z xy xz
    obtain ⟨u,hx⟩ := (iffR x y).mp xy
    obtain ⟨v,hz⟩ := (iffR x z).mp xz
    exact (lin _ _ _ u v).imp (fun h => (iffR y z).mpr ⟨h,hx.symm.trans hz⟩)
      (fun h => (iffR z y).mpr ⟨h,hz.symm.trans hx⟩)
  · intro x y e
    obtain ⟨hx,hy⟩ := endpoints P e
    exact (edges x y e).imp (fun h => (iffR x y).mpr ⟨h,fun _ => hy,fun _ => hx⟩)
      (fun h => (iffR y x).mpr ⟨h,fun _ => hx,fun _ => hy⟩)
  · intro x
    refine (card_le_card ?_).trans (small x)
    intro y hy
    obtain ⟨xy,h⟩ := (Frontier.mem _ _ x y).mp hy
    refine (Frontier.mem _ _ x y).mpr ⟨((iffR x y).mp xy).1,h.imp_right ?_⟩
    rintro ⟨z,zx,e⟩
    exact ⟨z,((iffR z x).mp zx).1,e⟩
  · rintro x _ y no (e|e)
    · exact (no (endpoints P e).2).elim
    · exact (no (endpoints P e).1).elim

end HasseJump.Frontier.Exact.Active
