import MathProofs.TomarPencil.Extension

/-! The 36 affine symbols exhaust the arc off the axis. Every off-axis
nontransversal block has a triple in one column. A spread's six transversal
rows leave exactly three symbols of each affine column unused. -/
namespace TomarPencil.TD
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
variable {x y : P} {U : Finset P} {l m : L}

namespace Skeleton
variable (S : T.Skeleton)

omit [DecidableEq L] in
theorem column_of (hy : y ∈ S.K \ S.block S.axis) :
    ∃ U ∈ T.columns, U ≠ S.extra ∧ y ∈ U := by
  let C := T.columns.erase S.extra
  have sub : C.biUnion id ⊆ S.K \ S.block S.axis := by
    intro z hz
    obtain ⟨V,hv,b⟩ := mem_biUnion.mp hz
    exact (S.affine _ (mem_erase.mp hv).2 (mem_erase.mp hv).1).1 b
  have sep : (↑C : Set (Finset P)).PairwiseDisjoint id := by
    intro V hv W hw ne
    exact disjoint_left.mpr fun _ a b =>
      ne (T.separate _ (mem_erase.mp hv).2 _ (mem_erase.mp hw).2 _ a b)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_sdiff_of_subset (S.four _ S.axis_in).2,S.forty,(S.four _ S.axis_in).1,
      card_biUnion sep,sum_congr rfl (show ∀ V ∈ C, (id V).card = 9 from
        fun _ h => T.nine _ (mem_erase.mp h).2),sum_const]
    unfold C
    rw [card_erase_of_mem S.column,T.five]
    decide)
  obtain ⟨V,hv,b⟩ := mem_biUnion.mp (show y ∈ C.biUnion id by rw [eq]; exact hy)
  exact ⟨V,(mem_erase.mp hv).2,(mem_erase.mp hv).1,b⟩

omit [DecidableEq L] in
theorem unique (hl : l ∈ S.lines) (hm : m ∈ S.lines) (k : 1 < (S.block l ∩ S.block m).card) :
    l = m := by
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp k
  obtain ⟨i,j⟩ := mem_inter.mp ha
  obtain ⟨r,s⟩ := mem_inter.mp hb
  have sub := (S.four _ hl).2
  exact (S.join _ (sub i) _ (sub r) n).unique ⟨hl,i,r⟩ ⟨hm,j,s⟩

omit [DecidableEq L] in
theorem meets (hl : l ∈ S.lines) (ne : l ≠ S.axis) (h : l ∉ T.rows) :
    (S.block l ∩ S.block S.axis).card = 1 := by
  have t : ¬ Disjoint (S.block l) (S.block S.axis) := fun d =>
    h (by rw [S.trans]; exact mem_filter.mpr ⟨hl,d⟩)
  exact le_antisymm (le_of_not_gt (fun k => ne (S.unique hl S.axis_in k)))
    (card_pos.mpr (not_disjoint_iff_nonempty_inter.mp t))

omit [DecidableEq L] in
theorem triple (hl : l ∈ S.lines) (ne : l ≠ S.axis) (h : l ∉ T.rows)
    (hu : U ∈ T.columns) (nu : U ≠ S.extra) (b : y ∈ S.block l) (a : y ∈ U) :
    (S.block l ∩ U).card = 3 := by
  have k := S.meets hl ne h
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (S.block l ∩ S.block S.axis).card by rw [k]; decide)
  obtain ⟨d,e⟩ := mem_inter.mp hz
  obtain ⟨sub,close⟩ := S.affine _ hu nu
  have t := close _ hl (one_lt_card.mpr ⟨y,mem_inter.mpr ⟨b,mem_union_right _ a⟩,z,
    mem_inter.mpr ⟨d,mem_union_left _ e⟩,fun eq => (mem_sdiff.mp (sub a)).2 (eq.symm ▸ e)⟩)
  have eq : S.block l ∩ U = S.block l \ S.block S.axis := by
    ext w
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun ⟨i,j⟩ => ⟨i,(mem_sdiff.mp (sub j)).2⟩,fun ⟨i,j⟩ =>
      ⟨i,(mem_union.mp (t i)).resolve_left j⟩⟩
  have v := card_sdiff_add_card_inter (S.block l) (S.block S.axis)
  rw [(S.four _ hl).1,k] at v
  rw [eq]; omega

omit [DecidableEq L] in
theorem row_hit (hl : l ∈ T.rows) (hu : U ∈ T.columns) (nu : U ≠ S.extra) :
    (S.block l ∩ U).card = 1 := by
  have sub : U ⊆ S.K := Subset.trans (S.affine _ hu nu).1 sdiff_subset
  rw [S.trace _ hl,inter_assoc,inter_eq_right.mpr sub,T.one _ hl _ hu]

def unused (R : Finset L) (U : Finset P) := U \ R.biUnion S.block

end Skeleton

namespace Extension
variable (E : T.Extension)

def six (x : P) := E.spread x ∩ T.rows

theorem disjoint (hx : x ∈ E.indices) (hl : l ∈ E.spread x) (hm : m ∈ E.spread x) (n : l ≠ m) :
    Disjoint (E.block l) (E.block m) := by
  apply disjoint_left.mpr
  intro z a b
  exact n ((E.partition _ hx _ ((E.four _ ((E.size _ hx).2 hl)).2 a)).unique ⟨hl,a⟩ ⟨hm,b⟩)

theorem missing_three (hx : x ∈ E.indices) (nx : x ∉ E.extra)
    (hu : U ∈ T.columns) (nu : U ≠ E.extra) :
    (E.unused (E.six x) U).card = 3 := by
  let R := E.six x
  have sep : (↑R : Set L).PairwiseDisjoint (fun l => E.block l ∩ U) := by
    intro i hi j hj n
    exact Disjoint.mono inter_subset_left inter_subset_left
      (E.disjoint hx (mem_inter.mp hi).1 (mem_inter.mp hj).1 n)
  have eq : U ∩ R.biUnion E.block = R.biUnion (fun l => E.block l ∩ U) := by
    ext z
    simp only [mem_inter,mem_biUnion]
    grind
  have k := card_sdiff_add_card_inter U (R.biUnion E.block)
  have one (l) (hl : l ∈ R) := E.toSkeleton.row_hit (mem_inter.mp hl).2 hu nu
  have sz : R.card = 6 := (E.remaining _ hx nx).2
  rw [eq,card_biUnion sep,sum_congr rfl one,sum_const,sz,T.nine _ hu,smul_eq_mul] at k
  change (U \ R.biUnion E.block).card = 3
  omega

end Extension
end TomarPencil.TD
