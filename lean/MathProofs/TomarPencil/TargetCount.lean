import MathProofs.TomarPencil.BundleGraph

/-! Count the ordered targets without assuming the existence of any
spreads other than the nine specified by the fifth column. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  (S : T.Skeleton) {l m : L} {x y : P}

omit [DecidableEq L] in
theorem through_count (i : x ∈ S.K) : degree S.lines S.block x = 13 := by
  have h := sum_hits (S.lines.filter fun l => x ∈ S.block l) S.block (S.K.erase x) 3
    (fun y j => by
      simpa only [mem_filter,and_assoc] using
        S.join _ i y (mem_erase.mp j).2 (mem_erase.mp j).1.symm)
    (by
      intro l j
      obtain ⟨k,g⟩ := mem_filter.mp j
      rw [inter_erase,card_erase_of_mem (mem_inter.mpr ⟨g,i⟩),
        inter_eq_left.mpr (S.four l k).2,(S.four l k).1])
  rw [card_erase_of_mem i,S.forty] at h
  unfold degree
  omega

theorem disjoint_total (i : l ∈ S.lines) :
    (∑ m ∈ S.lines, if Disjoint (S.block l) (S.block m) then 1 else 0) = 81 := by
  have w (m) (j : m ∈ S.lines) : (S.block m ∩ S.block l).card +
      (if Disjoint (S.block l) (S.block m) then 1 else 0) = 1 + (if m = l then 3 else 0) := by
    have equiv : Disjoint (S.block l) (S.block m) ↔ (S.block m ∩ S.block l).card = 0 :=
      disjoint_comm.trans (disjoint_iff_inter_eq_empty.trans card_eq_zero.symm)
    simp only [equiv]
    by_cases n : m = l
    · subst m
      simp [(S.four _ i).1]
    have b : (S.block m ∩ S.block l).card ≤ 1 :=
      le_of_not_gt fun k => n (S.unique j i k)
    rw [ite_eq_right n]
    split <;> omega
  have t := sum_congr rfl w
  rw [sum_add_distrib,sum_add_distrib,← count_reverse,
    sum_congr rfl (fun _ k => S.through_count ((S.four _ i).2 k)),sum_const,
    (S.four _ i).1,sum_const,S.count] at t
  simp only [sum_ite_eq',ite_eq_left i,smul_eq_mul] at t
  omega

def disjointPairs := (S.lines ×ˢ S.lines).filter fun e => Disjoint (S.block e.1) (S.block e.2)

theorem disjoint_size : S.disjointPairs.card = 10530 := by
  rw [disjointPairs,card_filter,sum_product,sum_congr rfl (fun _ i => S.disjoint_total i),
    sum_const,S.count]
  decide

theorem fixed_subset (i : x ∈ S.extra) : pairsOf (S.fixedAt x) ⊆ S.disjointPairs := by
  rintro ⟨l,m⟩ h
  obtain ⟨a,b,n⟩ := pair_iff.mp h
  rcases mem_insert.mp a with rfl|a <;> rcases mem_insert.mp b with rfl|b
  · exact (n rfl).elim
  · have s := (mem_filter.mp b).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨S.axis_in,S.row_line s⟩,(S.off_axis s).symm⟩
  · have r := (mem_filter.mp a).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨S.row_line r,S.axis_in⟩,S.off_axis r⟩
  obtain ⟨r,g⟩ := mem_filter.mp a
  obtain ⟨s,k⟩ := mem_filter.mp b
  refine mem_filter.mpr ⟨mem_product.mpr ⟨S.row_line r,S.row_line s⟩,disjoint_left.mpr ?_⟩
  intro z u v
  have d := disjoint_left.mp (S.off_axis r) u
  change z ∈ S.block l at u
  change z ∈ S.block m at v
  rw [S.trace _ r] at u
  rw [S.trace _ s] at v
  obtain ⟨V,w,e,j⟩ := S.column_of (mem_sdiff.mpr ⟨(mem_inter.mp u).2,d⟩)
  exact n ((T.orthogonal _ S.column _ w e.symm _ i _ j).unique
    ⟨r,g,(mem_inter.mp u).1⟩ ⟨s,k,(mem_inter.mp v).1⟩)

theorem fixed_disjoint (i : x ∈ S.extra) (j : y ∈ S.extra) (n : x ≠ y) :
    Disjoint (pairsOf (S.fixedAt x)) (pairsOf (S.fixedAt y)) := by
  have same (l) (a : l ∈ S.fixedAt x) (b : l ∈ S.fixedAt y) : l = S.axis := by
    by_contra e
    obtain ⟨r,c⟩ := mem_filter.mp ((mem_insert.mp a).resolve_left e)
    obtain ⟨_,d⟩ := mem_filter.mp ((mem_insert.mp b).resolve_left e)
    exact n (same_symbol r S.column i j c d)
  apply disjoint_left.mpr
  rintro ⟨l,m⟩ a b
  obtain ⟨u,v,e⟩ := pair_iff.mp a
  obtain ⟨w,z,_⟩ := pair_iff.mp b
  exact e ((same l u w).trans (same m v z).symm)

theorem fixed_count (i : x ∈ S.extra) : (pairsOf (S.fixedAt x)).card = 90 := by
  obtain ⟨V,v⟩ := card_pos.mp (show 0 < S.cols.card by rw [S.cols_card]; decide)
  obtain ⟨n,c⟩ := mem_erase.mp v
  have q : S.axis ∉ T.fiber T.rows x := fun k => S.row_ne_axis (mem_filter.mp k).1 rfl
  have size : (S.fixedAt x).card = 10 := by
    change (insert S.axis (T.fiber T.rows x)).card = 10
    rw [card_insert_of_notMem q,fiber_size S.column c n.symm i]
  have t := pairs_count (S.fixedAt x)
  rw [size] at t
  omega

theorem targets_card : S.targets.card = 9720 := by
  let f := fun x => pairsOf (S.fixedAt x)
  have sub : S.extra.biUnion f ⊆ S.disjointPairs := biUnion_subset.mpr fun _ i => S.fixed_subset i
  have sep : (↑S.extra : Set P).PairwiseDisjoint f := fun _ i _ j n => S.fixed_disjoint i j n
  change (S.disjointPairs \ S.extra.biUnion f).card = 9720
  rw [card_sdiff_of_subset sub,S.disjoint_size,card_biUnion sep,
    sum_congr rfl (fun _ i => S.fixed_count i),sum_const,T.nine _ S.column]
  decide

end TomarPencil.TD.Skeleton
