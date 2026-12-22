import MathProofs.TomarPencil.Painted

/-! A surviving candidate partitions the forty points, so its four added
blocks must use all four affine columns and all four axis points. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
variable (S : T.Skeleton) {R : Finset L} {U V Y : Finset P} {l m : L} {a b : P}

theorem row_set (hr : R ∈ S.candidates) : R ⊆ T.rows ∧ R.card = 6 :=
  mem_powersetCard.mp (mem_filter.mp hr).1

theorem subset_complete (hr : R ∈ S.candidates) : S.complete R ⊆ S.lines := by
  intro l hl
  rcases mem_union.mp hl with h | h
  · exact S.row_line ((S.row_set hr).1 h)
  exact (mem_filter.mp h).1

theorem apart_complete (hr : R ∈ S.candidates) {l m : L} (hl : l ∈ S.complete R)
    (hm : m ∈ S.complete R) (n : l ≠ m) : Disjoint (S.block l) (S.block m) :=
  (mem_filter.mp (mem_sdiff.mp ((mem_filter.mp hr).2.2
    (pair_iff.mpr ⟨hl,hm,n⟩))).1).2

theorem complete_partition (hr : R ∈ S.candidates) :
    (S.complete R).biUnion S.block = S.K := by
  have h : (↑(S.complete R) : Set L).PairwiseDisjoint S.block := by
    intro i hi j hj n
    exact S.apart_complete hr hi hj n
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨l,hl,i⟩ := mem_biUnion.mp hx
    exact (S.four l (S.subset_complete hr hl)).2 i
  rw [card_biUnion h,sum_congr rfl (fun l hl => (S.four _ (S.subset_complete hr hl)).1),
    sum_const,(mem_filter.mp hr).2.1,S.forty]
  decide

theorem one_per_column (hr : R ∈ S.candidates) (u : U ∈ S.cols) :
    ∃ a ∈ S.axisPts, ∃ l ∈ S.complete R, l ∈ S.bundle U a := by
  have hit : ∑ l ∈ R, (S.block l ∩ U).card = 6 := by
    rw [sum_congr rfl (fun l hl => S.row_hit ((S.row_set hr).1 hl)
        (mem_erase.mp u).2 (mem_erase.mp u).1),
      sum_const,(S.row_set hr).2]; decide
  have cut : (U ∩ R.biUnion S.block).card ≤ 6 := by
    rw [show U ∩ R.biUnion S.block = R.biUnion (fun l => S.block l ∩ U) by
      ext x; simp only [mem_biUnion,mem_inter]; grind,← hit]
    exact card_biUnion_le
  have sub : ¬ U ⊆ R.biUnion S.block := by
    intro e
    rw [inter_eq_left.mpr e,T.nine _ (mem_erase.mp u).2] at cut
    contradiction
  obtain ⟨y,i,j⟩ := not_subset.mp sub
  have k := (mem_sdiff.mp (S.subset u i)).1
  rw [← S.complete_partition hr] at k
  obtain ⟨l,hl,w⟩ := mem_biUnion.mp k
  obtain ⟨r,n,t,_⟩ := mem_filter.mp ((mem_union.mp hl).resolve_left
    (fun h => j (mem_biUnion.mpr ⟨l,h,w⟩)))
  obtain ⟨a,v⟩ := card_pos.mp (show 0 < (S.block l ∩ S.axisPts).card by
    unfold axisPts; rw [S.meets r n t]; decide)
  exact ⟨a,(mem_inter.mp v).2,l,hl,mem_filter.mpr
    ⟨r,n,(mem_inter.mp v).1,y,mem_inter.mpr ⟨w,i⟩⟩⟩

theorem split_blocks (u : U ∈ S.cols) (v : V ∈ S.cols) (n : U ≠ V)
    (ha : a ∈ S.axisPts)
    (hl : l ∈ S.bundle U a) (hm : m ∈ S.bundle V b) : l ≠ m := by
  rintro rfl
  obtain ⟨x,k⟩ := (mem_filter.mp hm).2.2.2
  obtain ⟨i,j⟩ := mem_inter.mp k
  have r := (S.in_bundle u ha hl).2.2.2.1
    (mem_sdiff.mpr ⟨i,(mem_sdiff.mp (S.subset v j)).2⟩)
  exact disjoint_left.mp (S.diff u v n) r j

theorem split_axis (hr : R ∈ S.candidates) (u : U ∈ S.cols) (v : V ∈ S.cols) (n : U ≠ V)
    (ha : a ∈ S.axisPts) (hb : b ∈ S.axisPts)
    (i : l ∈ S.complete R) (hl : l ∈ S.bundle U a)
    (j : m ∈ S.complete R) (hm : m ∈ S.bundle V b) : a ≠ b := by
  rintro rfl
  exact disjoint_left.mp (S.apart_complete hr i j (S.split_blocks u v n ha hl hm))
    (mem_filter.mp hl).2.2.1 (mem_filter.mp hm).2.2.1

theorem residue (A : T.Subarray S.extra Y) (hr : R ∈ S.candidates) :
    (∑ l ∈ S.complete R \ R, S.weight Y l) % 3 = 0 := by
  have d : (↑(S.complete R) : Set L).PairwiseDisjoint (fun l => S.block l ∩ S.painted Y) := by
    intro i hi j hj n
    exact Disjoint.mono inter_subset_left inter_subset_left (S.apart_complete hr hi hj n)
  have eq : (S.complete R).biUnion (fun l => S.block l ∩ S.painted Y) = S.painted Y := by
    ext x
    constructor
    · intro hx
      obtain ⟨l,_,h⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp h).2
    intro hx
    have k := (mem_sdiff.mp (mem_inter.mp hx).1).1
    rw [← S.complete_partition hr] at k
    obtain ⟨l,hl,i⟩ := mem_biUnion.mp k
    exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨i,hx⟩⟩
  have s : ∑ l ∈ S.complete R, S.weight Y l = 12 := by
    unfold weight
    rw [← card_biUnion d,eq,S.paint_size A]
  have r : (∑ l ∈ R, S.weight Y l) = 3 * (∑ l ∈ R, S.weight Y l / 3) + R.card := by
    have f (l) (hl : l ∈ R) : S.weight Y l = 3 * (S.weight Y l / 3) + 1 := by
      have := S.row_mod A ((S.row_set hr).1 hl)
      omega
    rw [sum_congr rfl f,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one]
  have t := sum_sdiff (f := S.weight Y) (show R ⊆ S.complete R from subset_union_left)
  rw [s,r,(S.row_set hr).2] at t
  omega

end TomarPencil.TD.Skeleton
