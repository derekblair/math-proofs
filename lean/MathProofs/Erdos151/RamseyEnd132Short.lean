import MathProofs.Erdos151.RamseyEnd132Prices

/-! Two six-rows force three doubles using only short marks. Rows
of length seven or eight need at least six different doubles between
them, so eight doubles do not suffice. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen
namespace End132

variable {A : SimpleGraph Point} {L : Point → Label} {a : Fin 6}

private theorem Data.lengths (d : Data A L) :
    2 ≤ (longerRows L).card ∧ (longerRows L).card + (missed L).card ≤ 3 := by
  have bound (i : Fin 6) (_ : i ∈ univ) :
      6 + (if i ∈ longerRows L then 1 else 0) + (if i ∈ tall L then 1 else 0)
        = (row L i).card := by
    have := d.long i
    have := d.rows.thin.cap _ (subset_univ _) (d.rows.row_ind i)
    simp only [longerRows,tall,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have count := sum_congr rfl bound
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← card_filter,filter_mem_eq_inter,univ_inter,Frozen.sum_rows,d.marks] at count
  have one (i) (m : i ∈ tall L) : (univ \ (row L i).biUnion L).card ≤ 1 := by
    have high : 8 ≤ (row L i).card := (mem_filter.mp m).2
    have := d.rows.marks _ (d.rows.row_ind i)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have cap : (missed L).card ≤ (tall L).card * 1 :=
    card_biUnion_le_card_mul (tall L) (fun i => univ \ (row L i).biUnion L) 1 one
  have := tall_count d.long
  have := d.marks
  omega

private theorem Data.reserve (d : Data A L) :
    ∃ U ⊆ twice L, 3 ≤ U.card ∧ ∀ z ∈ U, Disjoint (longerRows L) (L z) := by
  obtain ⟨w,groups⟩ := d.rows.short_group d.singles
  let bad := insert w (longerRows L ∪ missed L)
  have count : 1 < (univ \ bad).card := by
    have := card_union_le (longerRows L) (missed L)
    have := card_insert_le w (longerRows L ∪ missed L)
    have := d.lengths
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    unfold bad
    omega
  have good (i) (m : i ∈ univ \ bad) :
      (through L i).card = 2 ∧ ∀ z ∈ through L i, Disjoint (longerRows L) (L z) := by
    have out := (mem_sdiff.mp m).2
    simp only [bad,mem_insert,mem_union,not_or] at out
    have full := groups.2 i out.1
    have six : (row L i).card = 6 := by
      have := d.long i
      by_contra ne
      exact out.2.1 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    refine ⟨by have := d.size i; omega,?_⟩
    intro z j
    obtain ⟨b,ne,lab⟩ := pair_at j
    have eq := d.partner six full out.2.2 j ne lab
    rw [lab]
    apply disjoint_left.mpr
    intro k u v
    have big : 7 ≤ (row L k).card := (mem_filter.mp u).2
    rcases mem_insert.mp v with rfl|r
    · omega
    rw [mem_singleton.mp r] at big
    omega
  obtain ⟨i,m,j,k,ne⟩ := one_lt_card.mp count
  refine ⟨through L i ∪ through L j,union_subset (filter_subset _ _) (filter_subset _ _),?_,?_⟩
  · have := card_union_add_card_inter (through L i) (through L j)
    have := d.overlap ne.symm
    have := (good i m).1
    have := (good j k).1
    omega
  intro z u
  exact (mem_union.mp u).elim ((good i m).2 z) ((good j k).2 z)

private theorem Data.demand (d : Data A L) :
    2*(longerRows L).card + 3 ≤ ∑ i ∈ longerRows L, (through L i).card := by
  have each (i : Fin 6) (_ : i ∈ univ) :
      (row L i).card + 2*(if i ∈ longerRows L then 1 else 0) ≤
        6 + (if i ∈ longerRows L then (through L i).card else 0) := by
    have := d.rows.private_cap i
    have := d.size i
    simp only [longerRows,mem_filter,mem_univ,true_and]
    split <;> omega
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    Frozen.sum_rows,d.marks] at total
  omega

private theorem Data.too_few (d : Data A L) : False := by
  obtain ⟨U,sub,three,out⟩ := d.reserve
  let S := longerRows L
  let F := (twice L).filter fun z => L z ⊆ S
  have inc : F.image L ⊆ S.powersetCard 2 := by
    intro K m
    obtain ⟨z,j,rfl⟩ := mem_image.mp m
    exact mem_powersetCard.mpr ⟨(mem_filter.mp j).2,(mem_filter.mp (mem_filter.mp j).1).2⟩
  have inj : Set.InjOn L ↑F := fun _ i _ j => d.inj (mem_filter.mp i).1 (mem_filter.mp j).1
  have cap := card_le_card inc
  rw [card_image_of_injOn inj,card_powersetCard] at cap
  have each (z) (j : z ∈ twice L) :
      (∑ i ∈ S, if i ∈ L z then 1 else 0) + (if z ∈ U then 1 else 0) ≤
        1 + (if z ∈ F then 1 else 0) := by
    rw [← card_filter,filter_mem_eq_inter]
    by_cases m : z ∈ U
    · rw [disjoint_iff_inter_eq_empty.mp (out z m),card_empty]
      split_ifs <;> omega
    have two : (L z).card = 2 := (mem_filter.mp j).2
    have small := card_le_card (show S ∩ L z ⊆ L z from inter_subset_right)
    rw [if_neg m]
    by_cases full : z ∈ F
    · rw [if_pos full]; omega
    rw [if_neg full]
    by_contra! big
    have eq : S ∩ L z = L z := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact full (mem_filter.mpr ⟨j,eq.symm.subset.trans inter_subset_left⟩)
  have total := sum_le_sum each
  have fs : F ⊆ twice L := filter_subset _ _
  have flip : (∑ z ∈ twice L, ∑ i ∈ S, if i ∈ L z then 1 else 0) =
      ∑ i ∈ S, (through L i).card := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← card_filter,through]
  rw [sum_add_distrib,sum_add_distrib,flip,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,sum_const,smul_eq_mul,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr fs,d.eight] at total
  have need := d.demand
  have range : S.card = 2 ∨ S.card = 3 := by unfold S; have := d.lengths; omega
  change 2*S.card + 3 ≤ ∑ i ∈ S, (through L i).card at need
  rcases range with k|k
  · rw [k,show Nat.choose 2 2 = 1 by decide] at cap
    omega
  rw [k,show Nat.choose 3 2 = 3 by decide] at cap
  omega

end End132

theorem no_short132 {A : SimpleGraph Point} {L : Point → Label}
    (h : Rows A L) (long : ∀ a, 6 ≤ (row L a).card)
    (degree : DegreeBudget A L 132) (p : PairFloors A L) (m : mass A univ = 264)
    (t : (blank L).card = 3) (n : (once L).card = 23) (s : (∑ x, (L x).card) = 39) :
    False := by
  have total : 2*132 + (∑ z, (L z).card) + (blank L).card = 306 := by omega
  have d : End132.Data A L := ⟨h,long,degree.2.2 total,p,m,t,n,s⟩
  exact End132.Data.too_few d

end Erdos151.MarkSums
