import MathProofs.Erdos151.RamseyTripleClasses

/-! Intersect the sides of two complementary partitions of the six marks.
In a cell of size r, each row uses at most 6 − r marks. The total row
length in the cell is at most 6r + 2, including when the cell is empty. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

private theorem flip_within (u : Within L K) : Within L (other K) := by
  intro x i
  rw [other_other]
  rcases u x i with s|s
  · exact .inr s
  exact .inl s

private theorem side_at_mark {x : Point} {a : Fin 6} (i : a ∈ K) (m : a ∈ L x)
    (sides : L x ⊆ K ∨ L x ⊆ other K) : L x ⊆ K :=
  sides.resolve_right fun s => mem_other.mp (s m) i

private theorem cell_row (p : Profile A L) (k : K.card = 3) (j : J.card = 3)
    (cover : block L K ∪ block L J = triples L) (u : Within L K)
    (a : Fin 6) (i : a ∈ K ∩ J) : (row L a).card + (K ∩ J).card ≤ 9 := by
  obtain ⟨left,right⟩ := mem_inter.mp i
  have sub : (row L a).biUnion L ⊆ K ∪ J := by
    intro b t
    obtain ⟨x,v,w⟩ := mem_biUnion.mp t
    have m : a ∈ L x := (mem_filter.mp v).2
    by_cases small : (L x).card ≤ 2
    · exact mem_union_left _ (side_at_mark left m (u x small) w)
    have h : x ∈ triples L := mem_triple.mpr (by have := p.small x; omega)
    rw [← cover] at h
    rcases mem_union.mp h with l|r
    · exact mem_union_left _ (side_at_mark left m
        ((mem_block.mp l).imp (fun e => e.subset) (fun e => e.subset)) w)
    exact mem_union_right _ (side_at_mark right m
      ((mem_block.mp r).imp (fun e => e.subset) (fun e => e.subset)) w)
  have cap := p.rows.marks _ (p.rows.row_ind a)
  have := card_le_card sub
  have := card_union_add_card_inter K J
  omega

private theorem cell_sum (p : Profile A L) (k : K.card = 3) (j : J.card = 3)
    (cover : block L K ∪ block L J = triples L) (u : Within L K) :
    (∑ a ∈ K ∩ J, (row L a).card) ≤ 6 * (K ∩ J).card + 2 := by
  have total := sum_le_sum (cell_row p k j cover u)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at total
  have size : (K ∩ J).card ≤ 3 :=
    (card_le_card (show K ∩ J ⊆ K from inter_subset_left)).trans k.le
  have square : ∀ n ≤ 3, 3*n ≤ n*n + 2 := by decide +kernel
  have := square _ size
  omega

/-- Each side of one partition has three marks split across two cells. -/
private theorem side_sum (p : Profile A L) (k : K.card = 3) (j : J.card = 3)
    (cover : block L K ∪ block L J = triples L) (u : Within L K) (v : Within L J) :
    (∑ a ∈ K, (row L a).card) ≤ 22 := by
  have first := cell_sum p k j cover u
  have second := cell_sum p (other_three j) k
    (by rw [block_other,union_comm]; exact cover) (flip_within v)
  have sub : K ∩ J ⊆ K := inter_subset_left
  have split := sum_sdiff (f := fun a => (row L a).card) sub
  have size := card_sdiff_add_card_eq_card sub
  have rest : K \ (K ∩ J) = other J ∩ K := by
    ext a
    simp only [mem_sdiff,mem_inter,mem_other]
    tauto
  rw [rest] at split size
  omega

theorem cell_bound (p : Profile A L) (k : K.card = 3) (j : J.card = 3)
    (cover : block L K ∪ block L J = triples L) (u : Within L K) (v : Within L J) :
    (∑ x, (L x).card) ≤ 44 := by
  have first := side_sum p k j cover u v
  have second := side_sum p (other_three k) j (by rw [block_other]; exact cover) (flip_within u) v
  have split := sum_sdiff (f := fun a => (row L a).card) (subset_univ K)
  rw [Frozen.sum_rows] at split
  unfold other at second
  omega

end Erdos151.MarkSums.TripleBlocks
