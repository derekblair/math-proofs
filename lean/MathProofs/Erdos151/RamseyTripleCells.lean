import MathProofs.Erdos151.RamseyTripleClasses

/-! Each label may lie on a side of either of two partitions. In a
cell of size r each row uses at most 6 − r marks. No multiplicity
or adjacency assumption on the sides is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

def OnSide (S K : Label) : Prop := S ⊆ K ∨ S ⊆ other K

theorem OnSide.flip {S : Label} (u : OnSide S K) : OnSide S (other K) := by
  unfold OnSide
  rw [other_other]
  exact Or.symm u

def SideCover (L : Point → Label) (K J : Label) : Prop :=
  ∀ x, OnSide (L x) K ∨ OnSide (L x) J

theorem SideCover.turn (u : SideCover L K J) : SideCover L (other J) K :=
  fun x => ((u x).imp_right OnSide.flip).symm

private theorem side_at_mark {x : Point} {a : Fin 6} (i : a ∈ K) (m : a ∈ L x)
    (sides : OnSide (L x) K) : L x ⊆ K :=
  Or.resolve_right sides fun s => mem_other.mp (s m) i

variable {S : Finset Point}

theorem cell_row_on (h : Rows A L) (k : K.card = 3) (j : J.card = 3)
    (u : ∀ x ∈ S, OnSide (L x) K ∨ OnSide (L x) J) (a : Fin 6) (i : a ∈ K ∩ J) :
    (S.filter fun x => a ∈ L x).card + (K ∩ J).card ≤ 9 := by
  obtain ⟨left,right⟩ := mem_inter.mp i
  have sub : (S.filter fun x => a ∈ L x).biUnion L ⊆ K ∪ J := by
    intro b t
    obtain ⟨x,v,w⟩ := mem_biUnion.mp t
    obtain ⟨z,m⟩ := mem_filter.mp v
    rcases u x z with l|r
    · exact mem_union_left _ (side_at_mark left m l w)
    exact mem_union_right _ (side_at_mark right m r w)
  have subrow : (S.filter fun x => a ∈ L x) ⊆ row L a := filter_subset_filter _ (subset_univ S)
  have := h.marks _ ((h.row_ind a).subset subrow)
  have := card_le_card sub
  have := card_union_add_card_inter K J
  omega

private theorem cell_sum (h : Rows A L) (k : K.card = 3) (j : J.card = 3)
    (u : ∀ x ∈ S, OnSide (L x) K ∨ OnSide (L x) J) :
    (∑ a ∈ K ∩ J, (S.filter fun x => a ∈ L x).card) ≤ 6 * (K ∩ J).card + 2 := by
  have total := sum_le_sum (cell_row_on h k j u)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at total
  have size : (K ∩ J).card ≤ 3 :=
    (card_le_card (show K ∩ J ⊆ K from inter_subset_left)).trans k.le
  have square (n : ℕ) (small : n ≤ 3) : 3*n ≤ n*n + 2 := by
    interval_cases n <;> decide
  have := square _ size
  omega

private theorem side_sum (h : Rows A L) (k : K.card = 3) (j : J.card = 3)
    (u : ∀ x ∈ S, OnSide (L x) K ∨ OnSide (L x) J) : (∑ a ∈ K, (S.filter fun x => a ∈ L x).card) ≤ 22 := by
  have first := cell_sum h k j u
  have second := cell_sum (S := S) h (other_three j) k (fun x i => ((u x i).imp_right OnSide.flip).symm)
  have sub : K ∩ J ⊆ K := inter_subset_left
  have split := sum_sdiff (f := fun a => (S.filter fun x => a ∈ L x).card) sub
  have size := card_sdiff_add_card_eq_card sub
  have rest : K \ (K ∩ J) = other J ∩ K := by
    ext a
    simp only [mem_sdiff,mem_inter,mem_other]
    tauto
  rw [rest] at split size
  omega

theorem two_partitions_on (h : Rows A L) (u : ∀ x ∈ S, OnSide (L x) K ∨ OnSide (L x) J)
    (k : K.card = 3) (j : J.card = 3) : (∑ x ∈ S, (L x).card) ≤ 44 := by
  have first := side_sum h k j u
  have second := side_sum (S := S) h (other_three k) (other_three j) (fun x i => (u x i).imp OnSide.flip OnSide.flip)
  have split := sum_sdiff (f := fun a => (S.filter fun x => a ∈ L x).card) (subset_univ K)
  have total : (∑ a, (S.filter fun x => a ∈ L x).card) = ∑ x ∈ S, (L x).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  rw [total] at split
  unfold other at second
  omega

theorem cell_row (h : Rows A L) (k : K.card = 3) (j : J.card = 3)
    (u : SideCover L K J) (a : Fin 6) (i : a ∈ K ∩ J) :
    (row L a).card + (K ∩ J).card ≤ 9 :=
  cell_row_on (S := univ) h k j (fun x _ => u x) a i

theorem SideCover.bound (u : SideCover L K J) (h : Rows A L)
    (k : K.card = 3) (j : J.card = 3) : (∑ x, (L x).card) ≤ 44 :=
  two_partitions_on (S := univ) (K := K) (J := J) h (fun x _ => u x) k j

theorem side_of_block {x : Point} (i : x ∈ block L K) : OnSide (L x) K :=
  (mem_block.mp i).imp (fun e => e.subset) (fun e => e.subset)

theorem cell_bound (p : Profile A L) (k : K.card = 3) (j : J.card = 3)
    (cover : block L K ∪ block L J = triples L) (u : Within L K) (_v : Within L J) :
    (∑ x, (L x).card) ≤ 44 := by
  refine SideCover.bound ?_ p.rows k j
  intro x
  by_cases small : (L x).card ≤ 2
  · exact .inl (u x small)
  have i : x ∈ triples L := mem_triple.mpr (by have := p.small x; omega)
  rw [← cover] at i
  exact (mem_union.mp i).imp side_of_block side_of_block

end Erdos151.MarkSums.TripleBlocks
