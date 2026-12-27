import MathProofs.Erdos151.RamseyCrowdedSides

/-! If every copy has two opposite neighbors, two opposite vertices
are insufficient for three or more copies. Two blocks on seven
triples cannot supply the required neighbors on the crowded sides. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

private theorem opposite_sizes (h : Rows A L) (k : K.card = 3)
    (six : (block L K).card ≤ 6)
    (need : ∀ x ∈ cls L K, 2 ≤ (neighborsIn A (triples L) x).card) :
    (cls L K).card ≤ 3 ∧ (0 < (cls L K).card → 2 ≤ (cls L (other K)).card) := by
  have enough (pos : 0 < (cls L K).card) : 2 ≤ (cls L (other K)).card := by
    obtain ⟨x,i⟩ := card_pos.mp pos
    exact (need x i).trans (card_le_card (opposite_class h k i))
  refine ⟨?_,enough⟩
  by_contra! many
  rw [block_size] at six
  have two := enough (by omega)
  obtain ⟨x,i,y,j,ne⟩ := one_lt_card.mp (show 1 < (cls L (other K)).card by omega)
  have low (z) (u : z ∈ cls L (other K)) : (neighborsIn A univ z).card ≤ 6 := by
    have := h.degree z
    rw [mem_cls.mp u,other_three k] at this
    omega
  have common : cls L K ⊆ label A univ x y := by
    intro z u
    have eq := eq_of_subset_of_card_le (opposite_class h k u) (by have := need z u; omega)
    rw [← eq] at i j
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp i).2.symm,(mem_neighbors.mp j).2.symm⟩
  have := LowPairs.common h.thin ne (low x i) (low y j) (by omega)
  have := card_le_card common
  omega

theorem Crowded.light (p : Crowded L K J) (h : Rows A L) :
    ∃ x ∈ cls L K ∪ cls L J, (neighborsIn A (triples L) x).card ≤ 1 := by
  by_contra! all
  obtain ⟨left,first⟩ := opposite_sizes h p.left p.first
    (fun x i => all x (mem_union_left _ i))
  obtain ⟨right,second⟩ := opposite_sizes h p.right p.second
    (fun x i => all x (mem_union_right _ i))
  have many := p.many
  have total := p.total
  rw [block_size,block_size] at total
  have := first (by omega)
  have := second (by omega)
  omega

theorem Crowded.rows (p : Crowded L K J) (h : Rows A L) :
    ∃ a b, a ≠ b ∧ (row L a).card ≤ 7 ∧ (row L b).card ≤ 7 ∧
      4 ≤ (row L a ∩ row L b).card ∧
      ∃ x ∈ triples L, x ∈ row L a ∩ row L b ∧ (neighborsIn A (triples L) x).card ≤ 1 := by
  have pair := p.pair
  obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp (show 1 < (K ∩ J).card by omega)
  have small (c) (u : c ∈ K ∩ J) : (row L c).card ≤ 7 := by
    have := cell_row h p.left p.right p.cover c u
    omega
  have both (c) (u : c ∈ K ∩ J) : cls L K ∪ cls L J ⊆ row L c := by
    intro z v
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp v with m|m
    · rw [mem_cls.mp m]; exact (mem_inter.mp u).1
    rw [mem_cls.mp m]; exact (mem_inter.mp u).2
  have sub : cls L K ∪ cls L J ⊆ row L a ∩ row L b :=
    fun _ u => mem_inter.mpr ⟨both a i u,both b j u⟩
  have sep : Disjoint (cls L K) (cls L J) := p.dis.mono subset_union_left subset_union_left
  have bound := card_le_card sub
  rw [card_union_of_disjoint sep] at bound
  obtain ⟨x,u,light⟩ := p.light h
  refine ⟨a,b,ne,small a i,small b j,p.many.trans bound,x,?_,sub u,light⟩
  rcases mem_union.mp u with v|v
  · exact block_sub p.left (mem_union_left _ v)
  exact block_sub p.right (mem_union_left _ v)

end Erdos151.MarkSums.TripleBlocks
