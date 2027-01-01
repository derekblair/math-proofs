import MathProofs.Erdos151.RamseyOppositeUnion

/-! Turn the second partition so that one intersection has size
two. The two cells of size two hold all five triples and at most
one double when each has space for only three entries. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix HighSix.Full HighSix.Tight

theorem grid (p : Five A L) : ∃ K J, Grid L K J ∧ Disjoint (block L K) (block L J) := by
  obtain ⟨U,V,k,j,sep,cover⟩ := p.parts
  have cap (W : Label) (w : W.card = 3) (eq : block L U ∪ block L W = triples L) :
      (U ∩ W).card ≤ 2 := by
    by_contra! big
    have same : U = W :=
      (eq_of_subset_of_card_le (show U ∩ W ⊆ U from inter_subset_left) (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega))
    rw [← same,union_idempotent] at eq
    exact p.no_five_block k eq
  have turned : block L U ∪ block L (other V) = triples L := by rw [block_other,cover]
  have := cap V j cover
  have := cap (other V) (other_three j) turned
  have := cell_partition U V
  by_cases n : (U ∩ V).card = 2
  · exact ⟨U,V,⟨k,j,n,cover⟩,sep⟩
  exact ⟨U,other V,⟨k,other_three j,by omega,turned⟩,by rwa [block_other]⟩

def ShortPairs (L : Point → Label) : Prop :=
  ∀ a b : Fin 6, a ≠ b → (row L a).card ≤ 7 → (row L b).card ≤ 7 →
    (row L a ∩ row L b).card ≤ 3

theorem cell_places (g : Grid L K J) :
    ∃ a b : Fin 6, a ≠ b ∧ a ∈ K ∩ J ∧ b ∈ K ∩ J ∧
      (cls L K).card + (cls L J).card + (pool L (K ∩ J)).card ≤ (row L a ∩ row L b).card := by
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp g.size
  have sub : cls L K ∪ cls L J ∪ pool L (K ∩ J) ⊆ row L a ∩ row L b := by
    intro z i
    have inc : K ∩ J ⊆ L z := by
      rcases mem_union.mp i with m|m
      · rcases mem_union.mp m with u|u
        · rw [mem_cls.mp u]; exact inter_subset_left
        rw [mem_cls.mp u]; exact inter_subset_right
      obtain ⟨d,t⟩ := mem_filter.mp m
      exact (eq_of_subset_of_card_le t (by rw [g.size,mem_two.mp d])).symm.subset
    rw [eq] at inc
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,inc (mem_insert_self _ _)⟩,
      mem_filter.mpr ⟨mem_univ _,inc (by simp)⟩⟩
  have diff : K ≠ J := by
    intro e
    have h := g.size
    rw [← e,inter_self,g.k] at h
    omega
  have dis : Disjoint (cls L K ∪ cls L J) (pool L (K ∩ J)) := by
    apply disjoint_left.mpr
    intro z i u
    have two := mem_two.mp (mem_filter.mp u).1
    rcases mem_union.mp i with m|m
    · rw [mem_cls.mp m,g.k] at two; omega
    rw [mem_cls.mp m,g.j] at two; omega
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,card_union_of_disjoint (cls_disjoint diff)] at bound
  exact ⟨a,b,ne,by rw [eq]; simp,by rw [eq]; simp,bound⟩

private theorem cell_three (p : Five A L) (g : Grid L K J) (short : ShortPairs L) :
    (cls L K).card + (cls L J).card + (pool L (K ∩ J)).card ≤ 3 := by
  obtain ⟨a,b,ne,u,v,bound⟩ := cell_places g
  have row_le (w) (i : w ∈ K ∩ J) : (row L w).card ≤ 7 := by
    have := cell_row p.rows g.k g.j (p.cover g.cover) w i
    have := g.size
    omega
  exact bound.trans (short a b ne (row_le _ u) (row_le _ v))

theorem cell_pools (g : Grid L K J) :
    (fit L K ∩ fit L J).card ≤ (pool L (K ∩ J)).card + (pool L (other K ∩ other J)).card := by
  have sub : fit L K ∩ fit L J ⊆ pool L (K ∩ J) ∪ pool L (other K ∩ other J) := by
    intro z i
    obtain ⟨l,r⟩ := mem_inter.mp i
    have d := (mem_filter.mp l).1
    have s := (mem_filter.mp r).2
    rcases (mem_filter.mp l).2 with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨d,(g.cell (mem_two.mp d) u s).subset⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨d,(g.flip.cell (mem_two.mp d) u s.flip).subset⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem overlap (p : Five A L) (g : Grid L K J) (short : ShortPairs L) :
    (fit L K ∩ fit L J).card ≤ 1 := by
  have := cell_pools g
  have sz := card_union_le (block L K) (block L J)
  rw [g.cover,p.size,block_size,block_size] at sz
  have := p.cell_three g short
  have := p.cell_three g.flip short
  omega

end Erdos151.MarkSums.WalkDeficit.Five
