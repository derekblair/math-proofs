import MathProofs.Erdos151.RamseySixShared

/-! The two intersections of size two account for all six triples and
every double fitting both partitions. At 46 incidences they hold at most eight vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Tight

structure Grid (L : Point → Label) (K J : Label) : Prop where
  k : K.card = 3
  j : J.card = 3
  size : (K ∩ J).card = 2
  cover : block L K ∪ block L J = triples L

theorem Grid.flip (g : Grid L K J) : Grid L (other K) (other J) := by
  have t := cell_partition J K
  rw [inter_comm J K,inter_comm J (other K)] at t
  have := cell_partition (other K) J
  have := other_three g.k
  have := g.j
  have := g.size
  exact ⟨other_three g.k,other_three g.j,by omega,by rw [block_other,block_other,g.cover]⟩

theorem Grid.cell (g : Grid L K J) (d : (L z).card = 2)
    (i : L z ⊆ K) (s : OnSide (L z) J) : L z = K ∩ J := by
  rcases s with u|u
  · exact eq_of_subset_of_card_le (show L z ⊆ K ∩ J from fun _ m => mem_inter.mpr ⟨i m,u m⟩) (by rw [g.size,d])
  have := card_le_card (show L z ⊆ K ∩ other J from fun _ m => mem_inter.mpr ⟨i m,u m⟩)
  have := cell_partition K J
  have := g.size
  have := g.k
  omega

theorem Grid.shared_bound (g : Grid L K J) (p : Tight A L)
    (low : (∑ z, (L z).card) ≤ 46) :
    (cls L K).card + (cls L J).card + (pool L (K ∩ J)).card ≤ 4 := by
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
  by_contra! h
  have := (p.shared a b ne (by omega)).1
  omega

theorem Grid.low_overlap (g : Grid L K J) (p : Tight A L)
    (low : (∑ z, (L z).card) ≤ 46) : (fit L K ∩ fit L J).card ≤ 2 := by
  have sub : fit L K ∩ fit L J ⊆ pool L (K ∩ J) ∪ pool L (other K ∩ other J) := by
    intro z i
    obtain ⟨l,r⟩ := mem_inter.mp i
    have d := (mem_filter.mp l).1
    have s := (mem_filter.mp r).2
    rcases (mem_filter.mp l).2 with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨d,(g.cell (mem_two.mp d) u s).subset⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨d,(g.flip.cell (mem_two.mp d) u s.flip).subset⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have sz := card_union_le (block L K) (block L J)
  rw [g.cover,p.six,block_size,block_size] at sz
  have := g.shared_bound p low
  have := g.flip.shared_bound p low
  omega

end Tight

end Erdos151.MarkSums.HighSix
