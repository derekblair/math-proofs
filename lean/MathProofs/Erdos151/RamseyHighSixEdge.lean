import MathProofs.Erdos151.RamseyHighSixCells

/-! For an edge outside the block, a double meeting both diagonal cells misses four doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
theorem two_cells (p : Full A L) (k : K.card = 3) (j : J.card = 3)
    (cover : block L K ∪ block L J = triples L)
    (four : 4 ≤ (fit L K).card) (many : 6 ≤ (fit L J).card)
    (size : (K ∩ J).card = 2) : False := by
  have turn : (other K ∩ other J).card = 2 := by
    have t := cell_partition J K
    rw [inter_comm J K,inter_comm J (other K)] at t
    have := cell_partition (other K) J
    have := other_three k
    omega
  obtain ⟨z,l,r,a,b⟩ := p.diagonal k j size
  obtain ⟨d,zero⟩ := off_double p.toProfile k j cover l r
  have need := p.need z
  rw [mem_two.mp d,zero] at need
  have sub : neighborsIn A (twice L) z ⊆ (twice L \ fit L K).erase z := by
    intro w n
    obtain ⟨i,e⟩ := mem_neighbors.mp n
    refine mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨i,fun m => ?_⟩⟩
    have side := (mem_filter.mp (p.fit_both k j cover many m)).2
    have sep := p.rows.apart _ _ e
    rcases (mem_filter.mp m).2 with u|u
    · exact diagonal_hit k size a (mem_two.mp i) u side sep
    exact diagonal_hit (other_three k) turn b (mem_two.mp i) u side.flip sep
  have here : z ∈ twice L \ fit L K := mem_sdiff.mpr ⟨d,fun m => l (mem_filter.mp m).2⟩
  have cap := card_le_card sub
  rw [card_erase_of_mem here,card_sdiff_of_subset (filter_subset _ _),p.eight] at cap
  omega

theorem edge (p : Full A L) (k : K.card = 3) (a : 2 ≤ (pool L K).card)
    (b : 2 ≤ (pool L (other K)).card) (rest : triples L \ block L K = {x,y})
    (e : A.Adj x y) : False := by
  have u : x ∈ triples L \ block L K := by rw [rest]; simp
  have v : y ∈ triples L \ block L K := by rw [rest]; simp
  have i := (mem_sdiff.mp u).1
  have j := (mem_sdiff.mp v).1
  have c : x ∈ cls L (L x) := mem_cls.mpr rfl
  have h := opposite_class p.rows (mem_triple.mp i) c (mem_neighbors.mpr ⟨j,e⟩)
  have eq := mem_cls.mp h
  have cover : block L K ∪ block L (L x) = triples L := by
    refine Subset.antisymm (union_subset (block_sub k) (block_sub (mem_triple.mp i))) ?_
    intro z m
    by_cases t : z ∈ block L K
    · exact mem_union_left _ t
    have n := mem_sdiff.mpr ⟨m,t⟩
    rw [rest] at n
    exact mem_union_right _ (show z ∈ block L (L x) by
      rcases mem_insert.mp n with g|g
      · rw [g]; exact self_block _ _
      rw [mem_singleton.mp g]; exact mem_union_right _ h)
  have four : 4 ≤ (fit L K).card := by rw [pool_split]; omega
  have many : 6 ≤ (fit L (L x)).card := by
    have l := (end_need p.toProfile k rest).1.trans (card_le_card (pool_sub p.toProfile c))
    have r := (end_need p.toProfile k (rest.trans (pair_comm _ _))).1.trans (card_le_card (pool_sub p.toProfile h))
    rw [other_other] at r
    rw [pool_split]
    omega
  have size (z) (m : z ∈ triples L \ block L K) : (K ∩ L z).card ≤ 2 := by
    by_contra! big
    have same := eq_of_subset_of_card_le (show K ∩ L z ⊆ L z from inter_subset_right)
      (by rw [mem_triple.mp (mem_sdiff.mp m).1]; omega)
    exact outside_side k m (.inl (by rw [← same]; exact inter_subset_left))
  have s := size x u
  have t := size y v
  rw [eq] at t
  have := cell_partition K (L x)
  by_cases first : (K ∩ L x).card = 2
  · exact p.two_cells k (mem_triple.mp i) cover four many first
  have alt : 6 ≤ (fit L (other (L x))).card := by
    rw [pool_split,other_other,add_comm,← pool_split]
    exact many
  exact p.two_cells k (other_three (mem_triple.mp i)) (by rw [block_other,cover]) four alt (by omega)

end Full

end Erdos151.MarkSums.HighSix
