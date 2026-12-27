import MathProofs.Erdos151.RamseySevenLimit

/-! At 44 incidences the two partitions are distinct. Choose one
side of each so they share at least two marks and have at least
four copies between them. Neither block has more than six vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

structure Crowded (L : Point → Label) (K J : Label) : Prop where
  left : K.card = 3
  right : J.card = 3
  cover : SideCover L K J
  dis : Disjoint (block L K) (block L J)
  first : (block L K).card ≤ 6
  second : (block L J).card ≤ 6
  total : (block L K).card + (block L J).card = 7
  pair : 2 ≤ (K ∩ J).card
  many : 4 ≤ (cls L K).card + (cls L J).card

private theorem choose_copies (k : K.card = 3) (j : J.card = 3) (cover : SideCover L K J)
    (dis : Disjoint (block L K) (block L J))
    (first : (block L K).card ≤ 6) (second : (block L J).card ≤ 6)
    (total : (block L K).card + (block L J).card = 7) (pair : 2 ≤ (K ∩ J).card) :
    ∃ U V, Crowded L U V := by
  by_cases many : 4 ≤ (cls L K).card + (cls L J).card
  · exact ⟨K,J,k,j,cover,dis,first,second,total,pair,many⟩
  refine ⟨other K,other J,other_three k,other_three j,cover.turn.turn,?_,?_,?_,?_,?_,?_⟩
  · simpa only [block_other] using dis
  · rwa [block_other]
  · rwa [block_other]
  · rwa [block_other,block_other]
  · have eq : other K ∩ other J = other (K ∪ J) := by ext; simp [not_or]
    have n : (other (K ∪ J)).card + (K ∪ J).card = 6 := by
      rw [other,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
    have := card_union_add_card_inter K J
    rw [eq]
    omega
  rw [block_size,block_size] at total
  omega

theorem orient_seven {x y : Point} (size : (triples L).card = 7)
    (i : x ∈ triples L) (j : y ∈ triples L) (out : y ∉ block L (L x))
    (full : block L (L x) ∪ block L (L y) = triples L)
    (cover : SideCover L (L x) (L y)) : ∃ K J, Crowded L K J := by
  have k := mem_triple.mp i
  have l := mem_triple.mp j
  have dis := block_disjoint out
  have total := card_union_of_disjoint dis
  rw [full,size] at total
  have := card_pos.mpr (show (block L (L x)).Nonempty from ⟨x,self_block L x⟩)
  have := card_pos.mpr (show (block L (L y)).Nonempty from ⟨y,self_block L y⟩)
  by_cases pair : 2 ≤ (L x ∩ L y).card
  · exact choose_copies k l cover dis (by omega) (by omega) total.symm pair
  have split : L x \ (L x ∩ L y) = L x ∩ other (L y) := by
    ext a
    simp only [mem_sdiff,mem_inter,mem_other]
    tauto
  have count := card_sdiff_add_card_eq_card (show L x ∩ L y ⊆ L x from inter_subset_left)
  rw [split] at count
  have flip : SideCover L (L x) (other (L y)) := fun z => (cover z).imp_right OnSide.flip
  apply choose_copies k (other_three l) flip
  · rwa [block_other]
  · omega
  · rw [block_other]; omega
  · rw [block_other]; exact total.symm
  omega

theorem crowded_sides (p : SevenExcess A L) (h : Rows A L)
    (s : (∑ x, (L x).card) = 44) : ∃ K J, Crowded L K J := by
  have size := p.size
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (triples L).card by omega)
  have k := mem_triple.mp i
  have outside : ¬ triples L ⊆ block L (L x) := by
    intro sub
    have whole : block L (L x) ∪ block L (L x) = triples L := by
      rw [union_idempotent]
      exact Subset.antisymm (block_sub k) sub
    have side := p.cover h whole (.inl (by omega))
    have limit := side_sum_le h k univ (fun z _ => (side z).elim id id)
    omega
  obtain ⟨y,j,out⟩ := not_subset.mp outside
  have full := two_blocks h size p.twelve i j out
  have cover := p.cover h full (.inl (by omega))
  exact orient_seven size i j out full cover

end Erdos151.MarkSums.TripleBlocks
