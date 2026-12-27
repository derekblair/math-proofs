import MathProofs.Erdos151.RamseySevenLimit

/-! Two sides sharing at least two marks have at most three copies
between them if at least 23 vertices are private. Orienting both
partitions together gives the same bound on the opposite sides. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

private theorem full_in_pair (h : Rows A L) (many : 23 ≤ (once L).card)
    {S : Label} (pair : 2 ≤ S.card) : ∃ a ∈ S, (group L a).card = 4 := by
  by_contra! no
  have cost := sum_le_sum (s := S) fun a i =>
    show (group L a).card ≤ 3 by have := h.private_cap a; have := no a i; omega
  rw [sum_const,smul_eq_mul] at cost
  have rest := private_bound h (other S)
  have eq := private_split L S
  have size : (other S).card + S.card = 6 := by
    rw [other,card_sdiff_add_card_eq_card (subset_univ S),card_univ,Fintype.card_fin]
  unfold privateSum at rest eq
  omega

theorem shared_sides (h : Rows A L) (many : 23 ≤ (once L).card)
    (k : K.card = 3) (j : J.card = 3) (ne : K ≠ J) (pair : 2 ≤ (K ∩ J).card) :
    (cls L K).card + (cls L J).card ≤ 3 := by
  obtain ⟨a,i,four⟩ := full_in_pair h many pair
  obtain ⟨left,right⟩ := mem_inter.mp i
  let S := cls L K ∪ cls L J
  have inside (y) (u : y ∈ S) : L y ⊆ K ∪ J := by
    rcases mem_union.mp u with v|v
    · rw [mem_cls.mp v]; exact subset_union_left
    rw [mem_cls.mp v]; exact subset_union_right
  have big (y) (u : y ∈ S) : 2 ≤ (L y).card := by
    rcases mem_union.mp u with v|v
    · rw [mem_cls.mp v,k]; omega
    rw [mem_cls.mp v,j]; omega
  have all : (S.filter fun y => a ∈ L y) = S := by
    apply Subset.antisymm (filter_subset _ _)
    intro y u
    refine mem_filter.mpr ⟨u,?_⟩
    rcases mem_union.mp u with v|v
    · rw [mem_cls.mp v]; exact left
    rw [mem_cls.mp v]; exact right
  have cap := mark_slots h inside big (mem_union_left J left)
  rw [all,four] at cap
  unfold S at cap
  rw [card_union_of_disjoint (cls_disjoint ne)] at cap
  have := card_union_add_card_inter K J
  omega

private theorem oriented_sides (h : Rows A L) (many : 23 ≤ (once L).card)
    (k : K.card = 3) (j : J.card = 3) (ne : K ≠ J) (pair : 2 ≤ (K ∩ J).card) :
    (block L K).card + (block L J).card ≤ 6 := by
  have comp : other K ≠ other J := fun eq => ne (by simpa using congrArg other eq)
  have cell : other K ∩ other J = other (K ∪ J) := by ext; simp [not_or]
  have size : (other (K ∪ J)).card + (K ∪ J).card = 6 := by
    rw [other,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have := card_union_add_card_inter K J
  have := shared_sides h many k j ne pair
  have := shared_sides h many (other_three k) (other_three j) comp (by rw [cell]; omega)
  rw [block_size,block_size]
  omega

theorem SevenExcess.private_limit (p : SevenExcess A L) (h : Rows A L) :
    (once L).card ≤ 22 := by
  by_contra! many
  have size := p.size
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (triples L).card by omega)
  have k := mem_triple.mp i
  have := block_private h k
  obtain ⟨b,j,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (block L (L a)).card < (triples L).card by omega)
  have l := mem_triple.mp j
  have eq := card_union_of_disjoint (block_disjoint out)
  rw [two_blocks h size p.twelve i j out,size] at eq
  by_cases pair : 2 ≤ (L a ∩ L b).card
  · have := oriented_sides h many k l (fun e => out (mem_block.mpr (.inl e.symm))) pair
    omega
  have split : L a \ (L a ∩ L b) = L a ∩ other (L b) := by
    ext z
    simp only [mem_sdiff,mem_inter,mem_other]
    tauto
  have count := card_sdiff_add_card_eq_card (show L a ∩ L b ⊆ L a from inter_subset_left)
  rw [split] at count
  have ne : L a ≠ other (L b) := by
    intro e
    exact out (mem_block.mpr (.inr (by rw [e,other_other])))
  have cap := oriented_sides h many k (other_three l) ne (by omega)
  rw [block_other] at cap
  omega

end Erdos151.MarkSums.TripleBlocks
