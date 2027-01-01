import MathProofs.Erdos151.RamseyOppositeIndependent

/-! Three identical copies could be augmented by a triple of
the other block. Two copies must have a common opposite neighbor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

private theorem cls_free (h : Rows A L) (k : K.card = 3) : Independent A (cls L K) := by
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < K.card by omega)
  exact (h.row_ind a).subset (by
    intro x u
    exact mem_filter.mpr ⟨mem_univ _,by rw [mem_cls.mp u]; exact i⟩)

theorem copies (p : Five A L) (k : K.card = 3) : (cls L K).card ≤ 2 := by
  by_contra! big
  obtain ⟨S,inc,n⟩ := exists_subset_card_eq (show 3 ≤ (cls L K).card from big)
  obtain ⟨x,t,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (block L K).card < (triples L).card by have := p.proper k; rw [p.size]; omega)
  have inB : S ⊆ block L K := inc.trans subset_union_left
  apply p.no_four (insert_subset t (inB.trans (block_sub k)))
  · exact ((cls_free p.rows k).subset inc).insert_with fun y i e =>
      out (mem_union_right _ (opposite_class p.rows k (inc i) (mem_neighbors.mpr ⟨t,e.symm⟩)))
  rw [card_insert_of_notMem (fun i => out (inB i)),n]

private theorem tree_lower (p : Five A L) (k : K.card = 3) (two : (cls L K).card = 2) :
    (cls L (other K)).card < links A (cls L K) (cls L (other K)) := by
  have ne : K ≠ other K := by
    intro e
    have u : (0 : Fin 6) ∈ K ↔ (0 : Fin 6) ∈ other K := by rw [← e]
    rw [mem_other] at u
    tauto
  have split := block_split p.rows k (triples L) (Subset.refl _) (block_sub k)
  have n := card_sdiff_add_card_eq_card (block_sub (L := L) k)
  rw [p.size,block_size,two] at n
  have small := small_block p.rows
    (show triples L \ block L K ⊆ triples L from sdiff_subset)
    (by have := p.copies (other_three k); omega) (by omega)
  have edges : mass A (block L K) = 2 * links A (cls L K) (cls L (other K)) := by
    rw [block,links_join (cls_disjoint ne),← links_self A (cls L K),
      ← links_self A (cls L (other K)),links_independent (cls_free p.rows k),
      links_independent (cls_free p.rows (other_three k)),zero_add,zero_add]
  rw [p.three_edges,edges] at split
  omega

theorem common_copy (p : Five A L) (k : K.card = 3) {x y : Point}
    (ne : x ≠ y) (eq : cls L K = {x,y}) :
    ∃ z ∈ cls L (other K), A.Adj x z ∧ A.Adj y z := by
  have t := p.tree_lower k (by rw [eq,card_pair_eq_two_iff.mpr ne])
  rw [eq,links,sum_pair ne] at t
  by_contra no
  have dis : Disjoint (neighborsIn A (cls L (other K)) x) (neighborsIn A (cls L (other K)) y) :=
    disjoint_left.mpr fun z i j => no ⟨z,(mem_neighbors.mp i).1,
      (mem_neighbors.mp i).2,(mem_neighbors.mp j).2⟩
  have sub : neighborsIn A (cls L (other K)) x ∪ neighborsIn A (cls L (other K)) y ⊆
      cls L (other K) := union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  omega

end Erdos151.MarkSums.WalkDeficit.Five
