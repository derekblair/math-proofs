import MathProofs.Erdos151.RamseyCutMissTripleSquare
import MathProofs.Erdos151.RamseySevenCenters

/-! A block of five with minimum internal degree two would split into
two and three. The smaller side would have three common neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.CutMissTriple
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem other_bound {K : Label} (h : Rows A L) (k : K.card = 3)
    (inside : ∀ b ∈ block L K, 2 ≤ (neighborsIn A (block L K) b).card)
    (few : (cls L K).card ≤ 2) : (cls L (other K)).card ≤ 2 := by
  have full (z) (u : z ∈ cls L (other K)) :
      neighborsIn A (block L K) z = cls L K := by
    have opp := opposite_class h (other_three k) u
    rw [other_other] at opp
    have sub : neighborsIn A (block L K) z ⊆ neighborsIn A (triples L) z :=
      filter_subset_filter _ (block_sub k)
    exact eq_of_subset_of_card_le (fun _ m => opp (sub m))
      (few.trans (inside z (mem_union_right _ u)))
  by_contra! many
  obtain ⟨z,u⟩ := card_pos.mp (show 0 < (cls L (other K)).card by omega)
  have two := inside z (mem_union_right _ u)
  rw [full z u] at two
  obtain ⟨x,i,y,j,ne⟩ := one_lt_card.mp (show 1 < (cls L K).card by omega)
  have low (b) (m : b ∈ cls L K) : (neighborsIn A univ b).card ≤ 6 := by
    have d := h.degree b
    rw [mem_cls.mp m,k] at d
    omega
  have sub : cls L (other K) ⊆ label A univ x y := by
    intro w m
    rw [← full w m] at i j
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp i).2.symm,(mem_neighbors.mp j).2.symm⟩
  have := LowPairs.common h.thin ne (low x i) (low y j) (by decide)
  have := card_le_card sub
  omega

theorem small_block {a : Point} (h : Rows A L) (i : a ∈ triples L)
    (five : (block L (L a)).card ≤ 5)
    (inside : ∀ b ∈ block L (L a), 2 ≤ (neighborsIn A (block L (L a)) b).card) :
    (block L (L a)).card ≤ 4 := by
  have k := mem_triple.mp i
  rw [block_size] at five ⊢
  by_cases left : (cls L (L a)).card ≤ 2
  · exact Nat.add_le_add left (other_bound h k inside left)
  have right : (cls L (other (L a))).card ≤ 2 := by omega
  have bound := other_bound h (other_three k) (by rw [block_other]; exact inside) right
  rw [other_other] at bound
  exact Nat.add_le_add bound right

end Erdos151.MarkSums.TripleBlocks.CutMissTriple
