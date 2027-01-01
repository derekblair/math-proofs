import MathProofs.Erdos151.RamseyTripleNeighbors

/-! Five triples and two doubles at 129 or more edges. If at least
two triples have degree five, every missing degree is accounted for.
Deleting a five then requires four units on its neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {F : Finset Point}

private theorem exact_degrees (h : Rows A L) (dense : 258 ≤ mass A univ)
    (size : (triples L).card = 5) (two : (twice L).card = 2)
    (sub : F ⊆ triples L) (many : 2 ≤ F.card)
    (five : ∀ x ∈ F, (neighborsIn A univ x).card = 5) :
    mass A univ = 258 ∧ ∀ y, (neighborsIn A univ y).card +
      2*(if y ∈ triples L then 1 else 0) + (if y ∈ F then 1 else 0) +
      (if y ∈ twice L then 1 else 0) = 8 := by
  have cap (y : Point) (i : y ∈ univ) :
      (neighborsIn A univ y).card + 2*(if y ∈ triples L then 1 else 0) +
        (if y ∈ F then 1 else 0) + (if y ∈ twice L then 1 else 0) ≤ 8 := by
    have := h.degree y
    have := h.thin.deg i
    by_cases j : y ∈ F
    · have k := mem_triple.mp (sub j)
      have out : y ∉ twice L := fun u => by
        have eq : (L y).card = 2 := (mem_filter.mp u).2
        omega
      rw [if_pos (sub j),if_pos j,if_neg out,five y j] <;> omega
    have pair : y ∈ twice L ↔ (L y).card = 2 := by simp [twice]
    rw [if_neg j]
    simp only [mem_triple,pair]
    split_ifs <;> omega
  have total := sum_le_sum cap
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold mass at dense ⊢
  refine ⟨by omega,?_⟩
  intro y
  by_contra ne
  have strict := sum_lt_sum cap ⟨y,mem_univ _,lt_of_le_of_ne (cap y (mem_univ _)) ne⟩
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at strict
  omega

private theorem count_near (A : SimpleGraph Point) (x : Point) (S : Finset Point) :
    (∑ y ∈ neighborsIn A univ x, if y ∈ S then 1 else 0) = (neighborsIn A S x).card := by
  rw [← card_filter]
  congr 1
  ext y
  simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]

theorem five_deficit (h : Rows A L) (dense : 258 ≤ mass A univ)
    (size : (triples L).card = 5) (two : (twice L).card = 2)
    (sub : F ⊆ triples L) (many : 2 ≤ F.card)
    (five : ∀ x ∈ F, (neighborsIn A univ x).card = 5) (x : Point) (i : x ∈ triples L) :
    (if x ∈ F then 4 else 2) ≤ 2*(neighborsIn A (triples L) x).card +
      (neighborsIn A F x).card + (neighborsIn A (twice L) x).card := by
  obtain ⟨m,eq⟩ := exact_degrees h dense size two sub many five
  have total := sum_congr (s₁ := neighborsIn A univ x) rfl fun y _ => eq y
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    count_near,count_near,count_near,sum_const,smul_eq_mul] at total
  by_cases j : x ∈ F
  · rw [if_pos j]
    have d := five x j
    have n := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin,d] at n
    have := (active_inputs (V := Point)).at28 (h.thin.away (mem_univ x)) (by omega)
    have cut := h.thin.mass_split (mem_univ x)
    unfold rowsum at cut
    omega
  rw [if_neg j]
  have := h.degree x
  have := mem_triple.mp i
  have line := deficit_line h.thin x
  unfold rowsum at line
  omega

end Erdos151.MarkSums.TripleBlocks
