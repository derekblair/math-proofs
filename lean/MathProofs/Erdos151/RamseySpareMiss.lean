import MathProofs.Erdos151.RamseyDoubleBlocks

/-! At 127 edges a positive vertex missing all seven triples
uses every spare unit on its closed neighborhood. A missed triple
pays nothing itself, so every double has a second triple neighbor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

structure Seven127 (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  edge : mass A univ = 254
  size : (triples L).card = 7
  small : ∀ z, (L z).card ≤ 3

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem Seven127.budget (p : Seven127 A L) : (∑ z, spare A L z) = 4 := by
  have := spare_total p.rows
  rw [p.edge,p.size] at this
  omega

theorem Seven127.exhaust (p : Seven127 A L) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    spare A L x + (L x).card = 3 ∧
      ∀ y ≠ x, 0 < spare A L y → A.Adj x y := by
  let S := insert x (neighborsIn A univ x)
  have own : 3 ≤ spare A L x + (L x).card := by
    have := p.rows.degree x
    simp only [spare,mem_triple]
    split <;> omega
  have need := spare_row p.rows p.edge x
  rw [not_nonempty_iff_eq_empty.mp miss,card_empty] at need
  have out : x ∉ neighborsIn A univ x := fun i => (mem_neighbors.mp i).2.ne rfl
  have eq : (∑ z ∈ S, spare A L z) = spare A L x + ∑ z ∈ neighborsIn A univ x, spare A L z :=
    sum_insert out
  have cap := sum_le_sum_of_subset (f := spare A L) (subset_univ S)
  have := p.budget
  refine ⟨by omega,?_⟩
  intro y ne pay
  by_contra no
  have out : y ∉ S := fun i => no (mem_neighbors.mp ((mem_insert.mp i).resolve_left ne)).2
  have bound := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert y S))
  rw [sum_insert out] at bound
  omega

theorem Seven127.second (p : Seven127 A L) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (two : (L y).card = 2) :
    A.Adj x y ∧ 2 ≤ (neighborsIn A (triples L) y).card := by
  have k := mem_triple.mp i
  obtain ⟨own,all⟩ := p.exhaust (x := x) (by omega) miss
  have ne : y ≠ x := by rintro rfl; omega
  have e := all y ne (double_spare p.rows two)
  have zero : (∑ z ∈ neighborsIn A univ y, spare A L z) = 0 := by
    apply sum_eq_zero
    intro z j
    by_cases eq : z = x
    · rw [eq]; omega
    by_contra pos
    exact p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) e
      (all z eq (Nat.pos_of_ne_zero pos)) (mem_neighbors.mp j).2
  have := spare_row p.rows p.edge y
  exact ⟨e,by omega⟩

end Erdos151.MarkSums.TripleBlocks
