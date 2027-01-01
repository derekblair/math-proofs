import MathProofs.Erdos151.RamseySevenFork

/-! At seven units of excess and at least 128 edges a double
uses a spare unit itself. Its open neighborhood cannot pay for a
miss of the triples. The same holds for every triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {y : Point}

theorem seven_triples (h : Rows A L) (lo : 254 ≤ mass A univ) (hi : mass A univ ≤ 260)
    (excess : (∑ v, (L v).card) + 2*(blank L).card + (once L).card = 75) :
    (triples L).card = 7 ∧ ∀ z, (L z).card ≤ 3 := by
  have small (z) : (L z).card ≤ 3 := by
    by_contra! high
    have := h.degree z
    have := min_five h.thin z
    have pos := card_pos.mpr (show (quads L).Nonempty from
      ⟨z,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    have bound := quad_charge h (by omega)
    have := Nat.mul_le_mul_right (264 - mass A univ) (show 1 ≤ (quads L).card from pos)
    omega
  have size : (triples L).card = 7 := by have := count_triples small; omega
  exact ⟨size,small⟩

theorem seven_dense (h : Rows A L) (lo : 256 ≤ mass A univ) (hi : mass A univ ≤ 260)
    (excess : (∑ v, (L v).card) + 2*(blank L).card + (once L).card = 75) :
    (triples L).card = 7 ∧
    ∀ z, 2 ≤ (L z).card → (neighborsIn A (triples L) z).Nonempty := by
  have size := (seven_triples h (by omega) hi excess).1
  refine ⟨size,?_⟩
  intro z big
  have own : 3 ≤ (L z).card + spare A L z := by
    have := h.degree z
    simp only [spare,mem_triple]
    split <;> omega
  have budget := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (insert z (neighborsIn A univ z)))
  rw [sum_insert (show z ∉ neighborsIn A univ z from fun m => (mem_neighbors.mp m).2.ne rfl)]
    at budget
  have := spare_total h
  have := spare_line h z
  exact card_pos.mp (by omega)

set_option synthInstance.maxSize 2048 in
theorem dense_fork {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true) (r : ResidualGraph 118 134 X)
    (floor : 39 ≤ ∑ x, (L x).card)
    (lo : 256 ≤ mass r.graph univ) (hi : mass r.graph univ ≤ 260)
    (excess : (∑ v, (L v).card) + 2*(blank L).card + (once L).card = 75) :
    ∃ a, Fork r.graph L a := by
  obtain ⟨size,hit⟩ := seven_dense (of_layer r ok) lo hi excess
  exact (split_seven ok r size floor hit).fork

theorem double_spare (h : Rows A L) {z : Point} (two : (L z).card = 2) :
    1 ≤ spare A L z := by
  have := h.degree z
  have out : z ∉ triples L := fun m => by have := mem_triple.mp m; omega
  rw [spare,if_neg out]
  omega

/-- Two different doubles use the entire spare budget. -/
theorem spare_doubles (h : Rows A L) (lo : 256 ≤ mass A univ)
    (size : (triples L).card = 7) {d f : Point} (ne : d ≠ f)
    (first : (L d).card = 2) (second : (L f).card = 2)
    (i : y ∈ triples L) (one : (neighborsIn A (triples L) y).card = 1) :
    A.Adj y d ∨ A.Adj y f := by
  by_contra! miss
  have dis : Disjoint ({d,f} : Finset Point) (neighborsIn A univ y) := by
    apply disjoint_left.mpr
    intro z m j
    have e := (mem_neighbors.mp j).2
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact miss.1 e
    exact miss.2 e
  have budget := sum_le_sum_of_subset (f := spare A L)
    (subset_univ ({d,f} ∪ neighborsIn A univ y))
  rw [sum_union dis,sum_pair ne] at budget
  have := double_spare h first
  have := double_spare h second
  have := spare_total h
  have := spare_line h y
  have := mem_triple.mp i
  omega

end Erdos151.MarkSums.TripleBlocks
