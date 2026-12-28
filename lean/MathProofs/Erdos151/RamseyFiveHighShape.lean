import MathProofs.Erdos151.RamseyFive129Weight
import MathProofs.Erdos151.RamseyFiveCenter

/-! With 23 private vertices a quad sees at most one double.
At the upper end of the sparse interval this rules out every quad.
Six triples exhaust the deficit at 130 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five129
open Frozen TripleBlocks Heavy

variable {A : SimpleGraph Point} {L : Point → Label}

theorem high_small (h : Rows A L) (p : 23 ≤ (once L).card)
    (high : 350 ≤ mass A univ + 2*(∑ z, (L z).card) + 2*(blank L).card) :
    ∀ x, (L x).card ≤ 3 := by
  intro x
  by_contra! big
  have four : (L x).card = 4 := by
    have := h.degree x
    have := min_five h.thin x
    omega
  have q : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,four⟩
  let B := (supportOf fun z => extra (L z).card).erase x
  have sub : twice L ⊆ B := by
    intro z i
    have two : (L z).card = 2 := (mem_filter.mp i).2
    have ne : z ≠ x := by rintro rfl; omega
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,show 0 < (L z).card - 1 by omega⟩⟩
  have le : (neighborsIn A (twice L) x).card ≤ (neighborsIn A B x).card :=
    card_le_card (filter_subset_filter _ sub)
  have cap := private_bound h (L x)
  rw [four] at cap
  have slots := (quad_weight_count h four).1
  change (once L).card + 2*(neighborsIn A B x).card ≤ privateSum L (L x) + 10 at slots
  have := quad_shortfall h q
  omega

theorem perfect (h : Rows A L) (m : mass A univ = 260)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 41) :
    (triples L).card = 6 ∧ (∑ z, spare A L z) = 0 ∧
    ∀ x ∈ triples L, (neighborsIn A (triples L) x).card = 1 := by
  have := count_triples (high_small h p.ge (by omega))
  have size : (triples L).card = 6 := by omega
  have zero : (∑ z, spare A L z) = 0 := by have := spare_total h; omega
  have lower (x) (i : x ∈ triples L) : 1 ≤ (neighborsIn A (triples L) x).card := by
    have := sum_le_sum_of_subset (f := spare A L) (subset_univ (neighborsIn A univ x))
    have line := spare_line h x
    rw [mem_triple.mp i] at line
    omega
  refine ⟨size,zero,?_⟩
  intro x i
  by_contra ne
  have strict := sum_lt_sum lower ⟨x,i,lt_of_le_of_ne (lower x i) ne.symm⟩
  rw [sum_const,smul_eq_mul,size] at strict
  have cap := Five128.triple_cap h t p size
  unfold mass at cap
  omega

end Erdos151.MarkSums.Five129
