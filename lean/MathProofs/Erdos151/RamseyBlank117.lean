import MathProofs.Erdos151.RamseyFloor117
import MathProofs.Erdos151.RamseyRowUnion

/-! Deleting a six-entry row and restoring the five remaining
marks leaves 33 vertices. The floor of 117 edges on this graph
charges one edge for every blank in the residual graph. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem budget117_of_six (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) {a : Fin 6} (six : (row L a).card = 6) :
    (∑ x, (X x).card) + 2 * (blank L).card ≤ 270 ∧
    (∑ x, (X x).card) + 2 * (blank L).card +
      mass (rebuild r L) (lifted L (univ \ {a})) ≤ 504 := by
  have h := of_layer r ok
  let C := univ \ row L a
  have size : C.card = 28 := by
    unfold C
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,six]
  have five : (univ \ ({a} : Label)).card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_singleton]
  have rest : Frozen.inside L (univ \ {a}) = C := by
    have eq := TripleBlocks.row_complement L a a
    rw [insert_eq_of_mem (mem_singleton_self a),union_idempotent] at eq
    exact eq
  have cut := rebuild_thin_inside ok r (univ \ {a})
  rw [five] at cut
  have n : (lifted L (univ \ {a})).card = 33 := by
    rw [lifted,card_union_of_disjoint lifted_disjoint,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ mark_injective,rest,size,five]
  have floor := cut.floor117 n
  rw [rebuild_mass_inside,rest] at floor
  have blanks : (∑ x ∈ C, zeroWt (L x).card) = (blank L).card := by
    rw [← empty_weight]
    apply sum_subset (subset_univ _)
    intro x i out
    have j : x ∈ row L a := by
      by_contra no
      exact out (mem_sdiff.mpr ⟨i,no⟩)
    have pos := card_pos.mpr (show (L x).Nonempty from ⟨a,(mem_filter.mp j).2⟩)
    rw [zeroWt,if_neg (ne_of_gt pos)]
  have each (x) (_ : x ∈ C) :
      (neighborsIn r.graph univ x).card + (L x).card + zeroWt (L x).card ≤ 9 := by
    have := h.degree x
    have := h.thin.deg (mem_univ x)
    unfold zeroWt
    split <;> omega
  have cap := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,blanks,sum_const,smul_eq_mul,size] at cap
  change links r.graph C univ + (∑ x ∈ C, (L x).card) + (blank L).card ≤ 28 * 9 at cap
  have dis : Disjoint C (row L a) := sdiff_disjoint
  have whole : C ∪ row L a = univ := sdiff_union_of_subset (subset_univ _)
  have cost := links_split (G := r.graph) (U := C) dis
  rw [whole,links_self] at cost
  have join := links_join (G := r.graph) dis
  rw [whole,← links_self r.graph (row L a),links_independent (h.row_ind a),r.mass_eq] at join
  rw [rebuild_mass_inside,rest]
  constructor <;> omega

set_option synthInstance.maxSize 2048 in
theorem blank117_of_six (ok : layerTest 9 6 30 118 134 X L false = true)
    {a : Fin 6} (six : (row L a).card = 6) :
    (∑ x, (X x).card) + 2 * (blank L).card ≤ 270 := by
  exact (budget117_of_six ok (residual_of_layer ok) six).1

set_option synthInstance.maxSize 2048 in
theorem blank117 (ok : layerTest 9 6 30 118 134 X L false = true)
    (long : ∀ a, 6 ≤ (row L a).card) (small : (∑ x, (L x).card) ≤ 41) :
    (∑ x, (X x).card) + 2 * (blank L).card ≤ 270 := by
  obtain ⟨a,six⟩ : ∃ a, (row L a).card = 6 := by
    by_contra! no
    have all := sum_le_sum (s := univ) fun a _ =>
      (show 7 ≤ (row L a).card by have := long a; have := no a; omega)
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_rows] at all
    omega
  exact blank117_of_six ok six

end Erdos151.MarkSums
