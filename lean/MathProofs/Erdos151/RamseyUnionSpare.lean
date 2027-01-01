import MathProofs.Erdos151.RamseyRowUnion

/-! Charge the union to the restoration and the disjoint neighborhood
to the deletion at a shared triple. The edge count cancels. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {X : Point → Finset Point}

private theorem cut_cost (A : SimpleGraph Point) (L : Point → Label) (U : Finset Point)
    (few : mass A U ≤ 18)
    (floor : 186 ≤ mass A (univ \ U) + 2 * ∑ x ∈ univ \ U, (L x).card) :
    168 + 2 * (links A U univ + ∑ x ∈ U, (L x).card) ≤
      mass A univ + 2 * ∑ x, (L x).card := by
  have dis : Disjoint (univ \ U) U := sdiff_disjoint
  have whole := sdiff_union_of_subset (subset_univ U)
  have both := links_join (G := A) dis
  have left := links_split (G := A) (U := U) dis
  have labels := sum_sdiff (f := fun x => (L x).card) (subset_univ U)
  rw [whole] at both
  rw [whole,links_self,links_flip A U (univ \ U)] at left
  omega

set_option synthInstance.maxSize 2048 in
theorem union_charge (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (ne : a ≠ b)
    (left : (row L a).card ≤ 7) (right : (row L b).card ≤ 7)
    (many : 4 ≤ (row L a ∩ row L b).card) :
    348 ≤ mass r.graph univ + 2 * (∑ x, (L x).card) +
      2 * ∑ y ∈ row L a ∪ row L b, spare r.graph L y := by
  obtain ⟨ten,few,low⟩ := ten_cut ok r ne left right many
  have cap := cut_cost _ _ _ few low
  have each (y) (i : y ∈ row L a ∪ row L b) :
      9 ≤ (neighborsIn r.graph univ y).card + (L y).card + spare r.graph L y := by
    have pos : 0 < (L y).card := by
      rcases mem_union.mp i with u|v
      · exact card_pos.mpr ⟨a,(mem_filter.mp u).2⟩
      exact card_pos.mpr ⟨b,(mem_filter.mp v).2⟩
    simp only [spare,mem_triple]
    split <;> omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,ten,sum_add_distrib,sum_add_distrib] at total
  unfold links at cap
  omega

theorem shared_degree (h : Rows A L) (size : (triples L).card = 7)
    (used : 260 ≤ mass A univ + 2 * ∑ y ∈ row L a ∪ row L b, spare A L y)
    {x : Point} (i : x ∈ triples L) (both : x ∈ row L a ∩ row L b) :
    2 ≤ (neighborsIn A (triples L) x).card := by
  have dis := common_isolated h both
  have budget := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (row L a ∪ row L b ∪ neighborsIn A univ x))
  rw [sum_union dis] at budget
  have := spare_total h
  have := spare_line h x
  have := mem_triple.mp i
  omega

set_option synthInstance.maxSize 2048 in
theorem union_spare (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (m : mass r.graph univ = 252)
    (s : (∑ x, (L x).card) = 44) (ne : a ≠ b)
    (left : (row L a).card ≤ 7) (right : (row L b).card ≤ 7)
    (many : 4 ≤ (row L a ∩ row L b).card) :
    4 ≤ ∑ y ∈ row L a ∪ row L b, spare r.graph L y := by
  have := union_charge ok r ne left right many
  omega

theorem shared_neighbors (h : Rows A L) (m : mass A univ = 252)
    (size : (triples L).card = 7)
    (used : 4 ≤ ∑ y ∈ row L a ∪ row L b, spare A L y)
    {x : Point} (i : x ∈ triples L) (both : x ∈ row L a ∩ row L b) :
    2 ≤ (neighborsIn A (triples L) x).card :=
  shared_degree h size (a := a) (b := b) (by omega) i both

end Erdos151.MarkSums.TripleBlocks
