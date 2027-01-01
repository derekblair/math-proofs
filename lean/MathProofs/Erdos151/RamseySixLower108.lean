import MathProofs.Erdos151.RamseySixPair93
import MathProofs.Erdos151.RamseyGain106
import MathProofs.Erdos151.RamseyEndpointDegrees
import MathProofs.Erdos151.RamseyParity104

/-! Charge each row only for the unused degree at its members. At minimum
degree seven no double can contribute, so the six charges together stay
within the degree budget. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Short108
open Frozen Parity104

def spare (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) :=
  ∑ x ∈ row L a, (9 - (deg A x + max 1 (L x).card))

theorem budget {A : SimpleGraph Point} {L : Point → Label}
    (low : ∀ x, 7 ≤ deg A x) (d : DegreeBudget A L 131) :
    (∑ a, spare A L a) + (∑ x, (L x).card) + (blank L).card ≤ 44 := by
  let w := fun x => 9 - (deg A x + max 1 (L x).card)
  have count : (∑ a, spare A L a) ≤ ∑ x, w x := by
    change (∑ a, ∑ x ∈ row L a, w x) ≤ _
    simp only [row,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
    by_cases two : 2 ≤ (L x).card
    · have zero : w x = 0 := by
        have := low x
        unfold w
        omega
      simp [zero]
    exact (Nat.mul_le_mul_right (w x) (show (L x).card ≤ 1 by omega)).trans (one_mul _).le
  have total : (∑ x, w x) + (2*131 + (∑ x, (L x).card) + (blank L).card) = 306 := d.2.1
  omega

set_option maxHeartbeats 800000 in
theorem lower {A : SimpleGraph Point} {L : Point → Label}
    (h : Rows A L) (m : mass A univ = 262) {a b : Fin 6} {f : ℕ}
    (floor : 18 * restoredOrder L {b,a} + 2*f ≤ Gain106.arcs A L {b,a} + 320) :
    51+f ≤ (∑ x, (L x).card) + links A (row L a) (row L b) + spare A L a + spare A L b := by
  let U := row L b ∪ row L a
  let w := fun x => 9 - (deg A x + max 1 (L x).card)
  have both : (∑ x ∈ U, w x) ≤ spare A L a + spare A L b := by
    have sub : row L b ⊆ U := subset_union_left
    have rest : U \ row L b ⊆ row L a := by
      intro x i
      exact (mem_union.mp (mem_sdiff.mp i).1).resolve_left (mem_sdiff.mp i).2
    rw [← sum_sdiff (f := w) sub]
    exact Nat.add_le_add_right (sum_le_sum_of_subset (f := w) rest) _
  have cost (x) (i : x ∈ U) : 9 ≤ deg A x + (L x).card + w x := by
    have pos : (L x).Nonempty := (mem_union.mp i).elim
      (fun j => ⟨b,(mem_filter.mp j).2⟩) (fun j => ⟨a,(mem_filter.mp j).2⟩)
    have := card_pos.mpr pos
    unfold w
    omega
  have total := sum_le_sum cost
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib] at total
  change U.card*9 ≤ links A U univ + (∑ x ∈ U, (L x).card) + ∑ x ∈ U, w x at total
  have count := sum_sdiff (f := fun x => (L x).card) (subset_univ U)
  have dis : Disjoint (univ \ U) U := sdiff_disjoint
  have cut := links_join (G := A) dis
  have degrees := links_split (G := A) (U := U) dis
  rw [sdiff_union_of_subset (subset_univ U),m] at cut
  rw [sdiff_union_of_subset (subset_univ U),links_flip A U (univ \ U),links_self] at degrees
  have cap := GoodSix.union_mass h a b
  rw [restoredOrder,Gain106.arcs,TripleBlocks.row_complement,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at floor
  unfold U at both total count cut degrees
  omega

end Erdos151.MarkSums.Short108
