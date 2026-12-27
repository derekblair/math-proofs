import MathProofs.Erdos151.RamseySlopeNine

/-! Charge the lost edge at order 26 only when both omitted rows
have length eight. At most one pair needs this allowance through
41 incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

def tall (L : Point → Label) := univ.filter fun a => 8 ≤ (row L a).card

theorem tall_count (long : ∀ a, 6 ≤ (row L a).card) :
    36 + 2 * (tall L).card ≤ ∑ x, (L x).card := by
  have each (a : Fin 6) (_ : a ∈ univ) :
      6 + 2 * (if a ∈ tall L then 1 else 0) ≤ (row L a).card := by
    have := long a
    simp only [tall,mem_filter,mem_univ,true_and]
    split <;> omega
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← mul_sum,
    ← card_filter,filter_mem_eq_inter,univ_inter,sum_rows] at total
  exact total

set_option synthInstance.maxSize 2048 in
theorem pair_floor_with_loss (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (K : Label) (i : K ∈ pairs) :
    18 * (lifted L (univ \ K)).card ≤ mass (rebuild r L) (lifted L (univ \ K)) + 320 +
      (if K ⊆ tall L then 2 else 0) := by
  by_cases both : K ⊆ tall L
  · rw [if_pos both]
    have cut := rebuild_thin_inside ok r (univ \ K)
    have n : (univ \ K).card = 4 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_powersetCard.mp i).2]
    rw [n] at cut
    have hi := cut.excludes ((active_inputs (V := World)).eight29 _)
    have line := raised_line _ hi
    have low := DeepFloors.base_floor cut
    unfold DeepFloors.raised at line
    split at line
    · have := lower_line active_inputs cut
      omega
    omega
  rw [if_neg both,add_zero]
  apply ordered_floor ok r
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp i).2
  by_cases small : (row L b).card ≤ 7
  · exact ⟨a,b,ne,rfl,small⟩
  refine ⟨b,a,ne.symm,pair_comm _ _,?_⟩
  by_contra! big
  apply both
  exact insert_subset (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,by omega⟩))

set_option synthInstance.maxSize 2048 in
theorem sum_nine_through41 (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (long : ∀ a, 6 ≤ (row L a).card)
    (s : (∑ x, (L x).card) ≤ 41) :
    18 * (∑ x, copies (L x).card) ≤
      edgeTotal r.graph L + 2 * (∑ x, copies (L x).card * (L x).card) + 3722 := by
  have total := sum_nine_with r L (fun K => if K ⊆ tall L then 2 else 0)
    (pair_floor_with_loss ok r)
  have unique : (pairs.filter fun K => K ⊆ tall L).card ≤ 1 := by
    have := tall_count long
    have eq (K : Label) (i : K ∈ pairs.filter fun J => J ⊆ tall L) : K = tall L := by
      obtain ⟨m,sub⟩ := mem_filter.mp i
      have := (mem_powersetCard.mp m).2
      exact eq_of_subset_of_card_le sub (by omega)
    exact card_le_one_iff.mpr fun {a b} i j => (eq a i).trans (eq b j).symm
  rw [← sum_filter,sum_const,smul_eq_mul] at total
  omega

end Erdos151.MarkSums
