import MathProofs.Erdos151.RamseyBonus94Cross
import MathProofs.Erdos151.RamseySixPair93

/-! The 76-edge floor adds one to every pair of a six and a
seven meeting exactly once. At 39 incidences this makes the
required weight greater than the available 24. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Bonus94
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

/-- Add the extra edges on the selected pairs before summing. -/
theorem total (p : PairFloors A L) (floor : SixPairFloor A L)
    (long : ∀ a, 6 ≤ (row L a).card) :
    18 * (∑ x, copies (L x).card) + 2 * (∑ K ∈ pairs, pairBonus L K) +
      2 * (singleMeetings L).card ≤
      edgeTotal A L + 2 * (∑ x, copies (L x).card * (L x).card) + 3720 +
        2 * (∑ K ∈ pairs, pairLoss L K) := by
  have one (K) (i : K ∈ pairs) :
      18 * (∑ _x ∈ Frozen.inside L (univ \ K), 1) + 2 * pairBonus L K +
        2 * (if K ∈ singleMeetings L then 1 else 0) ≤
        mass A (Frozen.inside L (univ \ K)) +
          2 * (∑ x ∈ Frozen.inside L (univ \ K), (L x).card) + 248 + 2 * pairLoss L K := by
    rw [sum_const,smul_eq_mul,mul_one]
    by_cases chosen : K ∈ singleMeetings L
    · rw [if_pos chosen]
      obtain ⟨six,size⟩ := single_order long chosen
      have bonus : pairBonus L K = 1 := by simp only [pairBonus,size,six,if_true]
      obtain ⟨a,b,ne,rfl,small⟩ := six
      have low := floor b a ne small size
      unfold restoredOrder at size
      omega
    rw [if_neg chosen]
    have bound := (p K i).2
    unfold restoredOrder at bound
    omega
  have totalSum := sum_le_sum one
  have sub : singleMeetings L ⊆ pairs := (filter_subset _ _).trans (meetings_sub L)
  have count : (∑ K ∈ pairs, if K ∈ singleMeetings L then 1 else 0) =
      (singleMeetings L).card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp only [sum_add_distrib,← mul_sum,count_edges,count_vertices,count] at totalSum
  have n : pairs.card = 15 := by rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]
  simpa only [sum_const,smul_eq_mul,n,mul_one] using totalSum

theorem exclude (h : Rows A L) (p : PairFloors A L) (floor : SixPairFloor A L)
    (long : ∀ a, 6 ≤ (row L a).card) (t : (blank L).card = 3)
    (s : (∑ x, (L x).card) = 39) : False := by
  obtain ⟨lo,hi⟩ := h.singleton_count
  have need : weighted A (fun x => extra (L x).card) ≤ 24 := by
    rcases (show (once L).card = 23 ∨ (once L).card = 24 by omega) with u|u
    · exact eight_double_weight h (by omega) (by omega) (by omega)
    exact (End132.full_weight h t u s).1
  have blankCap := LowPairs.mass_bound h.thin.tf (blank L)
  rw [t] at blankCap
  have := net h p long t s
  have := total p floor long
  have := gain_fee h
  have := exact_ledger h
  have := blank_load_sum A L
  omega

end Erdos151.MarkSums.Bonus94
