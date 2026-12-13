import MathProofs.DesignatedAntichainBalance.EndpointTilt
import MathProofs.DesignatedAntichainBalance.Witnesses
import MathProofs.DesignatedAntichainBalance.FourCapOne
import MathProofs.DesignatedAntichainBalance.OmissionRamsey
import MathProofs.DesignatedAntichainBalance.FourDisjoint
import MathProofs.DesignatedAntichainBalance.MarkedNine
import MathProofs.DesignatedAntichainBalance.RegularHammock
import MathProofs.DesignatedAntichainBalance.SplitSix

/-!
# Designated Antichain Balance — Main Entry Point

Packages the unconditional full-poset theorems of the designated-antichain balance program
(`research/reports/2026-11-29-designated-antichain-balance/`):

1. **Perimeter & General Caps** (`Basic`, `Perimeter`):
   - `exists_canonical_order_or_margin`: majority-tournament reduction with unbiased baseline event.
   - `weighted_perimeter_balance`, `sparse_perimeter_balance`: weighted and sparse perimeter bounds.
   - `cap_one_sided_lower_balance`, `cap_one_sided_upper_balance`, `cap_one_sided_triple_balance`:
     one-sided cap `k` balance at `t = 2k + 1` (and `3` for `k = 1`), matching sharp relaxed family.
   - `cap_two_two_ten_balance`: cap-`(2, 2)` balance for `|T| ≥ 10`.
   - `cap_two_one_seven_balance`, `cap_one_two_seven_balance`: cap-`(2, 1)` and cap-`(1, 2)`
     balance for `|T| ≥ 7`.
   - `relaxed_nine_obstruction`, `relaxed_one_sided_sharp`, `abstract_four_twin_tilt_obstruction`.

2. **Exact Small-Poset Witnesses & Endpoint Tilt** (`Witnesses`, `EndpointTilt`):
   - `actual_lower_bound_pr` (general cap-`(p, r)` lower construction at `|T| = p + r + 1`),
     `witness_n7_k0` (`n = 7`, `|T| = 3`, cap-`(1, 1)`, disjoint), `witness_n11_k1` (`n = 11`,
     `|T| = 4`, cap-`(2, 1)`), `witness_n15_k2` (`n = 15`, `|T| = 5`, cap-`(2, 2)`),
     `witness_n14_pairOnly` (`n = 14`, `|T| = 4`, cap-`(2, 1)`), `witness_n16_five` (`n = 16`,
     `|T| = 5`, cap-`(2, 2)`), `witness_n17_uniform` (`n = 17`, `|T| = 4`, cap-`(2, 2)`),
     `witness_n21_uniform` (`n = 21`, `|T| = 5`, cap-`(2, 2)`).
   - `endpoint_tilt_pq_twins`, `endpoint_tilt_three_one_sided`, `endpoint_tilt_five_twins`.

3. **Order-Polytope Marked-Gap Engine** (`MarkedGapPolytope`, `MarkedGap`):
   - `volume_orderPolytope`, `card_linExt_addSlot1`, `card_linExt_addSlot2`,
     `gapSurvival_logConcave`, `prob_all_gap_ge_prod`, `expect_gap_mul_ge`,
     `marked_gap_all_moment_harmonic`, `marked_gap_rank1_product`, `marked_gap_rank2_harmonic`,
     `marked_gap_sq_le_two_sq_mean`, `marked_gap_quad_envelope`, `marked_gap_reverse_moment`,
     `marked_gap_rank2_two`.

4. **Cap-`(1, 1)` Four-Label, Omission Ramsey, and Four-Disjoint** (`FourCapOne`, `OmissionRamsey`,
   `FourDisjointCert`, `FourDisjoint`):
   - `four_cap_one_balance`, `four_cap_one_strict_balance` (`|T| ≥ 4`, cap-`(1, 1)`).
   - `indep_four_omission_balance`, `triangle_free_nine_balance`, `bipartite_seven_balance`,
     `two_matchings_seven_balance`.
   - `four_disjoint_omissions_balance`, `four_disjoint_omissions_strict_balance`,
     `indep_four_flagged_balance`, `overlap_budget_balance`, `conflict_count_balance`.

5. **Marked-Nine Non-Realizability & Regular Hammocks** (`MarkedNine`, `RegularHammock`):
   - `second_slot_competition`, `reverse_moment_bound`, `heavy_first_budget_le_two`,
     `S9_obstruction`, `M9_not_realizable`, `S9_not_realizable`.
   - `card_linExt_prefixPoset_exact`, `hammock_word_count_eq`, `hammock_swap_ratio_le`,
     `regular_hammock_five_balance` (`51 / 151`), `regular_hammock_six_balance` (`9 / 25`),
     `six_product_weight_obstruction`, `six_product_weight_not_realizable`.

6. **Unilateral Cap-Two Pin Bounds, Sharp `1 / 9` Family, and Split-Six** (`UnilateralPinCert`,
   `UnilateralPin`, `SplitSix`):
   - `sole_pair_is_01`, `unilateral_pair_free_pin_lt_eighth` (`< 1 / 8`),
     `unilateral_pin_deficit_29_120` (`< 1/3 - 29β/120`), `unilateral_pin_medium_M21`
     (`2/7 ≤ β → ≤ 9/44`), `unilateral_pin_high_M2500` (`β ≤ 3/1250 → < 5/24`),
     `unilateral_pin_high_M_2pow24` (`β ≤ 6/2^24 → < 1/6`).
   - `twoStar_isUnilateralTriple`, `twoStar_not_strictBalance`, `twoStar_pin_prob`,
     `twoStar_pin_tendsto_one_ninth`.
   - `private_cohort_common_gate_pin_le` (`≤ 8 / 45`).
   - `split_six_cross_bias_eq`, `split_six_cross_bias_le`, `split_six_pair_free_balance`,
     `split_six_unomitted_left_balance`, `split_six_unomitted_right_balance`,
     `split_six_mixed_medium_balance_left`, `split_six_mixed_medium_balance_right`,
     `split_six_mixed_high_M_balance_left`, `split_six_mixed_high_M_balance_right`,
     `split_six_both_high_M_balance`, `split_six_mixed_private_cohort_balance_left`,
     `split_six_mixed_private_cohort_balance_right`.
-/

namespace DesignatedAntichainBalance

open PosetSharedMiddle

/-- Bundled headline summary for all unconditional finite-poset balance thresholds proved across
the designated-antichain balance formalization. -/
theorem headline_balance_thresholds :
    (∀ {α : Type*} [PartialOrder α] [Fintype α] {T : Finset α},
      IsDesignatedAntichain T → HasSideCaps T 1 1 → 4 ≤ T.card → HasStrictBalance T) ∧
    (∀ {α : Type*} [PartialOrder α] [Fintype α] {T : Finset α},
      IsDesignatedAntichain T → HasSideCaps T 2 1 → 7 ≤ T.card → HasStrictBalance T) ∧
    (∀ {α : Type*} [PartialOrder α] [Fintype α] {T : Finset α},
      IsDesignatedAntichain T → HasSideCaps T 2 2 → 10 ≤ T.card → HasStrictBalance T) ∧
    (∀ {α : Type*} [PartialOrder α] [Fintype α] {T : Finset α},
      IsDesignatedAntichain T → HasDisjointOmissions T → 4 ≤ T.card → HasStrictBalance T) :=
  ⟨fun hT hcaps hcard => by
      classical exact four_cap_one_strict_balance hT hcard hcaps,
   fun {α} _ _ {T} hT hcaps hcard => by
      have hα : 0 < Fintype.card α := lt_of_lt_of_le (by omega) (Finset.card_le_univ T)
      have hpos : (0 : ℝ) < 1 / (6 * (Fintype.card α : ℝ) ^ 3) := by positivity
      exact hasStrictBalance_of_margin (by linarith) (cap_two_one_seven_balance hT hcaps hcard),
   fun {α} _ _ {T} hT hcaps hcard => by
      have hα : 0 < Fintype.card α := lt_of_lt_of_le (by omega) (Finset.card_le_univ T)
      have hpos : (0 : ℝ) < 1 / (6 * (Fintype.card α : ℝ) ^ 4) := by positivity
      exact hasStrictBalance_of_margin (by linarith) (cap_two_two_ten_balance hT hcaps hcard),
   fun hT hdisj hcard => by
      classical exact four_disjoint_omissions_strict_balance hT hcard hdisj⟩

/-- Bundled headline summary for all unconditional unilateral cap-two pin bounds. -/
theorem headline_unilateral_pin_bounds :
    (∀ {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] {T : Finset α},
      IsUnilateralTriple T → ∀ (σ : Fin 3 ≃ T),
      (∀ i j : Fin 3, i < j → (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) →
      pinProb T (σ 2).1 < 1 / 3 - 29 * prob (IsBaseline T) / 120) ∧
    (∀ {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] {T : Finset α},
      IsUnilateralTriple T → ∀ (σ : Fin 3 ≃ T),
      (∀ i j : Fin 3, i < j → (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) →
      (2 : ℝ) / 7 ≤ prob (IsBaseline T) → pinProb T (σ 2).1 ≤ 9 / 44) ∧
    (∀ {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] {T : Finset α},
      IsUnilateralTriple T → ∀ (σ : Fin 3 ≃ T),
      (∀ i j : Fin 3, i < j → (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) →
      prob (IsBaseline T) ≤ 3 / 1250 → pinProb T (σ 2).1 < 5 / 24) ∧
    (∀ {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] {T : Finset α},
      IsUnilateralTriple T → ∀ (σ : Fin 3 ≃ T),
      (∀ i j : Fin 3, i < j → (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) →
      prob (IsBaseline T) ≤ 6 / (2 : ℝ) ^ 24 → pinProb T (σ 2).1 < 1 / 6) ∧
    (∀ {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] {T : Finset α},
      HasPrivateCohortsCommonGate T → ∀ (σ : Fin 3 ≃ T),
      (∀ i j : Fin 3, i < j → (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) →
      pinProb T (σ 2).1 ≤ 8 / 45) :=
  ⟨fun hU σ hmaj => unilateral_pin_deficit_29_120 hU σ hmaj,
   fun hU σ hmaj hβ => unilateral_pin_medium_M21 hU σ hmaj hβ,
   fun hU σ hmaj hβ => unilateral_pin_high_M2500 hU σ hmaj hβ,
   fun hU σ hmaj hβ => unilateral_pin_high_M_2pow24 hU σ hmaj hβ,
   fun hP σ hmaj => private_cohort_common_gate_pin_le hP σ hmaj⟩

end DesignatedAntichainBalance
