# Strict Balance Inside Designated Antichains (PR #146)

This preprint documents the unconditional Lean 4 formalization of pull request
`#146` (`research/reports/2026-11-29-designated-antichain-balance/`), comprising
16 submodules plus umbrella under
[`lean/MathProofs/DesignatedAntichainBalance/`](../../lean/MathProofs/DesignatedAntichainBalance/)
(17 files, 35,720 lines, Lean 4.35.0 + Mathlib `56a005855`, all 2,532
declarations checked for standard axioms `propext`, `Classical.choice`,
`Quot.sound` only, zero `sorry`, zero `native_decide`, zero `decide +kernel`,
zero `set_option` overrides):

1. **Perimeter, side-cap, and endpoint-tilt thresholds** (`Basic`, `Perimeter`,
   `EndpointTilt`): `exists_canonical_order_or_margin`,
   `twin_prob_before_eq_half`, `weighted_perimeter_balance`,
   `sparse_perimeter_balance`, `cap_one_sided_lower_balance` /
   `cap_one_sided_upper_balance` (`|T| >= 2k + 1`),
   `cap_one_sided_triple_balance` (`|T| >= 3`), `cap_two_one_seven_balance` /
   `cap_one_two_seven_balance` (`|T| >= 7`), `cap_two_two_ten_balance`
   (`|T| >= 10`), `endpoint_tilt_pq_twins`, `endpoint_tilt_three_one_sided`,
   `endpoint_tilt_five_twins`, and relaxed obstructions
   (`relaxed_nine_obstruction`, `relaxed_one_sided_sharp`,
   `abstract_four_twin_tilt_obstruction`).
2. **General lower construction and exact bitmask-DP witnesses** (`Witnesses`):
   `actual_lower_bound_pr` (`|T| = p + r + 1` for every `1 <= p + r`) and seven
   kernel-verified counterexample posets (`witness_n7_k0`, `witness_n11_k1`,
   `witness_n14_pairOnly`, `witness_n15_k2`, `witness_n16_five`,
   `witness_n17_uniform`, `witness_n21_uniform`).
3. **Order-polytope marked-gap engine** (`MarkedGapPolytope`, `MarkedGap`):
   `volume_orderPolytope`, `card_linExt_addSlot1`, `card_linExt_addSlot2`,
   `gapSurvival_logConcave`, `prob_all_gap_ge_prod`, `expect_gap_mul_ge`,
   `marked_gap_all_moment_harmonic`, `marked_gap_rank1_product`,
   `marked_gap_rank2_harmonic`, `marked_gap_sq_le_two_sq_mean`,
   `marked_gap_quad_envelope`, `marked_gap_reverse_moment`, and
   `marked_gap_rank2_two`.
4. **Cap-(1,1), omission-graph Ramsey, four disjoint omissions, and overlap
   budgets** (`FourCapOne`, `OmissionRamsey`, `FourDisjointCert`,
   `FourDisjoint`): `four_cap_one_balance`, `four_cap_one_strict_balance`,
   `indep_four_omission_balance`, `ramsey_R33_six`, `ramsey_R34_nine`,
   `triangle_free_nine_balance`, `bipartite_seven_balance`,
   `two_matchings_seven_balance`, `four_disjoint_omissions_balance`,
   `four_disjoint_omissions_strict_balance`, `indep_four_flagged_balance`,
   `overlap_budget_balance`, and `conflict_count_balance` (bundled in
   `headline_balance_thresholds`).
5. **Marked-nine non-realizability and regular hammocks** (`MarkedNine`,
   `RegularHammock`): `second_slot_competition`, `reverse_moment_bound`,
   `heavy_first_budget_le_two`, `S9_obstruction`, `M9_not_realizable`,
   `S9_not_realizable`, `card_linExt_prefixPoset_exact`, `hammock_word_count_eq`,
   `hammock_swap_ratio_le`, `regular_hammock_five_balance` (`51/151`),
   `regular_hammock_six_balance` (`9/25`), `six_product_weight_obstruction`, and
   `six_product_weight_not_realizable`.
6. **Unilateral cap-two pin bounds, sharp `1/9` family, and split-six balance**
   (`UnilateralPinCert`, `UnilateralPin`, `SplitSix`, `Main`):
   `sole_pair_is_01`, `unilateral_pair_free_pin_lt_eighth` (`< 1/8`),
   `unilateral_pin_deficit_29_120` (`< 1/3 - 29*beta/120`),
   `unilateral_pin_medium_M21` (`<= 9/44` for `beta >= 2/7`, 79-leaf
   certificate), `unilateral_pin_high_M2500` (`< 5/24` for `beta <= 3/1250`),
   `unilateral_pin_high_M_2pow24` (`< 1/6` for `beta <= 6/2^24`),
   `private_cohort_common_gate_pin_le` (`<= 8/45`; bundled in
   `headline_unilateral_pin_bounds`), sharp `1/9` family `TwoStar b`
   (`twoStar_pin_prob`, `twoStar_pin_tendsto_one_ninth`), and all six
   unconditional split-six balance regimes (`split_six_cross_bias_eq`,
   `split_six_pair_free_balance`, `split_six_unomitted_*_balance`,
   `split_six_mixed_medium_balance_*`, `split_six_mixed_high_M_balance_*`,
   `split_six_both_high_M_balance`, `split_six_mixed_private_cohort_balance_*`).

## Files and PDF status

- `paper.tex` — pure-ASCII LaTeX manuscript claiming strictly what the 17 Lean
  files prove (100% of `\lean{...}` declarations verified against fresh
  Lean 4.35.0 `.olean` constant dumps).
- `paper.pdf` — compiled 12-page PDF matching `paper.tex` (SHA-256
  `a329fbe8ca88fc46b566a2f004b40159fa3c9e334a9e5f8bf0852176c90a188f`, built
  deterministically with `SOURCE_DATE_EPOCH=1797120000` via `pdflatex`
  TeX Live 2023/Debian; byte-identical across two clean builds, zero warnings,
  zero overfull boxes, 24/24 embedded Type 1 fonts, all 12 pages visually
  inspected). Rebuild with:
  ```sh
  SOURCE_DATE_EPOCH=1797120000 pdflatex -interaction=nonstopmode -halt-on-error paper.tex && \
  SOURCE_DATE_EPOCH=1797120000 pdflatex -interaction=nonstopmode -halt-on-error paper.tex
  ```
- Verification receipt: [`../../VERIFY-146.md`](../../VERIFY-146.md).
- Lean family documentation: [`../../lean/docs/designated-antichain-balance.md`](../../lean/docs/designated-antichain-balance.md).
- Preserved original research dossier: [`../../research/reports/2026-11-29-designated-antichain-balance/`](../../research/reports/2026-11-29-designated-antichain-balance/).
