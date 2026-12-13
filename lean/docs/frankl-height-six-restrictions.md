# Density and Structural Restrictions for Height-Six Frankl Counterexamples (PR #147)

**[PARTIAL — Formalized Increment Proved]** All 11 submodules in [`lean/MathProofs/FranklHeightSixRestrictions/`](../MathProofs/FranklHeightSixRestrictions/) and the umbrella [`lean/MathProofs/FranklHeightSixRestrictions.lean`](../MathProofs/FranklHeightSixRestrictions.lean) (12 files, 8,445 lines) are kernel-checked at Lean 4.35.0 + Mathlib `56a005855` with `-DwarningAsError=true`. Every declaration in `FranklHeightSixRestrictions.*` depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `native_decide`, zero `decide +kernel`, and zero `set_option` overrides.

## Relation to PR #138 (`FranklHeightSix`)

PR #138 (merged on `master` at `lean/MathProofs/FranklHeightSix/`) proves the unconditional **lower bound** `|F| ≥ 4n + 10` (`FranklHeightSix.headline`) and `n ≥ 12` (`FranklHeightSix.Counterexample.twelve_le_ground`), together with Vaughan's three-sets theorem (`vaughanThree`) and the Bošnjak–Marković `n ≤ 11` theorem (`franklEleven`), for every minimum empty-set-free strict-majority Frankl counterexample `IsMinimum 6 F` of inclusion height at most six.

PR #147 (`research/reports/2026-11-29-frankl-height-six/`) attacks the complementary **upper-bound and structural side**. The bridge `isMinimum_complement_params` in `Normalized.lean` imports `FranklHeightSix.headline` and `Counterexample.twelve_le_ground` directly (without re-proving anything from PR #138) so that every `IsMinimum 6 F` over `ℕ` yields a normalized complement family `G = complementFamily F` of size `|G| = 2t` with `2n + 5 ≤ t`, `12 ≤ n`, exact chain rank `chainRank G ≤ 5`, and half-frequency `t ≤ pointOccurs G x` on `U = ground F`.

## Headline statements

| Theorem | Status | Statement |
|---|---|---|
| `FranklHeightSixRestrictions.counterexample_card_le_sauer_shelah` | **[PROVED]** | Sauer–Shelah VC upper bound `|F| ≤ ∑_{i < h} C(n, i)` for every `FranklHeightSix.Counterexample h F` (in particular height `h = 6`). |
| `FranklHeightSixRestrictions.counterexample_universal_rank_three_plane_cap` | **[PROVED]** | Universal rank-3 plane cap `10 * occurs G P ≤ 3 * |F| + 22 * n` (and six-line exterior cover `six_rank_two_exterior_cover`). |
| `FranklHeightSixRestrictions.three_distinct_pair_planes_no_cutoff` | **[PROVED]** | No-cutoff three-distinct-pair-planes union bound `(6 - η) * |L₁ ∪ L₂ ∪ L₃| ≤ 4n + η`. |
| `FranklHeightSixRestrictions.minimal_deletion_dichotomy` / `pointSystem_of_minimal` | **[PROVED]** | Minimal deletion dichotomy, point-witness transfer (`dominated_point_transfer`), exact pair / rank-2 seed lower bounds, and two-layer upper-fiber excess (`card_mul_le_residual_of_two_layers`). |
| `FranklHeightSixRestrictions.conditional_linear_family_bound` / `_sharper_` | **[CONDITIONAL]** | Conditional `|F| ≤ 40n` linear family-size propagation from explicit rank-2 and rank-3 container/size caps (`n ≥ 1,800,000` and `n ≥ 749,620`). |
| `FranklHeightSixRestrictions.rank_three_u_le_t` / `rank_three_double_count` | **[PROVED]** | Unconditional `g(P) + ℓ(P) ≤ t` and exact block-hypergraph double count `(g - 1 - x)(u - 2x) ≤ M(r₀ + 1 - M)` with `M ≤ t - u - x + 2 + 2d`, `d² ≤ 2g`. |
| `FranklHeightSixRestrictions.isMinimum_rank_three_occupancy_cap_70` / `_691` / `_69` | **[PROVED]** | Strong rank-3 plane occupancy caps on `IsMinimum 6 F`: `< 0.70 t` (`n ≥ 22,997`), `< 0.691 t` (`t ≥ 276,000`), and `< 0.69 t` (`t ≥ 365,700`). |
| `FranklHeightSixRestrictions.AmbientThirdIntersection.exists_large_low_rank_low` / `_middle` / `_high` | **[PROVED]** | At `n ≥ 23,000`, every normalized family has a member of rank `≤ 3` of size `> 0.113n` (`t ≥ 2n - 1`), `> 0.1242n` (`t ≥ 12n`), and `> 0.12477n` (`10t ≥ 159n`), via Bonferroni, Cauchy–Schwarz, and the weighted rank-4 star moment `weighted_star_triple_bound`. |
| `FranklHeightSixRestrictions.AmbientThirdIntersection.isMinimum_exists_long_line_low` / `_middle` / `_high` | **[PROVED]** | Direct unconditional long rank-2 line existence on `IsMinimum 6 F` at `n ≥ 23,000`: `> 0.02607n` always, `> 0.02925n` for `t ≥ 12n`, and `> 0.02952n` for `10t ≥ 159n` (combining `IsMinimum.separating`, `PlaneOccupancyCap`, and `AmbientThirdIntersection`). |
| `FranklHeightSixRestrictions.StarMoment.cubic_star_moment_two` / `_sharp_second` | **[PROVED]** | Explicit finite cubic star-moment bounds `P ≤ α/4 + 2α²` (`0 ≤ α ≤ 1/8`) and `P ≤ α/4 + (3/2)α² + 28α³` (`0 ≤ α ≤ 1/16`). |
| `FranklHeightSixRestrictions.StarMoment.cubic_star_moment_third_order_upper` | **[PROVED]** | Sharp third-order upper envelope: for literal finite nonempty `InterClosed F`, `∀ ε > 0, ∃ α₀ > 0` such that `(P - α/4 - (3/2)α²)/α³ ≤ -4 + ε` for all `0 < α ≤ α₀`. |
| `FranklHeightSixRestrictions.ProjectivePlaneSharpness.cubic_star_moment_third_order_sharp` | **[PROVED]** | Explicit `PG(2, q)` projective-plane family (`projPlaneFamily q`, `projPlaneFamily_interClosed`) over `ZMod q` with exact rational formulas (`projPlane_second_order_quotient`, `projPlane_third_order_quotient`) proving `-4 < (P_q - α_q/4 - (3/2)α_q²)/α_q³ ≤ -4 + ε` along infinitely many primes `q`. |
| `FranklHeightSixRestrictions.frankl_height_six_restrictions_isMinimum_headline` | **[PROVED]** | Bundled unconditional restrictions on `IsMinimum 6 F` for `n ≥ 23,000`. |
| `FranklHeightSixRestrictions.frankl_height_six_restrictions_star_moment_headline` | **[PROVED]** | Bundled sharp three-term cubic star-moment theorem (PR #147 HEAD commit `86d09bd54`). |

## Proof map

All modules live under `lean/MathProofs/FranklHeightSixRestrictions/` and are imported into the default build via `lean/MathProofs/FranklHeightSixRestrictions.lean` and `lean/Mathproofs.lean`.

| Module | Lines | Origin in PR #147 | Role |
|---|---:|---|---|
| `VCHeight` | 152 | Ported from `frankl-vc-height-sauer-shelah.lean` + bridge | Shattered-set lifting, chain extraction, Sauer–Shelah bound on arbitrary ground sets and `FranklHeightSix.Counterexample h F`. |
| `Normalized` | 402 | Shared defs + new `chainRank` & PR #138 bridge | `InterClosed`, `occurs`, `pointOccurs`, `Normalized`, `chainRank`, `complementFamily`, `normalized_complementFamily`, `isMinimum_complement_params`, rank-4 disjoint excess. |
| `UniversalPlane` | 856 | Ported from `frankl-height-six-universal-plane-full.lean` + bridge | Bucket deficiency bound, exterior rank-3 planes, `universal_rank_three_plane_cap`, `six_rank_two_exterior_cover`, `counterexample_universal_rank_three_plane_cap`. |
| `ThreePairPlanes` | 609 | Ported from `frankl-height-six-three-pair-distinct-no-cutoff-full.lean` | Pair-plane intersection and three-distinct-pair-planes no-cutoff union bound `three_distinct_pair_planes_no_cutoff`. |
| `PointWitness` | 499 | Ported from `...-finite-reduction-point-witness.lean` + `...-upper-fiber-excess.lean` | `PointSystem`, minimal deletion dichotomy, point-witness transfer, pair/seed lower bounds, two-layer upper-fiber excess. |
| `LinearPropagation` | 332 | Ported from `frankl-height-six-linear-20-propagation.lean` | Conditional `40n` linear family-size propagation (`n ≥ 1,800,000` and `n ≥ 749,620`). |
| `PlaneOccupancyCap` | 1,692 | **New paper-to-Lean** (`frankl-plane-cap-64m.md`, `frankl-990k-cutoff.md`, `frankl-23000-cutoff.md`) | Steps 1–3 (`rank_three_u_le_t`, `rank_three_double_count`, `rank_three_occupancy_cap_{70,691,69}`) and direct `IsMinimum 6 F` corollaries. |
| `AmbientThirdIntersection` | 1,457 | **New paper-to-Lean** (`frankl-ambient-third-intersection.md`, `frankl-23000-cutoff.md`, `Frankl23000Ambient.lean`) | Trace marginal bound, triple-intersection expectation, Bonferroni/CS/weighted rank-4 star moment, `exists_large_low_rank_{low,middle,high}`, separating rank-1 atomicity, and `isMinimum_exists_long_line_{low,middle,high}`. |
| `StarMoment` | 1,585 | **New paper-to-Lean** (`frankl-rank-star-moment.md`, `FranklStarMomentScalar.lean`) | Private-point reduction, bottom removal, weighted CS, Hölder, utilization deficit bound, `cubic_star_moment_two`, `cubic_star_moment_sharp_second`, and constructive `cubic_star_moment_third_order_upper`. |
| `ProjectivePlaneSharpness` | 700 | **New paper-to-Lean** (`frankl-rank-star-moment.md`) | Normalized `Proj2 q` coordinates, cross-product unique join/meet, `card_bundle = q + 1`, literal `InterClosed (projPlaneFamily q)`, exact rational quotients, and `cubic_star_moment_third_order_sharp`. |
| `Main` | 160 | New summary entry point | Bundled headlines `frankl_height_six_restrictions_isMinimum_headline` and `frankl_height_six_restrictions_star_moment_headline`. |
| `FranklHeightSixRestrictions` | 1 | Umbrella | Re-exports `MathProofs.FranklHeightSixRestrictions.Main`. |

## Explicitly outside Lean scope (unformalized written claims of PR #147)

The following claims in the preserved research dossier `research/reports/2026-11-29-frankl-height-six/` remain written proofs and/or unexecuted Python/JavaScript audit scripts only, and are **not** formalized in Lean:

1. **Finite ground-label cutoffs (`n < 64,000,000` down to `n < 23,000`):** the full finite-counterexample upper bounds on `n` (including `frankl-23000-cutoff.md`, `frankl-24000-cutoff.md`, `frankl-990k-cutoff.md`, `frankl-plane-cap-64m.md`).
2. **High-mass bridge (`t ≤ 19n`):** the seeded-stage argument ruling out `t > 19n` (`frankl-23000-high-mass.md`, `frankl-24000-cutoff.md`).
3. **Projected quartic and cubic cell certificates:** the rational cell decompositions and overlap minimizations on `(T, K) ∈ {(12, 0.02607), (15.9, 0.02925), (19, 0.02952)}` that would combine with our formalized `isMinimum_exists_long_line_{low,middle,high}` and an unformalized `t ≤ 19n` bridge to conclude `n < 23,000`.
4. **Additional dossier notes:** asymptotic line-size / near-cover / dense-pair exclusions and auxiliary numerical exploration notes not listed in the table above.
5. **Safety-governed dossier scripts:** per the verification brief safety addendum, all `.py` and `.js` scripts under `research/reports/2026-11-29-frankl-height-six/` were audited as text only and never executed. All 147 files under `research/reports/2026-11-29-frankl-height-six/` remain completely unmodified from commit `86d09bd54`.

- Preprint: [`preprints/frankl-height-six-restrictions/paper.tex`](../../preprints/frankl-height-six-restrictions/paper.tex) (PDF pending compilation on a TeX-equipped host).
- Verification receipt: [`VERIFY-147.md`](../../VERIFY-147.md).
