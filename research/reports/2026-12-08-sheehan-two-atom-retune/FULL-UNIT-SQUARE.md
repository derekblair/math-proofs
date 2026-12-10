# Extension to all uniform weights in the unit square

This is a stacked, non-merging follow-up to [draft #343 at 10fa4c62](https://github.com/derekblair/math-proofs/tree/10fa4c6203c992eb294c898d603a75734b805b0d/research/reports/2026-12-08-sheehan-two-atom-retune). It retains the same fixture, the same two atoms chosen for every root, and the same coefficient extraction, but removes the hypothesis 2β≤α. It applies to every 0<α≤1 and 0<β≤1. It is an exact externally checked calculation, not Lean, a priority claim, or a solution to Sheehan.

Keep both terms of [Liu–Liu–Ning Corollary 2.6](https://arxiv.org/html/2611.06985v1#S2), namely P(E)+P(E)Φ(E)/μ(E)≤1. For the pure positive atom with 11 selected coordinates and uniform zero load 15α^15 at all of them, this implies
`p ≤ β / ((1+15α^15)^11+β^11)^(1/11)`.
For the pure zero atom with 15 selected coordinates and product P₀ as in the preceding draft, it implies
`1−p ≤ α / (P₀+α^15)^(1/15)`.
These upper bounds must sum to at least one if both events pass. The attached code certifies a strict reverse inequality over the closed unit square for both parity polynomials. At zero weights the displayed bounds extend continuously; the probability criterion itself is only used for positive weights.

On a closed box, form the positive-side upper bound by replacing the numerator β with βU and replacing the two increasing terms in its denominator with their lower-endpoint values. Use a dyadic grid with denominator 16384 and binary search by raising to power 11 to round this upper bound upward. The search starts at 1, a valid upper bound since βU≤1 and the denominator is at least 1. Then check strictly that the other term has upper bound less than 1 minus that rounded rational, using αU for the numerator and both lower endpoints for its denominator. This last comparison is raised to power 15. All operations are BigInt. Boxes that fail this sufficient comparison are bisected along the longer side; child boxes overlap at their common closed edge and cover the parent. The replay certifies 881 and 974 terminal boxes, respectively, with maximum depth 20 and no undecided boxes.

`node full-unit-square.cjs` has no nonstandard dependencies. Source SHA-256 `287bcde4f67e08fce5b03d204ace6be512a918084a0b689a604845cd058e1aa7`; author external replay exit 0. Written source-to-coefficient and root-transport reasoning is inherited from #343; this variant has not undergone independent exact-head replay. The result does not cover a uniform weight above 1, nonuniform weights or different constructions.
