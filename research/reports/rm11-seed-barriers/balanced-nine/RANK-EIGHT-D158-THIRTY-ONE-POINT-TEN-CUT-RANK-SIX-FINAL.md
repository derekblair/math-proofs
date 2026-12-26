# The 31-point minimum-ten cut cannot have short tangent rank six

The [all-full-rank replay](RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SIX-ALL-FULL.md) and the [remaining mixed-rank budgets](RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SIX-MIXED-WEIGHTS.md) leave just the signed Fourier profiles (31,31,20) and (31,34,20), up to exchange of the two size-ten cells, in the 31-point rank-six minimum-ten branch. This replay excludes both. Together with the previous rank-five result, the 31-point minimum-ten branch can only have rank seven. Other cuts and [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4) remain open.

Fix A as the size-ten weight-31 signed spatial template with a zero unsigned coefficient, and C as the unique rank-five size-eleven template of lifted weight 20. The unsigned capacity of A and C alone restricts the relative linear maps. The [linear search](rank6-mixed20-loose.cpp) takes one representative modulo the 32,256-element template stabilizer preserving both unsigned profile and signed mask up to shift. At each finished map it tries all shifts of the signed C support. Let D be the complement of the symmetric difference of A and shifted C. The actual B support differs from D precisely at the even-multiplicity positions. The rank-six budget identity is 64 + 2Z − T = 9n0 + 3n2. At T=82 no multiplicity-zero positions are allowed, and the multiplicity-two count is zero or two; at T=85 it is exactly one. Thus a defect can only insert a point from the symmetric difference of A and C or remove one from their intersection. Every permitted set of defects is tested, with the prescribed size of B. We reject by the necessary translate-overlap histogram of B and then its exact affine transport and unsigned capacity against A and C.

| B weight | Complete linear maps | Relevant shifts | Defect comparisons | Matching histograms | Exact completions |
|---|---:|---:|---:|---:|---:|
| 31 | 79,872 | 2,959,872 | 824,381,088 | 96 | 0 |
| 34 | 79,872 | 2,032,848 | 44,946,288 | 0 | 0 |

The histogram loop updates each overlap by the exact signed changes from one or two toggles; the two-toggle term is included at their difference. Every matching histogram is recomputed directly from the resulting mask. The [driver](replay-mixed20-loose.sh) builds all input catalogues, reproduces both [weight-31](mixed20-loose-31.log) and [weight-34](mixed20-loose-34.log) outputs, and repeats the same partition with a different basis selection order. Both basis orders agree on the number of final placements, shifts, defect comparisons and hits.

This is exact external replay with written geometry, not an end-to-end Lean proof or a solution of the original problem.
