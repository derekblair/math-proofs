# Dimension 12: complete Lean verification

The theorem `TernaryCover.ternaryHamming12_burningNumber_ten` in
`lean/Mathproofs/Combinatorics/HammingBurningExact12.lean` proves that an ordered Hamming-ball cover of length ten exists, and that no shorter cover exists. This is the standard ball-cover characterization of the burning number for the ternary Hamming graph of dimension 12, not the all-dimensions conjecture.

The complete proof is built at commit `9d606842ca2c1c4b1c5019a161cc41db3be90d64` with Lean 4.35.0. The [CI job](https://github.com/derekblair/math-proofs/actions/runs/47284379600/job/144877419738) printed:
```
'TernaryCover.ternaryHamming12_burningNumber_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (18296 jobs).
```

Proof path:

1. The four cap counters are related to literal word distances. For a nine-round cover, if the first three balls leave more than 47,646 words, the remaining balls have insufficient volume.
2. Normalization of three column labels and monotonicity under coarsening reduce the small-residue branch to nine profiles. Eight extremal checks use the same semantic counting recurrence.
3. Each normalized fourth-centre class appears in the 3,323-case roster. The complement-mask arithmetic is proved to equal the actual count of words outside the first four balls. Its exact lower bound exceeds 12,333, the volume budget for the final five balls.
4. The three constant words give a ten-round cover; increasing radii with a longer schedule proves the lower bound for every shorter schedule.

SHA-256 of the audited theorem source: `ee8e37bba83d437ec2519fdecb6dca210032d01f44f5f04cba3213a5faed7930`. The results for dimensions 15, 18, 20, 21, and 23 still have exact external replays, not complete Lean proofs.

Update (math-formalize-296, 2026-12-10): dimensions 20 and 23 now have complete Lean proofs, `TokushigeProblem.burningNumber_20` and `TokushigeProblem.burningNumber_23` in `lean/Mathproofs/Combinatorics/TernaryFourBallBurning.lean`. They use a kernel-checked four-ball criterion (see `four-ball-lean/README.md`), not the external replays. Dimensions 15, 18, 21 and 24 still have no complete Lean proof; `TokushigeProblem.sixBurningNumbers_iff` reduces them to four non-existence statements.

Update (math-formalize2-296, 2026-12-10): dimensions 15, 18 and 21 now have complete Lean proofs. `TokushigeProblem.burningNumber_15` and `burningNumber_18` (module `TernaryTwoCentreBurning`) use a kernel-checked two-centre criterion (see `two-centre-lean/README.md`). `TokushigeProblem.burningNumber_21` (module `TernaryProductBurning`) uses kernel-checked product-histogram certificates (see `product-histogram-lean/README.md`). Dimension 24 still has no Lean proof; `TokushigeProblem.sixBurningNumbers_iff_remaining24` reduces the six burning numbers to `¬ HasHammingBurningCover 24 17`. For Problem 12 at k = 7, `Tokushige7.statement7_accepted` (module `TernaryTokushige7`) proves the statement for the centre lists whose first three centres have one of 265 accepted profile shapes, which is 1,434,726 of the 5,852,925 profiles. `Tokushige7.statement7_iff_remaining` reduces the rest of k = 7 to `Tokushige7.Remaining7` (see `tokushige7-lean/README.md`).

Update (math-formalize3-296, 2026-12-10): dimension 24 now has a complete Lean proof, so all six burning numbers of this directory are proved in Lean: `TokushigeProblem.burningNumber_24` and `TokushigeProblem.sixBurningNumbers` (module `TernaryProductBurning`). Of the 20,475 profiles of `H(24,3)`, 4,681 pass the volume test, 14,342 the product test, and the 1,452 mixed rows of `dimension-24/H24-CERT.tsv.gz` a kernel-checked mixed test whose test set ranges jointly over the histograms of the small blocks (`ProductMixed.blocked_of_mixedFit`; see `product-histogram-lean/README.md`). For Problem 12 at k = 7, `acceptedShapes7` now holds all 281 shapes of `GOOD-BALANCED-SHAPES.tsv`, which is 1,442,655 of the 5,852,925 profiles; `Tokushige7.Remaining7` covers the other 4,410,270 (see `tokushige7-lean/README.md`). Problem 12 at k = 7 in full, and at k = 8 and k = 9, is still not proved in Lean.

Update (math-formalize3r-296, 2026-12-10): for Problem 12 at k = 7, Lean now merges coordinate types into larger blocks and uses the 18 symmetries of the first three centres. `Tokushige7.statement7_of_not_residual` (module `TernaryTokushige7Residual`) proves the statement for every centre list unless one of the 18 symmetric images of its profile is among 2,444 explicitly listed profiles (`Tokushige7Walk.residual7`), and `Tokushige7.statement7_iff_residual` reduces the rest of k = 7 to `Tokushige7.Residual7`, the statement for the centre lists with those profiles. With their symmetric images they are 34,326 of the 5,852,925 profiles (a count made outside Lean). A kernel walk over the 379,559 profiles in normal form checks the certificates (see `tokushige7-lean/README.md`). Problem 12 at k = 7 in full, and at k = 8 and k = 9, is still not proved in Lean.
