# Excluding the 31-point distance-158 branch

The weight-136, affine-rank-eight, half-distance-158 reduction
of [Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
cannot have 31 ternary spectral points. This is a computer-assisted
branch exclusion, not a proof of the balanced nine-variable
nonlinearity conjecture or a Lean certificate.

The [large-spectrum lower bound](RANK-EIGHT-D158-TWENTY-SEVEN-OR-MORE-POINTS-MINIMUM-AT-LEAST-EIGHT.md)
and the [unsigned upper bound](RANK-EIGHT-D158-THIRTY-ONE-POINT-TWELVE-CUT-EXCLUSION.md)
limit the minimum cut to 8, 9, 10, or 11. The
[minimum-eleven exclusion](RANK-EIGHT-D158-THIRTY-ONE-POINT-MINIMUM-ELEVEN-EXCLUDED.md)
covers 167 remaining scopes in that branch. At minimum ten, the
[high-rank reduction](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-HIGHER-RANK-BUDGET.md)
and the subsequent short-rank-five, six and seven replays close all
admitted charts. For cut eight and nine, prior low-rank signed census
and phase arguments leave 60 high-rank scopes; the paired moment tests
close nine, and the exact packed replay closes the other 51. Two
physically replayed scopes overlap the paired exclusions and are
counted once.

The last six scopes all have cut nine, short tangent rank six and 12
corrections. Across all eight residues in each scope, no correction
support meets the local palette, rank, signed pins and capacity
constraints together. Thus none requires an opposite-side mean call.
This closes the only remaining cut-nine cases and, with the earlier
[cut-eight result](RANK-EIGHT-D158-THIRTY-ONE-POINT-MINIMUM-EIGHT-EXCLUDED.md),
completes the 31-point branch.

| Minimum cut | Physical scopes | Nominal ordered pairs | Exact physical mean calls | Survivors |
| --- | ---: | ---: | ---: | ---: |
| 8 | 15 | 170,346,389,720 | 6,731 | 0 |
| 9 | 38 | 402,404,679,832 | 193,049 | 0 |

The counts are for the high-rank physical census, including its two
overlaps with the paired screen, not counts of distinct signed orbits.
Only an unsharded terminal record or a complete homogeneous residue
partition is counted. Runs killed before producing terminal records
are not evidence.

## Reproduce the low-cut census

Concatenate [part 0](min89-complete-terminal-part-00),
[part 1](min89-complete-terminal-part-01), and
[part 2](min89-complete-terminal-part-02), then base64-decode.
The compressed SHA-256 is
`502eb79faa337002c1e6718c7f69317a65b65784b7b6731364c0d5c33953ef17`.
Extract into a fresh directory and run `bash replay-cut-cases.sh`
to build the replay, reproduce the independent local keys, and
verify all terminal records and their coverage. Run
`bash replay-cut-cases.sh full` for fresh physical computation
and a byte comparison per residue. The separate paired-moment
archive reproduces the nine eliminations that precede this solver.

The reductions and the external replays are not certified end to
end in Lean. Other spectral sizes and other main profiles are not
excluded by this report. No priority claim is made.
