# Row 21: quotient sizes 8 through 11 are excluded

All 123 indexed profiles at these sizes are excluded: 14 by the
affine-period bound and 109 by exact support and phase joins.
None of the 109 produced a compatible projected signing. These
checks use the default row-21 projection. Only the order of
visiting the channel banks was varied where required.

Run `bash replay-rank7-row21-low.sh ledger` to regenerate the
index and affine skips, `verify` to rerun four selected cases,
or `full` to rerun all 109 exact solver cases. This is not a
Lean proof and does not close row 21 or the original problem.

The separate row-19 transcripts record fresh replay of the
five final middle cases and the post-guard seventeen-fibre case.
