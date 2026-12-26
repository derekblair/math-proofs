# All 27 signed short orbits are excluded in the rank-seven minimum-ten branch

The final signed short orbit, row 11, cannot extend to a candidate
in the rank-seven, 31-point, minimum-ten branch of Lou, Xu and
Wang's [balanced nine-variable nonlinearity problem](https://arxiv.org/html/2610.17897v2#S4).
The [previous orbit closure](RANK-SEVEN-U80-ROW9-EXCLUDED.md)
left only this row. This closes the 27-orbit catalogue in this
branch by exact computation. It does **not** settle the original
open problem or certify any other branch. It is not an end-to-end
Lean proof.

## Row 11 in plane (6,10)

The exact census covers all 4,858 profiles in the alternative
coordinates: 84 are stopped by the affine support bound and 4,774
by exact search. There were 55,687 nominal phase trials, three
compatible projected signings, and no physical survivor. These
are trial counts, not counts of distinct physical sets.

The [initial batch](RANK-SEVEN-U80-ROW11-PLANE-6-10-FIRST.md)
and the [next batch](RANK-SEVEN-U80-ROW11-PLANE-6-10-THIRTEEN-FIFTEEN.md)
covered 2,406 profiles. The closing batch accounts for all
2,452 others, at sizes 14 and 16 through 20. The final size-20
profile (index 46) was excluded in forced order 2301. It tested
21,998 nominal phases with no compatible projected signing.
The search can defer expensive unconstrained banks at sizes 19
and 20: once a support layout is placed, all missing channel
conditions are still checked by the complete phase search.

Run `bash replay-rank7-row11-plane-6-10-all.sh ledger` for regenerated
coverage in all three bundles, `verify` for selected fresh solver
runs, or `full` for every unscreened profile. The independent
plane audit checks that these coordinates have the same signed
short support and frequency zeros as the default coordinates.
