# Rank-seven row 9 is excluded

The rank-seven, 31-point, minimum-ten branch of Lou, Xu and Wang's
[balanced nine-variable nonlinearity problem](https://arxiv.org/html/2610.17897v2#S4)
has a 27-row short-orbit catalogue. Row 9, with unsigned short
weight 80, has no extension in this branch. The excluded count is
**26 of 27**. Row 11 remains open, and this does not settle the
other branches or the original problem.

## Complete exact coverage

Every quotient size from 6 through 21 is accounted for. There are
10,218 indexed profiles: 36 ruled out by the affine support bound
and 10,182 checked by the exact projected and physical solver.
The ledgers record 14,794 nominal phase trials, 1,542 compatible
projected signings and zero physical survivors. Counts are solver
trials, not numbers of distinct signings or physical sets.

The final two sizes contribute all 2,781 remaining profiles.
Size 17 has 1,491 indexed profiles, 2,920 nominal trials and 258
compatible projected signings. Size 18 has 1,290 indexed profiles,
4,846 nominal trials and 571 compatible projected signings.
Both had zero physical survivors.

## Replay

Run `bash replay-rank7-row9-all.sh ledger` to regenerate and verify
the coverage over all six ledger bundles, `verify` to additionally
rerun selected exact searches, or `full` to rerun every unscreened
profile. The exact arithmetic is external computation, not an
end-to-end Lean proof.
