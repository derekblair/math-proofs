# Rank-seven row 24 is excluded by exact computation

All 8,744 indexed defect profiles for the alternate projection of this
signed short orbit are excluded. The outer fibre counts 6–9 and 15–21
account for [3,023 profiles](RANK-SEVEN-U83-ROW-TWENTY-FOUR-OUTER-FRONTIER.md),
size 10 for [527 profiles](RANK-SEVEN-U83-ROW24-TEN-FIBRE-EXCLUDED.md),
and size 11 for [909 profiles](RANK-SEVEN-U83-ROW24-ELEVEN-FIBRE-EXCLUDED.md).
The remaining size-12, size-13 and size-14 groups have 1,462, 1,487
and 1,336 profiles respectively. The regenerated affine-period
bound excludes 700 of these; exact support and phase joins exclude
the remaining 3,585. The selected middle solvers tested 1,317 phase
trials without finding a compatible projected signing.

The finishing solver adds a necessary cut interval. A topology fixes a
multiset of physical fibre multiplicities in each two- or three-channel
membership bin. If the cut negates d sites of a bin, the sum of fibre sizes
over those sites lies between the sum of the d smallest and d largest
multiplicities, counting unused positions as zeros. Add intervals over
disjoint bins. Reject only when the resulting interval for the long
Walsh coefficient cannot meet the original short-dependent bound. Full
tests for the surviving layouts and signings are unchanged. An external
audit compares 3,000 bin extrema, 20 finite profiles, and a synthetic
positive control. This is an engineering speedup in this computation,
not a new asymptotic algorithm.

Run `bash replay-rank7-row24-middle.sh ledger` to regenerate and check
coverage, `verify` to also rerun the terminal difficult and nonzero-trial
profiles, or `full` to replay every middle solver profile. This is not an
end-to-end Lean proof. Five rank-seven signed short orbits in the
minimum-ten branch remain, and the original open problem is not solved.
