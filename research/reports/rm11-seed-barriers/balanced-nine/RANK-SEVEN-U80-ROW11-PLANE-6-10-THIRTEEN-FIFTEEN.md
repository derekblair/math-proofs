# Row 11, alternative plane: sizes 13 and 15 excluded

The exact computation rules out all 1,599 profiles at quotient
sizes 13 and 15 in plane (6,10). At size 13 the affine bound
covers four profiles and the solver covers 874; there were no
compatible phase signings. At size 15 all 721 profiles were
searched, with 49 nominal phase trials and zero compatible
projected signings. Neither size yielded a physical survivor.

That accounts for 2,406 of the 4,858 alternative-plane profiles.
The remaining sizes are 14, 16, 17, 18, 19 and 20. These totals
are for this plane only, and must not be added to the default-plane
totals. The last rank-seven case and the full conjecture stay open.

The solver may cache the exact support orbit representatives for one
target, weight and defect in this fixed coordinate system. The three
identical channels share that cache. The representative test does
not depend on the other channels or on the fibre topology. A cold
run regenerates the representatives. Four whole-output comparisons
between cold and warm runs agreed; the synthetic positive control
was retained during testing.

Run `bash replay-rank7-row11-plane-6-10-q13-15.sh ledger` for
regenerated coverage, `verify` for selected cold replays, or
`full` for every unscreened profile. This is exact external
computation, not an end-to-end Lean proof.
