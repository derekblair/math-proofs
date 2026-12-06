# Row 11: all 70 size-21 profiles excluded

Exactly 70 indexed profiles have 21 quotient fibres in row 11.
All are excluded by exact computation. There were 2,448 nominal
phase trials and 188 compatible projected signings, with zero
physical survivors. Of those, 2,430 nominal trials and 182
compatible signings came from the final profile (index 49).

In this slice there are 21 occupied fibres and 21 physical
sites. Every fibre is therefore a singleton. All four projected
support masks coincide with the common fibre set. For every
nonzero quotient character, a necessary condition is that the
sum of the absolute short and long unsigned character sums
is at most 11. The solver checks this on each channel bank
before attempting the join. Pruning a bank this way cannot
exclude any feasible common support. The final coupled phase
and physical tests are unchanged.

This brings the published row-11 coverage to 2,176 of 17,980
profiles. Sizes 14 through 20, the unfinished parts of row 9,
and the full conjecture remain open. This is exact external
computation, not an end-to-end Lean proof.

Run `bash replay-rank7-row11-q21.sh ledger` to regenerate coverage,
`verify` for cold selected replays, or `full` for all 70.
