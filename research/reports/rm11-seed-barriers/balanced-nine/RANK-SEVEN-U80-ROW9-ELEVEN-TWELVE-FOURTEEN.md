# Row 9: sizes 11, 12 and 14 ruled out

All 2,520 indexed profiles at these three quotient sizes in row 9
are excluded by exact computation. Size 11 has 97 profiles, size 12
has 216, and size 14 has 2,207. The affine support bound excludes 12
each at sizes 11 and 12. The other 2,496 profiles were checked with
the exact support-bank solver. None produced a compatible projected
signing or a physical survivor.

Together with the previous 862-profile batch, this covers 3,382 of
the 10,218 profiles on row 9. The remaining sizes 15 through 20 are
not closed by this report. Row 11 of the short-orbit catalogue and
the original conjecture remain open. This is an external exact
computation, not an end-to-end Lean proof.

Run `bash replay-rank7-row9-q11-12-14.sh ledger` to regenerate
the coverage, `verify` for cold replays of selected profiles, or
`full` to repeat every exact check without saved banks.
