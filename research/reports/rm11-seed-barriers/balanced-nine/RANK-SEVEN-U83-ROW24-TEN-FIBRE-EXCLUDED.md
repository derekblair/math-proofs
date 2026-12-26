# Row 24: ten quotient fibres are excluded

On the [alternate projection](RANK-SEVEN-U83-ROW-TWENTY-FOUR-OUTER-FRONTIER.md)
of row 24, all 527 profiles with ten quotient fibres are excluded.
The affine-period bound rejects 287 of them; the exact distance
join rejects 218, and the same join with a different choice of
anchor rejects the last 22. Neither join found a compatible
projected signing. The choice of anchor changes only the order
and representative of the constraints, not their content.

The ledger uses the same $(1,2)$ plane, targets and 144 actions as
the outer-frontier report. Run `bash replay-rank7-row24-q10.sh verify`
to regenerate the profiles and affine checks and rerun the 22
reordered joins. The `full` option also reruns all 218 standard
joins. Quotient sizes 11 through 14 are not covered here. The
exclusion is exact external computation, not end-to-end Lean.
