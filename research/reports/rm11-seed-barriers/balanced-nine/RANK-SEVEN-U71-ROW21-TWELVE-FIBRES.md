# Row 21: twelve quotient fibres are excluded

All 197 indexed profiles at quotient size 12 are excluded.
The affine-period bound accounts for 8, the default exact solver for
57, and the same solver in one explicitly recorded channel order
for each of the remaining 132. No compatible projected signing
occurs. These results use the same default row-21 projection as
the earlier 8–11 groups.

Run `bash replay-rank7-row21-q12.sh ledger` to regenerate the
index and affine skips, `verify` to replay four selected cases, or
`full` to replay all 189 exact solver entries. The added low-group
transcript independently records four fresh solver checks for
quotient sizes 8–11. This is not a Lean proof or a complete row-21
exclusion.
