# Row 24: eleven quotient fibres are excluded

On the [alternate projection](RANK-SEVEN-U83-ROW-TWENTY-FOUR-OUTER-FRONTIER.md)
of row 24, all 909 profiles with eleven quotient fibres are
excluded. The affine-period bound rejects 420 profiles. The exact
distance join rejects 453, the same join with a stronger
preference for anchors covering more fibres rejects 32, and a
three-channel support join rejects the final four. No compatible
projected signing occurs in any of these runs.

For the last four profiles, a fixed pair of masks partitions the
quotient into four membership classes. The third mask must
intersect each part in the size required by the fibre types.
Enumerate either the exact third-bank masks or those prescribed
subsets of the four parts, whichever loop is smaller. The eight
resulting membership classes then constrain every remaining
label placement. The solver still forms its exact signed phase
banks and applies the full lift to any compatible phase.

Run `bash replay-rank7-row24-q11.sh verify` to regenerate the
profiles and affine census and rerun the four deepest joins.
`full` also runs the standard and reordered joins. Together
with the earlier reports only quotient sizes 12 through 14
remain on this orbit. This is not an end-to-end Lean proof.
