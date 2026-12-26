# All count-15 cases with seven active points excluded

Exact external computation excludes the final seven-active-point slot
`(q,p,a,z,h) = (1,7,1,79,0)` for the rank-seven short side of the
25-point minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The fixed active side has 331,998 attained bank rows and 9,520
representatives. The audit found one sealed shard for every
representative, 352,007 canonical phases and 352,007 lift branches.
It retained 46,914 local pins, including multiplicities. Pilot and
Plain both rejected all 46,914 opposite-side calls at quota one.
The separate direct Walsh audit checked 256 controls and recounted
the quota over all pins. Both opposite checks reported zero live pins.

This closes the seven-active-point slice. The
[coverage ledger](m25-r7-k15-coverage-p7-complete.tsv) indexes
96 exact exclusions among 128 normalized count-15 slots.
The remaining 32 slots have eight, nine or ten active points
(14, 12 and 6 slots, respectively).

Concatenate [part 0](m25-r7-k15-p7-complete-part-00) and
[part 1](m25-r7-k15-p7-complete-part-01), then base64-decode.
The gzip SHA-256 is
`d576f81b42214a6e4bd6d89c70516dd8933fe71711f8ad2d6ff04434f97b0e58`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
Live computation and terminal audits passed; a full independent rerun
from this extracted archive has not been performed. These are exact
external exclusions, not Lean certificates or a solution of the full
open problem.
