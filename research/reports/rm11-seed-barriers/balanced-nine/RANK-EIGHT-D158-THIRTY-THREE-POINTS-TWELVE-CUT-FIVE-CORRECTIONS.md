# Five local corrections leave one short-row chart

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the [preceding exact check](RANK-EIGHT-D158-THIRTY-THREE-POINTS-TWELVE-CUT-AT-LEAST-FIVE-LOCAL-CORRECTIONS.md)
requires at least five local corrections on the short side.
At exactly five, the joint moment screen gives 155 chart scopes.
The full signed short-row enumeration and opposite mean
relaxation visit 75,176 oriented orbit rows and 194,614
opposite tests. Only chart 478 (centered weight 75) retains any
candidate: 70 mean tests pass there. This narrows the branch,
but does not exclude it.

The 70 chart/pin/pair combinations were rerun through the
conditional modular lift test. It applies when there is no
opposite unoccupied pair and all collapsed pairs are occupied
on the opposite side. It can abstain at more than 128 magnitude
patterns or more than 12 free columns. An abstention is not a
rejection or a lift witness. The resulting counts are:

| Total collapsed pairs | Mean survivors | Not rejected by conditional lift test |
| -: | -: | -: |
| 1 | 36 | 12 |
| 2 | 2 | 2 |
| 4 | 32 | 32 |
| Total | 70 | 46 |

The 46 are unresolved relaxation outputs, not realized
opposite rows. Other local correction counts are outside
this audit. With four collapsed pairs the opposite local
budget is one, by `10−4−5=1`; this is a possible next reduction.

The [terminal](w136-m33-min12-k5-1028-terminal.log) records
the 155 full scopes and the narrower rerun. Concatenate
[archive part 0](w136-m33-min12-k5-1029-part-00.b64),
[part 1](w136-m33-min12-k5-1029-part-01.b64) and
[part 2](w136-m33-min12-k5-1029-part-02.b64), then decode and
extract (gzip SHA-256
`da747c852a9203fce254c9415c1df7de6c48222d83869186a34b62055fc566e3`).
The bundle contains the original exact scope logs and
`bash replay.sh` reruns the 70 conditional tests against
those selected pins with C++20. This is not a second full
155-scope replay or an end-to-end Lean proof.
