# At least five local corrections are necessary at a minimum twelve-cut

In the 33-point, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
every minimum cut has at least five local corrections on its short side.
The global correction budget is ten. This does not exclude five or
more local corrections, the 33-point branch, or the original problem.
The verification is exact integer replay, not end-to-end Lean.

Every 12-site short side has full affine rank seven in its hyperplane.
Otherwise a nonzero tangent form is constant on it. After orienting
that form to zero on the short side, its two lifts each leave the
entire short side on zero but separate the 21 opposite sites into
complementary subsets. Both subsets would need at least 12 sites,
which is impossible.

The full-rank signed intake has 80 affine-relation classes, 592
sign-syndrome representatives, and 581 distinct centered rows with
at least one scalar-feasible local count. The joint moment screen
leaves 183 local scopes of count at most four. For each, the local
replay checks the affine correction parity, exact scalar palettes,
quadratic phase rank and signed pins, then quotients the local rows
under verified signed stabilizer maps. The opposite relaxation uses
the actual ambient size 33 and minimum twelve, and covers every
feasible count of collapsed correction pairs. Separate exact
lift filters are included in the previously recorded dedicated
one-pair runs.

| Scopes | Oriented orbit rows | Opposite tests | Survivors |
| - | -: | -: | -: |
| 180 ordinary | 3,459 | 9,982 | 0 |
| [478, three](RANK-EIGHT-D158-THIRTY-THREE-POINT-TWELVE-CUT-ROW-478.md) | 229 | 1,211 | 0 |
| [481, four](RANK-EIGHT-D158-THIRTY-THREE-POINT-TWELVE-CUT-ROW-481.md) | 3,160 | 11,884 | 0 |
| 580, four | 25,037 | 83,009 | 0 |
| Total | 31,885 | 106,086 | 0 |

Chart 580 has centered weight 78. Its 50,921 capacity-safe local rows
produce 25,037 oriented orbit rows. The 128 disjoint shards cover
that bank exactly once. A clean rebuild regenerated both local and
orbit banks byte for byte and matched shard 79. The
[terminal audit](w136-m33-min12-k4-0949-terminal.log) checks the union of
the 180 ordinary logs and all three dedicated scopes without counting
a dedicated row again for a different collapsed-pair count.
The ordinary and remaining dedicated full opposite logs are the
original exact runs, not a second full replay.

Concatenate archive [part 0](w136-m33-min12-k4-0949-part-00.b64) and
[part 1](w136-m33-min12-k4-0949-part-01.b64), decode base64 and untar
(gzip SHA-256 `b3c15fbd8766d4e36de29d6cc99f281f054aab587bbb5d5b6d7d171f8151d6ac`).
Run `python3 audit.py` to inspect the records or `bash replay.sh` for
the new scopes. The separate linked bundles replay 478 and 481.
