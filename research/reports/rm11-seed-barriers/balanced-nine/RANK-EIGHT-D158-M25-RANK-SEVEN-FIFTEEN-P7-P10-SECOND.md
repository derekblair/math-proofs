# Four more short-side count-15 cases ruled out

Exact external computation now excludes 95 of 128 normalized
rank-seven short-side count-15 cases in the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
These exclusions are not Lean certificates or a solution of the full
problem.

| Slot `(q,p,a,z,h)` | Fixed side | Row orbits | Lift branches | Local pins |
|---|---|---:|---:|---:|
| `(1,7,1,31,0)` | Active | 3,483 | 117,550 | 15,652 |
| `(0,10,0,7,1)` | Inactive | 33 | 10,822,409 | 2,146 |
| `(0,10,0,64,1)` | Inactive | 2 | 1,165,516 | 292 |
| `(0,10,0,67,1)` | Inactive | 34 | 10,852,957 | 2,164 |

The active-side audit checked every representative log and matched
the 117,550 canonical phases to the exact lift branches. Both
opposite-side checkers rejected all 15,652 calls at quota one.

The inactive-side audit checked all 22,340 shard seals and their
branch indexes. Both checkers rejected all 8,912 calls on the
4,602 pins. The two slots at radicals 7 and 67 require both quota
zero and quota one, whereas radical 64 requires quota zero only.
A separate checker recounted quotas and verified 256 direct Walsh
controls in each of the four slots.

Concatenate [part 0](m25-r7-k15-p7-p10-second-part-00),
[part 1](m25-r7-k15-p7-p10-second-part-01),
[part 2](m25-r7-k15-p7-p10-second-part-02), and
[part 3](m25-r7-k15-p7-p10-second-part-03), then base64-decode.
The gzip SHA-256 is
`6776b99ed3d0ccf244231729cb3570cf26893e28b274dc3c60bea90d2a09c249`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live stages and independent audits finished; a full run from
the extracted archive is not yet verified.
