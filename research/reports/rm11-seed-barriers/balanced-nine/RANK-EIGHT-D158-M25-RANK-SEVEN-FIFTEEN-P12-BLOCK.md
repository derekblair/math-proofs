# All twelve-active cases are ruled out at short-side count 15

Exact external computation now excludes 42 of the 128 normalized
rank-seven short-side count-15 cases in the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The eight cases below close the twelve-active class together with
the four previously excluded cases at radical 127. This is not a
Lean certificate or a solution of the published problem.

| Slot `(q,p,a,z,h)` | Inactive orbits | Lift branches | Local pins |
|---|---:|---:|---:|
| `(0,12,0,7,1)` | 5 | 273,135 | 38 |
| `(0,12,0,67,1)` | 5 | 275,376 | 36 |
| `(1,12,0,7,1)` | 6 | 866,281 | 174 |
| `(1,12,0,67,1)` | 7 | 872,717 | 196 |
| `(1,12,1,7,1)` | 5 | 550,731 | 568 |
| `(1,12,1,67,1)` | 5 | 554,311 | 572 |
| `(2,12,0,7,1)` | 6 | 634,601 | 318 |
| `(2,12,0,67,1)` | 6 | 637,732 | 318 |

The audit checked every branch index across 4,576 shards. Both
opposite-side implementations rejected all 2,294 calls on the 2,220
pins. The independent checker recounted quotas and directly checked
up to 256 Walsh controls per case. The two quota-zero cases require
a second call at quota one for every pin; all other cases require
one call per pin.

The [previous eight-case block](RANK-EIGHT-D158-M25-RANK-SEVEN-FIFTEEN-P13-BLOCK.md)
also passed a fresh replay from its archive. The
[recorded output](m25-r7-k15-p13-replay.log) has SHA-256
`8225a9665929eaf1907ffe83c4d7c66ec76fc9453817e4053b8504455ba5f05a`.

For these eight cases concatenate [part 0](m25-r7-k15-p12-part-00),
[part 1](m25-r7-k15-p12-part-01), and [part 2](m25-r7-k15-p12-part-02),
then base64-decode. Gzip SHA-256:
`976a1b47fc2c2576e5a9e0cf082957d9fb84809e71201e9090525461f4681df7`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
Live audits passed; a fresh whole replay from this archive is still
unverified.
