# Three additional eleven-active cases ruled out at short-side count 15

Exact external computation now excludes 76 of 128 normalized
rank-seven short-side count-15 cases in the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
This is not a Lean certificate or a solution of the published problem.

| Slot `(q,p,a,z,h)` | Inactive orbits | Lift branches | Local pins | Opposite calls per mode |
|---|---:|---:|---:|---:|
| `(1,11,0,79,0)` | 8 | 3,128,359 | 1,632 | 3,264 |
| `(1,11,1,1,0)` | 4 | 1,007,460 | 3,214 | 3,214 |
| `(1,11,1,31,0)` | 1 | 230,276 | 796 | 1,592 |

The shard audit checked every branch index across 4,267 shards.
Both opposite-side checkers rejected all 8,070 calls. An independent
audit recounted each quota and checked 256 direct Walsh transforms
per case. The eleven-active class has eight cases left.

Concatenate [part 0](m25-r7-k15-p11-second-part-00),
[part 1](m25-r7-k15-p11-second-part-01), and
[part 2](m25-r7-k15-p11-second-part-02), then base64-decode.
The gzip SHA-256 is
`5e5bebcb0b3ab9893f4026e342af7a4eb8dd6b1d6d103d8dc4f68efdabf8233e`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live stages and separate audits finished. A whole replay of the
extracted archive is still unverified.
