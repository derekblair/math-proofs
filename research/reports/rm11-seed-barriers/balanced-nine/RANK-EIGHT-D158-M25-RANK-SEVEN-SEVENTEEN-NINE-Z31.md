# The nine-active radical-31 slot is ruled out in count 17

The slot `(q,p,a,z,h)=(0,9,0,31,0)` of the 25-point,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
has no extension. This is an exact external computation, not a
Lean certificate or a solution of the open problem.

The rooted enumeration visited 1,764,321 nodes, attaining 12,492
inactive rows. The order-720 stabilizer reduces those rows to
100 orbits. The independent shard audit validated 58,201 shard
seals and all 59,547,906 lift-branch indexes. Exactly 21,168 local
pins reached the opposite-side step. Both checkers rejected all
21,168 quota-zero calls. A separate audit recounted the quotas
and checked 256 direct Walsh transforms against the original chart.

The live computation used streaming sharding after the first four
representatives. The independent audit verified all 100 outputs
under the same format and expected branch counts. The published
replay uses the streaming path throughout.

The count-17 ledger is now **39 of 40** scopes excluded. The only
remaining scope is `(0,9,0,79,0)`.

Concatenate [part 0](m25-r7-k17-nine-z31-part-00) and
[part 1](m25-r7-k17-nine-z31-part-01), then base64-decode.
The gzip SHA-256 is
`da711e4179565ef866e7f4e73109c386e704114da47fdf96444740ffbb20c56b`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live campaign and independent checks completed; a full replay
from the archive has not yet been repeated.
