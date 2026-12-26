# Both eleven-active slots ruled out in count 17

The slot `(q,p,a,z,h)=(0,11,0,79,0)` of the 25-point,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
has no extension. This is exact external computation, not a Lean
certificate or a solution of the open problem.

- Rooted enumeration visited 132,397 nodes and attained 1,134
  inactive rows. The order-240 stabilizer reduces those rows to 43
  orbits.
- The independent shard audit validated 22,343 shard seals and
  all 22,859,023 lift-branch indexes. Exactly 21,376 local pins
  reached the opposite-side step.
- Both opposite-side checkers rejected all 21,376 quota-zero calls.
  A separate audit recounted the quotas and checked 256 direct
  Walsh transforms against the original chart.

This closes the eleven-active class together with the earlier
[radical-31 calculation](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-LAST-EIGHT-FIRST-ELEVEN.md).
The count-17 ledger is now 38 of 40 scopes excluded. The only
remaining scopes are `(0,9,0,31,0)` and `(0,9,0,79,0)`.

Concatenate [part 0](m25-r7-k17-last-eleven-part-00) and
[part 1](m25-r7-k17-last-eleven-part-01), then base64-decode.
The gzip SHA-256 is
`d4f8f3aa48ef14996e46f49df88997cdd9e5505212d0ace6bd6c0305098367f8`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live campaign and independent checks completed; a full replay
from the archive is still unverified.
