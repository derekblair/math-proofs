# All count-15 cases with ten active points excluded

Exact external computation excludes the final five ten-active-point
slots of the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot (q,p,a,z,h) | Inactive-side representatives | Sealed shards | Lift branches | Pins |
|---|---:|---:|---:|---:|
| (1,10,0,67,1) | 134 | 40,439 | 41,350,246 | 8,290 |
| (1,10,1,7,1) | 33 | 20,020 | 20,483,551 | 18,556 |
| (1,10,1,67,1) | 34 | 20,087 | 20,551,856 | 18,644 |
| (2,10,0,127,1) | 0 | 0 | 0 | 0 |
| (3,10,1,127,1) | 0 | 0 | 0 | 0 |

Both opposite-side implementations rejected all 45,490 quota-one
calls. An independent audit checked 256 direct Walsh controls in
each nonempty case and recounted every quota. In the last two cases
the rooted and indexed enumerators separately found no inactive row.

The [coverage ledger](m25-r7-k15-coverage-p10-complete.tsv) indexes
103 of 128 exact exclusions. Only eight- and nine-active-point
slots remain (13 and 12 respectively). These are external exact
exclusions, not Lean certificates or a solution of the full open
problem.

Concatenate archive parts [00](m25-r7-k15-p10-complete-part-00),
[01](m25-r7-k15-p10-complete-part-01) and
[02](m25-r7-k15-p10-complete-part-02), then base64-decode. The gzip
SHA-256 is 5ffbad50092d21020327664575a6671b0f6b076776bcd7d4fece242afb02de33.
Extract and run bash replay.sh using Python 3 and a C++20 compiler.
The live stages and audits passed; a full independent run from the
extracted archive has not been performed.
