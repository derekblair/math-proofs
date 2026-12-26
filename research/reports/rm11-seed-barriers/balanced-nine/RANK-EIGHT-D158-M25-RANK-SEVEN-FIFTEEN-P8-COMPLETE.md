# All eight-active-point count-15 cases excluded

Exact external computation excludes the last seven eight-active-point
slots for the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot (q-p-a-z-h) | Inactive-side representatives | Sealed shards | Lift branches | Pins |
|---|---:|---:|---:|---:|
| 2-8-1-127-1 | 8 | 2096 | 2141702 | 13156 |
| 2-8-2-127-1 | 2 | 291 | 297593 | 374 |
| 3-8-2-127-1 | 8 | 2139 | 2186323 | 5932 |
| 3-8-3-127-1 | 2 | 298 | 304700 | 52 |
| 2-8-0-127-1 | 0 | 0 | 0 | 0 |
| 3-8-0-127-1 | 0 | 0 | 0 | 0 |
| 3-8-1-127-1 | 0 | 0 | 0 | 0 |

The rooted and indexed enumerators independently found no inactive
rows in the three empty cases. In the four other cases both
opposite-side implementations rejected all 33,044 calls in each
mode. A separate checker verified 820 direct Walsh controls and
independently recounted the quota or quotas for each pin.

The [coverage ledger](m25-r7-k15-coverage-p8-complete.tsv) indexes
122 of 128 exact exclusions. The only six unresolved count-15 slots
all have nine active points. These are exact external computations,
not Lean certificates or a solution to the full open problem.

Concatenate archive parts [00](m25-r7-k15-p8-complete-part-00),
[01](m25-r7-k15-p8-complete-part-01) and [02](m25-r7-k15-p8-complete-part-02),
then base64-decode. The gzip SHA-256 is
cb0eae60c6f12404e4c9ba5a0c488f92ac71218d758aa5c0686ab9a0ce250267.
Extract and run bash replay.sh using Python 3 and a C++20 compiler.
Live computation and separate audits passed. A full independent
rerun from the extracted archive remains pending.
