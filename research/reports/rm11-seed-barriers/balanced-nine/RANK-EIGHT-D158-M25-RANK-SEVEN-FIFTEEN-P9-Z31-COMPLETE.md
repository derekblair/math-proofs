# All nine-active-point count-15 cases at radical 31 excluded

Exact external computation excludes the last radical-31 slot,
(q,p,a,z,h) = (1,9,1,31,0), for the rank-seven short side of
the 25-point minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The audit checked 17 inactive-side representatives, 6750 sealed
shards and 6904449 exact lift branches. Both opposite-side
implementations rejected all 10280 quota-one calls, with zero live
pins. A separate audit checked 256 direct Walsh controls and
independently recounted all quotas.

The [coverage ledger](m25-r7-k15-coverage-p9-z31-complete.tsv) indexes
125 of 128 exact exclusions. The three remaining nine-active-point
slots all have radical 79. These are external exact computations,
not Lean certificates or a solution of the full open problem.

Concatenate the archive parts below in order and base64-decode.
The gzip SHA-256 is 3b3550565cbcf035e18329774d48e562add7d3eabfa5b39b9a91b303c9b5bb75.
Extract and run bash replay.sh using Python 3 and a C++20 compiler.
The live search and terminal audits passed; a full independent
rerun from the extracted archive remains pending.

- [00](m25-r7-k15-p9-z31-1122-part-00)

- [01](m25-r7-k15-p9-z31-1122-part-01)

- [02](m25-r7-k15-p9-z31-1122-part-02)
