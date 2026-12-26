# Two nine-active-point cases at radical 31 excluded

Exact external computation excludes the two slots below for the
rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot (q-p-a-z-h) | Inactive-side representatives | Sealed shards | Exact lift branches | Local pins |
|---|---:|---:|---:|---:|
| 1-9-0-31-0 | 71 | 30192 | 30878849 | 9216 |
| 2-9-0-31-0 | 105 | 45350 | 46388464 | 19284 |

Both opposite-side implementations rejected all calls. An independent checker verified:

- 1-9-0-31-0: 9216 pins; 256 direct Walsh controls; [(1, 9216)] opposite quota calls.

- 2-9-0-31-0: 19284 pins; 256 direct Walsh controls; [(2, 19284)] opposite quota calls.

The [coverage ledger](m25-r7-k15-coverage-p9-z31-batch.tsv) indexes
124 of 128 exact exclusions. Four nine-active-point slots remain.
These are exact external computations, not Lean certificates or a
solution of the full open problem.

Concatenate the archive parts below in order and base64-decode.
The gzip SHA-256 is 8dc756d378128eed3aa00f29110301ac709142e9a05f6f7312d74d41e70362c6.
Extract and run bash replay.sh with Python 3 and a C++20 compiler.
Live computation and terminal audits passed; a full independent
replay from the extracted archive remains pending.

- [00](m25-r7-k15-p9-z31-1052-part-00)

- [01](m25-r7-k15-p9-z31-1052-part-01)

- [02](m25-r7-k15-p9-z31-1052-part-02)
