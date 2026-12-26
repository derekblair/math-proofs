# One additional ten-active-point count-15 case excluded

Exact external computation excludes slot (q,p,a,z,h) = (1,10,0,7,1)
for the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The 2,080 attained inactive-side rows normalize to 132 representatives.
The audit checked 40379 sealed shards covering 41289856 lift branches.
The independent direct Walsh checker verified 256 controls and
identified quota one for all 8280 pins (with multiplicity).
Both opposite-side implementations rejected all 8280 calls, with
zero live pins.

The [coverage ledger](m25-r7-k15-coverage-p10-third.tsv) now indexes
97 exact exclusions among 128 normalized count-15 slots. The remaining
31 slots have eight, nine or ten active points (14, 12 and 5 slots).
These are exact external exclusions, not Lean certificates or a
solution of the full open problem.

Concatenate the archive parts listed below in order, then base64-decode.
The gzip SHA-256 is ad28f69f227214639e5809ca7b4d87d5902a762fad9154b6fce84c06a3d34d3b.
Extract and run bash replay.sh with Python 3 and a C++20 compiler.
Live computation and the separate terminal audits passed; a full
independent rerun from this extracted archive has not been performed.

- [00](m25-r7-k15-p10-third-part-00)

- [01](m25-r7-k15-p10-third-part-01)

- [02](m25-r7-k15-p10-third-part-02)
