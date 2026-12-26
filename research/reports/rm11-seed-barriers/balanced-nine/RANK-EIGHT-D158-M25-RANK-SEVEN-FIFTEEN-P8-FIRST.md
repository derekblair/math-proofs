# First eight-active-point count-15 case excluded

Exact external computation excludes slot (q,p,a,z,h) = (0,8,0,1,1)
for the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The 8,568 attained inactive-side rows normalize to 268 representatives.
The audit checked 56,770 sealed shards covering 57,985,158 lift
branches. A separate direct Walsh check verified 256 controls and
recounted the quota-zero requirement over all 12,396 local pins
(with multiplicity). Both opposite-side implementations rejected
all 12,396 calls, with zero live pins.

The [coverage ledger](m25-r7-k15-coverage-p8-first.tsv) indexes
98 exact exclusions among 128 normalized count-15 slots. The
remaining 30 slots have eight, nine or ten active points
(13, 12 and 5 slots). These are exact external exclusions, not
Lean certificates or a solution of the full open problem.

Concatenate the archive parts listed below in order, then base64-decode.
The gzip SHA-256 is
573fb5e83a34415fe15618349a7063027ec9e6247571e48f1bfb4886bfaa8239.
Extract and run bash replay.sh with Python 3 and a C++20 compiler.
Live computation and separate terminal audits passed; a full
independent rerun from this extracted archive has not been performed.

- [00](m25-r7-k15-0-8-0-1-1-replay-part-00)

- [01](m25-r7-k15-0-8-0-1-1-replay-part-01)

- [02](m25-r7-k15-0-8-0-1-1-replay-part-02)
