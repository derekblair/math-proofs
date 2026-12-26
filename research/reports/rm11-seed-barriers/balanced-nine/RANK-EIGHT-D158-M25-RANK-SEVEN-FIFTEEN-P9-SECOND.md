# Second nine-active-point count-15 case excluded

Exact external computation excludes slot (q,p,a,z,h) = (0,9,0,7,0)
for the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The 1,944 attained inactive-side rows normalize to 77 representatives.
The audit checked 54366 sealed shards covering 55624929 exact lift
branches. Both opposite-side implementations rejected all 5182
quota-zero calls. A separate checker verified 256 direct Walsh
controls and independently recounted all pin quotas.

The [coverage ledger](m25-r7-k15-coverage-p9-second.tsv) indexes
107 of 128 exact exclusions. Eleven eight-active-point and ten
nine-active-point slots remain. These are exact external computations,
not Lean certificates or a solution to the full problem.

Concatenate the archive parts below in order, then base64-decode.
The gzip SHA-256 is 0b85fcf17b0755f71e920e38ba2a4c319d31c20de320d994c2aae3e59e3a7eac.
Extract and run bash replay.sh with Python 3 and a C++20 compiler.
The bundle includes the previously tested phase controls. Live
computation and the terminal audit passed; a full independent run
from this extracted archive remains pending.

- [00](m25-r7-k15-p9-second-part-00)

- [01](m25-r7-k15-p9-second-part-01)

- [02](m25-r7-k15-p9-second-part-02)
