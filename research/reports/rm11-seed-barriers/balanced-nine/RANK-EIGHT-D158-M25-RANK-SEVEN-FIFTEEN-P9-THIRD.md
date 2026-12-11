# Third nine-active-point count-15 case excluded

Exact external computation excludes slot (q,p,a,z,h) = (0,9,0,31,0)
for the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The 1,014 attained inactive-side rows normalize to 17 representatives.
The audit checked 6687 sealed shards covering 6837419 lift branches.
Both opposite-side implementations rejected all 4,162 calls, two
per pin at quotas zero and one. An independent checker verified 256
direct Walsh controls and confirmed both quotas for all 2081 pins.

The [coverage ledger](m25-r7-k15-coverage-p9-third.tsv) indexes
108 of 128 exact exclusions. Eleven eight-active-point and nine
nine-active-point slots remain. These are exact external computations,
not Lean certificates or a solution of the full open problem.

Concatenate the archive parts below and base64-decode.
The gzip SHA-256 is 755532ddfb0c08dfe21c817ec8d010022b27255db399a55fa9a865b9fb824949.
Extract and run bash replay.sh with Python 3 and a C++20 compiler.
Live computation and the terminal audit passed. A full independent
rerun from the extracted archive has not been performed.

- [00](m25-r7-k15-p9-third-part-00)

- [01](m25-r7-k15-p9-third-part-01)

- [02](m25-r7-k15-p9-third-part-02)
