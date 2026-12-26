# Fourth nine-active-point count-15 case excluded

Exact external computation excludes slot (q,p,a,z,h) = (0,9,0,64,0)
for the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The 1,893 attained inactive-side rows normalize to 21 representatives.
The audit checked 9268 sealed shards covering 9480494 exact lift branches.
Both opposite-side implementations rejected all 1764 quota-zero calls.
A separate checker audited 256 direct Walsh controls and independently
recounted every quota.

The [coverage ledger](m25-r7-k15-coverage-p9-fourth.tsv) indexes
109 of 128 exact exclusions; eleven eight-active-point and eight
nine-active-point slots remain. These are exact external computations,
not Lean certificates or a solution of the full open problem.

Concatenate the archive parts below in order and base64-decode.
The gzip SHA-256 is 541b14f1a7f0219a39e9ef4c7006f996d332cf96773ca820bc77dc3d93c56edf.
Extract and run bash replay.sh using Python 3 and a C++20 compiler.
The live computation and audits passed; a full independent run from
the extracted archive remains pending.

- [00](m25-r7-k15-p9-fourth-part-00)

- [01](m25-r7-k15-p9-fourth-part-01)

- [02](m25-r7-k15-p9-fourth-part-02)
