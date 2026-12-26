# Fifth nine-active-point count-15 case excluded

Exact external computation excludes slot (q,p,a,z,h) = (0,9,0,67,0)
for the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The 1,656 attained inactive-side rows normalize to 81 representatives.
The audit checked 54389 shards covering 55646814 exact lift branches.
Both opposite-side implementations rejected all 5191 quota-zero calls.
A separate checker audited 256 direct Walsh controls and independently
recounted every quota.

The [coverage ledger](m25-r7-k15-coverage-p9-fifth.tsv) indexes
110 of 128 exact exclusions; eleven eight-active-point and seven
nine-active-point slots remain. These are exact external computations,
not Lean certificates or a solution of the full open problem.

The bundle also includes a faster variant of the lift checker.
Buffered I/O and precomputed degree-two feature columns produced
byte-identical results to the original on 32,768 test branches
with three nonzero pins. One timed run per sample gave 0.179 vs
0.085 seconds and 0.109 vs 0.050 seconds. These are sample timings,
not a whole-search or asymptotic speedup. The proof replay still
uses the original implementation after checking the new one.

Concatenate the archive parts below in order and base64-decode.
The gzip SHA-256 is 854777f885adc463f00499a4bf1f675c53d486c0afa05f22b5bb455823c1416a.
Extract and run bash replay.sh with Python 3 and a C++20 compiler.
Live computation and terminal audits passed; a full independent
rerun from the extracted archive remains pending.

- [00](m25-r7-k15-p9-fifth-part-00)

- [01](m25-r7-k15-p9-fifth-part-01)

- [02](m25-r7-k15-p9-fifth-part-02)
