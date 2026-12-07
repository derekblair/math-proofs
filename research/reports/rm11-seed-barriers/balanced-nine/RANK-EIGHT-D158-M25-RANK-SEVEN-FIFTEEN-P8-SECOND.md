# Two more eight-active-point count-15 cases excluded

Exact external computation excludes slots (q,p,a,z,h) = (0,8,0,7,1)
and (0,8,0,64,1) for the rank-seven short side of the 25-point
minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158
branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot | Inactive-side representatives | Sealed shards | Lift branches | Local pins |
|---|---:|---:|---:|---:|
| 0-8-0-7-1 | 323 | 86700 | 88615383 | 17185 |
| 0-8-0-64-1 | 49 | 18909 | 19338214 | 4132 |

For 0-8-0-7-1, the independent checker recorded 17185 pins; 256 direct Walsh controls; [(0, 17185)] opposite quota calls. Both implementations reported zero live pins.
For 0-8-0-64-1, the independent checker recorded 4132 pins; 256 direct Walsh controls; [(0, 4132)] opposite quota calls. Both implementations reported zero live pins.

The [coverage ledger](m25-r7-k15-coverage-p8-second.tsv) indexes
106 of 128 exact exclusions. Eleven eight-active-point and eleven
nine-active-point slots remain. These computations are not Lean
certificates or a solution of the full open problem.

Concatenate the archive parts below in order, then base64-decode.
The gzip SHA-256 is 229330e0cf46e380aecae2741394354971f1166575d6c7e029fef4e951b84266.
Extract and run bash replay.sh with Python 3 and a C++20 compiler.
Live computation and separate terminal audits passed. A full
independent rerun from this extracted archive remains pending.

- [00](m25-r7-k15-p8-second-part-00)

- [01](m25-r7-k15-p8-second-part-01)

- [02](m25-r7-k15-p8-second-part-02)

- [03](m25-r7-k15-p8-second-part-03)
