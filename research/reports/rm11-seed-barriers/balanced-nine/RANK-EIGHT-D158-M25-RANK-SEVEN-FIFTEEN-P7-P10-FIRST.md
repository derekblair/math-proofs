# Two more short-side count-15 cases ruled out

Exact external computation now excludes 91 of 128 normalized
rank-seven short-side count-15 cases in the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
These exclusions are not Lean certificates or a solution of the full
problem.

| Slot `(q,p,a,z,h)` | Fixed side | Row orbits | Lift branches | Local pins |
|---|---|---:|---:|---:|
| `(1,7,0,79,0)` | Active | 1,897 | 396,294 | 74,095 |
| `(0,10,0,1,1)` | Inactive | 12 | 3,496,535 | 876 |

The seven-active slot had 132,098 canonical phases. Both
opposite-side implementations rejected all 74,095 calls at quota
one. The ten-active slot had 3,420 sealed shards, all of whose
lift branch indexes were audited. Both implementations rejected all
876 calls at quota zero. An independent audit recounted quotas
and checked 256 direct Walsh controls in each slot.

Concatenate [part 0](m25-r7-k15-p7-p10-part-00),
[part 1](m25-r7-k15-p7-p10-part-01),
[part 2](m25-r7-k15-p7-p10-part-02), and
[part 3](m25-r7-k15-p7-p10-part-03), then base64-decode.
Gzip SHA-256:
`a30a2fa6431c4d5b6f7bbe2c8aee39b7cc3f3d975cfdb969e8ea1497f0c10171`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live stages and independent audits finished; a full run from
the extracted archive is not yet verified.
