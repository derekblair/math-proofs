# Two thirteen-active slots excluded at count 17

In the 25-point, affine-rank-eight, weight-136, half-distance-158
branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the normalized slots `(q,p,a,z,h)=(0,13,0,31,0)` and
`(1,13,1,31,0)` have no extensions. This is exact external
verification under the existing reduction, not a Lean certificate.
It does not exclude the full count-17 case or settle the conjecture.

Each inactive bank has 180 attained rows and one orbit. The active
phase stabilizer, scalar moment screen and affine parity join were
computed separately for each slot using the
[exact parity method](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-FIFTEEN-ACTIVE-TRANSVERSE.md).

| Zero-centered corrections | Sealed shards | Lift branches | Local pins |
|---:|---:|---:|---:|
| 0 | 226 | 231,012 | 492 |
| 1 | 226 | 230,887 | 3,436 |

Both opposite-side implementations rejected all 4,420 calls on the
3,928 local pins. The independent audit recounted the two quotas and
checked 256 direct Walsh controls.

Concatenate [part 0](m25-r7-k17-p13-z31-part-00) and
[part 1](m25-r7-k17-p13-z31-part-01) and base64-decode.
Gzip SHA-256: `a3ce7b42dbde1861ac36da7d5eef4948c539f40b60ea9ad6878ecdc0b6a39d35`.
Run `bash replay.sh` after extraction. All stages completed in the
live campaign, and an independent clean extracted replay reproduced the result.
