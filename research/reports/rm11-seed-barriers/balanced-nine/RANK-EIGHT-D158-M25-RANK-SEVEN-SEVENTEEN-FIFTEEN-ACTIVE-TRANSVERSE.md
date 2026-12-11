# Four fifteen-active transverse slots excluded at count 17

For [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
these exclusions are in the 25-point, affine-rank-eight, weight-136,
half-distance-158 branch. The four normalized slots are
`(q,p,a,z,h) = (q,15,q,z,0)` for `q=0,1` and `z=31,79`.
The full count-17 case and the conjecture remain open. These are exact
external computations, not Lean certificates.

Each inactive bank has ten attained rows and one orbit. Fix an orbit
representative and use only its stabilizer when reducing the active
quadratic phases. Write the active spectrum as `U=L+8T`, where the
binary selector `T` marks the high menu choices. The required parity of
the selector size, six unary counts and fifteen pair counts gives 22
linear equations over GF(2). Column elimination gives one witness for
the right-hand side and independent generators for the kernel: each
dependency has its own new selector coordinate. Enumerating the affine
kernel therefore covers every valid mask exactly once. The four
problems here have 38 selectable coordinates and rank 21, leaving
17 free bits. The checker then imposes the exact cardinalities, unary
counts modulo four, energy and alignment, followed by direct inverse
Walsh and signed support checks.

The new join was compared against the earlier meet-in-the-middle
implementation across 11 sealed shards, including shards containing
actual pins. In a separate matching 128-branch run, both produced the
same six pins. The measured elapsed times on that run were 5.872 s and
0.026 s respectively; this is a local replay benchmark, not a
state-of-the-art complexity claim.

| q | Radical character | Exact lift branches | Local pins |
|---:|---:|---:|---:|
| 0 | 31 | 14,044 | 46 |
| 1 | 31 | 14,091 | 252 |
| 0 | 79 | 41,058 | 150 |
| 1 | 79 | 41,090 | 572 |

All 3,449 shard seals and branch numbers were checked. An independent
checker recounted both quotas and verified 256 direct Walsh controls.
Both opposite-side checkers reject all 1,216 calls on the 1,020 pins.

Concatenate [part 0](m25-r7-k17-p15-part-00),
[part 1](m25-r7-k17-p15-part-01), and
[part 2](m25-r7-k17-p15-part-02), then base64-decode.
Gzip SHA-256: `3c49675aa62cf720db0ae5127f45b20ef8f4c96bb42e25ff8c3bfce2aec3fad9`.
Run `bash replay.sh` after extraction. The complete extracted replay also passed.
