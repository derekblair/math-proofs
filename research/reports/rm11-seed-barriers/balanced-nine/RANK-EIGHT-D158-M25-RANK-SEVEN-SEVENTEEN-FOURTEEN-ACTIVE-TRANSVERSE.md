# Two fourteen-active transverse slots excluded at count 17

The normalized slots `(q,p,a,z,h)=(0,14,0,7,1)` and
`(0,14,0,67,1)` in the 25-point, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
have no extensions. These are exact external computations under the
existing reduction, not Lean certificates. Other count-17 slots
and the full conjecture remain open.

Each inactive bank contains 63 attained rows with five orbit
representatives. Unlike the earlier single-orbit slots, the phase
census and signed menu transport are performed separately under
the stabilizer of each representative. The affine parity solver from
the [fifteen-active census](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-FIFTEEN-ACTIVE-TRANSVERSE.md)
enumerates all remaining selectors and tests the exact inverse Walsh
row. No shape or symmetry is inferred from the counts in another slot.

| Radical character | Fixed row orbits | Lift branches | Local pins |
|---:|---:|---:|---:|
| 7 | 5 | 277,284 | 128 |
| 67 | 5 | 279,180 | 130 |

All 548 shard seals and their branch numbers were validated.
Both opposite-side implementations reject all 258 local pins at
the sole eligible quota zero. A separate Walsh checker recounts all
quota calls and validates 256 representative controls.

Concatenate [part 0](m25-r7-k17-p14-part-00) and
[part 1](m25-r7-k17-p14-part-01), then base64-decode.
Gzip SHA-256: `53e07062ab382cd55b9f63e3407ff20ebbf447d8f5ddb4d596bc46e3cdd49f1e`.
Run `bash replay.sh` after extraction. All stages ran in the live campaign;
the separate extracted replay has not been completed.
