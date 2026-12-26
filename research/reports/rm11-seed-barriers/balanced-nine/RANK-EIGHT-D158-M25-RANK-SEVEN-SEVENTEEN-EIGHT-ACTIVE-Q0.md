# Eight active corrections with no zero corrections: count-17 exclusion

The slot `(q,p,a,z,h)=(0,8,0,127,1)) in the 25-point,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
has no extension. This is exact external verification, not a
Lean proof. The other two eight-active slots and the full conjecture
remain open.

The [complete fixed active bank](RANK-EIGHT-D158-M25-RANK-SEVEN-EIGHT-ACTIVE-BANK-CHECKPOINT.md)
contains 6,472,830 attained rows in 1,574 orbits. Across those orbit
representatives, the dual phase enumeration yields 15,642 canonical
compatible phases. The inactive lift joins examine 31,284 exact
branches and produce 3,407 signed pins. Both final checkers reject
all 6,814 calls, with quotas zero and one checked for each pin.
The independent checker recounts both quotas and verifies 256 direct
Walsh controls.

Concatenate [part 0](m25-r7-k17-p8-q0-part-00) and
[part 1](m25-r7-k17-p8-q0-part-01), then base64-decode.
Gzip SHA-256: `c464eb2e49416117777ef568d1d7dd3469fbbdf4a775088697df258539841503`.
Run `bash replay.sh` after extraction. All live stages completed;
the archive uses the cached input generator tested on seven exact
controls, and has not been separately replayed end to end.
