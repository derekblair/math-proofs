# All six-active count-17 slots excluded

The last six-active slot `(q,p,a,z,h)=(1,6,1,127,1)` in the
25-point, affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
has no extension. The one zero-centered correction is now on the
active side. This is an exact external computation, not Lean
verification. Other count-17 slots and the conjecture remain open.

There are 274,120 attained active signed rows in 130 orbits. For
each representative, the [reversed conditioning method](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-FOUR-ACTIVE-Z127.md)
fixes the active pins, enumerates compatible phases, and uses the
affine parity join on the inactive lift. All 130 terminal logs and
4,034 branches were checked. Both opposite-side implementations
reject all 169 pins at quota one. The separate audit confirms the
quota count and checks all 169 pins by direct Walsh evaluation.

Concatenate [part 0](m25-r7-k17-six-active-zero-part-00) and
[part 1](m25-r7-k17-six-active-zero-part-01), then base64-decode.
Gzip SHA-256: `316bab80ab987d4056783ed8977aa304fbb7f15e4dcf9b22a027e66efa2b629b`.
Run `bash replay.sh` after extraction. The live stages completed;
a full separate extracted replay has not yet been performed.
