# Six active, one inactive zero correction: count-17 exclusion

In the 25-point, affine-rank-eight, weight-136, half-distance-158
branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the slot `(q,p,a,z,h)=(1,6,0,127,1)` has no extension. The sole
zero-centered correction is on the inactive side. This is an exact
external computation under the existing reduction, not a Lean proof.
The full count-17 case and the conjecture remain open.

The short active bank has 166,992 attained signed rows and 65 fixed
representatives. For each representative, the phase census and
[reversed affine parity join](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-FOUR-ACTIVE-Z127.md)
enumerate the compatible inactive lifts. All 5,160 branches and 65
terminal logs were checked. Both opposite-side implementations reject
all 2,674 signed pins at quota one. The independent audit recounts that
quota and checks 256 direct Walsh controls.

Concatenate [part 0](m25-r7-k17-six-one-part-00) and
[part 1](m25-r7-k17-six-one-part-01), then base64-decode.
Gzip SHA-256: `ebda77e88341aff7d973f2f68ba77511879c0f68aef93a4dca9cd29d407bd8b1`.
Run `bash replay.sh` after extraction. The live stages completed;
a separate complete extracted replay has not been performed.
