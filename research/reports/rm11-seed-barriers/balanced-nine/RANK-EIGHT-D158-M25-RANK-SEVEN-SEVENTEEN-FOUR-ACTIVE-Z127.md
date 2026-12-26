# A four-active slot excluded by conditioning on the active side

The count-17 slot `(q,p,a,z,h)=(1,4,0,127,1)` is excluded in the
25-point, affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
This is an exact external computation under the existing reduction,
not a Lean proof. The full count-17 case and conjecture remain open.

The active side has 2,100 attained signed rows and five orbit
representatives. Fix one such row rather than fixing the longer
inactive row. The active row's spatial signs constrain the dual bent
phase at all four occupied points. For each compatible phase, the
scalar palette gives one or two choices for each unknown inactive
coefficient. Two choices differ by eight. The affine parity join uses
inverse Walsh integrality and then the exact inactive energy (832),
alignment (1,536), and signed support. It does not impose active-phase
signs on the inactive row.

The phase census covers all 4,194,304 quadratic patterns for each of the
five fixed rows. The five exact lift branch totals are 44, 22, 22, 20
and 10. None of the 118 branches gives a local pin, so no opposite-side
replay is required.

Base64-decode [the replay archive](m25-r7-k17-p4-part-00).
Gzip SHA-256: `7caaf2f5c7d237a262e38b7113caf9dc03f6d780b4735e015bfe139db70296ed`.
Run `bash replay.sh` after extraction. The live stages completed;
the full extracted replay has not been repeated.
