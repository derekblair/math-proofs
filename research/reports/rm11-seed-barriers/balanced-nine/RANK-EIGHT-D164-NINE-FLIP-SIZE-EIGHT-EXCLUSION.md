# Nine flips at d=164 force 31 nine-site sides

This reduces one branch of the
[balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4).
The nine-flip branch is not closed. This proof uses exact replay,
not Lean verification.

## A paired-Walsh constraint

Suppose one side has all nine corrections, none paired, and
its opposite side has none. Let a and a' be the centered
spatial rows, W and W' the Walsh rows of their quadratic
phases. Their supports are complementary hyperplanes:
W'=±W shifted by some j which interchanges the two halves.
Relabel the corrected side as the even side if necessary by
multiplying both original spatial rows h and ε by the outer
coordinate character, which interchanges the sides.

Write Z for the zeros of a and C for its nine correction sites.
Then the support of a' is the disjoint union Z and C.
On the support of W', each x in C has a'(x)=−W'(x)/16.
Indeed ε at the two lifts there has opposite sign, with sign
W'(x)/16 at lift zero. The flip removes one lift of h.
In the corrected even row its contribution is g+=−f, where
f is the sign of ε at the removed lift. The odd sum is
therefore W'(x)/16 whichever lift was removed, and with no
correction on that side g−=2a'−3a'=−a' at this unpaired
site. This proves the specified negative sign.

Let m' be the opposite ternary spectral support size and w'
the opposite spatial weight. Put n10 and n18 for the counts
of absolute Walsh values 10 and 18 in A'=H(a'). The opposite
palette is A'σ'∈{6,−2,−10,−18}. Exactly m' values are
nonzero modulo three, so Parseval and summing the signed
palette give
```text
128 w' = 36(128−m') + 4m' + 96 n10 + 288 n18
sum(a' W')/16 = 72 − (2/3)(m'+w').
```
Hence for m'=17,w'=52, the required correlation is 26.
Its maximum, given the forced signs, is
|Z∩supp W'|−|C∩supp W'|. If the bound is exactly 26,
a' is fixed on supp W': it agrees with W'/16 on Z there,
and has the opposite sign on C there.

For equality, let a'_0 be this fixed part, zero off supp W'.
Let r be the nonzero radical of the rank-six quadratic in
dimension seven. Then for each y, the mean of
A'(y)σ'(y) and A'(y+r)σ'(y+r) is H(a'_0)(y)σ'(y).
Indeed the radical derivative of σ' is constant and
supp W' is exactly the affine spatial hyperplane with
that parity on r. Contributions from the complementary
hyperplane cancel in the mean. The mean of two values in
the palette must be in {6,2,−2,−6,−10,−14,−18}.
This second test uses none of the unknown opposite signs.

## Excluding a side of size eight

All smaller sides have size at least eight by the existing
[ten-term small-side exclusion](RANK-EIGHT-D166-TEN-FLIP-COMPLETE-EXCLUSION.md).
The [eleven-flip size-eight reduction](RANK-EIGHT-D164-ELEVEN-FLIP-SMALL-SIDE-REDUCTION.md)
also applies locally with nine flips: a deficient size-eight
side would need at least ten corrections, and a full-rank
size-eight side must use seven or nine. Seven must use at
least two occupied paired slots, which here means exactly two;
nine must be unpaired. In the unpaired nine case the opposite
count is zero, and the opposite sizes are m'=17,w'=52, as
the small affine basis gives spatial weight 85.

Normalize the signed affine basis to positive. For both
counts consider the eight A=27 peaks: y=127 and its seven
unit toggles. At each peak, the negative signed character
count must be either (k−3)/2 or (k−7)/2. If its initial
count is n0, toggling u gives n0 + degP(u) − degN(u),
where degrees count the initially positive and negative
correction sites with bit u. The replay enumerates signs
and negative sets, then enumerates positive sites within
these degree caps and exact parity, and checks XOR, palette,
rank and the necessary W pins. Paired signs are enumerated
at a-zero sites. For k=9 it can keep just negative sets
having nondecreasing column patterns for some ordering of
their terms: a permutation of the seven axes brings any
negative set to this form, preserving the affine-basis row
and every relevant condition. The positive sites remain
unrestricted within their necessary caps.

For k=7, the scalar stage leaves 5,355 and 244,545 rows at
the two initial counts. None passes the W pins. For k=9,
the pins leave 1,080 and 996 rows with the reduced axis
enumeration. The correlation bound leaves none at n0=1
and 135 at n0=3; all 135 have bound exactly 26. Each
row fails the opposite radical-mean test for every possible
shift j. The global sign of W' cancels out of that test.
Thus an eight-site side is impossible.

## The 25-site code

At half-distance 164, nine flips give 25 ternary spectral sites
of full affine rank eight. The smaller side of every nonconstant
affine direction therefore has size 9, 10, 11, or 12. The
second moment and exact dual Krawtchouk checks leave eleven
weight enumerators, all with at least 31 directions of smaller
size nine. These nine-site sides are the next target.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-nine-eight-side.cpp -o /tmp/nine-eight
/tmp/nine-eight
python3 rank-eight-d164-nine-moments.py
```
