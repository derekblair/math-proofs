# Two flips are impossible at rank-eight half-distance 166

At d=166 and two flips, m=29. The
[integer half-row rigidity result](RANK-EIGHT-D170-ZERO-TWO-FLIP-EXCLUSION.md)
applies unchanged to the two-flip budget: every frequency
side has affine rank seven and at least nine low points.
Nine-point sides are also impossible, since they have
centered integer Walsh peak at least 36 and at most two
correction terms give a cap of 24. Here ten- and eleven-point
sides are excluded by the signed join and its bent extensions.

## Pointwise and quadratic constraints

Write A for the transform of the integer centered half-row
a, and T for the transform of its correction word. Then
2A−6T=σ b with b in {12,−4,−20,−36}. Normalize the affine
basis of the small side and its seven basis signs together
with the global sign; enumerate the remaining two or three
columns up to row permutation and all their signs.
No normal form passes even the pointwise scalar test when
the correction has zero or one terms.

For two terms both flips must be unpaired, so the pairing
direction is not their difference. Choose the spatial
complement to place the two flips in the zero truth slice,
which is possible since their difference is independent of
the pairing direction. Express the chosen frequency side
as the plus side, negating the other truth slice and its
bent signs if necessary. At each projected flip with a
nonzero correction, the coefficient of that correction
is the corresponding epsilon sign. It must also equal
a at that point: the paired nonflip sign is minus epsilon,
and the centered half-row at this odd entry is the negative
of that sign. These necessary equalities are preserved by
the affine and character normalizations.

Enumerate all pairs of distinct projected locations and
their correction signs. The pointwise magnitude condition
on 2A−6T leaves 288 and 1,488 joins for ten and eleven points
respectively. Signs of the four distinct magnitudes uniquely
recover σ on the side. Its exponent must be a quadratic
of polar rank six on seven bits. None of the eleven-point
joins has the required quadratic sign. For ten points,
144 joins remain.

## Exact bent extension

Let S be one such reconstructed quadratic sign on the
seven-bit side. Every extension to eight frequency bits
has the form σ(y,j)=S(y)·(−1)^(j(ℓ·y+c)) with seven-bit ℓ
and a bit c. It has full polar rank precisely when the
two copies of the support of H_7 S, shifted relative to
each other by ℓ, are disjoint (equivalently, ℓ is nonzero
on the radical of the restricted rank-six polar form).
Then the dual bent sign on the zero truth slice is
```
epsilon(x,0) = ( H_7 S(x) + (−1)^c H_7 S(x+ℓ) ) / 16.
```
All 18,432 admissible extensions are replayed, and none
matches both correction signs at the two projected flip
points. Hence there is no ten-point side either.

## Parseval

Every side now has at least twelve points. The 29-point
low support E would have |H(1_E)(c)|≤5 for c≠0, contradicting
29²+255·25 < 256·29. This excludes w=2 at d=166 in both
rank-eight types. Other d=166 branches and both whole
rank-eight profiles remain open. No Lean verification.

```sh
c++ -std=c++20 -O3 -Wall -Wextra rank-eight-d166-two-flip-extensions.cpp -o /tmp/d166-two
/tmp/d166-two
```
