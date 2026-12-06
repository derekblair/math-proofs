# A fibre sieve for singleton directions in the 25-point branch

This is an unsigned filter, not an exclusion of a 25-point configuration.
Use the weight-136, affine-rank-eight, half-distance-158 reduction of
[Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
A candidate at 25 points has minimum cut eight. Assume the eight-point
short side has affine rank five or six. The quotient of the tangent space
by its direction space has Q=4 or Q=2 cells, respectively. The
[occupancy argument](RANK-EIGHT-D158-TWENTY-FIVE-POINT-EIGHT-CUT-RANK-AT-LEAST-FIVE.md)
fixes 16/Q sites per opposite cell except one cell with 16/Q+1.

Translate the 17-point opposite side to normalize its XOR to zero,
which translates the exceptional cell to zero. This is induced by an
ambient affine map fixing the short side, so preserves the cut condition.
For each tangent frequency whose short cut has smaller side one, its
unsigned short transform has absolute value six. For every lift across
the quotient characters the two ambient cut lifts give an upper bound
25−2·8=9 for the sum of absolute short and opposite coefficients.
The opposite coefficient is therefore at most three in magnitude.
XOR normalization makes its opposite cut size even, so the coefficient
is 1 modulo four. The only values are 1 and −3.

Fix a base lift; let the fibre Walsh vector be v. At Q=2 or 4,
let t count the occurrences of −3 in the Q opposite coefficients.
Then v[0]=1−4t/Q is odd by its occupancy. At Q=2 this leaves
t=0,1,2: by the two-point inverse the only signed vectors are
(1,0), (−3,0), (−1,±2). At Q=4, t must be even; t=0 and t=4
give the same constant-fibre cases. With t=2 the two distinct
negative frequencies differ by a nonzero character. In the inverse,
only one nonzero cell has amplitude ±2 while v[0]=−1. Thus in both
quotients, either all ordinary cells vanish or exactly one has
amplitude ±2. This gives a small explicit menu for linking singleton
directions of the same chart in a future opposite-side census.

The accompanying integer check enumerates all 90 or 750 signed
fibre amplitude tuples allowed by occupancy. It verifies the normalized
menu and the separate bound that at magnitude three without normalization
the sum of absolute fibre amplitudes is at most three. This is not an
end-to-end Lean result and does not claim a reduction of the remaining
25-point charts.
