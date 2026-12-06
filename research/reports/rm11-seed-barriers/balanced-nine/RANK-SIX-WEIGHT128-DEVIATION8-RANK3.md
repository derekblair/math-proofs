# Eight deletions of affine rank three are impossible at deviation eight

This excludes one branch of the
[deviation-eight root census](RANK-SIX-WEIGHT128-DEVIATION8-ROOTS.md)
for the balanced nine-variable nonlinearity 242 question.
It is a written reduction with exact integer replay, not
an end-to-end Lean result.

The eight-deletion affine-rank-three root has ternary
support Ω an affine three-flat of active frequency space.
The sector means are 0 on Ω and -8 outside. As in the
root census, each of the three non-origin V rows needs
at least two low positions in each of the seven exterior
hyperplanes (parallel to a hyperplane containing Ω).
Every exterior point lies on four of these hyperplanes.
If e is the total exterior low count of a row, e≥4.
Each sector of mean -8 uses exactly as many lows as
the number of magnitude-two projections across its
three rows. With at least eight required interior lows
and m≤28, the three e values sum to at most twenty.
Thus some row has e equal to 4, 5, or 6.

For each exterior hyperplane that row's projected
five-variable pair table g lies in [-2,2]. Its Walsh
magnitudes are six except at its r lows, where they
are two. Its squared norm is 36-r. Since its sum is
an even Walsh coefficient, its squared norm is even;
therefore every exterior hyperplane count r is even.
Across the seven hyperplanes the counts sum to 4e,
and each lies between 2 and e. At least one equals four:
for e=4 or 5, otherwise all are two, while for e=6
a mix of twos and sixes has sum 14 mod 4, not 24.

Take this hyperplane as C. Its complementary five-variable
pair table k must have unit magnitudes on the unit sites O
of g, vanish at its double sites D, and have zero or double
magnitudes on its zero sites Z. The
[normalized four-low atlas](rank-six-t6-rC4-inner.cpp)
enumerates 64 mask pairs (O,Z), with sizes 16 and 12
and four double sites. They include every g up to
affine normalization and sign operations that preserve
the complementary-mask constraints.

## Exact check of the complementary pair table

The complementary frequency hyperplane contains Ω.
It has e−4=0,1,2 exterior lows, of magnitude two, with
magnitude six on the other exterior positions. At Ω
the allowed magnitudes are 2,6,10, as is seen directly
from the four Y entries with mean 0. It is not necessary
to know which Ω coefficients are ternary-active.

Modulate k to make Ω linear. The inverse ternary transform
of its unknown spectrum restricted to Ω is constant on
each coset of the two-dimensional annihilator T. The
e−4 distinguished exterior frequencies add one or two
signed characters (and zero if e=4). Enumerate all 155
two-spaces T, every choice of those exterior frequencies,
and every relative sign. The common sign can fix the
first exterior coefficient without changing any magnitude.

For each T-coset add any of 0,1,-1 to the signed-character
values modulo three. Each choice either violates an O/D
constraint, or uniquely fixes the pair values: use the
centered residue on O, zero on D, and minus twice the
centered residue on Z. Combine the local choices and
recompute the integer Walsh transform. The replay checks
8,192, 213,504 and 3,240,960 complete candidates in
the three respective categories; none has the required
magnitudes inside and outside Ω.

This excludes the row that must exist in every such
root, and closes all m=20,24,28 for eight deletions of
affine rank three. Other deviation-eight profiles remain.

Replay: `python3 rank-six-t8-rank3-inside.py` with
Python 3 and C++20; keep the associated `.inc` and
`rank-six-t6-rC4-inner.cpp` in the same directory.
