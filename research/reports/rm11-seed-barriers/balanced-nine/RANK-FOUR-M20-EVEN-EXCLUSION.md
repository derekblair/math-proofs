# Exact certificate for the last twenty-defect rank-four case

This rules out (t,m,w)=(0,20,0) at distance 146 within the anisotropic
rank-four, weight-160 residue of Lou–Xu–Wang Open Problem 1. Together
with the [one-flip exclusion](RANK-FOUR-ONE-FLIP-EVEN-EXCLUSION.md)
and the earlier distance and parity exclusions, it eliminates this
rank-four residue profile. Other residue profiles, and the unrestricted
balanced nine-variable nonlinearity-242 problem, are not settled here.
This is exact computer-assisted mathematics, not Lean verification.

The [quadratic parity argument](RANK-FOUR-DISTANCE146-PFAFFIAN-PARITY.md)
forces the V defect counts to be all odd. Thus at least fourteen of
the sixteen directions have singleton spectrum: nine -14, one 2,
and six +10, after removal of the active sign. In such a direction,
each non-origin local magnitude is 2 or 4 in the even-support
case. To see this, the six +10 positions have XOR zero (the even
inverse forces every half-space intersection even), cannot lie in
an affine hyperplane, and have Walsh sums ±2 at nonzero spatial
positions. The inverse projection is the character of the low
coefficient plus three halves of that ±2 sum. Parseval then forces
six magnitude-four entries and nine magnitude-two entries among
the fifteen non-origin positions, since the origin already has
absolute magnitude four. The replay also derives this exact
magnitude multiset directly from all valid local singleton spectra.

The checker enumerates every normalized U pattern as in the
one-flip argument, retaining the joint local transforms of U and
all signs on the complementary V support. It regenerates the 120
possible fourteen-sets and quotients by each U pattern stabilizer.
For each representative pair and candidate U total, append six
required magnitude-four occurrences on each of the fourteen V
directions. This gives 14,439 distinct indexed moment tests.
Shared or individual fixed integer separators rule out 14,367.
The remaining 72 are supersets of the admissible cases after that
screen; no positive realization is asserted for them.

For each of those 72, the two directions outside the fourteen-set
must have low-count pairs (1,5), (5,1), or (3,3). For each count,
the checker independently regenerates all exact local magnitude
multisets from normalized low supports, permissible labels, the
mean, and even integral inverses. Subtract the known origin
magnitude four. There are 14 combined magnitude profiles for the
two omitted directions. Re-enumerate the complementary V signs
including both omitted directions, preserving all magnitudes
simultaneously before taking moment vectors. Exact integer
separators reject all 1,008 refined totals. No numerical optimizer
or cached local rows are used by the verifier.

Replay with Python 3, NumPy, and a C++20 compiler:
`python3 rank-four-m20-even-exclusion.py`.
