# Eight flips at deviation twenty-four are excluded

This is an exact finite exclusion in rank six, residue weight
144 of Lou–Xu–Wang Open Problem 1, not its full resolution or
Lean verification. Together with the previous high-flip result
it excludes every case with at least eight flips at deviation 24.

Scalar census, pure-plane obstruction and exact signed V joins
leave two full-affine-rank mean orbits, both at (m,q)=(16,16).
Both have the same mean histogram and only one unordered triple
of V row weights, (16,40,40). Complementary occupancy forces U
row weights (48,24,24). It is essential here to test U: each
mean orbit by itself admits V magnitude triples.

## Quadratic parity couples the complementary weights

Write J for the absolute Walsh spectrum of the signed eight-site
deletion root, and Q for the 36 active directions. Across all
ordered means with that surviving histogram the scalar replay
finds 1,152 distinct (Q,J) mask tuples. Each has 27 active J=0,
eight active J=4, one active J=8, eight singular J=0 and twenty
singular J=4 directions.

The U defect budget is 20. The nine nonzero active J values
consume at least 18; the at-least-two singular zeros consume the
rest. Singular J is divisible by four, hence a sector has an
even number of zeros. There is exactly one singular sector
with two zero entries. These facts force the following sorted
magnitudes of the three non-origin U coefficients:

| Sector | Magnitude triple |
|---|---|
| active J=0 | (0,0,12) |
| active J=4 | (4,4,8) |
| active J=8 | (4,4,4) |
| ordinary singular J=0 | (0,0,8) |
| ordinary singular J=4 | (4,4,4) |
| exceptional singular J=0 | (0,4,4) |
| exceptional singular J=4 | (0,0,4) |

Every coefficient is divisible by four. For an integer Walsh
spectrum W divisible by four, W/4 modulo two is a degree-at-most-two
Boolean polynomial: expand the Walsh character as the product
of (1-2a_i) over its nonzero coordinates, modulo eight. Terms of
degree at least three vanish; the constant and linear coefficients
are divisible by four by evaluating at zero and the coordinate
basis vectors. Dividing by four gives the stated quadratic.

For each mask tuple and choice of exceptional sector, solve the
binary linear constraints on each row's quadratic from its
forced parities. At active J=0 exactly one row is odd; at active
J=4 exactly two are odd. Their pointwise xor is prescribed by
Q xor the J=4 mask. The choices determine every row's squared
energy except the allocation of magnitude eights in ordinary
singular J=0 sectors. Test that the extra 16-scaled squared energy
is achieved by a nonnegative count of these allocations adding
to exactly the number of ordinary singular J=0 sectors. For the
required weights the 16-scaled energies are (192,96,96).
No compatible pair of quadratics survives, let alone a triple.

Run **python3 rank-six-144-t24-eight-flips.py** with a C++20
compiler (optional CXXFLAGS=-march=native).
