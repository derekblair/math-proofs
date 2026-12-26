# Restricted polar rank two requires at least seventeen singleton cells

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional span U of minimum directions with restricted
polar rank two requires at least seventeen singleton locations
after projection along the annihilator of U. This extends
[the lower bound of fifteen](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-THIRTEEN.md).
The exclusion is an unsigned written proof with exact external
checks, not an end-to-end Lean theorem or a solution of the
original problem.

## Local quotient completion

For s=15 singletons the quadratic q has weight 32 by the
projected moment bound. Work in coordinates q=y1*y2.
The exact cubic/exterior intake and three-block enumeration
give 21,153 geometric charts, grouped into 18,872 cubic
and spectral count specifications. The normalized singleton
sets A have ranks five, six or seven.

For rank at most six, invert the local Walsh options at
every inner frequency of the singleton span. Check
integrality, parity, and the size of each quotient cell
for the nine doubleton sites D. Only rank six passes:
271,319 local rows, with quotient masses (1,8) or (3,6).
The six-site outer side is impossible by affine rank:
its Walsh magnitudes away from zero are at most four.
The eight-site outer side is the even [8,7] evaluation
case, so its XOR vanishes. The lone inner doubleton p
must therefore be the XOR of all of D, forced by the
first cut digit of A. In all 535 outer-eight rows,
that p contradicts the origin flag. Thus none of these
potential rank-six projections completes.

## Rank-seven singleton sets

The augmented Gram argument from the [thirteen-singleton
case](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-THIRTEEN.md)
applies with nine doubletons. Here an affine annihilator
can have W_D either +9 or -9, so the eligible kernel
vectors have the form (c,y), where c is the common cut
value on D. If D contains the origin then c must be zero.
Gram rank three gives no survivor; ranks five and seven
leave 86,086 rows after the annihilator tests.

For each row write W_D=w+8h on frequencies with two
allowed values and W_D=w on all other frequencies. On
the variable positions h is a binary vector. Both its
cardinality J and its weighted sum T=Σ w h are determined
by Σ W_D and Σ W_D², using the known origin flag and the
nine-site Parseval count. For each physical x, Fourier
inversion specifies the number of selected positions in
the two halves of its character, conditional on whether
x is absent or present. In each half, the smallest and
largest possible sums of a fixed number of w values give
integer bounds for T. The resulting marginal test leaves
43,002 rows.

Use only actual bijective linear maps carrying A to another
enumerated A, and carrying the two physical factor vectors
of q to themselves or interchanging them. Apply the
contragredient frequency permutation to K. Stabilizers of
the chosen singleton representative give 99 remaining
geometry cases. This is a quotient by checked maps, not
an inference of equivalence from a spectral histogram.

Finally relax h to [0,1]. Write Inverse Fourier count
bounds, the fixed zero counts on A, and the two global
moments as integer inequalities R h ≤ b. In every case
an integer nonnegative multiplier vector a satisfies
`Σ_j min(0,(a^T R)_j) > a^T b`.
This contradicts the minimum of the left side over the
box [0,1]. A numerical LP supplied only the proposed
vectors: the signs and strict gaps are checked using
exact integer arithmetic, without the optimizer.
All 99 certificates pass, with least integer gap 471.

## Reproduction

Concatenate [part 0](w136-m33-min12-rank7-restricted-r2-fifteen-1039-part-00.b64),
[part 1](w136-m33-min12-rank7-restricted-r2-fifteen-1039-part-01.b64) and
[part 2](w136-m33-min12-rank7-restricted-r2-fifteen-1039-part-02.b64),
decode and untar (gzip SHA-256
`2a424325008375fcf229006581e9bafe4e45c175b97aa2fa79c7a06bfc67c8f5`).
Run `bash replay.sh PATH_TO_CUBIC_DATA` with C++20 and Python 3;
the [public cubic representative data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat)
is the initial input. The archived integer verifier does not
require an LP solver. Other polar ranks and larger singleton
counts are not settled here.
