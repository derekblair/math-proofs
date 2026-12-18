# Seventeen flips at distance 160 force a side of size six or eight

This narrows the seventeen-flip case of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It does not exclude the case and is not Lean-verified.

There are 23 distinct spectral sites. The local palette and inverse
sign arguments from the
[seventeen-flip calculation at 164](RANK-EIGHT-D164-SEVENTEEN-NINETEEN-FLIP-EXCLUSION.md)
exclude side sizes through five independently of the global distance:
the correction count on a deficient side is even, at most sixteen,
and the normalized shorter shapes fail at those counts. If both
sizes six and eight were absent, every nonconstant affine codeword
would have smaller weight in {7,9,10,11}. The exact binary second
moment and MacWilliams coefficients admit no such distribution.
So we can ignore size seven.

## Size six

The only possible local correction counts are 12, 14 and 16.
The signed palette and moment test gives
the rank-five basis of centered weight 84 at 12 and 14;
at 16 it also allows rank three, weight 48, and rank four,
weight 72. The rank-five cases use the changed phase.
The exact local calculations here remove twelve corrections
and the rank-three sixteen-correction type.

For twelve corrections on the rank-five basis, the
[prior paired-lift obstruction](RANK-EIGHT-D164-FIFTEEN-FLIP-XOR-DIRECTIONS.md)
requires at least four occupied paired sites, and there are at most
five. Work in the five-dimensional quotient with period size four.
At a nonzero centered coset, all occupied corrections are unpaired
and have the centered sign. A centered-zero coset can carry the
two signs, with sum of their multiplicities at most four.
The quotient Walsh amplitude depends only on these signed counts.
Exact cut propagation and the projected XOR leave zero multiplicity
vectors with either four or five occupied pairs.

For the rank-three weight-48 case at sixteen corrections,
the small support lies in an affine hyperplane and the correction
span needs rank seven. One occupied pair is required and is the
maximum possible. The two normalized spectral bases with extras
(3,5) or (3,7) each give exactly one projected placement, with
five unpaired points in each of three cosets and a paired point
of sign positive in coset zero.

Normalize this paired point to period coordinate zero. The first
two of the three nonzero cosets are independent in the quotient,
so a shear can translate their subsets independently. Put one
point at zero in each. A five-point subset of the four-dimensional
period is either an affine basis or a four-point affine plane
plus an outside point, up to affine equivalence. Normalize the
first of those subsets accordingly and leave the other lifts
unrestricted. On every nonzero period frequency, the correction
Walsh transform has absolute value two or six. A bitset join
enforces those conditions, reconstructs the phase, and checks
the signed pins. For each of the two normalized small shapes,
257,920 lifted sets pass the scalar conditions and 114,280 give
rank-six phases. None passes the pins.

Thus at size six only rank four, weight 72 and k=16, or
rank five, weight 84 and k=14 or 16, remain. Size eight
is not excluded.

## Reproduction

Use the `solve` routine in `rank-eight-d160-small-code-shelves.py`
with n=23 and J=(7,9,10,11) for the code obstruction.
The phase table can be regenerated with
`rank-eight-d160-w17-small-hulls.py`.

Compile the C++20 sources
`rank-eight-d160-w17-size6-rank5-projection.cpp`,
`rank-eight-d160-w17-size6-low-projection.cpp`, and
`rank-eight-d160-w17-size6-rank3-lifts.cpp` with optimization.
Give the first arguments `12 4` and `12 5`, the second
`3 3 5` and `3 3 7`, and the last
`3 5` and `3 7`.
