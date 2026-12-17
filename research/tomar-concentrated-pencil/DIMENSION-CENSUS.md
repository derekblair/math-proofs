# Exact dimension census of the concentrated pencil inflation

We count on the fixed, labeled projective-plane quotient from
[PENCIL.md](PENCIL.md). Fix once and for all the ordered four
groups on each quotient line and label each group by F3. Locally
there are 8 homogeneous forms of a TD(4,3), rather than 72 affine
ones: the first output coefficient pair has 4 choices of two
nonzero scalars, and the second has 2 choices of a different
projective slope. Each homogeneous form has 9 choices of offsets.

Let K be the space of simultaneous homogeneous solutions on
the 13 group coordinates. Write N_d for the number of the 8^13
homogeneous choices with dim K=d. These are literal counts for
fixed coordinate and group labels, not isomorphism counts.

## A. All possible 1-dimensional subspaces

On each quotient line a homogeneous choice is a 2-dimensional
code whose four coordinate forms have distinct projective
directions. Thus any nonzero local word has exactly one zero.
For a nonzero global word, its zero set is exactly one quotient
line: two zeros force their line to be all zero; an additional
zero off it forces all points to be zero, whereas fewer than two
zeros would leave a line with none. This also proves dim K ≤ 3
by evaluating at any three noncollinear points.

There are 13 choices for this zero line and 2^9 sign assignments
on the remaining points, divided by 2 for the scalar class.
For each of the other 12 lines, a nonzero local word with one
zero is in exactly two of the 8 possible local codes. For a fixed
zero position each local code contains two such words; the
eight sign assignments are equivalent under independent sign
changes of the four coordinates, which permute the 8 codes.
There is no restriction at the zero line itself. Thus each of
the 13·2^8 possible 1-spaces is admitted by 8·2^12 systems.
Counting their incidences gives
`N₁ + 4N₂ + 13N₃ = 13 × 2²³`.

## B. All possible 2-dimensional subspaces

Two independent global words cannot have the same zero line:
a linear combination could otherwise vanish there and at one
additional coordinate without being zero. Take their distinct
zero lines and write O' for their intersection. Treat the two
words as the rows of a generator matrix, with one column per
point of the quotient. The only zero column is O'. Each of
the four lines through O' is the zero line of one of the four
projective directions in the row span. Indeed any nonzero
combination vanishes at O', and the distinct four directions
give distinct zero lines by the previous argument.

The three nonzero columns of each line through O' have the
same projective direction, different for the four lines.
Conversely, any assignment of four distinct directions to that
pencil, and any independent signs on its twelve nonzero columns,
gives a 2-space that can be extended to local codes. On the four
lines through O' the restriction has dimension one and precisely
two local codes accept it. On each of the other nine lines the
four columns meet all four projective directions, so the
restriction has dimension two and determines the unique local
code. Thus precisely 2^4 systems accept a fixed such 2-space.

Changing the two row basis vectors acts freely by GL(2,3).
For each O' there are 4!·2^12 ordered column matrices, divided
by |GL(2,3)|=48. Accordingly
`N₂ + 13N₃ = 13 × (4! × 2¹² / 48) × 2⁴ = 13 × 2¹⁵`.

## C. All possible 3-dimensional subspaces

For a 3-space the column forms give the thirteen distinct
projective points of PG(2,3), and any quotient line maps to
a line by the local TD equations. To see distinctness, include
any two points in a noncollinear triple and use injectivity of
evaluation. To see the line equations, project onto two of its
coordinates: they are independent, and the local equations
express each of the other two as a linear combination.

Such an assignment of projective columns is precisely a
collineation after fixing the ordinary PG(2,3) quotient.
A projective frame is a noncollinear ordered triple and a
fourth point off all three side lines. There are 13·12·9·4
frames. A linear transform can take any fixed frame to any
other: send the first three representing independent vectors
to basis vectors and rescale so the fourth has coordinates
(1,1,1). A collineation is determined by its frame, since
repeated intersections of lines determined by known points
generate all thirteen; the replay checks this small incidence
fact directly on a fixed frame.

For each of the 13·12·9·4 assignments one can choose signs
independently on all 13 columns, and the resulting array
determines one local code on each line. Each 3-space is counted
|GL(3,3)|=26·24·18 times in this calculation. Thus
`N₃ = (13 × 12 × 9 × 4 × 2¹³) / (26 × 24 × 18) = 4,096`.
Solving the incidence equations gives the complete census:

| dim K | homogeneous choices |
| ---: | ---: |
| 0 | 549,647,929,344 |
| 1 | 107,507,712 |
| 2 | 372,736 |
| 3 | 4,096 |

## D. Affine offset consistency and genuine PG(3,3)

Each homogeneous matrix has 13 columns and rank `13-d`.
Exactly `3^(13-d)` of the `3²⁶` distinct offset vectors are
consistent. In particular the recognized PG(3,3) configurations,
using the criterion in [PENCIL.md](PENCIL.md), number exactly
`4,096 × 3¹⁰ = 241,864,704` of the `72¹³` literal ambients.

Run `python3 dimension_census.py` to verify the local multiplicities,
independently enumerate the 1/2-space incidence totals, test frame
generation, and check the arithmetic. No enumeration across the
`8¹³` systems is used, and no assertion is made that these
ambients have orthogonal resolutions or come from an order-12
projective plane. This is a complete census only of the
block-concentrated pencil subclass.

Optional `CHECK_LEAN=1 ./replay.sh` verifies the incidence arithmetic,
the uniquely forced four counts, and the ambient total in ordinary
Lean. The geometry and characterizations above are written proofs.
