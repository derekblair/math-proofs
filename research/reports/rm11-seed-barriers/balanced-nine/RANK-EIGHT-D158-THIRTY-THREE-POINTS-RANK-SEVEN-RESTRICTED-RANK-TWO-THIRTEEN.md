# At least fifteen singletons at restricted polar rank two

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional minimum-direction span U with restricted
polar rank two requires at least fifteen singleton cells. This
extends the [previous eleven-cell lower bound](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-NINE.md).
The new exclusions are unsigned written reductions checked by
exact external replays, not end-to-end Lean proofs.

## Cubic and local checks

Let s be the number of singleton locations A and n0 the
occupancy of projected zero. Write q for the restricted
quadratic digit and g0 for its weight. The first two projected
moments give the count v of W=1 as
`v = 9 + 2s - 3g0/4 + 4n0`.
At s≤15 this forces g0=32 at polar rank two, since v≥0.
The quadratic q is therefore the product of two independent
linears. Choose coordinates making it y1*y2. As before, the next
cut digit K has cubic leading part determined entirely by A.
If u is the count of W=5, the weight of K on the three
blocks with q=0 is exactly 95−v and its weight on q=1 is u,
which is even.

The exact [affine-cubic intake](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat)
gives 1,095 normalized geometric charts at s=11 and 16,078
at s=13. For each prescribed cubic part, a complete enumeration
of the quadratic and affine additions uses the three-block
method. The terms on the block y1=y2=0 are the 2^15 linear and
quadratic polynomials on five variables with zero constant.
On the other two blocks with q=0 one adds independent affine
forms to the fixed cubic terms and this same quadratic portion.
The last block is then fixed up to one constant bit. This
enumeration has no search heuristic.

For singleton spans of rank below seven, take the quotient
by their span in the projected physical space. Invert the
permitted Walsh levels on the annihilator to determine
all possible quotient masses of the doubletons D. Then at
each tangent frequency invert the local lists constrained
by q and K, checking integrality, parity and the bounds of
each cell. This leaves only rank-six singleton spans, with
D masses (3,8) or (5,6) at s=11 and (2,8) or (4,6) at s=13.
These are local possibilities, not full configurations.

The six-site side is impossible: the two lifted Walsh
values at every nonzero tangent frequency differ by at
most 16, forcing that side's Walsh magnitude at most four.
But six sites cannot span the six-space affinely. In the
eight-site case the larger side has the unique even
[8,7] affine evaluation code, as in the
[eight-point completion](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-LINEAR-AMBIENT-DIGIT.md).
Its XOR is zero and exactly 28 tangent frequencies
have magnitude four; all others have magnitude zero.
The smaller side's XOR is forced by q and A, since it is
the XOR of all D. Fixing this side needs only an origin
triple at s=11, or a pair at s=13, with the correct
origin status. No branch passes the exact local options
and the 28-direction capacity test, out of 19,456 triples
and 61,052 pairs.

## Rank-seven singleton span at thirteen

For this last projection type, D has ten sites. Let M have
columns (1,x) for x in D, and let rho be the binary rank of
G=M M^T. The required counts determine G exactly. Namely,
if B_A is the singleton cut count and B_D the doubleton cut
count, then
`B_D = q + 2K - B_A/2 (mod 4)`.
The first moments modulo two give the XOR of D, and subtracting
the count at ei+ej from the sum at ei and ej and dividing by
two gives the off-diagonal Gram entries modulo two.

If rank M is t, the nondegenerate dot product on ten
coordinates implies `rho >= 2t-10`: the radical of the
row space has dimension at most 10−t. A nonzero affine
annihilator direction y of D therefore exists whenever
rho≤4. Such a direction has W_D=+10 or −10. Because A
has full linear span and W_A<13 at nonzero directions,
W_D=−10 is impossible. For W_D=+10, the lifted column vector
(0,y) must lie in the kernel of G, and W_A+20 must meet
the actual q and K palette. The exact test enumerates these
directions and requires a subspace of dimension at least
`8-floor((10+rho)/2)` of eligible affine annihilators.
All 11,264 charts have rho two or four; none has the
required subspace. No actual support is inferred from
passing an earlier relaxation.

The [terminal](w136-m33-min12-rank7-restricted-r2-eleven-thirteen-1027-terminal.log)
comes from a fresh start at the public cubic table.
Concatenate archive [part 0](w136-m33-min12-rank7-restricted-r2-eleven-thirteen-1027-part-00.b64)
and [part 1](w136-m33-min12-rank7-restricted-r2-eleven-thirteen-1027-part-01.b64),
decode and untar (gzip SHA-256
`b980a5b4ade8a66f7805e252ce8c2fb71e4b0cdd007a1f0c6ef3165b796af38a`).
Run `bash replay.sh PATH_TO_CUBIC_DATA` with C++20 and Python 3.
This does not close the fifteen or larger singleton counts.
