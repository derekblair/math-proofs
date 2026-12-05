# Seventeen singletons require six or eight exterior unit cells at polar rank six

In the seven-dimensional, restricted-polar-rank-six branch of
the 33-site balanced nine-variable nonlinearity reduction, the
[latest ceiling](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-EXCLUSION.md)
is seventeen singleton locations. At seventeen, the outside
signed vector has six or eight unit cells. This eliminates the
zero- and four-cell cases but does not exclude seventeen.

As in the earlier notes, let $C$ be the affine six-plane of the
exterior quadratic phase, and $S=(X+\delta_0)|_{\overline C}$.
The two lifted values of the exterior sign imply
$W_S\in\{-4,0,4\}$. The origin cannot contribute a coefficient
2 to $S$: that coefficient alone would cost 64 of the 192
units of excess Fourier energy, in addition to the minimal
$16\cdot8$ for the other singletons. Equality would force
all those nonorigin sites inside $C$, leaving $S$ with just
the coefficient 2, whose transform is not allowed.
Every other nonzero entry is a unit. The earlier energy
accounting gives at most eight unit cells. Their number is
even by the spectrum modulo four, and neither two nor an odd
number can have the required transform.

## Zero outside cells

If $C$ contains the origin, all seventeen singleton locations
are in $C$. The spectrum at the radical direction allows
six or eight doubletons outside $C$ if the lifted digits agree,
or seven if they differ. If $C$ omits the origin, its
complement contains the origin singleton signed $-1$ and
no other singleton. The same three counts apply.
The cases of six and seven exterior doubletons fail the
[affine-dimension argument](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-OUTSIDE-SHAPES.md):
six cannot span dimension six with Walsh magnitudes at most four;
seven must form an affine basis, whose single-point flip
contradicts the magnitude bound three.

For eight doubletons the paired palettes require magnitude at
most four at nonzero tangent frequencies, and at most two on
digit-one frequencies. The eight points affinely span the
six-dimensional sheet (otherwise a nonzero constant character
has magnitude eight). Their affine evaluation code has
dimension seven. It cannot have a word of weight one, since
that would give magnitude six. Therefore it is the even-weight
hyperplane. Translate to one of the doubletons and choose six
others as a linear basis. The last point is their XOR.
At every one of the six dual basis frequencies and every sum
of two of them, the evaluation has weight two and Walsh
magnitude four. All these quadratic values must be zero.
Those basis values and pair values force a quadratic with
no constant term to vanish identically, contradicting polar
rank six.

## Four outside cells

By the four-cell phase argument, $S$ is a character of an
affine two-plane. If $C$ contains zero, its opposite sheet
has the four-point singleton plane. If $C$ omits zero but
zero is a singleton, its opposite sheet has the plane and
the extra origin singleton signed $-1$. In either case the
radical Walsh value is the same expression in the outside
doubleton count as at twenty-one singleton locations:
$25-4d$ in the first placement and $-23+4d$ in the second.
Hence the
[paired sheet argument](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-SHEET-SPLIT.md)
again forces four outside doubletons and quadratic weight 56.
The
[exact paired census](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-EXCLUSION.md)
depends only on that outside configuration and forces fifteen
ones among the nonzero tangent pairs. With seventeen singleton
locations the moment equations give $v=1+4n_0\le9$, a contradiction.

The only other placement has $C$ omitting the origin and the
origin not a singleton. Here the outside singleton set is a
two-plane minus its origin. The allowed outside counts and
mean Walsh palettes are exactly those of the
[nineteen-singleton exceptional four-cell census](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-FOUR-CELL-EXCLUSION.md):
the radical Walsh value is $-27+4d$ and six outside
doubletons give the same contradiction with the opposite-digit
palette. For five or seven, the possible restricted quadratic
weights are 56 and 72, with $n_0\in\{0,2\}$.
The general moment equation is now
$4v=172+16n_0-3g_0$, so weight 72 is impossible and
$v=1$ or 9. In the cited census the seven-doubleton case had
no compatible tangent quadratics even before testing $v$.
For five doubletons the profiles that reached the value-one
test already demanded at least thirteen ones. The weaker
outside system is therefore impossible at this count too.
