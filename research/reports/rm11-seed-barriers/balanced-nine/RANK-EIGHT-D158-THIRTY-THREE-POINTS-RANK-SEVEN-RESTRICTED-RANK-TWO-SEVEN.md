# At least nine singleton cells at restricted polar rank two

In the 33-site, minimum-cut-twelve branch of the weight-136,
rank-eight, half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional span U of minimum directions with restricted
polar rank two must have at least nine singleton cells in the
projection along its annihilator line. This extends the
[exclusion of five or fewer](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-SMALL.md).
It is an unsigned exact replay with a written reduction, not a Lean
proof or an exclusion of the whole positive-rank case.

The scalar and granular cubic intake at seven singletons forces
the origin to be a doubleton, the weight of the restricted
quadratic digit q to be 32, the number of W=1 directions in U to
be seven, and the singleton locations A to have linear rank four.
The possible exterior quadratic weights are 32 and 64.
Here W is the projected Walsh value of the 33-site multiset
and D denotes its 13 doubleton locations.

The quadratic q is supported on the dual coordinates for the
span of A. Indeed q is the second cut bit of A plus the linear
form from the XOR of D. On the annihilator of A only the latter
form can remain. A rank-two quadratic of weight 32 vanishes on
its polar radical, which contains that annihilator. Since q is
zero at zero and has weight 32, it is the product of two
independent linear forms. Choose projected coordinates with
q=y1*y2, and let the first four coordinates span A.

Write B(y) for the projected cut count. The next bit
`K(y)=((B(y)-2q(y))/4) mod 2`
has degree at most three. The numerator is pointwise divisible
by four, so all its integer multilinear coefficients are divisible
by four. Each linear-character term of degree j has coefficient
divisible by 2^(j-1); the doubleton terms have an extra factor
two, and the term 2q is quadratic in these coordinates.
Thus only A contributes to the cubic part of K. Exact normalization
of the original 32 exterior charts leaves eight pairs of normalized
A and cubic leading part.

Let u count W=5 directions in U. The two projected moments make
u even. Counting the two digits gives
`|K & q|=u` and `|K|=88+u`:
the K=1 levels are -7, 5 and 9. For each of the eight prescribed
cubic parts, enumerate all 2^28 quadratic-and-linear tails with
zero constant. The terminal contains exactly eight eligible words:
four at u=8 and four at u=24, and none at any other u.

Each of those words vanishes identically on the three-dimensional
annihilator of A, as does q. At every nonzero direction there
the projected value must therefore be W=1. Since W_A=7, the
Walsh value of D must be -3. Summing all eight values on that
annihilator gives 13−7*3=-8. This is eight times the number of
sites of D lying in the span of A and cannot be negative.
Consequently none of the eight words gives a completion.

The [archive](w136-m33-min12-rank7-restricted-r2-seven-1015.tar.gz.b64)
includes both the exhaustive word generator and a separate
integer check of the eight surviving words. The
[fresh replay](w136-m33-min12-rank7-restricted-r2-seven-1015-terminal.log)
also regenerates the scalar and cubic intake. Decode and untar
the archive and run `bash replay.sh` using C++20 and Python 3.
To start from the original affine-cubic classification, pass a
local copy of the [published representative data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat).
