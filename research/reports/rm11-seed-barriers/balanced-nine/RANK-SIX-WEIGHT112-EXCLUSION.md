# The rank-six, weight-112 residue is impossible

This eliminates the rank-six weight-112 profile in the quadratic
residue reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897).
The proof uses finite, exact replays, not Lean. It does not solve
the unrestricted balanced nine-variable nonlinearity-242 problem.

The [zero-root](RANK-SIX-ZERO-ROOT-ENDPOINT.md),
[small-deviation](RANK-SIX-WEIGHT112-SMALL-DEVIATION.md) and
[small-defect](RANK-SIX-WEIGHT112-SMALL-DEFECTS.md) arguments
give t in {8,10,12}, m>=16 and h0+2h2+2t+2m=60, h0>=4.
The evenness of d gives t+m=0 mod 4. Hence (t,m) belongs
to {(8,16),(8,20),(10,18),(12,16)}. All active U sectors
are flat except potentially in (8,16), when h2<=4.

Put e=v|L+epsilon. Its ternary support size is z+w, with z
deletions and w flips. The ternary Walsh support Omega of e
has size <=m, by the root mean condition. Enumerating the
signed small supports in dimension six gives the following
remaining pairs (z,w), combining all possible affine ranks:

| t | (z,w) |
|---:|---|
| 8 | (0,4), (8,0) |
| 10 | (6,2), (10,0) |
| 12 | (4,4), (8,2), (12,0) |

The verifier reports all eleven regimes after distinguishing m,
affine ranks and transformed support sizes.

## A bound on the half-sum root

If the active U sectors are all flat, the ternary Walsh support of
u|L is confined to q=0, because the average of a flat sector is
divisible by three. If a root table is supported in an affine
r-flat with direction T, its Walsh support modulo three is
a union of ordinary annihilator cosets of dimension 6-r.
A coset can lie wholly in q=0 only if that annihilator D is
isotropic for the polar form of q. If dim D=3, at most one
coset lies wholly in q=0. If dim D=2, at most three cosets do.
Indeed the affine set of translations a for which q(a+d) has
no linear term in d is given by B(a,d)=q(d) for all d in D.
On the quotient of this set modulo D the induced polar form
is nondegenerate, of dimension 6-2 dim D. For dimension
zero there is only one point; for dimension two a nondegenerate
quadratic has at most three zeros. Thus the corresponding
bounds on ternary Walsh support size are eight and twelve.
The bounds also apply if the support lies in, but does not
span, the proposed r-flat.

For t=10, z=6 puts e and u|L in an affine three-flat:
an eight-term e spectrum can only have support eight at this
budget, and that occurs at affine rank three. Six signed root
positions have ternary Walsh support at least 24, contradicting
the bound eight. The t=10, z=10 case gives affine rank four
and ternary Walsh support sixteen for e. The same support
size ten for u|L has transformed support at least sixteen,
contradicting the bound twelve.

For t=12, z=4 similarly gives an affine three-flat containing
u|L; four signed terms have minimum transformed weight sixteen,
not eight or less. For t=12, z=8 gives an affine four-flat
containing both root supports and the ten-term e has transformed
support sixteen. Hence its transform *within that four-flat*
has four terms. These four terms must have affine rank three:
the inverse of a four-term plane has weight four or sixteen,
not ten. Normalize the four terms to an affine basis with
positive signs. The resulting ternary inverse support, in the
three-dimensional quotient of the four-flat, is
{0,e1,e2,e3,e1+e2+e3}. Its unique affine plane is the four
odd-weight points, and the sign table on that plane has one
sign different from the other three. Meanwhile u|L with eight
terms must have Fourier support at most twelve. The small
census forces affine rank three and support eight, so its
support is the affine three-flat over that unique plane.
Its annihilator must be isotropic for q, which says the
direction of the deletion flat is isotropic for the dual
quadratic. But on the deleted positions e equals epsilon:
its signs on the plane above have a nonzero quadratic polar
form. This contradicts isotropy. The change of affine phase
in normalizing the four spectral terms does not change that
polar form.

## Twelve deletions

Here t=12, z=12 and m=16. The root census gives
|Omega|=12, and e has affine rank four or five.
If Omega has affine span of dimension at most four, at least
48 directions lie outside that span. For eta(a)=sigma(a)H(e)(a),
Parseval gives sum eta^2=64*12. Outside Omega, eta is a multiple
of six (it is even and zero modulo three), so at most 21
directions have a nonzero eta there. Thus at least 27 outside
the span have mean -8. All but at most two of those have no
low, since the budget outside Omega is four and a changed
mean--8 sector costs at least two. Therefore the integer
Walsh support of every non-origin v row contains at least
25 outside the span. One outside ternary support point can
enlarge it by only one coset of size at most sixteen, so
each row needs at least two outside points. For sectors
outside Omega the allowed means are -14, -8, -2, 4, 10.
In all these means the count of non-origin ternary support
occurrences is at most the number of lows (check the four
values directly). The total at most four cannot supply six.

If Omega has affine rank five, e has affine rank five, and
its internal five-dimensional ternary spectrum has size
six with affine rank four. Normalize a basis as always.
Only the signed six-term representation
0,e1,e2,e3,e4,e1+e2+e3+e4, last sign negative, yields inverse
weight twelve. Its inverse is a twofold repetition of a
signed six-point table in four variables, supported on the
same six positions with last sign negative. The integer
transform of this six-point table has magnitude four at
exactly six positions and is otherwise zero. Thus the real
H(e) has magnitude eight on Omega and is zero elsewhere.
All twelve eta signs there must be positive, since a
negative would give mean -16. The means are 0 on Omega
and -8 off it.

Each of the three non-origin v rows needs at least one
ternary support point outside the affine hyperplane spanned
by Omega, because its integer Walsh support contains
untouched outside directions. There are at most four such
occurrences in total. For any row with just one outside
frequency, modulate the hyperplane to a linear one and use
spatial coordinates (x,y) of dimensions five and one.
Its inverse ternary sign pair has the form
center(A(x)+c(x), A(x)-c(x)), with c a sign character and A
ternary. If A(x)=0 the pair has weight two and difference
2c(x); otherwise weight one and difference -c(x).
Writing N0 for the number of A zeros, the Walsh coefficient
at the one outside frequency has magnitude |3 N0-32|.
It must be two (a nonzero ternary projection in a mean
-8 sector). Thus N0=10 and this row has weight 42.

If all three rows had one outside term, their total weight
126 exceeds d-(64-z)=106. The remaining allocation is (1,1,2).
In this case four lows are used outside Omega, leaving just
one per sector in Omega. For a one-outside row, the 52
outside-Omega magnitudes are 51 sixes and one two, and the
12 inside magnitudes are twos or tens. Its squared energy
is 1888+96p for some integer p. This cannot equal 64*42.
Again there is a contradiction.

## Eight deviations

When z=0 and w=4, the small census forces the four flip
positions to be an affine plane with affine signs. Then
|H(e)|=8 on sixteen points, zero elsewhere. But all sixteen
eta signs would have to be positive (mean -16 is invalid),
whereas sum eta=8t=64, not 128.

When z=8 and w=0, the root census allows a three-flat with
|Omega|=8, or rank four with |Omega|=20. In the latter case
m=20 so U is all flat. The same root support has affine
rank four, for which the ternary support has size at least
20 under *any* sign choice; the half-sum bound twelve
rules this out. In the three-flat case, |H(e)|=8 on Omega
and zero elsewhere, and all eta signs there are positive.
Thus the means are 0 on Omega and -8 outside. Write E
for the affine three-flat Omega.

At least three outside-E ternary support points are required
in each non-origin v row, with independent quotient
directions. Indeed a span generated by E and two points
can cover at most 24 directions outside E, whereas at least
50 outside E are untouched and have magnitude six. The
budget outside E is m-8, so m=16 is impossible. At m=20
the budget is twelve.

Consider a row with exactly three outside points. Modulate
E to a linear subspace, use the three independent quotient
directions as a basis, and choose an internal shear so the
three terms are pure quotient coordinates. Its inverse
on each of eight internal positions is
center(A+s1+s2+s3), where the s_i are three signed coordinate
characters of the eight-element quotient and A is ternary.
For A=0 this table has weight six, and its coefficient
at each of the three singleton characters is 2 up to the
term sign. For A=±1 it has weight five and the coefficient
is -1 up to the term sign, as checked by the eight entries.
Thus the full coefficient at each of the three selected
frequencies has magnitude |3N0-8|, with N0 now counting
A=0 among eight positions. It is two, so N0=2 and the row
weight is 42. But on E its magnitudes are 2, 6 or 10.
Let b and c count magnitude six and ten there. The outside
magnitudes are 53 sixes and three twos. Parseval gives
weight 32+(-3+b+3c)/2. Weight 42 would give b+3c=23,
impossible with b+c<=8. Hence every row needs >=4 outside
terms, so all have exactly four and every E sector has
exactly one low.

Now normalize E to the first three frequency coordinates,
choose three outside points with independent projections
and shear their internal parts to zero. The fourth point
has any nonzero quotient projection and an internal part
either zero or a fixed basis vector, by a linear change
inside E. There are eleven configurations. Enumerate all
signs on the twelve ternary spectrum positions, invert
with the 64-point Walsh transform over F3, center, and
recompute its integer Walsh spectrum. None simultaneously
has magnitudes 2 or 10 on E, 2 at the four outside terms,
and 6 everywhere else. This is the final contradiction.

Replay `rank-six-weight112-root-table.py` (Python and a C++20
compiler) and `rank-six-weight112-final.py` (Python and NumPy).
