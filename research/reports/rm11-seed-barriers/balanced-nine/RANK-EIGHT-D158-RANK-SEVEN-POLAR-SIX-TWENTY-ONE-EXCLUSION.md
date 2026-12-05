# Restricted polar rank six allows at most nineteen singletons

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional minimum span of restricted polar rank six
cannot have twenty-one singleton locations. Together with the
[earlier ceiling](RANK-EIGHT-D158-RANK-SEVEN-HIGHER-POLAR-SINGLETON-CEILINGS.md)
this lowers the maximum to nineteen. The exclusion is a written
reduction plus two exact computations. It is not Lean-verified
or a resolution of the original problem.

## The paired palettes force thirteen ones

Assume $s=21$. By the [sheet-split result](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-SHEET-SPLIT.md),
four doubletons are outside the exterior affine six-plane, two
are inside, the restricted quadratic is zero on the radical,
and its seven-dimensional weight is 56. There is one occupied
site over the projected origin. Write $u$ for the count of $W=5$
on the 56 digit-one frequencies, $v$ for the count of $W=1$,
and $a$ for the count of $W=9$. The other counts, omitting the
zero frequency, are $56-u$ at $-3$ and $71-a-v$ at $-7$.
At zero the value is 33. The first and second moments are
$128$ and $128(21+4\cdot6)$, respectively. Thus
\[
  u+2a+v=95,\qquad u+2a-3v=43 ,
\]
so $v=13$. Neither the zero frequency nor its radical partner
contributes to $v$: the partner's value is 9 or $-7$.

Let $P$ be the direction of the affine two-plane formed by the
four nonorigin singletons outside the exterior six-plane.
In tangent frequencies $E=P^\perp$ is four-dimensional and
the polar form has rank two on $E$, by the
[cospectral planes lemma](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-COSPECTRAL-FLATS.md).
Thus $E$ is coisotropic. Extend a basis of its isotropic radical
to symplectic coordinates; in these coordinates
\[
 E=\{y_1=y_2=0\},\qquad
 q(y)=y_1y_3+y_2y_4+y_5y_6+\ell\cdot y .
\]
It suffices to enumerate all 64 linear terms and retain those
giving 36 zeros on the tangent cube. The physical space $P$
is represented by the first two coordinate vectors.

If the exterior plane contains the origin, a linear shear makes
the opposite singleton plane equal to $P$; the four doubletons
there may be any distinct points outside $P$. At a nonzero
tangent frequency, half the difference of the two lifted Walsh
values equals $4\,1_E(y)+2W_D(y)$, where $D$ in this expression
means the four outside doubletons. If the exterior plane omits
the origin, enumerate all 15 nonzero cosets $P+t$ and put the
four outside doubletons outside that coset and the origin.
Now half the sum of the lifted values equals
$1+4\,1_E(y)(-1)^{t\cdot y}+2W_D(y)$.

Both lifted frequencies have the same quadratic digit. Thus
for each nonzero tangent frequency the relevant half-sum or
half-difference determines a finite set of feasible counts of
ones in the pair, by comparing with the two exact palettes.
The attainable totals are obtained by adding these finite sets.
The origin pair is handled separately as above.

## Two exact implementations

The [source archive](w136-rank7-r6-twenty-one-quadruples-1128.tar.gz.b64)
contains a bit-mask implementation and a direct reference that
constructs the menus from all ordered pairs of palette values
and propagates the attainable totals by a subset-sum recurrence.
Compile the two C++20 files and run them with no inputs.
The counts match for all 16 placements in the
[reference terminal](w136-rank7-r6-twenty-one-quadruples-1128-terminal.log).
In all, 7,314,525 unordered doubleton quadruples were examined.
Of those, 138,240 meet the local spectral menus for at least
one of the allowed tangent quadratics. In every such profile,
the reference also checks that exactly 15 pairs force a single
one. Thus even the mandatory ones exceed 13.

The tests impose no constraints on the interior point locations
beyond the paired spectra, so failure of this weaker necessary
system already excludes the full twenty-one-singleton case.
