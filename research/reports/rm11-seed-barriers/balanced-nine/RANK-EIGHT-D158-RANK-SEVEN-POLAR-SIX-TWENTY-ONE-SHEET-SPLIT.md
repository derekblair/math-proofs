# At the polar-six endpoint exactly four doubletons lie outside the exterior plane

Use the setting of the [cospectral planes lemma](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-COSPECTRAL-FLATS.md):
the seven-dimensional minimum span has restricted polar rank six
and 21 singletons. Let $C$ be the affine exterior six-plane and
$b$ its annihilator direction. Then the restricted quadratic
satisfies $q_U(b)=0$, and the doubletons split as **two in $C$,
four outside**. This written obstruction is not a Lean proof
or an exclusion of the remaining split.

In fact, the four cosets of the outside two-plane direction on
which the shifted quadratic sign on $C$ is constant each contain
exactly one of the sixteen interior corrections. All other cosets
have balanced signs. To see this, invert
$W_{L1_B}=W_L/4$ on the shifted four-dimensional tangent plane.
The projected signed count of $B$ in each coset is one-fourth of
the full signed count of its four sites. It is $\pm1$ in the
constant-sign cosets and zero elsewhere. The quadratic polar form
is nondegenerate and the plane's two independent directions give
two independent affine equations for a coset to have constant sign;
exactly four cosets solve them.

## Setting up the split

Let $d$ be the number of doubletons outside $C$. The four nonorigin
outside singletons lie in an affine two-plane $P+t$, where $P$
has dimension two. Let $E=P^\perp$ in the six-dimensional tangent
frequency space. Use a linear section of the tangent frequency
quotient, so that the restriction of $q_U$ to tangent frequencies
has a nondegenerate polar form. Denote that restriction simply
by $q$. The upper and lower palettes are $\{-7,1,9\}$ for digit
zero and $\{-3,5\}$ for digit one.

If $C$ contains the origin, then $W_A(b)=13$ and the total
spectrum at $b$ is $25-4d$. Otherwise $W_A(b)=-11$ and the total
at $b$ is $-23+4d$. The only allowed $d$ are 4, 5, and 6.
In both placements, $q_U(b)=1$ if and only if $d=5$.

## When the exterior plane contains the origin

Translate the opposite sheet by a linear shear so that its four
singletons are exactly $P$. Its singleton transform is four on
$E$ and zero elsewhere. For a nonzero tangent frequency $y$,
half the difference of the two lifted Walsh values is the
weighted transform of the opposite sheet,
\[
T(y)=4\,1_E(y)+2W_D(y),
\]
where here $W_D$ denotes the transform of just the $d$ outside
doubletons in tangent coordinates.

For $d=5$ the lifted digits are different, so $|T|\le6$.
No nonzero $y$ can have $W_D(y)=5$. This would force the
five points to span the full six-dimensional linear space,
which is impossible.

For $d=6$ the lifted digits agree. Thus $|T|\le8$ for $q=0$
and $|T|\le4$ for $q=1$. Again $W_D=6$ is impossible away
from zero, so the six doubletons form a linear basis. Let
$y_i$ be its six dual basis frequencies and $y_*=\sum y_i$.
The transform at $y_*$ is $-6$, so $y_*\in E$ and $q(y_*)=0$.
At $y_i$ the transform is 4, so $y_i\notin E$ and $q(y_i)=0$.
Then $y_i+y_*\notin E$, and its transform is $-4$, which
forces $q(y_i+y_*)=0$. Consequently the polar form pairs
$y_*$ to zero with all six $y_i$. Nondegeneracy contradicts
$y_*\ne0$.

## When the exterior plane omits the origin

The opposite sheet now contains the origin as well as $P+t$,
with $t\notin P$. Put $\chi(y)=(-1)^{t\cdot y}$.
The opposite singleton transform is $1+4\chi(y)$ on $E$,
and 1 off $E$. Half the sum of the two lifted Walsh values
is the weighted transform of this opposite sheet:
\[
T(y)=1+4\,1_E(y)\chi(y)+2W_D(y).
\]
For differing digits its interval is $[-5,7]$.
For equal digits the interval is $[-7,9]$ when $q=0$ and
$[-3,5]$ when $q=1$.

For $d=5$, a nonzero $y$ with $W_D(y)=5$ must belong to
$E$ and have $\chi(y)=-1$. These nonzero frequencies form
the nonzero linear annihilator of the outside doubletons.
A subspace whose every nonzero point has character $-1$
has dimension at most one. There are five doubletons, so
their annihilator is a line with nonzero point $z$, and
the five doubletons are linearly independent. Hence a
frequency $y$ evaluates to one on all five. Its partner
$y+z$ also does. If they are off $E$, both violate $T\ge-5$.
If on $E$, one has $\chi=-1$ and violates the same bound.
This is a contradiction.

For $d=6$, every nonzero frequency with $W_D=6$ likewise
belongs to $E$ and has $\chi=-1$, so the doubletons have
linear rank at least five. If they form a linear basis,
use its dual basis $y_i$ and $y_*=\sum y_i$ again.
The transform $W_D(y_*)=-6$ forces $y_*\in E$,
$\chi(y_*)=1$, and $q(y_*)=0$. Then $y_i$ and $y_i+y_*$
share membership in $E$ and share their $\chi$ value.
Their Walsh values 4 and $-4$ cannot both be allowed on
$E$: when $\chi=1$ the positive one gives $T=13$; when
$\chi=-1$ the negative one gives $T=-11$. Both are
therefore off $E$, with $T=9,-7$, forcing both quadratic
values zero. Nondegeneracy gives the same contradiction.

It remains to consider linear rank five. Let $z$ be the sole
nonzero annihilator frequency, so $z\in E$, $\chi(z)=-1$,
and $q(z)=0$: its value $T(z)=9$ requires digit zero.
The six evaluation coordinates satisfy one linear relation
with nonzero support $R$. This relation has odd size:
otherwise an evaluation equal to one on all six exists.
Its two lifts differ by $z$; they would either both be off
$E$, where $T=-11$, or one would have $\chi=-1$ in $E$,
where $T=-15$. Both outcomes are impossible.

Now there are six evaluation words of magnitude four,
one per index: the unit word at an index outside $R$, and
the complement of a unit word at an index in $R$. For any
such frequency, the pair of lifts cannot lie in $E$:
one lift has $\chi=1$, one has $\chi=-1$, and at least one
of the two $T$ values would lie outside $[-7,9]$.
Thus both lifts are off $E$, with $T=9$ or $-7$,
and both have quadratic digit zero. Each frequency therefore
pairs to zero with $z$.

The six evaluation words span the five-dimensional
evaluation space: a vector orthogonal to them is zero
outside $R$ and constant on $R$, hence is a multiple of
the relation vector. Since the six words span modulo the
annihilator line, the polar form pairs $z$ to zero with
every tangent frequency. This contradicts nondegeneracy
and completes the exclusion of $d=6$.

Only $d=4$ remains in either placement.

## The remaining restricted quadratic has the positive type

In either placement with $d=4$, the tangent quadratic has a
three-dimensional subspace on which it vanishes identically.
Therefore its six-dimensional zero-frequency Walsh value is
$+8$, not $-8$. Indeed, this subspace is a maximal isotropic
subspace for the polar form; sums of the quadratic sign over
its other cosets vanish by character orthogonality. Since
$q_U(b)=0$, the seven-dimensional restricted digit has weight
56.

To prove the claimed vanishing, let $Z$ be the linear
annihilator of the four outside doubletons in tangent
coordinates.

If $C$ contains the origin, any nonzero $z\in Z$ has $W_D(z)=4$,
so must be off $E$ and have $q(z)=0$. Thus $Z\cap E=0$,
and $\dim Z=2$ by the dimension bounds. The four doubletons
are independent; the all-one evaluation frequencies form a
coset $v+Z$. This meets $E$ in exactly one point. The other
three points have $W_D=-4$, so are off $E$ with $q=0$.
Since the restriction of $q$ to $Z$ is zero, its restriction
to the affine two-flat $v+Z$ is affine linear. It vanishes at
three points and therefore at all four. The subspace
$Z+\langle v\rangle$ has dimension three and $q$ vanishes
on it.

If $C$ omits the origin, a nonzero $z\in Z$ is either off
$E$ with $q(z)=0$, or in $E$ with $\chi(z)=-1$. A frequency
with $W_D=-4$ is either off $E$ with $q=0$, or in $E$
with $\chi=1$. Thus $\dim(Z\cap E)\le1$ and
$2\le\dim Z\le3$. If $\dim Z=3$, its intersection with
$E$ is a line. The quadratic is zero at all but possibly
one point of $Z$, and a quadratic on three binary
coordinates has even weight. Hence it is zero everywhere
on $Z$.

Finally suppose $\dim Z=2$, so the four outside doubletons
are independent and there is an all-one evaluation coset
$v+Z$. If $Z\cap E=0$, then $q$ vanishes on $Z$ and on
the three points of $v+Z$ off $E$; affine linearity gives
the fourth point as before. If $Z\cap E$ is a line, then
$v+Z$ cannot meet $E$: at any intersection the two points
differ by the nonzero vector of that line and one has
$\chi=-1$, forbidden for $W_D=-4$. Thus $q$ vanishes on
all of $v+Z$. This implies that $q|_Z$ is linear, and since
it vanishes at the two points of $Z$ off $E$, it also
vanishes at the remaining point. Again
$Z+\langle v\rangle$ is a three-dimensional zero subspace.
