# Singleton ceilings at restricted polar ranks four and six

This concerns the 33-site, minimum-cut-twelve, weight-136,
rank-eight, half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
In the seven-dimensional minimum span, restricted polar rank four
allows at most 23 singletons, and restricted polar rank six allows
at most 21. At rank six an energy argument and paired Walsh
palettes eliminate the two larger odd endpoints. These are written
necessary conditions, not Lean theorems or a solution of the open problem.

Write $X$ for the exterior singleton sign vector, with values $0$ or
$\pm1$, and write $A$ and $D$ for singleton and doubleton locations.
Let $\sigma=(-1)^{q_e}$ be the exterior quadratic sign and use the
normalized Fourier conventions of the
[quartic exterior note](RANK-EIGHT-D158-RANK-SEVEN-QUARTIC-EXTERIOR-NORMAL-FORMS.md).
Then $4\widehat h=X+\delta_0+2\widehat\sigma$, with $h$ sign-valued.

## Rank four: at most 23

Put $H=8\widehat h$ and $L=4\widehat\sigma$. Then
$H=2X+2\delta_0+L$ and $\sum H^2=64$. On the sixteen-site
affine Fourier plane $C$ of $\sigma$, every $H$ is odd
and costs at least one unit of energy. A nonzero singleton outside
$C$ other than the origin costs four. Thus there are at most twelve nonzero singleton locations
outside $C$.

The direction space of $C$ has dimension four. Use its
three-dimensional annihilator to invert the spectrum on the
eight quotient cells. A quotient cell has weighted occupancy
$\frac18\sum_y(-1)^{a\cdot y} W(y)$, where $W=W_A+2W_D$
and $W(0)=33$. At the zero cell the seven remaining
coefficients are positive, and the palette bound $W\le9$
gives occupancy at most $(33+7\cdot9)/8=12$.
At a nonzero cell three nonzero coefficients are positive
and four are negative, giving
$(33+3\cdot9+4\cdot7)/8=11$.

If $C$ is the zero cell, there are at most 12 singleton
locations in it and at most 12 outside. Otherwise there
are at most 11 in it, at most 12 elsewhere other than
the origin, and at most one at the origin. Both bounds are 24.
Odd parity therefore gives at most 23 singletons.

At the endpoint 23 the restricted quadratic must vanish on
its radical. Otherwise it has three nonzero radical directions
with $q=0$ and four with $q=1$. The sharper $q=1$ palette
bounds the zero-cell occupancy by
$(33+3\cdot9+4\cdot5)/8=10$. For a nonzero cell, its
sign character either equals the quadratic restricted to the
radical, giving $(33+3\cdot9+4\cdot3)/8=9$, or is
independent of it, giving
$(33+9+2\cdot5+2\cdot7+2\cdot3)/8=9$. Adding the
off-plane bound and the origin where applicable gives at
most 22 singleton locations, a contradiction. In particular
the balanced restricted quadratic cannot occur at 23.

## Rank six: at most 23 at the first stage

Now $H=16\widehat h=4X+4\delta_0+L$ with
$L=8\widehat\sigma$, and $\sum H^2=256$. The support $C$ of $L$
is an affine six-plane with 64 sites, costing at least 64.
A nonzero singleton inside $C$ other than the origin raises
the energy by at least eight; one outside $C$ costs sixteen.
Thus there are at most 25 singletons.

For equality, the origin must be a singleton and the other 24
singletons must all be in $C$. There are then four doubletons.
Let $b$ be the nonzero annihilator direction of the direction
of $C$. If $C$ contains the origin, $W_A(b)=25$, so
$W_A(b)+2W_D(b)\ge17$. Otherwise $W_A(b)=1-24=-23$,
so the same total is at most $-15$. Both contradict the
unsigned palette, which is contained in $[-7,9]$.
Since the singleton count is odd, it is at most 23.

## Rank six: eliminate 23 by the paired palettes

There are five doubletons. If the origin is not a singleton,
23 nonzero locations use at least 184 of the 192 excess
energy. At most one can be outside $C$. If $C$ omits the
origin, the actual origin coefficient $H(0)=4$ costs another
sixteen, impossible. If $C$ contains the origin, then
$W_A(b)\ge21$ and the total spectrum at $b$ is at least 11,
also impossible.

Thus the origin is a singleton. Of the other 22 locations,
at most two are outside $C$, by the excess-energy budget.
If $C$ contains the origin, the palette bound at $b$
forces exactly two outside $C$, all five doubletons
outside $C$, and total Walsh value 9. If $C$ omits the
origin, it forces exactly two nonzero singletons outside $C$,
all five doubletons outside $C$, and total Walsh value $-7$.
In both cases $q(b)=0$, and the entire energy allowance is
used by these nonzero locations. The origin therefore
satisfies $X(0)=-1$.

The first of these placements is impossible. Compare the two
Walsh frequencies lifting each nonzero tangent frequency of
$C$. Both lie in the same quadratic palette because the polar
image is the direction of $C$ and $q(b)=0$. The difference
between the two Walsh values is twice the transform of the two
outer singletons and five outer doubletons (with doubletons
weighted by two). Its magnitude is at most 16, so this weighted
transform has magnitude at most eight away from zero. These
seven outer sites must then affinely span the six-dimensional
outer sheet, as a nonzero constant character would have
magnitude twelve. They form an affine basis. An affine
character flipping exactly one singleton gives a nonzero
Walsh magnitude ten, a contradiction.

It remains to consider the case where the exterior affine plane
omits the origin.
It contains twenty singleton locations and no doubletons.
The opposite linear sheet contains the origin singleton, exactly
two further singletons, and all five doubletons. The twenty
singletons in $C$ have sign opposite to $L$ at their locations,
the only way to realize the minimum eight excess energy each.
The two lifted Walsh frequencies of a nonzero tangent frequency
still have the same quadratic palette. The two values differ by
a multiple of eight, and each is one modulo four. Their mean is
therefore one modulo four, whether they come from $\{-7,1,9\}$
or from $\{-3,5\}$.

This mean equals the Walsh transform of the inner weighted
multiset, which consists of three singletons and five doubletons
for total mass 13. Its value modulo four is $13-2B_{\rm in}$,
where $B_{\rm in}$ is the weighted cut count. Hence every cut
count is even. Reducing modulo two discards all doubletons and
shows that the three inner singleton locations XOR to zero.
One of those locations is the origin and the other two are
distinct, a contradiction. Thus 23 is impossible and the
rank-six singleton count is at most 21.
