# At twenty-one singletons, a polar-six exterior has two coupled planes

This concerns the 33-site, minimum-cut-twelve, weight-136,
rank-eight, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
At seven-dimensional minimum span, restricted polar rank six,
and 21 singletons, the exterior sheet geometry obeys the following
necessary conditions. This is a written structure theorem for
that branch, not a Lean exclusion or a resolution of the problem.

Use $X,A,D$ as in the [singleton ceiling](RANK-EIGHT-D158-RANK-SEVEN-HIGHER-POLAR-SINGLETON-CEILINGS.md).
Write $H=16\widehat h=4X+4\delta_0+L$, where $h$ is sign-valued
and $L=8\widehat\sigma$ is supported on an affine six-plane $C$.
On $C$ the sign $L$ is a nondegenerate quadratic sign.
Let $b$ span the annihilator of the direction of $C$.

## The opposite sheet has either no exterior corrections or four

Choose tangent coordinates for the two sheets, i.e. identify each
with the six-dimensional direction space of $C$. On the sheet not
equal to $C$ define $S=X+\delta_0$ (with the delta restricted to that
sheet). The paired inverse Fourier formula gives
\[
h(y)-(-1)^c h(y+b)=\frac12 W_S(y),
\]
where $c$ is the sheet bit of $C$. Since $h$ is sign-valued,
$W_S$ takes only the values $-4,0,4$.

The energy $\sum H^2=256$ has a baseline of 64 on $C$.
A nonorigin singleton on $C$ costs at least eight more; one on
the other sheet costs 16. If the origin is an outside singleton
with $X(0)=+1$, its outside coefficient $H(0)=8$ already
uses 64 excess units in addition to the other twenty singleton
costs, which is impossible. If the origin is not a singleton and
is outside $C$, it costs 16 extra and leaves room for at most one
nonorigin singleton outside $C$. In that case $S$ has one or two
unit cells, impossible for a nonzero transform taking only
$-4,0,4$. If the origin is inside $C$, it contributes
nothing to $S$; the energy leaves at most three outside cells
when the origin is not a singleton. These likewise are
impossible unless there are zero such cells.

Thus in every remaining case $S$ has at most four unit
cells and no other nonzero values. Its support size must
be zero or four. If there are four, equality of the transform
with its maximum possible magnitude forces each nonzero
Walsh character to agree with the four signs up to a scalar.
By Parseval, exactly 16 characters have magnitude four.
The agreement equations form a coset of the annihilator of
the difference span, so the difference span has dimension
two. The four cells form an affine two-plane, with an affine
character as their signing.

## Zero outside corrections are impossible

If $C$ contains the origin and $S=0$, every singleton lies in
$C$. Then $W_A(b)=21$ and only $W(b)=9$ is possible for
$W=W_A+2W_D$. This forces $q_U(b)=0$ and all six doubletons
outside $C$. At any nonzero tangent frequency the paired
Walsh differences give $|W_D|\le4$: the difference is
$4W_D$ up to sign and the palette diameter is at most 16.
Six points cannot affinely span six dimensions, so a
nonzero constant character instead has magnitude six.

If $C$ omits the origin and $S=0$, the origin is a singleton
with sign $-1$ and the other twenty singletons lie in $C$.
Now $W_A(b)=-19$, and only $W(b)=-7$ is possible, forcing
$q_U(b)=0$ and all six doubletons onto the origin sheet.
The mean of each pair of nonzero tangent lifts equals
$1+2W_D$ and lies in $[-7,9]$. Again $|W_D|\le4$
contradicts the affine dimension of six points.

## Four outside cells force a rank-two restriction of the dual phase

There are therefore four nonorigin outside singletons. The
origin must be a singleton with sign $-1$, as otherwise the
energy cannot pay for the four outside cells and 21 nonorigin
singletons, or cannot pay for its own noncancelling coefficient.
The remaining sixteen singletons form a set $B\subset C$
excluding the origin. The energy is now exactly
$64+4\cdot16+16\cdot8=256$; their signs are opposite to $L$,
so $H|_C=L(1-4\,1_B)$.

Let $P$ be the direction of the outside two-plane. The
16 tangent frequencies where $|W_S|=4$ form an affine four-plane
$J$ parallel to $P^\perp$ in the tangent character space.
At those frequencies the other combination
$h(y)+(-1)^c h(y+b)$ vanishes; hence
\[
W_{L1_B}(y)=W_L(y)/4 \qquad (y\in J).
\]
Here $W_L$ is the tangent transform after identifying $C$
with the six-space. It is eight times a nondegenerate
quadratic sign on that space. Thus the right-hand
side is twice a quadratic sign restricted to $J$.

Fourier inversion on $J$ gives, on each coset of $P$ in $C$,
the sum of the signs $L(x)$ of the $B$-points weighted by the
fixed character defining the shift of $J$. It is an integer.
For a quadratic of polar rank $r$ on a four-space, the
nonzero inverse Fourier coefficients of twice its sign have
magnitude $2\cdot 2^{-r/2}$. Rank four would give
half-integers, so the rank on $J$ is at most two.
It is also at least two: the radical of the restriction
of a nondegenerate six-dimensional alternating form to a
four-space has dimension at most two. Consequently the rank
on $J$ is exactly two. The signed coset masses are
$\pm1$ on an affine two-flat in $C/P$ and zero elsewhere.
In particular exactly that two-flat is the odd-multiplicity
projection of $B$ onto the quotient. The signed lifting
problem within the remaining geometry is still open.
