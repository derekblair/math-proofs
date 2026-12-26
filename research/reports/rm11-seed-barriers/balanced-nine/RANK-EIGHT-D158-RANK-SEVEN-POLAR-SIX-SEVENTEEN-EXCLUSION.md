# The polar-rank-six branch has at most fifteen singletons

This closes seventeen singletons in the seven-dimensional
minimum-span, restricted-polar-rank-six branch of the 33-site,
minimum-cut-twelve, weight-136, rank-eight, half-distance-158
reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
It is a paper reduction with two exact finite replays, not
a Lean verification or a solution of the full problem.

The [low-weight exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-SEVENTEEN-OUTSIDE-LOW-WEIGHT.md)
and the [six-cell exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-SEVENTEEN-SIX-CELL-EXCLUSION.md)
leave the case of eight unit exterior cells. Write
$H=4(X+\delta_0)+L$, with $L$ supported on an affine six-plane $C$,
and $S=(X+\delta_0)|_{\overline C}$. In the eight-cell case
the energy budget saturates:
$64+8\cdot16+8\cdot8=256$. The origin is a singleton
with sign minus one, leaving eight other outside singletons
and eight inside. For comparison, an empty or doubleton origin
inside $C$ would require at least $64+17\cdot8+8\cdot8>256$.
Such an origin outside $C$ contributes one of the eight unit
cells itself, but would require at least
$64+17\cdot8+7\cdot8+16>256$.
A positive origin singleton cannot attain equality inside
and is not a unit cell outside.

Let $A$ be the eight nonorigin outside singletons, and $D$
the $d$ outside doubletons. The tangent transform of $S$
lies in $\{0,\pm4\}$. Its divisibility by four forces
$\bigoplus A=0$ and an even negative-sign count. The affine
evaluation code of $A$ is contained in the even-weight code
of length eight. If the affine rank were six, the codes would
coincide, allowing the signs to be aligned at a frequency,
which would give magnitude eight. The affine rank is therefore
three, four, or five. Enumerating after fixing an affine basis
leaves one affine orbit at each rank. With $C$ through the origin,
a linear shear lets us use these affine representatives on the
opposite sheet. Otherwise the opposite sheet contains the origin,
which must stay fixed and be disjoint from $A$. Moving all
permissible anchors to zero and testing actual linear isomorphisms
gives five pointed orbits (sizes 32, 24, 7, 4, 24 on the
91 distinct shifted representatives).

## Paired digits and moments

In $4v=172+16n_0-3g_0$ we have $n_0=1$; among
restricted weights 56, 64 and 72 only 56 permits
nonnegative $v$. Thus the radical digit is zero and the tangent
quadratic $q$ is nondegenerate with $W(q)=8$, where
$W(f)=\sum_y(-1)^{f(y)}$. The number of value-one entries is
$v=5$. Here $W$ without an argument function, on a spatial
set, denotes its ordinary unnormalized Walsh transform.

At the nonzero radical direction the unsigned spectrum is
$17-4d$ when $C$ contains zero and $-15+4d$ otherwise.
The digit-zero palette $\{-7,1,9\}$ therefore gives
$d\in\{2,4,6\}$, and the radical partner of zero contributes
one precisely when $d=4$. Let $T=W_A+2W_D$.
At nonzero tangent frequencies $T$ is a half-difference
when $C$ contains zero and $T+1$ is a mean otherwise.
Both cases allow $T\in\{0,\pm4,\pm8\}$ on $q=0$ and
$T\in\{0,\pm4\}$ on $q=1$. On $q=0$, $|T|=4$
forces exactly one value-one entry, and $|T|=8$ forces none.
The case $T=0$ can contribute zero or two.

Put $p(y)=(8-W_A(y))/4\bmod2$, $m=\bigoplus D$, and
$G(y)=p(y)+m\cdot y+(d+4)/2\bmod2$. Thus $G$ detects
$T=4\pmod8$. Including the zero tangent frequency,
the count with $G=1$ and $q=0$ is
$N=(72-W(G)-W(q+G))/4$.
For $d=4$, $G(0)=0$ and the actual radical partner contributes
one, so $N\le4$. For $d=2,6$, $G(0)=1$ and the actual
partner is not one, so $N\le6$.

## Four doubletons are impossible

On the three affine shapes the polar ranks of $p$ are
respectively zero, two and four, by evaluating $p$ at basis
vectors and their pairwise sums. Write $r=\operatorname{rank}p$.
The polar rank of $q+G$ is at least $6-r$.
When $r=2,4$ the sum $W(G)+W(q+G)$ is therefore at most
$32+16=48$, contrary to the required 56.
For rank zero, $A$ is an affine three-cube and $p=0$.
The only way to reach 56 is $G=0$, making $D$ an affine
two-plane by its vanishing XOR. The annihilators of the two
direction spaces have dimensions three and four. On their
intersection, the two magnitude-eight contributions must
oppose at every nonzero frequency. Their relative sign is a
character, so the intersection is a line. On the four-dimensional
annihilator of $D$ outside that line, $|T|=8$ forces $q=0$.
Because a quadratic on a four-space has even weight and
$q(0)=0$, it also vanishes at the remaining point on the line.
This is a four-dimensional totally singular subspace for a
nondegenerate six-dimensional polar form, impossible.

## Two or six doubletons are impossible

For rank zero, $G=1+m\cdot y$, so $W(G)\le0$ and
$W(q+G)\le8$. For ranks two and four, the required sum
of at least 48 attains both separate upper bounds. This fixes
the allowed $m$ by $W(G)=32$ or $16$ respectively, and
forces $N=6$. Each of the five nonzero tangent frequency
pairs with $G=1,q=0$ contributes one; the budget is full.

The replay enumerates the two remaining doubleton counts for
all eight placements. The primary checker derives the final
site from the required XOR and enumerates the tangent quadratic
using the necessary maximum for $W(q+G)$ on the complementary
polar rank. The reference checker instead enumerates the
ordered increasing choices of sites, builds the full binary
kernel of quadratic polynomials vanishing where $|T|=8$,
and tests every member of that kernel for weight 28 and the
required five ones. They agree: **9,904,316** doubleton sets
meet the XOR test, **302,682** meet the unsigned numerical
palette, and none has a compatible tangent quadratic.
No interior reconstruction or signing assumption is used by
either checker.

The [replay source](w136-rank7-r6-seventeen-eight-cells-1156.tar.gz.b64)
and [fresh terminal](w136-rank7-r6-seventeen-eight-cells-1156-terminal.log)
are included. Decode the archive with base64, unpack it, then run
`bash rank7-r6-s17-eight-replay.sh` with Python 3 and a C++20 compiler.
Since singleton counts are odd, the new upper bound in this
branch is fifteen. Smaller counts, polar rank four, and full
minimum span eight are not excluded here.
