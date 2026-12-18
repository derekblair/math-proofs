# A finite orbit bank for the last two restricted polar rank two cases

This concerns the 33-site, minimum-cut-twelve, weight-136,
rank-eight, half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
Assume the minimum directions span dimension seven and the restricted
polar rank is two. Only singleton counts 19 and 21 remain. This
reduces their unsigned geometry for both quadratic weights 32 and 64.
It does not assert a completion or a Lean proof.

## The singleton locations span seven dimensions

Write $A,D$ for the singletons and doubletons, $s=|A|$ and
$d=(33-s)/2$. At nonzero $y$, the unsigned palette for the
total $W_A(y)+2W_D(y)$ is $\{-7,1,9\}$ when $q(y)=0$ and
$\{-3,5\}$ when $q(y)=1$.

On the annihilator of the singleton span, $W_A=s$ and hence
$W_D\le(9-s)/2$ regardless of $q$. Rank at most five gives
at least three nonzero annihilator directions, so the sum
of the doubleton transform there including zero is at most
$d+3(9-s)/2<0$. Orthogonality makes this sum nonnegative.

At rank six let $b$ be the sole nonzero annihilator direction.
Since the polar image is in the singleton span, $q(y+b)=q(y)+q(b)$.
If $q(b)=0$, the palette at $b$ forces six outer doubletons
for either of these singleton counts. Paired lifts give an outer
Walsh magnitude at most four at every nonzero frequency,
which forces full affine rank six, impossible on six points.

If $q(b)=1$ and $s=21$, the palette demands $W_D(b)\le-8$,
impossible on six points. If $s=19$, equality $W_D(b)=-7$ is
forced, so all seven doubletons are outer. In each paired lift the
palettes are now different; their absolute difference is at most
12. The outer Walsh magnitudes are at most three away from zero.
This forces the seven points to have affine rank six. Evaluation
of affine functions is then onto the seven-bit cube, so a weight-one
evaluation gives a nonzero character of magnitude five, a contradiction.

## At most one collision

The exterior condition gives signed singleton values as the sum of
three integer-valued vectors. Their supports are an exterior Boolean
Walsh support $H$ with integer energy 16, an affine plane $C$ of
size four, and the origin. All final singleton values are $-1,0,1$.
To have at least 19 singletons, $H$ must contain 16 unit-magnitude
cells: one magnitude of at least two would leave at most 13 cells
at total energy 16, and four plane cells plus the origin cannot raise
that to 19. Reducing the sum modulo two therefore yields
$A=H\mathbin{\triangle}C\mathbin{\triangle}\{0\}$.
The singleton count is 21 if all three supports are disjoint,
and 19 if there is exactly one multiply occupied location. A
double or a triple overlap each reduces the parity support by two.
This argument deliberately does not require that every unsigned
candidate has consistent exterior signs.

The exact exterior cubic representative intake gives five distinct
initial maximal supports. Their 360 distinct translations have 15
representatives under actual linear set isomorphisms. Of these 360,
315 avoid the origin and fall into ten linear orbits. For each
representative, enumerate every affine two-plane. Under the checked
stabilizer permutations of $H$, the 557,594 nineteen-site
plane placements collapse to 659 representatives, and the 479,578
twenty-one-site placements collapse to 640. Counts are in the chosen
anchor coordinates, before the full singleton rank and scalar filters.
There is no histogram-based identification. The breadth-first search
moves a plane only by an explicitly checked linear bijection preserving
$H$ and the origin.

Reproduce with the [source archive](w136-rank7-r2-maximal-support-1059.tar.gz.b64),
the [public cubic data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat),
and the [orbit terminal](w136-rank7-r2-maximal-support-1059-terminal.log).
The remaining test is to combine these orbits with the quadratic
choices and rule out the doubleton palettes, or find an actual lift.
