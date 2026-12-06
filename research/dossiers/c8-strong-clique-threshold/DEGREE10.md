# Sharp C8-free strong-clique bound at degree 10

For every finite simple C8-free graph of maximum degree at most
$\Delta\ge10$, the strong-clique number is at most $7\Delta-21$.
Hairy $K_7$ attains it. For $\Delta\ge11$, every equality edge set
is hairy $K_7$ on its endpoints. The ambient graph can have extra
edges. This is a paper proof with exact finite checks and independent
review, not end-to-end Lean. The original conjecture and pinned
matching dependency are identified in [C8-THRESHOLD.md](C8-THRESHOLD.md).
The repaired range 7–9 and uniqueness at 10 are not claimed.

Use [DEGREE11.md](DEGREE11.md) for $\Delta\ge11$ and
[DEGREE10-PARTIAL.md](DEGREE10-PARTIAL.md) for $d=0,1,3,4$
at 10. The notation is unchanged: $H$ is the strong clique edge
set, $U$ the maximal-size Tutte–Berge minimizer, $d=7-|U|$,
$I=V(H)-U$, and $C=|E(H[I])|$. Components of $H[I]$ are odd
and factor-critical. Below we close $d=2,5,6,7$.

## Five old vertices

At $\Delta=10$, a violation has at least 50 H-edges, so the
small-cover count gives $C\ge m$ and $\sum r_x\le C-m$,
where $m=|E(G[U])|$, $t_x=d_x+r_x$, and $d_x$ is old-chart
degree. Use $C\le10$. Run the same sufficient tree and cycle
checks as in DEGREE12. For $m\le5$ the replay pads up to the
budget for each actual $C$; for $m=6,7$ it uses $C=10$.
For each weak padded vector the argument below uses only
lower bounds on exterior degrees and common neighbors, and
zero-slack conclusions where the padded coordinate is zero.

### Dense old charts

When $m\ge8$, the index budget forces $J=H[I]$'s only
positive component to be $K_5$ minus at most two edges.
Every two distinct vertices in that graph are joined by
a length-three simple path: of the six ordered middle-vertex
pairs for fixed endpoints in $K_5$, each missing edge can
destroy at most two. The same statement holds in the old
chart. The vertex-cover number of $J$ is at least three.

An external vertex is rich if it has at least two G-neighbors
in $J$. At every old $u$, $|N_u|\ge4$ (old degree at most four,
$r_u\le10-m\le2$). If $u$ is poor, it has at least three
H-neighbors outside $J$, each rich: a disjoint H-edge must
have its two contact masks collectively cover all edges
of $J$, and $u$ supplies at most one contact. With two or
more rich olds, take two as endpoints of a length-three old
path. Otherwise at least four olds are poor, with a poor-poor
old edge (there are at most two missing old edges). Choose
distinct rich exterior H-neighbors at its ends and use them
as endpoints of an external length-three path. Either way
choose distinct contacts of those rich ends in $J$ and join
them by a length-three path in $J$. The two contact edges
complete a C8.

At $m=7$, all 1,050 weak labeled rows have old chart
$K_2\vee I_3$ or $K_4$ with a pendant vertex. Again there is
one factor-critical positive $J$ on five vertices, now with
at least seven edges. The tiny path census verifies that
every two distinct J-vertices are joined by a length-three
or length-four simple path, and, if any pair lacks length
three, there is at most one pair lacking length four. In
particular such a latter pair admits length three. Also
$\alpha(J)\le2$ and a poor old has at least two rich
H-neighbors outside $J$ (now $|N_u|\ge3$).

If there is a poor-poor old edge, choose distinct rich
external H-neighbors at its two endpoints. They give an
external length-three path. When J length-three paths
are universal, this suffices. Otherwise, if two distinct
such neighbors of any one poor old have contacts admitting
a length-four path in $J$, close a C8 via their length-two
path through the poor old. If not, the two masks of any
such pair must both equal the sole exceptional J endpoint
pair lacking length four: each mask has at least two elements,
and every distinct cross-pair must be that same exception.
This applies to all rich external H-neighbors of each poor
old. Use the rich endpoints of the external length-three
path and the exceptional pair's length-three path in $J$.

If there is a poor-rich old edge in a triangle, append a
rich exterior H-neighbor of the poor old. The rich endpoints
have external paths of lengths two and three (directly
through the poor old, or continuing round the triangle
through its third vertex). Choose distinct J contacts and
use whichever complementary J length four or three exists.
In $K_2\vee I_3$ every old edge is in a triangle, so if
there is neither a poor-poor edge nor a mixed edge of
that kind, all olds are rich. In $K_4$ with a pendant
vertex, the same assumptions force the whole $K_4$ rich.
Two leaves of the first graph, or two vertices of the
$K_4$ in the second, have old paths of both lengths two
and three. Close by the complementary J path as above.

### Six old edges

At $m=6$, all 350 weak padded rows are $K_4$ and an
isolated old $q$. The padded vector has sum $t=16$,
with four core weights at least three and $t_q\le4$.
For each core $a$ let $A_a=S_a\cap S_q$. Then
$|A_a|\ge8-\max(t_a,t_q)$. The lower bounds sum to at least 16:
if $t_q\le3$ the sum is $16+t_q$, and if $t_q=4$ every core
weight is three. Some two sets intersect on the common
universe $S_q$ of size at most 10. Subdivide a spanning
$K_4$ path's middle edge with that intersection, and close
the ends through $q$ and two distinct other middles.

For distinct choice, if every core weight is at most six,
all end-set bounds are at least two and at most one is two
(there are only four slack units). One selected end hence
has at least three choices. If a core has weight seven,
the other three have weight three and $t_q=0$. Reserve
one element of the high end's set. Among the three light
sets, each of size at least five, two share an element
different from the reserved one. Put these at the middle
edge, and choose the other light end's middle distinctly.
This constructs a C8 in either case.

### At most five old edges

The only nonempty weak strata of the actual-$C$ replay are
$(m,C,\#)=(2,9,60),(2,10,300),(3,10,340),(4,10,260),(5,10,60)$.
In each the positive component $J$ is $K_5$ with at most one
edge missing, which is Hamiltonian-connected, and has
vertex-cover number at least three. Any old with $t\le7$
must be rich: otherwise it has two distinct peripheral
rich H-neighbors and their length-two path through it
closes with a J Hamiltonian path (two spokes and length four).
Because $\sum t\le m+C\le15$, there is at most one poor old.

A length-two old path with rich endpoints already closes
the same way. If it is absent, every old has at most one
rich old neighbor. For $m\ge4$ this is impossible: at most
two edges among the rich olds and at most one from the
single possible poor old gives at most three. For $m=3$ a
poor old has at most one old neighbor. If it has one,
its weight is at most $1+(C-3)\le8$, so at least one of its
two exterior H-neighbors is peripheral and rich. That
peripheral vertex and the rich old neighbor give the
path of length two. If the poor old is isolated or absent,
the three old edges among rich vertices supply a length-two path.

For $m=2$ a poor old has $t\ge8$, so at least three other
olds have $t\le2$. Two of these are nonadjacent and rich.
Their at least six common exterior neighbors include one
outside $J$, giving the required length-two path. If all
olds are rich the only chart without a length-two path
is two disjoint edges $ab,cd$ and an isolate. Call weight
at most two low. Two nonadjacent low olds again give an
outside common neighbor. There is a low old since
$\sum t\le12$. If there is only one it is the isolate of
weight zero, the others having weight three. Each isolate
and other old pair has at least five common exterior
neighbors. Unless one is outside $J$, all these olds see
all of $J$. If there are two low adjacent olds $a,b$, at
least one of $c,d$, say $c$, has weight three (the other
three weights sum to at most ten). The same test of $a,c$
and $b,c$ shows that either there is a common peripheral
neighbor or $a,b,c$ see all of $J$. Three or more low olds
would already give a nonadjacent low pair. The final case
thus has $a,b,c$ seeing all of $J$ and $d$ rich. Choose a
contact $j_d$ of $d$, a distinct $j_a$ adjacent to it in $J$,
and distinct remaining adjacent contacts $j_b,j_c$.
The choices exist since at most one J-edge is missing.
The cycle $a,b,j_b,j_c,c,d,j_d,j_a,a$ closes.

## Larger positive components

For $d=5,6,7$ a violation at 10 needs $C\ge30,40,50$,
respectively. The component caps from DEGREE11 exclude
all split-positive-index distributions *except* $3+2$ at
$d=5$ and $3+3$ at $d=6$. The first forces a seven-vertex
component with at least 20 edges; the second forces at
least 19 edges in each seven-vertex component. The dense
seven-vertex port test from DEGREE12 forbids every H-edge
disjoint from such a component, including an edge of the
other positive component. Both split cases are impossible.

The remaining single positive components have order
$11,13,15$ respectively. They are K6-free, because the
universal K6 bound in DEGREE10-PARTIAL excludes any H
containing K6. On any induced vertex restriction of the
component we may require that every two disjoint H-edges
have at least one *individually safe* bridge: an edge
already present or one whose addition by itself would
not produce C8. A G-bridge between endpoints is such
an edge since the host is C8-free; testing this condition
does not require a simultaneous G-completion.

Every induced graph of order $n\ge8$ in this restriction
has a minimum-degree vertex of degree at most
$\lfloor(n-1)/2\rfloor$ by the Dirac/Bondy argument in
DEGREE12. Delete low-degree vertices down to order seven.
Then reverse this process, adding all possible neighborhoods
of those sizes to every surviving graph. From order
15 with 50 edges we must meet thresholds
$10,13,17,21,26,31,37,43,50$ at orders 7 through 15.
The replay already gives zero at order 13 (one survivor
at order 12 and no extension to threshold 37), excluding
both the order-15 target and the stronger order-13 target
of 40. For order 11 it suffices to use the relaxed
thresholds $13,16,20,24,29$ at orders 7 through 11;
the tighter requirement is 30. Again there are zero at
order 11. At fixed order, equal keys in the replay
represent the same full adjacency word under actual
vertex permutations, so no graphs are merged except
up to isomorphism. Neither run requires factor-criticality
to cut its generated graphs.

## Equality at 11

The cases for $\Delta\ge12$ were already settled in
DEGREE11. First, if an equality edge set at 11 contains
a $K_6$, the K6 argument in DEGREE10-PARTIAL is strict
unless the unique rich outside center sees all six
vertices. Equality then forces all six clique vertices
to have full degree in H, so their six G-edges to the
center lie in H as well. There is a $K_7$ in H. No H-edge
can be disjoint from it because each outside vertex can
see at most one clique vertex. Equality forces all seven
degree budgets to be full, and no shared exterior
neighbor is possible. This is hairy K7.

Assume now that H is K6-free at equality for $\Delta=11$.
The component
bounds for $d\ge5$ are strict. For $d=4$ the required
$C\ge23$ is stronger than at degree 10; for $d=3$ the
required $C\ge12$ and the per-old exterior stock bound
are also stronger than the cases used in DEGREE10-PARTIAL.
For $d=1,2$ the equality slack budgets at 11 are no larger
than the violation budgets at 10, while all common-neighbor
and degree bounds improve. The constructions still apply:
in the six-old exception the two equal-degree groups now
have outside sizes eight and eleven, and in the five-old
six-edge exception the summed common-set lower bounds
still exceed the isolate's enlarged outside set of at most 11.

For $d=0$, test the real equality budget $\sum e_x\le m$
at degree 11 on nonempty complements. The 18,063,162
weighted rows leave only complement 32703 with
$e=(0,7,7,0,0,0,0)$. Here the same repaired old cycle as
mask 32703 in DEGREE10-PARTIAL works: the core and light
isolate have zero slack, each heavy has at least three
outside H-neighbors, and the light partner intersections
are even larger. Thus a nonempty complement is impossible
and the baseline equality analysis gives hairy K7.

## Replay

Compile C++17 without disabling assertions. Run
small_cover.cpp with argument strata, five_paths.cpp with
no arguments, large_components.cpp with no arguments and
with argument eleven, and weight_cover.cpp with arguments
11 equality. Check the included logs. This supplements,
rather than replaces, the earlier exact replays. The graph
definitions, reductions, and complete proof have not been
kernel-checked end-to-end in Lean.
