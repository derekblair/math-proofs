# Degree 9: six, four and three old vertices

Continue [DEGREE9-PARTIAL.md](DEGREE9-PARTIAL.md).
This closes $d=1,3,4$ at degree 9; together the two packets
leave only $d=2$ (five old vertices). A violation would have
at least 43 edges in the strong clique graph $H$.
The proof uses audited graph arguments and exact searches,
not end-to-end Lean. The pinned matching input is unchanged.

## Six old vertices

Write $m=|E(G[U])|$, old weight $t_x=d_x+r_x$ as in
DEGREE12, and $C=|E(H[I])|\le3$. The padded slack
sum is at most $14-m$. Use the four-old tree/bridge
and optional cyclic subdivision tests of the earlier
packets, including both geometric intersection upgrades
in DEGREE9-PARTIAL. The true $N$ intersection matrix can
also be propagated via anchors, using the safe $S$ size
upper bound. There are 675 surviving labeled rows out of
29,125,632. Exact joint relabeling of graph and weights
gives ten orbits (six_orbits_degree9.log). The masks in
this section encode *present* old edges.

For mask 615 ($K_4$ and two isolates), take the light
isolate; for 5872 ($K_4$ and a disjoint edge), take the
light endpoint; for 5873 use old 5, whose only neighbor
is outside the $K_4$. The corresponding four common
sets with the core old vertices each have size at least
three and all lie in that light old's exterior set of
size at most nine. An overlapping pair subdivides the
middle edge of a spanning $K_4$ path and the two ends
close via the light old and two distinct other middles.

Mask 623 has $K_4$, one pendant old, and one isolate.
If the isolate is light, use the same construction.
If the pendant is light it misses three core vertices;
its three common sets with them each have size at least
four in a universe of size at most eight. Use an overlap
to subdivide the first edge in a spanning $K_4$ path,
take the third nonneighbor as its far end, and close
through the pendant and distinct exterior middles.

Mask 4061 is $K_{3,3}$ with an extra edge $h_0h_1$
between two of its left vertices. Denote the third left
vertex by $h_2$ (padded $t=7$, slack four), and the right
ones by $L_1,L_2,L_3$. If actual $r_{h_2}\le3$, then
$|N_{h_2}|\ge3$ and either hub has at least one exterior
common neighbor with $h_2$. Otherwise the exact edge
count and $C\le3$ force every old G-edge into H,
including $h_0h_1$. The H-edge from $h_2$ to any of its
at least two exterior H-neighbors must be strongly
adjacent to $h_0h_1$; since $h_2$ sees neither hub, that
neighbor sees at least one. Name such a hub $h_0$.
Then the cyclic order $h_2,h_0,L_1,h_1,L_2,L_3$
makes a C8 by subdividing $h_2h_0$ and $L_2L_3$
(the latter has at least four choices).

Mask 16383 is $K_6$ minus one edge, with no slack.
Its 14 old edges force $C=3$ and every old G-edge
into H. The positive exterior component is a triangle
$J$. The old graph is Hamiltonian-connected (fix
endpoints in $K_6$ and order the four middle vertices
to avoid the single missing edge). Each edge of $J$
needs its two old contact sets to cover the old H-edges,
so their union has size at least four. If both sets
are nonempty, distinct cross-contacts and a spanning
old path give a C8 by using that edge of $J$ and two
contacts. Thus every edge of the triangle has exactly
one nonempty contact set at its endpoints, impossible.

## Four old vertices

Split positive components and the single case $C\ge13$
were excluded earlier (the latter's large port bound
is at most five contacts per old, giving at most
$21+4\cdot5<43$ H-edges if none is disjoint from the
component). There is also a smaller-index single positive component to
consider: a factor-critical $J$ of order five with $7\le C\le10$.
At $C=7,8,9$, the enhanced old-chart test already has zero
survivors at the actual slack cap $C-7-m$, across 1, 10 and
49 graph/slack pairs. At $C=10$, the component is $K_5$.
Apply the four-old contact and petal test below with five
component vertices instead of seven and the same required
stock $16-C-|A|$. Port conditions on nonexistent path lengths
are vacuous. This one $J$ has surviving four-mask placements,
but none passes the per-old petal stock test. This covers the
case where the matching-number bound is not tight.

For a seven-vertex $J$ with $7\le C\le12$, each old
has at least $16-C$ exterior H-neighbors because all
other old degrees together are at most 27. The one-old
port check of DEGREE10-PARTIAL therefore requires
$16-C-|A|$ petals at an old with ambient contact mask
$A$ in $J$. Enumerate factor-critical J graphs and
relabelings exactly. There are respectively
$1,4,18,41,68,82$ types at edge counts 7 through 12,
and $0,2,5,4,7,5$ survive this one-old port check.

Next choose the four complete contact masks at once,
up to permuting the four olds. Keep their actual G
edges into $J$ but omit any old-old edges and any extra
G edges inside $J$. This is a subgraph of the host.
Require the resulting graph $Y$ to be C8-free. Only
one J type has a surviving tuple, with $C=9$, and
there are 726 of its four-mask tuples.

For each such tuple and each old with required petal
stock, test additions to $Y$ of candidate peripheral
masks. A petal is incident to that old and the given
vertices of $J$. It must pass the usual port and
vertex-cover conditions, and $Y$ plus the petal must
be C8-free. Pairwise petals at that same old must
also keep C8 out when both are added to $Y$, even if
their masks agree (the petal vertices are physically
distinct). We do not require assignments to different
olds to be disjoint, or include extra G adjacencies.
At least one old cannot find the necessary number of
petals for every one of the 726 tuples. This excludes
the seven-vertex component.

## Three old vertices

Here $C\ge16$. Splits are covered in DEGREE9-PARTIAL.
With one positive component of order seven, the
seven-vertex port bound already gives at most
$21+3\cdot5<43$. A smaller single component cannot
reach 16 edges. Thus only a factor-critical order-nine
component remains. The degree-9 hereditary safe-bridge
scan (descent floors 9,12,16 at orders 7,8,9)
gives exactly nine order-nine candidates: six with 16
edges, two with 17, and one with 18. Every old has at
least $25-C$ exterior H-neighbors (the other two have
total degree at most 18). With contact mask $A$, require
at least $25-C-|A|$ petals using the same length 4, 5, 6
path checks inside the component. Every candidate
fails even the one-old port test.

## Replay and scope

C++17 with assertions: run six_degree9, then feed its
output to six_orbits_degree9.py. Run four_old_degree9
to check the order-seven single positive component.
Run six_degree9 with argument four-low and run
four_old_five_degree9 without arguments for the smaller
single component.
Run component_degree9 with argument 4 and feed the
output to nine_ports_degree9. The included logs show the
counts. No claim of full degree 9 or Lean verification.
