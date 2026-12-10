# Edge coverage by near-girth cycles in cubic graphs

## Statements

1. Suppose a nonempty finite simple cubic graph has girth g and every edge
   lies on a g-cycle. It contains a cycle of length 2g−2.
2. More generally let L≥5 be odd and G be a nonempty finite simple
   cubic graph of girth at least L−2.
   If every edge lies on an L-cycle, G contains a cycle of length
   L−1 or 2L−2.
3. In either setting, if the specified target length(s) are absent,
   let H be the union of the specified g- or L-cycles, and put
   r=floor(g/2) or floor(L/2) respectively. Every vertex of H is
   within distance r, on one of those cycles, of a vertex of degree
   two in H. If G has n vertices, at least n/(2^{r+2}−2) of its edges
   lie outside H. No other cycle lengths are asserted absent.

## Local intersection arguments

In a subcubic graph any vertex common to two cycles has a common
incident edge, by the degree bound. Distinct cycles' shared edges
form a vertex-disjoint union of paths. A girth cycle is isometric:
a shorter path between two vertices combined with the shorter
cycle arc gives two different paths whose union contains a cycle
shorter than girth. Likewise a geodesic of length strictly less
than half the girth is unique. If two girth cycles had separate
common path components, take adjacent u,u' in one and a vertex v
in another. At least one of u,u' is not antipodal to v on the
first cycle, so the corresponding shorter arc has length <g/2.
Both cycles have that same unique geodesic, linking components.
Thus their shared path is connected. If they use opposite choices
of continuations at both ends of an edge e, then their only shared
edge is e, and their other arcs give C_(2g−2).

For the near-girth case, let two L-cycles use opposite continuations
at both ends of a shared edge e. That edge is one entire common
path component. If it is the only one we are done. Let k≥2 be the
number of common paths, s the sum of their lengths. The first
cycle minus those paths has k exclusive paths, as does the second.
Each exclusive path of the second together with a shorter arc of
the first is a simple cycle, so the exclusive path length is at least
(L−2)−floor(L/2)=(L−3)/2. Write L=2m+1 with m≥2. Then
L−s≥k(m−1), and s≥k. Thus k≥3 would give 2m+1≥3m,
impossible for m≥2;
equivalently k m≤2m+1 yields k≤2 for every m≥2. Hence k=2,
and the same inequality with k=2 gives s≤3. The other shared
path has length t=s−1∈{1,2}.

Suppress degree-two vertices in the union, retaining path lengths
as edge weights on its four branch vertices. The two common edges
are a green matching of weights 1,t. Exclusive paths form a red
matching and a blue matching, each of total weight L−1−t. Both
differ from the green matching, because each original L-cycle is
connected. Red and blue either differ from each other (K4) or agree
(as pairs of distinct parallel edges).

* **K4 case.** Each triangle uses a green, a red and a blue edge.
  The two triangles containing the green edge of weight 1 have
  total length 2L−2t; the two containing the green edge of weight t
  have total length 2L−2. Each triangle has length at least L−2.
  Suppose none has length L−1. For a pair of total 2L−2 the only
  possibility is {L−2,L}; a pair of total 2L−4 must be
  {L−2,L−2}. Hence all four triangles have odd length.
  For t=1 each red weight pairs with both blue weights across the
  four triangles, and their sums must all be even. Both red weights
  then have the same parity, impossible since their sum L−2 is odd.
  For t=2, either given red weight pairs once with each blue weight.
  Its red-plus-blue sums have opposite parity (the green weights
  differ in parity), forcing the blue weights to have opposite
  parity, impossible since their sum L−3 is even.
* **Parallel case.** The two parallel pairs yield cycles with total
  length 2(L−s). Each has length at least L−2, so s=2 and both
  lengths are L−2. Let r1,r2 be the red weights in the two pairs,
  and b1,b2 the blue weights. From r1+r2=r1+b1=r2+b2=L−2
  we get b1=r2 and b2=r1. Combining both green edges with opposite
  red/blue pair choices gives cycles of lengths 2+2r1,2+2r2.
  Both are even and at least L−2 (odd), and sum to 2L. One has
  the required length L−1.

Suppressing degree-two vertices is only notation: every asserted
weighted cycle lifts to a literal simple cycle, since the underlying
path interiors are disjoint. Therefore an edge with opposite ends
in two local continuation patterns forces a target in either setting.

## Global counting

A *turn* at v is an unordered pair of incident edges used together
by at least one of the specified cycles. Call one end (v,e) of e
unforced when both continuations of e at v appear in turns.
For a given e=uv, if both ends are unforced then the set of
observed continuation pairs has both coordinate projections
surjective in {0,1}². It contains two opposite pairs: a subset
with no opposite pair has at most two elements and, when it has
two, is constant in one coordinate. Apply the local result.
Thus if the targets are absent, each edge has at most one unforced end.

Each vertex of H has degree two or three there. Degree two gives
one turn and no unforced end; degree three requires at least two
turns to cover the three edges. Exactly two turns give exactly one
unforced end (on the common edge), and every selected cycle
through v uses it. Three turns give three unforced ends, and
a selected cycle through v uses two of them. Thus a selected cycle
all of whose vertices have degree three in H contributes at least
one unforced end at every vertex but at most one per edge. Equality
holds, every vertex has exactly two turns, and every edge has an
unforced end. Orient each such edge away from its unforced end.
At each vertex of this cycle precisely one incident edge of H is
outgoing, so the cycle is directed.

A degree-three vertex of H with three turns cannot lie on an
all-degree-three selected cycle. One with two turns lies on two
distinct selected cycles (witnessing its two turns), at most one
of which can be all-degree-three: such directed cycles would both
follow the unique outgoing successor at every common vertex,
including the initial one. Therefore every vertex in H lies on a
selected cycle with a degree-two vertex in H. This immediately
proves the coverage assertions.

For the count, let M be the edges outside H, D the degree-two
vertices of H, and Z the vertices outside H. Counting omitted
incidences yields |D|+3|Z|=2|M|. Every radius-r ball in H centered at a degree-two vertex of a graph of
maximum degree three has size at most B=2^{r+1}−1. The local result
covers V(H) by those balls around D, so n≤B|D|+|Z|≤2B|M|.

## Erdős–Gyárfás scope

In an unrestricted smallest counterexample that is cubic, if
the girth is 2^j+1 then use g=2^j+1; if it is 2^j−1 with j≥2
use L=2^j+1. (The intermediate 2^j is already forbidden.)
The missing edges counted above cannot use the lowest possible
contraction-witness length 2^j+1. For any nontriangle such edge,
contracting it yields a smaller simple minimum-degree-three graph,
so it must instead lie on a cycle of length 2^h+1 with h≥j+1
(the lift of the smaller graph's cycle). For j≥3 all missing
edges are nontriangle because the relevant girths are at least 7.
For g=3 with L=g the missing edges are nontriangle by definition.
For g=3 and L=5, this only applies to missing edges not in triangles.
No implication for graphs minimal *only within the cubic class*
follows from edge contraction, since that operation leaves the
cubic class.

## Literature and checks

Potočnik and Vidali, *Girth-regular graphs*, arXiv:1802.01881v2,
study girth-cycle incidence signatures, which is closely related;
their small-girth classification implies some of the named examples.
Jajcay et al., *Edge-girth-regular graphs* (2018), study constant
edge coverage and classify extremal parameter sets. Recent
*Exhaustive generation of edge-girth-regular graphs*, arXiv:2401.08271,
enumerates those equal-incidence classes. Searches for the exact
2g−2 implication, girth-cycle overlap, cycle extendability, and
dyadic girth restrictions did not find the coverage theorem or
near-girth extension in these sources; no priority guarantee.
Ducoffe–Dumitru arXiv:2609.28594 Lemma 2.1 supplies the individual
nontriangle-edge contraction witness.

Run python GIRTH-UNFORCED-REPLAY.py. It checks the exact girth case
on named examples and all labeled cubic graphs of orders 4,6,8,
including direct cycle and incidence checks. A separate weighted
four-branch replay checks the extra near-girth local reduction.

The near-girth local hypothesis is sharp for the two-witness argument.
For every L=2m+1≥7 take a subdivided K4 whose green matching has
weights 1,1, red weights m−2,m+1, and blue weights m−1,m. Its two
red-green and blue-green L-cycles use opposite continuations at
both ends of either green edge. The rewritten cycle spectrum is
exactly {L−3,L−2,L,L+1,2L−4}: the first four are the triangle
lengths and the three quadrilaterals have lengths L,L,2L−4.
Thus girth L−3 can avoid both target lengths locally. This is a
subcubic overlap core, not a cubic counterexample to the global
coverage theorem under a weaker hypothesis.
