# Degree-deficit and flip methods for tight Erdős #151 residuals

This supplies three sufficient ambient-free residual tests and two
order-64 consequences. It does not settle order 64.

Let G be K4-free with Δ(G)≤12. Let F≤G have every nonisolated
(vertex called *active*) of degree at least 8 and all F-edges
in G-triangles. For the core application, F is the minimal
triangle-Ramsey core. A set is ambient-free if it contains
neither a G-triangle nor both endpoints of an ambient lone edge
(edge of G lying in no triangle).

## Common counting and recoloring

Let Q=G[R] with |R|=r. If there is no ambient-free h-set in R,
Δ(Q)≤h−1 because each open neighborhood is ambient-free.
If Q admits a red/blue edge-coloring with no monochromatic triangle,
augment both colors by the ambient lone edges in Q. Both resulting
graphs are triangle-free and have independence<h. Put e=|E(Q)|,
m=number of ambient lone edges in Q, and t=e−m. Their edge counts
sum to e+m. The sum of their degree sums is
Σ(d_Q(v)+ℓ_R(v))=2(e+m), where ℓ_R is ambient lone degree inside R.
At any active v, ℓ_R(v)≤12−d_F(v). Thus if e(3,h,r)≥B, each
augmented color has ≥B edges, and
  4B ≤ 2(e+m) ≤ 2r(h−1)−Σ_active (d_F(v)−(13−h)).
Further deficits may be charged if d_Q<h−1, the ambient degree is
below 12, or some ambient lone neighbors lie outside R.

A nonlone edge is flippable in a valid coloring unless it is the
unique minority edge of some triangle; each triangle witnesses at
most one unflippable edge. Choose a good coloring with the smallest
number of blue nonlone edges. All flippable nonlone edges are red.
Among these form a conflict graph, adjacent when two edges occur
in one triangle. This graph is triangle-free: three pairwise
intersecting distinct edges in Q are either three edges of a
triangle (not all red in a good coloring), or a star with three
pairwise adjacent leaves (which would form K4). Mutually
non-conflicting flippable reds may all flip simultaneously,
because no triangle sees more than one changed edge. The allowed
interval of the blue nonlone count is [B−m, e−B], of width
e+m−2B. Thus any independent set of flippable red edges of size
bigger than this width proves that a claimed bad residual is
impossible.

## R33: 12 active vertices suffice for nine

First, a Q which admits no good 2-edge-coloring cannot be bad.
Indeed then Δ(Q)≤8; take its own minimal uncolorable core F'.
It has active degree at least eight, 21 or more active vertices
by Bikov–Nenov. At any active vertex keep three independent
nonlone F'-neighbors, which exist by R(3,3)=6. Deletion including
the anchor costs at most six, leaving ≥27 vertices including an
F'-active vertex. Apply the corrected n53 27-active lemma with
ambient Q (maximum degree at most eight), choosing any 27
including an active vertex. Glue the anchor. A free set relative
to Q is ambient-free in G (an ambient lone edge remains lone
in Q). No locally-Wagner classification is required.

Suppose Q is colorable and bad. Set B=118 (Table 14 in
Goedgebeur–Radziszowski). Since e≤132 and e+m≥236, m≥104.
It suffices to consider exactly 12 active marked vertices:
if more, mark any 12 and use the inactive capacity bound for
all other vertices. This relaxing operation is legitimate even
if the marked set was selected from a larger core. Ambient
lone degree within R is ≤4 at each marked vertex and ≤8 at
the other 21. Thus 2m≤216, m≤108. Put d=108−m; the total
lone-degree deficit relative to those caps is 2d≤8.

Let T be the graph of all Q-edges lying in a Q-triangle.
At a marked vertex of deficit δ its T-degree is at most
min(8,4+δ). At an unmarked vertex it is at most min(8,δ).
Every triangle-containing link is triangle-free. Mantel bounds
the link edge count by floor(deg_T²/4). For a marked vertex this
is ≤4+3δ (check δ=0,1,2,3; for δ≥4 the cap is 16);
for an unmarked one it is ≤3δ (deg_T≤min(δ,8)).
Triple counting gives 3·#triangles≤48+6d.
For m=104,105,106 the bounds are respectively 24,22,20 triangles.
- m=104: e=132; t=28, at least four flippable edges and width zero.
- m=105: e=131 or 132. At least four flippable; two non-conflicting
  edges exist by triangle-freeness of the conflict graph. Width ≤1.
- m=106: e=130,131,132. If e=132, t=26, at least six flippable
  give independent three by R(3,3)=6, larger than width two.
  If e=131, at least five flippable give independent two
  greater than width one. If e=130, width zero and at least one
  flippable suffices. These contradictions handle all three m.

For m=107,108 the total deficit is at most two, so T is
4-colorable. To see this, suppose T contained a 5-critical
subgraph K (take an inclusion-minimal non-4-colorable subgraph).
The Nenov/Jensen–Royle result gives |V(K)|≥11. Every degree in K
is ≥4. At most two vertices have degree>4, since each such
vertex needs at least one unit of positive deficit, and their
total degree is at most 4·2+2=10. Therefore the degree-four
vertices number ≥9. By Gallai's critical-graph theorem they
induce a forest of blocks, each a clique or an odd cycle;
K4-freeness restricts cliques to at most 3. Each block contributes
at most 1.5 times its number of vertices minus one to the edge
count (i.e. e(B)≤1.5(|V(B)|−1)), so their union has at most
1.5(|V_low|−1) edges. Thus degree summation on V_low forces
at least |V_low|+3≥12 edges to the high vertices, which had
total degree ≤10. Contradiction.

Given a proper 4-coloring of T, partition its edges three
ways according to the matching of their endpoint colors in
the three perfect matchings of the four color symbols. Each
triangle of Q has three distinct labels and uses exactly one
edge in each matching group. Taking one entire matching group
blue and all other Q-edges red is therefore a good edge-coloring.
The smallest group gives an augmented color with at most
m+floor((e−m)/3)≤116 edges for m=107,108, below 118. This
finishes the R33 lemma.

## R48: 12 active vertices suffice for eleven

In a noncolorable Q the pinned Palomar degree≤10 three-anchor
routine deletes at most 19, leaving ≥28, so gives relative-Q
free11 and hence ambient-free11. The routines' H≥11 assumption
is used in the separate colorable branch, not in this one.

In a colorable bad Q, h=11, r=48, each augmented count is
≥222 (Table 7). Thus e≤240, m≥204, but active weights yield
Σ_active(d_F−2)≤72. With at least 12 active, the only possibility
is exactly 12 each of F-degree eight, with all capacities tight:
Q regular 10, each active ℓ_R=4, each inactive ℓ_R=10,
and e=240,m=204. All nonlone edges are on the 12 actives,
forming a 6-regular K4-free graph P of 36 edges. Mantel bounds
each link of P by 9 edges, hence at most 36 triangles. Equality
implies every link is K3,3 (Mantel equality), which forces
each P-component to be K3,3,3: at v call the parts of its link
A,B; for a∈A, its neighbors are B and v and two more x,y,
with x,y on the same side as v in a's link, so joined to all B.
They are disjoint from A because A is independent, and from B by
construction. At any b∈B its six neighbors are A and {v,x,y},
and by the same link argument all A join x,y. These nine
vertices give K3,3,3 and all six neighbors of each vertex there.
The total active order 12 cannot be tiled by 9-vertex components.
So fewer than 36 triangles, and some nonlone edge is flippable.
Both augmented graphs had exactly222 (sum444), so flipping makes
one have221, impossible. This proves the lemma.

## R56 and full exclusion of F-codegree 5 at n=64

Noncolorable Q is covered by the pinned Palomar Δ≤11 four-anchor
routine, deleting ≤26 and leaving at least28 for a free12.
In the colorable bad case, B=283 (Table 8); the weighted bound
is Σ_active(d_F−1)≤100, so ≥15 active suffice.

For n=64 the strict bound gives more along an F-edge bv of
F-codegree five. Its five F-common neighbors X form an
ambient-independent retention for one anchor b. If b has degree
≤11, deletion ≤7 gives the already established R57 active lemma.
Otherwise deletion costs exactly eight, leaving 56 vertices.
Since F has support at least 21, R includes at least 13 actives
and all five X. Each x∈X loses b and at least two common
neighbors of bx (which cannot be kept since X independent).
Thus d_Q(x)≤9. In the combined degree sum, the generic cap is
22, lowered by ≥7 on every active (d_Q≤11, ℓ_R≤4), and lowered
by at least another two on the five distinguished x. Hence
2(e+m)≤56·22−13·7−5·2=1131, contradicting ≥4·283=1132.
Larger F-codegree already gives an independent six-neighborhood
and D≤7. Therefore any order-64 counterexample's core uses
only codegrees 2,3,4; earlier work shows all three must occur.

## Order-64 mixed core support ≤42

Suppose a candidate F has precisely mixed allowed codegrees
2,3,4 (all other edge-codegree regimes are already covered).
Every F-link has marks low/mid/high according to degree 2,3,4.
At a high mark v in the link of b, its four F-link neighbors
form an independent scope J in the ambient graph G as the
common F-neighbors of bv. Use the earlier star (b plus three
leaves in J, retain the fourth) with leaf scores d+r at least
4,5,6 according as its F-codegree mark is low/mid/high
(ambient codegree can only improve the score lower bound).
Deletion costs ≤45 minus the leaf score sum. If no such
star deletes at most 31, then every high mark v has zero high
neighbors (6+4+4≥14 would suffice) and at most one mid neighbor
(5+5+4≥14 would suffice). It has at least three low neighbors.
Summing over links yields 3H≤2L for the numbers of high/low
F-edges. But Seymour's inequality gives H≥L, a contradiction
as H>0. Hence some legitimate star deletes ≤31.
If |support F|≥43, choose 33 residual vertices with ≥12 actives
(possible after discarding any excess residual vertices).
The R33 lemma supplies nine and the four anchors give 13.
Thus possible support is 21 through 42, inclusive.

## Sources and verification

[Palomar main original pin](https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd):
Twelve.lean, ThroughEleven.lean, BikovAndSeymour.lean.
[Goedgebeur–Radziszowski](https://arxiv.org/abs/1210.5826), Tables 7,
8 and 14. [Bikov–Nenov](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf),
edge-Folkman lower bound 21. [Jensen–Royle](https://doi.org/10.1002/jgt.3190190111),
minimum order 11 of 5-chromatic K4-free graph, previously shown
by Nenov. [Gallai's theorem as stated in Kostochka–Stiebitz–Wirth](https://kostochk.web.illinois.edu/docs/old/dm96sw.pdf).
The 27-active and 57-active premises use the corrected #179
source, not its retracted unique-Wagner-cone claim.
The sufficiency proofs are given at graph level in writing.
`ResidualCounts.lean` checks the key scalar inequalities, not
the full graph proof; ordinary Lean 4.27.0 replay:
`lean ResidualCounts.lean | diff -u LEAN.log -`.
