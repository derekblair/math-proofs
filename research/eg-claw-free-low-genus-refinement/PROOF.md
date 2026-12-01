# Claw-free cubic graphs and dense triangle truncations on surfaces of low Euler genus

Let G be a finite simple connected cubic graph. Its partial triangle
truncation at a set M replaces each marked vertex by a triangle and attaches
its three original edges to distinct triangle vertices. Full truncation
means M=V(G). Suppose G embeds in a closed surface of Euler genus at most g.

1. Every full truncation with g≤3 has a simple cycle of length 8 or 16.
2. More generally, if the full truncation has neither length, then for a
   cellular embedding of Euler genus a≤g its core order N satisfies
   40≤N≤30(a−2). The same order obstruction holds for any marks in a
   girth-at-least-five core if every facial pentagon is fully marked and
   facial 6-, 7-, and 8-cycles have at least 5, 5, and 4 marks, respectively,
   except that the lower bound 40 is asserted only for full truncation.
3. Every full truncation with g≤4 has a simple cycle of length 8, 16, or 32;
   the same holds on every orientable surface of ordinary genus at most 3
   (Euler genus at most 6).
4. For arbitrary marks, a girth-at-least-five core cellularly embedded in
   the sphere or projective plane needs only two marks on each facial
   pentagon, along with at least 5, 5, and 4 on facial 6-, 7-, and
   8-cycles respectively. Its partial truncation contains 8 or 16.

There is no connectivity condition beyond connectedness, no polyhedrality
requirement, no order restriction in (1)/(3)/(4), and no upper face-size bound.
All embeddings and cycles below are of the core unless stated otherwise.

## Elementary facts

If a simple core cycle has length d and m marked vertices, each marked
vertex can be traversed through either one or two edges of its replacement
triangle. Choices are independent and the expanded cycle is simple (the
core cycle uses each vertex only once). All lengths d+m through d+2m occur.
For full truncation, d=3,4 give length 8, and d=6,7,8 give length 16.
At d=5, precisely m=2,3 supply length 8. At d=6,7,8, respectively
m≥5,5,4 suffice for length 16.

We may take a cellular embedding of Euler genus no larger than g: thicken a
connected embedded graph to a compact regular neighborhood, then cap its
boundary circles by disks. The thickening and caps give a cellular map;
the Euler genus cannot increase. Indeed, if the neighborhood has b boundary
circles and its outside has c connected components of aggregate Euler genus e
(after capping their boundaries), Euler additivity gives original Euler
genus equal to that of the capped neighborhood plus e+2(b−c)≥0 in excess.

A facial walk of a cellular cubic embedding never immediately reverses
an edge, including at bridge endpoints: the next incidence is a distinct
one in the local cyclic order of three incident edges. If a facial walk
repeats a vertex, split it cyclically into two nonempty closed fragments at
two occurrences. Each inherits no reversals at its interior positions.
If such a fragment had acyclic edge support, that support would be a
tree rooted at the first/last vertex; at an occurrence of a vertex at
maximum positive distance from the root the preceding and following
edges would be its unique parent edge, an interior reversal. Thus both
fragments contain simple cycles. In girth at least five, a nonsimple
facial walk has length at least 10. In particular lengths 5–8, if
present, are simple facial cycles, and every facial walk has length
at least five. This argument does not require 2-connectivity.

Two distinct facial pentagons have different boundary cycles: using
the same cycle at any vertex uses the same sector between the specified
two consecutive edges of the three-edge rotation, which can belong to
only one face. In fact they cannot share two consecutive edges for the
same reason, and every common vertex belongs to a common edge: two
size-two subsets of three incidences intersect. They therefore share
either one or two edges if they meet. Their symmetric difference is a
nonempty 2-regular subgraph (even degrees and maximum degree three),
of length 8 or 6 respectively; girth at least five forces one
component, a simple cycle. If both pentagons are fully marked, so is
this cycle, hence its lift has length 16. For single-edge contact it
suffices that each pentagon has at least four marks: at most two
vertices of their 8-cycle can be unmarked, so the lift interval
contains 16.

## Curvature and the full theorem

If none of the immediate facial 6/7/8 witnesses apply under the
conditions of (1) or (2), the only lengths are 5 and d≥9. Put P for the
number of pentagons and R=Σ(d−6), summing over the large facial walks.
Euler and cubicity give
`P = R − 6(a−2)`.
Assuming no lifted witness, all core pentagon faces are fully marked and
cannot meet. Each supplies five edges of incidence to the large faces.
Since d≤3(d−6) at d≥9, we have 5P≤3R. Therefore R≤15(a−2) and
`3N = 5P + Σd ≤ 6R ≤ 90(a−2)`.
If a<2 this is impossible; if a=2 it forces N=0, also impossible.

Here is the lower bound for full truncation. The core avoids lengths
3,4,6,7,8, as each of these lifts to 8 or 16. If it has no pentagon
cycle, its girth is at least nine and the breadth-first tree up through
distance four from a vertex has 1+3+6+12+24=46 distinct vertices:
a repeated vertex would generate a cycle of length at most eight.

If it has a pentagon cycle C, any other pentagon cycle must be
vertex-disjoint from C. Indeed, in a cubic graph a common vertex
implies a common edge. The symmetric difference is nonempty,
2-regular, and has total length at most eight; girth at least five
then makes it one cycle. Its even length must be six or eight, a
contradiction. Grow the binary nonbacktracking trees off the five C
vertices to depth three, from the third edge of each C vertex. They
contain 1+2+4 new vertices each. No branch can hit C: the first such hit
produces a simple cycle of length at most three plus the shorter
C-arc (of length at most two), with at least one common edge with C
if its length is five. Returning to its own root would instead give
a cycle of length at most three. Nor can two different-root trees
collide: take their first intersection, yielding a simple cycle of
length at most 3+3+2=8 using the positive shorter C-arc. A collision
within one tree, after discarding the shared prefix (which contains
at least the initial off-cycle edge), would produce a cycle of
length at most 2+2=4, or a loop/reversal/parallel edge, all excluded.
This includes a tree walk that revisits an earlier vertex of the same
walk; its resulting closed segment has length at most three. Thus
N≥5+5(1+2+4)=40. For a=3 the previous upper bound gives N≤30, impossible.

## Euler genus four with target 32 as well

Assume that the full truncation avoids 8,16,32. In addition to the
previous excluded core cycle lengths, every length 11…16 would lift
to 32. Thus face lengths are 5,9,10 or at least 17, once we check
simplicity for faces of length 10. A nonsimple facial walk of this
length would split into two fragments of length five, each containing
a cycle, hence each traversing a pentagon cycle. These cannot be
distinct because two pentagon cycles sharing a vertex were ruled
out above. Nor can they be the same: the same two edges at a vertex
along a pentagon use the same cubic corner, which occurs only once
among all boundary walks of the regular neighborhood (even within
a single facial walk). Thus facial 10-walks are also simple.

Consider a pentagonal face and a facial cycle of length 9 or 10
meeting it. Again their intersections consist only of shared edges,
and these are nonconsecutive along the pentagon. The number of
common edges is one or two. The symmetric difference is 2-regular.
If its length is 11,12, or 13, then it has a single component:
each component would otherwise have length at least five, a
5-component plus any non-5 component would require at least 14,
and three 5-components would already require 15. So its boundary
would give a core C11/C12/C13 lifting to 32. The only remaining
contact is double P–9, with 2-regular boundary of length ten.

Such a double contact is a Möbius band. As in the pentagon-pair
argument below, the two disks meet precisely in two disjoint
boundary edges and form an annulus or a Möbius band. If annular,
its two boundary cycles would have length five each. Each edge of
the pentagon not shared with the 9-face belongs to one of these
boundaries, so some new pentagon would share an edge with the
original pentagon. They cannot be the same cycle since the
original contains the two shared edges. This is impossible.
We can take a narrow neighborhood of a one-sided core curve
running through the face interiors and crossing only the
two shared edges, away from all vertices.

The graph of these double contacts is bipartite (pentagons and
9-gons), of degrees at most two and four on the respective
parts, since each pair uses two edges of the face. Any matching
of k pairs yields k disjoint one-sided closed curves, with disjoint
Möbius neighborhoods: different pairs use disjoint face interiors
and cross only their own shared edges. Removing the interiors
of their thin neighborhoods leaves a connected surface (each
deleted band has one connected boundary, so joins at most one
component of the complement; remove successively). Capping its
k new boundary circles shows that its Euler genus is a−k, hence
k≤a. By the bipartite matching/vertex-cover equality (Kőnig's
theorem), a cover by at most a face-vertices meets every
double-contact pair. At most 4a pairs and then at most 8a
pentagon edge incidences are possible.

Write A and B for the numbers of faces of lengths 9 and 10 and
U for the total positive excess of the faces of sizes at least 17.
The latter faces have total length at most 17U/11, since
d/(d−6)≤17/11 for d≥17. Disjoint pentagonal faces have no mutual
incidences in avoidance. Their only other contacts are the
double P–9 pairs or the large faces of size at least 17. Hence
`5P≤8a+17U/11`, whereas Euler gives `P=3A+4B+U−6(a−2)`.
Consequently,

    15A+20B+(38/11)U ≤ 38a−60.

The degree sum then gives

    3N ≤ 24A+30B+(72/11)U−30(a−2)
       ≤ (36/19)(38a−60)−30(a−2)
       = 42a−1020/19.

For a≤4 the right-hand side is strictly below 120, contradicting
N≥40 from the earlier elementary bound. The last displayed bound
also gives a finite-order obstruction at every fixed Euler genus.

If the surface is orientable, no double contact is permitted: an
embedded band in an orientable surface cannot be Möbius. Thus replace
8a in the first inequality for 5P by zero. The exact same linear
combination gives

    3N ≤ (36/19)·30(a−2)−30(a−2) = (510/19)(a−2).

For Euler genus a≤6, this gives N<40, a contradiction. The capping
construction at the start of the proof preserves orientability.

## Corollary: cubic claw-free graphs

Every finite simple cubic claw-free graph embeddable in Euler genus at
most three contains a simple 4-, 8- or 16-cycle; with Euler genus at
most four, or orientable genus at most three, the list is 4, 8, 16, 32. More generally, if a graph of
this class has none of these listed lengths at larger genus, the
corresponding order obstruction is three times the core order bound.
It suffices to treat a nonempty connected component, which has the
same local hypotheses. In a cubic claw-free graph each vertex is
in a triangle, because its three neighbors are not independent.
Distinct triangles sharing a vertex share an edge (two pairs among
three edges intersect), hence give a 4-cycle on their four vertices.
If there is no 4-cycle, the triangles partition the vertices; the
remaining edges form a perfect matching. Two such edges joining the
same pair of triangles give a 4-cycle using an edge in each triangle.
Thus after contracting spanning trees of each triangle and deleting
the remaining in-triangle loops, we obtain a simple cubic graph whose
full truncation is the starting graph. Minor operations preserve
surface embeddability. The stated theorems on full truncations apply
to the quotient.

This decomposition and its `[2d,3d]` lift interval are already in
[P. Salehi Nowbandegani et al., *On the Erdős–Gyárfás conjecture in
claw-free graphs*](https://arxiv.org/abs/1109.5398), Proposition 6
and Corollary 7. Their Conjecture 8 is the unrestricted cubic
length-window problem; the Euler genus results prove its stated
strict upper inequality too, since all the core witness lengths
used here have 2d≤2^k<3d. No priority is claimed for the reduction.

## Weaker marking on pentagons

Under avoidance, the assumed at-least-two marks on every facial pentagon
force at least four on each, by the elementary interval test. No pair
of pentagons may share a single edge, and only double contacts remain.
The closures of two faces in a double contact meet exactly in two
disjoint edges. Their union is a band: gluing two disks along two
disjoint boundary intervals produces a compact annulus or Möbius band.
The primal boundary is a union of simple graph cycles because there
are no further intersections and the boundary degree at each
boundary vertex is two. Its total length is six, so an annulus
(two boundaries, each of length at least five) is impossible. A
double contact therefore yields a Möbius band and in particular an
essential simple loop, which may be chosen through the two face
interiors and crossing only the two common edges in their interiors.
This cannot happen on the sphere. In the projective plane, two
essential simple loops cannot be disjoint: the complement of a
one-sided essential loop is an open disk. Therefore two double-contact
pairs cannot have disjoint face sets, since the specified loops for
disjoint face sets would be disjoint.

The graph of these double-contact pairs has maximum degree two,
as each pair uses two of the five edges of its incident faces.
Pairwise-intersecting edges of a simple graph are a star or a
triangle (after choosing two intersecting edges, a third omitting
their common vertex must join their other ends). Thus there are
at most three pairs, amounting to at most twelve pentagon side
incidences. Since the hypotheses on facial 6/7/8-cycles again
exclude those facial lengths, the incidence count is now
`5P ≤ 3R+12`.
This contradicts `P=R−6(a−2)` for a=0 or 1 since R≥0.

## Comparison and verification scope

[Jean-François Culus, Power-of-two cycles in projective cubic graphs
of large edge-width](https://arxiv.org/abs/2610.26403) gives a different
projective result for 3-connected cubic graphs with face-width at least
three and edge-width at least 48. No such connectivity or width
restriction is used here, but the graphs considered are particular
triangle truncations. Planar claw-free graphs of minimum degree three
were already known to satisfy Erdős–Gyárfás (Daniel–Shauger, 2001; see
Culus's introduction); a fully truncated graph is claw-free. We make
no novelty claim for a result already covered by this planar theorem,
no priority claim for the remaining result, and no claim to settle
unrestricted Erdős–Gyárfás. The attached standalone arithmetic
checker verifies interval and endpoint inequalities only; the surface,
graph and breadth-first arguments are written proofs, not Lean.
