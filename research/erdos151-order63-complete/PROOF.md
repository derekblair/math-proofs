# K4-free order 63: ambient codegrees five and above, and the exact cubic regime

For Erdős #151 let G be a K4-free 63-vertex graph with H(63)=13.
Assume no ambient-free 13-set (one containing no G-triangle and no
ambient lone edge). Then Δ(G)≤12 and a minimal triangle-Ramsey core
F≤G has support ≥21, minimum nonisolated degree 8 and minimum edge
codegree two. See the pinned [Palomar source](https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd)
and [Bikov–Nenov](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf).
All maximal cliques other than singletons are intended.

**Conclusion.** Any remaining counterexample at n=63 must have
an F-edge of ambient codegree exactly four; all such edges have
both endpoints of ambient degree 12 and F-degree ≤10. At each
endpoint its F-neighbor pool outside the other endpoint and the
four ambient common neighbors has independence exactly two.
These restrictions do not settle all such codegree-four cores.

## A single anchor deleting at most seven

Use a universal anchor deletion D (the chosen vertex b and all
its unretained neighbors, with retained neighbors independent and
ambient nonlone). If |D|≤6, R57 active works as at order64.
If |D|=7, leave exactly 56, with k≥14 active. In a bad residual
the usual Palomar noncolorable exclusion applies: maximum degree
≤11 and four anchors with cost≤26 leave ≥28 vertices and give
12. Otherwise both lone-augmented colors have ≥283 edges
([Goedgebeur–Radziszowski](https://arxiv.org/abs/1210.5826) Table 8).
Their combined degree sum is at least 1132. As in the final
order64 proof, the generic combined cap per vertex is 22,
the active cap is 15−max(0,d_G(x,D)−1), and consequently
  7k+Σ_active max(0,d_G(x,D)−1)≤100.
This forces k=14. Then at least seven actives lie in D by
support≥21, i.e. all of D is active. The F-cross cut is at
most 14+2=16, hence e_F(D)≥(56−16)/2=20. But b is universal
in G[D] and the other six induce a triangle-free graph, so
Mantel gives e_G(D)≤6+9=15, a contradiction.

In particular no ambient edge can have six common neighbors
(they could be retained at one endpoint for cost≤7). An ambient
codegree-five edge must have both endpoints of ambient degree 12
for the same reason.

## Every ambient-codegree-five F-edge is excluded

Let bv∈E(F) have ambient codegree five, both endpoints of
ambient degree 12. At b let X_b be F-neighbors outside v and
outside the five ambient common neighbors; similarly at v.
Each X_b has ≥2 vertices. If both pools contain independent
pairs, then retain the opposite anchor and one such pair at
each, delete at most 24−5−2−2=15, and leave ≥48 vertices.
Some protected active x survives outside the other anchor's
neighborhood and loses b plus two ambient common neighbors
from its original F-edge bx. The final order64 R48 vertex
criterion applies using Angeltveit's [R(3,10)≤41](https://doi.org/10.37236/12936),
gives 11, and both anchors give 13.

If X_b lacks an independent pair, all its vertices are
pairwise adjacent, so triangle-freeness forces exactly
two vertices a,c with edge ac. Then the F-neighbors of b
are v,a,c and all five ambient common neighbors x_1,...,x_5.
The x_i are ambient independent. In the F-link of b,
each x_i has at most one neighbor among a,c by the link's
triangle-freeness, and only other possible neighbor v.
Its link degree is at least two, so it is linked to v and
exactly one of a,c. The link consists just of edge ac and
the five length-two paths from v to either a or c through
the x_i. In any putative good coloring of F−b, the extension
constraints on the star variables at b forbid both terminal
variables equal to the color of their link edge.
Every length-two path can be satisfied whenever its endpoint
star variables have the same color t: if the first and last
link colors equal t, pick the opposite at its middle; if
only one equals t, pick its opposite there; if neither,
anything works. Thus assign the star colors at v,a,c all equal
and opposite the color of ac, and choose each x_i independently.
This contradicts edge-minimal uncolorability. So both pools
always have independent pairs; no ambient-codegree-five
F-edge survives.

## Ambient-codegree-four F-edges: exact remaining shape

The 48-residual argument just given applies whenever total
two-anchor cost is at most 15. For ambient codegree four,
each pool outside the other endpoint and original four common
neighbors has ≥3 F-neighbors, hence an independent pair.
If either endpoint has ambient degree≤11, its total cost
is at most 23−4−2−2=15. If either pool has independent three,
the cost is at most 24−4−3−2=15. Thus remaining endpoints have
ambient degree 12 and pool independence exactly two. Since
six vertices force independent three via R(3,3)=6, each
endpoint must have F-degree at most 10.

## Exact cubic regime

If there are no ambient-codegree-four F-edges, then all
F-edges have ambient codegree≤3. Seymour T(F)≥e(F) gives
equality everywhere: both ambient and F-codegrees equal
three on every F-edge, all links are cubic, and each F-link
is ambient-induced on its F-neighbors. The core is connected,
as otherwise one component would already be uncolorable.
All F-degrees are even and lie in {8,10,12} on its support.

At a center b choose independent J and two different leaves
a,c in J. Keep J at b, and the center plus an independent pair
of F-neighbors of each leaf outside b and their three
ambient common neighbors (≥4 candidates). By the pinned
retention bookkeeping the three-anchor cost is ≤37−|J|−10.
An independent five-set in the center link therefore suffices,
giving cost≤22 and ≥41 left. By the completed H≤12 band
and Angeltveit's H(41)≥10 this supplies free10, then 13 total.
By [Staton's bound](https://doi.org/10.1090/S0002-9947-1979-0546922-6)
a cubic triangle-free link of order12 has independent five.
Hence no active vertex of F-degree12 remains.

An independent J4 also works if its two selected leaves a,c
have a common F-neighbor z outside the center F-neighborhood.
Indeed z is outside its ambient neighborhood too, else it
would increase ambient codegree on F-edge ba. At both leaves
choose the retained pair avoiding z (≥4 candidates, at least
3 after avoidance). Both deletion blocks then include z, saving
one from the nominal cost 23. This gives D≤22 and R41 as before.

For a cubic triangle-free center link W on ten vertices,
for any x∈W and any pair a,c of its three neighbors in W there
is an independent J4 containing the pair. If x lies on a
square in W, the closed-neighborhood union of its three neighbors
has at most nine vertices, since the opposite square corner
accounts for an overlap besides x, so extend all three. If x
lies on no square of W, its radius-two ball has 10 distinct
vertices. The two children of its third neighbor are independent
and both nonadjacent to a,c (otherwise repeated radius-two
vertices or a triangle). They extend the pair.

Consequently if d_F(b)=10 and at some neighbor x the vertex
b lies on a square in the link of x, take the two neighbors a,c
of b on that square. They are two of the three W-neighbors of
x, and the opposite square vertex z is outside W (the square
is induced, by triangle-freeness). The J4 just constructed
saves one as above. In a degree-eight cube or Wagner link
every vertex lies on a square. Hence no F-edge joins degree
8 to 10 in a remaining core. Connectivity makes the core
uniform degree 8 or uniform degree 10.

If uniformly degree 8 and any link is cube, take x on one
side of that cube. In its own cube/Wagner link, some two
neighbors of b have a second common neighbor z besides b
(equivalently b lies on a square). They lie in the other
cube side, which is an independent J4. Thus the D22 star
works. If every link is Wagner, use the credited public
[October 12 exact census](https://erdosproblemaday.com/day/151-k10-the-core-is-locally-wagner):
the Paley17 and Fano flags21 outputs both admit good edge
2-colorings, and thus cannot be minimal Ramsey cores. The
pinned original code blob is 07b49c838118d66bbd674ebd93f63e3c9af59b8c
in [verification commit e1a026a](https://github.com/pw/erdosproblemaday-verification/blob/e1a026a6425519b3bad53a1735df0af36dbca95e/151/k10b/locally/locally.py).
Wagner links of order eight and cube are the ordinary two-square
cubic triangle-free possibilities.

If uniformly degree 10, any square in any link would yield
the preceding order-ten good-pair construction (take b as a
vertex on that square). Thus all links have girth≥5, so are the
Petersen graph (the unique cubic girth≥5 graph of order10).
Indeed the radius-two ball from x has 10 distinct vertices;
the remaining edges among the six children make a C6 (each
child must join one vertex in each other sibling group:
no triangle or square), which gives the Petersen structure.
[Hall's classification](https://doi.org/10.1002/jgt.3190040206)
gives three connected locally Petersen graphs: KG(7,2), its
63-vertex triple cover Conway–Smith, and the 65-vertex Doro–Hall
graph, too large. The first has explicit proper 5-coloring:
color a 2-set by its smallest element from {1,2,3,4} if any,
otherwise use fifth color (any pairs among {5,6,7} intersect).
The pullback colors its cover. A proper 5-colorable graph
admits good edge 2-coloring by complementary cycles on K5,
so neither possible graph can be F. Thus all exact cubic
cases are resolved. No unrestricted n63 claim is made.

## Independent replay of the credited Wagner branch

Fetch the pinned public Python source linked above as
`prior_locally.py` (it is deliberately not redistributed here);
`git hash-object prior_locally.py` must report the stated blob.
Run `python3 replay_prior.py | diff -u WAGNER.log -`. The harness
uses the original search recursion, independently derives the
link's automorphisms by literal permutation and checks each
terminal graph by exact isomorphism against independently
constructed Paley and Fano graphs. Both control edge colorings
are found deterministically and every triangle is checked.
Actual run: 17,950 search nodes, cap 63 never refused a branch,
maximum generated size 21; three labeled terminals, two Paley
and one Fano. The classification is credited to the original
public search; nothing here claims priority for it.

## Stronger scope: all three F-codegree types are required

The exact F-cubic argument in fact allows ambient codegree-four
extras. Suppose all F-codegrees are three. If an edge uv of G
but not F lies within N_F(b), then the ambient induced neighbors
of u in that center link include v and its three F-link neighbors.
They are an ambient independent four-set J. The wing bv has
ambient codegree at least four (u is an extra common neighbor),
and each other wing has ambient codegree at least three.
For the two-leaf star use v and one other leaf. At a wing of
ambient codegree four, there are at least three F candidates
outside the center plus common neighbors, so keep an independent
pair and gain a leaf score d+r≥6. At a wing of codegree three
the score is ≥5. Thus this J4 gives D≤37−4−6−5=22, finishing.
Hence after excluding this case every F-link is ambient-induced
even without global codegree equality.

Use that ambient induced equality in the previous cube and
high-link arguments to choose the same J. The only use of global
codegree equality there was to ensure the extra shared z
outside N_F(b) also lies outside N_G(b). If z is now ambient-
adjacent to b, then wing ba for one selected leaf has ambient
codegree at least four (its three F-common neighbors plus z).
This is already enough with the other leaf's score at least
five, and D≤22. If z is not ambient-adjacent, the original
overlap proof saves one. The classifications of uniformly
Wagner and uniformly Petersen use F alone and are unchanged.
Thus every exact F-codegree-three case resolves, regardless
of ambient codegrees (after the ≥5 transfer).

If instead minimum F-codegree is at least three and some
bv∈E(F) has codegree four, take its four common neighbors as
the independent J. In the F-link of v each of those four
vertices has at least two neighbors outside J other than b.
These sets cannot be pairwise disjoint: that would require
1+4+8=13 vertices in a link of degree at most twelve.
Thus two members a,c of J share a further F-neighbor z in
the link of v. This z lies outside N_F(b), as otherwise it
would join the independent common neighborhood. Use a,c as
the two leaves; if z lies outside N_G(b) overlap gives D≤22
(when both ambient codegrees are three; if one is four
use its bonus instead). If z lies in N_G(b), again that
bonus is available. So minimum F-codegree at least three
is entirely solved.

Finally if all F-codegrees belong to {2,4}, call marks
low/high accordingly. At any center link, a high marked
vertex cannot have two high marked neighbors: its four
neighbors form an ambient-independent J, and two high
leaves give total score at least 12 and D≤21. Thus high
marks induce maximum degree one, and each high mark meets
at least three low ones. Degree counting per link and then
summation yields 3H≤2L globally, whereas Seymour gives H≥L.
Contradiction to a nonempty core. The only unresolved case
therefore contains **all of F-codegrees 2,3,4**.
