> **SUPERSEDED: do not use the old square argument below.** The Fano flag graph has two cones over an induced square; the previous checker used the wrong cyclic order. Use the [corrected proof and counterexample](../erdos151-corrected-finite-band/README.md). The tight-star reasoning is retained in the corrected proof.

# Erdős #151 at 53: the cubic-link square branch

This improves the no-budget-26-star branch of the pinned four-anchor proof,
not the entire order-53 theorem. The remaining budget-exact star branch is
not ruled out. The source is SanskarX10's
[proof-bearing Palomar commit cfa5945](https://github.com/SanskarX10/palomar-erdos151/commit/cfa594502e74cf63066d29481ed39bee917bff99),
as pinned by [71e8ad9](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean),
especially h12_square_deletion and h12_certificate_of_tight_links.

That branch obtains a graph F with nonisolated minimum degree 8,
cubic triangle-free links and α(G[N_F(v)])≤3. Each F-edge has exactly
three common neighbors both in F and in G. Thus G[N_F(v)]=F[N_F(v)].
The Ramsey equality R(3,4)=9 forces |N_F(v)|=8; independent finite
enumeration in local.py shows every cubic triangle-free 8-vertex graph
with α≤3 is Wagner W=C8 + antipodal matching. Isolated vertices of F
are irrelevant. The result below is local and does not require a global
classification of locally Wagner graphs.

## A square cannot have two cones in a locally Wagner graph

Fix a root p, label its neighbors as W, and suppose a second vertex z
joins all four vertices of an induced square S in W. The cones p,z
cannot be adjacent (an edge of S would give K4). Every outside vertex t
at distance two from p gives a type B=N(p)∩N(t), represented by an
8-bit mask. For x∈B, in the Wagner link at x the vertices p,t are
nonadjacent. Their common-neighbor subset is exactly W(x)∩B, always of
size 1 or 2. It follows that W[B] has each degree in {1,2}.
In W, every outside vertex from a square attaches to exactly one
square vertex. Therefore if B contains S, it equals S: a square vertex
would otherwise have W[B]-degree at least three.

For every x∈W, its eight neighbors are p, its three W-neighbors,
and four outside vertices. In a Wagner link, relative to any one
vertex, the four nonneighbors have two common-neighbor sets of size
1 and two of size 2, all distinct. The two size-1 outsiders are
adjacent, the two size-2 outsiders nonadjacent, and a mixed pair is
adjacent precisely when its common-neighbor sets are disjoint.
These literal properties are verified in local.py. The local
adjacency deductions have to agree across multiple shared W vertices.
Every x has two incidences of each size; every W-edge has exactly
two containing types because its F-codegree is three, of which one
is p and none is in W. No type can occur twice (at any shared vertex
the neighbor set would be repeated).

These are exact necessary rooted constraints. The enumeration chooses a
deficient incidence, adds every compatible type that contains it, and
continues until all incidence counters are met. Counts are 90 possible
types, 1,361 complete type sets containing the selected square type,
and 5,338 visited states. All W squares are equivalent under
rotation. The enumeration can overcount or admit patterns that do
not extend globally, which is safe.

Finally the link at the putative second cone z contains S. In W,
the four other neighbors of any square attach to that square by a
perfect matching. Hence every other neighbor of z is adjacent to S
and itself at distance two from p. Its presence among z's neighbors
is already forced by the local adjacency rule at the shared W vertex.
Checking all relabelings of a Wagner square and all 24 assignments
of the complementary four vertices gives zero possible links for z.
Thus a second cone is impossible.

## Consequence for the four-anchor deletion

The square anchors are inside the F-link of p. Any G vertex
adjacent to all four is also an F common neighbor, because equality
of F/G codegree on any square edge equates the common-neighbor sets.
Therefore the common-to-all overlap term M in h12_square_deletion
has size at most 1, rather than the proof's bound 2. The existing
pair-overlap calculation now gives |D|≤4+32−12+1=25. Therefore at
n=53 the original 28-vertex extension lemma applies in the no-star
branch, with no change to how it treats nontrivial maximal cliques.

## Necessary conditions on a residual-27 obstruction

In the other branch a four-anchor witness may still give D=26.
A generic claim that a K4-free residual on 27 vertices has an ambient
free 8-set is false; triangle-free 27-vertex extremals already show
why. See [McKay's catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html).
If a residual R lacks an ambient free 8-set, its induced maximum
degree is ≤7 (any vertex's open neighborhood is free). Palomar's
Bikov extension gives an edge two-coloring without monochromatic
triangles. Add every ambient lone edge to both colors; each augmented
color remains triangle-free, and independence in either would give
an ambient-free set. (Using ordinary color independence without
adding lone edges is not valid.) Each augmented color has min degree
at least 4 by R(3,7)=23, and at least 85 edges by the exact 27-vertex
Ramsey edge minimum [Goedgebeur–Radziszowski](https://arxiv.org/abs/1210.5826).
Thus e(R)+m≥170 for m the number of ambient lone edges in R. Since
e(R)≤94, m≥76 and at most 18 R edges are not ambient lone. Every R
vertex has an ambient lone neighbor in R (otherwise its degree in R
is ≥8). If Δ(G)≤11 then any F-active residual vertex has at most
3 ambient lone neighbors, because it already has at least eight
triangular F-edges. Hence at most nine R vertices can be F-active,
by 2m≤7·27−4t. These are obstructions only; no full star completion.

Replay: python local.py && python allroot.py && python sqfast.py.
Boundary.lean checks scalar budget and residual arithmetic; it does not
formalize the combinatorial enumeration or the entire order-53 theorem.
