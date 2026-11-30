# A ten-face extension of the innermost dual triangle lemma

Let G be a finite connected simple cubic graph polyhedrally cellularly embedded on a closed connected surface, with facial lengths from five through ten. If G has no simple cycle of length 8, 16 or 32, then **every nonfacial triangle of the embedded dual is noncontractible**. This statement imposes no width or ordinary-girth condition. It does not establish the existence of dyadic cycles for all projective maps with ten-faces.

The primal has no 8-face under the hypothesis. The [literal clean wheel](../erdos-gyarfas-clean-dual-wheels/PROOF.md) at a dual vertex not in a nonfacial triangle is valid for facial lengths 5,6,7,9,10: it relies on simple boundaries and polyhedrality. The exact wheel lengths are as stated there. Two separate C++ implementations exhaust all rooted cyclic words and their relevant connected boundaries. The surviving literal word counts at central lengths 5,6,7,9,10 are respectively 67,158,128,512,0. Both yield the following local facts for a clean vertex:
1. There is no clean degree-ten vertex.
2. A degree-five vertex either has all degree-six neighbors, has at least one degree-ten neighbor, or has at least two degree-seven and two degree-nine neighbors.
3. Degree-seven or degree-nine vertices have only degree-six and degree-ten neighbors.
4. A degree-six vertex with a degree-five neighbor has at least one degree-ten neighbor and at most two degree-five neighbors.

Now choose a minimal closed disk bounded by a nonfacial contractible dual triangle Q if such a disk exists. As in the [innermost triangle proof](../erdos-gyarfas-projective-innermost-triangle/PROOF.md), every interior vertex is clean in the full dual. An edge from the interior cannot reach outside without meeting the boundary; a triangle through an inner vertex cannot use an outer chord between boundary vertices because all pairs of boundary vertices already have their unique Q edge. Thus a nonfacial triangle through the interior would bound a smaller disk. All interior vertices have degree 5,6,7 or 9 by fact 1. Their degrees inside the disk are their full degrees.

Let E be the number of edges between the boundary and the interior. The triangular boundary contributes 6−E to the disk curvature identity, so the number P of interior degree-five vertices satisfies

    P = E + (# interior degree-seven) + 3(# interior degree-nine).

In particular P≥E. Each boundary vertex has at least one interior neighbor, because the triangle is nonfacial and its inner face along either boundary edge has an interior third vertex. Hence E>0.

An interior degree-five vertex without a degree-ten neighbor must have all neighbors degree six: the other possibility from fact 2 would require four distinct dirty degree-seven or degree-nine neighbors by fact 3, and only the three boundary vertices can be dirty. If there is no degree-ten boundary vertex, such an all-six interior five would have an interior six neighbor (the boundary has only three vertices). This contradicts fact 4. Then P=0 contradicts P≥E>0.

In the other case, at least one boundary vertex has degree ten, so an all-six inner five has at least three interior six neighbors. Let P0 count the all-six inner fives and P1 the remaining inner fives. Every P1 meets a boundary ten. Let H count the interior six vertices adjacent to a P0. Each such six meets a boundary ten and at most two fives by fact 4. Count these edges to get 3P0≤2H. Counting the edges from the distinct P1 and H vertices to boundary tens gives P1+H≤E. Since E≤P0+P1, these imply P0=H=0 and P1=E.

Equality forces every boundary-to-interior edge to join a boundary ten and a P1, and every P1 to have exactly one boundary neighbor. In fact all three boundary vertices have degree ten because each has some interior neighbor. The interior face incident to any side of Q has an interior third vertex adjacent to both endpoints of that edge. This contradicts its having exactly one boundary neighbor. Thus no such disk existed.

The local counts and elementary packing arithmetic replay. The graph lifting and disk topology are proved above, not formalized in Lean. No general solution of Erdős–Gyárfás or order bound for the ten-face projective case is claimed.
