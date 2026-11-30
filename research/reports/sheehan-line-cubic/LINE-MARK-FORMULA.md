# Counting prescribed-edge Hamilton decompositions in cubic line graphs

Let X be a simple cubic graph on 2m vertices, and let L(X) be its line
graph. Every Hamilton decomposition of L(X) has a unique underlying
Hamilton cycle C in X. For each edge of the perfect matching E(X)−E(C),
one binary choice decides at which of its two ends the corresponding
line vertex is inserted into the designated red cycle. The complement
is the blue cycle, with the opposite choices.

This gives an exact prescribed-edge count. For each underlying C,
translate the prescribed line edges to matching-bit constraints:
if a line edge at the triangle of v joins the two C-edges at v,
the matching edge at v must be inserted at its other endpoint.
If the line edge joins the matching edge to a C-edge at v, the matching
edge must be inserted at v. The count of designated red cycles with
Hamilton complements is

    sum over C of 2^(m − number of distinct fixed matching bits),

where an inconsistent bit system contributes zero. In particular the
ordinary number of unordered Hamilton decompositions is the number
of Hamilton cycles of X times 2^(m−1).
This refines the structural construction behind [Kotzig's line-graph
equivalence](https://arxiv.org/abs/2012.00988); no priority is claimed.

## Structural proof

Every edge of L(X) lies in precisely one of the triangles indexed
by the vertices of X, because X is simple and cubic. In a red/blue
Hamilton decomposition, no such triangle is monochromatic: a
monochromatic triangle would itself be a closed component of a
spanning cycle on more than three vertices. At a triangle, the
red edge count is therefore one or two. Either way, exactly two
line vertices have one red edge in that triangle, and the third
has zero or two.

An edge e of X is called active if its line vertex has one red
incident edge in each of its endpoint triangles. Having one at
one endpoint implies having one at the other, because the total
red degree is two. The same active edges are identified by blue,
and at every base vertex exactly two edges are active. Thus the
active edges form a spanning 2-factor of X. Following the red
cycle in the line graph after suppressing the nonactive line
vertices follows precisely the active base edges: nonactive line
vertices are inserted within a single endpoint triangle, never
connecting different components of the active 2-factor. Since
red is connected, the active 2-factor is one Hamilton cycle C.

The nonactive edges are the perfect matching. At each such edge,
red uses its line vertex within one endpoint triangle and blue
uses it in the other. Conversely assigning those endpoints
independently gives red and blue spanning cycles by inserting
the nonactive line vertices into the cyclic active-edge order.
The local rule is bijective and shows that only the stated
matching bits can restrict a prescribed line edge.

## Mark budget and the small bases

In a displayed red cycle, any set touching fewer than m matching
bits has a second red Hamilton cycle with Hamilton complement:
flip any untouched bit, preserving the active C. In particular,
for 2m≥8 this works for **all** sets of at most three red edges,
not only matchings. For 2m=4 and 6, the standalone exact replay
checks all three-edge matchings and finds no singleton, even
when requiring a Hamilton complement. Thus the three-disjoint-mark
statement holds for the line graphs of all simple cubic bases.

The same replay compares the formula to literal full line-cycle
enumeration for every natural-red presentation of a Hamiltonian
cubic base through order eight (one, four and 31 at orders 4, 6,
and 8). A natural-red presentation is just the natural Hamilton
cycle plus any disjoint perfect matching, so the small checks cover
all such base graphs, with repetitions allowed. It matches 76,290
exact prescribed-set counts. The independence of the untouched
choices and their exact power-of-two count are checked in
[FrozenChoices.lean](FrozenChoices.lean); the graph bijections
and the finite class replay are not formalized end to end.
This is not a result for arbitrary quartic graphs.
