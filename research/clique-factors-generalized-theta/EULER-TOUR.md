# An Euler-tour marking criterion for prescribed parts in graph powers

Fix an Euler circuit of a connected loopless multigraph and subdivide the
edges, possibly by different numbers of new vertices. The resulting graph
is assumed simple. The circuit gives a cyclic word alternating visits to core
vertices with blocks of new subdivision vertices. Each new vertex occurs once.
Call a visit **kept** when it is the one occurrence retained for its core
vertex, and call each other visit omitted.

For a positive integer r, the following condition is a sufficient, checkable
criterion for *every* partition of the order into positive prescribed parts
of size at most r:

> Between two consecutive omitted visits in the cyclic word there are at
> least r−1 retained vertices. A word with at most one omitted visit
> satisfies this condition vacuously.

Indeed, the kept visits and new vertices give a cyclic ordering of the graph's
distinct vertices. Cut it at any point and partition it into consecutive blocks
of the prescribed sizes. Between a block's first and last retained vertex in
the full traversal, two omitted visits would force at least r+1 retained
vertices: the r−1 between the visits and a retained vertex at either end.
So each block lies on a traversal segment with at most one omitted visit.
It is contained in a connected subgraph on at most one extra vertex, hence
admits the required tree witness. This proves the stronger prescribed-size
formulation for such inputs, and yields the power-graph clique-factor
conclusion when all part sizes equal r.

## Deciding whether the marking exists

Introduce one Boolean variable per core visit, true for a kept visit. For
each two different visits to the same vertex impose at most one true. For
each ordered pair of distinct visits, measure the number M of intervening
positions in the full cyclic word (interior subdivision vertices **and**
intervening core visits, but neither endpoint). If M < r−1, impose that
at least one endpoint be kept. These are all 2-CNF clauses.

The spacing condition implies all such pair clauses. If both endpoints
were omitted, the arc would contain an interval between consecutive
omitted visits, which must contain at least r−1 positions already after
discarding omitted visits. Conversely, take a pair of consecutive omitted
visits. All intervening positions are retained, so the corresponding pair
clause guarantees that its retained length is at least r−1. These implications
also cover zero or one omitted visit. There is no need for non-binary
“at least one visit per vertex” clauses: if a vertex has no true visit in
a satisfying assignment, set any one of its visits true. This preserves
all positive pair clauses and all at-most-one clauses, and can be repeated
independently for each vertex.

In particular all subdivisions with at least r−1 interior vertices on every
edge of a loopless connected Eulerian core pass, with any marking and any
Euler tour. The 2-SAT form additionally handles uneven short segments. It is
a sufficient test for existence of a partition and exact for the stated
spacing invariant on the *given* tour only. A failed test does not disprove
the conjecture, or rule out a different Euler tour.

## Replay

Run `python3 euler_marking_replay.py`. The test compares the pair clauses
to the literal omitted-gap condition and to exhaustive exact-one markings.
Positive outputs are checked by independent literal graph connectivity
rather than by the spacing inequality. A four-branch theta fixture where
this tour test fails is independently positive by the construction in
`replay.py`. No Lean proof or priority claim.
