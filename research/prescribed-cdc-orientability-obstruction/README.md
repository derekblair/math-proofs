# A 24-vertex obstruction to prescribed orientability

This is a counterexample only to the **orientable strengthening** of
prescribed cycle double cover, not to the ordinary prescribed conjecture.
It gives a bridgeless simple cubic graph G and four prescribed simple
circuits S of lengths 3,3,3,4 for which G−E(S) is a spanning tree. No
orientable circuit double cover contains all four, but an unrestricted
one does. An orientable circuit double cover orients its member
circuits so that each edge is traversed once in each direction.

The literal 24-vertex graph and 10-circuit positive cover are in
`fixture.json`. `verify_darts.py` checks vertex degrees, simplicity,
connectedness after each edge deletion, the tree and its leaves,
all 10 simple circuits, inclusion of S, and exact physical edge
multiplicity. `ContourFixture.lean` independently checks the
positive cover, cubic degree, graph simplicity and edge multiplicity
in ordinary Lean, no `native_decide`.

## Why the orientable search is exhaustive

With any circuit double cover of a cubic graph each of the three
turns at a vertex occurs exactly once, since the counts satisfy
x+y=x+z=y+z=2. If the circuits are oriented and each edge is used once
in each direction, the turn map sends three incoming darts
bijectively to three outgoing darts, never back on the same edge.
The only derangements of size three are the two cyclic rotations.
Conversely any choice of these rotations partitions all directed
darts into closed directed walks; it is an orientable cover if all
walks are simple. Orienting a prescribed circuit uniquely fixes the
rotation at every vertex on it: its prescribed incoming dart must
turn onto its prescribed outgoing dart.

There are therefore 16 orientations of the four intended circuits,
and 2^11 remaining rotation assignments per orientation. The
independent dart verifier directly enumerates all 32,768, with **no
symmetry reduction** and no use of the tree contour implementation.
All have a nonsimple walk. A second implementation (`signed.py`
and `scout.py`) verifies zero successful choices among 1024×16
rotations up to simultaneous reversal and reproduces the positive
cover using signed contour segments.

## Exact signed contour reformulation for the tree case

The directed contour of a tree with chosen cyclic rotation at
each trivalent vertex traverses each edge once in each direction.
There is one orbit: inductively deleting a leaf and suppressing the
new degree-two vertex shortens a contour by a leaf excursion and no
orbits are created or destroyed. Write its circular leaf order σ.
There is a unique contour segment from each leaf v to σ(v),
following the simple tree path. A prescribed edge at a leaf can be
attached to either of the two contour segments incident there, and
its other prescribed edge must attach to the other. There are two
choices per leaf, independently, creating an undirected 2-regular
graph of segment occurrences joined by the prescribed edges.
Its components are the residual candidate circuits; S itself is
added separately.

This model contains all **unoriented** prescribed covers when all
leaves are on S: in a given cover, use its unique three turns at each
internal vertex to orient the two traversals of each tree edge.
Choose a cyclic turn orientation at one internal vertex and then
propagate over the tree, choosing each next rotation so that the
orientations of both shared edge occurrences agree with the
previous vertex. There is no consistency cycle. At a leaf, this
identifies one tree occurrence as incoming and the other as
outgoing, assigning the two physical S edges to those occurrences.
No consistency of orientation along an S circuit is required for
this lifting. A signed candidate succeeds precisely if the two
opposite traversals of each tree edge lie in distinct residual
components. Each prescribed edge is already used only once by the
residual components. A closed walk which uses no physical edge twice
also visits no vertex twice in a cubic graph: two visits would
require four distinct incident edges. Thus the criterion is both
necessary and sufficient. Restricting the leaf signs to one common
choice per oriented prescribed circuit imposes the orientable
problem and demonstrably loses solutions.

## Infinite extension of the obstruction

At a leaf v on a prescribed circuit replace v by a triangle. Two new
vertices carry the two old prescribed edges and the edge between them
is now prescribed. The third new vertex carries the old tree edge;
its two triangle edges belong to the new tree. Thus the complement
stays a spanning tree and this prescribed circuit becomes one edge
longer. Bridgelessness and simplicity are preserved.

Any orientable prescribed cover of the expanded instance would
project to one before expansion. A simple circuit crossing the three
external edges of the triangle crosses exactly two of them, and
therefore has a single exterior path; contract its internal path to
one vertex. Circuits entirely inside the triangle are dropped.
This retains one traversal of each outer directed edge and recovers
the required prescribed circuit. Conversely an unrestricted cover
lifts across each expansion: each distinct external turn occurs once,
so use the direct triangle edge for that turn, and add the triangle
as one more residual cover circuit. This independently lengthens
any prescribed circuit arbitrarily. The resulting instances have
visible reducible 3-cuts; no irreducible/girth assertion is made.

## Published comparison and a positive four-circuit subcase

The [Open Problem Garden problem](https://openproblemgarden.org/op/cycle_double_covers_containing_predefined_2_regular_subgraphs)
does **not** require orientability.
[Li, Hao, Luo and Zhang, Discrete Mathematics 348 (2025), 114515,
Theorem 1.6](https://www.sciencedirect.com/science/article/abs/pii/S0012365X25001232)
assumes floor(ε(G−E(S)) + (5/2)w(S)) ≤ 8, for cycle-space rank ε
and the count w of prescribed components. The tree case with four
circuits has value 10, outside that direct bound.

A useful corollary applies when at least three of those four prescribed
circuits are triangles: contract t prescribed triangles. The new
complement stays connected, loses two vertices and no tree edges
per contracted triangle, and has cycle-space rank 2t. Thus the
condition becomes floor(2t + (5/2)(4−t)) ≤ 8 when t=3; even if all four are triangles one may contract exactly three. An ordinary
quotient CDC preserving the remaining prescriptions lifts through
each contracted triangle by the same direct-edge turn construction,
adding each original prescribed triangle. This shows why the
literal example's unrestricted existence is also covered by published
theory plus triangle replacement. The explicit obstruction is about
orientability; no absolute priority is claimed. For the ordinary
rotation-system background see [Ellingham and Zha](https://arxiv.org/abs/0911.2713).

## Replay

    sha256sum -c SHA256SUMS
    python3 verify_darts.py
    python3 signed.py
    lean ContourFixture.lean
