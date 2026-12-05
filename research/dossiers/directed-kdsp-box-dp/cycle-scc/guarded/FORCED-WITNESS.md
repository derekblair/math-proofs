# A unique bad witness for unicyclic shortest-support overlap

The previous [inflation family](../inflation/ARBITRARY-SCC.md) has
arbitrarily large entangled event SCCs, but its designated witness
can be avoided. This addendum makes that witness **unique** using
eight attached leaf demands. In the resulting 12-demand problem,
the original shortest-support overlap graph is a four-cycle with
two leaves at each cycle vertex. For every integer L >= 1, the
unique disjoint tuple has a 45+L-event SCC on its four core demands.
Each clipped core support still admits both native cross-port
reachability directions.

This refutes a favorable-witness escape from the one-edge
directional-separation rule for **unicyclic overlap with leaves**,
even with the number of demands fixed. It does not refute the
same favorable-witness claim for a pure four-cycle, or a general
algorithm using other rules. No runtime lower bound is asserted.

## Forcing gadget

Start with any inflated fixture and its four designated core
paths. An alternative departure is a native support arc leaving
a vertex on that label's designated path other than its next arc.
The fixture has exactly two distinct departure tails per core
label. Before inflation they are the source and one private
interior vertex; these tails remain unchanged by inflation.
Serial clone arcs are themselves on the designated path, and
clones used by the other owner are off that owner's designated
path. Thus there are always eight groups of alternative arcs,
grouped by their unique owner and common tail.

Let S be four more than the largest group size. Scale all old
arc lengths by S. For each alternative u to v of old weight w,
replace its scaled arc by u to g to v, with distinct new guard
g and weights 1 and Sw-1. For a group with common tail u, make
one new demand: a private source, all that group's guards in
some order, and a private target, joined as one unit-weight
chain. These new chain arcs are the only other connections.

Every original walk between original vertices corresponds to
a walk in the unmodified graph with length multiplied by S.
If it travels along one or more new guard links before exiting
to an old vertex v, collapse the whole guard run back to the
old departure u to v that owns its exit. All guards in that
run have the same tail u. Thus the traversal costs strictly
more than the corresponding old arc, and no shortest old
path uses a guard link. A leaf source is unreachable from old
vertices and a leaf target is a sink. All old distances among
old vertices scale exactly. In particular each guard belongs
to exactly its original arc owner among the old labels, because
all original arcs of the fixture are singly owned and any old
shortest path through a guard consumes its subdivided arc.

For a new demand, any detour off its chain before its target
must enter an old vertex across an arc of weight at least S-1.
That exceeds the total length of the new chain. Its exact
shortest support is the chain, and that path is forced. Guards
of different groups are distinct, and each guard is shared with
exactly one core label. This proves the stated overlap graph.

A core path differing from its designated path has a first
alternative departure. Every such arc now contains a guard
occupied by a forced leaf demand. The old designated paths
do not use guards, so the full tuple is both feasible and
unique. All original native paths lift through the subdivisions
inside their original support. In particular the certified
cross-port connections inside the clipped core supports are
not deleted (their use by a disjoint tuple is a different
question). The old seam levels all scale by the common S.
New events visited by leaves share no designated core path
vertex, so the original SCC stays unchanged and disconnected
from these new events in the precedence graph.

## Replay

The standard-library verifier checks exact old distances, old
and new support arcs, the full overlap graph, and that only
the declared designated successors are available to a core
label after guards are forbidden. The parent verifier checks
the underlying entangled core SCC and clipped directions:

    python3 ../inflation/inflate.py ../clipped-strong.json 1000 > /tmp/core.json
    python3 ../inflation/verify_inflated.py /tmp/core.json --single
    python3 force.py /tmp/core.json

Replayed L=1,2,10,100,1000; the largest case has 2,126 vertices,
5,263 arcs, 12 labels, and a forced core SCC of size 1,045.
This is a paper theorem with exact computations, not an
end-to-end Lean formalization.

## No individually mandatory shared vertices: a 20-demand strengthening

Individual shortest-path dominators are not enough to remove the
obstruction. To see this, give each of the eight new guard demands A
an extra private escape between its terminals through two new
vertices x,y, at exactly the original chain length. Use edge weights
1, 1, and (original chain length minus 2), all positive. Add a
fresh demand B that can use x or y via two unit arcs. Its only
shortest routes choose one of those sites. The new sources have no
incoming arcs and the new targets are sinks. There are no routes
from core vertices into an escape: its entries are exclusively from
the two auxiliary private sources. This preserves every exact core
support and the already scaled core distances.

Each A now has exactly two shortest routes, one on the guards
and one through both x and y. The escape and every route for B
intersect, so even though the guards are individually avoidable,
every **jointly disjoint** tuple forces A to take all of them.
Demand B can choose either site independently in each group.
The core paths are therefore the same in all 256 feasible
tuples. The overlap graph is still unicyclic, with eight
length-two branches attached to the core four-cycle. Every
shared vertex is individually avoidable by every label having
it in its support: old core seam sites have this property in
the 64-vertex fixture (verified by exact shortest path counts),
and all old routes avoiding a site lift through inflation.
The guards are avoided by the core's designated paths and by
A's escape; x and y are avoidable by at least one route of B
and by A's guard route. The core SCC and clipped directions
are unchanged for every jointly disjoint tuple.

This rules out resolving the example just by deleting vertices
individually forced on some demand's shortest paths (even a
first round has nothing to delete). It does not rule out joint
reasoning over adjacent demand pairs, which would recognize the
new A/B constraint, or any method outside the stated rule.

Run `python3 no_mandatory.py /tmp/core.json` on a generated
inflated core. The checker recomputes exact supports, verifies
the complete overlap graph and counts shortest routes through
each shared vertex. Replays at L=1,2,10,100,1000 passed, with
2,158 vertices and 5,319 arcs in the largest test.
