# Three ordinary common high neighbors cannot induce exactly one edge

Within the order-62 support-28 selected-minimal Erdős #151 reduction
and exceptional degree profile (9,9,10,10), let P23 be the common
ordinary high neighbors of the two degree-ten exceptions. A high
edge has selected codegree four. This checkpoint excludes three
vertices in P23 with exactly one induced edge (one reciprocal bridge).
The preceding global bound D<=3 on reciprocal bridges applies. The
packet search sets |P23|=3 and its bridge count exactly one, and allows
any position for the remaining zero, one, or two bridges and every
signed nonadjacent exception graph.

Every reciprocal component with an edge is a two-vertex path in this
scope: P23 has only one edge, and each other P group touches a
degree-nine parent, whose protected link has at most one edge among
its high slots. In an edge-minimal counterexample the two external
common receivers of such a path cannot be adjacent (reciprocal-path.md).
They are distinct because a receiver touching both endpoints would
make a triangle in either parent's chart. The packet filter applies
these necessary constraints when both endpoint receivers are known;
in a surviving seed, every exception's known neighbors then inject
into one of its compatible protected link charts, preserving signed
slots and known adjacency/nonadjacency.

Both packet orders enumerate identical labeled seeds and both exact
completion modes give zero cap and whole-terminal counts for each
signed configuration. Fano is accepted in both as a positive
control. Independent Python orbit audit and exact workload counts
are in SUMMARY.log. Other P23 architectures require their own
proof. This is computer-assisted, not Lean-verified.
