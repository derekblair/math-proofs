# A three-vertex reciprocal path in P23 has no other reciprocal bridge

Within the order-62 support-28 selected-minimal Erdős #151 reduction,
consider the exceptional degree profile (9,9,10,10), with 2 and 3 the
degree-ten exceptions. A high edge has selected codegree four. Let
P23 be their common ordinary high neighbors. This checkpoint concerns
the case where P23 has size three and induces a path, giving two
reciprocal bridges. The preceding bound D<=3 applies to all profiles of
this degree list. Here the replay excludes the possibility that some
other P group contributes a third reciprocal bridge (D=3).

There are exactly 304 degree-twin orbits of signed exception graphs
with 23 absent; signs are selected codegrees 2/3/4 on present edges.
The packet generator enumerates every such case, restricting only the
large P23 group to an induced three-vertex path and the total to three
bridges. The third bridge is allowed in any other group, and all
possible signs of the other exception edges are retained. The inherited
slot, packet and completion bounds are applied throughout. An exact
protected-chart injection for each exception filters seeds while
preserving their signs and known positive/negative adjacency.

Every reciprocal component with an edge is either a two-vertex or a
three-vertex path here. In a minimal counterexample, a three-vertex
reciprocal path cannot use the same outside common receiver at both
endpoints. In a two-vertex path its outside common receivers must be
nonadjacent, by the color extension in reciprocal-path.md, and must
be distinct since a shared receiver would form a triangle in the link
of either parent. The packet test uses these constraints only after
assigning all low receivers of the ordinary high vertices.

The two packet orders generate identical labeled seeds for each
signed configuration; the typed completions have no cap or whole
terminals and both accept the Fano positive control. p3_audit.py
independently enumerates the degree-twin orbits, then verifies
literal replay coverage. See SUMMARY.log for exact completion counts.
The case with just the two bridges in P23, the other architectures,
and Erdős #151 are not closed. The result is computer-assisted, not
Lean-verified.
