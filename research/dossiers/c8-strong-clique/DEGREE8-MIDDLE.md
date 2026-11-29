# Degree 8: three and two old vertices

This extends [DEGREE8-PARTIAL.md](DEGREE8-PARTIAL.md). A
degree-8 violation needs at least 36 H-edges. The matching
reduction gives a maximum-cardinality Tutte–Berge minimizer
U and an interior component index budget d=7-|U|. This
packet closes d=4 and d=5 by paper and exact finite checks.
It does not claim the full degree-8 result or a Lean proof.

## Two old vertices (d=5)

The interior edge floor is 20. A single positive component
of index at most four cannot reach 20 by the earlier caps.
At index five the rooted safe-bridge census gives 7,869
hereditarily admissible graphs at order eleven and edge
floor 20, and none is factor-critical.

In a split, a positive index-three component has at most
12 H-edges by the seven-vertex port bound. The only partitions
of positive indices that can reach 20 are 4+1, 3+2, 2+2+1 and
2+2 (with both complete in the last case). A 2+2+1 case needs
a five-vertex component with at least nine edges, which
cannot coexist with its triangle by DEGREE10-PARTIAL.
The 2+2 case is covered by the pair test below.

For 4+1, the order-nine component needs at least 17 edges.
The three rooted factor-critical charts have 17,17,18
edges; none permits ambient contact masks from a triangle.
For 3+2, the seven-vertex component needs at least ten edges.
If it has at least 13, the prior port bound forbids any
disjoint H-edge. Otherwise the five-vertex component must
have at least eight edges, so its only possible shapes are
K5, K5 minus one edge or either of the two shapes with two
edges deleted. All 505 required first-chart and
second-shape tests are zero (the log additionally records
harmless cases with first-chart edge count at least 13).

These exact contact tests retain only internal H-edges and
ambient cross-edges. For each second-component H-edge, the
union of its endpoint contact masks must cover every first
component H-edge. Keep the degree cap and reject every C8.
This is a relaxation of the actual G-completion problem.

## Three old vertices (d=4)

The interior edge floor is 12. A split 3+1 has an order-seven
factor-critical component with at least nine edges. All 411
census charts have zero completions with the triangle.
A split 2+2 uses the 42 unordered pairs of five-vertex
factor-critical charts with total at least 12 edges. The
bridge-clause C8 test finds zero cross completions. For
2+1+1 the order-five component has at least six edges;
the earlier tests, taken together, rule out its coexistence
with a triangle at C=6 and C≥7. Four triangles contain
the forbidden triple of triangles already checked.
No partition of smaller total index reaches 12 unless it
is already included in these tests.

With one positive component J at order seven and C≥13,
the port bound forbids a disjoint H-edge and caps each
external vertex's contacts in J by five. The isolated
vertices of H[I] have no H-edge into J, so only the three
olds can contribute further H-edges. Because K6 in H
is forbidden, C≤20, and the edge count is at most
C+3*5≤35. At C=12 the incident-edge identity forces each
old to have eight exterior H-neighbors and no ambient old
edges. The length 4,5,6 path test from DEGREE9-OLD-AND-PORTS
leaves one J chart out of 82. The simultaneous three-old
projection below excludes that chart. A smaller positive
component cannot reach the floor.

With a single J at order nine, the rooted enumeration gives
64 factor-critical charts (13,16,16,11,5,2,1 at
C=12,...,18). For each chart enumerate the ambient old
graph M and the old H-edge losses b. If m=|E(M)| then pad
the actual nonnegative slack to total C-12-m-b, enumerating
all such vectors. This follows from
|E(H)| = 24-m-b-sum r_x+C. For each old x enumerate all
ambient contacts A_x into J, retaining only the given
internal J edges, all M edges and those contacts. When xy
is an old H-edge, A_x union A_y covers J. For each old
retain the necessary minimum of 8-d_M(x)-r_x-|A_x|
distinct peripheral H-neighbors, if positive. Each has
its own H-spoke and an ambient J mask covering J together
with A_x. Allow repeated masks on distinct vertices.

For a missing xy with both peripheral stocks positive,
an actual graph supplies either a shared peripheral vertex
true at at least one end, or two exclusive neighbors
with a forced bridge. These are the exact two branches
in DEGREE8-PARTIAL. Each local test only retains an actual
subgraph, and no choices for different roots need to
match. The solver rejects every chart for order nine and
the remaining chart for order seven.

## Replay

Use the sources with assertions enabled.

```sh
c++ -O3 -std=c++17 component_degree8_middle.cpp -o /tmp/c8-mid
c++ -O3 -std=c++20 split_degree8_middle.cpp -o /tmp/c8-split
c++ -O3 -std=c++17 split55_degree8.cpp -o /tmp/c8-split55
c++ -O3 -std=c++17 seven_ports_degree8.cpp -o /tmp/c8-7ports
c++ -O3 -std=c++17 three_old_degree8.cpp -o /tmp/c8-3old
/tmp/c8-mid 5 20
/tmp/c8-mid 4 17 >/tmp/c8-9d5
/tmp/c8-mid 3 10 >/tmp/c8-7d5
/tmp/c8-split 9 3 20 </tmp/c8-9d5
/tmp/c8-split 7 5 20 </tmp/c8-7d5 | sort | uniq -c
/tmp/c8-mid 3 9 >/tmp/c8-7d4
/tmp/c8-split 7 3 12 </tmp/c8-7d4 | sort | uniq -c
/tmp/c8-split55
/tmp/c8-mid 4 12 >/tmp/c8-9d4
/tmp/c8-3old 9 </tmp/c8-9d4
/tmp/c8-7ports </tmp/c8-7d4 | tee /tmp/c8-7left
grep '^FC' /tmp/c8-7left | /tmp/c8-3old 7
```

[Exact output](degree8-middle.log). The remaining degree-8
cases are seven olds and six olds with an interior triangle,
after the [four-old closure](DEGREE8-FOUR-OLD.md). The existing degree-9 theorem is unchanged.
