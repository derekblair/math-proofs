# Order 37 also fails for the three-port degree sequence when 16-cycles are forbidden
 
**Scoped result.** A simple bipartite graph of order 37 with exactly three
same-color degree-two vertices (ports) and every other vertex cubic has
a 4-, 8-, or 16-cycle. As in the preceding [order-35 result](../erdos-gyarfas-three-port-order35/ANALYTIC.md),
this gives a statement about the local degree sequence; it is not a proof
of the general Erdős–Gyárfás conjecture.
 
Assume no 4-, 8-, or 16-cycle. Degree sums put 19 vertices in the port
color (plus) and 18 in the other color (minus). We show that every 6-cycle
meets a port or its closed neighborhood. Suppose otherwise and take
such a clean hexagon, naming roots 0–5 cyclically with 0 plus.
 
The [layer proof for smaller orders](../erdos-gyarfas-three-port-hex-localization/PROOF.md)
applies without change to the local path rules. Each hexagon vertex
has one unique neighbor in L1. At most one edge lies in L1 and it joins
an antipodal pair, taken as roots 0 and 3 if present. L2 and L3 have unique
parents in the preceding layer. The graph induced by L2 is a matching
whose edges join adjacent root groups. If there is an L1 ear, the only
L2 children of its two endpoints are isolated within L2. Horizontal
L3 edges can run only between antipodal root groups. These restrictions
follow just from forbidding 4- and 8-cycles, not from a computational
assumption.
 
## Exact clean-hexagon completion
 
All edges touching Q or L1 are specified by the root labels, the possible
antipodal edge, and the remaining children (one L2 child at each ear-end
root, two elsewhere). For each permitted L2 matching we then attach, to
every L2 vertex, the required number of fresh L3 children to achieve
degree two if it is a port and otherwise degree three. Unique parents
prove that these children are all distinct, and the root groups fix their
color. Every displayed variable below is a count of actual vertices,
not counted with multiplicity.
 
* **No L1 ear.** L2 has six vertices in each color; let e be the size of
  its matching. The 12 plus vertices through L2 plus the 12−e new plus
  children force e≥5; trivially e≤6. If x_i is the number of edges
  between L2 root groups i and i+1, each x_i lies in 0..2,
  x_(i−1)+x_i≤2, and the cyclic sum is e. This yields exactly 18
  patterns when e=5 and three at e=6. For a fixed count pattern all
  choices of matching endpoints are equivalent by relabeling the two
  siblings at each root; port positions are nevertheless enumerated
  individually after fixing that matching. With t plus L2 ports, add
  12−e plus and 12−e−t minus L3 vertices, followed by e−5 additional
  plus and e−6+t additional minus vertices. Negative counts are
  impossible (in particular e=5 requires t≥1).
* **One L1 ear.** L2 has five vertices in each color. The 11 plus
  vertices through L2 and 10−e new plus children force e≥2. If e=2,
  all plus vertices already lie through L3. A minus L3 child at
  ear root 0 exists, because its L2 parent is horizontal-isolated
  and has degree at least two. Its only possible additional neighbors
  are the two siblings in the antipodal plus L3 group at root 3;
  using both makes a 4-cycle. Thus e≥3. The L2 edges can only join
  groups 1–2 or 4–5, with at most two edges per pair. Enumerate the
  count pairs (1,2), (2,1), (2,2). They fix the matching up to sibling
  relabeling. With t plus L2 ports, add 10−e plus and 10−e−t minus L3
  vertices, followed by e−2 additional plus and e−3+t additional
  minus vertices.
 
In both cases the surviving plus vertices in L3 and beyond number
seven without an ear and eight with an ear, independent of e. Try each
t-element subset of the plus L2 vertices, then each (3−t)-element subset
of those seven or eight later plus vertices as the remaining ports.
Earlier vertices are cubic. Once the prefix is fixed, every unspecified
edge must join a plus vertex in L3 or beyond to a minus vertex in L3 or
beyond. We permit **all** such edges, including ones that would give some
vertex a shorter route to Q than its name suggests. Enlarging this
suffix search cannot invalidate a negative result. Residual degree
requirements and exact incremental simple-path checks enforce the
claimed exclusions. A new edge closes a cycle of length ℓ precisely
when its endpoints are connected by a simple path of length ℓ−1
before adding it. The recursion chooses all possible distinct edge
targets in increasing order at a fixed minus vertex, then goes to
the next row. A refused prefix or suffix is not revisited. Reaching
the cap would report unresolved, not count as a refutation.
 
The no-ear source completes all 5,376 placement seeds over the 21
labeled matching count patterns: 4,518 under the 4/8 check and 858
under 4/8/16. The 286 all-single prefixes already have a 16-cycle.
It executes 34,666 suffix DFS nodes and 334,683 path-oracle checks,
zero completions and no cap. The ear source completes all 858
placement seeds (286 per matching count pair) using just 4/8 exclusion;
110,362 nodes, 351,866 oracle checks, zero completions and no cap.
Neither search ranges over arbitrary 37-vertex graphs.
 
## Delete ports and apply irregular Moore
 
The exact clean-hex exclusions imply every hexagon meets a port
or its neighbor. Remove the three ports and all their minus neighbors
(at most six vertices). Keep all 16 nonport plus vertices and choose
12 of the at least 12 remaining minus vertices. Each selected minus
vertex retains degree three. The resulting bipartite graph has 28
vertices, 36 edges, mean degree 18/7 and girth at least ten. The
[Alon–Hoory–Linial irregular Moore bound](https://doi.org/10.1007/S003730200002)
forces its order at least 72122/2401 > 28. This contradiction establishes
the scoped result.
 
Together with the earlier smaller-arm exclusions, every nonsingleton
arm in the original cubic h=15 two-vertex separator setup is at least
39 vertices. If there are three such arms, ambient order is at least
17+3·39=134. This excludes neither order-39 arms nor any other separator
configuration. Lean verifies the finite cleared-denominator arithmetic
only, not the graph proof or enumeration.
 
## Replay
 
    sha256sum -c SHA256SUMS
    node suffix37-ear.js | diff -u suffix37-ear.log -
    node suffix37-noear.js | diff -u suffix37-noear.log -
    lean -j 1 MooreArithmetic37.lean | diff -u MooreArithmetic37.log -
 
The Lean receipt uses Lean 4.34.1. Both Node logs include exact per-case
counts and the zero-witness/cap flags.
