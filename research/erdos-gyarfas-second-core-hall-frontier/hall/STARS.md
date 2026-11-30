# Exact bare-corner charge and two stronger small-bare theorems

Let G be a finite connected simple cubic graph polyhedrally
cellularly embedded in a closed connected surface of Euler
characteristic χ. Use the [two contractions](CONTRACTION.md).
Let b be the number of bare vertices in the second core: these
are original vertices outside facial triangles at both steps.
If the original G avoids simple cycles of lengths 4, 8, 16 and
32, then the order N of its second core satisfies
\[
 33N\le282b-390\chi.
\]
It follows (with the exact small census below) that G must
contain one of those four cycle lengths on the projective
plane with b≤3, or on either χ=0 surface with b≤2. These
claims are independent of original order and of the number
of first and second marked modules. They do not cover
arbitrary b or the general conjecture.

## Cycle notation, and previously established charge

Vertices of the second core are U (bare), M (one contraction,
module order 3) and S (two contractions, module order 7).
The incident edge at an S corresponding to the unmarked
port of its first-core triangle is distinguished. The
corner using its other two incident edges is long.
There is one long and two short corners. For a simple
second-core d-cycle with type counts (u,m,s) and k long
corners, where u+m+s=d, every original length in
\[
 [d+m+2s+k,\ d+2m+6s]
\]
occurs. In particular a second-core facial triangle with no S
is impossible: such a triangle would have been unchanged
from the first core, and therefore itself contracted.
The second contraction is simple, cubic, polyhedral and
cellular by the proof linked above, which uses the absence of
original C8 to rule out new parallel edges.

The [preceding degree-and-contact count](PREVIOUS.md) shows that
all clean faces of sizes 5 through 8 (containing no U) are
collectively vertex-disjoint. There are no clean triangles
or squares. For a dirty face F of degree d, let R_d be its
positive residual in integer units; the list at d=3,4,5,6,7,8 is
\(252,198,168,114,84,30\) and all larger degrees have zero.
Assign \(R_d/u\) to each one of its u bare vertices. The same
count already proves
\[
 33N\le-390\chi+\sum_{F\text{ dirty}}R_{\deg F}.
\]
We strengthen only the bare-corner estimate, not its global
conversion.

## Exact star envelope

At a bare vertex the three distinct incident faces form a
disk. Label the three neighbors in cyclic order a,b,c,
each U, M, or S. The three faces meet respectively the
two spokes with endpoints (a,b), (b,c), and (c,a).
Cubicity and polyhedrality imply that the faces share no
other edges or vertices; their pairwise intersections are
exactly those spokes. The union of two of the faces has a
simple cycle of length d_i+d_j−2; this retains the bare
center and their common spoke endpoint once each. The
union of all three has a simple cycle of length
d_1+d_2+d_3−6, which drops the bare center and retains
the three spoke endpoints once each. They are disks by
gluing along one edge (pair) or two consecutive edges
(third face), with no additional identifications.

For every sector choose a degree d=3..8, a feasible
face type (u,m,s,k) and a long/short flag at each of its
two spoke endpoints that is S. These flags must be
counted among its k total long corners; the remaining
s−number of S endpoints have unknown individual flags.
The bare center and its endpoint types must fit the
specified counts. Discard the face if its original-cycle
interval hits a target, or if d=3 and s=0. Also allow a
single wildcard state for each endpoint type pair,
representing a zero-rate face of length at least nine.
Constraints involving a wildcard are omitted: this is an
overapproximation valid for an upper charge bound, while
constraints on two specified neighboring faces are kept.

When two sectors merge across a spoke with S endpoint,
their two former corners there are distinct and share
the spoke. They cannot both be long. The new corner is
long precisely when both former corners were short:
the three port pairs are precisely the three corners.
Hence the long-count update is \(1-2(f_1+f_2)\), where
f_i∈{0,1} are the old long flags at the endpoint.
M and U endpoints need no correction. In the pair
test subtract one copy of the bare center and the
shared endpoint from the face-type sum. In the triple
test remove all three copies of the bare center and
one copy of each spoke endpoint. Apply the long-count
correction at each merged S endpoint, and reject any
resulting boundary whose interval hits a target.

This enumerates a superset of every possible bare star.
The exact rational replay examines 1,264,837 ordered
stars, of which 34,235 pass pair tests and 25,401 also
pass the triple test. The maximum charge is 282,
achieved only by the three cyclic permutations of the
following abstract star: all spoke endpoints are M,
one incident hexagon UM²S³ has all its S corners long,
and two incident heptagons UM³S³ each have all S corners
long. This describes a local extremum, not a global
realizability claim. Every bare vertex therefore
receives ≤282, proving the order bound. In particular
the original order also satisfies
\[
 |V(G)|\le7N-6b\le(592b-910\chi)/11 ,
\]
because the bare modules have order one, not seven.

## Small second-core consequences

For RP² and b=3, the order bound is \(N≤456/33<14\).
A simple cubic nonempty graph has even order. Its simple
dual triangulation has \(F=1+N/2\) vertices and 3F−3
edges, and simplicity forces F≥6. Thus N is 10 or 12.
The smaller b cases follow from the preceding packet.

For χ=0 and b=2, \(N≤564/33<18\). The simple dual
has \(F=N/2\) vertices and 3F edges, hence F≥7. Thus N
is 14 or 16, giving the dual K7 or K8 minus four edges.
The smaller b cases are already covered. This argument
does not require determining orientability; it applies
simultaneously to the torus and Klein bottle.

For the projective case the dual graphs are K6 or
K7 minus three edges, and the five missing-edge graphs
up to relabelling are the same as in the earlier packet.
For χ=0, generate the eleven missing-edge graphs of
size four on eight vertices by taking the least remaining
labelled edge subset and deleting its orbit under all
vertex permutations. For each graph enumerate sets
of triangular triples covering every edge twice, and
retain those with one cyclic link at every vertex. A
duplicate facial triple is impossible on a connected
surface of χ≤1: the two triangular disks would fill
an embedded sphere along their common boundary. Vertex
links and Euler guarantee all recorded complexes are
triangulations of the relevant closed surface type, and
only an overapproximation would be needed. Relabel by
the permutations preserving the missing-edge graph.

Each resulting core is tested for every b-subset of
bare positions and every S subset of the other vertices,
with the remaining vertices M. Reject if any facial
cycle has no value of k in [0,s] avoiding all four
target lengths (including the no-S triangle condition).
For remaining supports, enumerate all nonfacial simple
cycles and apply the same test. We do not need consistency
of k between cycles: every support is rejected even
with k allowed to vary independently. Four projective
map representatives leave 14 face-compatible supports
and none cycle-compatible. One χ=0 K7 map and thirteen
K8-minus-four maps leave 1,375 face-compatible supports
and none cycle-compatible. The exact results establish
both stated theorems.

Topology is proved in writing, not formally in Lean.
The finite arithmetic and census replay with Python.
