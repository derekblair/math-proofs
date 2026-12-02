# Twelve unmarked vertices in a projective cubic polyhedral map

Let G be finite, simple, connected, cubic, and cellularly
embedded in the projective plane with a polyhedral
embedding. If at most twelve vertices do not lie on
original facial triangles, then G has a simple cycle of
length 4, 8, 16 or 32. This is not the general Erdős–Gyárfás
conjecture, and does not assume a bound on original order,
face size, or edge-width.

Assume the four targets absent. After the two triangle
contractions in [CONTRACTION.md](CONTRACTION.md), write u
for the original number outside facial triangles, T for
the first quotient's facial triangle count, b=u−T for the
bare count, and N for the second-core order. In that core,
U is a bare vertex, M a first-mark vertex, and S a
second-mark vertex; there are exactly T of type S. A
simple core cycle of length d with m marks M, s marks S
and k long S traversals lifts every original length in
[d+m+2s+k,d+2m+6s]. No topological steps here are claimed
to be formalized in Lean.

The [previous u≤11 result](https://github.com/derekblair/math-proofs/blob/657cee670ddc316aad636403588e53ae9b0cc190/research/eg-projective-eleven-unmarked/README.md)
and [b≤10 result](https://github.com/derekblair/math-proofs/blob/6b384d6d89203dcf02b03086e1a6f94348c1062a/research/eg-projective-bare10/PROJECTIVE.md)
reduce the new case to u=12 and either T=0,b=12 or
T=1,b=11. The simple core is cubic, so N is even. The
simple dual has F=N/2+1 vertices and 3N/2 edges and maximum
degree F−1; its simple graph edge bound gives N≥10.

## Zero second marks: topological exclusion of one face profile

The [prior zero-S density dual](PROOF.md) is replayed
by verify-sfree.py: N≤(3398/1119)b−(2790/373)χ, which
at b=12,χ=1 gives even N≤28. The retained S-free model
and endpoint-color slots are from the pinned u≤11 proof.

Two special N=14 cuts exploit intrinsic projective
topology. If every face belongs to the three states
(5,4,1,0,0), (5,5,0,0,0), (7,7,0,0,0), then F=8
and the degree sum is 42. Exactly one is a heptagon and
the other seven pentagons. The heptagon dual vertex is
universal. The apex link is one simple cycle on the
seven other vertices, by polyhedrality. Label it
0,1,…,6 around the cycle, and apex 7. Each rim vertex
has degree five, so in addition to its apex edge and
two rim edges it must have exactly two chords. The
non-rim chords form a simple 2-regular graph on seven
vertices, among the fourteen non-rim pairs.

The dual triangles are distinct: a repeated face triple
would force those same three primal faces to share their
three edges between two primal vertices, contradicting
primal simplicity. Each apex triangle consists of one
rim edge and 7. Thus the remaining seven triangles
must cover each rim edge once and chord edge twice.
apex14.py tries all 3,432 seven-chord subsets; 30
have degrees all two. There is exactly one triangle
cover, it has connected cyclic vertex links, and it gives
a cubic primal core with a Hamiltonian 14-cycle. On labeling
apex facets by (i,i+1 mod 7,7) in order, then labeling
the non-apex facets 7–13 in lexicographic order, one such
cycle is 0,6,5,13,10,1,2,12,9,8,3,4,11,7,0. Since
there are exactly two M vertices, its short lift through
both triangles has length 16. An independent program,
independent-n14.py, enumerates the same covers, expands
both marks for every compatible placement, and finds
a literal C8 in all seven. Thus at most seven of the
eight core faces can belong to the three listed states.
No graph-order census is used.

The other N=14 obstruction is a degree pattern: six
pentagons and two hexagons. The two dual high vertices
have degree six on eight total vertices. If nonadjacent,
they each contact all six lower vertices. If adjacent,
each omits one lower vertex, and the omitted vertices
are either the same or distinct. Normalize these choices
by relabeling the six lower vertices. In each case
hex14.py enumerates the edges among the six remaining
vertices with necessary degrees. The 70, 12 and 31
cases respectively admit no distinct triangular facets
covering each edge twice. This search uses only 113
simple candidate dual graphs and no preexisting graph
census. By degree sum 42, an eight-face second core
whose states are all pentagons or hexagons would have
exactly that degree pattern; hence at most seven of its
faces have degrees five or six.

### Exact capacities for sets of contact ports

At zero-S orders 18,20,22,24,26, the proof also uses a
stronger per-face slot count. For each palette f and any
subset L of the six unordered endpoint-color pairs, let J
be the neighbor states whose compatible contacts with f
can use only pairs in L (including fully incompatible
states). A particular f face has at most C(c,L) adjacent
J faces, where c is its color count vector and C(c,L) is
the maximum number of L edges in one cyclic word with
those counts. Indeed each such neighbor consumes a
distinct slot. As before, at most F−1−d_f other faces
are nonneighbors, and include the chosen face itself if
its state belongs to J. This gives
Σ_{g∈J}x_g +(d_f+1−C(c,L))p_f ≤ F+[f∈J].
Capacity is computed exactly by fixing one positive-count
first color, rotating each candidate word to start there,
and recursively choosing each next color from the
remaining counts. The final transition closes one cycle.
This does not relax to a disconnected transport. The
independent subset-oracle.py checks the endpoint and
long-flag logic by ordered labels and compares the
capacity against direct cyclic words, including an
example where a disconnected transport overestimates.
The same orders use the necessary face bounds u_f≤b
and m_f≤N−b, since each face has a simple boundary.

## Exactly one second mark: cap and color-slot constraints

When T=1, the core has one S and all faces are simple,
so each contains at most one S. Remove finite face
variables with larger S count and stars with such short
sectors. Do not restrict distinct S-containing sectors
of one star, and do not suppress any remaining
degree-nine wildcard. The aggregate tail has at most
one S incidence per face, and the total S incidence
over all faces (including tail) is three. At b=11,
χ=1, verify-cap-one.py verifies the exact cap-free
dual certificate N≤3798/145, so even N≤26. The left
coefficient of χ in the original Euler row becomes
right-hand side 6; the bare incidence and star count
right-hand sides are 33 and 11. All cut rows are
necessary for the same reasons as in the pinned
crossing-contact proof.

At fixed N, no tail is needed: every face degree is at
most F−1. Keep exact total S incidence three, and
extend the simple-dual endpoint-color capacity
from the prior zero-S proof to all three colors.
Specifically, choose a face state f and color i.
A state g unable to meet f on an edge avoiding color i
belongs to J. Every actual J neighbor of a fixed f
face must use an edge touching an i vertex of f.
There are at most 2 c_i(f) such edges. Its d_f neighbors
are distinct, leaving at most F−1−d_f nonneighbors
besides the chosen face itself. With p_f the binary
presence of f, this gives the necessary row
Σ_{g∈J}x_g +(d_f+1−2c_i(f))p_f ≤ F+[f∈J].
The p_f=0 branch is trivial. The endpoint test enumerates
all unordered U/M/S counts on the two shared endpoints
with no i, and all feasible allocations of long flags
at S endpoints. The union boundary is simple by
polyhedrality. Sharing two faces retains the shared
tips once and complements the long flag if neither
of the old tips' flags was long, as in the original
pair test. This is a conservative compatibility test.

## Replay

All fixed-order integer branches are discharged by
exact Farkas contradictions. Python replay does not use
a numerical optimizer. The full pinned replay is python3 check.py; individual commands:
- python3 verify-sfree.py and python3 verify-cap-one.py
- python3 apex14.py, python3 independent-n14.py and python3 hex14.py
- python3 port-oracle.py and python3 subset-oracle.py
- python3 verify-zero.py and python3 verify-one.py

Topology is proved on paper;
the unrestricted conjecture remains open.
