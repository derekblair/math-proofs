# All partial triangle truncations of projective fullerene cores

**Theorem.** Let G be a finite simple connected cubic graph
polyhedrally and cellularly embedded in the projective plane
with only pentagonal and hexagonal faces. Replace any subset of
its vertices by triangles, with their original incident edges
attached to three distinct triangle vertices. The resulting
graph contains a simple cycle of length 8 or 16.
Neither the core order, the number and placement of truncated
vertices, nor the edge-width is bounded in the theorem.

This is a computer-assisted restricted-family theorem, not an
unrestricted Erdős–Gyárfás proof. The arithmetic and witness
enumeration are exact; neither the topology nor the implementation
of the cited exhaustive generator is Lean-certified.

## Analytic reduction

Use the lift interval from REDUCTION.md: a core cycle of length
d with m marks gives every lifted length between d+m and d+2m.
Assuming 8 and 16 absent, the face and two-face patch
analysis in that file limits the number q of marks to at most
three. Every marked vertex lies on at least two pentagons.
It further bounds the core order N by 56, 64 and 66 for q=1,
2 and 3 respectively. This is why an exhaustive search with
a fixed core order suffices even though the theorem does not
assume one.

For q=0 one may also finish directly using the support lemma in
REDUCTION.md: there are six independent pentagons, so 30
pentagon–hexagon edges. Every H has at most three P neighbors.
The total H defect, three minus the number of its P neighbors,
is 3H−30. Every far H (outside the closed neighborhood of
a chosen essential dual triangle, or every H if none exists)
is clean because there are no marks, and has three distinct
supports of defect one. Since the near neighborhood has at
most nine H, total defect is at least 3(H−9), impossible.

It remains to exhaust all compatible marks at the bounds above.

## Complete enumeration of projective quotients

The geometric dual of the given polyhedral map is a simplicial
triangulation D of the projective plane, with all vertex degrees
5 or 6. Polyhedrality gives simple dual edges; cubicity gives
triangular faces; two triangles on the same three dual vertices
would give three parallel primal edges, impossible. Its
spherical orientation double cover is a connected simple
triangulation T with all degrees 5 or 6, on n=N+2 vertices
(since D has N/2+1 vertices). The deck involution is nonidentity,
orientation-reversing, and fixes no vertex, edge or face. Its
quotient is D.

We generate the spherical maps with **Buckygen 1.1** using
`buckygen -V -S12 68`. The exhaustive fullerene generator is
described in [Brinkmann–Goedgebeur–McKay, *The Generation of
Fullerenes*](https://arxiv.org/abs/1207.7010) and distributed
on the [authors' UGent site](https://twicaagt.ugent.be/buckygen/).
Its default (non-`-d`) planar_code contains triangulations
and cyclic neighbor orders. The `-S12` option emits every
size from 12 up to 68. At least 12 sphere vertices are needed
because Euler demands 12 of degree five. With no `-o` switch,
`-V` rejects only maps with trivial *full* group, including
orientation-reversing automorphisms (source: the condition
in `got_one`, `nbtot == 1 || (oswitch && nbop == 1)`).
So no T with a deck involution can be omitted. The default
isomorphism choice cannot omit a projective quotient: any
isomorphism of the spherical map conjugates its deck involution
to a deck candidate of the chosen representative. Small
enumerations with and without `-V` provide an additional
independent check of this filtering behavior, not the reason
for its completeness.

For every even-order spherical map, fix a directed edge from
vertex zero to its first neighbor. For each possible image
directed edge whose initial vertex has the same degree, try
one reversing rotation map. An orientation-reversing map
sends the cyclic link at vertex zero to the reverse link
anchored at the image edge. That determines the images of
all its neighbors. The same rule at any new vertex, anchored
by its already mapped predecessor, determines its cyclic
link and propagates by connectivity. Reject a degree mismatch,
inconsistent edge, or duplicate image. For each resulting
permutation, check that it is an involution without fixed
vertices. Enumerate triangular faces by following consecutive
directed darts around them. Reject fixed edges or faces or
non-simplicial quotients (loops, repeated edge orbits on the
same endpoints, and repeated triangle orbits). Every eligible
deck involution of a simplicial projective dual survives these
checks. We count deck/map incidences without deduplicating
isomorphic quotients: repetitions are harmless for coverage.

## Complete mark and cycle enumeration

For each surviving quotient, form the simple cubic geometric
dual core from pairs of triangles across an edge. At each
q and N in the bounds, enumerate every q-subset of candidate
vertices lying on at least two pentagons. For each mark set,
either a single face or two adjacent faces give a lifted target
cycle (exact integer interval check), or a DFS finds a cycle.
The DFS starts from the smallest vertex of each path, never
repeats a vertex, accepts just one of the two directions, and
prunes only when the monotone lower lifted length would exceed
16 on any extension. The actual output is a simple core cycle
with its marked count in the correct interval; the analytic
lift constructs the target cycle without relying on graph
search correctness beyond the witness.

The entire `-V` run outputs 210,116 spherical maps, with
27,747,126 trivial-group maps suppressed. The search finds
1,048 valid deck/quotient incidences, of which 975 have any
eligible mark vertex. All 124 explicit DFS witnesses yield a lifted 16-cycle.
Every one of the 33,972 mark sets
retained by the analytic necessary conditions is covered:

| q | tested | single face | adjacent pair | explicit DFS cycle | unresolved |
|---|-------:|------------:|--------------:|-------------------:|-----------:|
| 1 | 2598 | 2348 | 148 | 102 | 0 |
| 2 | 11198 | 11186 | 0 | 12 | 0 |
| 3 | 20176 | 20166 | 0 | 10 | 0 |

The order-wise counts in `all-ledger.txt` are authoritative.
The independent Python `audit.py` reconstructs all mark sets
from the 975 eligible quotient records, verifies face and pair
classifications and every one of the 124 explicit simple cycle
certificates, and agrees with the order-wise ledger. The two
small enumeration ledgers agree on all reversing maps and
downstream counts through sphere order 26, with 541 total maps
without `-V` and 273 with it. These checks supplement rather
than replace the proof of coverage above.

## Replay

Run `python3 check-reduction.py` and `python3 audit.py` without
any dependencies to check the local arithmetic and verify all
packaged Mark and cycle records. To regenerate the census, use
`bash replay.sh /path/to/buckygen-1.1.zip`. The upstream source
release is not bundled; obtain it from the authors' UGent
site. The script verifies its pinned SHA-256, compiles
it and the search checker in a temporary directory, regenerates
all planar_code streams, verifies their byte hashes, compares
the exact ledgers and witness files with the saved outputs,
and runs the independent Python checks. The large planar_code
stream is not included because it is deterministic and regenerated
by this script. Upstream and proof trust boundaries are explicit:
this ledger is not a formal independent reimplementation
of Buckygen's complete generation theorem.
