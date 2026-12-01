# Eliminate two-mark heptagons without octagon restrictions

Let G be a finite simple connected cubic projective-plane core,
polyhedrally and cellularly embedded, with face degrees 5–8.
Replace an arbitrary subset of vertices by triangles, joining
original incident edges at distinct triangle vertices. Suppose no
8-, 16-, or 32-cycle exists in the resulting graph.

**Theorem.** No heptagon with exactly two marks (B2) exists.
Combining this with the unrestricted local palette reduces
possible degrees and marks to P0,P1,H0,H4,B0,B3,B4,O1,O2,O3,
where capital letters denote degrees 5,6,7,8 in order. No
adjacency restrictions are needed for this reduction.

The [unrestricted local palette](../palette/PROOF.md), `Peter-EG-RP2-Max8-Unrestricted-Palette.tar.gz`,,
SHA256 `61b43cebc17ec3aa65024a3ed86fc870eadbb8cd2a38120e70654875742f5112`,
proves that P4,P5,H3 are absent and that any remaining B2 must
have two nonconsecutive marks, each corner involving two B4
or O3 neighbors, with all four neighbors distinct. In the
induced graph on these four neighbors, every vertex must
have some cross adjacency to the other pair. This is the
only prior structural reduction needed here.

## Finite cover

Write 0 for B2 and 1,2,3,4 for its four mixed-edge neighbors
in their cyclic order, with 012 and 034 known actual
triangular facets (the two marked corners). The 4-center
edges and the two within-pair edges occur by definition.
The cross graph on two plus two seats has no isolated
vertex, so either it has two edges forming a perfect
matching, three edges (one missing), or all four edges.
There are exactly 2,4,1 possibilities respectively.
We take the full induced subgraph S for each of these
cases; not selecting every chord could otherwise
understate an intersection between primal disks.

The regular neighborhood of S caps to a sphere or projective
plane: capping cannot decrease the Euler characteristic of
the ambient projective plane, by additivity and the bound of
number of boundary circles on each complementary component's
Euler characteristic. As S is connected with five vertices
and e edges, the total number of capped boundary walks is
e−4 or e−3, respectively (Euler). This includes the two
known actual triangular facets. Every edge occurs twice in
the walks, cyclic rotation and reversal are irrelevant for
the incidence cover, and there is no immediate reversal since
each vertex of S has degree at least three. Enumerate every
multiset of allowed walks, enforcing edge multiplicities
and a single cyclic link at each selected vertex, with the
specified cyclic order at 0. This yields 23 retained
incidence families, including both orientable and
nonorientable possibilities. We do not require every listed
candidate to come from an actually embeddable S.

For each incidence family, assign each of the four seats
degree seven (with four marks) or degree eight (with three
marks), all 16 possibilities. The primal disks in S glue
along a shared edge for each adjacency. Each such edge
has a separate endpoint for each of the two occurrences
of its dual edge on boundary walks. In a fully filled
triangular facet the three edge occurrences meet in one
primal vertex. Enumerate arbitrary filled subsets of
triangular walks, necessarily filling the two known
marked corners. In each unfilled walk, the two successive
endpoint positions at a selected face are joined by a
positive-length portion of its nonshared perimeter. A
zero gap would have three selected faces incident to
one primal corner, giving a true triangular facet.
There are no additional identifications by polyhedrality
and cubicity: every vertex in two faces is on their common
edge and every vertex in three is a filled facet; a vertex
in only one face is on its own nonshared path. Thus
enumerating all positive compositions of each face's
nonshared length into these gap slots gives every actual
primal patch. The center has degree seven. Its two marked
facets provide its only marked vertices, and marks in the
other selected faces are enumerated by the prescribed
face-wise counts.

For each possible marked selected patch, exact simple-cycle
enumeration detects a core cycle of length d with m marks
such that [d+m,d+2m] meets {8,16,32}. This lifts to a simple
cycle of the required length through independent path
choices inside each replacement triangle. The exact replay
shows zero exceptions among 72,226 primal patch rows and
19,818,920 possible mark assignments (both counts include
overlaps between relaxed incidence families). The arbitrary
unselected face geometry and marks are not used. The
result is a local elimination and not a full theorem for
unrestricted 5–8 projective cores or unrestricted Erdős–Gyárfás.

## Verification

`bash check.sh` regenerates the incidence families and
serializes each primal graph and its face incidence masks
to the C++ solver. The latter exactly enumerates all simple
cycles of core length at most 32 (longer cannot shorten
under lifts), quotienting only by start vertex, reversal
and duplicate equal vertex sets of equal length. Its
recursive mark enumeration is ordinary include/exclude
with remaining incidence capacity checks; `fast.cpp`
does not depend on saved witnesses. A slower independent
Python marking/cycle solver matches all counts, and is
available via `bash check.sh --python`. The topology is
written, not Lean-certified; no priority is asserted.
