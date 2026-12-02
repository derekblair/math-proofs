# All partial truncations of projective 5/6/7 cores with no pentagon marks

**Theorem.** Let G be finite, simple, connected and cubic,
polyhedrally and cellularly embedded in the projective plane.
Suppose all core faces have sizes 5, 6 or 7. Mark an arbitrary
subset of vertices that do not lie on any pentagonal face, and
replace each mark by a triangle with three distinct attachment
vertices for its original incident edges. The resulting graph
has a simple cycle of length 8, 16, or 32. There is no bound
on the number or adjacency of heptagons, the number of marked
vertices, core order, or edge-width.

This is a restricted-family result, not the unrestricted
Erdős–Gyárfás conjecture. The finite cases here use exact
combinatorial enumeration; the geometry is written, not
Lean-verified. For the zero-mark case use the pinned
unmarked theorem cited in PALETTE.md.

## Set-up and reduction to B2

A core cycle of length d meeting m marks gives simple
cycles of every length between d+m and d+2m by independent
triangle paths. Assume none of 8, 16, 32 occur. The face
and shared-edge palette is in PALETTE.md. Here all
pentagons are P0 since marks avoid pentagons. The possible
other types are H0,H3,H4 and B0,B2,B3,B4, with letter
denoting length 6 or 7 and subscript the count of marks.

TRIANGLE-FREE.md's H3 elimination actually applies with
arbitrary heptagon adjacency when no pentagon carries a
mark. An H3 would have six distinct cyclic B4 neighbors.
A three-neighbor chain with no endpoint chord gives a
four-face disk whose boundary lifts 32. If all
distance-two chords are present, the center and its B4
ring saturate the seven-vertex projective edge bound. A
triangulation of the ring complement is impossible, as
verified in the companion proof. Thus H3 is absent.

If B2 is also absent, the only marked types H4,B3,B4
cannot meet unmarked types P0,H0,B0. Dual connectedness
and the existence of pentagons then imply there are no
marked faces. It suffices to rule out B2.

## The four mixed neighbors and their cross edges

A B2 face has no permitted double-marked edge, so its
two marked corners are separated. The two edges at
each marked corner are mixed and must meet B4 (P1
does not occur). This gives four mutually distinct B4
neighbors because the dual is simple. Label them 1,2,3,4
in cyclic order around B2, labeled 0, so that 012
and 034 are actual triangular dual faces (the two
marked corners). In the B4 neighbor graph we therefore
have edges 12 and 34, the two forced pairs.

If a vertex of one pair sees neither vertex of the other
pair, select it and both vertices of that other pair,
along with 0. The three corresponding faces of the
original facial triangle first make a disk; the
fourth is a leaf, glued to 0 at a single edge. Cubicity
prevents any additional common vertex without an additional
common edge. The resulting simple boundary has length
(4\cdot7-2\cdot4=20). The four selected faces contain
14 mark incidences; the three edges joining B2 to B4
remove three, and the other shared edge at most two.
Thus the boundary has between 9 and 11 marks, and lifts
to length 32. The formula counts each boundary vertex once
and each interior vertex zero (a vertex in three
selected faces is subtracted along three internal edges).

Hence the bipartite cross graph between the two pairs
has no isolated point. Its number of edges is two, three,
or four. In the first two cases some vertex has exactly
one cross neighbor. Select that vertex and the opposite
pair, together with 0. The selected dual subgraph is
K4 minus an edge, with two triangles through 0: one
is the forced facial triangle, the other uses the
single cross edge. The latter may be facial,
nonfacial contractible, or essential.

The contractible case is ruled out by the exact collar
check below. If it is facial, its three primal disks
glue into a disk. If essential, they glue into a
Möbius band with a single simple boundary. In fact
their pairwise shared edges are disjoint inside each
face: if any two touched at a vertex, it would be
a common corner of all three faces, making the dual
triangle facial. The union is then a regular band on
the essential dual triangle. In either case the fourth
primal face glues along precisely the two edges of
the original forced facial triangle that it shares
with the other selected faces. These are consecutive
boundary edges of the disk or band: the two chosen
faces already meeting there share a primal endpoint at
the forced corner, and the missing sector is exactly
the fourth face. There can be no extra vertex
intersection by cubicity and polyhedrality. Gluing a
disk along that simple boundary path preserves a
single simple boundary, disk or Möbius. Its length is
(28-2\cdot5=18) and it has 14 mark incidences less
three mixed-center endpoints and at most four other,
so its mark count is 7 through 11 and it lifts 32.
This excludes both two- and three-cross-edge cases.

The only remaining graph on the four B4 is K4; together
with 0 it gives an embedded K5. This case is separately
exhausted below.

## Mixed contractible collar check

For a contractible nonfacial dual triangle with face
types B2,B4,B4, lift to the sphere and consider the
two sides of one lifted triangle. At a boundary vertex of
the dual triangle let r_i and s_i be its numbers of
interior neighbors on the two sides, consecutively
listed for three boundary vertices. Then r_i,s_i
are positive and r_i+s_i=7−2=5. Each side has at least
six total attachments: with m interior vertices and
S attachments, disk Euler gives 3m−S interior-only
edges, at most 3m−6 since m>=3 (all interior vertices
have degree >=5). At width S=6 the maximal planar
interior has triangular outer face, so each of the
three attachment counts is at most three. A side has
at most one vertex with exactly one attachment:
two such vertices force a common facial third on all
three boundary edges, so the three faces fill the disk
and give its interior vertex degree three.

For a side, the triangles touching the three boundary
vertices form a primal collar cycle of length S. Each
boundary dual edge gives its facial third triangle on
that side, a primal vertex; across a boundary dual
vertex with r_i attachments the successive incident
triangles give a path between the two corresponding
rung endpoints of length r_i. The two collars are
joined by three rungs dual to the original three
boundary dual edges. The two collar cycles and their
vertices remain distinct after projection to the
projective plane. Indeed the two local sides of a
contractible triangle continue around it; the two
lifts are disjoint, and an edge between two of its
three original boundary vertices already lifts along
those two triangles, not between them. A collar
triangle with exactly one boundary vertex projects
into a unique incident corner of that vertex; with
two boundary vertices it projects to the facial
third along their boundary edge on its own side.
Thus no identifications arise between the collar
vertices or the rung endpoints. This is the
contractible-collar construction also used in the
unmarked companion proof.

All three selected primal seven-face boundaries occur
in this two-collar, three-rung graph. Each uses
the two adjacent rungs and the corresponding sector
arc on each side, of total length r_i+s_i+2=7.
The two rungs around face 0 are both mixed; impose
mark counts 2,4,4 on the three face boundaries.
The graph has exactly 15 vertices, since the collar
lengths sum to 15. `collars.py` checks all allowable
sizes and mark assignments, considering the two
collars and the twelve simple cycles given by any
pair of distinct rungs and the two arc choices on
each collar. None avoid the target lift intervals.
The script verifies bits for all candidate face
counts and mixed endpoints, not a sample.
The check also allows realizations that need not
come from a graph, strengthening the exclusion.

## K5 geometry and exact region classification

Here the five selected dual vertices induce K5, and
its embedding in the projective plane is cellular.
To justify cellularity, take a regular neighborhood
of the embedded K5. Capping its b boundary components
gives a closed surface of Euler characteristic at
least that of the projective plane, namely one:
each component of the complement has Euler
characteristic at most its number of boundary
components, with equality only for a disk. The
capped surface cannot be a sphere since K5 has
ten edges on five vertices and is not planar.
Thus its Euler characteristic is exactly one,
so equality requires all complement components
to be disks.

Euler gives six K5 regions with total facial walk
length 20, and every region length is at least
three (no loops, parallel edges, or immediate
reversal at a degree-four vertex). Therefore the
only face-length multisets are four triangles
plus two quadrilaterals, or five triangles plus
one pentagon. Each facial walk is simple: if
a vertex repeats, the walk splits into two
nonempty closed subwalks of length at least
three (again no immediate reversal), requiring
length at least six. Nor may two faces have
the same cyclic boundary: at any boundary
vertex they would use the same unordered pair
of adjacent seats twice in a four-seat link.

The central order 1234 and the two forced
faces 012 and 034 are known. Enumerate the
above two pattern types from all simple
cycles of the labeled K5, with each edge
incident to two faces and each vertex link
a four-cycle. This is a necessary incidence
enumeration, so need not independently prove
embeddability of every survivor. It yields
exactly the following three region families:
```
012 01324 023 034 124 134
012 014 02413 034 123 234
012 014 023 034 1243 1324
```
The exact `k5-incidence.py` checks the full
enumeration. As independent corroboration
`k5-embed.py` enumerates rotation systems with
signed edges. Fix orientation at vertex 0
with cyclic order 1234, and flip local
orientations to make its four incident edges
untwisted. Test the six possible rotations
at each other vertex and all 64 twist
assignments on the other edges (discard the
all-untwisted orientable case). Boundary
tracing keeps the next seat according to
the current side and flips side on a twisted
edge; the reverse traversal is identified
by reversing the dart and changing side,
also accounting for the twist. That second,
topological enumeration yields the same
three region families and is not required
for completeness of the first.

## K5 primal patch and all marks

Some triangular regions are actual facial
triangles of the full dual (certainly 012
and 034); designate these filled. In the
primal patch each such region contributes
one interior vertex, common to the three
selected faces. At a corner of an unfilled
region, the neighboring two K5 internal
edges along the corresponding selected
face have a nonshared boundary path of
positive length between them. If the
gap were zero, the two shared edges would
have a common primal vertex, and the three
corresponding dual faces would form a
filled triangular region. At each selected
face there are exactly four shared edges
(to the other K5 vertices) and a total of
three nonshared edges, as its degree is
seven. Thus the positive corner gaps at
its unfilled corners are compositions of
three; the filled corner gaps are zero.
Enumerating all choices of filled
triangles and all such compositions is
exhaustive.

For an unfilled region, give each
boundary dual edge one primal endpoint on
that side, joining successive endpoints
by the corner path of the selected face
with the chosen length. For a filled
triangle all its endpoint labels are the
single corresponding interior vertex.
Finally join the two endpoints of each
dual edge by its shared primal edge. This
models all selected faces and their
connections exactly: a primal vertex
incident to one selected face is internal
to a nonshared path; one incident to two
is an endpoint of one shared edge; one
incident to three is one filled dual
triangle. The cubic and polyhedral
hypotheses ensure no other vertex
identifications. Every computed simple
cycle of this patch is therefore a
simple cycle of the actual core (though
the enumeration may include patch
patterns not extendible to full cores).

The two forced triangles mark exactly
two distinct vertices on face 0. All
other face-0 vertices must be unmarked.
The four remaining face boundaries
each contain exactly four marks. The
enumeration `k5-patch.py` builds each
patch, lists all simple cycles by a
vertex-mask DFS, and tests every
compatible binary assignment against
the lift interval. There are (63+63+10=136)
patch candidates and (2358+2358+260=4976)
compatible mark assignments. None avoids
the three target lengths. This exhausts
the K5 case, finishes the B2 elimination,
and proves the theorem.

## Replay

Run `bash check.sh`. All checkers are
standalone exact integers. The smaller
prior palette and H3 check are also
bundled; the separate unmarked theorem
is pinned by hash in PALETTE.md. No
data from a graph census is assumed.
