# Remaining pentagons: complete classification of triangle-free clusters

Use the preceding third-core reduction and assume absence of original
4-, 8-, 16-, 32-, and 64-cycles. Write P0 for a pentagonal core face
with all vertices ordinary, and P1 for one with one first-round
mark. Adjacent P0 faces give an original 8-cycle, so are impossible.
The dual induced subgraph on these two pentagon types is called the
remaining pentagon graph. No claim is made about charge transfer
through its other neighbors.

## Every component is bounded

On an induced path of these faces, any consecutive run of r faces
forms a disk with simple boundary. In a cubic map, pairs of faces
meeting at a vertex necessarily share an edge, so nonconsecutive
faces of an induced path are disjoint. The core boundary length
is l=5r-2(r-1)=2+3r. The number k of boundary marks is the number
of P1 faces less the number of shared edges containing a marked
endpoint. Such a marked edge requires two P1 faces. Two
consecutive shared edges cannot both be marked: their middle face
has only one mark, so at that vertex all three faces are incident
and the two outer faces would be adjacent, creating a chord.
All marks are first-round, so the attainable original cycle
lengths are exactly the integer interval [l+k,l+2k].

The script extends all 0/1 vertex tags and shared-edge mark tags,
testing every new suffix for a forbidden length. Counts at path
sizes 1 through 6 are 2,4,8,3,1,0. The unique size-5 word is
P1,P1,P0,P1,P1 with no marked shared edges. Consequently shortest
paths in any connected component have at most four edges. Since
the degree is at most five, the component size is at most
1+5+20+80+320=426. More sharply, no size-four induced path
starts at P0, so every component containing P0 has radius at
most two from each P0 and at most 26 faces. Between any two
P0 vertices the only allowed shortest path is P0,P1,P0. Around
a P1 face its P0 neighbors are mutually independent, hence
there are at most two. Each neighboring P1 of a fixed P0
can therefore reach at most one other P0, and there are at
most six P0 faces in that component. A component of P1 faces
alone has no induced path of size five and hence diameter at
most three, giving at most 106 faces.

## Complete triangle-free component form

If a component is triangle-free, its degree is at most two.
Indeed consecutive neighbors around a pentagonal face are
adjacent, so triangle-free neighbors occupy nonconsecutive edge
positions among five slots. The component is therefore a path
or a chordless cycle. Paths have at most five vertices. A cycle
must have length 4, 5, or 6 because deleting one vertex gives
an induced path. For a cycle, every proper contiguous subpath
obeys the same path and mark-overlap rules cyclically. Exhausting
the cyclic words gives 12 labeled words at length 4, none at
length 5 or 6. Their counts by number of P1 faces and marked
overlaps are (2,0):2, (3,1):8, (4,2):2. Thus any such surviving
square cluster has exactly two distinct boundary marks.

Along an induced dual square, each pentagon meets its two
adjacent pentagons along disjoint edges. If they shared an
endpoint, the two adjacent neighbors would meet at that vertex
and so also share an edge, a chord. The four-face union is a
strip neighborhood of the embedded dual cycle, obtained by
gluing four disks cyclically along these disjoint attachment
edges. Its total boundary length is 4*5-2*4=12. If the cycle
were essential, the union would be a Möbius band with one
simple boundary; its interval [12+2,12+4] would give C16.
Thus the dual square is contractible and the strip is an
annulus. Each pentagon contributes one arc to each of the two
boundary components, with lengths one and two, since it has
three total edges outside its two disjoint attachment edges.
The two boundary lengths are therefore in 4..8 and sum to
12, and their mark counts sum to two. Exhaust the possible
splits and require both intervals to avoid forbidden powers.
Up to interchanging the boundaries, the only possibilities
(length,marks) are (4,1)+(8,1) or (5,0)+(7,2).
These are necessary local possibilities, not global existence
claims.

## Clean positive-face neighbor restrictions

At a clean P0/P1, a proper rim path has no chords. Five
positive rim faces would give a forbidden induced pentagonal
cluster cycle, so at most four are possible. Four selected
neighbors are consecutive, and the size-four path table
gives rim boundary mark count three in every case. Its
union with the center has length eleven. For P0 the mark
count stays three, forcing C16; hence a clean P0 has at most
three P1 neighbors. For three selected P1 neighbors only
three consecutive positions and exactly one marked rim
overlap avoid a power on the union boundary. If there is
only one rim adjacency, the boundary has size twelve
and either two or three marks, yielding C16. If there
are two rim adjacencies but no marked overlap, it has
size ten and three marks, also yielding C16.

For a clean P1 with four selected rim neighbors, at least
one of the two marked radial edges is present. If only
one is present, the center mark is already accounted for
on the rim boundary and remains, again forcing C16.
If both are present, the common marked corner becomes
internal, leaving two boundary marks. This requires one
marked overlap on the rim path at that corner. The only
size-four rim word with an overlap has four P1 faces and
the overlap on the middle edge. Thus a clean P1 with four
remaining-pentagon neighbors must be in a three-face facial
P1 triple sharing its mark. These are necessary local
conditions, not a claim of existence.

## Why counting only immediate negative neighbors is insufficient

An all-ordinary P0 with all five rim faces ordinary hexagons
passes every one-wheel boundary check. All central subset
boundaries are odd; proper rim runs have lengths 6,10,14,18.
Thus these local tests cannot ensure a negative-degree
neighbor for a singleton P0. A complete charge proof would
need neighboring layers, component interactions or another
structural input. The packet does not discharge these clusters.

Replay the finite checks with python3 check.py and compare
stdout to EXACT.log. No external dependencies.
