# Seven consecutive unmarked decagon neighbors are impossible

Let a simple cubic core be polyhedrally and cellularly embedded
in the real projective plane. Mark arbitrary vertices for triangle
truncation and assume avoidance of 4,8,16,32. An unmarked
decagon X0 cannot have seven consecutive X0 neighbors in its
cyclic dual link, regardless of all other face sizes/marks.
In the natural original max-ten problem this combines with the
earlier upper bound seven to force any seven-X0 support to be
noncontiguous. It is a local result, not Lean or full max-ten.

At the center use selected slots 0..6 as seven consecutive
unmarked decagons of its simple ten-link. For each consecutive
pair a,b therein and any other selected rim v, at least one of
va,vb is a dual edge: otherwise the actual center-a-b facet
with v as attached leaf yields an unmarked simple perimeter32.
The rim has at most fourteen edges by the projective simple
bound on the eight selected dual vertices including 7 spokes.
Enumerate the known path edges and optional chord sets satisfying
these disjunctions exactly as in the eight-support packet
`3454457abc061d20915448f1397cedba5f8942785b97eb95207d9531b9235a9e`.
There are 1,9,41 rim graphs with 12,13,14 edges respectively.

Add spokes and cap the regular neighborhood of the selected
dual skeleton. Its eight vertices have E=19,20,21 edges, so
it is cellular projective (a simple sphere graph would have
at most18). Hence it has f=E−7 disk faces and total boundary
lengths 2E. There are no cyclic immediate backtracks since
every selected vertex has degree at least two; this follows
already from the rim disjunctions. Thus each face length is
at least3, and the total excess over 3f is at most2. Any
simple-graph cyclic nonbacktracking closed walk of length ≤5
is a simple cycle: splitting at a repeated vertex yields
two closed walks, each necessarily of length at least3.
A simple boundary may not appear twice because two disk
facial closures with identical boundary would form a sphere
inside the connected projective surface.

Enumerate all simple triangles, quadrilaterals and pentagons
of each skeleton subject to this excess budget, preserving
the selected center link angles and the six known actual
center sectors. Choose face lists with each edge occurring
twice. This necessary test leaves exactly one graph, whose
rim is the 7-cycle with all distance-three chords (mod7),
and exactly one face list with fourteen triangular regions.
The angle across the omitted other three center seats,
corresponding to (center,0,6), is not a true original facet;
the six fixed center sectors really are facets, and the other
seven regions can be true triangular facets or not.

For each possibility independently, reconstruct the selected
primal subgraph by the exact cap/gap representation. Each
shared edge has two ends, one per boundary-walk occurrence;
at true selected triangular facets three ends share the
known cubic corner, and each nonfilled angle has a positive
primal gap. Each selected degree-ten face's gap sum is ten
less its selected dual degree, seven at the center's
selected degree and five at each other selected face
(so center gap sum three, rim gap sum five). Each gap
composition is considered. These choices exhaust primal
incidence: in a cubic polyhedral core two faces sharing a
vertex necessarily share their unique common edge there.
The selected primal vertices are all unmarked. On
1,383,596 exact gap/fill models all witness a forbidden
core cycle of length 4,8,16 or32, so no configuration survives.

The native cycle predicate is the same exact speed-only
simple-cycle DFS as in the earlier q4/q5 checks, with the
same 4,500 independent Python-control masks. The selected
gap reconstruction and cap enumeration are Python.
