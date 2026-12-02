# No decagon can have eight other unmarked decagons on its link

Under the natural max-ten assumptions and reductions of archive
`bc3741d40f1048f1fa72d1adf19be8327d1d1c2c2abd777d372c6b07915b1136`,
every core decagon X0 has at most **seven** X0 neighbors in any
avoidance of 4,8,16,32. The prior degree count already gives at
most eight; this excludes equality. The proof below in fact
uses only an unmarked decagon center, eight unmarked decagon
neighbors, and the polyhedral projective core, with no assumption
on the sizes or marks of other faces.

On the ten-link, choose the eight X0 positions. There are only
five possibilities up to rotation/reflection, according to the
shorter separation between the two missing positions. For a known
consecutive occupied pair a,b and another occupied v, the chosen
rim must have va or vb. Otherwise the selected actual facial
dual triangle (center,a,b), plus the dual leaf v, gives a disk
of four unmarked decagons with four shared edges, hence simple
perimeter 32. This uses the actual corner only at the consecutive
a,b seats. With eight center spokes, the projective simple edge
bound allows at most 16 rim edges.

Enumerate every optional rim chord set using at most 16 total
rim edges and obeying these two-edge disjunctions. The implementation
branches on one outstanding disjunction, including either member;
when all are met it generates every remaining permitted superset.
Distinct searched chord subsets are memoized, which is valid
since the unsatisfied disjunctions are determined by the subset.
The resulting counts for separation 1..5 are respectively:
1 with 16 edges; 1 with 15 and 19 with 16; 2 with 16; 1 with 15
and 14 with 16; 2 with 16. This step is purely combinatorial.

For each remaining rim graph, add the center and eight spokes.
The result is a connected simple graph on nine vertices and
23 or 24 edges. Cap all boundary components of the regular
neighborhood of this induced embedded dual skeleton with disks.
A connected subsurface of the projective plane caps to a sphere
or a projective plane. The resulting map is cellular; it cannot
be spherical, since a simple spherical graph on nine vertices
has at most 21 edges. Consequently it has E−8 faces and
the sum of face-walk lengths is 2E. Every vertex has degree
at least two (every rim vertex has a center spoke and
rim degree at least three by the earlier nonneighbor
independence bound; this is also asserted in replay).
Thus no face walk makes an immediate backtrack. Simplicity
and the lack of backtracks exclude lengths below three.
For E=24 all face walks have length three. For E=23 exactly
one has length four and all others three. Such short cyclic
walks without loops, parallel edges or immediate backtracking
are simple cycles. Each specific cycle can bound at most one
face of the capped projective map: two disk facial closures
with the same simple boundary would form a sphere embedded as
a closed surface inside that connected projective plane.

An actual consecutive occupied pair provides a known center
triangular facet, still filled in the capped map. Any further
face through the center must use one of the actual angles of
its selected-link rotation, i.e. consecutive positions in
the circular order after deleting both omitted seats. Enumerate
every triangle or quadrilateral of the skeleton respecting
that angle condition, requiring the known center facets, exactly
the required face count and length multiplicities, and every edge
occurring exactly twice globally. These are necessary conditions;
this final test intentionally need not check all other rotation
constraints. No skeleton can satisfy even these conditions.
The self-contained exact integer replay is plain Python.

Thus eight X0 neighbors are impossible. Combined with the degree
count excluding nine and ten, the maximum is seven. This is a
necessary local restriction, not a proof for unrestricted natural
max-ten or for the Erdős–Gyárfás conjecture, and not Lean.
