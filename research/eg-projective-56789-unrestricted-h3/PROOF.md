# Unrestricted max-nine projective H3 elimination

In the polyhedral cellular projective cubic-core setting with
facial degrees five through nine, arbitrary partial triangle
truncations always have an 8-, 16- or 32-cycle if the marked
core has a hexagonal face with exactly three marked corners.
No larger-neighbor cap is used. This is not the full max-nine
theorem, nor an end-to-end Lean formalization.

Assume no such cycle. The prior unrestricted pentagon palette
(packet SHA256 eaf1a344d9fe18a06817a756573eec529368d10d75f66d6500550fd30fdb6603)
excludes doubled H3 edges, so H3 marks alternate. Each rim
neighbor is P1 or one of B4/O3/N2/N3; these two sets do not
join (usual pair perimeter mark counts). Consecutive rim
neighbors are adjacent through the six actual center facets,
so all have one class. The earlier all-P1 exact argument uses
only those selected faces and external minimum degree five;
it transfers without any maximum threshold on the number of
larger neighbors. It remains to handle the four high labels.

For any open three-seat high window (the two end seats
do not have a chord), the selected center-and-three-neighbor
patch is an induced dual diamond with both center
triangles actual. Its exact capped map, gap and mark
enumeration yields 14 permissible triples of rim types,
first near-corner mark, and two shared edge mark totals.
The code includes N3 at each position, and does not use
a quota-based inference that would discard N3 endpoints.
Every missing exact triple row instead requires an end
chord in the full wheel. On each N2 seat the far endpoints
of its two rim edges are distinct (one side of the N2 link
contains the H3 seat, the other has six seats) and only
one mark is available beyond its H3–N2 edge: its two far
bits cannot both be one. All other rim types have only
the exact chosen mark counts. Enumerating all four-label
words and six far bits retains those whose required chords
are contained in the selected rim graph. No restriction on
positions or counts of chords incident to N2/N3 is made.

The seven-vertex wheel has at most six extra chords by the
projective simple-edge bound. With k chords, cap Euler is
one or two, so beside the fixed wheel facets there are k
or k+1 boundary walks. For each selected chord set and for
each rim vertex, all legal outside chord orders lie between
its two known rim edges outside the central disk. Enumerate
every permutation of those chords. Each chord admits both
edge-side pairings/twists; rim edges have one outside side
already. The corner-pairing and edge-pairing walks are
thus an exact cover of all actual embeddings. There are
527 labeled retained ways to choose this shape; impossible
external configurations may only contribute harmless extra
rows. All optional unfilled outside triangles and all
gaps along selected primal faces are covered, as in the
earlier at-most-three wheel packet: gaps are positive
at an unfilled angle; at an actual selected facet all
three shared primal edges meet at one genuine corner.
Cubicity and polyhedrality exclude any unrecorded vertex
identifications. Same shape can count repeated rows.

For the fast replay we quotient the shape and type labels
by the six dihedral relabelings preserving the fixed
alternating center marks. In zero-based rim labels the
near corner of edge (i,i+1) is marked iff i is odd. A
rotation i↦i+t preserves this iff t is even. A reflection
i↦t−i maps the edge start to t−i−1, so preserves it iff
t is odd. We select the least labeled shape under this
group, then the least type word under the shape stabilizer.
All available far words, fill choices, gap compositions
and exact mark masks on this representative are retained;
this quotient is purely a relabeling and cannot lose a
witness absence. Of 95,508 candidate patch rows, 370,812
marked configurations pass the exact window, mark-bit and
face-count conditions. All of them have the target:
check each simple cycle of core length d with m marks
against [d+m,d+2m]. Core cycles longer than 32 are irrelevant.
