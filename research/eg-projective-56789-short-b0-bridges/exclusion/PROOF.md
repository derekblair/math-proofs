# Projective max-nine: arbitrary quota away from lower nonagons

Let a finite simple connected cubic core have a polyhedral cellular
projective embedding and every face size from five through nine.
Truncate any subset of its vertices to triangles. Then the resulting
graph has an 8-, 16- or 32-cycle if every nonagon with a nonempty
lower smaller neighborhood has at most four larger neighbors.
Here the condition is on an assumed target-avoiding core: write
`Fm` for a face of size F and m marked vertices, with P,H,B,O,N
corresponding to 5,6,7,8,9. Lower smaller types are exactly P0/P1/H0,
upper smaller H4, and larger means size at least seven. In target
avoidance every nonagon's smaller neighbors have one color by the
published unrestricted no-mixed result, so no extra convention is
needed for mixed color. A nonagon with no smaller neighbors is
unconstrained. All of this is a restricted result, not unrestricted
max-nine, not the full Erdős–Gyárfás conjecture and not Lean.

The input is the short B0 bridge reduction, SHA256
`46c740fbb984499a288bcadc19b457ab10ea50cbe747ec44cbdbeee8fc31803b`.
Under the stated assumption, every lower N is N0 and meets only
smaller faces. An N0 with any upper smaller live neighbors cannot
touch B0 by the exact H4-prefix invariant; an all-large N0 also
cannot touch B0 by the short bridge packet's independent exact fan.
Thus the palette of a B0's neighbors is contained in
`P0/P1/H0/B0/O1/N3`. That packet, by recoloring B0 components
and using the octagon high-proxy localization, ensures that an
avoiding graph would contain a minimum bridge N3–B0–L or
N3–B0–B0–L where L=P0/P1/H0. Choose globally minimum number
of interior B0s. These paths are induced dual paths.

## Selected patches and exact scope

Any two faces meeting at a primal vertex in a cubic polyhedral
core share an edge there, and any pair shares at most one whole
edge. Thus a leaf of the selected induced dual path is attached
along one existing edge with its remaining vertices new in the
selected primal patch. Every omitted potential contact on later
extensions is explicitly represented by selecting no shared edge
or a unique still singly owned edge per old face. There can be
no shared vertex not accounted for by such an edge. A prescribed
next rim face meets the known two outward edges at an actual
corner and nowhere else except the selected optional additional
edges. Enumerate cyclic orders, both edge directions, positive
gap compositions and genuine zero gaps where endpoints coincide.
If an old face already occupies the desired new corner, that
different new slot is impossible at a cubic vertex. Degree and
mark compatibility are filtered exactly; any extra impossible
input the code retains can only increase coverage.

The input mark set restricts to each face's exact mark count.
Every generated subgraph is searched for all simple core cycles
through length 32; a core cycle of length d with m marks has all
lifts d+m through d+2m. The quick pair prefilter is just the same
test on a genuine adjacent-face perimeter. It does not invent a
contact, forbid an exterior label, or require an optional edge.

## One interior B0

Choose the central B0's edge to N3 as 0–1. The shorter cyclic
distance to the edge to L is r=2 or3, because N3 and L cannot
share an edge and so cannot occupy consecutive seats. Reflect
if necessary so that L occupies edge r–(r+1). The two
bookend faces are disjoint, and both are unmarked on their B0
edges; enumerate their exact marks elsewhere. Check the short
arc from N3 forward starting at vertex 1. The first added rim
seat is B0/O1/N3 and the final one B0/O1/P0/P1/H0 by the pair
palette; for r=2 these intersect in B0/O1. The final short-arc
slot necessarily includes central vertex r, already in L, to
ensure the actual common final corner and shared edge with L.

On every surviving arrangement choose the first two opposite
arc faces, proceeding backwards on B0 from central vertices
0 and 6. Their labels are respectively B0/O1/N3 and the full
allowed six labels on B0, additionally applying necessary
pair tests. Both are distinct from the first short-arc faces
and the bookends, since even r=3 leaves three further seats
on this rim and dual links are simple. Contacts to every old
face except the two forced owners are included as optional.
Each surviving concrete mark mask after two opposite slots is
counted, without any assumption on later outside slots. For all
six r and L combinations the terminal count is zero.

## Two interior B0s

Any P1/H0 seeing one B0 meets every B0 in that connected B0
component: otherwise an edge across its B0-neighbor set yields an
induced L–B0–B0, whose simple disk boundary is d15,m1 for P1
or d16,m0 for H0. So in a minimum two-B0 bridge L=P0.

Consider the actual two third faces on the B0–B0 shared primal
edge. They are distinct by dual polyhedral simplicity (a face
at both endpoints would share two edges with a B0), and
different from the bridge ends because the path is induced.
A lower smaller flank would give a one-B0 bridge with the
original N3; an N3 flank would give a one-B0 bridge with the
original P0. Thus both flanks are B0 or O1 by the full allowed
B0 palette. The exact isolated single-flank controls start
with the unmarked B0 pair and their selected induced leaf
bookends. Enumerate every relative edge position of both
bookends and choose all their consistent marks. Then attach
the selected flank at a prescribed endpoint of the B0–B0 edge.
Endpoint reflection is allowed because all leaf positions and
mark configurations were enumerated. Every optional contact to
N3/P0 is allowed. For flank B0 the 17,360 tests have 375
survivors, 315 with no bookend contact and 60 with only N3
contact. For flank O1 the 123,135 tests have 45 survivors,
all touching N3 and not P0. Hence neither flank touches P0,
and each O1 flank touches N3.

The optimized both-flank enumeration uses these exact already
proved edge constraints to reduce search. Choose the first
flank B0 or O1; if O1 then choose the second O1 (otherwise
reflect to put the B0 first). Attach the second at the opposite
actual B0–B0 edge endpoint with every compatible optional
contact to the first flank/N3 and appropriate required O1–N3
contact, without any P0 contact by the previous test. The exact
terminal counts are 11,860/0 for B0/B0, 73,570/0 for B0/O1 and
2,080/0 for O1/O1. Thus no minimum bridge survives, completing
the theorem.

The complement/recoloring argument itself needs no further case
analysis on the degree or cyclic link of any high N: if a bridge
cannot exist, all relevant B0 components are recolored proxy-high,
the octagon localization eliminates the low-touch octagons, and
connectedness plus Euler's lower pentagons lead to the existing
isolated lower-nonagon contradiction. For unrestricted max-nine
the remaining necessary feature is a nonagon N0 or N1 with a
nonempty lower smaller neighborhood and quota at least five.
