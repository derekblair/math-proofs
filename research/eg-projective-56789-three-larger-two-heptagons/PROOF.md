# Projective max-nine cores: at most three larger neighbors, palette and one full family

**Theorem.** A finite simple connected cubic core, polyhedrally and
cellularly embedded in the projective plane with face sizes 5–9,
has an 8-, 16- or 32-cycle after arbitrary partial triangle
truncations, provided each nonagon either has at most two
neighbors of degree at least seven or has exactly three, including
at least two heptagons. No other adjacency restriction is imposed.

**General reduction.** Under the broader assumption at most
three such neighbors, a hypothetical counterexample cannot
contain pentagon P4/P5, hexagon H3 or heptagon B2, where
the digit counts marked vertices. This latter statement is
independent of the at-least-two-heptagons condition. These are exact
finite checks plus analytic arguments, not Lean formalization.
The unrestricted three-larger-neighbor theorem is not asserted.

## Basic geometry and reused cases

Face letters P/H/B/O/N denote sizes 5/6/7/8/9. A marked
core simple cycle of length d with m marked vertices lifts
to every integer length from d+m to d+2m. A pair of adjacent
facial cycles has union perimeter length d+e−2 and
m+n−t marks, where their unique shared edge contains t
marks. Polyhedrality and cubicity prohibit any other pair
intersections. The face and pair palettes follow, replayed
in verify_palette.py. The prior unconditional N8/N9
elimination applies.

A selected induced dual skeleton carries its actual
rotation and possible nonorientable edge twists inherited
from the embedding. Capping the regular-neighborhood
boundary circles produces sphere or projective plane:
the capped Euler characteristic is at least the
ambient value one, since the Euler characteristic of
a complementary component is at most its boundary
count. In every capped region walk, an unfilled old
face angle gives a positive primal gap length, a filled
(actual triangle) angle gives zero. The checker
accounts for every selected edge exactly twice among
the walks and every allowed cyclic angle order. No
additional coincidences among reconstructed primal gaps
can occur: two selected faces sharing a cubic corner
share an edge there, so all their intersections are
already the specified shared edge. Three selected
faces at a corner are exactly a filled dual triangle.
Thus all actual patches are included; potential excess
rows only weaken the tests.

The exact all-P1 H3 and B2 subcases and the elementary
separated-mark B2 low-vs-high type test from the prior
max-eight palette proof carry over. They use selected
small faces and only a lower bound five on exterior
facial sizes. Their ordinary-neighbor intersection
for B2/P1 is still just P0 or H0 in the max-nine
palette, and neither meets high B4/O3/N2/N3.

## P4 and P5 five-seat wheels

P4/P5 have all their neighboring faces in B4/O3/N2/N3;
the three consecutive doubled seats of P4 require N3.
Use the previously proved complete five-rim capped
wheel model (57 outside-face-walk families, plus the
five prescribed center facets). For P4 exactly one
center corner is unmarked, and the doubled seats are
the corresponding three consecutive seats; use a
rotation so these are 2,3,4. For P5 all center
corners are marked. For P4 use all chord patterns,
without any larger-neighbor quota. For P5 a nonagon
seat already touches the two different large rim flanks,
so in at-most-three scope at most one chosen rim chord
can touch that seat. Other chords are unrestricted.
Exact selected sizes, mark counts and simple patch cycles
give P4 148,777 rows/70,655,974 masks/zero and P5
989,675 rows/93,750,299 masks/zero.

## Double edges of H3 and B2

Once P4/P5 are absent, the earlier selected double-edge
diamond calculation (replayed in double_all.py) says
any such edge must touch N3, with two nonadjacent
actual flanks both N2. Exactly one N3–N2 flank edge
is double, the other mixed. At the far endpoint of
the double N3–N2 flank select its actual third face.
All possible type labels meeting that marked corner,
including H3/H4/B2/B3/B4/O1/O2/O3/N1/N2/N3, are used.
This list assumes no larger-neighbor quota; plain
mark incidence forbids zero-mark faces at that corner
and the original palette excludes other types. The new
face is distinct from the four old faces because neither
of the other two old faces can be a second third
face at this selected rung; all shared contacts are
covered by singly-owned old edges. Its two known
outward edges meet at the far rung endpoint. Every
optional old contact, every placement of the gaps,
and every exact face mark assignment is checked.
There are 160,008 extension masks across both types
and no survivor.

## Alternating H3 six-seat wheels

With no doubles, the three marks alternate, and the
neighbor ring is all P1 or all high B4/O3/N2/N3,
since actual consecutive rim contacts do not join
these classes. All-P1 closes as previously. In the
high case, each three-seat window whose endpoints
lack a chord is a selected diamond sector of the
wheel, with two known actual dual facets. The
exact tiny patch check yields 14 allowed rows
of (three rim types, which first near corner is
marked, two rung mark totals). No row has N3 as
an endpoint. Therefore an N3 would need both its
distance-two chords in addition to its two distinct
larger consecutive flanks, contrary to quota three.

For every remaining rim N2 the two far endpoints
of its rim-rung edges are distinct: the two rungs
surround its H3 center edge on one side, and the
other side contains the six remaining link seats.
There is only one mark available outside its mixed
center edge. Its far endpoints cannot both be
marked. In the exact search, each possible
six-letter rim word is paired with its six far
rung bits; near rung bits alternate and the sum
must be allowed by the appropriate window table
unless that window's end chord is selected. Also
each N2 sees at most one selected chord by quota.

The independent six-wheel capped outside checker
uses these precise data. Start with the actual
six-facet central disk. At each rim vertex its
outside extension consists of all permutations
of incident chosen chords between the two known
rim edges. Cap variants enumerate the two ways
to pair sides of each chosen chord (both
orientations/twists), while a rim edge already has
a unique outside side. Following the alternating
corner and edge-side pairings gives every actual
outside boundary walk. Retain exactly the sphere
or projective number of boundaries. For k chords
this is k+1 or k, since six core dual facets are
fixed. k cannot exceed 6 by the simple projective
edge bound on the seven-vertex wheel. It gives
527 labeled outside families before type/word
filtering. Enumerating optional filled triangles,
positive primal gap compositions, known center
marks, and the selected far-bit masks leaves
21,281 candidate marked-patch shapes and 120,418
mark colorings, all with a target lift.

## Separated-mark B2

The two marked corners each have two mixed
incident edges. At each corner the two neighboring
faces are both P1 or both high B4/O3/N2/N3. These
classes cannot differ at the two marks: at cyclic
distance two the two nearest mixed seats are
adjacent, and at distance three their intervening
ordinary seat would need ordinary contact to both
B2 and P1, hence P0/H0, neither of which can meet
the other high flank. The all-P1 closure transfers.

In the high case select the four mixed neighbors
around the center, grouped into the two pairs
each meeting at one actual marked corner. All
four neighbors are distinct by simple duality.
Choose their labels in cyclic order 1,2,3,4 at
the center so that the guaranteed actual pair
facets are 0,1,2 and 0,3,4. All 16 possible
cross-contact subgraphs between the two pairs
are allowed. At a selected nonagon, the central
B2 and its paired neighbor use two larger seats;
at most one more chosen larger face can touch it.
The exact capped outside-face incidence checker
allows all orientations and optional fills; at a
degree-two selected limb, both outside angles
are the same unordered incidence, with count
two. There are 48 capped incidence patterns.
Distribute the primal gaps and place exactly the
two known central marks, with exact four rim
face mark counts. There are 1,174,578 rows and
1,138,885,472 mark assignments, all with a
target. The positive-gap gluing argument above
covers ambient geometric contacts. This finishes
the general P4/P5/H3/B2 palette reduction for
at most three larger neighbors.

## Three larger neighbors, including at least two heptagons

Apply the palette reduction. Smaller nonagon neighbors have
low types P0/P1/H0 or high H4; the two classes do not touch.
Heptagons are low B0 or high B3/B4; opposite colors cannot meet
between heptagons or between a heptagon and a smaller face.
A nonagon with three larger neighbors including at least two
heptagons has a uniform smaller color and its B seats agree:
delete its one non-B larger seat if present, leaving a
consecutive path of otherwise only smaller faces and Bs,
for which every adjacent pair must agree. If the third
is also B, take the entire cyclic link.

Thus every mixed N has quota at most two. If it has a
nonagon partner, that partner must also be mixed, because
the two actual third faces around their edge are smaller
of opposite colors. (The two larger seats of the mixed
N are necessarily nonconsecutive, so both flanks of
either seat are indeed smaller.) Those same two faces
are neighbors of the nonagon partner. In particular a
mixed N–N edge cannot lead to a homogeneous three-large N.
The previous at-most-two elimination of mixed nonagons
therefore applies: it needs the quota only at mixed Ns
and their mixed N partners, never at ambient homogeneous
faces. For example, its induced octagon-leaf checks use
the two larger seats only to forbid an extra chord at
a mixed N, not to constrain a face outside the selected
patch. Hence all Ns are homogeneous.

A homogeneous-low N1 is impossible even at quota three.
It has at most one P0 (otherwise the induced
P0–N1–P0 perimeter has d15,m1) and at most two P1
(they use its two mixed edge seats). An H0 cannot
occur consecutively with P0/P1, giving a known facial
d14,m1 perimeter, or with H0, giving d15,m1. Its unique
N1 mark is retained because H0 is unmarked; in the P1
case the N1/P1 shared mark lies away from the actual
triple corner. Thus each H0 occupies its own
single-face smaller run. With at most three smaller
runs, if there are any pentagons their runs leave space
for at most two H0, giving at most five smaller
neighbors; without any pentagons there are at most
three. Either contradicts the six guaranteed smaller seats.

Every N–N edge joins equal colors. If at least one
actual third face around that edge is smaller, this is
immediate from the common smaller neighbor. Otherwise
both actual third faces are larger and distinct; each
N then already has three larger neighbors (partner
and two shared flank faces). By hypothesis these
other two are both Bs at both endpoints, and their
colors agree with the corresponding small colors by
the preceding path argument. Either shared B forces
equal N colors. Since low N1 is absent and N0–N0
adjacency forbidden, no low N can touch a nonagon.

Now consider low N0 with three larger contacts of
which at least two B0. Its third is therefore B0 or O
(no N); any O is O2 or O3 by the pair palette. A B0's
flank, when smaller, is P0: H0 or P1 would give
actual facial d16,m0 or d15,m1. A B0 seat isolated
among larger seats then has two distinct nonadjacent
P0 flanks. With the two known actual facets, the
selected N0/B0/P0/P0 disk has perimeter 16
(9+7+5+5−2×5), all unmarked. The disk glues the
two P0s along actual consecutive two-edge paths on
opposite ends of N0–B0; the two P0 cannot meet.
Thus no isolated B0 is possible.

If all three larger seats are B0, they form one
consecutive run (a proper three-seat subset of a
nine-cycle without an isolated seat). If the third
is O2/O3, it cannot be adjacent to either B0 by
the pair palette. So the two B0 are consecutive
to avoid an isolated B0, and the O sits separately.
In either case a connected run of B0 has two
distinct smaller endpoint faces which are P0.
Every P0 sees every non-P0 smaller neighbor of N0
(otherwise induced P0–N0–H0/P1 has d16,m0 or d15,m1).
A flank P0 already sees N0 and B0, so if p is
the number of P0s it has at least 1+1+(6−p)
neighbors, hence p≥3. Independence within one
or two smaller runs of total length six gives p≤4;
with one run p≤3.

When p=3, smaller faces contain K3,3 between the
three P0 and the three non-P0, with N0 joined to all
six. Cap the embedding of K3,3. The sphere bipartite
bound E≤2V−4 is violated (9>8), hence its cap and
ambient Euler characteristic are both one and its
actual complementary regions are disks. There are
four faces, all even length at least four, with total
walk length 18: exactly one is a hexagon. N0 must
lie in that face because it sees all six vertices;
this hexagon boundary has six distinct vertices and
alternates P0/non-P0. The six spokes divide its disk
into six triangles, each containing exactly one P0.
The selected connected B0 run lies in one complement
region of the embedded skeleton K3,3 plus the
N0 cone, because its vertices and path edges avoid
the skeleton. Since it sees N0, this region is one
of the six triangles, and the run cannot touch both
distinct P0 flank endpoints. Contradiction.

If p=4, there are two smaller runs (because a single
six-run has independence at most three). Both run
lengths are odd, since otherwise independence on
the two paths would again be at most three. Each
odd run realizes its maximum independent set, the
alternating word whose two endpoints are P0. In
particular both smaller flanks of the isolated O
seat are P0, so O is O2 (O3 cannot touch P0).
Select N0, O2 and those two distinct P0 flanks.
They have no cross edge, hence form the induced
diamond, with both N0/O2/P0 facets actual. The
usual cap/gap test has six compatible marked
patch rows, all producing a target. This uses
no assumptions on outside contacts.

No low N has three larger contacts. Remaining
low N are N0, cannot meet an N by the color argument,
and cannot meet an octagon or heptagon by the
previous homogeneous-low quota-two proofs.
Thus all low N are isolated among larger faces;
every high N is proxy-high in the projective
max-eight octagon localization. For N–B, color
agreement is already explicit at three-large Ns
and holds via a common smaller flank at quota
two, so no new low/high complementary edge
is introduced. The previous isolated-nonagon
finish applies verbatim.

The imported full at-most-two result and its antecedents
are in Peter-EG-Max9-All-At-Most-Two-Large.tar.gz, SHA256
c5c55fbaea683380d0a0928a2a6e141c1c246c2ece0d47e28a7a137671db1eed.
