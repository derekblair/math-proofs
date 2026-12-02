# Max-nine, at most two large neighbors: homogeneous nonagon–octagon reduction

In the projective polyhedral cubic-core arbitrary partial truncation
problem, assume facial sizes 5–9, at most two neighbors of degree at
least seven at every nonagon, and no lifted 8/16/32. Use the preceding
exact elimination of P4/P5/H3/B2. Call a smaller neighbor of a
nonagon low if P0/P1/H0 and high if H4. These classes do not touch.
A nonagon is homogeneous low if all its smaller neighbors are low,
and is mixed if it has smaller neighbors of both classes.

**Additional necessary result.** A homogeneous-low nonagon cannot
meet an octagon. So every nonagon–octagon contact at which the
nonagon has a smaller low neighbor requires a mixed nonagon.
In addition, on a mixed nonagon–nonagon edge the common low
smaller flank is never P1, and at least one N1 marks its contact
edge to the common H4 flank. No global closure claimed.

## Patch geometry and exact checker coverage

The initial selected four faces form a dual diamond with
the central edge's two triangles both actual facets, or K4 if
the flanks also touch. The capped-map region cover uses rotations
and face walks on the sphere/projective plane. At each selected
face the gaps between consecutive shared edge occurrences have
positive lengths except at known or optional filled actual dual
triangles, where the gap is zero. This is the exact cover used in
the prior two-large packet. The checker uses all mark placements
compatible with selected face counts and pair perimeters. Ambient
choices not forced are overcovered.

For each additional face chosen at a known corner of two old
faces, use the two existing outward perimeter edges at that
corner. Any optional additional adjacency to an old face is
encoded by choosing one of that old face's currently singly
owned edges. An edge with both endpoints on a second selected
face is already shared with it, since polyhedral face intersections
consist of one common vertex or one common edge. Any old vertex
of the new face is on a selected shared edge: two faces at a
cubic vertex share one edge there and by polyhedrality have no
other shared edge. Thus the new face can be reconstructed by
ordering and directing its selected shared edges, then filling
with nonzero gaps, except at equal adjacent endpoints. All
interior gap vertices are new and distinct. Intersecting chosen
edges must have their common vertex consecutive in the cyclic
face boundary. The degree-three and correct face size checks
are necessary. Exact chosen edge pair palettes can also be
enforced immediately from old marks. We extend every viable
assignment and look for a target lift on all simple patch cycles.

Each starting point and next pivot is a prescribed face-order
corner of N. If that new corner is already in another selected
face, the forced next new face would be a fourth face at a
cubic vertex, impossible. Thus these branches are discarded.
Repeated orientation rows in the replay are harmless; no actual
patch is omitted.

## Homogeneous N0

Prior closure handles no more than one larger contact, and two
larger contacts with a heptagon. So assume exactly two, both
octagons or nonagons, with at least one octagon. If a P0 sits
among the seven small neighbors of N0, it sees every non-P0
small neighbor, since the induced leaf-center-leaf patches
P0–N0–H0 and P0–N0–P1 lift to 16. Including N0 in the degree
count gives p>=3 P0 neighbors; these P0 are independent, so
p<=4 over the one or two small runs of total length seven.
The p by (7−p) complete bipartite subgraph is K3,4, with N0
adjacent to all seven vertices. Impossible: any projective
embedding of K3,4 saturates the projective bipartite edge
bound and hence is cellular quadrangular (cap has Euler at
least one, sphere bound too small, Euler equal before/after
cap, all boundary walks length at least four). N0 would
have to lie in one quadrangle and be unable to see seven.

Thus no P0. P1 and H0 cannot be consecutive around N0, because
their actual N0–P1–H0 facial patch has perimeter d=14,m=1.
Any octagon next to N0 is O2 or O3 by pair palette; it has a
small flank and O3 cannot touch either P1 or H0, so is O2,
and its small flanks must P1. If the two larger seats are
nonconsecutive, the octagon has both small flanks P1, and
the earlier N0–O2–P1–P1 K4 or induced path witness applies.
If consecutive, there is one seven-seat P1 run. The other
large face is O2 if octagon, or N1 if nonagon, since N0–N0
forbidden and N2/N3 cannot meet the run's other P1 endpoint.
Start at the N0–O2 edge and select the other large seat and
its opposite flank P1. Its two known dual facets are
N0,O2,other-large and N0,O2,P1. Extend across the N0–other-large
corner to the other P1 endpoint, then the next P1 in the run.
For O2/O2, the first extension has 102 masks and leaves 34;
the next 520 leaves zero. For O2/N1, the numbers are 24/8
and 80/0. The next P1 is distinct from all previous small faces.

## Homogeneous N1

There is at most one P0 among its small neighbors: two
independent P0 leaves give P0–N1–P0 with d=15,m=1. Also at
most two P1, because each P1 must use one of the two marked
edges of N1. A small run cannot mix H0 and either P0 or P1:
either corresponding actual triangular facial patch lifts
from d=14,m=1. If the two larger seats are consecutive the
single small run, with seven faces, consists entirely of H0.
The mark must be at the actual corner shared by both larger
seats, hence neither can be O1 (N1–O1 only ordinary), O2
(cannot see its H0 flank), or O3 (same). If larger seats are
separated, the small runs cannot both be H0, since a single
mark would then have to belong to two nonconsecutive larger
seats. Thus one run is all H0 and one all P0/P1; the latter
contains at least one P1, because otherwise again no small
neighbor can meet the mark. Each octagon is O1, since it
sees an H0 and an opposite P0/P1 flank; other octagon types
cannot see H0.

Anchor at N1–O1 with its H0 and P0/P1 flanks; these can be
adjacent, so K4 is included. If the P run has at least two
seats, the next seat inward from O1 is P1: from a P0 first
seat it cannot be the only P0 again, and from a P1 first
seat the P1's shared mark with N1 must lie at the far
corner (N1–O1 ordinary), hence that next small face is
marked. Add the known next P1 by the exact edge-gap cover.
There are 64 extension masks and zero survivors (the initial
P0 K4 masks have no compatible extension). If the P run is
a singleton, it is P1 and its mark is common to N1 and the
other large face, which cannot be O1, must be N1 (N0 cannot
share that mark, and N2/N3 cannot see P1). Along the other
run all six are H0. Start from the same N1–O1, P1, H0
anchor, then add the other N1 at the far N1–P1 corner,
and two H0 faces along the other side. The exact steps yield
1488/8, 288/16, and 1152/0; H0 at the starting side is
distinct from both prescribed H0 faces. This closes the
homogeneous-low octagon contact.

## Mixed transition tables

A mixed nonagon has two nonconsecutive larger seats and exactly
two small runs, one low and one high. The two actual flanks of
either larger edge are therefore low P0/P1/H0 and high H4;
they cannot touch, so the selected diamond is induced. The
nonagon is N0/N1 by the pair palette. Its larger partner,
if octagonal, is O1/O2 (O3 cannot see the low flank).
If nonagonal, the partner must itself be mixed (it sees
both common small flanks), thus also N0/N1. The exact
diamond replay leaves 56 octagon-contact rows and 32
nonagon-contact rows, with precisely the indicated signatures.
Every nonagon-contact row excludes P1 and marks at least one
of the two N–H4 contacts. With no octagonal partner at any
mixed N, such mixed faces form entire components of the
nonagon graph, exactly cycles because each has degree two.
They cannot have actual all-N corners, since their larger
seats are nonconsecutive. For induced four-consecutive-face
paths on cycles of length at least five, d=30, so their
perimeters must carry at least three marks (some N1 present,
and one or two marks hits 32). Thus any N0s along such
cycles have separation at least four, and every four-window
containing N0 has three distinct marks. This is only a
necessary obstruction, not a closure of mixed components.

## Strict mixed-scope family closure

In the same setting, arbitrary partial truncations have an 8-, 16-,
or 32-cycle if every nonagon independently satisfies one of:
(a) at most one larger neighbor; (b) exactly two larger neighbors,
at least one a heptagon; (c) exactly two larger neighbors in consecutive link
seats, with at least one an octagon (equivalently the three faces
share an actual cubic corner). This strictly widens the preceding
heptagon-contact family.

Every N has homogeneous small color: one run for (a) and (c), or
the heptagon connects the colors of both runs for (b) as in the
previous proof. No low N has two larger contacts: cone obstruction
for (b), and the new homogeneous-N–O elimination (O/O or O/N) for (c).
On every N–N edge there is a common small actual third face,
because both third faces are distinct and each N has at most
one additional larger neighbor. Thus all N–N partners have
equal colors. The remaining low larger contacts are exactly the
old at-most-one cases, all gone; high N are proxy-high in the
same max-eight octagon localization; the isolated-nonagon
finish applies unchanged. There is no claim about arbitrary
nonconsecutive O/O or O/N, nor the N/N case.
