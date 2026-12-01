# Unrestricted projective max-nine: no lower N1

In a finite simple connected polyhedrally and cellularly embedded
cubic projective core with all face sizes in 5–9, mark vertices for
arbitrary partial triangle truncation. Assume there is no resulting
8-,16-,32-cycle. As usual P,H,B,O,N stand for sizes 5,6,7,8,9 and the
suffix counts marked vertices. Then no N1 has any low smaller
neighbor P0/P1/H0. There is no quota on any nonagon in this local
reduction, and no Lean claim. The unrestricted max-nine theorem
still needs to eliminate lower N0 with five or more larger neighbors.

The no-mixed theorem and unconditional marked palette are pinned in
`183410037c57d6602f1d7d0c9a1e23e948bab7499a9117d3c913dd6b9527c69e`.
The exact lower N1–P1 local exclusion is in
`fad0933ada6a0451899aabc909d17c8ee1a3c2a79119f3069c61def4cf3fbb67`.
So all smaller neighbors of a prospective lower N1 are P0/H0.
They occupy isolated link slots: two consecutive lower neighbors
at N1 are already excluded by the no-mixed packet's local singleton
argument (P0–P0 always gives eight; the actual N1/H0/P0 or N1/H0/H0
triangle has an unmarked lower pair and only the N1 mark, giving
a perimeter that lifts to sixteen). There is at most one P0 anywhere:
P0s are independent, and the induced N1–P0 two-leaf disk boundary
would be length15 with one mark, lifting sixteen.

## The same two-sided local test at every lower slot

Choose any smaller seat L=P0/H0 of such an N1. Both actual flanks
U,V of its N1–L edge are larger by the singleton rule. A common
neighbor of N1/L in the larger palette may be O1/O2/N0/N1;
exclude O2 if L=H0. These pair constraints are direct from the
previous palette: B0 cannot touch N1, upper B/O3/N2/N3 cannot
touch any lower smaller L. The flanks are distinct by dual
simplicity, and may share an edge or not. Reverse the chosen
link direction if necessary so their types are sorted.

On N1's link, consider the next seat immediately beyond each
of U and V in the two directions away from L. These are distinct
from each other and every chosen seat because the nine-link is
simple. Each can be any of P0/H0/B3/B4/O1/O2/O3/N0/N1/N2/N3:
no H4 by homogeneity, no P1 by the separate local exclusion,
and no B0 by N1 pair arithmetic. Use no further outside
constraints, except that N1 cannot see two P0s.

Use the complete four-face dual cap models for the starting
diamond with possible flank-to-flank edge, requiring the two
real facets N1/L/U and N1/L/V (pinned `diamond_regions.py`).
Allow each possible additional actual triangle and every
positive arc composition with each given face degree, then
every compatible exact face mark mask. A pair perimeter
prefilter only checks true adjacent selected faces. Append
the two next seats at the known far corners. At each addition
all optional contacts, shared edge endpoints, cyclic edge
orders/orientations, positive or actual zero gaps, and
compatible mark masks are included. Any two faces sharing
a cubic corner share an edge, and polyhedrality makes their
shared edge unique, so there are no other old vertices to
identify. If an old face already occupies the intended
new aperture, the corresponding slot cannot be a new
distinct face and is rejected. The appended graph is searched
for every simple cycle that might lift to 8,16,32.

The exact first extension yields 2,161,993 tested and 1,291
surviving concrete mark masks; the second yields 3,187,246
tested and 153 surviving. All 153 have L=H0, i.e. the
P0-anchored case has no survivors. In every survivor
both appended labels are smaller (P0/H0). These are
local patches, not full graph constructions.

## Odd-link contradiction

The P0-anchored exclusion applies at any smaller slot, so
a lower N1 has no P0 neighbors at all. Thus each of its
H0 seats forces another H0 at cyclic offset two (in fact
both offsets two). Start at any H0 and repeat +2. Since
2 generates the cyclic group of order 9, every slot must
be H0, contradicting the singleton rule. Together with the
independent P1 result this excludes all lower N1s.

## Exact cycle predicate and coverage

The native code is a speed-only exact predicate over a
Python-enumerated finite set. The base patches still use the
independent Python core cycle enumerator. For a generated
patch, the C routine fixes the least vertex s on a candidate
cycle, only explores vertices greater than s, uses a bitset
to exclude repeated vertices, and tests closure at s after
at least three distinct vertices. It requires that the
last vertex be greater than the second, discarding just one
orientation of each cycle. The length/mark test is
`d+m <= t <= d+2m` for t=8,16,32. A search branch with
`d+m >= 32` is stopped only **after** testing its current
closure, because another vertex strictly increases d+m.
Each patch has fewer than 64 vertices (asserted), so the
integer vertex bitsets are exact. 4,500 seeded mark masks
are also independently compared to the explicit Python
cycle lists in replay.

The native wrapper additionally prunes a proposed shared
edge set before ordering it if it uses a vertex more than
twice, uses a saturated old cubic vertex only once, or its
already determined mark count makes the new face impossible.
A saturated vertex used just once cannot meet any new gap
edge; if the new face used two old edges there, both would
have had to be chosen as shared by polyhedral incidence.
Thus this prefilter removes only cases the unrestricted
gaps would reject anyway. All other coverage logic is
identical to the previously replayed edge-order/gap generator.
