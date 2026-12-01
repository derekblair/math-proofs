# Projective max-nine: quota-three links with one heptagon and two octagons

Add to the previously verified max-nine projective family the
following per-nonagon alternative: exactly three larger neighbors
(size at least seven), one heptagon and two octagons, at any
positions in the link. Then the same 8/16/32-cycle theorem
holds under arbitrary partial triangle truncations of the same
finite simple connected polyhedrally/cellularly embedded cubic
cores with facial sizes 5–9. Earlier independently allowed
options are not restricted. In particular, previous options were:
at most two larger neighbors; at most one nonheptagonal larger
neighbor; or at least one heptagon and a single contiguous
exception block with octagonal interiors and octagon/nonagon
ends. This extension is exact computer-assisted, not Lean,
and is not the full quota-three or max-nine case.

Use the unconditional P4/P5/H3/B2 and N8/N9 palette. Low smaller
types are P0/P1/H0, high H4; low heptagon B0 and high B3/B4.
These small/heptagon colors cannot touch their opposites.
When no low/high contrast occurs between the B and smaller
neighbor seats, a nonagon of the new option is homogeneous
just as before. If the two octagons are consecutive the
remaining seven seats are one continuous run and hence
homogeneous, so adjacency is already covered. Otherwise
there are two continuous runs of small/B seats, potentially
of opposite colors. We show the mixed case is impossible.
None of these newly allowed nonagons has a nonagon partner.

## Mixed N3 with a low B0

N1/N2 cannot touch B0. N0 cannot touch B0 in this particular
three-seat larger pattern: N0's octagons would be O2 or O3,
neither compatible with B0; therefore the B0 would sit
alone between smaller faces. Both such flanks would be P0,
giving the actual unmarked N0/B0/P0/P0 perimeter of 16
as in the prior any-quota heptagon packet.

The remaining N3 can only see H4 as smaller neighbors.
If it has B0 at all, that B0 cannot sit next to an H4,
so it is bracketed by the two octagons. Both are O1
because they touch B0, and they cannot touch each other.
All six smaller H4 seats are in the opposite run.
Select N3, B0 and both O1, with the two known actual
triangular facets at the shared N3/B0 edge. The outer
N3–O1 corner has actual next flank H4. The exact
initial dual diamond/K4 cover (including impossible
optional-edge rows harmlessly) and one next-face
extension yields 16 legal H4 extension masks, all of
which give a target. Thus no N3 remains mixed;
N2 always has smaller H4 and B3/B4 here.

## Mixed N0/N1 with high B

The only B is B3/B4. A homogeneous N is not at issue.
In a mixed N the high run includes that heptagon, and
the low run contains only smaller P0/P1/H0. Each
octagon is O1 or O2 because it has a low smaller flank.

If the B is not at an end of its high run, both
octagon edges have actual H4 flanks on their high
side. The prior isolated mixed N/O/O local proof
then applies unchanged. It uses that the link is
split into two runs by two larger O seats, their
actual low and high flanks, and the prescribed
successive smaller seats near the low run. Inserting
a B strictly inside the high run changes none of
those selected patches. In particular, the total
number of seats in the two runs is still seven.
The at-most-one P0 and at-most-two P1 on N1 and
the H0 singleton argument depend only on the
low run. The total high run size bounds still
ensure any two extreme high H4 contacts used
there have distinct far endpoints. No condition
on which face types lie in the middle of the
complementary run was used.

If the B is a high flank and there is another high
seat, the next high face along the same run is H4.
Anchor at that N–O rung, using the actual common
low P0/P1/H0 flank and the actual high B3/B4
flank. The two flanks cannot be adjacent, so
the selected induced dual diamond has its two
known actual triangles. Extend the next H4 at
the opposite corner of N–B, covering every
optional shared contact to either other face.
The check spans N0/N1, O1/O2, all low P0/P1/H0,
and B3/B4. There are 1,472 extension masks
and no survivor.

The only remaining high run is the B alone.
For N1 this would leave six smaller low seats
in a single run. There are at most one P0 and
two P1 neighbors; an H0 cannot sit consecutively
with any P0/P1 or H0 along N1 by the actual
three-face 16 lifts, so this is impossible.
For N0 both Os are O2 (O1 not a permitted N0
partner, and O3 cannot see a low smaller flank).
Select N0,B3/B4, and both O2. Its known actual
facets around N0–B fix the two selected
triangles. The optional O2–O2 edge is included.
The exact initial patch checker sees 7,466
compatible mark masks and zero survivors,
before using any other neighbor face.

All selected patches use the prior geometric
cover: the two prescribed actual dual facets
are filled; enumerate every other possible
optional actual triangle, capped rotations,
positive perimeter gaps and exact marks. At
an extension the next N neighbor is a new
dual vertex because N's link is simple, and
cubicity protects the required corner identity
and forbids a fourth face occupying it. Each
next face is reconstructed via its chosen
old shared edges, orders and gap compositions.
The completed patch scans every simple core
cycle of length at most 32 with its exact
mark count.

## Global finish in the greater family

The new option is always homogeneous by the
above, so it adds no mixed N. Any mixed N in
the enlarged family still has quota two, and
its N partners are mixed through their shared
lower/high actual smaller flanks. The prior
mixed-cycle proof therefore transfers. All
N–N color agreement remains as before because
a new B+O+O nonagon has no N partner, and its
N–B edge has color agreement by its uniform
small/B run(s). The new homogeneous-low cases
are already excluded by the fragmented B/O
lemma, which allows arbitrary O positions if
the small and B colors are uniform and there
is at least one B0. Thus all low Ns lose their
larger contacts and high Ns are still proxy-high
for the unchanged max-eight projective octagonal
localization. The previous isolated-N finish
gives the same 8/16/32 result.

Dependencies: the at-most-two mixed-N theorem
(Peter-EG-Max9-All-At-Most-Two-Large, SHA256
c5c55fbaea683380d0a0928a2a6e141c1c246c2ece0d47e28a7a137671db1eed),
the optional nonagon-endpoint block theorem
(Peter-EG-Max9-AnyQuota-Octagon-Block-N-Endpoints, SHA256
3003fd8cdd7dcb67194bc7326be945006a21c2a74b3b4be0f516a95cffe6b181),
and the low homogeneous fragmented B/O lemma
(Peter-EG-Max9-Homogeneous-Fragmented-Octagons, SHA256
7785ed0e900e0cc83bc2e18ee758dcd2d1b24b8c7e860140f16fa9af913f7cac).
