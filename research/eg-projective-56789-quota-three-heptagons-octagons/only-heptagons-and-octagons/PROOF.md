# Projective max-nine: quota-three when all larger neighbors are heptagons or octagons

This additive result covers one new case in the projective
polyhedral cubic-core setting of the preceding theorems.
Let the finite simple connected core have a polyhedral
cellular projective embedding and faces of size 5–9.
After arbitrary partial triangle truncation an 8-, 16- or
32-cycle exists if each nonagon independently satisfies one
of: at most two larger neighbors; at most one nonheptagonal
larger neighbor (no quota on heptagons); the already allowed
contiguous exception-block option with heptagon support;
or exactly three larger neighbors, all heptagons/octagons.
Here “larger” means size at least seven. Equivalently, adding
the new case of three octagons to the published/previously
replayed cases suffices for the last option. There is no
three-octagon spacing restriction. This is exact but not
Lean-formalized and does not settle every quota-three case.

Use the unrestricted marked palette P/H/B reduction from
the previous packets. The smaller faces are low P0/P1/H0
or high H4, with no opposite edges. Each O slot is an
octagon labeled O1/O2/O3 by mark count. Marked-cycle lift
intervals and perimeter checks use the preceding framework.
The new three-O case has no B or N partners, and exactly
six smaller neighbors. All claims below concern this case.

## Homogeneous low

A low N1 has at most one P0 (otherwise two P0 leaves
give d15,m1) and at most two P1 (they use its two
marked edge seats). An H0 cannot be adjacent on the
link to another smaller face, because each actual
three-face disk with H0 and P0/P1/H0 gives d14 or15,
with one boundary mark. So each H0 forms a singleton
smaller run. There are at most three smaller runs:
with any P, at most two H0 and three P; with no P,
at most three H0. This does not reach six smaller
seats. N2/N3 cannot touch a smaller low face.

For homogeneous low N0, any isolated octagon seat
has two smaller flanks. Since N0 only permits O2/O3
and O3 sees neither low smaller type, it is O2 and
each flank must be P0/P1 (not H0 by O2 palette).
With two P0s the known two-facet diamond replays
as 6/0 in the heptagon-dominated antecedent;
with one P1 and one P0 the earlier fragmented-O
fan cuts at its first P0 extension (12/0); with
two P1 the earlier forced K4 or induced path
proof applies. These patches need no condition
on how many other larger neighbors N0 has.
Hence no isolated O. On three O seats this
forces one contiguous O run. One outer smaller
flank is P0 or P1 and the first O is O2.
The next two Os are O2/O3. The exact
P0/O2/(O2|O3)/(O2|O3) fan closes in the
contiguous-octagon packet; the analogous P1-start
fan closes here, with final counts 3563,2922,3732,
3428 and no survivors. Its first actual facet
N0/O2/P1 is unmarked at the common corner; P1's
mark is the far end of its mixed O2 contact
and O2's other mark is chosen elsewhere on
its boundary outside N0 and P1. The new exact
extension handles every optional contact and
mark. Thus homogeneous low N0 is impossible.

## Mixed with all three O seats separated

N2/N3 cannot meet smaller low faces, so mixed
N is N0/N1. All three smaller runs are
nonempty. Each is uniform in color; exactly
two O seats separate opposite colors, leaving
one “extra” O seat between same-colored runs.
If this third seat is in the high arc joining
the two transition O seats, each transition
still has its exact H4 high flank, and the
entire low run is consecutive smaller faces.
The earlier isolated mixed N/O/O fan cap
proof applies unchanged. It only selects
the transition octagons, their actual flank
types, and some consecutive smaller faces
of the lower arc. The high arc's interior
faces are not selected. Its use of distinct
endpoints near high H4 uses the total number
of seats between transitions, still seven
(including the extra O).

If the third O lies in the low arc, then
it has two smaller low flanks. For N0
this is the impossible isolated low O
case above. For N1, it separates the low
smallers into two runs, both adjacent
to transition octagons at their other
ends. An H0 makes its own run singleton.
In a mixed N1–O edge with low H0 flank,
the exact earlier two-facet ledger forces
O1 and the N1 mark at the far high H4
edge endpoint (not on the shared N–O
edge). If both low runs were H0, this
would require the same mark at two
distinct extreme high edges: the high
run then has four distinct smallers,
so those edges have no common endpoint.
If one is H0, the N1 mark is already
high, and no P1 seats can occur, so the
other run is a singleton P0 (at most one
P0, and H0 cannot mix with P0 in a run).
If neither run contains H0, at most one
P0 and two P1 occur. Distinct low runs
are separated by the third O, so no two
P1 seats in different runs can share
the unique N1 mark. Thus one run is
a singleton P0 and the other consists
of P1. In a mixed N1–O with low P1
flank, the earlier ledger forces O2
and the N1 mark at its common low
corner (on its N–O edge). An inward
second P1 cannot contain this mark
since the marked outer corner already
belongs to the three faces N1,O2,P1,
and cannot contain a fourth. Thus
the P1 run is also singleton.

It remains to check the oriented
low arc (H0 or P1), O, P0. Begin at
the actual transition diamond with
H0/O1 or P1/O2, plus the known high
H4 (low/high flanks do not touch).
Extend the intervening low-arc O at
the far N1–H0/P1 corner: it is O1
if it sees H0, O1/O2 if it sees P1,
since O3 cannot see either. The
exact incremental face cover tests
97 masks, all containing a target,
before needing the P0 on the other
side. This finishes three completely
separated slots.

## Mixed with two consecutive O slots

If all three O seats are consecutive,
color is homogeneous on the other six
smaller neighbors, already done. The
only remaining spacing is a consecutive
pair plus a separate single O. In a
mixed N, the smaller runs alongside
the pair have opposite colors (and so
do the two flanks of the isolated O).
Orient the pair from low to high as
the known rim word L,O_a,O_b,H4.
N is N0/N1; L is P0/P1/H0; O_a
is O1/O2 (low adjacent), and O_b is
O1/O2/O3. Start at the actual N/L/O_a
corner, whose selected three-face
patch is prescribed by face sizes.
Enumerate all center, low and O_a
marks compatible at shared vertices,
then append O_b and H4 in this known
order with all optional old contacts.
If the next face would have to be a
previously selected face, a different
actual link seat would be identified,
impossible by simple duality. All
positive and true zero gaps, exact
pair perimeters, masks and cycles are
checked. The only survivor type is
N1/P0/O1/O3/H4, with three marked
patch rows. If its low run consists
only of P0, then its outward flank
is the isolated transition O1/O2.
If the low run is longer, the next
face after P0 can only be P1 (no
P0–P0 pair and actual N1/P0/H0 gives
d14,m1). At the opposite endpoint of
N1–P0 extend that next face, allowing
all optional contacts to existing
faces. There are 1,377 such masks
and zero survivors, without needing
the farther high flank of the isolated
transition O. This excludes the last
spacing.

## Combining the cases

The new branch contributes no mixed
or homogeneous-low N. It has no
N–N or N–B edges since its three
larger neighbors are octagons. So
the earlier mixed closure, color
agreement and proxy-high/isolated-
nonagon argument all apply unchanged
with these extra homogeneous high
faces. This establishes the stated
broader family.

Antecedents: at-most-two c5c55fbaea683380d0a0928a2a6e141c1c246c2ece0d47e28a7a137671db1eed,
any-quota heptagon dominated 9010bb3c3072230b7750d956e4fb39382840c600961f03d40c0b45d64abe8c95,
contiguous exception block with N endpoints 3003fd8cdd7dcb67194bc7326be945006a21c2a74b3b4be0f516a95cffe6b181,
fragmented homogeneous-low B/O 7785ed0e900e0cc83bc2e18ee758dcd2d1b24b8c7e860140f16fa9af913f7cac,
and B+O+O quota-three ddeb9d34079e4217274f0fa9cf0214fe8ffddf59a9e3966518e59fa9810391ac.
