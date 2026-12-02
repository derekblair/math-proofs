# Projective max-nine: all quota-three heptagon links and the homogeneous obstacle

In the established finite simple connected cubic-core,
polyhedral cellular projective setting with faces 5–9 and
arbitrary partial triangle truncations, we obtain:

1. **A larger family theorem.** Add all nonagon links with
   exactly three larger neighbors, at least one a heptagon,
   to the previously allowed alternatives, without a
   spacing or other-type restriction. The 8/16/32-cycle
   conclusion remains true.
2. **An obstruction for the full quota-three problem.**
   A counterexample with at most three larger neighbors
   at every nonagon has a nonagon with exactly three,
   none a heptagon, and both low and high smaller neighbors.
   Since the all-O quota-three case is already closed,
   at least one of its larger neighbors is a nonagon.
3. **A local refinement.** Such a mixed nonagon with exactly
   one nonagon partner and three pairwise nonconsecutive
   larger seats cannot have that nonagon partner be a
   nontransition. This does not prove the remaining mixed
   NOO/NNO/NNN cases.

Here “larger” means size at least seven; smaller degrees
are five and six. No general quota-three solution, no
priority claim, and no Lean verification are asserted.

## Inputs and exact patch convention

Use the unrestricted P4/P5/H3/B2 and N8/N9 reductions.
Smaller low types are P0/P1/H0 and high H4; low B0,
high B3/B4, and smaller and B of opposite colors
cannot touch. In a selected actual corner triangle
the three faces meet along exactly the three known
edges and give a disk, as in the prior geometric
covers. A pair of selected faces can meet only along
its shared edge (cubicity makes any common corner an
edge endpoint). Hence local patches are recovered
from capped embedded selected-graph boundary walks,
actual dual triangular facets, and all positive
lengths between successive shared edges. An actual
triple corner gives a zero gap. Use every permitted
mark placement and every simple patch cycle; core
length d with m marks lifts throughout [d+m,d+2m].

When adding an actual next neighbor along the
nonagon link, the two preceding faces fix the
pivot corner on their shared edge. The prescribed
next slot is a distinct dual vertex from the others
(simple link), so a previously occupied third
face cannot substitute for it. All optional shared
edges to old faces, their orders and the positive
gaps are enumerated. No missed vertex identification
is possible by cubicity and polyhedrality. The
exact replay includes any unknown outside facet
possibility, which may overcount safely.

Use the previously verified at-most-two mixed
closure, all quota-three heptagon/octagon-only
cases, and the arbitrary-quota heptagon-supported
contiguous exception block with nonagons at ends.
For (1) focus only on a new q=3 case with exactly one
B and two exceptional O/N neighbors, at least one
N. If the exceptional seats are adjacent, the old
contiguous exception block already covers it.
Otherwise those seats separate two nonempty runs
of smaller/B seats, each monochromatic. Homogeneous
means the two runs agree; mixed means they differ.
The two exceptional seats of a mixed case are then
its two transitions in the sense that their two
actual flank faces have opposite colors.

## Mixed with low B0

N1/N2 cannot touch B0. At a mixed N3 with B0,
all six smaller seats are H4, so B0 must be
bracketed by its two exceptional seats (otherwise
B0 would actually touch H4). The B0 is the entire
lower run. Exceptional neighbors touching B0
are either O1 or N0/N3 by the pair palette.
The two actual corner triangles at the N3/B0
edge are known. Select N3, B0 and the two
exceptional neighbors, then the H4 at the far
corner of one exceptional edge. The exact
double-facet diamond/K4 + next face replay,
with all optional old edge contacts, has
152/0 when at least one exceptional N is
used (the previous two-O rule had 16/0).
This locally excludes mixed N3.

At a mixed N0 with B0, B0 cannot be isolated
between smaller faces (then both flanks are
distinct P0 and the unmarked two-facet
N0/B0/P0/P0 patch gives 16). B0 cannot touch
an O2/O3, the only octagons compatible
with N0. Thus B0 is adjacent to an exceptional
N. This N partner touches B0 and N0 and
therefore is N3: N1/N2 cannot touch B0,
and N0–N0 is forbidden. In the mixed case
its opposite flank on the N0/N3 edge is the
first smaller face of the high run, H4, since
the sole B0 lies on the low side. Thus
N0/N3/B0/H4 is the induced exact diamond,
with both actual N–N facets known. All ten
compatible base mark masks contain a target.
No extension assumption about the N3's other
neighbors is needed. Hence a mixed new N
cannot have a low B0.

## Mixed with a high B3/B4

N2/N3 cannot see any smaller low face, so
only N0/N1 are possible. The entire low run
consists of smaller faces and the B is in
the high run. If the B is one high flank
and the high run contains another face,
the next high seat is H4. Anchor on this
transition edge and its smaller low and
heptagon high flanks (they are nonadjacent).
If the transition neighbor is an O it
is O1/O2, and the previous B+O+O packet
covered this anchored extension (1,472/0).
If it is an N it is N0/N1, since it sees
a smaller low flank. The analogous exact
diamond and one extra H4 gives 1,016/0.
Both checks enumerate all optional contacts.

If the high run is the B alone, the lower
run contains six smaller faces. N1 cannot:
at most one P0 (two would give a d15,m1
induced patch) and at most two P1 (only
two mixed edges); an H0 cannot touch any
P0/P1/H0 consecutively on its link, by
the actual d14 or15,m1 faces, so cannot
occupy a longer lower run. For N0 the
two exceptional partner types are O2
or N1, since they have a smaller low
neighbor and N0–N0 is forbidden. Anchor
the N0/Bhigh/partners double-facet patch.
For O2/N1 add the actual smaller flank
of O2, a P0 or P1. All 135 masks contain
a target. For N1/N1 use the actual
smaller flank (P0/P1/H0) of either
partner, giving 201/3. Add the smaller
flank of the other N1, distinct because
the low run has six seats. The next
96 masks all contain a target. An
optional partner chord is included.

Thus the only not-yet-locally-excluded
mixed case is a Bhigh strictly inside its
high run. Here both exceptional contacts
have actual smaller low and H4 high
flanks. This is exactly the old mixed
problem on the two exceptional seats:
high B in the middle of the high run
does not appear in any selected needed
patch or change any optional O/N
contact. Its inclusion still leaves
seven seats between the two exceptions
across both runs, and the low run has
only smaller faces. In particular all
extreme high-run edge separation and
low-prefix arguments transfer.

## Global aggregation and homogeneous links

For (1), all mixed active vertices
are old quota-two mixed Ns or the new
effective-two mixed Ns just described.
Their N–N partners have opposite
smaller shared flanks and therefore
are mixed. Their graph of larger
O/N contacts is exactly the old
degree-two situation: every new
mixed vertex still has only two
such partners. Hence the earlier
mixed component proof applies,
including its induced N paths,
H4 saturation, cones, Möbius-band
exclusions, and isolated mixed
O/O fan. It only uses the two
O/N partners, their actual small
flanks, and short ordered lower
prefixes; the internal Bhigh of a
new mixed vertex supplies no extra
O/N chord. Thus all Ns are homogeneous.

For any N–N edge in these scopes,
a common smaller flank establishes
color agreement. If the flanks are
both larger, an old endpoint from
the heptagon-dominated/contiguous
block scope has a common B at
an external side of its N-end
contact; or a new endpoint has
three larger slots (its partner
and both flanks), hence its
unique B is a common flank.
Each such B agrees with its
homogeneous N, and gives the
agreement at both ends. Thus
no low N can touch another low
N0 (unmarked d16). Low N1 is
ruled out at all quota-three
vertices: at most one P0 and
two P1, with every H0 singleton
in its smaller run. At most
three smaller runs means at
most five smaller neighbors
if any P, and at most three
otherwise, contradicting six.
For a newly added B neighbor,
its color agrees through its
run. If no nonagon partners
occur, the previously verified
fragmented homogeneous low B/O
lemma excludes every larger
contact. Thus all low N lose
their larger neighbors, and
the existing proxy-high octagon
and isolated-low-N finish
applies, proving (1).

For (2), assume every quota-three N
without heptagons among its larger
neighbors has homogeneous smaller
color. Such extra vertices cannot
be mixed partners of any active
vertex (a mixed transition N–N
has common smaller flanks of
opposite colors). Therefore the
same effective-two mixed proof
still eliminates every mixed
N, with the homogeneous extras
allowed in the ambient graph.

All low quota-three N are N0
as above (N2/N3 cannot see a
smaller low). Suppose a low N0
without heptagons has an N
partner. A common smaller flank
would make the partner low as
well, hence N0, impossible.
So every N partner occupies
the interior of a consecutive
larger run at that N0, with
larger seats on both sides.
There are only three larger
seats, so at most one is an
interior seat. The only
pattern with an N partner
is then O–N–O in consecutive
seats. Both end Os are O2
because of their outer
smaller low flanks, which
are P0 or P1. The N middle
is N1/N2/N3 (N0 forbidden).
Select the consecutive fan
beginning at one such low
flank, followed by O2,N,O2.
For flanks P0/P1 orient the
word so the first is P0;
this is simple reversal of
the selected cyclic link.
The source handles the three
unordered flank-type pairs
and all three N labels. All
exact branches are already
blocked when adding the
second O2 (at most 25,790
masks in any case). No
assumption on the partner
N's own neighbors is used.

This eliminates the only
new possible low N partners
under the homogeneous
assumption. The three-O
case was already verified.
Any N–N edge between
homogeneous vertices with
no common smaller or B
cannot be low/high, because
a low endpoint with such
an edge was just excluded.
Thus the same proxy-high
and isolated-low closure
gives a contradiction,
proving (2).

## Optional local reduction for a nontransition N seat

For (3) focus on a mixed q=3 N with one
N partner, two O partners, all larger
seats separated, and its N seat a
nontransition (both actual smaller
flanks same color). Both O seats are
the transitions. If the extra N is
in the high arc, the old isolated
mixed N/O/O proof uses only its
boundary H4s and the lower consecutive
smaller run and applies unchanged.
Otherwise the low arc is split into
two smaller runs by the extra N.
For N0, either transition O is O2
with low flank P0/P1. Using the old
isolated mixed fan, if there is a
second smaller after that flank,
it must be H0 from P0, and a third
smaller is forbidden. Hence choose
the new nontransition N either
immediately or after P0,H0.
This new N is N1 since it sees
smaller low and N0–N0 forbidden.
The two exact ledgers are 324/0
and 404/0.

For N1, the same local singleton
analysis as in the all-three-O
extra-low-slot branch shows the
two lower runs are singleton
H0/P0 or P1/P0: H0 forces the
N1 mark high at its transition
O1 (two H0 runs would demand
two distinct high corner marks);
without H0, two P1 runs cannot
share the N1 mark across a larger
slot, so one run is P0 and the
other starts P1 whose mark is
on the transition O2 edge. Any
inward second P1 would be a
fourth face at that marked
corner. At the H0/P1 side
choose the actual mixed O/H4
diamond and then add the
nontransition N at that
H0/P1 corner. It sees that
smaller low so is N0/N1.
The exact extension gives
323 masks, zero survivors.
All future external face
labels are irrelevant.
