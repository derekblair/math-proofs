# Projective max-nine: four pairwise-separated larger neighbors

In the finite simple connected polyhedrally/cellularly embedded
projective cubic-core setting with faces 5–9, arbitrary partial
triangle truncation has an 8-, 16-, or 32-cycle if each nonagon
either has at most three neighbors of size at least seven,
or has exactly four such neighbors in pairwise nonconsecutive
seats of its cyclic link. There is no type restriction on the
four larger neighbors. This is an additive scope beyond full
quota three (SHA256 edbbfa7df39dfe1560a7a499444433397c799ddd814dddc0a01f43da69a96e94).
It is exact but not Lean-formalized; full quota four is open.

Use the unrestricted P4/P5/H3/B2 and N8/N9 exclusions.
The smaller low types are P0/P1/H0, high H4; B0 is low
and B3/B4 high. None of these low/high types touches
the opposite color. Mark interval checks and the previous
selected-patch exact edge-gap gluing convention apply. Assume
no (8/16/32) lift. Any four separated larger seats have exactly
four smaller runs with lengths (1,1,1,2) in some order.
No B0 can occur at such an N0, since its smaller flanks
would both be P0 (otherwise the actual N0/B0/smaller
triangle has a 16 lift), giving the unmarked N0/B0/P0/P0
two-facet perimeter-16 patch. N1/N2 cannot meet B0.
At N3 all smaller neighbors are H4, incompatible with
adjacent B0 in its link. Thus every heptagon of the
new separated four-slot case is high.

## Mixed edges and the high-run choice

A mixed N sees both smaller colors. At separated
four-slot Ns a true transition edge is to a larger
neighbor whose actual immediate flanks are smaller
of opposite colors. There are two or four true
transitions. They are N/O; a high heptagon cannot
be a transition and occurs only inside a high arc.
All preceding quota-three mixed cases that survived
their local adjacent-pair tests likewise have two
true transitions, with smaller opposite flanks.
A true N–N edge is true at each endpoint, since
the smaller flanks are shared. Every mixed N is
N0/N1 and every true O partner O1/O2 as before.

The quota-three packet's two-true-edge band exclusion
requires the high ends of the two selected rungs at the
common nonagon to connect along one arc of that face;
this held automatically when there were two true
transitions. In the new four-transition case, for a
true N–N edge A–B, at each end take the other true
partner at the opposite end of that same high run.
It exists because the high side must eventually
end at a transition; intermediate nontransition
neighbors do not change color. This choice gives
exactly the required shared high arc at A or B.
No new selected labels are introduced. Consequently
the band exclusions apply to these two pairs of true
edges, and the same one-edge cone eliminates A–B:
both other partners must miss the opposite N, are
distinct, and must touch the common H4 by the
d24/d25 triangle-and-leaf argument. Its four mixed
spokes first exclude N0 from any true N edge, then
yield the exact previous H4+P4/C4 cone of N1/O2s.
No true N–N edge remains.

## With only octagonal true transitions

Earlier quota-three instances close as in their proof.
For a new mixed four-slot nonagon choose any true O
and follow its lower arc toward the next true transition.

For N0 its first lower flank is P0/P1 (O2 is the
only possible true octagon for N0). If the next face
after that lower flank is already O, it sees a smaller
low face and hence is also O2. The isolated mixed
fan N0 with two O2s around one smaller P0/P1, plus
the actual high H4 of the first O, was excluded
without testing any flank of the other O. So it works
even when the second O is a nontransition. If
next is N, it is N1 (it sees a smaller low face,
N0–N0 forbidden). The exact earlier extra-N
low fan gives 324/0, no requirement on farther
positions. If next is smaller, the earlier
66/8 local extension forces P0 followed by H0.
A third smaller is excluded by the next test
(or P1–H0 forbidden consecutively). A next O
cannot meet H0 with N0 by the pair palette;
a next N is N1 and is excluded by the previous
404/0 fan. No low B occurs as shown above.
These exhaust the outward lower slot possibilities.

For N1, if a true O has low flank P1, the previous
mixed signature forces the N1 mark on their low
shared corner N1/O2/P1. The next smaller cannot be
another P1 (it could not contain this already
three-face corner) or H0 (actual N1/P1/H0 16 lift);
P0 is the prior actual next-face fan excluded
by 14/0. If the next face is larger, it is O1/O2
or N0/N1 by the known adjacent P1, with no B0.
The previous exact low-slot O/N extensions apply,
even with unknown flanks farther along. Those
checks used only the selected true edge, known
H4/P1 flanks, and the next O1/O2 or N0/N1. The
same applies if the lower flank is H0: no
further smaller can be next to H0 on N1, no
B0, and the next O1 or N0/N1 was checked
by the same low-slot extensions. These
last exact checks do not require the next
face to be a nontransition. Thus every true
O at N1 has P0 as its smaller low flank.
There is at most one P0 (two independent
P0 leaves would give d15,m1), so all true
Os use that same singleton P0 and there
are exactly two of them. The prior
singleton-P0 mixed fan with its known high
H4 gives the target again. No mixed Ns remain.

## Homogeneous four-slot cases

An N1 with all five smaller neighbors low has
at most one P0 and two P1; the single length-two
smaller run cannot contain H0 by the d14/15,m1
actual triple patch. Thus it is P0,P1 or
P1,P1. No additional P1 lies in a different
run, because the sole N1 mark cannot belong
to two edge seats in different runs (separated
by a larger seat). In the P0,P1 case, orient
from P0 to P1. All other smaller seats are H0.
The sole N1 mark lies at the far corner of
its P1 edge (P0 unmarked), so the next larger
face E is mixed to N1 and sees H0 on its
other flank. It cannot be B0 (N1 restriction)
or O1 (N1–O1 ordinary), O2/O3 (H0 forbids),
or N0 (unmarked), N2/N3 (no H0). Thus E=N1.

In the P1,P1 case the sole N1 mark is
their actual common corner: no additional
P1, and at most one P0 among the three
singleton runs. At least one of the
singleton runs on either side of the
length-two run is H0. Orient toward that
one. The next larger E sees P1 and H0,
so E is O1 or N0/N1. These are all
possibilities by the pair table.

For either case, start the exact known
actual three-face triangle of N1 with
the two neighboring pentagons. The single
mark on N1 is either the central triple
corner (P1/P1) or its prescribed far
edge endpoint (P0/P1); the small faces'
marks agree exactly. At the next far
corner choose E with all optional prior
contacts, gap orders and positive/zero
perimeter compositions as before. A next
face is a distinct slot in the simple
N1 link, so prior face identity cannot
fill it. Exact replay gives 11 (P0/P1)
or 40 (P1/P1) compatible E masks, all
containing a lift, without needing
any further extension. This excludes
low N1. Low N2/N3 cannot meet smaller
low faces, so every low N is N0.

A low N0 of the new case cannot see
B0 (isolated B0 patch) or any O
(isolated O with two smaller low
flanks, prior P0/P1 two-actual-facet
or K4 rules). Any N partner has
an actual smaller low common flank,
so would be low N0 as well, forbidden
by the unmarked 16 pair perimeter.
Thus no low N of the new case remains.
For an older quota-three N an N–N
contact to a new four-slot N always
has a smaller common flank (new slots
are separated), so nothing interferes
with the earlier homogeneous-low and
proxy-high finish. The quota-three
global completion applies unchanged.
