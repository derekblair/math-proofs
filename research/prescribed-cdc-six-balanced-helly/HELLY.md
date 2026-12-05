# Balanced Helly center exclusion for six-mark tree quotients

A robust six-mark tree quotient has at least four edges in every cut
separating two marked groups. Suppose there is a tree vertex such that
each of its three incident rooted arms contains at most four labels,
and every mark's minimal tree spanning its leaves contains this
vertex. Each mark must occur in at least two arms, since no marked
leaf lies at an internal degree-three center. Counting label-arm
incidences gives at least twelve and at most twelve. Consequently
every arm has exactly four labels, every label occurs in exactly two
arms, and the three disjoint groups of labels shared by the three
arm pairs each have size two (solve the three pairwise sums equal
to four). If a common-center robust six-mark obstruction exists,
this theorem forces any such center to have an arm using ≥5 marks.

Normalize the center stem colors to A,B,C by a global permutation.
We prove the quotient has an ordinary nowhere-zero F2² flow under
the balanced 4+4+4 condition.

## Full and stabilizing arms

If an arm has the full four-mark boundary profile, merge its four
labels globally, leaving separate the two labels absent from it.
The reduced graph is robust, since cuts respecting the merge
are original marked cuts. The robust three-mark theorem produces
a flow. The other two arms now match individually on their common
two labels (they are absent from the full arm). Restore the
four independent labels of the full arm, choosing its loads
to balance the other arms' four contributions. The total desired
load equals its stem color by balance of the merged label, and
is available since the arm is full in that stem palette.

If any original rooted arm is invariant under both palette-axis
translations for an old mark pair, merge those two in the
ORIGINAL six-mark quotient and solve the ordinary robust
five-mark case. Pull back and correct the discrepancy using
the arm's translation subgroup, preserving its stem. Thus it
suffices to test nonfull, pure-K-free rooted arm profiles.

## Project two arms, retain exact loaded feasibility

Take the B- and C-stem arms first. Their two shared labels are
hidden; the third A-stem arm has none of them, so their loads
must cancel at each. The other four labels are visible, two
in each of these two arms. Fix a tuple of loads at the hidden
pair; the B- and C-armed possible visible load tuples can be
combined precisely when their hidden values agree. Their XOR
loads on the visible labels automatically sum to A. We take
both palette orientations at the central fork (the second
is the tau image, where tau swaps B and C and fixes A).
Cut costs and boundary palette values are separate data.

If the paired projected profile is empty, the graph cannot
be a robust actual example: merge its four visible labels
globally, solve ordinary robust three-mark, and obtain a flow
balancing the hidden pair while the third arm is outside it.
If the projected profile is full, it matches any nonempty
third-arm profile. Pure-K invariance on any visible pair
also solves: merge that pair in the ORIGINAL six markings,
which leaves both hidden labels untouched. The robust
five-mark flow balances them separately, so restrict it to
the conditional projected atom, then translate to match.

## Safe marked cut envelopes

Read the exact 2,871 rooted four-mark state orbit representatives,
which include all nonfull ordinary rooted profiles. Every
mark relabeling is tried, keeping the four-label-support
cases. For a fixed colored profile we use the componentwise
MAX of all its labeled cut arrays, clipped at four; this
over-approximates actual jointly reachable cuts.

For a proposed partition of the visible labels, temporarily
assign the hidden two to arbitrary sides. With the virtual
parent on side zero, choose the paired center's side to get

    c_pair(M) = min(4, c_B(M∩labels_B)+c_C(M∩labels_C),
                       1+c_B(M^c∩labels_B)+c_C(M^c∩labels_C)).

The two original root cuts are monotone in their input
arrays, so this operation on upper arrays remains an
upper bound. For each fixed visible mask, minimize over the
four choices of the hidden labels' sides. This minimum is
still an upper bound on the true hidden-minimized cut.
First require each of the three nonempty hidden-only
masks to cost at least four, because the entire third arm
can be placed on side zero; an actual robust graph satisfies
this. Then aggregate componentwise max cuts per exact
projected color profile to keep all possible atoms.

Compare each retained atom with any third-arm profile:
an actual nonflow possibility is disjoint in loads and
for every proper nonempty visible mask must have atom-cut
plus third-arm cut ≥4. This last test covers both possible
midpoint sides by considering the complementary mask too.
Hidden labels can always be independently assigned to
minimize the chosen cut, since the other arm has neither.

The two paired arms can be treated as an unordered pair:
exchanging them exchanges their two visible groups and
swaps the B,C palette orientations already both included.
All S4 relabelings of the third arm are available.
No genuinely different placement is lost.

## Complete finite result

There are 9,011 distinct labeled, full-support, nonfull,
pure-K-free profiles after cut aggregation. Of 40,603,566
paired products, 18,465,742 pass the hidden-only cut gates.
None has empty load profile, 6,396,294 are full, and
10,721,271 have pure K. The remaining data give 2,176
distinct four-visible atom profiles. There are 153
disjoint-profile atom/third-arm pairs, and ZERO pass
the necessary cut gate.

Thus all robust six-mark quotients in the balanced (4,4,4)
Helly subfamily flow. This does not rule out a common center
with larger label supports, or the unique proper connector
case. This is a written graph proof and exact finite C++,
not end-to-end Lean.

## Replay

Run replay.sh. The literal old four-mark state table is the
previously audited finite certificate input. controls.py
independently tests directly labeled tree colorings and
literal cut enumeration of the conditional two-arm operation.
