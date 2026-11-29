# Exact P21 old-unmark chart projection

Use the [P21 pre-census](PRE-CENSUS.md) in the isolated 14/14 frame:
one unmarked **old**, exactly two units of old known-stock loss, and
17 exact triples. Under no BASE at a saturated old, four chart IDs
(1, 11, 16, 38) are already contradictory. Thus in those four charts
there is a BASE receiver, with the [shared charging rule](../i103-prune/fixed/FIXED-TRIPLES.md#one-shared-budget-including-these-base-payments).
No other chart is paid by this projection.

Run `python p21/verify_old.py` from the parent dossier directory.
It extracts only the two pinned census scripts, builds a C++17
projector, and checks the exact counts. The generator uses the raw
support family from `shapes(2)`, before graph isomorphism reduction:
an abstract support isomorphism that interchanges old and ghost
labels need not preserve the chart constraints. The generated input
has 24,281 labeled support representatives before chart embedding.
No solver or floating-point computation is used.

For every one of the 12 old charts and every raw support the
projector considers all injective maps of the eight marked old
labels and the unmarked old label onto all nine chart positions.
Forgetting the order of ghost labels costs nothing here: the tests
are invariant under their permutations. A physical two-owner
column, including Cp, cannot occupy a chart edge since one of its
two root incidences is lone. A marked old is saturated when its
augmented support degree is three, with one extra if it is the
assigned Cp target. There is one singleton at each marked owner.
For safety the filter does not require saturation at the unmarked
old, even when the stock would make it saturated.

At each saturated marked old, compute the three ghosts plus the
chart positions of distance at least three. Subtract the physical
two-owner contacts in this pool, giving each unplaced contact
full credit until it is placed. Reject if the number of separated
full owners exceeds capacity 3, 1, 0 at chart degree 2, 3, 4.
Outside degrees 2 through 4 the marked-eight atlas has no root.
When a marked old is the nonlone Cp target it uses its unique
zero far slot (capacity at most two at degree two; degree three
or four is impossible). When c=0 the count does not distinguish
absence of Cp from Cp with a ghost target, and uses no extra Cp
restriction on the chart. Finally use the sharpened pair cut. If two saturated marked old
roots are separated, a blocker requires at least two distinct shared
triples. The third owner of any shared triple cannot be a chart
neighbor of both. Each triple therefore consumes a zero far slot at
at least one of the roots. There is at most one such slot at degree
two and none at higher degree or at the marked Cp target. Thus both
separated roots must be degree two and not the Cp target.

For a separated pair of degree-two saturated marked old roots,
the two required triples use the two zero slots, one per root.
Each is light (not zero) at the other root; otherwise both zero slots
would be spent on one triple. The unique zero triple at a root
must contain all its separated saturated marked old partners.
There can be at most two; if there are two, they must be adjacent
in the chart, because the same triple must be nonzero at both.
Final surviving counts by chart are:
`1:0, 7:5616, 11:0, 13:46088, 15:22596, 16:0, 18:12596,
19:154060, 20:2880, 26:12960, 35:1244064, 38:0`.

The successive prefix counters are reproducibility controls;
the final column counts surviving labeled embeddings, not
distinct graphs. A nonzero entry is not a host construction.

The four empty fibers are scoped paper/exact deductions. The
C++ census and graph-to-census argument are not checked in Lean.
This is not a closure of P21 or order 62.
