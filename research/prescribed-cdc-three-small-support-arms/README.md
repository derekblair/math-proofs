# Robust six-mark centers whose arms use at most three labels

Let a physical trivalent tree with six prescribed leaf marks admit
a separating vertex such that each of the three incident arms
contains at most three distinct marks. After identifying leaves
with their common mark, suppose every cut separating nonempty
groups of marks has size at least four. Then the tree admits an
exact nowhere-zero Klein-four flow on the marked quotient. In
particular, this closes an unbounded subclass of no-common-edge
centers. No bound on the number of literal tree vertices or
repeat occurrences is used.

For each arm keep its actual support, exact admissible mark load
profile at stem 1, and both exact cut costs at each separating
mask, with the outside stem vertex pinned in turn to sides 0,1.
Cut values clip at 4. A child-colour order at a fork assigns the
two distinct other nonzero colours. XOR the corresponding loads;
take the union of the two orders. For a cut and pin x, the
fork cost is min(4, child0[x]+child1[x], 1+child0[1-x]+child1[1-x]).
At a leaf the cost is zero if its mark is on the pinned side,
one otherwise. At the unrooted center, there is no added edge:
the true cut cost is the minimum of the sums of the three arms
under each common pin. Thus all 31 bipartitions of six marks are
tested in both orientations. Clipping can only turn a term
above threshold into the threshold, preserving each inequality.
No cut threshold is inferred from the flux.

A row dominates another if the support agrees, the exact flux
is a subset, and all cut coordinates are at least as large.
Palette image, XOR, union and the cut recurrence preserve this
direction of dominance. A fixed-point frontier that covers
the leaves and all forks therefore represents every rooted tree
by a dominating row. It is enough to test robust row triples:
if the original arms support a robust center, replacing them
by dominating rows preserves all cut requirements. A zero
sum of loads in the rows also gives a zero sum in the original
actual profiles by subset direction. Each arm is handled in
at most three local labels with appropriate embedding. A cut
constant on an arm contributes pair (0,1) or (1,0) exactly,
while nonconstant cuts restrict to the local support and use
its recorded value (swap pins when complementing the mask).
All center color orders are equivalent under simultaneous palette
renaming; use 1,2,3 on the arms in this order.

Both independently constructed frontiers have 85 labelled
rows: 1 per singleton support, 4 per two-label support, and
70 on three labels. The producer excerpt uses the existing
typed-core indexed monotone frontier, with periods explicitly
disabled. The independent auditor uses full packed marker words,
literal palette orders, an ordinary pairwise dominance test,
and direct cut/contact comparison. They agree on the 15 possible
support-incidence patterns up to mark and arm permutations and
164 robust frontier triples: four of sizes (2,3,3) and 160 of
sizes (3,3,3). Every one has exact load contact.

The Lean 4.27.0 file carries the 85-row finite table and checks
its leaf coverage and exact fork closure under dominance; it
also independently checks completeness of the 15 incidence
patterns and all exact cut/contact tests. The finite checks run
using native_decide. The arbitrary-size extension is the
mathematical induction on the exact recurrence described above;
the Lean file does not formalize physical trees themselves.

Replay: LE=/path/to/lean ./replay.sh. No connectivity of the
labelled common core is assumed beyond the existence of this
local separating three-arm arrangement; within the six-support
problem its arms are all proper.
