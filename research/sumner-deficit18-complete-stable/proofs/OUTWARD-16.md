# Stable deficit 18, the sole outward branch of order 16 (complete sole-branch cohort)

For n≥35, a qualifying normalized marking has p with d=n−18
incoming leaf jobs, one reserved outgoing singleton and one outgoing
branch of order 16. This packet is in the zero-inward-excess sector,
disjoint from the previous direct pass. The pinned compressed direct
census leaves exactly 15,316,695 rooted words in this shape. An initial
15,195,516 have a grouped certificate with actual host size 67 at
n=35 and median width at most six. Width seven and exact literals
settle the other 121,179, proving the entire sole-branch cohort.

The predecessor is [the pinned #234 direct proof](https://github.com/derekblair/math-proofs/blob/832657d632d271984a8c1284c8b97c147fb62fba/research/sumner-deficit18-stable-compressed-direct/PROOF.md).
Its leaf-refined.js is included verbatim (SHA256
26f12258e0c6c9f67828cc6353a55bdb90c1adadad1933466a87834c7657417e).
The predecessor certifies the unrooted branch capacities used here,
including 2b−2 for b≤15 (b≥2), and 31 for b16, and its other path,
leaf and two-center refinements. The floor in Dross–Havet's few-leaf
bound follows from the integral gamma bound in their proof of
[Theorem 4](https://arxiv.org/abs/1812.05167).

## Exact expansion of only the failed profiles

Rather than expand the billions of candidate trees, memoize each
failed type together with its depth and pre-existing right job queue.
For each first-level type formula, first check stopping the path
here. If the queue passes, the formula contributes nothing. Otherwise
a tree in the formula fails exactly when every attempted positive
child continuation fails. The queue of a continuation depends only on
its child type and the multiset of the other slots, not on the shapes
behind those slots. Thus repeated occurrences of one child type
are restricted to multisets of the recursively failed roster.
An occurrence of multiplicity k in a recursive group of weight w
contributes binomial(w+k−1,k). Multiply over distinguishable profiles
and by the original negative forest coefficient, which remains exact
and independent. Retain the entire recursively visible multiset of
positive children, labelled by order, attached leaves and named
surplus. For each memo state compare the expanded weighted count
against noArm from the pinned predecessor; this produces 44,901
disjoint full profiles of total weight 15,316,695. The off-profile
negative mass and leaf count are inferred by subtraction.

The absence of negative mass ≥11 among misses has a direct explanation.
At a reachable positive path node of depth i≥1 and attached negative
mass M, remaining nonreserve right volume is at most 16−i−M. When
this is at most three, all right jobs other than the reserve attach
at positive depth and their offsets are at most one (sizes ≤3, surplus
≤1). A positive-offset prefix precedes the reserve of offset zero and
has at least one unused unit of mass, so its offset fits. Every other
offset is nonpositive. At possible M=11 and i=1 with four remaining
vertices, failure can only occur if they form a single order-four
right job. Following it uses another vertex and brings the remaining
right volume to at most three. Every left job in these direct
considerations has adequate margin by the pinned proof. Hence no true
direct miss has M≥11.

## Grouped certificates and extension

Use the previously verified adaptive grouped median method from
the pinned stable deficit-17 pure-outward packet at
research/sumner-deficit17-stable-zero-excess. Place p in the core,
use any retained connected positive child paths, and any interchangeable
p-inleaves. Assign each off-core positive branch a right job with its
own cap; assign the hidden incoming forest at each selected vertex a
left job with its safe mass/leaf queue cap (negative DP from the same
source). All external p leaves form one zero-surplus left job.

Model-specific job deadlines use both block position and actual arcs
inside the width-h median pattern, as in the pinned proof. The
common-split checker intersects the allowable left-width sets over
every model before allowing dependence of the core injection on
that model. Each accepted witness is checked again by a deadline
formula applied to the actual order 67. A direct permutation optimum
checker reproduces every median word at widths three through seven,
not just their counts. A separate negative-cap check enumerates all
522 negative type multisets up to mass ten and verifies all 55
mass/leaf offsets against the DP. The first accepted cohort has
widths 4: 19,033, 5: 13,922,232 and 6: 1,254,251, with 1,236,773
successful exact model tests. Then width seven closes 956 additional
profiles of weight 118,448 in 1,283,908 successful model tests.
The grouped stages therefore cover 15,313,964 distinct words.

For n larger than 35, append d−17 inward leaves at p and increase the
left lane by twice as many host vertices. This increases every left
deadline by exactly d−17, while its prefix grows by at most that.
The right lane and all central choices are unchanged.

No other vertex can supply the qualifying marking: outside p the
sole branch has order sixteen, so any attached-root degree is at
most sixteen, and other vertices have even lower cap. The required
degree is at least d+1≥18. Reversal cannot create a second normalized
orientation at p since p has only two outgoing edges. Thus the
accepted raw count is also the number of new strict reversal
classes, and is disjoint from positive-inward and previously direct
passed classes. No other outward partition is claimed.

Only the twenty residual profiles after grouped width seven require
literal reconstruction. Their maximum hidden mass is six and they
expand to exactly 2,731 distinct words, checked per-profile against
the pinned weights. A separate literal right-arm checker independently
verifies that they all failed the predecessor direct predicate.
The adapted literal solver permits arbitrary signed connected cores
containing p, not only positive paths. It retains the old model-word
crosschecks and contains an explicit fixture including target vertex
34 in the core and checking its incident arc. The full ambient host
is 67, not inherited from a larger host. It uses the independent
branch-cap routines from the pinned stable deficit-17 literal solver,
plus the same already verified uniform caps for branch order ≤16.

Of the 2,731 literals, 2,683 pass at widths 3–7 (524,264 model checks)
and all last 48 pass width eight (1,204,608 checks). At this last stage
the positive-tree profile shapes are a chain to a fork of two order-six
left stars (one word), an order-16 root fork into order 11 and 4
(39 words), or a chain to a fork into orders 5 and 8 (eight words).
These shapes are descriptive; the actual 48 signed words were checked,
not a proof by shape alone. The final roster is checked by literal key.

The combined disjoint offset adds all 15,316,695 words in the
sole-order-16 shape, in 4,249,553 successful exact model checks.
This raises the predecessor lower bound to 141,740,089,970
if no other changes are counted, leaving 77,797,926 other pure
outward words before any independent new lanes. Inward exceptions
and the other outward partitions are not covered.

Replay with sh replay.sh. This is a written proof plus exact
integer model checks, not an end-to-end Lean proof.
