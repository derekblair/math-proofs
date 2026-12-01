# Stable deficit 18: outward branch sizes six and ten

For every n≥35, the normalized marked oriented trees with d=n−18
incoming leaf jobs at p and exactly three outgoing jobs of orders
1,6,10 embed in every tournament on 2n−3 vertices. The contribution
of this packet beyond pinned direct enumeration is exactly 15,070,510
strict reversal classes. Nothing is claimed about other partitions.

## Predecessor and arithmetic

The [immutable direct ledger #234](https://github.com/derekblair/math-proofs/blob/832657d632d271984a8c1284c8b97c147fb62fba/research/sumner-deficit18-stable-compressed-direct/PROOF.md)
and its unmodified leaf-refined.js give the exact universe and the
unrooted capacities. It establishes direct acceptance of the complement
of the 15,070,510 misses in shape 6+10. The expansion keeps its entire
counter prefix unmodified; the replay verifies equality byte-for-byte.

For a rooted type, retain order, attached leaves, surplus, and the
recursively visible multiset of positive children. Its negative forest
lies behind its first negative arcs and is fully hidden from any
connected positive core; its mass and leaves follow by subtraction.
Cap bounds refer to ordinary full unrooted branch leaves (one extra
root leaf iff there is a unique child). Negative forest offsets use
an upper bound from the mass/leaf DP; the independent enumeration
checks all 55 offsets up to mass ten by literally enumerating 522 type
multisets. The leaf bound rounding is from the integral gamma condition
in the proof of [Dross–Havet, Theorem 4](https://arxiv.org/pdf/1812.05167).

The root p queue first tests the reserve and both types. If it fails,
each attempted positive path through one branch retains the same
detached other-branch job, which is determined by its type, not its
internal shape. The two path-miss conditions therefore separate
conditionally on the ordered pair of types (orders differ).
For each branch the recursive failure expansion stops whenever its local
queue fits. If it does not fit, every positive child must fail in its
corresponding residual queue. For equal-type children the residual
queue is the same and choosing k from an exact missed roster of weight
w gives binomial(w+k−1,k), with repetition. Negative forest choices
multiply independently. Every expanded memo-state reproduces the
exact count from the pinned noArm recurrence. The product of the two
failed full-profile fibers is therefore exact. Distinct signed rooted
words correspond to unique fibers and produce 30,134 distinct records.

## Actual host67 and stability

The pinned median method, also described in the completed sole-size16
packet, gives the constructive common-split rule. Use p, any connected
selection of retained positive children, and interchangeable inward
singleton jobs. At each core vertex all remaining positive components
are right jobs with their individual unrooted caps, and the hidden
negative forest is a left job with its safe offset. Outside p there is
no use of latent forest arcs. Thus a successful full-profile comparison
is safe for all its original words, not merely a representative.
Each candidate central width requires a *fixed* split of the actual
67 host positions into left, median and right. The injection of the
selected core inside the median block may vary by median word. The
left and right admissible-width intervals are intersected across
all those words. Every accepted model at this common split is checked
again with literal integral in/out-degree deadlines. A permutation
control exactly reproduces the entire median-word catalog at each
width three through seven.

Widths 3–6 resolve 15,065,019 words in 206,049 model checks; detailed
width weights are 13,773, 14,384,424, 607,451 and 59,371.
The only 63 remaining profiles have both individual surpluses maximal,
4 and 8. They expand to 5,491 pairwise-distinct signed words. Independently
checking each literal adjacency verifies they all failed the pinned
direct predicate. All 63 profiles pass at width seven, accounting for
the complete 5,491 further words in 84,609 model checks. Thus all
15,070,510 misses are resolved in 290,658 exact model checks, with no
literal embedding fallback. The partition control matches exact
weighted profiles between the two stages and inventories the outcome.

The n=35 core always contains p. For larger n append n−35 inward
singleton jobs to p and put twice as many new positions into the left
lane. Every left deadline rises by n−35; all left prefixes grow by at
most n−35, and nothing changes on the right. No other vertex has degree
above ten, hence none can qualify (a qualifying center has degree at
least d+1≥18). At p reversal cannot create another normalized marking:
it has just three outgoing edges and d≥17 incoming. Thus disjointness
from other partitions, nonzero inward excess and direct successes
holds throughout the stable range.

Run sh replay.sh. This is a written argument and exact integer
model certification; it is not an end-to-end Lean proof.
