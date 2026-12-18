# Pair-only regions in a hypothetical robust six-mark obstruction are shortenable rare-mark combs

A physical cubic tree has internal degree three, leaf marks, and one separate physical edge per original incident leaf even after leaves with the same mark are identified in its quotient. Robustness means every nontrivial mark-separating cut has size at least four. The established robust five-mark flow theorem is the only larger dependency of this lemma. This result neither settles general robust six flow nor makes a census claim.

Normalize first by the already established exact monochromatic contraction: replace every rooted same-mark twig by one leaf of that mark. The operation preserves all marked min cuts, the existence of a proper physical edge colouring with zero load at each mark, and any fixed nonzero stem on the exterior of the replaced twig. In this normalization, a count of leaves means a count of surviving physical leaves. It is not a statement about original label multiplicities before contraction. A rooted twig is the component on one side of a tree edge; its stem is that edge.

## Exact two-mark profile in normalized rooted trees

At stem A=1, let the profile be the possible XOR loads on mark a; the load on b is A plus that XOR. There are exactly six states:

| Capped counts (a,b) | Attainable a loads |
|---|---|
| (0,1): b leaf | {0} |
| (1,0): a leaf | {A} |
| (1,1) | {B,C} |
| (1,2) | {A,B,C} |
| (2,1) | {0,B,C} |
| (2,2) | {0,A,B,C} |

Capped counts take min(actual count,2). Cases with one mark absent are leaves by normalization. For nonleaf, the child stems are B and C in either order. Relabel each child's A-stem options by a palette permutation taking A to its new stem, then combine by XOR. For every pair of the six possible child states, on mixed supports the resulting profile is exactly the one in the table for the sum of their counts, capped at two. The finite ordinary Lean kernel check proves this recurrence and the count update; ordinary induction on the actual tree proves the table. The profile statement holds for any nonzero stem by permuting hues.

If both marks in an actual pair-only twig of a normalized robust six tree occur at least twice, merge these two marks. This preserves robustness by restricting eligible mark partitions. On the merged tree the robust five-mark theorem gives a flow; the twig has some nonzero stem. On unmerging, its exterior mark loads determine a balanced correction at a and b together; the total required twig load is its stem by the merged flow. Its full four-state profile contains the exact two individually required loads, so restore the same actual twig with those loads and retain all exterior colours. This would give a six-flow. Thus no normalized robust six noflow has such a pair-only twig.

## Exact local structure and shortening

Every support-{a,b} twig of a normalized six obstruction therefore has at least one mark with exactly one surviving physical leaf. Take that mark as the rare one. The unique path from the stem to its rare leaf contains every internal vertex of the twig: all off-path subtrees have the other mark only, hence each is a single majority leaf after contraction. This is a comb in the literal physical tree, not just a profile with a rare aggregate.

If the majority has at least two leaves, the whole comb is exactly replaceable by the three-leaf comb with one rare leaf and two majority leaves. Both have the same full fixed-stem rooted profile: the rare load runs over all three nonzero hues. They also have the same pinned cut contributions for every exterior parent side and pair of mark sides. If the marks agree, cost is zero when the parent agrees, one otherwise (pay the stem, or lower bound by a path to a mark leaf). If marks separate and the parent agrees with the majority, putting all internal vertices on the majority side yields cost one, and a path from rare to majority gives the lower bound. If the parent agrees with the rare side the same assignment pays two. The first majority-to-parent path (uses the first majority pendant and stem) and the last majority-to-rare path (uses the last majority pendant and the final rare pendant) are edge-disjoint and each connects opposite sides, proving the lower bound two. This last case requires at least two majority pendants; do not shorten a two-leaf literal mixed cherry to the three-leaf profile, or vice versa.

For any given exterior cut, optimize the interior of that replacement independently with its given parent and mark sides. The identical minimum contributions preserve every marked min cut in both directions, even with exterior side pins. Likewise equality of fixed-stem flow profiles gives both feasibility directions, with arbitrary exterior colours. Neither assertion covers pins on removed vertices. Unlike parity-even deletions, this shortening is an exact local equivalence, preserves support, and does not need Menger path protection.

Any two rooted tree-side components that intersect but are not nested have union equal to the whole physical tree. Each pair-only twig captures at most two of six marks, so two pair-only twigs cannot have such a union. If two intersect, they are nested, necessarily with the same support. Consequently distinct maximal pair-only twigs across ALL mark pairs are vertex-disjoint and can be shortened simultaneously. Each maximal comb contains exactly one literal mixed unrooted cherry; every literal mixed cherry belongs to one maximal pair-only twig. Full six robustness ensures at least four surviving physical leaf incidences at each mark globally, though the scope only requires the normalized twig-side counts above. No extrapolation to arbitrary support-three subtrees is made.

## Replay

Run Python 3 on control.py and ordinary Lean on PairComb.lean. The Python independent control explicitly enumerates legal edge hue assignments on all normalized ordered two-mark rooted trees through seven leaves and tests both comb-side cut orientations by exhaustive assignment of all internal vertices. The graph-theoretic merge, induction, and pinned-cut arguments are supplied in this note rather than claimed as Lean graph theorems. Lean checks the finite table without native tactics.
