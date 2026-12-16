# Ordered-axis symmetry and another complete two-maximum fibre at rank 572

The earlier rank-572 result fixed the first singleton parallel class to the literal diagonal, in the all-triangle fibre with both axes 01|23 and 02|13 maximal in 0022 count. We compute the exact normalized two-zero chart symmetry rather than assuming independent singleton relabelings are allowed.

## The relevant group

Each zero permutation inducing a transport of the four 0013 matching masks determines its plane-color permutation (the four masks are distinct). Each 0013 edge then uniquely determines where its singleton goes; the depth-three point is determined by the absent color. For each of the three 0022 rectangular packets, a mapped zero edge must occupy precisely its transported literal depth-two cell. A permissible map is a row swap and a column swap, and a transpose if the plane-color map exchanges the complementary sides. The rectangles use disjoint pairs of depth-two colors; a permitted map fixes the image of every depth-two point. Thus the stated test is necessary and sufficient for lifting a zero permutation to a complete two-zero chart transport. These transports preserve every legal one-zero and singleton-only row and the actual-spread conditions.

The two exact checks start with all 8! zero permutations. One explicitly checks both cell swaps with the induced transpose. The second reads the literal target cell for each transported edge, then independently demands the same target depth-two twin for the same source point in both occurrences. They give exactly 64 distinct chart transports and 64 distinct singleton actions. Thirty-two fix all three axes, and thirty-two swap the first two. For a fibre specifying a first axis we use the ordered-axis subgroup of size 32, not the larger group.

Normalize each singleton partition by ordering its four lines at color 0; this leaves 24³ point-level assignments. The actual ordered-axis group has 576 orbits, with sizes 2, 4, 8, 16, 32 occurring 8, 36, 36, 156, 340 times. Both checks agree on a hash binding every literal orbit, and the second also verifies the Burnside fixed-point sum directly. The earlier diagonal case has orbit size two.

## A new size-two orbit, entirely closed

In the same fixed rank-572 and ordered two-maximum scope, take the first singleton parallel class
(0,0,3,3), (1,1,2,2), (2,2,1,1), (3,3,0,0),
where a tuple lists singleton copy labels in plane-color order. This is a different size-two orbit from the diagonal. These are permissions to normalize only by the actual chart symmetries; general independent singleton relabeling would change the fixed 0013 attachments.

As established for the double maximum, the dual singleton block graph is K4,4, so the other maximum uses the opposite parallel class and the third spread uses at most one 0022 and one 1111 block. At fixed first class the opposite parallel classes come from all 24 four-symbol Latin patterns with color-0 order pinned. We enumerate all compatible fixed maximum quartets and all a=0 or 1 third spread states. Each third spread is imposed as its full set of literal exterior rows with exact cross-pair compatibility. The alternative audit independently reconstructs all 336 pair columns and enumerates third spreads by a literal uncovered point, not a split-half mask join.

The primary and independent searches match every second-partition subtotal: 189,378 third-spread states, zero full exterior completions. The primary has 190,716 completion nodes and 2,429,942 charged steps below its fixed 3.5M cap; the independent cover search has 190,532 nodes. Since every genuine chart transport preserves the fibre conditions, this excludes both first partitions in the specified orbit, not merely the printed representative.

Two earlier size-two orbit probes in the same bounded scout are useful negative controls on overclaiming. In each, the first abstract exterior found reconstructs all 130 blocks, contains all four prescribed planes, and passes the compatible-three-spread gate; the independent exact matched-line test then excludes that *individual* exterior (zero admissible interior tuple). The probes do not exclude either orbit. No whole-rank closure, cap-three result, plane nonexistence, full Lean verification, or priority claim is made.

## Further necessary geometry from the two maxima

In a real plane, the two maximum spreads share no blocks: their 0022 quartets are disjoint, their singleton-only parallel classes are disjoint, and they use different pairs of shared lines. Hence the ambient join of their two outside points is disjoint from the arc K; otherwise the join would be a common secant. Every one of its 13 outside points determines a 10-block partition of K by its secants. These 13 partitions partition the 130 arc secants, because each secant meets the exterior line once. Thus the remaining 110 blocks must admit an eleven-spread resolution containing no reused block after fixing the two maxima.

Each of those eleven spreads includes exactly one internal line per selected plane (one shared line can serve two planes). Indeed the 13 lines of each selected subplane hit the exterior line at distinct points, since their pairwise intersections are in K. With t shared lines and b unshared internal 1123 lines in a residual spread, the number of 0013 blocks is 4−2t−b, the number of 0112 blocks is 4+2t, and the number of 0022 blocks is b+t−2. These follow by counting depth-three points, singleton points and zeros respectively; no 1111 blocks remain after the two maxima. This is a necessary guard for future work, not used as a computational exclusion here.

Run sh replay.sh in the repository. The only exterior searches are the two reported bounded witness probes and the complete new orbit representative. The orbit census itself does not run any exterior solver.
