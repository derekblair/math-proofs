# Recovering all cap-two tree cuts from exact colour profiles

For a rooted marked trivalent tree and any prescribed bipartition of its marks, let c0,c1 be minimum cut costs when the outside end of its stem is pinned to the indicated side, including the stem crossing. Let S be the set of attainable scalar Klein-group loads summed over marks assigned to side one in its exact normalized rooted colour profile (stem A). **Both capped cut costs min(2,c0), min(2,c1) are determined by S alone.** No additional cap-two state is needed, even for proper-support branches.

| Scalar loads S | cap three pair | underlying nonclipped information |
|---|---|---|
| {0} | (0,1) | exactly (0,1) |
| {A} | (1,0) | exactly (1,0) |
| {B,C} | (1,1) | exactly (1,1) |
| {0,B,C} | (2,1) | exactly (2,1) |
| {A,B,C} | (1,2) | exactly (1,2) |
| {0,A,B,C} | (2,2), (2,3), (3,2), (3,3) | both at least two, difference at most one |

For a mask with both sides supported: side-zero capped cost is two iff scalar **0** occurs, otherwise one. Side-one capped cost is two iff scalar **A** occurs, otherwise one. The singleton patterns account for missing a whole side.

## Proof on arbitrary trees

Temporarily label every leaf only by its assigned cut side. For any actual rooted colour assignment, summing the original mark loads over all marks on side one is exactly its new scalar load. Edge colouring constraints do not depend on leaf names. Likewise the side constraints in the cuts are unchanged. We analyze projections of the original tree; no flow is assumed to exist in a modified quotient.

Start with the two one-leaf seed states. At a fork with scalar masks F and G, the new profile is the XOR sum L(F)+R(G) and its tau image, with L=(A B), R=(A C B), and tau=(B C). The paired cap-three update is

    c'_s = min(3, a_s+b_s, 1+a_(1-s)+b_(1-s)).

Choose the actual side of the fork vertex to obtain this formula. Nonnegative summands allow child values already clipped at three. Ordinary Lean verifies the closed nine-state table and proves by induction that every finite rooted two-side tree's cap-three signature is in it. The cap-two projections of the table are a function of its scalar column. Nonclipped assertions in the first five rows follow because both recorded costs are strictly below three. In the last row costs differ by at most one (only the outside stem endpoint changes). Every integer pair ≥2 with that difference bound is realized: start at (2,2) by joining two both-side cherries, append a mono side-zero leaf to get (r,r+1) from (r,r), append a mono side-one leaf to get (r+1,r+1), and reverse labels for the other asymmetry. Once the scalar profile is full its fullness persists. The independent Python audit finds literal witnesses for all nine cap-three rows and directly enumerates the cuts by placements of internal vertices.

## Exact compression of six-mark terminal types

Project the full actual normalized profile once per original mask, up to complement (31 masks for six marks). These predicates determine their cap-two signatures, including proper root leaves. The whole three-full-arm branch-center grammar should carry only exact profiles, support, and bounded branch height; paired cap-two rows are redundant. At that terminal type, for each mask the three scalar sets together must contain both 0 and A, since both three-way cap sums must reach four and each branch has both sides supported. Ordinary Lean verifies this threshold. It only determines robustness; colour compatibility still requires intersecting actual full load sets with correct recodings. Subset dominance of colour profiles can lose scalar loads and therefore decrease robustness, so computed cap predicates still need comparison when replacing an arm (unless separate automatic robustness from four anchors applies).

In the two-full-arm path type using cap three, only scalar-full masks need extra information: two bits saying whether each actual minimum is at least three. Two scalar-full children always satisfy that cut; two restricted children always fail it. If exactly one is restricted, only its side(s) of cost one need the other arm's ≥3 bit; cost two already faces at least two. The Lean table proves this exact refinement. The no-common-edge proper-arm type may still need cap four when some other arm contributes zero. Cap-three and cap-four extra information is used only on scalar-full masks.

## Constant-time structural update and dominance buckets

At a rooted branch with support S, record the family L of away-side label sets of edges whose away subtree is mark-closed (no label occurs both inside and outside that subtree). Include the stem edge, whose away set is all S. A nontrivial split costs exactly one with the pinned outside on a side iff its opposite label set belongs to L. This follows because a cut with one crossing edge partitions the physical tree into exactly the two sides of that edge. The clusters in L form a laminar family: physical subtrees are nested or disjoint, and two disjoint mark-closed subtrees cannot share a label. At six marks the entire family fits in one 64-bit integer. At a fork it updates as

    L' = {S_X union S_Y}
         union {U in L_X: U intersect S_Y is empty}
         union {U in L_Y: U intersect S_X is empty}.

An away cluster of one child survives precisely when the other child contains none of its labels. Thus precomputed allowed-mask words let the algorithm update all cap-two data by two ANDs and two ORs without scanning the colour bitmap. The projection theorem makes an independent cross-check possible. For stronger caps the fixed scalar field is complemented by the two or four threshold planes, unchanged.

Moreover if exact F is a subset of exact G with the same support, each scalar projection is a subset and therefore cap-two(F) is at most cap-two(G) in every entry. To dominate G for a noflow proof a replacement additionally needs its true stored caps at least G's. Any such domination at any cap ≥2 *must have equal cap-two signatures*, equivalently equal L. This is a rigorous subdivision for indexing all supported noflow dominance queries before comparing stronger caps and exact bitmap inclusion. Colour-only replacement can still be used when robustness is separately automatic, such as with four full-support anchors.

## Cap three cannot be erased

A prior exact pumping fixture gives a limitation in the actual full-six colour space, not merely the scalar relaxation. Let

    T = ((((2,0),1),((1,0),2)),(2,1))
    U = ( T,              (3,(4,5)) )
    V = ( (T,0),          (3,(4,5)) ).

U and V have the same exact 120-load full-support profile, with no pure-pair period. For the cut whose side one is just {0}, their cap-three pairs are respectively (2,3) and (3,3). Their cap-two signatures agree on all 31 cuts. The independent literal check recomputes the 120 loads and brute-forces cut placements rather than relying on the earlier report. Thus cap three cannot in general be reconstructed from the entire exact colour profile even in the K-free regime on all six marks.

## Replay

Run ./replay.sh with Python 3 and Lean 4.27. The nine-state grammar, the all-rooted-tree scalar projection consequence, and endpoint arithmetic use ordinary Lean. Optional check.py with the old exact four-mark caps.txt additionally checks 264,586 original masks; no catalogue is required for this packet. This is a state compression, not a six-mark decision.

The standalone codec.py packs the prior typed decision certificate format. A cap-two row stores no cut fields; cap-three stores two threshold bit planes only; cap-four stores four. Expanding restores the exact original paired coordinates. On the independently checked three-mark certificate it round-tripped byte-for-byte (12,179 bytes to 9,553 JSON bytes; arithmetic representation change only). Both physical six-mark cap-three witnesses are also tested by the replay.

For a bit-parallel stronger-cap update, let T_s,r be the word of all masks with cost ≤r on side s. At a fork, threshold r<cap is the OR over i from 0 to r of T^X_s,i AND T^Y_s,r−i, and the OR over i from 0 to r−1 of T^X_(1−s),i AND T^Y_(1−s),r−1−i. This directly tests both summands against their minimum budget, including the one crossing edge in the second orientation. At r=2 or r=3 it takes only five or seven AND-and-OR terms per side, across all 31 original masks. Support gives threshold zero and the laminar family gives threshold one. The codec implements the update and the replay checks it against literal capped cuts. Lean proves the exact integer threshold splits supporting the formula.

A fixed three-arm center support triple permits still smaller per-mask caps for the proper/no-core type. For each cut and pinned side s, let the j-th supporting lower bound be 1 if arm j has any mark on the opposite side, 0 otherwise. Arm i can use the larger over the two sides of 4 minus the sum of the other two support lower bounds, a cap in {2,3,4}. Use the same cap on both sides of that mask so it composes recursively. Simultaneous clipping is exact: where any contribution was clipped, its threshold plus the remaining support lower bounds already reaches four; all clipped values retain their own lower bounds. Otherwise the sum was unchanged. Cap four can appear only when the opposite side of that cut lies entirely in labels exclusive to one arm. At a Helly center (every label occurs in at least two arms) no cap four remains. The codec computes these exact caps, and Lean proves the simultaneous arithmetic implication.
