# Unconditional 25-unavoidability at opposite leaf-parent degree at least five

**Theorem.** Every oriented tree T of order 14 admitting a leaf whose parent has at least five neighbors in the opposite direction appears in every tournament on 25 vertices. The eligible population comprises 54,032 distinct classes up to oriented isomorphism and global reversal. The previous directed-path census certified 53,516 at 25; an exact connected-core block certificate covers every one of the remaining 516. This is an unconditional result for that family, not for all order-14 trees. No claim about general order 13, the unlocated Mat work, priority, or Lean is needed.

## Finite connected-core median block lemma

Let K be any nonempty connected induced subtree of an oriented tree A. Fix nonnegative outer lengths L,R and a central block length h≥|K|. Take a maximum-forward (global median) order of a tournament on L+h+R vertices, and split it into consecutive blocks of lengths L,h,R. Such an order exists by finite maximization. The middle interval itself is a maximum-forward order of its induced subtournament: permuting that interval changes no direction's status on edges touching exterior vertices. Thus its ordered arc pattern belongs to the exact list of labeled h-tournaments whose identity order is maximum-forward. In addition, endpoint rotations of any interval give local feedback: the first vertex beats at least half of its later vertices, and at least half of the earlier vertices beat the last. No arbitrary graph isomorphism of this central ordered pattern is used.

Suppose that **for each** admissible ordered pattern on the middle block there is an injection of K preserving all its oriented edges and satisfying the following width inequalities with the **same** L,R. Positions of central images are zero-indexed. Each component C of A−K has exactly one edge to K because A is a tree and K is connected. Assign C to the left side if its edge points into K, otherwise to the right side. Give C its size n_C and a proved standalone unavoidability upper bound u_C. If its K attachment is mapped to position i within the block, put d_C=i on the left, or d_C=h−1−i on the right. On each side process components by nonincreasing t_C=2(u_C−n_C)+d_C. Require side width at least max_C[2S_C+t_C−1], where S_C is cumulative actual component order through C (empty side width zero).

Then A embeds. In fact feedback for the exterior block and all d_C intervening central vertices guarantees at least ceil((width+d_C)/2)−d_C suitable exterior neighbors before previous branches. We conservatively charge all those central positions even when the injection does not occupy them. The width condition guarantees at least u_C after subtracting the S_C−n_C exterior vertices already used. The known bound supplies a literal embedding of C into those suitable neighbors. Only actual images are used up, not all its candidate positions. The attachment edge is correctly oriented regardless of where the C-root lands. Branches on opposite sides are disjoint and do not need mutual edges. K, h, L, and R are fixed by the certificate; only the central injection and derived side schedules depend on the actual pattern of that fixed middle interval. This resolves the quantifier that would fail if one chose L,R after inspecting a pattern at some other position.

## Exact audit of all 516 extra cases

The full census and inherited upper bounds are those in PRIOR.md and BASE.md. In particular every certified branch bound is an unconditional published bound or recursion to a strictly smaller branch under the directed-path median lemma; no smaller Sumner statement is used. The atlas generator reconstructs the exact 54,032-class roster, guards the earlier histogram and 516 residual count, then searches all connected three-, four- and five-vertex candidate cores with central h≤6 containing enough positions. In the three final failures of that search it tries six-vertex cores with h=6. For each candidate core it searches injections with their precise positions, intersects arc-pattern bitmasks, and checks whether some fixed split L,R supports all admissible patterns. All arc orientations and slot permutations are handled by exact arcs, not by a homogeneous-block assumption.

For model generation, dynamic programming on subsets gives the true maximum-forward score: choose the final vertex v of a subset, adding the number of other subset vertices sending an arc to v to the optimal score of the remaining subset. The exact model sets at h=3,4,5,6 have sizes 2,4,17,108. Independently, the verifier enumerates all ordered tournaments on h, discards backwards adjacent arcs (swapping them increases the score), and tests all h! possible orders with literal forward-edge counts. The two sets are compared by their complete matrix words, not just their counts.

For each selected certificate the independent checker traverses every component outside the core afresh (using undirected BFS and checking its literal attachment), enumerates position permutations, and computes branch resource tests with integer deadlines. With side width W and attachment distance d, and u required neighbors, the allowed previous occupied count is at most floor((W−d+1)/2)−u. Thus completion deadline for a size-n branch is floor((W−d+1)/2)−u+n. Sorting by nondecreasing deadline is an explicit candidate schedule; the checker directly requires every job to meet its deadline. A literal orientation comparison checks that at least one of these resource-feasible injections embeds the core in **each** pattern. This second test does not reuse the search's arc bitmasks, DP model filter, or tail-based resource bound code.

The 516 new 25-vertex certificates split by core size : middle interval length as follows:

|Core : block|Classes|
|---|---:|
|3 : 4|82|
|4 : 4|393|
|4 : 5|4|
|5 : 5|21|
|5 : 6|13|
|6 : 6|3|

The verifier checks all 4,053 selected tree/model pairs in addition to guarding roster completeness. It adds 516 to 53,516, giving 54,032. The conclusion is an upper bound, not an exact unavoidability threshold for each tree.

## Replay

Run `node core-block-check.js` (Node v24.22.3 was used). It recomputes the previous histogram, exact candidate certificates and independent literal checks, and compares the sorted certificate roster digest with SHA-256 `230aa6ec46de578a1ea62f8fc96f1a9f9ae1972f74231fa58c3e1b6f4e0eeeb5`. Append `--export` to output that roster as JSON (digest omits the terminal newline); internal vertex indices refer to the script's deterministic census representatives. `sha256sum -c SHA256SUMS` checks the source archive. The written finite reduction plus exact executable checker provide the proof; neither a random full host sweep nor kernel verification is claimed.
