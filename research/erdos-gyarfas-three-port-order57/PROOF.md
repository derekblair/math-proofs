# Order 57 forces a 4-, 8- or 16-cycle in the cubic bipartite three-port arm

A simple bipartite graph on 57 vertices with exactly three degree-two vertices on the same color and all other vertices cubic contains a cycle of length 4, 8 or 16. This is an exact computer-assisted exclusion, not a Lean proof.

Degree balance gives 29 plus and 28 minus vertices. Assume the three forbidden lengths are absent. If every hexagon meets a port or its neighbor, the separate [order-57 girth-ten residual packet](../erdos-gyarfas-conditional-order57/PROOF.md) excludes the graph. Otherwise fix a clean hexagon. Apply the [layer restrictions](../erdos-gyarfas-three-port-order45/PROOF.md) and the [exact residual search model](../erdos-gyarfas-three-port-order55/PROOF.md). In particular all residual opposite-color suffix edges are allowed, even if inconsistent with the named distances; this enlarges the search.

## No ear

Through L2 both sides have 12 vertices. If the horizontal matching has e edges and t plus L2 ports, the L3 sides are 12−e and 12−e−t; the exterior sides have e+5 and e+t+4. All 28 parity-preserving matching modes are considered, in frequencies 1,1,5,7,9,3,2 by e. Place t ports among six plus L2 positions and 3−t among the 17 plus suffix labels, making the exterior marks a prefix. The order-55 paired-sibling and rotation normalization for e=6 mode 020202 transports over the larger exterior, which is fixed after prefix marking. The structural control independently checks its 24 permutations on all 42 fixed template edges, normalizing all 1,771 port placements to 7,13,10,3 representatives by t. The other e=6 mode and all e≤5 modes do not use this extra quotient.

All no-ear slots replay in 235 disjoint exact shards: 15,035 normalized seeds, 5,027 fixed-prefix rejects, 987,750 MRV nodes, and 56,958,348 nonisolated path queries. A separate audit regenerates the canonical matching-mode list from all ternary six-tuples and checks the exact ordinal ranges.

## One ear

Place the sole antipodal ear at roots 0 and 3 (root 0 plus). Let m_L,m_R count L2 matching edges between roots 1–2 and 4–5, e their sum. Through L2 the parts both have 11 vertices. L3 has 10−e plus and 10−e−t minus; exterior has e+8 plus and e+t+7 minus. The five plus L2 and 18 plus suffix positions contain the three ports. Reflection i↦−i shows that m_L≤m_R suffices. In each ordered mode the fixed graph admits the local sibling swaps (independent when unmatched, synchronized across fully matched adjacent roots), the ear reflection when the two matching sizes agree, and swaps of degree-symmetric siblings of plus L3. The orbit program explicitly tests the fixed graph and color under every generator, uses exterior-prefix marking, and enumerates every port orbit. The minus L3 labels transport at their unique parents, since marked plus L2 vertices carry their degree requirements under the permutation. There are 558 representative port seeds.

The literal native replays exclude 557 of the 558 seeds. The separate analytic transfer below handles the remaining seed without relying on any timed-out search. In particular *every* t=2 ear seed is excluded by literal replay. Totals for the 557 are 18,196,505 MRV nodes and 2,621,148,923 nonisolated path queries. The two engine variants differ only by per-prefix caching. The audit insists that the only analytic seed can be (m_L,m_R,t,ordinal)=(2,2,3,6).

### Transfer of the last seed to a previously excluded clean hexagon

Write Q_i for the old cycle vertices, A_i for their respective L1 neighbors, and B_i for their L2 child sets. In seed (2,2,3,6) the two plus vertices of B2 are ports, as is one plus vertex of B4. The original fixed edges already force the hexagon

    Q0, Q1, Q2, Q3, A3, A0, Q0.

Its six off-hexagon neighbors, in cyclic order, are Q5, A1, A2, Q4, the unique B3 child, and the unique B0 child. Each of the six hexagon vertices is saturated in the fixed prefix, so these are also the six neighbors in any full completion. Neither the hexagon nor any of its six off-hexagon neighbors is a port, hence this hexagon is clean. It has the antipodal ear Q5–Q4. The two B2 ports both lie at distance two from it via A2. The B4 port has degree two and both its original neighbors are fixed: A4 and its matched B5 point. Neither is on the new hexagon or in its L1 roster, so this port is not at distance two. Thus the new clean hexagon belongs to the one-ear t=2 branch, which the literal replay has already completely excluded. This transfer uses only fixed incidences and the exact port locations, not any new unproved layer symmetry. The small fixed-edge control checks the roster directly.

## Search and consequence

An unfinished minus vertex must receive one subset of distinct opposite-color neighbors of precisely its remaining degree. Existing paths of length 3, 7 or 15 make adding their endpoint edge illegal, and persist under extensions. Check every appended edge separately, even within a star. Untouched exterior plus vertices with the same port status can be swapped fixing the current prefix, so first-use labels are complete. Degree bounds, MRV ordering and candidate counts do not discard legitimate subtrees other than by exact impossibility. Native search uses the same literal depth and meet-in-the-middle path argument as in the order-55 packet. In the prefix-cache variant each actual successful append opens a fresh cache frame and undo restores the untouched parent frame; queried distances and simple-path answers cannot leak between graph prefixes. The direct oracle control independently compares against literal simple-path DFS, including paths with labels above 32. No uncompleted run, cap, or tentative witness is counted.

With the previous arm orders excluded, each arm has order at least 59. In the earlier pinned cubic 15-vertex Halin-shore configuration with a two-vertex separator and three nonsingleton arms, the ambient order is therefore at least 17+3×59=194. This does not exclude order 59 for one arm or establish any unrestricted Erdős–Gyárfás result.

Unpack the source archive and run `sh REPLAY.sh` with Node, Python and a C++20 compiler. The full ear replay includes several large exact shards. Any mismatch, incomplete interval, cap or witness is a failure.
