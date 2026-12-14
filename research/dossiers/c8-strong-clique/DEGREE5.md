# Exact degree-five optimum: 19

If G is a finite simple graph with maximum degree at most five and no simple eight-cycle, every strong clique H in G has at most 19 edges. The bound is attained by the 12-vertex graph below, with a [fully Lean-verified witness](C8SmallDegreeWitnesses.lean). The upper bound uses an independently reproduced exact computation after a mathematical reduction. It is not formally verified end-to-end. This is a lower-degree result related to [Strong cliques and forbidden cycles](https://arxiv.org/abs/1903.06087); no priority claim is made.

## Construction

Use K5,3 and choose hubs u and v in its part of size five. On four new vertices take a K2,2 with parts P and Q. Add both edges from u to P and both from v to Q. The host has 23 edges and maximum degree five. The 19 edges of H are the 15 base edges and the four spokes.

Any two base edges are strong. The old endpoint of each spoke sees the size-three endpoint of each base edge. Same-hub spokes meet; opposite-hub spokes have a P–Q bridge. A cycle confined to the base has length at most six. A cycle confined to the gadget, including its hubs, has at most six vertices. A simple cycle using both interiors decomposes into two u–v paths, one in each part of the graph. Base u–v paths are even; gadget u–v paths are odd, since u and v lie on opposite sides of its bipartition. Such a cycle is odd.

The host rows, with bit j marking adjacency to j, are [2054,1697,1033,2724,672,346,672,346,672,346,2054,1033]. Remove edges 02, 0–11, 2–10 and 10–11 for H. The hubs are 1 and 3.

## Upper bound

Use a maximum matching of H. Every H-edge meets its support. A matching of size at least six would contain six disjoint H-edges; keep those edges and one ambient bridge for each pair. The three exhaustive minimal matching-six skeletons each have a vertex of degree six, impossible at this cap. The elementary support estimate (5k + inom{k}{2} + k) handles k ≤ 2.

At matching sizes k = 3,4,5, generate every ambient support completion from the minimal matching skeletons, discarding charts whose support exceeds degree five. Every H-edge inside the support is one of the computed candidate edges strong to all matching edges. Every exterior vertex with ambient support-contact mask A has its true H-mask T contained in the computed P(A). No legal A has more than five contacts; the ends of a six-edge simple support path cannot both belong to A.

First maximize the sum of (|P(A)|) over arbitrary multisets of individually legal masks, with remaining support degree budgets. This is an upper bound: it ignores simultaneous constraints between exterior vertices. Subtract one unit on each contact when adding a mask. A mask is dominated by a strict subset with at least its score. Add the number of candidate interior edges, even if not all are mutually strong.

For any chart whose relaxed score reaches 19, replay the exact residual code. It branches on the nonempty transversals T ⊆ P(A), enforces all ambient degree budgets, and prunes augmenting choices on opposite ends of a matched edge. Outside bridges are mandatory only when two true spokes otherwise have no joining endpoint edge. Such bridges must all be in the host, so rejecting a forced subgraph with an eight-cycle or excess degree is safe. For interior edges, use exact maximum clique among candidates still compatible with the selected spokes. The complete search excludes 19 for sizes three and four. At size five the relaxed bound already excludes 20; its one chart reaching 19 is the support of the construction up to matched-pair relabeling.

| Matching size | Feasible ambient charts | Relaxed bound ≥19 | Relaxed bound ≥20 | Exact survivors at 19 |
| --- | ---: | ---: | ---: | ---: |
| 3 | 111 | 91 | 72 | 0 |
| 4 | 1,424 | 8 | 7 | 0 |
| 5 | 73 | 1 | 0 | 1 |

Run `bash matching-support/replay.sh --degree-five` in this dossier with C++17 and Python 3.10+. No third-party optimizer is used. The generator reconstructs the exhaustive banks and the driver checks these totals.

## Equality

If H has 19 edges, the pair consisting of H and the graph induced by G on the endpoints of H is unique up to isomorphism. It is the 12-vertex pair in the construction above. This does not rule out other vertices of G outside those endpoints.

The exact census leaves one size-five support chart. Its 17 eligible interior edges are all needed. Enumerating the full ambient contact sets leaves just two masks whose exterior vertex can carry an H-edge: {3,8}, with true root 8, and {2,9}, with true root 2, in the replay's canonical labeling. Each root has degree four already in the support, so each of the two types can occur at most once. Both occur at equality. The true roots are nonadjacent and there is no crossed support contact, so their two exterior vertices must be adjacent. This fixes all ambient edges on the 12 endpoints, as well as all 19 H-edges. The exact replay checks the masks, eligible edges, and an explicit isomorphism carrying both edge sets to the displayed construction. This equality argument has not been checked in Lean.
