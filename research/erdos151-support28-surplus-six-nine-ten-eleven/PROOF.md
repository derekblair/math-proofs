# Order 62, support 28: degree 9,10,11 triple

For the order-62 ambient graph of [PR #179](https://github.com/derekblair/math-proofs/pull/179), consider an edge-minimal selected triangle-Ramsey subgraph with 28 active vertices, three distinct exceptional degrees 9,10,11, and 25 ordinary degree-eight vertices. This is a finite exact method, not a Lean proof.

## Protected atlases

Use the same general protected-wing bound and support-28 local atlas argument detailed by the [degree 9,9,12 packet](../erdos151-support28-surplus-six-nine-nine-twelve/PROOF.md). The selected-degree atlas thresholds for degrees 8, 9, 10, 11 are 6, 4, 2, 0, respectively. The seven ordinary types are unchanged, with exactly two nonadjacent high slots and two low bridge receivers whenever highs occur. Applying the protected high-pair overlap limits 4, 3, 2 to the three exceptional atlases leaves 48, 335, 482 rows, from 52, 494, 1977. The protected charts give respective high-slot caps 3, 5, 3. The one-edge bound on a triple of high slots at degree nine is still valid; it is not applied at either other center.

## Uniform packet with variable reciprocal groups

Use the signed skeleton, receiver configurations and exact typed completion of [the earlier quartet engine](https://github.com/derekblair/math-proofs/blob/ab6b892/research/erdos151-support29-quartet-all-dense/PROOF.md), with degree-specific chart domains and the changes below. The labels of the three exceptions are fixed by degree throughout.

Each ordinary high-bearing vertex has two high neighbors. Write P,Q,R for the numbers with two, one, zero exceptional high neighbors. The P groups are indexed by the nonadjacent pairs of exceptional parents. The two parents of a group include at least one high-cap-three exception, so a group has size at most three. As in the quartet argument, every within-group edge is a reciprocal low bridge, and every reciprocal bridge is such an edge. Because the link is triangle-free, a three-vertex group induces only the empty graph, one edge, or a two-edge path. The controller considers each such graph up to relabelling inside the group and imposes no disjointness assumption on reciprocal groups' parent sets. Let D be the total number of reciprocal low edges, x the number of high and k the number of low exceptional edges. All bridge, low budget, and congruence formulas still apply with D, namely
```
H = 2P + 3Q/2 + R + x,
2P + Q + 2x <= 11, Q even,
2(P+Q+R) - D + k <= L <= H, H-L divisible by 3,
Q/2 + R <= x + D - k.
```
The bound eleven is the sum of the actual exceptional high caps. Thus P≤5; D≤4 because each occupied group contributes at most one fewer edge than vertices. With x≤3 we have R≤7. The R-only cycles have length at least four by ordinary high-slot independence, so at most one anonymous high cycle occurs. All Q-to-Q paths with R interiors and all their exceptional parent choices are enumerated. The usual packet conversion fixes the complete set of high and low edges and prior signs; the vertex-local chart injections preserve degree and selected edge type for each fixed exceptional label. The two packet modes compare full signed words; the completion modes differ only in one valid forced-neighbor propagation, and include the previous Fano flag positive test.

The ordinary and exceptional control outputs, exact roster and validation notes are below. A maximum partial size of 28 is not automatically a complete candidate: each vertex link must still seal and satisfy its typed chart.

| Exceptional edge mask | Actual edges by exceptional degrees | Status words | Signed representatives | Mode 0 nodes | Mode 1 nodes |
|---|---|---:|---:|---:|---:|
| 0 | none | 1 | 2 | 1146 | 1196 |
| 1 | 9–10 | 3 | 12 | 318171 | 322208 |
| 2 | 9–11 | 3 | 59 | 1248457 | 1305384 |
| 3 | 9–10, 9–11 | 9 | 37 | 6516038 | 6742664 |
| 4 | 10–11 | 3 | 2 | 15643 | 16491 |
| 5 | 9–10, 10–11 | 9 | 18 | 2330806 | 2386733 |
| 6 | 9–11, 10–11 | 9 | 15 | 777061 | 796615 |
| 7 | all three | 27 | 4 | 2043376 | 2108335 |

There are exactly 64 labeled status words: each of the three pairs is absent, low, mid or high. Both modes report zero cap events and zero fully sealed terminals. The largest partial size is 28 (at mask 5, status 24), but neither mode seals a complete graph there, so no candidate core remains. Run `bash replay.sh`. It regenerates four atlas inputs from source, checks their hashes, exactly diffs both-mode receipts and checks an independent enumeration of all 64 words. This excludes the given profile only; it is not an end-to-end Lean proof.
