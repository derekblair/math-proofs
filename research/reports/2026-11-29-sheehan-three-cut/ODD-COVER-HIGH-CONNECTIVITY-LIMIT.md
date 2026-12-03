# Every single-interval odd-cover certificate can fail without small cuts

2026-12-03. For every integer r≥5 we construct a simple quartic with 29r vertices, a specified red Hamilton cycle H, no cut of size at most four having at least two vertices on both sides, and at least 2^r Hamilton cycles. Nevertheless every proper protected red interval in the prior odd-cover theorem has positive defect. With L vertices strictly outside the protected interval, its defect is at least max(1, 4(floor(L/29)−1)). This is a limitation of that sufficient certificate, not a counterexample to Sheehan.

## Construction

Start with the labelled 29-vertex graph in [ODD-COVER-PROTECTED-PATH.md](ODD-COVER-PROTECTED-PATH.md); red cyclic order is 0,1,…,28, and the literal blue factor is in the replay. Use r copies. Delete the red edge 0–1 in each copy, and join 0 in one copy to 1 in the next, cyclically. The local red order is now 1,2,…,28,0.

In each copy also delete the three oriented blue edges (18,1), (19,7), (0,22), and connect each tail in copy i to its corresponding head in copy i+1. The three edges belong to distinct original odd blue cycles. Thus there are exactly three trans-copy blue cycles, each meeting every copy, and four untouched odd blue cycles per copy. Both red seam endpoint labels 0 and 1 belong to trans-copy blue cycles. The graph is simple and quartic: each red or blue copy seam uses the explicit distinct ports, and the crossed blue edges are not red seams. The planted red path and the literal alternate path (reverse W in the replay) run from 1 to 0 in each copy and use none of the deleted blue edges. Choosing independently gives 2^r distinct undirected Hamilton cycles.

## Finite local certificates, with an unbounded transfer

The exact replay verifies on the three-copy graph:
1. Every active interval (the two red ports and the contiguous outside vertices between them) of size at least three has positive defect.
2. Every red interval of size between 2 and 29·3−2 inclusive has at least four blue cut edges.
3. Each of the 15 nonempty unions of the four untouched cycles in one copy has at least six red cut edges in its base red cyclic order. None of these sets contains a seam endpoint, so the local red cut contribution is the same in the joined graph.

For arbitrary r≥5, an active interval with a complete copy away from its two ports has at least four odd components not containing a port, given by the untouched blue cycles. If there is no complete unported copy, the active interval uses vertices in at most two consecutive copies. Its induced blue graph with marked ports is exactly the corresponding one in the three-copy test (the third copy is inactive). This proves always-positive defect. The strictly outside interval of length L contains at least floor(L/29)−1 complete copies, by discarding its at most two boundary fragments, proving the quantitative bound.

For the cut claim, any cut crosses the red Hamilton cycle a positive even number of times. A cut of size at most four must therefore cross two or four red edges.

* **Two red crossings.** Both sides are single red intervals. If both contain a full copy, each of the three trans-copy blue cycles crosses the cut, at least twice, so the blue cut has size at least six. Otherwise a side without a full copy is confined to at most two consecutive copies. For a nontrivial cut it has at least two vertices. Transfer its induced blue graph to the three-copy graph. Both sides there have at least two vertices, and the blue cut size equals 2|S|−2|E_blue(S)| on either graph, so certificate 2 gives at least four blue edges, contradicting a total cut of at most four.
* **Four red crossings.** There can be no blue crossing, so each side is a union of whole blue cycles and consists of two red intervals. If trans-copy cycles were split between the two sides, either side would meet every copy, but neither could contain a full copy (it avoids the trans-copy cycle on the opposite side). Two intervals with no full copy meet at most four copies. This contradicts r≥5. Thus some side has no trans-copy cycle; it is a nonempty union of untouched blue cycles, and by certificate 3 its red cut has size at least six. The local contributions add because seam endpoints are absent.

This proves that the certificate fails even after excluding all nontrivial four-edge cuts. Repeating this same single-interval strategy cannot prove the unrestricted conjecture, including on that connectivity class.

## Quadratic defect scanner and verification

For each fixed red port a, insert red vertices in reverse order, starting with a and its predecessor, moving the other port b by one insertion. The active blue graph is a disjoint union of paths and completed cycles. Store size, opposite endpoint and whether a is present at each active path's two endpoints; only endpoints can touch a newly inserted vertex. It joins at most two paths or closes a blue cycle, updating a global count of odd active components avoiding a. Subtract the contribution of the component containing b, which was just computed at insertion. This is O(1) per addition, including the same-path closure case, so all defects take O(n²) time and O(n) working space with streamed output. This does not find a Hamilton cycle.

Run `node check-odd-cover-cyclic-limits.js`. The first batch verifies the Dreamer’s simpler two-edge-cut cyclic sum, including 237,075 literal interval comparisons, 1,022 Hamilton witnesses, and 91,680 random interval comparisons. The three-link extension separately checks 168,693 fast interval defects, 10,643 independent literal defect comparisons (all intervals in the two- and three-copy graphs), 167,678 red interval cuts (the full three-copy certificate cross-checked literally), 15 local cycle unions, and 508 literal Hamilton cycles. The proof for all r reduces to the displayed finite certificates. No general Lean proof or novelty claim.
