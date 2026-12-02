# A contiguous matching criterion for Sheehan, and an infinite barrier

**Scope.** These results concern one application of cubic Hamilton-cycle parity. They are not a proof or disproof of Sheehan’s conjecture. Let C be a specified Hamilton cycle in a simple 4-regular graph G. The complementary spanning 2-factor is D = G minus the edges of C.

## Sufficient condition

If a nonempty cyclic interval I of C induces a graph D[I] with a perfect matching M, then G has a second Hamilton cycle. In C plus M, the vertices of I have degree three and the complement has degree two. Suppress the entire complementary path to one distinguished edge between its two exterior neighbors. This yields a cubic multigraph, retaining edge identities even if the distinguished edge is parallel to an existing edge. The image of C is a Hamilton cycle containing the distinguished edge. By [Thomason's parity theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf), a different Hamilton cycle in the cubic multigraph contains that edge. Undoing its suppression lifts this to a different Hamilton edge set of G. For I all of V(G), apply the same parity theorem directly to any edge of C. Intervals of size two are impossible because D is disjoint from C.

A complementary 2-factor with no odd component satisfies the criterion with the full interval, and one odd component permits deleting a single vertex there. With two odd components and any C-edge joining them, delete its two adjacent endpoints. In particular this works if the complementary factor consists of just two odd cycles. For three or more odd components, this simple argument need not apply.

## An infinite counterfamily to the criterion

For each odd s ≥ 3, put the vertices 0,1,…,4s−1 on C in that order. Write e_j = 2j and o_j = 2j+1, with the index j modulo 2s. Let D have the following three cycles:

1. e_0,e_1,…,e_(s−1);
2. e_s,e_(s+1),…,e_(2s−1);
3. a cycle on the odd vertices, using bipartition classes A_i=o_(1+i) and B_i=o_(s+1+i), for 0 ≤ i < s. In order it is A_0,B_0,A_1,B_1,…,A_(s−3),B_(s−3),A_(s−2),B_(s−1),A_(s−1),B_(s−2), closing at A_0.

The factors are simple and disjoint because every edge of D has endpoints of the same numerical parity while every C-edge joins opposite parities. The last vertex of each odd-vertex bipartition class is adjacent only to the last two vertices of the other class.

Suppose a nonempty C-interval has a perfect D-matching. Its length is even, say 2t. It selects t consecutive even-index positions j and a block of t odd-index positions that starts either at the same index or one earlier. Each even-vertex D-cycle must contribute an even number of selected vertices. The even selection thus cannot contain an entire group, since s is odd.

* **Contained in one group.** By exchanging the names of the two halves, suppose the selected even indices are in [0,s−1]. In the odd selection the only possible B-indices are j=0 and j=2s−1. If no B appears, there is no matching. If exactly one appears, it must be j=0 (the last B), and bipartite balance forces t=2 with the single A at j=1. If both appear, balance forces t=4, with the two A at j=1,2; this requires s≥5. In each balanced case the last B has no selected A neighbor, because its two A-neighbors have indices s−1,s.
* **Crosses exactly one boundary.** By exchanging halves assume the even selection crosses s, with a positive even a from the first group and a positive even b from the second. Its range is [s−a,s+b−1], with a,b≤s−1. In either alignment the selected odd indices include A_(s−1)=o_s. Unless the odd alignment starts at index 0, the selected B are only an initial prefix, of length at most b−1≤s−2. Hence the last A is isolated. Starting the odd selection at 0 is possible only for a=s−1 in the shifted alignment. In that case the entire A-class is selected, and only b−1≤s−2 vertices of B are selected, contradicting bipartite balance.

These exhaust the possibilities, so no matchable interval exists for any s. Interchanging halves preserves the only properties used in this argument: the two consecutive even groups, the shifted odd classes, and the symmetric last-neighbor restriction.

The graphs are **not** counterexamples to Sheehan. To construct a second cycle, remove the two C-edges 0–1 and (2s−2)–(2s−1), then replace them with the two D-edges 0–(2s−2) and 1–(2s−1). They join the two leftover C-paths end to end. In particular, more general switching succeeds on every member although the interval criterion always fails.

## Verification and finite minimum for failure

* `node replay.js` checks the construction through s=97 by building the actual cycles, verifying they partition the vertices, checking the interval matchability condition by even runs in the literal complementary components, and traversing the second Hamilton cycle after the explicit switch.
* `node replay.js --exhaustive` additionally enumerates the distinct labeled complementary 2-factors of the fixed cycle at all orders ≤12 having at least two odd components. The other cases satisfy the sufficient criterion above. The enumeration chooses the cycle of the least uncovered vertex first and visits an undirected cycle in just one orientation. Exactly 10,537 such factors through order 11 all have a matchable interval. At order 12 there are 858,407 such factors, and exactly six failures, all of component sizes (3,3,6). This is a finite minimum for failure of this criterion, not a graph-order minimum for anything in Sheehan's conjecture.
* `lean IntervalObstruction.lean` verifies the exact s=3 factor by a **second** method: recursive exhaustive perfect matching search on each literal interval. Lean proves the generic matching-search equivalence, then checks the numerical sweep in its kernel. The final theorem `SheehanIntervalObstruction.no_matchable_nonempty_interval` uses only `propext` and `Quot.sound` in Lean 4.34.1. The general family and its cubic sufficient criterion are proved in prose here, not formalized end to end.

For context, [Goedgebeur, Meersman and Zamfirescu](https://arxiv.org/abs/1812.05650) computationally verify Sheehan through order 21, a different question. [Liu, Liu and Ning](https://arxiv.org/abs/2611.06985) address degree at least 17. No claim of publication priority or of solving Sheehan is made.
