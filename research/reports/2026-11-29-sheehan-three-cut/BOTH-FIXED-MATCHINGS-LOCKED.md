# Both alternating perfect matchings can be locked

A possible strengthening of Sheehan is: for an even-order Hamiltonian quartic graph, some second Hamilton cycle retains one of the two alternating perfect matchings of the supplied cycle. This strengthening is false, even at vertex connectivity four with every minimum edge cut isolating a single vertex.

Take vertices 0 through 21, planted rim in cyclic numeric order, and the following complementary blue 2-factor (unordered pairs):

```text
[[7,10],[16,6],[0,3],[11,2],[13,17],[16,5],[21,18],[2,12],[4,6],[0,9],[19,15],[12,1],[11,20],[21,14],[5,10],[1,20],[8,3],[17,8],[7,4],[13,9],[18,15],[19,14]]
```

Let (A_p) contain each rim edge with start of parity (p). Every Hamilton cycle containing (A_p) is exactly (A_p ∪ M) for some perfect matching (M) of the cubic graph obtained by removing (A_p). Conversely this union is a Hamilton cycle iff it is connected. Enumerate perfect matchings without duplication by choosing the first unpaired vertex and branching on each available neighbor. The union is connected iff alternating between the fixed and the new matching returns to vertex zero for the first time after eleven matching pairs. For each phase there are exactly 22 perfect matchings of the cubic graph, and exactly one passes the connectivity test. The planted rim passes both.

An independent enumeration traverses every simple length-22 vertex path from 0, closes the path if possible, and keeps only the orientation whose first successor is smaller than the last vertex. It finds 5,051 Hamilton cycles, with exactly one containing each full rim matching. For example the literal cycle below omits rim edges at starts 8, 14, 17, and 21, so destroys both phases:

```text
[0,1,2,3,4,5,6,7,8,17,16,15,18,19,20,21,14,13,12,11,10,9]
```

This particular second cycle uses matching blue edges; in fact 461 proper second cycles do. A matching of removed rim edges need not all have the same parity, which is the distinction from the broader tip-switch condition in [the Sun fixed-matching equivalence](SUN-FIXED-MATCHING-EQUIVALENCE.md). The fixture does **not** refute that broader condition or Sheehan's conjecture.

The replay checks connectivity after each of the 1,540 triples of deleted vertices. This also excludes smaller vertex cuts: extend any proposed cut to size three while leaving at least one vertex in each of two distinct components. To check edge cuts of size at most four, pick the side not containing zero. Its membership changes at either two or four edges of the rim, with no other possibility because the rim visits every vertex. All 7,546 choices of those boundary edges are replayed; exactly 22 shores have cut size at most four, and each isolates one vertex on one side. 

Run `node research/reports/2026-11-29-sheehan-three-cut/replay-both-fixed-matchings.mjs` from the repository root. Lean encodes the finite matching enumeration and explicit alternate; the graph-to-enumeration argument is given above and the exact vertex/edge connectivity and all-cycle counts are independently replayed in JavaScript. This is a checked obstruction to a proposed proof route, not a novelty or resolution claim. The underlying open conjecture is stated in [Thomassen and Zamfirescu (2021)](https://ajc.maths.uq.edu.au/pdf/81/ajc_v81_p334.pdf).
