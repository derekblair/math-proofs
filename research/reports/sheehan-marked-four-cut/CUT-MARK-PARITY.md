# A four-edge-cut theorem for up to three prescribed red edges

Let a simple quartic graph be the edge-disjoint union of a red and a blue Hamilton cycle. Suppose it has a four-edge cut with four distinct terminals on each shore. Given at most three prescribed red edges, **at least one of which crosses the cut**, there is a second Hamilton cycle containing all the prescribed edges. The prescribed red edges need not be a matching. This is not a proof for three arbitrary marks or a solution of Sheehan's conjecture.

Both displayed cycles cross the cut twice. Label the port incidences 0,1 (red) and 2,3 (blue) with the same labels across the cut. On each shore their restrictions are edge-disjoint spanning paths, red with pair 01 and blue with pair 23. Write q0=01|23 for this matching and q1,q2 for the two other matchings of the four ports. A spanning two-cover is two vertex-disjoint paths with distinct terminals and union covering the shore. Two covers from opposite shores glue through all four cut edges into one Hamilton cycle exactly when their port pairings differ.

## If one shore has no internal prescribed edge

Complete that shore by adding distinct labeled edges on the red pair and the blue pair of q0, using parallel copies if necessary. The resulting graph is a quartic multigraph with a Hamilton decomposition from the displayed paths. [Thomason's Theorem 2.1](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) makes the number of decompositions with the two added edges in distinct cycles even. It gives this by subtracting the same-cycle count from the total, which is also even by partitioning at a degree-four vertex. Another such decomposition gives a different spanning red-port path: if the red-port cycle were unchanged its complementary edge set would be unchanged as well. Splice this path to the original red path across the cut. Both original red cut edges and the whole other shore are preserved.

If at least one of at most three prescribed edges crosses the cut, the only remaining distribution is one red cut edge and one internal mark on each shore. Denote a shore's internal mark by m.

## One mark on each shore

If either shore already has another spanning 01 path containing m, splice it in and finish. Otherwise each shore has exactly one such marked path. For either shore, let T(q) be the number of marked spanning two-covers of pairing q whose complementary **local** edges form a spanning Hamilton cycle. This number depends only on the shore and q.

Complete the shore using q0. Count decompositions in which its added red edge and m lie in the same cycle. If the other added edge is on the complementary cycle, there is exactly one contribution, from the unique marked red-port path plus its forced blue complement. If both added edges are on the marked cycle, delete them from it. The outcome is a marked spanning two-cover with pairing different from q0 and with Hamilton complement. Conversely each such cover gives exactly one of these decompositions. Thus Thomason gives

    1 + T(q1) + T(q2) = 0 mod 2.

So each shore has at least one marked spanning two-cover. If a pair of such covers from opposite shores have unequal pairings, glue them through all four cut edges, obtaining a second marked cycle. Otherwise the **sets of all marked cover pairings**, not just those with Hamilton complements, are the same singleton {a}. By the displayed parity a is one of q1,q2 and T(a) is odd on both shores. All other T are zero on both shores.

Let b be the remaining crossing matching, different from a and q0. Complete each shore using b. Pick the added edge whose pair includes the label of the prescribed red cut edge. Apply Thomason to this added edge and m. The same-cycle decomposition count is

    (# decompositions with that edge in the marked cycle and the other closure in
       the complementary cycle) + T(a),

since any both-closures contribution has cover pairing other than b, and only a is present. This count is even. Thus the first term is odd, in particular positive. On both shores, remove the chosen added edge from the marked cycle. The two spanning paths have the same pair b-edge, include the required internal marks, and glue across the corresponding two cut edges. One of these edges is the marked red cut edge; the other is blue, so the result is different from the original red cycle.

## Verification and boundary

`CutMarkParity.lean` verifies parity transport and the common-singleton lemma. The graph-to-decomposition and gluing bijections above are written arguments, not fully formalized Lean. The standalone exact transfer checker enumerates local shores through order 9 and confirms the alternative for every observed one-mark support pair (when the reference endpoint path is unique). It separately keeps the different, unresolved case of all three marks internal split 1+2. A parity-only relaxation for that case has feasible support assignments, so the proof above cannot simply be reused by dropping the cut-edge-mark assumption. No publication priority is asserted.
