# Bounded-template reduction for mixed five-core forks

Consider a five-vertex internal core with edges 01,12,03,04; signed bit words use this order and bit 1 for the displayed direction. The core leaves 2,3,4 must support an outside bundle. A support pair specifies the nonempty bundle positions of each orientation of original leaves; positive multiplicities are unbounded. There are 6,784 labeled mixed support pairs over all orientations.

Use the median-window allocation from the four-core proof, with h=5 or 6, left width 2I+d, right width 2O+8−h−d. Total host is 2n−2. At a given injection, credit δ for an anchor is twice its compatible window neighbors on the relevant side minus the number of positions on that side. Exterior availability is at least floor((W+1−δ)/2); sort jobs descending by credit and compare cumulative demands to this bound. Use one fixed (h,d) per signed signature for all maximum-forward local words. The 17 and 108 words respectively are the previously independently cross-checked complete median rosters from the four-core proof.

Initially assign one leaf per positive support. Use no window leaf. Increasing a count adds twice as many seats in its own wing; before its job the greedy availability increases, and for that or later jobs the added demand and availability cancel. Over shifts d from −1 to 9−h the exact check succeeds for 6,680 mixed supports and leaves 104. These positive bundle sizes are not bounded.

For only the 104 supports refine every positive count into 1 or at least 2, giving 2,544 labeled signatures. At h=6 there is one spare position, which is either unused or seated as one actual original leaf on a compatible anchor. Test 1 or 2 at each positive position, with d from −3 to 11−h. A saturated count at 2 retains an exterior job even if one of its leaves is seated in the window. Raising such a count preserves all active jobs and chosen window roles; availability improves by the same amount as any cumulative demand increases. Exactly 2,440 of these targeted signatures succeed. There are 104 explicit remaining capped signatures, not tournament obstructions, in two core orientation classes up to reversal and swapping the short arms.

Orientation 3 has source arms b,d along b,d→c→w→a, with y,z>0 outgoing leaves at the sources and x>0 incoming leaves at a; optionally it has one extra incoming bundle at w OR one extra outgoing bundle at c. Orientation 4 has b→w→c→a and d→c, identical outer leaf directions and possible extra outgoing leaves at w. The exact control verifies this classification literally. The following argument closes the signatures without the optional bundle, leaving 80 labeled capped signatures unproved.

## Uniform analytic proof when there is no optional fourth bundle

Let t=y+z, write y≥z, and n=x+t+5. If some vertex has outdegree at least B=max(2x+2z+6,n−1), choose it as the source with y leaves. Delete that source and its y leaves; the rest has order x+z+4 and at most four internal vertices. It meets the Sumner bound by the four-core proof and Reid–Wormald for smaller cores. Therefore put it wholly inside the chosen source's neighborhood, where the attachment arc to its named successor holds; at least y seats remain for the original source leaves.

Otherwise B>n−1 by tournament averaging, and every outdegree is at most 2x+2z+5. Write H for vertices of outdegree at least t+3. The mean x+t+7/2 exceeds the low cap t+2, so the degree sum gives

    |H| >= (2n−2)(x+3/2)/(2x+z−y+3) >= n−1.

Choose a of indegree at least n−1 and S=N⁻(a). In the sink-side subdivision case, choose c in S with at least two H predecessors and some successor w in S. A vertex outside H with at most one H predecessor would dominate at least |H|−1≥t+3 vertices, a contradiction. Inside H at most three vertices have fewer than two H predecessors by induced averaging. There is at most one sink of S. Now any two H predecessors of c furnish b,d, distinct from a and w since c dominates both.

In the source-side subdivision case, choose c in S with at least three H predecessors: outside H a vertex with at most two H predecessors would have outdegree at least |H|−2≥t+3; within H at most five fail by induced averaging. Among any three H predecessors of c choose a directed edge to supply b→w and use the third for d. The three are distinct from a since c→a. The source labels b,d may be chosen according to their core roles, regardless of which y or z is larger, since they have the same lower outdegree bound.

In both cases the actual sources have at least t−1 exterior successors after the five core seats. At least one has at least t exterior successors because the arc between them prevents both from dominating all other core seats. Assign y,z exterior leaves by Hall: each individual demand is at most t−1 and their union is at least t. Finally a has at least n−1−4=x+t exterior predecessors, so after using the t outgoing exterior leaves it retains x. This covers all sizes in the three-bundle family.

## Recheck

    g++ -std=c++17 -O3 fork-support.cpp -o support
    timeout 30s ./support | diff - FORK-SUPPORT.log
    g++ -std=c++17 -O3 fork-target.cpp -o target
    timeout 30s ./target | diff - FORK-TARGET.log
    python3 residual.py | diff - SCOPED.log

The focused terminal solver took 17.1 s on one worker. This is one implemented coverage engine per phase and one exact classification control; there is no full mixed-five-core or Lean claim.
