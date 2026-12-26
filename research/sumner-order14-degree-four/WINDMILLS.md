# Oriented windmills with an outward leaf: unconditional Hall bound

Let r≥3 and s≥1. Define F_{r,s} on n=r(s+1)+2 vertices as follows: a central vertex p points to a leaf x. There are r vertices c_i that point to p, and each c_i also points to s private leaves. There are no other tree edges. Put

D = max((r−1)s+r+1, rs+floor((r+1)/2)+1),  N = 2D+r−2.

Then every N-vertex tournament contains F_{r,s}. In particular for s≥floor(r/2), this is N=2n−4 if r is even and N=2n−3 if r is odd. Thus for r=2s (s≥2) the margin is two, while for r=2s+1 (s≥1) it is one, and the same respective margins hold for larger s at the fixed r. For the order-14 application r=4,s=2,N=24. The result is an upper bound, not an optimality or priority claim.

## Find the centers and their common target

Let H be all host vertices of total outdegree ≥D, h=|H|, and X its complement, m=|X|. Every X vertex has outdegree ≤D−1, so the induced tournament on X has m≤2D−1 by averaging; hence h≥r−1.

If h=r−1, then m=2D−1 and every X vertex has degree exactly D−1 already inside X. Consequently H→X in full. Take any p in X, all r−1 high vertices for centers, one X predecessor of p for the remaining center, and an arbitrary X successor for x. Such predecessors and successors exist because X is regular of odd order 2D−1 and D−1>0.

If h≥r and m≥3, the total X→H arcs are at most m(D−1)−m(m−1)/2 = m(h−r+1)/2. Therefore H→X has at least m(h+r−1)/2 arcs. If at most one X vertex had r or more H predecessors, there would be at most (r−1)m+h−r+1 such arcs. The lower bound exceeds this by (h−r+1)(m/2−1)>0. Thus at least two eligible X vertices exist, and one is not a sink because a tournament has at most one sink. Select that p, choose r predecessors in H as centers, and any successor as x.

If h≥r and m≤2, suppose every nonsink received at most r−1 arcs from H. Allowing exception for at most one sink, the total arcs from H to the whole host would be at most (r−1)(N−1)+h (if there is no sink the smaller bound (r−1)N suffices). But at least Dh arcs leave H, counting internal H arcs by their tails exactly once. With h≥N−2 and D≥2r, one has (D−1)h−(r−1)(N−1)≥rN−3r+1>0. This contradiction again supplies p and representatives as above. The chosen x cannot be a chosen center, since centers beat p.

## Reserve leaf positions via Hall

For each c let A_c be its out-neighbors after excluding the other centers, p and x. A high center has at least D−r−1≥(r−1)s such neighbors, and the possible single low center has at least D−r−2≥(r−1)s−1≥s. Thus any proper nonempty subset of the r centers has ≥s times its size in its union of candidate pools: either it contains a high center, or it consists just of the one low center. If the union of all the candidate pools had size at most rs−1, the sum of the outdegrees of the r centers would be at most

r(rs−1)+binom(r,2)+2r = r²s+r(r+1)/2

(count at most rs−1 neighbors per center in the union, exactly binom(r,2) internal arcs, and at most 2r arcs into p and x). But this sum is at least rD−1. The second term in D gives rD−1−[r²s+r(r+1)/2]≥r/2−1>0 when r is even (r≥4), or ≥r−1>0 when r is odd. Thus the full union has size at least rs. Applying Hall's marriage theorem to s copies of each center assigns all leaves distinctly: any subset of copies meets at most s copies per distinct center, whose pools already meet the required inequality. All tree arcs and distinctness then hold.

For s≥floor(r/2) the second term defining D dominates the first (their difference is s−floor(r/2)). Substituting into N gives the displayed parity-dependent margins. The checker in last-five.js verifies the literal four-center, two-leaf shape and the integer inequalities for a finite test grid, not as a substitute for the proof for unbounded r and s.
