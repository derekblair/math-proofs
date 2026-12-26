# One subdivided spoke and one private in-leaf

Let r≥3 and all s_i≥1, put S=Σ_i s_i, and let the oriented tree have r centers c_i, s_i private out-leaves at c_i, arcs c_i→p to a common sink for i≥2, a directed length-two spoke c_1→y→p replacing the first spoke, and a private in-leaf z→c_1. Its order is n=S+r+3. This tree is (2n−3)-unavoidable if r is even, and (2n−2)-unavoidable if r is odd. The reversed tree has the same property.

Take host order N=2D+r−1, where D=S+floor((r+1)/2)+2. Partition by outdegree into the high set H={v:d⁺(v)≥D} of order h and the rest X of order m. Internal averaging gives m≤2D−1, hence h≥r. If m>0, the number of high-to-low arcs satisfies
[
  e(H,X)ge hm-m(D-1)+inom m2=m(h+r)/2.
]

We first choose all core roles p,y,z,c_1,…,c_r, with every center high except for at most one with outdegree D−1.

- If p has at least r+2 high predecessors, designate three of them, take a directed two-edge path z→c_1→y in that three-vertex tournament, and take r−1 other high predecessors as the remaining centers. All core arcs hold. If m=0, ordinary indegree averaging guarantees such a p because (N−1)/2≥r+2.
- Otherwise m>0. If h≥r+3, the displayed average over X already forces r+2 high predecessors. Thus here h≤r+2.
- If h=r, X has order 2D−1. Every vertex of X has both internal and full outdegree D−1, so H points completely to X. Pick an arc z→c_1 in H and designate all of H minus z as r−1 centers. Pick any p in X and two distinct predecessors y,c' of p in X, possible because X is regular of indegree D−1≥2. Use c' as the last center. The required arc c_1→y holds since H points to X.
- If h=r+2, every low vertex has exactly r+1 incoming high arcs: the average is at least r+1 and no larger individual value occurs. Pick any low arc y→p. Their high-predecessor sets intersect in at least r vertices. In the induced tournament on the r+1 high predecessors of p, at most one vertex has no predecessor. Choose c_1 in the intersection other than that possible vertex and choose z among its high predecessors in this induced tournament. Take the remaining r−1 high predecessors of p as c_2,…,c_r.
- If h=r+1, some p∈X has all r+1 high predecessors. The total deficit in high predecessors from the per-vertex ceiling r+1 is at most m/2 by the displayed inequality. Thus at most m/(2r) lows have at most one high predecessor. The p chosen above has at least m−D=D−2 internal low predecessors, and D−2>m/(2r) since m=2D−2, r≥3 and D≥7. Select y→p with at least two high predecessors. They both belong to the high predecessors of p, so one can serve as c_1 with a predecessor z in that high subset as above.

In each case every k chosen centers has combined outdegree at least kD−1. Their private leaves must lie outside all core roles. If k centers have total demand b and their available out-neighbor pools have union at most b−1, their combined outdegree is at most
[
 k(b-1)+inom k2+k(r-k)+3k=k(b+r+1-(k-1)/2).
]
The lower bound kD−1 exceeds this by at least k(r+1−k)/2−1>0, because S−b≥r−k and D−S−(r+1)/2−1≥1/2. Applying Hall to the private-leaf copies gives disjoint chosen leaves. It is enough to consider all copies supported at any subset of centers, since copies at one center have identical neighbor pools.

The order-22 literal with demands (9,2,2,2) is independently reconstructed in `check-long-spoke.py`. This analytic theorem does not assume the order-22 exhaustive check. It extends the degree/Hall method from the private-inleaf windmill in the pinned surrounding draft. No Lean or historical-priority claim.
