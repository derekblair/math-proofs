# A sufficient good-edge condition for crossed central-edge trees

This addendum builds on [the earlier scoped diameter-five theorem and obstruction](../sumner-diameter-five/PROOF.md). All leaves are crossing, centers are bare, and both arm directions occur. Its notation is q=A+B, V=X+Y, M=2(V+q+1), T=M−2=2(V+q), P_Y=Y+u and P_X=X+v for the aggregate single-sign star queues. A vertex is good if indegree≥P_Y+1 and outdegree≥P_X+1. An arbitrary pair of good vertices is not sufficient.

## Exact compatibility criterion for these queue budgets

For a good edge c→d classify the other T positions by their two incidences: common predecessors A0, common successors D0, and mixed classes B0={c→z→d}, C0={d→z→c}. Reserve the common predecessors entirely for source stars and common successors for sink stars. Write p=max(0,P_Y−|A0|), r=max(0,P_X−|D0|). If p+r≤min(|B0|,|C0|), then each mixed class can dedicate p seats to sources and r disjoint seats to sinks. Each center's appropriate reserved neighborhood has the aggregate queue capacity, so the usual sequential stars work. Independent assignment of all same-sign stars with their prescribed center is legitimate; opposite signs now have disjoint reserved sets. This is a sufficient criterion and a characterization of feasibility of this conservative fixed-class partition, not of possible pivots in general.

For good vertices, individual degrees ensure p and r are each at most both class sizes. If either deficit is zero the criterion always applies. Otherwise put R=T−P_X−P_Y. Then p+r=|B0|+|C0|−R, so it applies whenever max(|B0|,|C0|)≤R.

## Many good vertices create a compatible edge

Take k≥2 good vertices whose outdegrees lie in an interval of integer width w (the maximum minus the minimum). Over all their pairs, a fixed vertex outside these k distinguishes the two outgoing adjacency bits in at most k²/4 pairs. A fixed vertex inside the k is not counted for pairs containing it, and distinguishes at most (k−1)²/4 pairs. Summing over all M host vertices bounds the average mixed total |B0|+|C0| by

    [(M−k)k²+k(k−1)²] / [2k(k−1)] = (Tk+1)/(2(k−1)).

For an edge c→d, the difference of the mixed sizes is d⁺(c)−d⁺(d)−1, so its absolute value is at most w+1. Consequently some pair works if

    (Tk+1)/(2(k−1)) + w+1 <= 2R.                  (1)

Every good outdegree lies between P_X+1 and T−P_Y inclusive, a range of exactly R integers. Partition it into ceil(R/(w+1)) bins of w+1 consecutive integers. With at least

    K = (k−1) ceil(R/(w+1)) + 1

good vertices, (1) applies in some bin. This argument uses no uniform placement assumptions about the other vertices.

## An all-host sufficient criterion

Let s=min(X+A−u, Y+B−v). If s≥1 and there exist integers w≥0,k≥2 satisfying (1) and K≤2s, then **every host of order 2n−2 contains the fully crossed target**, regardless of the locations of the arms at its two centers.

If there are at least K good vertices use the previous lemma. Otherwise their count g is at most 2s−1. The other vertices split disjointly into H (indegree≤P_Y) and L (outdegree≤P_X). Induced averaging gives h≥2Y+2q+1−2v−g≥2A+2 and l≥2X+2q+1−2u−g≥2B+2. Also H outdegrees and L indegrees are at least n−1, since u≤X+A−s and v≤Y+B−s. Either h≥P_X+A or l≥P_Y+B: otherwise h+l≤X+Y+u+v+q−2≤M−2s−4, contrary to h+l=M−g≥M−2s+1. As in the earlier proof choose both centers and the appropriate same-class arm skeleton in that class using the diameter-four theorem and place all other arm roots on the opposite class. All original leaf roles then have at least X+Y outside neighbors in their own sign, so arbitrary greedy placement works. This case uses no endpoint-deletion induction.

For example take A=B=m≥4 and every arm has two leaves of its required crossing sign. Then X=Y=2m, P_X=P_Y=3m+1, T=12m, R=6m−2, and s=2m−1. Choose w=m,k=3. The left side of (1) is (36m+1)/4 + m+1 ≤12m−4 for m≥3. The number ceil((6m−2)/(m+1)) is at most 6, so K≤13≤4m−2=2s when m≥4. In particular this proves an unbounded family not covered by a bare assumption about the number of good pivots. No full diameter-five, priority, or Lean claim is made.

## Uniform arm sizes of arbitrary magnitude

More generally let A=B=m≥4 and put the same integer L≥1 leaves at each arm, all crossing. Then P_X=P_Y=(L+1)m+L−1, T=4m(L+1), R=2m(L+1)−2L+2, and s=L(m−1)+1. Use two bins of width w+1=R/2. For L=1 or 2 use k=4, so K=7≤2s. The slack in (1), right minus left, is m(L+1)/3−3L+17/6. At m=4 it equals (25−10L)/6>0, and grows with m. For L≥3 use k=9, so K=17≤2s. The slack is 3m(L+1)/4−3L+47/16; at m=4 this is 95/16>0 and grows with m. Hence the same theorem allows arbitrary equal leaf multiplicities, as well as unbounded arm count and arbitrary assignments of those arms to the two centers. The earlier two-leaf illustration is not the limit of the criterion.
