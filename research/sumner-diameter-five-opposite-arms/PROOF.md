# Opposite-arm queues for crossed diameter-five trees

We continue the [center-edge formulation](../sumner-diameter-five/PROOF.md) and the [sign-partition good-edge criterion](../sumner-diameter-five-good-edge/GOOD-PAIR.md). The two new allocation methods below work for fully crossed targets with bare centers. They yield the sharp 2n−2 bound on the stated unbounded families, not all diameter-five trees and not a Lean proof.

## Both partitions at one central edge

Fix a good edge c→d. Use A0 for common predecessors, D0 for common successors, B0 for c→z→d, C0 for d→z→c. Below the symbols also denote sizes. Their sum is T, the number of vertices other than c,d. Let P and Q be the previous global source and sink queue capacities. A good vertex has indegree ≥P+1 and outdegree ≥Q+1, so each actual role pool with the two centers excluded has at least its sign's capacity.

For a multiset of arm leaf counts, in decreasing order, its queue capacity is the maximum of twice the current leaf count plus the total vertices of all earlier stars. This remains a sufficient capacity for a list mixing source and sink stars. A step uses the correctly oriented star in the compatible pool, and earlier jobs can consume at most their full vertex counts from that pool.

Let U be that queue capacity on sources assigned to c together with sinks assigned to d, and V on sources assigned to d together with sinks assigned to c. The first pair shares C0, the second shares B0. Reserve C0 and B0 wholly for their respective pair. Give each pair its own supplement from **each** of A0 and D0. This is possible whenever

    max(0,U−C0)+max(0,V−B0) ≤ min(A0,D0).

Then every job of a pair has at least the same aggregate pair capacity, and the two pairs use disjoint reservations. The internal order of the stars can mix signs freely.

Suppose U,V≤min(P,Q) and T+1≥max(P,Q)+U+V. Then every good edge works. If either deficit in either partition is zero, the other deficit fits by the degree bounds. If both sign deficits are positive, sign allocation can fail only if max(B0,C0)≥T−P−Q+1. If both opposite-arm deficits are positive, opposite-arm allocation can fail only if max(A0,D0)≥T−U−V+1. But min(A0,D0)+min(B0,C0)≥min(P,Q), again by goodness. Simultaneous failure would therefore give a size sum at least 2T−max(P,Q)−U−V+2≥T+1.

If the moderate inequalities of #271 also hold, the earlier at-most-one-good-vertex proof covers the other case. For a concrete nonuniform family, put one source and one sink at each center, with a leaves on both stars at c and b leaves on both stars at d. Then P=Q=U=V=max(2a,a+1+2b) for a≥b. Here T=4(a+b+2), and the theorem applies throughout max(b,2b−6)≤a≤2b+4, b≥1. At a=16,b=6, order is 50 and the old bin inequality has no feasible integer pair. Its best gap is 1/12 on the wrong side. At a selected good edge with A0=D0=0, B0=63 and C0=33, the sign partition fails and the opposite-arm queues both fit.

## Uniform sizes with equal source and sink counts at each center

Let c have r source and r sink stars, d have s of each, r,s≥1, and let every star have L leaves. Write m=r+s. The global capacities equal P=m(L+1)+L−1 and the local capacities are Q_r=r(L+1)+L−1 or Q_s=s(L+1)+L−1. Opposite-arm pairs also have capacity P.

Call a category large if its size is at least max(Q_r,Q_s). If fewer than two are large, one of the opposite category pairs (A0,D0) or (B0,C0) has both sizes below max(Q_r,Q_s). Since T−2P=2m(L+1)−2L+2≥max(Q_r,Q_s)−1, the corresponding partition above works.

If two categories are large, pack one entire local-role group in each of those categories. Each consumes exactly r(L+1) or s(L+1) actual vertices. To specify the choices, take the role cycle S_c,S_d,T_c,T_d, where S is a source role and T a sink role. The category edges in that order are A0,B0,D0,C0.

- For opposite category edges, choose the two incident roles belonging to the same center. The other two roles have disjoint pools. Each pool loses at most the first center's one group, so its remaining capacity is at least the other center's local queue.
- For adjacent category edges, fill their common role in the first category and the second category's exclusive role in the second. The first category's exclusive role belongs to the other center. Its pool lost only the first packed group, so place it next. The fourth role's pool intersects neither initially occupied category. It loses at most the third group's mass and still has its local queue capacity.
- This now covers any good edge. The moderate inequalities hold since P≤2mL. The existing proof handles hosts with ≤1 good vertex. At r=s=1 the previous bin test would require (8L+9)/(2j)+w+1≤8 with j=k−1 and w+1≥(2L+6)j/(2L+1). The sum exceeds 8 for L≥4 by the arithmetic–geometric mean inequality. Thus the direct proof applies to an unbounded four-arm family outside that criterion.


## Reproduction

Run `sh replay.sh`. Exact controls check 15,750,728 certified abstract allocation tables (4,979,078 requiring the opposite-arm partition), 40,500 four-role cases, and 64 actual embeddings at a selected edge in synthetic 98-vertex tournaments. The full family results use the analytic inequalities, not a search cutoff.
