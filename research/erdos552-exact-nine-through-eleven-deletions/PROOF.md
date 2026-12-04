# Nine through eleven fixed deletions: the first gain over the nucleus star

Fix r=9,10,11 and sufficiently large even q. Set M=q(q+1)²/2 and n=q²+q+1−r. Every C4-free graph on n vertices has at most M−rq+s_r edges, where
```
r      9  10  11
s_r    7   8  10
```
These counts are attained whenever there is an orthogonal polarity plane of order q, in particular for powers of two. At r=11 the optimum improves by one over the nucleus-and-ten-absolutes deletion. Scores at r≤8 were determined in the [preceding tranche](../erdos552-exact-through-eight-deletions/PROOF.md). The derivation below is a scalar analytical reduction to the known small-order C4 extremal numbers and a finite integer table, not end-to-end Lean.

## Upper bound by attachment partitions

The [fixed-order stability theorem](../erdos552-fixed-order-polarity-stability/PROOF.md), with B=0, embeds any contender at or above M−rq into an orthogonal polarity graph with r vertices removed. In that host the absolute points form a line, and its pole, called the nucleus, sees exactly those absolute points. Each other nonabsolute has exactly one absolute neighbor, namely the intersection of its polar with the absolute line. Thus in the deleted set write a for the absolute count, ν=0 or 1 for presence of the nucleus, and b=r−a−ν for the remaining nonabsolute points. They induce a C4-free core H with m edges. Let k of these b points have their absolute neighbors among the a deleted absolute points, and let g_1,…,g_a be the fiber sizes of that attachment, with sum k; zero sizes allowed. Then the improvement above M−rq is at most
```
m+k+νa−b−ν.
```

Each fiber is a distance-at-least-three packing in H: two adjacent members with the same absolute neighbor yield a triangle through an absolute point, and two sharing an H-neighbor yield a C4. Between distinct nonempty fibers, edges therefore form a matching; an unattached vertex sees at most one from each fiber. Put u=b−k and let E(t) be the known exact extremal number on t ordinary vertices ([Clapham–Flockhart–Sheehan](https://doi.org/10.1002/jgt.3190130107)). We have the following simultaneous bounds:
```
m ≤ E(b)
m ≤ E(u) + Σ_{i<j} min(g_i,g_j) + u · #{i:g_i>0}
m ≤ E(b−g_i) + b−g_i for each nonempty fiber i.
```
The third counts the edges outside one fiber and uses disjoint open neighborhoods of its independent members. There is one useful small refinement: if b=5 and any fiber has two or more members, m≤5. Select two members, with disjoint open neighborhoods. If the other three vertices span two or fewer edges, the selected pair's aggregate incidence is at most three, as required. If the other three form a triangle, neither selected member can touch two of them without creating a C4, so their aggregate incidence is at most two.

The arithmetic check uses known E(t) for t=0..11: 0,0,1,3,4,6,7,9,11,13,16,18. For each feasible r,ν,a,b and 0≤k≤b it lists all nonincreasing a-tuples with sum k, takes the smallest edge bound above, and tabulates the largest resulting score. The maximum across profiles is 7, 8 and 10 respectively, as in the printed ENVELOPE.log. This is a finite table of integer partitions, not a graph count or claim that every surviving profile occurs. A second core-and-attachment enumeration directly checks all remaining a≥2 cells for r=9,10 using labelled C4-free cores (including all 4,599,908 at b=8), independently confirming their upper scores. Some relaxed cells may be unrealizable; none is needed for lower bounds.

## Extremal realizations

At r=9 and 10 the nucleus together with r−1 absolute points attains score r−2. At r=11 take the nucleus, five nonabsolute core vertices forming two triangles with one common center, and their five distinct absolute neighbors. These points exist in any orthogonal polarity plane of sufficiently large even order: take any nonabsolute center other than the nucleus. Its polar contains exactly one absolute point, does not contain the center or the nucleus, and the polarity involution y↦π(y)∩π(center) pairs the other q points. Each pair forms a triangle with the center. Choose any two pairs; by C4-freeness their only leaf-to-leaf edges are the two pair edges. Their absolute neighbors are distinct from the center's by absence of triangles through absolute points; leaves in the same pair cannot share an absolute for the same reason, and leaves from different pairs cannot share one because they share the center. The deleted set thus has six edges in its nonabsolute core, five core-to-absolute incidences, and five nucleus-to-absolute incidences, with six nonabsolute points. The score is 6+5+5−6=10, as asserted. Since this exceeds nine, this deletion is strictly better than the nucleus star at r=11.

The results concern these fixed orders in the large even-q regime only. In particular the argument does not classify all r=9,10,11 extremizers, does not solve the broader Ramsey problem, and makes no primary literature priority claim.
