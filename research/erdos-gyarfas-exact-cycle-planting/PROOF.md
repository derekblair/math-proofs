# Exact short-cycle planting in cubic expanders

Let X be a finite simple cubic graph on n vertices with edge expansion h>0 (each set S of size at most n/2 has at least h|S| leaving edges) and girth greater than R+1. Fix integers 3≤ℓ_i≤R with even positive sum m, and suppose
- R≥max(8, ceil(8/h));
- n≥3m;
- m·3(3·2^R−2)<3n/2.

There is a simple cubic graph Y, on n+m vertices, in which the complete count of cycles of length at most R is precisely the multiset of the ℓ_i. These planted cycles are mutually at distance greater than R. The graph Y has edge expansion at least h/8 and is 3-edge-connected provided R≥24/h; every cyclic edge cut has size at least hg(Y)/8. If X is bipartite and all ℓ_i are even, Y can be bipartite as well.

## Construction and full spectral claim

Greedily choose m/2 edges of X such that endpoints belonging to different chosen edges are at distance greater than R in X. A radius-R ball in a cubic graph has at most 3·2^R−2 vertices. At any step fewer than m old endpoints would exclude fewer than m·3(3·2^R−2) edges with an endpoint in their union of radius-R balls. Delete the chosen edges. Every endpoint now has degree two. In the residual graph J, endpoints of different edges are still at distance greater than R. The former endpoints of the SAME edge are also at distance greater than R: any path of length ≤R in J, plus their deleted edge, would have produced an original cycle of length ≤R+1.

Make disjoint new cycles of the requested lengths and match their m vertices bijectively to these m endpoints. This yields a simple cubic graph. If preserving bipartiteness, use opposite bipartition colors on the attachments; each removed edge contributed one endpoint of each color and the new even cycles have equal color classes. Any simple cycle meeting both J and the new vertices has a maximal section in J between two distinct attachment endpoints, so has length greater than R. Cycles within J are longer than R by the original girth. Cycles wholly in the new vertices are exactly the planted cycles. For distinct planted cycles every route between them must at some point traverse J between distinct endpoints, proving the distance claim.

## Robust edge expansion and connectivity

For S⊆V(J) with |S|≤n/2, split J[S] into connected pieces C. For any piece let k count deleted-edge endpoints in it. At most k original boundary edges were lost. If k=0, no loss. If k≥2, each such endpoint has a path within C of length r=floor(R/2) toward another endpoint. The initial r+1 vertices along these k paths are disjoint since endpoint distances exceed R even in J. Thus k≤|C|/(r+1)≤h|C|/2. If k=1 and |C|≥2/h, the same cut-loss bound holds. If k=1 and |C|<2/h, original girth ensures X[C] is a forest, so its boundary is at least |C|+2 and at most one boundary edge was removed. Since h≤3 and k=1 forces |C|≥1 (or use directly h≤2 for any simple cubic graph with n≥4 via a single adjacent pair), this gives at least (h/2)|C|. We obtain h/2 expansion in J on all cuts, with the smaller side used. In particular J is connected.

For a cut of Y with small side S, let x=|S∩V(J)| and y=the number of new cycle vertices in S. Then x≤(n+m)/2 and min(x,n−x)≥x/2, since n≥3m. Residual edges give at least hx/4 leaving edges. Attachments add at least (y−x)_+ distinct leaving edges. Their sum is at least h(x+y)/8 for h≤3. A cyclic edge cut has both shores of size at least g(Y), proving the cyclic-connectivity bound. If a cut had size ≤2, its small shore would have at most 16/h vertices. For R≥24/h every cycle in that shore is therefore a planted cycle. Each component of the shore has at most one cycle because planted cycles are mutually farther than R. The cubic degree identity then gives |∂S|≥|S|, ruling out such cuts for |S|≥3; shores of size one or two have at least 3 leaving edges by simplicity. Thus Y is 3-edge-connected.

## Consequence and exact scope

Morgenstern’s primary construction (q=2, Theorem 5.13; https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf) supplies arbitrarily large simple cubic Ramanujan graphs with girth Ω(log n). The edge expansion is uniformly positive: for a cut vector centered to be perpendicular to constants, the Laplacian Rayleigh quotient is at least 3−2√2, giving h≥(3−2√2)/2. Bipartite source graphs are available by canonical double covers of this nonbipartite family: the eigenvalues of the cover are the eigenvalues and their negatives, its only extremal ±3 are simple, and any projected nonbacktracking cycle contains a cycle of no greater length, so girth does not decrease. 

In particular for every fixed even nonpower g≥6 and any dyadic L>g, choose R≥max(L,24/h) and a sufficiently large source, and prescribe exactly g and L. These are genuine actual girth and least dyadic cycle length, respectively. This disproves every finite upper bound for the first dyadic cycle that depends only on ordinary girth, even among cubic bipartite 3-edge-connected uniform expanders. Their cyclic edge connectivity grows at least linearly with g as g varies. Alternatively one can take R=c log n and plant e.g. a single non-dyadic g≈R/K, even on a bipartite source, for any fixed K>1 and suitably small absolute c. This yields logarithmic girth and no other cycle through R. Thus 3-edge-connectivity (even expansion and cyclic connectivity Ω(g)) cannot supply two competing girth-scale switches with a universal length/girth constant. The proof does NOT obstruct bounds in terms of n, or the existing Θ(polylog n) expander cycle window. It also does not give a graph with no dyadic cycle at all. The matching-deletion technique is related to the earlier canonical-double-cover/theta construction; the complete independent cycle multiset and exact least dyadic transfer are the scope here. No historical priority claim.

The deterministic Python control (standard library, independently traverses all cycles through length 8 and checks every one-edge-deleted graph for connectedness and no bridges) constructs a 1030-vertex cubic 3-edge-connected graph with exactly one short cycle, of length 6. This is a finite connectivity/spectral control, not an expansion certification or a proof of the analytic family.

## Relationship to prior short-cycle constructions

[McKay, Wormald and Wysocka](https://users.monash.edu/~nwormald/papers/girth.pdf)
already give joint short-cycle counts for random regular graphs,
including a bipartite version. At fixed lengths, the positive limiting
chance of a prescribed count vector can be combined with a
high-probability cubic expansion bound to recover fixed-parameter
existence. That observation is not a new novelty claim here. Also see
[Paredes's spectrum-preserving short-cycle removal](https://doi.org/10.4230/LIPIcs.STACS.2021.55)
for a different explicit switch technique returning high-girth
spectral expanders. This packet's argument is direct insertion into
any source satisfying the displayed hypotheses, with an exact
post-operation count, mutual distances, cut bounds, and a growing
logarithmic-girth regime. The finite fixture does not test expansion
or formalize the general proof in Lean.
