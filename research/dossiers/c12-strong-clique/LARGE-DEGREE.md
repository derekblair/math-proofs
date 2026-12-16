# The sharp C12-free upper bound holds from degree cap 31

For every Δ≥31, a C12-free graph of maximum degree at most Δ has no strong clique of more than 11Δ−55 edges. A K11 with Δ−10 private leaves at every vertex attains it. Any cycle of that graph stays in its K11. [Lean verifies](C12HairyElevenWitness.lean) the degree cap, forbidden cycle exclusion, pairwise strength and lower edge bound for every Δ≥11. This is a paper proof with a small exact catalogue. It does not assert a best starting degree.

Let M be a maximum H-matching of size m. By [Cho–Choi–Kim–Park Lemma 4.3](https://arxiv.org/html/2003.10139#S4), m≤11. Write its pairs as x_i y_i, choosing x_i to have at least as many true H-neighbors outside V(M) as y_i. Divide the x_i into q with ≥10 true exterior neighbors, a with at most one, and b with two through nine. Use P for the first group, L for the last two groups together, Y for all y_i, and O for vertices outside V(M). Then m=q+a+b and l=|L|=a+b.

Every nonadjacent pair x,z in P has at least six common ambient neighbors in O. If both sets of exclusive true neighbors N_H(x)∩O minus N_G(z), and N_H(z)∩O minus N_G(x), had five vertices, the two sets would be completely joined by strong adjacency. Starting from x, use a first vertex on each side to reach z, then alternate through the remaining four on each side back to x. This is a C12. The 12-cycle is x,a₁,b₁,z,b₂,a₂,b₃,a₃,b₄,a₄,b₅,a₅,x, where the aᵢ are exclusive to x and the bᵢ to z. Thus one exclusive set has at most four members and the corresponding ≥10 true neighbors give at least six ambient common neighbors.

On the complete auxiliary graph of P give present ambient edges weight one and absent ambient edges weight two. A cycle of weight 12 lifts to C12 by replacing absent edges with paths through distinct points of O. There are at most six replacements and each has at least six candidates. The same lift works for any path of weight eight. The census builds the auxiliary graph one vertex at a time, checking all simple cycles of weight 12 through the new vertex. It quotients only by exact graph isomorphism. The admissible counts at orders zero through eleven are 1,1,2,4,11,34,108,98,29,11,2,1. At order eleven only the complete ambient graph survives.

All selected edges incident to P contribute at most qΔ−e_G(P). An H-edge in Y−O has its Y endpoint in one of the a pairs, since otherwise it augments M together with a distinct true neighbor of x_i. An H-edge within Y must involve at least one of those a pairs or it augments M together with distinct true exterior neighbors of both primaries. There are no H-edges within O. The remaining H-edges incident to L occupy at most l times the number of vertices in Y, plus binom(l,2) inside L and a+9b outside V(M). The raw count outside P is lm + binom(l,2) + (a+9b) + a + (am−a(a+1)/2). Simplifying gives the remaining bound
R=a(3m−q+1)−a(a+1)/2+b(2m−q+8)−l(l−1)/2.

For any auxiliary graph, put a relation on P in which two vertices are related when they have a simple weighted path of length eight. Let α be its independence number. Every x in L has H adjacency to at most α of the q designated secondary vertices y_i with x_i in P. Otherwise the path x_i,y_i,x,y_j,x_j of length four combines with the weighted path of length eight to give C12. Therefore the full count is at most qΔ+c with c=R−e_G(P)−l(q−α). When q=11, e_G(P)=55 and l=0, so this is the target. For q=0 through 10 the maxima c are 281,251,222,194,167,137,106,72,41,2,−30. The exact catalogue records every case where q·31+c exceeds 286. All have m=11 and q=3 through 8. To close them, the total number of missing edges required in the bipartite L–Y chart is at most six for q=3,4,6, seven for q=5, and three for q=7,8. That target includes the existing l(q−α) missing-edge allowance, so the path-based losses below replace the allowance whenever stronger. At q=8 the ambient graph on P is K8.

- For q=3–5, l≥6. At most five missing edges leave six columns of Y complete to L, giving a K6,6 and a C12. With exactly six missing edges, either six clean columns still exist, or six different columns have one missing edge each. Take five clean columns and one column with one missing from any six light vertices. A K6,6 minus one edge has a Hamilton cycle. Thus at least seven L–Y edges are missing.
- For q=6 and l=5, at most five missing edges leave at least five heavy secondary columns accessible from L. For q=7 and l=4, at most two missing leave all accessible. Among three accessible primaries, either a nonedge supplies a weighted path of length two, or they form an ordinary triangle supplying such a path. Take two endpoints i,j of this path. Their matched secondaries have distinct choices x₁,x₄ in L. If both had only the same choice, the two columns would lose 2(l−1) edges. Choose two other light vertices x₂,x₃. Consecutive vertices on this four-light sequence have at least six common Y-neighbors. Greedily choose three distinct intermediate Y vertices, avoiding y_i and y_j. This gives a length-ten path from i to j via their matched secondaries and the four light vertices. Join it to the weighted path of length two. Consequently at least six L–Y edges are missing at q=6, and at least three at q=7.
- At q=8, l=3 and the core is K8. At most two missing edges leave every heavy secondary accessible and again give distinct endpoint light choices. Use the third light vertex internally. Two distinct common Y-neighbors join the three-light sequence into an eight-edge path through the matched secondaries between the core endpoints. A simple four-edge K8 return path gives C12. At least three L–Y edges are missing.

After subtraction all bounds hold at Δ=31. Increasing Δ keeps them valid since each q≤10 has smaller slope than 11. The q=11 case already has the desired slope and constant.


## Exact replay

From this directory run:

```sh
node weighted-census.js
python3 audit-weighted.py
```

The JavaScript enumerates weighted supports and checks exclusion gaps; the
independent Python replay regenerates the full support catalogue with a
different DFS, graph representation and isomorphism check. Each finds just
one admissible order-eleven graph, with all weights one. The exact outputs
are included. The upper bound is not checked end to end in Lean. Caps 6–30
are outside this theorem, and 31 is not asserted to be best possible.

### An independent short refutation of the order-eleven obstruction

A separate certificate proves the most important weighted lemma without
doing any graph enumeration. If an edge is given weight two, relabel
it to be pair (0,1). There is now one Boolean variable per pair,
true for weight two. For each supplied simple cycle of length s,
forbid exactly those assignments with 12−s true entries on that
cycle. A weighting with no weighted 12-cycle satisfies all of these
clauses. A fresh always-true guard variable only adds satisfied
preamble clauses.

Run `python3 audit-rup-packed.py`. The checker verifies each cycle
really is simple and connected, reconstructs and selects the 3,563
justified initial clauses, then replays the 2,279 resolution
contradiction steps by explicit unit propagation. It reaches the
empty clause. No SAT solver, graph catalogue, or optimizer is used
by this checker. The smaller-q path and gap bounds still use the
catalogue above. This is an exact independent certificate, not yet
a Lean certificate.
