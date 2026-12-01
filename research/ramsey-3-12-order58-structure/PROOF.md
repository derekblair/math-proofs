# Necessary structure for a hypothetical 58-vertex (3,12)-Ramsey graph

Let G be triangle-free of order 58 and independence number at most 11.
This note does not exclude all such G, improve the numerical Ramsey
interval, or claim earlier priority for degree-deficiency methods. It
gives an exact global shape, not a symmetric-family restriction.

## Published inputs

Goedgebeur–Radziszowski, [New Computational Upper Bounds for Ramsey
Numbers R(3,k)](https://arxiv.org/abs/1210.5826):
Theorem 7 gives R(3,11)≤50; Table 8 gives e(3,12,58)≥316; Table 7 gives
e(3,11,n)≥195,209,222,237 for n=46,47,48,49 respectively. Tables 4
and 5 supply the quoted exact e(3,9,n) and lower e(3,10,n).
Angeltveit [R(3,10)≤41](https://doi.org/10.37236/12936) is used for
the two-anchor codegree bound and the allowed degrees in the e195
shadows. The ordinary degree-deficiency identity and induced low set
Mantel argument have clear antecedents in Goedgebeur–Radziszowski
§5, including their treatment of e(3,9,35). The term doubly saturated
appears, e.g., in a [different construction](https://arxiv.org/abs/2608.06440).

## Degree and low set

Every neighborhood is independent, hence Δ≤11. Deleting N[v] leaves
α≤10, so R(3,11)≤50 implies degree at least 8. Write e(G)=319−s with
0≤s≤3, and define each vertex's degree deficit as 11−d(v). The total
deficit is 2s. In a triangle-free graph the edges lost by deleting
N[v] are exactly the sum of the degrees of neighbors of v, since
these neighbors are independent and all v-edges are included once.

For a degree-d vertex, the sum of the deficits of its neighbors is
therefore at least 11d−(319−s)+e(3,11,57−d). For d=8 the bound is
6+s, but there are at most 2s−3 other deficits; for d=9 it is 2+s
but there are at most 2s−2 other deficits. Both are impossible for
s≤3. Thus only degrees 10 and 11 occur, and the low (degree-10) set
L has size 2s. Each low vertex must see at least s low neighbors, by
the same inequality with d=10 and e(3,11,47)≥209. A triangle-free graph
on 2s vertices with minimum degree s has s² edges and is K_{s,s}
by Mantel equality (the empty case s=0 is interpreted literally).

## Double saturation, critical antineighborhoods, and matchings

G is maximal triangle-free. Adding a missing edge incident to degree
11 would give an independent neighborhood of size 12 if triangle-free
were preserved. Only two low endpoints can remain, and in K_{s,s}
every nonedge joins two same-side vertices that have a common low
neighbor (including s=1 when there is no such pair).

G is also edge-critical for its independence bound. If deletion of
an edge kept α≤11 it would have to join two degree-11 endpoints,
otherwise the new graph would have degree 9. If s=3 it also violates
e≥316. If s=0 its two new degree-10 endpoints are nonadjacent,
where they would have to induce K_{1,1}. For s=1,2, the old balanced
K_{s,s} is connected with a unique bipartition. The new low graph
would have to be K_{s+1,s+1} with both new endpoints in the same
part (they are no longer adjacent), which is incompatible with
the old parts already each having size s.

Consequently for every edge uv there is an independent 10-set
T contained in G−(N(u)∪N(v)): an independent 12-set of G−uv
must contain both endpoints, and the other ten vertices give T.
Conversely, the antineighborhood can have no independent 11-set
because u could be added. For any nonadjacent u,v, the corresponding
joint closed antineighborhood has α≤9, since both can be added.

Let A=N(u)\{v} and B=N(v)\{u}. A, B and T are pairwise disjoint
and each is independent. The graphs on (A,T) and (B,T) are bipartite.
Their independence numbers are at most ten, since the opposite
endpoint can be added to an independent set in either graph. By
Kőnig's theorem, each has a matching saturating its A or B side.
At least |A|+|B|−10 vertices of T occur in both matchings, and
for each the matched vertices produce the pentagon u-a-t-b-v-u.
This gives at least d(u)+d(v)−12 internally disjoint 5-cycles
through every edge uv. In the regular e=319 branch this is 10,
the maximal possible count since there are only ten choices
of the second neighbor of u other than v.

## The e=316 branch and two-anchor shadows

For every nonadjacent pair u,v, the joint closed antineighborhood has
order 56−d(u)−d(v)+c(u,v), where c is their common-neighbor count.
Since it has α≤9, R(3,10)≤41 gives c≤d(u)+d(v)−16.

At s=3 the low set is K_{3,3}. On each low side, every vertex
has 7 high neighbors, and two such high-neighbor sets intersect
in at most one point: these two lows already have three common
low neighbors, and c≤4. Let X and Y be the high vertices with
a low neighbor on the respective sides. They are disjoint, since
opposite lows are adjacent. Both sizes lie in [18,21] by
inclusion–exclusion, and the remaining high set U has 10–16
vertices. The entire opposite low side can be added to an
independent set in X∪U or Y∪U, so both these induced graphs
have α≤8. Their orders are 31–34, for which the exact edge
minima in the published Table 4 are 95,104,118,129.

More generally, a high vertex can touch at most one low side,
so if v has t low neighbors then 0≤t≤s and the 46-vertex
antineighborhood G−N[v] has exactly 198−s+t edges.
The number of high vertices with t=0 is at least
58−2s−2s(10−s), because there are only 2s(10−s) low–high
edges. Thus an e=316 parent entails at least ten vertices whose
46-vertex antineighborhood sits at the published e195 bound.

For a 46-vertex shadow H with exactly 195 edges and α≤10,
R(3,10)≤41 requires minimum degree ≥5, and Δ≤10. If n_d
counts degree-d vertices, its aggregate residual slack is
  sum_d n_d (195−d²−L(45−d)) ≥ 0,
where L(m) is the published lower bound e(3,10,m).
The identity follows by summing e(H−N[v]) and noting each
vertex degree is counted once per incident edge. Enumerating
nonnegative integer counts with sum 46 and weighted sum 390
gives precisely seven necessary profiles on degrees 7–10;
5 and 6 never occur in this relaxation. See CHECK.py for the
literal profile/slack roster. For candidate shadows of 196,
197, or 198 edges, the same relaxation has 534, 2163, or 4148
profiles respectively, with no realizability assertion.

An exact construction perspective for the regular case is:
fix high v and denote its independent 11-neighborhood by P.
Every vertex w in H=G−N[v] has a contact set C(w)=N(w)∩P, of
size 11−d_H(w). For a proposed triangle-free H and proposed
contact sets, triangle-freeness of the assembled graph is
equivalent to disjoint contacts on each H-edge. The 11-bound
on independence, in addition to α(H)≤10 for sets containing v,
is exactly the Hall condition |∪_{w∈Q} C(w)|≥|Q| for every
independent Q⊆H. This holds since the largest independent
extension of Q avoiding v adds all of P outside its contacts.
Each p∈P occurs in exactly ten contacts in the regular case.
This characterizes the remaining search rather than proving
it infeasible.

## Replay

`python3 CHECK.py` checks the integer consequences and enumerates
the exact profile relaxation. The graph arguments are written
above; the published premises and full graph theorem are not
formalized or replayed here. The general R(3,12) interval remains 53–59.

## Conditional leverage of orders 36 and 37

The already-published bounds are e(3,10,36)≥117 and e(3,10,37)≥128;
these are lower bounds, not assumed equalities. Suppose they are
improved by a and b respectively, with a,b nonnegative integers.
For a degree profile in a 46-vertex antineighborhood H with e edges,
the aggregate slack restriction tightens by a·n9+b·n8, because
d=9 induces the order-36 antineighborhood, d=8 order 37.
The standalone ENVELOPE.py, with a different degree-vector
enumerator, finds the following Pareto-minimal sufficient
improvements to exclude each exact shadow edge count:
- 195: (1,0) or (0,1)
- 196: (1,1)
- 197: (2,2)
- 198: (3,3)

These pairs are minimal in the tested integer box 0..3 for this
particular aggregate test, not necessary for a graph-theoretic proof.
No outside-box minimality is asserted.

An n58 candidate with e(G)=319−s has a high v avoiding every low
vertex, by the displayed positive lower counts. For that v the
46-shadow has exactly 198−s edges. Therefore (1,0) or (0,1) rules
out e316, (1,1) rules out e316/317, (2,2) rules out e316–318, and
(3,3) rules out every n58 graph. In particular proving e(3,10,36)≥120
and e(3,10,37)≥131 would imply R(3,12)≤58. No improvement to either
published lower bound has been proved here.
