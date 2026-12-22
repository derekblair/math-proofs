# The two remaining u=1 edge gaps: high-vertex and clean-star structure

Let k be odd, N=k(k−1)−1, G a simple C4-free graph, and Δ=kN−2e(G). The established unrestricted bound and the even-field deletion family in [draft #276](https://github.com/derekblair/math-proofs/pull/276) leave two potential edge improvements over the deletion, Δ=3k−8 and Δ=3k−6 for large k. In this note assume Δ=3k−j, j∈{6,8}. Neither case is shown impossible here, including the all-low/typical case. In both cases, for sufficiently large k:
- The only degrees exceeding k are k+1; at most 3 such vertices when j=8, at most 7 when j=6.
- Each pair of degree-(k+1) vertices shares exactly one common vertex w, and deg(w)≤k−j.
- Define clean = degree k and exactly one other vertex with no common neighbor. Almost all vertices are clean. All but O(1) clean vertices have their unique missing-common-neighbor partner outside the clean set; each such pair is also an actual graph edge.
- There are k+O(1) low-degree vertices p with two or more clean children having p as partner. Their disjoint clean-child clusters cover all but O(k) vertices; sum over them of k−cluster size is O(k). Each cluster is independent and every pair of clusters meets in a matching of graph edges. Each large anchor is adjacent among clean vertices to exactly its own children. These are necessary conditions, not a polarity completion or a Ramsey upper bound.

Prior scope: [Firke–Kosek–Nash–Williford, Lemmas 5–6](https://arxiv.org/html/1201.4912) use a two-neighborhood cut at the different order q²+q, with a stronger degree conclusion under their own edge hypothesis; we explicitly credit that cut technique. The integral residual here is at order q²+q−1 and the stated gaps. [Sun](https://hexagonmath.org/pdf/2611.00176v1) treats stability at q²+q for even q, not after an extra deleted vertex with Θ(q) lost edges. [Ma–Yang arXiv:2107.11601v3 Eq. (13)](https://arxiv.org/pdf/2107.11601#page=8) assumes r/q=O(epsilon) and r=Ω(1/epsilon) to get coefficient 1−epsilon on rq; it is not a fixed r=2 argument with epsilon tending to zero or a two-edge-gap exclusion. No worldwide novelty claim for the method.

## 1. Exact upper-tail loss budget
Write z_v=k−deg(v), let L,W,H be the positive/zero/negative z classes, P=sum_H(-z), Q=sum_L z, U=W∪H, J=Q−|L|, and r_v the degree in the zero-common-neighbor pair graph D (not complement adjacency). From #276,
    r_v=(k−1)z_v+(Az)_v−2,
    Q−P=Δ,
and P is bounded by a constant P₀ independent of k in this near-equality window (apply its exact fixed-offset near-equality proof with u=1 and C=0). The minimum-degree hypothesis is not used. As k is odd, every degree-k vertex has r_v≥1 by the neighborhood matching. Define
    S=sum_W(r_v−1)+sum_H r_v,
    V₁=sum_L z_v(z_v−1), V₂=sum_L z_v deg_L(v), V₃=sum_H (-z_v)deg_U(v).
All terms are nonnegative. Summing the row law over U, and then summing (Az) by columns, gives the exact equality
    S+V₁+V₂+V₃+3J=(9−j)k+3−2j+3P+|H|.
Because z(z−1)≥2(z−1) at positive integer z, it follows that
    5J+V₂+V₃+S≤(9−j)k+3−2j+3P+|H|.                          (1)

At a high vertex z=−h, weighted low neighbors must have sum ≥(k−1)h+2. This sum is at most deg_L(v)+J≤k+h+J, so (k−2)h≤k+J−2. If h≥2, then J≥k−2, contradicting (1) for large k. Thus all highs have h=1, and P=|H|; each has at least k+1−J distinct low neighbors. Any two highs have at most one common neighbor, so the union of low neighborhoods of any l highs contains at least l(k+1−J)−binom(l,2) vertices. It must fit into |L|=3k−j+|H|−J. Taking l=4 at j=8 and using J≤(k−13+4|H|)/5 gives 2k≤17|H|−69, impossible for large k. Taking l=8 at j=6 and using J≤(3k−9+4|H|)/5 gives 4k≤33|H|+7, again impossible for large k. The explicit sufficient range k≥10P₀+30, and the old near-equality threshold, is enough for these deductions. In particular (1) tightens to
    5J+V₂+V₃+S≤k−1 (j=8), or ≤3k+19 (j=6).

## 2. Exact pair cut for above-k vertices
Fix distinct x,y of degree k+1 and C=N_G(x)∪N_G(y). Let m=N−2, and for v≠x,y put a_v=|N_G(v)∩C|, b_v=deg(v)−a_v. Always a_v≤2 because v has at most one common neighbor with each of x,y. If they have a common neighbor w, then a_v≤2−1_(v~w), since a neighbor w in both sets accounts for both allowances. Note w is distinct from x,y. This bound holds even if x,y are adjacent and themselves belong to C. No endpoints outside C can form a wedge centered at x or y. Therefore
    sum_(v≠x,y) b_v(b_v−1)≤(N−|C|)(N−|C|−1).                  (2)
Counting degrees, sum b_v≥(k−2)m−Δ−2, improved by deg(w)−2 if w exists. For integral b we have the exact tangent
    b(b−1)=(k−2)(k−3)+2(k−3)(b−(k−2))
              +(b−(k−2))(b−(k−3)),
whose last term is nonnegative. If no common neighbor, |C|=2(k+1) and substituting the lower bound into the first two terms in (2) exceeds its right side by (2j+2)k−6j−18, positive for k≥7. Thus w exists and is unique. Put g=k−deg(w); now |C|=2k+1 and the analogous difference is 2(k−3)(j−1−g)−6. If g≤j−2 this is positive. In the boundary g=j−1 the tangent slack available is exactly six. Any strict improvement of the integer lower bound on sum b_v costs at least 2(k−3)>6, so equality holds in each a_v bound. In particular a_w=2 since there is no loop at w. Thus b_w=k−j−1 and its own residual is (j−1)(j−2)>6, contradiction. We get g≥j as claimed. The proof did not require x,y to be nonadjacent or their shared w to be a common partner of clean vertices.

## 3. Clean partners are an almost-spanning star partition
A clean vertex i lies in W and has r_i=1. The unique D-neighbor p(i) is an actual G-neighbor; an odd neighborhood necessarily has at least one unmatched vertex, and each unmatched neighbor lacks a common neighbor with i. With A adjacency and d_i degree, the exact matrix identity A²=J+diag(d_i−1)−D yields
    (AD−DA)_(v,w)=(d_v−d_w)(1−A_(v,w)).
For two clean vertices x,y, both of degree k, this gives A_(x,p(y))=A_(p(x),y).

If x,x' are mutual clean partners, every other clean y with partner z has {x,x',y,z} all distinct. From commutation A_(x',z)=A_(x,y); if positive then y−x−x'−z−y is a C4, since both partner edges are actual. Likewise x' has no edge to any other clean vertex. Thus each mutual-clean vertex has k−1 unclean neighbors, and no pair of unclean neighbors can occur for two different roots. There are only O(k) unclean vertices from |L|≤Q=O(k), |H| bounded, and |W\clean|≤sum_W(r−1)≤S=O(k). Hence there are at most binom(|unclean|,2)/binom(k−1,2)=O(1) mutual-clean vertices (not merely an o(k²) count).

Now consider any two nonmutual clean vertices x,y with distinct partners p,q both unclean. If A_(x,q)=A_(p,y) is positive, x−p−y−q−x is a C4. Therefore every such clean vertex has exactly one neighbor in the set of unclean partners of clean vertices. Each set C_p={x clean:p(x)=p} with p unclean is independent (else an actual edge x−y would give y as common neighbor of x,p). Every vertex other than p has at most one neighbor in C_p, because any two children already share p. This implies matchings between distinct clusters.

Let P* consist of those p in L with at least two clean children. The unclean vertex set, mutual-clean roots, and singleton clusters with low partners consume O(k) vertices. Those clean children whose partners are in H or in unclean W total at most sum_H r + sum_(W unclean) r≤S+|W unclean|=O(k). Thus X=union_(p∈P*) C_p has size N−O(k). For any clean y outside C_p, put q=p(y). Its q is distinct from p and from all children of p (if a clean child were the other endpoint of y's D-edge, its unique partner would be y rather than the unclean p). By the commutator on x,y for every x∈C_p, if p−y were an edge then all such x would also neighbor q. Comparing two x gives common neighbors p and q, impossible. So all edges from p to clean vertices are precisely its child edges.

Finally there are only O(k) actual graph edges from L to the unclean set. The L–L contribution is ≤V₂/2. The L–H contribution is at most sum_H deg=O(k). For unclean vertices v in W, sum of positive low-neighbor weights is at most
    sum_(v∈W unclean) (Az)_v + sum_H (-z_v)deg(v)
     ≤ 3|W unclean| + sum_W(r_v−1) + O(k)=O(k).
Every edge from L has positive weight at least one, so this also bounds L–(unclean W). Hence
    sum_(p∈P*) (k−|C_p|)
       = sum_(p∈P*) z_p + sum_(p∈P*) deg_unclean(p)
       = O(k),
using Q=O(k) and allowing a factor two on internal low edges. Since the cluster sizes sum to |X|=N−O(k), dividing this identity by k gives |P*|=k+O(1). These constraints are also meaningful when H is empty. No absence conclusion has been obtained for that case or any other.

The two edge gaps for even q remain open here. The above organizes the principal vertex set as an almost full system of pairwise matched child clusters, but does not supply the exact cover or incidence completion needed to invoke a linear-space embedding theorem.
