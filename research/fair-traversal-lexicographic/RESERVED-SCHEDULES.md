# Reserved Euler schedules: odd cuts, correlated visits, and unequal fibers

This is a sufficient-condition theorem for fair Hamiltonian cycles, not a proof of general Fair Traversal. It sharpens [the regular-fiber theorem](REGULAR-FIBERS.md) when the base has small odd cuts without a bridge, and removes some integrality restrictions from unequal blow-ups.

## Reserve an integer spanning support

Let G be a finite connected simple graph with at least two vertices. At v put a simple δ_v-regular fiber H_v of positive size m_v and join adjacent fibers completely. Suppose the product is regular of degree \(D=\delta_v+\sum_{u\sim v}m_u>0\), with total order at least three. Set
\[
 x_{uv}=2m_um_v/D,\qquad L_v=m_v\delta_v/D .
\]
Choose a nonnegative integer edge vector a of connected spanning support with \(a_{uv}\le x_{uv}\). Write \(a(v)=\sum_{u\sim v}a_{uv}\). Require
\[
 (x-a)(\partial S)\ge1\quad\text{whenever }a(\partial S)\text{ is odd}.
\]
For each nonempty fiber edge set, choose an integer \(M_v\ge L_v+1\). Require an equal-edge-marginal matching distribution in H_v of each size
\[
 0\le\ell\le\min\{M_v,\ m_v-\lceil a(v)/2\rceil\}.
\]
For δ_v=0 take singleton paths and omit the matching condition. Under these hypotheses the expanded graph admits a rational fair Hamiltonian-cycle distribution, hence a fair path multiset. In particular the matching condition is immediate for complete fibers whenever the stated upper size is at most \(\lfloor m_v/2\rfloor\).

## The uncapacitated degree rounding fact

For a loopless finite graph, integer demands b_v≥0 and rational x≥0 of degree b_v at v, x is a convex combination of nonnegative integer edge multiplicities meeting b exactly if and only if \(x(\partial U)\ge1\) for each U of odd demand sum. Necessity follows from parity. For sufficiency, replace each vertex by b_v independent clones and distribute x_uv equally over its clone bundle; zero-demand vertices can be removed. Every clone has degree one. In a cut that splits some clone class v, write \(\alpha\) for its selected fraction. The weighted crossing contribution of edges incident to that class is at least \(b_v\min(\alpha,1-\alpha)\ge1\), since each neighbor class is selected at some fraction in [0,1] and each edge weight is uniform within the bundle. In other words every fraction at that neighboring side gives a crossing fraction at least \(\min(\alpha,1-\alpha)\). If a cut splits no classes, its parity and weight are the stated original demand and cut. Thus all odd cuts of the clone graph have weight at least one. Apply [Edmonds's perfect-matching polytope theorem](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf) and project matchings back to the original edges. A rational mixture exists because the target and the convex hull vertices are rational.

## Round the external and internal targets together

Reserve the edges a in every schedule. On the base, require residual degree \(2m_v-a(v)\). Its target external degree is \(2m_v-a(v)-2L_v\). For each v with δ_v>0, add a private triangle \(v,p_v,q_v\), give each of p_v,q_v degree requirement M_v, and give each spoke expectation L_v and the private edge expectation \(M_v-L_v\). All degrees now meet the integer requirements. A cut separating the two private vertices has weight at least one from their common private edge. Otherwise both of each private pair are on the same side, so all their degree contributions are even. A cut of odd demand then has odd \(a(\partial S)\) for its set S of base vertices. The residual base edges already give it weight at least one. This proves rounding by the previous fact.

In an integer sample, the two private spokes have identical multiplicity \(\ell_v\) by the private vertex degrees. Delete the private vertices and restore a. The result is connected and has even degree \(2(m_v-\ell_v)\) at v; hence \(\ell_v\le m_v-\lceil a(v)/2\rceil\) and \(\ell_v\le M_v\). In each nonempty fiber choose a uniform-edge-marginal matching of size \(\ell_v\); use its edges and unmatched singleton vertices as paths and assign and orient them uniformly at the Euler visits, independently conditional on the full schedule. The regularity-based endpoint calculation in [REGULAR-FIBERS.md](REGULAR-FIBERS.md) applies for each actual \(\ell_v\), even if these sizes across fibers are correlated. Each external edge has marginal \(x_{uv}/(m_um_v)=2/D\), and a fiber edge has marginal \(L_v/|E(H_v)|=2/D\). This is precisely fair use. Uniformly deleting one edge per sampled cycle proves the path version.

## Useful specializations

* For independent equal fibers and odd d-regular G with minimum odd cut \(\lambda\), reserve one copy of each base edge. This gives the exact threshold **within the class of schedules retaining each base edge**: \(m\ge\lceil d(1+1/\lambda)/2\rceil\). It interpolates between bridges and the vertex-transitive threshold. In particular an odd-degree bridgeless regular base works for \(m\ge\lceil2d/3\rceil\). Necessity for such reserved schedules follows from the residual odd-cut inequality. This is not a general necessary condition without the reservation.
* For nonempty equal fibers reserve one copy of each base edge. The conditions become \(x=2m^2/(md+\delta)\ge1\), and for odd d also \((x-1)\lambda\ge1\), with matching sizes through \(m-\lceil d/2\rceil\). For example, two copies of \(K_7\), each with a four-edge path and a disjoint matching on its two remaining vertices deleted, joined through the three internal path vertices, form a 5-regular base with a three-edge odd cut. Every cut splitting one of its halves has internal cut size at least four, using the deletion degree bound two. For H=\(K_4\) we have \(x=32/23\); the odd residual cut capacity is at least \(27/23\). Matching sizes zero and one suffice. Thus four vertices per fiber work although the previously available integer-start bound required five.
* For independent unequal fibers the condition on the residual cuts is exact for the prescribed connected reservation a, by the same degree rounding fact without any triangles. If G is bipartite, no odd-cut check is necessary: each fractional residual degree vector with integer margins can be rounded by the bipartite incidence polytope's integrality. A spanning tree in the edges with \(x_{uv}\ge1\) then suffices. The replay includes C₈ with sizes (2,2,3,3,2,2,3,3), common neighbor sum 5 and fractional edge targets, realized at scale one.
* For unequal **nonempty** fibers take C₄, with sizes (4,4,6,6), and use cycle fibers of degree 2. The expanded graph has degree 12. Reserve two copies of each base edge; every cut of a has even weight. Take \(M_v=2\), which is admissible since L_v is 2/3 or 1 and both C₄ and C₆ support equally spread matchings through size two. In edge order around C₄, schedules (4,4,6,4) and (2,4,6,4) in the ratio 1:2 have the required means. Their visit counts are (4,4,5,5) and (3,3,5,5). The heterogeneous example needs neither fiber transitivity in the proof nor edge-by-edge integer targets.

The accompanying exact JavaScript checks 139,773 unoriented cuts in three seam fixtures, 4,096 odd correlated cuts in the d=5 example, and the means and visit degrees of both unequal examples. The general existence argument is analytic. No Lean check or full conjecture claim.
