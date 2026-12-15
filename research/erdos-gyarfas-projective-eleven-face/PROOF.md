# Projective polyhedral cubic maps with facial lengths through eleven

**Theorem.** Every finite connected simple cubic graph polyhedrally cellularly embedded in the real projective plane, with facial lengths between five and eleven, has a simple cycle of length 4, 8, 16 or 32. There is no ordinary-girth, cyclic-connectivity or width assumption. If 8-, 16- and 32-cycles are absent, the graph has at most 44 vertices. This is a bounded-face theorem, not the full projective-plane Erdős–Gyárfás question.

Suppose there is no C8, C16 or C32; in particular facial length eight cannot occur. Work in the embedded simple simplicial dual, whose vertex degrees are in K={5,6,7,9,10,11}. Call a dual vertex dirty if it lies in a nonfacial triangle and clean otherwise. By the [max-eleven innermost theorem](../erdos-gyarfas-innermost-triangle-eleven-face/PROOF.md), every nonfacial dual triangle is essential, and at least one exists because the surface has positive Euler characteristic. Thus there are at least three dirty vertices.

## Complete local and global necessities

For a clean dual vertex, the true embedded wheel yields a simple primal cycle for the center with each subset of mates and for any nonempty proper cyclic arc of mates alone. The [two exact wheel checkers](../erdos-gyarfas-innermost-triangle-eleven-face/PROOF.md) and the supplemental independent literal enumerator `independent-wheel.cpp` identify every surviving neighbor multiset from the raw wheel words. The file `WHEELS.log` includes all of those multisets, grouped by center degree, with literal word counts. We only require that every actual clean neighborhood has one of these multisets. We impose no sufficiency or independence claim for combinations of them.

Write D_k for the number of dirty vertices of degree k, D their sum, and a≥b for the degrees of two distinct dirty vertices having the two greatest degrees. For an essential dual triangle Q, every dirty vertex lies in the closed neighborhood of Q because essential curves in the projective plane intersect. The [six-slot bound](../erdos-gyarfas-projective-essential-triangles/PROOF.md), which depends on simplicial incidence and the cone contradiction but not on numerical degrees, bounds this neighborhood by Σ_{v∈Q} degree(v)−9. Every dirty k-vertex lies in some Q and hence

    D ≤ k+a+b−9,   D ≤ 24.

The same Q includes its two dirty triangle neighbors and covers all D dirty vertices. Every clean neighbor of that dirty k-vertex is also in the closed neighborhood of Q, and is disjoint from its D dirty vertices. Thus the number of clean neighbors at a dirty k-vertex is at most

    c_k = min(k−2, k+a+b−9−D).

The latter bound is nonnegative if that degree class is present; for an absent class use zero capacity. The exact case order enumerates a,b from K with a≥b and D=3,…,24. If a=b there are at least two vertices of that degree and none higher. If a>b there is exactly one of degree a, at least one of degree b, none of intermediate degree and none greater than a. A class with D>k+a+b−9 is absent. Immediate contradictory lower/upper bounds are skipped, and no other cases are skipped.

For each threshold t∈{9,10,11}, let `low` be the greatest degree in K below t and call degrees at least t high. In a triangle through a dirty vertex of degree k below t, the other two vertices cannot both be low if D>k+2·low−9. They must both be high if D>k+11+low−9. This gives an integer lower bound 0,1,2 on the number of high dirty neighbors, counted separately at each low dirty endpoint. Their sum cannot exceed Σ_{k≥t} k D_k, the complete degree budget at high dirty endpoints. The three threshold inequalities are used separately, not combined as if the high-incidence sets were disjoint.

## The finite linear certificate

For each clean center degree and allowed multiset profile introduce a nonnegative count x_i. Their weighted mate totals give, for each pair of degrees k,l, the number S_{kl} of mate incidences from clean degree-k vertices to degree-l vertices. Write y_{kl}=y_{lk} for the clean-to-clean subset of those directed incidences; for k=l this is twice the number of underlying degree-k clean-to-clean edges. The model keeps y≥0 and y_{kl}≤S_{kl}, with both directions imposed. The number of incidences on clean k-vertices to dirty l-vertices is therefore S_{kl}−y_{kl}, and the capacity at dirty l is

    Σ_k (S_{kl}−y_{kl}) ≤ c_l D_l.

An actual map provides such nonnegative integer variables. The relaxation lets them be rational or real and ignores parity, which can only enlarge it. The equality Σ degrees-charge=6 is Euler's formula for a triangular map with χ=1:

    Σ_i (6−center(i)) x_i + Σ_k (6−k) D_k = 6.

A second equality fixes Σ_k D_k=D in that case. The objective is the number F of primal faces, which is Σ_i x_i+Σ_k D_k. Cubicity and Euler give n=2F−2.

For each of the 251 explicitly remaining (a,b,D) triples, the archived rational certificate supplies nonnegative multipliers on inequalities and arbitrary rational multipliers on equalities. The summed coefficient of every nonnegative variable is at least its coefficient in F. The summed right-hand side is at most 116/5. Therefore every actual map in the case satisfies F≤116/5; since F is an integer, F≤23 and n≤44. This argument also certifies the bound in cases that happen to be infeasible, without asserting that they are. The verifier reconstructs all integer rows, checks the exact rational multipliers, checks every variable coefficient and checks coverage of every triple and shard. No floating-point optimizer is trusted for the proof. The optional generator and sharder are supplied for provenance. Ordinary Lean checks the inequality aggregation and integer order rounding, not the entire certificate table or topology.

Finally [Theorem 5.1(3) of Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) gives a power-of-two length for every cubic graph through order 48. In the n≤44 residual, only lengths 4, 8, 16 and 32 fit. The latter three were excluded, so C4 occurs. That cited SAT computation was not independently rerun or formalized here. This extends the [max-ten projective result](../erdos-gyarfas-projective-ten-face/PROOF.md), under a bounded facial-size assumption different from [Culus's unrestricted-face large-width result](https://arxiv.org/abs/2610.26403). No priority or general conjecture claim.

Run `sh replay.sh` with C++20, Python and ordinary Lean 4.27. Exact verification requires no SciPy.
