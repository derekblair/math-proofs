# Nonbacktracking trace: explicit half tables saturate; separator alternative

For maximum degree Δ fixed and D=Δ−1, the exact dart trace tr(B^h) of the nonbacktracking transition matrix can be computed by listing length-floor(h/2) and length-ceil(h/2) walks in the dart digraph, sorting by endpoints and taking a transposed weighted dot. The exact bit time is Õ(nD^ceil(h/2)) for h=O(log n); dense-state recurrence from every dart gives Õ(n²). The first is already subquadratic for h<(2−ε) log_D n. The following shows that explicit sparse half tables cease to help just above this regime, even on genuinely non-vertex-transitive high-girth graphs. This is an output-size barrier for that architecture only.

## Dense support just past the threshold

Take connected bipartite degree-Δ LPS graphs (e.g. degree 6), with n vertices, actual girth Θ(log_D n) and all nontrivial adjacency eigenvalues in [−2√D,2√D]. Let C_l(u,v) be the number of length-l nonbacktracking walks between original vertices. C_0=I, C_1=A, C_2=A²−ΔI and C_l=A C_(l−1)−D C_(l−2) for l≥3, by excluding the forbidden reversal. For l≥2 this is the polynomial

    C_l = D^(l/2) U_l(A/(2√D)) − D^((l−2)/2) U_(l−2)(A/(2√D)),

where U is the second-kind Chebyshev polynomial, so its nontrivial eigenvalues are O((l+1)D^(l/2)). On ±Δ the eigenvalues are ± according to parity, with absolute value ΔD^(l−1). The top two eigenspaces therefore contribute a matrix E with entry 2ΔD^(l−1)/n on parity-compatible pairs, and zero otherwise. Frobenius gives ||C_l−E||_F²=O(n(l+1)²D^l). For l≥(1+ε)log_D n with l=O(log n), the number of compatible pairs with fewer than ΔD^(l−1)/n walks is O(n³(l+1)²/D^l)=o(n²).

Delete one arbitrary undirected edge. In the original graph at most 2l D^(l−1) directed l-walks use that edge (anchor its orientation and position, independently extend the nonbacktracking prefix and suffix), counting multiple use as an upper bound. Each wiped-out well-populated pair uses at least ΔD^(l−1)/n such walks, so at most O(nl) pairs are wiped out. The edited graph has both degrees Δ and Δ−1, and hence is not vertex-transitive. Its girth remains Ω(log n). It also remains O(log n) by the elementary Moore exploration bound using its minimum degree Δ−1≥3 for the degree-six family.

Every surviving vertex pair (u,v) yields at least one positive dart-power entry B^(l−1)(e,f) with source u for e and target v for f; different vertex pairs cannot yield the same entry. Since the stable parity block has n²/2 pairs and o(n²) lost or underpopulated, the displayed half-power contains Ω(n²) nonzeros. In particular take even h=2(l−1). Exact reversal of walks gives the same support bound in the reversed partner table. Any method explicitly materializing these endpoint entries pays Ω(n²) writes. This neither bounds algorithms that exploit special structure nor excludes an implicit global trace method. Primary ingredients: [LPS](https://doi.org/10.1007/BF02126799) and [Alon–Benjamini–Lubetzky–Sodin](https://arxiv.org/abs/math/0610550) for the Ramanujan nonbacktracking polynomial/mixing estimate. The edit and support calculation above are explicit; no priority claim.

## Real alternative for separator-partitioned inputs

For a supplied or cheaply found vertex set S such that components of G−S have sizes s_i, there is a deterministic exact solver in

    Õ(n + Σ_i s_i² + |S|^(log₂7))

bit time for h=O(log n). In particular, a supplied partition with maximum piece size n^(1−ε) and |S|≤n^β, β<2/log₂7, is truly subquadratic even when h>(2+ε)log_D n. This is a separator-sensitive application of standard Schur/combinatorial tools, not an improvement over best specialized nested dissection. It is not a general adjacency-only claim unless the separator can be found within budget.

Delete boundary darts J, defined as all oriented edges touching S (at most 2Δ|S|). The complementary set I induces a disjoint union of piece dart digraphs. Slice B by I,J. In truncated series over rationals modulo t^(h+1), Schur complement gives

    det(I−tB) = det(I−tB_II) det(I−T),
    T = t B_JJ + t² B_JI (I−tB_II)^−1 B_IJ.

Every matrix invertible in the formula has constant coefficient identity; thus no division by an unknown pivot. From each piece compute internal dart trace moments and every outward transfer by sparse dart recurrence for O(h) steps. There are O(s_i) internal darts and at most O(s_i) entry/exit incidence arcs from J (degree fixed), so each piece spends O(h s_i²), plus O(n) setup. Assemble the series T. For either determinant, logarithmic differentiation gives coefficient −h[t^h] log det(I−tB) = tr(B^h). For the second term use −log det(I−T)=Σ_{k=1}^h tr(T^k)/k in the truncated series ring: the matrix formal identity follows by inserting a scalar auxiliary z, differentiating det(I−zT) with respect to z (Jacobi formula and the geometric expansion of the inverse), integrating coefficientwise, and setting z=1. This needs polynomial h many coefficient products, each computed by exact square Strassen on |J| by |J| matrices. Path counts and transient series coefficients have polylog bit lengths: each true coefficient counts bounded-degree walks; there are at most h products, and Strassen intermediate signs are sums/differences with only O(log |J|) per-product extra bits. Integers for reciprocals k may be cleared by lcm(1,…,h), also polylog bits. Since Õ includes h powers, the stated bound follows. The primary underlying separator precedent is [Lipton–Rose–Tarjan generalized nested dissection](https://doi.org/10.1137/0716027); do not construe the simple one-level estimate as a planar speed record.
