# DELTA6_17: t = 4, Δ = 6 (round 17, my own work)

The target is |E| ≤ 1296 = 6⁴. R6.1 gives 1311.

## 1. Reduction to j = 6 (PROVED)
Use the R6.2 certificates, which depend only on j, inside `e934_root_bound` (Lean-verified for general Δ and t) at Δ = 6, t = 4. The bound is |E| ≤ j + 930 + 125jα_j, giving 931, 1057, 1083, 1184 and 15905/13 ≈ 1223.5 for j = 1..5. So |E| > 1296 forces j = Δ(H) = 6.

At j = 6, single-root certificates cannot beat 1311. The pair (k, m) = (3, 3) forces y₃ ≥ ½ (from y₃ + y₃ ≥ 1), and then 3y₃ ≤ 3α forces α ≥ ½. Any improvement must therefore come from more than one root.

## 2. The equality case is impossible: |E| ≤ 1310 (PROVED by hand; equality analysis of R6.1)
Suppose |E| = 1311 and take a root v with j = 6. Every inequality in R6.1 (with α = ½, γ = 1) must then be tight. Working through them:

1. **The near part.**
   - The cover is disjoint, so H has no edges inside N₁, N₂ or N₃.
   - Each x ∈ N_r (r ≤ 3) has G-degree 6, exactly one neighbour in N_{r−1}, and Σ P_r = 6·5^{r−1}. So B₃(v) is a full tree.
   - Every G-edge leaving N₀, N₁ or N₂ outward is an H-edge. Since j = 6, all of N₃ is rising and has Q₂ = 1, so there are no collisions.
2. **Weights on far vertices.** The far weights are y = (0, 1/10, 1/4, 1/2, 3/4, 9/10, 1).
   - The per-vertex bound y_k(6 − m) ≤ k/2 + (k − m)⁺ is tight only for k ≤ 3 with m = k. For k = 4, 5, 6 the slack is (2k − 6)²/(2k) > 0.
   - Slack in q ≤ 6 − m appears whenever y_k > 0.
   - The edge condition y_a + y_b ≥ 1 is tight only when a + b = 6.
   - Hence every far H-edge joins two vertices with s = m = 3 and q = 3.
   - Tightness of Σs ≤ ΣQ = W₄ = 750 gives s = Q = w = 3.
   - So there are no non-H edges from N₃ to A₄, every z ∈ N₃ sends exactly 5 H-edges to A₄, and vertices with s = 0 carry no H-edges.
3. **Consequence.**
   - H is 6-regular, with V(H) = B₃(v) ∪ A₄ and |A₄| = 750/3 = 250, so n = 437.
   - H-distances equal G-distances up to 4.
   - Each x ∈ A₄ has 3 neighbours in N₃, lying in 3 distinct branches, and 3 neighbours in A₄.
4. **Every vertex is a root.** H is 6-regular and |E| = 1311, so every vertex is a root with j = 6 and the same structure holds from each. H is therefore distance-regular with intersection array {6,5,5,5; 1,1,1,3}, girth ≥ 8 and n = 437.
5. **Contradiction.** There are two independent ways to see it:
   - **Counting 8-cycles.** Girth 8 makes every 8-cycle isometric. Each vertex at distance 4 is joined to v by 3 branch-disjoint geodesics. So each vertex lies on 250·C(3,2) = 750 eight-cycles, and the total number of 8-cycles is 437·750/8 = 163875/4, which is not an integer.
   - **Eigenvalue multiplicities.** The non-trivial eigenvalues of the intersection matrix are the roots of x⁴ + 3x³ − 13x² − 30x + 15. Their multiplicities are ≈ 29.40, 127.98, 166.29 and 112.33, none of them integers (scripts/lat2t/r17/drg_6_5_5_5_1_1_1_3.log).

**So |E| ≤ 1310 at (t, Δ) = (4, 6).** This beats R6.1 by one edge, and Δ = 6 is still **OPEN** (1310 > 1296).

> **Update (round 17, LOG 17.9):** this is superseded by |E| ≤ 1306 (notes/neon26/R8.md Thm R8.3, independently reviewed). For 6-regular graphs of girth ≥ 8 the bound is ≤ 1296 (Thm R8.4, computer-verified). The general Δ = 6 case is still OPEN.

## 3. What is needed for 1296 (status: OPEN)
- Getting to 1296 needs a *stability* version of §2. If the total slack of R6.1 is ≤ 14 at every root of H-degree 6, the graph must be close to the impossible distance-regular graph above, and one would have to rule that out robustly.
- Divisibility and integrality are not robust, so neither contradiction in §2 survives approximation. A stability proof needs a quantitative obstruction, for example an 8-cycle or 9-cycle double count with error O(slack) that is still inconsistent. I have not found one.
- I also checked whether averaging R6.1 over roots helps. It does not: the vertex-root and edge-ball double counts are consistent with the hypothetical structure, so averaging alone gives nothing.
