# Round 25: diameter-4 spectral moment test (r25/spec25.py, spec25b.py, spec25c.py)

## Setting
G is 6-regular with girth 6 and n = 433 (k = 4, |E| = 1299), and every root has a profile in the 508-profile residual.
Lemma 24.1 was stress-tested in r25/lemma24_test.log (Sec. 0). All 508 profiles have |N5| = 0, so G has diameter 4 and is connected.

## 0. Stress test of Lemma 24.1 (r25/lemma24_test.py)
The test checks, for every pair with d(v, x) = 4:
- k_v(x) = m_x(v) and m_v(x) = k_x(v);
- w_v(x) = w_x(v);
- k equals the branch-count definition, and w = Σ_i f_x(i) (at girth >= 6);
- the aggregate type counts are symmetric.

Graphs tested: PG(2,q) for q = 2, 3, 5 (diameter 3, so they have no d = 4 pairs); each of these with 20% of edges removed (28 / 102 / 668 pairs at distance 4); the GQ(2,2) incidence graph (girth 8); random girth-6 graphs (cubic, n = 120 and 300; max degree 6, n = 200 and 433, the last 425-of-433 6-regular); a random 4-regular graph with no girth condition. That is 113,898 distance-4 pairs in total, **with 0 failures.**

The lemma is purely metric and needs no girth hypothesis; girth >= 6 is used only for w = Σ_i f_x(i).

## 1. Proved constraints
- **(S1) Spectral measure.** The spectral measure μ = (1/n) Σ_j δ_{θ_j} of A has a trivial atom of weight 1/n at θ = 6 (G is connected). The rest, ν, has mass (n−1)/n and lies in [−6, 6].
  - Hence the Hankel matrices [M_{i+j}] and [36 M_{i+j} − M_{i+j+2}] are PSD, where M_r = m_r − 6^r/n and m_r = (1/n) tr A^r = π-average of W_r(v).
- **(S2) Closed walks for r <= 7.** These counts are exact from the girth, using a closed walk of odd length <= 7, or of length 6, that is not tree-like must be a cycle through v:
  - W_0 = 1, W_2 = 6, W_4 = 66, W_6 = 876 + 2 c6(v), with c6 = cp2 + 3 cp3;
  - W_1 = W_3 = W_5 = 0, and W_7 = 2 Σ over lateral N3 edges of p(y) p(y'), which lies in [2(e + λ2), 2(e + λ2 + 2e)].
- **(S3) W_8 = Σ_x W_4(v, x)².** The terms are:
  - W_4(v, v) = 66, and W_4 = 0 on N1;
  - W_4(v, z) = 16 + δ_z on N2, where δ_z = Σ_{c child of z} (p(c) − 1);
  - W_4(v, y) = Σ over lateral neighbours y' of y of p(y') on N3;
  - W_4(v, x) = w(x) on N4 (every 4-walk to a distance-4 vertex is a geodesic).
  - These are exact for cp = e = 0, and an interval otherwise.
- **(S4) W_9 and W_10 when cp = e = 0** (the radius-3 ball is a tree, N5 = ∅):
  - W_9 = Σ over ordered N4-internal edges of w(x) w(x').
  - W_10 = 6·146² + Σ_{y ∈ N3} (16 + s_y)² + Σ_{x ∈ N4} t_x², where s_y = Σ over N4-children of y of w and t_x = Σ over N4-neighbours of x of w.
  - Σ s_y = Σ m·w and Σ t_x = Σ (6 − m)·w are exact from the types, which gives a convexity lower bound.
  - These follow by level counting (steps ±1, with flat steps only on N4-internal edges, since N1, N2 and N3 have no internal edges).

## 2. Results
- **Degree 8 (S1–S3), all 508 profiles: FEASIBLE.** The normalised minimum Hankel eigenvalue is at least 0.0129.
  - The m8 threshold is 14322.6 at c6 = 0 and 14356.4 at c6 = 1.
  - Core profiles: m8 = 14346 / 14348.
  - A tree-like m8 (12786) would be infeasible, so the measure is forced to be nearly 4-atomic, at about −4.21, −2.55, 0.42, 3.29. Even so, Σ_j P4(θ_j)² ≈ 10^4 is too loose for an integrality argument.
  - The feasible moment set is convex and moments are linear in π, so **no mixture can be killed at degree 8.**
- **Degree 10 for the core profile (4,4,4)×18, n222 = 6:**
  - m9 = 6558, which is exact because w = k for all its types.
  - The feasible m10 window is [295889.4, 296623.1] (exact rationals, r25/spec25c.py).
  - The profile's convexity lower bound is m10 >= 295344.
  - **NOT killed.** The test only forces the variance budget Σ(s_y − s̄)² + Σ(t_x − t̄)² into about [545, 1279]. That is a new structural constraint, but not a contradiction.
  - A caveat: in a mixture, roots with cp >= 1 change m6 to m9. Section 1 states the exact formulas only for cp = e = 0 roots; for other roots they are intervals.

## 3. Verdict and next step
- **No profile and no mixture is killed by the spectral moment method up to degree 10.**
- The method is weak here because n = 433 is far from the Moore-type regime: |N4| = 246 is large and the trivial atom 6^r/n dominates the high moments.
- More promising, for the core: use the variance budget from (S4) together with the exact N3–N4 / N4–N4 incidence structure. That structure is a bipartite girth-constrained design, and its counting would go into an exact ILP at a core root.
