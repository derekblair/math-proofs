# R11 (start, round 20): stability toward the regular case, Δ = 6, t = 4, |E(H)| ∈ [1297, 1306]

Status: these are first local consequences only. **No reduction to the regular case is proved yet.**

Setup. Let δ := 1311 − |E(H)| ≤ 14. Take any root v with deg_H(v) = deg_G(v) = 6. The deficit identity (ID, Lemma R8.2a) is exact, and I verified it independently in r17/id_check.py. Every term on its right-hand side is nonnegative (R8.2), so each term is at most δ ≤ 14. Reading off the coefficients gives the following.

**Lemma 20.1 (local regularity at full roots).** PROVED from (ID) plus R8.2 nonnegativity.

- N₁(v): coefficient 87/2 on Σ d_G and 43 on lateral edges, both > 14. So every neighbour of v has G-degree 6, and N₁(v) is independent.
- N₂(v): each unit of G-degree deficit costs (15/2)·w + 1 ≥ 17/2. So Σ_{N₂} d_G ≤ 1, i.e. at most one vertex of N₂ has degree 5.
  - In that case the remaining budget is ≤ 14 − 8.5 = 5.5. Since 5·C(2) ≤ 5.5, at most one N₂ vertex has w = 2.
- Non-H edges: D_non^{(γ)} charges 1 per non-H edge N₁→N₂, 1/2 per non-H edge inside N₂, and so on. This cost is small, so H ⊊ G is **not** excluded locally. This is where R11 actually has to work.

Next step (not done):
- Charge the non-H edges and the degree-5 vertices globally. Each defect is seen from at most a bounded number of full roots.
- Combine the y_k(6 − deg_H) far terms with the count of full roots: n₆ ≥ n − (number of deficient vertices).
- Goal: show that ≥ (1 − o(1)) of the roots are "regular-like", then rerun the profile machinery with a bounded defect budget.
