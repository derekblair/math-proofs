# A linear sufficient degree threshold: Δ ≥ 9(k−1)

For every k ≥ 3 and n = 2k−1, the [sharp strong-clique formula](README.md) holds for degree cap Δ ≥ 9(k−1). This improves the first proof's quadratic threshold. It is a paper upper proof, not a proof that this threshold is best or an end-to-end Lean theorem.

Use the matching, heavy primary set P, and 1/2 weighting from the original proof. Put q = |P| and ℓ = n−q. The weighted core has no weight-2k cycle. The case q = n is unchanged. The key for q < n is to count how far the ambient core is from complete.

## Missing edges of an almost maximal core

Assume q ≥ k+1. Form the graph B on P whose edges are the weight-2 pairs. Then B has no simple path on ℓ+2 vertices. To see this, take a longest doubled path on t ≥ ℓ+2 vertices if one exists.

- If t ≥ k, choose its first k vertices. If its closing edge has weight 2, close it. Otherwise use the three insertion cases of the main weighted cycle lemma. A vertex outside the chosen k exists because q ≥ k+1.
- If t < k, both endpoints have weight 1 to every vertex outside the path, by maximality. There are q−t ≥ 2(k−t)+1 outside vertices, which is exactly the inequality t ≥ ℓ+2. The even-path lemma supplies an outside path of weight 2(k−t). The two light joining edges finish a weight-2k cycle.

Both cases contradict the weight-2k exclusion. By [Erdős–Gallai, Theorem (2.6)](https://users.renyi.hu/~p_erdos/1959-10.pdf#page=11), B has at most ℓq/2 edges. Consequently
$$
\binom{n}{2}-e_G(P)
=\binom{n}{2}-\binom{q}{2}+e(B)
\le \frac{\ell(n+2q-1)}2
\le \ell\,\frac{3n-3}2.
$$
If q ≤ k, then ℓ ≥ (n−1)/2 and trivially the left side is at most nℓ. As n ≥ 5, n ≤ (3n−3)/2, so the same inequality holds.

## Sharper counting outside the core

Both endpoints of a nonheavy matched edge have at most n−2 selected outside neighbors each. If either endpoint has at least two, the other has none, since two distinct neighbors would augment. Otherwise the pair supplies at most two selected outside edges in total. As n ≥ 5, each nonheavy pair therefore supplies at most n−2 selected outside edges in total. The heavy partners supply none.

Subtract the forbidden heavy-partner pairs from the selected internal edges avoiding P as before. Then the number of all selected edges avoiding P is at most
$$
\binom{n+\ell}{2}-\binom{n-\ell}{2}+\ell(n-2)=\ell(3n-3).
$$
The selected edges meeting P number at most qΔ−e_G(P), the full ambient incidence count. Adding and applying the deficit bound yields
$$
|H| \le n\Delta-\binom{n}{2}
-\ell\left(\Delta-\frac{9(n-1)}2\right).
$$
Thus Δ ≥ 9(k−1) suffices. The same hairy complete graph attains the bound. If Δ > 9(k−1), every maximum strong clique must be in the q = n branch and therefore has a complete ambient core of n heavy vertices.

A variant avoiding the Erdős–Gallai input gives Δ ≥ 10(k−1). Every induced subgraph of B also lacks a path on ℓ+2 vertices. An endpoint of a longest path in it has degree at most ℓ, so iterated deletion gives e(B) ≤ ℓq. In the displayed deficit calculation this replaces (3n−3)/2 by 2(n−1), and the remainder is unchanged.
