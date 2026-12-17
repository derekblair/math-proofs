# Sharp general threshold from degree 7(k−1)

Let k ≥ 3 and n = 2k−1. The exact strong-clique maximum in a C₂ₖ-free graph of maximum degree at most Δ is nΔ−binom(n,2) for all Δ ≥ 7(k−1). With an elementary longest-path deletion bound instead of Erdős–Gallai, Δ ≥ 8(k−1) suffices. These are paper improvements to the [9(k−1) proof](https://github.com/derekblair/math-proofs/blob/81592531a473f43c1be38d4dcc84288f3bc5bed9/research/dossiers/even-cycle-strong-clique/sharp-all-large-degree/LINEAR-THRESHOLD.md). They do not change the weighted construction, matching cap or attaining construction.

# Derivation

## Count contacts and outside edges together

Use the same maximum matching M of the selected edges H, with m ≤ n. The q heavy roots P each have at least n−1 selected outside neighbors. Let Y be their q matched partners. Put ℓ = n−q. There are t = m−q ≤ ℓ nonheavy pairs. As before, no selected edge lies within Y, runs from Y to outside M, or joins two outside vertices.

Fix a nonheavy pair uv. If a selected outside edge uw exists, v has no selected neighbor in Y. Otherwise let y be such a neighbor, and x its heavy root. Choose a selected outside neighbor z of x distinct from w. The three disjoint selected edges uw, vy, xz replace the two matched edges uv, xy. This contradicts the maximal size of M. The same reasoning applies with u and v interchanged.

If uv has no selected outside edge, it contributes at most 2q selected contacts to Y and outside M together. If it has at least one, it contributes at most q such contacts to Y. Its total selected outside incidence is at most n−2, as in the 9(k−1) proof. If one endpoint has two outside neighbors the other has none, since distinct outside endpoints augment. The only other case is at most one outside neighbor per endpoint, adding to at most two. Thus the combined contribution of each pair is at most 2q + max(0,n−2−q). Counting all edges among the 2t nonheavy endpoints separately gives

    |H avoiding P| ≤ binom(2t,2) + t[2q + max(0,n−2−q)]
                  ≤ ℓ[2n−1 + max(0,ℓ−2)].

The final inequality uses t ≤ ℓ and q+ℓ=n. This replaces the earlier bound ℓ(3n−3).

## The single nonheavy-pair case saves one edge

For ℓ=1, q=n−1=2k−2 ≥ 4. The doubled-edge graph on P has no path on ℓ+2=3 vertices by the previous weighted path and cycle argument. Therefore G[P] is complete with a matching removed. The bound above is 2n−1. Equality would force t=1, both nonheavy endpoints to have all q selected contacts to Y, and zero selected outside edges there. The outside case contributes at most q+n−2=2q−1 and cannot give equality.

Choose any q−1 heavy primaries and a spanning path in their ambient graph. Such a path exists because a complete graph on at least three vertices with a matching removed has a spanning path. An elementary proof starts with a longest path on at least three vertices. If a vertex w remains outside, one of the two different path endpoints is adjacent to w, since w has at most one nonneighbor. This extends the path, a contradiction. Denote the path endpoints by x₁,x₂ and the corresponding partners by y₁,y₂. With u one of the nonheavy endpoints, add the path x₂,y₂,u,y₁,x₁ to the heavy path from x₁ to x₂. This gives a simple cycle on (q−1)+3=q+2=2k vertices. Hence equality is impossible and the avoidance bound for ℓ=1 is 2n−2.

## Degree calculation

The count meeting P is at most qΔ−e_G(P). Subtracting this from the desired bound leaves the two upper contributions from the avoidance count and the deficit binom(n,2)−e_G(P). Divide their sum by ℓ. If q≥k+1, the previous Erdős–Gallai step gives deficit per ℓ at most (n+2q−1)/2 = (3n−1−2ℓ)/2. For ℓ≥2 the two upper contributions per ℓ then sum to

    2n−1 + (ℓ−2) + (3n−1−2ℓ)/2 = 7(n−1)/2.

For ℓ=1 the saving just proved gives the same upper bound, since 2n−2 + (3n−3)/2 = 7(n−1)/2.

If q≤k, then (n−1)/2 ≤ ℓ ≤ n and ℓ≥2. Use the elementary deficit bound binom(n,2), with no density theorem. The per-ℓ sum is at most

    2n−3 + ℓ + n(n−1)/(2ℓ) ≤ 7(n−1)/2.

The last inequality is equivalent to (ℓ−n)(2ℓ−n+1) ≤ 0. These estimates prove 7(k−1), since n=2k−1. The all-heavy case ℓ=0 and optimal example are unchanged.

For the elementary variant in the q≥k+1 window, the doubled-edge graph is ℓ-degenerate by deleting an endpoint of a longest path in each remaining induced graph. There are at most ℓq doubled edges. This gives a deficit per ℓ of (n+3q−1)/2. When ℓ≥2 the resulting sum is 4n−(ℓ+7)/2 ≤ 4(n−1). For ℓ=1 it is 4n−4 after the same one-edge saving. The q≤k window already satisfies the lower threshold.

Both arguments prove that above the respective strict cutoff every attaining example has q=n and the same complete ambient heavy core as in the prior proof. The proof uses the local five-edge matching augmentation already formalized in [MatchingAugment.lean](https://github.com/derekblair/math-proofs/blob/81592531a473f43c1be38d4dcc84288f3bc5bed9/research/dossiers/even-cycle-strong-clique/sharp-all-large-degree/MatchingAugment.lean). The coupled contact count and full 8(k−1) upper assembly now replay in Lean with the published matching cap as an explicit premise. At one missing root, Lean uses the simpler degree-one complement and handshaking bound instead of the separate paper cycle. The 7(k−1) cutoff remains a paper proof. The [exact controls](coupled-cutoff-check.js) cover 249,996 k/q settings through k=500 and 167,472 contact patterns for the one-pair cycle in cores through order 14.
