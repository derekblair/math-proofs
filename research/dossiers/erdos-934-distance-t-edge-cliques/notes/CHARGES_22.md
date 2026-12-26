# Round 22: the X₂/X₃ charging is proved; the Moon–Moser β charge has a factor-2 gap

## Lemma 22.1 (X_r charging). PROVED; needs only girth ≥ 5.
Let X_r(v) = #{(x, u) : u ∈ N(v), x ∈ N₄(v), f_x^{(v)}(u) = r}, and let c_{pr}(u) = #{x ∈ N₃(u) : p₃^{(u)}(x) = r}. Then
Σ_v X_r(v) ≤ (6 − r)·Σ_u c_{pr}(u), for r = 2, 3.

*Proof.*
1. Fix (v, u, x) with f := f_x^{(v)}(u) ≥ 1. Each geodesic v−u−y−z−x gives a path u−y−z−x of length 3, and d(u, x) ≥ d(v, x) − 1 = 3. So x ∈ N₃(u).
2. Conversely, take any parent z ∈ N₂(u) of x, reached by u−y−z. Then y ≠ v, since otherwise z ∈ N(v) and d(v, x) ≤ 2. So v−u−y−z−x is a v-geodesic through u.
3. With no C₄, each z ∈ N₂(u) has a unique path from u. Hence f_x^{(v)}(u) = p₃^{(u)}(x) exactly.
4. The p₃ parents z₁, …, z_r of x lie in r distinct branches y₁, …, y_r of N₁(u): y_a = y_b would put y, z_a, x, z_b on a C₄. None of these y's equals v, by step 2.
5. So for fixed u and x ∈ N₃(u) with p₃^{(u)}(x) = r, at most 6 − r neighbours v of u have (x, u) counted in X_r(v).
6. Summing over u and x gives the claim. ∎

**Consequence.** Σ_v [4α₂c_{p2}(v) + 3α₃c_{p3}(v) − α₂X₂(v) − α₃X₃(v)] ≥ 0.
- Since f ≤ 3, X_ov = X₂ + 2X₃.
- Per x, the number of i with f = 3 is ≥ w − 2k, so X₃ ≥ X₃^min = Σ(w − 2k)⁺.
- For α₃ ≥ 2α₂ this gives α₂X₂ + α₃X₃ ≥ α₂X_ov + (α₃ − 2α₂)X₃^min. So the credit used in R10 and in my r21 Stage 1 is valid.

This makes the thin 1302 kill (−6.35) fully proved.

## R10.4.3 (Moon–Moser β charge): GAP; the stated constant is not justified
R10 claims Σ_v #C₆(H[V₂(v), V₄(v)]) ≤ (N_{≥4}/6)·Σ_w c₆(w) = N_{≥4}·#C₆(G).

Its argument picks "y₁ ∈ C with k = 4" and uses v ∈ N₄(y₁) with w₄^{(y₁)}(v) ≥ 4. But which alternate triple of C is the k = 4 side depends on v. So, for a fixed cycle C, the v's split into those where c₁ is a V₄ vertex and those where c₂ is. That only gives #v ≤ 2N_{≥4}. Equivalently: each v puts exactly 3 vertices of C in V₄, so #v ≤ (1/3)·6·N_{≥4}.

- **Provable version:** Σ_v #C₆(H[V₂(v), V₄(v)]) ≤ (2N_{≥4}/6)·Σ_w c₆(w).
- **What is fine:** the per-pair Moon–Moser triangle bound τ(a_Q, m_Q), via contracting the degree-2 V₄ vertices into a simple graph that has no C₄ (triangle count t ≥ m(4m − n²)/(3n)).
- **Test graphs:** I found no counterexample, and none was needed (r22/c6_parity.py). On a PG(2,5) 6-lift, no root sees a 6-cycle with alternating k = 2/4, so the parity question does not arise there. The gap is in the argument; it is not a refutation of the claim.
- **Impact:** rerunning neon28's verifier with the corrected constant (r22/verify_r10_beta2.py, β = 45) leaves **1150** k = 4 survivors instead of 276. k = 2 and 3 do not use β and are unaffected.

## Using the corrected β charge (my own Stage 2, r22)
- **Stage 1 supply:** β·(2N_{≥4}/6)·c₆, with N_{≥4} = 16 (r22/stage1_beta.py). At β = 15 this gives 5441 Stage-1 survivors, the same count as neon28's verifier with the corrected constant.
- **Stage 2 cost:** −β·Σ_Q τ(a_Q, m_Q(b)), evaluated at every exact multigraph b (r22/g6_stage2c.py and exactdeg.py), with m_Q = min(C(a_Q, 2), max(0, e_Q − b_Q − Δ₄⁺)).
- **Lemma for m_Q:** e_Q ≤ b_Q + #{d_y ≥ 2} + Σ(d_y − 2)⁺. The V₄ vertices with d_y ≥ 2 give distinct pairs (no C₄), i.e. a simple contracted graph. Its triangles correspond to distinct 6-cycles of H[V₂(Q), V₄(Q)], and Moon–Moser gives t ≥ m(4m − a²)/(3a).
