# 6-regular H = G of girth 6, Δ = 6, t = 4: independent verification (round 21, my own work)

This note covers δ = 1311 − |E| ∈ {6, 9}, i.e. |E| = 1305 and 1302. Every step below was re-derived by me and implemented in my own code (scripts/lat2t/r21, r20). No code is shared with neon28's verify_r10.py; that script was used only for cross-comparison.

## Profiles (r21/g6_enum.py)
Fix a root v. By R8.2 (δ ≤ 14):
- G has girth ≥ 6, N₂(v) is independent, and w₂ ≡ 1.
- The N₃ data are c_{p2}, c_{p3}, e and λ₂, with L₃ = (9/2)c_{p2} + (45/4)c_{p3} + 2e + (9/8)λ₂.

N₄ types (k, m, w, mode):
- f_x(i) ≤ p₃^{(u_i)}(x) ≤ f_max (2 if δ ≤ 9, else 3).
- X_ov ≤ 6C_max.
- The mode counts are forced: 4 − λ₂ vertices of mode 1 when c_{p2} = 1; 8, or 6 + 1, when c_{p2} = 2; 3 of mode 3 when c_{p3} = 1.

Counting and edges:
- |N₄| = 250 − k + C₃ and Σm = 750 − 6C₃ − 2e. There are no vertices at distance ≥ 5.
- N₄ edges need k + k′ ≥ 6, by the clique condition, and cost y_k + y_k′ − 1.
- The identity is Σ c(k, m, w) + Σ edge costs = δ − L₃, with c = w/2 + (5/8)(w − m) − y_k(6 − m).

Result: **1090 profiles at k = 2 and 15225 at k = 3.** As sets they are identical to neon28's (r21/cmp_agy.py).

## Stage 1 (r21/g6_stage1.py)
**Row identity.** a_v(i, j) − 50 = M_ij + ε_ij. I checked it independently on a lift of PG(2,5) (r19/rowid6.py, 750/750 checks).

**Main term.** Σ_v ‖P₀ sym M(v)‖² ≤ Σ_u U(u), with U = min(P_max·P_sum + Q_max·Q_sum, Popoviciu).
- The per-type P and Q values come from every f-vector and every offset d = par − f allowed by the mode.
- Popoviciu spread ≤ ⌊(T + R)/3⌋ + (C₃ + e) + Σ_bad spread(g − f) + Σ_good max g + n₁₁₁.
- This uses the exact branch count Σ_x f_x(i) = 125 − loss_i, with 0 ≤ loss_i ≤ C₃ + e.
- It also uses the K_r class count: 3(|U_r| − |W_r|) is bounded by the T + R excess.

**Good part.** ‖E_good‖² ≥ LB₀ − 24·#C₆(K-classes), where LB₀ = 8(15N/2 − N²/40 − 13T/2). For a C₄-free bipartite graph, 3#C₆ ≥ P₃ + |E| − |U||W|; multiplying by 4 gives the 12-per-C₆ loss in each class, hence 24 in ‖E_good‖².

**Bad part.** ‖E_bad‖ ≤ √(6/5)·#(0-1 vertices on 2 or 4 branches) + Σ (max ‖P₀ off(ffᵀ)‖ for the other types).

**Correction term.** ‖ε‖_F ≤ Π₁ + ε₂ + ε₃ + ε_ex:
- Π₁ is the maximum, by brute force over lateral forests, of Σ_{2-paths} p(b)p(z).
- ε₂: 2√(2pp′) per lateral edge.
- ε₃: √2·|2 − λ₂|, or 4√2, or √6.
- ε_ex: (C₃ + e + λ₂)·√(qC_max² + r²).

**Global charges.**
- K₆ = 50 − k + P_max^{c₆≥1} + 2C_max + max over x₁ of [C₃ + (2c_{p2} + 4c_{p3} + 2e) + ε⁺]. My loss term is slightly smaller than agy's (no λ₂), and it gives the same K₆.
- The X₂ charge, Σ_v X₂ ≤ 4Σ c_{p2}, was checked empirically in r20/charges_check.py and holds with equality there.
- The step g(LB₀ − t) ≥ g(LB₀) − t holds because 0 ≤ g′ ≤ 1.

**Result.**
- k = 2: K₆ = 60, 0 survivors, worst kill −771.00.
- k = 3: K₆ = 74, 8 survivors, worst kill −6.35.
- Both are identical to R10's numbers.

## Stage 2 at k = 3 (r20/g6_balance.py, g6_k3_stage2*.py)
All 8 survivors have c_p = e = 0. Exact per-branch balance plus the no-C₄ bound b_Q ≥ max(⌈e_Q/2⌉, e_Q − C(a_Q, 2)) shows that **none of them is feasible.**

## Conclusion
**A 6-regular H = G of girth 6 that is a 4-clique in L(H)⁴ cannot have |E| ∈ {1305, 1302}.** This is now independently verified, computer-assisted.

Together with round 19 (girth ≥ 7 ⇒ |E| ≤ 1296), every 6-regular H = G has |E| ∉ {1302, …, 1306}: |E| ≡ 0 mod 3, and girth ≥ 6 is forced by R8.2.

**1299 is still open** in the girth-6 regular case.
