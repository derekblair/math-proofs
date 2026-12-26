# #934 for general t ≥ 3: the Krein/Schur argument beyond t = 3 (Round E, 2026-12-05)
STATUS: the §1–§3 formal statements are PROVED. They are elementary derivations, checked to 120 digits by gen_t/check_formal.py, krein_t.py and phi_lp.py.
- Neon E934-6 (ai_reviews/E934_6.md) re-derived them analytically and found them OK.
§4 (the stability chain for t ≥ 4) is a PROOF PLAN whose components are identified; it is NOT a proof. **It has now been carried out in T_GEN.md (Theorem T_t, CANDIDATE: c_t > 0 for every t ≥ 4, e.g. c₄ = 10⁻³⁹, c₅ = 10⁻⁴⁵, and c_t = 10^{−(4.4t+25)} for 4 ≤ t ≤ 200; Neon E934-7: no fatal errors, fixable gaps applied).**
- Neon E934-6 found 3 fixable gaps in the plan. They are applied below and marked [E934-6].
§5 (a better t=3 constant, 10⁻³⁶) is VERIFIED (verify/VERDICT2.md). It relies on the hand-derived DS step-3 constant being ≤ ≈123 (the verifier re-derived it as ≈37; 44 is used). Not peer reviewed.

## 1. The formal array and its Krein functional (all t ≥ 3)
- The CCJK-extremal local pattern is the formal intersection array {Δ, Δ−1, …, Δ−1; 1, …, 1, Δ/2} (diameter t).
  - It has n = (3+o(1))Δ^{t−1} and nΔ/2 = (3/2+o(1))Δ^t edges.
  - The order-Δ part of the symmetrised tridiagonal matrix is the 2×2 block on layers {t−1, t}, namely [[0, Δ/√2], [Δ/√2, Δ/2]], with eigenvalues Δ and −Δ/2.
  - The remaining t−1 eigenvalues are O(√Δ).
  - The cosine sequence of s := −Δ/2 is ψ(d) = (−1/2)^d + O(1/Δ), and m_s → 2^{2t−1}.
- Let μ_k := m_k q^k_{ss} and Φ_t(h) := lim_Δ Σ_k μ_k h(θ_k/Δ) (for t = 3 this is the Φ of SPECTRAL.md).
- **Proposition 1 (moments).** Φ_t(u^p) = 4^{2t−1−p} for 0 ≤ p ≤ t, and Φ_t(u^p) = 2^{2t−1} + (−1)^{t+1}2^{3t−2}(−1/2)^p for p ≥ t+1.
  - That is, μ(Δ) → 2^{2t−1}, μ(−Δ/2) → (−1)^{t+1}2^{3t−2}, and the O(√Δ) eigenvalues form a functional supported on degrees ≤ t.
  - Reason: Φ_t(u^p) = lim m_s² Δ^{−p} Σ_w 4^{−d(v,w)}(A^p)_{vw}.
    - For p ≤ t, the walks are geodesic to leading order.
    - For p > t, they are governed by the 2-state chain on layers {t−1, t}, with transition matrix M = [[0, 1], [1/2, 1/2]], whose eigenvalues are 1 and −1/2.
  - Checked: max relative error 7e−11 at Δ = 2^40, for t = 3…8 and p ≤ 11.
  - [E934-6, sharper] The two formulas agree at p = t−1 and p = t, so the O(√Δ) part is supported on degrees ≤ t−2.
  - For even t, μ(−Δ/2) < 0: q^s_ss < 0 is already a direct Krein violation.
- **Corollary 2 (degree ≤ t is useless).** For deg h ≤ t, Φ_t(h) = 4^{2t−1}h(1/4) ≥ 0 whenever h ≥ 0. So no PSD test of degree ≤ t sees the array.
- **Corollary 3 (exact form at degree t+1).** If deg h = t+1 with leading coefficient L, then Φ_t(h) = 4^{2t−1}h(1/4) + 9·4^{t−2}L.
- **Theorem 4 (for every t ≥ 3, the Krein condition fails for all sufficiently large Δ).** This is a limit statement; at finite Δ it can hold. For example, at t = 3, Φ_Δ(h₃) = +3.72 at Δ = 8 and −1.45 at Δ = 16 (verify/VERDICT2.md).
  - Verified independently for t = 3…12 (VERDICT2 B, direct Krein numbers at Δ = 2⁶⁰ and 2⁸⁰). For general t, the proof of Prop. 1 is the 2-state-chain argument.
  - h_t(u) := (1−u)(1+u)^{t−2}(u−1/4)² ≥ 0 on [−1,1] has Φ_t(h_t) = −9·4^{t−2} < 0.
  - For t = 3 this is Neon's test, with Φ = −36. The minimal degree of a failing test is exactly t+1.
  - For EVEN t there is a simpler test: h(u) = u^t(1−u) ≥ 0 on [−1,1], with Φ_t = −6·4^{t−2}. (It is not PSD-valid for odd t.)
  - Checked numerically at Δ = 2^40: −36, −144/−96, −576, −2304/−1536, … exactly as predicted.

## 2. The per-root reduction is the same for all t
- Write N_ij(v,w) := #{x ∈ C : d(v,x) = i, d(w,x) = j}, κ_i := k_i/Δ^{t−1}, and a(v,w) := N_{t−1,t−1}(v,w)/Δ^{t−1}.
- The same marginal identities as T_STABILITY (1.2) give G_ψ(v,w) = Δ^{t−1}x(v,w)/4^t + e(v,w), where:
  - **x = 9a − 3κ_{t−1}(v) − 2κ_{t−1}(w) + κ_t(w)** (the same formula as t = 3);
  - e = O(Δ^{t−2}) + O(k_{≥t+1}(v) + k_{≥t+1}(w))/4^t.
  - This is because only N_{ij} with i, j ∈ {t−1, t} are of order Δ^{t−1}.
- Formal values: a_h = 1/3 + (2/3)(−1/2)^h (h = 0, 1, …), so x(h) = 6(−1/2)^h. Precisely, a_h = (M^h)_{(t−1),(t−1)} for the chain started at layer t−1 (wording fixed after E934-6) (verified: check_formal.log).
  - t=3: a = (1, 0, 1/2, 1/4).
  - t=4: a = (1, 0, 1/2, 1/4, 3/8).
- Per-root sums M_j := Δ^{−j}Σ_w(A^j)_{vw}x(v,w)² have formal values S_j = 36·4^{−j} for j ≤ t, and S_{t+1} = 90·4^{−t}.
  - Hence the per-root test value is V(h) = 36h(1/4) + 81·4^{−t}c_{t+1}, which is proportional to Φ_t.
  - For h_t: V = −81·4^{−t}. For even t with u^t(1−u): V = −54·4^{−t}.

## 3. Which statistics a test needs, and how robust it is (gen_t/restricted_lp.py, restricted2.py; LP over h ≥ 0 of degree t+1)
Tolerance := −V/Σ_j|c_j|S_j, i.e. the relative first-order accuracy that the stability chain must deliver.
| t | best deg-(t+1) test (needs M_0…M_{t+1}) | tests using only j ∈ {0,1,t−1,t,t+1} | explicit |
|---|---|---|---|
| 3 | 0.1345 | 0.1345 (same) | Neon h: 0.120 |
| 4 | 0.463 | 0.456 | u⁴(1−u): **3/7 ≈ 0.4286, needs only M_4, M_5** |
| 5 | 0.175 | 0.0867 | |
| 6 | 0.484 | 0.462 | u⁶(1−u): 3/7, needs only M_6, M_7 |
| 7 | 0.187 | 0.0625 | |
| 8–10 | 0.49 / 0.19 / 0.50 | 0.465 / 0.049 / 0.467 | u^t(1−u): 3/7 |
- The tolerance does not decay for even t, and decays slowly for odd t.
- But the absolute margin V scales like 4^{−t}, and the error terms do not. This is what drives c_t down (§4).

## 4. Stability chain for t ≥ 4: what carries over and what is new (PROOF PLAN, not a proof)
- **Already general-t:**
  - Lemma S, S′, DS and Theorem G are stated and proved for every t ≥ 2 (STABILITY.md, GLOBAL_S.md; gen_audit.py audited t ∈ {2,3,4}).
  - Consequently T_STABILITY's inputs (2.1)–(2.7) carry over with Δ² → Δ^{t−1}: the core C, ρ, the bad-set averages, |C| ≤ (3+λ_C)Δ^{t−1}.
  - Also general: the G_ψ approximation (1.2)–(1.4) (§2 above).
- **Even t: the simplest case.** With h = u^t(1−u), only two per-root sums enter: K(v) ∝ M_t(v) − M_{t+1}(v), formally (x_t² − x_{t−1}²)/2 = −54·4^{−t}. This needs:
  - (P_t) L¹ concentration of a around a_{t−1} on N_{t−1}∩C and around a_t on B∩C. Plan, copying Lemma P:
    - (i) A pointwise UPPER bound by path counting. Paths of length t−1 from w to level t−1 that stay in layers {t−1, t} have weight ≤ Δ^{t−1}(M_η^{t−1})_{·,t−1}. Here the step bounds are:
      - up from a balanced level-t vertex: ≤ (1/2+η)j;
      - lateral: ≤ Δ − m ≤ (1/2+η+ζ)Δ;
      - down: ≤ Δ.
      All other walks are error terms. [E934-6] Do NOT enumerate level patterns (there are ~3^{t−1} of them). Also, the claim "excursions to level ℓ < t−1 are lower order" is false pointwise in w.
      Instead, classify each non-good walk by its FIRST bad step r:
      - a first visit to N_{≤t−2} costs ≤ Δ^{2t−3} in total;
      - a first visit to R_{t−1} costs ≤ ζΔ^{2t−2};
      - a first edge that leaves A_{t−1} ⊔ B, or is lateral inside A_{t−1}, costs ≤ (ε′ + ω + O(η+ζ+ε′/η²))Δ^t·Δ^{t−2}.
      Summing over r gives O(t(η + ζ + ε′ + ω + 1/Δ))Δ^{2t−2}. In addition, (M_η^{t−1} − M^{t−1}) = O(t(η+ζ)).
      - [E934-6] This needs the B-escape bound |E_G(B, V(G)∖(A_{t−1}∪B))| = O(η + ζ + ε′ + ε′/η²)Δ^t, which is not needed at t = 3. Its sources: non-H edges via S1/S2′; unbalanced H-edges via S5′; edges to A* (≤ J|A*|); edges to R_{t−1} (≤ ζΔ^t). F4 forbids B–R_t and B–N_{≥t+1} H-edges.
    - (ii) The total LOWER bound Σ_w N_{t−1,t−1}(v,w) = Σ_{x∈C∩N_{t−1}(v)}|C∩N_{t−1}(x)| ≥ (1 − O(ρ))Δ^{2t−2}, using κ_{t−1}(x) ≥ 1 − ρ(x) at every core x. The formal class masses add up exactly: a_{t−1} + 2a_t = 1.
    - (iii) Then Σ|a−τ| = 2Σ(a−τ)⁺ − Σ(a−τ), exactly as in (3.3).
  - (M_t upper) Analogue of (4.3): geodesic t-walks to w ∈ A_t number ≤ w(w) + r(w), where r counts first steps into R_1 and Σr ≤ ζΔ^t.
    - Non-geodesic t-walks are O(t(1/Δ + ε′ + ζ + ρ))Δ^t. [E934-6: the factor t was missing. This needs Σ_{A_s}(w−1) ≤ O(η+ζ)Δ^s at the intermediate levels s = 2…t−1.]
  - (M_{t+1} lower) Analogue of (4.4) with C2: (A^{t+1})_{vw} ≥ Σ_{y∈N_C(w)∩B}((1/2−η)j − |N_H(y)∩A_{t−1}∩D_t(v)|)⁺. Here D_t(v) = level-(t−1) vertices that are not in C, or have no all-C ancestor chain.
    - [E934-6 FIX] The earlier bound |D_t| ≤ (b_1+…+b_{t−1})Δ^{t−1} is FALSE for t ≥ 4, because intermediate G-layers can contain vertices outside V(H). The correct bound is |D_t ∩ V(H)| ≤ (b_1+…+b_{t−1} + (t−3)ζ)Δ^{t−1}, which is harmless since ζ ≪ η.
- **Odd t ≥ 5:** additionally M_0 (trivial), M_1 (the edge lemma: a ≈ 0 on N_C(v), generalising (4.1)) and M_{t−1} (upper bound, like (4.2)). That is the same list as t = 3, shifted.
- **What remains to make this a theorem:** write (P_t)(i) with explicit constants (the path-pattern enumeration is the only genuinely new combinatorics), redo the budget, and run exact audits on t = 4 instances.
  - Exact t=4 near-extremal examples are scarce. Random greedy t=4 cliques and the generalized-hexagon/odd-graph families would be the audit set.
- **Heuristic size of c_t (NOT a bound).** The margin is 54·4^{−t}, against error coefficients of ≈ 1.5·10⁴η (as in t = 3) times a t-dependent path factor. So η ≲ 4^{−t}/(300t), and with η ≈ ε^{α/6}, α ≈ 0.83: c_4 ≈ 10^{−40}, c_6 ≈ 10^{−49}. In general log10 c_t ≈ −7.2(0.6t + log10 t + 2.5).

## 5. A better constant at t = 3 inside the verified chain (gen_t/budget_alpha.py, budget_opt.py)
- Optimising h (degree 4) against the full audited budget gains only 0.05 orders: ε₀ = 10^{−43.50} vs 10^{−43.55}. The test is not the bottleneck.
- The bottleneck is the exponent chain ε → ζ = ε^{2/3} → ε′ ≈ 1.5√ζ → η = ε′^{1/3} ≈ ε^{1/9}. Theorem G holds for ANY 0 < ζ ≤ 1/20, and nothing in T_STABILITY uses the exponent 2/3.
  - Choosing ζ = ε^α balances η ~ ε^{α/6} against β₀ = 44ε^{1−α}.
  - Best α ≈ 0.832 gives ε₀ = 10^{−35.36}. At ε = 10⁻³⁶ the bound is −0.241 (−0.528 at 10⁻³⁷), and every side condition holds.
  - **ω(L(G)³) ≤ (3/2 − 10⁻³⁶)Δ³ (verified)** (quoting 10⁻³⁶ for margin, as with C1). This is 8 orders better than the verified 10⁻⁴⁴.
  - It is a parameter change only. Neon E934-6: OK, with no hidden dependence on ζ = ε^{2/3} or on β₀ ≤ η.
  - The independent verifier's own budget (verify/v_budget.py with ζ = ε^{0.832}; gen_t/v_budget_alpha.log) gives ε₀ = 10^{−35.3559} and −0.2413 at 10⁻³⁶.
  - VERIFIED (verify/VERDICT2.md A). It relies on the hand-derived DS step-3 constant being ≤ ≈123 (the verifier re-derived it as ≈37; 44 is used).
- Further gains need sharper constants (the 124.2ρ in (1.4), the 169 = 13² secants, the 50η in ρ). Each factor k in the η-coefficient is worth ≈ k^{7.2} in c.
