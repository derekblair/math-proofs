# #934, t = 3: first-order stability of the K4 statistics, and a proof of ω(L(G)³) ≤ (3/2 − c)Δ³ with explicit c = 10⁻³⁶ (verified; the earlier verified value was 10⁻⁴⁴)
(2026-12-05. STATUS: INDEPENDENTLY AI-VERIFIED, NOT PEER REVIEWED.)
- An independent adversarial verifier (an executor subagent that wrote its own code and did not use mine) re-derived the whole chain: verdict PROVED-VERIFIED.
  It ran 5,753,493 new exact checks with 0 violations. Its Neon review agrees. See verify/VERDICT.md and verify/NEON_VER934.md.
- Follow-up verification verify/VERDICT2.md: VERIFIED c = 10⁻³⁶ using ζ = ε^{0.832} (threshold 10^{−35.36}, bound −0.241 at 10⁻³⁶). It relies on the hand-derived DS step-3 constant being ≤ ≈123 (the verifier re-derived it as ≈37; 44 is used). The ζ = ε^{2/3} value 10⁻⁴⁴ does not depend on that constant.
- The verifier's caveats are applied here:
  - C1: quote c = 10⁻⁴⁴, not 10^{−43.55}. The budget at the edge is razor-thin; at ε = 10⁻⁴⁴ it is −0.1375.
  - C2: in (4.4), take z among y's H-neighbours in A₂, and use positive parts in the per-y terms.
- My own checks: every deterministic inequality is machine-audited on finite instances (tstab_audit.py, 537,716 checks), the constants are compiled by tstab_budget.py, and Neon reviewed it (neon/E934_5.md: 4 minor gaps, fixed).
- Builds on: STABILITY.md (Lemma S), GLOBAL_S.md (S′, DS, Theorem G), SPECTRAL.md (test K4, found by Neon E934-4). It builds on CCJK 2022. Novelty is checked separately (NOVELTY.md).

## 0. Setup and the test
- Notation:
  - H is ε-near-extremal: |E(H)| ≥ (3/2 − ε)Δ³, a clique in L(G)³, Δ(G) ≤ Δ.
  - ζ := ε^{2/3}. C := {x ∈ V(H) : deg_H x ≥ (1−ζ)Δ} is the core, and Bad := V(H) ∖ C.
  - ε′ := ε + 1.5√ζ and η := ε′^{1/3}. Distances d are in G.
- The test:
  - Rows F(v,x) := ψ(d(v,x)) for v, x ∈ C, with ψ = (1, −1/2, 1/4, −1/8) on distances 0…3 and 0 beyond.
  - G_ψ := FFᵀ (a Gram matrix).
  - A := A(G[C]) (max degree ≤ Δ), and M := h(A/Δ) with h(u) = (1−u²)(u−1/4)² ≥ 0 on [−1,1].
  - Then K4 := Σ_{v,w∈C} G_ψ(v,w)² M(v,w) = tr((G_ψ∘G_ψ)M) ≥ 0, by the Schur product theorem and M ⪰ 0.
  - Write K4 = Σ_v K4(v) with K4(v) := Σ_w G_ψ(v,w)² Σ_j c_jΔ^{−j}(A^j)_{vw}, where c = (1/16, −1/2, 15/16, 1/2, −1).
- **Theorem T.** avg_{v∈C} 4096·K4(v)/Δ⁴ ≤ −81/64 + Err(ε), with Err(ε) explicit (tstab_budget.py). Err(ε) < 81/64 for ε ≤ 10^{−43.55}. We quote ε₀ = c = 10⁻⁴⁴, where the bound is −0.1375 (C1).
  This contradicts K4 ≥ 0. Hence **|E(H)| < (3/2 − ε₀)Δ³ for every such H**. Large Δ is automatic, since DS step 1 forces Δ ≥ 1/(2ε).

## 1. Reduction to one pair statistic (pointwise, deterministic)
- (1.1) Definitions:
  - N_ij(v,w) := #{x∈C : d(v,x)=i, d(w,x)=j}, k_i(v) := #{x∈C : d(v,x)=i}, k_{≥4}(v) likewise, and κ_i := k_i/Δ².
  - a(v,w) := N_22(v,w)/Δ² ∈ [0,1].
  - x(v,w) := 9a − 3κ_2(v) − 2κ_2(w) + κ_3(w), with |x| ≤ 13.
- (1.2) Identity. Write N_23, N_32, N_33 through the marginals (k_2(v), k_2(w), k_3(w)), minus the counts at distance ≤ 1 or ≥ 4.
  Then G_ψ(v,w) = Δ²x(v,w)/64 + e(v,w), with |e| ≤ 2(1+Δ) + (3/64)(2 + 2Δ + k_{≥4}(v) + k_{≥4}(w)).
  [Audited, C1: 117k checks.]
- (1.3) G_ψ(v,v) = 1 + deg_C(v)/4 + k_2/16 + k_3/64 [C11], so |G_ψ| ≤ 0.12Δ² (Cauchy–Schwarz, |C| ≤ 3.1Δ²).
- (1.4) Hence |G_ψ² − Δ⁴x²/4096| ≤ 0.3232Δ²·|e|. Summed with weights |c_j|Δ^{−j}A^j (column sums ≤ Δ^j) and averaged over v,
  this costs ≤ 3(2913/Δ + 124.2ρ̄) [Σ|c_j| = 3; E934-5 caught the typo 47/16] in units of Δ⁴/4096.
- So it suffices to bound the per-root sums M_j(v) := Δ^{−j}Σ_w (A^j)_{vw} x(v,w)². The formal values are (36, 9, 2.25, 0.5625, 1.40625), and Σ_j c_jM_j = −81/64.

## 2. Inputs (from S′, DS, G; all at a root v ∈ C, where Theorem G gives S1′–S6′ with ε′, η)
- (2.1) ω := W(A_3∖B)/Δ³ ≤ 15η. [S1′, S4′–S6′: #bal ≥ (1/2 − 5η)Δ³ and W(B) ≥ 2(1−4η−2.2ζ)#bal.]
  Also 2Δ′latG_1 + 2latG_2 ≤ ε′Δ³ (F3 + S1′), |R_1| ≤ ζΔ, |R_2| ≤ ζΔ², and j ≥ (1−ζ)Δ.
- (2.2) 2(1−16η)Δ² ≤ |B| ≤ 2(1+3η)Δ². On B, w, m ∈ [(1/2−η)j, (1/2+η)j]. Also #{x∈A_2 with an H-neighbour in B} ≥ Σ_B m/(Δ−1) ≥ (1−18η−ζ)Δ².
- (2.3) Write b_1(v) := |Bad∩N_1(v)|/Δ and b_m(v) := |Bad∩N_m(v)|/Δ² for m = 2, 3. Define ρ(v) := λ_C + 50η + ζ + b_2(v) + b_3(v). Then:
  - 1 − ρ ≤ κ_2(v) ≤ 1 and 2 − ρ ≤ κ_3(v) ≤ 2 + 2ρ;
  - k_{≥4}(v) + |C∩N_3(v)∖B| ≤ ρΔ²;
  - Σ_{z∈N_2}(p(z)−1) ≤ ρΔ², where p(z) := |N(z)∩N_1(v)|.
- (2.4) |C| ≤ |V(H)| ≤ (3 + λ_C)Δ², with λ_C := 6ε^{1/3} + 4.1·15ε^{1/3} + 2000ε + 3/Δ. This uses the max-degree root, the C_0 bound and DS step 5.
- (2.5) |Bad| ≤ β₀Δ², with β₀ := 44ε/ζ + 2000ε (DS step 6).
- (2.6) Root averages: b̄_1, b̄_2 ≤ 1.2β₀ and b̄_3 ≤ β₀ (double count Σ_v |Bad∩N_m(v)| = Σ_{b∈Bad}|C∩N_m(b)|).
- (2.7) Averaging the neighbour terms gives R̄_1, R̄_2 ≤ ρ̄ and R̄_3 ≤ 3.1ρ̄. Here R_1(v) := Δ^{−1}Σ_{w∈N_C(v)}ρ(w), R_2(v) := Δ^{−2}Σ_{w∈N_2(v)∩C}ρ(w), R_3(v) := Δ^{−2}Σ_{w∈N_3(v)∩C}ρ(w).

## 3. Lemma P: L¹ concentration of a(v,w) (the core new step)
- (3.1) Pointwise bound [C2]. For w ∈ C∩(N_2(v) ∪ N_3(v)):
  N_22(v,w) ≤ Σ_{z∈N(w)∩A_3} min(w(z), (1/2+η)j) + E(w),
  E(w) := Δ|N(w)∩N_1| + Σ_{z∈N(w)∩N_2} latdeg(z) + Σ_{z∈N(w)∩N_3}|N(z)∩R_2| + Σ_{z∈N(w)∩A_3}(w(z)−(1/2+η)j)⁺.
  - Proof: classify the middle vertex z of each path w–z–x by level. Level 1 gives ≤ Δ. Level 2 gives a lateral edge. For level 3, |N(z)∩A_2| ≤ w(z), and F1 sends R_3's level-2 neighbours into R_2. Level 4 gives 0.
  - Σ_w E(w) ≤ Δ³ + 2Δ·latG(N_2) + Δ²|R_2| + Δ·W(A_3∖B) ≤ Δ⁴(1/Δ + ε′ + 3.3ζ + ω) [C2s].
- (3.2) Class bounds [C3].
  - For w ∈ N_2∩C: |N(w)∩A_3| ≤ Δ−1, so a ≤ 1/2 + η + E/Δ².
  - For w ∈ B∩C: |N(w)∩A_3| ≤ Δ − m(w) ≤ (1/2+η+ζ)Δ, so a ≤ 1/4 + 1.2η + ζ + E/Δ².
  - With τ(w) := 1/2 on N_2∩C and 1/4 on B∩C: Σ(a−τ)⁺ ≤ u₁Δ², where u₁ := 3.6η + 5.4ζ + ε′ + ω + 1/Δ.
- (3.3) Total lower bound [C4]. Σ_{w∈C, 2≤d(v,w)≤4} N_22 = Σ_{x∈C∩N_2(v)} #(C∩N_2(x) ∖ N_{≤1}(v)) ≥ Σ_x (k_2(x) − 1 − Δ).
  - Combine with (2.3) at x (κ_2(x) ≥ 1−ρ(x)) and remove the ≤ ρΔ² non-target w (where a ≤ 1). This gives Σ(a−τ) ≥ −Δ²(1.5ρ + R_2 + 2/Δ + 1.5η).
  - Since Σ|a−τ| = 2Σ(a−τ)⁺ − Σ(a−τ):
  **Σ_{N_2∩C}|a−1/2| + Σ_{B∩C}|a−1/4| ≤ P(v)Δ², with P(v) := 2u₁ + 1.5ρ(v) + R_2(v) + 2/Δ + 1.5η.**
- Note: Lemma P needs only rooted counts at v plus the layer sizes at the points x. No 3-point information is needed beyond them. This is the reason the
  "missing hypothesis" (PP′_τ) of SPECTRAL.md turns out to follow from the local stability lemmas.

## 4. The five sums
- (4.0) M_0 = (4κ_2 + κ_3)² ≤ (6 + λ_C)², since κ_2 + κ_3 ≤ |C|/Δ² and κ_2 ≤ 1.
- (4.1) Edge lemma [C5]. Σ_{w∈N_C(v)} N_22 ≤ 2Δ·latG(N_1) + Σ_{z∈N_2} p(z)latdeg(z) ≤ Δ³(3ε′ + 4.4ζ + ρ).
  With x² ≥ −6x − 9 and x ≤ 9a − 3 + 3ρ(v) + 4ρ(w):
  M_1 ≥ 9 − 162ε′ − 246.6ζ − 9b_1 − 72ρ − 24R_1.
- (4.2) Two-walks [C6]. (A²)_{vw} ≤ p(w) on N_2, Σ(p−1) ≤ ρΔ², triangle walks ≤ 2latG(N_1), and the diagonal costs ≤ 169/Δ.
  Use x² ≤ 2.25 + 14.5|x−1.5| with |x−1.5| ≤ 9|a−1/2| + 3ρ(v) + 4ρ(w):
  M_2 ≤ 2.25 + 14.5(9P + 3ρ + 4R_2) + 169/Δ + 338(ε′+1.1ζ) + 169ρ.
- (4.3) Three-walks [C7].
  - Non-geodesic 3-walks: ≤ Δ³(2/Δ + 3ε′ + 4.2ζ + 2ρ).
  - Geodesic 3-walks to w ∈ A_3: ≤ w(w) + r(w), with Σr ≤ |R_1|Δ′² ≤ ζΔ³. On B, w ≤ (1/2+η)j, and Σ_{A_3∖B} w ≤ ωΔ³.
  - Use x² ≤ 0.5625 + 13.75|x+0.75| with |x+0.75| ≤ 9|a−1/4| + 3ρ(v) + 4ρ(w):
  M_3 ≤ 0.5625 + 3η + (1/2+η)·13.75(9P + 6.3ρ + 4R_3) + 169(ω + 1.1ζ) + 169(2/Δ + 3ε′ + 4.2ζ + 2ρ).
- (4.4) Four-walks [C8, C13].
  - (A⁴)_{vw} ≥ Σ_{y∈N_C(w)∩B}((1/2−η)j − |N_H(y)∩A_2∩D(v)|)⁺, where D(v) := {z∈A_2 : z bad or all parents bad} and |D| ≤ (b_1+b_2)Δ².
    [C2: z ranges over N_H(y)∩A_2, so z ∈ V(H) = C ⊔ Bad, and each z ∉ D gives a C-walk v–u–z–y. The positive part keeps every per-y term ≥ 0, so the tangent step is legitimate.
    Equivalently, (A⁴)x² ≥ (1/2−η)j·n_B·x² − 169·d_B.]
  - Σ_{w∈N_2∩C} n_B(w) ≥ Δ³(1 − 18η − ζ − b_2 − b_3/2) (the budget uses the weaker 4η + ω = 19η) (H-edges from B into A_2).
  - Σ_{w∈B∩C} n_B(w) ≥ 2·#(balanced edges inside C) ≥ Δ³(1 − 10η − 2b_3).
  - Tangent lower bounds: x² ≥ 2.25 − 3|x−1.5| and x² ≥ 0.5625 − 1.5|x+0.75|. Then
  M_4 ≥ (1/2−η−ζ/2)·2.8125 − (1/2)·[2.25(4η+ζ+ω+b_2+b_3/2) + 0.5625(10η+2b_3) + 3(9P+3ρ+4R_2) + 1.5(9P+6.3ρ+4R_3)] − 169(b_1+b_2).
- (4.5) Every per-root bound is linear in (b_i, ρ, R_i, P), so averaging over v ∈ C inserts the averages of (2.6)–(2.7).
  The signs match: c_0, c_2, c_3 > 0 take upper bounds, and c_1, c_4 < 0 take lower bounds.

## 5. Numbers (tstab_budget.py)
- As ε → 0 the bound tends to −81/64 (checked: −1.26551 at ε = 10⁻⁸⁰).
- The bound stays < 0 for ε ≤ 10^{−43.55} (it is −1.4·10⁻⁴ at the edge, so razor-thin). At the quoted c = 10⁻⁴⁴ it is −0.1375. At ε₀, η = 1.66·10⁻⁵ and ρ̄ = 8.3·10⁻⁴.
- The side conditions all hold: ε ≤ 1/60, ζ ≤ 1/20, η ≤ 1/60 (tightened after E934-5; needed for u₁ and 6.3ρ), 3.5ε′ + 1.4ζ ≤ 0.2η, λ_C ≤ 0.1 (|C| ≤ 3.1Δ²), and 2ε + β₀ ≤ 2 (|C| ≥ Δ²). tstab_budget.py checks them.
- **Conclusion: ω(L(G)³) ≤ (3/2 − 10⁻⁴⁴)Δ³ for all G (with ζ = ε^{2/3}), and ≤ (3/2 − 10⁻³⁶)Δ³ with ζ = ε^{0.832} (verified, VERDICT2).** For small Δ (Δ < 1/(2c)) the bound already follows from (3/2)Δ³ − L(Δ) ≥ Δ²/2. The threshold computed is 10^{−43.55}; we quote 10⁻⁴⁴ for margin (C1).
- The constants are crude (e.g. 1323.8 in (1.4) and 169 = 13²). With the optimised degree-4 test (tolerance 0.1345 vs 0.120; k4_optimize.py) and sharper bookkeeping, c could be
  raised by many orders of magnitude, but it stays tiny because of the chain ε → ε′ ~ ε^{1/3} → η ~ ε^{1/9}.
- Round E (GEN_T.md §5): choosing ζ = ε^{0.832} instead of ε^{2/3} changes no lemma (Theorem G holds for any ζ ≤ 1/20) and gives the CANDIDATE c = 10⁻³⁶ (ε₀ = 10^{−35.36}). Neon E934-6 found it OK and the verifier's budget script agrees, It is now VERIFIED (verify/VERDICT2.md). It relies on the hand-derived DS step-3 constant being ≤ ≈123 (the verifier re-derived it as ≈37; 44 is used).

## 6. Audit status and caveats
- tstab_audit.py checked every deterministic inequality used above (C1–C13), exactly, at every core root, with several (ζ, η, θ) choices.
  Instances: O4, PG(2,2), PG(2,3), O4/PG with H-edges deleted, and random t=3 greedy cliques (seeds 1–3, 276 instances). Total 484,871 checks, NO VIOLATION. Truncated Witt graph (97% of H, 4 roots) plus O4/PG configurations: 52,845 more checks, NO VIOLATION (tstab_audit_witt.log).
- NOT machine-audited:
  - the asymptotic constants inherited from S′/S5′/S6′/DS. GLOBAL_S marks them "hand-derived". DS step 5's constant is taken as ≤ 2000ε.
  - the averaging steps (2.6)–(2.7);
  - the final algebra, beyond tstab_budget.py's evaluation.
- Genuine risk points for a reviewer:
  - (2.1): using S5′/S6′ at non-max-degree roots, including the A*-threshold change;
  - (2.4): the |C_0| bound;
  - the claim that (2.3) holds at every v ∈ C (it needs S′ at v, i.e. Theorem G);
  - (3.3): the w with d(v,w) = 4 and R_3 are absorbed in ρ.
- Independent re-derivation: DONE (verify/VERDICT.md, PROVED-VERIFIED; Neon AGREE). Status: independently AI-verified, not peer reviewed.
- The verifier notes (C3): a factor-k error in an η-linear constant would change ε₀ by about k⁹, but could not break the theorem.
