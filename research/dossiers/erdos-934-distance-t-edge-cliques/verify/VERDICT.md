# [VER934] Independent adversarial verification of T_STABILITY.md (commit f1ecd37): ω(L(G)³) ≤ (3/2 − c)Δ³
Verifier: executor subagent, 2026-12-05 PST. I did not use the author's scripts; all code in this folder is new.
Provisional verdict: **PROVED-VERIFIED (modulo the stated ε₀ margin; see C1)**. No structural gap found. AI-verified, NOT peer reviewed.

## Chain re-derived by hand (my own derivations, all at an arbitrary core root v unless noted)
1. Generalized Claim-14 identity 2(J−m)(J−n)(f′₁+f′₂−1) = Q⁺ − (2J−x−y)(J−j): re-derived; sympy residual 0 (v_formal.py).
   Q⁺ ≥ 0 is termwise (x+y ≥ j by F2+clique, x+y < 2J, x ≥ m, y ≥ n). Err term ≤ (J−j)(1/(J−x)+1/(J−y))/2 ≤ (J−j)/(J−(1−θ)j). OK.
2. Lemma S′: classes (a)–(f) at a non-max root; only class (a) uses the degree (J|A*|), R_t/level-4 endpoints force w(b) ≥ j ≥ (1−θ)j. OK.
   S1′ (ε′ = ε + 1.5√ζ), δ′_* ≥ 0.143W(A*), S2′ (f′ ≥ w/(2J) ⇔ J(w−m)+wm/2 ≥ 0), S3′, Lemma O′ (|E| ≤ |T| + |E_H(A′)| + (J/((1−θ)j)−1)W(A*)): re-derived. OK.
   S5′ branch analysis (Q ≤ η²j² ⇒ balanced, or both endpoints have m ≥ (1−2η)j with q ≤ J−m ≤ (2η+1.06ζ)j), S6′ (W(B) ≥ 2(1−4η−2.2ζ)#bal): re-derived; constants agree.
3. Lemma DS (steps 1–6) and λ_C, β₀: re-derived at order level (step-5 pair count gives ≈ 540εΔ² ≤ 2000εΔ²). These constants are IRRELEVANT to ε₀:
   multiplying all DS/β₀ constants by 10⁶ moves the threshold from 10^−43.5504 to 10^−43.5518 (v_budget.py). Only the η-linear constants matter.
4. Theorem G: core C = {deg_H ≥ (1−ζ)Δ} ⊆ {j ≥ (1−ζ)J}; S′ applies at every v ∈ C with the same global η. OK.
5. K4 ≥ 0: h(u) = (1−u²)(u−1/4)² ≥ 0 on [−1,1] (product of nonnegatives; zeros at ±1, 1/4). A = A(G[C]) has spectrum in [−Δ,Δ] so M = h(A/Δ) ⪰ 0;
   G_ψ = FFᵀ ⪰ 0 for ANY real F (here G-distances restricted to C), so G_ψ∘G_ψ ⪰ 0 (Schur) and K4 = tr((G_ψ∘G_ψ)M) ≥ 0. Valid on any vertex subset C. M is a degree-4
   polynomial in A, so K4 = Σ_v K4(v) is a local walk count (w within distance 4). Coefficients (1/16, −1/2, 15/16, 1/2, −1) re-expanded (sympy).
6. Formal array {Δ,Δ−1,Δ−1;1,1,Δ/2}: my own intersection-algebra code gives K4/(nΔ⁴) = −2.47e−5 (Δ=16), −3.0447e−4 (1024), −3.08986e−4 (2²⁰) → −81/262144; per-class
   4096·M_j/Δ⁴ → (36, 9, 2.25, 0.5625, 1.40625); Σc_jM_j = −81/64. p²₂₂/Δ² → 1/2, p³₂₂/Δ² = 1/4. (v_formal.log). (The formal array is only a heuristic; the proof never uses it.)
7. (1.2) G_ψ = (9N₂₂ − 3k₂(v) − 2k₂(w) + k₃(w))/64 + e: re-derived from the marginals; error coefficients 3/64 (N₂₃ error enters twice), 2/64, 1/64 → (3/64)(2+2Δ+k≥4(v)+k≥4(w)). (1.3), (1.4) constants (0.3232, 1323.8, 2913, 124.2, Σ|c_j| = 3) re-derived.
8. Inputs at non-max roots: (2.2) |B| ∈ [2(1−16η), 2(1+3η)]Δ²; #{z∈A₂ with an H-nbr in B} ≥ Σ_B m/(Δ−1) ≥ (1−18η−ζ)Δ² ⇒ κ₂ ≥ 1−18η−ζ−b₂ and Σ(p−1) ≤ (18η+ζ)Δ²;
   κ₃ ≥ |B∩C|/Δ² ≥ 2−32η−b₃; k≥4 + |C∩N₃∖B| ≤ (λ_C+50η+ζ+b₂+b₃)Δ² = ρΔ²; κ₃ ≤ 2+λ_C+ρ. All valid for every value of ρ (no smallness used). OK.
   Note: near-max W₃ alone does NOT force |A₂| ≈ Δ² (vertices with w=2 cost only O(1) each in W₃); the proof correctly gets it from the B–A₂ H-edges instead.
9. Lemma P: (3.1) path classification by the middle vertex (levels 1/2/3/4; A₂→R₃ edges impossible by F1, R₂ neighbours of level-3 z charged to E); ΣE ≤ Δ⁴(1/Δ+ε′+3.3ζ+ω);
   (3.2) class caps 1/2+η+E/Δ² and 1/4+1.2η+ζ+E/Δ² (uses |N(w)∩N₃| ≤ Δ−m(w)); (3.3) double count + κ₂ at the middle point x ∈ C (needs (2.3) at x, which holds since x ∈ C);
   the −1.5ρ (not −2ρ) comes from Στ = κ₂(v)/2 + |B∩C|/(4Δ²). P(v) re-derived exactly.
10. Five sums and signs: c₀,c₂,c₃ > 0 get upper bounds, c₁,c₄ < 0 lower bounds. M₀ ≤ (6+λ_C)²; M₁ via (x+3)² ≥ 0 and the edge lemma; M₂ via (A²)_{vw} ≤ p(w), |x+1.5| ≤ 14.5;
    M₃: all non-geodesic 3-walk types enumerated (backtrack to v, lateral in N₁, down from N₂, lateral in N₂), geodesic ≤ w+r, weights ≤ (1/2+η)j on B;
    M₄: lower weight L′(v,w) = Σ_{y∈N_C(w)∩B}((1/2−η)j − |N(y)∩D|)⁺ ≤ A⁴_{vw} (distinct (z,y) give distinct C-walks; z ∉ D has a C-parent), 0 ≤ L′ ≤ Δ²/2,
    tangent bounds valid because x² ≥ g(x) pointwise and L′ ≥ 0 (dropping other walks is allowed since x² ≥ 0). All per-root bounds are affine in (b_i, ρ, R_i, P) with
    coefficients independent of v, so averaging is legitimate; averages (2.6)–(2.7) re-derived by double counting (b̄₃ uses |C∩N₃(b)| ≤ |C|).
11. Quantifiers: every constant is explicit; the only "o(1)" terms are 1/Δ ≤ 2ε (DS step 1: Δ ≥ 1/(2ε)), so there is no ε-dependent o(1). Small Δ: if Δ < 1/(2ε₀),
    then (3/2)Δ³ − L(Δ) = 2Δ² − 1.5Δ ≥ Δ²/2 > ε₀Δ³ already. Clique ⇔ edges pairwise at endpoint distance ≤ 2.
12. Max-degree-only lemmas: used only in (2.4) |V(H)| ≤ (3+λ_C)Δ² and DS, which are global statements where a max-degree root legitimately exists. No other hidden use found.

## Machine checks (new code)
- v_formal.py: identity (sympy), h coefficients/minimum, formal-array K4 and M_j (exact Fractions).
- v_graphs.py seed 1: O4, PG(2,2), PG(2,3), PG(2,5), truncated Witt (built from the [24,12] Golay code; 506 v, 15-regular, 3795 edges), each with 5/20/40% of H deleted, G-edge-deleted
  versions with re-greedied cliques, and 60 random greedy-clique instances; cores at ζ ∈ {0, 1/4, 1/2}; η ∈ {0.1, 0.25}, θ ∈ {0, 1/10, 1/4}.
  Checked: S′ master inequality, Err bound, δ′_* ≥ 0, Q⁺ ≥ 0, x+y ≥ j, (3.1) pointwise N₂₂ bound, (3.2) |N(w)∩N₃| ≤ Δ−m, (3.3) double count, (1.2) error bound, (1.3),
  (A²) ≤ p, geodesic 3-walks ≤ w+r, A⁴ ≥ L′ and L′ ≤ Δ²/2, edge lemma (4.1), (2.2) hit-count, |B| ≤ W₃/((1/2−η)j), K4 ≥ 0 and λ_min(M) ≥ 0 on every core.
  **3,162,407 checks, 0 violations.** Real-graph K4/(nΔ⁴): O4 2.078e−3, PG(2,2) 2.449e−3, PG(2,3) 9.48e−4, PG(2,5) 2.90e−4, Witt 1.75e−4 (all > 0, matching the author's
  independent values). Seed 2 (no Witt): 2,591,086 more checks, 0 violations. Total 5,753,493.
- v_budget.py: my own re-typing of the final algebra.

## Caveats / corrections (none fatal)
- C1 (ε₀ margin): the budget at ε = 10^−43.55 is −1.4e−4 on a scale of 81/64 ≈ 1.27, i.e. essentially at threshold. With the harmless conservative choice (1/2+η) instead
  of 1/2 for the M₄ weight my evaluation gives threshold 10^−43.5504 (value +1.4e−4 at 10^−43.55). The 1/2 is justified (L′ ≤ (1/2−η)jΔ ≤ Δ²/2), so the author's figure stands,
  but it should be quoted with margin: **c = 10⁻⁴⁴** (bound −0.1375 there).
- C2: (4.4) as written needs the positive part ℓ(y)⁺ in L(v,w) (otherwise L could be negative and the tangent step fails). Cosmetic.
- C3: the hand constants of S5′/S6′/(2.1)–(2.3) carry the result (η-linear terms); I re-derived them. A factor-k error anywhere there would only change ε₀ by ≈ k⁹; it cannot break the theorem.
- C4: claims of novelty not checked against post-2022 literature.

## Neon review (agy ver934neon, interactive tmux, Gemini 4 Neon xhigh; ~30 min incl. nudges; capture neon_ver934_capture.txt; answer NEON_VER934.md)
VERDICT: AGREE. Lemma P, (2.1)–(2.3) at non-max core roots, the M₄ bound and sign directions, and the absence of ε-dependent o(1) all re-checked; DS step-3 constant ≈ 41.2ε ≤ 44ε.
One exposition fix (C2b): in (4.4) z must be taken in N_H(y)∩A₂ (so z ∈ V(H) = C ⊔ Bad; "z ∉ D" alone does not put a non-H vertex z in C). With that, the bound holds even
without (·)⁺ via (A⁴)x² ≥ (1/2−η)j·n_B·x² − 169·d_B. Neon also confirms the ε₀ margin issue (C1): quote c = 10⁻⁴⁴.
