# VERDICT7: independent verification of SQRT_FREE (Lemmas A–D) and BARRIER_4T

Verifier: [VER934-7], 2026-12-06 (PST). Target: draft PR #310 at e0ecb94. Files checked:
- notes/SQRT_FREE.md and notes/BARRIER_4T.md;
- scripts/sqf/;
- ai_reviews/E934_12.md and E934_13.md;
- paper sections sec:sqf and sec:barrier4t (prop:barrier), plus the intro sentence about them.

I edited nothing in the dossier and pushed nothing.

My code is in this directory:
- `v_sqf_budget.py`: budget, mpmath at 330 digits, written from my own re-derivation. It has a `MINE` variant with my own tighter constants and an `RHOE` switch for the ErrG coefficient.
- `v_sqf_audit.py`: exact audits. It is the round-6 TGEN_L2 audit plus my own Lemma A–D checks, plus a new `cyc` mode that builds true t-cliques with B nonempty.
- `v_barrier.py`: exact identities, plus an LP probe.
- Drivers: `run_table7.py`, `run_uni7.py`, `run_rhoe.py`, `run_old7.py`. `l2_rho7.py` and `tgl2_rho7.py` are copies of my round-5 and round-6 budgets with ErrG's 6ρ changed to 7ρ.

The logs are in `logs7/`.

## Overall

- **SQRT_FREE:** no FATAL item. There is one GAP. It is inherited from T_GEN (1.2), not from Lemmas A–D, it is numerically harmless, and it is fixed by changing one constant (below). Lemmas A–D are VERIFIED.
- **BARRIER_4T:** the mathematics is VERIFIED. The scope is mostly accurate, but two sentences in the paper overstate it slightly (GAP, wording only).

## Per-item verdicts: SQRT_FREE

| Item | Verdict | Notes |
|---|---|---|
| Lemma A (ω ≤ K_ω ε′) | VERIFIED | Every E′-edge at a vertex of A′∖B is unbalanced. Σ_{A′∖B} q ≤ 2#unbal. On A′, q+s = J−m > θj. So θjW(A′∖B) ≤ (1−θ)j·2#unbal + Σ_{A′}sw. Normalising (J/j ≤ 1/q, #unbal ≤ K_Uε′Δ^t, S2′, W(A\*) ≤ 7ε′) gives the K_ω of the note exactly. |
| Lemma B1 (identity) | VERIFIED | It follows from q = J−m−s and m = w−(w−m). Audited as an exact identity. |
| Lemma B2 | VERIFIED | B consists only of window vertices, so every E′-edge B–B is balanced. An unbalanced edge has at most one end in B. So |Σ_B qδ| ≤ Σ_bal(x+y−j) + η₁j#unbal, and 2θjΣ_bal(x+y−j) ≤ ΣQ⁺. |
| Lemma B3 (L²) | VERIFIED | δa²+δb² = ½(x−y)² + ½(x+y−j)² ≤ cQ⁺ with c = max(½, η₁/(2θ)). #bal(a) ≥ (½−η₁)j − s − unb. The term Σ_B unb ≤ #unbal; the note's 2#unbal is conservative. K_L2 matches. |
| Lemma B4/B5 (S_δ, \|B\|, d₂, d₃, λ_C with 2S_δ,₀, λ_B = d₂+d+ζ) | VERIFIED | J − j/2 ≥ j/2. K_Sδ matches term by term. The lower bound W(B) ≥ jΔ′^{t−1} − (ε′+ω)Δ^t uses the verified telescoped F3. At the maximum root, ε′ = ε. |
| Lemma C: recursion h_k = Ph_{k−1}+u_k+b_k with G-edges | VERIFIED | Re-derived from c^A_k = c^B_{k−1}, c^B_k = ½(c^A_{k−1}+c^B_{k−1}) and c^A−c^B = (−½)^{k−1}. Checked exactly at every step k on every audited root. m ≤ d_A ≤ w. Δ−d_A−n_B ≤ (Δ−J)+s+unb. b₁ (with 3.15ζ, valid since S_δ ≤ 0.05) matches. |
| Lemma C: norms of h^δ, h^b, \|Σh^δ\|, \|r\| ≤ 1+2η₁, P₁, P₂² | VERIFIED | P is symmetric and substochastic, so ‖P‖ ≤ 1 in ℓ¹, ℓ² and ℓ^∞. I get ‖r‖₁ ≤ 2Σf⁺ − Σ(a−τ) + \|Σh^δ\| + 2‖h^b‖₁. The note's rem, with b₁-coefficient 3(t−1) plus an extra d₂, is at least my 2.33(t−1)b₁ form, so it is conservative. |
| **Lemma C upper side f ≤ bad/Δ^{t−1}** (singled out by the brief) | VERIFIED | Proof: Δ^{t−1}f = N′ − good_A exactly (and −good_A off S, where a := 0). N′ ≤ #walks of length t−1 from z into N_{t−1}(v). Walks with all steps good stay in L and end in A_{t−1} or B. So N′ ≤ good_A + (all walks − good walks) = good_A + bad. Bad walks ending in R_{t−1} are covered. Σbad ≤ (t−1)Δ^{t−2}E_bad with the G-edge E_bad = up+lat+down+escR+escO, which equals the TGEN_L2 e_P pieces. **Audited pointwise on every root with B nonempty, ~50k checks, 0 violations.** |
| Lower side, and the off-S part of L (A_{t−1}∖S, a := 0) | VERIFIED | Σ_L τ ≤ τ_N\|A_{t−1}\| + τ_B\|B\| ≤ 1 + 2τ_BS_δ. This is the same bound as TGEN_L2 (3.4), which already used \|A_{t−1}\| ≤ Δ^{t−1}. |
| Per-root M_{t−1}, M_t, M_{t+1}, M₀, M₁ (quadratic expansion) | VERIFIED | Pointwise \|x−x\*\| ≤ 9\|a−τ\| + 3ρ(v) + 4ρ(w). M_t uses the cap min(A^t, w) ≤ (½+η₁)j on B, with the r-mass inside λ_B. M_{t+1} keeps the coefficient j/2 independent of η₁. The second-order constants are 36 (exact), 4·6.3² (≥ 75.6, conservative) and R2sq_t = 3.1²R2sq_{t−1} (≥ 3.1·, conservative). The averaging of ρ(w)² ≤ ρ_capρ(w) + 3.1²φ/(1−φ) is valid. |
| Lemma D (c_Δ = 55/Δ, pointwise) | VERIFIED | N_ij ≤ min(k_i(v), k_j(w)) ≤ Δ^{min(i,j)}. Σ_{min≤t−2} 2^{−i−j}N_ij ≤ 3Σ_{i≤t−2}(Δ/4)^i, so the 4^t/Δ^{t−1} part is ≤ 48/(Δ−4) ≤ 48.6/Δ. The k_{≤t−2} marginal corrections are ≤ 3k_{≤t−2}(v) + 3k_{≤t−2}(w), i.e. 6.06/Δ. Total 54.7/Δ ≤ 55/Δ. Audited exactly on every (root, w) pair. |
| **T_GEN (1.2): the ρ-part of \|g − x\|** (inherited, not new) | **GAP (minor, fixable)** | The exact residual from x with max(d(v,x), d(w,x)) = t+1 is 4N_{t−1,t+1} + 3N_{t+1,t−1} − 1.5N_{t+1,t} − 0.5N_{t,t+1} + 0.25N_{t+1,t+1}. I verified this identity exactly on every audited pair. So \|g − x\| ≤ c_Δ + 3ρ(v) + **4**ρ(w), not "+ 3ρ(w)": the coefficient 4 on N_{t−1,t+1} comes from the +1 weight plus the −3k_{t−1}(v) term. On true cliques, the stated 3+3 form is exceeded at 973 of 100,419 audited pairs. Fix: ErrG uses 7ρ̄_S instead of 6ρ̄_S. This affects every round since T_GEN; the numbers are in the next section. |
| Averaging, side conditions, φ-monotonicity | VERIFIED | Same as TGEN_L2. Every quoted point satisfies all side conditions. ρ_cap ≈ 1.13 at the optimal ζ\* ≈ 10^{−3.95} is below 3.1, as required. |
| Budget / claimed c_t | VERIFIED | See below. |
| t = 3 lead (10⁻⁹) | NOT CERTIFIED | As the brief says, it relies on the general-t per-root bounds at t=3, K₃ = 20.01 (hand-derived only) and θ = 1/4. With K₃=44 and θ=1/5 it fails, by the author's own run. I did not re-derive the general-t forms at t=3. |

## Budget (my code, 330 digits; normalised = 4^t·total/54)

My budget reproduces every author number to every digit printed:
- **Thresholds ε₀:** 10^−9.800 (t=4), −10.413 (5), −11.053 (6), −11.663 (7), −12.306 (8), −12.936 (9), −13.556 (10), −14.204 (11), −14.802 (12), −17.285 (16), −19.758 (20), −25.912 (30), −38.146 (50), −68.539 (100).
- **Totals at the quoted c_t:** −0.19570 (t=4), −0.049214 (5), −0.012978 (6), −4.9324e-5 (10), −4.5999e-11 (20), −3.2357e-59 (100).
- **K₃=132:** −0.16915 at t=4 and −0.046391 at t=5, as the author has. All other values are in logs7/tab7_*.log.

All quoted values (c₄=1e-11, c₅=1e-12, c₆=1e-13, c₇=1e-13, c₈=1e-14, c₉=1e-14, c₁₀=1e-15, c₁₁=1e-16, c₁₂=1e-16, c₁₆=1e-19, c₂₀=1e-21, c₃₀=1e-27, c₅₀=1e-40, c₁₀₀=1e-70) are negative under all six settings below. Worst normalised value for each setting:

| Setting | Worst normalised total |
|---|---|
| K₃=44 | −0.899 |
| K₃=132 | −0.731 |
| K₃=20.02 | |
| K5×3 | |
| MINE (my own constants) | |
| K₃=132 and K5×3 together | −0.726 |

Uniform claim c_t = 10^−(0.62t+8), 4 ≤ t ≤ 200: all 197 values of t are negative.

| Setting | Worst normalised total | At t |
|---|---|---|
| K₃=44 | −0.71606 | 21 (the author has −0.716 at t=21) |
| K₃=132 | −0.22031 | 21 (the author has −0.220) |
| MINE | −0.75726 | 19 |

**With the T_GEN (1.2) fix (7ρ̄ in ErrG):**
- Every quoted c_t is still negative. The worst is −0.729 at t=9 with K₃=132.
- With K₃=132 and K5×3 together, the worst is −0.724 at t=9.
- The uniform form: worst −0.71491 (t=21) with K₃=44, and −0.21706 (t=21) with K₃=132. No value of t fails.

**Effect of the fix on earlier rounds** (recomputed with my round-5/6 budgets, 6ρ → 7ρ):
- **TGEN_L2:**
  - Quoted c_t: t=4 gives −0.748 (−0.580 with K₃=132); t=5 gives −0.822; t=6 gives −0.881; t=10 gives −0.895; t=20 gives −0.853; t=100 gives −0.794.
  - Uniform 10^−(1.25t+7): worst −0.620 at t=5, no failures.
  - So VERDICT6 stands.
- **L2 (t=3, c₃ = 10⁻¹¹):**
  - −0.470 at 10⁻¹¹; the threshold stays at 10^−10.61.
  - The K₃ break-even drops from 126.69 to 116.5. It never survived K₃=132 (VERDICT5 already said so), and K₃=44 is still conservative against the derived 20.02.
  - So VERDICT5 stands, with the break-even updated.
- The paper's figure 126.69 should become ≈ 116.5 if the fix is adopted.

**Certified (SQRT_FREE, with the 7ρ̄ correction):**
- c₄ = 10⁻¹¹, c₅ = 10⁻¹², c₆ = 10⁻¹³, c₇ = 10⁻¹³, c₈ = c₉ = 10⁻¹⁴, c₁₀ = 10⁻¹⁵, c₁₁ = c₁₂ = 10⁻¹⁶, c₁₆ = 10⁻¹⁹, c₂₀ = 10⁻²¹, c₃₀ = 10⁻²⁷, c₅₀ = 10⁻⁴⁰, c₁₀₀ = 10⁻⁷⁰.
- Uniformly, c_t = 10^−(0.62t+8) for 4 ≤ t ≤ 200.
- All of these are robust to K₃ = 132 (also combined with K5×3).
- **t = 3 is not certified.**

## Exact audits (exact rationals; logs7/a7_*)

New `cyc` mode, which builds true distance-t edge cliques:
- G contains C_{2t+1}, plus optionally one twin vertex, pendant trees (Δ ≤ 3–4) and random chords.
- H is the cycle edges extended greedily to a t-clique, plus optional H-star deletions.
- This forces balanced edges, so B is nonempty, and pendants force D to be nonempty.

Runs:
- **True cliques:** cyc t=4, 5, 6 (seeds 41, 42, 43, 44), plus the standard round-6 families (seeds 45, 46, 47).
- **Clique-free spiders:** seeds 48, 49, 50, with only the checks that don't use the clique property (Lemma C and Lemma D low part).
- **Result: 3,061,662 clique checks plus 766,465 clique-free checks = 3,828,127 checks, 0 violations.**
- The T_GEN (1.2) finding is recorded as a counter, not a violation; the corrected 3k(v)+4k(w) form is checked.

B nonempty on true cliques at (θ, η₁) = (1/5, 1/6):

| t | Root audits with B nonempty | Roots |
|---|---|---|
| 4 | 460 | 2165 |
| 5 | 472 | 1802 |
| 6 | **649** | 2158 |

The author had 22 or 7 such cases at t=6. Across all θ ∈ {1/5, 1/10} and η₁ ∈ {1/20, 1/10, 1/6}: 2484, 2656 and 3586 at t = 4, 5, 6.
- D is nonempty at 1324, 1202 and 1668 roots (t = 4, 5, 6).
- The exact Lemma C recursion was checked 36,006 times, and f ≤ bad 46,082 times, on true cliques.

## BARRIER_4T (Proposition prop:barrier)

| Item | Verdict | Notes |
|---|---|---|
| (1) −V(h) ≤ (81/2)4^{−t}‖c‖₁ | VERIFIED | μ = 36δ_{1/4} + (81/2)4^{−t}δ₁. S_j − ∫u^j dμ = −40.5·4^{−t} for j ≤ t, and 4^{−t}(36e_k − 40.5) ∈ [20.25, 40.5]·4^{−t} for j = t+k, with e_k ∈ [27/16, 9/4]. The proof only uses h(¼) ≥ 0 and h(1) ≥ 0. Exact check for t ≤ 60, j ≤ 6t+9: 42,720 identities, 0 violations. |
| (2) high-degree tests | VERIFIED | S_j = 72·4^{−t} + (−1)^{t+1}36·2^{−t}(−½)^j for j ≥ t−1. Exact. The consequences for odd and even t follow. |
| (3) consequence (error model) | VERIFIED as a conditional statement | If the proof's bound is Σc_jS_j + E with E ≥ κε‖c‖₁, then ε < 40.5/(κ4^t). Σ_{c_j>0}c_j ≥ ½‖c‖₁ follows from h(1) ≥ 0. |
| Sharpness remark | VERIFIED; it understates | A grid-LP probe, re-checked for nonnegativity on 4·10⁵ points, gives tests c₀ − c₁u + c_t u^t − c_{t+1}u^{t+1}. Their sup of −V·4^t/‖c‖₁ is ≥ 38.82 (t=4) and ≥ 40.33 (t=6), against 27 for u^t(1−u). So (1) is essentially sharp. A ~1.4–1.5× better ℓ¹ margin exists, which could help constants, not rates. |
| Error model / scope | VERIFIED in the notes; minor GAP (wording) in the paper | The model is: formal moments S_j as the main term, a per-coefficient error ≥ κε for monomial-expanded tests, tests h ∈ ℝ[u] with h ≥ 0 on [−1,1], and the Δ→∞ formal limit for each fixed j. SQRT_FREE and TGEN_L2 are in this model: the low-root term alone is φX_m²Σc⁺ ≳ (K₃/ζ\*)ε·Σc⁺. BARRIER_4T.md and the sec:barrier4t paragraph state the limits correctly: a method barrier, not about the problem; operator-norm and non-ℝ[A] arguments not covered; poly(t) factors not excluded. |

Two overstatements in the paper:
- **Intro (line ≈100):** "Proposition (also a candidate) shows that, for test arguments of this type, the rate 4^{-t} cannot be improved." Suggested wording: "…shows that, for test arguments that compare monomial moments with S_j at a cost ≥ κε per unit of ‖c‖₁, the rate 4^{−t} cannot be improved beyond constant/poly(t) factors."
- **sec:sqf end:** "…which by Proposition is the best possible rate for this method up to the polynomial factor." This is fine if "this method" is read as the error model, but it is the remark after the proposition, not the proposition, that implies it.

Also, the sentence "Such an error arises as soon as an ε-fraction of the walk mass may lie on pairs with |x| = Θ(1)" is a heuristic about what the proof can exclude. It should be marked as such.

## Caveats
1. Several constants are still proved by hand and checked only by re-derivation and small exact audits: K₃ (44 used, ≈ 20.02 derived), DS-5 (1000tε used, ≈ 259t derived), the G4 averaging, and W(A_t) ≥ jΔ′^{t−1} − ε′Δ^t (telescoped F3).
2. The audits are small exact instances (Δ ≤ 4–5). They test the deterministic inequalities and identities, not the ε-scale asymptotics.
3. This is not a human referee's check, and nothing was formalised in Lean.
4. The audit files a7_t4_s48, a7_t5_s49 and a7_t6_s50 in logs7 are the reruns. The first spider runs flagged my own "high part exact" identity, which assumes vertex distances ≤ t+1 and so only holds on cliques; it is skipped in clique-free mode.
