# COND_2T3_PACKET — conditional ε ≥ c·2^{−2t/3}/poly(t) for expander lateral pieces (round 11)

> **Status banner (round 17, 20:52 PT).** Theorem C′ was checked against the round-16 gaps: it does **NOT** depend on (P) (overlapping-pieces Σ_K|K| bound) or (D) (C3 regularity term). Its only small-piece input is the hypothesis H_mass, a per-root union bound (pieces of one L₁(v) are disjoint), entering as K_ψtε in ψ̄ (A.7); A.1 is per root; Lemma 6.4 is used only to show insufficiency; C3 is not used; ζ is general (LATERAL inputs at cap ζ_Γ). Labels unchanged: conditional on H_exp + H_mass, numerically certified at the 11 listed t, all-t asymptotic SKETCH. See BEYOND_2T LOG 17.0.


**Status (round 11).** Theorem C′ **survived an adversarial referee pass with fixes** (NEON_E934_20.md; one interactive session against the frozen snapshot of 9b7955d). Items A.1–A.6, the A.3/A.4 constants and the budget-script fidelity: all OK, with no mathematical error found. Fixes applied this round: (1) H_exp and H_mass are now stated at the full parameter triple (ζ_Γ, c_η, c_p) of the certifying row. The referee showed neither is monotone in c_η, so the old wording "c_p from the params column" was a quantifier gap. (2) H_exp(i) now refers to A.2's reduced row set Y'*_b. This is weaker than 6.1's set, by interlacing. (3) The numerical claim is restricted to the tested t values, and the all-t asymptotic is labelled SKETCH. (4)–(5) In `cond2t3_budget.py`: an etap/e64 guard, and VERDICT9's strict caps are now enforced. The re-run reproduces every §3 quote exactly (`logs11/cond2t3_strict_*.log`). New exact audits of A.2/A.5/A.6 (`cprime_audit.py`) ran 0 violations. H_mass is essential relative to all current rooted constraints (§5, HEURISTIC). See §7.

(round 10d text follows)

**Status (round 10d).** **Theorem C′ (§1) is VERIFIER-READY (candidate).** Every input is now either verified (LATERAL_2T, VERDICT9) or re-derived by me with explicit constants (App. A). The numeric budget `scripts/lat2t/cond2t3_budget.py` certifies the contradiction at 60 digits (§3).
**Correction to round 10c.** Theorem C as stated in round 10c (hypothesis H_exp only, conclusion min(2^{−2t/3}/t, t^{−5/2}2^{−t/2})) is **not proved**, and the packet's step 6 was wrong. The mass ψ_rem of B(v) outside the large pieces enters 𝔼A (= 𝔼Σν̃μ) and 𝔼B *linearly*, so the Hölder step needs ψ_rem ≲ R_t^{−2/3} ≈ 2^{−2t/3}, not ψ_rem ≪ 1. Two parts of ψ_rem were then too big:
- (i) **Low-degree components.** The round-10c Markov bound O(η₀/η') is a constant. **Repaired** (A.1): the new bound is linear in ε.
- (ii) **Small, cycle-rich components (Escape 3).** Lemma 6.4 gives only ᾱ ≲ √(tε) + t^{5/2}2^{t/2}ε. The √(tε) comes from the diagonal of its Cauchy–Schwarz. Fed into the budget (mode `L64`), it yields ε₀ ≈ 10^{−0.40t} ≈ 2^{−4t/3}, which is **worse** than the verified 10^{−(0.31t+7)} at every t tested (§3).
So small-piece mass must be assumed. That is hypothesis H_mass, and Theorem C′ replaces Theorem C.
**Authors.** Lemmas 5.1, 6.1, 6.3 and 6.4 and Props E1-A/B are by Neon (E934-17/18/19). Lemma 5.2, Lemma P, A.1 (the low-degree mass bound), the pinned τ-term (A.2), the 𝔼Σν̃ bracket (A.5), the budget and every audit are mine. Every Neon item has been re-derived by me (App. A, App. B).

## 1. Statement
Setting: LATERAL_2T §0. Fixed values: θ = 1/5, η₁ = 1/6, a single cap ζ_Γ (G_ok := Γ), and trimming η₀ = c_η/t. L(v) = H[B(v)], and L₁(v) is its trimming at η₀ (LATERAL 4.2). Fix η' = c_p/t.
**Large piece:** a component K of L₁(v) with |K| ≥ σΔ^{t−1}, where σ := ½(½ − η')^{t−1}. So r(v) ≤ R_t := 2b_max2^{t−1}(1 − 2η')^{−(t−1)}, where b_max = 2 + 2S_δ. No degree condition is placed on large pieces.
𝓔^good is the set of directed edges (v₀, u) with v₀, u ∈ Γ and D_u(v₀), D_{v₀}(u) ≤ ¼Δ^{t−1}.

**H_exp(C, δ').** For every (v₀, u) ∈ 𝓔^good, both of the following hold.
- (i) For every large piece K'_b of L₁(u), the truncated fibre matrix B^{≤1}_b of Lemma 6.1, run in the reverse direction (u, v₀), has σ₂ ≤ C√Δ. Here B^{≤1}_b is the matrix with A.2's reduced row set Y'*_b (R'(v₀) deleted; Y'_low by L₁-degree). Since that set is contained in 6.1's, interlacing makes this weaker than the 6.1 version (round 11).
- (ii) For every large piece K of L₁(v₀), the second-smallest eigenvalue of I + N_{L₁[K]} is ≥ δ'.

Equivalently to (i) together with the Δ₀ condition, one may assume σ₂ ≤ tεΔ/√(K₀2^t). That is the weak form: no Δ₀ condition is needed.
**Parameter binding (round 11).** H_exp and H_mass are assumed with Γ, 𝓔^good, Z₀ and L₁ defined at the *same* triple (ζ_Γ, c_η, c_p) as the §3 row that certifies the budget. Neither hypothesis is monotone in c_η (NEON_E934_20 Item 8a: a bridge vertex in the band can merge two expanders, and deleting a cut can shatter a large piece).
**H_mass(K_ψ).** (1/|S|) Σ_{v∈Γ} |⋃{K : K a component of L₁(v), |K| < σΔ^{t−1}, d̄_K ≥ (½ − η')Δ}| / Δ^{t−1} ≤ K_ψ·tε.

**Theorem C′ (conditional; VERIFIER-READY candidate).** Let t ≥ 3, and let H be a t-strong clique as in LATERAL_2T with |E(H)| ≥ (3/2 − ε)Δ^t. Assume H_exp(C, δ'), Δ ≥ K₀C²2^t/(tε)², and H_mass(K_ψ). If the budget inequality (A.7) holds at (t, ε; parameters), then we reach a contradiction. Hence ε ≥ ε₀(t; δ', K₀, K_ψ), with the values in §3. In particular, at δ' = ½, K₀ = 10⁶ and K_ψ = 1, ε₀·t·2^{2t/3} ∈ [10^{−11.54}, 10^{−10.03}] for t ∈ {10, 20, 30, 40, 50, 60, 80, 100, 120, 150, 200} (the certified points; round 11), and ε₀ ≈ 10^{−8.9}·2^{−2t/3}·t^{−2.15}. This beats LATERAL_2T's verified 10^{−(0.31t+7)} for every t ≥ 50 tested (+15.0 decades at t = 200). Asymptotically ε₀ = c(δ', K₀, K_ψ)·2^{−2t/3}·t^{−O(1)} (**SKETCH**, not certified for all t).
**What the hypotheses exclude.**
- H_exp(i) excludes Escape 1 (aligned O₄-quotients). Neon's Hadamard array has σ₂ = Δ/(2√r).
- H_mass excludes Escape 3 (small cycle-rich pieces).
- Escape 2′ (Johnson-block expanders) satisfies both, at ε ≈ 2^{−t/2}/t. So the true conditional rate lies between 2^{−2t/3} and 2^{−t/2}.

**Target for external checks (round 11).** The round-11 content is at commit **5810a87162a888c781d9090b5ae30894284b6a6b**, the PR #310 branch head confirmed with `git ls-remote` at 15:37 PT on 2026-12-06. The commit that adds this line is its child and changes only this line.
**Earlier target (round 10d).** Before this round's commit, the PR #310 branch `dee/erdos934-distance-t-edge-cliques-20261205` had head **0d1832e1ad47701cdd7f54476a35e7a02bf980b5** (round 10c), confirmed with `git ls-remote` at 14:55 PT on 2026-12-06. The round-10d commit that adds this text is its child. The commit report gives its hash, and `git ls-remote` on the branch returns it.

## 2. Inputs
| item | statement | proof status | audit |
|---|---|---|---|
| V | LATERAL_2T §0–6 (UB_Γ, Lemma B, L1(e), Lemma 2.1, 4.1, 4.2, DS) | verified (VERDICT9) | — |
| 5.1, 5.2 | fibres and misses 𝓜; child balance (⋆) | re-derived / mine | 1,044,738 + 138,692 exact |
| 6.1 | reverse Step 1, with Π block-diagonal over large pieces (A.2) | Neon; audited line by line; Π modification mine | 250,161 |
| P | piece size | mine | in the 250,161 |
| 6.3(1) | ν̃_b ≤ μ_bδ_b^eff | re-derived | Neon 1,441 |
| 6.3(2) | B_T1–B_T5, B_R1, B_R2, B_tr; (3) the bound on 𝔼Σν̃μ | **re-derived by me (A.3, A.4)**; two corrections | — |
| 6.3(2)(4) | 𝔼Σν̃ ≥ ½ − N_err | **my own proof (A.5)**. Neon's bracket is replaced: its "(iv) Markov" step was not explicit | — |
| A.1 | mass of small low-degree components ≤ 4K_L2ε'/η'² + 2Λ_ℓ/η' | mine (new) | — |
| 6.4 | small-piece mass (used only to show it is insufficient) | re-derived; c₀ constant 2 → 4 | — |
| E1-A/B | Escape 1 partial refutations | re-derived (App. B) | — |

## 3. Numbers (`scripts/lat2t/cond2t3_budget.py`, logs `logs10/cond2t3_*.log`)
H_mass is assumed at η' = c_p/t, with c_p taken from the params column (c_p = 2 for t ≥ 30). The grid search runs at 40 digits; the quoted point is re-evaluated at 60 digits, with all side conditions true. "gain" is log₁₀ε₀ − log₁₀c_t^{LATERAL}, where c_t^{LAT} = 10^{−(0.31t+7)}.
| run | t | log₁₀ε₀ | log₁₀(ε₀t2^{2t/3}) | log₁₀c_t^{LAT} | gain (dec) | quoted point | 60-digit total | sides | (ζ_Γ, c_η, c_p, c₆₄, α, λ, μ) |
|---|---|---|---|---|---|---|---|---|---|
| L64 | 10 | -20.16 | -17.16 | -10.10 | -10.06 | 10^-20.17 | -2.577e-03 | True | 1e-06, 0.5, 0.5, 0.25, 0.7, 0.5, 1.0 |
| L64 | 40 | -33.17 | -23.55 | -19.40 | -13.78 | 10^-33.18 | -1.601e-03 | True | 1e-07, 0.5, 0.5, 0.25, 0.7, 0.5, 1.0 |
| L64 | 100 | -58.28 | -36.21 | -38.00 | -20.28 | 10^-58.28 | -7.480e-04 | True | 1e-08, 0.5, 0.5, 0.25, 0.7, 0.5, 1.0 |
| L64 | 200 | -98.42 | -55.98 | -69.00 | -29.42 | 10^-98.43 | -2.741e-03 | True | 1e-08, 0.5, 0.5, 0.25, 0.5, 0.5, 1.0 |
| dp01_K0e6_Kpsi100 | 10 | -13.03 | -10.03 | -10.10 | -2.93 | 10^-13.04 | -3.977e-03 | True | 1e-05, 1.0, 1.0, 0.25, 0.7, 0.5, 1.0 |
| dp01_K0e6_Kpsi100 | 40 | -20.23 | -10.60 | -19.40 | -0.83 | 10^-20.24 | -6.302e-03 | True | 1e-06, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp01_K0e6_Kpsi100 | 60 | -24.57 | -10.75 | -25.60 | +1.03 | 10^-24.58 | -5.556e-03 | True | 1e-06, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp01_K0e6_Kpsi100 | 100 | -33.10 | -11.04 | -38.00 | +4.90 | 10^-33.11 | -3.521e-03 | True | 1e-06, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp01_K0e6_Kpsi100 | 200 | -53.97 | -11.53 | -69.00 | +15.03 | 10^-53.98 | -5.054e-03 | True | 1e-07, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_a | 10 | -13.03 | -10.03 | -10.10 | -2.93 | 10^-13.04 | -5.634e-03 | True | 1e-05, 1.0, 1.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_a | 20 | -15.60 | -10.29 | -13.20 | -2.40 | 10^-15.61 | -3.834e-03 | True | 1e-06, 1.0, 1.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_a | 30 | -17.92 | -10.43 | -16.30 | -1.62 | 10^-17.93 | -5.078e-03 | True | 1e-05, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_a | 40 | -20.23 | -10.60 | -19.40 | -0.83 | 10^-20.24 | -6.713e-03 | True | 1e-06, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_a | 50 | -22.41 | -10.67 | -22.50 | +0.09 | 10^-22.41 | -1.566e-03 | True | 1e-06, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_b | 60 | -24.57 | -10.75 | -25.60 | +1.03 | 10^-24.58 | -5.745e-03 | True | 1e-06, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_b | 80 | -28.86 | -10.90 | -31.80 | +2.94 | 10^-28.86 | -1.306e-05 | True | 1e-06, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_b | 100 | -33.10 | -11.04 | -38.00 | +4.90 | 10^-33.11 | -3.581e-03 | True | 1e-06, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_c | 120 | -37.38 | -11.21 | -44.20 | +6.82 | 10^-37.38 | -3.289e-03 | True | 1e-07, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_c | 150 | -43.62 | -11.34 | -53.50 | +9.88 | 10^-43.63 | -5.634e-03 | True | 1e-07, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |
| dp05_K0e6_Kpsi1_c | 200 | -53.97 | -11.53 | -69.00 | +15.03 | 10^-53.98 | -5.064e-03 | True | 1e-07, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0 |

Runs:
- dp05_K0e6_Kpsi1: δ' = ½, K₀ = 10⁶, K_ψ = 1 (main run).
- dp01_K0e6_Kpsi100: δ' = 0.1, K_ψ = 100 (robustness). Its results are within 0.01 dec of the main run, so the dominant terms are D̂₂, Λ_ℓ and K_z, not δ' or K_ψ.
- L64: Lemma 6.4 in place of H_mass. It is worse than LATERAL by 10–29 decades, with ε₀ ≈ 10^{−0.40t} ≈ 2^{−4t/3}.

Fit to the main run: log₁₀(ε₀·t·2^{2t/3}) ≈ −8.88 − 1.15·log₁₀t, i.e. **ε₀ ≈ 10^{−8.9}·2^{−2t/3}·t^{−2.15}** for 10 ≤ t ≤ 200. The extra t-power comes from the t² in K_z and A.1. **The crossover with LATERAL_2T is at t ≈ 50** (gain +0.09 dec); at t = 200 the gain is +15.0 decades.


## 4. Gaps
None are known for Theorem C′ after the round-11 referee pass (statement-level fixes applied). A verifier should still look hardest at A.2 (block-diagonal Π inside Lemma 6.1), A.5 (the new 𝔼Σν̃ bracket) and A.6 (the Hölder averaging).
Open problems (not gaps):
- (a) remove H_mass, which needs a linear-in-ε small-piece bound;
- (b) remove H_exp(i), the Escape 1 Hadamard case (§5);
- (c) the poly(t) factor. It comes from 4K_L2t²E_Γ/c_p² in A.1 and from K_z ∝ t².

## 5. Escape 1 at t ≥ 4: status, and whether H_exp can be removed
- E1-A (s > r refuted) and E1-B (balanced r × r refuted) are re-derived (App. B).
- **Unbalanced Hadamard r × r (Neon's feasible array).** There is still no graph and no exclusion. New this round (`scripts/lat2t/e1_twin_design.py`, exact):
  - (a) **The exact array is not a graph.** Its twin class C(u) (|C(u)| = n = Δ²/r, pairwise at distance ≤ 2, all neighbours in a pool of Δ² vertices with p(v') ≡ Δ/r) violates the covering count Σ_{v'} C(p(v'), 2) ≥ C(n, 2): the left side is (Δ⁴/r² − Δ³/r)/2 and the right side is (Δ⁴/r² − Δ²/r)/2. Any realisation needs Var(p) ≥ mean(p)(1 − 1/Δ). Checked for 885 (Δ, r) pairs.
  - (b) **The local twin structure is realisable.** Transversal designs TD(k, n) (n prime) give linear spaces with replication Δ = n + 1, v = kn points (r ≈ Δ²/(kn)), and n² + k ≤ Δ² blocks (32 built, all exact). So the 2-neighbourhood twin geometry of the array exists. The global conditions (N₂(u₂) ⊆ Y_unbal(u₁), N₃(u₂) = N₃(u₁)) remain the open part. The next step is a TD-based lift at t = 4, r = 8.
  - (c) **Round 11: r ≈ 8 at t = 4 via PG(3,7)** (`e1_r8_design.py`, exact). The points and lines of PG(3,q) form twins/pool with Δ = q²+q+1, |C| = q³+q²+q+1, pool (q²+1)Δ ≤ Δ², uniform p = q+1, and every twin pair covered exactly once. At q = 7: Δ = 57, |C| = 400, pool 2850 = 0.877Δ², p = 8, r = Δ²/|C| = 8.12. Also verified for q = 2, 3, 5 (r = 3.27, 4.23, 6.16), with 0 violations. The design gets around the covering obstruction (a) by shrinking the pool to (1 − O(1/q))Δ² and raising p by about 1. No exact r = 8 linear space with uniform blocks Δ/8 and pool Δ² exists: the arithmetic search over Δ ≤ 2000 is empty. **The global lift (N₂(u₂) ⊆ Y_unbal(u₁), N₃(u₂) = N₃(u₁)) is still not achieved.** Only the 2-neighbourhood is realised. Whether the pool shrinkage changes the array's κ/β costs has not been computed.
- **Can H_exp be removed with Lemma 6.4 plus an Escape-1 exclusion? No, not with the present tools.**
  - (1) Lemma 6.4's ᾱ ≳ √(tε) floor already destroys the gain (§3, mode L64: ε₀ ≈ 2^{−4t/3}). A linear small-piece bound is needed whatever is done about Escape 1.
  - (2) Even with H_mass, removing H_exp(i) needs every large piece to have σ₂ ≤ c·tεΔ/√R_t ≈ Δ·2^{−7t/6}/t (weak form, §1). An exclusion of the exact Hadamard family (σ₂ = Δ/(2√r)) would not cover intermediate σ₂.
  - (3) H_exp(ii) (spectral gap δ') is a separate condition. Escape 1 pieces have gap 0 too, and so do near-disconnected pieces.

  So the expander hypothesis is used in two independent places, and Lemma 6.4 cannot replace H_mass.

## 6. Audits
- `lemma51_audit.py`, `piece_l61_audit.py`, `l64_trace_audit.py`: rounds 10b/c. Totals: 1,044,738 + 250,161 + 319,414 exact checks, 0 violations.
- `cond2t3_budget.py`: this round.
- `e1_twin_design.py`: this round. 885 + 32 exact checks, 0 failures.
- Neon's scripts: `neon18_audit.py` and `neon19/`.
- **Round 11: `cprime_audit.py`** runs exact audits of A.2 (block-diagonal Π, Rayleigh identity, gap bound, ΣQ_K ≤ E_flip, Σ𝓔 ≤ E_flip/λ_min, the L₁-degree lower bound, Y'_low, the cut in Z₀, 6.1(1) and 6.1(3) with per-piece s_i), A.5 (S1–S4, classes (i)–(iv), the (iii) bound, the Markov (iv) bound, the retained split, and the assembled chain) and A.6 (n_b ≤ |S∩Q|, the exact δ_bE_b identity, the two-case split, 6.3(1), the not-G bound, and Hölder per edge and averaged). Runs: t = 3 (4 seeds), t = 4 (2), t = 5 (1). Results: **0 violations**, 160–198k checks per t = 3 seed (`logs11/cp_*.log`). Worst ratios: 6.1(1) 0.5, 6.1(3) 0.058, (iv)/Markov 0.018, 6.3(1) 0.5. **Coverage limits:** on these small graphs (Δ ≤ 6) the assembled A.5 lower bound, even with steps (i)–(iii) at their bounds and (iv) at its true value, is never positive, so it is checked only vacuously. A.6 case 1 never triggers. The t = 4/5 families give few pieces (s_i = 1 only). The step-level inequalities are the non-trivial content.
- **Round 11: `hmass_probe.py`.** It finds no small high-degree pieces in any small instance (t = 3, 4), because σΔ^{t−1} < 2 there. So H_mass cannot be probed empirically at this size.
- **Round 11: referee** NEON_E934_20.md, with its scripts in `scripts/neon20/`.

---
## 7. Round 11: referee outcome, H_mass attack, Escape 1 lift
**Referee (NEON_E934_20, adversarial, frozen 9b7955d snapshot).** Verdict: SURVIVES WITH FIXES. All five fixes are applied (Status block).
- A.2 OK. A footnote: |Y'_low| ≤ 12(K_sB+K_U+K_z)ε'Δ^{t−1}/q already holds, so the constant 24 is valid but loose.
- A.5 OK (S1–S4, constants 19/292/38/32, J ≥ ¾Δ, exact single classification).
- A.6 OK (Hölder exponents, r ≤ R_t, the not-G ≤ 4B̄, Jensen direction).
- A.1/A.3/A.4/γ/D̄^sum OK.
- Budget fidelity OK: all 11 quotes reproduce, and VERDICT9's strict caps hold (Sdcap ≤ 0.0043, om1 ≤ 0.030, bal ≥ 0.48). The strict-mode re-run (`logs11/cond2t3_strict_dp05_K0e6_Kpsi1.log`) gives the same ε₀ at every t. The t = 4 and t = 8 crash is fixed: ε₀ = 10^{−11.70} and 10^{−12.55}, both worse than LATERAL.
- Global logic: the hypotheses are non-vacuous (Escape 2′ with Ramanujan pieces satisfies both). The Δ₀ condition and 1/Δ ≤ 2ε are both lower bounds on Δ, so they don't conflict. The parameter-binding gap is fixed (§1).

**H_mass attack (task 2): no proof and no graph counterexample. H_mass is essential relative to current tools (HEURISTIC; Neon Item 8b, with the arithmetic re-checked by me).**
- Per-root collision cost: a small piece of size c₀(Δ/2)^{t−1} costs κ ≈ (1 − c₀)2^{−(t−1)} per vertex for each piece through x. Lemma 4.3 then gives only ρm ≲ 2^t·tε (ρ = density of small-piece vertices, m = pieces per vertex).
- The LATERAL §4–5 L¹/L² bounds give ρm ≳ α²/ε. Combining the two gives the sharpest rooted ceiling, α ≲ 2^{t/2}√t·ε. That is linear in ε, but with a 2^{t/2} factor.
- Lemma 6.4 (α ≲ √(tε)) is matched exactly by evenly spread model configurations (A: m = t; B: m = α/ε). Its Cauchy–Schwarz is tight on them.
- In the C′ regime ε ≥ 2^{−t} (t ≳ 130 along §3), α ≡ √(tε) is consistent with every known rooted constraint.
- Even the ceiling 2^{t/2}√t·ε fed into Hölder gives only ε ≪ 2^{−7t/6}/√t, which is worse than 2^{−t}. Beating 2^{−t} needs ψ̄ ≲ 2^{ct}ε with c < 1/3.
- **Conclusion:** H_mass cannot be removed by any combination of the current rooted constraints. A new cross-root, non-rooted constraint is needed. These are model configurations (rooted-constraint arrays), not graphs, so this is not a counterexample to H_mass itself.

**Escape 1 lift (task 3):** §5(c). The PG(3,7) local twin geometry is exact at r = 8.12. The global lift is still open.

## Appendix A. Constants of Theorem C′ (all re-derived by me; the notation is that of NEON_E934_19 §2 unless redefined)
Normalisation: |X(u)| ≥ ¾Δ^{t−1} on 𝓔^good, j ≥ qΔ, Σ_bν̃_b ≤ ⅔.
Averaging factor: γ := Δ|S|/|𝓔^good| ≤ 1/(q(1 − φ) − φ − 8D̄^sum). This is my version. It uses Σ_Γ deg ≥ q|Γ|Δ and needs no total edge count; Neon's form assumed one.
- D̄^sum := 2(t−1)ε + (1 + K_ω + K_S)E_Γ. **No /q here.** That is correct: Σ_u D_u(v₀) ≤ j(t−1)Δ^{t−2} + (1+K_ω+K_S)ε'Δ^t (LATERAL §5, the line before d̄). LATERAL's d̄ carries /q only because it divides by jΔ^{t−1}. This resolves my round-10c query.
- An edge average of a root quantity f(v₀) or f(u) is ≤ γ·(1/|S|)Σ_Γ f. Of D_{v₀}(u)/Δ^{t−1}, it is ≤ γD̄^sum.

**A.1 Low-degree small components (mine; replaces the round-10c "O(η₀/η')").** Let M ⊆ V₁(v) be the union of the components with d̄_K < (½ − η')Δ, and let m := |M|/Δ^{t−1}. Then Σ_{y∈M}(½Δ − deg_{L₁}y) = Σ_K|K|(½Δ − d̄_K) ≥ η'Δ|M|. Pointwise,
  ½Δ − deg_{L₁}(y) ≤ δ(y) + ℓ(y) + |N(y) ∩ Z₀|, with ℓ := Δ − m − deg_L ≥ 0.
This uses m − ½Δ ≤ w − ½Δ ≤ δ + (j − Δ)/2 ≤ δ, and deg_L ≤ Δ − m (LATERAL 4.2(1)). The three terms are bounded as follows:
- Σ_B ℓ = |B|Δ − Σm − 2E(L) ≤ (2S_δ + d₂ + 2ε + (5 + 2K_U)ε')Δ^t, by Lemma B, S4′ and #unbal.
- Σ|N(y) ∩ Z₀| ≤ ΔK_zε'Δ^{t−1}.
- Σ_M δ ≤ √(|M|·K_L2ε'j²Δ^{t−1}).

So η'm ≤ √(K_L2ε'm) + Λ_ℓ with Λ_ℓ := 2S_δ + d₂ + 2ε + (5 + 2K_U + K_z)ε', hence **m ≤ 4K_L2ε'/η'² + 2Λ_ℓ/η'.** This is linear in ε. The trimming η₀ is now free (K_z ∝ 1/η₀² stays O(t²)).

**A.2 Reverse Lemma 6.1(3) with Π pinned (the τ item).** At root v₀, take Π := ⊕_K Π_K over the large pieces K of L₁(v₀). Here Π_K is the bottom eigenvector of I + N_{L₁[K]}, with h_w := D₁^{1/2}g_w using L₁-degrees. By Rayleigh and H_exp(ii),
  Σ_w Σ_K ‖(I − Π_K)h_w|_K‖² ≤ Σ_w Σ_K Q_K(g_w)/δ' ≤ E_flip(v₀)/δ' ≤ 4ε'_{v₀}Δ^{t+1}/(θqδ')   (Lemma 4.1).
**So Σ_i𝓔_i ≤ 4ε'_{v₀}Δ^{t+1}/(θqδ').** This removes τ: no α', no lower bound on E(L) and no constant e are needed. If the τ-form is wanted, τ ≤ 4ε'/(θq²e_Lδ') with e_L = 1 − 2ε − (5 + 2K_U)ε' (S4′ and #unbal).
Lemma 6.1 needs two adjustments:
- Y'*_b := K'_b ∩ Y(u) ∩ B(u) ∩ B(v₀) ∖ (Y'_low(v₀) ∪ R'(v₀)), with Y'_low defined by deg_{L₁(v₀)} < j/4. Then |Y'_low| ≤ 24(K_sB + K_U + K_z)ε'Δ^{t−1}/q: deg_{L₁} < j/4 ⇒ s + unb > j/24 or |N ∩ Z₀| > j/24.
- The rank of ĝ_w|_{Y'*_b} is ≤ #(large pieces of L₁(v₀)) ≤ R_t.

The cut term is e_{L(u)}(Y'*_b, Z_u ∖ K'_b) ≤ Δ|Z₀(u)|, because L(u)-neighbours outside a component of L₁(u) lie in Z₀(u).
Write Ξ := 64√2σ₂√((R_t+1)|Z_u||Y'*|) + 64𝓜(u, v₀) + 64·cut + 32Σ𝓔/j + 32Σ_{B(v₀)}(δ² + def²)/j. Then Σ_bΣ_{y∈Y'*_b}‖f_y + h_b‖² ≤ 4Ξ, and with η̂ := Ξ/(jΔ^{t−1}), averaged over the edges,
  η̂̄ ≤ 64√2√((R_t+1)y_max)·tε/(q√K₀2^{t/2}) + (64/q)(γD̄^sum + 2γD̂₂ + s_maxZ_S) + 64K_zγE_Γ/q + γE_Γ(128/(θq³δ') + 32(K_L2 + K_S/q²)).
- 𝓜(u, v₀) = ΔD_{v₀}(u) + 2d₂(v₀)Δ^t + ΔΣ_{B(u)}ζ, by swapping Lemma 5.1.
- I use Σdef² ≤ ΔΣdef ≤ K_Sε'Δ^{t+1}, i.e. K_S/q². Neon's (2/3)K_S/q used def ≤ (2/3)j, which I could not confirm.
- y_max = b_max − ¾.

**A.3 Lemma 6.3(2), terms T1–T5 and R1–R2 (re-derived; they agree with Neon except where marked).**
- δ_bE_b = Σ(|Ch_X^{≤1}| − |Ch_Y^{≤1}|) + Σ‖f_y + h_b‖²/(2j) − (1/j)Σ⟨h_b, φ^{≤1}⟩, an exact identity.
- On Z_u, φ_u^{≤1} = |Ch_X^{≤1}| − |Ch_Y^{≤1}| exactly, and |φ^{≤1}_w − φ_w| ≤ e_del per coordinate. Hence the truncation costs ≤ e_del per z in both T1 and T3. Both are covered by T5 = 2E_b^{−1}Σe_del.
- B_T1 = (16γ/(3q))(C52E_Γ + 8ζ_ΓZ_Γ + 8D̂₂), and B_T3 = B_T1/q.
- B_T4 = 128ε²/q² + 16γD̄^sum/q² + 32γφ/q. The U_miss count is ≤ Σ_w D_{v₀}(w).
- B_T5 = (64γ/(3q))((K_S + K_B)E_Γ + D̂₂), using Σ_B exc ≤ (K_S + K_B)ε'Δ^t + d₂Δ^t.
- B_R1 = 16γK_L2E_Γ/(3q), using Σδ² ≤ K_L2ε'j²Δ^{t−1} (LATERAL §0, the j² form). B_R2 = 16B_R1, using E_b^Y ≤ 4E_b and at most Δ parents per y.
- **B_T2^(1) = (8/(3q))η̂̄ + (8/(3q))Y_ex**, with Y_ex := λ_C + γ(D̂₂ + D̂₃) + 2γψ̄ + 24(K_sB + K_U + K_z)γE_Γ/q. These are the exclusions Y∖B(u), Z₀(u) ⊆ R'(u), Y'_low(v₀) and R'(v₀). There is no separate cut term, because children of z ∈ K'_b in B(u) lie in K'_b ∪ Z₀(u).
- Two-case split (my check): if E^Y < E/2, then ½ < T1 + T5/2. Otherwise (2/j)(|Q_b| − j/2)^+ ≤ 2T2 + R2, via |Q_b Δ S(y)| = ‖f_y + h_b‖²/4. Either way δ^eff ≤ 3T1 + 3T2 + T3 + T4 + 3T5 + R1 + R2. The weighted Cauchy–Schwarz with weights (3,3,1,1,3,1,1) gives the factor 13. So
  **B̄ := 13(3B_T1 + 24B_T2^(1) + B_T3 + B_T4 + 3B_T5 + B_R1 + B_R2)**,
  using Σν̃T2² ≤ 8Σν̃T2 and Σν̃T5² ≤ B_T5.
- ν̃ ≤ 4ν̃(δ^eff)² for δ_b > ½, so Σ_{b∉G}ν̃ ≤ 4B.

**A.4 The 𝔼Σν̃μ bound (re-derived).**
- μ_b ≤ (2/j²)f_yᵀC_Xf_y + (2/j)‖f_y + h_b‖², since ‖C_X‖ ≤ j.
- Case E^Y ≥ E/2: ν̃μ ≤ (4/(j³|X|))Σ_pairs f_yᵀC_Xf_y + 8ν̃T2.
- Case E^Y < E/2: μ ≤ 1 < 4(T1 + T5/2)² ≤ 8T1² + 2T5².
- Each y has ≤ (½ + η₁)j = ⅔j parents, so Σ_bΣ_pairs f_yᵀC_Xf_y ≤ ⅔j|Y|tr(C_XC_Y).
- tr(C_XC_Y) ≤ j + Σ_off C²/(2α_Xα_Y), which is exact. Here 2α_Xα_Y ≥ 3(b_min − 1)/(2b_max²) and |Y|/|X| ≤ (4b_max − 3)/3.

So **Ā := (8(4b_max − 3)/9)B_tr + 8B_T2^(1) + 8B_T1 + 8B_T5**, with B_tr = 2ε/q + γUB_Γ/(2α_Xα_Y·q²). UB_Γ is LATERAL's UB evaluated with G_ok := Γ.

**A.5 The 𝔼Σν̃ bracket (my own proof; replaces Neon's (4)).** We have Σ_bE_b = #retained edges from X(u) into ⋃_b Z_b^good, where Z_b^good := {z ∈ Z_b : π(z) ∈ Q_b, |Ch_X^{≤1}(z)| ≥ Δ/4}. Retained edges from X(u) into A^{(1)}_{t−1}(v₀) number ≥ Σ_X(|S(x)| − miss(x)) (Lemma 6.2(1)), and Σ_X|S(x)| ≥ (j/2)|X| − √(|X|K_L2ε'j²Δ^{t−1}) − Σ_X def. From this subtract the following:
- (i) z ∈ A^{(1)} ∖ Z_u: there are ≤ D_{v₀}(u) of them, since |A^{(1)} ∖ Z_u| ≤ |N_{t−1}(v₀)| − |Z_u|.
- (ii) z ∈ R'(u).
- (iii) z ∈ Z_b with π(z) ∉ Q_b and ≥ Δ/4 children in Y'*_b. There are ≤ Σ_y‖f_y + h_b‖²/Δ of them, since |S(y) ∖ Q_b| ≤ ‖f_y + h_b‖²/4. Their edges number ≤ 4Ξ.
- (iv) the remaining z. Here |Ch_X^{≤1}| < Δ/4 or |Ch_Y^{≤1} ∩ Y'*_b| < Δ/4. Since n_z = J − g and |Ch_X| − |Ch_Y| = φ_u, and q ≥ ¾, either case forces g + |φ_u| + 2e_del (+ 2excl) > Δ/4. Markov with thresholds Δ/12 (resp. Δ/16, Δ/32) gives ≤ 19Σg + 292Σφ_u²/Δ + 38Σe_del + 32ΔY_excl edges.

Dividing by j|X| ≥ ¾qΔ^t and averaging:
  **N_err = √(4K_L2γE_Γ/3) + (4/(3q))[39((K_S + K_B)γE_Γ + γD̂₂) + γD̄^sum + γψ̄ + 19γD̂₂ + 292Φ₂ + 32Y_ex] + (16/3)η̂̄**,
  with Φ₂ := C52γE_Γ + 8ζ_ΓγZ_Γ + 8γD̂₂. Then **N̄ := ½ − N_err ≤ 𝔼Σν̃.**
The √ term is harmless: it only has to be ≪ 1.

**A.6 Hölder.**
- Pointwise, ν̃ ≤ (ν̃μ)^{2/5}(ν̃(δ^eff)²)^{1/5} because ν̃ ≤ μδ^eff.
- Hölder over b ∈ G with exponents (5/2, 5, 5/2 on the constant 1) gives Σ_Gν̃ ≤ r^{2/5}A^{2/5}B^{1/5}.
- Over the edges, E[r^{2/5}A^{2/5}B^{1/5}] ≤ R_t^{2/5}(EA)^{2/5}(EB)^{1/5}, and E Σ_Gν̃ ≥ N̄ − 4B̄.

**A.7 Contradiction inequality.**
  N̄ − 4B̄ > R_t^{2/5}Ā^{2/5}B̄^{1/5},
with ψ̄ := K_zE_Γ + [4K_L2E_Γ/η'² + 2(2K_SδE_Γ + D̂₂ + 2ε + (5 + 2K_U + K_z)E_Γ)/η'] + K_ψtε.
Side conditions: L > 0, η₀ − ζ_Γ/2 > 0, c₀ > 0, γ > 0, e₁ > 0, b_min > 1, q ≥ ¾, and LATERAL's UB inputs (θ, ζ ≤ 1/20, η₁, ε ≤ 1/216000, b_min ≥ 1, λ_C, z₀ < ζ). Every one of them is checked by the script.

**A.8 Lemma 6.4 (re-derived; used only to show insufficiency).** I agree with Neon's proof, with one constant fixed. D^{t−2}/(Δ/2)^{t−1} = (1 + 2η₀)^{t−2}·2/Δ ≤ 4(1 + 2η₀)^{t−2}ε, so **c₀ = ½(1 − 2η')^{t−1} − 4(t−2)(1 + 2η₀)^{t−2}ε** (Neon wrote 2). The rest checks: the Ξ(η) terms, the 2/3 + 1/3 split, and the normalisation by |S|²Δ^{4t−4}2^{−(2t−2)}. The diagonal term b_max(1 + 4η)^{t−1}s_max(D̂₂ + φ) inside ᾱ² is what forces ᾱ ≥ √(tε)-scale.

## Appendix B. E1-A and E1-B (re-derived)
**E1-A.** Correct as an averaged statement over u₁.
- The walks w₁ ⇝ z₁(x) − x − z₂(x) are non-backtracking because T(u₁) ∩ T(u₂) = ∅. They are distinct, and there are ≈ ½Δ^{t−1} of them.
- By alignment, z₂ lies below W_{u₂,d}, so there are ≤ Σ_{i ∋ u₁}|P_i|Δ^{t−2}/s endpoints.
- κ̂(w₁) ≥ Exc/Δ^{t−1}, because #NB walks ≤ ΔΔ'^{t−2}.
- With |P_i| ≤ Δ and an average of r/2 pieces containing u₁, this gives Neon's κ ≥ ½(1 − r/s)^+ − O(tε + ψ). With |P_i| ≈ j/2 one even gets ½ − r/(4s).
- Walks from x outside the pieces must be dropped, which costs ψ.

**E1-B.** Correct: f(x) = (x + 1)(x − γ) ≤ 0 on [−1, γ], ΣC = ‖F1‖²/|B| ≥ 0, and tr C² ≥ j²/rank. The "Consequence" paragraph after it (twin blocks with C = +1 ⇒ refutation of balanced aligned quotients) is a heuristic application, not part of the proposition.
