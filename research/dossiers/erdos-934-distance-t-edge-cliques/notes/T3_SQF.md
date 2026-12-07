# T3_SQF.md: the SQRT_FREE argument at t = 3 — c₃ = 10⁻¹⁰ INDEPENDENTLY AI-VERIFIED; c₃ = 10⁻⁹ verified only CONDITIONAL on Lemma K3 at θ = 1/4 (not peer reviewed)

> **Status update (round 9):** independently AI-verified in round 8 (verify/VERDICT8.md, ACCEPT). c₃ = 10⁻¹⁰ is now the paper's main t=3 theorem; 10⁻⁹ is a separate verified statement conditional on Lemma K3 (K₃ = 20.01) at θ = 1/4. Prose typo Σ|c_j| fixed (3, not 2.875).


**Status (current):** c₃ = 10⁻¹⁰ is independently AI-verified (VERDICT8, round 8; and again by a second Neon lane at commit e6169177, see AI_VERIFICATION_LOG below). c₃ = 10⁻⁹ is verified only conditional on Lemma K3 (K₃ = 20.01) at θ = 1/4. This is AI verification, **not peer review**. *Original status at writing (2026-12-06 PST): CANDIDATE.* Neon review E934-15: **ACCEPT-WITH-FIXES**; the fixes are applied (see the end of this file).

**Claim (candidate).** For every graph G with maximum degree at most Δ,
  ω(L(G)³) ≤ (3/2 − 10⁻¹⁰)Δ³.
This improves the verified 10⁻¹¹ (L2.md, VERDICT5) by one order. Budget at ε = 10⁻¹⁰ (θ = 1/5, η₁ = 1/6, K₃ = 44): **−1.087** (formal value −81/64 = −1.266), threshold ε₀ = 10^-9.10. With the proved K₃ = 20.01 (Lemma K3, already in the paper with its derivation) the threshold is 10^-8.77, a full order above 10⁻¹⁰. Robustness at 10⁻¹⁰: K₃ = 60.03 → −1.029, K₃ = 132 → −0.772, DS(5)×3 → −1.083. All include Err_G with 7ρ̄ (Remark rem:rho7) and c_Δ = 55/Δ.
**Lead only (not claimed):** 10⁻⁹ gives −0.50 (θ = 1/5) and −0.71 (θ = 1/4) with K₃ = 20.01. With K₃ = 44 it fails at θ = 1/5 but gives −0.115 at θ = 1/4 (−0.079 with DS(5)×3). It fails with K₃ = 60.03. So it is not robust.

## What was done
The SQRT_FREE argument (notes/SQRT_FREE.md, verified for t ≥ 4 in VERDICT7) was run at t = 3. It consists of TGEN_L2 (soft balance, S = V(H), per-root ζ_v, fixed θ) plus Lemmas A–D. The test is the verified t = 3 test ĥ₃(u) = (1−u²)(u−¼)², c = (1/16, −1/2, 15/16, 1/2, −1), instead of h_t^o, which is stated only for odd t ≥ 5. Every general-t ingredient was re-checked at t = 3:

| ingredient | t = 3 check |
|---|---|
| Targets | a_k = 1/3 + (2/3)(−1/2)^k: τ_N = a₂ = 1/2, τ_B = a₃ = 1/4, x_N = 3/2, x_B = −3/4. These are exactly L2.md's class targets (L3.2), and the formal moments are S = (36, 9, 2.25, 0.5625, 1.40625). The bounds below reproduce S at ε = 0. |
| D-set (TGEN_L2 G4) | d(v) ≤ Σ_{m=1}^{t−3}(…) is an empty sum, so D = ∅ and d̄ = 0. This is exactly L2.md's "D = ∅" (L4.4). Audited: T5_Dset at every t = 3 root. |
| Lemma A (ω linear) | Level-t argument with no t-dependence. Audited (A_qsum, A_W). |
| Lemma B (identity, L², S_δ, B5) | No t-dependence except the (t−1)ε terms in d₂, d₃ (2ε, 4ε at t = 3). Audited (B_identity exact, B_qdelta, B_edge_d2, B_L2, B_Bhi). |
| Lemma C (recursion h_k = Ph_{k−1} + u_k + b_k on G-edges) | Runs for k = 1, 2, with (t−1) = 2 in ‖h^b‖₁, Σbad and rem. Exact recursion audited at every k (C_recursion), and m ≤ d_A ≤ w. |
| Lower side −Σ(a−τ) (TGEN_L2 G5 (3.4)) | The non-class levels ≤ t−2 = {0, 1} have 1 + Δ ≤ 1.01Δ vertices, which gives the 1.01/Δ term. L2.md's t = 3 form (1.5ρ + R₂ + 2/Δ + Lw/2) is sharper in ρ; the general form is used here, which is conservative. |
| e_P (bad steps) | e_up ≤ Δ|N₁| ≤ Δ² = Δ^{t−1}. The other pieces have no t-dependence. Audited (T4_*). |
| Per-root M₀, M₁ (edge lemma), M₂ = M_{t−1}, M₃ = M_t, M₄ = M_{t+1} | The derivations are t-generic. M₁: one lateral step at level ℓ ∈ {1, 2}, giving (t−1)ζ = 2ζ. M_t: (A³)_{vy} = w + r on B. M₄: (A⁴)_{vw} ≥ Σ_{y∈N(w)∩B} m(y), since D = ∅, as in L2.md L4.4. Envelope \|x\| ≤ 6 + λ_C from the identity x = 3(a−κ₂(v)) + 3(a−κ₂(w)) + 3a + κ₂(w) + κ₃(w), audited (X_upper, X_lower). |
| Signs | c₀, c₂, c₃ > 0 take upper bounds; c₁, c₄ < 0 take lower bounds (same pattern as odd t). |
| Lemma D (c_Δ = 55/Δ) | The sums over i ≤ t−2 = 1 give (3 + 2/(Δ−2))(Δ/4)/(1−4/Δ)·64/Δ² ≤ 48.71/Δ for Δ ≥ 324, and the marginal corrections are 6·1.01/Δ since k_{≤1} = 1 + Δ ≤ 1.01Δ. So Lemma D holds at t = 3 as stated. |
| Err_G | Σ\|c_j\| = 3 (erratum, round 9: the prose said 2.875; the code always used 3, VERDICT8), (6.2 + X_m)(55/Δ + 7ρ̄_S), with the 3ρ(v) + 4ρ(w) form of (1.2). |
| Globalisation | Lemma DS is stated for t ≥ 2. K₃: 44 (hand, all t) or 20.01 (Lemma K3, t = 3, in the paper). DS(5): 1000t = 3000 ≥ the t = 3 constant 2000 used in L2. Small Δ: DS(1) gives Δ ≥ 1/(2ε), and the budget uses 1/Δ ≤ 2ε. |
| Side conditions | (1−θ)(1−ζ*) ≥ 0.737, ζ* ≤ 1/20, η₁ ≤ min(2θ, 1/6), λ_C ≤ 0.1, S_δ,cap ≤ 0.05, bal_pos, ω_cap ≤ 1, ε ≤ 1/216000, ρ ≤ 3.1, ζ₀ < ζ*, 1/Δ ≤ 1/324. All hold at the quoted points. |

## Exact audits at t = 3 (scripts/sqf3/sqf3_audit.py)
The SQRT_FREE audit, which includes every TGEN_L2 check, was run with t = 3 families: Odd graph O₄, PG(2,2) and PG(2,3) incidence graphs, C₇ blow-ups, Petersen, plus random subgraphs and perturbations, random regular graphs and greedy t-cliques.
- seed 41: 405 instances, 1,243,447 checks, 0 violations;
- seed 42: 706 instances, 2,243,949 checks, 0 violations.
In total 3,487,396 exact checks with 0 violations. B is nonempty at 9,003 audited roots, so the Lemma A–C checks are exercised.

## Scripts and logs
scripts/sqf3/: sqf3_budget.py (the SQRT_FREE budget with the t = 3 test; general-t formulas at t = 3), table3.log, robust3.log, audit3_s41.log, audit3_s42.log.

## Caveats
- The per-root and Lemma C derivations are the general-t ones, verified for t ≥ 4 (VERDICT6/7). Their t = 3 instance is checked here by re-reading each step (table above) and by exact audits; it has not been independently verified.
- K₃ = 44 is hand-derived (Lemma K3 proves 20.01 at t = 3). The quoted 10⁻¹⁰ holds with either, and with K₃ = 132.

## Neon review E934-15 (round 8; AI review, not independent verification)
**Verdict: ACCEPT-WITH-FIXES.**
- Every ingredient was checked at t = 3: test signs, targets, D = ∅, DS / K_OUT, Lemma A, Lemma B (B5 at t = 3), Lemma C at k = 1, 2 on G-edges, M₀–M₄, Lemma D (direct t = 3 enumeration gives 46.57/Δ < 55/Δ) and the 7ρ̄ term. All are OK.
- Its independent 300-digit rerun (/var/tmp/e934neon15) reproduces every total in table3.log and robust3.log.

Fixes, all applied:
1. The 10⁻⁹ wording: it also gives −0.115 with K₃ = 44 at θ = 1/4.
2. The review-status wording (this section, plus a citation in sec:sqf3).
3. Audit scope in the paper narrowed: sqf3_audit.py does not audit Lemma D, the M₁ edge lemma, or f ≤ bad/Δ².
4. scripts/sqf3 added to sec:audit, and the candidates added to sec:limits.
5. sqf3_budget.py now prints norm with denominator 81 at t = 3 (was 54; cosmetic, TOTAL unaffected), and the default t is 3 in both scripts.

Upstream note, not changed because that file is verified: SQRT_FREE.md L147 prose says 6ρ̄; the scripts use 7ρ̄ (Remark rem:rho7).
Full report: notes/NEON_E934_15.md.


## AI_VERIFICATION_LOG
- **Round 37 (2026-12-07): independent AI verification, not peer review.** Bossman's second Neon lane checked the round 8/9 constants at commit e6169177; that verdict still applies at the current head (R-D board msg_2203b707-..._31).
  - **T3_SQF:** c₃ = 10⁻¹⁰ PASSES, including the stress tests. c₃ = 10⁻⁹ PASSES but still depends on Lemma K3 at θ = 1/4.
  - **LATERAL_2T:** c₃ = 10⁻⁸ PASSES. The per-t bound PASSES for t = 3..200; beyond t = 200 there is only a sketch.
  - 171,005 exact checks found 0 violations. The mpmath/numpy/networkx scripts could not run in that lane, so those checks were not reproduced there.
  - Addendum (board thr_be5268d2 _9): 33/33 SHA256SUMS OK, run_all --full ALL PASS, and a 2,081,032-check adversarial audit with 0 violations. adv_audit.py was not present on dominic, so that count rests on the verdict text. **c₃ = 10⁻¹⁰ is therefore twice independently AI-verified (VERDICT8 + Neon lane 2).** The 10⁻⁹ statement is thin: it fails at K₃ = 132, break-even is near K₃ ≈ 48.7, and it needs DS-3 ≤ 20.01 (Lemma K3) at θ = 1/4.
