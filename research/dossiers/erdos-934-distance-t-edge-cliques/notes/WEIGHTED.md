# WEIGHTED.md: Krein test on all of V(H), with per-root weights (t = 3)

**Status: INDEPENDENTLY AI-VERIFIED, not peer reviewed** (verify/VERDICT4.md, 2026-12-06: every item VERIFIED, ε₀ = 10^-16.5422 reproduced, c₃ = 10⁻¹⁷ survives tripling the DS-3 constant). Previously CANDIDATE. Written 2026-12-06 (PST). Builds on T_STABILITY.md (independently AI-verified, not peer reviewed; VERDICT.md and VERDICT2.md) and on GLOBAL_S.md / Lemma DS.

**Result (candidate).** ω(L(G)³) ≤ (3/2 − c₃)Δ³ with **c₃ = 10⁻¹⁷**.
- Budget root ε₀ = 10^{−16.54}. At ε = 10⁻¹⁷ the averaged Krein bound is −0.375 < 0 (weighted_budget.py, θ = 1/5).
- Neon review E934-8 (ai_reviews/E934_8.md): no fatal gap. It found two fixable gaps, both now fixed (W4(f), W8), and an improvement of the ε′ factor from 1.5 to 1, now adopted (W1). Its independent re-implementation reproduced the pre-fix ε₀ = 10^{−16.679}.
- The current independently AI-verified value is c₃ = 10⁻³⁶ (ζ = ε^{0.832}); the earlier candidate was 10⁻³⁵.
- So this is a gain of about 19 orders of magnitude.
- The targets set for this round were 10⁻¹⁵ and then 10⁻¹¹. Neither is reached; see §W8 for the exact blocker.

## W0. What changes relative to T_STABILITY.md
T_STABILITY runs the Krein/Schur test on a core C := {v : deg_H v ≥ (1−ζ)Δ} with one global ζ, and pays three costs for the cut-off:
- the "bad" vertices (β₀ = 44ε/ζ, the b_i terms);
- the global ζ;
- the √ζ inside ε′ = ε + 1.5√ζ (from θ = √ζ).

This note removes all three.
- **S := V(H).** The test K4(S) := tr((G_ψ∘G_ψ)h(A_S/Δ)) ≥ 0 holds for every vertex set S, because ‖A_S‖ ≤ Δ. (h ≥ 0 on [−1,1]; Schur product theorem.) So K4(V(H)) ≥ 0.
- **Per-root defect** ζ_v := 1 − deg_H(v)/Δ for each v ∈ S. So j_v ≥ (1−ζ_v)Δ ≥ (1−ζ_v)J.
- **Fixed A\*-threshold θ = 1/5** for every root, instead of θ = √ζ.
- **Roots are split.** The good roots Γ := {v ∈ S : ζ_v ≤ ζ\*} get the full T_STABILITY analysis with their own parameters. The low roots Λ := S∖Γ get a trivial bound. ζ\* is a free parameter: the budget picks ζ\* = 2.0·10⁻⁹ at ε = 10⁻¹⁷.
- Bad := S∖S = ∅. Hence **b_1 = b_2 = b_3 = 0** at every root.
  - The D-set of (4.4) is also empty: z ∈ A_2 has a parent in A_1 = N_H(v) ⊂ V(H) = S.
  - In C8/C13, z ranges over N_H(y) ∩ A_2 ⊂ S.

## W1. Lemma S′ with fixed θ (per root)
Statement: at any root v with j = deg_H v ≥ 1, for every θ ∈ (0,1),
  |E(H)| ≤ L(j) − Def′ + Err,  where Err ≤ |E_H(A′)|·(J−j)/(J−(1−θ)j).
This is the generalized master inequality of GLOBAL_S.md, audited by gen_audit.py at θ ∈ {0, 1/10, 1/4} and here additionally at θ = 1/5.

Proof of the per-root ε′:
- The map J ↦ (J−j)/(J−(1−θ)j) is increasing (its derivative has the sign of θj > 0).
- With J ≤ Δ, the factor is at most ζ_v/(θ(1−ζ_v) + ζ_v) ≤ ζ_v/θ. [WA1b checks the exact inequality (J−j)/(J−(1−θ)j) ≤ (Δ−j)/(θΔ).]
- **|E_H(A′)| ≤ JΔ′² ≤ Δ³** (Neon E934-8 §1.2). Every edge a₁a₂ ∈ E_H(A′) has x + y ≥ j, which gen_audit asserts. So |E_H(A′)| ≤ Σ_{edges}(x+y)/j = (1/j)Σ_{a∈A′}q(a)w(a) ≤ (J/j)W(A′) ≤ (J/j)·jΔ′² by F3. [WA1c.]
  GLOBAL_S used the weaker |E_H(A′)| ≤ |E(H)| ≤ 1.5Δ³.
- Hence Lemma S′ holds at v with

  **ε′_v := ε + ζ_v/θ = ε + 5ζ_v  (θ = 1/5).**

The constants of S1′–S6′ need only (1−θ)(1−ζ_v) ≥ 0.737. That is the δ′_\* ≥ 0.143W(A\*) step and the 0.36 factor in S4′. It holds for θ = 1/5 whenever ζ_v ≤ 0.078; good roots have ζ_v ≤ ζ\* ≈ 10⁻⁹. Nowhere else does θ enter (GLOBAL_S lines 29–34).

## W2. Good roots: the T_STABILITY inputs, per root
For v ∈ Γ set η_v := ε′_v^{1/3}. The side conditions of Corollary S′(ζ) and of T_STABILITY are:
- η_v ≤ 1/60;
- 3.5ε′_v + 1.4ζ_v ≤ 0.2η_v;
- ζ_v ≤ 1/20.

All three hold for every v ∈ Γ once η_cap := (ε + 5ζ\*)^{1/3} ≤ 1/60:
- since ζ_v ≤ ε′_v/5, we have 3.5ε′_v + 1.4ζ_v ≤ 3.78ε′_v ≤ 0.2ε′_v^{1/3} as long as ε′_v ≤ 0.012;
- the budget asserts this at the cap and at ζ = 0; the left side is increasing in ε′.

Then (2.1)–(2.3) of T_STABILITY hold at v with (ε′_v, η_v, ζ_v) and b ≡ 0. Each statement is proved at a single root v from S′ at v; nothing in them uses another root's parameters.
- (2.1): ω_v ≤ 15η_v; |R_1| ≤ ζ_vΔ; |R_2| ≤ ζ_vΔ².
- (2.2): the balanced set B(v).
- (2.3): ρ(v) := λ_C + 50η_v + ζ_v.

**Facts used at a second vertex w.** The per-root bounds (1.4), (3.3) and (4.1)–(4.4) at v use only the following at w ∈ S:
- (P1) κ_2(w) ≥ 1 − ρ(w);
- (P2) 2 − ρ(w) ≤ κ_3(w) ≤ 2 + 2ρ(w);
- (P3) k_{≥4}(w) ≤ ρ(w)Δ²;
- (P4) κ_2(w) ≤ 1.

Together these give |x(v,w) − x\*| ≤ 9|a − τ| + 3ρ(v) + 4ρ(w).
- **For w ∈ Λ set ρ(w) := 3.1.** Then (P1)–(P4) hold trivially: κ_2 ∈ [0,1], 0 ≤ κ_3 ≤ |S|/Δ² ≤ 3.1, k_{≥4} ≤ |S| ≤ 3.1Δ². These use |S| ≤ (3 + λ_C)Δ², from (2.4), unchanged.
- **For w ∈ Γ**, (P1)–(P3) are (2.3) at w with w's own parameters.

**Per-root bound.** For v ∈ Γ, 4096·K4_main(v)/Δ⁴ ≤ Φ(q_v), where:
- q_v = (η_v, ζ_v, ε′_v, ρ(v), R_1(v), R_2(v), R_3(v)), with P(v) = 2u₁ + 1.5ρ + R_2 + 2/Δ + 1.5η, u₁ = 3.6η + 5.4ζ + ε′ + 15η + 1/Δ;
- Φ is the expression c·(M0u, M1l, M2u, M3u, M4l) of T_STABILITY §4 with b = 0;
- R_1(v) := Δ⁻¹Σ_{w∈N(v)∩S}ρ(w), R_2(v) := Δ⁻²Σ_{w∈N_2(v)∩S}ρ(w), R_3(v) := Δ⁻²Σ_{w∈N_3(v)∩S}ρ(w).

Linearisation:
- The only product of two error terms is (1/2 + η_v)·13.75(9P + 6.3ρ + 4R_3) in M3u. It is bounded above using η_v ≤ η_cap, since c_3 = 1/2 > 0 and the bracket is ≥ 0.
- After this, **Φ is affine and nondecreasing in every coordinate of q_v.** The signs are as in T_STABILITY (4.5): c_0, c_2, c_3 > 0 multiply upper bounds whose error terms enter with +; c_1, c_4 < 0 multiply lower bounds whose error terms enter with −.

## W3. Low roots
For any root v: 4096·K4_main(v)/Δ⁴ = Σ_j c_j M_j(v) ≤ Σ_{c_j>0} c_j M_j(v).
- M_j(v) = Δ^{−j}Σ_w(A^j)_{vw}x(v,w)² ≤ max_w x² · Δ^{−j}·(row sum of A^j) ≤ 13², using |x| ≤ 9 + |S|/Δ² ≤ 12.1 and x ≥ −5.
- Hence the low-root bound is (1/16 + 15/16 + 1/2)·169 = **253.5** [WA5, exact].
- The G-approximation error (1.4) is charged globally, over all of S (see W4).

## W4. Averaging
Let n := |S|. Then n ≥ 2|E(H)|/Δ ≥ (3 − 2ε)Δ². Define:
- φ := |Λ|/n;
- ζ̄ := avg_Γ ζ_v, ε̄′ := avg_Γ ε′_v = ε + 5ζ̄, η̄ := avg_Γ η_v.

**(a) Low-root count.** Using DS step 3 (Σ_{v∈C₀}(Δ − deg_H v) ≤ 44εΔ³) and DS step 5 (|V(H)∖C₀| ≤ 2000εΔ²), with Markov on C₀:
  |Λ| ≤ 44εΔ²/ζ\* + 2000εΔ², so φ ≤ (44/ζ\* + 2000)ε/(3 − 2ε).

**(b) Good-root defect.** Each good root outside C₀ has Δ − deg_H ≤ ζ\*Δ. So
  Σ_{v∈Γ} ζ_v ≤ (44 + 2000ζ\*)εΔ², and ζ̄ ≤ (44 + 2000ζ\*)ε/((1−φ)(3−2ε)).
  [WA4 audits the identity Σ_{V(H)}(Δ − deg_H) = Δ|V(H)| − 2|E(H)| and the Markov count.]

**(c) Jensen.** The cube root is concave, so η̄ = avg_Γ ε′_v^{1/3} ≤ ε̄′^{1/3}.

**(d) ρ.** ρ̄_Γ = λ_C + 50η̄ + ζ̄, and Σ_S ρ = |Γ|ρ̄_Γ + 3.1|Λ|.

**(e) Neighbour sums.** By double counting, Σ_{v∈Γ}R_m(v) ≤ Σ_{w∈S}ρ(w)·|N_m(w)∩S|/Δ^{min(m,2)}. Using |N_1∩S| ≤ Δ, |N_2∩S| ≤ Δ² and |N_3∩S| ≤ |S| ≤ 3.1Δ²:
  avg_Γ R_1, avg_Γ R_2 ≤ ρ̄_Γ + 3.1φ/(1−φ), and avg_Γ R_3 ≤ 3.1(ρ̄_Γ + 3.1φ/(1−φ)).
  [WA3, exact.]

**(f) Total.** Since Φ is affine and nondecreasing, Σ_{v∈Γ}Φ(q_v) = |Γ|Φ(avg q) ≤ |Γ|Φ(bounds (b)–(e)). Hence

  0 ≤ 4096·K4(S)/(nΔ⁴) ≤ (1−φ)Φ(ζ̄, ε̄′, η̄, ρ̄_Γ, R̄) + 253.5φ + 3(2913/Δ + 124.2ρ̄_S),

  with ρ̄_S = (1−φ)ρ̄_Γ + 3.1φ and 1/Δ ≤ 2ε (DS step 1). If the right-hand side is negative, we have a contradiction, so |E(H)| < (3/2 − ε)Δ³.

**(g) Monotonicity in the unknown φ** (gap found by Neon E934-8 §3.6, now closed).
- The true φ is only known to satisfy φ ≤ φ_ub := (44/ζ\* + 2000)ε/(3−2ε). The script evaluates everything at φ_ub, so we must show that the right-hand side of (f) at the true φ is at most its value at φ_ub.
- Write Φ_ub(φ) and ρ̄_ub(φ) for the bounds (b)–(e). Both are nondecreasing in φ, through 1/(1−φ) and φ/(1−φ).
- The budget asserts Φ_ub(φ_ub) < 0 and ρ̄_ub(φ_ub) ≤ 3.1 (side conditions phi_monotone_main_neg and phi_monotone_rho). Then for every φ ≤ φ_ub:
  - (1−φ)Φ_ub(φ) ≤ (1−φ)Φ_ub(φ_ub) ≤ (1−φ_ub)Φ_ub(φ_ub);
  - (1−φ)ρ̄_ub(φ) + 3.1φ ≤ (1−φ_ub)ρ̄_ub(φ_ub) + 3.1φ_ub, because the map φ ↦ (1−φ)c + 3.1φ is nondecreasing for c ≤ 3.1;
  - 253.5φ ≤ 253.5φ_ub.

## W5. Numbers (weighted_budget.py, mpmath 40 digits; logs weighted_budget.log, sensitivity.log)
- Formal check: at ε = 10⁻⁸⁰ the bound is −1.265625 = −81/64.
- θ = 1/5: ε₀ = 10^{−16.542}.
  - At ε = 10⁻¹⁷ (ζ\* = 2.4e-9): φ = 6.2e-8, ζ̄ = 1.5e-16, ε̄′ = 7.4e-16, η̄ = 9.1e-6, λ_C = 1.5e-4, ρ̄ = 6.0e-4.
  - Total −0.375: good part −0.598, low part 1.6e-5, G-error 0.223.
  - At ε = 10⁻¹⁸ the total is −0.852.
  - All side conditions hold: (1−θ)(1−ζ\*) ≥ 0.737; ζ\* ≤ 1/20; η_cap ≤ 1/60; the S5 side condition at ζ\* and at 0; λ_C ≤ 0.1; ε ≤ 1/216000; φ_ub < 1/2; and the two φ-monotonicity conditions of W4(g).
- Sensitivity:

  | Change | ε₀ |
  |---|---|
  | θ = 1/10 | 10^{−16.78} |
  | θ = 1/4 | 10^{−16.47} |
  | θ = 0.26 | 10^{−16.46} |
  | DS-3 constant 37 (the verifier's re-derivation) instead of 44 | 10^{−16.49} |
  | old factor 1.5 in ε′ | 10^{−16.68} |

  θ = 1/5 is quoted because it lies inside the audited θ range.
- Neon E934-8 found the break-even DS-3 constant at ε = 10⁻¹⁷ to be 108.6 (pre-fix budget), against the 44 used.
- **Where the loss is.** ε̄′ ≈ (1 + 5·44/3)ε ≈ 74ε. The cube root η̄ ≈ 4.2ε^{1/3} enters ρ through 50η̄ and ω through 15η̄, and dominates. λ_C = 67.5ε^{1/3} is second. The low roots cost ~2e9·ε, which is negligible.

## W6. Exact audits (weighted_audit.py; log weighted_audit.log)
Instances:
- O₄ (Kneser K(7,3)), PG(2,2) and PG(2,3) incidence graphs: all roots;
- 450 perturbations (H-edges kept with probability 0.6, 0.8 or 0.95) and random greedy distance-3 edge cliques: seeds 1–3, 150 each, all roots;
- truncated Witt graph with 97% of H: 3 sampled roots, seed 4.

Checks:
- **WA1:** Lemma S′ (generalized master inequality, identity, Err bound) at every root of H, including low-degree roots, with θ ∈ {1/5, 1/10}.
- **WA1b:** the fixed-θ Err factor.
- **WA1c:** |E_H(A′)| ≤ JΔ′².
- **WA2:** all of C1–C13 from T_STABILITY with C := V(H), at every root, θ₀ = 1/5. This includes K4(V(H)) ≥ 0 and the root decomposition.
- **WA3:** the neighbour-sum double counting with random rational ρ.
- **WA4:** the deficit identity and Markov.
- **WA5:** the low-root bound and the range of x.

Totals:
- 397,569 top-level exact checks plus 2,189,107 inner tstab checks, plus gen_audit's internal asserts.
- **No violation.**

Not machine-checkable on small instances: the asymptotic inputs (DS steps 1/3/5, the S′ constants, |S| ≤ 3.1Δ²). These are inherited unchanged from the verified chain and marked hand-derived there.

## W7. Caveats
- Inherits the hand-derived constants: DS step 3 (44; re-derived as 37–41 by the verifiers), DS step 5 (2000), and the S′/S5′/S6′ constants. The budget's dependence on DS-3 is mild (W5).
- New ingredients not yet independently checked:
  - the per-root use of Theorem G/Corollary S′(ζ_v) at every good root, including good roots outside C₀;
  - ρ_low = 3.1 at low second vertices;
  - the Jensen/affinity argument;
  - the cap linearisation.
- t = 3 only. The same scheme should transfer to T_GEN (t ≥ 4) but has not been done.

## W8. The next targets (10⁻¹⁵, 10⁻¹¹): exact blocker. Corrected after Neon E934-8 §5.
- **A √ε |C| bound alone does not help.** Probe (stage2_probe.py, *not a proof*), keeping η = ε′^{1/3}: replacing λ_C = 67.5ε^{1/3} + … by K√ε + … gives ε₀ = 10^{−16.21} for K = 100, 10 or 0. That is a gain of 0.33 orders.
- **The bottleneck is the balance scale η ≍ ε′^{1/3}.**
  - An earlier draft blamed S5′'s branch-2 term. That was wrong: at fixed θ = 1/5, branch 2 is empty, because x + y < 2(1−θ)j = 1.6j < (2−η)j on E_H(A′).
  - What forces the cube root is the hard-thresholded balanced set B. Markov on Q > η²j² costs ε′/η² (unbalanced count, ω). Meanwhile the window width η enters linearly in S6′ (W(B) ≥ 2(1−4η−2.2ζ)#bal), in |B|, ρ ∋ 50η, u₁, P, M₃ and M₄. Minimising Aη + Bε′/η² gives η ≍ ε′^{1/3}.
- **What would reach 10⁻¹¹.** Probe:

  | Balance scale | λ_C | ε₀ |
  |---|---|---|
  | η ≍ ε′^{1/2} | 67.5√ε | 10^{−11.55} |
  | η ≍ ε′^{1/2} | 10√ε | 10^{−11.46} |
  | η ≍ ε′^{1/2} | current ε^{1/3} | 10^{−14.62} |

  So 10⁻¹¹ needs **both** an L²-scale balance in the per-root chain and λ_C = O(√ε). An L² balance at the max-degree root would also give λ_C = O(√ε), so it is one ingredient used twice.
  - The L² input already exists: at fixed θ, 2j − x − y > 0.4j on all of E_H(A′). Then S3′ gives Σ(x+y−j) = O(ε′)jΔ³ and Σ|x−y| ≤ √(|E_H(A′)|ΣQ) = O(√ε′)jΔ³.
  - **The missing step (the exact blocker)** is to carry L¹/L² deviations through (2.2)–(2.3), Lemma P, M₃ and M₄ *without* the threshold set B. That means replacing the uniform window [(1/2−η)j, (1/2+η)j] by weighted deviation sums in every per-root bound. This is a rewrite of T_STABILITY §2–§4, not a constant change. It is not done here.
- **10⁻¹⁵ is also blocked by the same step.** Neon's evaluation: even with ε̄′ = ε (no Err term at all), the cube-root budget with the current λ_C gives only ε₀ = 10^{−15.38}. So no tuning of θ, Err or DS constants reaches 10⁻¹⁵. It needs a better balance scale, or that together with λ_C.

## W9. Review record
Neon E934-8 (ai_reviews/E934_8.md, one session, closed):

| Item | Verdict |
|---|---|
| (1) W1 | OK |
| (2) W2 | OK |
| (3) W3/W4 | GAP (φ-monotonicity), fixed in W4(g) |
| (4) budget | OK; independent ε₀ = 10^{−16.679} for the pre-fix budget, matches |
| (5) W8 | GAP (misattribution, probe bug), fixed above |

Adopted: the factor 1 in ε′ (W1). Not adopted: Neon's ω ≤ 8.7η using the empty branch 2 (worth about +0.15 orders; it needs S6′ constants re-derived).
