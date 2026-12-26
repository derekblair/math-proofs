# VERDICT3: [VER934-3] independent verification of T_GEN.md (all t >= 4), PR #310 @694a768

Overall: **VERIFIED.** No GAP or FATAL found. The caveats below are about which inputs I took as given, not errors.

| Item | Verdict | Hand | Machine |
|---|---|---|---|
| Lemma P_t: two-state good-walk bound P <= (1+2eta+zeta)M, delta_t=(1+2eta+zeta)^{t-1}-1 | VERIFIED | per-step counts A->B <= Delta; B->A <= w <= hi; B->B <= Delta-m | t=4 audit (P_t bound, N' <= walks) |
| Bad-walk classification, Sum bad <= (t-1)Delta^{t-2}E_bad | VERIFIED | first-bad-step split: prefix <= Delta^r, suffix <= Delta^{t-2-r}; walks ending in R_{t-1} are bad | t=4: inequality plus the E_bad decomposition |
| B-escape bound e_esc (S2' non-H, unbalanced, J|A*|, R_{t-1}; F4 excludes the rest) | VERIFIED | yes | t=4: F4 and each piece |
| a_{t-1}+2a_t=1 | VERIFIED | (M^{t-1})_{BA}=(1-a_{t-1})/2 (reversibility) | exact in audit |
| Per-root bounds M0, M1 (lower), M_{t-1}, M_t (upper), M_{t+1} (lower: L(w), tangent, D-loss <= x_N^2 d) | VERIFIED | yes, incl. n_B <= Delta-m on B and L <= lo*n_B | t=4: A^{t-1}>=1 on S, A^t >= m-|N_H∩D|, A^t <= w+r, A^{t+1} >= L, (1.2), (1.3) |
| Signs (c0,c_{t-1},c_t >= 0 take upper bounds; c1,c_{t+1} < 0 take lower bounds) | VERIFIED | all tests, all LP rows | assert in v_tgen_budget.py |
| Odd test h_t^o >= 0, analytic for t >= 9 | VERIFIED | [-1,0]; [0,1/2] convex minorant, min 0 at 1/4; [1/2,1] needs 2^t >= 6(t-1)^2 (true from t=9, false at t=7) | condition checked for odd t=9..199 |
| Odd tests, exact for 5 <= t <= 41 (h_t^o and LP) | VERIFIED | - | sympy count_roots: no roots in (-1,1), value > 0 (v_tgen_tests.log) |
| Even test u^t(1-u) | VERIFIED | trivial | count_roots, t=4..12 |
| V(h_t^o) = -54*4^{-t}+432(t-1)4^{-2t} < 0 | VERIFIED | algebra | budget limit eps->0 equals formal V (t=4,5,8,12) |
| DS step 5, 1000 t eps | VERIFIED | Sum_{l<t} 2l Delta^{l-1} <= 2.02(t-1)Delta^{t-2} gives ≈259(t-1)eps; step 3 re-derived (below) | - |
| Existence: no eps-dependent o(1) | VERIFIED | every error term explicit; 1/Delta <= 2eps (DS1); Delta >= 202..324 side conditions automatic | side conditions in budget |
| c_t for t=4..12 (own code) | VERIFIED | - | v_tgen_budget.log: every quoted c_t holds with the test the table uses (below) |
| t=4 exact audits (GQ(2,2), O4, C9[2], H deletions, G perturbations, 40 random) | VERIFIED | - | 0 violations in 2,429,368 checks |

## c_t recomputation (log10 of my largest admissible c; the table's quoted value in brackets)
t=4 LP -37.92 [-39] · t=5 h^o -45.30 [-45] · t=6 u^t -47.71 [-48] · t=7 h^o -53.90 [-54] · t=8 u^t -56.46 [-57] · t=9 h^o -62.70 [-63] · t=10 u^t -65.22 [-66] · t=11 h^o -71.44 [-72] · t=12 u^t -73.93 [-75].
Uniform c_t = 10^{-(4.4t+25)} with alpha=0.85 holds for t=4..200 (worst normalised margin -0.3125 at t=5).
Note: the choice of test matters. At the quoted value, t=4 with u^t (+0.0029), t=5 with LP and t=12 with LP (+9.7e-7) would fail; the table's chosen tests pass.

## DS step 3 (t-independent), re-derived
Sum_{C0}(Delta-deg_H) <= ~37 eps (claimed 44). For |E(H)\E_H(C0)| <= 20 eps, the only nontrivial part is the low-w A' vertices (w < j/4):
- a vertex with q <= (j-m)/2 contributes (j-m-q)f >= w/4 to delta_q;
- a vertex with q > (j-m)/2 has >= 3j/8 incident edges, each with delta_e >= 1/8.
So W(low) <= 4 delta_q + (16/3) delta_e, and Sum_low q <= 8 delta_e. Total ≈ 17.4 eps <= 20 eps.

## Audits (scratch logs in /var/tmp/ver934; tails in verify/logs3/)
- t=4 seed 101: 1,466,134 checks, 0 violations (120 of 13,140 roots had nonempty B).
- t=4 seed 303 (eta up to 0.49 to force B): 963,234 checks, 0 violations (102 of 8,694 roots had nonempty B).
- t=5 seed 505 (C11[2], perturbed and random): 565,580 checks, 0 violations. B was always empty, so the B-escape coverage at t=5 is vacuous.
- Full-H K_h/(n Delta^{2t-2}) > 0 for GQ22, O4, C9[2] under both tests, and C11[2] under h_5^o.

## Caveats
1. I took the general-t constants of Lemma S'/S5'/S6'/O' and Theorem G from the hand derivation (same status as at t=3). The general-t S' master inequality was checked exactly at t=4 and t=5.
2. Audits are small instances. The B-set is rarely nonempty there, so the B-escape inequalities are exercised on few roots (none at t=5).
3. No Neon session this round (optional, skipped). No Lean, no pushes.

## Addendum (2026-12-06): the t=5 discrepancy, resolved
**Resolution:** the author's c_5 = 10^-45 is correct. The discrepancy came from my own table: in the t=5 row I listed the threshold of the weaker test (h_5^o), not the test the author uses. No correction is needed.

- **c_t versus ε.** c_t is the ε of the theorem itself: if |E(H)| ≥ (3/2 − ε)Δ^t, the budget is evaluated at that ε. Both my script and the author's evaluate the budget at ε = c_t. The admissible set is {c : budget(c, α) < 0 and the side conditions hold, for some α}, with ζ = ε^α. α (that is, ζ) is an internal parameter to be optimised. It does not change the relation between c and ε, only which ε pass.
- **Which test.** At t=5 the author's table uses only the LP 5-term test (t_table.log row 5, coefficients 183902368269/17432690000000, −5431790/95457291, 27598063/27892304, 5431790/95457291, −1). It does not use h_5^o. Recomputed with my code (log10 of the threshold ε₀, then the budget at 10^-45, 10^-46, 10^-47; negative means it passes):

  | test | α | threshold | at 10^-45 | at 10^-46 | at 10^-47 |
  |---|---|---|---|---|---|
  | LP | 0.835 | −43.956 | −0.0229 | −0.0386 | −0.0498 |
  | LP | 0.84 | −43.965 | −0.0229 | −0.0387 | −0.0501 |
  | LP | 0.85 | −44.516 | −0.0118 | −0.0309 | −0.0446 |
  | h_5^o | 0.84 | −45.297 | +0.0053 (fails) | −0.0106 | −0.0220 |
  | h_5^o | 0.85 | −45.835 | +0.0164 (fails) | −0.0027 | −0.0165 |

  So LP gives the better threshold, 10^-43.96, which matches the author's 10^-43.96. 10^-45 lies 1.04 orders below it, and the budget there is −0.0229 < 0 with the side conditions true. **c_5 = 10^-45 is correct with the LP test.** It would be wrong only if h_5^o were the test used.
- **Corrected table** (best test per row, my thresholds, the author's quoted value in brackets):
  - t=4: LP −37.92 [1e-39]
  - t=5: LP −43.96 [1e-45]
  - t=6: LP −46.49 [1e-48]
  - t=7: LP −52.65 [1e-54]
  - t=8: LP −55.23 [1e-57]
  - t=9: LP −61.50 [1e-63]
  - t=10: LP −64.13 [1e-66]
  - t=11: LP −70.82 [1e-72]
  - t=12: u^t −73.93 [1e-75]
  
  Every quoted value is at least one order below the threshold, and the budget is negative at every quoted value with the test the table uses. My earlier rows for t = 5, 6, 7, 8, 9, 10, 11 listed the weaker test (h^o or u^t). The quoted values satisfy those weaker tests too, except at t=5. The author's own table differs from mine by ≤ 0.16 orders (t=4 −37.96, t=11 −70.91, t=12 LP −76.87), which comes from the α grid and is immaterial.
- **Uniform 10^-(4.4t+25) at t=5** gives 10^-47 with h_5^o and α = 0.85. The threshold there is 10^-45.83, the budget at 10^-47 is −0.0165 (normalised 4^5·budget/54 = −0.3125, the worst case over t = 4..200), and the side conditions hold. It is consistent, and weaker than the per-t quoted value 10^-45, as it should be. If one insists on h_5^o for the per-t value, the safe value is 10^-46 (budget −0.0106).
