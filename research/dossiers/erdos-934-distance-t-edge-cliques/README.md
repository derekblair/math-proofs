# Erdős #934 (edge cliques in L(G)^t, t ≥ 3): for t = 3, ω(L(G)³) ≤ (3/2 − 10⁻¹¹)Δ³ — independently AI-verified, NOT peer reviewed. Plus stability lemmas and barriers. DRAFT.

**Bottom line.**
- **Main result (notes/L2.md on top of notes/WEIGHTED.md and notes/T_STABILITY.md): for t = 3, every clique in L(G)³ has at most (3/2 − 10⁻¹¹)Δ³ edges.** This improves the CCJK constant 3/2 by an explicit, tiny amount. Independently AI-verified, not peer reviewed (verify/VERDICT5.md). The DS-3 constant is now proved as K₃ ≤ 20.01 (Lemma K3, derivation due to the verifier), and 10⁻¹¹ survives tripling it (−0.382). The earlier verified step is 10⁻¹⁷ (WEIGHTED.md, VERDICT4).
- Earlier, core-based constant (notes/T_STABILITY.md): 10⁻³⁶.
- Status: independently AI-verified, NOT peer reviewed. An independent adversarial AI verifier re-derived the whole chain with its own code: 5,753,493 exact checks, verdict PROVED-VERIFIED, and its Neon review agrees (verify/VERDICT.md, verify/NEON_VER934.md).
  - The constant 10⁻³⁶ uses ζ = ε^{0.832} and was verified in the follow-up (verify/VERDICT2.md); the threshold is 10^{−35.36}. It relies on the hand-derived DS step-3 constant being ≤ ≈123 (the verifier re-derived it as ≈37; 44 is used).
  - With the original ζ = ε^{2/3} the verified constant is 10⁻⁴⁴ (threshold 10^{−43.55}; caveat C1), and it does not depend on that constant.
- Method:
  - Neon's degree-4 Schur-product/Krein test K4 = tr((G_ψ∘G_ψ)h(A/Δ)) ≥ 0, with h(u) = (1−u²)(u−1/4)² and ψ = (−1/2)^d.
  - It is first-order violated by the formal array {Δ,Δ−1,Δ−1;1,1,Δ/2}.
  - Its local walk statistics are first-order stable under near-extremality (Lemma P plus the stability lemmas below).
- The dossier also contains:
  - (a) a maximality-free re-proof of CCJK's (3/2)Δ^t bound with explicit deficits, and the stability and globalization lemmas that follow (routine extensions of CCJK);
  - (b) a barrier showing that pure distance-pattern (2-point) counting cannot beat 3/2;
  - (c) the spectral route (SPECTRAL.md);
  - (d) two attack routes, each documented as a dead end.
- **Round E (notes/GEN_T.md, notes/NOVELTY.md):**
  - **Novelty:** no improvement on 3/2 for t ≥ 3 after 2022 was found, and no Krein/Schur argument for this problem. Google Scholar was blocked and not checked.
  - **General t:** the formal Krein failure is PROVED for every t ≥ 3, for all sufficiently large Δ (verified for t = 3…12 in VERDICT2) (Φ_t(h) = 4^{2t−1}h(1/4) + 9·4^{t−2}L at degree t+1). The minimal test degree is t+1. For even t there is the simple test u^t(1−u), with tolerance 3/7.
    The stability chain for t ≥ 4 is a PROOF PLAN, not a proof: Neon E934-6 found 3 fixable gaps, now applied.
  - **Better t=3 constant:** choosing ζ = ε^{0.832} gives (3/2 − 10⁻³⁶)Δ³. VERIFIED (verify/VERDICT2.md).
- **Round F (notes/T_GEN.md) — INDEPENDENTLY AI-VERIFIED, not peer reviewed (verifier round 3, verify/VERDICT3.md, with its code verify/v_tgen_*.py and logs; caveats: hand-derived S′/G constants at general t; the balanced set B is rarely nonempty in the small audits):** Theorem T_t gives ω(L(G)^t) ≤ (3/2 − c_t)Δ^t with an explicit c_t > 0 for EVERY t ≥ 4.
  - Tests: u^t(1−u) for even t; for odd t, a closed-form h_t^o ≥ 0 (proved for t ≥ 9, exactly certified for 5 ≤ t ≤ 41) or a certified per-t LP test.
  - It includes the full t-version of Lemma P (2-state good-walk bound plus first-bad-step decomposition) and the per-root bounds.
  - Values: c₄ = 10⁻³⁹, c₅ = 10⁻⁴⁵, c₆ = 10⁻⁴⁸, c₇ = 10⁻⁵⁴, c₈ = 10⁻⁵⁷, …, c₁₂ = 10⁻⁷⁵; uniformly c_t = 10^{−(4.4t+25)} for 4 ≤ t ≤ 200.
  - Audits: 4.14M exact checks at t = 3, 4, 5 (GQ(2,2), W(3), O4, C9 blow-ups, O5 cliques, perturbed and random instances), NO VIOLATION.
  - Neon E934-7: no fatal errors; 5 fixable gaps, applied.
All of this is AI-assisted work, with an independent AI reviewer (labelled "Neon") whose findings and corrections are credited in place. No human has refereed it.

Base results: Cambie, Cames van Batenburg, de Joannis de Verclos and Kang (CCJK), SIAM J. Discrete Math. 36 (2022), Thm 8, Prop. 13 and Claim 14.
Lower bounds and context: Kumar–Mohar–Pragada (arXiv:2607.02698), Cames van Batenburg–Korsky (arXiv:2608.03965). See notes/ASSESSMENT.md.

## Contents (notes/)
| file | content | status |
|---|---|---|
| STABILITY.md | Master inequality |E(H)| ≤ L(j) − Def proved directly for arbitrary H (no maximality reduction). Lemma S: near-extremal ⇒ near-DRG pattern {Δ,Δ−1,…;1,…,1,Δ/2} from every max-degree root. Lemma O: odd-cycle isolation, |E(H)| ≤ Δ^t + |I_v|. | routine extension of CCJK; audited (~55k root audits plus an independent checker); Neon E934-1 found 2 proof-step gaps in S5/S6, both fixed |
| GLOBAL_S.md | Lemma S′: master inequality at ARBITRARY roots of H-degree j ≥ 1, with error Err ≤ |E_H(A')|(J−j)/(J−(1−θ)j). Lemma DS: near-extremal ⇒ all but O(ε/ζ)Δ^{t−1} vertices of H have H-degree ≥ (1−ζ)Δ. Theorem G: Lemma S holds at all those roots with ε′ = ε + 1.5√ζ. | S′: mine, 160,701 exact root audits (92,325 with j < J). DS vertex-count proof: by Neon (E934-3), re-derived by me. Neon E934-3 found gaps in my first version (j = 0 case, a DS constant, missing edge class); all fixed |
| SPECTRAL.md | (1) Cluster repair audited: verified with a restricted-U Cauchy–Schwarz detail and a scale fix from Neon E934-4. (2) Theorem D: on the core of a near-extremal H, the number of distance-graph eigenvalues with absolute value ≥ αΔ is ≤ 3/α⁴ + o(1). (3) Robust Krein: Neon's degree-4 PSD test K4 (h(u) = (1−u²)(u−1/4)², ψ = (−1/2)^d) is first-order robust on the formal array (K4/(nΔ⁴) → −81/262144; tolerance ≈ 1.47%, Δ-independent). This gives the conditional Theorem K′: constant-accuracy stability of five 4-point distance/walk statistics would imply ≤ (3/2 − c)Δ³. | (1), (2): verified, mine with Neon review. (3): test found by Neon (E934-4), retracting my Δ^{−1/2} barrier claim; independently re-verified (k4_verify.py, exact). The hypothesis of K′ is supplied in per-root form by T_STABILITY.md |
| T_STABILITY.md | First-order stability of the K4 statistics from Lemma S′/DS/Theorem G. New Lemma P: L¹ concentration of N_22(v,w) from rooted counts. Gives ω(L(G)³) ≤ (3/2 − 10⁻⁴⁴)Δ³ (tstab_budget.py), and 10⁻³⁶ with ζ = ε^{0.832} (VERDICT2). | INDEPENDENTLY AI-VERIFIED, NOT PEER REVIEWED. Chain: mine. My audit: 537,716 exact checks; Neon E934-5: 4 minor gaps, fixed. Independent verifier (verify/, credited): full re-derivation, 5.75M new checks, PROVED-VERIFIED, Neon AGREE. Caveats C1 (quote 10⁻⁴⁴) and C2 ((4.4): z ∈ N_H(y)∩A₂, positive parts) applied |
| NOVELTY.md | Literature check (erdosproblems #934 + forum, CCJK citations, arXiv API, Exa/web, erdosproblems.ai, BIRS 2025): no post-2022 improvement on 3/2 for t ≥ 3; no Krein/Schur argument for ω(L(G)^t). KMP 2026 states 3/2 is still best. | bounded negative finding; Google Scholar returned 403 (not checked) |
| GEN_T.md | General t ≥ 3: closed-form limit Krein functional Φ_t; the Krein condition fails for all t (h_t = (1−u)(1+u)^{t−2}(u−1/4)², Φ = −9·4^{t−2}); minimal degree t+1; the even-t test u^t(1−u); the per-root reduction is identical (x = 9a − 3κ_{t−1}(v) − 2κ_{t−1}(w) + κ_t(w), a_h = 1/3 + (2/3)(−1/2)^h); tolerance LPs; stability-chain plan for t ≥ 4; t=3 constant candidate 10⁻³⁶. | §1–3 proved (formal, 120-digit checks, Neon OK). §4 plan only (Neon: 3 fixable gaps, applied). §5 candidate (Neon OK, verifier budget agrees; sign-off pending) |
| T_GEN.md | Theorem T_t (every t ≥ 4): general-t Lemma P_t, per-root bounds M_0, M_1, M_{t−1}, M_t, M_{t+1}, D-set fix, odd closed-form test h_t^o, c_t table (scripts/gen_t/tstab_t_budget.py, tstab_t_odd.py, odd_family.py, t_table.py, uniform_ct.py; audit tstab_t_audit.py). | INDEPENDENTLY AI-VERIFIED (verifier round 3: every item VERIFIED; every quoted c_t, t=4..12, and uniform 10^-(4.4t+25) up to t=200 hold with the table's tests), not peer reviewed; caveats: hand-derived S′/G constants at general t, B rarely nonempty in small audits. Neon E934-7: no fatal; gaps 2a, 2b, 3a, 6a, 6b fixed. 4,142,858 exact audit checks |
| paper/e934.tex | arXiv-style paper draft (LaTeX source; not compiled, as TeX is not on the box): history, main theorems (t=3: 10^-11 via the soft-window analysis (Section sec:l2, with Lemma K3), independently AI-verified, not peer reviewed; weighted 10^-17 and core-based 10^-36 kept as earlier steps; all t≥4: c_t and uniform 10^-(4.4t+25) for t≤200, marked PENDING VERIFICATION), proof overview, full proofs (stability, globalization, Krein/Schur test, three-point stability, t=3, general t), minimal degree t+1, two-point barrier, audits, limitations, AI disclosure. Author line is a placeholder. | DRAFT; all-t theorem labelled "independently AI-verified, not peer reviewed"; bibliography checked against arXiv/Crossref/BIRS/erdosproblems (6 Dec 2026); sharpened constants are candidates |
| scripts/gen_t/sharp_table.py, uniform_sharp.py | Sharpened bookkeeping (|x| ≤ X_m = 9+λ_C+3ρ_max instead of 12.1; SHARP flag in tstab_t_budget.py): thresholds about 0.8–1.4 orders better; uniform 10^-(4.3t+24) for 4≤t≤200 (logs/sharp_table.log, uniform_sharp.log). | CANDIDATE |
| scripts/gen_t/split_table.py, uniform_split.py | Split of ρ into σ (κ_{t−1} deficit, ~20η), τ (|κ_t−2|, ~36η), ν (=ρ, non-class mass); SPLIT flag in tstab_t_budget.py (default off; baseline unchanged to 1e-40 relative). On top of SHARP: c4 1e-38, c5 1e-43, c6 1e-47, c7 1e-52, c8 1e-55, c9 1e-61, c10 1e-64, c11 1e-71, c12 1e-74; uniform stays 10^-(4.3t+24); t=3: 10^-35 (α=0.8325, thin margin −0.061) / 10^-43 (ζ=ε^{2/3}). | CANDIDATE |
| notes/WEIGHTED.md | Degree-weighted Krein test on all of V(H) at t=3 (no core cut-off, per-root ζ_v, fixed θ=1/5, good/low root split, Jensen): c₃ = 10⁻¹⁷ (ε₀ = 10^-16.54; −0.375 at 10⁻¹⁷), vs verified 10⁻³⁶. Scripts scripts/weighted/ (weighted_budget.py, weighted_audit.py: 397,569 + 2,189,107 exact checks, 0 violations; stage2_probe.py; sensitivity.py). Exact blocker for 10⁻¹⁵/10⁻¹¹: hard-threshold balanced set B forces η ≍ ε′^{1/3} (W8). | INDEPENDENTLY AI-VERIFIED, not peer reviewed (verify/VERDICT4.md: every item VERIFIED, ε₀ = 10^-16.5422 reproduced, 10⁻¹⁷ survives tripling the DS-3 constant). Neon E934-8: no fatal; 2 fixable gaps fixed |
| notes/L2.md | t=3 per-root analysis WITHOUT the window width: balanced set B at fixed η₁ = 1/20, every window use replaced by L¹ deviation sums over B (Lw ≤ 2.27√ε′ + 11.6ε′ from S2′/S3′ + Cauchy–Schwarz), unbalanced count 2ε′/η₁² (linear), λ_C = O(√ε) at the max root. c₃ = 10⁻¹¹ (ε₀ = 10^-10.57; −0.501 at 10⁻¹¹). scripts/l2/ (l2_budget.py, l2_audit.py: 1,058,073 exact checks before review and 677,423 after the E934-9 fixes, 0 violations; l2_sensitivity.py). Neon adversarial review ai_reviews/E934_9.md: sound apart from one fixable L2.4 gap (A′ vs A′_DS), now fixed; ε₀ reproduced independently at 50 digits. Lemma K3 (L8; derivation due to the verifier): DS-3 degree-deficit K₃ ≤ 20.01, so 10⁻¹¹ survives tripling (−0.382; break-even 126.69). Moderate margin: |B| ≤ 2.1Δ² (Lw 0.030 vs 0.05). | INDEPENDENTLY AI-VERIFIED, not peer reviewed (verify/VERDICT5.md) |
| APPROACH1_T3.md | Faron–Postle-style Ore-degree transfer at t = 3: the reduction is O(1/Δ) (lower order). | dead end, confirmed by Neon E934-1 |
| APPROACH2_T3.md | Neon's multi-root/type-cluster sketch (E934-1 §3). Steps (i)–(iii) give a conditional cluster lemma: ≤ 4 well-separated type-clusters of size ≥ (1/2 − o(1))Δ². Step (iv) fails. | dead end for bounding |E(H)|. My first refutation was itself partly wrong; Neon E934-2 corrected it, and both sides are recorded. The type-drift caveat and its repair are in GLOBAL_S.md (repair audited: SPECTRAL.md §1) |
| ASSESSMENT.md | First assessment: literature status, local tightness, DRG feasibility scan | — |

## The barrier (APPROACH2_T3.md, scripts/pk_sym.py)
For the formal array {Δ, Δ−1, Δ−1; 1, 1, Δ/2}, every intersection number p^k_ij is a nonnegative integer for every even Δ. Closed forms: p^3_22 = Δ²/4, p^3_23 = 3Δ(Δ−2)/4,
p^3_33 = (Δ−2)(5Δ−2)/4, etc. A distance-regular graph with this array would be a strong clique in L(G)^3 with (3/2)Δ³ − O(Δ²) edges.
So any argument that only double-counts pairs by distance pattern (2-point information) cannot prove (3/2 − c)Δ³. An improvement must use 3-point/type structure, or spectral information.
What excludes the formal array: multiplicity integrality (only Δ = 4, i.e. the Odd graph O4, survives up to Δ = 1000; not robust), and
**Krein q²₃₃ < 0 for all even Δ ≥ 8**. In its defining sum S = Σ_h k_h u_3(h)² u_2(h) = −(9/32)√Δ + O(1), the ratio S/max|term| → −9/8, so this is a first-order effect, not a cancellation.
This was made robust in SPECTRAL.md (test K4) and T_STABILITY.md. The text below records the earlier assessment. The blockers are an upper bound λ₂(A) < (1/4 − o(1))Δ, delocalization of the projection, and (for the spherical-code route) an O(1) bound on
the dimension of the approximate −Δ/2 eigenspace. Neon outlined a route to the last one (≤ 48 + o(1)); it now has its globalization input via Theorem G, but is otherwise unverified.

## Small corrections recorded
- The truncated Witt graph W (Δ = 15) has a 7-factor with 1771 = 0.5247Δ³ edges that is a clique in L(W)³ (built and checked in scripts/approach2.py).
  So halving the H-degree does not bring the bound down to Δ³/2. (Neon's first figure, 253/450 ≈ 0.562, used the fractional degree 7.5.)

## Reproduce (Python 3, sympy, mpmath, networkx; all small)
- `python3 scripts/stab_audit.py`; `python3 scripts/stab_random.py <seed> <N>`; `python3 scripts/stab_check2.py` — master inequality / Lemma S audits.
- `python3 scripts/gen_audit.py <seed> <N> [--witt]` — Lemma S′ at all roots (exact Fractions).
- `python3 scripts/approach2.py 1` — C4 lemma, Witt 7-factor. `python3 scripts/pk_sym.py`, `python3 scripts/krein_terms.py`, `python3 scripts/pk.py` — barrier and Krein numbers.
- `python3 scripts/drg_scan2.py` — DRG multiplicity feasibility scan.
- `python3 scripts/tstab_audit.py <seed> <N> [--witt]`, `python3 scripts/tstab_budget.py`: main-theorem audit and constants. `python3 verify/v_graphs.py`, `verify/v_budget.py`: the independent verifier's checks.

- `cd scripts/weighted && python3 weighted_budget.py; python3 weighted_audit.py <seed> <N> [--witt]; python3 stage2_probe.py` — weighted t=3 (independently AI-verified) (imports tstab_audit/gen_audit/graphs/approach2 from scripts/; adjust sys.path line).

- `cd scripts/gen_t && python3 check_formal.py; python3 krein_t.py; python3 restricted_lp.py; python3 restricted2.py; python3 budget_alpha.py; python3 v_budget_alpha.py`: general-t formal checks, tolerance LPs and ζ-exponent budgets (the LP scripts need scipy).

## Independent verification (verify/)
- verify/VERDICT.md: re-derivation by an independent adversarial AI verifier (an executor subagent, credited as such), which wrote new code (v_formal.py, v_graphs.py, v_budget.py) and did not use mine.
- verify/VERDICT3.md: round-3 independent verification of T_GEN.md (all t ≥ 4): every item VERIFIED; every quoted c_t (t=4..12) and the uniform 10^-(4.4t+25) (t ≤ 200) hold with the table's tests; own code v_tgen_budget.py, v_tgen_tests.py, v_tgen_audit.py (2,429,368 t=4 checks, 0 violations). Caveats: hand-derived S′/G constants at general t; B rarely nonempty in small audits. Not peer reviewed.
- verify/VERDICT4.md: round-4 independent verification of notes/WEIGHTED.md (c₃ = 10⁻¹⁷): every item VERIFIED; own code v_weighted_budget.py (ε₀ = 10^-16.5422; −0.375 at 10⁻¹⁷), v_weighted_audit.py, logs4/. Sensitivity: DS-3 constant ×3 gives 10^-16.924. Not peer reviewed.
- verify/VERDICT5.md: round-5 independent verification of notes/L2.md (c₃ = 10⁻¹¹): no GAP, no FATAL. Own code v_l2_budget.py (ε₀ = 10^-10.5728; −0.501442 at 10⁻¹¹), v_l2_audit.py (3,672,880 exact checks, 0 violations), logs5/. Re-derived DS-3 as K₃ ≤ 20.01 (now Lemma K3 in L2.md and the paper); K₃ = 60.03 gives −0.382 at 10⁻¹¹.
- verify/NEON_VER934.md: that verifier's own Neon review (AGREE).
- Caveats C1–C4 are listed in VERDICT.md. C1 and C2 are applied in T_STABILITY.md. C4 (novelty) is addressed in notes/NOVELTY.md.

## AI reviews (ai_reviews/)
E934_1.md (stability lemma audit, approach 1, multi-root sketch), E934_2.md (attack on my refutation of the sketch), E934_3.md (audit of GLOBAL_S.md), E934_4.md (audit of SPECTRAL.md; found the robust K4 test), E934_5.md (adversarial review of T_STABILITY.md), E934_6.md (review of GEN_T.md: items 1, 2, 4 OK; item 3 GAP-FOUND, fixable, fixes applied), E934_7.md (review of T_GEN.md: no fatal errors; 5 fixable gaps, applied), E934_8.md (review of notes/WEIGHTED.md: no fatal; W4(f) φ-monotonicity and W8 blocker analysis fixed; ε′ factor 1.5→1 adopted).
These are adversarial reviews by an AI model, not human refereeing.
