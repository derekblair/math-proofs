# Erdős #934 (edge cliques in L(G)^t, t ≥ 3): stability, globalization, and barriers. Partial and negative results only. DRAFT, not peer reviewed.

**Bottom line.** This dossier does NOT improve the CCJK bound ω(L(G)^t) ≤ (3/2)Δ^t. It contains:
- (a) a maximality-free re-proof of that bound with explicit deficits, and the stability and globalization lemmas that follow from it (routine extensions of CCJK);
- (b) a barrier showing that pure distance-pattern counting cannot beat 3/2;
- (c) one quantified obstruction (Krein) that an improvement would need to make robust;
- (d) two attack routes, each documented as a dead end.
All of this is AI-assisted work, with an independent AI reviewer (labelled "Neon") whose findings and corrections are credited in place. No human has refereed it.

Base results: Cambie, Cames van Batenburg, de Joannis de Verclos and Kang (CCJK), SIAM J. Discrete Math. 36 (2022), Thm 8, Prop. 13 and Claim 14.
Lower bounds and context: Kumar–Mohar–Pragada (arXiv:2607.02698), Cames van Batenburg–Korsky (arXiv:2608.03965). See notes/ASSESSMENT.md.

## Contents (notes/)
| file | content | status |
|---|---|---|
| STABILITY.md | Master inequality |E(H)| ≤ L(j) − Def proved directly for arbitrary H (no maximality reduction). Lemma S: near-extremal ⇒ near-DRG pattern {Δ,Δ−1,…;1,…,1,Δ/2} from every max-degree root. Lemma O: odd-cycle isolation, |E(H)| ≤ Δ^t + |I_v|. | routine extension of CCJK; audited (~55k root audits plus an independent checker); Neon E934-1 found 2 proof-step gaps in S5/S6, both fixed |
| GLOBAL_S.md | Lemma S′: master inequality at ARBITRARY roots of H-degree j ≥ 1, with error Err ≤ |E_H(A')|(J−j)/(J−(1−θ)j). Lemma DS: near-extremal ⇒ all but O(ε/ζ)Δ^{t−1} vertices of H have H-degree ≥ (1−ζ)Δ. Theorem G: Lemma S holds at all those roots with ε′ = ε + 1.5√ζ. | S′: mine, 160,701 exact root audits (92,325 with j < J). DS vertex-count proof: by Neon (E934-3), re-derived by me. Neon E934-3 found gaps in my first version (j = 0 case, a DS constant, missing edge class); all fixed |
| SPECTRAL.md | (1) Cluster repair audited: verified with a restricted-U Cauchy–Schwarz detail and a scale fix from Neon E934-4. (2) Theorem D: on the core of a near-extremal H, the number of distance-graph eigenvalues with absolute value ≥ αΔ is ≤ 3/α⁴ + o(1). (3) Robust Krein: Neon's degree-4 PSD test K4 (h(u) = (1−u²)(u−1/4)², ψ = (−1/2)^d) is first-order robust on the formal array (K4/(nΔ⁴) → −81/262144; tolerance ≈ 1.47%, Δ-independent). This gives the conditional Theorem K′: constant-accuracy stability of five 4-point distance/walk statistics would imply ≤ (3/2 − c)Δ³. | (1), (2): verified, mine with Neon review. (3): test found by Neon (E934-4), retracting my Δ^{−1/2} barrier claim; independently re-verified (k4_verify.py, exact). The hypothesis of K′ is OPEN; nothing below 3/2 is proved |
| T_STABILITY.md | CANDIDATE (not proved): first-order stability of the K4 statistics from Lemma S′/DS/Theorem G. New Lemma P: L¹ concentration of N_22(v,w) from rooted counts. This would give ω(L(G)³) ≤ (3/2 − c)Δ³ with explicit c ≈ 2.8·10⁻⁴⁴ (tstab_budget.py). | Chain: mine. Deterministic inequalities: 537,716 exact checks (tstab_audit.py), no violation. Neon E934-5: 4 minor gaps, all fixed; no substantive flaw found. NOT yet independently re-derived; the inherited S′/DS constants are hand-derived |
| APPROACH1_T3.md | Faron–Postle-style Ore-degree transfer at t = 3: the reduction is O(1/Δ) (lower order). | dead end, confirmed by Neon E934-1 |
| APPROACH2_T3.md | Neon's multi-root/type-cluster sketch (E934-1 §3). Steps (i)–(iii) give a conditional cluster lemma: ≤ 4 well-separated type-clusters of size ≥ (1/2 − o(1))Δ². Step (iv) fails. | dead end for bounding |E(H)|. My first refutation was itself partly wrong; Neon E934-2 corrected it, and both sides are recorded. The type-drift caveat and its repair are in GLOBAL_S.md (repair audited: SPECTRAL.md §1) |
| ASSESSMENT.md | First assessment: literature status, local tightness, DRG feasibility scan | — |

## The barrier (APPROACH2_T3.md, scripts/pk_sym.py)
For the formal array {Δ, Δ−1, Δ−1; 1, 1, Δ/2}, every intersection number p^k_ij is a nonnegative integer for every even Δ. Closed forms: p^3_22 = Δ²/4, p^3_23 = 3Δ(Δ−2)/4,
p^3_33 = (Δ−2)(5Δ−2)/4, etc. A distance-regular graph with this array would be a strong clique in L(G)^3 with (3/2)Δ³ − O(Δ²) edges.
So any argument that only double-counts pairs by distance pattern (2-point information) cannot prove (3/2 − c)Δ³. An improvement must use 3-point/type structure, or spectral information.
What excludes the formal array: multiplicity integrality (only Δ = 4, i.e. the Odd graph O4, survives up to Δ = 1000; not robust), and
**Krein q²₃₃ < 0 for all even Δ ≥ 8**. In its defining sum S = Σ_h k_h u_3(h)² u_2(h) = −(9/32)√Δ + O(1), the ratio S/max|term| → −9/8, so this is a first-order effect, not a cancellation.
Making it robust for approximate structures is open. The blockers are an upper bound λ₂(A) < (1/4 − o(1))Δ, delocalization of the projection, and (for the spherical-code route) an O(1) bound on
the dimension of the approximate −Δ/2 eigenspace. Neon outlined a route to the last one (≤ 48 + o(1)); it now has its globalization input via Theorem G, but is otherwise unverified.

## Small corrections recorded
- The truncated Witt graph W (Δ = 15) has a 7-factor with 1771 = 0.5247Δ³ edges that is a clique in L(W)³ (built and checked in scripts/approach2.py).
  So halving the H-degree does not bring the bound down to Δ³/2. (Neon's first figure, 253/450 ≈ 0.562, used the fractional degree 7.5.)

## Reproduce (Python 3, sympy, mpmath, networkx; all small)
- `python3 scripts/stab_audit.py`; `python3 scripts/stab_random.py <seed> <N>`; `python3 scripts/stab_check2.py` — master inequality / Lemma S audits.
- `python3 scripts/gen_audit.py <seed> <N> [--witt]` — Lemma S′ at all roots (exact Fractions).
- `python3 scripts/approach2.py 1` — C4 lemma, Witt 7-factor. `python3 scripts/pk_sym.py`, `python3 scripts/krein_terms.py`, `python3 scripts/pk.py` — barrier and Krein numbers.
- `python3 scripts/drg_scan2.py` — DRG multiplicity feasibility scan.

## AI reviews (ai_reviews/)
E934_1.md (stability lemma audit, approach 1, multi-root sketch), E934_2.md (attack on my refutation of the sketch), E934_3.md (audit of GLOBAL_S.md), E934_4.md (audit of SPECTRAL.md; found the robust K4 test), E934_5.md (adversarial review of T_STABILITY.md).
These are adversarial reviews by an AI model, not human refereeing.
