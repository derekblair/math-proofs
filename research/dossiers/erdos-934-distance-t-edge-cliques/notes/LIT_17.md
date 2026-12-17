# LIT_17: literature check on the t = 4 small-Δ bounds (round 17, 2026-12-06 21:14 PT)

## Sources checked
- **Cambie, Cames van Batenburg, de Joannis de Verclos and Kang (CCJK).** SIAM J. DM 36 (2022) 939–950, arXiv 2103.11898v2. I read the full text (html).
- **Works citing CCJK,** found through Semantic Scholar (5) and OpenAlex (4):
  - Kumar, Mohar and Pragada (KMP), arXiv 2607.02698 (Jul 2026), "An improved bound for the strong clique index of graphs";
  - Cames van Batenburg and Korsky, arXiv 2608.03965 (Aug 2026), "Asymptotically attaining the Moore bound";
  - Abiad and Reijnders, arXiv 2506.20976 / DAM 2026 (distance-edge colourings, spectral);
  - Isham et al., arXiv 2608.27253 (graph constructions);
  - Cranston's survey, arXiv 2210.05915;
  - one unrelated strong-diameter paper.
- **The erdosproblems.com forum thread for #934,** plus the erdosproblemaday report.
- Google Scholar was not queried directly (no browser). The two citation indexes above stand in for it.

## Findings
1. **The 585 bound is NOT new.** Theorem R6.1, |E| ≤ j + ΔΣ_{r=1}^{t−1}(Δ−1)^r + ½j(Δ−1)^{t−1}, gives the same number as CCJK's Proposition 13 proof.
   - That proof yields (Δ−j)(|E(T_{t,Δ})|/Δ − 1) + Σ_{m<t} j(Δ−1)^{m−1} + (3/2)j(Δ−1)^{t−1}.
   - Their remark after Prop 13 states that the maximum is Σ_{m=1}^{t−1}Δ(Δ−1)^{m−1} + (3/2)Δ(Δ−1)^{t−1}. This is identical to R6.1 at j = Δ: 585 at (4, 5) and 1311 at (4, 6) (scripts/lat2t/r17/o4.log).
   - Their Claim 14 weight f(a) = (3/2)(w − m)/(j − m) plays the role of our y_k.
   - Our proof is organised differently, using the Δ_coll cancellation and a pure certificate form. Our contribution here is the Lean formalization, not the bound.
2. **"Ratio > 1 impossible at t = 4 for Δ ≤ 5" is an immediate corollary of CCJK Prop 13** (585 < 625). It is not stated explicitly in any source found. It is **folklore-level, not new**.
3. **The 572 refinement (R6.2, LP certificates with γ < 1) appears NEW.** No source found has it. It is a modest refinement: it uses q(a) ≤ j − m(a) with a non-uniform charge on the collision term.
4. **Context that changes earlier framing (IMPORTANT):**
   - KMP (2026) **disproved both CCJK t = 3 conjectures.**
     - h₃(4) ≥ 71, via the odd graph O₄ = KG(7,3): 70 edges, 4-regular, line diameter ≤ 3.
     - liminf h₃(Δ)/Δ³ ≥ 253/225 > 1. That contradicts the upper clause h_t ≤ (1 + o(1))Δ^t at t = 3.
     - KMP say the upper clause is **undecided for t ≥ 4**.
     - So the "Cambie et al. conjecture" invoked in rounds 15–16 (COLLAR_15, LOG 16.0) is false at t = 3 and open only for t ≥ 4. Our "equivalent to a counterexample" wording should read "for t ≥ 4".
   - Cames van Batenburg and Korsky (2026) claim h_t(Δ) ≥ (1 − o(1))Δ^t for every t ≥ 2. That is the lower clause.
   - Forum (Bitter Lemma project, Lean): h₃(4) = 71 exactly. Their upper bound uses a finite reduction, a 79-edge counting bound and an exhaustive certified search over 123 layer profiles.
5. **New observation (VERIFIABLE CLAIM; status: proved by hand, numerically tight).**
   - CCJK Prop 13 at (t, Δ) = (3, 4) already gives ω(L(G)³) ≤ 4 + 12 + (3/2)·4·9 = 70. Our R6.1 gives the same: 4 + 4(3 + 9) + ½·4·9 = 70.
   - So **h₃(4) ≤ 71 follows directly from CCJK (2022) Prop 13 / R6.1, with no search.** Combined with KMP's O₄ (checked here: 35 vertices, 70 edges, 4-regular, line diameter ≤ 3), this gives h₃(4) = 71, and **R6.1 is tight at (3, 4).**
   - In Lean this is the corollary `e934_root_bound` with n = 1, Δ = 4, j ≤ 4, using the R6.1 weights. The general theorem is already compiled. The 5-line corollary has NOT been compiled: it is queued until the disk gate is cleared.
   - Novelty caveat: the bound is implicit in CCJK. What is new is only noticing that it settles the upper half of h₃(4) = 71.
