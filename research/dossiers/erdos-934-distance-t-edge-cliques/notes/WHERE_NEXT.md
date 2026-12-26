# Where else does the Krein/Schur test bite? (6 Dec 2026, ~1 AM PST) — assessment, not a result

## 1. t = 2 (strong clique index, FGST 5/4): dead end for this method
- **Status:** Lu–Qiao–Ying–Song, arXiv:2611.38638 (v1, 28 Nov 2026), "The Proof of the Faudree–Gyárfás–Schelp–Tuza Conjecture".
  - Claims ω(L(G)²) ≤ Δ² + ⌊Δ/2⌋² for loopless multigraphs. The even case uses a "weighted flag algebra" (extending Davey et al.'s local flag algebras), with a 4,110-factor exact certificate. Section 2 is in Lean 4.33.1; the odd Δ ≥ 9 case is separate, plus finite small-degree checks.
  - Release: github.com/rewere143-cell/fgst-strong-clique (created 22 Nov, last push 28 Nov 2026), with verifiers (Python + C17) and SHA-256 data.
  - It is unrefereed. I did not replay it (needs a C compiler run on ~35 MB of data; not attempted under the no-installs / ≤2-process rules).
  - If correct, t = 2 is closed at 5/4. That supersedes KMP's 2607/1987 and the Δ-form corollary 1.2975Δ² of PR #307.
- **Why the Krein test cannot help, whether or not LQYS is right:**
  - The method works only near a *non-existent* formal extremal structure. It turns stability at the local-count maximum into a first-order Krein violation.
  - At t = 2 the CCJK/Śleszyńska-Nowak local count maximum is 3/2·Δ². So the method gives 3/2 − c₂, worse than Faron–Postle's 4/3.
  - The true extremal C5-blowups are real graphs, and every positivity test is satisfied on real graphs. No test separates anything at or below 5/4.
  - There is no known stability structure at 2607/1987 to linearise around.
- **β problem (PR #307, bipartite Ore-degree, 0.2975 vs. conjectured 1/4):** dead end for the same reason. The conjectured extremal (K_{Δ,Δ}-type) is real, and 0.2975 is not the local-count optimum of a formal array. LQYS does not imply the Ore-degree statement; PR #307 keeps its content.

## 2. h_t (Erdős–Nešetřil, whole graphs with diam L(G) ≤ t): a free corollary, now in the paper
- E(G) is a clique of L(G)^t, so h_t(Δ) ≤ (3/2 − c_t)Δ^t + 1 for every t ≥ 3 (paper Corollary cor:ht; c₃ = 10⁻³⁶ verified, c_t for t ≥ 4 AI-verified; not peer reviewed).
- erdosproblems.com/934 and KMP list 3/2·Δ^t + 1 as the best known. So this is the literal Problem #934 statement improved.
- **Is there more for whole graphs (H = G)?** No cheap gain. Low-degree vertices still force the core truncation, so the chain and the constants are unchanged.

## 3. A "reasonable" c₃ (≥ 10⁻⁶)? Feasibility probe: scripts/exponent_probe.py (log beside it)
- **Method:** the same audited t = 3 budget (same coefficients), with only the parameter chain replaced by hypothetical better stability exponents.

| scenario | threshold for c₃ |
|---|---|
| S0 current (ζ=ε^0.8325, ε′=ε+1.5√ζ, η=ε′^{1/3}, β₀=44ε/ζ, λ_C ∝ ε^{1/3}) | 10^−35.4 |
| S1 L² balance only (η=ε′^{1/2}) | 10^−30.4 |
| S2 no core/globalisation loss (ε′=10ε, ζ=β₀=0), η=ε′^{1/3} | 10^−15.9 |
| S3 = S1+S2 | 10^−14.6 (saturates: λ_C ∝ ε^{1/3} now dominates) |
| S3 + λ_C ∝ ε^{1/2} | 10^−10.8 |
| S3 + λ_C linear | 10^−10.6 |
| fully linear (η=ε′=10ε, λ_C=10ε·67.5) | 10^−6.55 |
| fully linear, η=100ε | 10^−6.95 |

- **Reading:**
  - The tiny constant comes from three power losses, in this order of cost: (i) core truncation/globalisation (ζ, √ζ, 44ε/ζ): about 20 orders; (ii) the |C| bound λ_C ∝ ε^{1/3} from max-root balance: about 4–8 orders; (iii) the threshold (Chebyshev) balance η = ε′^{1/3}: about 1–5 orders.
  - Even fully linear stability with the present crude coefficients gives only ≈ 10⁻⁷. Reaching ≥ 10⁻⁶ would also need the 1/Δ ≤ 2ε and 2913/Δ, 2000ε bookkeeping cleaned up.
  - Linear stability is doubtful. The CCJK deficits (Claim 14's Q) are quadratic in the deviation (w,m) − (j/2,j/2). So the L¹ deviation that enters the Krein bounds is only O(√ε) unless the first-order variation of K_h vanishes along deficit-free directions. Realistic target: ≈ 10⁻¹⁰ to 10⁻¹¹ (S3 with λ_C ∝ √ε).
- **Direct SDP / flag-algebra certificate on 4-point statistics:**
  - This is the route that just worked at t = 2 (Davey et al.; LQYS). For t = 3 it needs local flag algebras rooted at a vertex with Δ, Δ², Δ³ scaling and distance-3 types.
  - It can't be prototyped here: no SDP solver on the box (scipy has LP only), and installs are not allowed.

## Recommendation
1. **Most promising (plan):** remove the core truncation by a degree-weighted Krein test on all of V(H), i.e. ψ-weights times deg_H/Δ. This targets loss (i), the 20-order term.
   - First check whether the Schur/Gram argument survives weighting: G_ψ∘G_ψ stays PSD under diagonal scaling D G D, so yes formally. The work is redoing Lemma S′ / Theorem G averages with weights instead of the C/Bad split.
   - Expected payoff by the probe: c₃ from 10⁻³⁵ to ≈ 10⁻¹⁵, and then to ≈ 10⁻¹¹ with an L² version of the |C| bound.
2. **Second:** an SDP/local-flag-algebra certificate for t = 3. High ceiling, but needs an SDP solver (cvxpy+SCS or CSDP). That install has to be flagged and approved first.
3. **Dead ends for Krein:** t = 2 (any form) and the β problem.
