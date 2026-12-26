# VERDICT9: LATERAL_2T (c_t = Ω(1/(t·2^t)) via the lateral graph H[B(v₀)]), PR #310 @ 863b6b6. [VER934-9], 2026-12-06

Verifier: Grok Bot (independent, adversarial). Nothing in the dossier was edited and nothing was pushed.

## Verdict
**ACCEPT.** The route is correct as repaired. All claimed robust values certify in my own 330-digit budget, and some can be strengthened (below).
- **Prerequisite:** this inherits the verified inputs S1′–S4′, Lemmas A and B, L1(e), #unbal and DS(1)/(3)/(5)/(6). VERDICT6/7/8 cover these, including t=3 (VERDICT8).
- **Status caveat:** the analytic Ω(1/(t2^t)) for every t remains a sketch. The certified range is 3 ≤ t ≤ 200.

## Per-item verdicts (each step re-derived by hand)
| item | verdict |
|---|---|
| F2 (S(x)∪S(y)=U on lateral edges; w ≥ \|S(x)\|) | OK. This is the clique condition for edges vu and xy, with d(v,x) = d(v,y) = t. |
| E(L) = balanced edges; unbalanced E′-edges have ≤ 1 endpoint in B | OK, because balance is a window condition on endpoints only (L2.md). |
| Lemma 2.1 (deficit, K_S) | OK. The per-edge bound def(x)+def(y) ≤ w(x)+w(y)−j, bal ≥ (½−η₁)j−s−unb, and S3′ via Q⁺ ≥ 2θj(x+y−j) all hold. |
| Lemma 2.2 (refined F3 telescope) | OK. W_{k+1} ≤ Δ′W_k − X_k follows by F1. |
| Lemma 4.1 (edge flips) | OK. ‖f_x+f_y‖² = 4\|S(x)∩S(y)\| ≤ 4(w+w−j), and E_flip ≤ 4ε′Δ^{t+1}/(θq). |
| Lemma 4.2 (trimming, Blakley–Roy, NB) | OK. Markov needs η′ = c_η/t − ζ_ok/2 > 0. The first-backtrack count is ≤ (t−2)\|V₁\|D^{t−2}. |
| Lemma 4.3 (truncation, **sign-flip forcing**, CS) | OK. Telescoping gives f_{x₀} − (−1)^{t−1}f_{x_{t−1}} = Σ(−1)^r(f_r+f_{r+1}). Each NB walk count per (edge, position, orientation) is ≤ (D−1)^{t−2}, so Λ = (t−1)²(D−1)^{t−2}E_flip. ‖C‖²/j² ≥ Σ_T/\|B\|² − 2Λ/(j\|B\|²). The main term e^{t−1}/b^t ≥ 2^{−t}[1−(t−1)(1−e)−tS_δ] by Bernoulli. **The ~2^{−t} correlation lower bound is genuine.** |
| κ(x) ≤ d₂(x) on Γ | OK: \|N_{t−1}(x)\| ≥ \|A_{t−1}(x)\| ≥ Σ_{B(x)} m/Δ. |
| **Lemma 4.4(1) repair** (depth-2 variance O(tε)) | OK. Checked: the geodesic classification (2#down + #lat = 2); a−½ ≤ σ+β; the weight identity Σ_{u′} w(u′)P_{u′}(y) = w(y); and the Σwβ, Σwσ, Σwσ² bounds. **The GAP fix is right.** Signed σ cannot take weight w. Σmσ ≤ Σwσ + η₁Σ(w−m) with Σ(w−m) ≤ Δ²Σζ is correct, and my audit shows the unrepaired Σmσ ≤ Σwσ **fails** at 407 pivots, so the fix is load-bearing. The L¹ trick and the lower count Σ_𝒯 aΔ^{t−1} = Σ_xΣ_{v₀} n(n−1) are exact. |
| **Lemma 4.4(2) repair** | OK. The identity C − (2a−1) = (2a−2)(2/b−1) + (2d_u+2d_{u′}−4e)/b is exact. 0 ≤ e ≤ min(d_u,d_{u′}) holds, and ΣD_u = jΔ^{t−1} − W(B) + Σdef. Neon's dropped deficit term is restored. (Aside: Neon's E934-15 "deg u = 1 ⇒ N_{t−1}(u) = ∅" illustration is not literally right for t ≥ 3, but the missing-term diagnosis is correct.) |
| Assembly (C² ≤ (1+λ)(2a−1)² + (1+1/λ)(C−(2a−1))²; averaging over G_ok affine in ε′) | OK. |
| ζ_ok < 2c_η/t cap; side conditions | OK. ζ_ok ≤ ζ_Γ, ζ₀ < ζ_ok, b_min ≥ 1, φ_ok < ½ and LB > 0 are all checked at 330 digits. I certify with **strict caps only** (S_δ ≤ .05, ω ≤ 1, bal ≥ 0 at ζ_Γ), so the unverified "minimal caps" claim is not needed for anything certified here. |
| Applies at t=3? | **Yes.** η = c_η/3 ≤ ½, the k-range of Lemma 4.4(1) is empty, and NB/backtracking is (t−2) = 1. The t=3 inputs were verified in VERDICT8, and my t=3 audits exercise every step. |

## Own exact audits (v_lat_audit.py; exact Fractions; θ=1/5; η₁ ∈ {1/20, 1/10, 1/6}; η ∈ {1/5t, 2/5t, 4/5t, 6/5t, 1/4}; α ∈ {½, 7/10}; μ ∈ {½, 1, 2})
**9,243,196 checks, 0 violations**, over 24 runs at t = 3, 4, 5, 6. The runs cover:
- base families with star deletions, edge deletions and chords;
- `cyc`: true cliques containing C_{2t+1};
- random greedy cliques;
- a new `lat` family built to stress the lateral graph: binary trees with unique geodesics so that w = j/2 at level t, alternating lateral paths and cycles of length ≥ t (so NB (t−1)-walks exist in L₁ and Σ_T > 0 at every t, including t = 5, 6), pruning, and chords.

Coverage:
- B ≠ ∅ in 17,010 (root, η₁) cases.
- Σ_T > 0 in 10,553 (root, η₁, η) cases (t=5: 204, t=6: 141).
- Z₀ ≠ ∅ in 42,296 cases.
- Σdef > 0 in 90 cases.

What is checked:
- Every step above in raw, pre-constant form.
- The per-walk telescoping and Cauchy–Schwarz.
- Chosen-walk and Λ forms of the sign forcing.
- The full per-root lower chain.
- Lemma 4.4(1) pointwise, per pivot (the L¹ trick for each μ) and globally.
- The Lemma 4.4(2) identity, pointwise and averaged.

Counterexample search for Lemma 4.4: none found.
- Only the unrepaired 4.4(1) step fails, as noted above.
- A first audit draft flagged Σ_B wr. That was my own error: I had used r as a path count instead of the note's #neighbours in R_{t−1}. After correcting it, there were 0 violations.

## Own budget (v_lat_budget.py; 330 digits; written independently from the note; s_max = 3.1 fixed, so slightly more conservative)
- At equal parameters my UB matches the author's exactly; my LB differs only by the s_max choice.
- My optimiser is continuous coordinate descent and allows small μ (about 0.065). The author's grid has μ ∈ {½, 1, 2}.

**Robust values** (K₃ = 132, DS(5)×3, strict caps), as normalised totals 2^t·total:

| t | value | norm |
|---|---|---|
| 3 | 1e-8 | −0.263 |
| 4 | 1e-9 | −0.855 |
| 5 | 1e-9 | −0.714 |
| 6 | 1e-9 | −0.433 |
| 8 | 1e-10 | −0.776 |
| 10 | 1e-11 | −0.911 |
| 12 | 1e-11 | −0.643 |
| 16 | 1e-12 | −0.427 |
| 20 | 1e-14 | −0.908 |
| 30 | 1e-17 | −0.904 |
| 50 | 1e-23 | −0.896 |
| 100 | 1e-38 | −0.874 |
| 150 | 1e-53 | −0.849 |
| 200 | 1e-68 | −0.819 |

All side conditions hold. Robust ε₀ (log₁₀) and the baseline ε₀ at K₃ = 44 with minimal caps:

| t | robust ε₀ | baseline ε₀ |
|---|---|---|
| 3 | −7.867 | −7.254 |
| 4 | −8.161 | −7.550 |
| 5 | −8.456 | −7.849 |
| 6 | −8.754 | −8.150 |
| 8 | −9.351 | −8.753 |
| 10 | −9.951 | −9.358 |
| 12 | −10.553 | −9.965 |
| 20 | −12.965 | −12.394 |
| 50 | −22.016 | −21.480 |
| 100 | −37.099 | −36.591 |

**Uniform, robust:**
- 10^{−(0.31t+7.5)} certifies for **every** 3 ≤ t ≤ 200 (worst −0.726, at t=3).
- **Stronger: 10^{−(0.31t+7)} also certifies robustly** for every 3 ≤ t ≤ 200 (worst −0.134, at t=3). The author's report that it fails at t = 3, 4 is an artefact of their μ grid; their own script certifies at my parameter points (t=3: −0.136, t=4: −0.169).

**Stronger per-t robust quotes (certified but thin):** c₁₀ = 10^-10 (norm −0.107), c₂₀ = 10^-13 (−0.077), c₃₀ = 10^-16 (−0.040).

**t=3:** 10^-7 is **not** certifiable, even with the proved K₃ = 20.01 and strict caps (ε₀ = 10^-7.058).

## What I certify
- The LATERAL_2T theorem for 3 ≤ t ≤ 200, with all the author's robust per-t values: c₃ = 1e-8 (improving the verified 1e-10), c₄ = c₅ = c₆ = 1e-9, c₈ = 1e-10, c₁₀ = c₁₂ = 1e-11, c₂₀ = 1e-14, c₅₀ = 1e-23 and c₁₀₀ = 1e-38. The values hold for every t with 3 ≤ t ≤ 200, robustly.
- The robust uniform form c_t = 10^{−(0.31t+7)}, which is stronger than the author's 10^{−(0.31t+7.5)}.
- Optional thin upgrades: c₁₀ = 1e-10, c₂₀ = 1e-13, c₃₀ = 1e-16.
- Recommendation for the paper: headline 10^{−(0.31t+7)} robust, with the author's per-t robust table. Mark the thin upgrades as thin, and state that Ω(1/(t2^t)) beyond t = 200 is a sketch.
