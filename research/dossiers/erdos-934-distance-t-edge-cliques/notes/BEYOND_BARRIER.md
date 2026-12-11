# BEYOND_BARRIER — methods outside the 4^{-t} error model (Round 8, **CANDIDATE**)

**Status: CANDIDATE / SKETCH. Nothing in this file has been independently verified.** The verified results are still c₃ = 10⁻¹⁰ (T3_SQF, VERDICT8; 10⁻¹¹ via VERDICT5) and c_t = 10^{-(0.62t+8)} for t ≥ 4 (VERDICT7).

> **Round 9 pointer:** the lateral-bipartition route (item (ii) below) is now written out in full, with repairs, a certified budget and exact audits, in **notes/LATERAL_2T.md** (CANDIDATE; robust uniform 10^{−(0.31t+7.5)} for 3 ≤ t ≤ 200). The "repairs not yet written out" remarks below refer to round 8.
Labels: **PROVED** means a complete argument has been written down, but it is *not* independently verified. **SKETCH** means the architecture is complete but the bookkeeping or constants are uncertified. **HEURISTIC** means a scaling argument. **REFUTED** means the route provably cannot beat 4^{-t}.
Sources: my formal-array probes (scripts/beyond/formal_krein.py, absbound.py, krein_t*.log), Neon E934-14 (full report in notes/NEON_E934_14.md, scripts in scripts/beyond/neon14/), and the Neon review E934-15 (see the end of this file).

## Summary
1. **The 4^{-t} barrier is real for every level-2 (Bose–Mesner) certificate.** Neon Thm 2.1 (PROVED, unverified) covers *any* PSD test T, including non-ℝ[A] kernels D h(A) D, Christoffel–Darboux kernels, spectral projections and SDP duals. On the formal array, −tr((P̄∘Q̄)T) ≤ (C_t + o(1))·4^{-t}·‖T‖_{ℓ¹}, with C_t = 12 for even t and 15 for odd t (the report says these are attained). Routes (c) (non-ℝ[A] tests) and (e) (Lovász-θ on L(G)^t, which is complete on the formal array) are therefore **REFUTED** as ways past the barrier.
2. **The most promising escape is the lateral-bipartition route** (rooted, Terwilliger-level, outside the Bose–Mesner algebra 𝒜). The claim is **c_t = Ω(1/(t·2^t))** (Neon Thm 4.2, labelled "PROVED modulo SQRT_FREE inputs"; here it is a **CANDIDATE/SKETCH**). This would halve the exponential rate, from 10^{-0.60t} to 10^{-0.30t}. It is still exponential, not polynomial.
3. **t-uniform or polynomial c_t: not achieved.** There is a clear sticking point (below). On an exact DRG with the formal array, the same mechanism together with Cauchy interlacing gives a t-uniform Θ(1) contradiction (Neon Thm 4.1, PROVED for DRGs). The missing ingredient for real graphs is a non-Frobenius spectral or cut statement.

## Part I — formal-array analysis (F1–F3), plus the precision heuristic
### F1–F3: the formal array as a hypothetical DRG (scripts/beyond/formal_krein.py, absbound.py; logs krein_t*.log)
- **F1 (computed, exact in the Δ→∞ limit; numerically at Δ = 10⁸, t = 3..8):** the eigenvalue −Δ/2 has spherical function u(d) → (−1/2)^d, which is ψ. Its multiplicity is m_ψ = 2·4^{t−1}, independent of Δ, while n ≈ 3Δ^{t−1}. Since the spherical functions are orthogonal for the weights k_d, Ψ = Σ_d ψ(d)A_d = (n/m_ψ)E_ψ, so G_ψ = Ψ² has rank m_ψ.
- **F2 (computed):** the only negative Krein parameters are q^k_{ψψ}: k a bulk eigenvalue (≈ ±c√Δ), and k = ψ itself for even t. Normalised by the L¹ scale Σ_l (k_l/n)|u_iu_ju_k| the ratio is ≈ −0.82 for every t. But that L¹ scale is ~4^{−t}, because ψ(t)² = 4^{−t} carries the weight k_t/n = 2/3. On a DRG, any PSD test T symmetrises into the Bose–Mesner algebra, so at the formal level every Schur-pair certificate tr((G_φ∘G_χ)T) ≥ 0 reduces to Krein conditions. Only ψψ-conditions are violated, and their violation is O(4^{−t}).
- **F3 (computed):** absolute bound. rank(E_ψ∘E_ψ) ≤ m_ψ(m_ψ+1)/2, but its effective rank tr(E∘E)²/‖E∘E‖_F² = n/Σ_l k_l ψ(l)⁴ equals 1.293, 1.323, 1.331, 1.333 × m_ψ(m_ψ+1)/2 at t = 3, 4, 5, 6. So the effective-rank form is violated by a factor → 4/3, uniformly in t. This is a t-uniform multiplicative obstruction on the formal array.
### Why F3 does not directly beat the barrier (precision heuristic, SKETCH)
To transfer F3 to a real near-extremal graph we need Ψ ≈ λE with E a projector of rank ≈ m_ψ, in relative Frobenius norm δ ≪ 1/3. The identity Ψ² ≈ λΨ is exactly the statement g(v,w) ≈ x_target(d(v,w)). On pairs at distance t−1 and t the target is 6·2^{−t} (up to normalisation), while stability controls a(v,w) − τ only to ‖·‖₂ ≈ √ε (P₂² = O(ε), SQRT_FREE Lemma C). Hence δ ≈ ε·4^t, and the robust absolute bound needs ε ≲ 4^{−t}: the same rate. The 4/3 margin is uniform, but the perturbation sensitivity is again governed by the 2^{−t} ψ-signal.
### A precision principle (HEURISTIC)
On the formal array, every infeasibility certificate we could find goes through the ψ-eigenspace: the Krein ψψ conditions, and the absolute bound for E_ψ. No Krein parameter without ψ is negative, and the bulk multiplicities are ~n, so their absolute bounds hold. Pair statistics see ψ only through a(v,w) − 1/3 = O(2^{−t}): the two-state chain on (A_{t−1}, B) has second eigenvalue −1/2, and the radius-(t−1) balls are tree-like, so local statistics at shorter range carry no signal. Any certificate whose formal margin is a function of ψ-statistics therefore needs pair-statistic precision 2^{−t}. With ℓ² precision √ε this gives ε ≲ 4^{−t}. An ℓ¹-precision certificate (precision ε rather than √ε) would give ε ≲ 2^{−t}, which is still exponential. A polynomial or t-uniform c_t would need an obstruction that is visible at Θ(1) precision, for example a combinatorial count that the formal array violates by Θ(1). We did not find one.

**Neon E934-14 audit of F1–F3: confirmed** (independent 100-digit mpmath check).
- θ_ψ = −Δ/2 − 1 + O(1/Δ).
- u_d = (−1/2)^d (1 − (d−3)/Δ + …).
- m_ψ = 2·4^{t−1}(1 + O(1/Δ)).
- The bulk eigenvalues are 2√(Δ−1)cos(rπ/t).

On F2 Neon gives a refinement: the negative triples are (ψ,ψ,r) with r an even bulk index (normalised ratio → −9/11), plus (ψ,ψ,ψ) for even t (ratio → −3/5). F3's ratio is 8/3·16^{t−1}/binom(m_ψ+1, 2) → 4/3.

**Route (a) (robust effective rank).**
- Neon proves a one-root concentration statement: U is within O(t²ε) relative Frobenius error of a rank-m_ψ projector.
- It also proves a Schur-truncation effective-rank inequality.
- It then exhibits an obstruction: blow-ups of spherical 2-distance sets / SRGs (e.g. srg(4941,1820,775,609)) pass all Krein, Neumaier and Delsarte LP bounds yet spike only on a δ·4^{-(t−1)} fraction of pairs.
- So route (a) stays at **4^{-t}**. This is consistent with my precision heuristic.

**Route (d) (pure spectrum of A on the clique set): REFUTED.** The formal spectral measure (positive multiplicities) reproduces every moment tr(A^k).

## Part II — the lateral-bipartition route (CANDIDATE)
Setup: fix a root v₀ with j = deg_H v₀, A₁ = N_H(v₀) and B = B(v₀) ⊆ A_t(v₀). Let L_{v₀} = H[B]. For x ∈ B, let S(x) = {u ∈ A₁ : d(u,x) = t−1} and f_x = 2·1_{S(x)} − 1 ∈ {±1}^j. The clique condition gives **S(x) ∪ S(y) = A₁ for every H-edge xy in B**, so f_y ≈ −f_x along lateral edges.

- **Thm 4.1 (exact DRG with the formal array; PROVED, short).**
  - Each component of L_{v₀} is bipartite and Δ/2-regular, with f = ±v_c on component c.
  - The correlation matrix C = avg f_x f_xᵀ then has rank ≤ m (the number of components). So ‖C‖_F²/Δ² ≥ 1/m.
  - But distance-2 regularity (a₂ = 1/2) forces C_{uu'} = O(1/Δ) off the diagonal.
  - (1) The Moore bound on the components gives Δ ≤ 2^{t−1} + O(1). This is tight at O₄, t=3.
  - (2) If λ₂(G) < Δ/2, which holds for large Δ on the formal array, Cauchy interlacing forces m = 1. That is a **t-uniform** contradiction.
- **Thm 4.2 (real graphs; CANDIDATE).** Under the SQRT_FREE stability inputs (Lemmas S′, DS, A, B; θ = 1/5, η₁ = 1/6):
  - **Lemma 4.1:** the edge sign-flip energy is Σ_{xy∈L} ‖f_x+f_y‖² ≤ (4J²/θj)·ε′Δ^t.
  - **Lemma 4.2:** one-shot degree trimming plus Blakley–Roy give ≥ |V(L₁)|(Δ/2)^{t−1}(1 − O(t³ε′) − O(t/Δ)) non-backtracking (t−1)-walks.
  - **Lemma 4.3:** collisions are controlled by Σ_x(1 − k_{t−1}(x)/Δ^{t−1}). Telescoped sign propagation along the walks, followed by Cauchy–Schwarz, gives (1/j²)Σ_{u≠u'} C_B(u,u')² ≥ ½·2^{-t} − 1/j.
  - **Lemma 4.4:** a depth-2 variance bound, E_{d(u,u')=2}(a(u,u') − ½)² = O(tε), together with C_B ≈ 2a − 1.
  - Combining these gives a contradiction once tε ≪ 2^{-t}, so **c_t = c₀/(t·2^t)**.
- **Why this escapes the barrier (my reading):** the statistic is a *variance* (C_B², with signal 2^{-t}), and the errors enter it *linearly* in ε (energy, collisions, depth-2 variance). That is exactly the "ℓ¹-type precision gives 2^{-t}" case of the precision heuristic in Part I, realised by a rooted constraint that 𝒜 cannot see.
- **My own spot-check (SKETCH level, not a verification).**
  - I re-derived the main counts of Lemma 4.3, namely ΣT̃/|B|² ≈ 2^{-t} and the telescoping loss O(t²ε′) relative to the main term, and found no gap.
  - The collision bound uses N^{L₁} ≤ N^G and the monotonicity of n − min(n,1). It is uniform in v₀, but it costs O(ε·2^t) relative to the main term, which is the binding constraint ε ≪ 2^{-t}.
  - Lemma 4.4(1) needs the most scrutiny: the reverse double counting and E[f] ≥ −O(tε). So does the exact identity Σ_{u'} w_u(u')P_{u'}(y) = w_u(y), which has only been checked numerically (3,504 checks).
- **Numerics:** 3,504 exact checks of the deterministic inequalities of Lemmas 4.1–4.4 on 24 instances (O₄, truncated Witt, PG(2,3), C_{2t+1}[3], W(3), O₅, and 80% subsamples), with 0 violations. This is evidence, not proof.
- **Constants (HEURISTIC, Neon §5.3):** with K₃ = 44, the estimates are log₁₀c_t ≈ −8.6 (t=3), −9.0 (t=4), −10.2 (t=10) and −37 (t=100), against −70 for the SQRT_FREE route at t=100. **There is no budget script yet**, so these are not certified. The next step would be an exact budget script in the style of sqf_budget.py.

## Sticking point (the honest gap to poly(t) or Θ(1))
- The 2^{-t} is combinatorially sharp *for this one-root statistic*. If L_{v₀} splits into m = 2^{t−1} bipartite girth-2t components carrying independent sign vectors, then E[C_B²] = 2^{-(t−1)}, which costs only ε ~ 2^{-t} in the distance-2 variance.
- Getting to Θ(1) or 1/poly(t) needs one of two things for ε-extremal cliques with ε = Θ(1) or 1/poly(t):
  - a **non-Frobenius** statement, namely that L_{v₀} cannot typically split into many conductance-½ pieces (equivalently, a gap λ₂(G) < (½ − c)Δ on the relevant sets); or
  - a multi-root interaction argument.
- In Frobenius or one-root form, such a split perturbs the global operator by only O(4^{-(t−1)}), so it is invisible. This is the precise point where Thm 4.1(2) fails to robustify.

## Status of claims
| Claim | Label | Verified? |
|---|---|---|
| F1–F3 on the formal array | PROVED (computed; Neon re-derived analytically) | no |
| Level-2 barrier, C_t = 12/15 (Neon Thm 2.1) | PROVED (written proof) | no |
| Routes (c), (d) on A, (e) cannot beat 4^{-t} | REFUTED (via Thm 2.1 / moments) | no |
| Route (a) obstruction (SRG blow-up) | SKETCH | no |
| Precision principle | HEURISTIC | — |
| Thm 4.1, exact DRG with the formal array | PROVED (short) | no |
| **Thm 4.2, c_t = Ω(1/(t·2^t))** | **CANDIDATE / SKETCH**: GAP in 4.4(1), ERROR (fixable) in 4.4(2), per E934-15; repairs proposed but not yet written into a full proof | **no; needs repairs written out, an independent verifier, and a budget script** |
| Explicit constants (≈10^{-(0.3t+7)}) | HEURISTIC | no |
| t-uniform / polynomial c_t | OPEN (sticking point above) | — |

## Neon review E934-15, Part 2: hostile self-referee of Thm 4.2 (AI review, *not* independent; full text in notes/NEON_E934_15.md)
- **OK:** Lemma 4.1; Lemma 4.2; Lemma 4.3(1) (the collision bound: sound, with the implicit hypotheses ε ≤ 1/216000 and tε = O(1), and the DS(3)+(5)+(6) breakdown to be written out); 4.3(2) (the edge multiplicity 2D_max^{t−2} is exact, tight on K₂ at t=2); 4.3(3).
- **GAP, fixable, in Lemma 4.4(1).** The 2-step classification, the identity Σ w_u P = w_u, the Cauchy–Schwarz on S_u and the bad-walk telescope are sound. But:
  - (a) The *signed* term S_u is controlled under G-weights w_u(u'), while the target uses H-weights m_H(u,u') ≤ w_u. Proposed repair: use |S_u| ≤ η₁ together with Σ(w_u − m_H) ≤ Δ²Σζ = O(tε)|S|Δ².
  - (b) The reverse double counting must restrict to good x, and it contains a Δ² vs Δ^{t+1} typo.
  - (c) The triangle contribution is unproved. Proposed repair: (F3) at m = 1.
  - (d) E[S_u] is O(tε), not O(ε).
  - (e) The probability space must be made explicit.
- **ERROR, fixable, in Lemma 4.4(2).** The displayed pointwise inequality is false as stated. Counterexample: deg u = 1 gives LHS = 1 but RHS = O(tε). Repair: add (2Δ^{t−1}/|B|)(d₂(u) + d₂(u')); on average this costs O(tε) by 4.3(1).
- **Thm 4.2 proof** omits the factor Δ²/j² ≤ 4 and the step C_B² ≤ 8(a−½)² + 2(C_B − (2a−1))². These are harmless.
- **Neon's conclusion:** after the repairs, c_t = Ω(1/(t·2^t)) survives. **My status: CANDIDATE.** The repairs look routine, but they have only been described, not written out. Neon authored this route, so its self-review is not independent.
