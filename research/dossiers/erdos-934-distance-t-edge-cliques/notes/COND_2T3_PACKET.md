# COND_2T3_PACKET — conditional ε ≥ Ω(2^{−2t/3}/t) for expander lateral pieces (round 10c, CANDIDATE packet)

**Status.** CANDIDATE, not verified. The lemma-level items in §2 are written in full and audited, and are ready for an independent verifier. The assembly in §3 is written in full, but its constants are O(·)-level: there is no numerical budget yet. Two numeric inputs are not yet pinned (§4).
**Authors.** Lemmas 5.1, 6.1, 6.3, 6.4 and Props E1-A/B are by Neon (E934-17/18/19). Lemma 5.2, Lemma P, the §6.2 twin analysis and all audits marked "mine" are my own. Every Neon lemma listed here has been re-derived and audited by me unless the table says otherwise.

## 1. Statement
Setting and notation: LATERAL_2T §0 (θ = 1/5, η₁ = 1/6, caps ζ_ok ≤ ζ_Γ ≤ 10⁻³, Γ, G_ok, K_*). L(v) = H[B(v)] is the lateral graph, and L₁(v) is its trimming (LATERAL_2T 4.2). A *large piece* of L₁(v) is a connected component K with d̄_K ≥ (½ − η')Δ and |K| > ½ d̄_K^{t−1}.

**Hypothesis H_exp(C, δ').** For all directed edges (v₀, u) ∈ 𝓔_Γ^good outside a set of edge-mass ≤ ε, both of the following hold, in both directions (v₀, u) and (u, v₀):
- (i) Every large piece K of L₁(u) has σ₂(B^{≤1}_K) ≤ C√Δ, where B^{≤1}_K is the truncated K-to-fibre matrix of Lemma 6.1 at the adjacent root.
- (ii) The normalised signless Laplacian I + N restricted to K has second eigenvalue > δ'. So each large piece contributes at most one eigenvalue ≤ δ'.

**Theorem C (conditional; CANDIDATE).** Fix t ≥ 3, C ≥ 1 and δ' ∈ (0, 1). Let H be a t-strong clique in G with Δ(G) ≤ Δ and |E(H)| ≥ (3/2 − ε)Δ^t. Suppose H satisfies H_exp(C, δ') and Δ ≥ Δ₀ := K₀C²2^{t}/(tε)² (so at ε ≈ 2^{−2t/3}/t, Δ₀ ≈ K₀C²2^{7t/3}). Then
  ε ≥ c(δ')·min( 2^{−2t/3}/t , t^{−5/2}2^{−t/2} ),
with c(δ') > 0 depending only on δ'. For large t the first term is the binding one, so ε = Ω(2^{−2t/3}/t). That beats the verified 2^{−t} rate of LATERAL_2T (VERDICT9).
**What the hypothesis excludes, and why it is needed.** Aligned O₄-quotient pieces (Escape 1, §5) are not expanders. Neon's Hadamard-block feasible array shows they are consistent with every rooted constraint at ε = 1/(2r) ≥ 2^{−t}. So without H_exp these tools give no gain over 2^{−t}. Conversely, Escape 2′ (Johnson-block expanders) satisfies H_exp and all rooted constraints at ε ≈ 2^{−t/2}/t. **So the true conditional rate lies between 2^{−2t/3}/t (Theorem C) and 2^{−t/2}/t (barrier).**

## 2. Inputs (each verifier-checkable on its own)
| item | statement | where | proof status | audit |
|---|---|---|---|---|
| V | LATERAL_2T §0–6 upper side UB_Γ, Lemma B, L1(e), Lemma 2.1, DS | LATERAL_2T, VERDICT9 | verified | — |
| 5.1 | adjacent-root fibres: misses ≤ 𝓜, excess, ‖B^{≤1}H − I‖² ≤ 2𝓜/Δ^{t−2} | NEON_E934_17, BEYOND_2T §4 | re-derived by me | 1,044,738 exact, 0 viol. (mine) |
| 5.2 | child balance |φ_w − 2δ_w| ≤ ζ_wΔ + g + 2s_w + 2(w−m)_w, plus summed form | BEYOND_2T §5, tightened in NEON_E934_18 §1(b) | mine + Neon tightening | 138,692 pointwise (mine) |
| 6.1 | robust mass-weighted Step 1 (Davis–Kahan, Perron rounding) | NEON_E934_18 §2, BEYOND_2T §8.2 | line-by-line audited by me | 250,161 incl. P (mine); 1,472 (Neon) |
| P | piece size n ≥ d^{t−1} − (t−2)D^{t−2} − Δ^{t−1}κ̂̄ | BEYOND_2T §8.1 | mine | in the 250,161 |
| 6.4 | mass in small pieces: ᾱ² ≤ O(tε + t⁵ε²2^t), explicit | NEON_E934_19 §1 | re-derived by me (structure; constants Neon's) | ingredients exact (mine, §6), 33,023 (Neon) |
| 6.3(1) | ν̃_b ≤ μ_b δ_b^eff (pointwise twin-killing) | NEON_E934_18 §3 | re-derived by me | 1,441 (Neon) |
| 6.3(2) | explicit 𝔼Σν̃(δ^eff)², 𝔼Σν̃μ, 𝔼Σν̃ | NEON_E934_19 §2 | **Neon only; I have not re-derived the full constant chain** | 20,679 (Neon) |
| tr | tr(C_X C_Y) ≤ j + Σ_{w≠w'}C²/(2α_Xα_Y) (exact) | NEON_E934_19 §2(1) | re-derived by me (3 lines) | exact, §6 (mine) |

## 3. Assembly (proof of Theorem C from §2)
Average over (v₀, u) ∈ 𝓔_Γ^good. Neon's γ_Γ normalisation bounds Δ|S|/|𝓔_Γ^good|.
1. **Pieces.** At root u take K'_b = the large pieces of L₁(u). The rest of B(u) is three things:
   - Z₀(u), with |Z₀| ≤ K_zε'Δ^{t−1} (LATERAL_2T 4.2(2));
   - components of low average degree, whose mass is O(η₀/η') by Markov on D − d̄_K, using E₁ from LATERAL_2T 4.2(3);
   - small components, whose mass averages to ᾱ = O(√(tε) + t^{5/2}ε2^{t/2}) (Lemma 6.4).
   This defines ψ_rem. The cut Φ_cut is only to Z₀ and is O(ε'), because components have no cut edges inside L₁.
2. **Count.** By Lemma P (or directly from |K| > ½d̄^{t−1}), r(u) := #large pieces ≤ |B(u)|/(½((½ − η')Δ)^{t−1}) ≤ R_t := (2 + 2S_δ)2^{t}(1 − 2η')^{−(t−1)}. With η' = 1/(4t), R_t ≤ 2^{t+1}·e^{1/2}(1 + S_δ).
3. **Spectral rank.** By H_exp(ii), the δ'-spectral space of I + N(v₀) gets at most one dimension from each large piece. The rest has h-mass ≤ D·(mass of rest), so r*_δ'(v₀; α') ≤ R_t with α' = O(ψ_rem).
4. **Reverse Step 1.** Apply Lemma 6.1(3) at (u, v₀) with s ≤ R_t and σ₂ ≤ C√Δ (H_exp(i)): η_DK ≤ 64√2·C√(2(R_t + 1)/Δ)/q + O(𝓜/Δ^t + ε + τ + α'). With Δ ≥ Δ₀ this is ≤ tε (τ: see §4(a)).
5. **Twin-killing and Hölder.** Lemma 6.3(1) gives ν̃_b ≤ μ_bδ_b^eff. Put A := Σ_bν̃_bμ_b and B := Σ_bν̃_b(δ_b^eff)², both bounded explicitly by Lemma 6.3(2)/(tr). Let G = {b : δ_b ≤ ½}. Then Σ_{b∉G}ν̃_b ≤ 4B. Pointwise, ν̃_b^{5/3} ≤ (ν̃_bμ_b)^{2/3}(ν̃_b(δ_b^eff)²)^{1/3}. With Hölder over b ∈ G, (Σ_Gν̃)^{5/3} ≤ r^{2/3}A^{2/3}B^{1/3}. Over edges, Jensen on the left and Hölder (2/3 + 1/3) on the right give
   (𝔼Σν̃ − 4𝔼B)^{5/3} ≤ R_t^{2/3}(𝔼A)^{2/3}(𝔼B)^{1/3}.
6. **Conclusion.** Lemma 6.3(2)(4) gives 𝔼Σν̃ ≥ ½ − O(tε + η_DK + ψ_rem). And 𝔼A, 𝔼B = O(tε + η_DK + ψ_rem + ᾱ). So for ε below the stated threshold the left side is ≥ (1/4)^{5/3}, and the right side is ≤ R_t^{2/3}·O(tε). Hence tε ≥ c·R_t^{−2/3}, i.e. ε ≥ c2^{−2t/3}/t. The ᾱ-term requires t^{5/2}ε2^{t/2} ≪ 1, which gives the second branch of the min. ∎ (modulo §4)

## 4. What is NOT yet pinned (the verifier should treat these as gaps)
(a) **τ's constant.** τ_u ≤ 4ε'_u/(θq_u²e_uδ') uses 2E(L(u)) ≥ e_uΔ^t. This is LATERAL 4.2(3) "without trimming" (BEYOND_2T §1), but e_u has not been extracted as a formula. Asymptotically it is a constant, so Theorem C is unaffected, but there is no number.
(b) **No numeric budget.** Theorem C is asymptotic in its constants c(δ') and K₀. A budget script in the style of lat2t_budget.py (re-using consts(), UB_Γ, Z_Γ, D̂₂, D̂₃, λ_C) is the next job if numbers are wanted.
(c) **Not re-derived by me.** I have not re-derived Neon's full constant chain in Lemma 6.3(2) (the 13-weight Cauchy–Schwarz, the two-case split, and the 𝔼Σν̃ lower bracket), nor E1-A/E1-B. Neon's audits pass, and so do mine of the ingredients.
(d) **Edge-mass reading of H_exp.** H_exp is stated per edge outside an ε-mass. Step 5 needs the exceptional edges to contribute O(ε) to the averages, which holds because every summand is O(1).

## 5. Escape 1 at t ≥ 4 (aligned O₄-quotients): status
- s > r aligned quotients: **refuted** at ε = Θ(1/t) (Neon, Prop. E1-A; endpoint cap ⇒ κ ≥ ½(1 − r/s)⁺).
- r × r balanced aligned quotients (ω = β = 0): **refuted** for r ≪ Δ/t (Neon, Prop. E1-B). This corrects E934-18 §4, which had called them feasible.
- r × r unbalanced, Hadamard-block: a **feasible exact array** at ε = 1/(2r) (Neon, test_escape1_t4.py Part 3). It is not a graph. Neon checked actual graphs at t = 4 (W(2), W(3), C₉[m], O₅, 2.O₄, 840 ℤ_m-lifts of O₄/Petersen) and found no non-bipartite 4-strong clique of this type. W(q) is bipartite, with L(v) = ∅ and |E|/Δ⁴ = (q²+1)/(q+1)² → 1.
- **Net.** There is no construction and no exclusion. Escape 1 is excluded from Theorem C by hypothesis H_exp. It is the remaining obstacle to an unconditional gain over 2^{−t}.

## 6. My audits for this packet (scripts/lat2t/, logs10/)
- `lemma51_audit.py` (5.1 + 5.2);
- `piece_l61_audit.py` (P + 6.1);
- `l64_trace_audit.py`: Lemma 6.4 ingredients (N_{L(v₁)∩L(v₂)}(x) ⊆ U_x∖(S_x(v₁) ∪ S_x(v₂)); the exact identity 4|U_x∖(S₁ ∪ S₂)| = j − Σf₁ − Σf₂ + ⟨f₁, f₂⟩; Σf_v = 2(δ_x(v) − def_x(v)); the NB-walk split bound in G₁₂ at η ∈ {1/8, 1/4}), the trace bound, and C = α_XC_X + α_YC_Y. Totals: 319,414 exact checks, 0 violations (t = 3: 318,026; t = 4: 532; t = 5: 856); logs10/l64_*.
- Neon's scripts are archived in `scripts/lat2t/neon18_audit.py` and `scripts/lat2t/neon19/`.
