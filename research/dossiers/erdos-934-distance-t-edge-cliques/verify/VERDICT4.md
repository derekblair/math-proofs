# VERDICT4: [VER934-4] WEIGHTED.md (c₃ = 10⁻¹⁷, degree-weighted Krein test on all of V(H)), PR #310 @d95c7a4

**Overall: VERIFIED.** No GAP or FATAL issue. My budget reproduces ε₀ = 10^−16.5422, and the bound at ε = 10⁻¹⁷ is −0.375112 with all side conditions true.

| Item | Verdict | Hand | Machine |
|---|---|---|---|
| K4(V(H)) ≥ 0 with no core assumption | VERIFIED | G_ψ(v,w) = Σ_{x∈S} ψ(d(v,x))ψ(d(w,x)) is a Gram matrix for any S. A_S is the adjacency of the induced G[S], with ‖A_S‖ ≤ Δ, so h(A_S/Δ) ⪰ 0 and Schur applies. The only size inputs are \|S\| ≤ (3+λ_C)Δ² and n ≥ (3−2ε)Δ². T_STABILITY (2.4) already bounds \|V(H)\|, not \|C\|. λ_C uses only the max-degree root, C₀ and DS step 5. The lower bound \|C\| ≥ Δ² (2ε+β₀ ≤ 2) is no longer needed. In (4.4) z ∈ N_H(y)∩A₂ ⊂ V(H) has a parent in N_H(v) ⊂ S, so D = ∅. | K4(V(H)) ≥ 0 and λ_min(h(A_S/Δ)) ≥ 0 on 158 instances; exact Σ_v K4(v) ≥ 0; D(v)∩V(H) = ∅ at every root |
| Second-vertex facts P1–P4, with ρ = 3.1 for low w | VERIFIED | Trivial when \|S\| ≤ 3.1Δ². Every inequality applied to x holds on x ∈ [−5, 12.1]: x² ≤ 2.25+14.5\|x−1.5\| needs x ∈ [−16,13]; x² ≤ 0.5625+13.75\|x+0.75\| needs x ∈ [−13,14.5]. \|x−x*\| ≤ 9\|a−τ\| + 3ρ(v) + 4ρ(w) uses only P1, P2, P4. | x-range, (1.2) e-bound and (1.4) pair form at every pair of S |
| Per-root ζ_v and θ = 1/5 in Lemma S′ | VERIFIED | J ↦ (J−j)/(J−(1−θ)j) is increasing; J ≤ Δ and Δ−(1−θ)j ≥ θΔ give the factor ≤ ζ_v/θ. θ enters only through (1−θ)(1−ζ_v) ≥ 0.737, which gives 0.143 = 3/2 − 1/0.737, and the S4′ factor 1/0.737 − 1 = 0.357, which gives 2.5ε′. Branch 2 of S5′ is empty because m ≤ w < 0.8j. | S′ master, Err bound, fixed-θ factor and δ′_* ≥ 0 at every root (θ = 1/5, 1/10), including low roots |
| ε′_v = ε + 5ζ_v via \|E_H(A′)\| ≤ Δ³ | VERIFIED | x+y ≥ j on E_H(A′) (x, y path counts) gives \|E_H(A′)\| ≤ Σ(x+y)/j = (1/j)Σ_{A′} q·w ≤ (J/j)W₃ ≤ JΔ′² by F3 | x+y ≥ j, \|E_H(A′)\| ≤ JΔ′² ≤ Δ³ at every root |
| Good/low split; low-root bound 253.5 | VERIFIED | main(v) = Σc_jM_j ≤ Σ_{c_j>0}c_jM_j, since M_j ≥ 0 and row sums of A_S^j are ≤ Δ^j. max x² ≤ 12.1² < 169. (1/16 + 15/16 + 1/2)·169 = 253.5. G-error charged globally with ρ = 3.1 at low vertices. Markov: \|Λ\| ≤ 44εΔ²/ζ* + 2000εΔ². | both inequalities at every root, exact; Markov count |
| Jensen averaging | VERIFIED | Cube root concave ⇒ avg_Γ η_v ≤ (avg_Γ ε′_v)^{1/3}, an upper bound on the average. Φ is affine once (1/2+η_v)·X_v is capped by η_cap (X_v ≥ 0, c₃ > 0), and nondecreasing in η (c₁, c₄ < 0 multiply lower bounds that decrease in η). So avg Φ(q_v) = Φ(avg q) ≤ Φ(bounds). Jensen is applied on the correct side. | - |
| Plug-in of φ_ub | VERIFIED | \|Γ\|/n ≥ 1−φ_ub and Φ_ub(φ_ub) < 0 ⇒ (\|Γ\|/n)Φ̄ ≤ (1−φ_ub)Φ_ub(φ_ub). ζ̄, R̄ and ρ̄ bounds increase in φ. (1−φ)c + 3.1φ is nondecreasing for c ≤ 3.1. 253.5φ ≤ 253.5φ_ub. Neighbour averages via double counting: avg_Γ R_{1,2} ≤ ρ̄_Γ + 3.1\|Λ\|/\|Γ\|, R₃ ≤ 3.1·(that). | R_m double counts with random rational ρ; \|N_m(w)∩S\| ≤ Δ^m |
| Final budget, my own code | VERIFIED | - | v_weighted_budget.py: ε → 0 limit is −81/64; ε₀ = 10^−16.5422; bound −0.375 at 10⁻¹⁷ (ζ* = 2.4e-9) and −0.852 at 10⁻¹⁸; negative for every ε ∈ [10⁻⁴⁷, 10⁻¹⁷] on a 0.5-order grid; side conditions true |

## Sensitivity (my code, ε₀)
| Variant | ε₀ |
|---|---|
| Author constants | 10^−16.5422 |
| Low bound 1.5·12.1² | unchanged |
| M₄ weight 1/2+η_cap (conservative) | 10^−16.5426 |
| Old ε′ factor 1.5 | 10^−16.679, matches Neon |
| DS3 constant 37 | 10^−16.485 |
| DS3 constant 132 (×3) | 10^−16.924 |
| DS5 3000ε | unchanged |
| θ = 1/10 | 10^−16.779 |

c₃ = 10⁻¹⁷ survives every variant, including a tripled DS-3 constant.

## Audits (v_weighted_audit.py; reuses my round-1 per-root checker with C := V(H))
Instances: O4, PG(2,2), PG(2,3), H-deletions (5/20/40%), G-perturbations with re-greedy cliques, and 40 random graphs.
- Seed 11: 701,311 exact checks, 0 violations.
- Seed 22: 702,784 exact checks, 0 violations.
- K4(V(H))/(nΔ⁴): O4 0.00208, PG2 0.00245, PG3 0.00095; the minimum over all instances is 5.5e-4, positive.

My first run reported 281 "violations". All came from two of my own new checks being too broad: w was counted as level-2 neighbours rather than paths, and the D-check was applied to all of A₂ rather than N_H(y)∩A₂ ⊂ V(H). After matching the definitions in the note, there were 0 violations.

## Caveats
1. **Not fully independent.** The per-root inequalities M₀–M₄ are T_STABILITY's, verified in rounds 1–2; the budget reuses those formulas with b = 0. The new averaging layer (φ, ζ̄, Jensen, R̄, G-error over S, φ-monotonicity) I wrote independently.
2. **Hand-derived inputs.** DS steps 3 and 5 and the S′/S5′/S6′ constants are taken as given, as before. The margin is robust: DS3 can be tripled.
3. **Quoting margin.** The quoted c₃ = 10⁻¹⁷ is 0.46 orders below the threshold, the same convention as 10⁻⁴⁴ vs 10^−43.55 in T_STABILITY. The bound there is strictly negative (−0.375), so this is a valid rigorous value.
4. No Neon session (optional, skipped). No Lean, no pushes. Scratch is in /var/tmp/ver934.
