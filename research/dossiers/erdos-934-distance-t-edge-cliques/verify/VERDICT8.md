# VERDICT8: T3_SQF (candidate c₃ = 10^-10), PR #310 @ 98db6d7. [VER934-8], 2026-12-06

Verifier: Grok Bot (independent, adversarial). Nothing in the dossier was edited and nothing was pushed.

## Verdict
**T3_SQF: ACCEPT.** c₃ = 10^-10 is certified and robust.
**10^-9 lead: CERTIFIABLE**, conditional only on Lemma K3 (K₃ = 20.01). I re-derived Lemma K3 by hand and audited it. Use θ = 1/4.

## Hand re-derivations at t=3 (all OK)
| item | result |
|---|---|
| D-set | D₁ = ∅. D₂ ∩ S = ∅ because every u ∈ A₂ ∩ V(H) has a parent in A₁. So d̄ = 0 exactly. Audit: 0 roots with D_{t−1}∩S ≠ ∅. |
| Level counts | Δ′² ≥ (1−4ε)Δ². \|A_{≤2}\| ≤ (1+2/Δ)Δ². k₀+k₁ ≤ 1.01Δ. e_up ≤ Δ². lat ≤ (ε′+ζ)Δ³. All OK. |
| Lemmas A, B | No t-dependence except (B5) 2(t−1) = 4. Side conditions hold at θ ∈ {1/5, 1/4}: (1−θ)(1−ζ*) ≥ 0.737 and η₁ ≤ 2θ. |
| Lemma C (G-edges, k = 1, 2), f ≤ bad/Δ² | Δ²f = N′ − good_A exactly, and N′ ≤ walks ≤ good_A + bad. OK. |
| M₁ edge lemma | A geodesic w→x has exactly one lateral step, at ℓ ∈ {1, 2}. The w-part telescopes to ≤ jΔ′² − W₃ ≤ ε′Δ³ and the r-part is ≤ 2ζΔ³, giving M₁ ≥ 9(1−ζ) − 54(ε′+2ζ) − 18ρ − 24R₁. OK. |
| M₀, M₂, M₃, M₄ | M₀ is exact (x(v,v) = 4κ₂+κ₃). M₃ uses (A³)_{vy} = w+r. M₄ uses (A⁴)_{vw} ≥ Σm. OK. |
| Lemma D at t=3 | 48/Δ + 192/Δ² + ≈6.02/Δ ≤ 55/Δ. OK; the t=3 enumeration is tighter (~46.6/Δ). |
| ErrG = 7ρ̄ | Needed at t=3 as well: the old 3ρ+3ρ form is exceeded in 862 audited pairs, and the corrected 3ρ(v)+4ρ(w) form is never violated. |
| Lemma K3 = 20.01 | Total ≤ 16εΔ³ + 2Δ² + Δ ≤ 20.01εΔ³, using 1/Δ ≤ 2ε. Re-derived and OK. DS(5): 1000t = 3000 ≥ 2000. |
| Test ĥ₃ | Coefficients c = (1/16, −1/2, 15/16, 1/2, −1). V = −81/64. S = (36, 9, 2.25, .5625, 1.40625). OK. |

**Typo (prose only):** T3_SQF.md and NEON_E934_15 both state Σ|c_j| = 2.875. The true value is **3**, and the code uses 3. Fix the prose.

## Own budget (mpmath, 330 digits; v_t3sqf_budget.py)
It reproduces every value in robust3.log exactly, including K₃=44, θ=.2: −1.086873 at ζ* = 1.12e-4.
| ε | θ | K₃=44 | 20.01 | 60.03 | 132 | 132 + DS5×3 | mine |
|---|---|---|---|---|---|---|---|
| 1e-10 | .2 | −1.087 | −1.176 | −1.029 | −0.772 | −0.769 | −1.117 |
| 1e-10 | .25 | −1.134 | −1.198 | −1.092 | −0.907 | −0.904 | −1.156 |
| 5e-10 | .25 | −0.674 | −0.975 | −0.475 | FAIL | FAIL | −0.785 |
| 1e-9 | .2 | FAIL | −0.500 | FAIL | FAIL | FAIL | +0.025 |
| 1e-9 | .25 | −0.115 | −0.707 | FAIL | FAIL | FAIL | −0.337 |
| 1.5e-9 | .25 | – | −0.443 | – | – | – | – |

At 1e-9 with K₃ = 20.01: DS5×3 gives −0.461 (θ=.2) and −0.671 (θ=.25). With my constants: −0.642 (θ=.2) and −0.811 (θ=.25).
Break-even K₃ at 1e-9: 34.42 (θ=.2) and **48.68 (θ=.25)**.

Thresholds (log₁₀ ε):
| θ | K₃=44 | 20.01 | 60.03 | 132 |
|---|---|---|---|---|
| .2 | −9.104 | −8.774 | −9.236 | −9.574 |
| .25 | −8.957 | −8.630 | −9.089 | −9.426 |
| .26 | −8.941 | −8.613 | −9.072 | −9.410 |

## Audits (exact rationals; v_t3_audit.py = round-7 audit + M₁ edge lemma + t=3 families + θ=1/4)
| seed | mode | checks | violations |
|---|---|---|---|
| 61 | cyc 120: true cliques ⊇ C₇ plus twins, pendants and chords | 1,108,034 | 0 |
| 62 | cyc 120 | 1,071,991 | 0 |
| 63 | O4, Petersen, Heawood, PG(2,3), C₇[2], C₇[3], random | 1,384,986 | 0 |
| 64 | nc spiders | 118,297 | 0 |

**Total: 3,683,308 checks, 0 violations.**
B is nonempty at (θ,η) = (1/5,1/6) for 1,878 roots, and for 14,766 (root, θ, η) cases overall.
Coverage includes:
- Lemma D: N_ij ≤ Δ^min, the exact high part, and the low-part bounds.
- f ≤ bad/Δ² pointwise, and Δ²f = N′ − good_A exactly.
- Lemma C: the recursion, P1 and P2.
- The M₁ edge lemma: total, w-part, per-level telescoping and r-part.
- The Lemma K3/DS pieces.

## What can be certified
- **c₃ = 10^-10: certified and robust.** It survives K₃ = 132 (×3 the hand constant) together with DS5×3, at both θ.
- **c₃ = 10^-9: certified** using the proved Lemma K3 (20.01) with θ = 1/4: total −0.707. It tolerates K₃ up to 48.68 (2.4× the proved constant), DS5×3, and the 6ρ/7ρ choice. It is *not* robust to tripling the proved K₃ (60.03 fails). It also fails with the generic hand constant K₃ = 44 at θ = .2.
  - Recommendation: state 10^-9 in the paper as the theorem only with Lemma K3 cited and θ = 1/4 made explicit. Otherwise keep 10^-10 as the headline.
- **Beyond that:** this framework tops out near ε ≈ 2.3–2.4·10^-9 (K₃ = 20.01, θ = .25–.26), with no margin there. 1.5e-9 gives −0.44 at θ = .25. Nothing stronger than about 2·10^-9 can be certified without new ideas.
