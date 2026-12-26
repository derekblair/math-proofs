# VERDICT5: [VER934-5] notes/L2.md (candidate c₃ = 10⁻¹¹, soft window), PR #310 @a2c4205

**Overall: VERIFIED. No GAP and no FATAL issue.** This is independently AI-verified, not peer reviewed.
- My own budget code (v_l2_budget.py, mpmath 50 digits) gives ε₀ = 10^−10.5728. At ε = 10⁻¹¹ the bound is −0.501442 (ζ\* = 3.162e-5), and every side condition holds, including the max-root ones evaluated directly at (ζ₀ = 2.1ε, ε′ = ε).
- I re-derived the DS-3 constant myself and got **K₃ ≤ 16 + 4 + O(ε) ≈ 20.01**. The 44 used in L2.md is therefore conservative. With K₃ = 20.01 the threshold is ε₀ = 10^−10.269 and the bound at 10⁻¹¹ is −0.730.
- **c₃ = 10⁻¹¹ is certified.** It also survives tripling *my* DS-3 constant (K₃ = 60.03 gives −0.382).
- Tripling the author's 44 (K₃ = 132) does break 10⁻¹¹ (+0.0257), as L2.md says. Under that stricter test, c₃ = 10^−11.1 holds (−0.1188); 10^−11.05 also holds (−0.0487).
- The break-even DS-3 constant at 10⁻¹¹ is 126.69. That is 6.3× my 20.01 and 2.88× 44.

## Per-item verdicts (all re-derived by hand; machine checks are mine, exact)
| Item | Verdict | Notes |
|---|---|---|
| L1(a) per-edge deviation | VERIFIED | \|x−c\|+\|y−c\| = max(\|x+y−2c\|, \|x−y\|) and x+y ≥ j. The summed form counts each a ∈ A′ q(a) times. |
| L1(b) Q⁺ ≥ (x−y)² + 2θj(x+y−j), S3′, CS | VERIFIED | 2J−x−y ≥ 2j−x−y > 2θj on A′, and every other Q⁺ term is ≥ 0 (m ≤ w). Exact CS check: (Σ\|x−y\|)² ≤ \|E′\|·T. |
| L1(c) K_wm | VERIFIED | Per edge, (x−m)+(y−n) ≤ 8Q⁺/j in both cases. q+s = J−m > θj. S2′ follows from f′ ≥ w/(2J) (it is equivalent to 2J(w−m)+wm ≥ 0). |
| L1(d) e_up | VERIFIED | The A₂–A′ edges are disjoint from E′. \|E(H)\| ≤ L(Δ) ≤ 1.5Δ³, and jΔ′² ≥ (1−ζ−2/Δ)Δ³. |
| L1(e) κ_L, κ_L′, K_B | VERIFIED | All three terms re-derived, using JΔ/j² ≤ 1/q² and J²Δ/j³ ≤ 1/q³. The full un-normalised chain is audited exactly (L1e chain). |
| L1(f) branch 1 ⇒ balanced; U ≤ 2ε′/(η₁²q²) | VERIFIED | Needs η₁ ≤ 2θ (for x+y−j) and η₁ ≤ 1/6 (y ≥ 0.475j ≥ j/3 gives x−m ≤ 3η₁²j ≤ η₁j/2). It does not depend on S5′. |
| L2.1 ω̂ | VERIFIED | j/(J−j/2) ∈ [2(1−2ζ), 2]. The exact constant is 2ζ; the author's 2.11ζ is conservative. This also replaces S6′, so the old side conditions η ≤ 1/60 and 3.5ε′+1.4ζ ≤ 0.2η are genuinely no longer needed. |
| L2.2 \|B\| two-sided, A₂-cover | VERIFIED | The cover uses Δ−1 because each x ∈ A₂ has a level-1 neighbour. It needs 1−ω̂−Lw−Lm ≥ 0; I assert that at the cap and at the max root. |
| L2.3 ρ = λ_C + d₂ + d₃ supplies (P1)–(P4) and (2.3) | VERIFIED | κ₂ ≥ 1−d₂, κ₃ ∈ [2−d₃, 2+ρ], k≥4 + \|S∩N₃∖B\| ≤ ρΔ² (exact identity audited), and Σ_{N₂}(p−1) ≤ ΔΔ′−k₂ ≤ d₂Δ². |
| **L2.4 λ_C, A′ vs A′_DS fix** | VERIFIED | C₀ uses A′_DS = {w < j} (θ = 0), which is what DS step 5 is proved for. The B used is B_{1/5} ⊆ A′_{1/5} ⊆ A₃. The bound \|{a ∈ A₃ : w ≥ j/4}\| ≤ \|B\| + 4W(A₃∖B)/j holds because W(A₃∖B) runs over all of A₃∖B (A\* included), and ω̂ bounds exactly that via W₃ ≤ Δ³. The fix is correct. |
| **\|A_{≤2}\| ≤ 1 + jΔ ≤ (1+1/Δ)Δ²** | VERIFIED | \|A₂\| ≤ j(Δ−1), since each u ∈ A₁ is adjacent to v. |
| **Max-root side conditions** | VERIFIED | Err = 0 at j = J, so ε′ = ε. ζ₀ ≤ 2ε·Δ³/Δ′² ≤ 2.1ε by S1. The max-root constants are computed at ζ₀ directly, so no domination argument is actually needed. I evaluate bal_pos and ω̂+Lw+Lm ≤ 1 at (ζ₀, ε) directly: True. Also φ < ½ ⇒ ζ\* > 2K₃ε/3 > 2.1ε. |
| L3.1–L3.3 Lemma P with cap j/2 | VERIFIED | The cap is cosmetic (min(w,c) + (w−c)⁺ = w). ΣE₀ ≤ Δ⁴(1/Δ+ε′+3.3ζ) + ΔΣ_{A₃}(w−j/2)⁺ ≤ … + Δ⁴(Lw+ω̂). The B-class bound needs no ζ/4 term ((Δ−j/2)j ≤ Δ²/2), so 3.9ζ in u₁ is conservative. Re-deriving (3.3) gives exactly 1.5ρ + R₂ + 2/Δ + Lw/2: the τ-sum is κ₂/2 + \|B\|/4 and κ₂/2 − 1/2 ≥ −ρ/2. |
| L4.3 M₃ | VERIFIED | Σ_B wx² ≤ (j/2)Σ_B x² + 169LwjΔ²; 6.3ρ uses \|B\| ≤ 2.1Δ² (B_le_2p1, where Lw_cap = 0.0302 ≤ 0.05). The geodesic count (A³)_{vw} ≤ w + r is audited. |
| L4.4 M₄ | VERIFIED | Pairwise m x² ≥ (j/2)g − (j/2−m)⁺g_max holds in both regimes. Σ over the two classes of the (j/2−m)⁺ terms is ≤ 2.25·Δ·Σ_B(j/2−m)⁺, because each y ∈ B splits its ≤ Δ neighbours between the classes. Also n_B ≤ Δ, Σ_{N₂∩S} n_B ≥ Σ_B m, and Σ_B n_B ≥ 2#bal. The (1−ζ)² and (1−ζ) factors are linearised validly. |
| M₀–M₂, (1.4), low roots, averaging | VERIFIED | No η or window use, as checked against T_STABILITY (as in Neon E934-9). Φ is affine and nondecreasing in (√ε′, ε′, ζ, ρ, R), and Jensen applies on the correct side because √ is concave. The φ-monotonicity is as in WEIGHTED W4(g) (verified in VERDICT4). |
| Budget (own code) | VERIFIED | Formal limit −81/64. ε₀ = 10^−10.5728. At 10⁻¹¹: φ = 4.6e-6, ε̄′ = 7.44e-10, Lw = 6.16e-5, λ_C = 4.51e-5, ρ̄ = 4.98e-4, main = −0.694, total −0.501442. Negative on every 0.5-order grid point in [10⁻⁴⁰, 10⁻¹¹]. Only ε = 10⁻¹¹ is logically needed. |

## DS-3 re-derivation (max root, j = J, θ = 0; S1 budget D₀ + D₁ + δ_q + δ_e + δ_* ≤ εΔ³, with D₀ = (Δ−j)(Δ′²/2+1) and D₁ = jΔ′² − W₃)
- A₂: Σ(Δ−deg) ≤ Δ\|A₂\| − Σ_{A′}m ≤ ΔjΔ′ − (W₃ − W(A\*) − Σ(w−m)) ≤ jΔ′ + D₁ + 2δ_* + 8δ_q + 16δ_e. This uses W(A\*) ≤ 2δ_* and DS-2.
- X = {a ∈ A′_DS : w ≥ j/4}: Δ−deg ≤ s + (Δ−J). Σ_X s ≤ 4Σsw/j ≤ 8δ_q, and (Δ−J)\|X\| ≤ (Δ−j)·4Δ′² ≤ 8D₀.
- A₁ and v: ≤ jΔ′ + (Δ−j).
- Total ≤ 8D₀ + D₁ + 2δ_* + 16δ_q + 16δ_e + 2jΔ′ + (Δ−j) ≤ 16εΔ³ + 2Δ² + Δ ≤ (20 + O(ε))εΔ³, using 1/Δ ≤ 2ε.

Every step is audited exactly at every max root (12 checks × 1,006 max-root audits per seed, 0 violations). This includes the end-to-end inequality Σ_{C₀}(Δ−deg) ≤ 16(L(Δ)−\|E(H)\|) + 2jΔ′ + (Δ−j).

## Sensitivity (my code)
| Variant | ε₀ | Bound at 10⁻¹¹ |
|---|---|---|
| Author constants (K₃ = 44, K₅ = 2000, η₁ = 1/20, θ = 1/5) | 10^−10.5728 | −0.5014 |
| K₃ = 20.01 (mine) | 10^−10.2693 | −0.7300 |
| K₃ = 37 | 10^−10.5047 | −0.5601 |
| K₃ = 60.03 (3× mine) | 10^−10.6964 | −0.3818 |
| K₃ = 132 (3× 44) | 10^−11.0169 | **+0.0257** (fails); −0.1188 at 10^−11.1 |
| K₅ = 6000 | 10^−10.5743 | −0.5004 |
| Tight constants (2ζ, 3.825ζ) | 10^−10.5728 | −0.5014 (the ζ terms are negligible) |
| η₁ = 1/10 / 1/6 | 10^−10.698 / 10^−10.896 | −0.376 / −0.145 |
| θ = 1/10 / 1/4 | 10^−10.862 / 10^−10.483 | −0.191 / −0.578 |

Break-even values at 10⁻¹¹: K₃ = 126.686 (126.506 if K₅ = 6000). K₅ ≥ 10⁷, which is the limit of my search, so DS-5 is irrelevant.

## Exact audits (v_l2_audit.py, my own code; logs5/)
- **Instances:** O4, PG(2,2), PG(2,3), H-deletions at 5/20/40%, G-perturbations with re-greedy cliques, and 60 random greedy cliques plus deletions.
- **Parameters:** every root of V(H), with θ ∈ {1/5, 1/10} and η₁ ∈ {1/20, 1/10, 1/6}. Seed 3 adds the truncated Witt graph with 97% of H (3 sampled roots plus a max root).
- **Results:**
  - Seed 1: 1,199,844 checks, 0 violations.
  - Seed 2: 1,179,062 checks, 0 violations.
  - Seed 3: 1,293,974 checks, 0 violations.
  - **Total 3,672,880, with no violation.**

## Discrepancies and caveats
1. None of substance. Several of the author's constants are conservative: 2.11ζ (exact 2ζ), 3.9ζ (exact 3.3ζ), and DS-3 = 44 (I get 20). All are safe.
2. Still hand-derived and not re-derived here: DS step 5 (2000; my budget is insensitive up to ≥ 10⁷), and the S′/S4′ constants (2.5ε′, W(A\*) ≤ 7ε′, verified in earlier rounds). C2s, M₁, M₂ and (1.4) are inherited from T_STABILITY (verified in rounds 1–2).
3. The L2.md robustness caveat (tripling DS-3 breaks 10⁻¹¹) is numerically right. Given my re-derivation K₃ ≈ 20, the relevant margin is 6.3×. Without trusting my DS-3 derivation, quote 10^−11.1.
4. The B_le_2p1 margin is moderate: Lw_cap = 0.030 against a limit of 0.05.
5. No Neon session, no Lean, no pushes, and L2.md and the PR were not edited. Scratch is in /var/tmp/ver934-5. Nothing was deleted.
