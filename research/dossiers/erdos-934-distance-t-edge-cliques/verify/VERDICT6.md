# VERDICT6: independent verification of TGEN_L2 (the L2 balance trick for every t ≥ 4)

Verifier: [VER934-6], 2026-12-06 (PST). Target: draft PR #310 at caef3d9. Files checked: notes/TGEN_L2.md, scripts/tgl2/,
ai_reviews/E934_10.md and E934_11.md, and paper section sec:tgenl2. I edited nothing in the dossier and pushed nothing.

My code is in this directory:
- `v_tgl2_budget.py` (budget, mp.dps=330, written independently);
- `run_table.py` and `run_uniform.py` (drivers);
- `v_tgl2_audit.py` (exact audits; it imports only `bfs_all` from v_graphs.py).

The logs are in `logs6/`.

## Overall: no FATAL item, no GAP

The c_t below are certified with the usual caveats.

## Per-item verdicts

| Item | Verdict | Notes |
|---|---|---|
| G1: S′ per root, A′/A* split, normalisations JΔ/j² ≤ 1/q², J²Δ/j³ ≤ 1/q³ | VERIFIED | Carries over from L2 word for word. jΔ′^{t−1} ≥ (1−ζ−2(t−1)ε)Δ^t; the code's 2tε is conservative. |
| G2: L1 lemmas at general t, e_up = ½+ζ+2tε+(8+K_wm)ε′ | VERIFIED | The algebra does not depend on t. Audited exactly at t=4,5 on cliques and at t=4,5,6 in clique-free form. |
| G3.1: ω̂ (+2tε) | VERIFIED | |
| G3.2: Σ_B m ≥ (1−ω̂−K_Bε′)Δ^t, cover ≥ Σ_B m/Δ′, d₂ = ω̂+K_Bε′ | VERIFIED | Δ′ is correct, because a level-(t−1) vertex has a parent at level t−2. No ζ term is needed, since Δ^t/Δ′ ≥ Δ^{t−1}. |
| G3.3: ρ = λ_C+d₂+d₃, d₃ = 2ω̂+2Lw | VERIFIED | |
| G3.4: λ_C = 2/Δ+2Lw₀+4ω̂₀/(1−ζ₀)+1000tε, ζ₀ ≤ 1.01·2ε(1−2ε)^{−(t−1)} | VERIFIED | |A_{≤t−1}| ≤ (1+2/Δ)Δ^{t−1} and ζ₀ ≤ 2ε(1−1/Δ)^{−(t−1)}. Both are audited. |
| G4: the new D-set, |D_m| ≤ Δ|D_{m−1}|+X_{m−1}, d̄ ≤ (t−3)(K₃+1000t)ε/((3−2ε)(1−φ)) | VERIFIED | Hand proof: a vertex u in D_m either has every parent in D_{m−1}, or u ∉ S and has a chain-good parent through a non-H edge. This gives |D_{t−1}∩S| ≤ Δ|D_{t−2}|, and the double count Σ_v X_m ≤ Δ^m Σ def. d enters Φ only through terms with nondecreasing sign. The audit actively forces D to be nonempty (see below). |
| G5: Lemma P_t, exact M = [[0,1],[½,½]], C_A = Σ_{r≤t−2} a_r, C_B = Σ a_{r+1}, e_P | VERIFIED | a_h = 1/3+(2/3)(−½)^h, and a_{t−1}+2a_t = 1. The ẽ induction g_k ≤ Δ^k c_k+ẽ_k is checked exactly on every root. Every piece of e_P is re-derived: up 1/Δ; lat ε′+ζ; down ω̂; non-H 2.1ζ+2ε′/((½−η₁)q); unbalanced U; A* 7ε′/((1−θ)q). The 1.05ζ is conservative. |
| G6: M₀, M₁, M_{t−1}, M_t (cap split, λ_B = ω̂+K_Bε′+d), M_{t+1} (linearised) | VERIFIED | |x| ≤ 6+λ_C. M_{t−1}: the author's extra K_N² term is conservative. M_{t+1}: (1−ζ)S ≥ S−ζ holds because S_N ≤ 1 and S_B ≤ 1; the pair bound uses g_max = x_N². |
| G7: ErrG = Σ|c_j|(6.2+X_m)((2^{t+3}+6)·1.01/Δ+6ρ̄_S) | VERIFIED | |
| E934-10 sharpenings (all four) | VERIFIED | Each is present in the author's code and in mine, with the same effect. The unsharpened ε₀ matches sens_v3 (see robustness). |
| E934-11 fixes: e_P divided by 1−ζ*, M_{t+1} linearised, 300-digit arithmetic | VERIFIED | QCAP = 1−ζ* is used. My code runs at 330 digits and reproduces every number. |
| DS-3 at general t (K₃) | VERIFIED | Σ_{C₀}(Δ−deg) ≤ 8D₀+D₁+2δ*+16δ_q+16δ_e+jΔ′^{t−2}+Δ|A_{≤t−2}|, with L(Δ)−L(j) = D₀ = (Δ−j)(Δ′^{t−1}/2+1). This gives K₃ ≤ 20+O(tε) ≈ 20.02, the same as Neon. 44 is conservative. Audited exactly at maximum roots, t=4,5 (e.g. 586 maximum roots at t=5). |
| DS-5 (1000tε) | VERIFIED | My hand bound is about 2·64·1.01(t−1)ε ≈ 130(t−1)ε, at most about 259t (Neon also gets 259t). The budget hardly depends on it: K5×3 changes the 4th digit. |
| Budget / c_t claims | VERIFIED | See table. |
| Whether L2's t=3 lemmas generalise | VERIFIED | The only parts that depend on t are the transfer-matrix walk count (G5), the D-set (G4), the Δ′ powers and the 2tε/1000tε terms. Each one is re-derived above. |

## Budget (my code, 330 digits; normalised = 4^t·total/54)

Formal checks: t=4 gives −0.21094 and t=5 gives −0.051086. Both match.

| t | ε₀ (threshold) | quoted c_t | total (norm.), K₃=44 | K₃=132 | K₃=20.02 | K₃=60.06 | K5×3 | unsharpened |
|---|---|---|---|---|---|---|---|---|
| 4 | 10^−10.781 | 1e-12 | −0.16071 (−0.762) | −0.12707 (−0.602) | −0.832 | −0.726 | −0.761 | −0.417 |
| 5 | 10^−12.335 | 1e-14 | −0.043658 (−0.828) | −0.038747 (−0.735) | −0.869 | −0.807 | −0.828 | −0.565 |
| 6 | 10^−13.106 | 1e-15 | −0.011706 (−0.888) | −0.010729 (−0.814) | −0.921 | −0.871 | −0.888 | −0.700 |
| 10 | 10^−18.001 | 1e-20 | −4.6347e-5 (−0.900) | (−0.833) | −0.929 | −0.885 | −0.900 | −0.714 |
| 20 | 10^−30.302 | 1e-32 | (−0.858) | (−0.762) | −0.901 | −0.836 | −0.858 | −0.569 |
| 100 | 10^−127.615 | 1e-129 | (−0.797) | (−0.653) | −0.861 | −0.764 | −0.797 | −0.314 |

I also ran t = 7, 8, 9, 11, 12, 16, 30 and 50; all are negative (see logs6/table_*.log). The thinnest margin is the unsharpened variant at t=50, at the quoted value: −0.048.

K₃ break-even at the quoted value:
- t=4: about 854.
- t=5, 6 and 10: above 2000, where the search stops.

Uniform claim c_t = 10^−(1.25t+7) for 4 ≤ t ≤ 200: all 197 values of t are negative.
- K₃=44: worst normalised total −0.63353, at t=5. This matches the author's −0.633527.
- K₃=132: worst −0.41111, at t=5.

Every number I computed agrees with table_v3, sens_v3 and uniform_v3 to every digit printed.

## Exact audits (exact rationals; logs6/aud_*, logs6/nc_*)

**Clique mode.** These are true distance-t edge cliques, built greedily:
- Base graphs: Tutte–Coxeter (t=4), C9[2] and C9[3] (t=4), C11[2] and C11[3] (t=5), C13[2] (t=6), and random graphs.
- Variants: forced star deletions (to make D nonempty), H-deletions of 10% and 30%, and G-perturbations.
- Runs: t=4 with seeds 1 and 2; t=5 with seeds 3, 21 and 22; t=6 with seeds 4 and 31.
- **Result: 365,379 checks, 0 violations.**
- D is nonempty at 2937 of 6542 roots (45%), and D_{t−1}∩S is nonempty at 868 roots. The author had D nonempty at about 3%.

**Clique-free mode (new).** "Spider/theta" graphs:
- Construction: j legs of depth t−1, level-t pairs (a,b) attached half and half, plus star deletions.
- Purpose: these force the balanced set B to be nonempty. Only the checks that do not use the clique property are kept: G3.2–G6, minus F4 and the escape check.
- Runs: t=4,5,6.
- **Result: 279,184 checks, 0 violations.**
- B is nonempty in 1214 root audits.
- D is nonempty at 467 of 1194 roots, and D_{t−1}∩S at 245.

**Total: 644,563 checks, 0 violations.**

## Certified constants

- c₄ = 10⁻¹², c₅ = 10⁻¹⁴, c₆ = 10⁻¹⁵, c₁₀ = 10⁻²⁰, c₂₀ = 10⁻³², c₁₀₀ = 10⁻¹²⁹.
- Uniformly, c_t = 10^−(1.25t+7) for 4 ≤ t ≤ 200.

All of these hold with K₃ = 44, and they still hold with K₃ = 132 (K₃×3) and with K5×3. They also hold without the E934-10 sharpenings at the quoted values for t = 4, 5, 6, 10, 20, 100.

## Caveats and discrepancies (none affect the verdict)

1. In clique mode, B is rarely nonempty: 176 and 60 root audits at t=4, 62 at t=5, and none at t=6.
   - The clique-dependent L1 checks at t=6 therefore rest on the hand proof, plus the fact that their algebra does not depend on t.
   - The clique-free spider audits cover G3.2–G6 with B nonempty at every t = 4, 5, 6.
2. Some constants are proved by hand and checked only by re-derivation, not by a dedicated machine search: DS-3 ≈ 20.02, DS-5 ≈ 259t, and the d̄ averaging (G4) at non-maximum roots. The audits do check them on small instances.
3. The paper text needs updating:
   - sec:tgenl2 says "Independent verification is pending".
   - The "Verification status" bullet in the open-problems list does not mention TGEN_L2 yet.
   - Both can now cite this verdict, with caveats 1–2.
4. My run_uniform.py prints a meaningless "WORST 0 0" summary line because of a bookkeeping bug. The worst values above were taken from the per-t lines, all 197 of them.
5. As in round 5, this is not a human referee's check, and nothing was formalised in Lean.
