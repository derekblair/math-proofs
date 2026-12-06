# SQRT_FREE.md: removing the √ε loss in TGEN_L2 (all t ≥ 4)

**Status: INDEPENDENTLY AI-VERIFIED (verifier round 7, verify/VERDICT7.md), with the 7ρ̄ fix; not peer reviewed.** Written 2026-12-06 (PST); relabelled after VERDICT7.

**Correction (credit: the independent verifier, VERDICT7 GAP 1).** The T_GEN pointwise bound (1.2) used here was |g−x| ≤ c_Δ + 3ρ(v) + 3ρ(w). The correct bound is c_Δ + 3ρ(v) + 4ρ(w): an x at distance t−1 from v and t+1 from w contributes 4. So Err_G carries 7ρ̄, not 6ρ̄ (scripts/sqf/sqf_budget.py now uses 7*rho_S). With 7ρ̄ every quoted value below and the uniform 10^{−(0.62t+8)} still hold (uniform worst −0.71491 at t = 21 with K₃ = 44, −0.217 at K₃ = 132; verifier and my rerun agree). The ε₀ column below is from the 6ρ̄ run; the 7ρ̄ thresholds differ by at most about 0.01 in the exponent (scripts/rho7_logs/sqf_table_rho7.log). Lemmas A–D themselves are VERIFIED. Verifier caveats: K₃ (44 used, ≈20.02 derived), DS-5 (1000tε used, ≈259t derived), the G4 averaging and the telescoped W(A_t) ≥ jΔ′^{t−1} − ε′Δ^t are hand-proved. t = 3 is not certified (10⁻⁹ at t = 3 is a lead only).

**Credit.** Lemmas A–D and the overall plan are due to Neon (neon/E934_12.md, §2.3). I re-derived every lemma, wrote my own budget (scripts/sqf/sqf_budget.py, mpmath at 300 digits) and my own exact audit (scripts/sqf/sqf_audit.py). My re-derivation takes a few different (conservative) routes:
- in B3 I sum over balanced edges only, with c = max(½, η₁/(2θ)), plus a term for unbalanced edges. E934-12 sums over all of E′ with c = max(½, 1/(4θ)) and needs no such term. Both are valid; Neon E934-13 confirmed that E934-12 has no gap here, contrary to my first reading;
- in M_t I use 4·6.3² for the squared deviation and 3.1² in R2sq_t. E934-12's 75.6 and 3.1 are exact (E934-13); mine are over-conservative;
- the excess mass in M_{t−1} is (ρ + ζ + d), as in TGEN_L2;
- Lemma D is proved pointwise.

The thresholds differ from Neon's by at most 0.12 in log₁₀.
**Neon review E934-13** (neon/E934_13.md) found no FATAL error and two fixable gaps, both applied:
1. Lemma C must use G-edges (not H-edges) for the good graph, to match TGEN_L2 G5's e_P. Nothing changes numerically.
2. The wording of BARRIER_4T.

Neon's independent 300-digit budget reproduces every ε₀ and the uniform form at K₃ = 44 and K₃ = 132.

Base: TGEN_L2.md (independently AI-verified, VERDICT6). Notation as there: root v, j = deg_H v, J = Δ(H), q = 1−ζ\*, ε′ = ε + ζ_v/θ, θ = 1/5, now with **η₁ = 1/6**. Δ^t stands for Δ³ in L2.md. Facts used from L2/TGEN_L2 (verified):
- S2′: Σ_{A′}s·w ≤ 2Jε′Δ^t;
- S3′: ΣQ⁺ ≤ T := 2J²ε′Δ^t;
- W(A\*) ≤ 7ε′Δ^t;
- L1(c), L1(e), L1(f);
- #unbal ≤ T/(η₁²j²) ≤ K_Uε′Δ^t, with K_U = 2/(η₁²q²).

A balanced edge has both endpoints "window vertices" (w, m ∈ [(½−η₁)j, (½+η₁)j]). B is the set of endpoints of balanced edges.

## Result (verified with the 7ρ̄ fix, VERDICT7)
TGEN_L2's thresholds ε₀ ≈ 16^{−t} improve to ε₀ ≈ 4^{−t}/poly(t). This matches the method barrier of BARRIER_4T.md up to the polynomial factor.

| t | ε₀ (SQRT_FREE, mine) | quoted c_t | total at c_t (norm.) | with K₃ = 132 | TGEN_L2 (verified) | T_GEN (verified) |
|---|---|---|---|---|---|---|
| 4 | 10^-9.800 | **10⁻¹¹** | −0.196 (−0.93) | −0.169 | 10⁻¹² | 10⁻³⁹ |
| 5 | 10^-10.413 | **10⁻¹²** | −0.0492 (−0.93) | −0.0464 | 10⁻¹⁴ | 10⁻⁴⁵ |
| 6 | 10^-11.053 | **10⁻¹³** | −0.0130 (−0.98) | −0.0127 | 10⁻¹⁵ | 10⁻⁴⁸ |
| 7 | 10^-11.663 | **10⁻¹³** | −3.09e-3 | −2.79e-3 | 10⁻¹⁶ | 10⁻⁵⁴ |
| 8 | 10^-12.306 | **10⁻¹⁴** | −8.03e-4 | −7.69e-4 | 10⁻¹⁷ | 10⁻⁵⁷ |
| 9 | 10^-12.936 | **10⁻¹⁴** | −1.85e-4 | −1.51e-4 | 10⁻¹⁹ | 10⁻⁶³ |
| 10 | 10^-13.556 | **10⁻¹⁵** | −4.93e-5 | −4.56e-5 | 10⁻²⁰ | 10⁻⁶⁶ |
| 11 | 10^-14.204 | **10⁻¹⁶** | −1.26e-5 | −1.21e-5 | 10⁻²¹ | 10⁻⁷² |
| 12 | 10^-14.802 | **10⁻¹⁶** | −2.99e-6 | −2.60e-6 | 10⁻²² | 10⁻⁷⁵ |
| 16 | 10^-17.285 | **10⁻¹⁹** | −1.23e-8 | −1.18e-8 | 10⁻²⁷ | — |
| 20 | 10^-19.758 | **10⁻²¹** | −4.60e-11 | −4.07e-11 | 10⁻³² | — |
| 30 | 10^-25.912 | **10⁻²⁷** | −4.27e-17 | −3.58e-17 | 10⁻⁴⁴ | — |
| 50 | 10^-38.146 | **10⁻⁴⁰** | −4.19e-29 | −4.08e-29 | 10⁻⁶⁸ | — |
| 100 | 10^-68.539 | **10⁻⁷⁰** | −3.24e-59 | −3.04e-59 | 10⁻¹²⁹ | — |

**Uniform form: c_t = 10^{−(0.62t+8)} for every 4 ≤ t ≤ 200.** Worst normalised total −0.716, at t = 21 (scripts/sqf/uniform_062_80.log). With K₃ = 132 it still holds, worst −0.220 (scripts/sqf/uniform_062_80_K132.log).
**t = 3 (probe only, not claimed).** E934-12 reports ε₀ = 10^-8.56 at t = 3, using K₃ = 20.01 and θ = 1/4. My budget, run with the general-t per-root bounds at t = 3 and the L2 test (1/16, −1/2, 15/16, 1/2, −1), gives −0.715 at ε = 10⁻⁹ (Neon: −0.766). Substituting L2.md's t=3 form of M₁ barely changes this (−0.713). With K₃ = 44 and θ = 1/5 it fails. A t = 3 claim would need the general-t per-root bounds re-derived at t = 3 (L2.md uses its own t=3 forms), so it is not claimed here.

## Lemma A (ω is linear in ε′)
Every E′-edge at a ∈ A′∖B is unbalanced:
- if a is not a window vertex, every edge at a fails the window;
- if it is a window vertex with no window neighbour, every edge at a fails as well.

Hence Σ_{A′∖B} q(a) ≤ 2·#unbal. On A′ we have q + s = J − m ≥ J − w > θj and w < (1−θ)j, so
  θj·W(A′∖B) ≤ Σ_{A′∖B}(q+s)w ≤ (1−θ)j·2#unbal + Σ_{A′}sw.

Normalising with S2′: **ω := W(A_t∖B)/Δ^t ≤ K_ω ε′**, with K_ω = 7 + 2(1−θ)K_U/θ + 2/(θq). [Audit: A_qsum, A_W.]

## Lemma B (signed deviation, L², |B|, all linear)
Put δ(a) := w(a) − j/2 on B, so |δ| ≤ η₁j.

**(B1) Identity.** Since q = J − m − s and m = w − (w − m),
  (J − j/2)Σ_Bδ = Σ_B qδ + Σ_B δ² − Σ_B(w−m)δ + Σ_B sδ.   [B_identity, exact]

**(B2)** Σ_B qδ counts each E′-edge at B once per B-endpoint:
- an edge with both ends in B is balanced and contributes δ(a)+δ(b) = x+y−j ≥ 0;
- an edge with one end in B is unbalanced and contributes at most η₁j in absolute value.

So |Σ_B qδ| ≤ Σ_bal(x+y−j) + η₁j#unbal ≤ T/(2θj) + η₁j#unbal. [B_qdelta]

**(B3) L².** On a balanced edge, δ(a)² + δ(b)² = ½(x−y)² + ½(x+y−j)². Since x + y − j ≤ 2η₁j and Q⁺ ≥ (x−y)² + 2θj(x+y−j), this is ≤ c·Q⁺ with c = max(½, η₁/(2θ)) [B_edge_d2].

Each a ∈ B has at least q(a) − unb(a) ≥ (½−η₁)j − s(a) − unb(a) balanced edges, where unb(a) = |N_H(a) ∩ (A′∖B)|. So
  (½−η₁)j Σ_Bδ² ≤ c·T + η₁²j²(Σ_B s + 2#unbal).   [B_L2]

With Σ_B s ≤ K_sB ε′Δ^t, where K_sB = 2/((½−η₁)q):
  **L₂² := Σ_Bδ²/(j²Δ^{t−1}) ≤ K_L2 ε′**, K_L2 = (2c/q³ + η₁²(K_sB + 2K_U)/q)/(½−η₁).

(E934-12 instead sums over all E′-edges at B with c = max(½, 1/(4θ)), which avoids the unb term. Both routes are valid.)

**(B4)** From (B1)–(B3), J − j/2 ≥ j/2, and L1(e):
  **S_δ := |Σ_Bδ|/(jΔ^{t−1}) ≤ K_Sδ ε′**, K_Sδ = 2[1/(θq³) + η₁K_U/q + K_L2 + η₁K_B + η₁K_sB/q].

**(B5) Consequences, all linear in ε′ + tε:**
- W(B) = (j/2)|B| + Σ_Bδ ≤ jΔ′^{t−1} gives |B| ≤ (2 + 2S_δ)Δ^{t−1} [B_Bhi]. W(B) ≥ jΔ′^{t−1} − (ε′+ω)Δ^t gives |B| ≥ (2 − d₃)Δ^{t−1}, with d₃ = 4(t−1)ε + 2(ε′+ω)/q + 2S_δ.
- Σ_B m ≥ (1 − d₂)Δ^t, with d₂ = ζ + 2(t−1)ε + (1+K_B)ε′ + ω.
- At the maximum root, λ_C = 2/Δ + 2S_δ,₀ + 4ω₀/(1−ζ₀) + 1000tε. This replaces 2Lw₀ by 2S_δ,₀, using the T7 count |{w ≥ j/4}| ≤ |B| + 4W(A_t∖B)/j.
- ρ = λ_C + d₂ + d₃, and λ_B := 1 − (mass of geodesic walks on B) ≤ d₂ + d + ζ.

## Lemma C (signed L¹ + L² Lemma P_t)
Let L = A_{t−1} ⊔ B, and let P := A(G_good)/Δ, where G_good consists of the **G-edges** A_{t−1}–B and B–B (E934-13: H-edges would leave non-H steps out of A_{t−1} uncounted by TGEN_L2's e_P). P is symmetric with row sums ≤ 1, so ‖P‖ ≤ 1 on ℓ¹, ℓ² and ℓ^∞.

Let g_k(z) count good walks of length k from z ending in A_{t−1}. Put c_k^A = a_k and c_k^B = a_{k+1}, where a_k = 1/3 + (2/3)(−1/2)^k, and h_k := Δ^{−k}g_k − c_k^{s(z)}; then h₀ = 0. Writing n_B(z) = |N_G(z)∩B| and d_A(z) = |N_G(z)∩A_{t−1}|, and using c_k^A = c_{k−1}^B, c_k^B = ½(c_{k−1}^A + c_{k−1}^B) and c^A − c^B = (−1/2)^{k−1}:
  h_k = P h_{k−1} + u_k + b_k,  with u_k(z) = 1_B(z)(−1/2)^{k−1}δ(z)/Δ,
- b_k(z) = −c^B_{k−1}(Δ − n_B(z))/Δ for z ∈ A_{t−1};
- b_k(z) = (−1/2)^{k−1}[(d_A−w)/Δ − (Δ−j)/(2Δ)] + c^B_{k−1}((d_A + n_B)/Δ − 1) for z ∈ B.

This is exact [C_recursion]. On B we have m ≤ d_A ≤ w [C_m<=dBA<=w], so |d_A − w| ≤ w − m. Also Δ − d_A − n_B ≤ Δ − m − |N_H∩B| = (Δ−J) + s + unb(z), and Σ_{A_{t−1}} n_B = Σ_B d_A ≥ Σ_B m. Hence:
  Δ‖b_k‖₁ ≤ Δ|A_{t−1}| − Σ_B m + Σ_B[(w−m) + (Δ−j)/2 + (Δ−J) + s + unb] =: b₁Δ^t,
with b₁ ≤ d₂ + (K_B + K_sB + 2K_U)ε′ + 3.15ζ [C_b1].

Split h_{t−1} = h^δ + h^b, where h^δ := Σ_i P^{t−1−i}u_i and h^b := Σ_i P^{t−1−i}b_i:
- ‖h^δ‖₁ ≤ 2Σ_B|δ|/Δ ≤ 2Lw·Δ^{t−1};
- ‖h^δ‖₂² ≤ 4Σ_Bδ²/Δ² ≤ 4L₂²Δ^{t−1};
- ‖h^δ‖_∞ ≤ 2η₁ [C_hd_*];
- ‖h^b‖₁ ≤ (t−1)b₁Δ^{t−1}.

Also |Σ_L h^δ| ≤ 2|Σ_Bδ|/Δ + 2η₁(t−1)‖1 − P1‖₁ [C_sumhd], because 1 − P^k1 = Σ_{i<k} P^i(1 − P1).

Let f := (a − τ) − h_{t−1} on L.
- **Upper side:** f ≤ bad(w)/Δ^{t−1} pointwise, because N′(v,w) ≤ #walks of length t−1 from w into A_{t−1}(v) = good + bad. TGEN_L2 G5 gives Σ bad ≤ (t−1)e_P Δ^{t−1}.
- **Lower side:** −Σ_L(a − τ) ≤ Δ^{t−1}(2ρ + R_{t−1} + ζ + 1.01/Δ + 2τ_B S_δ), from TGEN_L2 G5 (3.4) with |B| ≤ (2 + 2S_δ)Δ^{t−1}.

So ‖f‖₁ ≤ 2Σf⁺ − Σf, and r := (a − τ) − h^δ = f + h^b satisfies
  rem := ‖r‖₁/Δ^{t−1} ≤ (t−1)b₁ + 2(t−1)e_P + [2S_δ + 2(t−1)b₁] + 2τ_B S_δ + d₂ + 2ρ + R_{t−1} + ζ + 1.01/Δ,
and |r| ≤ 1 + 2η₁ pointwise. Hence
  **P₁ := ‖a − τ‖₁/Δ^{t−1} ≤ 2Lw + rem**,  **P₂² := ‖a − τ‖₂²/Δ^{t−1} ≤ 8L₂² + 2(1+2η₁)·rem**.

Here e_P = 1/Δ + K_eP ε′ + 4.15ζ, with K_eP = 1 + K_ω + K_U + K_sB + 7/((1−θ)q). This is TGEN_L2's e_P with ω̂ replaced by K_ωε′. All terms are affine in (ε′_v, ζ_v, ρ, R, d), except Lw (√ε′, concave; Jensen as before).

## Per-root bounds (quadratic expansion)
Use x − x_* = 9(a − τ_*) + dev, where dev_N ≤ 3ρ + 4R_{t−1} and dev_B ≤ 6.3ρ + 4R_t (TGEN_L2 G6). Write x² − x_*² = 2x_*(x − x_*) + (x − x_*)², so the O(1) envelope X_m multiplies only masses that are linear in ε. The linear term carries |x_*| ≈ 6·2^{−t}.
- **M_{t−1}** ≤ x_N² + (2X_m² − x_N²)(ρ + ζ + d) + 2|x_N|(9P₁ + dev_N) + 162P₂² + 36ρ_cap ρ + 64R2sq_{t−1}.
- **M_t** ≤ x_B² + (X_m² − x_B²)λ_B + (½+η₁)[2|x_B|(9P₁ + dev_B) + 162P₂² + 4·6.3²ρ_cap ρ + 64R2sq_t]. Here (A^t)_{vy} ≤ w + r ≤ (½+η₁)j + r on B; the r-mass ≤ ζ is inside λ_B.
- **M_{t+1}** ≥ ½(x_N²(S_N − ζ) + x_B²(S_B − ζ)) − x_N²d − x_N²Lm − |x_N|(9P₁ + dev_N) − |x_B|(9P₁ + dev_B), where S_N = 1 − d₂ and S_B = 1 − 2ε − 5ε′ − 2U. This is linearized as in E934-11.
- **M₀** ≤ X_m², and **M₁** as in TGEN_L2.
- **Second-order terms:** R2sq_{t−1} = ρ_cap ρ + 3.1²φ/(1−φ), and R2sq_t = 3.1²·R2sq_{t−1}.

## Lemma D (Err_G without 2^{t+3})
In T_GEN (1.2), the part of |g − x| from x with min(d(v,x), d(w,x)) ≤ t−2 is
  (4^t/Δ^{t−1}) Σ_{i,j} 2^{−i−j} N_{ij}(v,w),  where N_{ij} ≤ min(k_i(v), k_j(w)) ≤ Δ^{min(i,j)}.

Summing:
- over i ≤ t−2 with j ≥ i: 2Σ(Δ/4)^i;
- over i ≤ t−2 with j < i: ≤ (2/(Δ−2))Σ(Δ/4)^i;
- over j ≤ t−2 with i > t−2: ≤ Σ(Δ/4)^j.

The total is ≤ (3 + 2/(Δ−2))(Δ/4)^{t−2}/(1 − 4/Δ). Multiplying by 4^t/Δ^{t−1} gives ≤ 48.71/Δ for Δ ≥ 324. Adding the marginal corrections 6·1.01/Δ: **c_Δ := 55/Δ**, pointwise and independent of t. (Neon proved an averaged version with the same constant.)

## Averaging and total
These are as in TGEN_L2 G7:
- the low-root fraction φ, ζ̄, ε̄′ and d̄ are as there;
- Jensen is applied to √ε′;
- Err_G = Σ|c_j|(6.2 + X_m)(c_Δ + 7ρ̄_S); *(erratum, round 9: this prose line said 6ρ̄_S; corrected to 7ρ̄_S to match Remark rem:rho7 and the correction at the top of this file. The scripts and the verified totals already used 7ρ̄_S, so the verified mathematics is unchanged.)*
- Total = (1−φ)·main + φ·low + Err_G < 0.

Side conditions (asserted at every quoted point):
- (1−θ)(1−ζ\*) ≥ 0.737; ζ\* ≤ 1/20; η₁ ≤ min(2θ, 1/6);
- λ_C ≤ 0.1; S_δ,cap ≤ 0.05; bal_pos; ω_cap ≤ 1;
- ε ≤ 1/216000; main < 0; ρ̄, ρ_cap ≤ 3.1; ζ₀ < ζ\*; 1/Δ ≤ 1/324.

## Audits (scripts/sqf/sqf_audit.py, exact Fractions; includes every TGEN_L2 audit check)
Lemma C uses G-edges, after the E934-13 fix.

| t | Seed | Exact checks |
|---|---|---|
| 4 | 31 | 452,308 |
| 5 | 32 | 216,315 |
| 6 | 33 | 69,179 |

Total 737,802, with 0 violations. The new Lemma A–C checks include the exact Lemma C recursion at every step k and m ≤ d_A ≤ w. The earlier H-edge runs (seeds 21–23, 732,992 checks, 0 violations; sqf_audit_Hedges.py) are kept as history.
The pointwise upper side f ≤ bad/Δ^{t−1} is inherited from TGEN_L2's audited T4 checks; it is not re-audited separately.

**Caveat:** B is rarely nonempty at t = 6 (7 cases), so the t = 6 audit exercises the new lemmas only lightly. Their algebra does not depend on t.

## Caveats
- Hand constants are inherited: K₃ = 44 (the verifier gets ≈ 20.02), DS-5 1000tε (the verifier gets ≈ 259t), and the G4 averaging.
- Every quoted value survives K₃ = 132.
- The per-root second-order constants (36, 4·6.3², 64, 3.1²) are mine and conservative.
- Odd t uses h_t^o. t = 3 is not claimed.
