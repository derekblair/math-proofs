# TGEN_L2.md: the weighted, soft-window test for every t ≥ 4

**Status: INDEPENDENTLY AI-VERIFIED, not peer reviewed (verify/VERDICT6.md: no GAP, no FATAL). Caveats: B is rarely nonempty on true cliques at t ≥ 6; DS-3 (verifier: ≈ 20.02), DS-5 (≈ 259t) and the non-max-root G4 averaging are hand-proved.** Written 2026-12-06 (PST).
Neon reviews: E934-10 (brainstorm and sharpenings) and E934-11 (adversarial review). E934-11 found no FATAL error and three fixable gaps, all applied: (1) the cap q = 1−ζ\* in e_P; (2) a linearized M_{t+1}; (3) mpmath at 300 digits. Its independent 300-digit re-implementation reproduces ε₀ to within 10⁻⁹ in log₁₀ and confirms the uniform formula.
This ports WEIGHTED.md and L2.md (both t = 3, independently AI-verified, not peer reviewed; verify/VERDICT4.md, VERDICT5.md) onto T_GEN.md (all t ≥ 4, independently AI-verified, not peer reviewed; verify/VERDICT3.md).

**Result (candidate).** For every t ≥ 4, ω(L(G)^t) ≤ (3/2 − c_t)Δ^t, with the values below (scripts/tgl2/tgl2_budget.py with SHARPEN = True, mpmath 300 digits after Neon E934-11 gap 3, since 50 digits underflow 1 − 2ε at t ≳ 40; log tgl2/table_v3.log). Even t uses h = u^t(1−u); odd t uses the closed-form test h_t^o of T_GEN §5. As in T_GEN, the quoted value is one full order below the threshold.

| t | ε₀ (TGEN_L2) | quoted c_t | total at c_t (normalised 4^t·total/54) | total at c_t with K₃ = 132 (3×) | T_GEN (verified) |
|---|---|---|---|---|---|
| 4 | 10^-10.78 | **10⁻¹²** | −0.161 (−0.76) | −0.127 | 10⁻³⁹ |
| 5 | 10^-12.34 | **10⁻¹⁴** | −0.0437 (−0.83) | −0.0387 | 10⁻⁴⁵ |
| 6 | 10^-13.11 | **10⁻¹⁵** | −0.0117 (−0.89) | −0.0107 | 10⁻⁴⁸ |
| 7 | 10^-14.71 | 10⁻¹⁶ | −2.54e-3 | −2.05e-3 | 10⁻⁵⁴ |
| 8 | 10^-15.54 | 10⁻¹⁷ | −6.71e-4 | −5.69e-4 | 10⁻⁵⁷ |
| 9 | 10^-17.18 | 10⁻¹⁹ | −1.81e-4 | −1.64e-4 | 10⁻⁶³ |
| 10 | 10^-18.00 | **10⁻²⁰** | −4.63e-5 | −4.29e-5 | 10⁻⁶⁶ |
| 11 | 10^-19.66 | 10⁻²¹ | −1.01e-5 | −8.28e-6 | 10⁻⁷² |
| 12 | 10^-20.47 | 10⁻²² | −2.67e-6 | −2.30e-6 | 10⁻⁷⁵ |
| 16 | 10^-25.39 | 10⁻²⁷ | −1.06e-8 | −9.27e-9 | — |
| 20 | 10^-30.30 | 10⁻³² | −4.22e-11 | −3.74e-11 | — |
| 30 | 10^-42.55 | 10⁻⁴⁴ | −3.81e-17 | −3.20e-17 | — |
| 50 | 10^-66.93 | 10⁻⁶⁸ | −3.02e-29 | −2.14e-29 | — |
| 100 | 10^-127.62 | 10⁻¹²⁹ | −2.68e-59 | −2.19e-59 | — |

- **Uniform form: c_t = 10^{−(1.25t+7)} for every 4 ≤ t ≤ 200** (scripts/tgl2/uniform_v3.log; worst normalised total −0.634 at t = 5). T_GEN gives 10^{−(4.4t+25)}.
- **Robustness.** Every quoted value survives tripling the DS(3) constant (K₃ = 132). Tripling DS(5) (1000t → 3000t) moves ε₀ by ≤ 0.003 orders. The general-t K₃ ≤ 20.02 proposed in Neon E934-10 would add about 0.3 orders but is not used. Without the four E934-10 sharpenings (SHARPEN = False), ε₀ is 10^-11.54, 10^-13.24, 10^-13.96 and 10^-18.91 at t = 4, 5, 6, 10. So the quoted c₄, c₅, c₆ and c₁₀ hold even without them (scripts/tgl2/sens_v3.log).
- **Why the exponent drops** from about 4.4t to about 1.22t: the window scale goes from η ≈ ε^{α/6} to a deviation sum ≈ κ√ε. The margin is still 54·4^{−t}, so √ε must be ≲ 4^{−t}, which gives ε ≈ 16^{−t} (log₁₀ 16 = 1.204).

## G0. What changes relative to T_GEN
Three changes, each already verified at t = 3:
1. **S := V(H) with per-root defects** (WEIGHTED). The Krein test K_h(S) ≥ 0 holds for every vertex set. Bad = ∅, so every b_m = 0. Each root has ζ_v := 1 − deg_H v/Δ, and θ = 1/5 is fixed. Good roots Γ = {ζ_v ≤ ζ\*} get the analysis below; low roots Λ get a trivial bound.
2. **B at a fixed width η₁ = 1/20** (L2). Every use of the window width η becomes an L¹ deviation sum
   Lw := Σ_B|w − j/2|/(jΔ^{t−1}) and Lm := Σ_B(j/2 − m)⁺/(jΔ^{t−1}). The unbalanced count is linear in ε′.
3. **Lemma P_t without the window** (new at general t; G5). The two-state transfer matrix P = [[0,1],[hi/Δ, 1 − lo/Δ]] and δ_t = (1+2η+ζ)^{t−1} − 1 are replaced by the exact M = [[0,1],[½,½]]. The excess over M is charged like a first bad step.

The D-set is no longer empty for t ≥ 4, because intermediate levels can leave V(H). It is handled by its root average (G4).

## G1. Lemma S′ at fixed θ, per root (general t)
GLOBAL_S Lemma S′ holds at any root with j ≥ 1 and any θ ∈ [0,1), with Err ≤ |E_H(A′)|·(J−j)/(J−(1−θ)j).
- Every H-edge a₁a₂ inside A′ ⊆ A_t has x + y ≥ j (F2 plus the clique condition; GLOBAL_S, asserted in gen_audit.py and in T1 below). So |E_H(A′)| ≤ (1/j)Σ_{A′}q·w ≤ (J/j)W(A′) ≤ JΔ′^{t−1} ≤ Δ^t, by F3.
- (J−j)/(J−(1−θ)j) is increasing in J, so it is ≤ (Δ−j)/(θΔ) = ζ_v/θ.
- Hence S1′–S4′ hold at v with **ε′_v = ε + 5ζ_v**. Their constants need only (1−θ)(1−ζ_v) ≥ 0.737 (WEIGHTED W1). S5′/S6′ are not used.
- At the max root j = J, so Err = 0 and ε′ = ε.

## G2. Deviation lemmas at level t (L2.md L1 with Δ³ → Δ^t)
The proofs of L2 L1(a)–(f) use only per-edge algebra on E′ = E_H(A′), S2′, S3′ (T := ΣQ⁺ ≤ 2J²ε′Δ^t), Cauchy–Schwarz, and q + s = J − m > θj on A′. None of this depends on the level. So, with q := 1 − ζ\*:
- Lw ≤ κ_L√ε′ + κ_L′ε′ and Lm ≤ Lw + K_Bε′, with κ_L, κ_L′, K_B as in L2 (≈ 2.27, 11.6, 40 at η₁ = 1/20).
- U := #unbal/Δ^t ≤ 2ε′/(η₁²q²), since branch 1 implies balanced when η₁ ≤ min(2θ, 1/6).
- The only change is in e_up. We have |E′| ≤ |E(H)| − Σ_{A′}m ≤ (3/2)Δ^t − W(A′) + Σ_{A′}(w−m), and W(A′) ≥ jΔ′^{t−1} − 8ε′Δ^t with jΔ′^{t−1} ≥ (1 − ζ − 2(t−1)ε)Δ^t. So **e_up = ½ + ζ + 2tε + (8 + K_wm)ε′**.
[Audit: L1a–L1h, T1.]

## G3. Soft inputs (2.1)–(2.4) at a good root
- **(G3.1) ω̂.** From #bal ≥ (½ − ε − 2.5ε′ − U)Δ^t (S4′) and j·#bal ≤ (J − j/2)W(B) + (½+η₁)jΣ_B(j/2−m)⁺, together with j/(J−j/2) ≥ 2(1−2ζ):
  ω := W(A_t∖B)/Δ^t ≤ 1 − W(B)/Δ^t ≤ **ω̂ := 2ε + 5ε′ + 2U + (1+2η₁)Lm + 2.11ζ**. The script adds a further 2tε, which is conservative.
- **(G3.2) |B| and the A_{t−1}-cover.**
  - |B| ∈ [2(1 − ω̂ − Lw), 2(1 + Lw)]Δ^{t−1}, using W_t ≤ jΔ′^{t−1} < jΔ^{t−1} and Δ/j ≥ 1.
  - **Σ_B m = W(B) − Σ_B(w − m) ≥ (1 − ω̂ − K_Bε′)Δ^t** (Neon E934-10). This uses L1(e): Σ_B(w−m) ≤ K_Bε′jΔ^{t−1}. Every x ∈ A_{t−1} has a parent, so it has at most Δ′ neighbours in B. Hence |{x ∈ A_{t−1}∩V(H) : N_H(x)∩B ≠ ∅}| ≥ Σ_B m/Δ′ ≥ (1 − ω̂ − K_Bε′)Δ^{t−1}.
  - Side condition: Lw ≤ 0.05 at the cap, so |B| ≤ 2.1Δ^{t−1}.
- **(G3.3) ρ(v) := λ_C + d₂ + d₃**, with d₂ := ω̂ + K_Bε′ and d₃ := 2ω̂ + 2Lw. Then:
  - κ_{t−1} ≥ 1 − d₂ and κ_{t−1} ≤ 1;
  - κ_t ≥ |B|/Δ^{t−1} ≥ 2 − d₃, and κ_t ≤ |S|/Δ^{t−1} − κ_{t−1} ≤ 2 + λ_C + d₂;
  - k_{≥t+1} + |S∩N_t∖B| = |S| − Σ_{d≤t−1}k_d − |B| ≤ ρΔ^{t−1} (exact identity, audited).
  These are exactly the facts T_GEN (2.3) supplies downstream. At a low second vertex w, ρ(w) := 3.1, since |S| ≤ 3.1Δ^{t−1}.
- **(G3.4) λ_C at the max root.** There ε′ = ε and ζ₀ ≤ 1.01·2ε(1−2ε)^{−(t−1)} (T_GEN (2.4)). Write C₀ = A_{≤t−1} ∪ {a ∈ A′_DS : w ≥ j/4} with A′_DS = {a ∈ A_t : w < j}. Then:
  - |A_{≤t−1}| ≤ 1 + jΣ_{i<t−1}Δ′^i ≤ (1 + 2/Δ)Δ^{t−1};
  - |{a ∈ A_t : w ≥ j/4}| ≤ |B| + 4W(A_t∖B)/j;
  - DS(5) gives |V(H)∖C₀| ≤ 1000tεΔ^{t−1}.
  So **λ_C := 2/Δ + 2Lw₀ + 4ω̂₀/(1−ζ₀) + 1000tε = O(√ε)**.

## G4. The D-set (Bad = ∅, but intermediate levels can leave V(H))
D_m := {u ∈ A_m : u ∉ S, or u has no level-increasing parent chain inside S back to v}. D_1 = ∅.
- **Per root.** Let X_m(v) := Σ_{y∈A_m∩S}(Δ − deg_H y). Then:
  - |D_m| ≤ Δ|D_{m−1}| + X_{m−1}. A vertex outside S whose parent y is chain-good is reached through a non-H edge of y.
  - |D_{t−1}∩V(H)| ≤ Δ|D_{t−2}|.
  - Hence d(v) := |D_{t−1}∩V(H)|/Δ^{t−1} ≤ Σ_{m=1}^{t−3}Δ^{t−2−m}X_m(v)/Δ^{t−1}.
- **Average (double counting).** Σ_{v∈S}X_m(v) ≤ Σ_{y∈S}(Δ − deg_H y)·|N_m(y)| ≤ Δ^m·Σ_y(Δ − deg_H y). By DS(3),(5), Σ_{y∈V(H)}(Δ − deg_H y) ≤ K₃εΔ^t + Δ·1000tεΔ^{t−1}. Hence
  **d̄_Γ ≤ (t−3)(K₃ + 1000t)ε/((3−2ε)(1−φ))**. The sum runs over y ∈ A_m ∩ S only: a non-V(H) vertex is reached through a non-H edge of a chain-good parent (Neon E934-10 §(i)).
- d(v) enters the per-root bound (G6) only linearly, with coefficients whose sign makes Φ nondecreasing in d. So only the average is needed. [Audit: T5_Dset per root and T5_aggregate.]

## G5. Lemma P_t without the window
Classes: 𝒩 = A_{t−1}∩S and ℬ = B, with L = A_{t−1} ⊔ B and τ_N = a_{t−1}, τ_B = a_t as in T_GEN.
- **Normal and excess steps.** From z ∈ A_{t−1}, all ≤ Δ steps into B are normal. From z ∈ B:
  - |N(z)∩A_{t−1}| ≤ w(z), and |N(z)∩B| ≤ Δ − m(z);
  - give each of these steps normal weight ν = min(1, (Δ/2)/count) and excess weight 1 − ν;
  - so the normal weight into each class is ≤ Δ/2, and the excess at z is e(z) = (|N(z)∩A_{t−1}| − Δ/2)⁺ + (|N(z)∩B| − Δ/2)⁺ ≤ (w − j/2)⁺ + (j/2 − m)⁺ + (Δ − j)/2.
- **All-normal walks.** By the transfer-matrix argument, the weighted count of all-normal good walks of length t−1 from w ending in A_{t−1} is ≤ Δ^{t−1}(M^{t−1})_{s(w),A} = Δ^{t−1}τ_{s(w)}. This is exact, with no δ_t.
- **First excess step.** Expand Π(ν + (1−ν)) along each good walk. Every non-all-normal term has a first excess step at some z, reached from L by a walk of length i, which gives ≤ Δ^i prefixes. Hence
  Σ_{w∈L}(good(w) − Δ^{t−1}τ_{s(w)})⁺ ≤ (t−1)Δ^{t−2}Σ_B e ≤ (t−1)Δ^{t−2}(Lw + Lm + 1.05ζ)Δ^t, using |B| ≤ 2.1Δ^{t−1}.
- **Bad steps** are as in T_GEN (3.2), with η replaced. e_P := 1/Δ + (ε′ + ζ) + ω̂ + U + 2.1ζ + 2ε′/((½−η₁)q) + 7ε′/((1−θ)q) + 1.05ζ, with q := 1 − ζ\* ≤ 1 − ζ_v (Neon E934-11 gap 1: with (1−ζ_v) in the denominator, the map ζ ↦ (ε+5ζ)/(1−ζ) is convex, so averaging would go the wrong way; with the cap q, e_P is affine in (ε′_v, ζ_v)). Its terms are e_up, e_lat, e_down, then e_esc split into non-H edges, H-edges to A\*, and Δ|R_{t−1}|.
- **Lower part (3.4).** Σ_class τ ≤ τ_N + τ_B|B|/Δ^{t−1} ≤ 1 + 2τ_B·Lw, using a_{t−1} + 2a_t = 1.
- **Sharper, exact-M induction** (Neon E934-10; verified line by line). Let g_k(z) be the number of good walks of length k from z ∈ L ending in A_{t−1}. Let c_k^A := a_k and c_k^B := a_{k+1}, the entries (M^k)_{A,A} and (M^k)_{B,A}. Put ex_BA(z) := (w − j/2)⁺ and ex_BB(z) := (j/2 − m)⁺ + (Δ−j)/2, and define
  - ẽ_k(z) := Σ_{y∈N(z)∩B}ẽ_{k−1}(y) for z ∈ A_{t−1};
  - ẽ_k(z) := Δ^{k−1}(c_{k−1}^A ex_BA + c_{k−1}^B ex_BB) + Σ_{y∈N(z)∩L}ẽ_{k−1}(y) for z ∈ B.
  Then g_k(z) ≤ Δ^k c_k^{s(z)} + ẽ_k(z), by induction using c_k^A = c_{k−1}^B, c_k^B = ½(c_{k−1}^A + c_{k−1}^B) and c ≥ 0. Summing over L, where each y has ≤ Δ neighbours, gives E_{t−1} ≤ Δ^{t−2}(C_A Σ_B ex_BA + C_B Σ_B ex_BB). The constants are C_A(t) := Σ_{r=0}^{t−2}a_r and C_B(t) := Σ_{r=0}^{t−2}a_{r+1}, both ≈ (t−1)/3. At t = 3 they are 1 and ½, which reproduces L2 L3.2.
- **Lemma P_t (soft).** P(v) ≤ 2(C_A·Lw + C_B(Lm + 1.05ζ) + (t−1)e_P) + 2ρ + R_{t−1} + ζ + 1.01/Δ + 2τ_B·Lw.
  This compares with T_GEN's 2(3.1δ_t + (t−1)e_P) + … + 6τ_Bη. The cruder (t−1)(Lw + Lm + 1.05ζ) form is the script's SHARPEN = False variant.
[Audit: T4_normal<=tau, T4_good>=normal, T4_excess_total, T4_excess_vertex, T4_sumbad and the pieces.]

## G6. Per-root sums (T_GEN §4 with b = 0)
|x − x\*| ≤ 9|a − τ| + 3ρ(v) + 4ρ(w) as before.
**Universal range (Neon E934-10).** For all v, w ∈ S:
  x = 3(a − κ_{t−1}(v)) + 3(a − κ_{t−1}(w)) + 3a + (κ_{t−1}(w) + κ_t(w)) ≤ 3 + |S|/Δ^{t−1} ≤ 6 + λ_C,
using a ≤ min(κ_{t−1}(v), κ_{t−1}(w)) ≤ 1 and N_{t−1}(w) ∩ N_t(w) = ∅. Together with x ≥ −5, this gives |x| ≤ X_m := 6 + λ_C, in place of 12.1. Accordingly K_N = X_m + |x_N|, K_B = X_m + |x_B|, and 146.41 → X_m² throughout. [Audit: X_upper, X_lower.]
- M₀ ≤ (6 + λ_C)², and M₁ ≥ 9(1−ζ) − 54(ε′ + (t−1)ζ) − 18ρ − 24R₁. Both are unchanged; no window is used.
- M_{t−1} ≤ x_N² + (X_m² − x_N² + K_N²)(ρ + ζ + d) + K_N(9P + 3ρ + 4R_{t−1}). This is T_GEN (4.2) with X_m.
- **M_t (soft; cap-j/2 split, Neon E934-10).**
  - The walk mass on ℬ is W_in ≥ Δ^{−t}Σ_B(m − |N_H(y)∩D|) ≥ 1 − λ_B, with λ_B := ω̂ + K_Bε′ + d.
  - Split (A^t)_{vy} = min(·, j/2) + (· − j/2)⁺ on B. The excess is ≤ (w − j/2)⁺ + r(y), so W_exc ≤ Lw + ζ. Hence 1 − W_cap ≤ λ_B + Lw + ζ.
  - Therefore M_t ≤ x_B² + (X_m² − x_B²)(λ_B + Lw + ζ) + ½K_B(9P + 6.3ρ + 4R_t). [Audit: T6_Mt_cap.]
- **M_{t+1} (soft).**
  - (A^{t+1})_{vw} ≥ Σ_{y∈N(w)∩B}u_y, with u_y := (m(y) − |N_H(y)∩D|)⁺.
  - For g := x\*² − 2|x\*||x − x\*|, we have u·x² ≥ u·max(g,0) ≥ (j/2)g − (j/2 − u)⁺g_max, with g_max = x_N², and (j/2 − u)⁺ ≤ (j/2 − m)⁺ + |N_H(y)∩D|.
  - Each y ∈ B has ≤ Δ neighbours in the classes. Also Σ_𝒩 n_B ≥ Σ_B m, and Σ_ℬ n_B ≥ 2#bal. So
    M_{t+1} ≥ ½(x_N²(S_N − ζ) + x_B²(S_B − ζ)) − x_N²d − x_N²Lm − |x_N|(9P + 3ρ + 4R_{t−1}) − |x_B|(9P + 6.3ρ + 4R_t),
    with S_N := Σ_𝒩 n_B/Δ^t ≥ Σ_B m/Δ^t ≥ 1 − ω̂ − K_Bε′ and S_B := 1 − 2ε − 5ε′ − 2U. Here (1−ζ)S ≥ S − ζ for 0 ≤ S ≤ 1, so the bound is affine in the per-root quantities (Neon E934-11 gap 2; this replaces the earlier product form ½(1−ζ)(…)).
[Audit: T6_*.]

## G7. Low roots, averaging, Krein error
- **Low roots.** Σ_jc_jM_j ≤ X_m²·Σ_{c_j>0}c_j, using the universal |x| ≤ X_m. The low fraction is φ ≤ (K₃/ζ\* + 1000t)ε/(3 − 2ε), from DS(3),(5).
- **Good-root averages.**
  - ζ̄ ≤ (K₃ + 1000tζ\*)ε/((3−2ε)(1−φ)), and ε̄′ = ε + 5ζ̄;
  - √ is concave, so the average of √ε′_v is ≤ √ε̄′ (Jensen);
  - R̄₁, R̄_{t−1} ≤ ρ̄ + 3.1φ/(1−φ), and R̄_t ≤ 3.1(ρ̄ + 3.1φ/(1−φ)).
  - Once the constants are fixed at the cap (ζ\*, ε′_cap), the per-root bound Φ is affine and nondecreasing in (√ε′_v, ε′_v, ζ_v, ρ, R, d). Substituting φ_ub is legitimate because main < 0 and ρ̄ ≤ 3.1 (both asserted), as in WEIGHTED W4(g).
- **Krein error.** ErrG = Σ|c_j|·(6.2 + X_m)((2^{t+3}+6)·1.01/Δ + 7ρ̄_S), with ρ̄_S = (1−φ)ρ̄ + 3.1φ. This is T_GEN (1.4) over S = V(H). *(Erratum, round 10: this prose line said 6ρ̄_S. It is corrected to 7ρ̄_S to match Remark rem:rho7 (VERDICT7). The rerun budgets in scripts/rho7_logs already use 7ρ̄_S, so the verified mathematics is unchanged.)*
- **Total** = (1−φ)·main + φ·low + ErrG < 0 contradicts K_h(V(H)) ≥ 0.
- **Side conditions** (asserted at every quoted point): (1−θ)(1−ζ\*) ≥ 0.737; ζ\* ≤ 1/20; η₁ ≤ min(2θ, 1/6); λ_C ≤ 0.1; Lw_cap ≤ 0.05; bal_pos and ω̂_cap ≤ 1; ε ≤ 1/216000; main < 0; ρ̄ ≤ 3.1; ζ₀ < ζ\*; 1/Δ ≤ 1/324.

## G8. Numbers
See the table at the top. The formal limit is checked: as ε → 0 the total tends to V(h) (t = 4: −0.2109 = −54/256).
Uniform check (scripts/tgl2/uniform.py; log scripts/tgl2/uniform_v3.log): with c_t = 10^{−(1.25t+7)}, the total is negative for every 4 ≤ t ≤ 200, with all side conditions holding. The worst normalised value 4^t·total/54 is −0.634, at t = 5, and it tends to −1. Beyond t = 200 only existence follows (each error term vanishes as ε → 0), as in T_GEN §6.3.

## G9. Audits (scripts/tgl2/tgl2_audit.py; exact; run detached)
- t = 4 instances: Tutte–Coxeter, W(3), O4, C9[1], C9[2], H-deletions, G-perturbations with re-greedy cliques, random 3- and 4-regular graphs, and random graphs.
- t = 5 instances: C11[1], C11[2] and perturbations.
- Every root of V(H) is used (8–10 sampled roots when n > 45), with η₁ ∈ {1/20, 1/10, 1/6} and θ = 1/5.
- Counts (after the E934-10 additions: X_upper/X_lower, T4_exactM_pointwise/total, T6_Mt_cap, T6_SBm_id):
  - t = 4: seed 1 726,094 and seed 2 741,918 checks;
  - t = 5: seed 3, 387,381;
  - t = 6: seed 4, 190,358;
  - total **2,045,751 exact checks, no violation**.
  - The D-set is nonempty at about 3% of t = 4 root audits (T5_Dnonempty), so T5 is not vacuous.

## Caveats
- **Inherited and hand-derived constants:**
  - DS(3) degree-deficit constant 44 at general t. The independent re-derivation gave 41.04 for all t; Lemma K3 (20.01) is t = 3 only.
  - DS(5) 1000t.
  - S1′–S4′ constants (2.5ε′, W(A\*) ≤ 7ε′).
  - T_GEN's M₁, M_{t−1} and (1.2)–(1.4) constants.
- Odd t uses h_t^o, which is valid for odd t ≥ 5. The per-t LP tests of T_GEN would do slightly better but have not been ported.
- New ingredients that need review: G4 (D-set via its average) and G5 (excess-step Lemma P_t).
- Not yet reviewed by Neon or independently verified.
