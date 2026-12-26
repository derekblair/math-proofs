# #934 for every t ≥ 4: ω(L(G)^t) ≤ (3/2 − c_t)Δ^t with explicit c_t > 0 (Theorem T_t)
(2026-12-05/06, Round F. STATUS: **CANDIDATE**, not independently verified, not peer reviewed.)
- Neon E934-7 (ai_reviews/E934_7.md): no fatal errors. It found 3 fixable gaps (2a, 2b, 3a; constants and side conditions) and 2 script gaps (6a precision, 6b exact certificates). All are applied below and marked [E934-7]. Its independent re-implementation at 300 digits reproduces every quoted c_t.
- This is the general-t version of T_STABILITY.md (t = 3, verified). It follows the plan in GEN_T.md §4, with the Neon E934-6 fixes built in.
- Deterministic inequalities: machine-audited exactly at t = 4 (gen_t/tstab_t_audit.py, §7), with sanity runs at t = 3 and t = 5.
- Constants: compiled by gen_t/tstab_t_budget.py, tstab_t_odd.py, odd_family.py, t_table.py, uniform_ct.py.
- Inputs used as black boxes: Lemma S′, DS, Theorem G (GLOBAL_S.md, general t, hand-derived constants), F1–F4 and the F3 refinement (STABILITY.md).

## 0. Setup and the tests
- Notation:
  - H ⊆ E(G) is a clique in L(G)^t with Δ(G) ≤ Δ and |E(H)| ≥ (3/2 − ε)Δ^t.
  - ζ := ε^α (α ∈ (0,1) free), ε′ := ε + 1.5√ζ, η := ε′^{1/3}, η₀ := ε^{1/3}.
  - The core is C := {x ∈ V(H) : deg_H x ≥ (1−ζ)Δ} and Bad := V(H) ∖ C. Distances are in G. Write Δ′ := Δ−1.
- Rows F(v,x) := ψ(d(v,x)) for v, x ∈ C, where ψ(d) = (−1/2)^d for d ≤ t and 0 beyond. G_ψ := FFᵀ ⪰ 0. A := A(G[C]).
- For h(u) = Σ c_j u^j ≥ 0 on [−1,1], M := h(A/Δ) ⪰ 0, so K_h := tr((G_ψ∘G_ψ)M) ≥ 0 (Schur).
- Tests:
  - **Even t:** h = u^t(1−u), so c_t = 1, c_{t+1} = −1.
  - **Odd t:** h ≥ 0 supported on the degrees {0, 1, t−1, t, t+1}, with signs c₀ ≥ 0, c₁ ≤ 0, c_{t−1} ≥ 0, c_t ≥ 0, c_{t+1} < 0. Two choices:
    - (a) the closed form h_t^o(u) := 3(t−2)4^{−t} − 12(t−1)4^{−t}(u − u^t) + u^{t−1} − u^{t+1} (§5);
    - (b) a per-t LP optimum with exactly certified rational coefficients (gen_t/tstab_t_odd.py).
- **Theorem T_t (CANDIDATE).** For every t ≥ 4 there is an explicit c_t > 0 with |E(H)| < (3/2 − c_t)Δ^t. Values:
  - c_t = 10^{−(4.4t+25)} for every 4 ≤ t ≤ 200 (direct evaluation of the explicit budget, uniform_ct.py);
  - sharper per-t values in §6, e.g. c₄ = 10⁻³⁹, c₅ = 10⁻⁴⁵, c₆ = 10⁻⁴⁸.
  - For t > 200, existence of c_t > 0 follows from §6.3. The uniform formula is expected there but is not proved.
- Large Δ is automatic: DS step 1 gives Δ ≥ 1/(2ε). Small Δ < 1/(2c_t) is covered by (3/2)Δ^t − L(Δ) ≥ Δ^{t−1}/2.

## 1. Reduction to one pair statistic (pointwise, deterministic)
- (1.1) Definitions:
  - N′(v,w) := #{x ∈ C : d(v,x) = d(w,x) = t−1} and k_d(v) := #{x ∈ C : d(v,x) = d}.
  - κ_d := k_d/Δ^{t−1} and a(v,w) := N′/Δ^{t−1} ∈ [0,1].
  - **x(v,w) := 9a − 3κ_{t−1}(v) − 2κ_{t−1}(w) + κ_t(w)**, with −5 ≤ x ≤ 9 + |C|/Δ^{t−1} ≤ 12.1.
- (1.2) Identity [Q1]. Let ψ_int(d) := (−2)^{t−d} = (−1)^t2^tψ(d) (the sign cancels in products) and g := 4^tG_ψ/Δ^{t−1}.
  - Group x ∈ C by (d(v,x), d(w,x)). The block {t−1,t}² has weights 4, −2, −2, 1. Expanding N_{t−1,t}, N_{t,t−1}, N_{t,t} through the marginals k_{t−1}(v), k_{t−1}(w), k_t(w) gives
    Δ^{t−1}g = 9N′ − 3k_{t−1}(v) − 2k_{t−1}(w) + k_t(w) + (marginal corrections, coefficients ≤ 3, on x with d ≤ t−2 or d ≥ t+1) + 4^t·(terms with d(v,x) ≤ t−2 or d(w,x) ≤ t−2).
  - Since |ψ(i)ψ(·)| ≤ 2^{−i}, k_i ≤ Δ^i and Σ_{i≤t−2}(Δ/2)^i ≤ 1.01(Δ/2)^{t−2}:
    |g − x| ≤ (2^{t+3} + 6)·1.01/Δ + 3ρ(v) + 3ρ(w).
    Here k_{≤t−2} ≤ 1.01Δ^{t−2} and k_{≥t+1} ≤ ρΔ^{t−1} (by (2.3)).
- (1.3) g(v,v) = Σ_d k_d(v)4^{t−d}/Δ^{t−1} ≤ 4κ_{t−1} + κ_t + 16.2/Δ (using k_0 = 1 and k_d ≤ Δ(Δ−1)^{d−1}, valid for Δ ≥ 250; we require Δ ≥ 324 anyway [E934-7]) ≤ 3 + |C|/Δ^{t−1} + 0.1 ≤ 6.2 [Q1_gvv]. By Cauchy–Schwarz |g| ≤ 6.2, hence |g² − x²| ≤ 18.3|g − x|.
- (1.4) Write K_h = (Δ^{t−1}/4^t)² Σ_v Σ_w g(v,w)² Σ_j c_jΔ^{−j}(A^j)_{vw}.
  - The column sums of Δ^{−j}A^j are ≤ 1, and Σ_v ρ(w)-terms average to ρ̄.
  - Replacing g² by x² therefore costs, on average over v ∈ C, at most ErrG := Σ_j|c_j|·18.3(c_Δ + 6ρ̄), with c_Δ := (2^{t+3}+6)·1.01/Δ ≤ (2^{t+3}+6)·2.02ε.
- So 0 ≤ avg_v Σ_j c_jM_j(v) + ErrG, where M_j(v) := Δ^{−j}Σ_w(A^j)_{vw}x(v,w)².
- Formal values (GEN_T §2):
  - x(h) = 6(−1/2)^h, so x(0) = 6, x(1) = −3, x_N := x(t−1) = 6(−1/2)^{t−1}, x_B := x(t) = 6(−1/2)^t;
  - a_h = 1/3 + (2/3)(−1/2)^h, with τ_N := a_{t−1} and τ_B := a_t, so x_N = 9τ_N − 3 and x_B = 9τ_B − 3;
  - M_j → 36·4^{−j} for j ≤ t, and M_{t+1} → (x_N² + x_B²)/2 = 90·4^{−t}.
  - Hence V(h) = 36h(1/4) + 81·4^{−t}c_{t+1}. For u^t(1−u): V = −54·4^{−t}. For h_t^o: V = −54·4^{−t} + 432(t−1)4^{−2t}.

## 2. Inputs at a root v ∈ C (Theorem G gives S1′–S6′ at v with ε′, η, θ = √ζ)
- Classes:
  - A_m and R_m are the A- and R-vertices at level m; w is the count of level-increasing paths from N_H(v); j := deg_H v ≥ (1−ζ)Δ;
  - A* := {w ≥ (1−θ)j} and A′ := A_t ∖ A*; m(a) := |N_H(a)∩A_{t−1}| and q(a) := |N_H(a)∩A′|;
  - balanced edges are H-edges in A′ with w, m ∈ [lo, hi], where lo := (1/2−η)j and hi := (1/2+η)j; B is the set of their endpoints.
- (2.1) From S1′, S2′, S4′–S6′ (no t-dependence beyond Δ³ → Δ^t):
  - #unbal ≤ 2.3ε′Δ^t/η² + (2.5η+1.4ζ)Δ^t = (4.8η + 1.4ζ)Δ^t;
  - #bal ≥ (1/2 − ε − 2.5ε′ − 4.8η − 1.4ζ)Δ^t ≥ (1/2 − 5η)Δ^t;
  - W(B) ≥ 2(1−4η−2.2ζ)#bal, so ω := W(A_t∖B)/Δ^t ≤ 15η;
  - W(A*) ≤ 7ε′Δ^t, jΔ′^{t−1} − W_t ≤ ε′Δ^t, |R_m| ≤ ζΔ^m.
  - jΔ′^{t−1} ≥ (1−ζ)(1−2tε)Δ^t, using 1/Δ ≤ 2ε.
- (2.2) Balanced-mass facts [Q9]:
  - W(B) ≥ (1 − ζ − 2tε − 8ε′ − ω)Δ^t;
  - Σ_B m ≥ ((1/2−η)/(1/2+η))W(B) ≥ (1 − 19η − ζ − 8ε′ − 2tε)Δ^t;
  - |B| ≥ W(B)/hi ≥ 2(1 − (17η + ζ + 8ε′ + 2tε)/(1+2η))Δ^{t−1} ≥ 2(1 − 18η − 2tε)Δ^{t−1} (using 8ε′ + ζ ≤ η from the side condition) [E934-7 2a: the earlier Σ_B m/hi gave only 21η];
  - |B| ≤ W_t/lo ≤ 2(1+3η)Δ^{t−1} ≤ 2.1Δ^{t−1}.
- (2.3) Let b_m(v) := |Bad∩N_m(v)|/Δ^{min(m,t−1)} and ρ(v) := λ_C + 56η + ζ + 6tε + b_{t−1}(v) + b_t(v). Then:
  - 1 − ρ ≤ κ_{t−1}(v) ≤ 1, via |A_{t−1}∩V(H)| ≥ Σ_B m/Δ′;
  - 2 − ρ ≤ κ_t(v) ≤ 2 + 2ρ;
  - k_{≥t+1}(v) + |C∩N_t(v)∖B| ≤ ρΔ^{t−1}, from |C| ≤ (3+λ_C)Δ^{t−1} and the two lower bounds (55η + ζ + 8ε′ + 6tε ≤ 56η + ζ + 6tε).
- (2.4) |C| ≤ (3 + λ_C)Δ^{t−1}, with λ_C := 6η₀ + 61.5η₀ + 1000tε + 3/Δ. This uses the max-degree root:
  - |A_{≤t−1}| ≤ (1 + 2/Δ)Δ^{t−1}, the balanced set, and 4W(A_t∖B)/j ≤ 61.5η₀Δ^{t−1}. The last needs Δ/j ≤ 1.025 at the max root: j/Δ ≥ 1 − 2ε(1−2ε)^{−(t−1)}, and this is ≥ 0.976 because the side conditions force ε ≤ η³ ≤ 1/216000 and tε ≤ 10⁻⁴ (from λ_C ≤ 0.1) [E934-7 2b];
  - DS step 5: |V(H)∖C₀| ≤ 64ε·4tΔ^{2t−2}/((1/2−21ε)Δ^{t−1}) ≤ 513tεΔ^{t−1} ≤ 1000tεΔ^{t−1}, using ε ≤ 1/216000 (this is NOT true at ε = 1/60). Alternatively, the sharper close-pair count Σ_s(s+1)Δ^s ≤ 1.01tΔ^{t−2} gives ≤ 431tε even at ε = 1/60 [E934-7 2b].
- (2.5) |Bad| ≤ β₀Δ^{t−1}, with β₀ := 44ε/ζ + 1000tε (DS step 6).
- (2.6) Root averages, by double counting Σ_v|Bad∩N_m(v)| = Σ_{b∈Bad}|C∩N_m(b)|, with |C| ≥ (3 − 2ε − β₀)Δ^{t−1}:
  - b̄_m ≤ 1.2β₀ for m ≤ t−1, since |N_m(b)| ≤ Δ^m;
  - b̄_t ≤ β₀, since |C∩N_t(b)| ≤ |C|.
- (2.7) Neighbour averages: R_1(v) := Δ^{−1}Σ_{N_C(v)}ρ, R_{t−1}(v) := Δ^{−(t−1)}Σ_{C∩N_{t−1}(v)}ρ, R_t(v) := Δ^{−(t−1)}Σ_{C∩N_t(v)}ρ.
  By symmetry of d: R̄_1, R̄_{t−1} ≤ ρ̄ and R̄_t ≤ 3.1ρ̄.
- (2.8) **D-set [Q5; E934-6 fix].**
  - D_m := {u ∈ A_m : u ∉ C, or u has no level-increasing parent chain inside C back to v}.
  - Recursion: |D_m| ≤ |Bad∩A_m| + Δ|D_{m−1}| + Σ_{y∈A_{m−1}∩C}(Δ − deg_H y) for m ≤ t−2; at m = t−1, restricted to V(H), the last term is absent.
  - Hence |D_{t−1}∩V(H)| ≤ dΔ^{t−1}, with d := Σ_{i≤t−1}b_i + (t−3)ζ and d̄ ≤ 1.2(t−1)β₀ + (t−3)ζ.

## 3. Lemma P_t (L¹ concentration of a on the two classes)
Classes: 𝒩 := A_{t−1}∩C with τ_N = a_{t−1}, and ℬ := B∩C with τ_B = a_t. Set L := A_{t−1} ⊔ B.
- (3.1) Good walks [Q2]. A walk of length t−1 from w ∈ L is *good* if every step is A_{t−1}→B, B→A_{t−1} or B→B.
  - Per-step counts: from z ∈ A_{t−1}, at most Δ good steps (all into B). From z ∈ B: |N(z)∩A_{t−1}| ≤ w(z) ≤ hi, and |N(z)∩B| ≤ Δ − m(z) ≤ Δ − lo.
  - With P := [[0, 1], [hi/Δ, 1 − lo/Δ]] ≤ (1+2η+ζ)·M entrywise, where M = [[0,1],[1/2,1/2]]:
    #good walks from w ending in A_{t−1} ≤ Δ^{t−1}(P^{t−1})_{s(w),A} ≤ Δ^{t−1}(τ_{s(w)} + δ_t), with δ_t := (1+2η+ζ)^{t−1} − 1.
  - Reason: (M^{t−1})_{A,A} = a_{t−1}, and (M^{t−1})_{B,A} = a_t by reversibility (π = (1/3, 2/3)). Checked exactly.
- (3.2) Bad walks, by first bad step [Q3; E934-6: no enumeration of level patterns].
  - N′(v,w) ≤ #(all walks of length t−1 from w ending in N_{t−1}(v)) = good(w) + bad(w). A non-good walk has a first bad step (z,z′) with z ∈ L reached by good steps.
  - So Σ_{w∈L} bad(w) ≤ (t−1)Δ^{t−2}·E_bad, where E_bad := #ordered bad steps out of L, and E_bad ≤ e_up + e_lat + e_down + e_esc:
    - e_up ≤ Δ|N_{t−2}| ≤ Δ^{t−1};
    - e_lat ≤ 2latG(A_{t−1}) + Δ|R_{t−1}| ≤ (ε′ + ζ)Δ^t, by the F3 refinement at level t−1;
    - e_down ≤ W(A_t∖B) ≤ ωΔ^t, using F1 (no A_{t−1}–R_t edges) and |N(a)∩A_{t−1}| ≤ w(a);
    - e_esc (the B-escape) ≤ Δ|R_{t−1}| + Σ_B(Δ − deg_H) + #unbal + J|A*| ≤ (4.8η + 4.5ζ + 11.8ε′)Δ^t.
  - The B-escape pieces:
    - non-H edges: |B|(Δ−J) + Σ_B(J − m − q) ≤ (2.1ζ + 2Jε′/lo)Δ^t ≤ (2.1ζ + 4.3ε′)Δ^t (S2′, deg_H ≥ m + q; 4/((1−2η)(1−ζ)) ≤ 4.15 needs ζ ≤ 1/420, which follows from 1.4ζ ≤ 0.2η and η ≤ 1/60 [E934-7 3a]);
    - H-edges from B to A′∖B are unbalanced;
    - H-edges to A*: ≤ J|A*| ≤ 7ε′Δ^t/((1−θ)(1−ζ)) ≤ 7.5ε′Δ^t (θ = √ζ ≤ 0.0488, again from ζ ≤ 1/420 [E934-7 3a]);
    - H-edges to R_t or N_{≥t+1}: none (F4) [Q3_F4].
  - Normalized: Σ_L bad/Δ^{2t−2} ≤ (t−1)e_P, with e_P := 1/Δ + 12.8ε′ + ω + 4.8η + 6.5ζ.
- (3.3) Upper part: Σ_{𝒩∪ℬ}(a − τ)⁺ ≤ (3.1δ_t + (t−1)e_P)Δ^{t−1}, using |𝒩| + |ℬ| ≤ 3.1Δ^{t−1}.
- (3.4) Total lower bound [Q4].
  - Σ_{w∈C}N′(v,w) = Σ_{x∈C∩N_{t−1}(v)} k_{t−1}(x) ≥ Δ^{2t−2}(1 − ρ(v) − R_{t−1}(v)).
  - Non-class w ∈ C (levels ≤ t−2, R_{t−1}, C∩N_t∖B, N_{≥t+1}) have a ≤ 1 and number ≤ (1.01/Δ + ζ + ρ)Δ^{t−1}.
  - Also Σ_class τ ≤ a_{t−1}Δ^{t−1} + a_t·2(1+3η)Δ^{t−1} = (1 + 6τ_Bη)Δ^{t−1}, since **a_{t−1} + 2a_t = 1**.
  - So Σ_class(a − τ) ≥ −Δ^{t−1}(2ρ + R_{t−1} + ζ + 1.01/Δ + 6τ_Bη).
- **Lemma P_t.** P(v) := Δ^{−(t−1)}[Σ_𝒩|a − τ_N| + Σ_ℬ|a − τ_B|] ≤ 2(3.1δ_t + (t−1)e_P) + 2ρ + R_{t−1} + ζ + 1.01/Δ + 6τ_Bη.
  (Use Σ|a−τ| = 2Σ(a−τ)⁺ − Σ(a−τ). Here e_P and the root-average are inserted per root, since e_P is global.)

## 4. Per-root bounds (linear in b_i, ρ, R, P, d; signs match the test)
Pointwise: |x − x_N| ≤ 9|a − τ_N| + 3ρ(v) + 4ρ(w) on 𝒩, and |x − x_B| ≤ 9|a − τ_B| + 3ρ(v) + 4ρ(w) on ℬ, by (2.3). Let K_B := 12.1 + |x_B| and K_N := 12.1 + |x_N|.
- (4.0) M_0 = (4κ_{t−1} + κ_t)² ≤ (6 + λ_C)². [odd t]
- (4.1) Edge lemma_t [Q10] [odd t].
  - Σ_{w∈N_C(v)}N′ ≤ Σ_{ℓ=1}^{t−1}Σ_{y∈N_ℓ} g_geo(y)·lat(y)·Δ′^{t−1−ℓ}. Each such v–w–…–x walk has exactly one lateral step; g_geo = w + r counts geodesics.
  - The w-part is ≤ jΔ′^{t−1} − W_t ≤ ε′Δ^t (F3 refinement, telescoped). Each ℓ contributes an r-part ≤ |R_1|Δ′^{ℓ−1}Δ·Δ′^{t−1−ℓ} ≤ ζΔ^t.
  - So Σ_{N_C(v)} a ≤ (ε′ + (t−1)ζ)Δ. With x² ≥ −6x − 9, x ≤ 9a − 3 + 3ρ(v) + 4ρ(w) and |N_C(v)| ≥ (1−ζ−b_1)Δ:
    **M_1 ≥ 9(1 − ζ − b_1) − 54(ε′ + (t−1)ζ) − 18ρ − 24R_1.**
- (4.2) M_{t−1} upper [Q11] [odd t].
  - S := 𝒩 ∖ D_{t−1} has (A^{t−1})_{vw} ≥ 1 (an all-C geodesic), and |S| ≥ (1 − ρ − ζ − d)Δ^{t−1}.
  - Use x² ≤ x_N² + K_N|x − x_N| on S and x² ≤ 146.41 elsewhere. The walk mass is ≤ 1, and Σ_S((A^{t−1})_{vw} − 1) ≤ Δ^{t−1} − |S|:
    **M_{t−1} ≤ x_N² + (146.41 − x_N² + K_N²)(ρ + ζ + d) + K_N(9P + 3ρ + 4R_{t−1}).**
- (4.3) M_t upper [Q6, Q8].
  - For y ∈ ℬ, (A^t)_{vy} ≥ m(y) − |N_H(y)∩D_{t−1}|, so the walk mass on ℬ is ≥ 1 − λ_B, with λ_B := 19η + ζ + 8ε′ + 2tε + 0.6b_t + d.
  - On ℬ, (A^t)_{vw} ≤ w(w) + r(w) ≤ hi + r(w) (all t-walks to level t are geodesic), and Σr ≤ ζΔ^t.
  - **M_t ≤ x_B² + (146.41 − x_B²)λ_B + K_B(1/2+η)(9P + 6.3ρ + 4R_t) + 13.4K_Bζ.**
- (4.4) M_{t+1} lower [Q7, Q13, Q14; C2-style positive parts].
  - (A^{t+1})_{vw} ≥ L(w) := Σ_{y∈N_C(w)∩B}(lo − |N_H(y)∩D_{t−1}|)⁺, with 0 ≤ L(w) ≤ lo·n_B(w).
  - Tangents: x² ≥ x_N² − 2|x_N||x−x_N| on 𝒩 and x² ≥ x_B² − 2|x_B||x−x_B| on ℬ (multiplied by L ≥ 0).
  - n_B ≤ Δ on 𝒩 and n_B ≤ Δ − m ≤ (1/2+η+ζ)Δ on ℬ. The D-loss is ≤ x_N²d.
  - S_N := Δ^{−t}Σ_𝒩 n_B ≥ 1 − 19η − ζ − 8ε′ − 2tε − b_{t−1} − 0.6b_t, and S_B := Δ^{−t}Σ_ℬ n_B ≥ 2#bal_C/Δ^t ≥ 1 − 10η − 2ε − 2b_t.
  - **M_{t+1} ≥ (1/2−η)(1−ζ)(x_N²S_N + x_B²S_B) − x_N²d − |x_N|(9P + 3ρ + 4R_{t−1}) − |x_B|(1/2+η+ζ)(9P + 6.3ρ + 4R_t).**
- (4.5) Averaging over v ∈ C inserts (2.6)–(2.8) and P̄ (Lemma P_t with ρ̄, R̄_{t−1} ≤ ρ̄). The budget is
  Σ_j c_j·(upper bound if c_j > 0, lower bound if c_j < 0) + Σ|c_j|·18.3(c_Δ + 6ρ̄).
  If it is < 0, this contradicts K_h ≥ 0.

## 5. The odd closed-form test h_t^o
h_t^o(u) = 3(t−2)4^{−t} − κu + κu^t + u^{t−1} − u^{t+1}, with κ := 12(t−1)4^{−t}.
- **u ∈ [−1,0]:** −κu + κu^t = κ|u|(1 − |u|^{t−1}) ≥ 0, and u^{t−1}(1−u²) ≥ 0 since t−1 is even.
- **u ∈ [0,1/2]:** 1 − u² ≥ 3/4 and κu^t ≥ 0, so h ≥ c₀ − κu + (3/4)u^{t−1}.
  This is convex with minimiser u^{t−2} = 4κ/(3(t−1)) = 4^{−(t−2)}, i.e. u = 1/4, where its value is c₀ − κ(t−2)/(4(t−1)) = 0.
- **u ∈ [1/2,1]:** κu(1 − u^{t−1}) ≤ κ(t−1)(1−u), so h ≥ (1−u)(u^{t−1}(1+u) − κ(t−1)) ≥ (1−u)(2^{1−t} − 12(t−1)²4^{−t}) ≥ 0 when 6(t−1)² ≤ 2^t, i.e. t ≥ 9 [E934-7: the earlier 24(t−1)² was a conservative slip].
- For odd 5 ≤ t ≤ 41, h_t^o > 0 on [−1,1] is certified exactly (rational coefficients; sympy count_roots on [−1,1] = 0 and h(0) > 0; odd_family.log). This covers 5 ≤ t ≤ 7 not reached by the analytic argument.
- So h_t^o is a valid test for every odd t ≥ 5, with formal value V = 36h(1/4) − 81·4^{−t} = −54·4^{−t} + 432(t−1)4^{−2t} < 0.

## 6. Numbers (gen_t/t_table.log, odd_family.log, uniform_ct.log)
- 6.1 Formal check: as ε → 0 the budget tends to V (checked, e.g. t = 4: −0.210938 = −54/256). Side conditions are checked at every quoted point: ε ≤ 1/60, ζ ≤ 1/20, η ≤ 1/60, 3.5ε′ + 1.4ζ ≤ 0.2η, λ_C ≤ 0.1, β₀ ≤ 1/2, 1/Δ ≤ 1/324 (needed for Σ_{i≤t−2}(Δ/2)^i ≤ 1.01(Δ/2)^{t−2} and 16.2/Δ ≤ 0.1; automatic since Δ ≥ 1/(2ε)).
- 6.2 Thresholds (α optimised). The quoted value is one full order below the threshold. Scripts use ≥ 40 digits (uniform_ct: 300), δ_t is computed via expm1/log1p, and LP tests are asserted to have the sign pattern and no root in [−1,1] (sympy count_roots) [E934-7 6a/6b]. The LP coefficients for every row are printed in t_table.log.

| t | test | threshold ε₀ | quoted c_t | budget at c_t (formal V) |
|---|---|---|---|---|
| 4 | u⁴(1−u) | 10^{−39.04} | 10⁻⁴¹ | −0.100 (−0.211) |
| 4 | LP 5-term (certified) | 10^{−37.96} | **10⁻³⁹** | −0.090 (−0.316) |
| 5 | LP 5-term (certified) | 10^{−43.96} | **10⁻⁴⁵** | −0.023 (−0.079) |
| 5 | h₅^o | 10^{−45.30} | 10⁻⁴⁷ | |
| 6 | u⁶(1−u) | 10^{−47.71} | 10⁻⁴⁹ | |
| 6 | LP | 10^{−46.49} | **10⁻⁴⁸** | |
| 7 | LP | 10^{−52.65} | **10⁻⁵⁴** | |
| 8 | u⁸(1−u) / LP | 10^{−56.46} / 10^{−55.23} | **10⁻⁵⁷** | |
| 9 | LP | 10^{−61.50} | **10⁻⁶³** | |
| 10 | u^{10}(1−u) / LP | 10^{−65.22} / 10^{−64.15} | **10⁻⁶⁶** | |
| 11 | LP | 10^{−70.91} | **10⁻⁷²** | |
| 12 | u^{12}(1−u) | 10^{−73.93} | **10⁻⁷⁵** | |

  - Trend: even t, u^t(1−u): ε₀ = 10^{−82.6}, 10^{−91.4}, 10^{−108.7}, 10^{−151.7}, 10^{−194.7} at t = 14, 16, 20, 30, 40.
  - Uniform: with α = 0.85 and c_t = 10^{−(4.4t+25)}, the budget is < 0 for every 4 ≤ t ≤ 200 (worst normalised value 4^t·total/54 = −0.31 at t = 5; it tends to −1).
- 6.3 Existence of c_t for every t. For fixed t and fixed h (u^t(1−u) or h_t^o), every error term is a polynomial in (ε, ζ, ε′, η, η₀, β₀, 1/Δ ≤ 2ε, δ_t) vanishing at ε = 0. So the budget tends to V(h) < 0 as ε → 0, and some c_t > 0 works.
- Why c_t is not "far better" than at t = 3, despite the tolerance 3/7:
  - the margin is 54·4^{−t} (in x-units), while several error terms have t-independent O(1) coefficients: (146.41 − x_B²)·19η in (4.3), and 18.3·6·56η in ErrG;
  - so η must be ≲ 4^{−t}, and with η ≈ ε^{α/6} this gives log₁₀ c_t ≈ −4.33t − 21.5.
  - The gain from the better tolerance is only the constant: c₄ = 10⁻³⁹ vs the naive heuristic 10⁻⁴⁰ in GEN_T §4.
  - Bookkeeping that scales the secant constants with 4^{−t} (x² ≤ 146.41 is crude off the classes) would gain much more. NOT done.

## 7. Audit (gen_t/tstab_t_audit.py; exact integers/Fractions except Q12)
- Q1–Q15 check every deterministic inequality above, at every core root (sampled for n > 45), with (ζ, η, θ) ∈ {(0.25,0.25,0.2), (0.5,0.4,0), (0.34,0.3,0.1)} and random choices.
- t = 4 instances:
  - Tutte–Coxeter = GQ(2,2) incidence;
  - W(3) incidence (GQ(3,3), 80 vertices);
  - O4 = KG(7,3);
  - C9[1], C9[2], C9[3] (cycle blow-ups);
  - all of the above with 5–30% of H deleted, and with random extra G-edges plus greedy re-cliquing;
  - greedy t=4 cliques in O5 = KG(9,4) (E(O5) itself is not a 4-clique), random regular graphs and random graphs.
  - Seeds 101 and 202: 993 instances, 2,762,971 checks, NO VIOLATION. 591 root audits had a nonempty balanced set B (1,190 balanced core vertices), exercising Q2/Q6/Q9/Q13.
- t = 3 and t = 5 sanity runs: t = 3 (O4, PG(2,2), PG(2,3), C7[2] and perturbed/random; 311 instances) 793,511 checks; t = 5 (C11[1], C11[2] and perturbed/random; 305 instances) 586,376 checks. NO VIOLATION. Total over all runs: 4,142,858 exact checks.
- NOT machine-audited:
  - the asymptotic constants of S′/S5′/S6′/DS (hand-derived; at general t, DS step 5 is taken as ≤ 1000tε);
  - the averaging (2.6)–(2.7);
  - the final algebra beyond the budget scripts.
- Risk points for a reviewer:
  - (2.3) at non-max-degree roots for general t;
  - (2.4)'s A_{≤t−1} count;
  - Lemma P_t (3.1), where the first-bad-step argument needs the prefix count ≤ Δ^r: true, since all walks are in G with Δ(G) ≤ Δ;
  - (4.4)'s D-loss bound (Σ_y |N(y)∩classes|·d_y ≤ Δ·Δ|D∩V(H)|).
