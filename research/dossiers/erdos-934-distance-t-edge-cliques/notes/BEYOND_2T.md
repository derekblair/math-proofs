# BEYOND_2T.md — towards polynomial / t-uniform c_t (round 10, WORKING NOTE, CANDIDATE)

Status: working note. Nothing here is verified. Labels: PROVED means written out here, unverified. SKETCH. HEURISTIC.

## 1. Spectral rank lemma: the 2^{-t} comes only from the number of "bipartite pieces" of L (PROVED, unverified)
Setting as in LATERAL_2T.md: root v₀, U = N_H(v₀), |U| = j, B = B(v₀), lateral graph L = H[B] (edges = balanced edges), g_u ∈ {±1}^B the columns of F (g_u(x) = f_x(u)). Let deg = deg_L, E = |E(L)|, Deg = diag(deg), N = Deg^{-1/2}A_L Deg^{-1/2} (isolated vertices: N = 0 there). Then I + N ⪰ 0 is the normalised signless Laplacian, with spectrum in [0,2]. Its eigenvalue 0 has multiplicity equal to the number of bipartite components with an edge.
For δ ∈ (0,1] let r_δ = r_δ(L) = #{eigenvalues of I + N that are ≤ δ}.

**Weighted correlation.** C^deg_{uu'} := Σ_x deg(x) g_u(x)g_{u'}(x) / (2E). (C^deg_{uu} = 1.)

**Lemma 1.1.** Put τ := E_flip/(2Ejδ), where E_flip = Σ_{xy∈E(L)} ‖f_x+f_y‖² (Lemma 4.1). Then
  ‖C^deg‖_F / j ≥ (1 − τ)/√r_δ − 2√τ − τ.
*Proof.* Put h_u = Deg^{1/2} g_u. Then ‖h_u‖² = Σ deg = 2E, and h_uᵀ(I+N)h_u = g_uᵀ(Deg + A)g_u = Σ_{xy∈E(L)} (g_u(x)+g_u(y))² =: Q_u, with Σ_u Q_u = E_flip.
Let P be the spectral projection of I+N onto eigenvalues ≤ δ (rank r_δ), and e_u = (I−P)h_u. Then Q_u ≥ δ‖e_u‖².
Let X = [Ph_u]_u and Y = [e_u]_u. Then 2E·C^deg = (X+Y)ᵀ(X+Y) = XᵀX + XᵀY + YᵀX + YᵀY, with ‖Y‖_F² ≤ E_flip/δ = 2Ejτ and ‖X‖_F² ≤ 2Ej.
G₀ := XᵀX/(2E) has rank ≤ r_δ and trace Σ_u‖Ph_u‖²/(2E) ≥ j − E_flip/(2Eδ) = j(1−τ), so ‖G₀‖_F ≥ j(1−τ)/√r_δ (Cauchy–Schwarz on its eigenvalues).
‖C^deg − G₀‖_F ≤ (2‖X‖_F‖Y‖_F + ‖Y‖_F²)/(2E) ≤ (2√τ + τ)j. ∎
**Size of τ.** By Lemma 4.1, E_flip ≤ 4ε'Δ^{t+1}/(θq), and 2E ≥ eΔ^t (Lemma 4.2(3) without trimming). So τ ≤ 4ε'/(θq²eδ) = O(ε'/δ). **No 2^t, no t, no degree trimming (η) appear.**

**Lemma 1.2 (C^deg vs C) (PROVED, unverified).** With d̄ = 2E/|B|,
  ‖C^deg − C‖_F / j ≤ mean_{x∈B} |deg(x)/d̄ − 1|.
*Proof.* C^deg − C = Σ_x (deg(x)/(2E) − 1/|B|) f_x f_xᵀ and ‖f_x f_xᵀ‖_F = j. ∎
The right side is O(√ε'). Write deg_L(x) = bal(x) = (J − j/2) − δ(x) + (w−m)(x) − s(x) − unb(x). Then mean|deg − d̄| ≤ 2·mean|deg − (J − j/2)| ≤ 2[mean|δ| + mean(w−m) + mean s + mean unb], and mean|δ| ≤ Δ√(K_L2 ε'/b_min) by Cauchy–Schwarz. The other three terms are O(ε')Δ (L1(e), Σ_B s, #unbal). With d̄ ≥ eΔ/(2+2S_δ), mean|deg/d̄ − 1| ≤ c₁√ε' + c₂ε'.
**Combined.** ‖C‖_F/j ≥ (1−τ)/√r_δ − 3√τ − c₁√ε' − c₂ε'. Both losses are square roots of linear quantities, so squaring costs only a constant factor in the condition ε ≲ (δ ∧ 1)/r_δ. The dependence on r is linear.

**Consequence (SKETCH).** Combine with the verified upper side, Σ_{u≠u'} C² ≤ O(tε)j² on average (VERDICT9, the V and Comp terms):
  1/r_δ ≲ O(ε/δ) + O(tε)  ⇒  contradiction once ε ≤ c·min(δ, 1/t)/r_δ  (averaged over roots, with r_δ = r_δ(L(v₀))).
So **c_t ≳ 1/(t·r̄)**, where r̄ is a typical number of near-bipartite pieces of the lateral graphs (δ a small constant). The Blakley–Roy argument of LATERAL_2T effectively proves r ≲ 2^t; Neon's E934-14 §4.3 example has r = 2^{t−1}.
**The sticking point, stated precisely:** show r_δ(L(v₀)) ≤ poly(t) (or O(1)) for most roots v₀ of an ε-extremal t-strong clique. By higher-order Cheeger for the signless Laplacian (bipartiteness ratio; Trevisan; Lee–Oveis Gharan–Trevisan), r_δ ≥ k forces k disjoint sets S₁..S_k ⊂ B, each with bipartiteness ratio O(poly(k)√δ). On each piece the sign vectors are nearly constant on each side: S(x) ≈ P_i on one side and ≈ U∖P_i on the other.

## 2. Next
- Write Lemma 1.2 with constants. Then the "reduction theorem": verified inputs + r_δ bound ⇒ c_t.
- Multi-root constraints on pieces (with Neon, E934-17).

## 3. Corrections from Neon E934-17 (checkpoint, 12:12)
- **Raw r_δ is the wrong count.** An ε-fraction of B can form Θ(εΔ^{t−2}) tiny disjoint bipartite pieces, each contributing an eigenvalue 0 of I+N. So r_δ(L) is unbounded, and Lemma 1.1 is true but useless as stated. The right count is a **mass-weighted rank**: the smallest dimension of a subspace of the δ-spectral space of I+N that captures all but an α-fraction of Σ_u‖Ph_u‖². In Lemma 1.1, replace r_δ by r*_δ(α) and τ by τ + α. The proof is unchanged, applied to the projection onto that subspace.
- In the unnormalised version (M = −A_{L₁}, degree cap D), the cap gap D − d̄ ≈ 2ηD enters divided by δ. The normalised signless Laplacian of §1 avoids η, but it needs Lemma 1.2 (the degree L¹ deviation, O(√ε')).
- Neon's multi-root lead (adjacent roots (v₀,u), interlacing on each piece, child balance against Lemma B(3)): **expander pieces** (σ₂ = O(√Δ)) seem to force r small. **Non-expander, O₄-quotient-like pieces** are the open case.

## 4. Neon E934-17 (final, 12:5x): summary and plan
- R1 holds once r is replaced by a τ-trimmed (mass-weighted) count r*_δ (PROVED there).
- Lemma 5.1 (PROVED there, unverified; 2,124 exact checks): adjacent roots (v₀, u ∈ U) give B_u^{≤1}H_u ≈ I_u, so the bipartite blocks of L(v₀) between X(u) = B ∩ N_{t−1}(u) and Y(u) carry the sign structure of the clique at the root u, with interlacing on each piece.
- Consequence (SKETCH): if the pieces are expanders (σ₂ = O(√Δ)), child balance against Lemma B(3) refutes Neon's own E934-14 sharpness example (r ≈ 2^{t−1}, independent signs) already at ε = Θ(1), and every GQ-like expander configuration below ε ≈ 2^{−t/2}.
- Refuted: one-root k-point statistics (odd k cancel exactly, even k stay at 1/r); combining with the Krein test K_h (the dual measure caps the gain at O(1/r)).
- Two surviving escapes at ε = 1/poly(t):
  - (E1) non-expander, O₄-quotient-like pieces with σ_k ≈ Δ/(2√r);
  - (E2) sign-duplicated expanders with r ≥ k².
  A global degree-t operator R_t(A/Δ) = ½(A/Δ)^{t−1} + (A/Δ)^t − (3/2n)J bounds the +Δ/2 multiplicity m₊ ≤ O(t4^tε) (ideal: PROVED; real graphs: SKETCH). That kills globally transverse pieces.
- Plan: (1) verify Lemma 5.1 myself (exact audit on true cliques); (2) Lemma 5.2, robust child balance via the spectral projection, giving ε = Ω(2^{−t/2}) for expander pieces; (3) attack E1 and E2.
